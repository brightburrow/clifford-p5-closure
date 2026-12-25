#!/usr/bin/env python3
"""
Surgical Fast CUDA Tesla T4 Final Probes (~90-150s total, pure complex64 on GPU -> exact check):
  F1: U(16) (4-qubit) continuous escape from 3/4 (seeded at V_tiny otimes I, V_3q_new otimes I, Haar)
  F2: U(64) (6-qubit) continuous escape from 3/4 (seeded at V^(3) in O(64))
  F3: U(27) (3-qutrit, d=3, n=3) unconstrained continuous search testing mu_3 > 1/3
  F4: Multi-qutrit (d=3, n=2, 3, 4) P^(3),m (m=2,4,6) Separation Census on CUDA GPU!
"""

from __future__ import annotations

import argparse
import json
import math
import time
from typing import Dict, List, Optional, Tuple

import numpy as np
import torch
from torch.utils.checkpoint import checkpoint as grad_ckpt


# ==============================================================================
# FAST CUDA WEYL ENGINE (standalone GPU runner)
# ==============================================================================
class FastCudaWeyl:
    def __init__(self, d: int, n: int, device: torch.device, dtype: torch.dtype = torch.complex64) -> None:
        self.d = d
        self.n = n
        self.N = d ** n
        self.num_weyl = self.N * self.N
        self.num_gens = 2 * n
        self.device = device
        self.dtype = dtype
        self.real_dtype = torch.float64 if dtype == torch.complex128 else torch.float32

        omega = np.exp(2j * np.pi / d)
        self.omegas_np = np.array([omega ** k for k in range(d)], dtype=np.complex128)
        x_perms, z_diags = [], []
        for j in range(n):
            stride = d ** (n - 1 - j)
            perm = np.zeros(self.N, dtype=np.int64)
            zd = np.zeros(self.N, dtype=np.complex128)
            for k in range(self.N):
                dig = (k // stride) % d
                nxt = (dig + 1) % d
                perm[k] = k + (nxt - dig) * stride
                zd[k] = omega ** dig
            x_perms.append(perm)
            z_diags.append(zd)
        self.x_perms = torch.tensor(np.stack(x_perms, axis=0), dtype=torch.long, device=device)
        self.z_diags = torch.tensor(np.stack(z_diags, axis=0), dtype=dtype, device=device)
        self.z_pair = self.z_diags[:, None, :] * self.z_diags.conj()[:, :, None]

        H = self.num_weyl - 1
        w_perms = np.zeros((H, self.N), dtype=np.int64)
        w_phases = np.zeros((H, self.N), dtype=np.complex128)
        idx_arr = np.arange(self.N, dtype=np.int64)
        strides = np.array([d ** (n - 1 - j) for j in range(n)], dtype=np.int64)
        digs = np.array([(idx_arr // strides[j]) % d for j in range(n)], dtype=np.int64)
        for h_i in range(H):
            rem = h_i + 1
            u = [0] * n
            v = [0] * n
            for pos in range(n):
                u[pos] = rem % d
                rem //= d
            for pos in range(n):
                v[pos] = rem % d
                rem //= d
            perm = np.zeros(self.N, dtype=np.int64)
            pexp = np.zeros(self.N, dtype=np.int64)
            for j in range(n):
                if u[j]:
                    pexp += u[j] * digs[j]
                ndig = (digs[j] + v[j]) % d if v[j] else digs[j]
                perm += ndig * strides[j]
            w_perms[h_i] = perm
            w_phases[h_i] = self.omegas_np[pexp % d]
        self.w_perms = torch.tensor(w_perms, dtype=torch.long, device=device)
        self.w_phases = torch.tensor(w_phases, dtype=dtype, device=device)

    def conj_by_generators(self, U: torch.Tensor) -> torch.Tensor:
        lead = U.shape[:-2]
        N = self.N
        Uh = U.conj().transpose(-1, -2)
        out = []
        for j in range(self.n):
            out.append(U.index_select(-1, self.x_perms[j]) @ Uh)
        for j in range(self.n):
            out.append((U * self.z_diags[j].view(*([1] * len(lead)), 1, N)) @ Uh)
        return torch.stack(out, dim=-3)

    def loss_L1_fast(self, M: torch.Tensor) -> torch.Tensor:
        N = float(self.N)
        M_abs2 = M.real * M.real + M.imag * M.imag
        ov_zr = torch.einsum("...ab,jab->...j", M_abs2, self.z_pair.real) / N
        ov_zi = torch.einsum("...ab,jab->...j", M_abs2, self.z_pair.imag) / N
        loss_z = (1.0 - (ov_zr * ov_zr + ov_zi * ov_zi).clamp(max=1.0)).sum(dim=-1)
        loss_x = torch.zeros_like(loss_z)
        Mc = M.conj()
        for j in range(self.n):
            p = self.x_perms[j]
            Mp = M.index_select(-2, p).index_select(-1, p)
            ov = (Mc * Mp).sum(dim=(-2, -1)) / N
            loss_x = loss_x + (1.0 - (ov.real * ov.real + ov.imag * ov.imag).clamp(max=1.0))
        return (loss_z + loss_x) / float(self.num_gens)

    def loss_L3_fast(self, Q: torch.Tensor) -> torch.Tensor:
        C = self.conj_by_generators(Q)
        M = self.conj_by_generators(C)
        return self.loss_L1_fast(M).mean(dim=(-2, -1))

    def conj_weyl_batch(self, V: torch.Tensor, h_indices: torch.Tensor) -> torch.Tensor:
        K = h_indices.shape[0]
        perms = self.w_perms[h_indices]
        phases = self.w_phases[h_indices]
        Vp = V[:, :, perms].permute(0, 2, 1, 3) * phases.view(1, K, 1, self.N)
        return torch.matmul(Vp, V.conj().transpose(-1, -2).unsqueeze(1))

    @torch.no_grad()
    def full_L3_eval(self, V: torch.Tensor, chunk_h: int = 32) -> torch.Tensor:
        H = self.num_weyl - 1
        out = []
        for h0 in range(0, H, chunk_h):
            h1 = min(H, h0 + chunk_h)
            h_idx = torch.arange(h0, h1, device=self.device, dtype=torch.long)
            out.append(self.loss_L3_fast(self.conj_weyl_batch(V, h_idx)))
        return torch.cat(out, dim=1)


def haar_unitaries(B: int, N: int, device: torch.device, dtype: torch.dtype, gen: torch.Generator) -> torch.Tensor:
    rd = torch.float64 if dtype == torch.complex128 else torch.float32
    Z = torch.complex(torch.randn((B, N, N), device=device, dtype=rd, generator=gen),
                      torch.randn((B, N, N), device=device, dtype=rd, generator=gen))
    Q, R = torch.linalg.qr(Z)
    diag = torch.diagonal(R, dim1=-2, dim2=-1)
    return Q * (diag / diag.abs().clamp(min=1e-12)).unsqueeze(-2)


class UnitaryParam(torch.nn.Module):
    def __init__(self, V0: torch.Tensor) -> None:
        super().__init__()
        self.register_buffer("V0", V0.clone())
        B, N, _ = V0.shape
        rd = torch.float64 if V0.dtype == torch.complex128 else torch.float32
        self.theta = torch.nn.Parameter(torch.zeros((B, N, N), device=V0.device, dtype=rd))

    def forward(self) -> torch.Tensor:
        T = self.theta
        A = torch.complex(-0.5 * (T - T.transpose(-1, -2)), 0.5 * (T + T.transpose(-1, -2)))
        return torch.matmul(self.V0, torch.linalg.matrix_exp(A))

    @torch.no_grad()
    def recenter(self) -> None:
        self.V0.copy_(self.forward())
        self.theta.zero_()


def run_fp32_gpu_probe(
    tag: str,
    d: int,
    n: int,
    B: int,
    steps: int,
    sub_h: int,
    chunk_h: int,
    target_fracs: List[float],
    device: torch.device,
    extra_seeds: Optional[List[np.ndarray]] = None,
    lr: float = 0.02,
    seed: int = 123,
) -> Dict:
    t0 = time.time()
    print(f"\n--- [{tag}] d={d}, n={n}, N={d**n}, H={d**(2*n)-1}, B={B}, steps={steps}, sub_h={sub_h} ---", flush=True)
    ws = FastCudaWeyl(d, n, device=device, dtype=torch.complex64)
    H = ws.num_weyl - 1
    gen = torch.Generator(device=device).manual_seed(seed)

    V0 = haar_unitaries(B, ws.N, device, torch.complex64, gen)
    idx = 0
    if extra_seeds:
        for s_np in extra_seeds:
            S = torch.tensor(s_np, dtype=torch.complex64, device=device)
            for pert in [0.0, 0.01, 0.03, 0.08, 0.20]:
                if idx >= B:
                    break
                if pert == 0.0:
                    V0[idx] = S
                else:
                    R = torch.randn((ws.N, ws.N), device=device, dtype=torch.float32, generator=gen)
                    A = torch.complex(-0.5 * (R - R.T), 0.5 * (R + R.T)) * pert
                    V0[idx] = S @ torch.linalg.matrix_exp(A)
                idx += 1

    # Also add perturbed diagonals in remaining slots
    for _ in range(min((B - idx) // 4, 12)):
        ph = torch.rand((ws.N,), device=device, dtype=torch.float32, generator=gen) * (2.0 * math.pi)
        D = torch.diag(torch.complex(torch.cos(ph), torch.sin(ph)))
        R = torch.randn((ws.N, ws.N), device=device, dtype=torch.float32, generator=gen)
        V0[idx] = D @ torch.linalg.matrix_exp(torch.complex(-0.5 * (R - R.T), 0.5 * (R + R.T)) * 0.12)
        idx += 1

    param = UnitaryParam(V0).to(device)
    opt = torch.optim.Adam(param.parameters(), lr=lr)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=5e-4)

    half = B // 2
    soft_idx = torch.arange(0, half, device=device)
    trim_groups: Dict[int, List[int]] = {}
    K_eff = min(H, sub_h)
    for b in range(half, B):
        tf = target_fracs[(b - half) % len(target_fracs)]
        m_val = max(1, min(K_eff - 1, int(round(tf * (K_eff + 1))) - 1))
        trim_groups.setdefault(m_val, []).append(b)
    trim_t = {k: torch.tensor(v, device=device) for k, v in trim_groups.items()}

    best_est = 0.0
    best_V = V0[0].clone()

    for step in range(steps):
        opt.zero_grad(set_to_none=True)
        V = param()
        prog = step / max(1, steps - 1)
        beta = 0.05 * ((0.0008 / 0.05) ** prog)

        h_idx = torch.randperm(H, device=device, generator=gen)[:K_eff] if K_eff < H else torch.arange(H, device=device)
        chunks = []
        for s0 in range(0, K_eff, chunk_h):
            si = h_idx[s0 : min(K_eff, s0 + chunk_h)]
            def _fn(v_in: torch.Tensor, idx_in: torch.Tensor = si) -> torch.Tensor:
                return ws.loss_L3_fast(ws.conj_weyl_batch(v_in, idx_in))
            chunks.append(grad_ckpt(_fn, V, use_reentrant=False))
        L3_mat = torch.cat(chunks, dim=1)

        hinge = 60.0 * torch.relu(0.05 - L3_mat.max(dim=1).values).pow(2)
        losses = torch.zeros(B, device=device, dtype=torch.float32)
        if len(soft_idx) > 0:
            Ls = L3_mat[soft_idx]
            losses[soft_idx] = (Ls / (Ls + beta)).mean(dim=1) + hinge[soft_idx]
        for m_val, g_idx in trim_t.items():
            sL, _ = torch.sort(L3_mat[g_idx], dim=1)
            losses[g_idx] = sL[:, :m_val].mean(dim=1) + hinge[g_idx]

        losses.sum().backward()
        opt.step()
        sched.step()

        if (step + 1) % max(1, steps // 4) == 0:
            with torch.no_grad():
                param.recenter()
                V_cur = param.V0
                # Quick eval on 256 h (or all H if <= 256)
                ev_idx = torch.randperm(H, device=device, generator=gen)[: min(H, 256)]
                ev_c = [ws.loss_L3_fast(ws.conj_weyl_batch(V_cur, ev_idx[s0 : s0 + chunk_h])) for s0 in range(0, ev_idx.shape[0], chunk_h)]
                L_ev = torch.cat(ev_c, dim=1)
                nc4 = L_ev.max(dim=1).values > 0.02
                gf = ((L_ev < 1e-3).float().sum(dim=1) + 1.0) / (L_ev.shape[1] + 1.0)
                if nc4.any():
                    mx_v, mx_i = torch.max(torch.where(nc4, gf, torch.full_like(gf, -1.0)), dim=0)
                    if float(mx_v.item()) > best_est:
                        best_est = float(mx_v.item())
                        best_V = V_cur[int(mx_i.item())].clone()
                else:
                    mx_v = torch.tensor(0.0)
                n_c4 = int((L_ev.max(dim=1).values <= 1e-3).sum().item())
                print(
                    f"  step {step+1:4d}/{steps}: best_non_C4_est={float(mx_v.item()):.5f} | in_C4={n_c4}/{B} | elapsed={time.time()-t0:.1f}s",
                    flush=True,
                )

    # Full-H FP32 evaluation of ALL B final trajectories + best_V (fast! no autograd!)
    with torch.no_grad():
        V_all = torch.cat([param.V0, best_V.unsqueeze(0)], dim=0)
        L_all_parts = []
        bs_ev = max(4, min(16, B))
        for b0 in range(0, V_all.shape[0], bs_ev):
            L_all_parts.append(ws.full_L3_eval(V_all[b0 : b0 + bs_ev], chunk_h=chunk_h))
        L_all = torch.cat(L_all_parts, dim=0)  # (B+1, H)
        nc4 = L_all.max(dim=1).values > 0.015
        cnt_tight = ((L_all < 5e-4).sum(dim=1) + 1).cpu().numpy()
        cnt_loose = ((L_all < 5e-3).sum(dim=1) + 1).cpu().numpy()
        max_l3s = L_all.max(dim=1).values.cpu().numpy()
        nc4_np = nc4.cpu().numpy()

    total_h = H + 1
    non_c4_tight = sorted([int(cnt_tight[i]) for i in range(len(nc4_np)) if nc4_np[i]], reverse=True)
    non_c4_loose = sorted([int(cnt_loose[i]) for i in range(len(nc4_np)) if nc4_np[i]], reverse=True)
    best_tight = non_c4_tight[0] if non_c4_tight else 0
    best_loose = non_c4_loose[0] if non_c4_loose else 0

    print(
        f"  [{tag}] FULL-{total_h} EVAL DONE ({time.time()-t0:.1f}s): "
        f"best_non_C4(tight<5e-4)={best_tight}/{total_h}={best_tight/total_h:.5f}, "
        f"best_non_C4(loose<5e-3)={best_loose}/{total_h}={best_loose/total_h:.5f} | "
        f"top5_tight={non_c4_tight[:5]}",
        flush=True,
    )

    out = {
        "tag": tag,
        "d": d,
        "n": n,
        "B": B,
        "steps": steps,
        "total_h": total_h,
        "best_tight": best_tight,
        "best_tight_mu3": best_tight / total_h,
        "best_loose": best_loose,
        "best_loose_mu3": best_loose / total_h,
        "top5_tight": non_c4_tight[:5],
        "n_converged_C4": int((~nc4_np).sum()),
        "elapsed_s": round(time.time() - t0, 2),
    }

    thresh = 0.7501 if d == 2 else (1.0 / 3.0 + 1e-4)
    if best_tight / total_h > thresh:
        idx_win = [i for i in range(len(nc4_np)) if nc4_np[i] and int(cnt_tight[i]) == best_tight][0]
        V_win = V_all[idx_win].cpu().numpy()
        out["BREAKTHROUGH_REAL"] = np.round(V_win.real, 8).tolist()
        out["BREAKTHROUGH_IMAG"] = np.round(V_win.imag, 8).tolist()
        print(f"  *** BREAKTHROUGH > {thresh:.4f} CAPTURED!! ***", flush=True)

    del param, opt, ws, V_all, L_all
    if torch.cuda.is_available():
        torch.cuda.empty_cache()
    return out


# ==============================================================================
# F4: MULTI-QUTRIT (d=3, n=2, 3, 4) P^(3),m SEPARATION ON GPU!
# ==============================================================================
@torch.no_grad()
def run_qutrit_separation_gpu(n_list: List[int], device: torch.device, smoke: bool = False) -> Dict:
    t0 = time.time()
    print(f"\n=== [F4] MULTI-QUTRIT (d=3) P^(3),m SEPARATION (n={n_list}) ===", flush=True)
    rng = np.random.default_rng(3332026)
    w3 = np.exp(2j * np.pi / 3)
    w9 = np.exp(2j * np.pi / 9)
    I3 = np.eye(3, dtype=np.complex128)
    F3 = np.array([[w3 ** (j * k) for k in range(3)] for j in range(3)], dtype=np.complex128) / math.sqrt(3.0)
    P3 = np.diag([1.0, 1.0, w3])
    T3 = np.diag([1.0, w9 ** 8, w9])

    res = {}
    for n in n_list:
        tn = time.time()
        N = 3 ** n
        pool_sz = 30 if smoke else (120 if n <= 3 else 70)
        mim_sz = 96 if smoke else (640 if n <= 3 else 256)

        def sq3(G, q):
            M = np.array([[1.0 + 0j]])
            for i in range(n):
                M = np.kron(M, G if i == q else I3)
            return M

        def sum3(c, t):
            M = np.zeros((N, N), dtype=np.complex128)
            sc = 3 ** (n - 1 - c)
            st = 3 ** (n - 1 - t)
            for x in range(N):
                dc = (x // sc) % 3
                dt = (x // st) % 3
                ndt = (dt + dc) % 3
                M[x + (ndt - dt) * st, x] = 1.0
            return M

        def rand_cliff3(depth=6):
            U = np.eye(N, dtype=np.complex128)
            for _ in range(depth):
                ch = int(rng.integers(0, 3))
                if ch == 0:
                    U = sq3(F3, int(rng.integers(0, n))) @ U
                elif ch == 1:
                    U = sq3(P3, int(rng.integers(0, n))) @ U
                else:
                    a, b = rng.choice(n, 2, replace=False)
                    U = sum3(int(a), int(b)) @ U
            return U

        # Precompute base-3 digits of 0..N-1 for diagonal cubic C^(3)_3(n)
        idx_a = np.arange(N, dtype=np.int64)
        digs = np.array([(idx_a // (3 ** (n - 1 - j))) % 3 for j in range(n)], dtype=np.int64)

        def rand_diag_c3_qutrit():
            # Diagonal C^(3)_3(n): w9^(linear_T) * w3^(cubic over F_3)
            # Single-qutrit T3 on random subset + cubic polynomial in F_3 (degree <= 3 mod 3)
            ph = np.ones(N, dtype=np.complex128)
            for q in range(n):
                if rng.random() < 0.5:
                    pw = int(rng.integers(1, 3))
                    # T3^pw = diag(1, w9^{8*pw}, w9^{pw})
                    t_vec = np.array([1.0, w9 ** (8 * pw), w9 ** pw])
                    ph *= t_vec[digs[q]]
            # Cubic F_3 phase w3^(sum c_ijk x_i x_j x_k + ...)
            exp3 = np.zeros(N, dtype=np.int64)
            for i in range(n):
                for j in range(i, n):
                    for k in range(j, n):
                        if not (i == j == k) and rng.random() < 0.25:
                            exp3 += int(rng.integers(1, 3)) * digs[i] * digs[j] * digs[k]
            ph *= (w3 ** (exp3 % 3))
            return np.diag(ph)

        pool = []
        for q in range(n):
            pool.append(sq3(T3, q))
            pool.append(sq3(F3 @ T3 @ F3.conj().T, q))
        while len(pool) < pool_sz:
            C = rand_cliff3(5)
            D = rand_diag_c3_qutrit()
            pool.append(C @ D @ C.conj().T)

        # Verify first 10 are strictly C^(3)_3(n) for n <= 3
        if n <= 3:
            ws_c = FastCudaWeyl(3, n, device=device, dtype=torch.complex128)
            st = torch.tensor(np.stack(pool[:10], axis=0), dtype=torch.complex128, device=device)
            assert ws_c.loss_L3_fast(st).max().item() < 1e-10, f"Non-C3 qutrit at n={n}!"

        dt = torch.complex128 if n <= 3 else torch.complex64
        P = torch.tensor(np.stack(pool, axis=0), dtype=dt, device=device)
        P_all = torch.cat([P, P.conj().transpose(-1, -2)], dim=0)
        K2 = P_all.shape[0]

        def min_nz(F_mat: torch.Tensor, mats: torch.Tensor) -> float:
            G = (F_mat @ F_mat.conj().T).abs() / float(N)
            mask = G < (1.0 - 1e-6)
            if not mask.any():
                return 9.9
            mx = int(torch.argmax(torch.where(mask, G, torch.full_like(G, -1.0))).item())
            i, j = divmod(mx, G.shape[1])
            W = mats[i].to(torch.complex128) @ mats[j].conj().T.to(torch.complex128)
            tr = min(1.0, float(torch.trace(W).abs().item()) / float(N))
            return math.sqrt(max(0.0, 2.0 - 2.0 * tr))

        d2_m2 = min_nz(P_all.reshape(K2, N * N), P_all)
        P2 = torch.bmm(P_all[torch.randint(0, K2, (mim_sz,), device=device)],
                       P_all[torch.randint(0, K2, (mim_sz,), device=device)])
        d2_m4 = min_nz(P2.reshape(mim_sz, N * N), P2)
        P3_m = torch.bmm(P2, P_all[torch.randint(0, K2, (mim_sz,), device=device)])
        d2_m6 = min_nz(P3_m.reshape(mim_sz, N * N), P3_m)

        res[str(n)] = {"n": n, "N": N, "m2": d2_m2, "m4": d2_m4, "m6": d2_m6, "elapsed_s": round(time.time() - tn, 2)}
        print(f"  [d=3, n={n}, N={N:2d}] m=2:{d2_m2:.6f} | m=4:{d2_m4:.6f} | m=6(MIM):{d2_m6:.6f} ({time.time()-tn:.1f}s)", flush=True)

    print(f"[F4 DONE in {time.time()-t0:.1f}s]", flush=True)
    return res


def build_seeds_4q_6q() -> Tuple[List[np.ndarray], List[np.ndarray]]:
    I2 = np.eye(2, dtype=np.complex128)
    H2 = np.array([[1, 1], [1, -1]], dtype=np.complex128) / math.sqrt(2.0)
    T2 = np.array([[1, 0], [0, np.exp(1j * np.pi / 4)]], dtype=np.complex128)
    SWAP = np.array([[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]], dtype=np.complex128)

    # V_tiny = ctrl_0(SWAP H_1) * T_1 (3q, mu_3 = 3/4)
    V_tiny = np.zeros((8, 8), dtype=np.complex128)
    V_tiny[:4, :4] = np.eye(4)
    V_tiny[4:, 4:] = SWAP @ np.kron(H2, I2)
    V_tiny = V_tiny @ np.kron(np.kron(I2, T2), I2)

    # V_3q_new = ctrl_0((H_1 otimes H_2) SWAP) * (T_1 otimes T_2) (3q, mu_3 = 3/4 from #92)
    V_3q_new = np.zeros((8, 8), dtype=np.complex128)
    V_3q_new[:4, :4] = np.eye(4)
    V_3q_new[4:, 4:] = np.kron(H2, H2) @ SWAP
    V_3q_new = V_3q_new @ np.kron(I2, np.kron(T2, T2))

    seeds_4q = [np.kron(V_tiny, I2), np.kron(V_3q_new, I2)]

    # V^(3) in O(64) (6q, mu_3 = 3/4)
    H4 = np.kron(np.kron(H2, H2), np.kron(H2, H2))
    def qperm(perm):
        M = np.zeros((16, 16), dtype=np.complex128)
        for x in range(16):
            bits = [(x >> (3 - i)) & 1 for i in range(4)]
            nb = [bits[perm[i]] for i in range(4)]
            M[(nb[0] << 3) | (nb[1] << 2) | (nb[2] << 1) | nb[3], x] = 1.0
        return M
    Rev = qperm([3, 2, 1, 0])
    Cyc = qperm([1, 2, 3, 0])
    A = H4 @ Rev
    B = Cyc @ A
    V6 = np.zeros((64, 64), dtype=np.complex128)
    for i, blk in enumerate([np.eye(16), A, B, Cyc]):
        V6[16 * i : 16 * (i + 1), 16 * i : 16 * (i + 1)] = blk
    return seeds_4q, [V6]


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--smoke", action="store_true")
    args, _ = ap.parse_known_args()

    t_all = time.time()
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    print(f"DEVICE: {torch.cuda.get_device_name(0) if torch.cuda.is_available() else 'CPU'}", flush=True)

    seeds_4q, seeds_6q = build_seeds_4q_6q()
    out: Dict = {"device": str(device), "smoke": args.smoke}

    if args.smoke:
        out["F4_qutrit_sep"] = run_qutrit_separation_gpu([2], device, smoke=True)
        out["F1_U16"] = run_fp32_gpu_probe("F1: U(16) [SMOKE]", 2, 4, B=6, steps=8, sub_h=32, chunk_h=16,
                                           target_fracs=[0.80, 0.90], device=device, extra_seeds=seeds_4q[:1])
    else:
        # F4: Multi-qutrit P^(3),m separation n=2, 3, 4 (~10s on T4)
        out["F4_qutrit_sep"] = run_qutrit_separation_gpu([2, 3, 4], device, smoke=False)
        # F1: U(16) 4-qubit escape from 3/4 (seeded at V_tiny x I, V_3q_new x I, Haar) (~60s on T4)
        out["F1_U16_escape34"] = run_fp32_gpu_probe(
            "F1: U(16) 4q escape from 3/4", 2, 4, B=32, steps=160, sub_h=128, chunk_h=16,
            target_fracs=[0.78, 0.85, 0.90, 0.95], device=device, extra_seeds=seeds_4q, lr=0.015, seed=701,
        )
        # F3: U(27) 3-qutrit unconstrained search (~65s on T4)
        out["F3_U27_3qutrit"] = run_fp32_gpu_probe(
            "F3: U(27) 3-qutrit unconstrained", 3, 3, B=32, steps=150, sub_h=128, chunk_h=16,
            target_fracs=[0.45, 0.56, 0.67, 0.80], device=device, extra_seeds=None, lr=0.025, seed=703,
        )
        # F2: U(64) 6-qubit escape from V^(3) (mu_3=3/4) (~55s on T4)
        out["F2_U64_escapeV3"] = run_fp32_gpu_probe(
            "F2: U(64) 6q escape from V^(3)", 2, 6, B=8, steps=60, sub_h=64, chunk_h=4,
            target_fracs=[0.80, 0.88, 0.94], device=device, extra_seeds=seeds_6q, lr=0.01, seed=706,
        )

    out["total_elapsed_s"] = round(time.time() - t_all, 2)
    print("\n===FINAL_JSON_BEGIN===")
    print(json.dumps(out, indent=2))
    print("===FINAL_JSON_END===", flush=True)


if __name__ == "__main__":
    main()
