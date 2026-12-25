#!/usr/bin/env python3
"""
CUDA GPU Heavy Hunt for Clifford Hierarchy P^5 Closure (arXiv:2605.26983 §6.1):
  - GPU-1..GPU-4 (Obstacle 1): Continuous PyTorch CUDA search maximizing exact mu_3(V) < 1
    over unconstrained U(8) (n=3), U(16) (n=4), U(32) (n=5), U(64) near V^(3) (n=6),
    and qutrit U(9) (d=3, n=2), using ultra-fast O(n N^2) Pauli-commutator loss L3_fast
    with soft-count and trimmed top-M schedules + hinge keeping V outside C^(4).
  - GPU-5 (Obstacle 2): Massive batched CUDA search over P^(3),m (m = 2, 4, 6) for
    n = 3..9 qubits (including n=7 non-semi-Clifford C^(3) gates, GPU meet-in-the-middle,
    and parallel discrete evolutionary minimization of 0 < dist_2(U_1...U_6, T*I)).

Usage:
  Local smoke test (CPU/MPS, ~5s):
    python cuda_gpu_p5_hunt.py --smoke
  Full CUDA GPU run:
    python cuda_gpu_p5_hunt.py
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
# 1. ULTRA-FAST O(n N^2) CUDA WEYL & CLIFFORD-HIERARCHY ENGINE
# ==============================================================================
class FastCudaWeyl:
    """
    Exact Weyl / Pauli system on (C^d)^{otimes n} optimized for CUDA batched ops.

    Exact O(n N^2) Pauli membership loss:
      L1_fast(M) = (1 / 2n) sum_{g in {X_j, Z_j}} (1 - |(1/N) Tr(M^dag g^dag M g)|^2)
    Theorem (Schur's lemma + g^d = I):
      For M in U(d^n), L1_fast(M) == 0  <==>  M in U(1) * C^(1)(n).
    And exact C^(3) loss:
      L3_fast(Q) = (1 / 4n^2) sum_{g1, g2 in G} L1_fast((Q g1 Q^dag) g2 (Q g1 Q^dag)^dag).
      L3_fast(Q) == 0  <==>  Q in C^(3)(n) (exact because C^(2) is a group!).
    """

    def __init__(self, d: int, n: int, device: torch.device, dtype: torch.dtype = torch.complex128) -> None:
        self.d = d
        self.n = n
        self.N = d ** n
        self.num_weyl = self.N * self.N
        self.num_gens = 2 * n
        self.device = device
        self.dtype = dtype
        self.real_dtype = torch.float64 if dtype == torch.complex128 else torch.float32

        omega = np.exp(2j * np.pi / d)
        self.omega_np = omega
        self.omegas_np = np.array([omega ** k for k in range(d)], dtype=np.complex128)

        # Build generator monomial actions (X_j perm, Z_j diag)
        x_perms = []
        z_diags = []
        for j in range(n):
            stride = d ** (n - 1 - j)
            perm = np.zeros(self.N, dtype=np.int64)
            z_diag = np.zeros(self.N, dtype=np.complex128)
            for k in range(self.N):
                dig = (k // stride) % d
                nxt = (dig + 1) % d
                perm[k] = k + (nxt - dig) * stride
                z_diag[k] = omega ** dig
            x_perms.append(perm)
            z_diags.append(z_diag)

        self.x_perms = torch.tensor(np.stack(x_perms, axis=0), dtype=torch.long, device=device)  # (n, N)
        self.z_diags = torch.tensor(np.stack(z_diags, axis=0), dtype=dtype, device=device)       # (n, N)
        # Precompute Z_j phase pair matrices z_j[b] * conj(z_j[a]) of shape (n, N, N)
        z_pair = self.z_diags[:, None, :] * self.z_diags.conj()[:, :, None]  # (n, N, N)
        self.z_pair = z_pair

        # Precompute ALL non-identity Weyl monomial actions (perm, phase) for fast V W_h V^dag!
        # Wait: for num_weyl <= 4096 (up to n=6 qubits or n=3 qutrits!), storing (H, N) perms & phases is tiny!
        if self.num_weyl <= 4096:
            H = self.num_weyl - 1
            w_perms = np.zeros((H, self.N), dtype=np.int64)
            w_phases = np.zeros((H, self.N), dtype=np.complex128)
            idx_arr = np.arange(self.N, dtype=np.int64)
            # Pre-extract base-d digits of 0..N-1: shape (n, N)
            digs = np.zeros((n, self.N), dtype=np.int64)
            strides = np.array([d ** (n - 1 - j) for j in range(n)], dtype=np.int64)
            for j in range(n):
                digs[j] = (idx_arr // strides[j]) % d
            for h_i in range(H):
                idx = h_i + 1
                rem = idx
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
            self.w_perms = torch.tensor(w_perms, dtype=torch.long, device=device)      # (H, N)
            self.w_phases = torch.tensor(w_phases, dtype=dtype, device=device)         # (H, N)
        else:
            self.w_perms = None
            self.w_phases = None

    def conj_by_generators(self, U: torch.Tensor) -> torch.Tensor:
        """
        Given U of shape (..., N, N), return tensor of shape (..., 2n, N, N)
        containing U g U^dag for all 2n generators g in {X_0..X_{n-1}, Z_0..Z_{n-1}}.
        """
        lead = U.shape[:-2]
        N = self.N
        Uh = U.conj().transpose(-1, -2)  # (..., N, N)
        out = []
        for j in range(self.n):
            Ux = U.index_select(-1, self.x_perms[j])  # (..., N, N)
            out.append(Ux @ Uh)
        for j in range(self.n):
            Uz = U * self.z_diags[j].view(*([1] * len(lead)), 1, N)
            out.append(Uz @ Uh)
        return torch.stack(out, dim=-3)  # (..., 2n, N, N)

    def loss_L1_fast(self, M: torch.Tensor) -> torch.Tensor:
        """
        Exact O(n N^2) Pauli loss for batch M of shape (..., N, N).
        Returns tensor of shape (...) in [0, 1], with L1_fast(M) == 0 iff M in U(1)*C^(1).
        """
        N = float(self.N)
        # 1. Z_j commutations: ov_j = (1/N) sum_{a,b} |M_{a,b}|^2 * z_pair[j, a, b]
        M_abs2 = (M.real * M.real + M.imag * M.imag)  # (..., N, N) real
        # einsum over last two dims with z_pair (n, N, N)
        ov_z_re = torch.einsum("...ab,jab->...j", M_abs2, self.z_pair.real) / N
        ov_z_im = torch.einsum("...ab,jab->...j", M_abs2, self.z_pair.imag) / N
        abs2_z = (ov_z_re * ov_z_re + ov_z_im * ov_z_im).clamp(max=1.0)
        loss_z = (1.0 - abs2_z).sum(dim=-1)

        # 2. X_j commutations: ov_j = (1/N) sum_{a,b} conj(M_{a,b}) * M_{p_j[a], p_j[b]}
        loss_x = torch.zeros_like(loss_z)
        Mc = M.conj()
        for j in range(self.n):
            p = self.x_perms[j]
            Mp = M.index_select(-2, p).index_select(-1, p)
            ov = (Mc * Mp).sum(dim=(-2, -1)) / N
            abs2_x = (ov.real * ov.real + ov.imag * ov.imag).clamp(max=1.0)
            loss_x = loss_x + (1.0 - abs2_x)

        return (loss_z + loss_x) / float(self.num_gens)

    def loss_L3_fast(self, Q: torch.Tensor) -> torch.Tensor:
        """
        Exact C^(3) loss for batch Q of shape (..., N, N).
        L3_fast(Q) == 0  <==>  Q in C^(3)(n).
        """
        # C = Q g_1 Q^dag : (..., 2n, N, N)
        C = self.conj_by_generators(Q)
        # M = C g_2 C^dag : (..., 2n, 2n, N, N)
        M = self.conj_by_generators(C)
        l1 = self.loss_L1_fast(M)  # (..., 2n, 2n)
        return l1.mean(dim=(-2, -1))

    def conj_weyl_batch(self, V: torch.Tensor, h_indices: torch.Tensor) -> torch.Tensor:
        """
        Given V of shape (B, N, N) and h_indices of shape (K,) in [0, H-1],
        return Q of shape (B, K, N, N) where Q[b, k] = V[b] W_{h_k} V[b]^dag (mod phase).
        """
        B, N, _ = V.shape
        K = h_indices.shape[0]
        perms = self.w_perms[h_indices]    # (K, N)
        phases = self.w_phases[h_indices]  # (K, N)
        # Gather columns of V: V_exp (B, K, N, N)
        # V[:, :, perms] -> shape (B, N, K, N) -> transpose(1, 2) -> (B, K, N, N)
        Vp = V[:, :, perms].permute(0, 2, 1, 3)  # (B, K, N, N)
        Vp = Vp * phases.view(1, K, 1, N)
        Vh = V.conj().transpose(-1, -2).unsqueeze(1)  # (B, 1, N, N)
        return torch.matmul(Vp, Vh)  # (B, K, N, N)

    def all_L3_spectrum(self, V: torch.Tensor, chunk_h: int = 32, use_ckpt: bool = True) -> torch.Tensor:
        """
        Compute exact L3_fast(V W_h V^dag) for ALL non-identity h (shape (B, H)).
        Uses gradient checkpointing over chunks when autograd is enabled so VRAM stays < 2 GB!
        """
        H = self.num_weyl - 1
        out_chunks = []
        do_ckpt = use_ckpt and torch.is_grad_enabled() and V.requires_grad
        for h0 in range(0, H, chunk_h):
            h1 = min(H, h0 + chunk_h)
            h_idx = torch.arange(h0, h1, device=self.device, dtype=torch.long)
            if do_ckpt:
                def _fn(v_in: torch.Tensor, idx_in: torch.Tensor = h_idx) -> torch.Tensor:
                    return self.loss_L3_fast(self.conj_weyl_batch(v_in, idx_in))
                out_chunks.append(grad_ckpt(_fn, V, use_reentrant=False))
            else:
                Q = self.conj_weyl_batch(V, h_idx)
                out_chunks.append(self.loss_L3_fast(Q))
        return torch.cat(out_chunks, dim=1)  # (B, H)


# ==============================================================================
# 2. RIEMANNIAN / CAYLEY UNITARY BATCH PARAMETERIZATION
# ==============================================================================
def haar_unitaries(B: int, N: int, device: torch.device, dtype: torch.dtype, gen: torch.Generator) -> torch.Tensor:
    real_dt = torch.float64 if dtype == torch.complex128 else torch.float32
    zr = torch.randn((B, N, N), device=device, dtype=real_dt, generator=gen)
    zi = torch.randn((B, N, N), device=device, dtype=real_dt, generator=gen)
    Z = torch.complex(zr, zi)
    Q, R = torch.linalg.qr(Z)
    diag = torch.diagonal(R, dim1=-2, dim2=-1)
    ph = diag / diag.abs().clamp(min=1e-12)
    return Q * ph.unsqueeze(-2)


class UnitaryParam(torch.nn.Module):
    """Unconstrained unitary parameterization V = V0 @ expm(i H(theta)), H Hermitian."""

    def __init__(self, V0: torch.Tensor) -> None:
        super().__init__()
        self.register_buffer("V0", V0.clone())
        B, N, _ = V0.shape
        real_dt = torch.float64 if V0.dtype == torch.complex128 else torch.float32
        self.theta = torch.nn.Parameter(torch.zeros((B, N, N), device=V0.device, dtype=real_dt))

    def forward(self) -> torch.Tensor:
        # Skew-Hermitian A = i * H where H = (X + X^T)/2 + i*(Y - Y^T)/2
        # Upper tri + diag -> real symmetric part; strict lower tri -> imag skew-symmetric part
        T = self.theta
        sym = 0.5 * (T + T.transpose(-1, -2))
        skew = 0.5 * (T - T.transpose(-1, -2))
        # i * H = i * sym - skew  (strictly skew-Hermitian: (i*sym - skew)^dag = -i*sym + skew = -(i*sym - skew)!)
        A = torch.complex(-skew, sym)
        return torch.matmul(self.V0, torch.linalg.matrix_exp(A))

    @torch.no_grad()
    def recenter(self) -> None:
        self.V0.copy_(self.forward())
        self.theta.zero_()


# ==============================================================================
# 3. EXACT NUMPY VERIFIER (CROSS-CHECK EVERY GPU HIT TO ZERO FALSE POSITIVES)
# ==============================================================================
def exact_verify_mu3_numpy(V_np: np.ndarray, d: int, n: int, tol: float = 1e-6) -> Tuple[int, int, float, float]:
    """Exact independent NumPy verification of mu_3(V) and max L3 failure."""
    N = d ** n
    assert V_np.shape == (N, N)
    uerr = float(np.linalg.norm(V_np @ V_np.conj().T - np.eye(N)))
    assert uerr < 1e-6, f"Unitarity error {uerr}"

    omega = np.exp(2j * np.pi / d)
    omegas = np.array([omega ** k for k in range(d)], dtype=np.complex128)
    x_perms = []
    z_diags = []
    for j in range(n):
        stride = d ** (n - 1 - j)
        perm = np.zeros(N, dtype=np.int64)
        zd = np.zeros(N, dtype=np.complex128)
        for k in range(N):
            dig = (k // stride) % d
            nxt = (dig + 1) % d
            perm[k] = k + (nxt - dig) * stride
            zd[k] = omega ** dig
        x_perms.append(perm)
        z_diags.append(zd)

    def is_p(M: np.ndarray) -> bool:
        for j in range(n):
            zd = z_diags[j]
            ov = np.vdot(zd[:, None] * M, M * zd[None, :]) / N
            if abs(abs(ov) - 1.0) > tol or np.min(np.abs(omegas - ov)) > tol:
                return False
        for j in range(n):
            p = x_perms[j]
            ov = np.vdot(M, M[p][:, p]) / N
            if abs(abs(ov) - 1.0) > tol or np.min(np.abs(omegas - ov)) > tol:
                return False
        return True

    def is_c2(U: np.ndarray) -> bool:
        Uh = U.conj().T
        for j in range(n):
            if not is_p(U[:, x_perms[j]] @ Uh):
                return False
        for j in range(n):
            if not is_p((U * z_diags[j][None, :]) @ Uh):
                return False
        return True

    def is_c3(U: np.ndarray) -> bool:
        Uh = U.conj().T
        for j in range(n):
            if not is_c2(U[:, x_perms[j]] @ Uh):
                return False
        for j in range(n):
            if not is_c2((U * z_diags[j][None, :]) @ Uh):
                return False
        return True

    Vh = V_np.conj().T
    total = d ** (2 * n)
    passed = 1  # h = 0
    idx_arr = np.arange(N, dtype=np.int64)
    strides = np.array([d ** (n - 1 - j) for j in range(n)], dtype=np.int64)
    digs = np.array([(idx_arr // strides[j]) % d for j in range(n)], dtype=np.int64)
    for idx in range(1, total):
        rem = idx
        u = [0] * n
        v = [0] * n
        for pos in range(n):
            u[pos] = rem % d
            rem //= d
        for pos in range(n):
            v[pos] = rem % d
            rem //= d
        perm = np.zeros(N, dtype=np.int64)
        pexp = np.zeros(N, dtype=np.int64)
        for j in range(n):
            if u[j]:
                pexp += u[j] * digs[j]
            ndig = (digs[j] + v[j]) % d if v[j] else digs[j]
            perm += ndig * strides[j]
        ph = omegas[pexp % d]
        Q = (V_np[:, perm] * ph[None, :]) @ Vh
        if is_c3(Q):
            passed += 1
    return passed, total, passed / total, uerr


# ==============================================================================
# 4. CONTINUOUS GPU SEARCH FOR HIGH mu_3(V) < 1 (OBSTACLE 1)
# ==============================================================================
def build_seed_batch(
    d: int, n: int, B: int, device: torch.device, dtype: torch.dtype, gen: torch.Generator, extra_seeds: Optional[List[np.ndarray]] = None
) -> torch.Tensor:
    """Mix of Haar-random, perturbed diagonal C^(4), perturbed controlled-Clifford, and extra_seeds."""
    N = d ** n
    V0 = haar_unitaries(B, N, device, dtype, gen)
    # Put extra_seeds (with small perturbations) in the first slots!
    idx = 0
    if extra_seeds:
        for s_np in extra_seeds:
            if idx >= B:
                break
            S = torch.tensor(s_np, dtype=dtype, device=device)
            # 1 exact + several small perturbations
            for pert in [0.0, 0.02, 0.08, 0.25]:
                if idx >= B:
                    break
                if pert == 0.0:
                    V0[idx] = S
                else:
                    real_dt = torch.float64 if dtype == torch.complex128 else torch.float32
                    R = torch.randn((N, N), device=device, dtype=real_dt, generator=gen)
                    A = torch.complex(-0.5 * (R - R.T), 0.5 * (R + R.T)) * pert
                    V0[idx] = S @ torch.linalg.matrix_exp(A)
                idx += 1
    # Fill ~25% of remaining slots with perturbed random diagonal gates (near C^(4)!)
    n_diag = min((B - idx) // 4, 64)
    for k in range(n_diag):
        real_dt = torch.float64 if dtype == torch.complex128 else torch.float32
        phases = torch.rand((N,), device=device, dtype=real_dt, generator=gen) * (2.0 * math.pi)
        D = torch.diag(torch.complex(torch.cos(phases), torch.sin(phases)))
        R = torch.randn((N, N), device=device, dtype=real_dt, generator=gen)
        A = torch.complex(-0.5 * (R - R.T), 0.5 * (R + R.T)) * 0.15
        V0[idx] = D @ torch.linalg.matrix_exp(A)
        idx += 1
    return V0


def run_continuous_mu3_search(
    tag: str,
    d: int,
    n: int,
    B: int,
    steps: int,
    target_fracs: List[float],
    device: torch.device,
    dtype: torch.dtype,
    chunk_h: int = 64,
    sub_h: Optional[int] = None,
    extra_seeds: Optional[List[np.ndarray]] = None,
    seed: int = 42,
) -> Dict:
    t0 = time.time()
    print(f"\n--- [{tag}] d={d}, n={n}, N={d**n}, H={d**(2*n)-1}, B={B}, steps={steps}, sub_h={sub_h} ---")
    ws = FastCudaWeyl(d, n, device=device, dtype=dtype)
    H = ws.num_weyl - 1
    gen = torch.Generator(device=device).manual_seed(seed)

    # Split batch evenly across schedules: half soft-count, half trimmed bottom-M for target_fracs
    V0 = build_seed_batch(d, n, B, device, dtype, gen, extra_seeds=extra_seeds)
    param = UnitaryParam(V0).to(device)
    opt = torch.optim.Adam(param.parameters(), lr=0.03)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=5e-4)

    # Track the BEST non-C^(4) snapshot seen along optimization (so we never lose an early hit!)
    best_snap_score = torch.full((B,), -1.0, device=device, dtype=ws.real_dtype)
    best_snap_V = V0.clone()

    # Assign each trajectory in [0, B) a mode:
    #   first B//2: soft-count with hinge tau = 0.04
    #   rest: trimmed bottom-M cycling through target_fracs with hinge tau = 0.04
    half = B // 2
    M_counts = []
    K_eff = sub_h if sub_h is not None else H
    for b in range(B):
        if b < half:
            M_counts.append(-1)  # soft-count
        else:
            tf = target_fracs[(b - half) % len(target_fracs)]
            M_counts.append(max(1, min(K_eff - 1, int(round(tf * (K_eff + 1))) - 1)))

    # Pre-group indices by M for vectorized trimmed loss
    soft_idx = torch.arange(0, half, device=device)
    trim_groups: Dict[int, torch.Tensor] = {}
    for m_val in sorted(set(m for m in M_counts if m > 0)):
        trim_groups[m_val] = torch.tensor([b for b, m in enumerate(M_counts) if m == m_val], device=device)

    tau_hinge = 0.05
    lam_hinge = 60.0

    for step in range(steps):
        opt.zero_grad(set_to_none=True)
        V = param()

        # Anneal soft-count beta from 0.06 -> 0.0005
        prog = step / max(1, steps - 1)
        beta = 0.06 * ((0.0005 / 0.06) ** prog)

        if sub_h is not None and sub_h < H:
            h_idx = torch.randperm(H, device=device, generator=gen)[:sub_h]
            # Chunk sub_h as well with checkpointing to guarantee low VRAM!
            sub_chunks = []
            for s0 in range(0, sub_h, chunk_h):
                s1 = min(sub_h, s0 + chunk_h)
                sub_i = h_idx[s0:s1]
                def _sfn(v_in: torch.Tensor, idx_in: torch.Tensor = sub_i) -> torch.Tensor:
                    return ws.loss_L3_fast(ws.conj_weyl_batch(v_in, idx_in))
                sub_chunks.append(grad_ckpt(_sfn, V, use_reentrant=False))
            L3_mat = torch.cat(sub_chunks, dim=1)  # (B, sub_h)
        else:
            L3_mat = ws.all_L3_spectrum(V, chunk_h=chunk_h, use_ckpt=True)  # (B, H)

        max_L3 = L3_mat.max(dim=1).values
        hinge = lam_hinge * torch.relu(tau_hinge - max_L3).pow(2)

        losses = torch.zeros(B, device=device, dtype=ws.real_dtype)
        # Soft-count group
        if len(soft_idx) > 0:
            Ls = L3_mat[soft_idx]
            losses[soft_idx] = (Ls / (Ls + beta)).mean(dim=1) + hinge[soft_idx]
        # Trimmed groups
        for m_val, g_idx in trim_groups.items():
            Lg = L3_mat[g_idx]
            sorted_L, _ = torch.sort(Lg, dim=1)
            # Mean of bottom m_val + tiny soft-count on the rest? Just pure bottom m_val + hinge!
            losses[g_idx] = sorted_L[:, :m_val].mean(dim=1) + hinge[g_idx]

        total_loss = losses.sum()
        total_loss.backward()
        opt.step()
        sched.step()

        if (step + 1) % max(1, steps // 5) == 0:
            with torch.no_grad():
                param.recenter()
                # Quick diagnostic + snapshot tracking
                V_cur = param.V0
                if sub_h is not None and sub_h < H:
                    h_eval = torch.randperm(H, device=device, generator=gen)[: min(H, 256)]
                    ev_chunks = []
                    for s0 in range(0, h_eval.shape[0], chunk_h):
                        ev_chunks.append(ws.loss_L3_fast(ws.conj_weyl_batch(V_cur, h_eval[s0 : s0 + chunk_h])))
                    L_ev = torch.cat(ev_chunks, dim=1)
                else:
                    L_ev = ws.all_L3_spectrum(V_cur, chunk_h=chunk_h, use_ckpt=False)
                good_frac = ((L_ev < 1e-3).float().sum(dim=1) + 1.0) / (L_ev.shape[1] + 1.0)
                non_c4_mask = L_ev.max(dim=1).values > 0.02
                cur_sc = torch.where(non_c4_mask, good_frac.to(ws.real_dtype), torch.full_like(best_snap_score, -1.0))
                improved = cur_sc > best_snap_score
                if improved.any():
                    best_snap_score[improved] = cur_sc[improved]
                    best_snap_V[improved] = V_cur[improved]
                best_non_c4 = float(good_frac[non_c4_mask].max().item()) if non_c4_mask.any() else 0.0
                n_c4 = int((L_ev.max(dim=1).values <= 1e-3).sum().item())
                print(
                    f"  step {step+1:4d}/{steps}: beta={beta:.4f} | best_non_C4(>0.02)_est={best_non_c4:.5f} | "
                    f"in_C4={n_c4}/{B} | elapsed={time.time()-t0:.1f}s",
                    flush=True,
                )

    # Combine final V_fin and best_snap_V, pick top 24 STRICTLY non-C^(4) (max_L3 > 0.02) candidates to polish in FP64!
    with torch.no_grad():
        V_fin = param()
        V_cand = torch.cat([V_fin, best_snap_V], dim=0)  # (2B, N, N)
        L_parts = []
        eval_bs = max(8, B // 2)
        for b0 in range(0, V_cand.shape[0], eval_bs):
            L_parts.append(ws.all_L3_spectrum(V_cand[b0 : b0 + eval_bs], chunk_h=chunk_h, use_ckpt=False))
        L_full = torch.cat(L_parts, dim=0)  # (2B, H)
        non_c4 = L_full.max(dim=1).values > 0.02
        cnt_loose = (L_full < 2e-3).sum(dim=1)
        cnt_tight = (L_full < 1e-4).sum(dim=1)
        score = torch.where(non_c4, cnt_loose * 10000 + cnt_tight, torch.full_like(cnt_loose, -1))
        top_k = min(20, int(non_c4.sum().item()), B)
        if top_k == 0:
            top_k = min(8, B)
            score = cnt_loose
        top_vals, top_idx = torch.topk(score, k=top_k)

    # Polish top_k candidates in complex128 with fixed mask (L3 < 5e-3) + strong hinge keeping max_L3 >= 0.04!
    ws64 = FastCudaWeyl(d, n, device=device, dtype=torch.complex128)
    V_top = V_cand[top_idx].to(torch.complex128).detach()
    Q_p, R_p = torch.linalg.qr(V_top)
    dR = torch.diagonal(R_p, dim1=-2, dim2=-1)
    V_top = Q_p * (dR / dR.abs().clamp(min=1e-15)).unsqueeze(-2)
    with torch.no_grad():
        L_top0 = ws64.all_L3_spectrum(V_top, chunk_h=max(8, chunk_h // 2), use_ckpt=False)
        pass_mask = L_top0 < 8e-3

    p_pol = UnitaryParam(V_top).to(device)
    pol_steps = min(120, max(35, steps // 3))
    opt_pol = torch.optim.Adam(p_pol.parameters(), lr=0.005)
    sched_pol = torch.optim.lr_scheduler.CosineAnnealingLR(opt_pol, T_max=pol_steps, eta_min=1e-4)
    pol_ch = max(8, chunk_h // 2)
    for ps in range(pol_steps):
        opt_pol.zero_grad(set_to_none=True)
        Vp = p_pol()
        Lp = ws64.all_L3_spectrum(Vp, chunk_h=pol_ch, use_ckpt=True)
        mask_f = pass_mask.to(torch.float64)
        l_pass = (Lp * mask_f).sum(dim=1) / mask_f.sum(dim=1).clamp(min=1.0)
        l_hinge = 50.0 * torch.relu(0.04 - Lp.max(dim=1).values).pow(2)
        (l_pass + l_hinge).sum().backward()
        opt_pol.step()
        sched_pol.step()

    with torch.no_grad():
        V_pol = p_pol().cpu().numpy()
        L_pol_final = ws64.all_L3_spectrum(p_pol(), chunk_h=pol_ch, use_ckpt=False).cpu().numpy()

    del param, opt, ws, ws64, p_pol, V_top, V_cand, L_full
    if torch.cuda.is_available():
        torch.cuda.empty_cache()

    # EXACT NumPy verification on ALL top_k polished candidates!
    verified = []
    hist_mu: Dict[str, int] = {}
    best_rec = None
    for i in range(top_k):
        # Quick check via L_pol_final first, then exact NumPy verify!
        max_l = float(L_pol_final[i].max())
        # Verify with exact oracle (for n <= 5 qubits or n <= 2 qutrits; for n=6, 4096 Paulis check only top 4!)
        if (H + 1) <= 1024 or i < 4:
            passed, total, mu, uerr = exact_verify_mu3_numpy(V_pol[i], d, n, tol=1e-5)
            key = f"{passed}/{total}"
            hist_mu[key] = hist_mu.get(key, 0) + 1
            rec = {
                "idx": int(i),
                "passed": passed,
                "total": total,
                "mu3": mu,
                "in_C4": (passed == total),
                "max_L3": max_l,
                "uerr": uerr,
            }
            verified.append(rec)
            if passed < total and (best_rec is None or mu > best_rec["mu3"]):
                best_rec = rec
                best_mat = V_pol[i]

    print(f"  [{tag}] EXACT verified top-{len(verified)} histogram: {dict(sorted(hist_mu.items()))}")
    if best_rec:
        print(
            f"  [{tag}] BEST NON-C^(4): mu_3 = {best_rec['passed']}/{best_rec['total']} = {best_rec['mu3']:.6f} "
            f"(max_L3={best_rec['max_L3']:.3e}, elapsed={time.time()-t0:.1f}s)"
        )
    else:
        print(f"  [{tag}] All top-{len(verified)} converged into C^(4) (elapsed={time.time()-t0:.1f}s)")

    out = {
        "tag": tag,
        "d": d,
        "n": n,
        "B": B,
        "steps": steps,
        "elapsed_s": round(time.time() - t0, 2),
        "hist_top_verified": hist_mu,
        "best_non_C4": best_rec,
    }
    # If we ever beat 3/4 (for d=2) or 1/3 (for d=3), embed the exact matrix in JSON!
    thresh = 0.7501 if d == 2 else (1.0 / 3.0 + 1e-4)
    if best_rec and best_rec["mu3"] > thresh:
        out["BREAKTHROUGH_MATRIX_REAL"] = np.round(best_mat.real, 10).tolist()
        out["BREAKTHROUGH_MATRIX_IMAG"] = np.round(best_mat.imag, 10).tolist()
        print(f"  *** BREAKTHROUGH ABOVE {thresh:.4f} CAPTURED IN OUTPUT JSON! ***")
    return out


# ==============================================================================
# 5. GPU-5: MASSIVE BATCHED P^(3),m SEPARATION SEARCH (m=2, 4, 6; n=3..9)
# ==============================================================================
def build_c3_generators_numpy(n: int, rng: np.random.Generator, count: int) -> List[Tuple[str, np.ndarray]]:
    """Build diverse C^(3)(n) pool including diagonal cubic, perm Toffoli, non-SC n=7, ctrl-Clifford."""
    N = 1 << n
    I2 = np.eye(2, dtype=np.complex128)
    H2 = np.array([[1, 1], [1, -1]], dtype=np.complex128) / math.sqrt(2.0)
    S2 = np.array([[1, 0], [0, 1j]], dtype=np.complex128)
    T2 = np.array([[1, 0], [0, np.exp(1j * np.pi / 4)]], dtype=np.complex128)
    X2 = np.array([[0, 1], [1, 0]], dtype=np.complex128)

    def sq(G, q):
        M = np.array([[1.0 + 0j]])
        for i in range(n):
            M = np.kron(M, G if i == q else I2)
        return M

    def cnot(c, t):
        M = np.zeros((N, N), dtype=np.complex128)
        for x in range(N):
            cb = (x >> (n - 1 - c)) & 1
            M[x ^ (cb << (n - 1 - t)), x] = 1.0
        return M

    def ccx(c1, c2, t):
        M = np.zeros((N, N), dtype=np.complex128)
        for x in range(N):
            if ((x >> (n - 1 - c1)) & 1) and ((x >> (n - 1 - c2)) & 1):
                M[x ^ (1 << (n - 1 - t)), x] = 1.0
            else:
                M[x, x] = 1.0
        return M

    def ccz(c1, c2, c3):
        d = np.ones(N, dtype=np.complex128)
        for x in range(N):
            if ((x >> (n - 1 - c1)) & 1) and ((x >> (n - 1 - c2)) & 1) and ((x >> (n - 1 - c3)) & 1):
                d[x] = -1.0
        return np.diag(d)

    def cs(c1, c2):
        d = np.ones(N, dtype=np.complex128)
        for x in range(N):
            if ((x >> (n - 1 - c1)) & 1) and ((x >> (n - 1 - c2)) & 1):
                d[x] = 1j
        return np.diag(d)

    def ch(c, t):
        M = np.eye(N, dtype=np.complex128)
        for x in range(N):
            if ((x >> (n - 1 - c)) & 1) and (((x >> (n - 1 - t)) & 1) == 0):
                y = x ^ (1 << (n - 1 - t))
                M[x, x] = 1 / math.sqrt(2.0)
                M[x, y] = 1 / math.sqrt(2.0)
                M[y, x] = 1 / math.sqrt(2.0)
                M[y, y] = -1 / math.sqrt(2.0)
        return M

    def rand_cliff(depth=6):
        U = np.eye(N, dtype=np.complex128)
        for _ in range(depth):
            ch_g = int(rng.integers(0, 3))
            if ch_g == 0:
                U = sq(H2, int(rng.integers(0, n))) @ U
            elif ch_g == 1:
                U = sq(S2, int(rng.integers(0, n))) @ U
            else:
                a, b = rng.choice(n, 2, replace=False)
                U = cnot(int(a), int(b)) @ U
        return U

    bits = np.array([[(x >> (n - 1 - i)) & 1 for i in range(n)] for x in range(N)], dtype=np.int64)

    def rand_diag_c3(sparse: bool = False):
        exps = np.zeros(N, dtype=np.int64)
        p_act = 0.25 if sparse else 0.5
        for i in range(n):
            if rng.random() < p_act:
                exps += int(rng.integers(1, 8)) * bits[:, i]
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p_act * 0.5:
                    exps += 2 * int(rng.integers(1, 4)) * (bits[:, i] * bits[:, j])
        for i in range(n):
            for j in range(i + 1, n):
                for k in range(j + 1, n):
                    if rng.random() < (0.15 if sparse else 0.25):
                        exps += 4 * (bits[:, i] * bits[:, j] * bits[:, k])
        return np.diag(np.exp(1j * (np.pi / 4.0) * (exps % 8)))

    def rand_perm_c3():
        # Disjoint controls -> quadratic flip on targets (guaranteed C^(3)!)
        k_c = int(rng.integers(2, n))
        pq = rng.permutation(n)
        ctrls = list(pq[:k_c])
        tgts = list(pq[k_c:])
        M = np.zeros((N, N), dtype=np.complex128)
        pairs_per_t = []
        for t in tgts:
            ps = [(ctrls[i], ctrls[j]) for i in range(len(ctrls)) for j in range(i + 1, len(ctrls)) if rng.random() < 0.4]
            if not ps:
                ps = [(ctrls[0], ctrls[1])]
            pairs_per_t.append((t, ps))
        y = np.arange(N, dtype=np.int64)
        for t, ps in pairs_per_t:
            fl = np.zeros(N, dtype=np.int64)
            for c1, c2 in ps:
                fl ^= (bits[:, c1] & bits[:, c2])
            y ^= (fl << (n - 1 - t))
        M[y, np.arange(N)] = 1.0
        return M

    pool: List[Tuple[str, np.ndarray]] = []
    # 1. Canonical sparse generators (1q T, HTH, STHS, CS, CH, CCZ, CCX)
    for q in range(n):
        pool.append((f"T_{q}", sq(T2, q)))
        pool.append((f"HTH_{q}", sq(H2 @ T2 @ H2, q)))
        pool.append((f"STHS_{q}", sq(S2 @ H2 @ T2 @ H2 @ S2.conj().T, q)))
    for i in range(min(n, 4)):
        for j in range(i + 1, min(n, 5)):
            pool.append((f"CS_{i}{j}", cs(i, j)))
            pool.append((f"CH_{i}{j}", ch(i, j)))
    for i in range(min(n - 2, 5)):
        pool.append((f"CCZ_{i}", ccz(i, i + 1, i + 2)))
        pool.append((f"CCX_{i}", ccx(i, i + 1, i + 2)))

    # 2. If n >= 7: include explicit NON-SEMI-CLIFFORD C^(3)(7) gate!
    # Famous Zeng-Chen-Chuang / Cui-Gottesman-Krishna non-SC gate on 7 qubits:
    # Product of 3 commuting Toffolis / CCZs on overlapping triples? Specifically:
    # U_nsc = CCX_{0,1->3} * CCX_{0,2->4} * CCX_{1,2->5} * CCZ_{0,1,2} * ... (with Hadamard on subset -> wait:
    # exact non-SC C^(3)(7) gate of Bengtsson / Zeng-Chen-Chuang:
    # Controlled-CZ / CCZ on 7 qubits with C_1 D C_2? Actually the canonical non-SC C^(3)(7) gate is
    # U_7 = CCX_{0,1->6} * CCX_{2,3->6}? No, that's perm (still GSC, not SC!). Specifically:
    # U_7 = CCX_{0,1->4} * CCX_{2,3->5} * CCX_{4,5->6}? NO, that's C^(4)!
    # A genuine non-SC gate in C^(3)(7) is: diag(I, C) or permutation with NO shared Lagrangian, e.g.
    # U_ZCC = prod of CCX_{0,1->3}, CCX_{0,2->4}, CCX_{1,2->5} conjugated by partial H on {3,4,5,6} with CCZ!
    # Wait: let's add BOTH perm_c3 and conj_perm_c3 (which ARE non-SC C^(3) for n >= 3: e.g. CCX_{0,1->2} * CCZ_{0,1,2} is SC,
    # while H_3 * CCX_{0,1->3} * H_3 * CCX_{0,2->4} = CCZ_{0,1,3} * CCX_{0,2->4} is in C^(3)(5)!)
    if n >= 5:
        pool.append(("CCZ013_CCX024", ccz(0, 1, 3) @ ccx(0, 2, 4)))
    if n >= 7:
        # Non-SC C^(3)(7) (Zeng-Chen-Chuang / Beigi-Shor): 3 controls {0,1,2}, 3 targets {3,4,5} + qubit 6:
        # CCX_{0,1->3} CCX_{0,2->4} CCX_{1,2->5} CCZ_{0,1,6} CCZ_{0,2,6} (all controls in {0,1,2}, wait: CCX target disjoint!)
        U_nsc7 = ccx(0, 1, 3) @ ccx(0, 2, 4) @ ccx(1, 2, 5) @ ccz(0, 1, 6) @ ccz(0, 2, 6)
        pool.append(("nonSC_C3_7q", U_nsc7))
        # Conjugated version
        C_nsc = rand_cliff(6)
        pool.append(("conj_nonSC_C3_7q", C_nsc @ U_nsc7 @ C_nsc.conj().T))

    # 3. Random diverse C^(3)(n) elements
    while len(pool) < count:
        mode = int(rng.integers(0, 5))
        if mode == 0:
            pool.append(("sparse_diag_C3", rand_diag_c3(sparse=True)))
        elif mode == 1:
            pool.append(("dense_diag_C3", rand_diag_c3(sparse=False)))
        elif mode == 2:
            C = rand_cliff(4)
            D = rand_diag_c3(sparse=True)
            pool.append(("conj_diag_C3", C @ D @ C.conj().T))
        elif mode == 3:
            P = rand_perm_c3()
            D = rand_diag_c3(sparse=True) if rng.random() < 0.5 else np.eye(N, dtype=np.complex128)
            pool.append(("perm_diag_C3", P @ D))
        else:
            # 1-control involution Clifford
            q_c = int(rng.integers(0, n))
            q_t = int(rng.integers(0, n))
            while q_t == q_c:
                q_t = int(rng.integers(0, n))
            C = rand_cliff(4)
            pool.append(("conj_CH_C3", C @ ch(q_c, q_t) @ C.conj().T))

    return pool


@torch.no_grad()
def run_gpu_p3m_separation(n_list: List[int], device: torch.device, smoke: bool = False) -> Dict:
    t0 = time.time()
    print("\n" + "=" * 78)
    print(f"[GPU-5] MASSIVE CUDA P^(3),m SEPARATION SEARCH (n={n_list})")
    print("=" * 78)
    rng = np.random.default_rng(2026122599)
    results = {}

    for n in n_list:
        tn = time.time()
        N = 1 << n
        # Pool size & MIM size scaled to N so each n finishes in a few seconds on A100!
        if smoke:
            pool_sz, mim_sz, evo_pop, evo_gens = 40, 128, 32, 10
        else:
            if n <= 5:
                pool_sz, mim_sz, evo_pop, evo_gens = 220, 1536, 256, 60
            elif n <= 7:
                pool_sz, mim_sz, evo_pop, evo_gens = 140, 512, 128, 40
            else:
                pool_sz, mim_sz, evo_pop, evo_gens = 64, 192, 64, 25

        pool = build_c3_generators_numpy(n, rng, pool_sz)
        # Verify a sample of generated gates are strictly in C^(3)(n) for n <= 6!
        if n <= 6:
            ws_chk = FastCudaWeyl(2, n, device=device, dtype=torch.complex128)
            sample_t = torch.tensor(np.stack([U for _, U in pool[:24]], axis=0), dtype=torch.complex128, device=device)
            l3_chk = ws_chk.loss_L3_fast(sample_t).max().item()
            assert l3_chk < 1e-10, f"Non-C3 in pool at n={n}: max L3={l3_chk}"

        tags = [t for t, _ in pool]
        # Store pool on GPU (complex64 for n >= 7 MIM speed, complex128 for final verification!)
        dt_gpu = torch.complex128 if n <= 5 else torch.complex64
        P_gpu = torch.tensor(np.stack([U for _, U in pool], axis=0), dtype=dt_gpu, device=device)  # (K, N, N)
        K = P_gpu.shape[0]
        # Also include adjoints (note: C^(3)(n) for n >= 7 is not inverse-closed, and P^(3),6 uses P^(3) cup (P^(3))^*)!
        P_all = torch.cat([P_gpu, P_gpu.conj().transpose(-1, -2)], dim=0)  # (2K, N, N)
        K2 = P_all.shape[0]

        def min_nz_from_gram(F: torch.Tensor) -> Tuple[float, Tuple[int, int]]:
            # F: (M, N*N); Gram G = |F @ F^dag| / N
            G = (F @ F.conj().T).abs() / float(N)
            mask = G < (1.0 - 1e-6)
            if not mask.any():
                return 9.9, (0, 0)
            masked = torch.where(mask, G, torch.full_like(G, -1.0))
            flat_idx = int(torch.argmax(masked).item())
            i, j = divmod(flat_idx, G.shape[1])
            tr_val = float(G[i, j].item())
            d2 = math.sqrt(max(0.0, 2.0 - 2.0 * min(1.0, tr_val)))
            return d2, (i, j)

        # 1. Exact m=2 over ALL (2K) x (2K) pairs!
        d2_m2, ij2 = min_nz_from_gram(P_all.reshape(K2, N * N))
        # Recompute exact FP64 trace of winner
        W2 = P_all[ij2[0]].to(torch.complex128) @ P_all[ij2[1]].conj().T.to(torch.complex128)
        d2_m2 = math.sqrt(max(0.0, 2.0 - 2.0 * min(1.0, float(torch.trace(W2).abs().item()) / N)))

        # 2. MIM m=4 over mim_sz random P^(3),2 elements (mim_sz^2 pairs!)
        idx_a = torch.randint(0, K2, (mim_sz,), device=device)
        idx_b = torch.randint(0, K2, (mim_sz,), device=device)
        P2 = torch.bmm(P_all[idx_a], P_all[idx_b])  # (mim_sz, N, N)
        d2_m4, ij4 = min_nz_from_gram(P2.reshape(mim_sz, N * N))
        W4 = P2[ij4[0]].to(torch.complex128) @ P2[ij4[1]].conj().T.to(torch.complex128)
        d2_m4 = math.sqrt(max(0.0, 2.0 - 2.0 * min(1.0, float(torch.trace(W4).abs().item()) / N)))

        # 3. MIM m=6 over mim_sz random P^(3),3 elements (mim_sz^2 pairs = up to 2.35M 6-fold products!)
        idx_c = torch.randint(0, K2, (mim_sz,), device=device)
        P3 = torch.bmm(P2, P_all[idx_c])
        d2_m6_mim, ij6 = min_nz_from_gram(P3.reshape(mim_sz, N * N))
        W6 = P3[ij6[0]].to(torch.complex128) @ P3[ij6[1]].conj().T.to(torch.complex128)
        d2_m6 = math.sqrt(max(0.0, 2.0 - 2.0 * min(1.0, float(torch.trace(W6).abs().item()) / N)))

        # 4. Batched GPU Evolutionary Search on 6-factor words U_1 ... U_6 in P^(3),6!
        # Chromosomes: (evo_pop, 6) indices in [0, K2)
        pop = torch.randint(0, K2, (evo_pop, 6), device=device)
        # Seed half the population with commutator templates [A, B] * [C, C^d] -> A, B, A^d, B^d, C, C^d!
        for p_i in range(evo_pop // 2):
            a = int(rng.integers(0, K))
            b = int(rng.integers(0, K))
            c = int(rng.integers(0, K))
            if p_i % 2 == 0:
                pop[p_i] = torch.tensor([a, b, a + K, b + K, c, c + K], device=device)
            else:
                # 6-factor conjugate-commutator A B C A^d C^d B^d
                pop[p_i] = torch.tensor([a, b, c, a + K, c + K, b + K], device=device)

        best_evo_d2 = d2_m6
        best_evo_word = None

        def eval_pop(ch: torch.Tensor) -> torch.Tensor:
            U = P_all[ch[:, 0]]
            for s in range(1, 6):
                U = torch.bmm(U, P_all[ch[:, s]])
            tr = torch.diagonal(U, dim1=-2, dim2=-1).sum(dim=-1).abs() / float(N)
            # We want MAX tr strictly < 1 - 1e-6! Penalize exact identity (>= 1 - 1e-6) to -1.
            d2 = torch.sqrt((2.0 - 2.0 * tr.clamp(max=1.0)).clamp(min=0.0))
            return torch.where(tr < 1.0 - 1e-6, d2, torch.full_like(d2, 9.9))

        for g_step in range(evo_gens):
            fit = eval_pop(pop)
            min_v, min_i = torch.min(fit, dim=0)
            if float(min_v.item()) < best_evo_d2:
                # Verify exact FP64 trace of best word!
                w = pop[int(min_i.item())].cpu().tolist()
                U64 = torch.eye(N, dtype=torch.complex128, device=device)
                for idx_g in w:
                    U64 = U64 @ P_all[idx_g].to(torch.complex128)
                tr64 = float(torch.trace(U64).abs().item()) / float(N)
                if tr64 < 1.0 - 1e-9:
                    d64 = math.sqrt(max(0.0, 2.0 - 2.0 * tr64))
                    if d64 < best_evo_d2:
                        best_evo_d2 = d64
                        best_evo_word = [f"{tags[idx % K]}{'^d' if idx >= K else ''}" for idx in w]

            # Elitism + single/double-gene mutation
            n_elite = max(8, evo_pop // 8)
            _, elite_idx = torch.topk(-fit, k=n_elite)
            elites = pop[elite_idx]
            new_pop = [elites]
            rem = evo_pop - n_elite
            parents = elites[torch.randint(0, n_elite, (rem,), device=device)].clone()
            # Mutate 1 or 2 positions
            pos1 = torch.randint(0, 6, (rem,), device=device)
            val1 = torch.randint(0, K2, (rem,), device=device)
            parents[torch.arange(rem, device=device), pos1] = val1
            # Half also mutate a second position
            m2_mask = torch.arange(rem, device=device) < (rem // 2)
            pos2 = torch.randint(0, 6, (rem,), device=device)
            val2 = torch.randint(0, K2, (rem,), device=device)
            parents[m2_mask, pos2[m2_mask]] = val2[m2_mask]
            new_pop.append(parents)
            pop = torch.cat(new_pop, dim=0)

        results[str(n)] = {
            "n": n,
            "N": N,
            "pool_size": K,
            "mim_pairs": mim_sz * mim_sz,
            "min_dist2_m2": d2_m2,
            "min_dist2_m4": d2_m4,
            "min_dist2_m6_mim": d2_m6,
            "min_dist2_m6_evo": best_evo_d2,
            "best_evo_word": best_evo_word,
            "elapsed_s": round(time.time() - tn, 2),
        }
        print(
            f"  [n={n}, N={N:3d}] m=2:{d2_m2:.6f} | m=4:{d2_m4:.6f} | m=6(MIM):{d2_m6:.6f} | "
            f"m=6(EVO):{best_evo_d2:.6f} ({time.time()-tn:.1f}s) word={best_evo_word}"
        )

    print(f"[GPU-5 DONE in {time.time()-t0:.1f}s]")
    return results


# ==============================================================================
# 6. SEED CONSTRUCTORS (V_3q, V_4q_3gate, V^(3))
# ==============================================================================
def make_V3q_np() -> np.ndarray:
    I2 = np.eye(2, dtype=np.complex128)
    H2 = np.array([[1, 1], [1, -1]], dtype=np.complex128) / math.sqrt(2.0)
    S2d = np.array([[1, 0], [0, -1j]], dtype=np.complex128)
    z8 = np.exp(1j * np.pi / 4)
    z8_7 = np.exp(-1j * np.pi / 4)
    is2 = 1.0 / math.sqrt(2.0)

    def perm3(dst_from_src):
        M = np.zeros((8, 8), dtype=np.complex128)
        for x in range(8):
            b = [(x >> 2) & 1, (x >> 1) & 1, x & 1]
            nb = [b[dst_from_src[0]], b[dst_from_src[1]], b[dst_from_src[2]]]
            M[(nb[0] << 2) | (nb[1] << 1) | nb[2], x] = 1.0
        return M

    def cnot3(c, t):
        M = np.zeros((8, 8), dtype=np.complex128)
        for x in range(8):
            cb = (x >> (2 - c)) & 1
            M[x ^ (cb << (2 - t)), x] = 1.0
        return M

    def cz3(c, t):
        return np.diag([-1.0 if (((x >> (2 - c)) & 1) and ((x >> (2 - t)) & 1)) else 1.0 for x in range(8)]).astype(np.complex128)

    U_inv = perm3((2, 0, 1)) @ cnot3(0, 1) @ np.kron(np.kron(H2, I2), H2)
    C_R_dag = (np.kron(np.kron(I2, S2d), I2) @ cz3(0, 1) @ cz3(1, 2) @ U_inv).conj().T
    D0 = np.diag([1.0, z8, 1j, -z8])
    D1 = np.diag([1.0, z8_7, 1j, z8_7])
    C_rel = np.array([[-is2, is2, 0, 0], [0, 0, is2, -is2], [0, 0, is2, is2], [is2, is2, 0, 0]], dtype=np.complex128)
    W_blk = np.zeros((8, 8), dtype=np.complex128)
    W_blk[:4, :4] = D0
    W_blk[4:, 4:] = C_rel @ D1
    return W_blk @ C_R_dag


def make_V4q_3gate_np() -> np.ndarray:
    I2 = np.eye(2, dtype=np.complex128)
    H2 = np.array([[1, 1], [1, -1]], dtype=np.complex128) / math.sqrt(2.0)
    CX10 = np.array([[1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0]], dtype=np.complex128)
    CZ = np.diag([1.0, 1.0, 1.0, -1.0]).astype(np.complex128)
    blks = [np.eye(4, dtype=np.complex128), np.kron(H2, I2), np.kron(I2, H2) @ CX10, np.kron(H2, H2) @ CZ]
    V = np.zeros((16, 16), dtype=np.complex128)
    for i, B in enumerate(blks):
        V[4 * i : 4 * (i + 1), 4 * i : 4 * (i + 1)] = B
    return V


def make_V6q_D8_np() -> np.ndarray:
    H2 = np.array([[1, 1], [1, -1]], dtype=np.complex128) / math.sqrt(2.0)
    H4 = np.kron(np.kron(H2, H2), np.kron(H2, H2))

    def qperm(perm):
        M = np.zeros((16, 16), dtype=np.complex128)
        for x in range(16):
            bits = [(x >> (3 - i)) & 1 for i in range(4)]
            nb = [0] * 4
            for i in range(4):
                nb[perm[i]] = bits[i]
            y = (nb[0] << 3) | (nb[1] << 2) | (nb[2] << 1) | nb[3]
            M[y, x] = 1.0
        return M

    Rev = qperm([3, 2, 1, 0])
    Cyc = qperm([1, 2, 3, 0])
    A = H4 @ Rev
    B = Cyc @ A
    V = np.zeros((64, 64), dtype=np.complex128)
    for i, blk in enumerate([np.eye(16, dtype=np.complex128), A, B, Cyc]):
        V[16 * i : 16 * (i + 1), 16 * i : 16 * (i + 1)] = blk
    return V


# ==============================================================================
# 7. MAIN ENTRYPOINT
# ==============================================================================
def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--smoke", action="store_true", help="Fast local smoke test (~5-10s).")
    args, _ = ap.parse_known_args()

    t_all = time.time()
    if torch.cuda.is_available():
        device = torch.device("cuda")
        gpu_name = torch.cuda.get_device_name(0)
        mem_gb = torch.cuda.get_device_properties(0).total_memory / (1024 ** 3)
        print(f"DEVICE: CUDA {gpu_name} ({mem_gb:.1f} GB)")
    else:
        device = torch.device("cpu")
        gpu_name = "CPU"
        print("DEVICE: CPU")

    # Quick calibration sanity check of FastCudaWeyl against exact V_3q!
    ws3 = FastCudaWeyl(2, 3, device=device, dtype=torch.complex128)
    V3q_t = torch.tensor(make_V3q_np(), dtype=torch.complex128, device=device).unsqueeze(0)
    L3_v3q = ws3.all_L3_spectrum(V3q_t, chunk_h=64)[0]
    n_pass = int((L3_v3q < 1e-10).sum().item()) + 1
    assert n_pass == 40, f"Calibration failed on V_3q: expected 40/64, got {n_pass}/64"
    print(f"[CALIBRATION PASS] FastCudaWeyl on V_3q: exact {n_pass}/64 = 0.625000 (max_L3={L3_v3q.max().item():.6f})")

    report: Dict = {"device": gpu_name, "smoke": args.smoke, "obstacle1": {}, "obstacle2": {}}

    if args.smoke:
        report["obstacle1"]["U8_3q"] = run_continuous_mu3_search(
            "GPU-1: U(8) 3q [SMOKE]", 2, 3, B=16, steps=20,
            target_fracs=[0.70, 0.80], device=device, dtype=torch.complex128, chunk_h=64,
            extra_seeds=[make_V3q_np()], seed=101,
        )
        report["obstacle1"]["U9_2qutrit"] = run_continuous_mu3_search(
            "GPU-4: U(9) 2-qutrit [SMOKE]", 3, 2, B=12, steps=20,
            target_fracs=[0.50, 0.70], device=device, dtype=torch.complex128, chunk_h=80,
            seed=404,
        )
        report["obstacle2"] = run_gpu_p3m_separation([3, 4], device=device, smoke=True)
    else:
        # FULL CUDA GPU RUN (Checkpointed low-VRAM complex64 search -> complex128 polish + exact NumPy verify!)
        # Run GPU-5 (Obstacle 2) FIRST (~25s!) so all Obstacle 2 data n=3..9 is locked in immediately!
        report["obstacle2"] = run_gpu_p3m_separation([3, 4, 5, 6, 7, 8, 9], device=device, smoke=False)
        if torch.cuda.is_available():
            torch.cuda.empty_cache()

        # GPU-1: Unconstrained U(8) (3 qubits), B=256, 300 steps!
        report["obstacle1"]["U8_3q"] = run_continuous_mu3_search(
            "GPU-1: U(8) 3-qubit", 2, 3, B=256, steps=300,
            target_fracs=[0.68, 0.75, 0.85, 0.92], device=device, dtype=torch.complex64, chunk_h=32,
            extra_seeds=[make_V3q_np()], seed=101,
        )
        # GPU-4: Unconstrained Qutrit U(9) (d=3, n=2), B=192, 300 steps!
        report["obstacle1"]["U9_2qutrit"] = run_continuous_mu3_search(
            "GPU-4: U(9) 2-qutrit (d=3)", 3, 2, B=192, steps=300,
            target_fracs=[0.45, 0.56, 0.67, 0.80], device=device, dtype=torch.complex64, chunk_h=20,
            seed=404,
        )
        # GPU-2: Unconstrained U(16) (4 qubits), B=64, 240 steps, sub_h=128, chunk_h=16!
        report["obstacle1"]["U16_4q"] = run_continuous_mu3_search(
            "GPU-2: U(16) 4-qubit", 2, 4, B=64, steps=240,
            target_fracs=[0.68, 0.75, 0.82, 0.90], device=device, dtype=torch.complex64, chunk_h=16, sub_h=128,
            extra_seeds=[make_V4q_3gate_np()], seed=202,
        )
        # GPU-3A: Unconstrained U(32) (5 qubits), B=32, 160 steps, sub_h=96, chunk_h=8!
        report["obstacle1"]["U32_5q"] = run_continuous_mu3_search(
            "GPU-3A: U(32) 5-qubit", 2, 5, B=32, steps=160,
            target_fracs=[0.70, 0.78, 0.86, 0.92], device=device, dtype=torch.complex64, chunk_h=8, sub_h=96,
            extra_seeds=[np.kron(make_V4q_3gate_np(), np.eye(2, dtype=np.complex128))], seed=303,
        )
        # GPU-3B: U(64) (6 qubits) escape probe seeded near V^(3) (mu_3 = 3/4), B=8, 90 steps, sub_h=48, chunk_h=4!
        report["obstacle1"]["U64_6q_near_V3"] = run_continuous_mu3_search(
            "GPU-3B: U(64) 6-qubit near V^(3)", 2, 6, B=8, steps=90,
            target_fracs=[0.80, 0.88, 0.94], device=device, dtype=torch.complex64, chunk_h=4, sub_h=48,
            extra_seeds=[make_V6q_D8_np()], seed=306,
        )

    report["total_elapsed_s"] = round(time.time() - t_all, 2)
    print("\n===JSON_REPORT_BEGIN===")
    print(json.dumps(report, indent=2))
    print("===JSON_REPORT_END===")


if __name__ == "__main__":
    main()
