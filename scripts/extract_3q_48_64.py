#!/usr/bin/env python3
"""
Extract and completely dissect the GPU-discovered 3-qubit U(8) unitary achieving
mu_3(V) = 48/64 = 3/4 (found by Tesla T4 GPU-1 with 10/20 top hits at 48/64!).
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np
import torch

from cuda_gpu_p5_hunt import (
    FastCudaWeyl,
    UnitaryParam,
    build_seed_batch,
    exact_verify_mu3_numpy,
    make_V3q_np,
)
from e1_mu3_census import FastCliffordOracle, analyze_good_set_structure


def dissect_unitary(V: np.ndarray, label: str) -> dict:
    o = FastCliffordOracle(2, 3, tol=1e-5)
    passed, total, mu, mask = o.exact_mu3(V, return_mask=True)
    p2, _, mu2 = o.exact_mu2(V)
    struct = analyze_good_set_structure(mask, 2, 3)

    # Decode good and bad Paulis
    P1 = "IXYZ"
    # Note: FastCliffordOracle encodes idx -> (u_0, u_1, u_2, v_0, v_1, v_2) base 2
    bad_paulis = []
    good_paulis = []
    for idx in range(64):
        rem = idx
        digs = []
        for _ in range(6):
            digs.append(rem & 1)
            rem >>= 1
        u = digs[:3]
        v = digs[3:]
        s = ""
        for q in range(3):
            if u[q] == 0 and v[q] == 0:
                s += "I"
            elif u[q] == 0 and v[q] == 1:
                s += "X"
            elif u[q] == 1 and v[q] == 0:
                s += "Z"
            else:
                s += "Y"
        if mask[idx]:
            good_paulis.append((idx, s, u, v))
        else:
            bad_paulis.append((idx, s, u, v))

    # Also check Pauli-level (C^1, C^2, C^3, C^4?) of each conjugate V W_h V^dag!
    c1_cnt = 0
    c2_cnt = 0
    Vh = V.conj().T
    c2_paulis = []
    c1_paulis = []
    for idx in range(64):
        rem = idx
        digs = []
        for _ in range(6):
            digs.append(rem & 1)
            rem >>= 1
        u, v = tuple(digs[:3]), tuple(digs[3:])
        M = np.eye(8, dtype=np.complex128) if idx == 0 else o.conj_weyl_coords(V, Vh, u, v)
        s = "".join(["I" if (u[q]==0 and v[q]==0) else ("X" if (u[q]==0 and v[q]==1) else ("Z" if (u[q]==1 and v[q]==0) else "Y")) for q in range(3)])
        if o.is_pauli_mod_phase(M):
            c1_cnt += 1
            c1_paulis.append(s)
        if o.is_C2(M):
            c2_cnt += 1
            c2_paulis.append(s)

    # Check if V is semi-Clifford or diagonal up to Cliffords: look at |V|^2 entry magnitudes, eigenvalues, etc.
    eigs = np.linalg.eigvals(V)
    eig_angles = np.sort(np.angle(eigs) / np.pi)
    abs_entries = np.sort(np.abs(V.ravel()))
    nz_abs = np.unique(np.round(abs_entries[abs_entries > 1e-4], 4))

    # Check if V is in C^(5)(3): test if bad V W_h V^dag are in C^(4)(3)!
    # A gate Q is in C^(4) iff Q W_g Q^dag in C^(3) for ALL 64 W_g!
    bad_mu3_vals = []
    for idx, s, u, v in bad_paulis[:4]:
        Q = o.conj_weyl_coords(V, Vh, u, v)
        pq, tq, muq = o.exact_mu3(Q)
        bad_mu3_vals.append((s, f"{pq}/{tq}={muq:.4f}"))

    print(f"\n================ DISSECTION: {label} ================")
    print(f"  mu_3 = {passed}/{total} = {mu:.6f} | mu_2 = {c2_cnt}/64 = {c2_cnt/64:.6f} | mu_1 = {c1_cnt}/64 = {c1_cnt/64:.6f}")
    print(f"  structure = {struct}")
    print(f"  C1 Paulis ({len(c1_paulis)}): {c1_paulis}")
    print(f"  C2 Paulis ({len(c2_paulis)}): {c2_paulis}")
    print(f"  BAD Paulis ({len(bad_paulis)}): {[x[1] for x in bad_paulis]}")
    print(f"  mu_3 of sample BAD conjugates Q = V W_h V^dag: {bad_mu3_vals}")
    print(f"  unique |V_ij| > 1e-4: {nz_abs[:12]}")
    print(f"  eigenvalue angles / pi: {np.round(eig_angles, 5)}")
    return {
        "label": label,
        "mu3": mu,
        "passed": passed,
        "total": total,
        "c1_cnt": c1_cnt,
        "c2_cnt": c2_cnt,
        "struct": struct,
        "c1_paulis": c1_paulis,
        "c2_paulis": c2_paulis,
        "bad_paulis": [x[1] for x in bad_paulis],
        "bad_mu3_vals": bad_mu3_vals,
        "unique_abs": nz_abs.tolist(),
        "V_real": np.round(V.real, 10).tolist(),
        "V_imag": np.round(V.imag, 10).tolist(),
    }


def main() -> None:
    t0 = time.time()
    # Use CPU complex64 for fast exact extraction (MPS complex64 has some matmul quirks with matrix_exp, CPU 8-core is super fast for N=8!)
    device = torch.device("cpu")
    ws = FastCudaWeyl(2, 3, device=device, dtype=torch.complex64)
    gen = torch.Generator(device=device).manual_seed(101)
    B = 64
    steps = 260
    target_fracs = [0.68, 0.75, 0.85, 0.92]

    V0 = build_seed_batch(2, 3, B, device, torch.complex64, gen, extra_seeds=[make_V3q_np()])
    param = UnitaryParam(V0)
    opt = torch.optim.Adam(param.parameters(), lr=0.03)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=5e-4)

    half = B // 2
    soft_idx = torch.arange(0, half)
    trim_groups = {}
    for b in range(half, B):
        tf = target_fracs[(b - half) % len(target_fracs)]
        m_val = max(1, min(62, int(round(tf * 64)) - 1))
        trim_groups.setdefault(m_val, []).append(b)
    trim_groups = {k: torch.tensor(v) for k, v in trim_groups.items()}

    for step in range(steps):
        opt.zero_grad(set_to_none=True)
        V = param()
        prog = step / (steps - 1)
        beta = 0.06 * ((0.0005 / 0.06) ** prog)
        L3_mat = ws.all_L3_spectrum(V, chunk_h=64, use_ckpt=False)
        hinge = 60.0 * torch.relu(0.05 - L3_mat.max(dim=1).values).pow(2)
        losses = torch.zeros(B, dtype=torch.float32)
        Ls = L3_mat[soft_idx]
        losses[soft_idx] = (Ls / (Ls + beta)).mean(dim=1) + hinge[soft_idx]
        for m_val, g_idx in trim_groups.items():
            sL, _ = torch.sort(L3_mat[g_idx], dim=1)
            losses[g_idx] = sL[:, :m_val].mean(dim=1) + hinge[g_idx]
        losses.sum().backward()
        opt.step()
        sched.step()
        if (step + 1) % 65 == 0:
            with torch.no_grad():
                param.recenter()
                Lv = ws.all_L3_spectrum(param.V0, chunk_h=64, use_ckpt=False)
                nc4 = Lv.max(dim=1).values > 0.02
                gf = ((Lv < 1e-3).float().sum(dim=1) + 1.0) / 64.0
                mx = float(gf[nc4].max().item()) if nc4.any() else 0.0
                print(f"  step {step+1}/{steps}: best_non_C4_est={mx:.5f} | elapsed={time.time()-t0:.1f}s", flush=True)

    # Polish top 12 strictly non-C^(4) in FP64!
    with torch.no_grad():
        Vf = param()
        Lf = ws.all_L3_spectrum(Vf, chunk_h=64, use_ckpt=False)
        nc4 = Lf.max(dim=1).values > 0.02
        sc = torch.where(nc4, (Lf < 2e-3).sum(dim=1), torch.full((B,), -1))
        _, tidx = torch.topk(sc, k=12)

    ws64 = FastCudaWeyl(2, 3, device=device, dtype=torch.complex128)
    V_top = Vf[tidx].to(torch.complex128).detach()
    Q_p, R_p = torch.linalg.qr(V_top)
    dR = torch.diagonal(R_p, dim1=-2, dim2=-1)
    V_top = Q_p * (dR / dR.abs().clamp(min=1e-15)).unsqueeze(-2)
    with torch.no_grad():
        pass_mask = ws64.all_L3_spectrum(V_top, chunk_h=64, use_ckpt=False) < 8e-3
    p_pol = UnitaryParam(V_top)
    opt_pol = torch.optim.Adam(p_pol.parameters(), lr=0.005)
    sched_pol = torch.optim.lr_scheduler.CosineAnnealingLR(opt_pol, T_max=120, eta_min=1e-4)
    for _ in range(120):
        opt_pol.zero_grad(set_to_none=True)
        Vp = p_pol()
        Lp = ws64.all_L3_spectrum(Vp, chunk_h=64, use_ckpt=False)
        mf = pass_mask.to(torch.float64)
        l_pass = (Lp * mf).sum(dim=1) / mf.sum(dim=1).clamp(min=1.0)
        l_hinge = 50.0 * torch.relu(0.04 - Lp.max(dim=1).values).pow(2)
        (l_pass + l_hinge).sum().backward()
        opt_pol.step()
        sched_pol.step()

    V_pol = p_pol().detach().numpy()
    saved = []
    for i in range(12):
        p, tot, mu, _ = exact_verify_mu3_numpy(V_pol[i], 2, 3, tol=1e-5)
        print(f"  cand {i:2d}: EXACT mu_3 = {p}/{tot} = {mu:.6f}")
        if p == 48 or (p > 40 and p < 64):
            saved.append(dissect_unitary(V_pol[i], f"U8_cand_{i}_mu_{p}_64"))
            if len(saved) >= 3:
                break

    out_path = Path(__file__).resolve().parent.parent / "results" / "gpu_sweeps" / "u8_48_64_dissection.json"
    out_path.write_text(json.dumps(saved, indent=2), encoding="utf-8")
    print(f"\nSaved {len(saved)} dissected 48/64 unitaries to {out_path} ({time.time()-t0:.1f}s)")


if __name__ == "__main__":
    main()
