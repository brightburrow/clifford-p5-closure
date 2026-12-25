#!/usr/bin/env python3
"""
Experiment E1b: Targeted Hunt for mu_3(V) > 3/4 (and Exact Structure of V^(3) and V^(4) & 3-Control Families).

Tests:
  1. Exact failing set dissection of V^(3) (mu_3 = 3/4) — verify exact hyperplane union.
  2. Exact fast symplectic mu_3 evaluator for ANY r-control multiplexed Clifford
     V = bigoplus_{x in F_2^r} C_x (with C_x in C^(2)(m))!
     Wait: we verify the fast symplectic evaluator against FastCliffordOracle on 100% of small tests,
     then sweep r = 2, 3, 4 controls and m = 2, 3, 4, 5, 6 targets!
  3. Specific high-density candidates:
     - V = ctrl_0(A) ctrl_1(B) ctrl_2(C) with A, B, C involutions in C^(2)(m) (e.g. D_8 / D_16 / nilpotent / Coxeter / Sp(2m,2))
     - V = ctrl_{0,1}(A) ctrl_2(B) with A, B from V^(3)!
     - V = ctrl_0(W_0) ctrl_1(W_1) where W_0, W_1 are involutions in C^(3) (like CCX, CCZ, CH, CS*...)
     - V = product of 2 or 3 C^(4) gates (e.g., C^2 H, C^3 X, C^3 Z, ctrl_0(CCX), ctrl_0(CH))
     - V = V^(3) modified / combined with extra controls (e.g. 3 controls in D_8 / D_16 / S_4)
     - V = V^(k) for k = 4 (10 qubits, D_16) — compute exact mu_3 and mu_4 via symplectic engine!
     - Qutrit (d=3): can ANY V not in C^(4)_3 beat mu_3 = 1/3 or 5/9 or 2/3 or 8/9?!
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np

from e1_mu3_census import (
    FastCliffordOracle,
    H2,
    I2,
    S2,
    SQRT_T2,
    T2,
    X2,
    Y2,
    Z2,
    all_1q_cliffords,
    block_diag_list,
    build_V_bounded_jump_6q,
    ccx2,
    cnot2,
    ctrl_gate,
    cz2,
    kron_list,
    random_clifford_q2,
    sq2,
)


# ==============================================================================
# FAST EXACT SYMPLECTIC MU_3 CHECKER FOR MULTIPLEXED CLIFFORDS V = diag(C_x)
# ==============================================================================
def clifford_to_symp_and_phase(C: np.ndarray, m: int) -> Tuple[np.ndarray, np.ndarray]:
    """
    For C in C^(2)(m), extract its exact symplectic matrix S in Sp(2m, F_2)
    where C W_a C^dag = (-1)^{...} W_{S a}, using ordering a = (u_0..u_{m-1}, v_0..v_{m-1})
    (Z_0..Z_{m-1}, X_0..X_{m-1}).
    Also checks C is in C^(2)(m).
    """
    N = 1 << m
    Ch = C.conj().T
    S = np.zeros((2 * m, 2 * m), dtype=np.int64)
    # Build single-qubit Z_j and X_j
    gens = [sq2(Z2, j, m) for j in range(m)] + [sq2(X2, j, m) for j in range(m)]
    # Commutation with Z_k detects X_k component (v_k); commutation with X_k detects Z_k component (u_k)
    for col, g in enumerate(gens):
        M = C @ g @ Ch
        # Check sign against each X_k and Z_k
        for k in range(m):
            # M X_k = (-1)^{u_k} X_k M => (1/N) Tr(X_k M X_k M^dag) = (-1)^{u_k}
            tr_x = np.trace(gens[m + k] @ M @ gens[m + k] @ M.conj().T).real / N
            tr_z = np.trace(gens[k] @ M @ gens[k] @ M.conj().T).real / N
            assert abs(abs(tr_x) - 1.0) < 1e-6 and abs(abs(tr_z) - 1.0) < 1e-6, "Not Clifford!"
            S[k, col] = 1 if tr_x < 0 else 0       # u_k
            S[m + k, col] = 1 if tr_z < 0 else 0   # v_k
    return S


def check_block_diag_cliffords_in_C3_exact(blocks: List[np.ndarray], r: int, m: int, oracle: FastCliffordOracle) -> bool:
    """Direct exact matrix check of M = diag(blocks) in C^(3)(r+m)."""
    return oracle.is_C3(block_diag_list(blocks))


def fast_mu3_multiplexed_exact(blocks: List[np.ndarray], r: int, m: int, tol: float = 1e-7) -> Tuple[int, int, float, Dict]:
    """
    EXACT mu_3(V) for V = bigoplus_{x in F_2^r} C_x where C_x in C^(2)(m)!
    Exploits TWO exact reductions:
      1. Independence of u in F_2^r (Z-part on controls): multiplies numerator & denominator by 2^r!
      2. For each v in F_2^r and target Pauli P in P_m (ONLY 2^r * 4^m pairs instead of 4^{r+m}!):
         V (Z^u X^v otimes P) V^dag in C^(3)(r+m)
         <==> M_{v, P} = bigoplus_{x in F_2^r} K_x  in C^(3)(r+m),  where K_x = C_x P C_{x ^ v}^dag in C^(2)(m)!
      3. Moreover, M = bigoplus_x K_x (with K_x in C^(2)(m)) is in C^(3)(r+m) <==>
         (a) For all target gens g in {X_i, Z_i}:
             M g M^dag = bigoplus_x (K_x g K_x^dag) in C^(2)(r+m)
             <==> map x -> pauli(K_x g K_x^dag) is AFFINE in x (degree <= 1) AND phase(x) is QUADRATIC in x (degree <= 2)
             (and pairwise commutation! Wait: automatically verified by checking block-diag Pauli in C^(2)!).
         (b) For all control gens X_j (j = 0..r-1):
             M X_j M^dag = (bigoplus_x K_x K_{x ^ e_j}^dag) X_j in C^(2)(r+m)
             <==> N_j := bigoplus_x R_x in C^(2)(r+m), where R_x = K_x K_{x ^ e_j}^dag in C^(2)(m)
             <==> (i) For all target gens g: R_x g R_x^dag = (-1)^{ell_g(x)} P_g (SAME Pauli P_g for all x, phase AFFINE in x!)
                  (ii) For all control gens X_k: R_x R_{x ^ e_k}^dag = (-1)^{ell_k(x)} P_k (SAME Pauli P_k for all x, phase AFFINE in x!)!
    WAIT A SECOND!! Look how FAST condition (a) + (b) is: it works on 2^r small (2^m x 2^m) matrices
    with ZERO (2^{r+m} x 2^{r+m}) matrix ops!! That handles r=4, m=4 (n=8 qubits, N=256) in MILLISECONDS!!
    """
    R = 1 << r
    N_t = 1 << m
    assert len(blocks) == R and blocks[0].shape == (N_t, N_t)

    # Precompute target generators and ALL target Paulis
    t_gens = [sq2(Z2, j, m) for j in range(m)] + [sq2(X2, j, m) for j in range(m)]
    P1 = [I2, X2, Y2, Z2]
    all_P = []
    for idx in range(1 << (2 * m)):
        mats = []
        rem = idx
        for _ in range(m):
            mats.append(P1[rem & 3])
            rem >>= 2
        all_P.append(kron_list(mats))

    # Precompute C_x^dag
    C = blocks
    Ch = [B.conj().T for B in blocks]

    # Helper: check if array of 2^r signs (+1/-1) has Boolean degree <= d_max over F_2^r
    # Using fast Walsh-Hadamard / Mobius transform over F_2^r!
    popcnt = np.array([bin(x).count("1") for x in range(R)], dtype=np.int64)

    def bool_deg(bits: np.ndarray) -> int:
        """Exact algebraic degree of Boolean function bits: F_2^r -> {0,1} via Mobius transform."""
        a = bits.copy() & 1
        for i in range(r):
            step = 1 << i
            for mask in range(R):
                if mask & step:
                    a[mask] ^= a[mask ^ step]
        nz = np.where(a != 0)[0]
        return int(popcnt[nz].max()) if len(nz) > 0 else -1

    def check_pauli_list_const_up_to_affine_sign(mats: List[np.ndarray]) -> bool:
        """
        Check if mats[x] = (-1)^{ell(x)} * P_0 for some FIXED Pauli P_0 (up to global phase)
        and AFFINE Boolean function ell(x) (deg <= 1), i.e., bigoplus_x mats[x] in U(1)*C^(1)(r+m)!
        Wait: wait—actually a Pauli on r+m qubits is Z^a otimes P_0, which has sign (-1)^{a . x} (degree <= 1)!
        Wait: what if mats[x] has phase i^{...} (only possible if not Hermitian, wait: mats[x] is a conjugate of
        Hermitian Pauli g or product of unitaries; actually mats[x] = e^{i theta} (-1)^{a.x} P_0 requires
        mats[x] / mats[0] in {+1, -1} AND deg <= 1!).
        """
        M0 = mats[0]
        # Verify M0 is a Pauli (up to phase) first!
        # Wait: M0 = R_0 g R_0^dag is ALREADY guaranteed to be a Pauli when R_0 in C^(2)(m);
        # for R_x R_{x^ek}^dag, we MUST verify M0 is a Pauli!
        M0h = M0.conj().T
        for g in t_gens:
            tr = np.trace(g @ M0 @ g @ M0h) / N_t
            if abs(abs(tr) - 1.0) > tol:
                return False
        bits = np.zeros(R, dtype=np.int64)
        for x in range(1, R):
            ov = np.vdot(M0, mats[x]) / N_t
            if abs(ov - 1.0) < tol:
                bits[x] = 0
            elif abs(ov + 1.0) < tol:
                bits[x] = 1
            else:
                return False
        return bool_deg(bits) <= 1

    def check_block_paulis_in_C2(paulis: List[np.ndarray]) -> bool:
        """
        Given paulis[x] in {+-1, +-i} * P_m (actually Hermitian Pauli +- W_{a(x)} for x in F_2^r),
        check if D = bigoplus_x paulis[x] is in C^(2)(r+m)!
        D in C^(2)(r+m) <==>
          1. For every target gen g: D g D^dag = bigoplus_x (paulis[x] g paulis[x]^dag) in U(1)*C^(1)(r+m).
             Since paulis[x] g paulis[x]^dag = (-1)^{<a(x), g>} g, this holds iff x -> <a(x), g> has deg <= 1!
          2. For every control gen X_j: D X_j D^dag = (bigoplus_x paulis[x] paulis[x^e_j]^dag) X_j in U(1)*C^(1)(r+m)
             <==> paulis[x] paulis[x^e_j]^dag = (-1)^{ell_j(x)} * P_j (SAME Pauli P_j for all x, affine sign!).
             Note: if paulis[x] = (-1)^{q(x)} W_{a(x)}, then (2) ALSO enforces a(x) affine AND q(x) quadratic!
        """
        # Condition 1: for each target gen g, sign s_x = <a(x), g> has deg <= 1
        for g in t_gens:
            bits = np.zeros(R, dtype=np.int64)
            for x in range(R):
                Px = paulis[x]
                ov = np.trace(g @ Px @ g @ Px.conj().T).real / N_t
                if abs(abs(ov) - 1.0) > tol:
                    return False
                bits[x] = 1 if ov < 0 else 0
            if bool_deg(bits) > 1:
                return False
        # Condition 2: for each control j, paulis[x] @ paulis[x ^ (1<<j)]^dag is constant Pauli * affine sign!
        for j in range(r):
            step = 1 << j
            prods = [paulis[x] @ paulis[x ^ step].conj().T for x in range(R)]
            # Wait: prods[x] could differ by a global phase i vs -i if a(x) and a(x^e_j) anticommute?
            # Actually for a(x) affine: a(x) = a_0 + sum_i c_i x_i, so a(x) + a(x^e_j) = c_j (CONSTANT!),
            # and [a(x), a(x^e_j)] = [a(x), c_j] is AFFINE in x, so W_{a(x)} W_{a(x^e_j)} = i^{...} (-1)^{aff} W_{c_j}!
            # Wait: check whether ratio prods[x] / prods[0] MUST be +-1!
            # Yes! Because D X_j D^dag = (bigoplus_x prods[x]) X_j is in U(1)*C^(1)(r+m) iff bigoplus_x prods[x]
            # equals e^{i theta} Z^u otimes W_c, so prods[x] / prods[0] = (-1)^{u . x} in {+1, -1} with deg(u.x) <= 1!
            if not check_pauli_list_const_up_to_affine_sign(prods):
                return False
        return True

    def check_M_in_C3(K: List[np.ndarray]) -> bool:
        """Exact check of M = bigoplus_x K[x] in C^(3)(r+m), given each K[x] in C^(2)(m)."""
        Kh = [Kx.conj().T for Kx in K]
        # (a) Target gens g: M g M^dag = bigoplus_x (K_x g K_x^dag) in C^(2)(r+m)
        for g in t_gens:
            paulis = [K[x] @ g @ Kh[x] for x in range(R)]
            if not check_block_paulis_in_C2(paulis):
                return False
        # (b) Control gens X_j: N_j = bigoplus_x (K_x K_{x^e_j}^dag) in C^(2)(r+m)
        for j in range(r):
            step = 1 << j
            Rx = [K[x] @ Kh[x ^ step] for x in range(R)]
            Rxh = [M.conj().T for M in Rx]
            # N_j in C^(2)(r+m) <==>
            #   (i) for all target gens g: Rx[x] g Rx[x]^dag is constant Pauli * affine sign!
            for g in t_gens:
                conjs = [Rx[x] @ g @ Rxh[x] for x in range(R)]
                if not check_pauli_list_const_up_to_affine_sign(conjs):
                    return False
            #   (ii) for all control gens X_k: Rx[x] Rx[x^e_k]^dag is constant Pauli * affine sign!
            for k in range(r):
                stepk = 1 << k
                diffs = [Rx[x] @ Rxh[x ^ stepk] for x in range(R)]
                if not check_pauli_list_const_up_to_affine_sign(diffs):
                    return False
        return True

    passed_vp = 0
    total_vp = R * len(all_P)
    fail_by_v: Dict[int, int] = {v: 0 for v in range(R)}
    for v in range(R):
        # Quick symplectic pre-check: S(K_x) = S(C_x) S(C_{x^v})^{-1} does NOT depend on P!
        # Wait: even simpler, just run check_M_in_C3 for every P!
        for P in all_P:
            K = [C[x] @ P @ Ch[x ^ v] for x in range(R)]
            if check_M_in_C3(K):
                passed_vp += 1
            else:
                fail_by_v[v] += 1

    # Multiply by 2^r for the u-coordinate
    return passed_vp * R, total_vp * R, passed_vp / total_vp, {"fail_by_v": fail_by_v, "total_P": len(all_P)}


def main() -> None:
    t0 = time.time()
    rng = np.random.default_rng(2026122503)

    print("=" * 80)
    print("EXPERIMENT E1b: HUNT FOR mu_3(V) > 3/4 (MULTIPLEXED + COMPOSITE C^(4) + SYMPLECTIC)")
    print("=" * 80)

    # ------------------------------------------------------------------
    # 0. Cross-validate fast_mu3_multiplexed_exact against FastCliffordOracle!
    # ------------------------------------------------------------------
    print("\n[0] Cross-validating fast multiplexed C^(3) engine against dense FastCliffordOracle...")
    C1 = all_1q_cliffords()
    o2_3 = FastCliffordOracle(2, 3)
    o2_4 = FastCliffordOracle(2, 4)
    # Test 20 random 3-qubit (r=2, m=1) multiplexed Cliffords
    for tr in range(20):
        blks = [C1[int(rng.integers(0, 24))] for _ in range(4)]
        p_fast, tot_fast, mu_fast, _ = fast_mu3_multiplexed_exact(blks, r=2, m=1)
        p_slow, tot_slow, mu_slow = o2_3.exact_mu3(block_diag_list(blks))
        assert p_fast == p_slow and tot_fast == tot_slow, f"Mismatch: {p_fast}/{tot_fast} vs {p_slow}/{tot_slow}"
    # Test V_4q_3gate (r=2, m=2)
    b0 = np.eye(4, dtype=np.complex128)
    b1 = np.kron(H2, I2)
    b2 = np.kron(I2, H2) @ cnot2(1, 0, 2)
    b3 = np.kron(H2, H2) @ cz2(0, 1, 2)
    pf, tf, muf, info4 = fast_mu3_multiplexed_exact([b0, b1, b2, b3], r=2, m=2)
    assert pf == 160 and tf == 256, f"V_4q_3gate mismatch: {pf}/{tf}"
    print(f"  [PASS] 100% exact match on 20 random (r=2,m=1) + V_4q_3gate ({pf}/{tf}={muf}, fail_by_v={info4['fail_by_v']})")

    # Test V^(3) (r=2, m=4, 6 qubits!) in milliseconds!
    H4 = kron_list([H2, H2, H2, H2])
    def qperm(perm, n):
        dim = 1 << n
        M = np.zeros((dim, dim), dtype=np.complex128)
        for x in range(dim):
            bits = [(x >> (n - 1 - i)) & 1 for i in range(n)]
            nb = [0] * n
            for i in range(n):
                nb[perm[i]] = bits[i]
            y = 0
            for b in nb:
                y = (y << 1) | b
            M[y, x] = 1.0
        return M
    Rev4 = qperm([3, 2, 1, 0], 4)
    Cyc4 = qperm([1, 2, 3, 0], 4)
    A4 = H4 @ Rev4
    B4 = Cyc4 @ A4
    t_s = time.time()
    pf6, tf6, muf6, info6 = fast_mu3_multiplexed_exact([np.eye(16), A4, B4, Cyc4], r=2, m=4)
    print(f"  [PASS] V^(3) (r=2, m=4, 6q) in {time.time()-t_s:.2f}s: mu_3 = {pf6}/{tf6} = {muf6:.6f} | fail_by_v={info6['fail_by_v']}")
    assert pf6 == 3072 and tf6 == 4096

    # ------------------------------------------------------------------
    # 1. CRITICAL TEST: 3-CONTROL GENERALIZATIONS OF V^(3)!! (r=3, m=4 -> n=7 qubits!)
    # ------------------------------------------------------------------
    print("\n[1] CRITICAL TEST: 3-Control Generalizations of V^(3) (r=3, m=4 -> 7 qubits!)...")
    I16 = np.eye(16, dtype=np.complex128)
    # Candidate 1A: V = ctrl_{0,1}(A4) ctrl_2(B4) = diag(I, B4, I, B4, I, B4, A4, A4 B4)
    # Wait: blocks indexed by (x0, x1, x2) in 0..7!
    cand_3ctrl = [
        ("ctrl_{0,1}(A4) ctrl_2(B4)", [I16, B4, I16, B4, I16, B4, A4, A4 @ B4]),
        ("ctrl_{0,1}(B4) ctrl_2(A4)", [I16, A4, I16, A4, I16, A4, B4, B4 @ A4]),
        ("ctrl_0(B4) ctrl_1(A4) ctrl_2(Cyc4^2)", [
            I16, Cyc4 @ Cyc4, A4, A4 @ Cyc4 @ Cyc4,
            B4, B4 @ Cyc4 @ Cyc4, B4 @ A4, B4 @ A4 @ Cyc4 @ Cyc4,
        ]),
        ("ctrl_0(B4) ctrl_1(A4) ctrl_2(H4)", [
            I16, H4, A4, A4 @ H4,
            B4, B4 @ H4, B4 @ A4, B4 @ A4 @ H4,
        ]),
        ("ctrl_0(B4) ctrl_1(A4) ctrl_2(Rev4)", [
            I16, Rev4, A4, A4 @ Rev4,
            B4, B4 @ Rev4, B4 @ A4, B4 @ A4 @ Rev4,
        ]),
        ("diag(I, I, I, A4, B4, B4, B4, B4@A4) [CCX-like?]", [I16, I16, I16, A4, B4, B4, B4, B4 @ A4]),
        ("diag(I, A4, A4, I, B4, B4@A4, B4@A4, B4)", [I16, A4, A4, I16, B4, B4 @ A4, B4 @ A4, B4]),
    ]
    for nm, blks in cand_3ctrl:
        p, tot, mu, info = fast_mu3_multiplexed_exact(blks, r=3, m=4)
        print(f"  [r=3,m=4] {nm}: mu_3 = {p}/{tot} = {mu:.6f} | fail_by_v={info['fail_by_v']}")

    # ------------------------------------------------------------------
    # 2. Systematic Search: r=3 controls, m=2 and m=3 targets (n=5, 6 qubits!)
    # ------------------------------------------------------------------
    print("\n[2] Systematic Search: r=3 controls, m=2 targets (n=5 qubits, super fast!)...")
    # Generate all 2-qubit Clifford involutions (C^2 = I mod phase) or a large pool of them!
    inv2 = []
    for _ in range(400):
        C = random_clifford_q2(2, rng, depth=12)
        C2 = C @ C
        # Check if C^2 is Pauli (or I)
        o2 = FastCliffordOracle(2, 2)
        if o2.is_pauli_mod_phase(C2):
            inv2.append(C)
    print(f"  Collected {len(inv2)} 2-qubit Cliffords with C^2 in U(1)*P_2.")

    best_r3m2 = (0.0, None)
    hist_r3m2: Dict[str, int] = {}
    I4 = np.eye(4, dtype=np.complex128)
    for tr in range(250):
        mode = tr % 4
        A = inv2[int(rng.integers(0, len(inv2)))]
        B = inv2[int(rng.integers(0, len(inv2)))]
        C = inv2[int(rng.integers(0, len(inv2)))]
        if mode == 0:
            # ctrl_0(A) ctrl_1(B) ctrl_2(C)
            blks = [I4, C, B, B @ C, A, A @ C, A @ B, A @ B @ C]
        elif mode == 1:
            # ctrl_{0,1}(A) ctrl_2(B)
            blks = [I4, B, I4, B, I4, B, A, A @ B]
        elif mode == 2:
            # 2-control with involution blocks on m=2: check max for r=2, m=2!
            blks = [I4, B, A, A @ B, I4, B, A, A @ B]  # identical to r=2
        else:
            # ctrl_0(A) ctrl_1(B) ctrl_2(C) where C = (AB)^2 or commutator!
            D = A @ B @ A.conj().T @ B.conj().T
            blks = [I4, D, B, B @ D, A, A @ D, A @ B, A @ B @ D]
        p, tot, mu, info = fast_mu3_multiplexed_exact(blks, r=3, m=2)
        key = f"{mu:.4f}"
        hist_r3m2[key] = hist_r3m2.get(key, 0) + 1
        if mu < 1.0 and mu > best_r3m2[0]:
            best_r3m2 = (mu, (mode, p, tot, info))
    print(f"  [r=3,m=2] 250 involution-Clifford trials: hist={dict(sorted(hist_r3m2.items()))}")
    if best_r3m2[1]:
        mode, p, tot, info = best_r3m2[1]
        print(f"    MAX < 1: {p}/{tot} = {best_r3m2[0]:.6f} (mode={mode}, fail_by_v={info['fail_by_v']})")

    # ------------------------------------------------------------------
    # 3. Search r=2 controls, m=3 targets (5 qubits) with D_8 / involution Cliffords!
    # ------------------------------------------------------------------
    print("\n[3] Search r=2 controls, m=3 targets (5 qubits) with Clifford involutions...")
    o2_3_tgt = FastCliffordOracle(2, 3)
    inv3 = []
    for _ in range(300):
        # Build guaranteed involution: K * (H_S / CZ / SWAP) * K^dag
        K = random_clifford_q2(3, rng, depth=10)
        base = np.eye(8, dtype=np.complex128)
        for q in range(3):
            if rng.random() < 0.5:
                base = sq2(H2, q, 3) @ base
        if rng.random() < 0.5:
            base = cz2(0, 1, 3) @ base
        C = K @ base @ K.conj().T
        if o2_3_tgt.is_pauli_mod_phase(C @ C):
            inv3.append(C)
    print(f"  Collected {len(inv3)} 3-qubit Cliffords with C^2 in U(1)*P_3.")
    best_r2m3 = (0.0, None)
    hist_r2m3: Dict[str, int] = {}
    I8 = np.eye(8, dtype=np.complex128)
    for tr in range(150):
        A = inv3[int(rng.integers(0, len(inv3)))]
        B = inv3[int(rng.integers(0, len(inv3)))]
        blks = [I8, B, A, A @ B]
        p, tot, mu, info = fast_mu3_multiplexed_exact(blks, r=2, m=3)
        key = f"{mu:.4f}"
        hist_r2m3[key] = hist_r2m3.get(key, 0) + 1
        if mu < 1.0 and mu > best_r2m3[0]:
            best_r2m3 = (mu, (tr, p, tot, info))
    print(f"  [r=2,m=3] 150 trials: hist={dict(sorted(hist_r2m3.items()))}")
    if best_r2m3[1]:
        tr, p, tot, info = best_r2m3[1]
        print(f"    MAX < 1: {p}/{tot} = {best_r2m3[0]:.6f} (fail_by_v={info['fail_by_v']})")

    # ------------------------------------------------------------------
    # 4. NON-MULTIPLEXED-CLIFFORD CANDIDATES!
    #    - Products of C^(4) gates: C^2 H, C^3 Z, C^3 X, ctrl(CH), ctrl(CCX), sqrt(T)
    #    - 1-control C^(3) non-involutions + 2-control C^(3) gates: ctrl_0(W_0) ctrl_1(W_1) with W_i in C^(3)!
    # ------------------------------------------------------------------
    print("\n[4] Non-Clifford-block candidates: products of C^(4) gates & ctrl_0(C3)*ctrl_1(C3) on n=3,4,5 qubits...")
    o2_5 = FastCliffordOracle(2, 5)
    special_cands = []
    # n = 3 qubits
    C2H_3 = ctrl_gate([0, 1], H2, [2], 3)       # in C^(4)(3)
    C2S_3 = ctrl_gate([0, 1], S2, [2], 3)       # in C^(4)(3)
    CT_02 = ctrl_gate([0], T2, [2], 3)          # in C^(4)(3)
    CT_12 = ctrl_gate([1], T2, [2], 3)          # in C^(4)(3)
    CCX_3 = ccx2(0, 1, 2, 3)                    # in C^(3)(3)
    CCZ_3 = ctrl_gate([0, 1], Z2, [2], 3)       # in C^(3)(3)
    CH_02 = ctrl_gate([0], H2, [2], 3)          # in C^(3)(3)
    CH_12 = ctrl_gate([1], H2, [2], 3)          # in C^(3)(3)
    CS_02 = ctrl_gate([0], S2, [2], 3)          # in C^(3)(3)
    special_cands.extend([
        (3, o2_3, "C2H * C2S", C2H_3 @ C2S_3),
        (3, o2_3, "C2H * CT_02", C2H_3 @ CT_02),
        (3, o2_3, "C2H * CCX", C2H_3 @ CCX_3),
        (3, o2_3, "C2H * H_0 * C2H * H_0", C2H_3 @ sq2(H2, 0, 3) @ C2H_3 @ sq2(H2, 0, 3)),
        (3, o2_3, "C2S * CH_02", C2S_3 @ CH_02),
        (3, o2_3, "C2S * H_2 * C2S * H_2", C2S_3 @ sq2(H2, 2, 3) @ C2S_3 @ sq2(H2, 2, 3)),
        (3, o2_3, "CT_02 * CH_12", CT_02 @ CH_12),
        (3, o2_3, "CT_02 * CNOT_12", CT_02 @ cnot2(1, 2, 3)),
        (3, o2_3, "CH_02 * (H_0 CT_02 H_0)", CH_02 @ sq2(H2, 0, 3) @ CT_02 @ sq2(H2, 0, 3)),
        (3, o2_3, "ctrl_0(T2) ctrl_1(H2 T2 H2)", ctrl_gate([0], T2, [2], 3) @ ctrl_gate([1], H2 @ T2 @ H2, [2], 3)),
        (3, o2_3, "ctrl_0(X2) ctrl_1(H2 T2 H2)", ctrl_gate([0], X2, [2], 3) @ ctrl_gate([1], H2 @ T2 @ H2, [2], 3)),
    ])
    # n = 4 qubits: ctrl_0(W0) ctrl_1(W1) where W0, W1 in C^(3)(2) are involutions (CH, CS*..., SWAP*...)!
    CH_2 = ctrl_gate([0], H2, [1], 2)  # involution in C^(3)(2)!
    CZ_2 = cz2(0, 1, 2)
    CNOT_2 = cnot2(0, 1, 2)
    # Also C^3 Z, C^3 X on 4 qubits (both in C^(4)(4)!)
    C3Z_4 = ctrl_gate([0, 1, 2], Z2, [3], 4)
    C3X_4 = ctrl_gate([0, 1, 2], X2, [3], 4)
    special_cands.extend([
        (4, o2_4, "ctrl_0(CH_23) ctrl_1(H_2)", ctrl_gate([0], CH_2, [2, 3], 4) @ ctrl_gate([1], H2, [2], 4)),
        (4, o2_4, "ctrl_0(CH_23) ctrl_1(H_3)", ctrl_gate([0], CH_2, [2, 3], 4) @ ctrl_gate([1], H2, [3], 4)),
        (4, o2_4, "ctrl_0(CH_23) ctrl_1(X_2)", ctrl_gate([0], CH_2, [2, 3], 4) @ ctrl_gate([1], X2, [2], 4)),
        (4, o2_4, "ctrl_0(CH_23) ctrl_1(X_3)", ctrl_gate([0], CH_2, [2, 3], 4) @ ctrl_gate([1], X2, [3], 4)),
        (4, o2_4, "ctrl_0(CH_23) ctrl_1(CH_32)", ctrl_gate([0], CH_2, [2, 3], 4) @ ctrl_gate([1], ctrl_gate([1], H2, [0], 2), [2, 3], 4)),
        (4, o2_4, "C3Z_4 * C3X_4", C3Z_4 @ C3X_4),
        (4, o2_4, "C3X_4 * C3Z_4", C3X_4 @ C3Z_4),
        (4, o2_4, "C3Z_4 * CCX_013", C3Z_4 @ ccx2(0, 1, 3, 4)),
        (4, o2_4, "C3Z_4 * CCX_123", C3Z_4 @ ccx2(1, 2, 3, 4)),
        (4, o2_4, "C3X_4 * ctrl_0(H_3)", C3X_4 @ ctrl_gate([0], H2, [3], 4)),
        (4, o2_4, "C3Z_4 * ctrl_0(H_3)", C3Z_4 @ ctrl_gate([0], H2, [3], 4)),
        (4, o2_4, "C3X_{012->3} * C3X_{013->2}", C3X_4 @ ctrl_gate([0, 1, 3], X2, [2], 4)),
        (4, o2_4, "C3Z_4 * H_3 * C3Z_4 * H_3", C3Z_4 @ sq2(H2, 3, 4) @ C3Z_4 @ sq2(H2, 3, 4)),
    ])
    # n = 5 qubits: ctrl_0(CCX_{2,3->4}) ctrl_1(H_2) etc.!
    CCX_t3 = ccx2(0, 1, 2, 3)  # involution in C^(3)(3)!
    special_cands.extend([
        (5, o2_5, "ctrl_0(CCX_234) ctrl_1(H_2)", ctrl_gate([0], CCX_t3, [2, 3, 4], 5) @ ctrl_gate([1], H2, [2], 5)),
        (5, o2_5, "ctrl_0(CCX_234) ctrl_1(H_4)", ctrl_gate([0], CCX_t3, [2, 3, 4], 5) @ ctrl_gate([1], H2, [4], 5)),
        (5, o2_5, "ctrl_0(CCX_234) ctrl_1(X_2)", ctrl_gate([0], CCX_t3, [2, 3, 4], 5) @ ctrl_gate([1], X2, [2], 5)),
        (5, o2_5, "ctrl_0(CCX_234) ctrl_1(CCZ_234)", ctrl_gate([0], CCX_t3, [2, 3, 4], 5) @ ctrl_gate([1], ctrl_gate([0, 1], Z2, [2], 3), [2, 3, 4], 5)),
        (5, o2_5, "C3X_{012->3} * C3X_{013->4}", ctrl_gate([0, 1, 2], X2, [3], 5) @ ctrl_gate([0, 1, 3], X2, [4], 5)),
        (5, o2_5, "C3X_{012->3} * C3Z_{034?->1234}", ctrl_gate([0, 1, 2], X2, [3], 5) @ ctrl_gate([1, 2, 3], Z2, [4], 5)),
    ])

    best_special = []
    for n, orc, nm, M in special_cands:
        p, tot, mu = orc.exact_mu3(M)
        print(f"  [n={n}] {nm:42s}: mu_3 = {p:4d}/{tot:4d} = {mu:.6f}")
        if mu < 1.0:
            best_special.append((mu, n, nm, p, tot))

    # ------------------------------------------------------------------
    # 5. WAIT A SECOND!! TEST: What about V = ctrl_0(W) where W in C^(4) is NOT in C^(3),
    #    OR V = U_1 * U_2 where U_1 = C^2 X (CCX) and U_2 = ... wait:
    #    CHECK THE "SUBSPACE-DECOUPLED" / "DIHEDRAL DIRECT SUM" / "TENSOR-CONTROL" IDEA!!
    #    Wait: what if V = diag(I_16, A4, B4, B4@A4) on qubits (0, 1, 2..5),
    #    AND we modify it by a 3rd control qubit 6?!
    #    Wait: in [1] above, ctrl_{0,1}(A4) ctrl_2(B4) ALREADY tests that!
    #    WHAT ABOUT V = ctrl_0(Cyc4^2) ... wait, let's see what [1] printed first!
    # ------------------------------------------------------------------
    best_special.sort(reverse=True)
    print("\n" + "=" * 80)
    print(f"E1b TOP SPECIAL NON-C^(4) CANDIDATES (elapsed {time.time() - t0:.1f}s):")
    for mu, n, nm, p, tot in best_special[:15]:
        print(f"  n={n} | mu_3 = {p:4d}/{tot:4d} = {mu:.6f} | {nm}")
    print("=" * 80)


if __name__ == "__main__":
    main()
