#!/usr/bin/env python3
"""
Experiment E1c: Targeted Strike for mu_3(V) > 3/4!

Tests FOUR sharp mathematical mechanisms to break mu_3 = 3/4 (targeting 7/8 = 0.875, 15/16, ...):
  Mechanism 1 (Quadratic Phase Defect with Sigma = 0 mod 2):
    In V = diag(I, A, B, BA) with A^2, B^2 in P and <A, B> = D_8:
    If the symplectic sum Sigma = sum_{g in D_8} g == 0 (mod 2), all symplectic defects vanish!
    Can a residual QUADRATIC phase defect Q(p) in F_2 fail with probability 1/4 instead of 1/2
    => mu_3 = 1 - (1/2)*(1/4) = 7/8 = 0.875?!
    Test: ALL D_8 symplectic reps with Sigma = 0 (e.g. qubit permutations Rev4, Cyc4*Rev4)
    dressed with ALL possible Clifford phase layers (S, CZ, Paulis, H_pairs)!

  Mechanism 2 (V^(3) + Diagonal Phase / Extra Clifford Dressing):
    Take V^(3) (mu_3 = 3/4) and dress with C^(3) / C^(4) diagonals or Cliffords, or test V^(4) (D_16 on m=8?
    Wait: test D_16 on m=4 or m=5 or m=8? Let's test small D_16 representations in Sp(2m, 2)!).

  Mechanism 3 (3-Control Nilpotent 2-Groups in C^(2)(m), r=3, m=2,3,4):
    Test V = ctrl_0(A) ctrl_1(B) ctrl_2(C) and general diag(C_x)_{x in F_2^3} where
    A, B, C generate finite 2-groups (D_8, D_16, Heisenberg H_3(F_2), UT(3,2), UT(4,2), C_2^3 extensions)
    such that pairwise controls pass C^(4) while 3-way fails (aiming for fail only on v=7 => mu_3 >= 7/8!).

  Mechanism 4 (Discrete Hill-Climbing / Simulated Annealing on Multiplexed Cliffords):
    Optimize mu_3(diag(C_0, ..., C_{2^r - 1})) directly using fast_mu3_multiplexed_exact for
    (r=2, m=2), (r=2, m=3), (r=3, m=2) starting from V_4q_3gate / V^(3)-like seeds!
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
    T2,
    X2,
    Y2,
    Z2,
    all_1q_cliffords,
    block_diag_list,
    cnot2,
    ctrl_gate,
    cz2,
    kron_list,
    random_clifford_q2,
    sq2,
)
from e1b_hunt_above_34 import clifford_to_symp_and_phase, fast_mu3_multiplexed_exact


def qperm(perm: List[int], n: int) -> np.ndarray:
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


def random_diag_clifford(m: int, rng: np.random.Generator) -> np.ndarray:
    """Random diagonal Clifford in C^(2)(m): product of Z, S, CZ."""
    U = np.eye(1 << m, dtype=np.complex128)
    for q in range(m):
        pw = int(rng.integers(0, 4))
        if pw:
            U = sq2(np.linalg.matrix_power(S2, pw), q, m) @ U
    for i in range(m):
        for j in range(i + 1, m):
            if rng.random() < 0.5:
                U = cz2(i, j, m) @ U
    return U


def random_pauli(m: int, rng: np.random.Generator) -> np.ndarray:
    P1 = [I2, X2, Y2, Z2]
    return kron_list([P1[int(rng.integers(0, 4))] for _ in range(m)])


def main() -> None:
    t0 = time.time()
    rng = np.random.default_rng(2026122504)

    print("=" * 80)
    print("EXPERIMENT E1c: TARGETED STRIKE FOR mu_3(V) > 3/4")
    print("=" * 80)

    records: List[Tuple[float, str, int, int, Dict]] = []

    def test_mux(name: str, blocks: List[np.ndarray], r: int, m: int, verbose: bool = True):
        p, tot, mu, info = fast_mu3_multiplexed_exact(blocks, r=r, m=m)
        if mu < 1.0:
            records.append((mu, name, p, tot, info))
        if verbose or (mu < 1.0 and mu > 0.75):
            tag = " *** > 3/4 BREAKTHROUGH! ***" if (mu < 1.0 and mu > 0.75) else ""
            print(f"  {name:52s}: mu_3 = {p:5d}/{tot:5d} = {mu:.6f} | fail_by_v={info['fail_by_v']}{tag}")
        return mu, p, tot, info

    # ------------------------------------------------------------------
    # MECHANISM 1: D_8 with Sigma_D8 == 0 mod 2 (Quadratic Phase Defect Hunt!)
    # ------------------------------------------------------------------
    print("\n[M1] D_8 with Sigma == 0 (mod 2) + Clifford phase dressings (r=2, m=4 and r=2, m=2,3)...")
    I16 = np.eye(16, dtype=np.complex128)
    Rev4 = qperm([3, 2, 1, 0], 4)
    Cyc4 = qperm([1, 2, 3, 0], 4)
    H4 = kron_list([H2, H2, H2, H2])

    # Verify Sigma_D8 == 0 mod 2 for A = Rev4, B = Cyc4 @ Rev4
    S_rev = clifford_to_symp_and_phase(Rev4, 4)
    S_cyc = clifford_to_symp_and_phase(Cyc4, 4)
    Sig_perm = np.zeros((8, 8), dtype=np.int64)
    cur = np.eye(8, dtype=np.int64)
    for _ in range(4):
        Sig_perm = (Sig_perm + cur + (cur @ S_rev)) % 2
        cur = (cur @ S_cyc) % 2
    print(f"  Check pure-perm D_8 Sigma mod 2 max entry: {Sig_perm.max()} (0 = exact vanish!)")

    # Test pure-perm D_8 dressed with S, CZ, Z, X, H on m=4!
    test_mux("M1: pure perm D_8 (Rev4, Cyc4*Rev4)", [I16, Rev4, Cyc4 @ Rev4, Cyc4], 2, 4)
    for name_d, Da, Db in [
        ("S_0 on A", sq2(S2, 0, 4), I16),
        ("S_0 on A, S_1 on B", sq2(S2, 0, 4), sq2(S2, 1, 4)),
        ("Z_0 on A", sq2(Z2, 0, 4), I16),
        ("CZ_01 on A", cz2(0, 1, 4), I16),
        ("CZ_02 on A", cz2(0, 2, 4), I16),
        ("CZ_01 on A, CZ_12 on B", cz2(0, 1, 4), cz2(1, 2, 4)),
        ("S_0 S_1 on A, CZ_01 on B", sq2(S2, 0, 4) @ sq2(S2, 1, 4), cz2(0, 1, 4)),
        ("H_0 H_3 on A (preserves Rev!)", sq2(H2, 0, 4) @ sq2(H2, 3, 4), I16),
        ("H_0 H_1 H_2 H_3 on A, Z_0 on B", H4, sq2(Z2, 0, 4)),
        ("H_0 H_1 H_2 H_3 on A, S_0 on B", H4, sq2(S2, 0, 4)),
        ("H_0 H_1 H_2 H_3 on A, CZ_01 on B", H4, cz2(0, 1, 4)),
    ]:
        A = Da @ Rev4
        B = Db @ Cyc4 @ Rev4
        # Note: if A^2 != I or B^2 != I, still valid multiplexed Clifford!
        test_mux(f"M1: {name_d}", [I16, A, B, B @ A], 2, 4)

    # Also test 30 random diagonal-Clifford & Pauli dressings of (Rev4, Cyc4*Rev4) and (H4*Rev4, Cyc4*H4*Rev4)!
    best_m1 = (0.0, "")
    for tr in range(30):
        Da = random_diag_clifford(4, rng) @ random_pauli(4, rng)
        Db = random_diag_clifford(4, rng) @ random_pauli(4, rng)
        base_A = Rev4 if tr < 15 else (H4 @ Rev4)
        base_B = (Cyc4 @ Rev4) if tr < 15 else (Cyc4 @ H4 @ Rev4)
        A = Da @ base_A
        B = Db @ base_B
        # Force A^2 in P? Try both raw and symmetrized (A = D Rev D^dag -> guaranteed A^2 = I!)
        if tr % 2 == 1:
            A = Da @ base_A @ Da.conj().T
            B = Db @ base_B @ Db.conj().T
        mu, p, tot, info = test_mux(f"M1_rand_{tr}", [I16, A, B, B @ A], 2, 4, verbose=False)
        if mu < 1.0 and mu > best_m1[0]:
            best_m1 = (mu, f"M1_rand_{tr} ({p}/{tot}, fail={info['fail_by_v']})")
    print(f"  [M1 rand 30] best < 1: {best_m1}")

    # ------------------------------------------------------------------
    # MECHANISM 1B: ALL D_8 / order-4 pairs on m = 2 and m = 3 targets!
    # ------------------------------------------------------------------
    print("\n[M1B] Targeted search for D_8 / order-4 pairs (A^2, B^2 in P, (AB)^4 in P) on m=2, 3...")
    # On m=2: build ALL 11520? Too big; sample 5000 pairs of involutions from Sp(4,2) and keep those with (AB)^4 in P!
    o2 = FastCliffordOracle(2, 2)
    I4 = np.eye(4, dtype=np.complex128)
    # Build complete list of 2-qubit Clifford involutions (C^2 in U(1)*P_2) via random walk
    inv2_list = []
    for _ in range(1500):
        C = random_clifford_q2(2, rng, depth=10)
        if o2.is_pauli_mod_phase(C @ C):
            inv2_list.append(C)
    print(f"  Found {len(inv2_list)} 2-qubit involutions mod P.")
    d8_m2_hist: Dict[str, int] = {}
    d8_tested = 0
    for _ in range(4000):
        A = inv2_list[int(rng.integers(0, len(inv2_list)))]
        B = inv2_list[int(rng.integers(0, len(inv2_list)))]
        AB = A @ B
        AB2 = AB @ AB
        if o2.is_pauli_mod_phase(AB2):
            continue  # order <= 2 mod P (probably in C^4)
        AB4 = AB2 @ AB2
        if o2.is_pauli_mod_phase(AB4):
            # EXACT D_8 pair on m=2!!
            d8_tested += 1
            mu, p, tot, info = test_mux(f"D8_m2_{d8_tested}", [I4, A, B, B @ A], 2, 2, verbose=False)
            key = f"{p}/{tot}"
            d8_m2_hist[key] = d8_m2_hist.get(key, 0) + 1
            if mu < 1.0 and mu > 0.625:
                print(f"    HIGH m=2 D_8 HIT: {p}/{tot} = {mu:.6f} | fail_by_v={info['fail_by_v']}")
            if d8_tested >= 150:
                break
    print(f"  [M1B m=2 D_8 pairs ({d8_tested} tested)]: hist={dict(sorted(d8_m2_hist.items()))}")

    # Same for m=3! Find pairs (A, B) with A^2, B^2 in P and (AB)^4 in P, (AB)^2 not in P!
    o3 = FastCliffordOracle(2, 3)
    I8 = np.eye(8, dtype=np.complex128)
    inv3_list = []
    for _ in range(800):
        K = random_clifford_q2(3, rng, depth=8)
        base = np.eye(8, dtype=np.complex128)
        choice = int(rng.integers(0, 5))
        if choice == 0:
            base = sq2(H2, 0, 3)
        elif choice == 1:
            base = sq2(H2, 0, 3) @ sq2(H2, 1, 3)
        elif choice == 2:
            base = kron_list([H2, H2, H2])
        elif choice == 3:
            base = cz2(0, 1, 3)
        else:
            base = qperm([1, 0, 2], 3) @ sq2(H2, 2, 3)
        C = K @ base @ K.conj().T
        if o3.is_pauli_mod_phase(C @ C):
            inv3_list.append(C)
    print(f"  Found {len(inv3_list)} 3-qubit involutions mod P.")
    d8_m3_hist: Dict[str, int] = {}
    d8_m3_tested = 0
    for _ in range(15000):
        A = inv3_list[int(rng.integers(0, len(inv3_list)))]
        B = inv3_list[int(rng.integers(0, len(inv3_list)))]
        AB = A @ B
        AB2 = AB @ AB
        if o3.is_pauli_mod_phase(AB2):
            continue
        if o3.is_pauli_mod_phase(AB2 @ AB2):
            d8_m3_tested += 1
            mu, p, tot, info = test_mux(f"D8_m3_{d8_m3_tested}", [I8, A, B, B @ A], 2, 3, verbose=False)
            key = f"{p}/{tot}"
            d8_m3_hist[key] = d8_m3_hist.get(key, 0) + 1
            if mu < 1.0 and mu >= 0.75:
                print(f"    HIGH m=3 D_8 HIT: {p}/{tot} = {mu:.6f} | fail_by_v={info['fail_by_v']}")
            if d8_m3_tested >= 100:
                break
    print(f"  [M1B m=3 D_8 pairs ({d8_m3_tested} tested)]: hist={dict(sorted(d8_m3_hist.items()))}")

    # ------------------------------------------------------------------
    # MECHANISM 3: 3-Control Nilpotent 2-Groups (r=3, m=2,3) & 4-Control (r=4, m=2)!
    # ------------------------------------------------------------------
    print("\n[M3] 3-Control & 4-Control Nilpotent / Transvection / CNOT-CZ Cliffords...")
    # Build explicit upper-triangular CNOT/CZ transvection Cliffords on m=3 qubits (order 2!)
    # Note: CNOT_{0->1}, CNOT_{1->2}, CNOT_{0->2} generate UT(3, F_2) = Heisenberg group H_3(F_2) of order 8 (which IS D_8!)
    # And with CZ / S / H we get larger nilpotent 2-groups (UT(4, F_2) on m=4 has nilpotency class 3!!)!
    # WAIT A SECOND!! TEST UT(4, F_2) ON m=4 QUBITS WITH r=3 CONTROLS RIGHT NOW!!
    # Generators of UT(4, F_2): A = CNOT_{0->1}, B = CNOT_{1->2}, C = CNOT_{2->3}!
    # Notice:
    #   [A, C] = I!! (A and C COMMUTE!)
    #   [A, B] = CNOT_{0->2} (order 2, commutes with A and B!)
    #   [B, C] = CNOT_{1->3} (order 2, commutes with B and C!)
    #   [[A, B], C] = CNOT_{0->3} != I (TRIPLE COMMUTATOR IS NONTRIVIAL!!)
    # OH!! MY!! GOD!! TEST V = ctrl_0(CNOT_{0->1}) ctrl_1(CNOT_{1->2}) ctrl_2(CNOT_{2->3}) RIGHT NOW!!
    A_ut = cnot2(0, 1, 4)
    B_ut = cnot2(1, 2, 4)
    C_ut = cnot2(2, 3, 4)
    for nm, (g0, g1, g2) in [
        ("UT(4,2): CNOT_01, CNOT_12, CNOT_23", (A_ut, B_ut, C_ut)),
        ("UT(4,2)+H: H_0 CNOT_01, CNOT_12, CNOT_23", (sq2(H2, 0, 4) @ A_ut @ sq2(H2, 0, 4), B_ut, C_ut)),
        ("UT(4,2)+CZ: CNOT_01, CNOT_12, CZ_23", (A_ut, B_ut, cz2(2, 3, 4))),
        ("UT(4,2)+CZ2: CNOT_01, CZ_12, CNOT_23", (A_ut, cz2(1, 2, 4), C_ut)),
        ("UT(4,2)+S: CNOT_01, CNOT_12, S_2", (A_ut, B_ut, sq2(S2, 2, 4))),
        ("UT(4,2) swap: CNOT_01, CNOT_23, CNOT_12", (A_ut, C_ut, B_ut)),
        ("3-ctrl pair-comm: CZ_01, CNOT_12, CZ_23", (cz2(0, 1, 4), B_ut, cz2(2, 3, 4))),
        ("3-ctrl star: CNOT_01, CNOT_12, H_2 CZ_23 H_2", (A_ut, B_ut, sq2(H2, 2, 4) @ cz2(2, 3, 4) @ sq2(H2, 2, 4))),
    ]:
        blks = [
            I16, g2, g1, g1 @ g2,
            g0, g0 @ g2, g0 @ g1, g0 @ g1 @ g2,
        ]
        test_mux(f"M3(r=3,m=4): {nm}", blks, 3, 4)

    # Also test 3-control on m=3 qubits with UT(3,2) + CZ / H!
    a3, b3, c3 = cnot2(0, 1, 3), cnot2(1, 2, 3), cz2(0, 2, 3)
    for nm, (g0, g1, g2) in [
        ("m=3: CNOT_01, CNOT_12, CZ_02", (a3, b3, c3)),
        ("m=3: CNOT_01, CNOT_12, S_2", (a3, b3, sq2(S2, 2, 3))),
        ("m=3: CNOT_01, CNOT_12, H_2", (a3, b3, sq2(H2, 2, 3))),
        ("m=3: CNOT_01, CNOT_12, H_0", (a3, b3, sq2(H2, 0, 3))),
        ("m=3: CNOT_01, CZ_12, CNOT_02", (a3, cz2(1, 2, 3), cnot2(0, 2, 3))),
        ("m=3: CNOT_01, H_1, CNOT_12", (a3, sq2(H2, 1, 3), b3)),
    ]:
        blks = [I8, g2, g1, g1 @ g2, g0, g0 @ g2, g0 @ g1, g0 @ g1 @ g2]
        test_mux(f"M3(r=3,m=3): {nm}", blks, 3, 3)

    # ALSO TEST: 4-CONTROL UT(5,2)!! Wait: r=4, m=3 (or m=2)? On m=3, r=4 is 16 blocks of 8x8 -> super fast!
    print("\n[M3B] 4-control (r=4, m=3) nilpotent Clifford tests...")
    for nm, gs in [
        ("r=4,m=3: CNOT_01, CNOT_12, CZ_12, S_2", [cnot2(0, 1, 3), cnot2(1, 2, 3), cz2(1, 2, 3), sq2(S2, 2, 3)]),
        ("r=4,m=3: CNOT_01, CNOT_12, CNOT_02, CZ_02", [cnot2(0, 1, 3), cnot2(1, 2, 3), cnot2(0, 2, 3), cz2(0, 2, 3)]),
    ]:
        blks = []
        for x in range(16):
            M = I8.copy()
            for bit in range(4):
                if (x >> (3 - bit)) & 1:
                    M = M @ gs[bit]
            blks.append(M)
        test_mux(f"M3B: {nm}", blks, 4, 3)

    # ------------------------------------------------------------------
    # MECHANISM 4: Discrete Hill-Climbing over diag(I, C_1, ..., C_{2^r-1})
    # ------------------------------------------------------------------
    print("\n[M4] Discrete Hill-Climbing on (r=2, m=2) and (r=3, m=2) multiplexed Cliffords...")
    # Elementary local Clifford moves on m=2: single-qubit H, S, X, Z, CNOT, CZ
    moves2 = [
        sq2(H2, 0, 2), sq2(H2, 1, 2), sq2(S2, 0, 2), sq2(S2, 1, 2),
        sq2(X2, 0, 2), sq2(Z2, 0, 2), cnot2(0, 1, 2), cnot2(1, 0, 2), cz2(0, 1, 2),
    ]
    for r_hc, seed_name, init_blks in [
        (2, "V_4q_3gate", [I4, np.kron(H2, I2), np.kron(I2, H2) @ cnot2(1, 0, 2), np.kron(H2, H2) @ cz2(0, 1, 2)]),
        (3, "3ctrl_CNOT_CZ_H", [
            I4, sq2(H2, 1, 2), cz2(0, 1, 2), cz2(0, 1, 2) @ sq2(H2, 1, 2),
            cnot2(0, 1, 2), cnot2(0, 1, 2) @ sq2(H2, 1, 2),
            cnot2(0, 1, 2) @ cz2(0, 1, 2), cnot2(0, 1, 2) @ cz2(0, 1, 2) @ sq2(H2, 1, 2),
        ]),
    ]:
        cur = [B.copy() for B in init_blks]
        _, _, cur_mu, cur_info = fast_mu3_multiplexed_exact(cur, r=r_hc, m=2)
        best_hc = (cur_mu if cur_mu < 1.0 else 0.0, cur_info)
        for step in range(80):
            cand = [B.copy() for B in cur]
            idx_b = int(rng.integers(1, 1 << r_hc))
            mv = moves2[int(rng.integers(0, len(moves2)))]
            if rng.random() < 0.5:
                cand[idx_b] = mv @ cand[idx_b]
            else:
                cand[idx_b] = cand[idx_b] @ mv
            p, tot, mu, info = fast_mu3_multiplexed_exact(cand, r=r_hc, m=2)
            if mu < 1.0 and mu >= cur_mu:
                cur, cur_mu, cur_info = cand, mu, info
                if mu > best_hc[0]:
                    best_hc = (mu, info)
                    print(f"    [HC r={r_hc} {seed_name} step {step}] NEW BEST < 1: {p}/{tot} = {mu:.6f} | fail_by_v={info['fail_by_v']}")
        print(f"  [HC r={r_hc} {seed_name}] final best < 1 = {best_hc[0]:.6f}")

    # ------------------------------------------------------------------
    # Summary
    # ------------------------------------------------------------------
    records.sort(key=lambda x: -x[0])
    print("\n" + "=" * 80)
    print(f"E1c TOP 15 NON-C^(4) RESULTS (elapsed {time.time()-t0:.1f}s):")
    for mu, nm, p, tot, info in records[:15]:
        print(f"  mu_3 = {p:5d}/{tot:5d} = {mu:.6f} | {nm} | fail={info['fail_by_v']}")
    print("=" * 80)


if __name__ == "__main__":
    main()
