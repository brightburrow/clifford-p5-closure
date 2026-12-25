#!/usr/bin/env python3
"""
Experiment E1e: Fast Exact F_3-Symplectic Probe for Qutrit (p=3) Analogues of V^(3)!
Checks whether ANY 2-control multiplexed qutrit Clifford V = ctrl_0(B) ctrl_1(A)
over m = 2, 3, 4, 9 target qutrits (including Heisenberg H_3(F_3), C_9 rtimes C_3,
and our De Silva V_{p=3} at k=4!) can exceed mu_3 = 1/3 (e.g. 5/9, 7/9, 8/9)!
"""

from __future__ import annotations

import numpy as np


def symp_qutrit_mu_L(A: np.ndarray, B: np.ndarray, L: int, n_rand: int = 1000, seed: int = 7) -> dict:
    """
    Exact F_3-symplectic check of mu_L(V) for V = diag(A^a B^b)_{(a,b) in F_3^2}
    where A, B in Sp(2m, F_3) (with J = [[0, I], [-I, 0]]).
    For p = 3, inverse of S in Sp(2m, F_3) is (-J) S^T J mod 3.
    """
    dim = A.shape[0]
    m = dim // 2
    I = np.eye(dim, dtype=np.int64)
    J = np.zeros((dim, dim), dtype=np.int64)
    J[:m, m:] = np.eye(m, dtype=np.int64)
    J[m:, :m] = (-np.eye(m, dtype=np.int64)) % 3

    def inv_sp(S):
        return ((-J) @ S.T @ J) % 3

    # Verify symplectic
    assert np.array_equal((A.T @ J @ A) % 3, J), "A not symplectic!"
    assert np.array_equal((B.T @ J @ B) % 3, J), "B not symplectic!"

    Ap = [I, A % 3, (A @ A) % 3]
    Bp = [I, B % 3, (B @ B) % 3]
    # Blocks indexed by x = 3*a + b in 0..8
    C = [(Ap[a] @ Bp[b]) % 3 for a in range(3) for b in range(3)]
    Cinv = [inv_sp(M) for M in C]

    def add3(x, v):
        ax, bx = divmod(x, 3)
        av, bv = divmod(v, 3)
        return 3 * ((ax + av) % 3) + ((bx + bv) % 3)

    def mul_blk(b1, b2):
        return ((b1[0] + b1[1] @ b2[0]) % 3, (b1[1] @ b2[1]) % 3)

    def inv_blk(b):
        a, G = b
        Gi = inv_sp(G)
        return ((-Gi @ a) % 3, Gi)

    def is_affine_vec_f3(vecs):
        # vecs[3*a + b] is affine in (a,b) over F_3 iff vecs[3a+b] == v00 + a*(v10-v00) + b*(v01-v00) mod 3
        v00, v01, v10 = vecs[0], vecs[1], vecs[3]
        da = (v10 - v00) % 3
        db = (v01 - v00) % 3
        for a in range(3):
            for b in range(3):
                if not np.array_equal((v00 + a * da + b * db) % 3, vecs[3 * a + b]):
                    return False
        return True

    def is_deg2_mat_f3(mats):
        # mats[3a+b] has degree <= 2 in (a, b) over F_3 iff sum_{a,b} c_{a,b} mats[3a+b] vanishes for deg >= 3
        # Monomials of deg 3, 4 on F_3^2: a^2 b, a b^2, a^2 b^2!
        # Wait: by finite differences:
        #   Delta_a^2 Delta_b (f) = 0, Delta_a Delta_b^2 (f) = 0, Delta_a^2 Delta_b^2 (f) = 0!
        # Equivalently: f(a,b) - f(a,0) ... let's check directly via 2nd/3rd finite differences!
        # Wait: in F_3, Delta_a(f)(a,b) = f(a+1,b) - f(a,b), Delta_a^2(f)(a,b) = f(a+2,b) - 2f(a+1,b) + f(a,b) = f(0,b)+f(1,b)+f(2,b)!
        # So Delta_a^2(f)(b) = sum_a f(a,b) must be CONSTANT in b (for deg(a^2 b)=0 and deg(a^2 b^2)=0)!
        # And Delta_b^2(f)(a) = sum_b f(a,b) must be CONSTANT in a (for deg(a b^2)=0 and deg(a^2 b^2)=0)!
        sa = [(mats[b] + mats[3 + b] + mats[6 + b]) % 3 for b in range(3)]
        if not (np.array_equal(sa[0], sa[1]) and np.array_equal(sa[0], sa[2])):
            return False
        sb = [(mats[3 * a] + mats[3 * a + 1] + mats[3 * a + 2]) % 3 for a in range(3)]
        if not (np.array_equal(sb[0], sb[1]) and np.array_equal(sb[0], sb[2])):
            return False
        return True

    def is_symp_C1(blks):
        return all(np.array_equal(G, I) for _, G in blks) and all(
            np.array_equal(a, blks[0][0]) for a, _ in blks
        )

    def is_symp_C2(blks):
        G0 = blks[0][1]
        if not all(np.array_equal(G, G0) for _, G in blks):
            return False
        return is_affine_vec_f3([a for a, _ in blks])

    def symp_in_CL(blks, lv: int) -> bool:
        if lv == 1:
            return is_symp_C1(blks)
        if lv == 2:
            return is_symp_C2(blks)
        if lv == 3:
            # Target Pauli conj gives oplus_x W_{G_x q}, which is in C^(2) iff x -> G_x is affine in (a,b)!
            # Wait: check! In C^(2), oplus_x W_{v_x} in C^(2) iff v_x is affine in x!
            # So for M in C^(3), M W_q M^dag in C^(2) for all q iff x -> G_x is AFFINE in (a,b)!
            if not is_affine_vec_f3([G for _, G in blks]):
                return False
        if lv == 4:
            # M W_q M^dag in C^(3) iff x -> G_x has deg <= 2 in (a,b)!
            if not is_deg2_mat_f3([G for _, G in blks]):
                return False
        # Control shifts X_0 (add v=3) and X_1 (add v=1)
        for dv in (1, 3):
            nxt = [mul_blk(blks[x], inv_blk(blks[add3(x, dv)])) for x in range(9)]
            if not symp_in_CL(nxt, lv - 1):
                return False
        return True

    rng = np.random.default_rng(seed)
    pass_by_v = {}
    for v in range(9):
        n_pass = 0
        for _ in range(n_rand):
            p = rng.integers(0, 3, size=dim, dtype=np.int64)
            blks = [((C[x] @ p) % 3, (C[x] @ Cinv[add3(x, v)]) % 3) for x in range(9)]
            if symp_in_CL(blks, L):
                n_pass += 1
        pass_by_v[v] = (n_pass, n_rand)
    mu = sum(x[0] for x in pass_by_v.values()) / (9 * n_rand)
    return {"L": L, "mu": mu, "pass_by_v": pass_by_v}


def main() -> None:
    print("=" * 80)
    print("EXPERIMENT E1e: F_3-SYMPLECTIC PROBE OF QUTRIT (p=3) V^(3) ANALOGUES & V_{p=3}")
    print("=" * 80)

    # Helper to build symplectic matrices in Sp(2m, F_3)
    def symp_SUM(c, t, m):
        # |x_c, x_t> -> |x_c, x_t + x_c>: X_c -> X_c X_t, Z_t -> Z_t Z_c^{-1}
        S = np.eye(2 * m, dtype=np.int64)
        S[c, t] = (-1) % 3      # Z_t -> Z_t - Z_c (u-part)
        S[m + t, m + c] = 1     # X_c -> X_c + X_t (v-part)
        return S

    def symp_CZ(a, b, m):
        # X_a -> X_a Z_b, X_b -> X_b Z_a
        S = np.eye(2 * m, dtype=np.int64)
        S[b, m + a] = 1
        S[a, m + b] = 1
        return S

    def symp_P(q, m):
        # diag(1, 1, w3): X_q -> Z_q X_q (mod phase)
        S = np.eye(2 * m, dtype=np.int64)
        S[q, m + q] = 1
        return S

    def symp_F(q, m):
        # X -> Z, Z -> X^{-1} (so u_out = v_in, v_out = -u_in)
        S = np.eye(2 * m, dtype=np.int64)
        S[q, q] = 0
        S[m + q, m + q] = 0
        S[q, m + q] = 1
        S[m + q, q] = 2
        return S

    def symp_cyc(m):
        S = np.zeros((2 * m, 2 * m), dtype=np.int64)
        for i in range(m):
            S[(i + 1) % m, i] = 1
            S[m + (i + 1) % m, m + i] = 1
        return S

    # 1. Exact De Silva V_{p=3} (5 qutrits, m=3):
    #    A = F_0^dag P_0^{-1} F_0, B = Scyc_3 * P_2
    F0 = symp_F(0, 3)
    P0inv = (symp_P(0, 3) @ symp_P(0, 3)) % 3
    F0inv = (F0 @ F0 @ F0) % 3
    A_v3 = (F0inv @ P0inv @ F0) % 3
    B_v3 = (symp_cyc(3) @ symp_P(2, 3)) % 3
    print("\n[1] De Silva Theorem 1 V_{p=3} (5 qutrits, r=2, m=3):")
    for L in (3, 4, 5):
        r = symp_qutrit_mu_L(B_v3, A_v3, L, n_rand=300)
        print(f"  L={L}: mu_{L} = {r['mu']:.6f} | pass_by_v={r['pass_by_v']}")

    # 2. Heisenberg H_3(F_3) on m=3 qutrits (order 27, exponent 3!)
    print("\n[2] Heisenberg H_3(F_3) and 3-groups on m=3 qutrits (n=5 qutrits):")
    cases_m3 = [
        ("H3: SUM_01, SUM_12", symp_SUM(0, 1, 3), symp_SUM(1, 2, 3)),
        ("H3+F: F_0 SUM_01 F_0^-1, SUM_12", (F0 @ symp_SUM(0, 1, 3) @ F0inv) % 3, symp_SUM(1, 2, 3)),
        ("Cyc3, SUM_01", symp_cyc(3), symp_SUM(0, 1, 3)),
        ("Cyc3, CZ_01", symp_cyc(3), symp_CZ(0, 1, 3)),
        ("Cyc3, P_0", symp_cyc(3), symp_P(0, 3)),
        ("Cyc3*P_2, P_0", (symp_cyc(3) @ symp_P(2, 3)) % 3, symp_P(0, 3)),
        ("F^3*Cyc3, P_0", (symp_F(0,3)@symp_F(1,3)@symp_F(2,3)@symp_cyc(3))%3, symp_P(0,3)),
    ]
    for nm, A, B in cases_m3:
        r3 = symp_qutrit_mu_L(A, B, 3, n_rand=300)
        r4 = symp_qutrit_mu_L(A, B, 4, n_rand=300)
        print(f"  {nm:35s} | mu_3={r3['mu']:.5f} {list(x[0] for x in r3['pass_by_v'].values())} | mu_4={r4['mu']:.5f}")

    # 3. EXACT p=3 ANALOGUE OF V^(3) ON m = 9 QUTRITS (C_9 rtimes C_3 / 3-group of order 27)!
    # Wait: on m=9 qutrits, Cyc_9 has order 9, and let's test (A, B) with A^3 = B^3 = I and (BA)^9 = I!
    # Wait: how to build A^3 = I, B^3 = I with (BA)^9 = I?
    # Look at Wreath product C_3 wr C_3 (order 81, Sylow 3-subgroup of S_9!):
    #   S_block: shifts the 3 blocks of 3 qutrits (0,1,2)->(3,4,5)->(6,7,8)->(0,1,2) (order 3!)
    #   T_0: cycles (0,1,2) inside block 0 ONLY (order 3!)
    #   Check: (S_block * T_0) is a SINGLE 9-CYCLE (0->3->6->1->4->7->2->5->8->0) of EXACT ORDER 9!!
    #   AND add F^{\otimes 9} or P on qutrits so Sigma != 0 mod 3!
    print("\n[3] Wreath product C_3 wr C_3 (Sylow 3-subgp of S_9, order 81, ord(A)=ord(B)=3, ord(BA)=9) on m=9 qutrits!!")
    def perm_symp(perm, m):
        S = np.zeros((2 * m, 2 * m), dtype=np.int64)
        for i, j in enumerate(perm):
            S[j, i] = 1
            S[m + j, m + i] = 1
        return S
    S_blk = perm_symp([3, 4, 5, 6, 7, 8, 0, 1, 2], 9)
    T_0 = perm_symp([1, 2, 0, 3, 4, 5, 6, 7, 8], 9)
    # Check orders!
    I18 = np.eye(18, dtype=np.int64)
    assert np.array_equal(np.linalg.matrix_power(S_blk, 3) % 3, I18)
    assert np.array_equal(np.linalg.matrix_power(T_0, 3) % 3, I18)
    assert not np.array_equal(np.linalg.matrix_power(S_blk @ T_0, 3) % 3, I18)
    assert np.array_equal(np.linalg.matrix_power(S_blk @ T_0, 9) % 3, I18)
    # Dress T_0 with P_0 (still order 3? Wait: (T_0 P_0)^3 = P_0 P_1 P_2 != I, order 9! Instead dress with P_0 P_1^2!)
    # Check (T_0 * P_0 * P_1^2)^3: on (0,1,2) sums to P_0 P_1^2 + P_1 P_2^2 + P_2 P_0^2 = I (EXACT ORDER 3!)
    P0_P1inv = (symp_P(0, 9) @ symp_P(1, 9) @ symp_P(1, 9)) % 3
    T0_dr = (T_0 @ P0_P1inv) % 3
    assert np.array_equal(np.linalg.matrix_power(T0_dr, 3) % 3, I18)
    # Also dress S_blk with CZ or P_all?
    for nm, A, B in [
        ("C3 wr C3 pure perm (S_blk, T_0)", S_blk, T_0),
        ("C3 wr C3 dressed (S_blk, T_0 P_0 P_1^-1)", S_blk, T0_dr),
        ("C3 wr C3 + F_0 (S_blk, F_0 T_0 F_0^-1)", S_blk, (symp_F(0,9) @ T_0 @ np.linalg.matrix_power(symp_F(0,9), 3)) % 3),
        ("C3 wr C3 (T_0, S_blk)", T_0, S_blk),
        ("C3 wr C3 (T0_dr, S_blk)", T0_dr, S_blk),
    ]:
        r3 = symp_qutrit_mu_L(A, B, 3, n_rand=180)
        r4 = symp_qutrit_mu_L(A, B, 4, n_rand=180)
        print(f"  {nm:42s} | mu_3={r3['mu']:.5f} {list(x[0] for x in r3['pass_by_v'].values())} | mu_4={r4['mu']:.5f}")


if __name__ == "__main__":
    main()
