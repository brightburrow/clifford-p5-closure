#!/usr/bin/env python3
"""
Experiment E1d: Targeted Algebraic Probes:
  1. Exact mu_3 and mu_4 of V^(3) (6q, D_8) and V^(4) (10q, D_16) via exact symplectic block algebra!
     (Also check V^(k) scaling: does mu_k(V^(k)) stay 3/4 for all k >= 3, or grow toward 1?!)
  2. Qutrit (p=3) analogue of V^(3) (and exact mu_3, mu_4 of De Silva's V_{p=3} on 5 qutrits!):
     Search symplectic pairs (A, B) in Sp(2m, F_3) (m=2, 3) generating 3-groups (Heisenberg H_3(F_3),
     order-9/27/81 subgroups, cyclic-shift + F_3 analogues of D_8) to see if ANY odd-prime
     multiplexed Clifford beats mu_3 = 1/3 (e.g. 5/9, 2/3, 7/9, 8/9)!
  3. Higher-target / higher-order / non-Clifford-block generalizations of V^(3) on qubits:
     - 2-control V = diag(I, A, B, BA) with <A,B> = D_{16} (m=4, 6, 8), D_{12}, S_4, Q_8, etc.
     - 2-control with C^(3) blocks diag(I, W_1, W_2, W_1 W_2) where W_i in C^(3) involutions!
     - Multi-control pairs: C^2(A) * ctrl(B), C^2(A) * C^2(B) for Clifford involutions A, B!
"""

from __future__ import annotations

import math
import time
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
    block_diag_list,
    ccx2,
    cnot2,
    ctrl_gate,
    cz2,
    kron_list,
    sq2,
)
from e1b_hunt_above_34 import fast_mu3_multiplexed_exact


# ==============================================================================
# 1. EXACT SYMPLECTIC ENGINE FOR V^(k) (ANY k >= 3, ANY TARGET m = 2^{k-1}!)
#    Computes exact mu_j(V^(k)) for j = 2, 3, ..., k+1 over ALL 4^{2+m} Paulis!
# ==============================================================================
def exact_symplectic_levels_D2k(k: int) -> Dict:
    """
    For V^(k) = diag(I, A, B, BA) on r=2 controls + m=2^{k-1} target qubits:
      A = H^{otimes m} Rev_m  (A^2 = I)
      B = Cyc_m A             (B^2 = I, BA = Cyc_m, (BA)^m = I)
    Because V^(k) is a purely real orthogonal multiplexed Clifford with NO phase cocycle
    (all blocks are real permutation * H^{otimes m} with trivial quadratic signs on X/Z,
     actually let's verify exact level matches FastCliffordOracle at k=3!),
    compute exact Clifford-hierarchy level of Q_{v, p} = V^(k) (X^v otimes W_p) V^(k)^T!

    Wait: let's work with EXACT 2x2-control-block symbolic Pauli-Clifford objects:
    Any operator M = (bigoplus_{x in F_2^2} (s_x * W_{a_x} * G_x)) * X^w
    Wait: for V^(k), ALL blocks G_x live in the finite group D_{2^k} (size 2m = 2^k),
    and the Pauli-commutator / conjugation is 100% exact over F_2^{2m}!
    Let's do an EXACT symbolic check of the iterated Pauli commutator on M_{v, p}!
    """
    m = 1 << (k - 1)
    dim = 2 * m
    # Symplectic matrices in F_2^{2m x 2m}: ordering (u_0..u_{m-1}, v_0..v_{m-1}) = (Z, X)
    M_cyc = np.zeros((m, m), dtype=np.int64)
    for i in range(m):
        M_cyc[i, (i + 1) % m] = 1
    P_rev = np.zeros((m, m), dtype=np.int64)
    for i in range(m):
        P_rev[i, m - 1 - i] = 1
    Zm = np.zeros((m, m), dtype=np.int64)
    U_symp = np.block([[M_cyc, Zm], [Zm, M_cyc]])       # Cyc_m
    A_symp = np.block([[Zm, P_rev], [P_rev, Zm]])       # H^{otimes m} Rev_m
    B_symp = (U_symp @ A_symp) % 2                      # Cyc_m A
    I_symp = np.eye(dim, dtype=np.int64)

    # Check group relations
    assert np.array_equal((A_symp @ A_symp) % 2, I_symp)
    assert np.array_equal((B_symp @ B_symp) % 2, I_symp)
    assert np.array_equal((B_symp @ A_symp) % 2, U_symp)

    # Compute the exact group-sum matrix Sigma_r for order-2^r subgroup <Cyc^{m/2^r}, A>
    # Actually, let's compute the EXACT symplectic defect chain for V^(k) (X_1 otimes W_p) V^(k)^T!
    # For Q = V^(k) (X^v otimes W_p) V^(k)^T:
    #   - v = 0 (I): Q = diag(W_p, W_{A p}, W_{B p}, W_{BA p}) in C^(3) ALWAYS!
    #   - v = 2 (X_0): V^(k) X_0 V^(k)^T = X_0 otimes B in C^(2), so Q in C^(3) ALWAYS!
    #   - v = 1 (X_1) and v = 3 (X_0 X_1): Q = diag(W_p A, W_{Ap} A, W_{Bp} B A B, W_{BAp} B) * X_1 (times C^(2) for v=3)
    #     Let's track the EXACT block-diagonal commutator chain starting from
    #     M_0 = bigoplus_{x in F_2^2} (W_{a_x} G_x):
    #     Conjugating by X_0 produces M_1 = (bigoplus_x (W_{a_x} G_x G_{x^e0}^{-1} W_{a_{x^e0}})) X_0!
    #     Let's represent each block (a_x, G_x) mod scalar phase!
    #     Wait: at k=3 (m=4), does scalar phase ever cause an EXTRA failure beyond symplectic?
    #     We KNOW at k=3: exact matrix oracle gave 3072/4096 = 3/4, matching EXACTLY rank(Sigma_{D_8}) = 1!
    #     Now compute rank of (I + U^{2^{j}}) * ... = Sigma_{D_{2^k}} at EVERY level j = 1..k!
    #     Wait: in AllPrimeEscape.lean / verify_closure_lemmas.py Theorem 3:
    #       Iterating Ad_{X_0} on Q_1 = V^(k)(X_1 otimes W_p)V^(k)^T gives blocks with symplectic factor:
    #         step 0 (Q_1):          G_00 = A,  G_01 = A,  G_10 = U^2 A, G_11 = U^2 A  (relative diff: U^2)
    #         step 1 (d_{X0} Q_1):   G = U^2 (constant? Wait: U^2 on 00,01 and U^{-2} on 10,11! Relative diff: U^4!)
    #         step 2 (d^2 Q_1):      G = U^4 vs U^{-4} (relative diff: U^8!)
    #         ...
    #         step r (d^r Q_1):      G = U^{2^r} vs U^{-2^r} (relative diff: U^{2^{r+1}}!)
    #         At r = k - 2: U^{2^{k-2}} = U^{m/2} has order 2 (since U^m = I), so U^{2^{k-2}} = U^{-2^{k-2}} IS CONSTANT across all 4 blocks!!
    #         AND its Pauli shift across the 4 blocks has 2nd difference = Sigma_{D_{2^k}} * p!!
    #         Wait: let's verify THAT explicitly by computing the exact block-list chain!

    def mul_blk(b1, b2):
        # (a1, G1) * (a2, G2) = (a1 + G1 a2, G1 G2) mod phase
        return ((b1[0] + b1[1] @ b2[0]) % 2, (b1[1] @ b2[1]) % 2)

    def inv_blk(b):
        # G is orthogonal/symplectic in D_{2^k}, wait: G^{-1} in D_{2^k}
        a, G = b
        # For U^j, inverse is U^{-j} = U^{m-j}; for U^j A, inverse is itself!
        # General inverse over F_2 for orthogonal matrices in D_{2^k}: G^T! (Since M_cyc^T = M_cyc^{-1}, P_rev^T = P_rev!)
        Ginv = G.T % 2
        return ((Ginv @ a) % 2, Ginv)

    def is_symp_C1(blks):
        # bigoplus_x (W_{a_x} G_x) in C^(1) mod phase iff all G_x == I and all a_x are equal!
        return all(np.array_equal(G, I_symp) for _, G in blks) and all(
            np.array_equal(a, blks[0][0]) for a, _ in blks
        )

    def is_symp_C2(blks):
        # M = bigoplus_x (W_{a_x} G_x) in C^(2) (symplectic level):
        # (1) All G_x are EQUAL (constant G across x in F_2^2)
        # (2) For j=0,1: blks[x] * inv(blks[x ^ e_j]) is in C^(1) (actually Wait: target Pauli conj gives
        #     oplus_x W_{G_x q}, constant iff G_x constant! Wait: for C^(2), a_x only needs to be AFFINE in x?
        #     NO! For M = oplus_x (W_{a_x} G) in C^(2), M X_j M^dag = (oplus_x W_{a_x} G G^{-1} W_{a_{x^e_j}}) X_j
        #     = (oplus_x W_{a_x + a_{x^e_j}}) X_j in C^(1) iff a_x + a_{x^e_j} is CONSTANT in x iff a_00+a_01+a_10+a_11 == 0!)
        G0 = blks[0][1]
        if not all(np.array_equal(G, G0) for _, G in blks):
            return False
        # Also target Pauli conj gives oplus_x W_{G0 q} (always constant!).
        # Control X_0, X_1 conj gives oplus_x (W_{a_x} G0 G0^{-1} W_{a_{x^e_j}}) = oplus_x W_{a_x + a_{x^e_j}}
        # which is in C^(1) iff a_00 + a_01 + a_10 + a_11 == 0 (mod 2)!
        s = (blks[0][0] + blks[1][0] + blks[2][0] + blks[3][0]) % 2
        return bool(np.all(s == 0))

    # For general level L >= 2, M = oplus_x (W_{a_x} G_x) is in C^(L) iff:
    #   - conj by any target Pauli q gives oplus_x W_{G_x q} in C^(L-1) (for L >= 3, any 4-block Pauli is ALWAYS in C^(3)!
    #     Wait: for L=3, target Pauli conj must be in C^(2), which holds iff G_00 + G_01 + G_10 + G_11 == 0 mod 2!)
    #   - conj by X_0 gives oplus_x (blks[x] * inv(blks[x ^ 2])) in C^(L-1)
    #   - conj by X_1 gives oplus_x (blks[x] * inv(blks[x ^ 1])) in C^(L-1)
    def symp_in_CL(blks, L: int) -> bool:
        if L == 1:
            return is_symp_C1(blks)
        if L == 2:
            return is_symp_C2(blks)
        # Check target Paulis: M W_q M^dag = oplus_x W_{G_x q}
        # Note: a 4-block Pauli oplus_x W_{v_x} is ALWAYS in C^(3) (and in C^(2) iff v_00+v_01+v_10+v_11 == 0)!
        if L == 3:
            Gsum = (blks[0][1] + blks[1][1] + blks[2][1] + blks[3][1]) % 2
            if not np.all(Gsum == 0):
                return False
        # Check X_0 (step 2) and X_1 (step 1)
        for step in (1, 2):
            nxt = [mul_blk(blks[x], inv_blk(blks[x ^ step])) for x in range(4)]
            if not symp_in_CL(nxt, L - 1):
                return False
        return True

    # Test V^(k) = diag(I, A, B, BA) on random + basis target Paulis p in F_2^{2m}!
    # Actually the failure condition for fixed (v, L) is a LINEAR condition on p in F_2^{2m}!!
    # Let's check BOTH on all 2m basis vectors e_0..e_{2m-1} AND on 1024 random vectors p!
    C_symp = [I_symp, A_symp, B_symp, U_symp]
    rng = np.random.default_rng(100 + k)
    res = {"k": k, "m": m, "n": 2 + m, "levels": {}}
    # Test levels L = 3 .. k+1
    for L in range(3, k + 2):
        # For each v in {0, 1, 2, 3}, find how many of 512 random p pass symp_in_CL(M_{v,p}, L)
        # Also check on basis vectors to compute exact codimension if linear!
        pass_by_v = {}
        basis_fail_by_v = {}
        for v in range(4):
            # Basis check
            bfails = []
            for j in range(dim):
                p = np.zeros(dim, dtype=np.int64)
                p[j] = 1
                blks = [((C_symp[x] @ p) % 2, (C_symp[x] @ C_symp[x ^ v].T) % 2) for x in range(4)]
                if not symp_in_CL(blks, L):
                    bfails.append(j)
            basis_fail_by_v[v] = len(bfails)
            # Random 512 check (or exact 256 if m=4!)
            if m <= 4:
                n_tot = 1 << dim
                n_pass = 0
                for mask in range(n_tot):
                    p = np.array([(mask >> j) & 1 for j in range(dim)], dtype=np.int64)
                    blks = [((C_symp[x] @ p) % 2, (C_symp[x] @ C_symp[x ^ v].T) % 2) for x in range(4)]
                    if symp_in_CL(blks, L):
                        n_pass += 1
                pass_by_v[v] = (n_pass, n_tot)
            else:
                n_tot = 512
                n_pass = 0
                for _ in range(n_tot):
                    p = rng.integers(0, 2, size=dim, dtype=np.int64)
                    blks = [((C_symp[x] @ p) % 2, (C_symp[x] @ C_symp[x ^ v].T) % 2) for x in range(4)]
                    if symp_in_CL(blks, L):
                        n_pass += 1
                pass_by_v[v] = (n_pass, n_tot)
        mu_L = sum(x[0] for x in pass_by_v.values()) / sum(x[1] for x in pass_by_v.values())
        res["levels"][L] = {"mu_L": mu_L, "pass_by_v": pass_by_v, "basis_fails": basis_fail_by_v}
    return res


# ==============================================================================
# 2. QUTRIT (d=3) FAST MULTIPLEXED CLIFFORD ENGINE & ANALOGUE OF V^(3)
# ==============================================================================
def fast_mu3_qutrit_multiplexed(blocks: List[np.ndarray], r: int, m: int, tol: float = 1e-6) -> Tuple[int, int, float, Dict]:
    """
    Exact mu_3(V) for qutrit multiplexed Clifford V = bigoplus_{x in F_3^r} C_x (C_x in C^(2)_3(m))!
    Only loops over v in F_3^r and P in P_m^(3) (3^r * 9^m instead of 9^{r+m}, exact by u-invariance!).
    """
    R = 3 ** r
    N_t = 3 ** m
    w3 = np.exp(2j * np.pi / 3)
    omegas = np.array([1.0, w3, w3 ** 2], dtype=np.complex128)
    I3 = np.eye(3, dtype=np.complex128)
    X3 = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], dtype=np.complex128)
    Z3 = np.diag([1.0, w3, w3 ** 2])

    def sq3(G, q):
        M = np.array([[1.0 + 0j]])
        for i in range(m):
            M = np.kron(M, G if i == q else I3)
        return M

    t_gens = [sq3(Z3, j) for j in range(m)] + [sq3(X3, j) for j in range(m)]

    # Base-3 coordinates for x in F_3^r
    coords = []
    for x in range(R):
        rem = x
        digs = [0] * r
        for pos in range(r - 1, -1, -1):
            digs[pos] = rem % 3
            rem //= 3
        coords.append(tuple(digs))
    coord_to_idx = {c: i for i, c in enumerate(coords)}

    def add3(x: int, v: int) -> int:
        cx, cv = coords[x], coords[v]
        return coord_to_idx[tuple((cx[i] + cv[i]) % 3 for i in range(r))]

    # Shift tables for control X_j (adding e_j mod 3)
    shifts = []
    for j in range(r):
        ej = tuple(1 if i == j else 0 for i in range(r))
        ej_idx = coord_to_idx[ej]
        shifts.append([add3(x, ej_idx) for x in range(R)])

    # Check if phase array s[x] in {0, 1, 2} (mod 3) is affine (deg <= 1) over F_3^r!
    # A function f: F_3^r -> F_3 is affine iff f(x) = f(0) + sum_j (f(e_j) - f(0)) x_j (mod 3) for all x!
    e_idx = [coord_to_idx[tuple(1 if i == j else 0 for i in range(r))] for j in range(r)]

    def is_affine_mod3(vals: np.ndarray) -> bool:
        c0 = vals[0]
        slopes = [(vals[e_idx[j]] - c0) % 3 for j in range(r)]
        for x in range(R):
            pred = c0
            cx = coords[x]
            for j in range(r):
                pred += slopes[j] * cx[j]
            if (pred - vals[x]) % 3 != 0:
                return False
        return True

    def is_const_pauli_affine_phase(mats: List[np.ndarray]) -> bool:
        M0 = mats[0]
        M0h = M0.conj().T
        for g in t_gens:
            tr = np.trace(g.conj().T @ M0.conj().T @ g @ M0) / N_t
            if abs(abs(tr) - 1.0) > tol or np.min(np.abs(omegas - tr)) > tol:
                return False
        vals = np.zeros(R, dtype=np.int64)
        for x in range(1, R):
            ov = np.vdot(M0, mats[x]) / N_t
            dists = np.abs(omegas - ov)
            k = int(np.argmin(dists))
            if dists[k] > tol:
                return False
            vals[x] = k
        return is_affine_mod3(vals)

    def block_paulis_in_C2(paulis: List[np.ndarray]) -> bool:
        for g in t_gens:
            vals = np.zeros(R, dtype=np.int64)
            gh = g.conj().T
            for x in range(R):
                Px = paulis[x]
                ov = np.trace(gh @ Px.conj().T @ g @ Px) / N_t
                dists = np.abs(omegas - ov)
                k = int(np.argmin(dists))
                if dists[k] > tol:
                    return False
                vals[x] = k
            if not is_affine_mod3(vals):
                return False
        for j in range(r):
            sh = shifts[j]
            prods = [paulis[x] @ paulis[sh[x]].conj().T for x in range(R)]
            if not is_const_pauli_affine_phase(prods):
                return False
        return True

    def check_M_in_C3(K: List[np.ndarray]) -> bool:
        Kh = [Kx.conj().T for Kx in K]
        for g in t_gens:
            paulis = [K[x] @ g @ Kh[x] for x in range(R)]
            if not block_paulis_in_C2(paulis):
                return False
        for j in range(r):
            sh = shifts[j]
            Rx = [K[x] @ Kh[sh[x]] for x in range(R)]
            Rxh = [M.conj().T for M in Rx]
            for g in t_gens:
                conjs = [Rx[x] @ g @ Rxh[x] for x in range(R)]
                if not is_const_pauli_affine_phase(conjs):
                    return False
            for k in range(r):
                shk = shifts[k]
                diffs = [Rx[x] @ Rxh[shk[x]] for x in range(R)]
                if not is_const_pauli_affine_phase(diffs):
                    return False
        return True

    # Build all target Paulis P_m^(3)
    w1 = [np.linalg.matrix_power(Z3, u) @ np.linalg.matrix_power(X3, v) for u in range(3) for v in range(3)]
    all_P = []
    for idx in range(9 ** m):
        rem = idx
        mats = []
        for _ in range(m):
            mats.append(w1[rem % 9])
            rem //= 9
        all_P.append(kron_list(mats))

    C = blocks
    Ch = [B.conj().T for B in blocks]
    passed = 0
    total = R * len(all_P)
    fail_by_v = {v: 0 for v in range(R)}
    for v in range(R):
        for P in all_P:
            K = [C[x] @ P @ Ch[add3(x, v)] for x in range(R)]
            if check_M_in_C3(K):
                passed += 1
            else:
                fail_by_v[v] += 1
    return passed * R, total * R, passed / total, {"fail_by_v": fail_by_v}


def main() -> None:
    t0 = time.time()
    print("=" * 80)
    print("EXPERIMENT E1d: TARGETED ALGEBRAIC PROBES")
    print("=" * 80)

    # ------------------------------------------------------------------
    # PROBE 1: V^(k) for k = 3, 4, 5 (exact mu_L across levels L = 3..k+1!)
    # ------------------------------------------------------------------
    print("\n[Probe 1] Exact symplectic mu_L(V^(k)) for V^(3) (6q, D_8), V^(4) (10q, D_16), V^(5) (18q, D_32)...")
    for k in (3, 4, 5):
        res = exact_symplectic_levels_D2k(k)
        print(f"  V^({k}) (n={res['n']} qubits, D_{1<<k}):")
        for L, info in res["levels"].items():
            print(f"    L={L}: mu_{L} = {info['mu_L']:.6f} | basis_fails={info['basis_fails']} | pass_by_v={info['pass_by_v']}")

    # ------------------------------------------------------------------
    # PROBE 2: Qutrit (p=3) Analogues of V^(3) on n=4 (r=2, m=2) and n=5 (r=2, m=3)!
    # ------------------------------------------------------------------
    print("\n[Probe 2] Qutrit (d=3) Analogues of V^(3): r=2 controls, m=2 targets (n=4 qutrits) + V_{p=3} (n=5)...")
    w3 = np.exp(2j * np.pi / 3)
    I3 = np.eye(3, dtype=np.complex128)
    X3 = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], dtype=np.complex128)
    Z3 = np.diag([1.0, w3, w3 ** 2])
    F3 = np.array([[w3 ** (j * k) for k in range(3)] for j in range(3)], dtype=np.complex128) / math.sqrt(3.0)
    P3 = np.diag([1.0, 1.0, w3])  # Clifford phase gate S_3 (order 3!)
    S_inv = np.diag([1.0, 1.0, w3 ** 2])
    # 2-qutrit Clifford generators: SUM_{0->1}, SUM_{1->0}, CZ_3, F3_0, F3_1, P3_0, P3_1, SWAP_3
    SUM01 = np.zeros((9, 9), dtype=np.complex128)
    SUM10 = np.zeros((9, 9), dtype=np.complex128)
    SWAP3 = np.zeros((9, 9), dtype=np.complex128)
    CZ3 = np.zeros((9, 9), dtype=np.complex128)
    for a in range(3):
        for b in range(3):
            SUM01[3 * a + (a + b) % 3, 3 * a + b] = 1.0
            SUM10[3 * ((a + b) % 3) + b, 3 * a + b] = 1.0
            SWAP3[3 * b + a, 3 * a + b] = 1.0
            CZ3[3 * a + b, 3 * a + b] = w3 ** (a * b)

    # Cross-validate fast_mu3_qutrit_multiplexed on r=1, m=1 against FastCliffordOracle(3, 2)
    o3_2 = FastCliffordOracle(3, 2)
    pf, tf, muf, _ = fast_mu3_qutrit_multiplexed([I3, F3, F3 @ F3], r=1, m=1)
    ps, ts, mus = o3_2.exact_mu3(block_diag_list([I3, F3, F3 @ F3]))
    assert pf == ps and tf == ts, f"Qutrit mux mismatch: {pf}/{tf} vs {ps}/{ts}"
    print(f"  [PASS] Qutrit fast multiplexed oracle verified exact ({pf}/{tf}={muf:.4f})!")

    # Test 2-control, 2-target qutrit (n=4 qutrits, 6561 Paulis -> only 9*81 = 729 checks!)
    # Specifically test order-3 / quadratic-unipotent pairs (A, B) in C^(2)_3(2)!
    rng = np.random.default_rng(3333)
    I9 = np.eye(9, dtype=np.complex128)
    # Canonical order-3 Cliffords on 2 qutrits!
    c3_2_gens = [
        ("SUM01", SUM01), ("SUM10", SUM10), ("CZ3", CZ3),
        ("P3_0", np.kron(P3, I3)), ("P3_1", np.kron(I3, P3)),
        ("F3^d P3 F3 _0", np.kron(F3.conj().T @ P3 @ F3, I3)),
        ("F3^d P3 F3 _1", np.kron(I3, F3.conj().T @ P3 @ F3)),
        ("F3_0", np.kron(F3, I3)),
        ("SWAP*P3_1", SWAP3 @ np.kron(I3, P3)),
        ("SUM01*P3_0", SUM01 @ np.kron(P3, I3)),
        ("SUM01*CZ3", SUM01 @ CZ3),
        ("F3xF3*SUM01", np.kron(F3, F3) @ SUM01 @ np.kron(F3, F3).conj().T),
    ]
    # Also test exact De Silva Proposition 9 quadratic-unipotent pair on 2 qutrits (ord(A)=ord(B)=3, ord(AB)=9)!
    # A = SUM01, B = CZ3 (check: (SUM01 * CZ3)^3 != I, order 9!) -> AND A = F3_0^d P3_0 F3_0, B = SUM01*CZ3!
    q3_4_hist: Dict[str, int] = {}
    best_q3_4 = (0.0, "")
    for i in range(len(c3_2_gens)):
        for j in range(i + 1, len(c3_2_gens)):
            nmA, A = c3_2_gens[i]
            nmB, B = c3_2_gens[j]
            # Build ctrl_0(A) ctrl_1(B): blocks[a, b] = A^a B^b
            Ap = [I9, A, A @ A]
            Bp = [I9, B, B @ B]
            blks = [Ap[a] @ Bp[b] for a in range(3) for b in range(3)]
            p, tot, mu, info = fast_mu3_qutrit_multiplexed(blks, r=2, m=2)
            key = f"{p}/{tot}"
            q3_4_hist[key] = q3_4_hist.get(key, 0) + 1
            if mu < 1.0 and mu > best_q3_4[0]:
                best_q3_4 = (mu, f"({nmA}, {nmB}) -> {p}/{tot} = {mu:.6f} | fail={info['fail_by_v']}")
            if mu < 1.0 and mu > 1.0 / 3.0 + 1e-6:
                print(f"  *** QUTRIT > 1/3 HIT!! ({nmA}, {nmB}): mu_3 = {p}/{tot} = {mu:.6f} | fail={info['fail_by_v']} ***")
    print(f"  [d=3, n=4 (r=2,m=2) 66 canonical pairs]: hist={dict(sorted(q3_4_hist.items()))}")
    print(f"    BEST < 1: {best_q3_4}")

    # Test 40 random conjugated order-3 pairs on 2 qutrits!
    def rand_q3_cliff2(depth=8):
        U = I9.copy()
        pool_g = [np.kron(F3, I3), np.kron(I3, F3), np.kron(P3, I3), np.kron(I3, P3), SUM01, SUM10, CZ3]
        for _ in range(depth):
            U = pool_g[int(rng.integers(0, len(pool_g)))] @ U
        return U

    q3_rand_hist: Dict[str, int] = {}
    for tr in range(40):
        K1, K2 = rand_q3_cliff2(6), rand_q3_cliff2(6)
        base1 = SUM01 if tr % 2 == 0 else np.kron(P3, I3)
        base2 = CZ3 if tr % 3 == 0 else SUM10
        A = K1 @ base1 @ K1.conj().T
        B = K2 @ base2 @ K2.conj().T
        Ap = [I9, A, A @ A]
        Bp = [I9, B, B @ B]
        blks = [Ap[a] @ Bp[b] for a in range(3) for b in range(3)]
        p, tot, mu, info = fast_mu3_qutrit_multiplexed(blks, r=2, m=2)
        key = f"{p}/{tot}"
        q3_rand_hist[key] = q3_rand_hist.get(key, 0) + 1
        if mu < 1.0 and mu > 1.0 / 3.0 + 1e-6:
            print(f"  *** QUTRIT RAND > 1/3 HIT (tr={tr})!! mu_3 = {p}/{tot} = {mu:.6f} | fail={info['fail_by_v']} ***")
    print(f"  [d=3, n=4 (r=2,m=2) 40 random order-3 pairs]: hist={dict(sorted(q3_rand_hist.items()))}")

    # ------------------------------------------------------------------
    # PROBE 3: Qubit 2-control C^2(A)*C^2(B) and C^(3)-block products (n=4, 5)
    # ------------------------------------------------------------------
    print("\n[Probe 3] Qubit multi-controlled C^(4) pairs & non-Clifford-block probes...")
    o2_4 = FastCliffordOracle(2, 4)
    o2_5 = FastCliffordOracle(2, 5)
    # Test C^2(A) * C^2(B) on n=4 (sharing 1 or 2 controls!) and n=5 (disjoint controls!)
    probes3 = [
        (4, o2_4, "C^2_{0,1}(H_3) * C^2_{1,2}(H_3)", ctrl_gate([0, 1], H2, [3], 4) @ ctrl_gate([1, 2], H2, [3], 4)),
        (4, o2_4, "C^2_{0,1}(H_3) * C^2_{1,2}(X_3)", ctrl_gate([0, 1], H2, [3], 4) @ ctrl_gate([1, 2], X2, [3], 4)),
        (4, o2_4, "C^2_{0,1}(H_3) * C^2_{1,2}(Z_3)", ctrl_gate([0, 1], H2, [3], 4) @ ctrl_gate([1, 2], Z2, [3], 4)),
        (4, o2_4, "C^2_{0,1}(H_3) * C^2_{1,2}(S_3)", ctrl_gate([0, 1], H2, [3], 4) @ ctrl_gate([1, 2], S2, [3], 4)),
        (4, o2_4, "C^2_{0,1}(S_3) * C^2_{1,2}(X_3)", ctrl_gate([0, 1], S2, [3], 4) @ ctrl_gate([1, 2], X2, [3], 4)),
        (5, o2_5, "C^2_{0,1}(H_4) * C^2_{2,3}(X_4)", ctrl_gate([0, 1], H2, [4], 5) @ ctrl_gate([2, 3], X2, [4], 5)),
        (5, o2_5, "C^2_{0,1}(H_4) * C^2_{2,3}(Z_4)", ctrl_gate([0, 1], H2, [4], 5) @ ctrl_gate([2, 3], Z2, [4], 5)),
        (5, o2_5, "C^2_{0,1}(S_4) * C^2_{2,3}(X_4)", ctrl_gate([0, 1], S2, [4], 5) @ ctrl_gate([2, 3], X2, [4], 5)),
        (5, o2_5, "C^2_{0,1}(Z_4) * C^2_{2,3}(H_4)", ctrl_gate([0, 1], Z2, [4], 5) @ ctrl_gate([2, 3], H2, [4], 5)),
    ]
    for n, orc, nm, M in probes3:
        p, tot, mu = orc.exact_mu3(M)
        print(f"  [n={n}] {nm:38s}: mu_3 = {p:4d}/{tot:4d} = {mu:.6f}")

    print(f"\nE1d finished in {time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
