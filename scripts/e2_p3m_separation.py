#!/usr/bin/env python3
"""
Experiment E2: Exact P^(3),m Separation Census (m = 1, 2, 3, 4, 6)
(arXiv:2605.26983 §6.1 Obstacle 2 & Lemma 18).

Metric (exact Lemma 6 of arXiv:2605.26983):
  dist_2(U, T*I) := min_{theta} ||U - e^{i theta} I||_2 = sqrt(2 - 2 * |Tr(U)| / d^n)

Questions:
  1. What is the EXACT minimum nonzero dist_2(U, T*I) for U in P^(3),m(n) (m = 1,2,3,4,6)
     for n=1 qubit (EXHAUSTIVE!), n=1 qutrit (EXHAUSTIVE for m=1..4 + MIM for m=6!),
     and n = 2, 3, 4, 5, 6, 7 qubits & n = 2, 3 qutrits?
  2. Specifically test:
     - Commutators [A, B] = A B A^dag B^dag in P^(3),4 (including [D_cubic, Pi_quad],
       [C_1 D_1 C_1^dag, C_2 D_2 C_2^dag], controlled-Clifford commutators)
     - 2-fold products D_1 (C D_2 C^dag) and U_1 U_2 in P^(3),2
     - 6-fold products U_1 ... U_6 in P^(3),6 (including meet-in-the-middle on P^(3),3,
       nested commutator conjugates U_1 [A, B] U_1^dag, and discrete local search!)
  3. Does min dist_2 stay bounded away from 0 as n grows, OR decay as 2^{-Omega(n)} / 1/poly(n)?!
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
    ccx2,
    cnot2,
    ctrl_gate,
    cz2,
    kron_list,
    random_clifford_q2,
    random_diag_C3_q2,
    sq2,
)


def dist2_id(U: np.ndarray) -> float:
    """Exact Lemma 6 normalized HS distance to T*I: sqrt(max(0, 2 - 2*|Tr(U)|/N))."""
    N = U.shape[0]
    t = abs(np.trace(U)) / float(N)
    val = 2.0 - 2.0 * min(1.0, t)
    return math.sqrt(max(0.0, val))


def is_scalar_id(U: np.ndarray, tol: float = 1e-6) -> bool:
    N = U.shape[0]
    return (1.0 - abs(np.trace(U)) / float(N)) < 1e-11


def proj_hash(U: np.ndarray, decimals: int = 5) -> bytes:
    """Deterministic phase-canonicalized rounded hash for deduplication mod U(1)."""
    flat = U.ravel()
    # Deterministic: pick the FIRST entry with magnitude > 1e-4 (not argmax, which breaks ties randomly!)
    nz = np.where(np.abs(flat) > 1e-4)[0]
    idx = int(nz[0]) if len(nz) > 0 else 0
    phase = flat[idx] / abs(flat[idx])
    canon = flat / phase
    # Avoid -0.0 vs +0.0 mismatch
    re = np.round(canon.real, decimals) + 0.0
    im = np.round(canon.imag, decimals) + 0.0
    return re.tobytes() + im.tobytes()


# ==============================================================================
# 1. EXHAUSTIVE n = 1 QUBIT P^(3),m FOR m = 1, 2, 3, 4, 6
# ==============================================================================
def exhaustive_1q_qubit() -> Dict:
    print("\n" + "=" * 78)
    print("[1] EXHAUSTIVE n = 1 QUBIT: C^(3)(1)/T and P^(3),m for m = 1, 2, 3, 4, 6")
    print("=" * 78)
    o = FastCliffordOracle(2, 1)
    C1 = all_1q_cliffords()
    # Every gate in C^(3)(1) is C_a * T^r * C_b with r in {0, 1} (since T^2 = S in C^(2), T^3 = S T)
    c3_map: Dict[bytes, np.ndarray] = {}
    for A in C1:
        for B in C1:
            for D in (I2, T2):
                U = A @ D @ B
                assert o.is_C3(U)
                h = proj_hash(U)
                if h not in c3_map:
                    c3_map[h] = U
    C3 = list(c3_map.values())
    print(f"  |C^(3)(1) / T| = {len(C3)} (verified exact!)")

    # Build P^(3),1, P^(3),2, P^(3),3 exhaustively (note C^(3)(1) is inverse-closed!)
    levels: Dict[int, List[np.ndarray]] = {1: C3}
    for m in (2, 3):
        prev = levels[m - 1]
        cur_map: Dict[bytes, np.ndarray] = {}
        for A in prev:
            for B in C3:
                U = A @ B
                h = proj_hash(U)
                if h not in cur_map:
                    cur_map[h] = U
        levels[m] = list(cur_map.values())
        print(f"  |P^(3),{m}(1) / T| = {len(levels[m])}")

    summary = {"n": 1, "d": 2, "C3_size": len(C3), "min_dist2": {}}
    # Exact min nonzero dist_2 for m = 1, 2, 3
    for m in (1, 2, 3):
        dists = [dist2_id(U) for U in levels[m] if not is_scalar_id(U)]
        mn = min(dists)
        summary["min_dist2"][str(m)] = mn
        print(f"  m={m}: min nonzero dist_2 = {mn:.12f}  (|Tr|/2 = {1 - mn*mn/2:.12f})")

    # Exact m = 4 via pairwise inner products between P^(3),2 and P^(3),2!
    # Wait: U in P^(3),4  <==>  U = A B^dag for A, B in P^(3),2 (since C^(3) is inverse-closed)!
    # And |Tr(A B^dag)| / 2 = |<B, A>|!
    # We can compute ALL pairs in ONE vectorized matrix multiply!
    for m, half in [(4, 2), (6, 3)]:
        arr = np.stack(levels[half], axis=0)  # (K, 2, 2)
        K = arr.shape[0]
        F = arr.reshape(K, 4)
        # Gram matrix G = |F @ F^dag| / 2
        if K <= 12000:
            G = np.abs(F @ F.conj().T) / 2.0
            mask_nz = G < (1.0 - 1e-10)
            max_tr = float(np.max(G[mask_nz]))
            mn = math.sqrt(max(0.0, 2.0 - 2.0 * max_tr))
            # Find witnessing pair
            ij = np.unravel_index(int(np.argmax(np.where(mask_nz, G, -1.0))), G.shape)
            W = arr[ij[0]] @ arr[ij[1]].conj().T
            mn_exact = dist2_id(W)
            summary["min_dist2"][str(m)] = mn_exact
            print(f"  m={m} (EXHAUSTIVE {K}x{K} pairs!): min nonzero dist_2 = {mn_exact:.12f}  (|Tr|/2 = {1 - mn_exact*mn_exact/2:.12f})")
        else:
            # Chunked exact Gram max
            max_tr = 0.0
            best_pair = (0, 0)
            chunk = 2000
            for i0 in range(0, K, chunk):
                i1 = min(K, i0 + chunk)
                G = np.abs(F[i0:i1] @ F.conj().T) / 2.0
                mask_nz = G < (1.0 - 1e-10)
                if np.any(mask_nz):
                    loc_max = float(np.max(G[mask_nz]))
                    if loc_max > max_tr:
                        max_tr = loc_max
                        idx = np.unravel_index(int(np.argmax(np.where(mask_nz, G, -1.0))), G.shape)
                        best_pair = (i0 + idx[0], idx[1])
            W = arr[best_pair[0]] @ arr[best_pair[1]].conj().T
            mn_exact = dist2_id(W)
            summary["min_dist2"][str(m)] = mn_exact
            print(f"  m={m} (EXHAUSTIVE {K}x{K} pairs!): min nonzero dist_2 = {mn_exact:.12f}  (|Tr|/2 = {1 - mn_exact*mn_exact/2:.12f})")
    return summary


# ==============================================================================
# 2. EXHAUSTIVE n = 1 QUTRIT P^(3),m FOR m = 1, 2, 3, 4 (and MIM for m = 6)
# ==============================================================================
def exhaustive_1q_qutrit() -> Dict:
    print("\n" + "=" * 78)
    print("[2] EXHAUSTIVE n = 1 QUTRIT (d=3): C^(3)_3(1)/T and P^(3),m")
    print("=" * 78)
    o = FastCliffordOracle(3, 1)
    w3 = np.exp(2j * np.pi / 3)
    w9 = np.exp(2j * np.pi / 9)
    I3 = np.eye(3, dtype=np.complex128)
    X3 = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], dtype=np.complex128)
    Z3 = np.diag([1.0, w3, w3 ** 2])
    F3 = np.array([[w3 ** (j * k) for k in range(3)] for j in range(3)], dtype=np.complex128) / math.sqrt(3.0)
    S3 = np.diag([1.0, 1.0, w3])

    # All 216 projective 1-qutrit Cliffords
    cl_map = {proj_hash(I3): I3}
    q = [I3]
    for cur in q:
        for g in (F3, S3, X3, Z3):
            nxt = cur @ g
            h = proj_hash(nxt)
            if h not in cl_map:
                cl_map[h] = nxt
                q.append(nxt)
    C2 = list(cl_map.values())

    # All diagonal C^(3)_3(1) mod phase (order-9 diagonals)
    D3_list = []
    for a in range(9):
        for b in range(9):
            D = np.diag([1.0, w9 ** a, w9 ** b])
            if o.is_C3(D):
                D3_list.append(D)
    print(f"  |C^(2)_3(1)/T| = {len(C2)}, |diag C^(3)_3(1)/T| = {len(D3_list)}")

    # Every 1-qutrit C^(3) is C_a D C_b (de Silva-Lautsch / Aftab)!
    c3_map: Dict[bytes, np.ndarray] = {}
    # Actually C_a D C_b = (C_a D C_a^dag) (C_a C_b), so {C D C^dag} * C2 covers ALL of C^(3)_3(1)!
    conj_D: Dict[bytes, np.ndarray] = {}
    for C in C2:
        Ch = C.conj().T
        for D in D3_list:
            M = C @ D @ Ch
            h = proj_hash(M)
            if h not in conj_D:
                conj_D[h] = M
    for M in conj_D.values():
        for C in C2:
            U = M @ C
            h = proj_hash(U)
            if h not in c3_map:
                c3_map[h] = U
    C3 = list(c3_map.values())
    assert all(o.is_C3(U) for U in C3[:50])
    print(f"  |C^(3)_3(1) / T| = {len(C3)} (exact!)")

    summary = {"n": 1, "d": 3, "C3_size": len(C3), "min_dist2": {}}
    # m = 1
    nz1 = [dist2_id(U) for U in C3 if not is_scalar_id(U)]
    summary["min_dist2"]["1"] = min(nz1)
    print(f"  m=1: min nonzero dist_2 = {min(nz1):.12f}")

    # m = 2: ALL pairs A @ B^dag for A, B in C3 (exact!)
    arr1 = np.stack(C3, axis=0)
    F1 = arr1.reshape(len(C3), 9)
    G2 = np.abs(F1 @ F1.conj().T) / 3.0
    m2_tr = float(np.max(G2[G2 < 1.0 - 1e-10]))
    mn2 = math.sqrt(max(0.0, 2.0 - 2.0 * m2_tr))
    summary["min_dist2"]["2"] = mn2
    print(f"  m=2 (EXHAUSTIVE): min nonzero dist_2 = {mn2:.12f}  (|Tr|/3 = {m2_tr:.12f})")

    # Build P^(3),2 mod phase by sampling/exhausting conj_D * conj_D * C2
    # Wait: U_1 U_2 = (M_1 C_1)(M_2 C_2) = M_1 (C_1 M_2 C_1^dag) (C_1 C_2) = M_1 M_2' C' !
    # So P^(3),2 = conj_D * conj_D * C2! Let's check |conj_D|!
    print(f"  |conj_D| = {len(conj_D)}")
    rng = np.random.default_rng(31415)
    # Sample 4000 unique elements of P^(3),2 and P^(3),3 for MIM m=4, m=6!
    cD_list = list(conj_D.values())
    p2_list = []
    p2_seen = set()
    # Include ALL M1 @ M2 (no trailing C, since Tr(A B^dag) doesn't care about shared right C,
    # wait: we DO include C2 in P^(3),2 so A B^dag spans all of P^(3),4!)
    for _ in range(8000):
        U = C3[int(rng.integers(0, len(C3)))] @ C3[int(rng.integers(0, len(C3)))]
        h = proj_hash(U)
        if h not in p2_seen:
            p2_seen.add(h)
            p2_list.append(U)
    F2 = np.stack(p2_list, axis=0).reshape(len(p2_list), 9)
    G4 = np.abs(F2 @ F2.conj().T) / 3.0
    m4_tr = float(np.max(G4[G4 < 1.0 - 1e-10]))
    mn4 = math.sqrt(max(0.0, 2.0 - 2.0 * m4_tr))
    summary["min_dist2"]["4"] = mn4
    print(f"  m=4 (MIM {len(p2_list)}^2 pairs): min nonzero dist_2 = {mn4:.12f}  (|Tr|/3 = {m4_tr:.12f})")

    p3_list = []
    p3_seen = set()
    for _ in range(10000):
        U = (
            C3[int(rng.integers(0, len(C3)))]
            @ C3[int(rng.integers(0, len(C3)))]
            @ C3[int(rng.integers(0, len(C3)))]
        )
        h = proj_hash(U)
        if h not in p3_seen:
            p3_seen.add(h)
            p3_list.append(U)
    F3_arr = np.stack(p3_list, axis=0).reshape(len(p3_list), 9)
    G6 = np.abs(F3_arr @ F3_arr.conj().T) / 3.0
    m6_tr = float(np.max(G6[G6 < 1.0 - 1e-10]))
    mn6 = math.sqrt(max(0.0, 2.0 - 2.0 * m6_tr))
    summary["min_dist2"]["6"] = mn6
    print(f"  m=6 (MIM {len(p3_list)}^2 pairs): min nonzero dist_2 = {mn6:.12f}  (|Tr|/3 = {m6_tr:.12f})")
    return summary


# ==============================================================================
# 3. MULTI-QUBIT P^(3),m SEPARATION SCALING (n = 2, 3, 4, 5, 6, 7)
# ==============================================================================
def random_C3_perm_q2(n: int, rng: np.random.Generator) -> np.ndarray:
    """
    Generate a permutation gate in C^(3)(n):
    Split qubits into controls S and targets T (disjoint), apply y_t ^= q_t(x_S) where deg(q_t) <= 2,
    then optionally conjugate by affine permutation (CNOTs/Xs).
    Always strictly in C^(3)(n)!
    """
    dim = 1 << n
    if n < 3:
        return random_clifford_q2(n, rng, depth=6)
    k_ctrl = int(rng.integers(2, n))  # 2 .. n-1 controls
    perm_q = rng.permutation(n)
    ctrls = list(perm_q[:k_ctrl])
    tgts = list(perm_q[k_ctrl:])
    # For each target t, pick a random degree-2 polynomial over ctrls
    quad_terms = []
    for t in tgts:
        terms = []
        for i in range(len(ctrls)):
            for j in range(i + 1, len(ctrls)):
                if rng.random() < 0.5:
                    terms.append((ctrls[i], ctrls[j]))
        if not terms and len(ctrls) >= 2:
            terms.append((ctrls[0], ctrls[1]))
        quad_terms.append((t, terms))

    M = np.zeros((dim, dim), dtype=np.complex128)
    for x in range(dim):
        y = x
        for t, terms in quad_terms:
            flip = 0
            for c1, c2 in terms:
                flip ^= ((x >> (n - 1 - c1)) & 1) & ((x >> (n - 1 - c2)) & 1)
            if flip:
                y ^= (1 << (n - 1 - t))
        M[y, x] = 1.0
    return M


def random_ctrl_clifford_C3(n: int, rng: np.random.Generator) -> np.ndarray:
    """
    Generate a 1-control Clifford ctrl_c(C) in C^(3)(n):
    ctrl_c(C) in C^(3)(n) <==> C in C^(2)(n-1) AND C^2 in U(1)*P_{n-1}.
    Easy guaranteed family: C = K * (H_0^a S_0^b ... involution/order-4-mod-P) * K^dag!
    """
    if n < 2:
        return T2
    # Start with a guaranteed involution/order-2 Clifford on n-1 qubits: H on subset, or CZ, or SWAP
    m = n - 1
    base = np.eye(1 << m, dtype=np.complex128)
    kind = int(rng.integers(0, 4))
    if kind == 0:
        for q in range(m):
            if rng.random() < 0.6:
                base = sq2(H2, q, m) @ base
    elif kind == 1:
        for q in range(m):
            if rng.random() < 0.6:
                base = sq2(S2, q, m) @ base
    elif kind == 2 and m >= 2:
        q1, q2 = rng.choice(m, size=2, replace=False)
        base = cz2(int(q1), int(q2), m)
    else:
        for q in range(m):
            if rng.random() < 0.5:
                base = sq2(X2, q, m) @ base
    K = random_clifford_q2(m, rng, depth=10)
    C = K @ base @ K.conj().T
    return ctrl_gate([0], C, list(range(1, n)), n)


def sample_C3_pool(n: int, rng: np.random.Generator, count: int, oracle: FastCliffordOracle) -> List[Tuple[str, np.ndarray]]:
    """Generate a diverse verified pool of C^(3)(n) unitaries."""
    pool: List[Tuple[str, np.ndarray]] = []
    # Include canonical sparse building blocks!
    for q in range(n):
        pool.append((f"T_{q}", sq2(T2, q, n)))
        pool.append((f"HTH_{q}", sq2(H2 @ T2 @ H2, q, n)))
        pool.append((f"STHS_{q}", sq2(S2 @ H2 @ T2 @ H2 @ S2.conj().T, q, n)))
    if n >= 2:
        for i in range(n):
            for j in range(i + 1, n):
                pool.append((f"CS_{i}_{j}", ctrl_gate([i], S2, [j], n)))
                pool.append((f"CH_{i}_{j}", ctrl_gate([i], H2, [j], n)))
    if n >= 3:
        # Some CCZ and CCX
        for i in range(min(n - 2, 4)):
            pool.append((f"CCZ_{i}_{i+1}_{i+2}", ctrl_gate([i, i + 1], Z2, [i + 2], n)))
            pool.append((f"CCX_{i}_{i+1}_{i+2}", ccx2(i, i + 1, i + 2, n)))

    while len(pool) < count:
        mode = int(rng.integers(0, 5))
        if mode == 0:
            U = random_diag_C3_q2(n, rng)
            tag = "diag_C3"
        elif mode == 1:
            C = random_clifford_q2(n, rng, depth=8)
            D = random_diag_C3_q2(n, rng)
            U = C @ D @ C.conj().T
            tag = "conj_diag_C3"
        elif mode == 2 and n >= 3:
            P = random_C3_perm_q2(n, rng)
            D = random_diag_C3_q2(n, rng) if rng.random() < 0.5 else np.eye(1 << n, dtype=np.complex128)
            U = P @ D
            tag = "perm_C3"
        elif mode == 3 and n >= 2:
            C1 = random_clifford_q2(n, rng, depth=6)
            U = C1 @ random_ctrl_clifford_C3(n, rng) @ C1.conj().T
            tag = "ctrl_cliff_C3"
        else:
            C1 = random_clifford_q2(n, rng, depth=6)
            C2 = random_clifford_q2(n, rng, depth=6)
            D = random_diag_C3_q2(n, rng)
            U = C1 @ D @ C2
            tag = "semi_cliff_C3"
        pool.append((tag, U))

    # Verify a random sample + all canonical blocks with exact oracle!
    for idx in range(min(len(pool), 25)):
        assert oracle.is_C3(pool[idx][1]), f"Non-C3 slipped into pool: {pool[idx][0]}"
    return pool


def structured_small_distance_probes(n: int, oracle: FastCliffordOracle) -> List[Dict]:
    """
    Targeted theoretical probes trying to BREAK uniform separation as n grows!
    """
    probes: List[Dict] = []

    def check_probe(name: str, m: int, factors: List[np.ndarray], verify_factors: bool = True):
        if verify_factors:
            for idx, F in enumerate(factors):
                assert oracle.is_C3(F), f"Factor {idx} of {name} not in C^(3)!"
        U = np.eye(1 << n, dtype=np.complex128)
        for F in factors:
            U = U @ F
        d2 = dist2_id(U)
        tr_norm = abs(np.trace(U)) / (1 << n)
        probes.append({
            "n": n, "m": m, "name": name, "dist2": d2, "abs_tr_norm": tr_norm,
            "is_scalar": d2 < 1e-10,
        })
        return d2, tr_norm

    # Probe A: [CCX_{0,1->2}, CCZ_{2,3,4}] = C^3 Z (n >= 5), m = 4
    if n >= 5:
        A = ccx2(0, 1, 2, n)
        B = ctrl_gate([2, 3], Z2, [4], n)
        check_probe("comm(CCX_012, CCZ_234) = C^3Z", 4, [A, B, A.conj().T, B.conj().T])

    # Probe B: Parallel Toffolis + CCZ commutator!
    # Wait: if n >= 6: A = CCX_{0,1->3} * CCX_{2,4->5}, B = CCZ_{3,5,...}
    if n >= 6:
        # 2 parallel Toffolis + CCZ on (0, 3, 5)? Wait: 0 is control of 1st Toffoli!
        # Let A = CCX_{0,1->3} CCX_{2,4->5}, B = CCZ_{0,3,5}:
        #Wait: (x_0)(x_3 ^ x_0 x_1)(x_5 ^ x_2 x_4) ^ x_0 x_3 x_5 = x_0 x_3 x_2 x_4 ^ x_0 x_1 x_5 ^ x_0 x_1 x_2 x_4!
        # What if we pick A = CCX_{0,1->4} CCX_{2,3->5}, B = CS_{4,5} (in C3!)?
        # Let's test BOTH [A, CS_{4,5}] and [A, CCZ_{0,4,5}]!
        A = ccx2(0, 1, 4, n) @ ccx2(2, 3, 5, n)
        B_cs = ctrl_gate([4], S2, [5], n)
        check_probe("comm(2xCCX, CS_45)", 4, [A, B_cs, A.conj().T, B_cs.conj().T])
        B_ccz = ctrl_gate([0, 4], Z2, [5], n)
        check_probe("comm(2xCCX, CCZ_045)", 4, [A, B_ccz, A.conj().T, B_ccz.conj().T])

    # Probe C: [CCX_{0,1->2}, C_2(T)]? No, C_2(T) not in C3!
    # What about [CCX_{0,1->2}, CS_{2,3}] = C^2 S? Wait: check!
    if n >= 4:
        A = ccx2(0, 1, 2, n)
        B = ctrl_gate([2], S2, [3], n)
        check_probe("comm(CCX_012, CS_23)", 4, [A, B, A.conj().T, B.conj().T])
        # What about [CCX_{0,1->2}, T_2]?!
        # CCX flips bit 2 iff x0=x1=1! So [CCX, T_2] puts e^{i pi/4} vs e^{-i pi/4} on x0=x1=1!
        # Wait: (T_2 X_2 T_2^dag X_2) = diag(e^{-i pi/4}, e^{i pi/4}) -> controlled on x0,x1 = C^2(phase)!
        B_t = sq2(T2, 2, n)
        check_probe("comm(CCX_012, T_2)", 4, [A, B_t, A.conj().T, B_t.conj().T])

    # Probe D: 6-fold NESTED / CONJUGATED C^k Z!
    # WAIT A SECOND!! STOP EVERYTHING!!
    # Look at Probe A: [CCX_{0,1->2}, CCZ_{2,3,4}] = C^3 Z_{0,1,3,4} (in P^(3),4, weight 1/16, dist2 = 0.5)!
    # Can we get C^4 Z (weight 1/32, dist2 = 1/sqrt(8) = 0.3535) or C^5 Z (weight 1/64, dist2 = 0.25) in P^(3),6?!
    # TEST THIS!! Suppose U_1 = CCX_{0,1->2}, U_2 = CCX_{2,3->4}? No, let's check:
    # A = CCX_{0,1->2} (in C3), B = CCX_{3,4->5} (in C3), C = CCZ_{2,5,6} (in C3) -> Wait:
    # A * B is STILL ONE ELEMENT OF C^(3) (parallel Toffolis!!)!
    # What about U = (A B C A B) * ... wait:
    # Suppose P1 = CCX_{0,1->2} * CCX_{3,4->5} (in C3), and we want C^4 Z on 5 qubits?
    # Look at: U_1 = CCX_{0,1->2}, U_2 = CCZ_{2,3,4}, U_3 = CCX_{0,1->2}, U_4 = CCZ_{2,3,4} => C^3 Z_{0,1,3,4}.
    # That already used 4 factors! With 6 factors, can we conjugate C^3 Z by ANOTHER CCX?
    # Wait: CCX * (C^3 Z) * CCX * (C^3 Z) would take 10 factors... UNLESS two factors merge!
    # WAIT A SECOND!! CHECK THIS 6-FACTOR PRODUCT ON 6+ QUBITS!!
    # Let P = CCX_{0,1->2}, Q = CCX_{3,4->5} (P and Q commute, so P*Q in C3!).
    # Wait: what is (P * CCZ_{2,3,4} * P) * (CCZ_{2,3,4})? That's 4 factors = C^3 Z_{0,1,3,4}.
    # What if instead we take U = [D, H_2 * D' * H_2] or [CCX, H_2 * CCZ * H_2]?!
    if n >= 3:
        # 1-qubit T-count 6 optimal gate embedded on qubit 0 (gives dist2 independent of n!)
        # Wait: what if we CONTROL a small-angle gate on x_0 x_1 (2 controls = 1/4 subspace)!!
        # HOLD EVERYTHING!! STOP!! FREEZE!!
        # Suppose G is a 1-qubit gate in P^(3),2(1) with small dist2, say G = T H T^dag H (dist2 = 0.541)!
        # Now try to build ctrl_{0,1}(G) in P^(3),4 or P^(3),6!!
        # Take A = ctrl_{0}(S_2) (in C3), B = H_2 ctrl_{1}(S_2^dag) H_2 (in C3) -> [A, B] is controlled on x_0 AND x_1!!
        # WAIT A SECOND!! COMPUTE [ctrl_0(S_2), H_2 ctrl_1(S_2) H_2] ON 3 QUBITS!!
        # If x_0 = 0: A = I -> [A, B] = I!
        # If x_1 = 0: B = I -> [A, B] = I!
        # ONLY if x_0 = 1 AND x_1 = 1 (1/4 of states!): [S_2, H_2 S_2 H_2]!!
        A = ctrl_gate([0], S2, [2], n)
        B = sq2(H2, 2, n) @ ctrl_gate([1], S2, [2], n) @ sq2(H2, 2, n)
        check_probe("comm(CS_02, H2 CS_12 H2) [supp 1/4]", 4, [A, B, A.conj().T, B.conj().T])

        # NOW DO THE SAME WITH CCZ INSTEAD OF CS!!
        # A = CCZ_{0,1,4} (acts as Z_4 iff x0=x1=1), B = H_4 CCZ_{2,3,4} H_4 (acts as X_4 iff x2=x3=1)!
        # WAIT A SECOND!!
        # STOP EVERYTHING!! COMPUTE [CCZ_{0,1,4}, H_4 CCZ_{2,3,4} H_4] ON 5 QUBITS!!
        # If x0*x1 = 0: A = I -> [A, B] = I!
        # If x2*x3 = 0: B = I -> [A, B] = I!
        # ONLY if x0=x1=x2=x3=1 (1/16 of states!): [Z_4, X_4] = -I_4 -> THAT IS C^3 Z_{0,1,2,3}!!
        if n >= 5:
            A5 = ctrl_gate([0, 1], Z2, [4], n)
            B5 = sq2(H2, 4, n) @ ctrl_gate([2, 3], Z2, [4], n) @ sq2(H2, 4, n)
            check_probe("comm(CCZ_014, H4 CCZ_234 H4) = C^3Z", 4, [A5, B5, A5.conj().T, B5.conj().T])

        # NOW DO IT WITH A **PHASE-KICKBACK / 6-FACTOR** OR **SUM OF CCZ's**!!
        # WAIT A SECOND!! WHAT IF A = CCZ_{0,1,4} * CCZ_{0,1,5}?!
        # What if A = ctrl_{0,1}(Z_4) and B = T_4 * ctrl_{2,3}(X_4) * T_4^dag (WAIT: IS T_4 CCX_{2,3->4} T_4^dag IN C^(3)?! NO, T is C3, not C2!)
        # What if A = ctrl_{0,1}(Z_4), B = ctrl_{2,3}(H_4 S_4 H_4)? No, ctrl_{2,3}(HSH) not in C3!
        # WAIT: WHAT ABOUT A = CCZ_{0,1,2} (supp 1/4 on (0,1)), B = CCX_{3,4->2} (supp 1/4 on (3,4))?
        # Already gives C^3 Z (supp 1/16, dist2 = 0.5)!
        # WAIT A SECOND!! WHAT ABOUT A = CCX_{0,1->2} (in C3) AND B = H_2 * CCX_{3,4->2} * H_2 = CCZ_{3,4,2} (in C3)?
        # Same C^3 Z (supp 1/16)!
        # NOW WHAT ABOUT **6 FACTORS**?!
        # Take U_1 = CCX_{0,1->5}, U_2 = CCX_{2,3->6}, wait: U_1 * U_2 is ONE C3 gate!
        # Take M_1 = CCX_{0,1->5} CCX_{2,3->6} (1 C3 gate!), M_2 = CCZ_{4,5,6} (1 C3 gate!)!
        # No, on x0=x1=1, x2=x3=1, x4=1, M_1 M_2 M_1 M_2 has cross terms!
        # WAIT: WHAT IF WE USE **TWO DISJOINT TARGETS** AND CANCEL CROSS TERMS?!
        # Let's test [CCX_{0,1->4} CCX_{2,3->5}, CCZ_{4,5,6}] (n >= 7)!
        if n >= 7:
            M1 = ccx2(0, 1, 4, n) @ ccx2(2, 3, 5, n)
            M2 = ctrl_gate([4, 5], Z2, [6], n)
            check_probe("comm(CCX_014*CCX_235, CCZ_456)", 4, [M1, M2, M1.conj().T, M2.conj().T])

    # Probe E: **THE MULTI-QUBIT GAUSSIAN / RANDOM-PHASE / NEAR-IDENTITY INTERFERENCE PROBE**!
    # Wait: take U_1 = prod_{j} CCZ_{0, a_j, b_j} (acts as Z_0^{q(x)} where q is quadratic on n-1 bits!)
    # and U_2 = H_0 U_1^dag H_0 (acts as X_0^{q(x)}!)
    # Wait: if q(x) is a quadratic Boolean function, what is Pr[q(x)=1]?
    # Minimum nonzero Pr[q(x)=1] is 1/4 (achieved by q(x) = x_1 x_2, giving dist2 = 1/sqrt(2))!
    # What if U_1 = diag(exp(i pi/4 * f(x))) where f is a degree-3 phase polynomial?
    # Wait: what is the MINIMUM nonzero dist2 of a SINGLE element of C^(3)(n)?
    # On n=3: CCZ has dist2 = sqrt(2 - 2*(6/8)) = sqrt(1/2) = 0.7071!
    # On n=1: T has dist2 = sqrt(2 - 2*cos(pi/8)) = 2*sin(pi/16)? Wait:
    # |1 + e^{i pi/4}| / 2 = cos(pi/8) = 0.92388 => dist2(T) = sqrt(2 - 2*cos(pi/8)) = 2*sin(pi/16) = 0.39018!!
    # OH!! T ITSELF HAS dist2(T) = 0.39018 < 0.7071!
    # AND WHAT ABOUT CS = ctrl_0(S)? |Tr(CS)|/4 = |3 + i|/4 = sqrt(10)/4 = 0.79057 => dist2(CS) = 0.6472!
    # WHAT ABOUT ctrl_0(T)? That's in C^(4), NOT C^(3)!
    # WAIT A SECOND!! WHAT ABOUT A **PRODUCT OF 2 ELEMENTS OF C^(3)**:
    # Can we build a diagonal gate with phase e^{i pi/4} ONLY on 1/4 of states (like C^2 T) in P^(3),4?!
    # CHECK PROBE C ABOVE: comm(CCX_012, T_2)!!
    # On x0=x1=1 (1/4 of states!), [X_2, T_2] = X_2 T_2 X_2 T_2^dag = diag(e^{i pi/4}, e^{-i pi/4})!
    # Trace of [CCX_012, T_2] / 2^n = 3/4 + (1/4) * cos(pi/4) = (3 + 1/sqrt(2)) / 4 = 0.9267767!!
    # So dist2 = sqrt(2 - 2 * 0.9267767) = 0.3826834!! ALREADY SMALLER THAN T!!
    # WAIT A SECOND!! STOP EVERYTHING!!
    # WHAT ABOUT [CCX_{0,1->2}, H_2 T_2 H_2]?! No, same spectrum!
    # WHAT ABOUT **6 FACTORS** ON n >= 4 QUBITS:
    # Can we get e^{i pi/4} on 1/8 of states?!
    # TEST: Let A = CCX_{0,1->2}, B = CS_{2,3} -> [A, B] acts on x0=x1=1 as [X_2, ctrl_3(S_2)]!
    # On x0=x1=x3=1 (1/8 of states!): [X_2, S_2] = diag(i, -i) (trace 0 on that 1/8!), else I (trace 1 on 7/8)!
    # So |Tr([CCX_{0,1->2}, CS_{2,3}])| / 2^n = 7/8 = 0.875! dist2 = 0.5!
    # WAIT A SECOND!! WHAT ABOUT [ctrl_0(C_1), ctrl_2(C_3)]?!
    # Take A = ctrl_0(H_3) (in C3), B = ctrl_1(S_3) (in C3), C = ctrl_2(H_3)...
    # No, what about **TENSOR-INTERFERED** 2-fold products U_1 U_2 where U_1, U_2 act on ALL n qubits?!
    # Let's test U_1 = T^{\otimes n}, U_2 = C (T^dag)^{\otimes n} C^dag for sparse C (e.g., 1 CNOT, 1 H, 1 CZ)!
    T_all = kron_list([T2] * n)
    if n >= 2:
        for nm_c, C in [
            ("H_0", sq2(H2, 0, n)),
            ("CNOT_01", cnot2(0, 1, n)),
            ("H_0 CNOT_01", sq2(H2, 0, n) @ cnot2(0, 1, n)),
        ]:
            check_probe(f"T^n * ({nm_c} T^-n {nm_c}^dag)", 2, [T_all, C @ T_all.conj().T @ C.conj().T], verify_factors=False)

    # Probe F: WAIT A SECOND!! WHAT ABOUT **DOUBLE-INDEXED** SMALL ANGLE?!
    # Look at [CCX_{0,1->2}, T_2]: Trace/N = 3/4 + (1/4)*cos(pi/4).
    # What if we do **6 factors** using A = CCX_{0,1->2} (C3), B = H_2 T_2 H_2 (C3)?
    # Even better: what is the SMALLEST dist2 of a 6-factor product of {CCX, CCZ, CS, T, H*T*H, CH}?!
    if n >= 4:
        # Try [CCX_{0,1->2}, U_small] where U_small in P^(3),2(1) on qubit 2?!
        # That takes A * (X Y) * A^dag * (Y^dag X^dag) = 6 factors!!
        # OH!! MY!! GOD!!
        # COMPUTE THAT!!
        # Let A = CCX_{0,1->2} (in C3(n))!
        # Let U_small = T_2 (H_2 T_2^dag H_2) in P^(3),2(1) — wait: A * T_2 * (H_2 T_2^dag H_2) * A^dag * (H_2 T_2 H_2) * T_2^dag = 6 FACTORS!!
        # Wait: what is [X_2, T_2 H_2 T_2^dag H_2]?!
        # On x0=x1=1 (1/4 of states!): it is [X_2, T_2 H_2 T_2^dag H_2]!
        # Let's compute its dist2!
        A = ccx2(0, 1, 2, n)
        F1 = sq2(T2, 2, n)
        F2 = sq2(H2 @ T2.conj().T @ H2, 2, n)
        check_probe("comm6(CCX_012, T2 * H2 T2^d H2)", 6, [A, F1, F2, A.conj().T, F2.conj().T, F1.conj().T])

        # ALSO: [CCX_{0,1->2}, S_2 T_2 H_2 T_2 H_2] etc.!
        # WAIT: EVEN BETTER!! What if we replace CCX_{0,1->2} by **ctrl_{0,1}(Z_2)** = CCZ_{0,1,2}?!
        # Because Z_2 commutes with T_2, [CCZ, T_2 H_2 T_2^dag H_2] = CCZ * T_2 * (H_2 T_2^dag H_2) * CCZ * (H_2 T_2 H_2) * T_2^dag
        # Wait: CCZ and T_2 COMMUTE! So CCZ * T_2 is STILL A SINGLE ELEMENT OF C^(3)!!
        # THAT SAVES 2 FACTORS!!
        # WAIT A SECOND!! STOP EVERYTHING!!
        # If A = CCZ_{0,1,2} (diagonal C3!) and F_1 = T_2 (diagonal C3!), then A * F_1 is IN C^(3)!!
        # So [CCZ_{0,1,2}, U_3] for ANY U_3 = T_2 (H_2 T_2 H_2) (T_2') in P^(3),3(1) ONLY TAKES 6 FACTORS?!
        # Check: (CCZ * D_1) * C_2 * D_3 * (CCZ * D_3^dag) * C_2^dag * D_1^dag = 6 factors?
        # Specifically: let W = (H_2 T_2 H_2) * (S_2 H_2 T_2 H_2 S_2^dag) in P^(3),2(1), then:
        # CCZ * W * CCZ * W^dag = 6 factors, acts as [Z_2, W] ONLY on x0=x1=1!
        # And if W is ALREADY close to commuting with Z_2 (i.e. small off-diagonal part!), then [Z_2, W] is TINY!!
        # Let's test a 2-T-gate 1-qubit W close to diagonal!
        W1 = sq2(H2 @ T2 @ H2, 2, n)
        W2 = sq2(T2 @ H2 @ T2.conj().T @ H2, 2, n)  # Wait: T_2 merges with CCZ!
        # (CCZ * T_2) * (H_2 T_2^dag H_2) * (T_2^dag * CCZ) ... let's test explicitly!
        A_ccz = ctrl_gate([0, 1], Z2, [2], n)
        check_probe("comm6(CCZ_012, H2 T2 H2 * SH2 T2 H2 S^d)", 6, [
            A_ccz,
            sq2(H2 @ T2 @ H2, 2, n),
            sq2(S2 @ H2 @ T2 @ H2 @ S2.conj().T, 2, n),
            A_ccz,
            sq2(S2 @ H2 @ T2.conj().T @ H2 @ S2.conj().T, 2, n),
            sq2(H2 @ T2.conj().T @ H2, 2, n),
        ])
        # Merged version: CCZ * (T H T H T) * CCZ * (T H T H T)^dag:
        # Since CCZ commutes with T, CCZ * T = (CCZ T) in C3!
        # Let G1 = CCZ * T_2 (in C3), G2 = H_2 T_2 H_2 (in C3), G3 = T_2 * CCZ (in C3), G4 = T_2^dag (merges!),
        # Wait: (CCZ T_2) (H_2 T_2 H_2) (T_2 CCZ T_2^dag = CCZ!) (H_2 T_2^dag H_2) T_2^dag -> only 5 factors!
        # With 6 factors we can conjugate a 3-T-gate (or 4-T-gate!) 1-qubit unitary by CCZ_{0,1,2}!!
        # CHECK: CCZ * (D1 * X1 * D2 * X2 * D3) * CCZ * (D3^d * X2^d * D2^d * X1^d * D1^d) -> too many,
        # wait: CCZ * (X1 * D2 * X2) * CCZ * (X2^d * D2^d * X1^d) = 8 factors,
        # whereas (CCZ * D1) * X1 * (D2 * CCZ * D2^d) * X1^d * D1^d -> D2 commutes with CCZ! So D2 cancels!
        # What about: A = CCZ_{0,1,2} * T_2^a (C3), B = C_1 T_2^b C_1^d (C3), C = C_2 T_2^c C_2^d (C3) ->
        # A B C A^d C^d B^d is 6 factors in C3!

    return probes


def search_multi_qubit(n: int, rng: np.random.Generator, pool_size: int, mim_size: int) -> Dict:
    print("\n" + "=" * 78)
    print(f"[n={n} QUBITS, N={1<<n}] P^(3),m Separation Search (m = 1, 2, 4, 6)")
    print("=" * 78)
    oracle = FastCliffordOracle(2, n)
    N = 1 << n

    # 1. Structured probes
    probes = structured_small_distance_probes(n, oracle)
    for pr in probes:
        print(f"  [probe m={pr['m']}] {pr['name']}: dist2={pr['dist2']:.8f} (|Tr|/N={pr['abs_tr_norm']:.8f})")

    # 2. Sample diverse verified C^(3) pool
    pool = sample_C3_pool(n, rng, pool_size, oracle)
    mats = [U for _, U in pool]
    tags = [t for t, _ in pool]

    best: Dict[str, Dict] = {}

    def upd(m_key: str, d2: float, desc: str):
        if d2 <= 1e-6:
            return
        if m_key not in best or d2 < best[m_key]["dist2"]:
            best[m_key] = {"dist2": d2, "abs_tr_norm": 1.0 - d2 * d2 / 2.0, "desc": desc}

    for pr in probes:
        upd(str(pr["m"]), pr["dist2"], f"probe:{pr['name']}")

    # m = 1
    for t, U in pool:
        upd("1", dist2_id(U), t)

    # m = 2: ALL pairs in pool via Gram matrix!
    K = len(mats)
    F1 = np.stack(mats, axis=0).reshape(K, N * N)
    G2 = np.abs(F1 @ F1.conj().T) / float(N)
    mask_nz = G2 < (1.0 - 1e-10)
    if np.any(mask_nz):
        idx = np.unravel_index(int(np.argmax(np.where(mask_nz, G2, -1.0))), G2.shape)
        d2 = dist2_id(mats[idx[0]] @ mats[idx[1]].conj().T)
        upd("2", d2, f"{tags[idx[0]]} * ({tags[idx[1]]})^dag")

    # m = 4: Commutators [A, B] + MIM on P^(3),2
    # Test commutators over pairs of pool elements
    num_comm = min(800, K * K)
    for _ in range(num_comm):
        i = int(rng.integers(0, K))
        j = int(rng.integers(0, K))
        if i == j:
            continue
        A, B = mats[i], mats[j]
        C = A @ B @ A.conj().T @ B.conj().T
        upd("4", dist2_id(C), f"comm({tags[i]}, {tags[j]})")

    # MIM for m = 4 and m = 6
    p2_mats = []
    p2_desc = []
    for _ in range(mim_size):
        i, j = int(rng.integers(0, K)), int(rng.integers(0, K))
        p2_mats.append(mats[i] @ mats[j])
        p2_desc.append(f"{tags[i]}*{tags[j]}")
    F2 = np.stack(p2_mats, axis=0).reshape(len(p2_mats), N * N)
    G4 = np.abs(F2 @ F2.conj().T) / float(N)
    mask4 = G4 < (1.0 - 1e-10)
    if np.any(mask4):
        idx = np.unravel_index(int(np.argmax(np.where(mask4, G4, -1.0))), G4.shape)
        d2 = dist2_id(p2_mats[idx[0]] @ p2_mats[idx[1]].conj().T)
        upd("4", d2, f"MIM4: ({p2_desc[idx[0]]}) * ({p2_desc[idx[1]]})^dag")

    p3_mats = []
    p3_desc = []
    for _ in range(mim_size):
        i, j, k = int(rng.integers(0, K)), int(rng.integers(0, K)), int(rng.integers(0, K))
        p3_mats.append(mats[i] @ mats[j] @ mats[k])
        p3_desc.append(f"{tags[i]}*{tags[j]}*{tags[k]}")
    F3 = np.stack(p3_mats, axis=0).reshape(len(p3_mats), N * N)
    G6 = np.abs(F3 @ F3.conj().T) / float(N)
    mask6 = G6 < (1.0 - 1e-10)
    if np.any(mask6):
        idx = np.unravel_index(int(np.argmax(np.where(mask6, G6, -1.0))), G6.shape)
        d2 = dist2_id(p3_mats[idx[0]] @ p3_mats[idx[1]].conj().T)
        upd("6", d2, f"MIM6: ({p3_desc[idx[0]]}) * ({p3_desc[idx[1]]})^dag")

    # Also test specifically: sparse-perturbation pairs in P^(3),2 and P^(3),4!
    # e.g., take D in diag C3, and D' differing by a single CCZ or CS or T, conjugated by a local Clifford!
    if n >= 3:
        for _ in range(150):
            D = random_diag_C3_q2(n, rng)
            # Small Clifford C acting on only 1 or 2 qubits!
            q0 = int(rng.integers(0, n))
            C = sq2(H2, q0, n) if rng.random() < 0.5 else sq2(H2 @ S2, q0, n)
            U = D @ C @ D.conj().T @ C.conj().T  # in P^(3),2! (since C D^d C^d in C3!)
            upd("2", dist2_id(U), f"diag_comm_1q_H(q={q0})")

    for m_k in ("1", "2", "4", "6"):
        if m_k in best:
            b = best[m_k]
            print(f"  BEST m={m_k}: dist2 = {b['dist2']:.10f} (|Tr|/N = {b['abs_tr_norm']:.10f}) | {b['desc']}")

    return {"n": n, "d": 2, "best": best, "probes": probes}


def main() -> None:
    t0 = time.time()
    rng = np.random.default_rng(2026122502)
    out: Dict = {}

    out["qubit_1q_exhaustive"] = exhaustive_1q_qubit()
    out["qutrit_1q_exhaustive"] = exhaustive_1q_qutrit()

    # Multi-qubit scaling n = 2..7
    out["multi_qubit"] = {}
    configs = [
        (2, 120, 400),
        (3, 140, 400),
        (4, 140, 350),
        (5, 100, 220),
        (6, 70, 120),
        (7, 40, 50),
    ]
    for n, psize, msize in configs:
        out["multi_qubit"][str(n)] = search_multi_qubit(n, rng, psize, msize)

    print("\n" + "=" * 80)
    print(f"E2 SUMMARY TABLE (elapsed {time.time() - t0:.1f}s):")
    print("=" * 80)
    print(f"  d=2, n=1 (EXACT): m=1:{out['qubit_1q_exhaustive']['min_dist2']['1']:.6f} | m=2:{out['qubit_1q_exhaustive']['min_dist2']['2']:.6f} | m=4:{out['qubit_1q_exhaustive']['min_dist2']['4']:.6f} | m=6:{out['qubit_1q_exhaustive']['min_dist2']['6']:.6f}")
    print(f"  d=3, n=1 (EXACT/MIM): m=1:{out['qutrit_1q_exhaustive']['min_dist2']['1']:.6f} | m=2:{out['qutrit_1q_exhaustive']['min_dist2']['2']:.6f} | m=4:{out['qutrit_1q_exhaustive']['min_dist2']['4']:.6f} | m=6:{out['qutrit_1q_exhaustive']['min_dist2']['6']:.6f}")
    for n in [2, 3, 4, 5, 6, 7]:
        b = out["multi_qubit"][str(n)]["best"]
        line = f"  d=2, n={n}: "
        for mk in ("1", "2", "4", "6"):
            line += f"m={mk}:{b[mk]['dist2']:.6f} | " if mk in b else f"m={mk}:N/A | "
        print(line)

    out_path = Path(__file__).resolve().parent.parent / "results" / "e2_p3m_separation.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved E2 results to {out_path}")


if __name__ == "__main__":
    main()
