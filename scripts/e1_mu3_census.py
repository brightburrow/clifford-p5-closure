#!/usr/bin/env python3
"""
Experiment E1: Exact mu_3(V) Density Census for V not in C^(4) (arXiv:2605.26983 §6.1 Obstacle 1).

Computes exact:
  S_k(V) = { h in F_d^{2n} : V W_h V^dag in C^(k)(n) }
  mu_k(V) = |S_k(V)| / d^{2n}

for:
  1. All BrightBurrow De Silva counterexamples (V_3q, V_4q_3gate, V_4q_suite1, V_p2, V^(3), V_p3)
     and de Silva-Lautsch 5-qubit non-GSC U_dSL and U_dSL^dag.
  2. Systematic structured families on qubits (d=2, n=1..5) and qutrits (d=3, n=1..3):
     - Diagonal phase gates (degree 4, 5, irrational angles, C^r T, C^r sqrt(T), sparse phases)
     - 1-control gates ctrl_0(W) for W in C^(3), C^(4), C^(2)*C^(3), random U
     - Multi-control gates C^r H, C^r S, C^r X, C^r Z, C^r T, ctrl_0(A) ctrl_1(B), 3-control Cliffords
     - Block-diagonal multiplexed Cliffords diag(C_0, ..., C_{2^r - 1})
     - Permutations Pi_pi of degree 3, 4 (transpositions, 3-cycles, random permutations)
     - Semi-Clifford gates C_1 D C_2 and products of C^(3) / C^(4) gates
     - Tensor-product invariance check: mu_3(V otimes I) == mu_3(V)
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np


# ==============================================================================
# FAST EXACT C^(1), C^(2), C^(3) MEMBERSHIP ORACLE (QUBITS d=2 & QUDITS prime d)
# ==============================================================================
class FastCliffordOracle:
    """
    Fast exact membership oracle for C^(1) (up to U(1) phase), C^(2), and C^(3)
    on (C^d)^{otimes n} for any prime d >= 2.

    Uses the exact theorem:
      - M in U(1) * C^(1)  <==>  for all g in {X_j, Z_j}, M g M^dag = omega^{s_g} g (s_g in Z_d)
        (by Schur's lemma on the irreducible Weyl representation).
      - U in C^(2)         <==>  for all g in {X_j, Z_j}, U g U^dag in U(1) * C^(1).
      - U in C^(3)         <==>  for all g in {X_j, Z_j}, U g U^dag in C^(2)
        (exact because C^(2) IS a group!).
    """

    def __init__(self, d: int, n: int, tol: float = 1e-7) -> None:
        self.d = d
        self.n = n
        self.N = d ** n
        self.tol = tol
        self.omega = np.exp(2j * np.pi / d)
        self.tau = ((-1) ** d) * np.exp(1j * np.pi / d)
        self.omegas = np.array([self.omega ** k for k in range(d)], dtype=np.complex128)

        # Fast monomial representation of X_j (column perm) and Z_j (phase diag)
        # X_j |k> = |perm_j[k]>, so:
        #   (U @ X_j)[:, k] = U[:, perm_j_inv[k]]? Wait:
        #   (U @ X_j)_{a, k} = sum_b U_{a, b} (X_j)_{b, k} = U_{a, perm_j[k]}!
        # Let's verify: (X_j)_{b, k} = delta_{b, perm_j[k]} since X_j |k> = |perm_j[k]>.
        # So (U @ X_j)[:, k] = U[:, perm_j[k]], and (U @ X_j @ U^dag) = U[:, perm_j] @ U^dag!
        self.x_perms: List[np.ndarray] = []
        self.z_diags: List[np.ndarray] = []
        for j in range(n):
            stride = d ** (n - 1 - j)
            perm = np.zeros(self.N, dtype=np.int64)
            z_diag = np.zeros(self.N, dtype=np.complex128)
            for k in range(self.N):
                digit = (k // stride) % d
                nxt = (digit + 1) % d
                perm[k] = k + (nxt - digit) * stride
                z_diag[k] = self.omega ** digit
            self.x_perms.append(perm)
            self.z_diags.append(z_diag)

        # Build dense generator matrices only for small sanity checks
        self.G_dense: List[np.ndarray] = []
        for j in range(n):
            M = np.zeros((self.N, self.N), dtype=np.complex128)
            M[self.x_perms[j], np.arange(self.N)] = 1.0
            self.G_dense.append(M)
        for j in range(n):
            self.G_dense.append(np.diag(self.z_diags[j]))

    def conj_X(self, U: np.ndarray, j: int) -> np.ndarray:
        """Compute U X_j U^dag quickly."""
        return U[:, self.x_perms[j]] @ U.conj().T

    def conj_Z(self, U: np.ndarray, j: int) -> np.ndarray:
        """Compute U Z_j U^dag quickly."""
        return (U * self.z_diags[j][None, :]) @ U.conj().T

    def is_pauli_mod_phase(self, M: np.ndarray) -> bool:
        """
        Check M in U(1) * C^(1):
        M g M^dag = omega^s g  <==>  M g = omega^s g M  for all g in {X_j, Z_j}!
        HOLD ON! M g = omega^s g M needs ZERO matrix multiplication!!
        - For g = Z_j: (M Z_j)_{a,b} = M_{a,b} z_j[b], (Z_j M)_{a,b} = z_j[a] M_{a,b}.
          So M Z_j = omega^s Z_j M  <==>  for all (a,b) with |M_{a,b}| > tol,
          z_j[b] / z_j[a] == omega^s!
        - For g = X_j: (M X_j)_{a,b} = M_{a, perm_j[b]}, (X_j M)_{a,b} = M_{inv_perm_j[a], b}.
          Equivalently M[perm_j[a], perm_j[b]] = omega^{-s} M[a, b]!
        WAIT A SECOND! That's O(n N^2) with ZERO matmuls!
        """
        tol = self.tol
        # First check Z_j commutation: M_{a, b} * z_j[b] = omega^s * z_j[a] * M_{a, b}
        # Even simpler and completely foolproof: compare M @ Z_j vs omega^s * Z_j @ M
        for j in range(self.n):
            zd = self.z_diags[j]
            lhs = M * zd[None, :]
            rhs = zd[:, None] * M
            # Compute overlap to find candidate s in O(N^2)
            # Since M is unitary, <rhs, lhs> / N = omega^s if exact!
            ov = np.vdot(rhs, lhs) / self.N
            if abs(abs(ov) - 1.0) > tol:
                return False
            # Also check ov is a d-th root of unity
            if np.min(np.abs(self.omegas - ov)) > tol:
                return False
        for j in range(self.n):
            p = self.x_perms[j]
            # (M X_j)_{a, b} = M_{a, p[b]}
            # (X_j M)_{p[a], b} = M_{a, b}  =>  (X_j M)_{a, b} -> instead compare M[:, p] with X_j M
            # Wait: <X_j M, M X_j> = Tr(M^dag X_j^dag M X_j) = sum_{a,b} conj(M[p_inv[a], b]) M[a, p[b]]
            # Let a' = p_inv[a] => a = p[a']: sum_{a', b} conj(M[a', b]) M[p[a'], p[b]]!
            ov = np.vdot(M, M[p][:, p]) / self.N
            if abs(abs(ov) - 1.0) > tol:
                return False
            if np.min(np.abs(self.omegas - ov)) > tol:
                return False
        return True

    def is_C2(self, U: np.ndarray) -> bool:
        """Exact C^(2) check: U g U^dag in U(1)*C^(1) for all 2n generators g."""
        Uh = U.conj().T
        for j in range(self.n):
            if not self.is_pauli_mod_phase(U[:, self.x_perms[j]] @ Uh):
                return False
        for j in range(self.n):
            if not self.is_pauli_mod_phase((U * self.z_diags[j][None, :]) @ Uh):
                return False
        return True

    def is_C3(self, U: np.ndarray) -> bool:
        """Exact C^(3) check: U g U^dag in C^(2) for all 2n generators g."""
        Uh = U.conj().T
        for j in range(self.n):
            if not self.is_C2(U[:, self.x_perms[j]] @ Uh):
                return False
        for j in range(self.n):
            if not self.is_C2((U * self.z_diags[j][None, :]) @ Uh):
                return False
        return True

    def conj_weyl_coords(self, V: np.ndarray, Vh: np.ndarray, u: Tuple[int, ...], v: Tuple[int, ...]) -> np.ndarray:
        """Compute V (Z^u X^v) V^dag (up to global phase, irrelevant for C^(k) membership)."""
        # Build diagonal Z^u and permutation X^v in O(N)
        d, n, N = self.d, self.n, self.N
        # Fast vectorized index computation
        idx = np.arange(N, dtype=np.int64)
        perm = np.zeros(N, dtype=np.int64)
        phase_exp = np.zeros(N, dtype=np.int64)
        rem = idx.copy()
        for j in range(n - 1, -1, -1):
            dig = rem % d
            rem //= d
            if u[j]:
                phase_exp += u[j] * dig
            ndig = (dig + v[j]) % d if v[j] else dig
            perm += ndig * (d ** (n - 1 - j))
        # (Z^u X^v)|k> = omega^{phase_exp[perm[k]]} |perm[k]>
        # Wait: X^v |k> = |perm[k]>, then Z^u |perm[k]> = omega^{u . digits(perm[k])} |perm[k]>.
        # Actually Z^u X^v = omega^{const} X^v Z^u, and global phase cancels in V W V^dag!
        # Let's compute (V @ (X^v @ Z^u)) @ V^dag = (V[:, perm] * omega^{phase_exp}[None, :]) @ V^dag!
        # Wait: (X^v Z^u)|k> = omega^{phase_exp[k]} |perm[k]>, so col k of (V X^v Z^u) is
        # V[:, perm[k]] * omega^{phase_exp[k]}! Exact up to global phase!
        ph = self.omegas[phase_exp % d]
        return (V[:, perm] * ph[None, :]) @ Vh

    def exact_mu3(self, V: np.ndarray, return_mask: bool = False):
        """
        Compute exact mu_3(V) = |{h in F_d^{2n} : V W_h V^dag in C^(3)}| / d^{2n}.
        Note: h=0 always gives I in C^(3).
        """
        d, n = self.d, self.n
        total = d ** (2 * n)
        Vh = V.conj().T
        passed = 0
        mask = np.zeros(total, dtype=bool) if return_mask else None
        for idx in range(total):
            rem = idx
            digits = [0] * (2 * n)
            for pos in range(2 * n):
                digits[pos] = rem % d
                rem //= d
            u = tuple(digits[:n])
            v = tuple(digits[n:])
            if idx == 0:
                ok = True
            else:
                M = self.conj_weyl_coords(V, Vh, u, v)
                ok = self.is_C3(M)
            if ok:
                passed += 1
                if return_mask:
                    mask[idx] = True
        if return_mask:
            return passed, total, passed / total, mask
        return passed, total, passed / total

    def exact_mu2(self, V: np.ndarray):
        """Exact mu_2(V) = |{h : V W_h V^dag in C^(2)}| / d^{2n} (for sanity checks)."""
        d, n = self.d, self.n
        total = d ** (2 * n)
        Vh = V.conj().T
        passed = 0
        for idx in range(total):
            if idx == 0:
                passed += 1
                continue
            rem = idx
            digits = [0] * (2 * n)
            for pos in range(2 * n):
                digits[pos] = rem % d
                rem //= d
            u = tuple(digits[:n])
            v = tuple(digits[n:])
            M = self.conj_weyl_coords(V, Vh, u, v)
            if self.is_C2(M):
                passed += 1
        return passed, total, passed / total


# ==============================================================================
# GATE BUILDERS (QUBITS d=2 & QUTRITS d=3)
# ==============================================================================
I2 = np.eye(2, dtype=np.complex128)
X2 = np.array([[0, 1], [1, 0]], dtype=np.complex128)
Y2 = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
Z2 = np.array([[1, 0], [0, -1]], dtype=np.complex128)
H2 = np.array([[1, 1], [1, -1]], dtype=np.complex128) / math.sqrt(2.0)
S2 = np.array([[1, 0], [0, 1j]], dtype=np.complex128)
T2 = np.array([[1, 0], [0, np.exp(1j * np.pi / 4)]], dtype=np.complex128)
SQRT_T2 = np.array([[1, 0], [0, np.exp(1j * np.pi / 8)]], dtype=np.complex128)
T4_2 = np.array([[1, 0], [0, np.exp(1j * np.pi / 16)]], dtype=np.complex128)


def kron_list(mats: List[np.ndarray]) -> np.ndarray:
    out = np.array([[1.0 + 0j]], dtype=np.complex128)
    for m in mats:
        out = np.kron(out, m)
    return out


def sq2(G: np.ndarray, idx: int, n: int) -> np.ndarray:
    return kron_list([G if i == idx else I2 for i in range(n)])


def cnot2(c: int, t: int, n: int) -> np.ndarray:
    dim = 1 << n
    M = np.zeros((dim, dim), dtype=np.complex128)
    for x in range(dim):
        cb = (x >> (n - 1 - c)) & 1
        M[x ^ (cb << (n - 1 - t)), x] = 1.0
    return M


def cz2(c: int, t: int, n: int) -> np.ndarray:
    dim = 1 << n
    d = np.ones(dim, dtype=np.complex128)
    for x in range(dim):
        if ((x >> (n - 1 - c)) & 1) and ((x >> (n - 1 - t)) & 1):
            d[x] = -1.0
    return np.diag(d)


def ccx2(c1: int, c2: int, t: int, n: int) -> np.ndarray:
    dim = 1 << n
    M = np.zeros((dim, dim), dtype=np.complex128)
    for x in range(dim):
        if ((x >> (n - 1 - c1)) & 1) and ((x >> (n - 1 - c2)) & 1):
            M[x ^ (1 << (n - 1 - t)), x] = 1.0
        else:
            M[x, x] = 1.0
    return M


def ctrl_gate(ctrls: List[int], target_mat: np.ndarray, target_qubits: List[int], n: int) -> np.ndarray:
    """Apply multi-controlled target_mat on target_qubits controlled on ctrls (all = 1)."""
    dim = 1 << n
    M = np.eye(dim, dtype=np.complex128)
    k = len(target_qubits)
    assert target_mat.shape == (1 << k, 1 << k)
    other_qubits = [q for q in range(n) if q not in target_qubits]
    # Iterate over assignments to other_qubits where all ctrls == 1
    for a in range(1 << len(other_qubits)):
        bits = [0] * n
        for idx_q, q in enumerate(other_qubits):
            bits[q] = (a >> (len(other_qubits) - 1 - idx_q)) & 1
        if not all(bits[c] == 1 for c in ctrls):
            continue
        # Collect basis indices for target_qubits
        idxs = []
        for t_val in range(1 << k):
            b2 = list(bits)
            for idx_t, q in enumerate(target_qubits):
                b2[q] = (t_val >> (k - 1 - idx_t)) & 1
            num = 0
            for bb in b2:
                num = (num << 1) | bb
            idxs.append(num)
        for r_i, r in enumerate(idxs):
            for c_i, c in enumerate(idxs):
                M[r, c] = target_mat[r_i, c_i]
    return M


def block_diag_list(blocks: List[np.ndarray]) -> np.ndarray:
    k = blocks[0].shape[0]
    dim = k * len(blocks)
    M = np.zeros((dim, dim), dtype=np.complex128)
    for i, B in enumerate(blocks):
        M[i * k : (i + 1) * k, i * k : (i + 1) * k] = B
    return M


def perm_matrix(perm: List[int]) -> np.ndarray:
    N = len(perm)
    M = np.zeros((N, N), dtype=np.complex128)
    for x, y in enumerate(perm):
        M[y, x] = 1.0
    return M


def build_V3q() -> np.ndarray:
    """Exact 3-qubit V_3q from BrightBurrow desilva-generator-conj."""
    S2d = S2.conj().T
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

    U_inv = perm3((2, 0, 1)) @ cnot2(0, 1, 3) @ kron_list([H2, I2, H2])
    C_R_dag = (kron_list([I2, S2d, I2]) @ cz2(0, 1, 3) @ cz2(1, 2, 3) @ U_inv).conj().T
    D0 = np.diag([1.0, z8, 1j, -z8])
    D1 = np.diag([1.0, z8_7, 1j, z8_7])
    C_rel = np.array(
        [[-is2, is2, 0, 0], [0, 0, is2, -is2], [0, 0, is2, is2], [is2, is2, 0, 0]],
        dtype=np.complex128,
    )
    W_blk = block_diag_list([D0, C_rel @ D1])
    return W_blk @ C_R_dag


def build_V4q_3gate() -> np.ndarray:
    """All-real 3-gate non-GSC V_4q = diag(I_4, H_0, H_1 CX_{1->0}, H_0 H_1 CZ)."""
    b0 = np.eye(4, dtype=np.complex128)
    b1 = np.kron(H2, I2)
    b2 = np.kron(I2, H2) @ cnot2(1, 0, 2)
    b3 = np.kron(H2, H2) @ cz2(0, 1, 2)
    return block_diag_list([b0, b1, b2, b3])


def build_V4q_suite1() -> np.ndarray:
    """Exact Z[sqrt(2)] O(16) counterexample diag(I_4, A, AD, D)."""
    A = sq2(Z2, 1, 2) @ sq2(X2, 0, 2) @ cnot2(0, 1, 2) @ sq2(H2, 0, 2)
    D = np.kron(H2, H2)
    return block_diag_list([np.eye(4, dtype=np.complex128), A, A @ D, D])


def build_Vp2() -> np.ndarray:
    """Universal Theorem 1 counterexample at p=2 (4 qubits)."""
    SWAP2 = np.array([[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]], dtype=np.complex128)
    A = np.kron(H2 @ S2.conj().T @ H2, I2)
    B = SWAP2 @ np.kron(I2, S2)
    return block_diag_list([np.eye(4, dtype=np.complex128), A, B, B @ A])


def build_V_bounded_jump_6q() -> np.ndarray:
    """Theorem 3 purely rational O(64) V^(3) in C^(5)(6) \\ C^(4)(6)."""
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

    Rev = qperm([3, 2, 1, 0], 4)
    Cyc = qperm([1, 2, 3, 0], 4)
    A = H4 @ Rev
    B = Cyc @ A
    return block_diag_list([np.eye(16, dtype=np.complex128), A, B, Cyc])


def build_U_dSL_5q() -> np.ndarray:
    """de Silva & Lautsch (2609.11903 Thm 8.1) 5-qubit U in C_5(5)\\C_4(5), U^dag not in C_inf."""
    A = cnot2(1, 2, 3) @ cz2(1, 2, 3)
    B = cnot2(1, 2, 3) @ cnot2(0, 1, 3) @ sq2(H2, 0, 3)
    return ctrl_gate([0], B, [2, 3, 4], 5) @ ctrl_gate([1], A, [2, 3, 4], 5)


def all_1q_cliffords() -> List[np.ndarray]:
    """Generate all 24 single-qubit Cliffords mod global phase."""
    gens = [H2, S2]
    group = [I2]

    def proj_eq(A, B):
        ov = np.vdot(A, B) / 2.0
        return abs(abs(ov) - 1.0) < 1e-8

    idx = 0
    while idx < len(group):
        cur = group[idx]
        idx += 1
        for g in gens:
            nxt = cur @ g
            if not any(proj_eq(nxt, x) for x in group):
                group.append(nxt)
    assert len(group) == 24
    return group


def random_clifford_q2(n: int, rng: np.random.Generator, depth: int = 30) -> np.ndarray:
    U = np.eye(1 << n, dtype=np.complex128)
    for _ in range(depth):
        choice = int(rng.integers(0, 3 if n >= 2 else 2))
        if choice == 0:
            q = int(rng.integers(0, n))
            U = sq2(H2, q, n) @ U
        elif choice == 1:
            q = int(rng.integers(0, n))
            U = sq2(S2, q, n) @ U
        else:
            q1, q2 = rng.choice(n, size=2, replace=False)
            U = cnot2(int(q1), int(q2), n) @ U
    return U


def random_diag_C3_q2(n: int, rng: np.random.Generator) -> np.ndarray:
    """Random diagonal gate in C^(3)(n): exp(i pi/4 (sum a_i x_i + 2 sum b_ij x_i x_j + 4 sum c_ijk x_i x_j x_k))."""
    dim = 1 << n
    exps = np.zeros(dim, dtype=np.int64)
    bits = np.array([[(x >> (n - 1 - i)) & 1 for i in range(n)] for x in range(dim)], dtype=np.int64)
    for i in range(n):
        exps += int(rng.integers(0, 8)) * bits[:, i]
    for i in range(n):
        for j in range(i + 1, n):
            exps += 2 * int(rng.integers(0, 4)) * (bits[:, i] * bits[:, j])
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                exps += 4 * int(rng.integers(0, 2)) * (bits[:, i] * bits[:, j] * bits[:, k])
    return np.diag(np.exp(1j * (np.pi / 4.0) * (exps % 8)))


def random_diag_C4_q2(n: int, rng: np.random.Generator) -> np.ndarray:
    """Random diagonal gate in C^(4)(n): exp(i pi/8 (lin + 2*quad + 4*cub + 8*quart))."""
    dim = 1 << n
    exps = np.zeros(dim, dtype=np.int64)
    bits = np.array([[(x >> (n - 1 - i)) & 1 for i in range(n)] for x in range(dim)], dtype=np.int64)
    for i in range(n):
        exps += int(rng.integers(0, 16)) * bits[:, i]
    for i in range(n):
        for j in range(i + 1, n):
            exps += 2 * int(rng.integers(0, 8)) * (bits[:, i] * bits[:, j])
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                exps += 4 * int(rng.integers(0, 4)) * (bits[:, i] * bits[:, j] * bits[:, k])
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                for l in range(k + 1, n):
                    exps += 8 * int(rng.integers(0, 2)) * (bits[:, i] * bits[:, j] * bits[:, k] * bits[:, l])
    return np.diag(np.exp(1j * (np.pi / 8.0) * (exps % 16)))


def analyze_good_set_structure(mask: np.ndarray, d: int, n: int) -> Dict:
    """Check if S_3(V) is a subgroup, union of hyperplanes, closed under negation, etc."""
    total = len(mask)
    good_indices = np.where(mask)[0]
    bad_indices = np.where(~mask)[0]
    # Decode to F_d^{2n}
    vecs = np.zeros((total, 2 * n), dtype=np.int64)
    for idx in range(total):
        rem = idx
        for pos in range(2 * n):
            vecs[idx, pos] = rem % d
            rem //= d
    # Check max dimension of linear subspace contained in S_3(V) (for d=2 small n)
    # Also check stabilizer of S_3(V): H = {a : a + S_3 = S_3}
    good_set = set(int(i) for i in good_indices)
    # Encode back
    powers = np.array([d ** pos for pos in range(2 * n)], dtype=np.int64)
    stab_count = 0
    if total <= 1024:
        good_vecs = vecs[good_indices]
        for a in good_indices:
            shifted = (good_vecs + vecs[a]) % d
            shifted_idx = shifted @ powers
            if all(int(x) in good_set for x in shifted_idx):
                stab_count += 1
    # Check linear functionals vanishing on all bad points? No, bad points in complement of hyperplanes:
    # A hyperplane H_w = {h : w . h = 0} is contained in S_3 iff w . b != 0 for all b in bad!
    contained_hyperplanes = 0
    if d == 2 and total <= 4096 and len(bad_indices) > 0:
        bad_vecs = vecs[bad_indices]
        for w_idx in range(1, total):
            w = vecs[w_idx]
            dots = (bad_vecs @ w) % 2
            if np.all(dots == 1):
                contained_hyperplanes += 1
    return {
        "good": int(len(good_indices)),
        "bad": int(len(bad_indices)),
        "total": int(total),
        "density": float(len(good_indices) / total),
        "stabilizer_size": int(stab_count) if total <= 1024 else None,
        "contained_hyperplanes": int(contained_hyperplanes) if (d == 2 and total <= 4096) else None,
    }


def main() -> None:
    t0 = time.time()
    rng = np.random.default_rng(20261225)
    results: List[Dict] = []

    def record(category: str, name: str, d: int, n: int, V: np.ndarray, oracle: FastCliffordOracle, check_struct: bool = False):
        # Verify unitarity
        N = d ** n
        uerr = np.linalg.norm(V @ V.conj().T - np.eye(N))
        assert uerr < 1e-8, f"Not unitary: {name} err={uerr}"
        if check_struct:
            passed, total, mu, mask = oracle.exact_mu3(V, return_mask=True)
            struct = analyze_good_set_structure(mask, d, n)
        else:
            passed, total, mu = oracle.exact_mu3(V, return_mask=False)
            struct = None
        in_c4 = (passed == total)
        rec = {
            "category": category,
            "name": name,
            "d": d,
            "n": n,
            "passed": passed,
            "total": total,
            "mu3": mu,
            "in_C4": in_c4,
        }
        if struct:
            rec["structure"] = struct
        results.append(rec)
        return rec

    print("=" * 80)
    print("EXPERIMENT E1: EXACT mu_3(V) DENSITY CENSUS")
    print("=" * 80)

    # ------------------------------------------------------------------
    # 0. Oracle Calibration Sanity Checks
    # ------------------------------------------------------------------
    print("\n[0] Oracle calibration sanity checks...")
    o2_1 = FastCliffordOracle(2, 1)
    o2_2 = FastCliffordOracle(2, 2)
    o2_3 = FastCliffordOracle(2, 3)
    o2_4 = FastCliffordOracle(2, 4)
    o2_5 = FastCliffordOracle(2, 5)
    o2_6 = FastCliffordOracle(2, 6)
    assert o2_1.is_C3(T2) and not o2_1.is_C2(T2)
    assert not o2_1.is_C3(SQRT_T2)
    assert o2_1.exact_mu3(SQRT_T2)[2] == 1.0  # sqrt(T) in C^(4)
    assert o2_2.is_C3(ctrl_gate([0], S2, [1], 2))  # CS in C^(3)
    assert o2_2.is_C3(ctrl_gate([0], H2, [1], 2))  # CH in C^(3)
    assert o2_3.is_C3(ccx2(0, 1, 2, 3))            # Toffoli in C^(3)
    assert o2_3.exact_mu3(ctrl_gate([0, 1], S2, [2], 3))[2] == 1.0  # CCS in C^(4)
    assert o2_4.exact_mu3(ctrl_gate([0, 1, 2], Z2, [3], 4))[2] == 1.0  # C^3 Z in C^(4)
    print("  [PASS] All canonical C^(2)/C^(3)/C^(4) checks passed!")

    # ------------------------------------------------------------------
    # 1. All De Silva Counterexamples + de Silva-Lautsch 5q + Tensor Invariance
    # ------------------------------------------------------------------
    print("\n[1] BrightBurrow De Silva Counterexamples & de Silva-Lautsch 5q...")
    V3q = build_V3q()
    r = record("counterexample", "V_3q (3q, U(8))", 2, 3, V3q, o2_3, check_struct=True)
    print(f"  {r['name']}: mu_3 = {r['passed']}/{r['total']} = {r['mu3']:.6f} | struct={r['structure']}")

    # Tensor invariance check: V_3q otimes I_2
    r_ten = record("counterexample", "V_3q otimes I (4q)", 2, 4, np.kron(V3q, I2), o2_4, check_struct=False)
    assert abs(r_ten["mu3"] - r["mu3"]) < 1e-12, "Tensor invariance failed!"
    print(f"  {r_ten['name']}: mu_3 = {r_ten['passed']}/{r_ten['total']} = {r_ten['mu3']:.6f} (tensor invariance confirmed!)")

    for nm, mat in [
        ("V_4q_3gate (4q, O(16))", build_V4q_3gate()),
        ("V_4q_suite1 (4q, O(16))", build_V4q_suite1()),
        ("V_p2 (4q, Thm1 p=2)", build_Vp2()),
    ]:
        r = record("counterexample", nm, 2, 4, mat, o2_4, check_struct=True)
        print(f"  {r['name']}: mu_3 = {r['passed']}/{r['total']} = {r['mu3']:.6f} | struct={r['structure']}")

    U_dSL = build_U_dSL_5q()
    for nm, mat in [
        ("U_dSL (5q, C_5\\C_4 non-GSC)", U_dSL),
        ("U_dSL^dag (5q, not in C_inf)", U_dSL.conj().T),
    ]:
        r = record("counterexample", nm, 2, 5, mat, o2_5, check_struct=True)
        print(f"  {r['name']}: mu_3 = {r['passed']}/{r['total']} = {r['mu3']:.6f} | struct={r['structure']}")

    print("  Computing exact mu_3 for 6-qubit V^(3) in O(64) (4096 Paulis)...")
    t_v6 = time.time()
    V6 = build_V_bounded_jump_6q()
    r = record("counterexample", "V^(3) (6q, O(64) in C_5\\C_4)", 2, 6, V6, o2_6, check_struct=True)
    print(f"  {r['name']}: mu_3 = {r['passed']}/{r['total']} = {r['mu3']:.6f} ({time.time()-t_v6:.2f}s) | struct={r['structure']}")

    # ------------------------------------------------------------------
    # 2. Systematic Qubit Families (n = 1, 2, 3, 4, 5)
    # ------------------------------------------------------------------
    print("\n[2] Systematic Qubit Structured Families (n = 1..5)...")

    # 2A: Diagonal gates
    diag_cases = [
        ("T^{1/4} (1q, C_5)", 1, o2_1, T4_2),
        ("R_z(0.37) (1q, irrat)", 1, o2_1, np.diag([1.0, np.exp(1j * 0.37)])),
        ("C sqrt(T) (2q, C_5)", 2, o2_2, ctrl_gate([0], SQRT_T2, [1], 2)),
        ("diag(1,1,1,e^{0.37i}) (2q)", 2, o2_2, np.diag([1, 1, 1, np.exp(0.37j)])),
        ("C^2 T (3q, C_5)", 3, o2_3, ctrl_gate([0, 1], T2, [2], 3)),
        ("C^3 S (4q, C_5)", 4, o2_4, ctrl_gate([0, 1, 2], S2, [3], 4)),
        ("C^3 T (4q, C_6)", 4, o2_4, ctrl_gate([0, 1, 2], T2, [3], 4)),
        ("C^4 Z (5q, C_5)", 5, o2_5, ctrl_gate([0, 1, 2, 3], Z2, [4], 5)),
    ]
    for nm, n, orc, M in diag_cases:
        r = record("diagonal", nm, 2, n, M, orc, check_struct=(n <= 4))
        print(f"  [diag] {nm}: mu_3 = {r['passed']}/{r['total']} = {r['mu3']:.6f}")

    # 2B: Multi-controlled non-diagonal gates (C^r H, C^r X, etc.)
    ctrl_cases = [
        ("ctrl(H T) (2q)", 2, o2_2, ctrl_gate([0], H2 @ T2, [1], 2)),
        ("ctrl(T H) (2q)", 2, o2_2, ctrl_gate([0], T2 @ H2, [1], 2)),
        ("ctrl(H S T) (2q)", 2, o2_2, ctrl_gate([0], H2 @ S2 @ T2, [1], 2)),
        ("ctrl(H sqrt(T)) (2q)", 2, o2_2, ctrl_gate([0], H2 @ SQRT_T2, [1], 2)),
        ("C^2 H (3q)", 3, o2_3, ctrl_gate([0, 1], H2, [2], 3)),
        ("C^2 (HS) (3q)", 3, o2_3, ctrl_gate([0, 1], H2 @ S2, [2], 3)),
        ("C^2 (HT) (3q)", 3, o2_3, ctrl_gate([0, 1], H2 @ T2, [2], 3)),
        ("C^3 H (4q)", 4, o2_4, ctrl_gate([0, 1, 2], H2, [3], 4)),
        ("C^3 X (4q, in C_4?)", 4, o2_4, ctrl_gate([0, 1, 2], X2, [3], 4)),
        ("C^4 X (5q, C_5)", 5, o2_5, ctrl_gate([0, 1, 2, 3], X2, [4], 5)),
        ("C^4 H (5q)", 5, o2_5, ctrl_gate([0, 1, 2, 3], H2, [4], 5)),
        ("ctrl_0(CCX) (4q)", 4, o2_4, ctrl_gate([0], ccx2(0, 1, 2, 3), [1, 2, 3], 4)),
        ("ctrl_0(H_1 CCX) (4q)", 4, o2_4, ctrl_gate([0], sq2(H2, 0, 3) @ ccx2(0, 1, 2, 3), [1, 2, 3], 4)),
        ("ctrl_0(CS * H_0) (3q)", 3, o2_3, ctrl_gate([0], ctrl_gate([0], S2, [1], 2) @ sq2(H2, 0, 2), [1, 2], 3)),
        ("ctrl_0(CS * H_1) (3q)", 3, o2_3, ctrl_gate([0], ctrl_gate([0], S2, [1], 2) @ sq2(H2, 1, 2), [1, 2], 3)),
        ("ctrl_0(T_0 CNOT) (3q)", 3, o2_3, ctrl_gate([0], sq2(T2, 0, 2) @ cnot2(0, 1, 2), [1, 2], 3)),
        ("ctrl_0(T_1 CNOT) (3q)", 3, o2_3, ctrl_gate([0], sq2(T2, 1, 2) @ cnot2(0, 1, 2), [1, 2], 3)),
    ]
    for nm, n, orc, M in ctrl_cases:
        r = record("controlled", nm, 2, n, M, orc, check_struct=(n <= 4))
        print(f"  [ctrl] {nm}: mu_3 = {r['passed']}/{r['total']} = {r['mu3']:.6f}")

    # 2C: Exhaustive 2-control 1-target multiplexed Cliffords diag(I, A, B, C) on n=3 qubits!
    print("\n[2C] Exhaustive & sampled multiplexed Cliffords...")
    C1 = all_1q_cliffords()
    # Test ALL (A, B) in C1 x C1 for ctrl_0(A) ctrl_1(B) = diag(I, B, A, AB) on 3 qubits!
    best_3q_2ctrl = (0.0, None)
    hist_3q_2ctrl: Dict[str, int] = {}
    for ia, A in enumerate(C1):
        for ib, B in enumerate(C1):
            V = block_diag_list([I2, B, A, A @ B])
            p, tot, mu = o2_3.exact_mu3(V)
            key = f"{p}/{tot}"
            hist_3q_2ctrl[key] = hist_3q_2ctrl.get(key, 0) + 1
            if mu < 1.0 and mu > best_3q_2ctrl[0]:
                best_3q_2ctrl = (mu, (ia, ib, p, tot))
    print(f"  3q 2-ctrl ctrl_0(A)ctrl_1(B) over ALL 576 pairs in C_2(1)^2: hist={dict(sorted(hist_3q_2ctrl.items()))}")
    if best_3q_2ctrl[1]:
        ia, ib, p, tot = best_3q_2ctrl[1]
        r = record("multiplexed_3q", f"best_3q_2ctrl_C1({ia},{ib})", 2, 3, block_diag_list([I2, C1[ib], C1[ia], C1[ia] @ C1[ib]]), o2_3, check_struct=True)
        print(f"    MAX < 1: {r['passed']}/{r['total']} = {r['mu3']:.6f} | struct={r['structure']}")

    # Test 3-control 1-target ctrl_0(A) ctrl_1(B) ctrl_2(C) on 4 qubits (500 random triples in C1^3)
    best_4q_3ctrl = (0.0, None)
    hist_4q_3ctrl: Dict[str, int] = {}
    for trial in range(300):
        ia, ib, ic = [int(x) for x in rng.integers(0, 24, size=3)]
        A, B, C = C1[ia], C1[ib], C1[ic]
        V = block_diag_list([I2, C, B, B @ C, A, A @ C, A @ B, A @ B @ C])
        p, tot, mu = o2_4.exact_mu3(V)
        key = f"{p}/{tot}"
        hist_4q_3ctrl[key] = hist_4q_3ctrl.get(key, 0) + 1
        if mu < 1.0 and mu > best_4q_3ctrl[0]:
            best_4q_3ctrl = (mu, (ia, ib, ic, p, tot, V))
    print(f"  4q 3-ctrl ctrl_0(A)ctrl_1(B)ctrl_2(C) (300 trials): hist={dict(sorted(hist_4q_3ctrl.items()))}")
    if best_4q_3ctrl[1]:
        ia, ib, ic, p, tot, Vbest = best_4q_3ctrl[1]
        r = record("multiplexed_4q", f"best_4q_3ctrl_C1({ia},{ib},{ic})", 2, 4, Vbest, o2_4, check_struct=True)
        print(f"    MAX < 1: {r['passed']}/{r['total']} = {r['mu3']:.6f} | struct={r['structure']}")

    # Test 2-control 2-target multiplexed Cliffords diag(I, B, A, AB) on 4 qubits (200 random 2q Clifford pairs)
    best_4q_2ctrl2t = (0.0, None)
    hist_4q_2ctrl2t: Dict[str, int] = {}
    for trial in range(150):
        A = random_clifford_q2(2, rng, depth=15)
        B = random_clifford_q2(2, rng, depth=15)
        V = block_diag_list([np.eye(4, dtype=np.complex128), B, A, A @ B])
        p, tot, mu = o2_4.exact_mu3(V)
        key = f"{p}/{tot}"
        hist_4q_2ctrl2t[key] = hist_4q_2ctrl2t.get(key, 0) + 1
        if mu < 1.0 and mu > best_4q_2ctrl2t[0]:
            best_4q_2ctrl2t = (mu, (trial, p, tot, V))
    print(f"  4q 2-ctrl-2-tgt ctrl_0(A)ctrl_1(B) (150 rand C_2(2)^2): hist={dict(sorted(hist_4q_2ctrl2t.items()))}")
    if best_4q_2ctrl2t[1]:
        tr, p, tot, Vbest = best_4q_2ctrl2t[1]
        r = record("multiplexed_4q", f"best_4q_2ctrl2t(tr={tr})", 2, 4, Vbest, o2_4, check_struct=True)
        print(f"    MAX < 1: {r['passed']}/{r['total']} = {r['mu3']:.6f} | struct={r['structure']}")

    # ALSO test arbitrary 2-control 1-target diag(I, A, B, C) (not just C=AB) for 300 triples in C1^3
    best_3q_arb = (0.0, None)
    hist_3q_arb: Dict[str, int] = {}
    for trial in range(400):
        ia, ib, ic = [int(x) for x in rng.integers(0, 24, size=3)]
        V = block_diag_list([I2, C1[ia], C1[ib], C1[ic]])
        p, tot, mu = o2_3.exact_mu3(V)
        key = f"{p}/{tot}"
        hist_3q_arb[key] = hist_3q_arb.get(key, 0) + 1
        if mu < 1.0 and mu > best_3q_arb[0]:
            best_3q_arb = (mu, (ia, ib, ic, p, tot, V))
    print(f"  3q arb diag(I,A,B,C) (400 trials in C1^3): hist={dict(sorted(hist_3q_arb.items()))}")
    if best_3q_arb[1]:
        ia, ib, ic, p, tot, Vbest = best_3q_arb[1]
        r = record("multiplexed_3q_arb", f"best_3q_arb({ia},{ib},{ic})", 2, 3, Vbest, o2_3, check_struct=True)
        print(f"    MAX < 1: {r['passed']}/{r['total']} = {r['mu3']:.6f} | struct={r['structure']}")

    # 2D: 1-control C^(3) gates ctrl_0(C1 D C2) on n=2, 3, 4 qubits
    print("\n[2D] 1-control C^(3) and C^(4) gates + products of C^(3)/C^(4) gates...")
    for n, orc, trials in [(2, o2_2, 200), (3, o2_3, 200), (4, o2_4, 100)]:
        best = (0.0, None)
        hist: Dict[str, int] = {}
        for tr in range(trials):
            # W in C^(3)(n-1)
            C_a = random_clifford_q2(n - 1, rng, depth=12)
            D = random_diag_C3_q2(n - 1, rng)
            C_b = random_clifford_q2(n - 1, rng, depth=12)
            W = C_a @ D @ C_b
            V = block_diag_list([np.eye(1 << (n - 1), dtype=np.complex128), W])
            p, tot, mu = orc.exact_mu3(V)
            key = f"{p}/{tot}"
            hist[key] = hist.get(key, 0) + 1
            if mu < 1.0 and mu > best[0]:
                best = (mu, (tr, p, tot, V))
        print(f"  {n}q ctrl_0(W in C_3({n-1})) ({trials} trials): top hist={dict(sorted(hist.items(), key=lambda kv: -float(kv[0].split('/')[0]))[:6])}")
        if best[1]:
            tr, p, tot, Vbest = best[1]
            r = record(f"ctrl_C3_{n}q", f"best_ctrl_C3_{n}q(tr={tr})", 2, n, Vbest, orc, check_struct=(n <= 4))
            print(f"    MAX < 1: {r['passed']}/{r['total']} = {r['mu3']:.6f} | struct={r.get('structure')}")

    # 2E: Products of two C^(4) gates (e.g. D4_1 * C * D4_2 * C^dag) & Semi-Clifford / C^(3)*C^(3)
    print("\n[2E] Products of C^(3) and C^(4) gates, plus Permutations...")
    for n, orc, trials in [(1, o2_1, 50), (2, o2_2, 150), (3, o2_3, 150), (4, o2_4, 60)]:
        best_c3 = (0.0, None)
        best_c4 = (0.0, None)
        for tr in range(trials):
            # Product of two C^(3) gates
            U1 = random_clifford_q2(n, rng, 10) @ random_diag_C3_q2(n, rng) @ random_clifford_q2(n, rng, 10)
            U2 = random_clifford_q2(n, rng, 10) @ random_diag_C3_q2(n, rng) @ random_clifford_q2(n, rng, 10)
            V = U1 @ U2
            p, tot, mu = orc.exact_mu3(V)
            if mu < 1.0 and mu > best_c3[0]:
                best_c3 = (mu, (tr, p, tot, V))
            # Product of two C^(4) gates
            W1 = random_diag_C4_q2(n, rng)
            C = random_clifford_q2(n, rng, 10)
            W2 = C @ random_diag_C4_q2(n, rng) @ C.conj().T
            V4 = W1 @ W2
            p4, tot4, mu4 = orc.exact_mu3(V4)
            if mu4 < 1.0 and mu4 > best_c4[0]:
                best_c4 = (mu4, (tr, p4, tot4, V4))
        if best_c3[1]:
            tr, p, tot, Vbest = best_c3[1]
            r = record(f"prod_C3_{n}q", f"best_prod_C3_{n}q", 2, n, Vbest, orc, check_struct=(n <= 4))
            print(f"  {n}q U1*U2 (C_3^2): MAX < 1 = {p}/{tot} = {mu:.6f} -> actually {r['passed']}/{r['total']} = {r['mu3']:.6f}")
        if best_c4[1]:
            tr, p, tot, Vbest = best_c4[1]
            r = record(f"prod_C4_{n}q", f"best_prod_C4_{n}q", 2, n, Vbest, orc, check_struct=(n <= 4))
            print(f"  {n}q W1*W2 (C_4^2): MAX < 1 = {r['passed']}/{r['total']} = {r['mu3']:.6f}")

    # 2F: Permutations on n=3 (8!) and n=4 (16!)
    print("\n[2F] Permutation gates on n=3 and n=4 qubits...")
    # On n=3: test transpositions, 3-cycles, 4-cycles, and 300 random permutations
    perm_tests_3 = [
        ("3q transposition (0,1)", [1, 0, 2, 3, 4, 5, 6, 7]),
        ("3q 3-cycle (0,1,2)", [1, 2, 0, 3, 4, 5, 6, 7]),
        ("3q 4-cycle (0,1,2,3)", [1, 2, 3, 0, 4, 5, 6, 7]),
        ("3q 5-cycle (0..4)", [1, 2, 3, 4, 0, 5, 6, 7]),
        ("3q 7-cycle (0..6)", [1, 2, 3, 4, 5, 6, 0, 7]),
    ]
    for nm, perm in perm_tests_3:
        r = record("permutation_3q", nm, 2, 3, perm_matrix(perm), o2_3, check_struct=True)
        print(f"  [perm] {nm}: mu_3 = {r['passed']}/{r['total']} = {r['mu3']:.6f}")
    best_p3 = (0.0, None)
    for tr in range(300):
        perm = list(rng.permutation(8))
        p, tot, mu = o2_3.exact_mu3(perm_matrix(perm))
        if mu < 1.0 and mu > best_p3[0]:
            best_p3 = (mu, (perm, p, tot))
    if best_p3[1]:
        perm, p, tot = best_p3[1]
        r = record("permutation_3q", f"best_rand_perm_3q({perm})", 2, 3, perm_matrix(perm), o2_3, check_struct=True)
        print(f"  [perm] 3q random (300): MAX < 1 = {r['passed']}/{r['total']} = {r['mu3']:.6f}")

    perm_tests_4 = [
        ("4q transposition (0,1)", [1, 0] + list(range(2, 16))),
        ("4q 3-cycle (0,1,2)", [1, 2, 0] + list(range(3, 16))),
        ("4q double-transp (0,1)(2,3)", [1, 0, 3, 2] + list(range(4, 16))),
    ]
    for nm, perm in perm_tests_4:
        r = record("permutation_4q", nm, 2, 4, perm_matrix(perm), o2_4, check_struct=True)
        print(f"  [perm] {nm}: mu_3 = {r['passed']}/{r['total']} = {r['mu3']:.6f}")
    best_p4 = (0.0, None)
    for tr in range(100):
        perm = list(rng.permutation(16))
        p, tot, mu = o2_4.exact_mu3(perm_matrix(perm))
        if mu < 1.0 and mu > best_p4[0]:
            best_p4 = (mu, (perm, p, tot))
    if best_p4[1]:
        perm, p, tot = best_p4[1]
        r = record("permutation_4q", "best_rand_perm_4q", 2, 4, perm_matrix(perm), o2_4, check_struct=True)
        print(f"  [perm] 4q random (100): MAX < 1 = {r['passed']}/{r['total']} = {r['mu3']:.6f}")

    # 2G: Targeted test of HIGHER-DENSITY candidates!
    # Wait: what about 2-block unitary diag(I, U) where U is C^(4) (e.g., U = sqrt(T), CCS, C^3 Z)?
    # AND what about "almost-Clifford" or "almost-C^(4)" gates: e.g. V = V_3q modified, or
    # V = diag(C_0, ..., C_7) with ONLY 1 bad block, or V = ctrl_0(A) ctrl_1(B) where A, B are in C^(3)!!
    print("\n[2G] High-density probes: 1-control C^(4), single-block perturbation, multi-control non-commuting...")
    # 1-control C^(4) on 2, 3, 4 qubits
    c4_probes = [
        ("ctrl_0(sqrt_T) (2q)", 2, o2_2, ctrl_gate([0], SQRT_T2, [1], 2)),
        ("ctrl_0(H sqrt_T H) (2q)", 2, o2_2, ctrl_gate([0], H2 @ SQRT_T2 @ H2, [1], 2)),
        ("ctrl_0(CCS) (4q)", 4, o2_4, ctrl_gate([0], ctrl_gate([0, 1], S2, [2], 3), [1, 2, 3], 4)),
        ("ctrl_0(C^2 H? wait C^2 X=CCX in C3)", 4, o2_4, ctrl_gate([0], ccx2(0, 1, 2, 3), [1, 2, 3], 4)),
        ("ctrl_0(H_1) ctrl_1(S_1) (3q)", 3, o2_3, ctrl_gate([0], H2, [2], 3) @ ctrl_gate([1], S2, [2], 3)),
        ("ctrl_0(H_1) ctrl_1(H_1 S_1) (3q)", 3, o2_3, ctrl_gate([0], H2, [2], 3) @ ctrl_gate([1], H2 @ S2, [2], 3)),
        ("ctrl_0(T_1) ctrl_1(H_1) (3q)", 3, o2_3, ctrl_gate([0], T2, [2], 3) @ ctrl_gate([1], H2, [2], 3)),
        ("ctrl_0(T_1) ctrl_1(X_1) (3q)", 3, o2_3, ctrl_gate([0], T2, [2], 3) @ ctrl_gate([1], X2, [2], 3)),
        ("ctrl_0(S_1) ctrl_1(X_1) (3q)", 3, o2_3, ctrl_gate([0], S2, [2], 3) @ ctrl_gate([1], X2, [2], 3)),
        ("ctrl_0(CS) ctrl_1(H_1) (4q)", 4, o2_4, ctrl_gate([0], ctrl_gate([0], S2, [1], 2), [2, 3], 4) @ ctrl_gate([1], H2, [2], 4)),
        ("ctrl_0(CS) ctrl_1(X_1) (4q)", 4, o2_4, ctrl_gate([0], ctrl_gate([0], S2, [1], 2), [2, 3], 4) @ ctrl_gate([1], X2, [2], 4)),
        ("ctrl_0(CCZ) ctrl_1(X_2) (5q)", 5, o2_5, ctrl_gate([0], ctrl_gate([0, 1], Z2, [2], 3), [2, 3, 4], 5) @ ctrl_gate([1], X2, [2], 5)),
    ]
    for nm, n, orc, M in c4_probes:
        r = record("high_density_probe", nm, 2, n, M, orc, check_struct=(n <= 4))
        print(f"  [probe] {nm}: mu_3 = {r['passed']}/{r['total']} = {r['mu3']:.6f}")

    # WAIT A SECOND!! TEST ctrl_0(A) * ctrl_1(B) * ... * ctrl_{r-1}(C) WHERE ONLY ONE PAIR FAILS OR ALL COMMUTE EXCEPT ONE!!
    # Specifically on 4 qubits: V = diag(I_2, I_2, ..., I_2, H_2) = C^3 H (already tested) vs
    # V = ctrl_0(T_2) ctrl_1(T_2)? (in C^4). What about V = ctrl_0(X_2) ctrl_1(T_2) = CNOT_{0->2} CT_{1->2} (3q)!
    # Wait: ctrl_0(T_2) ctrl_1(X_2) was in c4_probes above!
    # What about V = (n-2)-control X times T on target, OR multiplexed diag(D_0, D_1, ..., D_{2^r-1}) with D_a in C^(3) or C^(2)?
    print("\n[2H] Multiplexed D_a in C^(3)(1) and C^(2)(1) on n=3, 4 qubits...")
    # Build C^(3)(1) gates: C1 * T^a * C2 (sample 100)
    C3_1 = []
    for _ in range(80):
        A = C1[int(rng.integers(0, 24))]
        B = C1[int(rng.integers(0, 24))]
        C3_1.append(A @ T2 @ B)
    # 1-control: diag(I, W) for W in C3_1 (n=2)
    best_2q_c3 = (0.0, None)
    for idx, W in enumerate(C3_1):
        V = block_diag_list([I2, W])
        p, tot, mu = o2_2.exact_mu3(V)
        if mu < 1.0 and mu > best_2q_c3[0]:
            best_2q_c3 = (mu, (idx, p, tot, V))
    if best_2q_c3[1]:
        idx, p, tot, Vbest = best_2q_c3[1]
        r = record("mux_C3_1", f"best_2q_ctrl_C3(1)", 2, 2, Vbest, o2_2, check_struct=True)
        print(f"  2q ctrl_0(W in C_3(1)): MAX < 1 = {r['passed']}/{r['total']} = {r['mu3']:.6f} | struct={r['structure']}")

    # 2-control: diag(I, W1, W2, W3) with W_i in C1 or C3_1 on n=3 qubits
    best_3q_c3 = (0.0, None)
    for tr in range(200):
        W1 = C3_1[int(rng.integers(0, len(C3_1)))]
        W2 = C1[int(rng.integers(0, 24))]
        V = block_diag_list([I2, W2, W1, W1 @ W2])
        p, tot, mu = o2_3.exact_mu3(V)
        if mu < 1.0 and mu > best_3q_c3[0]:
            best_3q_c3 = (mu, (tr, p, tot, V))
    if best_3q_c3[1]:
        tr, p, tot, Vbest = best_3q_c3[1]
        r = record("mux_C3_1", "best_3q_ctrl0(C3)_ctrl1(C2)", 2, 3, Vbest, o2_3, check_struct=True)
        print(f"  3q ctrl_0(C3)ctrl_1(C2): MAX < 1 = {r['passed']}/{r['total']} = {r['mu3']:.6f} | struct={r['structure']}")

    # ------------------------------------------------------------------
    # 3. Qutrit (d=3) Exact mu_3(V) Census (n = 1, 2, 3)
    # ------------------------------------------------------------------
    print("\n[3] Qutrit (d=3) Exact mu_3(V) Census (n = 1, 2, 3)...")
    o3_1 = FastCliffordOracle(3, 1)
    o3_2 = FastCliffordOracle(3, 2)
    o3_3 = FastCliffordOracle(3, 3)

    w3 = np.exp(2j * np.pi / 3)
    I3 = np.eye(3, dtype=np.complex128)
    X3 = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], dtype=np.complex128)
    Z3 = np.diag([1.0, w3, w3 ** 2])
    F3 = np.array([[w3 ** (j * k) for k in range(3)] for j in range(3)], dtype=np.complex128) / math.sqrt(3.0)
    S3 = np.diag([1.0, 1.0, w3])  # Clifford phase gate for qutrits: S3 X3 S3^dag = w3^... Z3 X3
    # Qutrit T3 gate in C^(3)_3(1): diag(1, exp(2pi i/9), exp(-2pi i/9)) or diag(1, w9, w9^8) -> wait:
    # Check Howard-Vala qutrit T3: diag(1, exp(2pi i / 9), exp(-2pi i / 9))? Let's test exact exponent!
    w9 = np.exp(2j * np.pi / 9)
    T3_cand = np.diag([1.0, w9, w9 ** 8])  # check if in C^(3)
    T3_alt = np.diag([1.0, w9 ** 2, w9 ** 7])
    # Exact qutrit diagonal C^(3)(1): diag(1, w9^a, w9^b) -> Z3 commutes, X3 conjugates to diag(w9^{b}, w9^{-a}, w9^{a-b})
    # For X3 conj to be in C^(2)(1), second difference mod 9 must be multiple of 3!
    # d1 = (b - 0, -a - b, a - b - (-a)) -> wait: for diag(1, e^{i phi1}, e^{i phi2}), X3 conj gives diag(e^{i(phi2)}, e^{i(-phi1)}, e^{i(phi1-phi2)})
    # Let's just find all diagonal C^(3)(1) of order 9!
    T3 = np.diag([1.0, w9, w9 ** 2])
    for a in range(9):
        for b in range(9):
            cand = np.diag([1.0, w9 ** a, w9 ** b])
            if o3_1.is_C3(cand) and not o3_1.is_C2(cand):
                T3 = cand
                break
    assert o3_1.is_C3(T3) and not o3_1.is_C2(T3), "Failed to find qutrit T3!"
    print(f"  Verified qutrit T3 in C^(3)_3(1)\\C^(2)_3(1): diag={np.round(np.angle(np.diag(T3))*9/(2*np.pi), 2)} (mod 9)")

    # Qutrit C^(4) diagonal (order 27):
    w27 = np.exp(2j * np.pi / 27)
    D4_3 = None
    for a in range(1, 27):
        for b in range(27):
            cand = np.diag([1.0, w27 ** a, w27 ** b])
            if not o3_1.is_C3(cand) and o3_1.exact_mu3(cand)[2] == 1.0:
                D4_3 = cand
                break
        if D4_3 is not None:
            break
    assert D4_3 is not None
    print(f"  Verified qutrit D4 in C^(4)_3(1)\\C^(3)_3(1)!")

    # Qutrit n=1 non-C^(4)
    for nm, M in [
        ("qutrit 1q irrat diag", np.diag([1.0, np.exp(0.37j), np.exp(1.13j)])),
        ("qutrit 1q F3 * T3 (in C3)", F3 @ T3),
        ("qutrit 1q (F3 T3)^2", (F3 @ T3) @ (F3 @ T3)),
        ("qutrit 1q F3 * D4 * F3^dag * D4", F3 @ D4_3 @ F3.conj().T @ D4_3),
        ("qutrit 1q order-81 diag", np.diag([1.0, np.exp(2j * np.pi / 81), np.exp(4j * np.pi / 81)])),
    ]:
        r = record("qutrit_1q", nm, 3, 1, M, o3_1, check_struct=True)
        print(f"  [d=3, n=1] {nm}: mu_3 = {r['passed']}/{r['total']} = {r['mu3']:.6f}")

    # Qutrit n=2: controlled Cliffords, controlled T3, controlled D4, products
    # Build 1-qutrit Clifford group (216 projective elements)
    q3_cliffs = [I3]
    q3_gens = [F3, S3, X3, Z3]
    def proj_eq3(A, B):
        return abs(abs(np.vdot(A, B) / 3.0) - 1.0) < 1e-8
    idx = 0
    while idx < len(q3_cliffs):
        cur = q3_cliffs[idx]
        idx += 1
        for g in q3_gens:
            nxt = cur @ g
            if not any(proj_eq3(nxt, x) for x in q3_cliffs):
                q3_cliffs.append(nxt)
    print(f"  Generated |C^(2)_3(1)/T| = {len(q3_cliffs)} qutrit Cliffords.")

    # Controlled qutrit gates: diag(I3, C, C^2) = ctrl_0(C) on 2 qutrits
    best_q3_2 = (0.0, None)
    hist_q3_2: Dict[str, int] = {}
    for ci, C in enumerate(q3_cliffs):
        V = block_diag_list([I3, C, C @ C])
        p, tot, mu = o3_2.exact_mu3(V)
        key = f"{p}/{tot}"
        hist_q3_2[key] = hist_q3_2.get(key, 0) + 1
        if mu < 1.0 and mu > best_q3_2[0]:
            best_q3_2 = (mu, (ci, p, tot, V))
    print(f"  [d=3, n=2] ALL {len(q3_cliffs)} ctrl_0(C in C_2(1)): hist={dict(sorted(hist_q3_2.items()))}")
    if best_q3_2[1]:
        ci, p, tot, Vbest = best_q3_2[1]
        r = record("qutrit_2q_ctrl", f"best_q3_2q_ctrl_C({ci})", 3, 2, Vbest, o3_2, check_struct=True)
        print(f"    MAX < 1: {r['passed']}/{r['total']} = {r['mu3']:.6f} | struct={r['structure']}")

    # Arbitrary 3-block diag(I3, A, B) on 2 qutrits (100 random pairs of qutrit Cliffords)
    best_q3_2arb = (0.0, None)
    hist_q3_2arb: Dict[str, int] = {}
    for tr in range(100):
        A = q3_cliffs[int(rng.integers(0, len(q3_cliffs)))]
        B = q3_cliffs[int(rng.integers(0, len(q3_cliffs)))]
        V = block_diag_list([I3, A, B])
        p, tot, mu = o3_2.exact_mu3(V)
        key = f"{p}/{tot}"
        hist_q3_2arb[key] = hist_q3_2arb.get(key, 0) + 1
        if mu < 1.0 and mu > best_q3_2arb[0]:
            best_q3_2arb = (mu, (tr, p, tot, V))
    print(f"  [d=3, n=2] 100 arb diag(I,A,B) (C_2(1)): hist={dict(sorted(hist_q3_2arb.items()))}")
    if best_q3_2arb[1]:
        tr, p, tot, Vbest = best_q3_2arb[1]
        r = record("qutrit_2q_arb", f"best_q3_2q_arb({tr})", 3, 2, Vbest, o3_2, check_struct=True)
        print(f"    MAX < 1: {r['passed']}/{r['total']} = {r['mu3']:.6f} | struct={r['structure']}")

    # Qutrit n=2 ctrl_0(T3), ctrl_0(F3 T3), ctrl_0(D4_3)
    for nm, W in [
        ("ctrl_0(T3)", T3),
        ("ctrl_0(F3 T3)", F3 @ T3),
        ("ctrl_0(D4_3)", D4_3),
        ("diag(I3, T3, I3)", None),
    ]:
        if W is not None:
            V = block_diag_list([I3, W, W @ W])
        else:
            V = block_diag_list([I3, T3, I3])
        r = record("qutrit_2q_special", nm, 3, 2, V, o3_2, check_struct=True)
        print(f"  [d=3, n=2] {nm}: mu_3 = {r['passed']}/{r['total']} = {r['mu3']:.6f}")

    # Qutrit n=3: 2-control 1-target ctrl_0(A) ctrl_1(B) on 3 qutrits (20 pairs, 729 Paulis each)
    best_q3_3 = (0.0, None)
    hist_q3_3: Dict[str, int] = {}
    for tr in range(25):
        A = q3_cliffs[int(rng.integers(0, len(q3_cliffs)))]
        B = q3_cliffs[int(rng.integers(0, len(q3_cliffs)))]
        # blocks[a, b] = A^a B^b
        blks = []
        Ap = [I3, A, A @ A]
        Bp = [I3, B, B @ B]
        for a in range(3):
            for b in range(3):
                blks.append(Ap[a] @ Bp[b])
        V = block_diag_list(blks)
        p, tot, mu = o3_3.exact_mu3(V)
        key = f"{p}/{tot}"
        hist_q3_3[key] = hist_q3_3.get(key, 0) + 1
        if mu < 1.0 and mu > best_q3_3[0]:
            best_q3_3 = (mu, (tr, p, tot, V))
    print(f"  [d=3, n=3] 25 pairs ctrl_0(A)ctrl_1(B) (C_2(1)): hist={dict(sorted(hist_q3_3.items()))}")
    if best_q3_3[1]:
        tr, p, tot, Vbest = best_q3_3[1]
        r = record("qutrit_3q_2ctrl", f"best_q3_3q_2ctrl({tr})", 3, 3, Vbest, o3_3, check_struct=True)
        print(f"    MAX < 1: {r['passed']}/{r['total']} = {r['mu3']:.6f} | struct={r['structure']}")

    # ------------------------------------------------------------------
    # Summary & Save
    # ------------------------------------------------------------------
    non_c4 = [r for r in results if not r["in_C4"]]
    non_c4.sort(key=lambda r: -r["mu3"])
    print("\n" + "=" * 80)
    print(f"TOP 20 HIGHEST mu_3(V) < 1 FOUND IN E1 (elapsed {time.time() - t0:.1f}s):")
    print("=" * 80)
    for r in non_c4[:20]:
        print(f"  d={r['d']} n={r['n']} | mu_3 = {r['passed']:4d}/{r['total']:4d} = {r['mu3']:.6f} | [{r['category']}] {r['name']}")

    out_path = Path(__file__).resolve().parent.parent / "results" / "e1_mu3_census.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps({"results": results, "top_non_c4": non_c4[:30]}, indent=2), encoding="utf-8")
    print(f"\nSaved E1 results to {out_path}")


if __name__ == "__main__":
    main()
