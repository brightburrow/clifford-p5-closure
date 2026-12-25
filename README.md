# Bypassing the $`\mathcal{P}^{(3),6}`$ Barrier, Odd-Prime Level-3 Refutations, and Block-Diagonal Closure for the 99% $`P^5`$ Inverse Conjecture

**BrightBurrow Labs** — [brightburrowlabs.com](https://brightburrowlabs.com) | [research@brightburrowlabs.com](mailto:research@brightburrowlabs.com)

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25639370-blue)](https://doi.org/10.5281/zenodo.25639370)

Complete unconditional bypass of **Obstacle 2 ($`\mathcal{P}^{(3),6}`$ separation)** in Bao, Briët, Castro-Silva, van Dordrecht, and Helsen ([arXiv:2605.26983](https://arxiv.org/abs/2605.26983), §6.1; re-confirmed open in Briët, Castro-Silva, Dutt, and Gur, [arXiv:2612.18993](https://arxiv.org/abs/2612.18993), §4.3.2), an **Exact Equivalence Theorem** for the 99% $`P^5`$ Inverse Conjecture across all primes $`d \ge 2`$, a **3-line Exact Linear Collapse Lemma**, universal refutation of all isolated finite-cube closure axioms $`(\star_m)`$ ($`m \ge 3`$), the **first refutations of De Silva's $`2n`$-generator conjecture at $`k = 3`$ for every odd prime $`p \ge 3`$** (resolving the $`k = 3`$ base case of the odd-prime sliver left open in [doi:10.5281/zenodo.25625992](https://doi.org/10.5281/zenodo.25625992)), **exact universal sharpness ($`\frac{2p-1}{p^2}`$) across 100% of odd-prime $`\mathcal{P}^{(3),2}_p(n)`$** (and $`15/16`$ for inverse-closed qubits), unconditional closure of **100% of arbitrary $`k`$-block-Clifford unitaries $`\mathcal{F}_2(k, m)`$ across ALL primes $`p \ge 2`$**, unconditional odd-prime closure of **100% of $`\mathcal{F}_3(k, m)`$ and $`\mathsf{SC}_p \cap \mathcal{C}^{(4)}_p`$-twisted $`\mathcal{F}_2(k, m)`$**, **Universal Block-Uniformity** and World 2 wire extraction, and an explicit **exterior-brace unbounded-degree permutation family $`\Pi_m \in \mathcal{C}^{(p+1)}_p(2^m - 1)`$** alongside global $`\mathsf{GSC}_p(n)`$ biquadratic and cubic-inverse collapse.

- **Archival Preprint (Zenodo Concept DOI — always latest version):** [doi:10.5281/zenodo.25639370](https://doi.org/10.5281/zenodo.25639370) (`v1.0.0`: [doi:10.5281/zenodo.25639371](https://doi.org/10.5281/zenodo.25639371))
- **Manuscript:** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex), [`paper/refs.bib`](paper/refs.bib) — compiled with zero TeX warnings)
- **Tier A — Standalone Lean 4 (`v4.33.1`) Kernel Proofs:** [`lean/`](lean/) (4 standalone modules, 10,957 LoC, **87 certified master theorems**, 38.31 s cold build, zero Mathlib, **zero custom axioms**, zero `sorry`, zero `native_decide`)
- **Tier B — Deterministic Exact Symbolic & FP64 Audit Suite:** [`scripts/verify_all.py`](scripts/verify_all.py) → [`results/audit_results.json`](results/audit_results.json)
- **Publication Figures:** [`paper/figures/`](paper/figures/) (generated deterministically from `results/audit_results.json` via [`scripts/generate_figures.py`](scripts/generate_figures.py))
- **End-to-End Verification Entry Point:** [`verify.sh`](verify.sh)
- **Prior-Art & Literature Audit:** [`PRIOR_ART.md`](PRIOR_ART.md)

---

## Scientific Scope: Proved vs. Open

We state the exact mathematical boundary with full precision—we do **not** claim an unconditional proof of the full 99% $`P^5`$ Inverse Conjecture for arbitrary unitaries $`V \in U(p^n)`$.

### Unconditionally Proved in This Repository

1. **Erratum & One-Line Non-Adjoint Fix to Lemma 12 of [arXiv:2605.26983](https://arxiv.org/abs/2605.26983) (Proposition 1):** Lemma 12 falsely asserts inverse-closure of $`\mathcal{P}^{(k)}`$ for all $`k \ge 1`$ (false for qubits at $`k = 3, n = 7`$ by He–Robitaille–Tan [arXiv:2510.04993](https://arxiv.org/abs/2510.04993) and at $`k = 5, n = 5`$ by de Silva–Lautsch [arXiv:2609.11903](https://arxiv.org/abs/2609.11903)). The exact identity $`V W_h V^* = W_h\,\partial_{-h} V`$ restores $`\mathcal{P}^{(k)} = \mathcal{C}^{(k)}`$ ($`k \ge 2`$) and $`\mu_k^{\mathrm{conj}}(V) = \mu_k^{\mathrm{deriv}}(V)`$ unconditionally without ever assuming inverse-closure.
2. **Complete Unconditional Bypass of Obstacle 2 ($`\mathcal{P}^{(3),6}`$) (Theorems 1 & 2):** For **every prime $`d \ge 2`$** and **every $`n \ge 1`$**, non-adjoint $`(\mathcal{P}^{(k)})^*\mathcal{P}^{(k)}`$ separation ($`2^{-k+3/2}`$), non-adjoint $`\mathcal{P}^{(3),3}`$ separation ($`\|U_2 - U_3 U_1\|_2 < 2^{-5/2}`$), and a 4-constraint additive re-association + single-pivot global extension ($`|\Theta_{h',h}| \le 60\sqrt{2\delta} < \pi/2`$) construct a unitary $`W \in U(d^n)`$ with $`|\langle U, W\rangle|^2 \ge 1 - \frac{8 C_4}{\eta}\varepsilon`$ and $`\mu_3(W) \ge 1 - \eta`$ whenever $`\|U\|_{P^5}^{32} \ge 1 - \varepsilon`$ and $`\varepsilon < \frac{\pi^2 \eta}{28{,}800 C_4}`$ ($`\eta \in (0, 1/4)`$), **completely eliminating $`\mathcal{P}^{(3),6}`$**.
3. **Exact Equivalence Theorem (Theorem 3):** Every $`V \notin \mathcal{C}^{(4)}_d(n)`$ with $`\mu_3(V) > 1/d`$ obeys the universal gap $`F_{\mathcal{C}^{(4)}}(V) \le (63/64)^2 = 3969/4096 < 0.9690`$ while $`\|V\|_{P^5}^{32} \ge \mu_3(V)`$. Consequently, for every prime $`d \ge 2`$, **the 99% $`P^5`$ Inverse Conjecture holds if and only if $`\mu_3^*(d) := \sup_{n \ge 1,\, V \notin \mathcal{C}^{(4)}_d(n)} \mu_3(V) < 1`$** (delivering a linear fidelity rate and $`O(1/\varepsilon)`$-query tolerant $`\mathcal{C}^{(4)}_d`$ tester when $`< 1`$, and an unconditional refutation when $`= 1`$).
4. **Universal Structural Theory, Odd-Prime Metaplectic Law & 3-Line Exact Linear Collapse (Theorems 4 & 5):** Universal nilpotency $`N_U(g_1) N_U(g_2) = 0`$, isotropic image $`I_U`$, exact Pauli kernel $`K_{U^*} = I_U^\perp`$, semi-Cliffordness, normalizer subgroup $`H_U \le \mathrm{Sp}(2n, \mathbb{F}_d)`$, and Stabilizer-Inclusion Obstruction ($`G_{A \cap (A - x)} \subsetneq G_A`$); for all odd primes $`p \ge 3`$, exact pure-odd metaplectic normalizer law $`N_D(z) = 0,\; P' = P`$, canonical linear symplectic map $`P_U \in \mathrm{Sp}(V_n)`$, and twisted 1-cocycle $`T_{a+b} = T_a + P_a \cdot T_b`$; and the **3-line Universal Exact Linear Collapse Lemma** (whenever $`N^2(V_n) \subseteq \mathrm{rad}(T)`$: $`I + N \in \mathrm{Aut}(T) \iff L_1(N; T) + L_2(N; T) = 0`$ for all $`p \ge 2`$, and $`I + N \in \mathrm{Aut}(T) \iff L_1(N; T) = 0`$ for all odd $`p \ge 3`$ without requiring $`I - N`$).
5. **Universal Refutation of All Isolated Finite-Cube Closures (Theorem 6 & Proposition 3):** Exact wire-collision criterion $`T_{\mathbf{0}}^* M T_{\mathbf{0}} \in \mathcal{C}^{(3)}_p(n) \iff [M Z_{\mathbf{0}} M^*, Z_{\mathbf{0}}] = 0`$ yields an explicit $`p^r`$-qudit family ($`r = m - 1 \ge 2`$, subgroup density $`1 - \frac{p-1}{p^{r+1}} \to 1`$) refuting **every** isolated finite-cube closure $`(\star_m)`$ ($`m \ge 3`$), line closure $`(\mathcal{L}_3)`$, and isolated Lemma A for **all primes $`p \ge 2`$**—together with the Symplectic Parity Obstruction ($`u^T J N_0 N_1 u \equiv 0`$) blocking degree-2 global lifting, the 7-qubit $`(\star_3)`$-refuting $`V_7`$, and a 3-qudit simultaneously monomial $`p = 5`$ refutation of Lemma A and single-gate square closure.
6. **First Refutation of De Silva's $`2n`$-Generator Conjecture at $`k = 3`$ for Every Odd Prime $`p \ge 3`$ & High-Density Witnesses (Theorem 7):**
   - Minimal 3-qutrit $`V_{5/9} = \mathrm{diag}(\omega_3^{x_0^2 x_1}) F_3^{\otimes 3}(T_{3,1}\mathrm{diag}(\omega_3^{x_0 x_2^2}))(F_3^{\otimes 3})^* \in U(27) \cap \mathsf{GSC}_3(3) \cap (\mathcal{C}^{(5)}_3(3) \setminus \mathcal{C}^{(4)}_3(3))`$: exact $`\mu_3(V_{5/9}) = 405/729 = 5/9`$, 6/6 single-qutrit generators pass, strict adjoint asymmetry $`\mu_3(V_{5/9}^*) = 243/729 = 1/3`$, and exact rational fifth Pauli uniformity norm $`\|V_{5/9}\|_{P^5}^{32} = 569/729`$ ($`\|V_{5/9}\|_{P^5} \approx 0.992286`$).
   - Universal 7-qudit $`V_p^{(7)} = \mathrm{diag}(\omega_p^{y_1 x_0^2 + y_2 x_0 x_1 + y_3 x_1^2}) F_p^{\otimes 7}\mathrm{diag}(\omega_p^{w(y_1 y_3 - y_2^2) + x_0 z^2})(F_p^{\otimes 7})^*`$: exact $`\mu_3(V_p^{(7)}) = \frac{2p-1}{p^2}`$ and 14/14 generators pass for **every odd prime $`p \ge 3`$**, resolving the $`k = 3`$ base case of the odd-prime sliver left open in [doi:10.5281/zenodo.25625992](https://doi.org/10.5281/zenodo.25625992).
   - Conjectured-sharp qubit witnesses attaining $`\mu_3 = 3/4`$: 2-gate 3-qubit $`V_{\mathrm{tiny}}`$, 3-gate 3-qubit $`V_{\mathrm{3q,new}} \notin \mathcal{C}^{(\infty)}_2(3)`$ (6/6 generators pass), 5-qubit monomial Sylow-2 $`V_5 \in \mathsf{GSC}_2(5)`$, and all-level rational orthogonal $`V^{(k)}`$ ($`\mu_k = 3/4`$ for all $`k \ge 3`$).
7. **Unconditional Global Dense-Subset Closure for Four Major Non-Group Families (Theorem 8):**
   - Semi-Clifford unitaries: $`\mu_k(V) \le 1/p`$ (all $`p \ge 2, n \ge 1, k \ge 1`$);
   - All 1-control qubit unitaries: $`\mu_3(V) \le 7/8`$ and $`(\star_4)`$ (all $`m \ge 1`$, via 2-line quadratic collapse);
   - **Exact universal sharpness for 100% of $`\mathcal{P}^{(3),2}_p(n)`$:** $`\mu_3(U_1 U_2) \le \frac{2p - 1}{p^2}`$ for **all odd primes $`p \ge 3`$** (exact match to $`V_{5/9}`$ and $`V_p^{(7)}`$ with zero gap) and $`\mu_3(U_1 U_2) \le 15/16`$ for inverse-closed qubit $`\mathcal{P}^{(3),2,\mathrm{ic}}_2(n)`$;
   - **100% of arbitrary $`k`$-block-Clifford unitaries $`\mathcal{F}_2(k, m)`$ across ALL primes $`p \ge 2`$:** $`\mu_3(V) \le 1 - 2^{-18}`$ for odd $`p \ge 3`$ (via exact Weil $`S`$-cancellation) and $`\mu_3(V) \le 1 - 2^{-37}`$ for qubits $`p = 2`$ (via the $`\mathbb{Z}/4\mathbb{Z}`$-Lift Weight Lemma and zero-cocycle subgroup-closure, completely bypassing the Brown–Arf $`\mu_8`$ Weil cocycle trap).
8. **Universal Non-Pauli-Generation & Maximal $`k`$-Block-Diagonal Reduction (Theorem 9 & Proposition 5):** For **every prime $`p \ge 2`$**, **every $`n \ge 1`$**, and **every** $`V \in U(p^n) \setminus \mathcal{C}^{(4)}_p(n)`$ with $`\mu_3(V) > \tau_p`$ ($`\tau_2 = 7/8, \tau_3 = 5/6, \tau_5 = \frac{11+\sqrt{17}}{20}, \tau_p = 3/4`$ for $`p \ge 7`$), we prove $`S_1(V) \neq \{0\}`$ and reduce $`V`$ without density loss to maximal $`k`$-block-diagonal form $`V = \bigoplus_{z \in \mathbb{F}_p^k} |z\rangle\langle z| \otimes V_z`$ ($`1 \le k \le n - 1`$, $`V_{z+a} V_z^* \in \mathcal{P}^{(3),2}_p(n-k)`$), while exhibiting an exact $`729/729`$ bi-unitary obstruction ($`V_1 = D_1^*, V_0 = V_{5/9}^*`$) blocking naive single-block induction.
9. **Odd-Prime Closure of $`\mathcal{F}_3(k, m)`$ and $`\mathsf{SC}_p \cap \mathcal{C}^{(4)}_p`$-Twisted $`\mathcal{F}_2(k, m)`$ (Lemma 5 & Theorem 10):** Using a new odd-prime $`\mathcal{C}^{(3)}`$ algebraic toolkit (Adjoint Weyl/Phase Identities, Universal Conjugation Phase Lemma, Adapted-Basis Zero-Phase Normal Form, and Sharp $`\mathbb{Z}/9\mathbb{Z}`$-Composition Lemma), we unconditionally close **100% of arbitrary $`k`$-block-$`\mathcal{C}^{(3)}`$ unitaries $`\mathcal{F}_3(k, m)`$** ($`\mu_3 \le 1 - 2^{-1694}`$ for $`p \ge 5`$, $`\le 1 - 2^{-6223}`$ for $`p = 3`$) and **100% of $`\mathsf{SC}_p \cap \mathcal{C}^{(4)}_p`$-twisted $`\mathcal{F}_2(k, m)`$** ($`\mu_3 \le 1 - 2^{-73}`$ for $`p \ge 5`$, $`\le 1 - 2^{-111}`$ for $`p = 3`$) across all odd primes $`p \ge 3`$ and $`k, m \ge 1`$.
10. **Universal Block-Uniformity, Affine-Subspace Bi-Unitary Rigidity & World 2 Wire Extraction (Theorem 11):** For **all primes $`p \ge 2`$**, $`\mu_3(V) > 1/2 \implies S_r(V_z) = S_r(V_0)`$ ($`\forall r \ge 2, \forall z`$), killing asymmetric Proposition 5 embeddings and splitting Theorem 9(3) cleanly into World 1 ($`\mathcal{F}_4(k, m)`$) vs. World 2 (all $`V_z \notin \mathcal{C}^{(4)}_p(m)`$); exact affine-subspace bi-unitary rigidity for $`\mathsf{SC}_p \cap \mathcal{C}^{(4)}_p`$ ($`\mu_3(A, B) > 1/p \implies = 1`$, sharp for odd $`p \ge 3`$; $`> 3/4 \implies = 1`$ for qubits), Bi-Unitary Theorem 9 without isotropy, zero-loss arbitrary-$`V_0`$ reduction ($`\mu_3(V) \le \mu_3(V_0)`$), and the Case I / Case II dichotomy + World 2 iterated wire extraction ($`V^* Z_k V = \mathrm{diag}(\omega_p^{f_k(z)}) Z_k`$, $`L_{k+1} \subseteq R_x`$, $`W \cap L_{k+1}`$ invariant).
11. **Exterior-Brace Unbounded-Degree $`\mathcal{C}^{(p+1)}_p(2^m - 1)`$ Permutations & Global $`\mathsf{GSC}_p(n)`$ Collapse (Theorem 12):** Explicit exterior-brace family $`\Pi_m \in \mathcal{C}^{(p+1)}_p(2^m - 1)`$ ($`\forall p \ge 2`$) with $`\deg(\pi_m^{-1}) = \min(m, p)`$ yet unbounded $`\deg(\pi_m) = m \to \infty`$ (already in $`\mathcal{C}^{(4)}_3(2^m - 1)`$ at $`p = 3`$, contrasted with affine-shift rigidity $`\deg(\pi) \le 3`$ for $`p \ge 5`$); and for ALL $`\mathsf{GSC}_p(n)`$ ($`\forall p \ge 3`$ odd), $`\mu_3(V) > 1 - \frac{p-1}{16p} \implies`$ globally biquadratic $`\Phi(x, w)`$, and $`\mu_3(V) > 1 - \frac{p-1}{1024p} \implies \deg(\pi^{-1}) \le 3`$ ($`\Pi Z^b \Pi^* \in \mathcal{D}^{(3)}_p(n)`$ for 100% of $`b`$).

### What Remains Open

1. **World 1 ($`\mathcal{F}_4(k, m)`$ / $`L_w^{-T}`$ Clearing) & World 2 (Iterated $`P_f \widetilde{V}`$ Closure):** Closing general $`k`$-block-$`\mathcal{C}^{(4)}`$ unitaries and full $`\mathsf{GSC}_p(n)`$ by clearing the $`L_w^{-T}`$ factor under unbounded $`\deg(\pi_m) = m \to \infty`$ at $`p = 3`$ (plus qubit $`\mathcal{F}_3(k, m)`$ past the $`CS`$-gate normalizer trap), and closing the World 2 iterated wire-extraction ansatz $`V = P_f \widetilde{V}`$.
2. **Exact Conjectured Global Ceilings:** Proving (or refuting) $`\mu_3^*(2) = 3/4`$ and $`\mu_3^*(p) = \frac{2p-1}{p^2}`$ ($`\forall p \ge 3`$), with the odd-prime ceiling now proved universally sharp on 100% of $`\mathcal{P}^{(3),2}_p(n)`$ and matching all exact algebraic witnesses and unconstrained CUDA Tesla T4 GPU sweeps.

![Prime-Dependent Good-Pauli Density Landscape](paper/figures/fig1_density_landscape.png)

![Uniform Separation and Wire-Collision Localization](paper/figures/fig2_separation_and_wire_collision.png)

![99% P5 Inverse Reduction Pipeline](paper/figures/fig3_block_diagonal_landscape.png)

---

## Formalization Scope & Verification Inventory

### Tier A — Standalone Lean 4 (`v4.33.1`) Kernel-Checked Proofs (`lean/`, 87 Master Theorems)

All 4 files in [`lean/`](lean/) (10,957 LoC total; 38.31 s cold build) compile under standalone **Lean 4 (`v4.33.1`)** with zero external dependencies (zero Mathlib), **zero custom axioms, zero `sorry`, zero `native_decide`** (`Lean.ofReduceBool` / `Lean.ofReduceNat` / `Lean.trustCompiler` absent), and zero warnings. Across all **87/87** master theorems audited via `#print axioms` in [`lean/MainTheorems.lean`](lean/MainTheorems.lean), **19/87** depend on **no axioms whatsoever**, while the remaining **68/87** depend solely on standard Lean 4 core axioms (9 on `propext`; 16 on `propext`, `Quot.sound`; 43 on `propext`, `Classical.choice`, `Quot.sound`).

| Module | Master Theorems | Formalized Content | `#print axioms` Audit |
| :--- | :---: | :--- | :--- |
| [`lean/AlgebraCores.lean`](lean/AlgebraCores.lean) (3,659 LoC, 2.94 s) | **54** | Prop. 1 non-adjoint identity & Thm. 2 Leibniz / 4-translate pivots / 4-fold cocycle; Thm. 5(4) **3-line Exact Linear Collapse** ($`\forall p \ge 2`$ & odd $`p \ge 3`$); Thm. 8(2)–(3) 1-control qubit quadratic collapse & $`\mathcal{P}^{(3),2}_p`$ parity split; Lemma 3 $`\mathbb{Z}/4\mathbb{Z}`$-lift weight drop; Lemma 5(4) $`\mathbb{Z}/9\mathbb{Z}`$ cube-carry; Thm. 11(1) Universal Block-Uniformity; Thm. 12(1) exterior-brace $`p \mid (d-1)!`$ cutoff; Thm. 6(4)–(5), Lemma 1, & Thm. 7(b) $`V_p^{(7)}`$ | 17 none; 9 `propext`; 13 `propext`, `Quot.sound`; 15 std. core |
| [`lean/WitnessQubits.lean`](lean/WitnessQubits.lean) (2,793 LoC, 14.21 s) | **14** | Exact $`8\times 8`$ $`\mathbb{Z}[\zeta_8][1/2]`$ certificates for $`V_{\mathrm{tiny}}`$ and $`V_{\mathrm{3q,new}}`$: unitarity, 6/6 generators in $`\mathcal{C}^{(3)}_2(3)`$, exact 64-Pauli iff & $`48/64 = 3/4`$ count, escape from $`\mathcal{C}^{(\infty)}_2(3)`$, injective `StarRingHom` lift (incl. $`\mathbb{C}`$) | 2 none; 2 `propext`, `Quot.sound`; 10 std. core |
| [`lean/WitnessQutrits.lean`](lean/WitnessQutrits.lean) (4,196 LoC, 20.79 s) | **19** | Exact $`27\times 27`$ $`\mathbb{Z}[\omega_9][1/3]`$ certificates: 3-qutrit $`(\mathcal{L}_3)`$ wire-collision pair $`(W, U)`$ ($`W^3=U^3=I, WU=UW, W,U,W^*U \in \mathcal{C}^{(3)}_3, WU \notin \mathcal{C}^{(3)}_3`$); minimal 3-qutrit $`V_{5/9}`$ (unitarity, 6/6 generators, exact 729-Pauli iff $`b_1=0 \lor b_2=0`$, $`405/729 = 5/9`$, failing $`Z_1^{b_1} Z_2^{b_2}`$, adjoint asymmetry $`V_{5/9}^* X_0 V_{5/9} \notin \mathcal{C}^{(3)}_3`$, injective `StarRingHom` lift) | 1 `propext`, `Quot.sound`; 18 std. core |
| [`lean/MainTheorems.lean`](lean/MainTheorems.lean) (309 LoC, 0.37 s) | **87/87** | Master `#check` & `#print axioms` registry covering every master theorem 1-to-1 | Zero custom/banned axioms (19 none, 68 std. core) |

### Tier B — Deterministic Exact Symbolic & High-Precision Python Audit (`scripts/verify_all.py`)

[`scripts/verify_all.py`](scripts/verify_all.py) runs deterministically offline (11/11 suites, ~51 s, exit `0`, `all_passed: true`) and writes complete machine-readable evidence to [`results/audit_results.json`](results/audit_results.json), which directly drives all three figures generated by [`scripts/generate_figures.py`](scripts/generate_figures.py):

- **Qubit $`\mu_3 = 3/4`$ witnesses:** Exact full-Pauli verification of $`V_{\mathrm{tiny}}`$ ($`48/64`$, 6/6 generators, $`S_1 = \langle Z_0\rangle`$), $`V_{\mathrm{3q,new}}`$ ($`48/64`$, 6/6 generators, orders $`(2,4,4,6)`$, 2-cycle overlap $`1 - 2.2\times 10^{-15}`$, $`S_1 = \langle Z_0\rangle`$), $`V_5`$ ($`32\times 32`$ monomial Sylow-2, $`768/1024 = 3/4`$, $`S_1 = \langle Z_0, Z_1, Z_2\rangle`$), and $`V^{(3)} \in O(64)`$ ($`3072/4096 = 3/4`$, orthogonality error $`3.3\times 10^{-16}`$, $`S_1 = \langle Z_0, Z_1, Y^{\otimes 4}\rangle`$).
- **Odd-prime $`k = 3`$ witnesses & exact $`P^5`$ norm:** Exhaustive $`27\times 27`$ verification of $`V_{5/9}`$ ($`405/729 = 5/9`$, 6/6 generators pass, $`Z_1 Z_2`$ fails, adjoint $`243/729 = 1/3`$, exact $`\mathcal{C}^{(5)}_3(3)`$, GSC via $`L = \langle Z_0, X_1, X_2\rangle`$, isotropic $`S_1 = \langle X_2\rangle`$, and exact rational $`\|V_{5/9}\|_{P^5}^{32} = 569/729 \implies \|V_{5/9}\|_{P^5} \approx 0.992286`$), plus exact symbolic $`\mathbb{Z}`$ and $`\mathbb{F}_p`$ verification of $`V_p^{(7)}`$ across $`p \in \{3, 5, 7, 11, 13\}`$ ($`L_1 = L_2 = 0`$, sole obstruction $`4 b_z b_w`$, $`\mu_3 = 5/9, 9/25, 13/49, 21/121, 25/169`$, 14/14 generators pass).
- **Local-closure refutations, bi-unitary obstruction, Weil $`S`$-cancellation & separation:** Exact $`27\times 27`$ 3-qutrit $`(\mathcal{L}_3)`$ refutation; $`81\times 81`$ 4-qutrit Lemma A / $`(\star_3)`$ refutation ($`7/8`$ on $`\{0,1\}^3`$, $`21/27`$ on $`\mathbb{F}_3^3`$, and universal $`r=2`$ 9-qutrit $`25/27`$); $`128\times 128`$ 7-qubit $`V_7`$ ($`7/8`$ on subgroup, global $`8704/16384 = 17/32 = 0.53125`$); $`125\times 125`$ $`p = 5`$ simultaneously monomial refutation of Lemma A and single-gate square closure; $`729/729`$ bi-unitary induction obstruction ($`V_1 = D_1^*, V_0 = V_{5/9}^*`$); exact Weil $`\mathrm{SL}(2, \mathbb{F}_3)`$ homomorphism ($`576/576`$ pairs, max err $`2.29\times 10^{-15}`$) and 500-trial $`S`$-cancellation (max err $`2.67\times 10^{-15}`$); exhaustive $`n = 1`$ separation ($`d = 2, 3`$); and ingestion of the 86,500-trial symplectic sweep and CUDA Tesla T4 GPU sweep summaries.
- **Upgraded Theorems 5(4), 8(3)–(4), and 10–12 (Suites 7–11, 0 mismatches):** Qubit $`\mathcal{F}_2(k, m)`$ zero-cocycle suite ($`\mathbb{Z}/4\mathbb{Z}`$-lift weight drop 40 trials, $`\beta\bmod 4`$ 256/256, $`\alpha_{\mathrm{can}}`$ 600/600, sharp 6-qubit $`\deg_z(\lambda)=3`$ witness, Step 3 Pauli factorization 1,600/1,600 & $`\nu_{a,h,c}`$ 300/300, Step 4 $`C_0\neq I`$ subgroup closure 97/97); Exact Linear Collapse (800/800 across $`p\in\{2,3,5,7\}`$, half strictly $`N^2\neq 0`$ into $`\mathrm{rad}(T)`$); $`\mathsf{SC}_p\cap\mathcal{C}^{(4)}_p`$ bi-unitary rigidity (25/25 coupled-$`\omega_9`$ $`p=3`$, 12/12 quartic $`p=5`$, 25/25 qubit), $`\mathcal{P}^{(3),2}_p`$ sharp checks (80/80), double-non-$`\mathcal{C}^{(4)}`$ 100%-passing 2-qubit (16/16) & 3-qubit entangled (64/64, Schmidt `(4,2,4)/(4,4,4)`, $`S_1(A)\cap S_1(B)=\{0\}`$) witnesses, $`V_{\mathrm{tiny}}`$ Block-Uniformity (16/16) & World 2 cubic sym-diff (40/40); Odd-prime $`\mathcal{F}_3(k, m)`$ & $`\mathcal{D}^{(4)}`$-twisted $`\mathcal{F}_2(k, m)`$ toolkit (Adjoint Phase 200/200, Universal Conjugation Phase 100/100, Adapted-Basis Zero-Phase 648/648, degenerate $`\alpha_{\mathrm{odd}}`$ 2,899/2,899 & $`[S_z z_0, w]`$ 11,596/11,596, $`\mathbb{Z}/9\mathbb{Z}`$-composition 101/101 + 4,050/4,050 $`T_{D_s}`$ linearity, $`27\times 27`$ $`P_U\neq I`$ Linear Collapse 625/625, Link 4 exact $`q_{U^*}/N_{U^*}`$ 50/50 & $`b`$-dependent $`R_b(y)/L_b(g_m)`$ 729/729); and Exterior-Brace $`\Pi_m \in \mathcal{C}^{(p+1)}_p(2^m - 1)`$ ($`r=15, 127, 63`$) + $`\mathsf{GSC}_p(n)`$ affine $`b`$-collapse (81/81), $`p=5`$ biquadratic $`\Phi`$ & $`L_w^{-1}`$ witness (15,625/15,625), and cubic-inverse $`F(w')\equiv 0`$ (125/125).

---

## Reproducing All Results End-to-End

Run the single verification entry point from the repository root:

```bash
./verify.sh
```

`verify.sh` runs the deterministic Python audit (`scripts/verify_all.py` → `results/audit_results.json`), compiles all standalone Lean 4 (`v4.33.1`) modules and checks `#print axioms` on every master theorem, regenerates or verifies publication figures, and compiles `paper/main.tex` via `tectonic` (if installed).

SHA-256 digests of all tracked source files, figures, and the compiled manuscript are recorded in [`SHA256SUMS.txt`](SHA256SUMS.txt) and can be verified via `shasum -a 256 -c SHA256SUMS.txt`.

---

## Citation

If you use this manuscript, Lean 4 formalization, or verification suite, please cite the archival Zenodo Concept DOI (which always resolves to the latest version; see also [`CITATION.cff`](CITATION.cff)):

```bibtex
@misc{BrightBurrowLabs2026CliffordP5,
  author    = {{BrightBurrow Labs}},
  title     = {Bypassing the {P\textsuperscript{(3),6}} Barrier, Odd-Prime Level-3 Refutations, and Block-Diagonal Closure for the 99\% {P\textsuperscript{5}} Inverse Conjecture},
  year      = {2026},
  month     = dec,
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25639370},
  url       = {https://doi.org/10.5281/zenodo.25639370}
}
```

---

## License

MIT License — see [`LICENSE`](LICENSE).
