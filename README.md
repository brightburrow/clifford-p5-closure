# Bypassing the $`\mathcal{P}^{(3),6}`$ Barrier, Odd-Prime Level-3 Refutations, and Block-Diagonal Closure for the 99% $`P^5`$ Inverse Conjecture

**BrightBurrow Labs** — [brightburrowlabs.com](https://brightburrowlabs.com) | [research@brightburrowlabs.com](mailto:research@brightburrowlabs.com)

Complete unconditional bypass of **Obstacle 2 ($`\mathcal{P}^{(3),6}`$ separation)** in Bao, Briët, Castro-Silva, van Dordrecht, and Helsen ([arXiv:2605.26983](https://arxiv.org/abs/2605.26983), §6.1; re-confirmed open in Briët, Castro-Silva, Dutt, and Gur, [arXiv:2612.18993](https://arxiv.org/abs/2612.18993), §4.3.2), an **Exact Equivalence Theorem** for the 99% $`P^5`$ Inverse Conjecture across all primes $`d \ge 2`$, universal refutation of all isolated finite-cube closure axioms $`(\star_m)`$ ($`m \ge 3`$), the **first refutations of De Silva's $`2n`$-generator conjecture at $`k = 3`$ for every odd prime $`p \ge 3`$** (resolving the $`k = 3`$ base case of the odd-prime sliver left open in [doi:10.5281/zenodo.25625992](https://doi.org/10.5281/zenodo.25625992)), unconditional global dense-subset closure for four major non-group families (including **100% of arbitrary $`k`$-block-Clifford unitaries $`\mathcal{F}_2(k, m)`$** for odd $`p \ge 3`$), and a universal non-Pauli-generation reduction of arbitrary high-density unitaries to maximal $`k`$-block-diagonal normal form.

- **Manuscript:** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex), [`paper/refs.bib`](paper/refs.bib) — compiled with zero TeX warnings)
- **Tier A — Standalone Lean 4 (`v4.33.1`) Kernel Proofs:** [`lean/`](lean/) (4 standalone modules, 9,598 LoC, **63 certified master theorems**, 35.3 s cold build, zero Mathlib, **zero custom axioms**, zero `sorry`, zero `native_decide`)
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
4. **Universal Structural Theory & Odd-Prime Metaplectic/Degree-2 Collapse (Theorems 4 & 5):** Universal nilpotency $`N_U(g_1) N_U(g_2) = 0`$, isotropic image $`I_U`$, exact Pauli kernel $`K_{U^*} = I_U^\perp`$, semi-Cliffordness, normalizer subgroup $`H_U \le \mathrm{Sp}(2n, \mathbb{F}_d)`$, and Stabilizer-Inclusion Obstruction ($`G_{A \cap (A - x)} \subsetneq G_A`$); for all odd primes $`p \ge 3`$, exact pure-odd metaplectic normalizer law $`N_D(z) = 0,\; P' = P`$, canonical linear symplectic map $`P_U \in \mathrm{Sp}(V_n)`$, twisted 1-cocycle $`T_{a+b} = T_a + P_a \cdot T_b`$, and the **4-line Universal Degree-2 Collapse Lemma** ($`I \pm N \in \mathrm{Aut}(T) \iff L_1(N) = L_2(N) = 0`$ whenever $`N^2(V_n) \subseteq \mathrm{rad}(T)`$).
5. **Universal Refutation of All Isolated Finite-Cube Closures (Theorem 6 & Proposition 3):** Exact wire-collision criterion $`T_{\mathbf{0}}^* M T_{\mathbf{0}} \in \mathcal{C}^{(3)}_p(n) \iff [M Z_{\mathbf{0}} M^*, Z_{\mathbf{0}}] = 0`$ yields an explicit $`p^r`$-qudit family ($`r = m - 1 \ge 2`$, subgroup density $`1 - \frac{p-1}{p^{r+1}} \to 1`$) refuting **every** isolated finite-cube closure $`(\star_m)`$ ($`m \ge 3`$), line closure $`(\mathcal{L}_3)`$, and isolated Lemma A for **all primes $`p \ge 2`$**—together with the Symplectic Parity Obstruction ($`u^T J N_0 N_1 u \equiv 0`$) blocking degree-2 global lifting, the 7-qubit $`(\star_3)`$-refuting $`V_7`$, and a 3-qudit simultaneously monomial $`p = 5`$ refutation of Lemma A and single-gate square closure.
6. **First Refutation of De Silva's $`2n`$-Generator Conjecture at $`k = 3`$ for Every Odd Prime $`p \ge 3`$ & High-Density Witnesses (Theorem 7):**
   - Minimal 3-qutrit $`V_{5/9} = \mathrm{diag}(\omega_3^{x_0^2 x_1}) F_3^{\otimes 3}(T_{3,1}\mathrm{diag}(\omega_3^{x_0 x_2^2}))(F_3^{\otimes 3})^* \in U(27) \cap \mathsf{GSC}_3(3) \cap (\mathcal{C}^{(5)}_3(3) \setminus \mathcal{C}^{(4)}_3(3))`$: exact $`\mu_3(V_{5/9}) = 405/729 = 5/9`$, 6/6 single-qutrit generators pass, strict adjoint asymmetry $`\mu_3(V_{5/9}^*) = 243/729 = 1/3`$, and exact rational fifth Pauli uniformity norm $`\|V_{5/9}\|_{P^5}^{32} = 569/729`$ ($`\|V_{5/9}\|_{P^5} \approx 0.992286`$).
   - Universal 7-qudit $`V_p^{(7)} = \mathrm{diag}(\omega_p^{y_1 x_0^2 + y_2 x_0 x_1 + y_3 x_1^2}) F_p^{\otimes 7}\mathrm{diag}(\omega_p^{w(y_1 y_3 - y_2^2) + x_0 z^2})(F_p^{\otimes 7})^*`$: exact $`\mu_3(V_p^{(7)}) = \frac{2p-1}{p^2}`$ and 14/14 generators pass for **every odd prime $`p \ge 3`$**, resolving the $`k = 3`$ base case of the odd-prime sliver left open in [doi:10.5281/zenodo.25625992](https://doi.org/10.5281/zenodo.25625992).
   - Conjectured-sharp qubit witnesses attaining $`\mu_3 = 3/4`$: 2-gate 3-qubit $`V_{\mathrm{tiny}}`$, 3-gate 3-qubit $`V_{\mathrm{3q,new}} \notin \mathcal{C}^{(\infty)}_2(3)`$ (6/6 generators pass), 5-qubit monomial Sylow-2 $`V_5 \in \mathsf{GSC}_2(5)`$, and all-level rational orthogonal $`V^{(k)}`$ ($`\mu_k = 3/4`$ for all $`k \ge 3`$).
7. **Unconditional Global Dense-Subset Closure for Four Major Non-Group Families (Theorem 8):**
   - Semi-Clifford unitaries: $`\mu_k(V) \le 1/p`$ (all $`p \ge 2, n \ge 1, k \ge 1`$);
   - All 1-control qubit unitaries: $`\mu_3(V) \le 7/8`$ and $`(\star_4)`$ (all $`m \ge 1`$, via 2-line quadratic collapse);
   - All $`\mathcal{P}^{(3),2}_p`$ products: $`\mu_3 \le 8/9`$ ($`p = 3`$), $`\le 4/5`$ ($`p = 5`$), $`\le 4/p`$ ($`p \ge 7`$), sharp $`\frac{2p-1}{p^2}`$ on $`D_1 F D_2 F^*`$, and $`\le 63/64`$ for inverse-closed $`p = 2`$;
   - **100% of arbitrary $`k`$-block-Clifford unitaries $`\mathcal{F}_2(k, m)`$:** $`\mu_3(V) \le 1 - 2^{-18} < 1`$ for **all odd primes $`p \ge 3`$ and all $`k, m \ge 1`$** (zero commutativity, group, degree, or GSC assumptions) via the Universal Discrete-Derivative Zero-Set Lemma and exact Weil $`S`$-cancellation.
8. **Universal Non-Pauli-Generation & Maximal $`k`$-Block-Diagonal Reduction (Theorem 9 & Proposition 5):** For **every prime $`p \ge 2`$**, **every $`n \ge 1`$**, and **every** $`V \in U(p^n) \setminus \mathcal{C}^{(4)}_p(n)`$ with $`\mu_3(V) > \tau_p`$ ($`\tau_2 = 7/8, \tau_3 = 5/6, \tau_5 = \frac{11+\sqrt{17}}{20}, \tau_p = 3/4`$ for $`p \ge 7`$), we prove $`S_1(V) \neq \{0\}`$ and reduce $`V`$ without density loss to maximal $`k`$-block-diagonal form $`V = \bigoplus_{z \in \mathbb{F}_p^k} |z\rangle\langle z| \otimes V_z`$ ($`1 \le k \le n - 1`$, $`V_{z+a} V_z^* \in \mathcal{P}^{(3),2}_p(n-k)`$), while exhibiting an exact $`729/729`$ bi-unitary obstruction ($`V_1 = D_1^*, V_0 = V_{5/9}^*`$) blocking naive single-block induction.

### What Remains Open

1. **Coupled $`\mathcal{P}^{(3),2}`$-Block Extension:** Upgrading Theorem 8(4) from $`\mathcal{C}^{(2)}`$-blocks to general $`\mathcal{P}^{(3),2}`$-coupled $`k`$-block-diagonal unitaries (Theorem 9(3)), plus closing the $`\mu_8`$ Weil 2-cocycle for $`p = 2`$.
2. **Exact Conjectured Global Ceilings:** Proving (or refuting) $`\mu_3^*(2) = 3/4`$ and $`\mu_3^*(p) = \frac{2p-1}{p^2}`$ ($`\forall p \ge 3`$), matching all theoretical bounds and unconstrained CUDA Tesla T4 GPU sweeps.

![Prime-Dependent Good-Pauli Density Landscape](paper/figures/fig1_density_landscape.png)

![Uniform Separation and Wire-Collision Localization](paper/figures/fig2_separation_and_wire_collision.png)

![99% P5 Inverse Reduction Pipeline](paper/figures/fig3_block_diagonal_landscape.png)

---

## Formalization Scope & Verification Inventory

### Tier A — Standalone Lean 4 (`v4.33.1`) Kernel-Checked Proofs (`lean/`, 63 Master Theorems)

All 4 files in [`lean/`](lean/) (9,598 LoC total; 35.3 s cold build) compile under standalone **Lean 4 (`v4.33.1`)** with zero external dependencies (zero Mathlib), **zero custom axioms, zero `sorry`, zero `native_decide`** (`Lean.ofReduceBool` / `Lean.ofReduceNat` / `Lean.trustCompiler` absent), and zero warnings. Across all **63/63** master theorems audited via `#print axioms` in [`lean/MainTheorems.lean`](lean/MainTheorems.lean), **10/63** depend on **no axioms whatsoever**, while the remaining **53/63** depend solely on standard Lean 4 core axioms (6 on `propext`; 12 on `propext`, `Quot.sound`; 35 on `propext`, `Classical.choice`, `Quot.sound`).

| Module | Master Theorems | Formalized Content | `#print axioms` Audit |
| :--- | :---: | :--- | :--- |
| [`lean/AlgebraCores.lean`](lean/AlgebraCores.lean) (2,378 LoC, 1.9 s) | **30** | Prop. 1 non-adjoint identity & Thm. 2(a) Leibniz; Thm. 2(b) 4-translate pivots & 4-fold cocycle cancellation; Thm. 5(4) 4-line Degree-2 Collapse ($`\forall p \ge 3`$); Thm. 8(2) 1-control qubit quadratic collapse; Thm. 6(5) symplectic parity; Lemma 1 $`\Delta^D`$ zero-set bound; Thm. 6(4) $`p^{r+1}-(p-1)`$ count; Thm. 7(b) $`V_p^{(7)}`$ rank-1 syzygy over $`\mathbb{Z}`$, 14/14 generators, $`(2p-1)/p^2`$ count | 8 none; 6 `propext`; 9 `propext`, `Quot.sound`; 7 std. core |
| [`lean/WitnessQubits.lean`](lean/WitnessQubits.lean) (2,793 LoC, 13.9 s) | **14** | Exact $`8\times 8`$ $`\mathbb{Z}[\zeta_8][1/2]`$ certificates for $`V_{\mathrm{tiny}}`$ and $`V_{\mathrm{3q,new}}`$: unitarity, 6/6 generators in $`\mathcal{C}^{(3)}_2(3)`$, exact 64-Pauli iff & $`48/64 = 3/4`$ count, escape from $`\mathcal{C}^{(\infty)}_2(3)`$, injective `StarRingHom` lift (incl. $`\mathbb{C}`$) | 2 none; 2 `propext`, `Quot.sound`; 10 std. core |
| [`lean/WitnessQutrits.lean`](lean/WitnessQutrits.lean) (4,196 LoC, 19.2 s) | **19** | Exact $`27\times 27`$ $`\mathbb{Z}[\omega_9][1/3]`$ certificates: 3-qutrit $`(\mathcal{L}_3)`$ wire-collision pair $`(W, U)`$ ($`W^3=U^3=I, WU=UW, W,U,W^*U \in \mathcal{C}^{(3)}_3, WU \notin \mathcal{C}^{(3)}_3`$); minimal 3-qutrit $`V_{5/9}`$ (unitarity, 6/6 generators, exact 729-Pauli iff $`b_1=0 \lor b_2=0`$, $`405/729 = 5/9`$, failing $`Z_1^{b_1} Z_2^{b_2}`$, adjoint asymmetry $`V_{5/9}^* X_0 V_{5/9} \notin \mathcal{C}^{(3)}_3`$, injective `StarRingHom` lift) | 1 `propext`, `Quot.sound`; 18 std. core |
| [`lean/MainTheorems.lean`](lean/MainTheorems.lean) (231 LoC, 0.3 s) | **63/63** | Master `#check` & `#print axioms` registry covering every master theorem 1-to-1 | Zero custom/banned axioms (10 none, 53 std. core) |

### Tier B — Deterministic Exact Symbolic & High-Precision Python Audit (`scripts/verify_all.py`)

[`scripts/verify_all.py`](scripts/verify_all.py) runs deterministically offline (~46 s, exit `0`, `all_passed: true`) and writes complete machine-readable evidence to [`results/audit_results.json`](results/audit_results.json), which directly drives all three figures generated by [`scripts/generate_figures.py`](scripts/generate_figures.py):

- **Qubit $`\mu_3 = 3/4`$ witnesses:** Exact full-Pauli verification of $`V_{\mathrm{tiny}}`$ ($`48/64`$, 6/6 generators, $`S_1 = \langle Z_0\rangle`$), $`V_{\mathrm{3q,new}}`$ ($`48/64`$, 6/6 generators, orders $`(2,4,4,6)`$, 2-cycle overlap $`1 - 2.2\times 10^{-15}`$, $`S_1 = \langle Z_0\rangle`$), $`V_5`$ ($`32\times 32`$ monomial Sylow-2, $`768/1024 = 3/4`$, $`S_1 = \langle Z_0, Z_1, Z_2\rangle`$), and $`V^{(3)} \in O(64)`$ ($`3072/4096 = 3/4`$, orthogonality error $`3.3\times 10^{-16}`$, $`S_1 = \langle Z_0, Z_1, Y^{\otimes 4}\rangle`$).
- **Odd-prime $`k = 3`$ witnesses & exact $`P^5`$ norm:** Exhaustive $`27\times 27`$ verification of $`V_{5/9}`$ ($`405/729 = 5/9`$, 6/6 generators pass, $`Z_1 Z_2`$ fails, adjoint $`243/729 = 1/3`$, exact $`\mathcal{C}^{(5)}_3(3)`$, GSC via $`L = \langle Z_0, X_1, X_2\rangle`$, isotropic $`S_1 = \langle X_2\rangle`$, and exact rational $`\|V_{5/9}\|_{P^5}^{32} = 569/729 \implies \|V_{5/9}\|_{P^5} \approx 0.992286`$), plus exact symbolic $`\mathbb{Z}`$ and $`\mathbb{F}_p`$ verification of $`V_p^{(7)}`$ across $`p \in \{3, 5, 7, 11, 13\}`$ ($`L_1 = L_2 = 0`$, sole obstruction $`4 b_z b_w`$, $`\mu_3 = 5/9, 9/25, 13/49, 21/121, 25/169`$, 14/14 generators pass).
- **Local-closure refutations, bi-unitary obstruction, Weil $`S`$-cancellation & separation:** Exact $`27\times 27`$ 3-qutrit $`(\mathcal{L}_3)`$ refutation; $`81\times 81`$ 4-qutrit Lemma A / $`(\star_3)`$ refutation ($`7/8`$ on $`\{0,1\}^3`$, $`21/27`$ on $`\mathbb{F}_3^3`$, and universal $`r=2`$ 9-qutrit $`25/27`$); $`128\times 128`$ 7-qubit $`V_7`$ ($`7/8`$ on subgroup, global $`8704/16384 = 17/32 = 0.53125`$); $`125\times 125`$ $`p = 5`$ simultaneously monomial refutation of Lemma A and single-gate square closure; $`729/729`$ bi-unitary induction obstruction ($`V_1 = D_1^*, V_0 = V_{5/9}^*`$); exact Weil $`\mathrm{SL}(2, \mathbb{F}_3)`$ homomorphism ($`576/576`$ pairs, max err $`2.29\times 10^{-15}`$) and 500-trial $`S`$-cancellation (max err $`2.67\times 10^{-15}`$); exhaustive $`n = 1`$ separation ($`d = 2, 3`$); and ingestion of the 86,500-trial symplectic sweep and CUDA Tesla T4 GPU sweep summaries.

---

## Reproducing All Results End-to-End

Run the single verification entry point from the repository root:

```bash
./verify.sh
```

`verify.sh` runs the deterministic Python audit (`scripts/verify_all.py` → `results/audit_results.json`), compiles all standalone Lean 4 (`v4.33.1`) modules and checks `#print axioms` on every master theorem, regenerates or verifies publication figures, and compiles `paper/main.tex` via `tectonic` (if installed).

---

## License

MIT License — see [`LICENSE`](LICENSE).
