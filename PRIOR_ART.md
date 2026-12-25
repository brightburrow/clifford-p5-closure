# PRIOR_ART.md

- **Generated (UTC):** `2026-12-25T10:32:00Z`
- **Queries:** `Pauli uniformity norm Clifford hierarchy`, `Clifford hierarchy testing inverse theorem`, `dense subset closure Clifford hierarchy`, `"2605.26983"`, `site:hexagonmath.org "Clifford hierarchy" OR "Pauli uniformity" OR "uniformity norm"`
- **Scope Decision:** `GO (novel)` — Both open obstacles in Bao–Briët–Castro-Silva–van Dordrecht–Helsen (`arXiv:2605.26983v1` §6.1, re-confirmed open Dec 11, 2026 in `arXiv:2612.18993v1` §4.3.2)—(1) **Dense-Subset Closure** ($\mu_3(V) = |\{h \in \mathbb{F}_d^{2n} : V W_h V^* \in \mathcal{C}^{(3)}\}| / d^{2n} \ge 1 - \eta \stackrel{?}{\implies} V \in \mathcal{C}^{(4)}$) and (2) **Uniform Separation for $\mathcal{P}^{(3), 6}$** (whether products of six unitaries in $\mathcal{C}^{(3)} \cup (\mathcal{C}^{(3)})^*$ are uniformly separated from $\mathbb{T}I$ in normalized Hilbert–Schmidt distance)—have **0 resolutions or competing preprints** across all 5 venue classes (Zenodo, arXiv, Hexagon/AIRR, OpenAlex/CrossRef, GitHub PRs/QIQCOP/OQP) as of `2026-12-25T10:32:00Z`.

> Every competing paper/PR claim below includes a **verbatim quote**, **theorem/lemma/section/page**, and **exact UTC timestamp** verified directly from primary PDFs and live API snapshots (`prior_art_raw.json`, `skeptic_verdict.md`, `zenodo_clean_sweep.json`).

---

## 0. Exact Problem & Definition Lock (Verified Verbatim from `2605.26983.pdf`)

- **Normalized Hilbert–Schmidt inner product and Frobenius norm (`2605.26983v1`, §2.2, p. 5):**
  - $\langle U, V \rangle := d^{-n}\operatorname{tr}[U^* V]$, $\|U\|_2 := \sqrt{\langle U, U \rangle}$, and by Lemma 6, $\min_{\theta \in [0, 2\pi)} \|U - e^{i\theta} V\|_2^2 = 2 - 2|\langle U, V \rangle|$.
- **Weyl operators, Pauli derivative, and Pauli uniformity norms (`2605.26983v1`, §2.1–2.2, pp. 4–6):**
  - Prime $d$, $\omega = e^{2\pi i/d}$, $\tau = (-1)^d e^{i\pi/d}$, $W_{(u,v)} = \tau^{-(|u_1 v_1| + \cdots + |u_n v_n|)} Z^u X^v$.
  - $\partial_h U := W_h U W_h^* U^*$; $\mathcal{P}^{(0)} = \{e^{i\theta}I\}$, $\mathcal{P}^{(k)} = \{U \in U(d^n) : \partial_h U \in \mathcal{P}^{(k-1)} \ \forall h \in \mathbb{F}_d^{2n}\}$, and $\mathcal{P}^{(k)} = \mathcal{C}^{(k)}$ for all $k \ge 2$ (Proposition 11, p. 6).
  - Note: for any $V \in U(d^n)$ and $h \in \mathbb{F}_d^{2n}$, `arXiv:2605.26983` Lemma 12 (p. 6) claims that left/right multiplication by $W_a$ and adjoints preserve $\mathcal{P}^{(k)}$ for all $k \ge 1$. However, inverse closure fails for qubits at $k = 3, n \ge 7$ (He–Robitaille–Tan `arXiv:2510.04993` Thm. 5.4) and at $k = 5, n = 5$ (de Silva–Lautsch `arXiv:2609.11903`), while holding for all odd primes $p \ge 3$ at $k = 3$ (Aftab `arXiv:2610.06699v2` Thm. 5.6). Nevertheless, the exact non-adjoint identity $V W_h V^* = W_h\,\partial_{-h} V$ (Proposition 1 of our manuscript) restores $\mathcal{P}^{(k)} = \mathcal{C}^{(k)}$ ($k \ge 2$) and $\mu_k^{\mathrm{conj}}(V) = \mu_k^{\mathrm{deriv}}(V)$ unconditionally across all primes $d \ge 2$ without ever invoking inverse closure.
- **Good-Pauli density:** $S_k(V) := \{h \in \mathbb{F}_d^{2n} : V W_h V^* \in \mathcal{C}^{(k)}\}$ and $\mu_k(V) := |S_k(V)| / d^{2n}$.
- **Product set:** $\mathcal{P}^{(k-2), m} := \{U_1 \cdots U_m : U_j \in \mathcal{P}^{(k-2)} \cup (\mathcal{P}^{(k-2)})^*\}$.

---

## 1. Zenodo (v1 publication date + Concept ID)
Audited via live `prior_art_scan.py` (`2026-12-25T10:30:16Z`, 31 records in `prior_art_raw.json`; 3rd query hit Zenodo's 30/min anonymous rate limit) and corroborated with the paced zero-429 Zenodo sweep (`zenodo_clean_sweep.json`, `2026-12-25T10:28:00Z`):
- **Refutation of De Silva's Generator-Conjugation Conjecture Across All Prime Dimensions and Complete Phase Diagram of Clifford-Hierarchy Closure** — BrightBurrow Labs | Concept `25625992` | **v1:** `2026-12-25` (`10.5281/zenodo.25625993`, created `2026-12-25T09:28:23Z`) | **Latest:** `v1.0.0` `2026-12-25` | https://doi.org/10.5281/zenodo.25625992 *(Our own prior preprint refuting the $2n$-generator Conjecture 21 across all primes $p \ge 2$; does NOT settle dense-subset closure $\mu_3(V) \ge 1 - \eta$ or $\mathcal{P}^{(3),6}$ separation.)*
- **A Two-Sided Gap Theorem for Magic-Depth-Two Circuits with Unentangled Resource States, and a Sign Obstruction for Entangled Cubic Preparations** — Daniel Fredriksen | Concept `24992201` | **v1:** `2026-12-08` (`10.5281/zenodo.24992202`, created `2026-12-10T07:47:30Z`) | https://doi.org/10.5281/zenodo.24992201 *(Magic-depth-two circuits; unrelated to $P^5$ inverse / dense-subset closure / $\mathcal{P}^{(3),6}$ separation.)*
- **A Sharp Boundedness Phase Transition for Controlled Gates in the Clifford Hierarchy** — Lluis Eriksson | Concept `25292327` | **v1:** `2026-12-16` (`10.5281/zenodo.25292328`) | https://doi.org/10.5281/zenodo.25292328 *(Controlled-gate Xu–Wang Open Problem 1; unrelated.)*
- **Breaking and Mapping the Clifford Ceiling...** — Alexander Stephen Donahue | Concept `24618579` | **v1:** `2026-11-28` (`10.5281/zenodo.24618580`, created `2026-11-28T04:35:40Z`) | https://doi.org/10.5281/zenodo.24618579 *(HGP/GSC; unrelated.)*
- **Sum-of-squares barriers, coupled degree-six relaxations, and Clifford-hierarchy local symmetries for seven-qubit error detection** — Chucheng Xiang | Concept `25572954` | **v1:** `2026-12-18` (`10.5281/zenodo.25572955`) | **Latest:** `2.0.0` `2026-12-19` | https://doi.org/10.5281/zenodo.25572954 *(7-qubit error detection; unrelated.)*
- **0 competing Zenodo records address dense-subset closure $\mu_3(V)$ or $\mathcal{P}^{(3),6}$ separation.**

## 2. arXiv
Audited via live `prior_art_scan.py` (`2026-12-25T10:30:16Z`) plus full-citation audit of all 8 papers citing `2605.26983` (`skeptic_verdict.md`, `2026-12-25T10:28:00Z`):
- **On Clifford hierarchy testing and near-extremizers of noncommutative uniformity norms** — Zongbo (Bob) Bao, Jop Briët, Davi Castro-Silva, Philippe van Dordrecht, Jonas Helsen | pub `2026-05-26T13:08:55Z` | http://arxiv.org/abs/2605.26983v1 *(Source paper posing Obstacles 1 & 2 in §6.1.)*
- **Additive Combinatorics and Quantum Information Theory** — Jop Briët, Davi Castro-Silva et al. | pub `2026-12-11` | http://arxiv.org/abs/2612.18993v1 *(Authors' own survey confirming the 99% $P^5$ / group-closure barrier remains open as of Dec 11, 2026.)*
- **The Weyl-orbit embedding and a representation-theoretic characterization of the Clifford hierarchy** — Asgar Jamneshan, Berke Ünal | pub `2026-06-15`, upd `2026-10-22` | http://arxiv.org/abs/2606.16862v3 *(Relates $P^k$ to Gowers–Hatami norms / Leibman polynomials; does not resolve 99% $P^5$, dense-subset closure, or $\mathcal{P}^{(3),6}$ separation.)*
- **A Cohomological Characterization of the Clifford Hierarchy** — Junaid Aftab | pub `2026-10-05`, upd `2026-12-18` | http://arxiv.org/abs/2610.06699v2 *(Proves every $\mathcal{C}^{(3)}$ gate in odd prime dimension $p \ge 3$ is semi-Clifford; does not touch dense-subset closure or $P^5$, and serves as a structural tool.)*
- **The generalised semi-Clifford conjecture is false** — Nadish de Silva, Oscar Lautsch | pub `2026-09-10` | http://arxiv.org/abs/2609.11903v1 *(Disproves GSC and inverse closure at $k=5, n=5$; does not address dense-subset closure or $\mathcal{P}^{(3),6}$ separation.)*
- **When is the Clifford hierarchy generalized semi-Clifford?** — Rongbiao Thomas Wang, Bobby Zixuan Zhang | pub `2026-10-05` | http://arxiv.org/abs/2610.06402v1 *(GSC classification for $k \le 4$ or $n \le 3$; does not address dense-subset closure or separation.)*
- **Identifying Diagonal Clifford-Hierarchy Levels from Stabilizer Rényi Entropy** — Hsueh-Hao Lu, En-Jui Kuo | pub `2026-12-07T02:26:33Z` | http://arxiv.org/abs/2612.10212v1 *(Diagonal gates only; unrelated.)*
- **0 arXiv papers resolve Obstacle 1 (Dense-Subset Closure) or Obstacle 2 ($\mathcal{P}^{(3),6}$ Separation).**

## 3. Hexagon (`hexagonmath.org`) & AIRR (`airr.science`)
- **Run via `search_web` (`2026-12-25T10:30:10Z`):**
  - `site:hexagonmath.org "Clifford hierarchy" OR "Pauli uniformity" OR "uniformity norm"`
  - `"Pauli uniformity" OR "Clifford hierarchy testing" OR "2605.26983" 2026`
  - Corroborated with `skeptic_verdict.md` (`2026-12-25T10:28:00Z`) Hexagon + `airr.science` sweep.
- **Findings:** **0 matching papers found on Hexagon (`hexagonmath.org`) or `airr.science` after `search_web`.**

## 4. OpenAlex
Audited via live `prior_art_scan.py` (`2026-12-25T10:30:16Z`; 8 relevant works returned on query 2, queries 1 & 3 hit anonymous 429) and corroborated with full OpenAlex citing-paper audit in `skeptic_verdict.md` (`2026-12-25T10:28:00Z`):
- **On Clifford hierarchy testing and near-extremizers of noncommutative uniformity norms** — Zongbo Bao, Jop Briët, Davi Castro-Silva et al. | `2026-05-26` | https://doi.org/10.48550/arxiv.2605.26983
- **Quantum higher-order Fourier analysis and the Clifford hierarchy** — Kaifeng Bu, Weichen Gu, Arthur M. Jaffe | `2025-11-07` | https://doi.org/10.1073/pnas.2515667122
- **A Cohomological Characterization of the Clifford Hierarchy** — Junaid Aftab | `2026-10-05` | https://doi.org/10.48550/arxiv.2610.06699
- **When is the Clifford hierarchy generalized semi-Clifford?** — Rongbiao Thomas Wang, Bobby Zixuan Zhang | `2026-10-05` | https://doi.org/10.48550/arxiv.2610.06402
- **Affine Equivalence in the Clifford Hierarchy** — Jonas T. Anderson, Andrew Connelly, Mason Lovejoy-Johnson | `2026-12-16` | https://doi.org/10.22331/q-2026-12-16-2303
- **A Sharp Boundedness Phase Transition for Controlled Gates in the Clifford Hierarchy** — Lluis Eriksson | `2026-12-16` | https://doi.org/10.5281/zenodo.25292328
- **0 OpenAlex works resolve Obstacle 1 or Obstacle 2.**

## 5. CrossRef
Audited via live `prior_art_scan.py` (`2026-12-25T10:30:16Z`, 24 works):
- **On Groups in the Qubit Clifford Hierarchy** — Jonas T. Anderson | `2024-06-13` | https://doi.org/10.22331/q-2024-06-13-1370
- Remaining 23 CrossRef hits are unrelated classical/policy/Clifford-analysis records.
- **0 CrossRef publications resolve Obstacle 1 or Obstacle 2.**

## 6. GitHub PRs, QIQCOP, OQP & Left to Solve Desk
Audited via live `prior_art_scan.py` (`2026-12-25T10:30:16Z`) on `lefttosolve2/open-math-agents` (`clifford-hierarchy`) and corroborated with live QIQCOP/OQP tracker dumps in `skeptic_verdict.md` (`2026-12-25T10:28:00Z`):
- `lefttosolve2/open-math-agents`: **#226870** `CLOSED` (`2026-12-08`, unmerged, CI `none/action_required`, Reviews `none`, unrelated `dales-zelazko-conjecture.R5`).
- QIQCOP (`Naixu-Guo/quantum-open-problems`) & OQP (`jpbruneton/open_quantum_problems`): **0 matching issues or PRs.**

## 7. Closest 3–5 Competing Works (Verbatim Quotes Required)

1. **Zongbo (Bob) Bao, Jop Briët, Davi Castro-Silva, Philippe van Dordrecht, Jonas Helsen**, *"On Clifford hierarchy testing and near-extremizers of noncommutative uniformity norms"*, `arXiv:2605.26983v1` (pub `2026-05-26T13:08:55Z`, verified directly from PDF `2026-12-25T10:30:30Z`), **§1.2 (p. 4), Lemma 18 (p. 8), & §6.1 (pp. 13–14)**:
   > *(§1.2, p. 4):* "Higher levels. Does a 99% inverse theorem hold for Pauli uniformity norms of order larger than 5? Such results would immediately lead to efficient testers for higher levels of the Clifford hierarchy. In Section 6, we discuss the main barriers to extending our argument to higher orders, as well as possible ways to overcome them."
   > *(Lemma 18, p. 8):* "Lemma 18 (Separation Lemma). Let $k \ge 1$ and let $U \in \mathcal{P}^{(k)}$ be such that $\|U - I\|_2 \le \delta < 2^{-k+3/2}$. Then, $U = e^{i\theta} I$ for some $\theta \in [-2\delta, 2\delta]$."
   > *(§6.1, pp. 13–14):* "What we obtain in the case $k \ge 5$ is that, for any $h \notin A$, $\partial_h U$ is approximated by an element of $\mathcal{P}^{(k-2), 2} := \mathcal{P}^{(k-2)} \cdot \mathcal{P}^{(k-2)}$. There are two obstacles that must be overcome in this case. First and foremost, after we obtain the final unitary $V$ from the representation-theoretic argument, we only know that $\partial_h V \in \mathcal{P}^{(k-2)}$ for all $h \in A$, which is not sufficient to imply $V \in \mathcal{P}^{(k-1)}$. ... The second obstacle is that we need a separation lemma (i.e. Lemma 18) for $\mathcal{P}^{(k-2), 6}$ (due to Equation (9)). In other words, we need to argue that if a product of six unitaries in $\mathcal{P}^{(k-2)} \cup (\mathcal{P}^{(k-2)})^*$ is close to the identity, then it is equal to the identity up to some global phase."

2. **Jop Briët, Davi Castro-Silva et al.**, *"Additive Combinatorics and Quantum Information Theory"*, `arXiv:2612.18993v1` (pub `2026-12-11`, verified directly from PDF `2026-12-25T10:31:00Z`), **§4.3.2 (pp. 17–18)**:
   > *"The details of the proof give a road map that can be used in the non-commutative setting of Conjecture 2, but with an important caveat that forms the main obstacle to applying it when $k \ge 5$. To make the induction step work, crucial use is made of the assumption that $\mathcal{C}^{(k-2)}$ is closed under multiplication. This is true only up to $k = 4$, which allows one to prove this case of Conjecture 2 [BBC+26]. Indeed, while the Clifford group $\mathcal{C}^{(2)}$ is indeed a group, the third level $\mathcal{C}^{(3)}$ contains the $T$-gate and Hadamard $H$, while the matrix $HTH$ does not belong to any level of the Clifford hierarchy. This creates a junction where non-commutativity seems to pose a fundamental barrier to classical proofs, and where new additive combinatorics tools may be needed."*

3. **BrightBurrow Labs**, *"Refutation of De Silva's Generator-Conjugation Conjecture Across All Prime Dimensions and Complete Phase Diagram of Clifford-Hierarchy Closure"*, `Zenodo 10.5281/zenodo.25625993` (Concept `25625992`, **v1:** `2026-12-25T09:28:23Z`, verified locally `2026-12-25T10:30:00Z`):
   > *"We refute Conjecture 21 across every prime dimension $p \ge 2$ in the strongest possible sense—producing explicit unitaries whose $2n$ single-qudit generator conjugates all lie at a fixed low level, yet the unitary $V$ escapes the entire infinite hierarchy $\mathcal{C}_\infty^{(p)}(n)$—and establish exact positive closure theorems settling the complete qubit $(n, k)$ phase diagram."*
   *(Refutes only the $2n$-generator condition—exponentially sparse density $2n/d^{2n}$—leaving wide open the constant-density regime $\mu_3(V) \ge 1 - \eta$ and Obstacle 2.)*

4. **Junaid Aftab**, *"A Cohomological Characterization of the Clifford Hierarchy"*, `arXiv:2610.06699v2` (v1 `2026-10-05`, v2 `2026-12-18`, audited `2026-12-25T10:28:00Z`):
   *(Proves every $\mathcal{C}^{(3)}$ gate in odd prime dimension $p \ge 3$ is semi-Clifford; does not address Pauli uniformity norms, dense-subset closure, or $\mathcal{P}^{(3),6}$ separation.)*

## 8. Distinct Contribution Remaining
- Resolve (computationally, analytically, and where applicable in Lean 4) the **two open obstacles of `arXiv:2605.26983` §6.1**:
  1. **Obstacle 1 (Dense-Subset Closure for $\mathcal{C}^{(3)} \to \mathcal{C}^{(4)}$):** Determine the exact supremum $\mu_3^*(n, d) := \sup_{V \in U(d^n) \setminus \mathcal{C}^{(4)}} \mu_3(V)$ (whether a universal ceiling $< 1$ holds—enabling dense-subset closure for $\mu_3(V) > \mu_3^*$—or whether $\mu_3(V_n) \to 1$ refutes Bao et al.'s dense-subset closure route).
  2. **Obstacle 2 ($\mathcal{P}^{(3), m}$ Separation Lemma, $m = 2, 4, 6$):** Determine whether $\inf_{U \in \mathcal{P}^{(3), m}(n) \setminus \mathbb{T}I} \min_\theta \|U - e^{i\theta}I\|_2$ is bounded below by a dimension-independent constant $\varepsilon_0 > 0$ or decays to $0$ as $n \to \infty$.
