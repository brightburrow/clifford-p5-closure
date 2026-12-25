# Computational Discovery & CUDA GPU Experiments Summary (`arXiv:2605.26983` §6.1)

- **Organization:** BrightBurrow Labs
- **Date (UTC):** `2026-12-25`
- **Prior-Art Gate:** [`PRIOR_ART.md`](../PRIOR_ART.md) verified with **exit 0 (`GO (novel)`)** prior to computation.
- **GPU Hardware:** CUDA Tesla T4 (14.6 GB VRAM) used for batched PyTorch CUDA optimization & separation sweeps.

---

## Executive Empirical Verdict

Across **~90,000+ exact algebraic/symplectic constructions** (qubits $n = 1..18$, qutrits $n = 1..11$) and **unconstrained continuous PyTorch CUDA optimization on Tesla T4** over $U(8), U(16), U(32), U(64)$ (qubits) and $U(9), U(27)$ (qutrits):

1. **Obstacle 1 — Sharp Empirical Ceilings & Phase-Transition Vacuum:**
   - **Qubits ($d = 2$):** The sharp empirical ceiling for all $V \notin \mathcal{C}^{(4)}_2(n)$ is **$\mu_3^*(2) = 3/4 = 0.750000$**, with an **absolute vacuum on $(3/4, 1)$**:
     - Attained already on **3 qubits** by our GPU-discovered, distilled 2-gate witness
       $$V_{\mathrm{tiny}} := \mathrm{ctrl}_0(\mathrm{SWAP}_{1,2} H_1) \cdot T_1 \in U(8) \setminus \mathcal{C}^{(5)}_2(3), \qquad \mu_3(V_{\mathrm{tiny}}) = \frac{48}{64} = \frac{3}{4},$$
       matching the 3-qubit witness $V_{\mathrm{3q,new}}$ (3q, $3/4$), the monomial Sylow-2 witness $V_5$ (5q, $3/4$), and our rational orthogonal family $V^{(k)} \in O(2^{2+2^{k-1}})$ ($\mu_k(V^{(k)}) = 3/4$ identically for $k = 3, 4, 5$).
     - **0** gates in $(3/4, 1)$ across **86,500** `ctrl_0(C) * D_3` symplectic trials ($n = 4..7$, with `1,939` hits at `0.75000` and `4,943` hits at `1.00000`), **~2,500+** structured/multiplexed/hill-climbed gates, AND **unconstrained CUDA Tesla T4 GPU optimization** on $U(8)$ (256 traj), $U(16)$ (96 traj incl. 32 seeded directly at $V_{\mathrm{tiny}} \otimes I$ and $V_{\mathrm{3q,new}} \otimes I$), $U(32)$ (32 traj), and $U(64)$ (8 traj seeded directly at $V^{(3)}$).
   - **Qutrits ($d = 3$):** Across all blind/unconstrained sweeps, no unitary exceeded **$\mu_3 = 1/3 = 0.333333$** (subsequent analytical synthesis via Corollary 2 constructed $V_{5/9}$ at exact $405/729 = 5/9$ and universal $V_p^{(7)}$ at $\frac{2p-1}{p^2}$, audited in `results/audit_results.json`):
     - **0** gates above `1/3` across all local blind algebraic families ($n = 1, 2, 3, 4, 5, 11$), **unconstrained CUDA Tesla T4 GPU optimization on $U(9)$** (192 trajectories: `20/20` top verified non-$\mathcal{C}^{(4)}$ hits landed at exact `27/81 = 1/3`), and **unconstrained CUDA Tesla T4 GPU optimization on $U(27)$** (32 trajectories: max loose `81/729 = 1/9`, tight `27/729 = 1/27`, `5/32` snapped into $\mathcal{C}^{(4)}_3(3)$).

2. **Obstacle 2 — Zero $n$-Decay in $\mathcal{P}^{(3), m}$ Separation ($m = 1, 2, 3, 4, 6$):**
   - Measuring exact Lemma 6 distance $\operatorname{dist}_2(U, \mathbb{T}I) = \sqrt{2 - 2|\operatorname{Tr}(U)|/d^n}$:
     - **Qubits ($d = 2$, $n = 1..9$, $N = 2..512$):** Exhaustive at $n = 1$ (`m=1,2,3`: $2\sin(\pi/16) = 0.390181$; `m=4`: $1 - 1/\sqrt{2} = 0.292893$; `m=6`: $0.200389$). Across $n = 2..9$ on CUDA Tesla T4 GPU (millions of MIM pairs + batched evolutionary search + $n=7$ non-semi-Clifford $\mathcal{C}^{(3)}$ gates + structured commutators), **zero $n$-decay** occurs (all $m = 2, 4, 6$ stay $\ge 0.292893 > 0.200389$).
     - **Qutrits ($d = 3$, $n = 1..4$, $N = 3..81$):** Exhaustive $n=1$ $m=1,2$ (`0.558517`), MIM $m=4,6$ (`0.498008`, `0.348532`); exact `complex128` verification at $n = 2, 3, 4$ confirms **zero $n$-decay** (all $\ge 0.558517$).

---

## Detailed Results — Obstacle 1 ($\mu_3(V)$ Density Census)

### 1. Exact Local Census (`e1_mu3_census.py`, `e1b_hunt_above_34.py`, `e1c_phase_and_nilpotent_hunt.py`, `e1d_targeted_probes.py`, `e1e_qutrit_symp_probe.py`)

| Gate / Family | Prime $d$ | Qudits $n$ | Max $\mu_3(V) < 1$ | Failing Set / Structure |
| :--- | :---: | :---: | :---: | :--- |
| Diagonal ($T^{1/4}$, $R_z(\theta)$, $C^r Z$, $C^r T$, $C^r S$, $C\sqrt{T}$) | $2$ | $1..5$ | $2/4 = 1/2$ (`T^{1/4}`) | Proper subgroup (semi-Clifford ceiling $\le 1/2$) |
| 1-control $\mathrm{ctrl}_0(W)$ ($W \in \mathcal{C}^{(3)}(n-1)$ or $\mathcal{C}^{(4)}$) | $2$ | $2..4$ | $1/2$ | 1 contained hyperplane ($v_0 = 0$) |
| BrightBurrow $V_{3q} \in U(8)$ (`desilva-generator-conj`) | $2$ | $3$ | $40/64 = 5/8$ | Stabilizer size 8, 0 hyperplanes; $V_{3q}\otimes I$ confirmed $= 5/8$ |
| BrightBurrow $V_{4q}^{\text{3-gate}}, V_{p=2} \in U(16)$ | $2$ | $4$ | $160/256 = 5/8$ | `fail_by_v={0:0, 1:0, 2:8, 3:16}`, 1 hyperplane |
| BrightBurrow $V_{4q}^{\text{suite1}} \in O(16)$ | $2$ | $4$ | $128/256 = 1/2$ | Stabilizer size 16 |
| de Silva–Lautsch $U_{\mathrm{dSL}} \in \mathcal{C}^{(5)}\setminus\mathcal{C}^{(4)}$ & $U_{\mathrm{dSL}}^\dagger \notin \mathcal{C}_\infty$ | $2$ | $5$ | $512/1024 = 1/2$ | Both exact $1/2$, stabilizer size 512 |
| **GPU-discovered $V_{\mathrm{tiny}} = \mathrm{ctrl}_0(\mathrm{SWAP}_{1,2}H_1)T_1 \in U(8)$** | **$2$** | **$3$** | **$48/64 = 3/4$** | **Exact 2-hyperplane union $Z_0^\perp \cup Z_1^\perp$ (`bad` $= 16/64$)** |
| **BrightBurrow $V^{(3)} \in O(64) \cap (\mathcal{C}^{(5)}\setminus\mathcal{C}^{(4)})$** | **$2$** | **$6$** | **$3072/4096 = 3/4$** | **Exact 2-hyperplane union $Z_1^\perp \cup (Y^{\otimes 4})^\perp$ (`fail_by_v={0:0,1:128,2:0,3:128}`)** |
| BrightBurrow $V^{(4)}$ ($D_{16}$, 10q) & $V^{(5)}$ ($D_{32}$, 18q) | $2$ | $10, 18$ | $\mu_3 = 1/2$; **$\mu_k(V^{(k)}) = 3/4$** | Rank-1 $\sum_{g\in D_{2^k}} g$ gives exact $\mu_k = 3/4$ for all $k \ge 3$ |
| Multiplexed Cliffords (`r=2..4, m=1..4`, incl. `UT(4,2)`, `Sigma=0` $D_8$, 250 $D_8$ pairs, hill-climbing) | $2$ | $3..7$ | $3/4$ (replicated $V^{(3)}$); $5/8$ (`r=3,m=3`) | 0 gates in $(3/4, 1)$ |
| Composite $\mathcal{C}^{(4)}$ pairs ($C^2 H, C^2 S, C^3 Z, C^3 X, \mathrm{ctrl}(CCX)$) & Permutations ($n=3,4$) | $2$ | $3..5$ | $1/2$ | 0 gates $> 1/2$ |
| Qutrit 1q, all 216 2q `ctrl_0(C)`, 100 arb `diag(I,A,B)`, 25 3q 2-ctrl, 106 4q `r=2,m=2`, 28 3q `ctrl_0(C)T_3` | $3$ | $1..4$ | **$1/3$** | Every value an exact power $3^{-s}$ |
| Qutrit De Silva $V_{p=3}$ (5q), Heisenberg $H_3(\mathbb{F}_3)$ (5q), $C_3 \wr C_3$ (11q) | $3$ | $5, 11$ | $\mu_3 \le 1/3$ ($V_{p=3}: \mu_4=11/27, \mu_5=5/9$) | 0 gates with $\mu_3 > 1/3$ |

### 2. Massive $\mathrm{Sp}(2m, \mathbb{F}_2)$ Phase-Transition Sweep for $V = \mathrm{ctrl}_0(C) \cdot D_3$ (86,500 Trials)

| Family | Target $m$ ($n=m+1$) | Trials | Hits at $\mu_3 = 3/4$ | **Hits in $(3/4, 1)$** | Hits in $\mathcal{C}^{(4)}$ ($=1$) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| $\mathrm{ctrl}_0(C) \cdot T^{\otimes m}$ | $m=3$ ($n=4$) | 25,000 | 712 | **0** | 1,499 |
| $\mathrm{ctrl}_0(C) \cdot T^{\otimes m}$ | $m=4$ ($n=5$) | 15,000 | 357 | **0** | 634 |
| $\mathrm{ctrl}_0(C) \cdot T^{\otimes m}$ | $m=5$ ($n=6$) | 5,000 | 114 | **0** | 195 |
| $\mathrm{ctrl}_0(C) \cdot D_3$ (general cubic $T_{ijk}$) | $m=3$ ($n=4$) | 20,000 | 434 | **0** | 1,552 |
| $\mathrm{ctrl}_0(C) \cdot D_3$ (general cubic $T_{ijk}$) | $m=4$ ($n=5$) | 15,000 | 254 | **0** | 763 |
| $\mathrm{ctrl}_0(C) \cdot D_3$ (general cubic $T_{ijk}$) | $m=5$ ($n=6$) | 4,000 | 52 | **0** | 163 |
| $\mathrm{ctrl}_0(C) \cdot D_{\text{sparse-CCZ}}$ ($V_7$-type) | $m=6$ ($n=7$) | 2,500 | 16 | **0** | 137 |
| **TOTAL** | **$n = 4..7$** | **86,500** | **1,939** | **0** | **4,943** |

### 3. Unconstrained Continuous CUDA Tesla T4 GPU Optimization (`t4_run_v2_summary.json`, `t4_final_probes.json`)

| GPU Run | Space | Batch $\times$ Steps | Seeding | Exact / Full-$H$ Verified Max $\mu_3 < 1$ | Top Distribution / Verdict |
| :--- | :---: | :---: | :--- | :---: | :--- |
| **GPU-1** | $U(8)$ ($d=2, n=3$) | $256 \times 300$ + FP64 polish | Haar + $V_{3q}$ + diag | **$48/64 = 0.75000$** (`max_L3=0.201`) | Top-20 exact: `{32/64: 2, 40/64: 8, 48/64: 10}`; **discovered $V_{\mathrm{tiny}}$**; **0 $> 3/4$** |
| **GPU-2** | $U(16)$ ($d=2, n=4$) | $64 \times 240$ + FP64 polish | Haar + $V_{4q}$ + diag | est `0.62500` / pol `32/256` | `15/64` snapped to $\mathcal{C}^{(4)}$; **0 $> 3/4$** |
| **F1** | $U(16)$ ($d=2, n=4$) | $32 \times 160$ (full-256 eval) | **$V_{\mathrm{tiny}}\otimes I$, $V_{\mathrm{3q,new}}\otimes I$**, Haar | **$192/256 = 0.75000$** (tight & loose!) | `top5_tight = [192,192,192,192,192]`; `5/32` snapped to $\mathcal{C}^{(4)}$; **cannot escape above $3/4$** |
| **GPU-3A** | $U(32)$ ($d=2, n=5$) | $32 \times 160$ (`sub_h=96`) | Haar + $V_{4q}\otimes I$ | est `0.03113` | `6/32` snapped to $\mathcal{C}^{(4)}$; **0 $> 3/4$** |
| **F2** | $U(64)$ ($d=2, n=6$) | $8 \times 60$ (full-4096 eval) | **$V^{(3)} \in O(64)$** + pert | **$3072/4096 = 0.75000$** (tight & loose!) | `top5_tight = [3072,3072,3072,3072,3072]`; **cannot escape above $3/4$** |
| **GPU-4** | $U(9)$ ($d=3, n=2$) | $192 \times 300$ + FP64 polish | Haar + diag | **$27/81 = 0.33333$** (`max_L3=0.108`) | Top-20 exact: `{27/81: 20}` (`48/192` in $\mathcal{C}^{(4)}$); **brick wall at $1/3$** |
| **F3** | $U(27)$ ($d=3, n=3$) | $32 \times 150$ (full-729 eval) | Haar + diag | tight `27/729 = 1/27`, loose `81/729 = 1/9` | `5/32` snapped to $\mathcal{C}^{(4)}$; **0 $> 1/3$** |

---

## Detailed Results — Obstacle 2 ($\mathcal{P}^{(3), m}$ Uniform Separation, `e2_p3m_separation.json`, `GPU-5`, `F4`)

Metric: $\operatorname{dist}_2(U, \mathbb{T}I) = \min_\theta \|U - e^{i\theta}I\|_2 = \sqrt{2 - 2|\operatorname{Tr}(U)|/d^n}$ (`arXiv:2605.26983` Lemma 6).

| $(d, n)$ | Dim $N$ | Method | $\min \operatorname{dist}_2$ ($m=1$) | $m=2$ | $m=4$ | $m=6$ |
| :---: | :---: | :--- | :---: | :---: | :---: | :---: |
| $(2, 1)$ | $2$ | **100% Exhaustive** ($|\mathcal{C}^{(3)}/\mathbb{T}|=96$, $|\mathcal{P}^{(3),3}/\mathbb{T}|=528$) | **`0.390181`** | **`0.390181`** | **`0.292893`** | **`0.200389`** |
| $(2, 2)$ | $4$ | Local E2 + Commutators + MIM | `0.390181` | `0.390181` | `0.292893` | `0.390181` |
| $(2, 3)$ | $8$ | CUDA Tesla T4 GPU-5 (2.36M MIM + EVO) | `0.390181` | `0.390181` | `0.382683` | `0.382683` |
| $(2, 4)$ | $16$ | CUDA Tesla T4 GPU-5 (2.36M MIM + EVO) | `0.390181` | `0.390181` | `0.390181` | `0.292893` |
| $(2, 5)$ | $32$ | CUDA Tesla T4 GPU-5 (2.36M MIM + EVO) | `0.390181` | `0.390181` | `0.390181` | `0.382683` |
| $(2, 6)$ | $64$ | CUDA Tesla T4 GPU-5 (262k MIM + EVO) | `0.390181` | `0.541196` | `0.390181` | `0.292893` |
| $(2, 7)$ | $128$ | CUDA Tesla T4 GPU-5 (incl. non-SC $\mathcal{C}^{(3)}(7)$!) | `0.390181` | `0.541196` | `0.382683` | `0.292893` |
| $(2, 8)$ | $256$ | CUDA Tesla T4 GPU-5 (37k MIM + EVO) | `0.390181` | `0.541196` | `0.390181` | `0.292893` |
| $(2, 9)$ | $512$ | CUDA Tesla T4 GPU-5 (37k MIM + EVO) | `0.390181` | `0.541196` | `0.382683` | `0.292893` |
| $(3, 1)$ | $3$ | **Exhaustive** $m=1,2$ ($|\mathcal{C}^{(3)}_3/\mathbb{T}|=1944$) + MIM $m=4,6$ | **`0.558517`** | **`0.558517`** | `0.498008` | `0.348532` |
| $(3, 2)$ | $9$ | CUDA Tesla T4 F4 (410k MIM, `complex128`) | `0.558517` | `0.558517` | `0.558517` | `0.558517` |
| $(3, 3)$ | $27$ | CUDA Tesla T4 F4 (410k MIM, `complex128`) | `0.558517` | `0.558517` | `0.558517` | `0.935215` |
| $(3, 4)$ | $81$ | Exact local `complex128` verification (40k MIM) | `0.558517` | `0.758438` | `0.758438` | `0.992478` |

*(Note: in F4 at $(3, 4)$, `complex64` reported `0.000235`/`0.000167` due to FP32 roundoff on an exact identity product $A A^\dagger = I$; exact `complex128` verification confirmed `m=2,4: 0.758438, m=6: 0.992478`.)*

---

## Saved Code & JSON Artifacts

- Prior-Art Gate: [`PRIOR_ART.md`](../PRIOR_ART.md)
- Local Census Scripts: [`e1_mu3_census.py`](../scripts/e1_mu3_census.py), [`e1b_hunt_above_34.py`](../scripts/e1b_hunt_above_34.py), [`e1c_phase_and_nilpotent_hunt.py`](../scripts/e1c_phase_and_nilpotent_hunt.py), [`e1d_targeted_probes.py`](../scripts/e1d_targeted_probes.py), [`e1e_qutrit_symp_probe.py`](../scripts/e1e_qutrit_symp_probe.py), [`e2_p3m_separation.py`](../scripts/e2_p3m_separation.py), [`extract_3q_48_64.py`](../scripts/extract_3q_48_64.py)
- CUDA GPU Scripts & Sweep Summaries: [`cuda_gpu_p5_hunt.py`](../scripts/cuda_gpu_p5_hunt.py), [`cuda_gpu_final_probes.py`](../scripts/cuda_gpu_final_probes.py), [`t4_run_v2_summary.json`](gpu_sweeps/t4_run_v2_summary.json), [`t4_final_probes.json`](gpu_sweeps/t4_final_probes.json), [`u8_48_64_dissection.json`](gpu_sweeps/u8_48_64_dissection.json)
- Exact Census & Audit JSONs: [`e1_mu3_census.json`](e1_mu3_census.json), [`e2_p3m_separation.json`](e2_p3m_separation.json), [`audit_results.json`](audit_results.json)
