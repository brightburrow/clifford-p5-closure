/-
  SummitCores.lean
  Standalone Lean 4 (v4.33.1) universal algebraic theorems for BrightBurrow Labs'
  Clifford Hierarchy P^5 Closure v2.0.0 (Theorems 13-17).
  Author: BrightBurrow Labs
  Zero Mathlib. Pure Lean 4 kernel verification.

  Contents:
  1. Theorem 13 (World-2 Elimination, ALL primes p >= 2):
     - Universal Reed-Muller / Ore-DeMillo-Lipton-Schwartz-Zippel vs Lemma 1 domination;
     - Exact sharp thresholds tau_p^{W2} >= max(tau_p, Z_p(4)) and 1 - 2(1 - tau_p^{W2}) > Z_p(2)
       (including p = 5 quadratic radical dominance);
     - Exact finite-set fiber-averaging projection bound & slice-averaging Markov bound;
     - Universal quadratic-span evaluation at 0 (deg <= 2 vanishing on density > 3/4 -> F(0) in span);
     - M_r-normalizer, commutant, and W cap L_r psi_g-invariance;
     - Order-p scalar phase forcing & V_0-cancellation in B_{(0, a; 0)}.
  2. Theorem 14 (All-Prime GSC_p(n) Closure — Odd p >= 3 & Qubit p = 2):
     - Exact addition-chain degree recurrence D_iota(p) (exact values, addChainDeg(2^t) = 4^t,
       and universal two-sided bounds (p - 1)^2 <= D_iota(p) < 4 (p - 1)^2);
     - Universal inverse-free affine-permutation expansion (all p >= 2);
     - Universal inverse-Jacobian formula L_w^{-1} = L_{iota(w)} + Btilde_{iota(w)}(w, .)
       (all odd p >= 3 under Btilde_{iota(w)}(L_w x, Q_w x) = 0, and unconditionally for p >= 5);
     - Universal Z/p^2 Z Power-Lift Congruence (r + p*k)^p === r^p (mod p^2), t_p carry-drop,
       and universal Delta^{p+1} t_p === 0 (mod p^2) annihilation for ALL p >= 1;
     - Exact Z/8Z-Lift Weight Lemma (Lemma M1.1, p = 2): mod-8 binomial lift, weight drop on W^{(3)}_W,
       (W+1)-fold annihilation, 4g / 2g degree bounds, and 3-layer mod 2 -> mod 4 -> mod 8 bootstrap;
     - Nilpotent quartic-cancellation identity (Lemma G3, odd p >= 3): N_3^T H_1 N_2 = 0 and Q^T H_1 Q = 0.
  3. Theorem 15 (20-Line World-1 Collapse, ALL primes p >= 2):
     - Exact operator conjugation law & induced symplectic conjugation law + normality H_{a,h} <| G_2^{full};
     - Universal finite-group subgroup product cardinality |P|*|Q| = |P*Q|*|P cap Q|
       and normal p-subgroup closure;
     - Symplectic radical-fixed-point duality (im(S - I))^perp = ker(S - I), G-invariance of I_full,
       and isotropy of J_full = I_full cap I_full^perp (all characteristics including p = 2).
  4. Theorem 16 (Odd-Prime 99% P^5 Master Theorem, ALL odd primes p >= 3):
     - Exact budgets D_FO(p) = 178 + 178 D_iota(p), D_GSC(p), D_up(p) <= 3612;
     - Universal cleared-denominator domination eta_FO(p) < ((p - 1)/p) * eta_GSC(p),
       32 * eta_FO(p) < 2^{-D_up(p)}, and 1 - eta_FO(p) > tau_p^{W2} for ALL p >= 3;
     - Quantitative Theorem 3(b) fidelity inverse arithmetic (F_{C^(4)}(U) >= 1 - (8 C_4 / eta) eps).
  5. Theorem 17 (Qubit CS-Gate Check-A & 15-Line SC-V0 Closure, p = 2):
     - Exact F_2 transpose dot-product & affine Walsh-Hadamard phase law;
     - Full 2^r x 2^r operator proof of Adapted-Basis Pure-Cubic D C D^* = K(M_C, u_C) C (Lemma M2.1);
     - Exact mod-8 XOR linearization, second-difference identity, and T_0 T_1 CS_{01} hidden-CZ identity;
     - Exact qubit Pauli Z-shift multiplication phase & Exact a-Cancellation Identity over F_2 / Z/4Z.
-/

import AlgebraCores

namespace CliffordP5

-- ============================================================================
-- SECTION 1: THEOREM 13 — WORLD-2 ELIMINATION CORES (ALL PRIMES p >= 2)
-- ============================================================================

section Theorem13

/-- Exact numerator `p - (d mod (p - 1))` of `1 - Z_p(d)` for prime `p >= 2`. -/
def oneMinusZpNum (p d : Nat) : Nat := p - d % (p - 1)

/-- Exact denominator `p^(d / (p - 1) + 1)` of `1 - Z_p(d)` for prime `p >= 2`. -/
def oneMinusZpDen (p d : Nat) : Nat := p ^ (d / (p - 1) + 1)

private theorem le_two_pow_pred (n : Nat) (hn : 1 ≤ n) : n ≤ 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have hk : k' + 1 ≤ 2 ^ k' := ih (by omega)
      have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
      simp only [Nat.add_sub_cancel] at hk ⊢
      omega

private theorem le_two_pow_mul_sub (p b : Nat) (hp : 2 ≤ p) (hb : b < p - 1) :
    p ≤ 2 ^ b * (p - b) := by
  induction b with
  | zero => simp
  | succ k ih =>
    have hprev : p ≤ 2 ^ k * (p - k) := ih (by omega)
    have h2 : p - k ≤ 2 * (p - (k + 1)) := by omega
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    calc p ≤ 2 ^ k * (p - k) := hprev
      _ ≤ 2 ^ k * (2 * (p - (k + 1))) := Nat.mul_le_mul_left (2 ^ k) h2
      _ = 2 ^ (k + 1) * (p - (k + 1)) := by rw [hpow, Nat.mul_assoc]

/-- Theorem 13(0) (Universal Reed-Muller vs Lemma 1 Domination — ALL `p >= 2`, ALL `d`):
    Writing `d = a*(p - 1) + b` (`0 <= b < p - 1`),
      `Z_p(d) = 1 - (p - b) / p^(a + 1) <= 1 - 2^{-d}`,
    i.e., `p^(a + 1) <= 2^d * (p - b)` in exact `Nat` arithmetic. -/
theorem thm13_reed_muller_beats_lemma1 (p d : Nat) (hp : 2 ≤ p) :
    oneMinusZpDen p d ≤ 2 ^ d * oneMinusZpNum p d := by
  simp only [oneMinusZpDen, oneMinusZpNum]
  let a := d / (p - 1)
  let b := d % (p - 1)
  have hdiv : d = (p - 1) * a + b := (Nat.div_add_mod d (p - 1)).symm
  have hb : b < p - 1 := Nat.mod_lt d (by omega)
  have hp_le : p ≤ 2 ^ (p - 1) := le_two_pow_pred p (by omega)
  have hpa : p ^ a ≤ (2 ^ (p - 1)) ^ a := Nat.pow_le_pow_left hp_le a
  have hpb : p ≤ 2 ^ b * (p - b) := le_two_pow_mul_sub p b hp hb
  calc p ^ (a + 1)
      = p ^ a * p := Nat.pow_succ p a
    _ ≤ (2 ^ (p - 1)) ^ a * (2 ^ b * (p - b)) := Nat.mul_le_mul hpa hpb
    _ = ((2 ^ (p - 1)) ^ a * 2 ^ b) * (p - b) := (Nat.mul_assoc _ _ _).symm
    _ = 2 ^ ((p - 1) * a + b) * (p - b) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ = 2 ^ d * (p - b) := by rw [← hdiv]

/-- Exact sharp World-2 elimination threshold numerator `tau_p^{W2}` (`p = 2, 3, 5, p >= 7`). -/
def tauW2Num (p : Nat) : Nat :=
  if p = 2 then 15 else if p = 3 then 8 else if p = 5 then 4 else 3

/-- Exact sharp World-2 elimination threshold denominator `tau_p^{W2}` (`p = 2, 3, 5, p >= 7`). -/
def tauW2Den (p : Nat) : Nat :=
  if p = 2 then 16 else if p = 3 then 9 else if p = 5 then 5 else 4

/-- Exact `Z_p(2)` numerator (`3/4` for `p = 2`; `2/p` for `p >= 3`). -/
def zp2Num (p : Nat) : Nat := if p = 2 then 3 else 2

/-- Exact `Z_p(2)` denominator (`3/4` for `p = 2`; `2/p` for `p >= 3`). -/
def zp2Den (p : Nat) : Nat := if p = 2 then 4 else p

/-- Exact `Z_p(4)` numerator (`15/16` for `p = 2`, `8/9` for `p = 3`, `4/5` for `p = 5`, `4/p` for `p >= 7`). -/
def zp4Num (p : Nat) : Nat :=
  if p = 2 then 15 else if p = 3 then 8 else 4

/-- Exact `Z_p(4)` denominator. -/
def zp4Den (p : Nat) : Nat :=
  if p = 2 then 16 else if p = 3 then 9 else p

/-- Theorem 13(1) (Exact Sharp World-2 Threshold Inequalities — ALL primes `p >= 2`):
    For `p = 2`, `p = 3`, `p = 5`, and ALL `p >= 7`:
    1. `tau_p^{W2} >= Z_p(4)` (exact cleared-denominator);
    2. `tau_p^{W2} <= 15/16` uniformly across all primes;
    3. `1 - 2 * (1 - tau_p^{W2}) = 2 * tau_p^{W2} - 1 > Z_p(2)` (cleared-denominator);
    4. At `p = 5`, `tau_5^{W2} = 4/5 > (11 + sqrt(17)) / 20 = tau_5` (`(4*4 - 11)^2 > 17`). -/
theorem thm13_sharp_threshold_domination (p : Nat) (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ 7 ≤ p) :
    zp4Num p * tauW2Den p ≤ tauW2Num p * zp4Den p ∧
    tauW2Num p * 16 ≤ 15 * tauW2Den p ∧
    zp2Num p * tauW2Den p < (2 * tauW2Num p - tauW2Den p) * zp2Den p ∧
    (4 * 4 - 11) ^ 2 > 17 := by
  rcases hp with rfl | rfl | rfl | hge7
  · refine ⟨by decide, by decide, by decide, by decide⟩
  · refine ⟨by decide, by decide, by decide, by decide⟩
  · refine ⟨by decide, by decide, by decide, by decide⟩
  · have h2 : p ≠ 2 := by omega
    have h3 : p ≠ 3 := by omega
    have h5 : p ≠ 5 := by omega
    simp only [tauW2Num, tauW2Den, zp2Num, zp2Den, zp4Num, zp4Den, h2, h3, h5, ↓reduceIte]
    omega

/-- Finite sum of `Nat` values over `Fin M`. -/
def sumNatFin : {M : Nat} → (Fin M → Nat) → Nat
  | 0, _ => 0
  | M + 1, f => sumNatFin (fun i : Fin M => f i.castSucc) + f (Fin.last M)

theorem sumNatFin_congr {M : Nat} {f g : Fin M → Nat} (h : ∀ i, f i = g i) :
    sumNatFin f = sumNatFin g := by
  induction M with
  | zero => rfl
  | succ M ih => simp only [sumNatFin, ih (fun i => h i.castSucc), h (Fin.last M)]

theorem sumNatFin_add {M : Nat} (f g : Fin M → Nat) :
    sumNatFin (fun i => f i + g i) = sumNatFin f + sumNatFin g := by
  induction M with
  | zero => rfl
  | succ M ih => simp only [sumNatFin, ih]; omega

theorem sumNatFin_comm {M N : Nat} (f : Fin M → Fin N → Nat) :
    sumNatFin (fun i => sumNatFin (fun j => f i j)) =
      sumNatFin (fun j => sumNatFin (fun i => f i j)) := by
  induction M with
  | zero =>
    simp only [sumNatFin]
    induction N with
    | zero => rfl
    | succ N ihN =>
      simp only [sumNatFin, Nat.add_zero]
      exact ihN (fun i j => f i j.castSucc)
  | succ M ih =>
    simp only [sumNatFin]
    rw [ih (fun i j => f i.castSucc j), ← sumNatFin_add]

theorem sumNatFin_bool_eq_countFin {M : Nat} (P : Fin M → Bool) :
    sumNatFin (fun i => if P i then 1 else 0) = countFin P := by
  induction M with
  | zero => rfl
  | succ M ih => simp only [sumNatFin, countFin, ih]

theorem sumNatFin_ite_const {M : Nat} (P : Fin M → Bool) (c : Nat) :
    sumNatFin (fun i => if P i then c else 0) = countFin P * c := by
  induction M with
  | zero => simp [sumNatFin, countFin]
  | succ M ih =>
    simp only [sumNatFin, countFin, ih]
    cases P (Fin.last M) <;> simp [Nat.add_mul]

/-- Total count of pairs `(a, b) : Fin M × Fin N` with `S a b = true`. -/
def countProd {M N : Nat} (S : Fin M → Fin N → Bool) : Nat :=
  sumNatFin (fun a => countFin (fun b => S a b))

/-- Constructive projection predicate `proj(S) = {a : Fin M | exists b, S a b = true}`. -/
def projPred {M N : Nat} (S : Fin M → Fin N → Bool) : Fin M → Bool :=
  fun a => decide (0 < countFin (fun b => S a b))

private theorem countFin_single_pos {N : Nat} (b : Fin N) :
    1 ≤ countFin (fun y : Fin N => decide (y = b)) := by
  induction N with
  | zero => exact Fin.elim0 b
  | succ N ih =>
    simp only [countFin]
    by_cases hlast : b = Fin.last N
    · subst hlast; simp
    · have hlt : b.val < N := by
        have := b.isLt; have hne : b.val ≠ N := fun h => hlast (Fin.ext h); omega
      let b' : Fin N := ⟨b.val, hlt⟩
      have hceq : countFin (fun y : Fin N => decide (y.castSucc = b)) =
                  countFin (fun y : Fin N => decide (y = b')) := by
        apply countFin_congr; intro y
        by_cases hy : y = b'
        · subst hy; have : b'.castSucc = b := Fin.ext rfl; simp [this]
        · have hne : y.castSucc ≠ b := fun h => hy (Fin.ext (by simpa [b'] using congrArg Fin.val h))
          simp [hy, hne]
      rw [hceq]
      have := ih b'
      omega

/-- Exact characterization of `projPred S a = true`. -/
theorem projPred_iff_exists {M N : Nat} (S : Fin M → Fin N → Bool) (a : Fin M) :
    projPred S a = true ↔ ∃ b : Fin N, S a b = true := by
  simp only [projPred, decide_eq_true_eq]
  constructor
  · exact exists_of_countFin_pos
  · intro ⟨b, hb⟩
    have hmono : countFin (fun y : Fin N => decide (y = b)) ≤ countFin (fun y => S a y) := by
      apply countFin_mono; intro y hy
      simp only [decide_eq_true_eq] at hy
      subst hy; exact hb
    have h1 := countFin_single_pos b
    omega

/-- Theorem 13(2) (Exact Finite-Set Fiber-Averaging Projection Bound — ALL `M, N`):
    For any subset `S ⊆ Fin M × Fin N`, `|S| <= |proj(S)| * N`,
    proving `|S_X(D_x)| / p^r >= |D_x| / p^{2n}` (Theorem W2 Steps 2 & 3). -/
theorem thm13_fiber_projection_bound {M N : Nat} (S : Fin M → Fin N → Bool) :
    countProd S ≤ countFin (projPred S) * N := by
  unfold countProd
  induction M with
  | zero => simp [sumNatFin, countFin]
  | succ M ih =>
    simp only [sumNatFin, countFin]
    have hih := ih (fun a b => S a.castSucc b)
    have hproj : projPred (fun a : Fin M => S a.castSucc) = fun a : Fin M => projPred S a.castSucc := rfl
    rw [hproj] at hih
    cases hp : projPred S (Fin.last M)
    · have hzero : countFin (fun b => S (Fin.last M) b) = 0 := by
        simp only [projPred, decide_eq_false_iff_not] at hp
        omega
      rw [hzero, Nat.add_zero]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact hih
    · simp only [↓reduceIte, Nat.add_mul, Nat.one_mul]
      have hle : countFin (fun b => S (Fin.last M) b) ≤ N := countFin_le _
      omega

/-- Predicate selecting full slices `a : Fin M` where `S a b = true` for all `b : Fin N`. -/
def fullSlicePred {M N : Nat} (S : Fin M → Fin N → Bool) : Fin M → Bool :=
  fun a => decide (countFin (fun b => S a b) = N)

/-- Theorem 13(3) (Exact Finite-Set Slice-Averaging Markov Bound — Cor. W2.1 & Thm. 16 Step 1):
    If every non-full slice `a` of `S ⊆ Fin M × Fin N` has size at most `k <= N`, then
      `(M - |Full(S)|) * (N - k) <= M * N - |S|`.
    Setting `k = N / p` gives Cor. W2.1 (`1 - |G_full|/p^r <= (p/(p-1)) * eta`);
    setting `k = N - N / 32` gives Thm. 16 Step 1 (`1 - |G|/p^r <= 32 * eta`). -/
theorem thm13_markov_full_slice_bound {M N k : Nat} (S : Fin M → Fin N → Bool)
    (hk : k ≤ N)
    (hgap : ∀ a : Fin M, countFin (fun b => S a b) ≠ N → countFin (fun b => S a b) ≤ k) :
    (M - countFin (fullSlicePred S)) * (N - k) ≤ M * N - countProd S := by
  have hmain : countProd S + (M - countFin (fullSlicePred S)) * (N - k) ≤ M * N := by
    unfold countProd
    induction M with
    | zero => simp [sumNatFin, countFin]
    | succ M ih =>
      simp only [sumNatFin, countFin]
      have hsub_le : countFin (fun a : Fin M => fullSlicePred S a.castSucc) ≤ M := countFin_le _
      have hih := ih (fun a b => S a.castSucc b) (fun a => hgap a.castSucc)
      have hfc : fullSlicePred (fun a : Fin M => S a.castSucc) = fun a : Fin M => fullSlicePred S a.castSucc := rfl
      rw [hfc] at hih
      cases hlast : fullSlicePred S (Fin.last M)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hne : countFin (fun b => S (Fin.last M) b) ≠ N := by
          simp only [fullSlicePred, decide_eq_false_iff_not] at hlast; exact hlast
        have hlek : countFin (fun b => S (Fin.last M) b) ≤ k := hgap (Fin.last M) hne
        have hdiff : M + 1 - countFin (fun a : Fin M => fullSlicePred S a.castSucc) =
                     (M - countFin (fun a : Fin M => fullSlicePred S a.castSucc)) + 1 := by omega
        rw [hdiff, Nat.add_mul, Nat.one_mul, Nat.succ_mul]
        omega
      · simp only [↓reduceIte]
        have heq : countFin (fun b => S (Fin.last M) b) = N := by
          simp only [fullSlicePred, decide_eq_true_eq] at hlast; exact hlast
        have hdiff : M + 1 - (countFin (fun a : Fin M => fullSlicePred S a.castSucc) + 1) =
                     M - countFin (fun a : Fin M => fullSlicePred S a.castSucc) := by omega
        rw [hdiff, heq, Nat.succ_mul]
        omega
  omega

/-- Theorem 13(4) (Universal Quadratic-Span Evaluation at 0 — Theorem W2 Step 3):
    On ANY finite abelian group `G` of order `N` and ANY abelian group `H` (`[DecidableEq H]`),
    if `q(w) = lam(F(w))` has discrete-derivative degree `<= 2` (`HasDerivDegree G 2 q`),
    vanishes on `W` (`W w = true -> q w = 0`), and `|W| / N > 3/4` (`4 * (N - |W|) < N`),
    then `q(x) = 0` for ALL `x`, and in particular `lam(F(0)) = 0`.
    Contrapositively, no linear functional separates `F_b(0)` from `span{F_b(w) : w ∈ W_x}`,
    forcing `F_b(0) ∈ U_b` and hence `Z^b ⊗ I_m ∈ R_x`. -/
theorem thm13_quadratic_span_eval_zero {N : Nat} {V H : Type u} [AbGroup H] [DecidableEq H]
    (G : FinAbGroup N) (W : Fin N → Bool) (F : Fin N → V) (lam : V → H)
    (hdeg : HasDerivDegree G 2 (fun w => lam (F w)))
    (hvan : ∀ w : Fin N, W w = true → lam (F w) = AbGroup.hzero)
    (hdense : 4 * (N - countFin W) < N) :
    (∀ x : Fin N, lam (F x) = AbGroup.hzero) ∧ lam (F G.gzero) = AbGroup.hzero := by
  have hall : ∀ x : Fin N, lam (F x) = AbGroup.hzero := by
    intro x
    by_cases hx : lam (F x) = AbGroup.hzero
    · exact hx
    · exfalso
      have hnz := lemma7_3_discrete_deriv_zero_set_bound G 2 (fun w => lam (F w)) hdeg ⟨x, hx⟩
      have hmono : countNonZero (fun w => lam (F w)) ≤ countFin (fun w => !W w) := by
        apply countFin_mono; intro w hw
        simp only [decide_eq_true_eq] at hw
        cases hWw : W w
        · rfl
        · exact absurd (hvan w hWw) hw
      have hcomp : countFin (fun w => !W w) = N - countFin W := by
        have := countFin_add_not W; omega
      have hpow : 2 ^ 2 = 4 := rfl
      rw [hpow] at hnz
      rw [hcomp] at hmono
      have : 4 * countNonZero (fun w => lam (F w)) ≤ 4 * (N - countFin W) :=
        Nat.mul_le_mul_left 4 hmono
      omega
  exact ⟨hall, hall G.gzero⟩

/-- Theorem 13(5) (`M_r`-Normalizer, Commutant, and `W ∩ L_r` `ψ_g`-Invariance — Thm. W2 Step 4):
    Over ANY `StarScalarMonoid K A`:
    1. If unitary `V` normalizes `Mr` (`∀ X, Mr X ↔ Mr (V* X V)`), then `V` normalizes the
       commutant `Mr' = {Y | ∀ X, Mr X → Y X = X Y}`.
    2. If `Mr` is invariant under unit-scalar scaling, both `V` and `W_g` normalize `Mr`,
       and `W_g* (V* W_w V) W_g = θ • (V* W_{ψ_g w} V)` with unit scalar `θ`, then
       `w ∈ W ∩ L_r → ψ_g w ∈ W ∩ L_r`. -/
theorem thm13_Mr_normalizer_and_commutant_invariance {K : Type u} {A : Type v} {I : Type w}
    (M : StarScalarMonoid K A)
    (Mr : A → Prop) (V : A)
    (hVR : M.amul V (M.astar V) = M.aone)
    (hV_norm : ∀ X, Mr X ↔ Mr (M.amul (M.amul (M.astar V) X) V)) :
    (∀ Y, (∀ X, Mr X → M.amul Y X = M.amul X Y) →
          ∀ X, Mr X → M.amul (conjBy M V Y) X = M.amul X (conjBy M V Y)) ∧
    (∀ (Wset Lr : I → Prop) (Wop : I → A) (Wg : A) (psi : I → I) (θ : K),
      (∀ α X, M.kmul (M.kstar α) α = M.kone → (Mr (M.asmul α X) ↔ Mr X)) →
      (∀ X, Mr X → Mr (M.amul (M.amul (M.astar Wg) X) Wg)) →
      (∀ i, Lr i ↔ Mr (Wop i)) →
      (∀ i, Wset i → Wset (psi i)) →
      M.kmul (M.kstar θ) θ = M.kone →
      (∀ i, M.amul (M.amul (M.astar Wg) (M.amul (M.amul (M.astar V) (Wop i)) V)) Wg =
            M.asmul θ (M.amul (M.amul (M.astar V) (Wop (psi i))) V)) →
      ∀ i, (Wset i ∧ Lr i) → (Wset (psi i) ∧ Lr (psi i))) := by
  constructor
  · intro Y hY X hX
    have hX' : Mr (M.amul (M.amul (M.astar V) X) V) := (hV_norm X).mp hX
    have hcomm := hY _ hX'
    simp only [conjBy]
    calc M.amul (M.amul (M.amul V Y) (M.astar V)) X
        = M.amul (M.amul (M.amul (M.amul V Y) (M.astar V)) X) (M.amul V (M.astar V)) := by
            rw [hVR, M.amul_aone]
      _ = M.amul (M.amul V (M.amul Y (M.amul (M.amul (M.astar V) X) V))) (M.astar V) := by
            simp only [M.amul_assoc]
      _ = M.amul (M.amul V (M.amul (M.amul (M.amul (M.astar V) X) V) Y)) (M.astar V) := by
            rw [hcomm]
      _ = M.amul (M.amul (M.amul V (M.astar V)) X) (M.amul (M.amul V Y) (M.astar V)) := by
            simp only [M.amul_assoc]
      _ = M.amul X (M.amul (M.amul V Y) (M.astar V)) := by
            rw [hVR, M.aone_mul]
  · intro Wset Lr Wop Wg psi θ hMr_sc hWg_norm hLr_iff hW_inv hθ hequiv i ⟨hWi, hLi⟩
    refine ⟨hW_inv i hWi, (hLr_iff (psi i)).mpr ?_⟩
    have h1 : Mr (M.amul (M.amul (M.astar V) (Wop i)) V) :=
      (hV_norm (Wop i)).mp ((hLr_iff i).mp hLi)
    have h2 : Mr (M.amul (M.amul (M.astar Wg) (M.amul (M.amul (M.astar V) (Wop i)) V)) Wg) :=
      hWg_norm _ h1
    rw [hequiv i] at h2
    have h3 : Mr (M.amul (M.amul (M.astar V) (Wop (psi i))) V) := (hMr_sc θ _ hθ).mp h2
    exact (hV_norm (Wop (psi i))).mpr h3

/-- Multiplicative `n`-th power in a `StarScalarMonoid`. -/
def monoidPow {K : Type u} {A : Type v} (M : StarScalarMonoid K A) : Nat → A → A
  | 0, _ => M.aone
  | n + 1, X => M.amul (monoidPow M n X) X

/-- Scalar `n`-th power in a `StarScalarMonoid`. -/
def scalarPow {K : Type u} {A : Type v} (M : StarScalarMonoid K A) : Nat → K → K
  | 0, _ => M.kone
  | n + 1, α => M.kmul (scalarPow M n α) α

private theorem monoidPow_asmul {K : Type u} {A : Type v} (M : StarScalarMonoid K A)
    (p : Nat) (α : K) (W : A) :
    monoidPow M p (M.asmul α W) = M.asmul (scalarPow M p α) (monoidPow M p W) := by
  induction p with
  | zero => exact (M.asmul_one M.aone).symm
  | succ p ih =>
    simp only [monoidPow, scalarPow, ih, M.asmul_mul, M.amul_asmul, M.asmul_smul]

/-- Theorem 13(6) (Order-`p` Scalar Phase Forcing & `V_0`-Independence — Thm. W2 Steps 4 & 5):
    Over ANY `StarScalarMonoid K A`:
    1. If `W^p = 1` and `(θ • W)^p = 1` (with faithful scalar action `c • 1 = 1 -> c = 1`),
       then `θ^p = 1` (forcing `θ_1(u) = ω_p^{f(u)}` uniformly across `p = 2` and odd `p >= 3`);
    2. If `V_u = K_u V_0` with unitary `V_0`, then `V_{u'} V_u^* = K_{u'} K_u^*`
       (`V_0` cancels identically in `B_{(0, a; 0)}`). -/
theorem thm13_order_p_scalar_phase_forcing_and_V0_cancel {K : Type u} {A : Type v}
    (M : StarScalarMonoid K A) :
    (∀ (p : Nat) (θ : K) (W : A),
      (∀ c : K, M.asmul c M.aone = M.aone → c = M.kone) →
      monoidPow M p W = M.aone →
      monoidPow M p (M.asmul θ W) = M.aone →
      scalarPow M p θ = M.kone) ∧
    (∀ (K1 K2 V0 : A),
      M.amul V0 (M.astar V0) = M.aone →
      M.amul (M.amul K1 V0) (M.astar (M.amul K2 V0)) = M.amul K1 (M.astar K2)) := by
  constructor
  · intro p θ W hfaith hWp hθWp
    rw [monoidPow_asmul, hWp] at hθWp
    exact hfaith (scalarPow M p θ) hθWp
  · intro K1 K2 V0 hV0R
    rw [M.astar_mul, M.amul_assoc, ← M.amul_assoc V0 (M.astar V0), hV0R, M.aone_mul]

end Theorem13

-- ============================================================================
-- SECTION 2: THEOREM 14 — ALL-PRIME GSC_p(n) CLOSURE (ODD p >= 3 & QUBIT p = 2)
-- ============================================================================

section Theorem14

/-- Structural minimum over `1 <= a <= m` of `2 * (f a + f (k - a))`. -/
def addChainMin (f : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 2 * (f 1 + f (k - 1))
  | a + 2 => Nat.min (addChainMin f k (a + 1)) (2 * (f (a + 2) + f (k - (a + 2))))

/-- Structurally recursive dynamic-programming table for the optimal addition-chain degree `d_k`. -/
def chainTable : Nat → (Nat → Nat)
  | 0 => fun _ => 0
  | 1 => fun m => if m = 1 then 1 else 0
  | n + 2 =>
      let prev := chainTable (n + 1)
      let val := addChainMin prev (n + 2) ((n + 2) / 2)
      fun m => if m = n + 2 then val else prev m

/-- Optimal addition-chain degree `d_k` for `k`-fold composition of a biquadratic law:
    `d_1 = 1`, `d_k = min_{1 <= a <= k/2} 2*(d_a + d_{k-a})`. -/
def addChainDeg (k : Nat) : Nat := chainTable k k

/-- Universal polynomial degree bound `D_iota(p) := d_{p-1}` of group inversion
    `iota(w) = (p - 1) ._\oplus w` (Lemma G1(1)). -/
def D_iota (p : Nat) : Nat := addChainDeg (p - 1)

private theorem chainTable_eq (n m : Nat) (hle : m ≤ n) :
    chainTable n m = addChainDeg m := by
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ n ih =>
    cases n with
    | zero =>
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> rfl
    | succ n' =>
      by_cases heq : m = n' + 2
      · subst heq; rfl
      · simp only [chainTable, heq, ↓reduceIte]
        exact ih m (by omega)

private theorem addChainMin_le (f : Nat → Nat) (k m a : Nat) (ha1 : 1 ≤ a) (ham : a ≤ m) :
    addChainMin f k m ≤ 2 * (f a + f (k - a)) := by
  induction m with
  | zero => omega
  | succ m' ih =>
    cases m' with
    | zero =>
      have ha : a = 1 := by omega
      subst ha; exact Nat.le_refl _
    | succ m'' =>
      simp only [addChainMin]
      by_cases heq : a = m'' + 2
      · subst heq; exact Nat.min_le_right _ _
      · exact Nat.le_trans (Nat.min_le_left _ _) (ih (by omega))

private theorem addChainMin_ge (f : Nat → Nat) (k m B : Nat) (hm : 1 ≤ m)
    (h : ∀ a, 1 ≤ a → a ≤ m → B ≤ 2 * (f a + f (k - a))) :
    B ≤ addChainMin f k m := by
  induction m with
  | zero => omega
  | succ m' ih =>
    cases m' with
    | zero =>
      simp only [addChainMin]
      exact h 1 (Nat.le_refl 1) (Nat.le_refl 1)
    | succ m'' =>
      simp only [addChainMin]
      exact Nat.le_min.mpr ⟨ih (by omega) (fun a h1 h2 => h a h1 (by omega)),
                            h (m'' + 2) (by omega) (Nat.le_refl _)⟩

private theorem addChainDeg_le_split (k a : Nat) (hk : 2 ≤ k) (ha1 : 1 ≤ a) (ha2 : a ≤ k / 2) :
    addChainDeg k ≤ 2 * (addChainDeg a + addChainDeg (k - a)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hdef : addChainDeg (n + 2) = addChainMin (chainTable (n + 1)) (n + 2) ((n + 2) / 2) := by
    simp only [addChainDeg, chainTable, ↓reduceIte]
  rw [hdef]
  have h1 := addChainMin_le (chainTable (n + 1)) (n + 2) ((n + 2) / 2) a ha1 ha2
  rw [chainTable_eq (n + 1) a (by omega), chainTable_eq (n + 1) (n + 2 - a) (by omega)] at h1
  exact h1

private theorem addChainDeg_ge_sq (k : Nat) (hk : 1 ≤ k) : k * k ≤ addChainDeg k := by
  suffices ∀ n m, 1 ≤ m → m ≤ n → m * m ≤ addChainDeg m from this k k hk (Nat.le_refl k)
  intro n
  induction n with
  | zero => intro m h1 h2; omega
  | succ n ih =>
    intro m hm1 hmn
    by_cases hm_eq : m = n + 1
    · subst hm_eq
      cases n with
      | zero => decide
      | succ n' =>
        have hdef : addChainDeg (n' + 2) = addChainMin (chainTable (n' + 1)) (n' + 2) ((n' + 2) / 2) := by
          simp only [addChainDeg, chainTable, ↓reduceIte]
        rw [hdef]
        apply addChainMin_ge _ _ _ _ (by omega)
        intro a ha1 ha2
        rw [chainTable_eq (n' + 1) a (by omega), chainTable_eq (n' + 1) (n' + 2 - a) (by omega)]
        have hia := ih a ha1 (by omega)
        have hib := ih (n' + 2 - a) (by omega) (by omega)
        have hcs : (n' + 2) * (n' + 2) ≤ 2 * (a * a + (n' + 2 - a) * (n' + 2 - a)) := by
          have hba : a ≤ n' + 2 - a := by omega
          have hsub1 : ((n' + 2 - a : Nat) : Int) = ((n' + 2 : Nat) : Int) - (a : Int) :=
            Int.ofNat_sub (by omega)
          have hsub2 : ((n' + 2 - a - a : Nat) : Int) = ((n' + 2 - a : Nat) : Int) - (a : Int) :=
            Int.ofNat_sub hba
          have h2 : (((n' + 2 - a - a) * (n' + 2 - a - a) : Nat) : Int) +
                    (((n' + 2) * (n' + 2) : Nat) : Int) =
                    2 * (((a * a : Nat) : Int) + (((n' + 2 - a) * (n' + 2 - a) : Nat) : Int)) := by
            push_cast [hsub2, hsub1]
            grind
          omega
        have hnorm : (n' + 1 + 1) * (n' + 1 + 1) = (n' + 2) * (n' + 2) := rfl
        rw [hnorm]
        omega
    · exact ih m hm1 (by omega)

private theorem addChainDeg_le_pow4 (t : Nat) :
    ∀ k, 1 ≤ k → k ≤ 2 ^ t → addChainDeg k ≤ 4 ^ t := by
  induction t with
  | zero =>
    intro k h1 h2
    have hk : k = 1 := by simp at h2; omega
    subst hk; decide
  | succ t ih =>
    intro k h1 h2
    by_cases hle : k ≤ 2 ^ t
    · have hprev := ih k h1 hle
      have h4 : 4 ^ t ≤ 4 ^ (t + 1) := by rw [Nat.pow_succ]; omega
      omega
    · have h2t_pos : 1 ≤ 2 ^ t := Nat.two_pow_pos t
      have hk2 : 2 ≤ k := by omega
      let a := k / 2
      have ha1 : 1 ≤ a := by omega
      have ha2 : a ≤ k / 2 := Nat.le_refl _
      have ha_le : a ≤ 2 ^ t := by rw [Nat.pow_succ] at h2; omega
      have hb1 : 1 ≤ k - a := by omega
      have hb_le : k - a ≤ 2 ^ t := by rw [Nat.pow_succ] at h2; omega
      have hsp := addChainDeg_le_split k a hk2 ha1 ha2
      have hia := ih a ha1 ha_le
      have hib := ih (k - a) hb1 hb_le
      have h4 : 4 ^ (t + 1) = 4 ^ t * 4 := Nat.pow_succ 4 t
      omega

private theorem exists_pow2_sandwich (k : Nat) (hk : 1 ≤ k) :
    ∃ t : Nat, k ≤ 2 ^ t ∧ (t = 0 ∨ 2 ^ (t - 1) < k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact ⟨0, by decide, Or.inl rfl⟩
    | succ k' =>
      obtain ⟨t, hle, hlow⟩ := ih (by omega)
      by_cases hfit : k' + 2 ≤ 2 ^ t
      · refine ⟨t, hfit, ?_⟩
        rcases hlow with rfl | hgt
        · simp at hfit
        · exact Or.inr (by omega)
      · refine ⟨t + 1, ?_, Or.inr ?_⟩
        · rw [Nat.pow_succ]; omega
        · simp only [Nat.add_sub_cancel]; omega

private theorem two_pow_sq_eq_four_pow (t : Nat) : 2 ^ t * 2 ^ t = 4 ^ t := by
  induction t with
  | zero => rfl
  | succ t' ih =>
    rw [Nat.pow_succ 2, Nat.pow_succ 4]
    calc (2 ^ t' * 2) * (2 ^ t' * 2)
        = (2 ^ t' * 2 ^ t') * 4 := by grind
      _ = 4 ^ t' * 4 := by rw [ih]

/-- Theorem 14(1a) (Exact Addition-Chain Degree Values & Power-of-2 Identity — Lemma G1(1)):
    Exact values `D_iota(2)=1, D_iota(3)=4, D_iota(5)=16, D_iota(7)=40, D_iota(11)=112,
    D_iota(13)=160, D_iota(17)=256` and exact identity `addChainDeg (2^t) = 4^t` for ALL `t`. -/
theorem thm14_addChainDeg_exact_values (t : Nat) :
    (D_iota 2 = 1 ∧ D_iota 3 = 4 ∧ D_iota 5 = 16 ∧ D_iota 7 = 40 ∧
     D_iota 11 = 112 ∧ D_iota 13 = 160 ∧ D_iota 17 = 256) ∧
    addChainDeg (2 ^ t) = 4 ^ t := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hpos : 1 ≤ 2 ^ t := Nat.two_pow_pos t
    have hge := addChainDeg_ge_sq (2 ^ t) hpos
    have hle := addChainDeg_le_pow4 t (2 ^ t) hpos (Nat.le_refl _)
    have hsq := two_pow_sq_eq_four_pow t
    omega

/-- Theorem 14(1b) (Universal Two-Sided Sandwich for `D_iota(p)` — Lemma G1(1), ALL `p >= 2`):
    For EVERY `p >= 2`,
      `(p - 1)^2 <= D_iota(p) < 4 * (p - 1)^2`. -/
theorem thm14_addChainDeg_universal_bounds (p : Nat) (hp : 2 ≤ p) :
    (p - 1) ^ 2 ≤ D_iota p ∧ D_iota p < 4 * (p - 1) ^ 2 := by
  unfold D_iota
  let k := p - 1
  have hk : 1 ≤ k := by omega
  have hsq : k ^ 2 = k * k := by rw [Nat.pow_succ, Nat.pow_one]
  change k ^ 2 ≤ addChainDeg k ∧ addChainDeg k < 4 * k ^ 2
  rw [hsq]
  constructor
  · exact addChainDeg_ge_sq k hk
  · obtain ⟨t, hle, hlow⟩ := exists_pow2_sandwich k hk
    have hup := addChainDeg_le_pow4 t k hk hle
    rcases hlow with rfl | hgt
    · have hk1 : k = 1 := by simp at hle; omega
      rw [hk1]; decide
    · have ht_pos : 1 ≤ t := by
        cases t with
        | zero => simp at hgt; omega
        | succ _ => omega
      have h2t_lt : 2 ^ t < 2 * k := by
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at hgt
        rw [Nat.pow_succ]; omega
      have h4_eq : 4 ^ t = 2 ^ t * 2 ^ t := (two_pow_sq_eq_four_pow t).symm
      have hlt_sq : 2 ^ t * 2 ^ t < (2 * k) * (2 * k) :=
        Nat.mul_lt_mul_of_lt_of_lt h2t_lt h2t_lt
      have h4k : (2 * k) * (2 * k) = 4 * (k * k) := by grind
      omega

section BiquadraticInversion
variable {V : Type u} [AbGroup V]
open AbGroup

private theorem ab_add_zero (a : V) : hadd a hzero = a := by rw [add_comm, zero_add]
private theorem ab_add_right_neg (a : V) : hadd a (hneg a) = hzero := by rw [add_comm, add_left_neg]
private theorem ab_add_swap4 (a b c d : V) :
    hadd (hadd a b) (hadd c d) = hadd (hadd a c) (hadd b d) := by
  rw [add_assoc a b, ← add_assoc b c, add_comm b c, add_assoc c b, ← add_assoc a c]

private theorem ab_neg_add (a b : V) : hneg (hadd a b) = hadd (hneg a) (hneg b) := by
  have h : hadd (hadd a b) (hadd (hneg a) (hneg b)) = hzero := by
    rw [ab_add_swap4, ab_add_right_neg, ab_add_right_neg, zero_add]
  have h1 := congrArg (hadd (hneg (hadd a b))) h
  rw [← add_assoc, add_left_neg, zero_add, ab_add_zero] at h1
  exact h1.symm

private theorem ab_neg_neg (a : V) : hneg (hneg a) = a := by
  have h := congrArg (hadd (hneg (hneg a))) (add_left_neg a)
  rw [← add_assoc, add_left_neg, zero_add, ab_add_zero] at h
  exact h.symm

/-- Theorem 14(2) (Universal Inverse-Free Affine-Permutation Expansion — Lemma G1(2), ALL `p >= 2`):
    For any globally biquadratic law `Φ(x, w) = w + L_w(x) + Q_w(x)` with polarization
    `Btilde_w(u, v) = Q_w(u + v) - Q_w(u) - Q_w(v)` and inverse `Φ(Φ(y, ι(w)), w) = y`,
    we have the exact inverse-free expansion (valid in EVERY characteristic including `p = 2`):
      `Φ(Φ(y, ι(w)) + d, w) = y + (L_w d + Q_w d + Btilde_w(ι(w), d)) + Btilde_w(L_{ι(w)} y, d) + Btilde_w(Q_{ι(w)} y, d)`. -/
theorem thm14_biquadratic_affine_perm_expansion
    (Φ : V → V → V) (L : V → V → V) (Q : V → V → V) (Btilde : V → V → V → V) (iota : V → V)
    (hΦ : ∀ x w, Φ x w = hadd (hadd w (L w x)) (Q w x))
    (hL_add : ∀ w u v, L w (hadd u v) = hadd (L w u) (L w v))
    (hQ_pol : ∀ w u v, Q w (hadd u v) = hadd (hadd (Q w u) (Q w v)) (Btilde w u v))
    (hB_addL : ∀ w u1 u2 v, Btilde w (hadd u1 u2) v = hadd (Btilde w u1 v) (Btilde w u2 v))
    (hinv : ∀ y w, Φ (Φ y (iota w)) w = y)
    (y d w : V) :
    Φ (hadd (Φ y (iota w)) d) w =
      hadd (hadd (hadd y (hadd (hadd (L w d) (Q w d)) (Btilde w (iota w) d)))
                 (Btilde w (L (iota w) y) d))
           (Btilde w (Q (iota w) y) d) := by
  have hshift : ∀ z, Φ (hadd z d) w = hadd (hadd (hadd (Φ z w) (L w d)) (Q w d)) (Btilde w z d) := by
    intro z
    rw [hΦ (hadd z d) w, hΦ z w, hL_add, hQ_pol]
    calc hadd (hadd w (hadd (L w z) (L w d))) (hadd (hadd (Q w z) (Q w d)) (Btilde w z d))
        = hadd (hadd (hadd w (L w z)) (L w d)) (hadd (hadd (Q w z) (Q w d)) (Btilde w z d)) := by
            rw [← add_assoc w (L w z) (L w d)]
      _ = hadd (hadd (hadd w (L w z)) (hadd (Q w z) (Q w d))) (hadd (L w d) (Btilde w z d)) := by
            rw [ab_add_swap4]
      _ = hadd (hadd (hadd (hadd w (L w z)) (Q w z)) (Q w d)) (hadd (L w d) (Btilde w z d)) := by
            rw [← add_assoc (hadd w (L w z)) (Q w z) (Q w d)]
      _ = hadd (hadd (hadd (hadd w (L w z)) (Q w z)) (L w d)) (hadd (Q w d) (Btilde w z d)) := by
            rw [ab_add_swap4]
      _ = hadd (hadd (hadd (hadd (hadd w (L w z)) (Q w z)) (L w d)) (Q w d)) (Btilde w z d) := by
            rw [← add_assoc]
  rw [hshift (Φ y (iota w)), hinv y w, hΦ y (iota w), hB_addL, hB_addL]
  simp only [add_assoc]

private theorem biquadratic_odd_part
    (two_cancel : ∀ v : V, hadd v v = hzero → v = hzero)
    (Φ : V → V → V) (L : V → V → V) (Q : V → V → V) (Btilde : V → V → V → V) (iota : V → V)
    (hΦ : ∀ x w, Φ x w = hadd (hadd w (L w x)) (Q w x))
    (hL_add : ∀ w u v, L w (hadd u v) = hadd (L w u) (L w v))
    (hL_neg : ∀ w u, L w (hneg u) = hneg (L w u))
    (hQ_pol : ∀ w u v, Q w (hadd u v) = hadd (hadd (Q w u) (Q w v)) (Btilde w u v))
    (hQ_even : ∀ w u, Q w (hneg u) = Q w u)
    (hB_addR : ∀ w u v1 v2, Btilde w u (hadd v1 v2) = hadd (Btilde w u v1) (Btilde w u v2))
    (hB_negR : ∀ w u v, Btilde w u (hneg v) = hneg (Btilde w u v))
    (hB_negL : ∀ w u v, Btilde w (hneg u) v = hneg (Btilde w u v))
    (hinv0 : ∀ w, Φ w (iota w) = hzero)
    (hinv : ∀ x w, Φ (Φ x w) (iota w) = x)
    (w x : V) :
    hadd (hadd (L (iota w) (L w x)) (Btilde (iota w) w (L w x)))
         (Btilde (iota w) (L w x) (Q w x)) = x := by
  let M : V → V := fun δ => hadd (L (iota w) δ) (Btilde (iota w) w δ)
  have hM_add : ∀ a b, M (hadd a b) = hadd (M a) (M b) := by
    intro a b; simp only [M, hL_add, hB_addR]; exact ab_add_swap4 _ _ _ _
  have hM_neg : ∀ a, M (hneg a) = hneg (M a) := by
    intro a; simp only [M, hL_neg, hB_negR, ab_neg_add]
  have hexp : ∀ z, z = hadd (hadd (M (L w z)) (Btilde (iota w) (L w z) (Q w z)))
                            (hadd (hadd (M (Q w z)) (Q (iota w) (L w z))) (Q (iota w) (Q w z))) := by
    intro z
    have hshift : ∀ δ, Φ (hadd w δ) (iota w) = hadd (M δ) (Q (iota w) δ) := by
      intro δ
      rw [hΦ (hadd w δ) (iota w), hL_add, hQ_pol]
      have h0 := hinv0 w
      rw [hΦ w (iota w)] at h0
      calc hadd (hadd (iota w) (hadd (L (iota w) w) (L (iota w) δ)))
                (hadd (hadd (Q (iota w) w) (Q (iota w) δ)) (Btilde (iota w) w δ))
          = hadd (hadd (hadd (iota w) (L (iota w) w)) (L (iota w) δ))
                 (hadd (Q (iota w) w) (hadd (Q (iota w) δ) (Btilde (iota w) w δ))) := by
              rw [← add_assoc (iota w), add_assoc (Q (iota w) w)]
        _ = hadd (hadd (hadd (iota w) (L (iota w) w)) (Q (iota w) w))
                 (hadd (L (iota w) δ) (hadd (Q (iota w) δ) (Btilde (iota w) w δ))) := by
              rw [ab_add_swap4]
        _ = hadd (L (iota w) δ) (hadd (Btilde (iota w) w δ) (Q (iota w) δ)) := by
              rw [h0, zero_add, add_comm (Q (iota w) δ)]
        _ = hadd (M δ) (Q (iota w) δ) := by simp only [M, add_assoc]
    have h1 := (hinv z w).symm
    rw [hΦ z w, add_assoc w (L w z) (Q w z), hshift (hadd (L w z) (Q w z)), hM_add, hQ_pol] at h1
    calc z
        = hadd (hadd (M (L w z)) (M (Q w z)))
               (hadd (hadd (Q (iota w) (L w z)) (Q (iota w) (Q w z))) (Btilde (iota w) (L w z) (Q w z))) := h1
      _ = hadd (hadd (M (L w z)) (Btilde (iota w) (L w z) (Q w z)))
               (hadd (M (Q w z)) (hadd (Q (iota w) (L w z)) (Q (iota w) (Q w z)))) := by
            rw [add_comm (hadd (Q (iota w) (L w z)) (Q (iota w) (Q w z))), ab_add_swap4]
      _ = hadd (hadd (M (L w z)) (Btilde (iota w) (L w z) (Q w z)))
               (hadd (hadd (M (Q w z)) (Q (iota w) (L w z))) (Q (iota w) (Q w z))) := by
            rw [add_assoc (M (Q w z))]
  let O := hadd (M (L w x)) (Btilde (iota w) (L w x) (Q w x))
  let E := hadd (hadd (M (Q w x)) (Q (iota w) (L w x))) (Q (iota w) (Q w x))
  have hp : x = hadd O E := hexp x
  have hm : hneg x = hadd (hneg O) E := by
    have hnx := hexp (hneg x)
    simp only [hL_neg, hQ_even, hM_neg, hB_negL, ← ab_neg_add] at hnx
    exact hnx
  have hcancelE : hadd x x = hadd O O := by
    calc hadd x x
        = hadd x (hneg (hneg x)) := by rw [ab_neg_neg]
      _ = hadd (hadd O E) (hneg (hadd (hneg O) E)) := by rw [hm, hp]
      _ = hadd (hadd O E) (hadd O (hneg E)) := by rw [ab_neg_add, ab_neg_neg]
      _ = hadd (hadd O O) (hadd E (hneg E)) := ab_add_swap4 O E O (hneg E)
      _ = hadd O O := by rw [ab_add_right_neg, ab_add_zero]
  have hdiff : hadd (hsub x O) (hsub x O) = hzero := by
    simp only [hsub]
    rw [ab_add_swap4, hcancelE, ← ab_neg_add, ab_add_right_neg]
  have hsub0 : hsub x O = hzero := two_cancel _ hdiff
  have hxeq : x = O := by
    have h := congrArg (fun z => hadd z O) hsub0
    simp only [hsub, add_assoc, add_left_neg, ab_add_zero, zero_add] at h
    exact h
  exact hxeq.symm

/-- Theorem 14(3a) (Universal Inverse-Jacobian Law — Lemma G1(3), ALL odd primes `p >= 3`):
    In ANY 2-cancellative abelian group `V`, given a biquadratic law `Φ(x, w) = w + L_w(x) + Q_w(x)`
    with `Φ(Φ(x, w), ι(w)) = x`, `Φ(w, ι(w)) = 0`, and cubic vanishing `Btilde_{ι(w)}(L_w x, Q_w x) = 0`:
      `L_{ι(w)}(L_w x) + Btilde_{ι(w)}(w, L_w x) = x`  (i.e. `L_w^{-1} = L_{ι(w)} + 2 B_{ι(w)}(w, .)`). -/
theorem thm14_inverse_jacobian_odd
    (two_cancel : ∀ v : V, hadd v v = hzero → v = hzero)
    (Φ : V → V → V) (L : V → V → V) (Q : V → V → V) (Btilde : V → V → V → V) (iota : V → V)
    (hΦ : ∀ x w, Φ x w = hadd (hadd w (L w x)) (Q w x))
    (hL_add : ∀ w u v, L w (hadd u v) = hadd (L w u) (L w v))
    (hL_neg : ∀ w u, L w (hneg u) = hneg (L w u))
    (hQ_pol : ∀ w u v, Q w (hadd u v) = hadd (hadd (Q w u) (Q w v)) (Btilde w u v))
    (hQ_even : ∀ w u, Q w (hneg u) = Q w u)
    (hB_addR : ∀ w u v1 v2, Btilde w u (hadd v1 v2) = hadd (Btilde w u v1) (Btilde w u v2))
    (hB_negR : ∀ w u v, Btilde w u (hneg v) = hneg (Btilde w u v))
    (hB_negL : ∀ w u v, Btilde w (hneg u) v = hneg (Btilde w u v))
    (hinv0 : ∀ w, Φ w (iota w) = hzero)
    (hinv : ∀ x w, Φ (Φ x w) (iota w) = x)
    (w : V)
    (hcubic : ∀ x, Btilde (iota w) (L w x) (Q w x) = hzero) :
    ∀ x, hadd (L (iota w) (L w x)) (Btilde (iota w) w (L w x)) = x := by
  intro x
  have h := biquadratic_odd_part two_cancel Φ L Q Btilde iota
    hΦ hL_add hL_neg hQ_pol hQ_even hB_addR hB_negR hB_negL hinv0 hinv w x
  rw [hcubic x, ab_add_zero] at h
  exact h

/-- Theorem 14(3b) (Unconditional Inverse-Jacobian Law for ALL `p >= 5` — Lemma G1(3)):
    In ANY 2- and 3-cancellative abelian group `V` (covering EVERY prime `p >= 5`),
    NO vanishing hypothesis on `Btilde_{ι(w)}(Q_w x, .)` is needed: homogeneity under `x ↦ 2x`
    kills `6 * Btilde_{ι(w)}(L_w x, Q_w x) = 0`, yielding `L_w^{-1} = L_{ι(w)} + 2 B_{ι(w)}(w, .)`
    unconditionally! -/
theorem thm14_inverse_jacobian_p_ge_5_unconditional
    (two_cancel : ∀ v : V, hadd v v = hzero → v = hzero)
    (three_cancel : ∀ v : V, hadd (hadd v v) v = hzero → v = hzero)
    (Φ : V → V → V) (L : V → V → V) (Q : V → V → V) (Btilde : V → V → V → V) (iota : V → V)
    (hΦ : ∀ x w, Φ x w = hadd (hadd w (L w x)) (Q w x))
    (hL_add : ∀ w u v, L w (hadd u v) = hadd (L w u) (L w v))
    (hL_neg : ∀ w u, L w (hneg u) = hneg (L w u))
    (hQ_pol : ∀ w u v, Q w (hadd u v) = hadd (hadd (Q w u) (Q w v)) (Btilde w u v))
    (hQ_even : ∀ w u, Q w (hneg u) = Q w u)
    (hQ_quad2 : ∀ w u, Q w (hadd u u) = hadd (hadd (Q w u) (Q w u)) (hadd (Q w u) (Q w u)))
    (hB_addL : ∀ w u1 u2 v, Btilde w (hadd u1 u2) v = hadd (Btilde w u1 v) (Btilde w u2 v))
    (hB_addR : ∀ w u v1 v2, Btilde w u (hadd v1 v2) = hadd (Btilde w u v1) (Btilde w u v2))
    (hB_negR : ∀ w u v, Btilde w u (hneg v) = hneg (Btilde w u v))
    (hB_negL : ∀ w u v, Btilde w (hneg u) v = hneg (Btilde w u v))
    (hinv0 : ∀ w, Φ w (iota w) = hzero)
    (hinv : ∀ x w, Φ (Φ x w) (iota w) = x)
    (w : V) :
    ∀ x, hadd (L (iota w) (L w x)) (Btilde (iota w) w (L w x)) = x := by
  let M : V → V := fun δ => hadd (L (iota w) δ) (Btilde (iota w) w δ)
  have hM_add : ∀ a b, M (hadd a b) = hadd (M a) (M b) := by
    intro a b; simp only [M, hL_add, hB_addR]; exact ab_add_swap4 _ _ _ _
  have hodd : ∀ x, hadd (M (L w x)) (Btilde (iota w) (L w x) (Q w x)) = x :=
    fun x => biquadratic_odd_part two_cancel Φ L Q Btilde iota
      hΦ hL_add hL_neg hQ_pol hQ_even hB_addR hB_negR hB_negL hinv0 hinv w x
  intro x
  let a := M (L w x)
  let c := Btilde (iota w) (L w x) (Q w x)
  have h1 : hadd a c = x := hodd x
  have h2 : hadd (hadd a a) (hadd (hadd (hadd c c) (hadd c c)) (hadd (hadd c c) (hadd c c))) =
            hadd x x := by
    have h2x := hodd (hadd x x)
    simp only [hL_add, hM_add, hQ_quad2, hB_addL, hB_addR] at h2x
    exact h2x
  have h2_alt : hadd (hadd a a) (hadd c c) = hadd x x := by
    rw [ab_add_swap4, h1]
  have h6c : hadd (hadd (hadd c c) (hadd c c)) (hadd c c) = hzero := by
    let u := hadd c c
    have h8eq2 : hadd (hadd u u) (hadd u u) = u := by
      have h : hadd (hadd a a) (hadd (hadd u u) (hadd u u)) = hadd (hadd a a) u :=
        h2.trans h2_alt.symm
      have hc := congrArg (hadd (hneg (hadd a a))) h
      rw [← add_assoc (hneg (hadd a a)) (hadd a a), add_left_neg, zero_add,
          ← add_assoc (hneg (hadd a a)) (hadd a a), add_left_neg, zero_add] at hc
      exact hc
    calc hadd (hadd u u) u
        = hadd (hadd (hadd u u) u) hzero := (ab_add_zero _).symm
      _ = hadd (hadd (hadd u u) u) (hadd u (hneg u)) := by rw [ab_add_right_neg]
      _ = hadd (hadd (hadd u u) (hadd u u)) (hneg u) := by simp only [add_assoc]
      _ = hadd u (hneg u) := by rw [h8eq2]
      _ = hzero := ab_add_right_neg u
  have h2c0 : hadd c c = hzero := three_cancel (hadd c c) h6c
  have hc0 : c = hzero := two_cancel c h2c0
  change a = x
  rw [hc0, ab_add_zero] at h1
  exact h1

end BiquadraticInversion

-- Universal Z/p^2 Z Power-Lift Congruence & Teichmuller Annihilation (Lemma G2, ALL p >= 1)

private theorem power_lift_linear_term (p : Nat) (r k : Int) :
    ∀ m : Nat, 1 ≤ m →
      ∃ q : Int, (r + (p : Int) * k) ^ m =
        r ^ m + (m : Int) * (p : Int) * k * r ^ (m - 1) + (p : Int) ^ 2 * q := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨0, ?_⟩
      simp [Int.pow_one]
    | succ m' =>
      obtain ⟨q, hq⟩ := ih (by omega)
      refine ⟨((m' + 1 : Nat) : Int) * k ^ 2 * r ^ m' + q * (r + (p : Int) * k), ?_⟩
      have hpow : (r + (p : Int) * k) ^ (m' + 2) = (r + (p : Int) * k) ^ (m' + 1) * (r + (p : Int) * k) :=
        Int.pow_succ _ _
      rw [hpow, hq]
      have hr : r ^ (m' + 1) = r ^ m' * r := Int.pow_succ r m'
      have hr2 : r ^ (m' + 2) = r ^ (m' + 1) * r := Int.pow_succ r (m' + 1)
      simp only [Nat.add_sub_cancel]
      rw [hr2, hr]
      have hcast : ((m' + 2 : Nat) : Int) = ((m' + 1 : Nat) : Int) + 1 := by omega
      rw [hcast]
      grind

/-- Theorem 14(4) (Universal `Z/p^2 Z` Power-Lift Congruence & `t_p` Carry-Drop — Lemma G2, ALL `p >= 1`):
    For EVERY `p >= 1` and ALL `r, k ∈ Z` (generalizing Lemma A.4 `p = 3` to ALL primes `p`!):
    1. `p^2 ∣ ((r + p*k)^p - r^p)`;
    2. `(r + p*k)^p ≡ r^p (mod p^2)` (well-definedness of Teichmuller lift `t_p : F_p -> Z/p^2 Z`);
    3. `(r + p*k)^p - (r + p*k) ≡ (r^p - r) - p*k (mod p^2)` (exact `t_p` carry-drop). -/
theorem thm14_zp2_power_lift_congruence (p : Nat) (hp : 1 ≤ p) (r k : Int) :
    (p : Int) ^ 2 ∣ ((r + (p : Int) * k) ^ p - r ^ p) ∧
    ((r + (p : Int) * k) ^ p) % ((p : Int) ^ 2) = (r ^ p) % ((p : Int) ^ 2) ∧
    ((r + (p : Int) * k) ^ p - (r + (p : Int) * k)) % ((p : Int) ^ 2) =
      (r ^ p - r - (p : Int) * k) % ((p : Int) ^ 2) := by
  obtain ⟨q, hq⟩ := power_lift_linear_term p r k p hp
  let Q : Int := k * r ^ (p - 1) + q
  have hexact : (r + (p : Int) * k) ^ p = r ^ p + (p : Int) ^ 2 * Q := by
    rw [hq]; simp only [Q]; grind
  refine ⟨⟨Q, by rw [hexact]; grind⟩, ?_, ?_⟩
  · rw [hexact, Int.add_mul_emod_self_left]
  · have hcarry : (r + (p : Int) * k) ^ p - (r + (p : Int) * k) =
                  (r ^ p - r - (p : Int) * k) + (p : Int) ^ 2 * Q := by
      rw [hexact]; grind
    rw [hcarry, Int.add_mul_emod_self_left]

/-- Canonical Teichmuller lift `t_p(x) := (x mod p)^p` on `Z` (periodic mod `p`). -/
def teichLiftMod (p : Nat) (x : Int) : Int := (x % (p : Int)) ^ p

/-- Single discrete derivative `(Δ_u f)(x) := f(x + u) - f(x)` on `Z`. -/
def intDeriv (u : Int) (f : Int → Int) : Int → Int := fun x => f (x + u) - f x

/-- Iterated `n`-fold discrete derivative on `Z`. -/
def intDerivIter : (n : Nat) → (Fin n → Int) → (Int → Int) → Int → Int
  | 0, _, f => f
  | n + 1, us, f => intDerivIter n (fun i => us i.castSucc) (intDeriv (us (Fin.last n)) f)

private inductive IntPolyDeg (d : Nat) : (Int → Int) → Prop
  | const (c : Int) : IntPolyDeg d (fun _ => c)
  | mono (m : Nat) (hm : m ≤ d) : IntPolyDeg d (fun x => x ^ m)
  | add {f g : Int → Int} : IntPolyDeg d f → IntPolyDeg d g → IntPolyDeg d (fun x => f x + g x)
  | smul (c : Int) {f : Int → Int} : IntPolyDeg d f → IntPolyDeg d (fun x => c * f x)
  | ext {f g : Int → Int} : (∀ x, f x = g x) → IntPolyDeg d f → IntPolyDeg d g

private theorem intPolyDeg_mono_le {d1 d2 : Nat} (hle : d1 ≤ d2) {f : Int → Int}
    (hf : IntPolyDeg d1 f) : IntPolyDeg d2 f := by
  induction hf with
  | const c => exact IntPolyDeg.const c
  | mono m hm => exact IntPolyDeg.mono m (Nat.le_trans hm hle)
  | add _ _ ih1 ih2 => exact IntPolyDeg.add ih1 ih2
  | smul c _ ih => exact IntPolyDeg.smul c ih
  | ext h _ ih => exact IntPolyDeg.ext h ih

private theorem intPolyDeg_mul_x {d : Nat} {f : Int → Int} (hf : IntPolyDeg d f) :
    IntPolyDeg (d + 1) (fun x => x * f x) := by
  induction hf with
  | const c =>
    exact IntPolyDeg.ext (fun x => by simp [Int.pow_one, Int.mul_comm])
      (IntPolyDeg.smul c (IntPolyDeg.mono 1 (by omega)))
  | mono m hm =>
    exact IntPolyDeg.ext (fun x => by rw [Int.pow_succ, Int.mul_comm])
      (IntPolyDeg.mono (m + 1) (by omega))
  | add _ _ ih1 ih2 =>
    exact IntPolyDeg.ext (fun x => (Int.mul_add x _ _).symm) (IntPolyDeg.add ih1 ih2)
  | smul c _ ih =>
    exact IntPolyDeg.ext (fun x => by grind) (IntPolyDeg.smul c ih)
  | ext h _ ih => exact IntPolyDeg.ext (fun x => by rw [h x]) ih

private theorem intPolyDeg_shift_mono (m : Nat) (u : Int) :
    IntPolyDeg m (fun x => (x + u) ^ m) := by
  induction m with
  | zero => exact IntPolyDeg.ext (fun x => by simp) (IntPolyDeg.const 1)
  | succ m ih =>
    have h1 := intPolyDeg_mul_x ih
    have h2 := intPolyDeg_mono_le (Nat.le_succ m) (IntPolyDeg.smul u ih)
    exact IntPolyDeg.ext (fun x => by rw [Int.pow_succ]; grind) (IntPolyDeg.add h1 h2)

private theorem intDeriv_mono_drop (m : Nat) (u : Int) :
    IntPolyDeg m (intDeriv u (fun x => x ^ (m + 1))) := by
  induction m with
  | zero =>
    exact IntPolyDeg.ext (fun x => by simp [intDeriv, Int.pow_one]; omega) (IntPolyDeg.const u)
  | succ m ih =>
    have h1 := intPolyDeg_mul_x ih
    have h2 := IntPolyDeg.smul u (intPolyDeg_shift_mono (m + 1) u)
    exact IntPolyDeg.ext (fun x => by
      simp only [intDeriv]
      rw [Int.pow_succ (x + u), Int.pow_succ x]
      grind) (IntPolyDeg.add h1 h2)

private theorem intDeriv_poly_zero {f : Int → Int} (hf : IntPolyDeg 0 f) (u x : Int) :
    intDeriv u f x = 0 := by
  induction hf with
  | const c => simp [intDeriv]
  | mono m hm =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0; simp [intDeriv]
  | add _ _ ih1 ih2 => simp only [intDeriv] at ih1 ih2 ⊢; omega
  | smul c _ ih => simp only [intDeriv] at ih ⊢; rw [← Int.mul_sub, ih, Int.mul_zero]
  | ext h _ ih => simp only [intDeriv, ← h] at ih ⊢; exact ih

private theorem intDeriv_poly_drop {d : Nat} {f : Int → Int} (hf : IntPolyDeg (d + 1) f) (u : Int) :
    IntPolyDeg d (intDeriv u f) := by
  induction hf with
  | const c => exact IntPolyDeg.ext (fun x => by simp [intDeriv]) (IntPolyDeg.const 0)
  | mono m hm =>
    cases m with
    | zero => exact IntPolyDeg.ext (fun x => by simp [intDeriv]) (IntPolyDeg.const 0)
    | succ m' => exact intPolyDeg_mono_le (by omega) (intDeriv_mono_drop m' u)
  | add _ _ ih1 ih2 =>
    exact IntPolyDeg.ext (fun x => by simp only [intDeriv]; omega) (IntPolyDeg.add ih1 ih2)
  | smul c _ ih =>
    exact IntPolyDeg.ext (fun x => by simp only [intDeriv]; exact Int.mul_sub c _ _)
      (IntPolyDeg.smul c ih)
  | ext h _ ih =>
    exact IntPolyDeg.ext (fun x => by simp only [intDeriv, h]) ih

private theorem intDerivIter_poly_zero (d : Nat) (f : Int → Int) (hf : IntPolyDeg d f)
    (us : Fin (d + 1) → Int) (x : Int) :
    intDerivIter (d + 1) us f x = 0 := by
  induction d generalizing f with
  | zero =>
    simp only [intDerivIter]
    exact intDeriv_poly_zero hf (us (Fin.last 0)) x
  | succ d ih =>
    simp only [intDerivIter]
    exact ih (intDeriv (us (Fin.last (d + 1))) f) (intDeriv_poly_drop hf _) (fun i => us i.castSucc)

private theorem intDerivIter_mod_congr (M : Int) (n : Nat) (us : Fin n → Int)
    {f g : Int → Int} (h : ∀ x, f x % M = g x % M) (x : Int) :
    intDerivIter n us f x % M = intDerivIter n us g x % M := by
  induction n generalizing f g with
  | zero => exact h x
  | succ n ih =>
    simp only [intDerivIter]
    apply ih (fun i => us i.castSucc)
    intro y
    simp only [intDeriv]
    have h1 := h (y + us (Fin.last n))
    have h2 := h y
    have hsub : (f (y + us (Fin.last n)) - f y) % M =
                (f (y + us (Fin.last n)) % M - f y % M) % M := Int.sub_emod _ _ M
    have hsub2 : (g (y + us (Fin.last n)) - g y) % M =
                 (g (y + us (Fin.last n)) % M - g y % M) % M := Int.sub_emod _ _ M
    rw [hsub, hsub2, h1, h2]

/-- Theorem 14(5) (Universal All-Prime `Δ^{p+1} t_p ≡ 0 (mod p^2)` Annihilation — Lemma G2(1), ALL `p >= 1`):
    For EVERY `p >= 1`, EVERY `x ∈ Z`, and EVERY `(p + 1)`-tuple of shifts `us : Fin (p + 1) → Z`,
    the `(p + 1)`-fold `F_p`-wrapped discrete derivative of `t_p(a) = (a mod p)^p` vanishes
    identically modulo `p^2` (generalizing Lemma A.4 `Δ^4 t_3 ≡ 0 (mod 9)` to ALL primes `p`!). -/
theorem thm14_teichLift_annihilated_mod_p2 (p : Nat) (hp : 1 ≤ p)
    (us : Fin (p + 1) → Int) (x : Int) :
    intDerivIter (p + 1) us (teichLiftMod p) x % ((p : Int) ^ 2) = 0 := by
  have hcongr : ∀ a : Int, teichLiftMod p a % ((p : Int) ^ 2) = (a ^ p) % ((p : Int) ^ 2) := by
    intro a
    unfold teichLiftMod
    have hda : a = a % (p : Int) + (p : Int) * (a / (p : Int)) := by
      have := Int.emod_def a (p : Int)
      omega
    have hpl := (thm14_zp2_power_lift_congruence p hp (a % (p : Int)) (a / (p : Int))).2.1
    rw [← hda] at hpl
    exact hpl.symm
  rw [intDerivIter_mod_congr ((p : Int) ^ 2) (p + 1) us hcongr x]
  rw [intDerivIter_poly_zero p (fun a => a ^ p) (IntPolyDeg.mono p (Nat.le_refl p)) us x]
  simp

-- Exact Z/8Z-Lift Weight Lemma (Lemma M1.1, p = 2) and 3-Layer Bootstrap

/-- Theorem 14(6) (Exact `Z/8Z` Binomial Lift — Lemma M1.1(2), `p = 2`):
    For EVERY integer `S ∈ Z`,
      `(S mod 2) ≡ S - 2 * C(S, 2) + 4 * C(S, 3) (mod 8)`. -/
theorem thm14_z8_mod2_lift_binom (S : Int) :
    (S % 2) % 8 = (S - 2 * (S * (S - 1) / 2) + 4 * (S * (S - 1) * (S - 2) / 6)) % 8 := by
  have h2 : 2 * (S * (S - 1) / 2) = S * (S - 1) := by
    let q := S / 2; let r := S % 2
    have hS : S = 2 * q + r := by omega
    have hr : r = 0 ∨ r = 1 := by omega
    rcases hr with hr | hr
    · have h1 : S * (S - 1) = 2 * (q * (S - 1)) := by rw [hS, hr]; grind
      rw [h1, Int.mul_ediv_cancel_left _ (by decide)]
    · have h1 : S * (S - 1) = 2 * (S * q) := by rw [hS, hr]; grind
      rw [h1, Int.mul_ediv_cancel_left _ (by decide)]
  have h6 : 6 * (S * (S - 1) * (S - 2) / 6) = S * (S - 1) * (S - 2) := by
    let q := S / 6; let r := S % 6
    have hS : S = 6 * q + r := by omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases hr with hr | hr | hr | hr | hr | hr
    · have h1 : S * (S - 1) * (S - 2) = 6 * (q * (6 * q - 1) * (6 * q - 2)) := by rw [hS, hr]; grind
      rw [h1, Int.mul_ediv_cancel_left _ (by decide)]
    · have h1 : S * (S - 1) * (S - 2) = 6 * ((6 * q + 1) * q * (6 * q - 1)) := by rw [hS, hr]; grind
      rw [h1, Int.mul_ediv_cancel_left _ (by decide)]
    · have h1 : S * (S - 1) * (S - 2) = 6 * ((6 * q + 2) * (6 * q + 1) * q) := by rw [hS, hr]; grind
      rw [h1, Int.mul_ediv_cancel_left _ (by decide)]
    · have h1 : S * (S - 1) * (S - 2) = 6 * ((2 * q + 1) * (3 * q + 1) * (6 * q + 1)) := by rw [hS, hr]; grind
      rw [h1, Int.mul_ediv_cancel_left _ (by decide)]
    · have h1 : S * (S - 1) * (S - 2) = 6 * ((3 * q + 2) * (2 * q + 1) * (6 * q + 2)) := by rw [hS, hr]; grind
      rw [h1, Int.mul_ediv_cancel_left _ (by decide)]
    · have h1 : S * (S - 1) * (S - 2) = 6 * ((6 * q + 5) * (3 * q + 2) * (2 * q + 1)) := by rw [hS, hr]; grind
      rw [h1, Int.mul_ediv_cancel_left _ (by decide)]
  let R := S - 2 * (S * (S - 1) / 2) + 4 * (S * (S - 1) * (S - 2) / 6)
  have hmul3 : 3 * R = 3 * S - 3 * (S * (S - 1)) + 2 * (S * (S - 1) * (S - 2)) := by
    have h4 : 3 * (4 * (S * (S - 1) * (S - 2) / 6)) = 2 * (6 * (S * (S - 1) * (S - 2) / 6)) := by grind
    simp only [R]
    calc 3 * (S - 2 * (S * (S - 1) / 2) + 4 * (S * (S - 1) * (S - 2) / 6))
        = 3 * S - 3 * (2 * (S * (S - 1) / 2)) + 3 * (4 * (S * (S - 1) * (S - 2) / 6)) := by grind
      _ = 3 * S - 3 * (S * (S - 1)) + 2 * (S * (S - 1) * (S - 2)) := by rw [h2, h4, h6]
  have hmod3 : (3 * (S % 2)) % 8 = (3 * R) % 8 := by
    rw [hmul3]
    let q := S / 8; let r := S % 8
    have hS : S = 8 * q + r := by omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    have hpoly : ∀ c : Int, (3 * (8 * q + c) - 3 * ((8 * q + c) * (8 * q + c - 1)) +
        2 * ((8 * q + c) * (8 * q + c - 1) * (8 * q + c - 2))) % 8 =
        (3 * c - 3 * (c * (c - 1)) + 2 * (c * (c - 1) * (c - 2))) % 8 := by
      intro c
      have heq : 3 * (8 * q + c) - 3 * ((8 * q + c) * (8 * q + c - 1)) +
          2 * ((8 * q + c) * (8 * q + c - 1) * (8 * q + c - 2)) =
          (3 * c - 3 * (c * (c - 1)) + 2 * (c * (c - 1) * (c - 2))) +
          8 * (3 * q - 24 * q ^ 2 - 6 * q * c + 3 * q +
               128 * q ^ 3 + 48 * q ^ 2 * c - 48 * q ^ 2 +
               6 * q * c ^ 2 - 12 * q * c + 4 * q) := by grind
      rw [heq, Int.add_mul_emod_self_left]
    rw [hS, hpoly r]
    have hmod2 : (8 * q + r) % 2 = r % 2 := by omega
    rw [hmod2]
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;> rw [hr] <;> decide
  omega

/-- `Z/8Z`-span of multiples of `4`: `4 * m_I` with `|I| <= d` (weight `|I|`). -/
inductive Z8FourSpan {k : Nat} (d : Nat) : (VecF2 k → Int) → Prop
  | fourMonom (mask : Fin k → Bool) (h : maskWeight mask ≤ d) :
      Z8FourSpan d (fun z => 4 * monomF2 mask z)
  | add {F G : VecF2 k → Int} :
      Z8FourSpan d F → Z8FourSpan d G → Z8FourSpan d (fun z => F z + G z)
  | smul (c : Int) {F : VecF2 k → Int} :
      Z8FourSpan d F → Z8FourSpan d (fun z => c * F z)
  | mod8_congr {F G : VecF2 k → Int} :
      (∀ z, F z % 8 = G z % 8) → Z8FourSpan d F → Z8FourSpan d G

/-- `Z/8Z`-span of even functions in `W^{(3)}_W`: even constants `2*c`, `4*m_I` (`|I| <= W`),
    and `2*m_I` (`|I| + 1 <= W`). -/
inductive Z8TwoSpan {k : Nat} (W : Nat) : (VecF2 k → Int) → Prop
  | constEven (c : Int) : Z8TwoSpan W (fun _ => 2 * c)
  | fourMonom (mask : Fin k → Bool) (h : maskWeight mask ≤ W) :
      Z8TwoSpan W (fun z => 4 * monomF2 mask z)
  | twoMonom (mask : Fin k → Bool) (h : maskWeight mask + 1 ≤ W) :
      Z8TwoSpan W (fun z => 2 * monomF2 mask z)
  | add {F G : VecF2 k → Int} :
      Z8TwoSpan W F → Z8TwoSpan W G → Z8TwoSpan W (fun z => F z + G z)
  | smul (c : Int) {F : VecF2 k → Int} :
      Z8TwoSpan W F → Z8TwoSpan W (fun z => c * F z)
  | mod8_congr {F G : VecF2 k → Int} :
      (∀ z, F z % 8 = G z % 8) → Z8TwoSpan W F → Z8TwoSpan W G

/-- Full `Z/8Z`-weight space `W^{(3)}_W` (Lemma M1.1):
    constants (weight 0), `4*m_I` (weight `|I|`), `2*m_I` (weight `|I| + 1`),
    and `m_I` (weight `|I| + 2`). -/
inductive Z8WeightSpan {k : Nat} (W : Nat) : (VecF2 k → Int) → Prop
  | const (c : Int) : Z8WeightSpan W (fun _ => c)
  | fourMonom (mask : Fin k → Bool) (h : maskWeight mask ≤ W) :
      Z8WeightSpan W (fun z => 4 * monomF2 mask z)
  | twoMonom (mask : Fin k → Bool) (h : maskWeight mask + 1 ≤ W) :
      Z8WeightSpan W (fun z => 2 * monomF2 mask z)
  | oneMonom (mask : Fin k → Bool) (h : maskWeight mask + 2 ≤ W) :
      Z8WeightSpan W (fun z => monomF2 mask z)
  | add {F G : VecF2 k → Int} :
      Z8WeightSpan W F → Z8WeightSpan W G → Z8WeightSpan W (fun z => F z + G z)
  | smul (c : Int) {F : VecF2 k → Int} :
      Z8WeightSpan W F → Z8WeightSpan W (fun z => c * F z)
  | mod8_congr {F G : VecF2 k → Int} :
      (∀ z, F z % 8 = G z % 8) → Z8WeightSpan W F → Z8WeightSpan W G

private def maskSnoc8 {k : Nat} (mask : Fin k → Bool) (b : Bool) : Fin (k + 1) → Bool :=
  fun i => if h : i.val < k then mask ⟨i.val, h⟩ else b

private theorem maskSnoc8_castSucc {k : Nat} (mask : Fin k → Bool) (b : Bool) (i : Fin k) :
    maskSnoc8 mask b i.castSucc = mask i := by
  simp only [maskSnoc8, Fin.val_castSucc, i.isLt, ↓reduceDIte]

private theorem maskSnoc8_last {k : Nat} (mask : Fin k → Bool) (b : Bool) :
    maskSnoc8 mask b (Fin.last k) = b := by
  have h : ¬ ((Fin.last k).val < k) := by simp
  simp only [maskSnoc8, h, ↓reduceDIte]

private theorem monomF2_congr8 {k : Nat} {m1 m2 : Fin k → Bool}
    (hm : ∀ i, m1 i = m2 i) (z : VecF2 k) : monomF2 m1 z = monomF2 m2 z := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [monomF2, hm (Fin.last k)]; rw [ih (fun i => hm i.castSucc)]

private theorem maskWeight_congr8 {k : Nat} {m1 m2 : Fin k → Bool}
    (hm : ∀ i, m1 i = m2 i) : maskWeight m1 = maskWeight m2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [maskWeight, hm (Fin.last k), ih (fun i => hm i.castSucc)]

private theorem maskWeight_snoc8 {k : Nat} (mask : Fin k → Bool) (b : Bool) :
    maskWeight (maskSnoc8 mask b) = maskWeight mask + (if b then 1 else 0) := by
  simp only [maskWeight, maskSnoc8_last]
  rw [maskWeight_congr8 (fun i => maskSnoc8_castSucc mask b i)]

private theorem monomF2_snoc8_false {k : Nat} (mask : Fin k → Bool) (z : VecF2 (k + 1)) :
    monomF2 (maskSnoc8 mask false) z = monomF2 mask (fun i => z i.castSucc) := by
  simp only [monomF2, maskSnoc8_last, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
  exact monomF2_congr8 (fun i => maskSnoc8_castSucc mask false i) _

private theorem monomF2_snoc8_true {k : Nat} (mask : Fin k → Bool) (z : VecF2 (k + 1)) :
    monomF2 (maskSnoc8 mask true) z =
      boolToInt (z (Fin.last k)) * monomF2 mask (fun i => z i.castSucc) := by
  simp only [monomF2, maskSnoc8_last, ↓reduceIte]
  rw [monomF2_congr8 (fun i => maskSnoc8_castSucc mask true i)]

private theorem monomF2_eq_one_of_weight_zero8 {k : Nat} (mask : Fin k → Bool)
    (hw : maskWeight mask = 0) (z : VecF2 k) : monomF2 mask z = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [maskWeight] at hw
    cases hlast : mask (Fin.last k)
    · simp only [monomF2, hlast, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
      exact ih (fun i => mask i.castSucc) (by simp [hlast] at hw; omega) (fun i => z i.castSucc)
    · simp [hlast] at hw

private theorem maskWeight_all_false8 (k : Nat) : maskWeight (fun _ : Fin k => false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [maskWeight, ih]

private theorem Z8FourSpan_mono {k d1 d2 : Nat} (hle : d1 ≤ d2) {F : VecF2 k → Int}
    (h : Z8FourSpan d1 F) : Z8FourSpan d2 F := by
  induction h with
  | fourMonom mask hm => exact Z8FourSpan.fourMonom mask (Nat.le_trans hm hle)
  | add _ _ ih1 ih2 => exact Z8FourSpan.add ih1 ih2
  | smul c _ ih => exact Z8FourSpan.smul c ih
  | mod8_congr heq _ ih => exact Z8FourSpan.mod8_congr heq ih

private theorem Z8TwoSpan_mono {k W1 W2 : Nat} (hle : W1 ≤ W2) {F : VecF2 k → Int}
    (h : Z8TwoSpan W1 F) : Z8TwoSpan W2 F := by
  induction h with
  | constEven c => exact Z8TwoSpan.constEven c
  | fourMonom mask hm => exact Z8TwoSpan.fourMonom mask (Nat.le_trans hm hle)
  | twoMonom mask hm => exact Z8TwoSpan.twoMonom mask (Nat.le_trans hm hle)
  | add _ _ ih1 ih2 => exact Z8TwoSpan.add ih1 ih2
  | smul c _ ih => exact Z8TwoSpan.smul c ih
  | mod8_congr heq _ ih => exact Z8TwoSpan.mod8_congr heq ih

private theorem Z8WeightSpan_mono {k W1 W2 : Nat} (hle : W1 ≤ W2) {F : VecF2 k → Int}
    (h : Z8WeightSpan W1 F) : Z8WeightSpan W2 F := by
  induction h with
  | const c => exact Z8WeightSpan.const c
  | fourMonom mask hm => exact Z8WeightSpan.fourMonom mask (Nat.le_trans hm hle)
  | twoMonom mask hm => exact Z8WeightSpan.twoMonom mask (Nat.le_trans hm hle)
  | oneMonom mask hm => exact Z8WeightSpan.oneMonom mask (Nat.le_trans hm hle)
  | add _ _ ih1 ih2 => exact Z8WeightSpan.add ih1 ih2
  | smul c _ ih => exact Z8WeightSpan.smul c ih
  | mod8_congr heq _ ih => exact Z8WeightSpan.mod8_congr heq ih

private theorem Z8FourSpan_toWeight {k d : Nat} {F : VecF2 k → Int}
    (h : Z8FourSpan d F) : Z8WeightSpan d F := by
  induction h with
  | fourMonom mask hm => exact Z8WeightSpan.fourMonom mask hm
  | add _ _ ih1 ih2 => exact Z8WeightSpan.add ih1 ih2
  | smul c _ ih => exact Z8WeightSpan.smul c ih
  | mod8_congr heq _ ih => exact Z8WeightSpan.mod8_congr heq ih

private theorem Z8TwoSpan_toWeight {k W : Nat} {F : VecF2 k → Int}
    (h : Z8TwoSpan W F) : Z8WeightSpan W F := by
  induction h with
  | constEven c => exact Z8WeightSpan.const (2 * c)
  | fourMonom mask hm => exact Z8WeightSpan.fourMonom mask hm
  | twoMonom mask hm => exact Z8WeightSpan.twoMonom mask hm
  | add _ _ ih1 ih2 => exact Z8WeightSpan.add ih1 ih2
  | smul c _ ih => exact Z8WeightSpan.smul c ih
  | mod8_congr heq _ ih => exact Z8WeightSpan.mod8_congr heq ih

private theorem Z8FourSpan_lift {k d : Nat} {F : VecF2 k → Int} (h : Z8FourSpan d F) :
    Z8FourSpan d (fun z : VecF2 (k + 1) => F (fun i => z i.castSucc)) := by
  induction h with
  | fourMonom mask hm =>
    apply Z8FourSpan.mod8_congr (F := fun z : VecF2 (k + 1) => 4 * monomF2 (maskSnoc8 mask false) z)
    · intro z; rw [monomF2_snoc8_false]
    · apply Z8FourSpan.fourMonom; rw [maskWeight_snoc8]; simp [hm]
  | add _ _ ih1 ih2 => exact Z8FourSpan.add ih1 ih2
  | smul c _ ih => exact Z8FourSpan.smul c ih
  | mod8_congr heq _ ih => exact Z8FourSpan.mod8_congr (fun z => heq (fun i => z i.castSucc)) ih

private theorem Z8FourSpan_mulLast {k d : Nat} {F : VecF2 k → Int} (h : Z8FourSpan d F) :
    Z8FourSpan (d + 1) (fun z : VecF2 (k + 1) => boolToInt (z (Fin.last k)) * F (fun i => z i.castSucc)) := by
  induction h with
  | fourMonom mask hm =>
    apply Z8FourSpan.mod8_congr (F := fun z : VecF2 (k + 1) => 4 * monomF2 (maskSnoc8 mask true) z)
    · intro z; rw [monomF2_snoc8_true]; grind
    · apply Z8FourSpan.fourMonom; rw [maskWeight_snoc8]; simp; omega
  | @add F1 G1 _ _ ih1 ih2 =>
    apply Z8FourSpan.mod8_congr (F := fun z =>
      boolToInt (z (Fin.last k)) * F1 (fun i => z i.castSucc) +
      boolToInt (z (Fin.last k)) * G1 (fun i => z i.castSucc))
    · intro z; rw [← Int.mul_add]
    · exact Z8FourSpan.add ih1 ih2
  | @smul c F1 _ ih =>
    apply Z8FourSpan.mod8_congr (F := fun z => c * (boolToInt (z (Fin.last k)) * F1 (fun i => z i.castSucc)))
    · intro z
      have h1 : c * (boolToInt (z (Fin.last k)) * F1 (fun i => z i.castSucc)) =
                boolToInt (z (Fin.last k)) * (c * F1 (fun i => z i.castSucc)) := by grind
      rw [h1]
    · exact Z8FourSpan.smul c ih
  | mod8_congr heq _ ih =>
    apply Z8FourSpan.mod8_congr _ ih
    intro z; have h1 := heq (fun i => z i.castSucc); cases z (Fin.last k) <;> simp [boolToInt, h1]

private theorem Z8TwoSpan_lift {k W : Nat} {F : VecF2 k → Int} (h : Z8TwoSpan W F) :
    Z8TwoSpan W (fun z : VecF2 (k + 1) => F (fun i => z i.castSucc)) := by
  induction h with
  | constEven c => exact Z8TwoSpan.constEven c
  | fourMonom mask hm =>
    apply Z8TwoSpan.mod8_congr (F := fun z : VecF2 (k + 1) => 4 * monomF2 (maskSnoc8 mask false) z)
    · intro z; rw [monomF2_snoc8_false]
    · apply Z8TwoSpan.fourMonom; rw [maskWeight_snoc8]; simp [hm]
  | twoMonom mask hm =>
    apply Z8TwoSpan.mod8_congr (F := fun z : VecF2 (k + 1) => 2 * monomF2 (maskSnoc8 mask false) z)
    · intro z; rw [monomF2_snoc8_false]
    · apply Z8TwoSpan.twoMonom; rw [maskWeight_snoc8]; simp [hm]
  | add _ _ ih1 ih2 => exact Z8TwoSpan.add ih1 ih2
  | smul c _ ih => exact Z8TwoSpan.smul c ih
  | mod8_congr heq _ ih => exact Z8TwoSpan.mod8_congr (fun z => heq (fun i => z i.castSucc)) ih

private theorem Z8TwoSpan_mulLast {k W : Nat} (hW : 1 ≤ W) {F : VecF2 k → Int}
    (h : Z8TwoSpan W F) :
    Z8TwoSpan (W + 1) (fun z : VecF2 (k + 1) => boolToInt (z (Fin.last k)) * F (fun i => z i.castSucc)) := by
  induction h with
  | constEven c =>
    let m1 : Fin (k + 1) → Bool := maskSnoc8 (fun _ => false) true
    apply Z8TwoSpan.mod8_congr (F := fun z => c * (2 * monomF2 m1 z))
    · intro z
      simp only [m1, monomF2_snoc8_true]
      rw [monomF2_eq_one_of_weight_zero8 (fun _ => false) (maskWeight_all_false8 k)]
      grind
    · apply Z8TwoSpan.smul c
      apply Z8TwoSpan.twoMonom m1
      simp only [m1, maskWeight_snoc8, maskWeight_all_false8, ↓reduceIte]
      omega
  | fourMonom mask hm =>
    apply Z8TwoSpan.mod8_congr (F := fun z : VecF2 (k + 1) => 4 * monomF2 (maskSnoc8 mask true) z)
    · intro z; rw [monomF2_snoc8_true]; grind
    · apply Z8TwoSpan.fourMonom; rw [maskWeight_snoc8]; simp; omega
  | twoMonom mask hm =>
    apply Z8TwoSpan.mod8_congr (F := fun z : VecF2 (k + 1) => 2 * monomF2 (maskSnoc8 mask true) z)
    · intro z; rw [monomF2_snoc8_true]; grind
    · apply Z8TwoSpan.twoMonom; rw [maskWeight_snoc8]; simp; omega
  | @add F1 G1 _ _ ih1 ih2 =>
    apply Z8TwoSpan.mod8_congr (F := fun z =>
      boolToInt (z (Fin.last k)) * F1 (fun i => z i.castSucc) +
      boolToInt (z (Fin.last k)) * G1 (fun i => z i.castSucc))
    · intro z; rw [← Int.mul_add]
    · exact Z8TwoSpan.add ih1 ih2
  | @smul c F1 _ ih =>
    apply Z8TwoSpan.mod8_congr (F := fun z => c * (boolToInt (z (Fin.last k)) * F1 (fun i => z i.castSucc)))
    · intro z
      have h1 : c * (boolToInt (z (Fin.last k)) * F1 (fun i => z i.castSucc)) =
                boolToInt (z (Fin.last k)) * (c * F1 (fun i => z i.castSucc)) := by grind
      rw [h1]
    · exact Z8TwoSpan.smul c ih
  | mod8_congr heq _ ih =>
    apply Z8TwoSpan.mod8_congr _ ih
    intro z; have h1 := heq (fun i => z i.castSucc); cases z (Fin.last k) <;> simp [boolToInt, h1]

private theorem Z8WeightSpan_lift {k W : Nat} {F : VecF2 k → Int} (h : Z8WeightSpan W F) :
    Z8WeightSpan W (fun z : VecF2 (k + 1) => F (fun i => z i.castSucc)) := by
  induction h with
  | const c => exact Z8WeightSpan.const c
  | fourMonom mask hm =>
    apply Z8WeightSpan.mod8_congr (F := fun z : VecF2 (k + 1) => 4 * monomF2 (maskSnoc8 mask false) z)
    · intro z; rw [monomF2_snoc8_false]
    · apply Z8WeightSpan.fourMonom; rw [maskWeight_snoc8]; simp [hm]
  | twoMonom mask hm =>
    apply Z8WeightSpan.mod8_congr (F := fun z : VecF2 (k + 1) => 2 * monomF2 (maskSnoc8 mask false) z)
    · intro z; rw [monomF2_snoc8_false]
    · apply Z8WeightSpan.twoMonom; rw [maskWeight_snoc8]; simp [hm]
  | oneMonom mask hm =>
    apply Z8WeightSpan.mod8_congr (F := fun z : VecF2 (k + 1) => monomF2 (maskSnoc8 mask false) z)
    · intro z; rw [monomF2_snoc8_false]
    · apply Z8WeightSpan.oneMonom; rw [maskWeight_snoc8]; simp [hm]
  | add _ _ ih1 ih2 => exact Z8WeightSpan.add ih1 ih2
  | smul c _ ih => exact Z8WeightSpan.smul c ih
  | mod8_congr heq _ ih => exact Z8WeightSpan.mod8_congr (fun z => heq (fun i => z i.castSucc)) ih

private theorem Z8WeightSpan_mulLast {k W : Nat} (hW : 2 ≤ W) {F : VecF2 k → Int}
    (h : Z8WeightSpan W F) :
    Z8WeightSpan (W + 1) (fun z : VecF2 (k + 1) => boolToInt (z (Fin.last k)) * F (fun i => z i.castSucc)) := by
  induction h with
  | const c =>
    let m1 : Fin (k + 1) → Bool := maskSnoc8 (fun _ => false) true
    apply Z8WeightSpan.mod8_congr (F := fun z => c * monomF2 m1 z)
    · intro z
      simp only [m1, monomF2_snoc8_true]
      rw [monomF2_eq_one_of_weight_zero8 (fun _ => false) (maskWeight_all_false8 k)]
      grind
    · apply Z8WeightSpan.smul c
      apply Z8WeightSpan.oneMonom m1
      simp only [m1, maskWeight_snoc8, maskWeight_all_false8, ↓reduceIte]
      omega
  | fourMonom mask hm =>
    apply Z8WeightSpan.mod8_congr (F := fun z : VecF2 (k + 1) => 4 * monomF2 (maskSnoc8 mask true) z)
    · intro z; rw [monomF2_snoc8_true]; grind
    · apply Z8WeightSpan.fourMonom; rw [maskWeight_snoc8]; simp; omega
  | twoMonom mask hm =>
    apply Z8WeightSpan.mod8_congr (F := fun z : VecF2 (k + 1) => 2 * monomF2 (maskSnoc8 mask true) z)
    · intro z; rw [monomF2_snoc8_true]; grind
    · apply Z8WeightSpan.twoMonom; rw [maskWeight_snoc8]; simp; omega
  | oneMonom mask hm =>
    apply Z8WeightSpan.mod8_congr (F := fun z : VecF2 (k + 1) => monomF2 (maskSnoc8 mask true) z)
    · intro z; rw [monomF2_snoc8_true]
    · apply Z8WeightSpan.oneMonom; rw [maskWeight_snoc8]; simp; omega
  | @add F1 G1 _ _ ih1 ih2 =>
    apply Z8WeightSpan.mod8_congr (F := fun z =>
      boolToInt (z (Fin.last k)) * F1 (fun i => z i.castSucc) +
      boolToInt (z (Fin.last k)) * G1 (fun i => z i.castSucc))
    · intro z; rw [← Int.mul_add]
    · exact Z8WeightSpan.add ih1 ih2
  | @smul c F1 _ ih =>
    apply Z8WeightSpan.mod8_congr (F := fun z => c * (boolToInt (z (Fin.last k)) * F1 (fun i => z i.castSucc)))
    · intro z
      have h1 : c * (boolToInt (z (Fin.last k)) * F1 (fun i => z i.castSucc)) =
                boolToInt (z (Fin.last k)) * (c * F1 (fun i => z i.castSucc)) := by grind
      rw [h1]
    · exact Z8WeightSpan.smul c ih
  | mod8_congr heq _ ih =>
    apply Z8WeightSpan.mod8_congr _ ih
    intro z; have h1 := heq (fun i => z i.castSucc); cases z (Fin.last k) <;> simp [boolToInt, h1]

private theorem xorDeriv_fourMonom_drop {k : Nat} (mask : Fin k → Bool) (u : VecF2 k)
    (d : Nat) (hw : maskWeight mask = d + 1) :
    Z8FourSpan d (xorDeriv u (fun x => 4 * monomF2 mask x)) := by
  induction k generalizing d with
  | zero => simp [maskWeight] at hw
  | succ k ih =>
    let mask_lo : Fin k → Bool := fun i => mask i.castSucc
    let u_lo : VecF2 k := fun i => u i.castSucc
    cases hlast : mask (Fin.last k)
    · have hw_lo : maskWeight mask_lo = d + 1 := by
        simp only [maskWeight, hlast, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hw; exact hw
      have hih := ih mask_lo u_lo d hw_lo
      apply Z8FourSpan.mod8_congr _ (Z8FourSpan_lift hih)
      intro z
      simp only [xorDeriv, monomF2, hlast, Bool.false_eq_true, ↓reduceIte, Int.one_mul, vecXor,
                 mask_lo, u_lo]; rfl
    · have hw_lo : maskWeight mask_lo = d := by
        simp only [maskWeight, hlast, ↓reduceIte] at hw; exact Nat.succ.inj hw
      cases d with
      | zero =>
        cases hul : u (Fin.last k)
        · apply Z8FourSpan.mod8_congr (F := fun z => 0 * (4 * monomF2 (fun _ => false) z))
          · intro z
            simp only [xorDeriv, monomF2, hlast, ↓reduceIte, vecXor, hul, Bool.xor_false]
            rw [monomF2_eq_one_of_weight_zero8 mask_lo hw_lo,
                monomF2_eq_one_of_weight_zero8 mask_lo hw_lo]
            omega
          · exact Z8FourSpan.smul 0 (Z8FourSpan.fourMonom (fun _ => false)
              (by rw [maskWeight_all_false8]; exact Nat.le_refl 0))
        · apply Z8FourSpan.mod8_congr (F := fun z => 4 * monomF2 (fun _ => false) z)
          · intro z
            rw [monomF2_eq_one_of_weight_zero8 (fun _ => false) (maskWeight_all_false8 (k + 1))]
            simp only [xorDeriv, monomF2, hlast, ↓reduceIte, vecXor, hul, Bool.xor_true]
            rw [monomF2_eq_one_of_weight_zero8 mask_lo hw_lo,
                monomF2_eq_one_of_weight_zero8 mask_lo hw_lo]
            cases z (Fin.last k) <;> decide
          · exact Z8FourSpan.fourMonom (fun _ => false)
              (by rw [maskWeight_all_false8]; exact Nat.le_refl 0)
      | succ d' =>
        have hih := ih mask_lo u_lo d' hw_lo
        cases hul : u (Fin.last k)
        · apply Z8FourSpan.mod8_congr _ (Z8FourSpan_mulLast hih)
          intro z
          simp only [xorDeriv, monomF2, hlast, ↓reduceIte, mask_lo, u_lo]
          unfold vecXor; simp only [hul, Bool.xor_false]
          have h1 : boolToInt (z (Fin.last k)) *
                (4 * monomF2 (fun i => mask i.castSucc) (fun i => xor (z i.castSucc) (u i.castSucc)) -
                 4 * monomF2 (fun i => mask i.castSucc) (fun i => z i.castSucc)) =
              4 * (boolToInt (z (Fin.last k)) *
                monomF2 (fun i => mask i.castSucc) (fun i => xor (z i.castSucc) (u i.castSucc))) -
              4 * (boolToInt (z (Fin.last k)) *
                monomF2 (fun i => mask i.castSucc) (fun i => z i.castSucc)) := by grind
          rw [h1]
        · have h1 : Z8FourSpan (d' + 1) (fun z : VecF2 (k + 1) => 4 * monomF2 mask_lo (fun i => z i.castSucc)) :=
            Z8FourSpan_lift (Z8FourSpan.fourMonom mask_lo (by omega))
          have h2 : Z8FourSpan (d' + 1) (fun z : VecF2 (k + 1) =>
              xorDeriv u_lo (fun x => 4 * monomF2 mask_lo x) (fun i => z i.castSucc)) :=
            Z8FourSpan_mono (Nat.le_succ d') (Z8FourSpan_lift hih)
          have h3 : Z8FourSpan (d' + 1) (fun z : VecF2 (k + 1) =>
              (-1 : Int) * (boolToInt (z (Fin.last k)) *
                xorDeriv u_lo (fun x => 4 * monomF2 mask_lo x) (fun i => z i.castSucc))) :=
            Z8FourSpan.smul (-1) (Z8FourSpan_mulLast hih)
          apply Z8FourSpan.mod8_congr _ (Z8FourSpan.add (Z8FourSpan.add h1 h2) h3)
          intro z
          simp only [xorDeriv, monomF2, hlast, ↓reduceIte, mask_lo, u_lo]
          unfold vecXor; simp only [hul, Bool.xor_true]
          cases z (Fin.last k) <;>
            simp only [boolToInt, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                       Int.zero_mul, Int.one_mul, Int.mul_zero] <;> omega

private theorem xorDeriv_twoMonom_drop {k : Nat} (mask : Fin k → Bool) (u : VecF2 k)
    (hw : 1 ≤ maskWeight mask) :
    Z8TwoSpan (maskWeight mask) (xorDeriv u (fun x => 2 * monomF2 mask x)) := by
  induction k with
  | zero => simp [maskWeight] at hw
  | succ k ih =>
    let mask_lo : Fin k → Bool := fun i => mask i.castSucc
    let u_lo : VecF2 k := fun i => u i.castSucc
    cases hlast : mask (Fin.last k)
    · have hw_eq : maskWeight mask = maskWeight mask_lo := by simp [maskWeight, hlast, mask_lo]
      have hih := ih mask_lo u_lo (by omega)
      rw [hw_eq]
      apply Z8TwoSpan.mod8_congr _ (Z8TwoSpan_lift hih)
      intro z
      simp only [xorDeriv, monomF2, hlast, Bool.false_eq_true, ↓reduceIte, Int.one_mul, vecXor,
                 mask_lo, u_lo]; rfl
    · have hw_eq : maskWeight mask = maskWeight mask_lo + 1 := by simp [maskWeight, hlast, mask_lo]
      by_cases hw0 : maskWeight mask_lo = 0
      · cases hul : u (Fin.last k)
        · apply Z8TwoSpan.mod8_congr (F := fun _ => 2 * (0 : Int))
          · intro z
            simp only [xorDeriv, monomF2, hlast, ↓reduceIte, vecXor, hul, Bool.xor_false]
            rw [monomF2_eq_one_of_weight_zero8 mask_lo hw0,
                monomF2_eq_one_of_weight_zero8 mask_lo hw0]
            omega
          · exact Z8TwoSpan.constEven 0
        · apply Z8TwoSpan.mod8_congr (F := fun z => (2 * (1 : Int)) + (-1 : Int) * (4 * monomF2 mask z))
          · intro z
            simp only [xorDeriv, monomF2, hlast, ↓reduceIte, vecXor, hul, Bool.xor_true]
            rw [monomF2_eq_one_of_weight_zero8 mask_lo hw0,
                monomF2_eq_one_of_weight_zero8 mask_lo hw0]
            cases z (Fin.last k) <;> simp [boolToInt]
          · exact Z8TwoSpan.add (Z8TwoSpan.constEven 1)
              (Z8TwoSpan.smul (-1) (Z8TwoSpan.fourMonom mask (Nat.le_refl _)))
      · have hw_pos : 1 ≤ maskWeight mask_lo := by omega
        have hih := ih mask_lo u_lo hw_pos
        rw [hw_eq]
        cases hul : u (Fin.last k)
        · apply Z8TwoSpan.mod8_congr _ (Z8TwoSpan_mulLast hw_pos hih)
          intro z
          simp only [xorDeriv, monomF2, hlast, ↓reduceIte, mask_lo, u_lo]
          unfold vecXor; simp only [hul, Bool.xor_false]
          have h1 : boolToInt (z (Fin.last k)) *
                (2 * monomF2 (fun i => mask i.castSucc) (fun i => xor (z i.castSucc) (u i.castSucc)) -
                 2 * monomF2 (fun i => mask i.castSucc) (fun i => z i.castSucc)) =
              2 * (boolToInt (z (Fin.last k)) *
                monomF2 (fun i => mask i.castSucc) (fun i => xor (z i.castSucc) (u i.castSucc))) -
              2 * (boolToInt (z (Fin.last k)) *
                monomF2 (fun i => mask i.castSucc) (fun i => z i.castSucc)) := by grind
          rw [h1]
        · have h1 : Z8TwoSpan (maskWeight mask_lo + 1) (fun z : VecF2 (k + 1) =>
              (-1 : Int) * (4 * monomF2 mask z)) :=
            Z8TwoSpan.smul (-1) (Z8TwoSpan.fourMonom mask (by omega))
          have h2 : Z8TwoSpan (maskWeight mask_lo + 1) (fun z : VecF2 (k + 1) =>
              2 * monomF2 mask_lo (fun i => z i.castSucc)) :=
            Z8TwoSpan_lift (Z8TwoSpan.twoMonom mask_lo (Nat.le_refl _))
          have h3 : Z8TwoSpan (maskWeight mask_lo + 1) (fun z : VecF2 (k + 1) =>
              xorDeriv u_lo (fun x => 2 * monomF2 mask_lo x) (fun i => z i.castSucc)) :=
            Z8TwoSpan_mono (Nat.le_succ _) (Z8TwoSpan_lift hih)
          have h4 : Z8TwoSpan (maskWeight mask_lo + 1) (fun z : VecF2 (k + 1) =>
              (-1 : Int) * (boolToInt (z (Fin.last k)) *
                xorDeriv u_lo (fun x => 2 * monomF2 mask_lo x) (fun i => z i.castSucc))) :=
            Z8TwoSpan.smul (-1) (Z8TwoSpan_mulLast hw_pos hih)
          apply Z8TwoSpan.mod8_congr _ (Z8TwoSpan.add (Z8TwoSpan.add (Z8TwoSpan.add h1 h2) h3) h4)
          intro z
          simp only [xorDeriv, monomF2, hlast, ↓reduceIte, mask_lo, u_lo]
          unfold vecXor; simp only [hul, Bool.xor_true]
          cases z (Fin.last k) <;>
            simp only [boolToInt, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                       Int.zero_mul, Int.one_mul, Int.mul_zero] <;> omega

private theorem xorDeriv_oneMonom_drop {k : Nat} (mask : Fin k → Bool) (u : VecF2 k)
    (hw : 1 ≤ maskWeight mask) :
    Z8WeightSpan (maskWeight mask + 1) (xorDeriv u (fun x => monomF2 mask x)) := by
  induction k with
  | zero => simp [maskWeight] at hw
  | succ k ih =>
    let mask_lo : Fin k → Bool := fun i => mask i.castSucc
    let u_lo : VecF2 k := fun i => u i.castSucc
    cases hlast : mask (Fin.last k)
    · have hw_eq : maskWeight mask = maskWeight mask_lo := by simp [maskWeight, hlast, mask_lo]
      have hih := ih mask_lo u_lo (by omega)
      rw [hw_eq]
      apply Z8WeightSpan.mod8_congr _ (Z8WeightSpan_lift hih)
      intro z
      simp only [xorDeriv, monomF2, hlast, Bool.false_eq_true, ↓reduceIte, Int.one_mul, vecXor,
                 mask_lo, u_lo]; rfl
    · have hw_eq : maskWeight mask = maskWeight mask_lo + 1 := by simp [maskWeight, hlast, mask_lo]
      by_cases hw0 : maskWeight mask_lo = 0
      · cases hul : u (Fin.last k)
        · apply Z8WeightSpan.mod8_congr (F := fun _ => 0)
          · intro z
            simp only [xorDeriv, monomF2, hlast, ↓reduceIte, vecXor, hul, Bool.xor_false]
            rw [monomF2_eq_one_of_weight_zero8 mask_lo hw0,
                monomF2_eq_one_of_weight_zero8 mask_lo hw0]
            omega
          · exact Z8WeightSpan.const 0
        · apply Z8WeightSpan.mod8_congr (F := fun z => (1 : Int) + (-1 : Int) * (2 * monomF2 mask z))
          · intro z
            simp only [xorDeriv, monomF2, hlast, ↓reduceIte, vecXor, hul, Bool.xor_true]
            rw [monomF2_eq_one_of_weight_zero8 mask_lo hw0,
                monomF2_eq_one_of_weight_zero8 mask_lo hw0]
            cases z (Fin.last k) <;> simp [boolToInt]
          · exact Z8WeightSpan.add (Z8WeightSpan.const 1)
              (Z8WeightSpan.smul (-1) (Z8WeightSpan.twoMonom mask (Nat.le_refl _)))
      · have hw_pos : 1 ≤ maskWeight mask_lo := by omega
        have hih := ih mask_lo u_lo hw_pos
        rw [hw_eq]
        cases hul : u (Fin.last k)
        · apply Z8WeightSpan.mod8_congr _ (Z8WeightSpan_mulLast (by omega) hih)
          intro z
          simp only [xorDeriv, monomF2, hlast, ↓reduceIte, mask_lo, u_lo]
          unfold vecXor; simp only [hul, Bool.xor_false]
          rw [Int.mul_sub]
        · have h1 : Z8WeightSpan (maskWeight mask_lo + 2) (fun z : VecF2 (k + 1) =>
              (-1 : Int) * (2 * monomF2 mask z)) :=
            Z8WeightSpan.smul (-1) (Z8WeightSpan.twoMonom mask (by omega))
          have h2 : Z8WeightSpan (maskWeight mask_lo + 2) (fun z : VecF2 (k + 1) =>
              monomF2 mask_lo (fun i => z i.castSucc)) :=
            Z8WeightSpan_lift (Z8WeightSpan.oneMonom mask_lo (Nat.le_refl _))
          have h3 : Z8WeightSpan (maskWeight mask_lo + 2) (fun z : VecF2 (k + 1) =>
              xorDeriv u_lo (fun x => monomF2 mask_lo x) (fun i => z i.castSucc)) :=
            Z8WeightSpan_mono (Nat.le_succ _) (Z8WeightSpan_lift hih)
          have h4 : Z8WeightSpan (maskWeight mask_lo + 2) (fun z : VecF2 (k + 1) =>
              (-1 : Int) * (boolToInt (z (Fin.last k)) *
                xorDeriv u_lo (fun x => monomF2 mask_lo x) (fun i => z i.castSucc))) :=
            Z8WeightSpan.smul (-1) (Z8WeightSpan_mulLast (by omega) hih)
          apply Z8WeightSpan.mod8_congr _ (Z8WeightSpan.add (Z8WeightSpan.add (Z8WeightSpan.add h1 h2) h3) h4)
          intro z
          simp only [xorDeriv, monomF2, hlast, ↓reduceIte, mask_lo, u_lo]
          unfold vecXor; simp only [hul, Bool.xor_true]
          cases z (Fin.last k) <;>
            simp only [boolToInt, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                       Int.zero_mul, Int.one_mul, Int.mul_zero] <;> omega

/-- Theorem 14(7) (Exact `Z/8Z`-Weight Drop Under XOR Discrete Derivatives — Lemma M1.1(1)):
    For every `k, W`, `u ∈ F_2^k`, and `F : F_2^k -> Z`:
    - `F ∈ W^{(3)}_0  ->  Δ_u F ≡ 0 (mod 8)`;
    - `F ∈ W^{(3)}_{W+1}  ->  Δ_u F ∈ W^{(3)}_W`. -/
theorem thm14_z8_weight_deriv_drop {k : Nat} (u : VecF2 k) :
    (∀ F, Z8WeightSpan 0 F → ∀ z, xorDeriv u F z % 8 = 0) ∧
    (∀ W F, Z8WeightSpan (W + 1) F → Z8WeightSpan W (xorDeriv u F)) := by
  constructor
  · intro F hF
    induction hF with
    | const c => intro z; simp [xorDeriv]
    | fourMonom mask hm =>
      have hw0 : maskWeight mask = 0 := Nat.eq_zero_of_le_zero hm
      intro z; simp only [xorDeriv, monomF2_eq_one_of_weight_zero8 mask hw0]; decide
    | twoMonom _ hm => omega
    | oneMonom _ hm => omega
    | add _ _ ih1 ih2 =>
      intro z; have h1 := ih1 z; have h2 := ih2 z; simp only [xorDeriv] at h1 h2 ⊢; omega
    | @smul c F1 _ ih =>
      intro z; have h1 := ih z; simp only [xorDeriv] at h1 ⊢
      rw [← Int.mul_sub, Int.mul_emod, h1, Int.mul_zero, Int.zero_emod]
    | mod8_congr hcong _ ih =>
      intro z; have h1 := ih z; have ha := hcong (vecXor z u); have hb := hcong z
      simp only [xorDeriv] at h1 ⊢; omega
  · intro W F hF
    induction hF with
    | const c =>
      apply Z8WeightSpan.mod8_congr (F := fun _ => 0)
      · intro z; simp [xorDeriv]
      · exact Z8WeightSpan.const 0
    | fourMonom mask hm =>
      cases hw : maskWeight mask with
      | zero =>
        apply Z8WeightSpan.mod8_congr (F := fun _ => 0)
        · intro z; simp [xorDeriv, monomF2_eq_one_of_weight_zero8 mask hw]
        · exact Z8WeightSpan.const 0
      | succ d =>
        exact Z8WeightSpan_mono (by omega) (Z8FourSpan_toWeight (xorDeriv_fourMonom_drop mask u d hw))
    | twoMonom mask hm =>
      by_cases hw0 : maskWeight mask = 0
      · apply Z8WeightSpan.mod8_congr (F := fun _ => 0)
        · intro z; simp [xorDeriv, monomF2_eq_one_of_weight_zero8 mask hw0]
        · exact Z8WeightSpan.const 0
      · exact Z8WeightSpan_mono (by omega) (Z8TwoSpan_toWeight (xorDeriv_twoMonom_drop mask u (by omega)))
    | oneMonom mask hm =>
      by_cases hw0 : maskWeight mask = 0
      · apply Z8WeightSpan.mod8_congr (F := fun _ => 0)
        · intro z; simp [xorDeriv, monomF2_eq_one_of_weight_zero8 mask hw0]
        · exact Z8WeightSpan.const 0
      · exact Z8WeightSpan_mono (by omega) (xorDeriv_oneMonom_drop mask u (by omega))
    | @add F1 G1 _ _ ih1 ih2 =>
      apply Z8WeightSpan.mod8_congr (F := fun z => xorDeriv u F1 z + xorDeriv u G1 z)
      · intro z; simp only [xorDeriv]; omega
      · exact Z8WeightSpan.add ih1 ih2
    | @smul c F1 _ ih =>
      apply Z8WeightSpan.mod8_congr (F := fun z => c * xorDeriv u F1 z)
      · intro z; simp only [xorDeriv]; rw [Int.mul_sub]
      · exact Z8WeightSpan.smul c ih
    | mod8_congr hcong _ ih =>
      apply Z8WeightSpan.mod8_congr _ ih
      intro z; have ha := hcong (vecXor z u); have hb := hcong z; simp only [xorDeriv]; omega

/-- Theorem 14(8) (`Z/8Z` `(W+1)`-Fold Annihilation & `4g` / `2g` Degree Extraction — Lemma M1.1(1)):
    1. Every `F ∈ W^{(3)}_W` satisfies `Δ_{u_0} ... Δ_{u_W} F ≡ 0 (mod 8)`;
    2. `2g ∈ W^{(3)}_W -> Δ^{W+1} g ≡ 0 (mod 4)`;
    3. `4g ∈ W^{(3)}_W -> Δ^{W+1} g ≡ 0 (mod 2)` (`deg_{F_2}(g) <= W`). -/
theorem thm14_z8_weight_annihilated_and_div_bounds {k : Nat} (W : Nat) :
    (∀ F, Z8WeightSpan W F → ∀ (us : Fin (W + 1) → VecF2 k) (z : VecF2 k),
      xorDerivIter (W + 1) us F z % 8 = 0) ∧
    (∀ g, Z8WeightSpan W (fun x => 2 * g x) → ∀ (us : Fin (W + 1) → VecF2 k) (z : VecF2 k),
      xorDerivIter (W + 1) us g z % 4 = 0) ∧
    (∀ g, Z8WeightSpan W (fun x => 4 * g x) → ∀ (us : Fin (W + 1) → VecF2 k) (z : VecF2 k),
      xorDerivIter (W + 1) us g z % 2 = 0) := by
  have hann : ∀ W' (F : VecF2 k → Int), Z8WeightSpan W' F →
      ∀ (us : Fin (W' + 1) → VecF2 k) (z : VecF2 k),
      xorDerivIter (W' + 1) us F z % 8 = 0 := by
    intro W'
    induction W' with
    | zero =>
      intro F hF us z
      simp only [xorDerivIter]
      exact (thm14_z8_weight_deriv_drop (us (Fin.last 0))).1 F hF z
    | succ W' ih =>
      intro F hF us z
      simp only [xorDerivIter]
      exact ih (xorDeriv (us (Fin.last (W' + 1))) F)
        ((thm14_z8_weight_deriv_drop (us (Fin.last (W' + 1)))).2 W' F hF)
        (fun i => us i.castSucc) z
  refine ⟨hann W, ?_, ?_⟩
  · intro g hg us z
    have h8 := hann W (fun x => 2 * g x) hg us z
    rw [lem_z4_deriv_two_mul] at h8
    omega
  · intro g hg us z
    have h8 := hann W (fun x => 4 * g x) hg us z
    have h4 : xorDerivIter (W + 1) us (fun x => 4 * g x) z = 4 * xorDerivIter (W + 1) us g z := by
      have h2a := lem_z4_deriv_two_mul (W + 1) us (fun x => 2 * g x) z
      have h2b := lem_z4_deriv_two_mul (W + 1) us g z
      have heq : (fun x => 4 * g x) = (fun x => 2 * (2 * g x)) := funext (fun x => by omega)
      rw [heq, h2a, h2b]; omega
    rw [h4] at h8
    omega

/-- Cyclic abelian group `Z / m Z` on `Fin m` (`m > 0`). -/
@[instance_reducible]
def zmodAbGroup (m : Nat) (hm : 0 < m) : AbGroup (Fin m) where
  hzero := ⟨0, hm⟩
  hadd a b := ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  hneg a := ⟨(m - a.val) % m, Nat.mod_lt _ hm⟩
  add_assoc a b c := Fin.ext (by
    show ((a.val + b.val) % m + c.val) % m = (a.val + (b.val + c.val) % m) % m
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  add_comm a b := Fin.ext (by show (a.val + b.val) % m = (b.val + a.val) % m; rw [Nat.add_comm])
  zero_add a := Fin.ext (by show (0 + a.val) % m = a.val; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt])
  add_left_neg a := Fin.ext (by
    show ((m - a.val) % m + a.val) % m = 0
    have hlt := a.isLt
    rw [Nat.mod_add_mod]
    have hsum : m - a.val + a.val = m := by omega
    rw [hsum, Nat.mod_self])

private theorem dense_vanish_zero {N : Nat} {H : Type u} [AbGroup H] [DecidableEq H]
    (G : FinAbGroup N) (W : Fin N → Bool) (D : Nat) (Φ : Fin N → H)
    (hdeg : HasDerivDegree G D Φ)
    (hvan : ∀ w, W w = true → Φ w = AbGroup.hzero)
    (hdense : 2 ^ D * (N - countFin W) < N) :
    ∀ x, Φ x = AbGroup.hzero := by
  intro x
  by_cases hx : Φ x = AbGroup.hzero
  · exact hx
  · exfalso
    have hnz := lemma7_3_discrete_deriv_zero_set_bound G D Φ hdeg ⟨x, hx⟩
    have hmono : countNonZero Φ ≤ countFin (fun w => !W w) := by
      apply countFin_mono; intro w hw
      simp only [decide_eq_true_eq] at hw
      cases hWw : W w
      · rfl
      · exact absurd (hvan w hWw) hw
    have hcomp : countFin (fun w => !W w) = N - countFin W := by
      have := countFin_add_not W; omega
    rw [hcomp] at hmono
    have hmul : 2 ^ D * countNonZero Φ ≤ 2 ^ D * (N - countFin W) := Nat.mul_le_mul_left _ hmono
    omega

/-- Theorem 14(9) (Qubit `GSC_2(n)` 3-Layer `mod 2 -> mod 4 -> mod 8` Bootstrap & Weight-18 Closure —
    Lemma M1.1(3) & Theorem M1.2 Steps 4-5):
    1. Exact Lemma M1.1(3) layered substitution ceiling:
         `max(3*(2*1 + 1), max(2*(2*3 + 3), 1*(2*5 + 5))) = 18`;
    2. On ANY finite abelian group `G` of order `N` with good subset `W` of density `> 1 - 2^{-18}`
       (`2^18 * (N - |W|) < N`), EVERY layer of the bootstrap upgrades from `W` to 100% of `G`:
       - Layer 1 (mod 2, deg 2): `E_2 : G -> Z/2Z` vanishes globally;
       - Layer 2 (mod 4, deg 6): `E_4 : G -> Z/4Z` vanishes globally;
       - Layer 3 (mod 8, deg 12): `E_8 : G -> Z/8Z` vanishes globally;
       - Final Closure (mod 8, deg 18): `E_18 : G -> Z/8Z` vanishes globally! -/
theorem thm14_qubit_gsc_3layer_bootstrap {N : Nat} (G : FinAbGroup N) (W : Fin N → Bool)
    (h18 : 2 ^ 18 * (N - countFin W) < N) :
    Nat.max (3 * (2 * 1 + 1)) (Nat.max (2 * (2 * 3 + 3)) (1 * (2 * 5 + 5))) = 18 ∧
    (∀ (E2 : Fin N → Fin 2),
      @HasDerivDegree (Fin 2) (zmodAbGroup 2 (by decide)) N G 2 E2 →
      (∀ w, W w = true → E2 w = ⟨0, by decide⟩) → ∀ x, E2 x = ⟨0, by decide⟩) ∧
    (∀ (E4 : Fin N → Fin 4),
      @HasDerivDegree (Fin 4) (zmodAbGroup 4 (by decide)) N G 6 E4 →
      (∀ w, W w = true → E4 w = ⟨0, by decide⟩) → ∀ x, E4 x = ⟨0, by decide⟩) ∧
    (∀ (E8 : Fin N → Fin 8),
      @HasDerivDegree (Fin 8) (zmodAbGroup 8 (by decide)) N G 12 E8 →
      (∀ w, W w = true → E8 w = ⟨0, by decide⟩) → ∀ x, E8 x = ⟨0, by decide⟩) ∧
    (∀ (E18 : Fin N → Fin 8),
      @HasDerivDegree (Fin 8) (zmodAbGroup 8 (by decide)) N G 18 E18 →
      (∀ w, W w = true → E18 w = ⟨0, by decide⟩) → ∀ x, E18 x = ⟨0, by decide⟩) := by
  have h2 : 2 ^ 2 * (N - countFin W) < N := by
    have : 2 ^ 2 ≤ 2 ^ 18 := by decide
    have := Nat.mul_le_mul_right (N - countFin W) this; omega
  have h6 : 2 ^ 6 * (N - countFin W) < N := by
    have : 2 ^ 6 ≤ 2 ^ 18 := by decide
    have := Nat.mul_le_mul_right (N - countFin W) this; omega
  have h12 : 2 ^ 12 * (N - countFin W) < N := by
    have : 2 ^ 12 ≤ 2 ^ 18 := by decide
    have := Nat.mul_le_mul_right (N - countFin W) this; omega
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro E2 hd hv; exact @dense_vanish_zero N (Fin 2) (zmodAbGroup 2 (by decide)) _ G W 2 E2 hd hv h2
  · intro E4 hd hv; exact @dense_vanish_zero N (Fin 4) (zmodAbGroup 4 (by decide)) _ G W 6 E4 hd hv h6
  · intro E8 hd hv; exact @dense_vanish_zero N (Fin 8) (zmodAbGroup 8 (by decide)) _ G W 12 E8 hd hv h12
  · intro E18 hd hv; exact @dense_vanish_zero N (Fin 8) (zmodAbGroup 8 (by decide)) _ G W 18 E18 hd hv h18

section NilpotentQuartic
variable {R : Type u} [CommRingTwoCancel R]

/-- Matrix-vector product `(A v)_i = ∑_j A_{ij} v_j`. -/
def matVec {n : Nat} (A : Mat R n) (v : Fin n → R) : Fin n → R :=
  fun i => sumFin (fun j => rmul (A i j) (v j))

private theorem matAdd_zero_right {n : Nat} (A : Mat R n) : matAdd A (matZero n) = A :=
  matExt (fun i j => radd_zero (A i j))

private theorem matAdd_zero_left {n : Nat} (A : Mat R n) : matAdd (matZero n) A = A :=
  matExt (fun i j => CommRingTwoCancel.zero_add (A i j))

private theorem matZero_mul {n : Nat} (A : Mat R n) : matMul (matZero n) A = matZero n := by
  apply matExt; intro i j
  simp only [matMul, matZero]
  rw [sumFin_congr (fun k => rzero_mul (A k j)), sumFin_zero]

private theorem matMul_add_left {n : Nat} (A B C : Mat R n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  apply matExt; intro i j
  simp only [matMul, matAdd, ← sumFin_add]
  exact sumFin_congr (fun k => CommRingTwoCancel.left_distrib (A i k) (B k j) (C k j))

private theorem matMul_add_right {n : Nat} (A B C : Mat R n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  apply matExt; intro i j
  simp only [matMul, matAdd, ← sumFin_add]
  exact sumFin_congr (fun k => right_distrib (A i k) (B i k) (C k j))

private theorem matTranspose_zero {n : Nat} : matTranspose (matZero n : Mat R n) = matZero n := rfl

/-- Theorem 14(10) (Nilpotent Quartic-Cancellation Identity — Lemma G3(2), ALL odd `p >= 3` /
    ANY `CommRingTwoCancel R`, ANY dimension `n`):
    From `N_1 N_3 = 0` and the nilpotency `(1, 2)`-block identity
      `-N_1^T H_2 + (I - N_1^T) H_1 N_2 = 0`:
    1. `N_3^T H_1 N_2 = 0` identically;
    2. For ANY vector `q` written as `q = N_2 v = N_3 v` (e.g. `q = Q_w(x) ∈ im(N_X(w, x))`),
       `q^T H_1 q = 0`, killing the unique degree-4 term of `Q_{w, d}(Φ(x, w))`! -/
theorem thm14_nilpotent_quartic_cancellation {n : Nat}
    (N1 N2 N3 H1 H2 : Mat R n)
    (h13 : matMul N1 N3 = matZero n)
    (hblock : matAdd (matNeg (matMul (matTranspose N1) H2))
                     (matMul (matMul (matAdd (matId n) (matNeg (matTranspose N1))) H1) N2) =
              matZero n) :
    matMul (matMul (matTranspose N3) H1) N2 = matZero n ∧
    ∀ (v : Fin n → R) (q : Fin n → R),
      q = matVec N2 v → q = matVec N3 v → quadForm H1 q = rzero := by
  have h31T : matMul (matTranspose N3) (matTranspose N1) = matZero n := by
    rw [← matTranspose_mul, h13, matTranspose_zero]
  have hN3HN2 : matMul (matMul (matTranspose N3) H1) N2 = matZero n := by
    have hmul := congrArg (matMul (matTranspose N3)) hblock
    rw [matMul_add_left, matMul_neg, ← matMul_assoc (matTranspose N3) (matTranspose N1) H2,
        h31T, matZero_mul] at hmul
    have hneg0 : matNeg (matZero n : Mat R n) = matZero n := matExt (fun _ _ => rneg_zero)
    rw [hneg0, matAdd_zero_left] at hmul
    rw [← matMul_assoc, ← matMul_assoc, matMul_add_left, matMul_id, matMul_neg, h31T, hneg0,
        matAdd_zero_right] at hmul
    have hzr : matMul (matTranspose N3) (matZero n) = matZero n := by
      apply matExt; intro i j; simp only [matMul, matZero]
      rw [sumFin_congr (fun k => rmul_zero _), sumFin_zero]
    rw [hzr] at hmul
    exact hmul
  refine ⟨hN3HN2, ?_⟩
  intro v q hq2 hq3
  have hquad : quadForm H1 q =
      sumFin (fun a => sumFin (fun b => rmul (v a) (rmul (matMul (matMul (matTranspose N3) H1) N2 a b) (v b)))) := by
    simp only [quadForm, matMul, matTranspose]
    conv => lhs; arg 1; ext i; arg 1; ext j; arg 1; rw [hq3]; simp only [matVec]
    conv => lhs; arg 1; ext i; arg 1; ext j; arg 2; arg 2; rw [hq2]; simp only [matVec]
    -- Expand: ∑_i ∑_j (∑_a N3_{ia} v_a) (H1_{ij} (∑_b N2_{jb} v_b))
    calc sumFin (fun i => sumFin (fun j =>
            rmul (sumFin (fun a => rmul (N3 i a) (v a)))
                 (rmul (H1 i j) (sumFin (fun b => rmul (N2 j b) (v b))))))
        = sumFin (fun i => sumFin (fun j =>
            sumFin (fun a => sumFin (fun b =>
              rmul (rmul (N3 i a) (v a)) (rmul (H1 i j) (rmul (N2 j b) (v b))))))) := by
            apply sumFin_congr; intro i; apply sumFin_congr; intro j
            rw [← sumFin_mul_right]
            apply sumFin_congr; intro a
            rw [← sumFin_mul_left, ← sumFin_mul_left]
      _ = sumFin (fun i => sumFin (fun a => sumFin (fun j => sumFin (fun b =>
            rmul (rmul (N3 i a) (v a)) (rmul (H1 i j) (rmul (N2 j b) (v b))))))) := by
            apply sumFin_congr; intro i; exact sumFin_comm _
      _ = sumFin (fun a => sumFin (fun i => sumFin (fun b => sumFin (fun j =>
            rmul (rmul (N3 i a) (v a)) (rmul (H1 i j) (rmul (N2 j b) (v b))))))) := by
            rw [sumFin_comm]; apply sumFin_congr; intro a; apply sumFin_congr; intro i; exact sumFin_comm _
      _ = sumFin (fun a => sumFin (fun b => sumFin (fun i => sumFin (fun j =>
            rmul (rmul (N3 i a) (v a)) (rmul (H1 i j) (rmul (N2 j b) (v b))))))) := by
            apply sumFin_congr; intro a; exact sumFin_comm _
      _ = sumFin (fun a => sumFin (fun b =>
            rmul (v a) (rmul (sumFin (fun j => rmul (sumFin (fun i => rmul (N3 i a) (H1 i j))) (N2 j b))) (v b)))) := by
            apply sumFin_congr; intro a; apply sumFin_congr; intro b
            rw [← sumFin_mul_right, ← sumFin_mul_left, sumFin_comm]
            apply sumFin_congr; intro j
            rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_left]
            apply sumFin_congr; intro i
            -- Rearrange: (N3 i a * v a) * (H1 i j * (N2 j b * v b)) = v a * (((N3 i a * H1 i j) * N2 j b) * v b)
            calc rmul (rmul (N3 i a) (v a)) (rmul (H1 i j) (rmul (N2 j b) (v b)))
                = rmul (rmul (v a) (N3 i a)) (rmul (H1 i j) (rmul (N2 j b) (v b))) := by
                    rw [CommRingTwoCancel.mul_comm (N3 i a) (v a)]
              _ = rmul (v a) (rmul (N3 i a) (rmul (H1 i j) (rmul (N2 j b) (v b)))) :=
                    CommRingTwoCancel.mul_assoc _ _ _
              _ = rmul (v a) (rmul (rmul (rmul (N3 i a) (H1 i j)) (N2 j b)) (v b)) := by
                    simp only [CommRingTwoCancel.mul_assoc]
  rw [hquad, hN3HN2]
  simp only [matZero]
  rw [sumFin_congr (fun a => by
    rw [sumFin_congr (fun b => by rw [rzero_mul, rmul_zero]), sumFin_zero]), sumFin_zero]

end NilpotentQuartic

end Theorem14

-- ============================================================================
-- SECTION 3: THEOREM 15 — 20-LINE WORLD-1 COLLAPSE CORES (ALL PRIMES p >= 2)
-- ============================================================================

section Theorem15

/-- Theorem 15(1) (Exact Operator Conjugation Law — Theorem W1-Collapse Step 1, ALL `p >= 2`):
    In ANY `StarScalarMonoid K A`, given unitaries `M, M'` with `M M' = β • M_sum` (unit scalar `β`),
    `C := M' W_g (M')*`, and `C_new := M C M*`:
    1. `C_new = M_sum W_g M_sum*` (scalar `β` cancels identically!);
    2. `M* (C_new V C_new*) M = C (M* V M) C*` for EVERY operator `V`! -/
theorem thm15_exact_operator_conjugation_law {K : Type u} {A : Type v}
    (M : StarScalarMonoid K A)
    {β : K} {U U' Usum Wg V : A}
    (hβ : M.kmul β (M.kstar β) = M.kone)
    (hUL : M.amul (M.astar U) U = M.aone)
    (hprod : M.amul U U' = M.asmul β Usum) :
    let C := conjBy M U' Wg
    let Cnew := conjBy M U C
    Cnew = conjBy M Usum Wg ∧
    M.amul (M.amul (M.astar U) (conjBy M Cnew V)) U =
      conjBy M C (M.amul (M.amul (M.astar U) V) U) := by
  intro C Cnew
  constructor
  · simp only [Cnew, C, conjBy, M.amul_assoc]
    have hL : M.amul U (M.amul U' (M.amul Wg (M.amul (M.astar U') (M.astar U)))) =
              M.amul (M.amul (M.amul U U') Wg) (M.astar (M.amul U U')) := by
      simp only [M.astar_mul, M.amul_assoc]
    rw [hL, hprod, M.astar_smul, M.asmul_mul, M.amul_asmul, M.asmul_mul, M.asmul_smul,
        M.kmul_comm (M.kstar β) β, hβ, M.asmul_one]
    simp only [M.amul_assoc]
  · simp only [Cnew, conjBy, M.astar_mul, M.astar_star]
    calc M.amul (M.amul (M.astar U)
                  (M.amul (M.amul (M.amul (M.amul U C) (M.astar U)) V)
                          (M.amul U (M.amul (M.astar C) (M.astar U))))) U
        = M.amul (M.amul (M.astar U) U)
                 (M.amul C (M.amul (M.amul (M.astar U) V)
                           (M.amul U (M.amul (M.astar C) (M.amul (M.astar U) U))))) := by
            simp only [M.amul_assoc]
      _ = M.amul (M.amul C (M.amul (M.amul (M.astar U) V) U)) (M.astar C) := by
            rw [hUL, M.aone_mul, M.amul_aone]; simp only [M.amul_assoc]

/-- Theorem 15(2) (Induced Symplectic Conjugation Law & Normality `H_{a,h} ⊴ G_2^{full}` —
    Theorem W1-Collapse Step 1, ALL primes `p >= 2`):
    Given a `u`-independent symplectic assignment `S(M_{a,h}(u) W_v M_{a,h}(u)*) = S_{a,h,v}`
    and conjugation action `S(C X C*) = S(C) · S(X) · S(C)^{-1}`, equating both evaluations of
    `S(M* (C_new W_v C_new*) M)` directly proves:
      `S_{a',h',g} · S_{-a,-h,v} · S_{a',h',g}^{-1} = S_{-a,-h, S_{a+a',h+h',g} v}`,
    hence every generator of `G_2^{full}` normalizes every subgroup `H_{-a,-h}`! -/
theorem thm15_symplectic_conjugation_law_and_normality
    {K : Type u} {A : Type v} {G : Type w} {Idx Vec : Type z}
    (M : StarScalarMonoid K A)
    (gmul : G → G → G) (ginv : G → G)
    (act : G → Vec → Vec)
    (symp : A → G)
    (Wop : Vec → A)
    (Smap : Idx → Vec → G)
    (negIdx : Idx → Idx) (addIdx : Idx → Idx → Idx)
    (hS_conj : ∀ (C X : A), symp (conjBy M C X) = gmul (gmul (symp C) (symp X)) (ginv (symp C)))
    (hS_smul : ∀ (α : K) (X : A), symp (M.asmul α X) = symp X)
    (hC_W : ∀ (C : A) (v : Vec), ∃ lam : K, conjBy M C (Wop v) = M.asmul lam (Wop (act (symp C) v)))
    (idx idx' : Idx) (g v : Vec)
    (U U' Usum : A) (β : K)
    (hβ : M.kmul β (M.kstar β) = M.kone)
    (hUL : M.amul (M.astar U) U = M.aone)
    (hprod : M.amul U U' = M.asmul β Usum)
    (hU'_symp : symp (conjBy M U' (Wop g)) = Smap idx' g)
    (hUsum_symp : symp (conjBy M Usum (Wop g)) = Smap (addIdx idx idx') g)
    (hUdag_symp : ∀ w : Vec, symp (M.amul (M.amul (M.astar U) (Wop w)) U) = Smap (negIdx idx) w) :
    gmul (gmul (Smap idx' g) (Smap (negIdx idx) v)) (ginv (Smap idx' g)) =
      Smap (negIdx idx) (act (Smap (addIdx idx idx') g) v) ∧
    ∃ w : Vec, gmul (gmul (Smap idx' g) (Smap (negIdx idx) v)) (ginv (Smap idx' g)) =
      Smap (negIdx idx) w := by
  have hop := thm15_exact_operator_conjugation_law M hβ hUL hprod (Wg := Wop g) (V := Wop v)
  let C := conjBy M U' (Wop g)
  let Cnew := conjBy M U C
  have hCnew_eq : Cnew = conjBy M Usum (Wop g) := hop.1
  have hop2 : M.amul (M.amul (M.astar U) (conjBy M Cnew (Wop v))) U =
              conjBy M C (M.amul (M.amul (M.astar U) (Wop v)) U) := hop.2
  have hS_C : symp C = Smap idx' g := hU'_symp
  have hS_Cnew : symp Cnew = Smap (addIdx idx idx') g := by rw [hCnew_eq]; exact hUsum_symp
  obtain ⟨lam, hlam⟩ := hC_W Cnew v
  have hLHS : symp (M.amul (M.amul (M.astar U) (conjBy M Cnew (Wop v))) U) =
              Smap (negIdx idx) (act (Smap (addIdx idx idx') g) v) := by
    rw [hlam, M.amul_asmul, M.asmul_mul, hS_smul, hUdag_symp, hS_Cnew]
  have hRHS : symp (conjBy M C (M.amul (M.amul (M.astar U) (Wop v)) U)) =
              gmul (gmul (Smap idx' g) (Smap (negIdx idx) v)) (ginv (Smap idx' g)) := by
    rw [hS_conj, hS_C, hUdag_symp v]
  have hmain : gmul (gmul (Smap idx' g) (Smap (negIdx idx) v)) (ginv (Smap idx' g)) =
               Smap (negIdx idx) (act (Smap (addIdx idx idx') g) v) := by
    rw [← hRHS, ← hop2, hLHS]
  exact ⟨hmain, act (Smap (addIdx idx idx') g) v, hmain⟩

/-- Finite (possibly non-abelian) group structure on `Fin N`. -/
structure FinGroup (N : Nat) where
  gone : Fin N
  gmul : Fin N → Fin N → Fin N
  ginv : Fin N → Fin N
  mul_assoc : ∀ a b c, gmul (gmul a b) c = gmul a (gmul b c)
  one_mul : ∀ a, gmul gone a = a
  mul_left_inv : ∀ a, gmul (ginv a) a = gone

namespace FinGroup

theorem mul_right_inv {N : Nat} (G : FinGroup N) (a : Fin N) :
    G.gmul a (G.ginv a) = G.gone := by
  have hidemp : ∀ x : Fin N, G.gmul x x = x → x = G.gone := by
    intro x hx
    have h := congrArg (G.gmul (G.ginv x)) hx
    rw [← G.mul_assoc, G.mul_left_inv, G.one_mul] at h
    exact h
  apply hidemp
  calc G.gmul (G.gmul a (G.ginv a)) (G.gmul a (G.ginv a))
      = G.gmul a (G.gmul (G.gmul (G.ginv a) a) (G.ginv a)) := by simp only [G.mul_assoc]
    _ = G.gmul a (G.ginv a) := by rw [G.mul_left_inv, G.one_mul]

theorem mul_one {N : Nat} (G : FinGroup N) (a : Fin N) : G.gmul a G.gone = a := by
  rw [← G.mul_left_inv a, ← G.mul_assoc, G.mul_right_inv, G.one_mul]

theorem inv_inv {N : Nat} (G : FinGroup N) (a : Fin N) : G.ginv (G.ginv a) = a := by
  have h := (G.mul_assoc (G.ginv (G.ginv a)) (G.ginv a) a).symm
  rw [G.mul_left_inv, G.mul_left_inv, G.one_mul, G.mul_one] at h
  exact h

theorem inv_mul {N : Nat} (G : FinGroup N) (a b : Fin N) :
    G.ginv (G.gmul a b) = G.gmul (G.ginv b) (G.ginv a) := by
  have h : G.gmul (G.gmul (G.ginv b) (G.ginv a)) (G.gmul a b) = G.gone := by
    rw [G.mul_assoc, ← G.mul_assoc (G.ginv a) a b, G.mul_left_inv, G.one_mul, G.mul_left_inv]
  have h2 := congrArg (fun x => G.gmul x (G.ginv (G.gmul a b))) h
  rw [G.mul_assoc, G.mul_right_inv, G.mul_one, G.one_mul] at h2
  exact h2.symm

theorem inv_one {N : Nat} (G : FinGroup N) : G.ginv G.gone = G.gone := by
  have h := G.mul_left_inv G.gone
  rw [G.mul_one] at h
  exact h

end FinGroup

/-- Subgroup predicate structure on `FinGroup N`. -/
def IsSubgroup {N : Nat} (G : FinGroup N) (P : Fin N → Bool) : Prop :=
  P G.gone = true ∧
  (∀ x y, P x = true → P y = true → P (G.gmul x y) = true) ∧
  (∀ x, P x = true → P (G.ginv x) = true)

/-- Constructive product subset `P * Q = {z | exists x, x ∈ P ∧ x^{-1} z ∈ Q}`. -/
def subgrpProd {N : Nat} (G : FinGroup N) (P Q : Fin N → Bool) (z : Fin N) : Bool :=
  decide (0 < countFin (fun x => P x && Q (G.gmul (G.ginv x) z)))

/-- Intersection subset `P ∩ Q`. -/
def subgrpInter {N : Nat} (P Q : Fin N → Bool) (x : Fin N) : Bool := P x && Q x

theorem subgrpProd_iff_exists {N : Nat} (G : FinGroup N) (P Q : Fin N → Bool) (z : Fin N) :
    subgrpProd G P Q z = true ↔ ∃ x : Fin N, P x = true ∧ Q (G.gmul (G.ginv x) z) = true := by
  simp only [subgrpProd, decide_eq_true_eq]
  constructor
  · intro hpos
    obtain ⟨x, hx⟩ := exists_of_countFin_pos hpos
    cases hPx : P x <;> cases hQx : Q (G.gmul (G.ginv x) z) <;> simp [hPx, hQx] at hx
    exact ⟨x, hPx, hQx⟩
  · intro ⟨x, hPx, hQx⟩
    have hmono : countFin (fun y : Fin N => decide (y = x)) ≤
                 countFin (fun y => P y && Q (G.gmul (G.ginv y) z)) := by
      apply countFin_mono; intro y hy
      simp only [decide_eq_true_eq] at hy; subst hy; simp [hPx, hQx]
    have h1 := countFin_single_pos x
    omega

/-- Theorem 15(3) (Universal Subgroup Product Cardinality Formula — ALL finite groups `FinGroup N`):
    For ANY finite group `G` on `Fin N` and ANY two subgroups `P, Q ≤ G`,
      `|P| * |Q| = |P * Q| * |P ∩ Q|`
    (100% constructive, zero Choice!). -/
theorem thm15_finGroup_subgroup_product_card {N : Nat} (G : FinGroup N)
    (P Q : Fin N → Bool) (hP : IsSubgroup G P) (hQ : IsSubgroup G Q) :
    countFin P * countFin Q = countFin (subgrpProd G P Q) * countFin (subgrpInter P Q) := by
  let F : Fin N → Fin N → Bool := fun z x => P x && Q (G.gmul (G.ginv x) z)
  have hdouble :
      sumNatFin (fun z => countFin (fun x => F z x)) =
      sumNatFin (fun x => countFin (fun z => F z x)) := by
    have h1 : ∀ z, countFin (fun x => F z x) = sumNatFin (fun x => if F z x then 1 else 0) :=
      fun z => (sumNatFin_bool_eq_countFin _).symm
    have h2 : ∀ x, countFin (fun z => F z x) = sumNatFin (fun z => if F z x then 1 else 0) :=
      fun x => (sumNatFin_bool_eq_countFin _).symm
    rw [sumNatFin_congr h1, sumNatFin_comm, ← sumNatFin_congr h2]
  have hRHS : sumNatFin (fun x => countFin (fun z => F z x)) = countFin P * countFin Q := by
    rw [← sumNatFin_ite_const P (countFin Q)]
    apply sumNatFin_congr; intro x
    cases hPx : P x
    · simp only [F, hPx, Bool.false_and, Bool.false_eq_true, ↓reduceIte, countFin_all_false]
    · simp only [F, hPx, Bool.true_and, ↓reduceIte]
      exact countFin_bijection
        (fun z => G.gmul (G.ginv x) z) (fun y => G.gmul x y)
        (fun z => by rw [← G.mul_assoc, G.mul_right_inv, G.one_mul])
        (fun y => by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]) Q
  have hLHS : sumNatFin (fun z => countFin (fun x => F z x)) =
              countFin (subgrpProd G P Q) * countFin (subgrpInter P Q) := by
    rw [← sumNatFin_ite_const (subgrpProd G P Q) (countFin (subgrpInter P Q))]
    apply sumNatFin_congr; intro z
    cases hz : subgrpProd G P Q z
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : ¬ (0 < countFin (fun x => F z x)) := by
        simp only [subgrpProd, decide_eq_false_iff_not] at hz; exact hz
      omega
    · simp only [↓reduceIte]
      obtain ⟨x0, hx0P, hx0Q⟩ := (subgrpProd_iff_exists G P Q z).mp hz
      have hbij := countFin_bijection
        (fun u => G.gmul x0 u) (fun x => G.gmul (G.ginv x0) x)
        (fun u => by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul])
        (fun x => by rw [← G.mul_assoc, G.mul_right_inv, G.one_mul])
        (fun x => F z x)
      rw [← hbij]
      apply countFin_congr; intro u
      simp only [F, subgrpInter]
      have hiff : (P (G.gmul x0 u) = true ∧ Q (G.gmul (G.ginv (G.gmul x0 u)) z) = true) ↔
                  (P u = true ∧ Q u = true) := by
        constructor
        · intro ⟨h1, h2⟩
          have huP : P u = true := by
            have := hP.2.1 (G.ginv x0) (G.gmul x0 u) (hP.2.2 x0 hx0P) h1
            rwa [← G.mul_assoc, G.mul_left_inv, G.one_mul] at this
          have huQ : Q u = true := by
            rw [G.inv_mul, G.mul_assoc] at h2
            have hinvQ := hQ.2.2 _ h2
            rw [G.inv_mul, G.inv_inv] at hinvQ
            have hprodQ := hQ.2.1 _ _ hx0Q hinvQ
            rw [← G.mul_assoc, G.mul_right_inv, G.one_mul] at hprodQ
            exact hprodQ
          exact ⟨huP, huQ⟩
        · intro ⟨huP, huQ⟩
          refine ⟨hP.2.1 x0 u hx0P huP, ?_⟩
          rw [G.inv_mul, G.mul_assoc]
          exact hQ.2.1 (G.ginv u) (G.gmul (G.ginv x0) z) (hQ.2.2 u huQ) hx0Q
      cases hL1 : P (G.gmul x0 u) <;> cases hL2 : Q (G.gmul (G.ginv (G.gmul x0 u)) z) <;>
        cases hR1 : P u <;> cases hR2 : Q u <;> simp_all
  rw [← hRHS, ← hLHS, hdouble]

private theorem prime_dvd_of_dvd_pow (p : Nat) (hp : 2 ≤ p)
    (hprime : ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b) :
    ∀ k d : Nat, 2 ≤ d → d ∣ p ^ k → p ∣ d := by
  intro k
  induction k with
  | zero =>
    intro d hd hdvd
    rw [Nat.pow_zero] at hdvd
    have := Nat.le_of_dvd (by decide) hdvd; omega
  | succ k ih =>
    intro d hd ⟨q, hq⟩
    rw [Nat.pow_succ] at hq
    have hpdvd : p ∣ d * q := ⟨p ^ k, by rw [← hq, Nat.mul_comm]⟩
    rcases hprime d q hpdvd with hpd | ⟨q', hq'⟩
    · exact hpd
    · apply ih d hd
      refine ⟨q', ?_⟩
      rw [hq'] at hq
      have hp_pos : 0 < p := by omega
      have hcancel : p ^ k * p = (d * q') * p := by
        calc p ^ k * p = d * (p * q') := hq
          _ = (d * q') * p := by grind
      exact Nat.eq_of_mul_eq_mul_right hp_pos hcancel

private theorem dvd_prime_pow_exists (p : Nat) (hp : 2 ≤ p)
    (hprime : ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b) :
    ∀ k d : Nat, d ∣ p ^ k → ∃ j : Nat, j ≤ k ∧ d = p ^ j := by
  intro k
  induction k with
  | zero =>
    intro d hdvd
    rw [Nat.pow_zero] at hdvd
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < d := by
      rcases hdvd with ⟨q, hq⟩
      cases d with
      | zero => simp at hq
      | succ _ => omega
    exact ⟨0, Nat.le_refl 0, by rw [Nat.pow_zero]; omega⟩
  | succ k ih =>
    intro d hdvd
    have hpos : 0 < d := by
      rcases hdvd with ⟨q, hq⟩
      have hp_pos : 0 < p ^ (k + 1) := Nat.pow_pos (by omega)
      cases d with
      | zero => simp at hq; omega
      | succ _ => omega
    by_cases hd1 : d = 1
    · exact ⟨0, by omega, hd1⟩
    · have hp_dvd : p ∣ d := prime_dvd_of_dvd_pow p hp hprime (k + 1) d (by omega) hdvd
      obtain ⟨d', hd'⟩ := hp_dvd
      have hd'_dvd : d' ∣ p ^ k := by
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨q, ?_⟩
        rw [hd', Nat.pow_succ] at hq
        have hcancel : p ^ k * p = (d' * q) * p := by
          calc p ^ k * p = p * d' * q := hq
            _ = (d' * q) * p := by grind
        exact Nat.eq_of_mul_eq_mul_right (by omega) hcancel
      obtain ⟨j, hjle, hjeq⟩ := ih d' hd'_dvd
      refine ⟨j + 1, by omega, ?_⟩
      rw [hd', hjeq, Nat.pow_succ, Nat.mul_comm]

/-- Theorem 15(4) (Normal `p`-Subgroup Product Closure — Theorem W1-Collapse Step 1, ALL primes `p >= 2`):
    In ANY finite group `G` on `Fin N`, if `P, Q ≤ G` are subgroups with `P` normalizing `Q`,
    `|P| = p^a`, and `|Q| = p^b` (`p >= 2` prime), then:
    1. `P * Q` is a subgroup of `G`;
    2. `∃ c <= a + b, |P * Q| = p^c` (so a product of finitely many normal `p`-subgroups is a `p`-group!). -/
theorem thm15_normal_p_subgroup_closure {N p a b : Nat} (G : FinGroup N)
    (hp : 2 ≤ p) (hprime : ∀ x y : Nat, p ∣ x * y → p ∣ x ∨ p ∣ y)
    (P Q : Fin N → Bool) (hP : IsSubgroup G P) (hQ : IsSubgroup G Q)
    (hnorm : ∀ x y, P x = true → Q y = true → Q (G.gmul (G.gmul x y) (G.ginv x)) = true)
    (hPa : countFin P = p ^ a) (hQb : countFin Q = p ^ b) :
    IsSubgroup G (subgrpProd G P Q) ∧
    ∃ c : Nat, c ≤ a + b ∧ countFin (subgrpProd G P Q) = p ^ c := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · apply (subgrpProd_iff_exists G P Q G.gone).mpr
      refine ⟨G.gone, hP.1, ?_⟩
      rw [G.inv_one, G.one_mul]; exact hQ.1
    · intro z1 z2 hz1 hz2
      obtain ⟨x1, hx1P, hy1Q⟩ := (subgrpProd_iff_exists G P Q z1).mp hz1
      obtain ⟨x2, hx2P, hy2Q⟩ := (subgrpProd_iff_exists G P Q z2).mp hz2
      apply (subgrpProd_iff_exists G P Q (G.gmul z1 z2)).mpr
      refine ⟨G.gmul x1 x2, hP.2.1 x1 x2 hx1P hx2P, ?_⟩
      have hconj := hnorm (G.ginv x2) (G.gmul (G.ginv x1) z1) (hP.2.2 x2 hx2P) hy1Q
      have hmul := hQ.2.1 _ _ hconj hy2Q
      have heq : G.gmul (G.gmul (G.gmul (G.ginv x2) (G.gmul (G.ginv x1) z1)) (G.ginv (G.ginv x2)))
                        (G.gmul (G.ginv x2) z2) =
                 G.gmul (G.ginv (G.gmul x1 x2)) (G.gmul z1 z2) := by
        rw [G.inv_inv, G.inv_mul]
        simp only [G.mul_assoc]
        rw [← G.mul_assoc x2 (G.ginv x2), G.mul_right_inv, G.one_mul]
      rw [← heq]; exact hmul
    · intro z hz
      obtain ⟨x, hxP, hyQ⟩ := (subgrpProd_iff_exists G P Q z).mp hz
      apply (subgrpProd_iff_exists G P Q (G.ginv z)).mpr
      refine ⟨G.ginv x, hP.2.2 x hxP, ?_⟩
      have hconj := hnorm x (G.ginv (G.gmul (G.ginv x) z)) hxP (hQ.2.2 _ hyQ)
      have heq : G.gmul (G.gmul x (G.ginv (G.gmul (G.ginv x) z))) (G.ginv x) =
                 G.gmul (G.ginv (G.ginv x)) (G.ginv z) := by
        rw [G.inv_mul, G.inv_inv, G.mul_assoc, G.mul_assoc, G.mul_right_inv, G.mul_one]
      rw [← heq]; exact hconj
  · have hcard := thm15_finGroup_subgroup_product_card G P Q hP hQ
    rw [hPa, hQb, ← Nat.pow_add] at hcard
    have hdvd : countFin (subgrpProd G P Q) ∣ p ^ (a + b) := ⟨countFin (subgrpInter P Q), hcard⟩
    exact dvd_prime_pow_exists p hp hprime (a + b) (countFin (subgrpProd G P Q)) hdvd

section SymplecticDuality
variable {V : Type u} {H : Type v} [AbGroup V] [AbGroup H]

/-- Invertible symplectic map on `(V, ω)` over ANY abelian group `H` (covers `p = 2` AND odd `p >= 3`!). -/
structure SympMap (ω : V → V → H) where
  f : V → V
  finv : V → V
  f_inv : ∀ v, f (finv v) = v
  inv_f : ∀ v, finv (f v) = v
  f_add : ∀ u v, f (AbGroup.hadd u v) = AbGroup.hadd (f u) (f v)
  f_neg : ∀ v, f (AbGroup.hneg v) = AbGroup.hneg (f v)
  f_symp : ∀ u v, ω (f u) (f v) = ω u v

/-- Additive subgroup `I_full := span{g w - w : g ∈ G, w ∈ V}` (Theorem W1-Collapse Step 2). -/
inductive IFullSpan {ω : V → V → H} (G : SympMap ω → Prop) : V → Prop
  | zero : IFullSpan G AbGroup.hzero
  | gen (g : SympMap ω) (hg : G g) (w : V) : IFullSpan G (hsub (g.f w) w)
  | add {u v : V} : IFullSpan G u → IFullSpan G v → IFullSpan G (AbGroup.hadd u v)
  | neg {u : V} : IFullSpan G u → IFullSpan G (AbGroup.hneg u)

/-- Theorem 15(5) (Symplectic Radical-Fixed-Point Duality, `G`-Invariance of `I_full`, and
    Isotropy of `J_full = I_full ∩ I_full^⊥` — Theorem W1-Collapse Step 2, ALL characteristics incl. `p = 2`):
    For ANY nondegenerate bi-additive symplectic form `ω : V × V -> H` and subgroup `G` of symplectic maps:
    1. `[v, S w - w] = [S^{-1} v - v, w]` for all `v, w ∈ V`;
    2. `(im(S - I))^⊥ = ker(S - I)` (`(∀ w, ω v (S w - w) = 0) ↔ S v = v`);
    3. `I_full^⊥ = Fix(G)`;
    4. `I_full` is `G`-invariant (`∀ g ∈ G, ∀ u ∈ I_full, g u ∈ I_full`);
    5. `J_full := I_full ∩ I_full^⊥` is isotropic (`∀ u, v ∈ J_full, ω u v = 0`). -/
theorem thm15_symplectic_radical_fixed_duality_and_Jfull
    (ω : V → V → H)
    (hω_addL : ∀ u1 u2 v, ω (AbGroup.hadd u1 u2) v = AbGroup.hadd (ω u1 v) (ω u2 v))
    (hω_addR : ∀ u v1 v2, ω u (AbGroup.hadd v1 v2) = AbGroup.hadd (ω u v1) (ω u v2))
    (hω_negL : ∀ u v, ω (AbGroup.hneg u) v = AbGroup.hneg (ω u v))
    (hω_negR : ∀ u v, ω u (AbGroup.hneg v) = AbGroup.hneg (ω u v))
    (hω_nondeg : ∀ u, (∀ w, ω u w = AbGroup.hzero) → u = AbGroup.hzero)
    (G : SympMap ω → Prop) :
    (∀ (S : SympMap ω) (v w : V), ω v (hsub (S.f w) w) = ω (hsub (S.finv v) v) w) ∧
    (∀ (S : SympMap ω) (v : V), (∀ w, ω v (hsub (S.f w) w) = AbGroup.hzero) ↔ S.f v = v) ∧
    (∀ v : V, (∀ u, IFullSpan G u → ω v u = AbGroup.hzero) ↔ (∀ g, G g → g.f v = v)) ∧
    (∀ g, G g → ∀ u, IFullSpan G u → IFullSpan G (g.f u)) ∧
    (∀ u v, (IFullSpan G u ∧ ∀ w, IFullSpan G w → ω u w = AbGroup.hzero) →
            (IFullSpan G v ∧ ∀ w, IFullSpan G w → ω v w = AbGroup.hzero) →
            ω u v = AbGroup.hzero) := by
  have hω_zeroR : ∀ u, ω u AbGroup.hzero = AbGroup.hzero := by
    intro u
    have h1 := hω_addR u AbGroup.hzero AbGroup.hzero
    rw [AbGroup.zero_add] at h1
    have h2 := congrArg (AbGroup.hadd (AbGroup.hneg (ω u AbGroup.hzero))) h1
    rw [AbGroup.add_left_neg, ← AbGroup.add_assoc, AbGroup.add_left_neg, AbGroup.zero_add] at h2
    exact h2.symm
  have hadj : ∀ (S : SympMap ω) (v w : V), ω v (hsub (S.f w) w) = ω (hsub (S.finv v) v) w := by
    intro S v w
    simp only [hsub, hω_addR, hω_negR, hω_addL, hω_negL]
    have h1 : ω v (S.f w) = ω (S.finv v) w := by
      calc ω v (S.f w) = ω (S.f (S.finv v)) (S.f w) := by rw [S.f_inv]
        _ = ω (S.finv v) w := S.f_symp (S.finv v) w
    rw [h1]
  have hdual : ∀ (S : SympMap ω) (v : V), (∀ w, ω v (hsub (S.f w) w) = AbGroup.hzero) ↔ S.f v = v := by
    intro S v
    constructor
    · intro hperp
      have h0 : hsub (S.finv v) v = AbGroup.hzero :=
        hω_nondeg _ (fun w => by rw [← hadj S v w]; exact hperp w)
      have hinv_eq : S.finv v = v := by
        have h1 := congrArg (fun z => AbGroup.hadd z v) h0
        simp only [hsub, AbGroup.add_assoc, AbGroup.add_left_neg, AbGroup.zero_add] at h1
        rw [AbGroup.add_comm (S.finv v) AbGroup.hzero, AbGroup.zero_add] at h1
        exact h1
      calc S.f v = S.f (S.finv v) := by rw [hinv_eq]
        _ = v := S.f_inv v
    · intro hfix w
      rw [hadj S v w]
      have hinv_fix : S.finv v = v := by
        calc S.finv v = S.finv (S.f v) := by rw [hfix]
          _ = v := S.inv_f v
      rw [hinv_fix]
      have hz : hsub v v = AbGroup.hzero := by unfold hsub; rw [AbGroup.add_comm, AbGroup.add_left_neg]
      rw [hz]
      have hω_zeroL : ω AbGroup.hzero w = AbGroup.hzero := by
        have h1 := hω_addL AbGroup.hzero AbGroup.hzero w
        rw [AbGroup.zero_add] at h1
        have h2 := congrArg (AbGroup.hadd (AbGroup.hneg (ω AbGroup.hzero w))) h1
        rw [AbGroup.add_left_neg, ← AbGroup.add_assoc, AbGroup.add_left_neg, AbGroup.zero_add] at h2
        exact h2.symm
      exact hω_zeroL
  refine ⟨hadj, hdual, ?_, ?_, ?_⟩
  · intro v
    constructor
    · intro hperp g hg
      exact (hdual g v).mp (fun w => hperp _ (IFullSpan.gen g hg w))
    · intro hfix u hu
      induction hu with
      | zero => exact hω_zeroR v
      | gen g hg w => exact (hdual g v).mpr (hfix g hg) w
      | add _ _ ih1 ih2 => rw [hω_addR, ih1, ih2, AbGroup.zero_add]
      | neg _ ih =>
        rw [hω_negR, ih]
        have hneg0 : AbGroup.hneg (AbGroup.hzero : H) = AbGroup.hzero := by
          have h := AbGroup.add_left_neg (AbGroup.hzero : H)
          rw [AbGroup.add_comm, AbGroup.zero_add] at h; exact h
        exact hneg0
  · intro g hg u hu
    have hgu : g.f u = AbGroup.hadd u (hsub (g.f u) u) := by
      simp only [hsub]
      rw [AbGroup.add_comm (g.f u) (AbGroup.hneg u), ← AbGroup.add_assoc,
          AbGroup.add_comm u (AbGroup.hneg u), AbGroup.add_left_neg, AbGroup.zero_add]
    rw [hgu]
    exact IFullSpan.add hu (IFullSpan.gen g hg u)
  · intro u v ⟨_, hu_perp⟩ ⟨hv_I, _⟩
    exact hu_perp v hv_I

end SymplecticDuality

end Theorem15

-- ============================================================================
-- SECTION 4: THEOREM 16 — ODD-PRIME 99% P^5 MASTER THEOREM CORES (ODD p >= 3)
-- ============================================================================

section Theorem16

/-- Theorem GSC degree budget `D_GSC(p) := 6 + 8 * D_iota(p)`. -/
def D_GSC (p : Nat) : Nat := 6 + 8 * D_iota p

/-- Theorem Final-Odd degree budget `D_FO(p) := 178 + 178 * D_iota(p)`. -/
def D_FO (p : Nat) : Nat := 178 + 178 * D_iota p

/-- Intermediate `Z/p^2 Z` upgrade degree `D_up(p) := max(168, 2 * p * (85 - p))`. -/
def D_up (p : Nat) : Nat := Nat.max 168 (2 * p * (85 - p))

/-- Exact numerator and denominator of `eta_GSC(p) = ((p - 1) / (2p)) * (1 - Z_p(D_GSC(p)))`. -/
def etaGSCNum (p : Nat) : Nat := (p - 1) * oneMinusZpNum p (D_GSC p)
def etaGSCDen (p : Nat) : Nat := 2 * p * oneMinusZpDen p (D_GSC p)

/-- Exact numerator and denominator of `eta_FO(p) = 2^{-6} * (1 - Z_p(D_FO(p)))`. -/
def etaFONum (p : Nat) : Nat := oneMinusZpNum p (D_FO p)
def etaFODen (p : Nat) : Nat := 64 * oneMinusZpDen p (D_FO p)

/-- Theorem 16(1) (Exact Degree Budgets & Small-Prime Table — Theorem Final-Odd, ALL `p >= 3`):
    1. For EVERY `p >= 3`:
       `178 + 178 * (p - 1)^2 <= D_FO(p) < 178 + 712 * (p - 1)^2`,
       `D_GSC(p) < D_FO(p)`, and `D_up(p) <= 3612`;
    2. Exact verified values at `p = 3, 5, 7, 11, 13, 17`. -/
theorem thm16_budget_bounds_and_exact_values (p : Nat) (hp : 3 ≤ p) :
    (178 + 178 * (p - 1) ^ 2 ≤ D_FO p ∧
     D_FO p < 178 + 712 * (p - 1) ^ 2 ∧
     D_GSC p < D_FO p ∧
     D_up p ≤ 3612) ∧
    (D_GSC 3 = 38 ∧ D_GSC 5 = 134 ∧ D_GSC 7 = 326 ∧
     D_FO 3 = 890 ∧ D_FO 5 = 3026 ∧ D_FO 7 = 7298 ∧
     D_FO 11 = 20114 ∧ D_FO 13 = 28658 ∧ D_FO 17 = 45746 ∧
     D_up 3 = 492 ∧ D_up 5 = 800 ∧ D_up 7 = 1092) := by
  have ⟨hlo, hhi⟩ := thm14_addChainDeg_universal_bounds p (by omega)
  have hDup : D_up p ≤ 3612 := by
    unfold D_up
    apply Nat.max_le.mpr
    refine ⟨by decide, ?_⟩
    by_cases h85 : 85 ≤ p
    · have : 85 - p = 0 := by omega
      rw [this]; simp
    · -- For p < 85, p*(85 - p) <= 42*43 = 1806 since (2p - 85)^2 >= 1
      have hquad : 2 * p * (85 - p) ≤ 3612 := by
        have hI : (2 * (p : Int) - 85) ^ 2 ≥ 1 := by
          have : 2 * (p : Int) - 85 ≠ 0 := by omega
          have hsq : (2 * (p : Int) - 85) * (2 * (p : Int) - 85) ≥ 1 := by
            by_cases hpos : 2 * (p : Int) - 85 ≥ 1
            · have h1 : (1 : Int) * 1 ≤ (2 * (p : Int) - 85) * (2 * (p : Int) - 85) :=
                Int.mul_le_mul hpos hpos (by decide) (by omega)
              omega
            · have hneg : 85 - 2 * (p : Int) ≥ 1 := by omega
              have h1 : (1 : Int) * 1 ≤ (85 - 2 * (p : Int)) * (85 - 2 * (p : Int)) :=
                Int.mul_le_mul hneg hneg (by decide) (by omega)
              have h2 : (85 - 2 * (p : Int)) * (85 - 2 * (p : Int)) =
                        (2 * (p : Int) - 85) * (2 * (p : Int) - 85) := by grind
              omega
          have : (2 * (p : Int) - 85) ^ 2 = (2 * (p : Int) - 85) * (2 * (p : Int) - 85) := by grind
          omega
        have hsub : ((85 - p : Nat) : Int) = 85 - (p : Int) := Int.ofNat_sub (by omega)
        have hbound : 2 * (p : Int) * (85 - (p : Int)) ≤ 3612 := by
          have hid : 4 * (2 * (p : Int) * (85 - (p : Int))) + 2 * (2 * (p : Int) - 85) ^ 2 = 14450 := by grind
          omega
        have hcast : ((2 * p * (85 - p) : Nat) : Int) = 2 * (p : Int) * (85 - (p : Int)) := by
          push_cast [hsub]; grind
        omega
      exact hquad
  refine ⟨⟨?_, ?_, ?_, hDup⟩, ?_⟩
  · unfold D_FO; omega
  · unfold D_FO; omega
  · unfold D_GSC D_FO; omega
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
            by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Theorem 16(2) (Universal Threshold Domination `eta_FO(p) < ((p - 1)/p) * eta_GSC(p)` —
    5-Link Master Theorem, ALL `p >= 3` in exact cleared-denominator `Nat` arithmetic):
    For EVERY `p >= 3`,
      `etaFONum p * (p * etaGSCDen p) < etaFODen p * ((p - 1) * etaGSCNum p)`. -/
theorem thm16_eta_FO_dominates_eta_GSC (p : Nat) (hp : 3 ≤ p) :
    etaFONum p * (p * etaGSCDen p) < etaFODen p * ((p - 1) * etaGSCNum p) := by
  unfold etaFONum etaFODen etaGSCNum etaGSCDen oneMinusZpNum oneMinusZpDen
  let aG := D_GSC p / (p - 1)
  let bG := D_GSC p % (p - 1)
  let aF := D_FO p / (p - 1)
  let bF := D_FO p % (p - 1)
  have hlo : (p - 1) ^ 2 ≤ D_iota p := (thm14_addChainDeg_universal_bounds p (by omega)).1
  have hdiff_D : D_GSC p + 3 * (p - 1) ≤ D_FO p := by
    unfold D_GSC D_FO
    have hsq : (p - 1) ^ 2 = (p - 1) * (p - 1) := by rw [Nat.pow_succ, Nat.pow_one]
    have hge1 : p - 1 ≤ (p - 1) * (p - 1) := Nat.le_mul_of_pos_right (p - 1) (by omega)
    omega
  have ha_gap : aG + 3 ≤ aF := by
    have h1 : (D_GSC p + 3 * (p - 1)) / (p - 1) ≤ D_FO p / (p - 1) :=
      Nat.div_le_div_right hdiff_D
    have h2 : (D_GSC p + 3 * (p - 1)) / (p - 1) = D_GSC p / (p - 1) + 3 := by
      rw [Nat.add_mul_div_right _ _ (by omega)]
    omega
  have hbG_lt : bG < p - 1 := Nat.mod_lt _ (by omega)
  have hp_sub_bG : 2 ≤ p - bG := by omega
  have hp_sub_bF : p - bF ≤ p := Nat.sub_le p bF
  have hpow_split : p ^ (aG + 1) * p ^ 3 ≤ p ^ (aF + 1) := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hp3 : p ^ 3 = p * p * p := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
  -- LHS = (p - bF) * (p * (2 * p * p^(aG + 1))) <= 2 * p^3 * p^(aG + 1)
  have hLHS_le : (p - bF) * (p * (2 * p * p ^ (aG + 1))) ≤ 2 * (p ^ (aG + 1) * p ^ 3) := by
    have h1 : (p - bF) * (p * (2 * p * p ^ (aG + 1))) ≤ p * (p * (2 * p * p ^ (aG + 1))) :=
      Nat.mul_le_mul_right _ hp_sub_bF
    have h2 : p * (p * (2 * p * p ^ (aG + 1))) = 2 * (p ^ (aG + 1) * p ^ 3) := by rw [hp3]; grind
    omega
  -- RHS = (64 * p^(aF + 1)) * ((p - 1) * ((p - 1) * (p - bG))) >= 64 * 2 * 2 * 2 * p^(aF + 1) = 512 * p^(aF + 1)
  have hcoeff : 8 ≤ (p - 1) * ((p - 1) * (p - bG)) := by
    have h1 : 2 * 2 ≤ (p - 1) * (p - bG) := Nat.mul_le_mul (by omega) hp_sub_bG
    have h2 : 2 * (2 * 2) ≤ (p - 1) * ((p - 1) * (p - bG)) := Nat.mul_le_mul (by omega) h1
    omega
  have hRHS_ge : 512 * (p ^ (aG + 1) * p ^ 3) ≤
                 64 * p ^ (aF + 1) * ((p - 1) * ((p - 1) * (p - bG))) := by
    calc 512 * (p ^ (aG + 1) * p ^ 3)
        = (64 * (p ^ (aG + 1) * p ^ 3)) * 8 := by grind
      _ ≤ (64 * p ^ (aF + 1)) * ((p - 1) * ((p - 1) * (p - bG))) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 64 hpow_split) hcoeff
  have hpos : 0 < p ^ (aG + 1) * p ^ 3 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  change (p - bF) * (p * (2 * p * p ^ (aG + 1))) <
         64 * p ^ (aF + 1) * ((p - 1) * ((p - 1) * (p - bG)))
  omega

private theorem pow_eq_pow_mul (b e a c : Nat) (h : e = a * c) : b ^ e = (b ^ a) ^ c := by
  rw [h, Nat.pow_mul]

private theorem pow_le_of_mul_le (b a c e : Nat) (hb : 0 < b) (hle : a * c ≤ e) :
    (b ^ a) ^ c ≤ b ^ e := by
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right hb hle

private theorem pow_le_of_base_le (b1 b2 a c e : Nat) (hb2 : 0 < b2) (h1 : b1 ^ a ≤ b2) (h2 : c ≤ e) :
    (b1 ^ a) ^ c ≤ b2 ^ e :=
  Nat.le_trans (Nat.pow_le_pow_left h1 c) (Nat.pow_le_pow_right hb2 h2)

private theorem pow_lt_of_base_lt (b1 b2 a c e : Nat) (hb2 : 0 < b2) (hc : c ≠ 0) (h1 : b1 ^ a < b2) (h2 : c ≤ e) :
    (b1 ^ a) ^ c < b2 ^ e :=
  Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left h1 hc) (Nat.pow_le_pow_right hb2 h2)

private theorem pow_le_pow_of_le_mul_base (b1 b2 e1 a c e2 : Nat)
    (hb1 : 0 < b1) (hb2 : 0 < b2) (h1 : e1 ≤ a * c) (h2 : b1 ^ a ≤ b2) (h3 : c ≤ e2) :
    b1 ^ e1 ≤ b2 ^ e2 := by
  calc b1 ^ e1
      ≤ b1 ^ (a * c) := Nat.pow_le_pow_right hb1 h1
    _ = (b1 ^ a) ^ c := Nat.pow_mul b1 a c
    _ ≤ b2 ^ c := Nat.pow_le_pow_left h2 c
    _ ≤ b2 ^ e2 := Nat.pow_le_pow_right hb2 h3

/-- Theorem 16(3) (Universal Intermediate Domination `32 * eta_FO(p) < 2^{-D_up(p)}` AND
    `1 - eta_FO(p) > tau_p^{W2}` — Theorem Final-Odd Step 0 & Master Theorem, ALL `p >= 3`):
    In exact cleared-denominator `Nat` arithmetic, for EVERY `p >= 3`:
    1. `32 * etaFONum p * 2 ^ (D_up p) < etaFODen p` (`32 * eta_FO(p) < 2^{-D_up(p)}`);
    2. `etaFONum p * tauW2Den p < (tauW2Den p - tauW2Num p) * etaFODen p` (`1 - eta_FO(p) > tau_p^{W2}`). -/
theorem thm16_eta_FO_beats_Dup_and_tauW2 (p : Nat) (hp : 3 ≤ p) :
    32 * etaFONum p * 2 ^ D_up p < etaFODen p ∧
    etaFONum p * tauW2Den p < (tauW2Den p - tauW2Num p) * etaFODen p := by
  have hlo := (thm14_addChainDeg_universal_bounds p (by omega)).1
  have hDup_le : D_up p ≤ 3612 := (thm16_budget_bounds_and_exact_values p hp).1.2.2.2
  let aF := D_FO p / (p - 1)
  let bF := D_FO p % (p - 1)
  have h2pow_lt : 2 ^ D_up p < 2 * p ^ aF := by
    by_cases hp3 : p = 3
    · subst hp3
      have hD : D_up 3 = 492 := by decide
      have ha : D_FO 3 / 2 = 445 := by decide
      show 2 ^ D_up 3 < 2 * 3 ^ (D_FO 3 / 2)
      rw [hD, ha]
      calc 2 ^ 492
          = (2 ^ 3) ^ 164 := pow_eq_pow_mul 2 492 3 164 (by decide)
        _ < (3 ^ 2) ^ 164 := Nat.pow_lt_pow_left (by decide) (by decide)
        _ ≤ 3 ^ 445 := pow_le_of_mul_le 3 2 164 445 (by decide) (by decide)
        _ ≤ 2 * 3 ^ 445 := Nat.le_mul_of_pos_left _ (by decide)
    · by_cases hp4 : p = 4
      · subst hp4
        have hD : D_up 4 = 648 := by decide
        have ha : 534 ≤ D_FO 4 / 3 := by
          unfold D_FO; have := (thm14_addChainDeg_universal_bounds 4 (by decide)).1; omega
        show 2 ^ D_up 4 < 2 * 4 ^ (D_FO 4 / 3)
        rw [hD]
        have hpos : 0 < 4 ^ (D_FO 4 / 3) := Nat.pow_pos (by decide)
        calc 2 ^ 648
            = (2 ^ 2) ^ 324 := pow_eq_pow_mul 2 648 2 324 (by decide)
          _ ≤ 4 ^ (D_FO 4 / 3) := pow_le_of_base_le 2 4 2 324 (D_FO 4 / 3) (by decide) (by decide) (by omega)
          _ < 2 * 4 ^ (D_FO 4 / 3) := by omega
      · by_cases hp5 : p = 5
        · subst hp5
          have hD : D_up 5 = 800 := by decide
          have ha : D_FO 5 / 4 = 756 := by decide
          show 2 ^ D_up 5 < 2 * 5 ^ (D_FO 5 / 4)
          rw [hD, ha]
          calc 2 ^ 800
              = (2 ^ 2) ^ 400 := pow_eq_pow_mul 2 800 2 400 (by decide)
            _ < 5 ^ 756 := pow_lt_of_base_lt 2 5 2 400 756 (by decide) (by decide) (by decide) (by decide)
            _ ≤ 2 * 5 ^ 756 := Nat.le_mul_of_pos_left _ (by decide)
        · by_cases hp6 : p = 6
          · subst hp6
            have hD : D_up 6 = 948 := by decide
            have ha : 890 ≤ D_FO 6 / 5 := by
              unfold D_FO; have := (thm14_addChainDeg_universal_bounds 6 (by decide)).1; omega
            show 2 ^ D_up 6 < 2 * 6 ^ (D_FO 6 / 5)
            rw [hD]
            calc 2 ^ 948
                = (2 ^ 2) ^ 474 := pow_eq_pow_mul 2 948 2 474 (by decide)
              _ < 6 ^ (D_FO 6 / 5) := pow_lt_of_base_lt 2 6 2 474 (D_FO 6 / 5) (by decide) (by decide) (by decide) (by omega)
              _ ≤ 2 * 6 ^ (D_FO 6 / 5) := Nat.le_mul_of_pos_left _ (by decide)
          · by_cases hp7 : p = 7
            · subst hp7
              have hD : D_up 7 = 1092 := by decide
              have ha : D_FO 7 / 6 = 1216 := by decide
              show 2 ^ D_up 7 < 2 * 7 ^ (D_FO 7 / 6)
              rw [hD, ha]
              calc 2 ^ 1092
                  < 7 ^ 1092 := Nat.pow_lt_pow_left (by decide) (by decide)
                _ ≤ 7 ^ 1216 := Nat.pow_le_pow_right (by decide) (by decide)
                _ ≤ 2 * 7 ^ 1216 := Nat.le_mul_of_pos_left _ (by decide)
            · have hp8 : 8 ≤ p := by omega
              have ha_ge : 1246 ≤ aF := by
                have hDFO : 178 * (p - 1) * (p - 1) ≤ D_FO p := by
                  unfold D_FO
                  have hsq : (p - 1) ^ 2 = (p - 1) * (p - 1) := by rw [Nat.pow_succ, Nat.pow_one]
                  have hassoc : 178 * (p - 1) * (p - 1) = 178 * ((p - 1) * (p - 1)) := Nat.mul_assoc _ _ _
                  rw [hassoc, ← hsq]; omega
                have hdiv : (178 * (p - 1) * (p - 1)) / (p - 1) ≤ D_FO p / (p - 1) :=
                  Nat.div_le_div_right hDFO
                rw [Nat.mul_div_cancel _ (by omega)] at hdiv
                have : 178 * 7 ≤ 178 * (p - 1) := Nat.mul_le_mul_left 178 (by omega)
                omega
              have hpos : 0 < p ^ aF := Nat.pow_pos (by omega)
              have hle : 2 ^ D_up p ≤ p ^ aF :=
                pow_le_pow_of_le_mul_base 2 p (D_up p) 3 1204 aF
                  (by decide) (by omega) (by omega) (by omega) (by omega)
              omega
  constructor
  · unfold etaFONum etaFODen oneMinusZpNum oneMinusZpDen
    have hnum_le : p - bF ≤ p := Nat.sub_le p bF
    have hpow : p ^ (aF + 1) = p ^ aF * p := Nat.pow_succ p aF
    have h1 : 32 * (p - bF) * 2 ^ D_up p ≤ 32 * p * 2 ^ D_up p :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hnum_le)
    have h2 : 32 * p * 2 ^ D_up p < 32 * p * (2 * p ^ aF) :=
      Nat.mul_lt_mul_of_pos_left h2pow_lt (by omega)
    have h3 : 32 * p * (2 * p ^ aF) = 64 * (p ^ aF * p) := by grind
    change 32 * (p - bF) * 2 ^ D_up p < 64 * p ^ (aF + 1)
    rw [hpow]; omega
  · unfold etaFONum etaFODen oneMinusZpNum oneMinusZpDen
    have hnum_le : p - bF ≤ p := Nat.sub_le p bF
    have ha_pos : 1 ≤ aF := by
      have h2 : (p - 1) ≤ D_FO p := by
        unfold D_FO
        have hsq : (p - 1) ^ 2 = (p - 1) * (p - 1) := by rw [Nat.pow_succ, Nat.pow_one]
        have hge1 : p - 1 ≤ (p - 1) * (p - 1) := Nat.le_mul_of_pos_right (p - 1) (by omega)
        omega
      have := Nat.div_le_div_right (c := p - 1) h2
      rw [Nat.div_self (by omega)] at this
      exact this
    have hden_ge : p * p ≤ p ^ (aF + 1) := by
      have : p ^ 2 ≤ p ^ (aF + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hp2 : p ^ 2 = p * p := by rw [Nat.pow_succ, Nat.pow_one]
      omega
    have htau_gap : tauW2Den p ≤ 16 * (tauW2Den p - tauW2Num p) := by
      have h2 : p ≠ 2 := by omega
      unfold tauW2Num tauW2Den
      simp only [h2, ↓reduceIte]
      by_cases h3 : p = 3
      · simp [h3]
      · simp only [h3, ↓reduceIte]
        by_cases h5 : p = 5 <;> simp [h5]
    have h1 : (p - bF) * tauW2Den p ≤ p * (16 * (tauW2Den p - tauW2Num p)) :=
      Nat.mul_le_mul hnum_le htau_gap
    have h2 : p * (16 * (tauW2Den p - tauW2Num p)) < (tauW2Den p - tauW2Num p) * (64 * (p * p)) := by
      have hgap_pos : 1 ≤ tauW2Den p - tauW2Num p := by
        have h2 : p ≠ 2 := by omega
        unfold tauW2Num tauW2Den; simp only [h2, ↓reduceIte]
        by_cases h3 : p = 3
        · simp [h3]
        · simp only [h3, ↓reduceIte]
          by_cases h5 : p = 5 <;> simp [h5]
      have hmul : 16 * p < 64 * (p * p) := by
        have : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
        omega
      have h3 := Nat.mul_lt_mul_of_pos_left hmul hgap_pos
      have h4 : p * (16 * (tauW2Den p - tauW2Num p)) = (tauW2Den p - tauW2Num p) * (16 * p) := by grind
      omega
    have h3 : (tauW2Den p - tauW2Num p) * (64 * (p * p)) ≤
              (tauW2Den p - tauW2Num p) * (64 * p ^ (aF + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 64 hden_ge)
    change (p - bF) * tauW2Den p < (tauW2Den p - tauW2Num p) * (64 * p ^ (aF + 1))
    omega

/-- Theorem 16(4) (Quantitative Theorem 3(b) Fidelity Inverse Arithmetic — Master Theorem):
    With `C_4 = 24^3 = 13824`, `eps_4 = 24^{-4}`, `piSq_num / piSq_den` bounding `pi^2`
    (`9 < pi^2 < 10`, in exact cleared-denominator integer arithmetic), if
      `28800 * 13824 * eps_num * eta_den < 10 * eta_num * eps_den` (representing `eps < (pi^2 * eta)/(28800 * C_4)`),
    then:
    1. `24^4 * eps_num * eta_den < eta_num * eps_den` (`eps / eta < eps_4 = 24^{-4}`);
    2. `18 * 32 * 13824 * eps_num * eta_den < eta_num * eps_den` (`3 * sqrt(2*delta) < 2^{-5/2}`);
    3. `8 * 13824 * eps_num * eta_den < eta_num * eps_den` (fidelity `1 - (8 C_4 / eta)*eps > 0`);
    4. Exact quadratic fidelity slack `(1 - 4*d)^2 - (1 - 8*d) = 16 * d^2 >= 0` in `Z`
       (validating `|⟨∂_h U, ∂_h V⟩|^2 >= 1 - 8*delta = 1 - (8 C_4 / eta) * eps`);
    5. Exact half-gap density trigger: if `eta = eta_FO / 2`, then `1 - eta > 1 - eta_FO`. -/
theorem thm16_thm3b_quantitative_fidelity_inverse
    (eps_num eps_den eta_num eta_den : Nat)
    (hcond : 28800 * 13824 * eps_num * eta_den < 10 * eta_num * eps_den) :
    (24 ^ 4 * eps_num * eta_den < eta_num * eps_den) ∧
    (18 * 32 * 13824 * eps_num * eta_den < eta_num * eps_den) ∧
    (8 * 13824 * eps_num * eta_den < eta_num * eps_den) ∧
    (∀ a b : Int, (b - 4 * a) ^ 2 - b * (b - 8 * a) = 16 * a ^ 2) ∧
    (∀ N E : Nat, 0 < E → 2 * E ≤ N → N - E < N - E / 2) := by
  have hR10 : 10 * eta_num * eps_den = 10 * (eta_num * eps_den) := Nat.mul_assoc 10 eta_num eps_den
  rw [hR10] at hcond
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 10 * 24^4 = 3317760 < 28800 * 13824 = 398131200
    have h1 : 10 * (24 ^ 4 * eps_num * eta_den) ≤ 28800 * 13824 * eps_num * eta_den := by
      have : 10 * 24 ^ 4 ≤ 28800 * 13824 := by decide
      have h2 := Nat.mul_le_mul_right (eps_num * eta_den) this
      have hL : 10 * (24 ^ 4 * eps_num * eta_den) = 10 * 24 ^ 4 * (eps_num * eta_den) := by grind
      have hR : 28800 * 13824 * eps_num * eta_den = 28800 * 13824 * (eps_num * eta_den) := by grind
      omega
    omega
  · -- 10 * 18 * 32 * 13824 = 79626240 < 28800 * 13824 = 398131200
    have h1 : 10 * (18 * 32 * 13824 * eps_num * eta_den) ≤ 28800 * 13824 * eps_num * eta_den := by
      have : 10 * (18 * 32 * 13824) ≤ 28800 * 13824 := by decide
      have h2 := Nat.mul_le_mul_right (eps_num * eta_den) this
      have hL : 10 * (18 * 32 * 13824 * eps_num * eta_den) =
                10 * (18 * 32 * 13824) * (eps_num * eta_den) := by grind
      have hR : 28800 * 13824 * eps_num * eta_den = 28800 * 13824 * (eps_num * eta_den) := by grind
      omega
    omega
  · -- 10 * 8 * 13824 = 1105920 < 28800 * 13824 = 398131200
    have h1 : 10 * (8 * 13824 * eps_num * eta_den) ≤ 28800 * 13824 * eps_num * eta_den := by
      have : 10 * (8 * 13824) ≤ 28800 * 13824 := by decide
      have h2 := Nat.mul_le_mul_right (eps_num * eta_den) this
      have hL : 10 * (8 * 13824 * eps_num * eta_den) =
                10 * (8 * 13824) * (eps_num * eta_den) := by grind
      have hR : 28800 * 13824 * eps_num * eta_den = 28800 * 13824 * (eps_num * eta_den) := by grind
      omega
    omega
  · intro a b; grind
  · intro N E hE h2E; omega

end Theorem16

-- ============================================================================
-- SECTION 5: THEOREM 17 — QUBIT CS-GATE CHECK-A & 15-LINE SC-V0 CLOSURE (p = 2)
-- ============================================================================

section Theorem17

/-- Prepend a Boolean entry to `VecF2 k`. -/
def vecF2Cons {k : Nat} (b : Bool) (v : VecF2 k) : VecF2 (k + 1) :=
  fun i => Fin.cases b v i

/-- Computable equality test on `VecF2 r`. -/
def vecF2Eq : {r : Nat} → VecF2 r → VecF2 r → Bool
  | 0, _, _ => true
  | _ + 1, u, v => decide (u 0 = v 0) && vecF2Eq (fun i => u i.succ) (fun i => v i.succ)

private theorem vecF2Eq_true_iff {r : Nat} (u v : VecF2 r) : vecF2Eq u v = true ↔ u = v := by
  induction r with
  | zero =>
    simp only [vecF2Eq, true_iff]
    exact funext (fun i => Fin.elim0 i)
  | succ r ih =>
    simp only [vecF2Eq, Bool.and_eq_true, decide_eq_true_eq]
    rw [ih]
    constructor
    · intro ⟨h0, htail⟩
      apply funext; intro i
      exact Fin.cases h0 (fun j => congrFun htail j) i
    · intro h; subst h; exact ⟨rfl, rfl⟩

/-- `F_2` inner product `∑_i u_i v_i (mod 2)` over `Fin r`. -/
def dotF2 : {r : Nat} → VecF2 r → VecF2 r → Bool
  | 0, _, _ => false
  | r + 1, u, v => xor (dotF2 (fun i : Fin r => u i.castSucc) (fun i : Fin r => v i.castSucc))
                       (u (Fin.last r) && v (Fin.last r))

private theorem dotF2_xor_right {r : Nat} (a u v : VecF2 r) :
    dotF2 a (vecXor u v) = xor (dotF2 a u) (dotF2 a v) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [dotF2]
    have hcs : (fun i : Fin r => vecXor u v i.castSucc) =
               vecXor (fun i => u i.castSucc) (fun i => v i.castSucc) := rfl
    rw [hcs, ih (fun i => a i.castSucc) (fun i => u i.castSucc) (fun i => v i.castSucc)]
    simp only [vecXor]
    cases dotF2 (fun i => a i.castSucc) (fun i => u i.castSucc) <;>
    cases dotF2 (fun i => a i.castSucc) (fun i => v i.castSucc) <;>
    cases a (Fin.last r) <;> cases u (Fin.last r) <;> cases v (Fin.last r) <;> decide

private theorem dotF2_xor_left {r : Nat} (a b v : VecF2 r) :
    dotF2 (vecXor a b) v = xor (dotF2 a v) (dotF2 b v) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [dotF2]
    have hcs : (fun i : Fin r => vecXor a b i.castSucc) =
               vecXor (fun i => a i.castSucc) (fun i => b i.castSucc) := rfl
    rw [hcs, ih (fun i => a i.castSucc) (fun i => b i.castSucc) (fun i => v i.castSucc)]
    simp only [vecXor]
    cases dotF2 (fun i => a i.castSucc) (fun i => v i.castSucc) <;>
    cases dotF2 (fun i => b i.castSucc) (fun i => v i.castSucc) <;>
    cases a (Fin.last r) <;> cases b (Fin.last r) <;> cases v (Fin.last r) <;> decide

/-- Matrix-vector product `(M x)_i = ∑_j M_{ij} x_j` over `F_2`. -/
def matVecF2 {r : Nat} (M : Fin r → Fin r → Bool) (x : VecF2 r) : VecF2 r :=
  fun i => dotF2 (fun j => M i j) x

/-- Transpose matrix over `F_2`. -/
def matTransposeF2 {r : Nat} (M : Fin r → Fin r → Bool) : Fin r → Fin r → Bool :=
  fun i j => M j i

/-- Affine action `x ↦ M x ⊕ u` on `F_2^r`. -/
def affActF2 {r : Nat} (M : Fin r → Fin r → Bool) (u x : VecF2 r) : VecF2 r :=
  vecXor (matVecF2 M x) u

private def xorSumF2 : {k : Nat} → (Fin k → Bool) → Bool
  | 0, _ => false
  | k + 1, g => xor (xorSumF2 (fun i : Fin k => g i.castSucc)) (g (Fin.last k))

private theorem dotF2_eq_xorSumF2 {r : Nat} (u v : VecF2 r) :
    dotF2 u v = xorSumF2 (fun i => u i && v i) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [dotF2, xorSumF2, ih]

private theorem xorSumF2_and_left {k : Nat} (c : Bool) (g : Fin k → Bool) :
    (c && xorSumF2 g) = xorSumF2 (fun i => c && g i) := by
  induction k with
  | zero => cases c <;> rfl
  | succ k ih =>
    simp only [xorSumF2]
    rw [← ih (fun i => g i.castSucc)]
    cases c <;> cases xorSumF2 (fun i => g i.castSucc) <;> cases g (Fin.last k) <;> decide

private theorem xorSumF2_and_right {k : Nat} (g : Fin k → Bool) (c : Bool) :
    (xorSumF2 g && c) = xorSumF2 (fun i => g i && c) := by
  induction k with
  | zero => cases c <;> rfl
  | succ k ih =>
    simp only [xorSumF2]
    rw [← ih (fun i => g i.castSucc)]
    cases c <;> cases xorSumF2 (fun i => g i.castSucc) <;> cases g (Fin.last k) <;> decide

private theorem xorSumF2_comm {m n : Nat} (f : Fin m → Fin n → Bool) :
    xorSumF2 (fun i => xorSumF2 (fun j => f i j)) =
    xorSumF2 (fun j => xorSumF2 (fun i => f i j)) := by
  have hzero : ∀ k, xorSumF2 (fun _ : Fin k => false) = false := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp only [xorSumF2, ih]; rfl
  have hadd : ∀ k (g h : Fin k → Bool),
      xorSumF2 (fun i => xor (g i) (h i)) = xor (xorSumF2 g) (xorSumF2 h) := by
    intro k g h; induction k with
    | zero => rfl
    | succ k ih =>
      simp only [xorSumF2, ih (fun i => g i.castSucc) (fun i => h i.castSucc)]
      cases xorSumF2 (fun i => g i.castSucc) <;> cases xorSumF2 (fun i => h i.castSucc) <;>
        cases g (Fin.last k) <;> cases h (Fin.last k) <;> decide
  induction m with
  | zero => simp only [xorSumF2, hzero]
  | succ m ih =>
    simp only [xorSumF2]
    rw [ih (fun i j => f i.castSucc j), ← hadd]

private theorem xorSumF2_congr {k : Nat} {f g : Fin k → Bool} (h : ∀ i, f i = g i) :
    xorSumF2 f = xorSumF2 g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [xorSumF2, ih (fun i => h i.castSucc), h (Fin.last k)]

/-- Theorem 17(1) (Exact `F_2` Transpose Dot-Product & Affine Walsh-Hadamard Sign Identity — Lemma M2.1):
    For ALL `r : Nat`, `M : F_2^{r x r}`, and `a, u, x ∈ F_2^r`:
    1. `(M^T a) · x = a · (M x)`;
    2. `(a · u) ⊕ ((M^T a) · x) = a · (M x ⊕ u)`. -/
theorem thm17_f2_transpose_dot_and_affine_sign {r : Nat}
    (M : Fin r → Fin r → Bool) (a u x : VecF2 r) :
    dotF2 (matVecF2 (matTransposeF2 M) a) x = dotF2 a (matVecF2 M x) ∧
    xor (dotF2 a u) (dotF2 (matVecF2 (matTransposeF2 M) a) x) = dotF2 a (affActF2 M u x) := by
  have h1 : dotF2 (matVecF2 (matTransposeF2 M) a) x = dotF2 a (matVecF2 M x) := by
    simp only [matTransposeF2, matVecF2, dotF2_eq_xorSumF2]
    have hL : xorSumF2 (fun j => xorSumF2 (fun i => M i j && a i) && x j) =
              xorSumF2 (fun j => xorSumF2 (fun i => (M i j && a i) && x j)) :=
      xorSumF2_congr (fun j => xorSumF2_and_right _ _)
    have hR : xorSumF2 (fun i => a i && xorSumF2 (fun j => M i j && x j)) =
              xorSumF2 (fun i => xorSumF2 (fun j => a i && (M i j && x j))) :=
      xorSumF2_congr (fun i => xorSumF2_and_left _ _)
    rw [hL, hR, xorSumF2_comm]
    apply xorSumF2_congr; intro i
    apply xorSumF2_congr; intro j
    cases a i <;> cases M i j <;> cases x j <;> decide
  refine ⟨h1, ?_⟩
  rw [h1, affActF2, dotF2_xor_right, Bool.xor_comm]

section AdaptedBasisOperator
variable {R : Type u} [StarCommRing R]

/-- Sum over all `2^r` binary vectors `VecF2 r` in any `CommRingTwoCancel R`. -/
def sumVecF2 : {r : Nat} → (VecF2 r → R) → R
  | 0, f => f Fin.elim0
  | _ + 1, f => radd (sumVecF2 (fun v => f (vecF2Cons false v)))
                     (sumVecF2 (fun v => f (vecF2Cons true v)))

private theorem sumVecF2_congr {r : Nat} {f g : VecF2 r → R} (h : ∀ x, f x = g x) :
    sumVecF2 f = sumVecF2 g := by
  induction r with
  | zero => exact h Fin.elim0
  | succ r ih =>
    simp only [sumVecF2, ih (fun v => h (vecF2Cons false v)), ih (fun v => h (vecF2Cons true v))]

private theorem sumVecF2_zero {r : Nat} : sumVecF2 (fun _ : VecF2 r => (rzero : R)) = rzero := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [sumVecF2, ih, CommRingTwoCancel.zero_add]

private theorem sumVecF2_add {r : Nat} (f g : VecF2 r → R) :
    sumVecF2 (fun x => radd (f x) (g x)) = radd (sumVecF2 f) (sumVecF2 g) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [sumVecF2, ih]
    exact radd_swap4 _ _ _ _

private theorem sumVecF2_mul_left {r : Nat} (c : R) (f : VecF2 r → R) :
    sumVecF2 (fun x => rmul c (f x)) = rmul c (sumVecF2 f) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [sumVecF2, ih, CommRingTwoCancel.left_distrib]

private theorem sumVecF2_mul_right {r : Nat} (f : VecF2 r → R) (c : R) :
    sumVecF2 (fun x => rmul (f x) c) = rmul (sumVecF2 f) c := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [sumVecF2, ih, right_distrib]

private theorem sumVecF2_comm {r s : Nat} (f : VecF2 r → VecF2 s → R) :
    sumVecF2 (fun x => sumVecF2 (fun y => f x y)) =
    sumVecF2 (fun y => sumVecF2 (fun x => f x y)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [sumVecF2]
    rw [ih (fun v y => f (vecF2Cons false v) y), ih (fun v y => f (vecF2Cons true v) y), ← sumVecF2_add]

private theorem sumVecF2_star {r : Nat} (f : VecF2 r → R) :
    rstar (sumVecF2 f) = sumVecF2 (fun x => rstar (f x)) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [sumVecF2, StarCommRing.star_add, ih]

private theorem sumVecF2_single {r : Nat} (x : VecF2 r) (f : VecF2 r → R)
    (h : ∀ z, z ≠ x → f z = rzero) : sumVecF2 f = f x := by
  induction r with
  | zero =>
    simp only [sumVecF2]
    have hx : Fin.elim0 = x := funext (fun i => Fin.elim0 i)
    rw [hx]
  | succ r ih =>
    simp only [sumVecF2]
    let xtail : VecF2 r := fun i => x i.succ
    cases hx0 : x 0
    · have hxeq : vecF2Cons false xtail = x := funext (fun i => Fin.cases hx0.symm (fun _ => rfl) i)
      have htrue : sumVecF2 (fun v => f (vecF2Cons true v)) = rzero := by
        rw [sumVecF2_congr (fun v => h (vecF2Cons true v) (fun heq => by
          have h0 := congrFun heq 0; simp [vecF2Cons, hx0] at h0)), sumVecF2_zero]
      rw [htrue, radd_zero]
      have hfalse := ih xtail (fun v => f (vecF2Cons false v)) (fun v hv => by
        apply h (vecF2Cons false v)
        intro heq; apply hv; apply funext; intro j
        have hj := congrFun heq j.succ; simpa [vecF2Cons, xtail] using hj)
      rw [hfalse, hxeq]
    · have hxeq : vecF2Cons true xtail = x := funext (fun i => Fin.cases hx0.symm (fun _ => rfl) i)
      have hfalse : sumVecF2 (fun v => f (vecF2Cons false v)) = rzero := by
        rw [sumVecF2_congr (fun v => h (vecF2Cons false v) (fun heq => by
          have h0 := congrFun heq 0; simp [vecF2Cons, hx0] at h0)), sumVecF2_zero]
      rw [hfalse, CommRingTwoCancel.zero_add]
      have htrue := ih xtail (fun v => f (vecF2Cons true v)) (fun v hv => by
        apply h (vecF2Cons true v)
        intro heq; apply hv; apply funext; intro j
        have hj := congrFun heq j.succ; simpa [vecF2Cons, xtail] using hj)
      rw [htrue, hxeq]

/-- `2^r x 2^r` operators indexed by `VecF2 r` over any `StarCommRing R`. -/
abbrev OpF2 (R : Type u) (r : Nat) := VecF2 r → VecF2 r → R

def opId {r : Nat} : OpF2 R r := fun x y => if vecF2Eq x y then rone else rzero
def opDiag {r : Nat} (φ : VecF2 r → R) : OpF2 R r := fun x y => if vecF2Eq x y then φ x else rzero
def opSmul {r : Nat} (c : R) (A : OpF2 R r) : OpF2 R r := fun x y => rmul c (A x y)
def opDag {r : Nat} (A : OpF2 R r) : OpF2 R r := fun x y => rstar (A y x)
def opMul {r : Nat} (A B : OpF2 R r) : OpF2 R r := fun x y => sumVecF2 (fun z => rmul (A x z) (B z y))
def opConj {r : Nat} (C A : OpF2 R r) : OpF2 R r := opMul (opMul C A) (opDag C)
def opZ {r : Nat} (a : VecF2 r) : OpF2 R r := opDiag (fun x => signVal (dotF2 a x))

private theorem opMul_assoc {r : Nat} (A B C : OpF2 R r) :
    opMul (opMul A B) C = opMul A (opMul B C) := by
  funext x y; simp only [opMul]
  calc sumVecF2 (fun z => rmul (sumVecF2 (fun w => rmul (A x w) (B w z))) (C z y))
      = sumVecF2 (fun z => sumVecF2 (fun w => rmul (rmul (A x w) (B w z)) (C z y))) :=
          sumVecF2_congr (fun z => (sumVecF2_mul_right _ _).symm)
    _ = sumVecF2 (fun w => sumVecF2 (fun z => rmul (rmul (A x w) (B w z)) (C z y))) :=
          sumVecF2_comm _
    _ = sumVecF2 (fun w => sumVecF2 (fun z => rmul (A x w) (rmul (B w z) (C z y)))) :=
          sumVecF2_congr (fun w => sumVecF2_congr (fun z => CommRingTwoCancel.mul_assoc _ _ _))
    _ = sumVecF2 (fun w => rmul (A x w) (sumVecF2 (fun z => rmul (B w z) (C z y)))) :=
          sumVecF2_congr (fun w => sumVecF2_mul_left _ _)

private theorem opMul_id {r : Nat} (A : OpF2 R r) : opMul A opId = A := by
  funext x y; simp only [opMul, opId]
  rw [sumVecF2_single y]
  · rw [(vecF2Eq_true_iff y y).mpr rfl]; simp [rmul_one]
  · intro z hz
    have hne : vecF2Eq z y = false := by
      cases h : vecF2Eq z y
      · rfl
      · exact absurd ((vecF2Eq_true_iff z y).mp h) hz
    simp [hne, rmul_zero]

private theorem opDiag_mul {r : Nat} (φ : VecF2 r → R) (A : OpF2 R r) (x y : VecF2 r) :
    opMul (opDiag φ) A x y = rmul (φ x) (A x y) := by
  simp only [opMul, opDiag]
  rw [sumVecF2_single x]
  · rw [(vecF2Eq_true_iff x x).mpr rfl]; simp
  · intro z hz
    have hne : vecF2Eq x z = false := by
      cases h : vecF2Eq x z
      · rfl
      · exact absurd ((vecF2Eq_true_iff x z).mp h).symm hz
    simp [hne, rzero_mul]

private theorem opMul_diag {r : Nat} (A : OpF2 R r) (φ : VecF2 r → R) (x y : VecF2 r) :
    opMul A (opDiag φ) x y = rmul (A x y) (φ y) := by
  simp only [opMul, opDiag]
  rw [sumVecF2_single y]
  · rw [(vecF2Eq_true_iff y y).mpr rfl]; simp
  · intro z hz
    have hne : vecF2Eq z y = false := by
      cases h : vecF2Eq z y
      · rfl
      · exact absurd ((vecF2Eq_true_iff z y).mp h) hz
    simp [hne, rmul_zero]

private theorem opDag_diag {r : Nat} (φ : VecF2 r → R) :
    opDag (opDiag φ) = opDiag (fun x => rstar (φ x)) := by
  funext x y; simp only [opDag, opDiag]
  by_cases h : x = y
  · subst h; rw [(vecF2Eq_true_iff x x).mpr rfl]; simp
  · have h1 : vecF2Eq y x = false := by
      cases he : vecF2Eq y x
      · rfl
      · exact absurd ((vecF2Eq_true_iff y x).mp he).symm h
    have h2 : vecF2Eq x y = false := by
      cases he : vecF2Eq x y
      · rfl
      · exact absurd ((vecF2Eq_true_iff x y).mp he) h
    simp [h1, h2, StarCommRing.star_zero]

/-- Theorem 17(2) (Full `2^r x 2^r` Operator Proof of Adapted-Basis Pure-Cubic `D C D^* = K(M_C, u_C) C` —
    Lemma M2.1(2), ALL `StarCommRing R`, ALL `r : Nat`):
    For ANY diagonal operator `D = ∑_a c(a) Z^a = diag(φ)` on `F_2^r` and ANY unitary `C` obeying
    the adapted-basis conjugation law `C Z^a C^* = (-1)^{a·u} Z^{M^T a}` for all `a ∈ F_2^r`:
    1. `C D^* C^* = diag_x(φ(M x ⊕ u)^*)` identically;
    2. `D C D^* = K(M, u) · C` identically, where `K(M, u) := diag_x(φ(x) · φ(M x ⊕ u)^*)`! -/
theorem thm17_adapted_basis_DCD_identity {r : Nat}
    (c : VecF2 r → R) (C : OpF2 R r) (M : Fin r → Fin r → Bool) (u : VecF2 r)
    (hCL : opMul (opDag C) C = opId)
    (hC_Z : ∀ a : VecF2 r, opConj C (opZ a) = opSmul (signVal (dotF2 a u)) (opZ (matVecF2 (matTransposeF2 M) a))) :
    let φ : VecF2 r → R := fun x => sumVecF2 (fun a => rmul (c a) (signVal (dotF2 a x)))
    let D : OpF2 R r := opDiag φ
    let K : OpF2 R r := opDiag (fun x => rmul (φ x) (rstar (φ (affActF2 M u x))))
    opConj C (opDag D) = opDiag (fun x => rstar (φ (affActF2 M u x))) ∧
    opMul (opMul D C) (opDag D) = opMul K C := by
  intro φ D K
  have hCDC : opConj C (opDag D) = opDiag (fun x => rstar (φ (affActF2 M u x))) := by
    funext x y
    rw [opDag_diag]
    -- Expand (opConj C (opDiag (rstar ∘ φ))) x y = ∑_z C x z * rstar(φ z) * (opDag C) z y
    have hconj_diag : ∀ (ψ : VecF2 r → R),
        opConj C (opDiag ψ) x y = sumVecF2 (fun z => rmul (rmul (C x z) (ψ z)) (opDag C z y)) := by
      intro ψ
      simp only [opConj, opMul]
      apply sumVecF2_congr; intro z
      rw [show sumVecF2 (fun w => rmul (C x w) (opDiag ψ w z)) = rmul (C x z) (ψ z) from opMul_diag C ψ x z]
    rw [hconj_diag (fun z => rstar (φ z))]
    -- Pull sumVecF2 over `a` out of `rstar (φ z)`!
    have hstep1 :
        sumVecF2 (fun z => rmul (rmul (C x z) (rstar (φ z))) (opDag C z y)) =
        sumVecF2 (fun a => rmul (rstar (c a)) (opConj C (opZ a) x y)) := by
      calc sumVecF2 (fun z => rmul (rmul (C x z) (rstar (φ z))) (opDag C z y))
          = sumVecF2 (fun z => sumVecF2 (fun a =>
              rmul (rmul (C x z) (rmul (rstar (c a)) (signVal (dotF2 a z)))) (opDag C z y))) := by
              apply sumVecF2_congr; intro z
              simp only [φ, sumVecF2_star]
              rw [← sumVecF2_mul_left, ← sumVecF2_mul_right]
              apply sumVecF2_congr; intro a
              rw [StarCommRing.star_mul, signVal_star]
        _ = sumVecF2 (fun a => sumVecF2 (fun z =>
              rmul (rmul (C x z) (rmul (rstar (c a)) (signVal (dotF2 a z)))) (opDag C z y))) :=
              sumVecF2_comm _
        _ = sumVecF2 (fun a => rmul (rstar (c a)) (opConj C (opZ a) x y)) := by
              apply sumVecF2_congr; intro a
              simp only [opZ]
              rw [hconj_diag (fun z => signVal (dotF2 a z)), ← sumVecF2_mul_left]
              apply sumVecF2_congr; intro z
              -- (C x z * (rstar(c a) * signVal)) * (opDag C z y) = rstar(c a) * ((C x z * signVal) * opDag C z y)
              calc rmul (rmul (C x z) (rmul (rstar (c a)) (signVal (dotF2 a z)))) (opDag C z y)
                  = rmul (rmul (rstar (c a)) (rmul (C x z) (signVal (dotF2 a z)))) (opDag C z y) := by
                      congr 1
                      rw [← CommRingTwoCancel.mul_assoc, CommRingTwoCancel.mul_comm (C x z) (rstar (c a)),
                          CommRingTwoCancel.mul_assoc]
                _ = rmul (rstar (c a)) (rmul (rmul (C x z) (signVal (dotF2 a z))) (opDag C z y)) :=
                      CommRingTwoCancel.mul_assoc _ _ _
    rw [hstep1]
    have hstep2 :
        sumVecF2 (fun a => rmul (rstar (c a)) (opConj C (opZ a) x y)) =
        sumVecF2 (fun a => rmul (rstar (c a))
          (if vecF2Eq x y then signVal (dotF2 a (affActF2 M u x)) else rzero)) := by
      apply sumVecF2_congr; intro a
      rw [hC_Z a]
      simp only [opSmul, opZ, opDiag]
      cases vecF2Eq x y
      · simp [rmul_zero]
      · simp only [↓reduceIte, signVal_mul, (thm17_f2_transpose_dot_and_affine_sign M a u x).2]
    rw [hstep2]
    simp only [opDiag]
    cases vecF2Eq x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sumVecF2_congr (fun a => rmul_zero _), sumVecF2_zero]
    · simp only [↓reduceIte, φ, sumVecF2_star]
      apply sumVecF2_congr; intro a
      rw [StarCommRing.star_mul, signVal_star]
  refine ⟨hCDC, ?_⟩
  calc opMul (opMul D C) (opDag D)
      = opMul (opMul (opMul D C) (opDag D)) opId := (opMul_id _).symm
    _ = opMul (opMul (opMul D C) (opDag D)) (opMul (opDag C) C) := by rw [hCL]
    _ = opMul (opMul D (opConj C (opDag D))) C := by simp only [opConj, opMul_assoc]
    _ = opMul (opMul D (opDiag (fun x => rstar (φ (affActF2 M u x))))) C := by rw [hCDC]
    _ = opMul K C := by
          congr 1; funext x y
          rw [opDiag_mul]
          simp only [K, opDiag]
          cases vecF2Eq x y
          · simp [rmul_zero]
          · simp only [↓reduceIte]

end AdaptedBasisOperator

/-- Theorem 17(3) (Lemma M2.1(3) Mod-8 Phase Engine & `T_0 T_1 CS_{01}` Hidden-`CZ` Identity):
    1. Exact binary XOR linearization: `boolToInt (a ^^ b) = a + b - 2*a*b`;
    2. Exact second-difference formula on `y_p(x) = (M x ⊕ u)_p`:
       `boolToInt ((m1 ^^ m2) ^^ u) - boolToInt (m1 ^^ u) - boolToInt (m2 ^^ u) + boolToInt u = -2 * m1 * m2 * (1 - 2 * u)`;
    3. Exact `T_0 T_1 CS_{01}` hidden-`CZ` mod-8 identity:
       `(x0 + x1 + 2*x0*x1) % 8 = ((x0 ^^ x1) + 4*x0*x1) % 8`. -/
theorem thm17_m21_mod8_phase_and_cs01_identity (a b u : Bool) :
    (boolToInt (xor a b) = boolToInt a + boolToInt b - 2 * boolToInt a * boolToInt b) ∧
    (boolToInt (xor (xor a b) u) - boolToInt (xor a u) - boolToInt (xor b u) + boolToInt u =
      (-2) * boolToInt a * boolToInt b * (1 - 2 * boolToInt u)) ∧
    ((boolToInt a + boolToInt b + 2 * boolToInt a * boolToInt b) % 8 =
      (boolToInt (xor a b) + 4 * boolToInt a * boolToInt b) % 8) := by
  cases a <;> cases b <;> cases u <;> decide

/-- Integer dot product `∑_i boolToInt (u i) * boolToInt (v i)` on `F_2^m`. -/
def dotInt : {m : Nat} → VecF2 m → VecF2 m → Int
  | 0, _, _ => 0
  | m + 1, u, v =>
      dotInt (fun i : Fin m => u i.castSucc) (fun i : Fin m => v i.castSucc) +
      boolToInt (u (Fin.last m)) * boolToInt (v (Fin.last m))

/-- Componentwise Hadamard product `u ⊙ v` on `F_2^m`. -/
def hadamardF2 {m : Nat} (u v : VecF2 m) : VecF2 m := fun i => u i && v i

/-- Exact Hermitian qubit Pauli multiplication phase `θ(u, v) ∈ Z/4Z` where
    `W_u W_v = i^{θ(u, v)} W_{u ⊕ v}` and `W_{(uZ, uX)} = i^{uZ · uX} Z^{uZ} X^{uX}`. -/
def pauliPhaseMod4 {m : Nat} (uZ uX vZ vX : VecF2 m) : Int :=
  dotInt uZ uX + dotInt vZ vX - dotInt (vecXor uZ vZ) (vecXor uX vX) + 2 * dotInt uX vZ

private theorem dotInt_comm {m : Nat} (u v : VecF2 m) : dotInt u v = dotInt v u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [dotInt, ih (fun i => u i.castSucc) (fun i => v i.castSucc), Int.mul_comm]

/-- Theorem 17(4) (Exact Qubit Pauli `Z`-Shift Multiplication Phase — Theorem 17(2) Step (iii), ALL `m`):
    For EVERY `m : Nat` and ALL `a, b, t ∈ F_2^m`,
      `θ((a, b), (t, 0)) ≡ t · b + 2 * a · (b ⊙ t) (mod 4)`
    (in fact exact in `Z`!). -/
theorem thm17_pauli_phase_z_shift_identity {m : Nat} (a b t : VecF2 m) :
    pauliPhaseMod4 a b t (fun _ => false) = dotInt t b + 2 * dotInt a (hadamardF2 b t) ∧
    pauliPhaseMod4 a b t (fun _ => false) % 4 = (dotInt t b + 2 * dotInt a (hadamardF2 b t)) % 4 := by
  have hexact : pauliPhaseMod4 a b t (fun _ => false) = dotInt t b + 2 * dotInt a (hadamardF2 b t) := by
    unfold pauliPhaseMod4
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [dotInt]
      have hih := ih (fun i => a i.castSucc) (fun i => b i.castSucc) (fun i => t i.castSucc)
      have hcs1 : (fun i : Fin m => vecXor a t i.castSucc) =
                  vecXor (fun i => a i.castSucc) (fun i => t i.castSucc) := rfl
      have hcs2 : (fun i : Fin m => vecXor b (fun _ => false) i.castSucc) =
                  vecXor (fun i => b i.castSucc) (fun _ => false) := rfl
      have hcs3 : (fun i : Fin m => hadamardF2 b t i.castSucc) =
                  hadamardF2 (fun i => b i.castSucc) (fun i => t i.castSucc) := rfl
      rw [hcs1, hcs2, hcs3]
      simp only [vecXor, hadamardF2, Bool.xor_false] at hih ⊢
      have hlast :
          boolToInt (a (Fin.last m)) * boolToInt (b (Fin.last m)) +
          boolToInt (t (Fin.last m)) * boolToInt false -
          boolToInt (xor (a (Fin.last m)) (t (Fin.last m))) * boolToInt (b (Fin.last m)) +
          2 * (boolToInt (b (Fin.last m)) * boolToInt (t (Fin.last m))) =
          boolToInt (t (Fin.last m)) * boolToInt (b (Fin.last m)) +
          2 * (boolToInt (a (Fin.last m)) * boolToInt (b (Fin.last m) && t (Fin.last m))) := by
        cases a (Fin.last m) <;> cases b (Fin.last m) <;> cases t (Fin.last m) <;> decide
      omega
  exact ⟨hexact, by rw [hexact]⟩

/-- Theorem 17(5) (Exact `a`-Cancellation Identity over `F_2 / Z/4Z` — Theorem 17(2) Step (iii), ALL `m`):
    For ANY `m : Nat`, ANY `(a, b) = S_y^{-1} g`, and `t = Q_s b ∈ F_2^m`:
    given the diagonal Clifford phase law
      `2 * λ_{D_s}(a, b) ≡ c_s(b) + t · b + 2 * a · (b ⊙ t) (mod 4)`
    and the Clifford cocycle law
      `2 * ψ_y(a, b) + 2 * φ_y(t) + θ_g ≡ θ((a, b), (t, 0)) + 2 * ψ_y(a ⊕ t, b) (mod 4)`,
    the `a`-dependent term `2 * a · (b ⊙ t)` cancels IDENTICALLY modulo 4, yielding
      `2 * (ψ_y(a, b) + λ_{D_s}(a, b) + ψ_y(a ⊕ t, b)) ≡ 2 * φ_y(t) + c_s(b) + θ_g (mod 4)`
    and (via symplectic parity `θ_g ≡ b · t (mod 2)`)
      `≡ 2 * φ_y(t) + c_s(b) + 2 * (b · t) - θ_g (mod 4)`
    — completely independent of `a`! -/
theorem thm17_exact_a_cancellation {m : Nat} (a b t : VecF2 m)
    (psi_ab psi_atb phi_t lam_Ds c_s_b theta_g : Int)
    (hDs : (2 * lam_Ds) % 4 = (c_s_b + dotInt t b + 2 * dotInt a (hadamardF2 b t)) % 4)
    (hcoc : (2 * psi_ab + 2 * phi_t + theta_g) % 4 =
            (pauliPhaseMod4 a b t (fun _ => false) + 2 * psi_atb) % 4) :
    (2 * (psi_ab + lam_Ds + psi_atb)) % 4 = (2 * phi_t + c_s_b + theta_g) % 4 ∧
    (theta_g % 2 = dotInt b t % 2 →
      (2 * (psi_ab + lam_Ds + psi_atb)) % 4 =
        (2 * phi_t + c_s_b + 2 * dotInt b t - theta_g) % 4) := by
  have hphase := (thm17_pauli_phase_z_shift_identity a b t).1
  rw [hphase] at hcoc
  have hmain : (2 * (psi_ab + lam_Ds + psi_atb)) % 4 = (2 * phi_t + c_s_b + theta_g) % 4 := by
    omega
  refine ⟨hmain, ?_⟩
  intro hpar
  rw [hmain]
  omega

end Theorem17

end CliffordP5

