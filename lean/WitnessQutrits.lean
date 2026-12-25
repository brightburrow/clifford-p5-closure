/-
  WitnessQutrits.lean
  Standalone Lean 4 (v4.33.1) exact 27x27 qutrit certificates over Z[omega_9][1/3]
  for BrightBurrow Labs' Clifford Hierarchy P^5 Closure & Odd-Prime Structure repository.
  Author: BrightBurrow Labs
  Zero Mathlib. Pure Lean 4 kernel verification.

  Contents:
  1. Exact cyclotomic ring `Z9 = Z[omega_9]` and localized *-ring `DZ9 = Z[omega_9][1/3]`
     (no `sqrt 3` required: `G_1 = ((omega_3 - omega_3^2)/3) * DFT_3 = i * F_3` lies in
     `U(3) ∩ M_3(DZ9)` and realizes exact Fourier conjugation `G_1 M G_1† = F_3 M F_3†`).
  2. Exact 1-qutrit and 3-qutrit Weyl group & Clifford hierarchy `InCH1`, `InCH3` over any
     `StarCommRing` equipped with a primitive cube root of unity, including Clifford
     invariance, tensor-product closure, universal diagonal cubic closure (`diagPoly3_in_C3`),
     and exact preservation under injective `StarRingHom`s (lifting all results to C).
  3. 3-Qutrit `(L_3)` Wire-Collision Refutation `(W_L3, U_L3)` (Thm. 6(2)):
     exact `W^3 = I`, `U^3 = I`, `W U = U W`, `W, U, W† U ∈ C^(3)_3(3)`, `W U ∉ C^(3)_3(3)`.
  4. Minimal 3-Qutrit `mu_3 = 5/9` Witness `V59 ∈ U(27)` (Thm. O6):
     exact unitarity, 6/6 single-qutrit generators in `C^(3)_3(3)`, exact 729-Pauli
     characterization (`405/729 = 5/9`), explicit failing conjugate `V59 (Z_1 Z_2) V59† ∉ C^(3)_3(3)`,
     exact adjoint asymmetry witness `V59† X_0 V59 ∉ C^(3)_3(3)`, and lift to any extension.
-/

import AlgebraCores

namespace CliffordP5.WitnessQutrits

open CliffordP5

private theorem matConj_id_left {R : Type u} [StarCommRing R] {N : Nat} (A : Mat R N) :
    matConj (matId N) A = A := by
  simp only [matConj, matDag_id, matId_mul, matMul_id]

private theorem matMul_add {R : Type u} [CommRingTwoCancel R] {N : Nat} (A B C : Mat R N) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  apply matExt; intro i j; simp only [matMul, matAdd]
  rw [← sumFin_add]; exact sumFin_congr (fun k => CommRingTwoCancel.left_distrib (A i k) (B k j) (C k j))

private theorem matAdd_mul {R : Type u} [CommRingTwoCancel R] {N : Nat} (A B C : Mat R N) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  apply matExt; intro i j; simp only [matMul, matAdd]
  rw [← sumFin_add]; exact sumFin_congr (fun k => right_distrib (A i k) (B i k) (C k j))

private theorem matDag_add {R : Type u} [StarCommRing R] {N : Nat} (A B : Mat R N) :
    matDag (matAdd A B) = matAdd (matDag A) (matDag B) :=
  matExt (fun i j => StarCommRing.star_add (A j i) (B j i))

private theorem matConj_of_conj {R : Type u} [StarCommRing R] {N : Nat} (G D P : Mat R N) :
    matConj (matConj G D) P = matConj G (matConj D (matConj (matDag G) P)) := by
  simp only [matConj, matDag_mul, matDag_dag, matMul_assoc]

private theorem matConj_conj_distrib {R : Type u} [StarCommRing R] {N : Nat} {U D X : Mat R N} (hU : IsUnitary U) :
    matConj U (matConj D X) = matConj (matConj U D) (matConj U X) := by
  conv => lhs; arg 2; rw [matConj]
  rw [matConj_mul hU, matConj_mul hU, ← matConj_dag_eq]; rfl

private theorem matConj_comm_dag_symm {R : Type u} [StarCommRing R] {N : Nat} {U D : Mat R N}
    (hU : IsUnitary U) (h : matConj (matDag U) D = D) : matConj U D = D := by
  have h1 := congrArg (matConj U) h
  rw [← matConj_comp, hU.2, matConj_id_left] at h1; exact h1.symm

private theorem matConj_diag_conj_eq {R : Type u} [StarCommRing R] {N : Nat}
    {D G R0 : Mat R N} (hG : IsUnitary G) (hR0 : IsUnitary R0) (hGD : matConj (matDag G) D = D) :
    matConj D (matConj G R0) = matMul (matConj G R0) (matConj G (matMul (matConj (matDag R0) D) (matDag D))) := by
  have hGD' : matConj G D = D := matConj_comm_dag_symm hG hGD
  have hGDd : matConj G (matDag D) = matDag D := by rw [← matConj_dag_eq, hGD']
  have hK_u : IsUnitary (matConj G R0) := isUnitary_conj hG hR0
  have hstep : matConj G (matConj (matDag R0) D) = matConj (matDag (matConj G R0)) D := by
    rw [matConj_dag_eq, matConj_conj_distrib hG, hGD']
  rw [matConj_mul hG, hstep, hGDd]
  generalize matConj G R0 = K at hK_u ⊢
  simp only [matConj, matDag_dag, ← matMul_assoc]
  rw [hK_u.2, matId_mul]

private theorem comm_cyc_mul_comm {R : Type u} [StarCommRing R] {N : Nat} {K C : Mat R N}
    (hC : IsUnitary C) (hcomm : matMul C K = matMul K C) :
    matMul C (matMul K (matDag C)) = matMul (matMul K (matDag C)) C := by
  rw [← matMul_assoc, hcomm, matMul_assoc, hC.2, matMul_id, matMul_assoc, hC.1, matMul_id]

-- ============================================================================
-- SECTION 1: EXACT CYCLOTOMIC RING Z9 = Z[omega_9] AND DZ9 = Z[omega_9][1/3]
-- ============================================================================

/-- Elements of `Z[omega_9] = Z[x] / (x^6 + x^3 + 1)`:
    `c0 + c1*w + c2*w^2 + c3*w^3 + c4*w^4 + c5*w^5`, where `w^6 = -1 - w^3` and `w_3 = w^3`. -/
structure Z9 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  deriving DecidableEq, Repr

namespace Z9

def zero : Z9 := ⟨0, 0, 0, 0, 0, 0⟩
def one : Z9 := ⟨1, 0, 0, 0, 0, 0⟩
def ofInt (n : Int) : Z9 := ⟨n, 0, 0, 0, 0, 0⟩
def w9 : Z9 := ⟨0, 1, 0, 0, 0, 0⟩
def w3 : Z9 := ⟨0, 0, 0, 1, 0, 0⟩

def add (a b : Z9) : Z9 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5⟩

def neg (a : Z9) : Z9 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5⟩

def mul (a b : Z9) : Z9 :=
  let s0 := a.c0 * b.c0
  let s1 := a.c0 * b.c1 + a.c1 * b.c0
  let s2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let s3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let s4 := a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0
  let s5 := a.c0 * b.c5 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1 + a.c5 * b.c0
  let s6 := a.c1 * b.c5 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2 + a.c5 * b.c1
  let s7 := a.c2 * b.c5 + a.c3 * b.c4 + a.c4 * b.c3 + a.c5 * b.c2
  let s8 := a.c3 * b.c5 + a.c4 * b.c4 + a.c5 * b.c3
  let s9 := a.c4 * b.c5 + a.c5 * b.c4
  let s10 := a.c5 * b.c5
  ⟨s0 - s6 + s9, s1 - s7 + s10, s2 - s8, s3 - s6, s4 - s7, s5 - s8⟩

/-- Complex conjugation `w^k -> w^{9 - k}` on `Z[omega_9]`. -/
def star (a : Z9) : Z9 :=
  ⟨a.c0 - a.c3, -a.c2, -a.c1, -a.c3, a.c5 - a.c2, a.c4 - a.c1⟩

def smulInt (k : Int) (a : Z9) : Z9 :=
  ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3, k * a.c4, k * a.c5⟩

def isDiv3 (a : Z9) : Bool :=
  (a.c0 % 3 == 0) && (a.c1 % 3 == 0) && (a.c2 % 3 == 0) &&
  (a.c3 % 3 == 0) && (a.c4 % 3 == 0) && (a.c5 % 3 == 0)

def div3 (a : Z9) : Z9 :=
  ⟨a.c0 / 3, a.c1 / 3, a.c2 / 3, a.c3 / 3, a.c4 / 3, a.c5 / 3⟩

theorem smulInt_eq_mul (k : Int) (a : Z9) : smulInt k a = mul (ofInt k) a := by
  cases a; simp only [smulInt, mul, ofInt, mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem smulInt_one (a : Z9) : smulInt 1 a = a := by
  cases a; simp only [smulInt, Int.one_mul]

theorem smulInt_zero_right (k : Int) : smulInt k zero = zero := by
  simp only [smulInt, zero, Int.mul_zero]

theorem smulInt_mul (k m : Int) (a : Z9) : smulInt (k * m) a = smulInt k (smulInt m a) := by
  cases a; simp only [smulInt, Int.mul_assoc]

theorem smulInt_cancel {k : Int} (hk : k ≠ 0) {a b : Z9} (h : smulInt k a = smulInt k b) : a = b := by
  cases a; cases b
  simp only [smulInt, mk.injEq] at h ⊢
  exact ⟨Int.eq_of_mul_eq_mul_left hk h.1, Int.eq_of_mul_eq_mul_left hk h.2.1,
         Int.eq_of_mul_eq_mul_left hk h.2.2.1, Int.eq_of_mul_eq_mul_left hk h.2.2.2.1,
         Int.eq_of_mul_eq_mul_left hk h.2.2.2.2.1, Int.eq_of_mul_eq_mul_left hk h.2.2.2.2.2⟩

theorem isDiv3_iff (a : Z9) :
    a.isDiv3 = true ↔
      a.c0 % 3 = 0 ∧ a.c1 % 3 = 0 ∧ a.c2 % 3 = 0 ∧ a.c3 % 3 = 0 ∧ a.c4 % 3 = 0 ∧ a.c5 % 3 = 0 := by
  simp only [isDiv3, Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem smulInt_3_div3 {a : Z9} (h : a.isDiv3 = true) : smulInt 3 (div3 a) = a := by
  rw [isDiv3_iff] at h
  cases a; simp only [smulInt, div3, mk.injEq] at h ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem isDiv3_star (a : Z9) : a.star.isDiv3 = a.isDiv3 := by
  cases h : a.isDiv3
  · cases h2 : a.star.isDiv3
    · rfl
    · exfalso; rw [isDiv3_iff] at h2
      have h1 : a.isDiv3 = true := by
        rw [isDiv3_iff]; cases a; simp only [star] at h2 ⊢
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
      rw [h] at h1; exact Bool.noConfusion h1
  · rw [isDiv3_iff] at h ⊢; cases a; simp only [star] at h ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem isDiv3_neg (a : Z9) : a.neg.isDiv3 = a.isDiv3 := by
  cases h : a.isDiv3
  · cases h2 : a.neg.isDiv3
    · rfl
    · exfalso; rw [isDiv3_iff] at h2
      have h1 : a.isDiv3 = true := by
        rw [isDiv3_iff]; cases a; simp only [neg] at h2 ⊢
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
      rw [h] at h1; exact Bool.noConfusion h1
  · rw [isDiv3_iff] at h ⊢; cases a; simp only [neg] at h ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem isDiv3_smulInt_3 (a : Z9) : (smulInt 3 a).isDiv3 = true := by
  rw [isDiv3_iff]; cases a; simp only [smulInt]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end Z9

instance : StarCommRing Z9 where
  rzero := Z9.zero
  rone := Z9.one
  radd := Z9.add
  rneg := Z9.neg
  rmul := Z9.mul
  rstar := Z9.star
  add_assoc a b c := by cases a; cases b; cases c; simp only [Z9.add, Z9.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  add_comm a b := by cases a; cases b; simp only [Z9.add, Z9.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  zero_add a := by cases a; simp only [Z9.zero, Z9.add, Int.zero_add]
  add_left_neg a := by cases a; simp only [Z9.neg, Z9.add, Z9.zero, Int.add_left_neg]
  mul_assoc a b c := by cases a; cases b; cases c; simp only [Z9.mul, Z9.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  mul_comm a b := by cases a; cases b; simp only [Z9.mul, Z9.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  one_mul a := by cases a; simp only [Z9.one, Z9.mul, Z9.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  left_distrib a b c := by cases a; cases b; cases c; simp only [Z9.add, Z9.mul, Z9.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  two_cancel a h := by cases a; simp only [Z9.add, Z9.zero, Z9.mk.injEq] at h ⊢; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  star_zero := by decide
  star_one := by decide
  star_add a b := by cases a; cases b; simp only [Z9.add, Z9.star, Z9.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  star_neg a := by cases a; simp only [Z9.neg, Z9.star, Z9.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  star_mul a b := by cases a; cases b; simp only [Z9.mul, Z9.star, Z9.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  star_star a := by cases a; simp only [Z9.star, Z9.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  one_ne_zero := by decide

private theorem pow3_ne_zero (e : Nat) : ((3 : Int) ^ e) ≠ 0 := by
  induction e with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]; intro h
    rcases Int.mul_eq_zero.mp h with h1 | h2
    · exact ih h1
    · exact absurd h2 (by decide)

/-- Canonical normalized elements of `DZ9 = Z[omega_9][1/3]`, representing `num / 3^exp`. -/
structure DZ9 where
  num : Z9
  exp : Nat
  norm : exp = 0 ∨ num.isDiv3 = false
  deriving DecidableEq, Repr

namespace DZ9

def mkNorm (a : Z9) (e : Nat) : DZ9 :=
  if a = Z9.zero then ⟨Z9.zero, 0, Or.inl rfl⟩
  else match e with
  | 0 => ⟨a, 0, Or.inl rfl⟩
  | e' + 1 =>
    if hdiv : a.isDiv3 = true then mkNorm a.div3 e'
    else ⟨a, e' + 1, Or.inr (Bool.eq_false_iff.mpr hdiv)⟩

theorem mkNorm_cross (a : Z9) (e : Nat) :
    Z9.smulInt ((3 : Int) ^ e) (mkNorm a e).num = Z9.smulInt ((3 : Int) ^ (mkNorm a e).exp) a := by
  induction e generalizing a with
  | zero =>
    simp only [mkNorm]; split
    · next h0 => subst h0; simp only [Int.pow_zero, Z9.smulInt_one]
    · rfl
  | succ e' ih =>
    simp only [mkNorm]; split
    · next h0 => subst h0; simp only [Int.pow_zero, Z9.smulInt_zero_right]
    · split
      · next hdiv =>
        have hih := ih a.div3
        have h3a : Z9.smulInt 3 a.div3 = a := Z9.smulInt_3_div3 hdiv
        calc Z9.smulInt ((3 : Int) ^ (e' + 1)) (mkNorm a.div3 e').num
            = Z9.smulInt (3 * (3 : Int) ^ e') (mkNorm a.div3 e').num := by rw [Int.pow_succ, Int.mul_comm]
          _ = Z9.smulInt 3 (Z9.smulInt ((3 : Int) ^ e') (mkNorm a.div3 e').num) := Z9.smulInt_mul _ _ _
          _ = Z9.smulInt 3 (Z9.smulInt ((3 : Int) ^ (mkNorm a.div3 e').exp) a.div3) := by rw [hih]
          _ = Z9.smulInt ((3 : Int) ^ (mkNorm a.div3 e').exp) (Z9.smulInt 3 a.div3) := by
              rw [← Z9.smulInt_mul, Int.mul_comm, Z9.smulInt_mul]
          _ = Z9.smulInt ((3 : Int) ^ (mkNorm a.div3 e').exp) a := by rw [h3a]
      · rfl

theorem eq_of_cross {x y : DZ9}
    (h : Z9.smulInt ((3 : Int) ^ y.exp) x.num = Z9.smulInt ((3 : Int) ^ x.exp) y.num) : x = y := by
  have hexp : x.exp = y.exp := by
    by_cases hlt : x.exp < y.exp
    · exfalso
      have hdiff : y.exp = x.exp + (y.exp - x.exp) := by omega
      have hpos : y.exp - x.exp = (y.exp - x.exp - 1) + 1 := by omega
      rw [hdiff, Int.pow_add, Z9.smulInt_mul] at h
      have h2 : Z9.smulInt ((3 : Int) ^ (y.exp - x.exp)) x.num = y.num :=
        Z9.smulInt_cancel (pow3_ne_zero x.exp) h
      rw [hpos, Int.pow_succ, Int.mul_comm, Z9.smulInt_mul] at h2
      have hdiv : y.num.isDiv3 = true := by rw [← h2]; exact Z9.isDiv3_smulInt_3 _
      rcases y.norm with hy0 | hynd
      · omega
      · rw [hynd] at hdiv; exact Bool.noConfusion hdiv
    · by_cases hgt : y.exp < x.exp
      · exfalso
        have hdiff : x.exp = y.exp + (x.exp - y.exp) := by omega
        have hpos : x.exp - y.exp = (x.exp - y.exp - 1) + 1 := by omega
        rw [hdiff, Int.pow_add, Z9.smulInt_mul] at h
        have h2 : x.num = Z9.smulInt ((3 : Int) ^ (x.exp - y.exp)) y.num :=
          Z9.smulInt_cancel (pow3_ne_zero y.exp) h
        rw [hpos, Int.pow_succ, Int.mul_comm, Z9.smulInt_mul] at h2
        have hdiv : x.num.isDiv3 = true := by rw [h2]; exact Z9.isDiv3_smulInt_3 _
        rcases x.norm with hx0 | hxnd
        · omega
        · rw [hxnd] at hdiv; exact Bool.noConfusion hdiv
      · omega
  cases x with | mk xn xe xnorm =>
  cases y with | mk yn ye ynorm =>
  simp only at hexp h; subst hexp
  have hnum := Z9.smulInt_cancel (pow3_ne_zero xe) h
  subst hnum; rfl

def ofZ9 (a : Z9) : DZ9 := ⟨a, 0, Or.inl rfl⟩
def zero : DZ9 := ofZ9 Z9.zero
def one : DZ9 := ofZ9 Z9.one
def third : DZ9 := ⟨Z9.one, 1, Or.inr (by decide)⟩

def add (x y : DZ9) : DZ9 :=
  mkNorm (Z9.add (Z9.smulInt ((3 : Int) ^ y.exp) x.num) (Z9.smulInt ((3 : Int) ^ x.exp) y.num)) (x.exp + y.exp)

def neg (x : DZ9) : DZ9 :=
  ⟨x.num.neg, x.exp, by rcases x.norm with h | h; exact Or.inl h; exact Or.inr (by rw [Z9.isDiv3_neg, h])⟩

def mul (x y : DZ9) : DZ9 :=
  mkNorm (Z9.mul x.num y.num) (x.exp + y.exp)

def star (x : DZ9) : DZ9 :=
  ⟨x.num.star, x.exp, by rcases x.norm with h | h; exact Or.inl h; exact Or.inr (by rw [Z9.isDiv3_star, h])⟩

private theorem add_cross_s (x y : DZ9) :
    Z9.smulInt ((3 : Int) ^ (x.exp + y.exp)) (add x y).num =
    Z9.smulInt ((3 : Int) ^ (add x y).exp)
      (Z9.add (Z9.smulInt ((3 : Int) ^ y.exp) x.num) (Z9.smulInt ((3 : Int) ^ x.exp) y.num)) :=
  mkNorm_cross _ _

private theorem mul_cross_s (x y : DZ9) :
    Z9.smulInt ((3 : Int) ^ (x.exp + y.exp)) (mul x y).num =
    Z9.smulInt ((3 : Int) ^ (mul x y).exp) (Z9.mul x.num y.num) :=
  mkNorm_cross _ _

private theorem smul_add_z9 (k : Int) (a b : Z9) :
    Z9.smulInt k (Z9.add a b) = Z9.add (Z9.smulInt k a) (Z9.smulInt k b) := by
  cases a; cases b; simp only [Z9.smulInt, Z9.add, Int.mul_add]

private theorem smul_mul_left_z9 (k : Int) (a b : Z9) :
    Z9.smulInt k (Z9.mul a b) = Z9.mul (Z9.smulInt k a) b := by
  rw [Z9.smulInt_eq_mul, Z9.smulInt_eq_mul]; exact (CommRingTwoCancel.mul_assoc (Z9.ofInt k) a b).symm

private theorem smul_mul_right_z9 (k : Int) (a b : Z9) :
    Z9.smulInt k (Z9.mul a b) = Z9.mul a (Z9.smulInt k b) := by
  cases a; cases b; simp only [Z9.smulInt, Z9.mul, Z9.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

private theorem smul_comm_z9 (k m : Int) (a : Z9) :
    Z9.smulInt k (Z9.smulInt m a) = Z9.smulInt m (Z9.smulInt k a) := by
  rw [← Z9.smulInt_mul, Int.mul_comm k m, Z9.smulInt_mul]

private theorem add_comm_d (x y : DZ9) : add x y = add y x := by
  apply eq_of_cross
  have h1 := add_cross_s x y; have h2 := add_cross_s y x
  have hpow : x.exp + y.exp = y.exp + x.exp := Nat.add_comm _ _
  rw [hpow] at h1
  apply Z9.smulInt_cancel (pow3_ne_zero (y.exp + x.exp))
  conv => lhs; rw [smul_comm_z9, h1]
  conv => rhs; rw [smul_comm_z9, h2]
  rw [smul_comm_z9 ((3 : Int) ^ (add y x).exp)]
  congr 2; exact CommRingTwoCancel.add_comm _ _

theorem add_assoc_d (x y z : DZ9) : add (add x y) z = add x (add y z) := by
  apply eq_of_cross
  have hxy := add_cross_s x y; have hyz := add_cross_s y z
  have hL := add_cross_s (add x y) z; have hR := add_cross_s x (add y z)
  have haux : ∀ (nx ny nz nxy nyz nL nR px py pz pxy pyz pL pR : Int),
      px * py * nxy = pxy * (py * nx + px * ny) →
      py * pz * nyz = pyz * (pz * ny + py * nz) →
      pxy * pz * nL = pL * (pz * nxy + pxy * nz) →
      px * pyz * nR = pR * (pyz * nx + px * nyz) →
      (px * py * pz * pxy * pyz) * (pR * nL) = (px * py * pz * pxy * pyz) * (pL * nR) := by
    intro nx ny nz nxy nyz nL nR px py pz pxy pyz pL pR h1 h2 h3 h4
    calc (px * py * pz * pxy * pyz) * (pR * nL)
        = (px * py * pyz * pR) * (pxy * pz * nL) := by grind
      _ = (px * py * pyz * pR) * (pL * (pz * nxy + pxy * nz)) := by rw [h3]
      _ = pyz * pL * pR * (pz * (px * py * nxy) + pxy * (px * py * nz)) := by grind
      _ = pyz * pL * pR * (pz * (pxy * (py * nx + px * ny)) + pxy * (px * py * nz)) := by rw [h1]
      _ = pxy * pL * pR * (pyz * (py * pz * nx) + px * (pyz * (pz * ny + py * nz))) := by grind
      _ = pxy * pL * pR * (pyz * (py * pz * nx) + px * (py * pz * nyz)) := by rw [← h2]
      _ = (py * pz * pxy * pL) * (pR * (pyz * nx + px * nyz)) := by grind
      _ = (py * pz * pxy * pL) * (px * pyz * nR) := by rw [← h4]
      _ = (px * py * pz * pxy * pyz) * (pL * nR) := by grind
  have hcomp : ∀ (get : Z9 → Int),
      (∀ k a, get (Z9.smulInt k a) = k * get a) → (∀ a b, get (Z9.add a b) = get a + get b) →
      ((3 : Int) ^ (x.exp + y.exp + z.exp + (add x y).exp + (add y z).exp)) *
        ((3 : Int) ^ (add x (add y z)).exp * get (add (add x y) z).num) =
      ((3 : Int) ^ (x.exp + y.exp + z.exp + (add x y).exp + (add y z).exp)) *
        ((3 : Int) ^ (add (add x y) z).exp * get (add x (add y z)).num) := by
    intro get hs ha
    have h1 := congrArg get hxy; have h2 := congrArg get hyz
    have h3 := congrArg get hL; have h4 := congrArg get hR
    simp only [hs, ha, Int.pow_add] at h1 h2 h3 h4 ⊢
    exact haux _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4
  have hbig :
      Z9.smulInt ((3 : Int) ^ (x.exp + y.exp + z.exp + (add x y).exp + (add y z).exp))
        (Z9.smulInt ((3 : Int) ^ (add x (add y z)).exp) (add (add x y) z).num) =
      Z9.smulInt ((3 : Int) ^ (x.exp + y.exp + z.exp + (add x y).exp + (add y z).exp))
        (Z9.smulInt ((3 : Int) ^ (add (add x y) z).exp) (add x (add y z)).num) := by
    cases h0 : Z9.smulInt ((3 : Int) ^ (add x (add y z)).exp) (add (add x y) z).num
    cases h1 : Z9.smulInt ((3 : Int) ^ (add (add x y) z).exp) (add x (add y z)).num
    simp only [Z9.smulInt, Z9.mk.injEq]
    have hc0 := hcomp Z9.c0 (fun _ _ => rfl) (fun _ _ => rfl)
    have hc1 := hcomp Z9.c1 (fun _ _ => rfl) (fun _ _ => rfl)
    have hc2 := hcomp Z9.c2 (fun _ _ => rfl) (fun _ _ => rfl)
    have hc3 := hcomp Z9.c3 (fun _ _ => rfl) (fun _ _ => rfl)
    have hc4 := hcomp Z9.c4 (fun _ _ => rfl) (fun _ _ => rfl)
    have hc5 := hcomp Z9.c5 (fun _ _ => rfl) (fun _ _ => rfl)
    have e0 := congrArg Z9.c0 h0; have e1 := congrArg Z9.c1 h0; have e2 := congrArg Z9.c2 h0
    have e3 := congrArg Z9.c3 h0; have e4 := congrArg Z9.c4 h0; have e5 := congrArg Z9.c5 h0
    have f0 := congrArg Z9.c0 h1; have f1 := congrArg Z9.c1 h1; have f2 := congrArg Z9.c2 h1
    have f3 := congrArg Z9.c3 h1; have f4 := congrArg Z9.c4 h1; have f5 := congrArg Z9.c5 h1
    simp only [Z9.smulInt] at e0 e1 e2 e3 e4 e5 f0 f1 f2 f3 f4 f5
    rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← f0, ← f1, ← f2, ← f3, ← f4, ← f5]
    exact ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩
  exact Z9.smulInt_cancel (pow3_ne_zero _) hbig

theorem zero_add_d (x : DZ9) : add zero x = x := by
  apply eq_of_cross
  have h := add_cross_s zero x
  have hz : Z9.add Z9.zero x.num = x.num := CommRingTwoCancel.zero_add x.num
  simpa only [zero, ofZ9, Nat.zero_add, Int.pow_zero, Z9.smulInt_one, Z9.smulInt_zero_right, hz] using h

theorem add_left_neg_d (x : DZ9) : add (neg x) x = zero := by
  apply eq_of_cross
  have h := add_cross_s (neg x) x
  have hz : Z9.add (Z9.smulInt ((3 : Int) ^ x.exp) (neg x).num) (Z9.smulInt ((3 : Int) ^ (neg x).exp) x.num) = Z9.zero := by
    simp only [neg]; rw [← smul_add_z9]
    change Z9.smulInt _ (radd (rneg x.num) x.num) = Z9.zero
    rw [CommRingTwoCancel.add_left_neg]; exact Z9.smulInt_zero_right _
  rw [hz, Z9.smulInt_zero_right] at h
  have hnum : (add (neg x) x).num = Z9.zero :=
    Z9.smulInt_cancel (pow3_ne_zero ((neg x).exp + x.exp)) (by rw [h, Z9.smulInt_zero_right])
  simp only [zero, ofZ9, Int.pow_zero, hnum, Z9.smulInt_zero_right]

theorem mul_comm_d (x y : DZ9) : mul x y = mul y x := by
  apply eq_of_cross
  have h1 := mul_cross_s x y; have h2 := mul_cross_s y x
  have hpow : x.exp + y.exp = y.exp + x.exp := Nat.add_comm _ _
  rw [hpow] at h1
  apply Z9.smulInt_cancel (pow3_ne_zero (y.exp + x.exp))
  conv => lhs; rw [smul_comm_z9, h1]
  conv => rhs; rw [smul_comm_z9, h2]
  rw [smul_comm_z9 ((3 : Int) ^ (mul y x).exp)]
  congr 2; exact CommRingTwoCancel.mul_comm _ _

theorem mul_assoc_d (x y z : DZ9) : mul (mul x y) z = mul x (mul y z) := by
  apply eq_of_cross
  have hxy := mul_cross_s x y; have hyz := mul_cross_s y z
  have hL := mul_cross_s (mul x y) z; have hR := mul_cross_s x (mul y z)
  have hbig :
      Z9.smulInt ((3 : Int) ^ (x.exp + y.exp + z.exp + (mul x y).exp + (mul y z).exp))
        (Z9.smulInt ((3 : Int) ^ (mul x (mul y z)).exp) (mul (mul x y) z).num) =
      Z9.smulInt ((3 : Int) ^ (x.exp + y.exp + z.exp + (mul x y).exp + (mul y z).exp))
        (Z9.smulInt ((3 : Int) ^ (mul (mul x y) z).exp) (mul x (mul y z)).num) := by
    have hLHS :
        Z9.smulInt ((3 : Int) ^ (x.exp + y.exp + z.exp + (mul x y).exp + (mul y z).exp))
          (Z9.smulInt ((3 : Int) ^ (mul x (mul y z)).exp) (mul (mul x y) z).num) =
        Z9.smulInt ((3 : Int) ^ ((mul x y).exp + (mul y z).exp + (mul (mul x y) z).exp + (mul x (mul y z)).exp))
          (Z9.mul (Z9.mul x.num y.num) z.num) := by
      have he1 : x.exp + y.exp + z.exp + (mul x y).exp + (mul y z).exp =
          (x.exp + y.exp + (mul y z).exp) + ((mul x y).exp + z.exp) := by omega
      have he2 : x.exp + y.exp + (mul y z).exp = (mul y z).exp + (x.exp + y.exp) := by omega
      have he3 : (mul y z).exp + (mul (mul x y) z).exp + (mul x (mul y z)).exp + (mul x y).exp =
          (mul x y).exp + (mul y z).exp + (mul (mul x y) z).exp + (mul x (mul y z)).exp := by omega
      rw [he1, Int.pow_add, Z9.smulInt_mul, smul_comm_z9 ((3 : Int) ^ ((mul x y).exp + z.exp)), hL]
      rw [smul_comm_z9 ((3 : Int) ^ (mul x (mul y z)).exp), he2, Int.pow_add, Z9.smulInt_mul]
      rw [smul_comm_z9 ((3 : Int) ^ (x.exp + y.exp)), smul_comm_z9 ((3 : Int) ^ (x.exp + y.exp))]
      rw [smul_mul_left_z9, hxy, ← smul_mul_left_z9]
      rw [← Z9.smulInt_mul, ← Z9.smulInt_mul, ← Z9.smulInt_mul, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
      congr 2
    have hRHS :
        Z9.smulInt ((3 : Int) ^ (x.exp + y.exp + z.exp + (mul x y).exp + (mul y z).exp))
          (Z9.smulInt ((3 : Int) ^ (mul (mul x y) z).exp) (mul x (mul y z)).num) =
        Z9.smulInt ((3 : Int) ^ ((mul x y).exp + (mul y z).exp + (mul (mul x y) z).exp + (mul x (mul y z)).exp))
          (Z9.mul x.num (Z9.mul y.num z.num)) := by
      have he1 : x.exp + y.exp + z.exp + (mul x y).exp + (mul y z).exp =
          (y.exp + z.exp + (mul x y).exp) + (x.exp + (mul y z).exp) := by omega
      have he2 : y.exp + z.exp + (mul x y).exp = (mul x y).exp + (y.exp + z.exp) := by omega
      rw [he1, Int.pow_add, Z9.smulInt_mul, smul_comm_z9 ((3 : Int) ^ (x.exp + (mul y z).exp)), hR]
      rw [smul_comm_z9 ((3 : Int) ^ (mul (mul x y) z).exp), he2, Int.pow_add, Z9.smulInt_mul]
      rw [smul_comm_z9 ((3 : Int) ^ (y.exp + z.exp)), smul_comm_z9 ((3 : Int) ^ (y.exp + z.exp))]
      rw [smul_mul_right_z9, hyz, ← smul_mul_right_z9]
      rw [← Z9.smulInt_mul, ← Z9.smulInt_mul, ← Z9.smulInt_mul, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
      congr 2; omega
    rw [hLHS, hRHS]; congr 1; exact CommRingTwoCancel.mul_assoc x.num y.num z.num
  exact Z9.smulInt_cancel (pow3_ne_zero _) hbig

theorem one_mul_d (x : DZ9) : mul one x = x := by
  apply eq_of_cross
  have h := mul_cross_s one x
  have h1 : Z9.mul Z9.one x.num = x.num := CommRingTwoCancel.one_mul x.num
  simpa only [one, ofZ9, Nat.zero_add, Int.pow_zero, Z9.smulInt_one, h1] using h

theorem left_distrib_d (x y z : DZ9) : mul x (add y z) = add (mul x y) (mul x z) := by
  apply eq_of_cross
  have hyz := add_cross_s y z; have hxy := mul_cross_s x y; have hxz := mul_cross_s x z
  have hL := mul_cross_s x (add y z); have hR := add_cross_s (mul x y) (mul x z)
  let E := x.exp + y.exp + z.exp + (add y z).exp + (mul x y).exp + (mul x z).exp
  let F := (add y z).exp + (mul x y).exp + (mul x z).exp + (mul x (add y z)).exp + (add (mul x y) (mul x z)).exp
  have hLHS :
      Z9.smulInt ((3 : Int) ^ E) (Z9.smulInt ((3 : Int) ^ (add (mul x y) (mul x z)).exp) (mul x (add y z)).num) =
      Z9.smulInt ((3 : Int) ^ F)
        (Z9.add (Z9.smulInt ((3 : Int) ^ z.exp) (Z9.mul x.num y.num))
                (Z9.smulInt ((3 : Int) ^ y.exp) (Z9.mul x.num z.num))) := by
    have he1 : E = (y.exp + z.exp + (mul x y).exp + (mul x z).exp) + (x.exp + (add y z).exp) := by simp [E]; omega
    have he2 : y.exp + z.exp + (mul x y).exp + (mul x z).exp = ((mul x y).exp + (mul x z).exp) + (y.exp + z.exp) := by omega
    rw [he1, Int.pow_add, Z9.smulInt_mul, smul_comm_z9 ((3 : Int) ^ (x.exp + (add y z).exp)), hL]
    rw [smul_comm_z9 ((3 : Int) ^ (add (mul x y) (mul x z)).exp), he2, Int.pow_add, Z9.smulInt_mul]
    rw [smul_comm_z9 ((3 : Int) ^ (y.exp + z.exp)), smul_comm_z9 ((3 : Int) ^ (y.exp + z.exp))]
    rw [smul_mul_right_z9, hyz, ← smul_mul_right_z9]
    have hd : Z9.mul x.num (Z9.add (Z9.smulInt ((3 : Int) ^ z.exp) y.num) (Z9.smulInt ((3 : Int) ^ y.exp) z.num)) =
        Z9.add (Z9.smulInt ((3 : Int) ^ z.exp) (Z9.mul x.num y.num))
               (Z9.smulInt ((3 : Int) ^ y.exp) (Z9.mul x.num z.num)) := by
      change rmul x.num (radd _ _) = _
      rw [CommRingTwoCancel.left_distrib]; congr 1
      · exact (smul_mul_right_z9 _ _ _).symm
      · exact (smul_mul_right_z9 _ _ _).symm
    rw [hd, ← Z9.smulInt_mul, ← Z9.smulInt_mul, ← Z9.smulInt_mul, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
    congr 2; simp only [F]; omega
  have hRHS :
      Z9.smulInt ((3 : Int) ^ E) (Z9.smulInt ((3 : Int) ^ (mul x (add y z)).exp) (add (mul x y) (mul x z)).num) =
      Z9.smulInt ((3 : Int) ^ F)
        (Z9.add (Z9.smulInt ((3 : Int) ^ z.exp) (Z9.mul x.num y.num))
                (Z9.smulInt ((3 : Int) ^ y.exp) (Z9.mul x.num z.num))) := by
    have he1 : E = (x.exp + y.exp + z.exp + (add y z).exp) + ((mul x y).exp + (mul x z).exp) := by simp [E]; omega
    rw [he1, Int.pow_add, Z9.smulInt_mul, smul_comm_z9 ((3 : Int) ^ ((mul x y).exp + (mul x z).exp)), hR]
    rw [smul_comm_z9 ((3 : Int) ^ (mul x (add y z)).exp)]
    rw [smul_add_z9, smul_add_z9, smul_add_z9]
    have ht1 :
        Z9.smulInt ((3 : Int) ^ (x.exp + y.exp + z.exp + (add y z).exp))
          (Z9.smulInt ((3 : Int) ^ (add (mul x y) (mul x z)).exp)
            (Z9.smulInt ((3 : Int) ^ (mul x (add y z)).exp)
              (Z9.smulInt ((3 : Int) ^ (mul x z).exp) (mul x y).num))) =
        Z9.smulInt ((3 : Int) ^ F) (Z9.smulInt ((3 : Int) ^ z.exp) (Z9.mul x.num y.num)) := by
      have ha : x.exp + y.exp + z.exp + (add y z).exp = (z.exp + (add y z).exp) + (x.exp + y.exp) := by omega
      rw [ha, Int.pow_add, Z9.smulInt_mul]
      rw [smul_comm_z9 ((3 : Int) ^ (x.exp + y.exp)), smul_comm_z9 ((3 : Int) ^ (x.exp + y.exp)),
          smul_comm_z9 ((3 : Int) ^ (x.exp + y.exp)), hxy]
      simp only [← Z9.smulInt_mul, ← Int.pow_add]
      congr 2; simp only [F]; omega
    have ht2 :
        Z9.smulInt ((3 : Int) ^ (x.exp + y.exp + z.exp + (add y z).exp))
          (Z9.smulInt ((3 : Int) ^ (add (mul x y) (mul x z)).exp)
            (Z9.smulInt ((3 : Int) ^ (mul x (add y z)).exp)
              (Z9.smulInt ((3 : Int) ^ (mul x y).exp) (mul x z).num))) =
        Z9.smulInt ((3 : Int) ^ F) (Z9.smulInt ((3 : Int) ^ y.exp) (Z9.mul x.num z.num)) := by
      have ha : x.exp + y.exp + z.exp + (add y z).exp = (y.exp + (add y z).exp) + (x.exp + z.exp) := by omega
      rw [ha, Int.pow_add, Z9.smulInt_mul]
      rw [smul_comm_z9 ((3 : Int) ^ (x.exp + z.exp)), smul_comm_z9 ((3 : Int) ^ (x.exp + z.exp)),
          smul_comm_z9 ((3 : Int) ^ (x.exp + z.exp)), hxz]
      simp only [← Z9.smulInt_mul, ← Int.pow_add]
      congr 2; simp only [F]; omega
    rw [ht1, ht2, ← smul_add_z9]
  exact Z9.smulInt_cancel (pow3_ne_zero E) (hLHS.trans hRHS.symm)

theorem two_cancel_d (x : DZ9) (h : add x x = zero) : x = zero := by
  apply eq_of_cross
  have hc := add_cross_s x x
  rw [h] at hc
  simp only [zero, ofZ9, Int.pow_zero, Z9.smulInt_one, Z9.smulInt_zero_right] at hc ⊢
  rw [← smul_add_z9] at hc
  have h2 : Z9.add x.num x.num = Z9.zero := Z9.smulInt_cancel (pow3_ne_zero x.exp) (by rw [Z9.smulInt_zero_right]; exact hc.symm)
  exact CommRingTwoCancel.two_cancel x.num h2

theorem star_add_d (x y : DZ9) : star (add x y) = add (star x) (star y) := by
  apply eq_of_cross
  have h1 := add_cross_s x y; have h2 := add_cross_s (star x) (star y)
  have h1s := congrArg Z9.star h1
  have hsmul_star : ∀ (k : Int) (a : Z9), (Z9.smulInt k a).star = Z9.smulInt k a.star := fun k a => by
    cases a; simp only [Z9.smulInt, Z9.star, Z9.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  have hadd_star : ∀ a b : Z9, (Z9.add a b).star = Z9.add a.star b.star := StarCommRing.star_add
  simp only [hsmul_star, hadd_star] at h1s
  apply Z9.smulInt_cancel (pow3_ne_zero (x.exp + y.exp))
  conv => lhs; change Z9.smulInt ((3 : Int) ^ (x.exp + y.exp)) (Z9.smulInt ((3 : Int) ^ (add (star x) (star y)).exp) (add x y).num.star)
  conv => lhs; rw [smul_comm_z9, h1s]
  have hexp_star : (star x).exp + (star y).exp = x.exp + y.exp := rfl
  rw [hexp_star] at h2
  conv => rhs; change Z9.smulInt ((3 : Int) ^ (x.exp + y.exp)) (Z9.smulInt ((3 : Int) ^ (add x y).exp) (add (star x) (star y)).num)
  conv => rhs; rw [smul_comm_z9, h2]
  rw [smul_comm_z9 ((3 : Int) ^ (add (star x) (star y)).exp)]
  rfl

theorem star_mul_d (x y : DZ9) : star (mul x y) = mul (star x) (star y) := by
  apply eq_of_cross
  have h1 := mul_cross_s x y; have h2 := mul_cross_s (star x) (star y)
  have h1s := congrArg Z9.star h1
  have hsmul_star : ∀ (k : Int) (a : Z9), (Z9.smulInt k a).star = Z9.smulInt k a.star := fun k a => by
    cases a; simp only [Z9.smulInt, Z9.star, Z9.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  have hmul_star : ∀ a b : Z9, (Z9.mul a b).star = Z9.mul a.star b.star := StarCommRing.star_mul
  simp only [hsmul_star, hmul_star] at h1s
  apply Z9.smulInt_cancel (pow3_ne_zero (x.exp + y.exp))
  conv => lhs; change Z9.smulInt ((3 : Int) ^ (x.exp + y.exp)) (Z9.smulInt ((3 : Int) ^ (mul (star x) (star y)).exp) (mul x y).num.star)
  conv => lhs; rw [smul_comm_z9, h1s]
  have hexp_star : (star x).exp + (star y).exp = x.exp + y.exp := rfl
  rw [hexp_star] at h2
  conv => rhs; change Z9.smulInt ((3 : Int) ^ (x.exp + y.exp)) (Z9.smulInt ((3 : Int) ^ (mul x y).exp) (mul (star x) (star y)).num)
  conv => rhs; rw [smul_comm_z9, h2]
  rw [smul_comm_z9 ((3 : Int) ^ (mul (star x) (star y)).exp)]
  rfl

end DZ9

instance : StarCommRing DZ9 where
  rzero := DZ9.zero
  rone := DZ9.one
  radd := DZ9.add
  rneg := DZ9.neg
  rmul := DZ9.mul
  rstar := DZ9.star
  add_assoc := DZ9.add_assoc_d
  add_comm := DZ9.add_comm_d
  zero_add := DZ9.zero_add_d
  add_left_neg := DZ9.add_left_neg_d
  mul_assoc := DZ9.mul_assoc_d
  mul_comm := DZ9.mul_comm_d
  one_mul := DZ9.one_mul_d
  left_distrib := DZ9.left_distrib_d
  two_cancel := DZ9.two_cancel_d
  star_zero := by decide
  star_one := by decide
  star_add := DZ9.star_add_d
  star_neg x := by cases x; simp only [DZ9.neg, DZ9.star, DZ9.mk.injEq, and_true]; exact StarCommRing.star_neg _
  star_mul := DZ9.star_mul_d
  star_star x := by cases x; simp only [DZ9.star, DZ9.mk.injEq, and_true]; exact StarCommRing.star_star _
  one_ne_zero := by decide

/-- Canonical injective *-ring embedding `Z[omega_9] -> Z[omega_9][1/3]`. -/
def z9ToDZ9 : StarRingHom Z9 DZ9 where
  toFun := DZ9.ofZ9
  map_zero := rfl
  map_one := rfl
  map_add a b := by
    apply DZ9.eq_of_cross
    change Z9.smulInt ((3 : Int) ^ (DZ9.add (DZ9.ofZ9 a) (DZ9.ofZ9 b)).exp) (Z9.add a b) =
           Z9.smulInt 1 (DZ9.add (DZ9.ofZ9 a) (DZ9.ofZ9 b)).num
    have h := DZ9.mkNorm_cross (Z9.add (Z9.smulInt 1 a) (Z9.smulInt 1 b)) 0
    simpa only [DZ9.ofZ9, DZ9.add, Nat.add_zero, Int.pow_zero, Z9.smulInt_one] using h.symm
  map_neg _ := rfl
  map_mul a b := by
    apply DZ9.eq_of_cross
    change Z9.smulInt ((3 : Int) ^ (DZ9.mul (DZ9.ofZ9 a) (DZ9.ofZ9 b)).exp) (Z9.mul a b) =
           Z9.smulInt 1 (DZ9.mul (DZ9.ofZ9 a) (DZ9.ofZ9 b)).num
    have h := DZ9.mkNorm_cross (Z9.mul a b) 0
    simpa only [DZ9.ofZ9, DZ9.mul, Nat.add_zero, Int.pow_zero, Z9.smulInt_one] using h.symm
  map_star _ := rfl

theorem z9ToDZ9_injective (a b : Z9) (h : z9ToDZ9.toFun a = z9ToDZ9.toFun b) : a = b :=
  congrArg DZ9.num h

def dz9W9 : DZ9 := z9ToDZ9.toFun Z9.w9
def dz9W3 : DZ9 := z9ToDZ9.toFun Z9.w3

def scaleThird {N : Nat} (M : Mat Z9 N) : Mat DZ9 N :=
  matSmul DZ9.third (mapMat z9ToDZ9 M)

private theorem third_star : rstar DZ9.third = DZ9.third := by decide
private theorem third_three : rmul DZ9.third (z9ToDZ9.toFun (Z9.ofInt 3)) = rone := by decide
private theorem third_sq_nine : rmul (rmul DZ9.third DZ9.third) (z9ToDZ9.toFun (Z9.ofInt 9)) = rone := by decide
private theorem third_sq_three : rmul (rmul DZ9.third DZ9.third) (z9ToDZ9.toFun (Z9.ofInt 3)) = DZ9.third := by decide

-- ============================================================================
-- SECTION 2: QUTRIT WEYL GROUP, TENSOR PRODUCTS, & CLIFFORD HIERARCHY (d = 3)
-- ============================================================================

/-- Specification of a primitive cube root of unity `omega` with invertible `omega - 1`
    inside any `StarCommRing R` (satisfied by `DZ9` and every extension containing `DZ9`, e.g. `C`). -/
structure IsPrimCubeRoot {R : Type u} [StarCommRing R] (ω : R) : Prop where
  cube : rmul (rmul ω ω) ω = rone
  star_eq : rstar ω = rmul ω ω
  sum_zero : radd (radd rone ω) (rmul ω ω) = rzero
  ne_one : ω ≠ rone
  inv_sub_one : ∃ u : R, rmul (rsub ω rone) u = rone

theorem dz9W3_isPrimCubeRoot : IsPrimCubeRoot dz9W3 where
  cube := by decide
  star_eq := by decide
  sum_zero := by decide
  ne_one := by decide
  inv_sub_one := ⟨rmul DZ9.third (rsub (rmul dz9W3 dz9W3) rone), by decide⟩

theorem IsPrimCubeRoot.map {R : Type u} {S : Type v} [StarCommRing R] [StarCommRing S]
    {ω : R} (hω : IsPrimCubeRoot ω) (f : StarRingHom R S)
    (hf : ∀ a b, f.toFun a = f.toFun b → a = b) : IsPrimCubeRoot (f.toFun ω) where
  cube := by rw [← f.map_mul, ← f.map_mul, hω.cube, f.map_one]
  star_eq := by rw [← f.map_star, hω.star_eq, f.map_mul]
  sum_zero := by rw [← f.map_one, ← f.map_add, ← f.map_mul, ← f.map_add, hω.sum_zero, f.map_zero]
  ne_one := fun h => hω.ne_one (hf ω rone (by rw [h, f.map_one]))
  inv_sub_one := by
    rcases hω.inv_sub_one with ⟨u, hu⟩
    refine ⟨f.toFun u, ?_⟩
    simp only [rsub] at hu ⊢
    rw [← f.map_one, ← f.map_neg, ← f.map_add, ← f.map_mul, hu, f.map_one]

section QutritHierarchy
variable {R : Type u} [StarCommRing R]

def w3Pow (ω : R) (k : Nat) : R :=
  match k % 3 with
  | 0 => rone
  | 1 => ω
  | _ => rmul ω ω

theorem w3Pow_zero (ω : R) : w3Pow ω 0 = rone := rfl
theorem w3Pow_one (ω : R) : w3Pow ω 1 = ω := rfl
theorem w3Pow_two (ω : R) : w3Pow ω 2 = rmul ω ω := rfl

theorem w3Pow_add {ω : R} (hω : IsPrimCubeRoot ω) (a b : Nat) :
    rmul (w3Pow ω a) (w3Pow ω b) = w3Pow ω (a + b) := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hab : (a + b) % 3 = (a % 3 + b % 3) % 3 := Nat.add_mod a b 3
  simp only [w3Pow, hab]
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> simp only [ha, hb]
  · exact CommRingTwoCancel.one_mul rone
  · exact CommRingTwoCancel.one_mul ω
  · exact CommRingTwoCancel.one_mul (rmul ω ω)
  · exact rmul_one ω
  · rw [CommRingTwoCancel.mul_comm, hω.cube]
  · exact rmul_one (rmul ω ω)
  · exact hω.cube
  · rw [← CommRingTwoCancel.mul_assoc, hω.cube, CommRingTwoCancel.one_mul]

theorem w3Pow_star {ω : R} (hω : IsPrimCubeRoot ω) (a : Nat) :
    rstar (w3Pow ω a) = w3Pow ω (2 * a) := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have h2a : (2 * a) % 3 = (2 * (a % 3)) % 3 := by rw [Nat.mul_mod, Nat.mod_eq_of_lt (by decide : 2 < 3)]
  simp only [w3Pow, h2a]
  rcases ha with ha | ha | ha <;> simp only [ha]
  · exact StarCommRing.star_one
  · exact hω.star_eq
  · rw [StarCommRing.star_mul, hω.star_eq, ← CommRingTwoCancel.mul_assoc, hω.cube, CommRingTwoCancel.one_mul]

theorem w3Pow_unit {ω : R} (hω : IsPrimCubeRoot ω) (a : Nat) : IsUnitScalar (w3Pow ω a) := by
  simp only [IsUnitScalar]
  rw [w3Pow_star hω, w3Pow_add hω]
  have h3 : (2 * a + a) % 3 = 0 := by omega
  simp only [w3Pow, h3]

theorem w3Pow_sub_cancel {ω : R} (hω : IsPrimCubeRoot ω) {a b : Nat} (h : a % 3 ≠ b % 3)
    {x : R} (hx : rmul (rsub (w3Pow ω a) (w3Pow ω b)) x = rzero) : x = rzero := by
  rcases hω.inv_sub_one with ⟨u, hu⟩
  have h1 : ∀ y : R, rmul (rsub ω rone) y = rzero → y = rzero := fun y hy => by
    have hmul := congrArg (rmul u) hy
    rw [rmul_zero, ← CommRingTwoCancel.mul_assoc, CommRingTwoCancel.mul_comm u, hu, CommRingTwoCancel.one_mul] at hmul
    exact hmul
  have hmul_w : rmul (rsub (w3Pow ω (a + 2 * b)) rone) x = rzero := by
    have hfactor : rmul (w3Pow ω (2 * b)) (rsub (w3Pow ω a) (w3Pow ω b)) = rsub (w3Pow ω (a + 2 * b)) rone := by
      simp only [rsub, CommRingTwoCancel.left_distrib, rmul_neg]
      rw [CommRingTwoCancel.mul_comm (w3Pow ω (2 * b)) (w3Pow ω a), w3Pow_add hω, w3Pow_add hω]
      have hm : (2 * b + b) % 3 = 0 := by omega
      simp only [w3Pow, hm]
    rw [← hfactor, CommRingTwoCancel.mul_assoc, hx, rmul_zero]
  have hne : (a + 2 * b) % 3 = 1 ∨ (a + 2 * b) % 3 = 2 := by omega
  rcases hne with h1m | h2m
  · simp only [w3Pow, h1m] at hmul_w; exact h1 x hmul_w
  · simp only [w3Pow, h2m] at hmul_w
    have hneg : rmul (rsub ω rone) x = rzero := by
      have hfac : rmul (rneg ω) (rsub (rmul ω ω) rone) = rsub ω rone := by
        simp only [rsub, CommRingTwoCancel.left_distrib, rneg_mul, rmul_neg, rneg_neg,
                   CommRingTwoCancel.mul_comm ω (rmul ω ω), hω.cube, rmul_one, CommRingTwoCancel.add_comm]
      rw [← hfac, CommRingTwoCancel.mul_assoc, hmul_w, rmul_zero]
    exact h1 x hneg

theorem w3Pow_ne_of_mod_ne {ω : R} (hω : IsPrimCubeRoot ω) {a b : Nat} (h : a % 3 ≠ b % 3) :
    w3Pow ω a ≠ w3Pow ω b := by
  intro heq
  have h0 : rmul (rsub (w3Pow ω a) (w3Pow ω b)) rone = rzero := by
    rw [rmul_one, heq, rsub_self]
  exact StarCommRing.one_ne_zero (w3Pow_sub_cancel hω h h0)

theorem map_w3Pow {S : Type v} [StarCommRing S] (f : StarRingHom R S) (ω : R) (k : Nat) :
    f.toFun (w3Pow ω k) = w3Pow (f.toFun ω) k := by
  simp only [w3Pow]
  match k % 3 with
  | 0 => exact f.map_one
  | 1 => rfl
  | _ + 2 => exact f.map_mul ω ω

-- ---- Finite sum splitting and 3-qutrit base-3 coordinates ----

theorem sumFin_mul_dim {m n : Nat} (f : Fin (m * n) → R) :
    sumFin f = sumFin (fun a : Fin m => sumFin (fun b : Fin n =>
      f ⟨a.val * n + b.val, by
        have ha := a.isLt; have hb := b.isLt
        have h1 : (a.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n ha
        rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)) := by
  induction m with
  | zero =>
    have h0 : 0 * n = 0 := Nat.zero_mul n
    rw [sumFin_congr_dim h0 f (fun i => Fin.elim0 i) (fun _ j _ => Fin.elim0 j)]; rfl
  | succ m ih =>
    have hdim : (m + 1) * n = m * n + n := by rw [Nat.add_mul, Nat.one_mul]
    rw [sumFin_congr_dim hdim f (fun i : Fin (m * n + n) => f ⟨i.val, by omega⟩)
          (fun _ _ h => congrArg f (Fin.ext h))]
    rw [sumFin_add_split (m * n) n]
    simp only [sumFin, Fin.val_castSucc, Fin.val_last]
    rw [ih (fun i => f ⟨i.val, by omega⟩)]

def d0 (i : Fin 27) : Fin 3 := ⟨i.val / 9, by have := i.isLt; omega⟩
def d1 (i : Fin 27) : Fin 3 := ⟨(i.val / 3) % 3, Nat.mod_lt _ (by decide)⟩
def d2 (i : Fin 27) : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

def pack3 (x0 x1 x2 : Fin 3) : Fin 27 :=
  ⟨9 * x0.val + 3 * x1.val + x2.val, by have := x0.isLt; have := x1.isLt; have := x2.isLt; omega⟩

theorem d0_pack3 (x0 x1 x2 : Fin 3) : d0 (pack3 x0 x1 x2) = x0 :=
  Fin.ext (by simp only [d0, pack3]; have := x0.isLt; have := x1.isLt; have := x2.isLt; omega)
theorem d1_pack3 (x0 x1 x2 : Fin 3) : d1 (pack3 x0 x1 x2) = x1 :=
  Fin.ext (by simp only [d1, pack3]; have := x0.isLt; have := x1.isLt; have := x2.isLt; omega)
theorem d2_pack3 (x0 x1 x2 : Fin 3) : d2 (pack3 x0 x1 x2) = x2 :=
  Fin.ext (by simp only [d2, pack3]; have := x0.isLt; have := x1.isLt; have := x2.isLt; omega)
theorem pack3_digits (i : Fin 27) : pack3 (d0 i) (d1 i) (d2 i) = i :=
  Fin.ext (by simp only [pack3, d0, d1, d2]; have := i.isLt; omega)

theorem sumFin27_eq_triple (f : Fin 27 → R) :
    sumFin f = sumFin (fun x0 : Fin 3 => sumFin (fun x1 : Fin 3 => sumFin (fun x2 : Fin 3 => f (pack3 x0 x1 x2)))) := by
  have h1 := sumFin_mul_dim (m := 3) (n := 9) f
  rw [h1]; apply sumFin_congr; intro x0
  have h2 := sumFin_mul_dim (m := 3) (n := 3) (fun b : Fin 9 => f ⟨x0.val * 9 + b.val, by have := x0.isLt; have := b.isLt; omega⟩)
  rw [h2]; apply sumFin_congr; intro x1; apply sumFin_congr; intro x2
  congr 1; apply Fin.ext; simp only [pack3]; omega

-- ---- Tensor product of three 3x3 matrices ----

def kron3 (A B C : Mat R 3) : Mat R 27 :=
  fun i j => rmul (rmul (A (d0 i) (d0 j)) (B (d1 i) (d1 j))) (C (d2 i) (d2 j))

theorem kron3_id : kron3 (matId 3 : Mat R 3) (matId 3) (matId 3) = matId 27 := by
  apply matExt; intro i j; simp only [kron3, matId]
  by_cases h : i = j
  · subst h; simp only [↓reduceIte, CommRingTwoCancel.one_mul]
  · rw [if_neg h]
    by_cases h0 : d0 i = d0 j
    · by_cases h1 : d1 i = d1 j
      · have h2 : d2 i ≠ d2 j := fun heq => h (by rw [← pack3_digits i, ← pack3_digits j, h0, h1, heq])
        simp only [h0, h1, h2, ↓reduceIte, rmul_zero]
      · simp only [h1, ↓reduceIte, rmul_zero, rzero_mul]
    · simp only [h0, ↓reduceIte, rzero_mul]

theorem kron3_mul (A1 B1 C1 A2 B2 C2 : Mat R 3) :
    matMul (kron3 A1 B1 C1) (kron3 A2 B2 C2) = kron3 (matMul A1 A2) (matMul B1 B2) (matMul C1 C2) := by
  apply matExt; intro i j; simp only [matMul, kron3]
  rw [sumFin27_eq_triple]; simp only [d0_pack3, d1_pack3, d2_pack3]
  have hrearr : ∀ x0 x1 x2 : Fin 3,
      rmul (rmul (rmul (A1 (d0 i) x0) (B1 (d1 i) x1)) (C1 (d2 i) x2))
           (rmul (rmul (A2 x0 (d0 j)) (B2 x1 (d1 j))) (C2 x2 (d2 j))) =
      rmul (rmul (A1 (d0 i) x0) (A2 x0 (d0 j)))
           (rmul (rmul (B1 (d1 i) x1) (B2 x1 (d1 j))) (rmul (C1 (d2 i) x2) (C2 x2 (d2 j)))) := by
    intro x0 x1 x2
    have hm : ∀ a b c : R, rmul a (rmul b c) = rmul b (rmul a c) := fun a b c => by
      rw [← CommRingTwoCancel.mul_assoc, CommRingTwoCancel.mul_comm a b, CommRingTwoCancel.mul_assoc]
    simp only [CommRingTwoCancel.mul_assoc]; congr 1
    rw [hm (B1 (d1 i) x1) (C1 (d2 i) x2), hm (B1 (d1 i) x1) (A2 x0 (d0 j)),
        hm (C1 (d2 i) x2) (A2 x0 (d0 j))]
    congr 1; rw [hm (C1 (d2 i) x2) (B1 (d1 i) x1), hm (C1 (d2 i) x2) (B2 x1 (d1 j))]
  have hs : sumFin (fun x0 : Fin 3 => sumFin (fun x1 : Fin 3 => sumFin (fun x2 : Fin 3 =>
      rmul (rmul (rmul (A1 (d0 i) x0) (B1 (d1 i) x1)) (C1 (d2 i) x2))
           (rmul (rmul (A2 x0 (d0 j)) (B2 x1 (d1 j))) (C2 x2 (d2 j)))))) =
      sumFin (fun x0 : Fin 3 => rmul (rmul (A1 (d0 i) x0) (A2 x0 (d0 j)))
        (rmul (sumFin (fun x1 : Fin 3 => rmul (B1 (d1 i) x1) (B2 x1 (d1 j))))
              (sumFin (fun x2 : Fin 3 => rmul (C1 (d2 i) x2) (C2 x2 (d2 j)))))) := by
    apply sumFin_congr; intro x0
    calc sumFin (fun x1 : Fin 3 => sumFin (fun x2 : Fin 3 =>
            rmul (rmul (rmul (A1 (d0 i) x0) (B1 (d1 i) x1)) (C1 (d2 i) x2))
                 (rmul (rmul (A2 x0 (d0 j)) (B2 x1 (d1 j))) (C2 x2 (d2 j)))))
        = sumFin (fun x1 : Fin 3 => sumFin (fun x2 : Fin 3 =>
            rmul (rmul (A1 (d0 i) x0) (A2 x0 (d0 j)))
                 (rmul (rmul (B1 (d1 i) x1) (B2 x1 (d1 j))) (rmul (C1 (d2 i) x2) (C2 x2 (d2 j)))))) :=
          sumFin_congr (fun x1 => sumFin_congr (fun x2 => hrearr x0 x1 x2))
      _ = sumFin (fun x1 : Fin 3 => rmul (rmul (A1 (d0 i) x0) (A2 x0 (d0 j)))
            (rmul (rmul (B1 (d1 i) x1) (B2 x1 (d1 j)))
                  (sumFin (fun x2 : Fin 3 => rmul (C1 (d2 i) x2) (C2 x2 (d2 j)))))) :=
          sumFin_congr (fun x1 => by rw [sumFin_mul_left, sumFin_mul_left])
      _ = rmul (rmul (A1 (d0 i) x0) (A2 x0 (d0 j)))
            (rmul (sumFin (fun x1 : Fin 3 => rmul (B1 (d1 i) x1) (B2 x1 (d1 j))))
                  (sumFin (fun x2 : Fin 3 => rmul (C1 (d2 i) x2) (C2 x2 (d2 j))))) := by
          rw [sumFin_mul_left, sumFin_mul_right]
  rw [hs, sumFin_mul_right, ← CommRingTwoCancel.mul_assoc]

theorem kron3_dag (A B C : Mat R 3) :
    matDag (kron3 A B C) = kron3 (matDag A) (matDag B) (matDag C) := by
  apply matExt; intro i j; simp only [matDag, kron3, StarCommRing.star_mul]

theorem kron3_smul_left (α : R) (A B C : Mat R 3) :
    kron3 (matSmul α A) B C = matSmul α (kron3 A B C) := by
  apply matExt; intro i j; simp only [kron3, matSmul, CommRingTwoCancel.mul_assoc]

theorem kron3_smul_mid (α : R) (A B C : Mat R 3) :
    kron3 A (matSmul α B) C = matSmul α (kron3 A B C) := by
  apply matExt; intro i j; simp only [kron3, matSmul]
  rw [← CommRingTwoCancel.mul_assoc (A (d0 i) (d0 j)), CommRingTwoCancel.mul_comm (A (d0 i) (d0 j)) α,
      CommRingTwoCancel.mul_assoc α, CommRingTwoCancel.mul_assoc α]

theorem kron3_smul_right (α : R) (A B C : Mat R 3) :
    kron3 A B (matSmul α C) = matSmul α (kron3 A B C) := by
  apply matExt; intro i j; simp only [kron3, matSmul]
  rw [CommRingTwoCancel.mul_comm _ (rmul α _), CommRingTwoCancel.mul_assoc α, CommRingTwoCancel.mul_comm (C _ _)]

theorem kron3_unitary {A B C : Mat R 3} (hA : IsUnitary A) (hB : IsUnitary B) (hC : IsUnitary C) :
    IsUnitary (kron3 A B C) :=
  ⟨by rw [kron3_dag, kron3_mul, hA.1, hB.1, hC.1, kron3_id],
   by rw [kron3_dag, kron3_mul, hA.2, hB.2, hC.2, kron3_id]⟩

theorem kron3_conj (U1 U2 U3 A B C : Mat R 3) :
    matConj (kron3 U1 U2 U3) (kron3 A B C) = kron3 (matConj U1 A) (matConj U2 B) (matConj U3 C) := by
  simp only [matConj, kron3_dag, kron3_mul]

theorem mapMat_kron3 {S : Type v} [StarCommRing S] (f : StarRingHom R S) (A B C : Mat R 3) :
    mapMat f (kron3 A B C) = kron3 (mapMat f A) (mapMat f B) (mapMat f C) := by
  apply matExt; intro i j; simp only [mapMat, kron3, f.map_mul]

-- ---- Monomial & diagonal matrices ----

def monomialMat {N : Nat} (perm : Fin N → Fin N) (ph : Fin N → R) : Mat R N :=
  fun r c => if r = perm c then ph c else rzero

def diagMat {N : Nat} (ph : Fin N → R) : Mat R N := monomialMat id ph

theorem monomialMat_mul {N : Nat} (p1 p2 : Fin N → Fin N) (ph1 ph2 : Fin N → R) :
    matMul (monomialMat p1 ph1) (monomialMat p2 ph2) =
      monomialMat (fun c => p1 (p2 c)) (fun c => rmul (ph1 (p2 c)) (ph2 c)) := by
  apply matExt; intro r c; simp only [matMul, monomialMat]
  rw [sumFin_single (p2 c)]
  · rw [if_pos rfl]
    by_cases h : r = p1 (p2 c)
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, rzero_mul]
  · intro k hk; rw [if_neg hk, rmul_zero]

theorem monomialMat_dag {N : Nat} (perm inv : Fin N → Fin N) (ph : Fin N → R)
    (hL : ∀ i, inv (perm i) = i) (hR : ∀ i, perm (inv i) = i) :
    matDag (monomialMat perm ph) = monomialMat inv (fun c => rstar (ph (inv c))) := by
  apply matExt; intro r c; simp only [matDag, monomialMat]
  have hiff : c = perm r ↔ r = inv c :=
    ⟨fun h => by rw [h, hL], fun h => by rw [h, hR]⟩
  by_cases h : r = inv c
  · rw [if_pos (hiff.mpr h), if_pos h, h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, StarCommRing.star_zero]

theorem monomialMat_unitary {N : Nat} (perm inv : Fin N → Fin N) (ph : Fin N → R)
    (hL : ∀ i, inv (perm i) = i) (hR : ∀ i, perm (inv i) = i)
    (hph : ∀ i, IsUnitScalar (ph i)) : IsUnitary (monomialMat perm ph) := by
  rw [IsUnitary, monomialMat_dag perm inv ph hL hR, monomialMat_mul, monomialMat_mul]
  constructor
  · apply matExt; intro r c; simp only [monomialMat, matId, hL]
    by_cases h : r = c
    · subst h; rw [if_pos rfl, if_pos rfl]; exact hph r
    · rw [if_neg h, if_neg h]
  · apply matExt; intro r c; simp only [monomialMat, matId, hR]
    by_cases h : r = c
    · subst h; rw [if_pos rfl, if_pos rfl, CommRingTwoCancel.mul_comm]; exact hph (inv r)
    · rw [if_neg h, if_neg h]

theorem diagMat_mul {N : Nat} (d1 d2 : Fin N → R) :
    matMul (diagMat d1) (diagMat d2) = diagMat (fun i => rmul (d1 i) (d2 i)) :=
  monomialMat_mul id id d1 d2

theorem diagMat_dag {N : Nat} (d : Fin N → R) :
    matDag (diagMat d) = diagMat (fun i => rstar (d i)) :=
  monomialMat_dag id id d (fun _ => rfl) (fun _ => rfl)

theorem diagMat_unitary {N : Nat} (d : Fin N → R) (hd : ∀ i, IsUnitScalar (d i)) :
    IsUnitary (diagMat d) :=
  monomialMat_unitary id id d (fun _ => rfl) (fun _ => rfl) hd

theorem diagMat_comm {N : Nat} (d1 d2 : Fin N → R) :
    matMul (diagMat d1) (diagMat d2) = matMul (diagMat d2) (diagMat d1) := by
  rw [diagMat_mul, diagMat_mul]; congr 1; funext i; exact CommRingTwoCancel.mul_comm (d1 i) (d2 i)

theorem monomialMat_conj_diag {N : Nat} (perm inv : Fin N → Fin N) (ph d : Fin N → R)
    (hL : ∀ i, inv (perm i) = i) (hR : ∀ i, perm (inv i) = i)
    (hph : ∀ i, IsUnitScalar (ph i)) :
    matConj (monomialMat perm ph) (diagMat d) = diagMat (fun i => d (inv i)) := by
  rw [matConj, diagMat, monomialMat_dag perm inv ph hL hR, monomialMat_mul, monomialMat_mul]
  apply matExt; intro r c; simp only [diagMat, monomialMat, id, hR]
  by_cases h : r = c
  · simp only [h, ↓reduceIte]
    rw [CommRingTwoCancel.mul_comm (ph (inv c)), CommRingTwoCancel.mul_assoc,
        CommRingTwoCancel.mul_comm (ph (inv c)), hph (inv c), rmul_one]
  · simp only [h, ↓reduceIte]

-- ---- 1-Qutrit Weyl Group & Clifford Hierarchy ----

def weyl1 (ω : R) (a b : Fin 3) : Mat R 3 :=
  fun r c => if r.val = (c.val + a.val) % 3 then w3Pow ω (b.val * c.val) else rzero

def X1Mat : Mat R 3 := fun r c => if r.val = (c.val + 1) % 3 then rone else rzero
def Z1Mat (ω : R) : Mat R 3 := fun r c => if r = c then w3Pow ω c.val else rzero

theorem weyl1_zero (ω : R) : weyl1 ω ⟨0, by decide⟩ ⟨0, by decide⟩ = matId 3 := by
  apply matExt; intro r c; simp only [weyl1, matId, Nat.add_zero, Nat.zero_mul, w3Pow_zero]
  have hr := r.isLt; have hc := c.isLt
  have hiff : r.val = c.val % 3 ↔ r = c := ⟨fun h => Fin.ext (by omega), fun h => by rw [h]; omega⟩
  by_cases h : r = c
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

theorem weyl1_X1 (ω : R) : weyl1 ω ⟨1, by decide⟩ ⟨0, by decide⟩ = (X1Mat : Mat R 3) := by
  apply matExt; intro r c; simp only [weyl1, X1Mat, Nat.zero_mul, w3Pow_zero]

theorem weyl1_Z1 (ω : R) : weyl1 ω ⟨0, by decide⟩ ⟨1, by decide⟩ = Z1Mat ω := by
  apply matExt; intro r c; simp only [weyl1, Z1Mat, Nat.add_zero, Nat.one_mul]
  have hr := r.isLt; have hc := c.isLt
  have hiff : r.val = c.val % 3 ↔ r = c := ⟨fun h => Fin.ext (by omega), fun h => by rw [h]; omega⟩
  by_cases h : r = c
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

def add3 (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
def neg3 (a : Fin 3) : Fin 3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩

theorem weyl1_mul {ω : R} (hω : IsPrimCubeRoot ω) (a1 b1 a2 b2 : Fin 3) :
    matMul (weyl1 ω a1 b1) (weyl1 ω a2 b2) =
      matSmul (w3Pow ω (b1.val * a2.val)) (weyl1 ω (add3 a1 a2) (add3 b1 b2)) := by
  apply matExt; intro r c; simp only [matMul, matSmul, weyl1]
  let k0 : Fin 3 := ⟨(c.val + a2.val) % 3, Nat.mod_lt _ (by decide)⟩
  rw [sumFin_single k0]
  · rw [if_pos rfl]
    have hmod : (k0.val + a1.val) % 3 = (c.val + (add3 a1 a2).val) % 3 := by
      simp only [k0, add3]; have := c.isLt; have := a1.isLt; have := a2.isLt; omega
    rw [hmod]
    by_cases hr : r.val = (c.val + (add3 a1 a2).val) % 3
    · rw [if_pos hr, if_pos hr, w3Pow_add hω, w3Pow_add hω]
      simp only [w3Pow]
      have heq : (b1.val * k0.val + b2.val * c.val) % 3 = (b1.val * a2.val + (add3 b1 b2).val * c.val) % 3 := by
        simp only [k0, add3]
        exact (by decide : ∀ x y z w : Fin 3, (x.val * ((w.val + z.val) % 3) + y.val * w.val) % 3 = (x.val * z.val + (x.val + y.val) % 3 * w.val) % 3) b1 b2 a2 c
      rw [heq]
    · rw [if_neg hr, if_neg hr, rzero_mul, rmul_zero]
  · intro k hk
    have hne : k.val ≠ (c.val + a2.val) % 3 := fun hv => hk (Fin.ext hv)
    rw [if_neg hne, rmul_zero]

theorem weyl1_dag {ω : R} (hω : IsPrimCubeRoot ω) (a b : Fin 3) :
    matDag (weyl1 ω a b) = matSmul (w3Pow ω (b.val * a.val)) (weyl1 ω (neg3 a) (neg3 b)) := by
  apply matExt; intro r c; simp only [matDag, matSmul, weyl1]
  have hr := r.isLt; have hc := c.isLt; have ha := a.isLt
  have hiff : c.val = (r.val + a.val) % 3 ↔ r.val = (c.val + (neg3 a).val) % 3 := by
    simp only [neg3]; constructor <;> intro h <;> omega
  by_cases h : r.val = (c.val + (neg3 a).val) % 3
  · rw [if_pos (hiff.mpr h), if_pos h, w3Pow_star hω, w3Pow_add hω]
    simp only [w3Pow, neg3]
    have heq : (2 * (b.val * r.val)) % 3 = (b.val * a.val + (3 - b.val) % 3 * c.val) % 3 := by
      simp only [neg3] at h; revert a b r c h; decide
    rw [heq]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, StarCommRing.star_zero, rmul_zero]

theorem weyl1_unitary {ω : R} (hω : IsPrimCubeRoot ω) (a b : Fin 3) : IsUnitary (weyl1 ω a b) := by
  have hadd_neg : ∀ x : Fin 3, add3 (neg3 x) x = ⟨0, by decide⟩ := fun x =>
    Fin.ext (by simp only [add3, neg3]; have := x.isLt; omega)
  have hadd_neg2 : ∀ x : Fin 3, add3 x (neg3 x) = ⟨0, by decide⟩ := fun x =>
    Fin.ext (by simp only [add3, neg3]; have := x.isLt; omega)
  constructor
  · rw [weyl1_dag hω, matSmul_mul, weyl1_mul hω, hadd_neg, hadd_neg, weyl1_zero, matSmul_smul, w3Pow_add hω]
    have hm : (b.val * a.val + (neg3 b).val * a.val) % 3 = 0 := by simp only [neg3]; revert a b; decide
    simp only [w3Pow, hm, matSmul_one]
  · rw [weyl1_dag hω, matMul_smul, weyl1_mul hω, hadd_neg2, hadd_neg2, weyl1_zero, matSmul_smul, w3Pow_add hω]
    have hm : (b.val * a.val + b.val * (neg3 a).val) % 3 = 0 := by simp only [neg3]; revert a b; decide
    simp only [w3Pow, hm, matSmul_one]

theorem mapMat_weyl1 {S : Type v} [StarCommRing S] (f : StarRingHom R S) (ω : R) (a b : Fin 3) :
    mapMat f (weyl1 ω a b) = weyl1 (f.toFun ω) a b := by
  apply matExt; intro r c; simp only [mapMat, weyl1]
  by_cases h : r.val = (c.val + a.val) % 3
  · rw [if_pos h, if_pos h, map_w3Pow]
  · rw [if_neg h, if_neg h, f.map_zero]

def IsWeyl1Proj (ω : R) (U : Mat R 3) : Prop :=
  ∃ (a b : Fin 3) (α : R), IsUnitScalar α ∧ U = matSmul α (weyl1 ω a b)

def InCH1 (ω : R) : Nat → Mat R 3 → Prop
  | 0, U => IsWeyl1Proj ω U
  | k + 1, U => IsUnitary U ∧ ∀ P : Mat R 3, IsWeyl1Proj ω P → InCH1 ω k (matConj U P)

theorem isWeyl1Proj_unitary {ω : R} (hω : IsPrimCubeRoot ω) {U : Mat R 3} (h : IsWeyl1Proj ω U) :
    IsUnitary U := by
  rcases h with ⟨a, b, α, hα, rfl⟩; exact isUnitary_smul hα (weyl1_unitary hω a b)

theorem isWeyl1Proj_id (ω : R) : IsWeyl1Proj ω (matId 3) :=
  ⟨⟨0, by decide⟩, ⟨0, by decide⟩, rone, isUnitScalar_one, by rw [weyl1_zero, matSmul_one]⟩

theorem isWeyl1Proj_weyl1 (ω : R) (a b : Fin 3) : IsWeyl1Proj ω (weyl1 ω a b) :=
  ⟨a, b, rone, isUnitScalar_one, by rw [matSmul_one]⟩

theorem isWeyl1Proj_smul {ω : R} {α : R} (hα : IsUnitScalar α) {U : Mat R 3} (h : IsWeyl1Proj ω U) :
    IsWeyl1Proj ω (matSmul α U) := by
  rcases h with ⟨a, b, β, hβ, rfl⟩
  exact ⟨a, b, rmul α β, isUnitScalar_mul hα hβ, by rw [matSmul_smul]⟩

theorem isWeyl1Proj_mul {ω : R} (hω : IsPrimCubeRoot ω) {A B : Mat R 3}
    (hA : IsWeyl1Proj ω A) (hB : IsWeyl1Proj ω B) : IsWeyl1Proj ω (matMul A B) := by
  rcases hA with ⟨a1, b1, α1, hα1, rfl⟩; rcases hB with ⟨a2, b2, α2, hα2, rfl⟩
  rw [matSmul_mul, matMul_smul, weyl1_mul hω, matSmul_smul, matSmul_smul]
  exact ⟨add3 a1 a2, add3 b1 b2, _, isUnitScalar_mul (isUnitScalar_mul hα1 hα2) (w3Pow_unit hω _), rfl⟩

theorem isWeyl1Proj_dag {ω : R} (hω : IsPrimCubeRoot ω) {A : Mat R 3} (hA : IsWeyl1Proj ω A) :
    IsWeyl1Proj ω (matDag A) := by
  rcases hA with ⟨a, b, α, hα, rfl⟩
  rw [matDag_smul, weyl1_dag hω, matSmul_smul]
  exact ⟨neg3 a, neg3 b, _, isUnitScalar_mul (isUnitScalar_star hα) (w3Pow_unit hω _), rfl⟩

theorem inCH1_unitary {ω : R} (hω : IsPrimCubeRoot ω) : ∀ {k} {U : Mat R 3}, InCH1 ω k U → IsUnitary U
  | 0, _, h => isWeyl1Proj_unitary hω h
  | _ + 1, _, h => h.1

theorem inCH1_smul {ω : R} {α : R} (hα : IsUnitScalar α) :
    ∀ {k} {U : Mat R 3}, InCH1 ω k U → InCH1 ω k (matSmul α U)
  | 0, _, h => isWeyl1Proj_smul hα h
  | _ + 1, _, h => ⟨isUnitary_smul hα h.1, fun P hP => by rw [matConj_smul_left hα]; exact h.2 P hP⟩

theorem inCH1_mono {ω : R} (hω : IsPrimCubeRoot ω) : ∀ k {U : Mat R 3}, InCH1 ω k U → InCH1 ω (k + 1) U
  | 0, _, h => ⟨isWeyl1Proj_unitary hω h, fun _ hP => isWeyl1Proj_mul hω (isWeyl1Proj_mul hω h hP) (isWeyl1Proj_dag hω h)⟩
  | k + 1, _, h => ⟨h.1, fun P hP => inCH1_mono hω k (h.2 P hP)⟩

theorem inCH1_id {ω : R} (hω : IsPrimCubeRoot ω) : ∀ k, InCH1 ω k (matId 3)
  | 0 => isWeyl1Proj_id ω
  | k + 1 => inCH1_mono hω k (inCH1_id hω k)

theorem inCH1_succ_iff {ω : R} {k : Nat} {U : Mat R 3} :
    InCH1 ω (k + 1) U ↔ IsUnitary U ∧ ∀ a b : Fin 3, InCH1 ω k (matConj U (weyl1 ω a b)) := by
  constructor
  · intro h; exact ⟨h.1, fun a b => h.2 _ (isWeyl1Proj_weyl1 ω a b)⟩
  · intro ⟨hU, h⟩; refine ⟨hU, fun P hP => ?_⟩
    rcases hP with ⟨a, b, α, hα, rfl⟩; rw [matConj_smul_right]; exact inCH1_smul hα (h a b)

theorem inC2_1_mul {ω : R} {A B : Mat R 3}
    (hA : InCH1 ω 1 A) (hB : InCH1 ω 1 B) : InCH1 ω 1 (matMul A B) :=
  ⟨isUnitary_mul hA.1 hB.1, fun P hP => by rw [matConj_comp]; exact hA.2 _ (hB.2 P hP)⟩

theorem weyl1_gen_induction {ω : R} (hω : IsPrimCubeRoot ω) {U : Mat R 3} (hU : IsUnitary U)
    (S : Mat R 3 → Prop) (hId : S (matId 3))
    (hMul : ∀ A B, S A → S B → S (matMul A B))
    (hX : S (matConj U (X1Mat : Mat R 3))) (hZ : S (matConj U (Z1Mat ω))) :
    ∀ a b : Fin 3, S (matConj U (weyl1 ω a b)) := by
  have hXpow : ∀ a : Fin 3, S (matConj U (weyl1 ω a ⟨0, by decide⟩)) := by
    intro ⟨a, ha⟩
    match a with
    | 0 => rw [weyl1_zero, matConj_id hU]; exact hId
    | 1 => rw [weyl1_X1]; exact hX
    | 2 =>
      have h2 : weyl1 ω ⟨2, by decide⟩ ⟨0, by decide⟩ = matMul (X1Mat : Mat R 3) X1Mat := by
        rw [← weyl1_X1 ω, weyl1_mul hω]; simp only [add3, Nat.zero_mul, w3Pow_zero, matSmul_one]
      rw [h2, matConj_mul hU]; exact hMul _ _ hX hX
    | _ + 3 => omega
  have hZpow : ∀ b : Fin 3, S (matConj U (weyl1 ω ⟨0, by decide⟩ b)) := by
    intro ⟨b, hb⟩
    match b with
    | 0 => rw [weyl1_zero, matConj_id hU]; exact hId
    | 1 => rw [weyl1_Z1]; exact hZ
    | 2 =>
      have h2 : weyl1 ω ⟨0, by decide⟩ ⟨2, by decide⟩ = matMul (Z1Mat ω) (Z1Mat ω) := by
        rw [← weyl1_Z1 ω, weyl1_mul hω]; simp only [add3, Nat.mul_zero, w3Pow_zero, matSmul_one]
      rw [h2, matConj_mul hU]; exact hMul _ _ hZ hZ
    | _ + 3 => omega
  intro a b
  have hab : weyl1 ω a b = matMul (weyl1 ω a ⟨0, by decide⟩) (weyl1 ω ⟨0, by decide⟩ b) := by
    rw [weyl1_mul hω]; simp only [add3, Nat.zero_mul, w3Pow_zero, matSmul_one, Nat.add_zero, Nat.zero_add]
    congr 1 <;> exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
  rw [hab, matConj_mul hU]; exact hMul _ _ (hXpow a) (hZpow b)

theorem inC2_1_of_generators {ω : R} (hω : IsPrimCubeRoot ω) {U : Mat R 3} (hU : IsUnitary U)
    (hX : IsWeyl1Proj ω (matConj U X1Mat)) (hZ : IsWeyl1Proj ω (matConj U (Z1Mat ω))) :
    InCH1 ω 1 U := by
  rw [inCH1_succ_iff]
  exact ⟨hU, weyl1_gen_induction hω hU (IsWeyl1Proj ω) (isWeyl1Proj_id ω) (fun _ _ => isWeyl1Proj_mul hω) hX hZ⟩

theorem inC3_1_of_generators {ω : R} (hω : IsPrimCubeRoot ω) {U : Mat R 3} (hU : IsUnitary U)
    (hX : InCH1 ω 1 (matConj U X1Mat)) (hZ : InCH1 ω 1 (matConj U (Z1Mat ω))) :
    InCH1 ω 2 U := by
  rw [inCH1_succ_iff]
  exact ⟨hU, weyl1_gen_induction hω hU (InCH1 ω 1) (inCH1_id hω 1) (fun _ _ => inC2_1_mul) hX hZ⟩

private theorem fin_surj_of_inj {m : Nat} (g : Fin m → Fin m) (hg : ∀ x y, g x = g y → x = y) :
    ∀ y : Fin m, ∃ x : Fin m, g x = y := by
  induction m with
  | zero => intro y; exact Fin.elim0 y
  | succ m ih =>
    intro y
    by_cases hy : ∃ x : Fin (m + 1), g x = y
    · exact hy
    · exfalso
      let last : Fin (m + 1) := Fin.last m
      let swapY : Fin (m + 1) → Fin (m + 1) := fun z =>
        if z = y then last else if z = last then y else z
      have hswap_inj : ∀ a b, swapY a = swapY b → a = b := by
        intro a b h; simp only [swapY] at h
        by_cases ha1 : a = y <;> by_cases ha2 : a = last <;>
        by_cases hb1 : b = y <;> by_cases hb2 : b = last <;> simp_all
      have hne_last : ∀ x : Fin (m + 1), (swapY (g x)).val < m := by
        intro x
        have h1 : swapY (g x) ≠ last := by
          intro heq
          have : swapY (g x) = swapY y := by simp only [swapY, ↓reduceIte]; exact heq
          exact hy ⟨x, hswap_inj _ _ this⟩
        have hlt := (swapY (g x)).isLt
        have hval : (swapY (g x)).val ≠ m := fun hv => h1 (Fin.ext hv)
        omega
      let g' : Fin m → Fin m := fun x => ⟨(swapY (g x.castSucc)).val, hne_last x.castSucc⟩
      have hg'_inj : ∀ a b : Fin m, g' a = g' b → a = b := by
        intro a b heq
        have hv : swapY (g a.castSucc) = swapY (g b.castSucc) := Fin.ext (by simpa [g'] using congrArg Fin.val heq)
        have hgc : a.castSucc = b.castSucc := hg _ _ (hswap_inj _ _ hv)
        exact Fin.ext (by simpa using congrArg Fin.val hgc)
      obtain ⟨x0, hx0⟩ := ih g' hg'_inj ⟨(swapY (g last)).val, hne_last last⟩
      have hge : g x0.castSucc = g last := hswap_inj _ _ (Fin.ext (by simpa [g'] using congrArg Fin.val hx0))
      have heq := hg _ _ hge
      have hlt := x0.isLt
      have hval : x0.val = m := congrArg Fin.val heq
      omega

theorem weyl1_unique {ω : R} (hω : IsPrimCubeRoot ω) {a1 b1 a2 b2 : Fin 3} {α β : R}
    (hα : IsUnitScalar α) (h : matSmul α (weyl1 ω a1 b1) = matSmul β (weyl1 ω a2 b2)) :
    a1 = a2 ∧ b1 = b2 := by
  have hα_ne : α ≠ rzero := fun h0 => StarCommRing.one_ne_zero (by rw [← hα, h0, rmul_zero])
  have hcol0 := congrFun (congrFun h a1) ⟨0, by decide⟩
  simp only [matSmul, weyl1, Nat.zero_add, Nat.mul_zero, w3Pow_zero] at hcol0
  have ha1m : a1.val = a1.val % 3 := (Nat.mod_eq_of_lt a1.isLt).symm
  rw [if_pos ha1m, rmul_one] at hcol0
  have ha : a1 = a2 := by
    by_cases he : a1.val = a2.val % 3
    · exact Fin.ext (by have := a2.isLt; omega)
    · rw [if_neg he, rmul_zero] at hcol0; exact absurd hcol0 hα_ne
  subst ha; rw [if_pos ha1m, rmul_one] at hcol0; have hβ : α = β := hcol0; subst hβ
  have hcol1 := congrFun (congrFun h ⟨(1 + a1.val) % 3, Nat.mod_lt _ (by decide)⟩) ⟨1, by decide⟩
  simp only [matSmul, weyl1, Nat.mul_one, ↓reduceIte] at hcol1
  have hcancel : w3Pow ω b1.val = w3Pow ω b2.val := by
    have hmul := congrArg (rmul (rstar α)) hcol1
    rw [← CommRingTwoCancel.mul_assoc, ← CommRingTwoCancel.mul_assoc, hα,
        CommRingTwoCancel.one_mul, CommRingTwoCancel.one_mul] at hmul
    exact hmul
  have hb : b1 = b2 := by
    by_cases hbe : b1 = b2
    · exact hbe
    · exfalso
      have hne : b1.val % 3 ≠ b2.val % 3 := by
        have := b1.isLt; have := b2.isLt; intro hm; exact hbe (Fin.ext (by omega))
      exact w3Pow_ne_of_mod_ne hω hne hcancel
  exact ⟨rfl, hb⟩

theorem inC2_1_dag {ω : R} (hω : IsPrimCubeRoot ω) {C : Mat R 3} (hC : InCH1 ω 1 C) :
    InCH1 ω 1 (matDag C) := by
  rw [inCH1_succ_iff]; refine ⟨isUnitary_dag hC.1, ?_⟩
  let toIdx : Fin 3 × Fin 3 → Fin 9 := fun p => ⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  let ofIdx : Fin 9 → Fin 3 × Fin 3 := fun i => (⟨i.val / 3, by have := i.isLt; omega⟩, ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)
  have hof_to : ∀ p, ofIdx (toIdx p) = p := fun ⟨a, b⟩ => by
    have := a.isLt; have := b.isLt; simp only [ofIdx, toIdx, Prod.mk.injEq, Fin.ext_iff]; omega
  have hto_of : ∀ i, toIdx (ofIdx i) = i := fun i => Fin.ext (by simp only [toIdx, ofIdx]; have := i.isLt; omega)
  have hex : ∀ i : Fin 9, ∃ j : Fin 9, ∃ α : R, IsUnitScalar α ∧
      matConj C (weyl1 ω (ofIdx i).1 (ofIdx i).2) = matSmul α (weyl1 ω (ofIdx j).1 (ofIdx j).2) := by
    intro i; rcases hC.2 _ (isWeyl1Proj_weyl1 ω (ofIdx i).1 (ofIdx i).2) with ⟨a', b', α, hα, hEq⟩
    exact ⟨toIdx (a', b'), α, hα, by rw [hof_to]; exact hEq⟩
  let g : Fin 9 → Fin 9 := fun i => Classical.choose (hex i)
  have hg_spec : ∀ i : Fin 9, ∃ α : R, IsUnitScalar α ∧
      matConj C (weyl1 ω (ofIdx i).1 (ofIdx i).2) = matSmul α (weyl1 ω (ofIdx (g i)).1 (ofIdx (g i)).2) :=
    fun i => Classical.choose_spec (hex i)
  have hg_inj : ∀ i1 i2 : Fin 9, g i1 = g i2 → i1 = i2 := by
    intro i1 i2 hge
    rcases hg_spec i1 with ⟨α1, _, h1⟩; rcases hg_spec i2 with ⟨α2, hα2, h2⟩
    rw [hge] at h1
    have hc1 : weyl1 ω (ofIdx i1).1 (ofIdx i1).2 = matSmul α1 (matConj (matDag C) (weyl1 ω (ofIdx (g i2)).1 (ofIdx (g i2)).2)) := by
      rw [← matConj_smul_right, ← h1, ← matConj_comp, hC.1.1, matConj_id_left]
    have hc2 : weyl1 ω (ofIdx i2).1 (ofIdx i2).2 = matSmul α2 (matConj (matDag C) (weyl1 ω (ofIdx (g i2)).1 (ofIdx (g i2)).2)) := by
      rw [← matConj_smul_right, ← h2, ← matConj_comp, hC.1.1, matConj_id_left]
    have heq : matSmul α2 (weyl1 ω (ofIdx i1).1 (ofIdx i1).2) = matSmul α1 (weyl1 ω (ofIdx i2).1 (ofIdx i2).2) := by
      rw [hc1, hc2, matSmul_smul, matSmul_smul, CommRingTwoCancel.mul_comm α2 α1]
    have ⟨ha, hb⟩ := weyl1_unique hω hα2 heq
    rw [← hto_of i1, ← hto_of i2]; exact congrArg toIdx (Prod.ext ha hb)
  intro a b
  obtain ⟨i, hi⟩ := fin_surj_of_inj g hg_inj (toIdx (a, b))
  rcases hg_spec i with ⟨α, hα, hEq⟩
  rw [hi, hof_to] at hEq
  have hinv : matConj (matDag C) (weyl1 ω a b) = matSmul (rstar α) (weyl1 ω (ofIdx i).1 (ofIdx i).2) := by
    have h1 := congrArg (matConj (matDag C)) hEq
    rw [← matConj_comp, hC.1.1, matConj_id_left, matConj_smul_right] at h1
    have h2 := congrArg (matSmul (rstar α)) h1
    rw [matSmul_smul, hα, matSmul_one] at h2; exact h2.symm
  exact ⟨(ofIdx i).1, (ofIdx i).2, rstar α, isUnitScalar_star hα, hinv⟩

theorem clifford1_mul_left {ω : R} (hω : IsPrimCubeRoot ω) :
    ∀ k {C U : Mat R 3}, InCH1 ω 1 C → InCH1 ω (k + 1) U → InCH1 ω (k + 1) (matMul C U)
  | 0, _, _, hC, hU => inC2_1_mul hC hU
  | k + 1, C, U, hC, hU => by
    refine ⟨isUnitary_mul hC.1 hU.1, fun P hP => ?_⟩
    rw [matConj_comp]
    have hleft := clifford1_mul_left hω k hC (hU.2 P hP)
    change InCH1 ω (k + 1) (matMul (matMul C (matConj U P)) (matDag C))
    refine ⟨isUnitary_mul (inCH1_unitary hω hleft) (isUnitary_dag hC.1), fun Q hQ => ?_⟩
    rw [matConj_comp]; exact hleft.2 _ ((inC2_1_dag hω hC).2 Q hQ)

theorem clifford1_mul_right {ω : R} {k : Nat} {U C : Mat R 3}
    (hU : InCH1 ω (k + 1) U) (hC : InCH1 ω 1 C) : InCH1 ω (k + 1) (matMul U C) :=
  ⟨isUnitary_mul hU.1 hC.1, fun P hP => by rw [matConj_comp]; exact hU.2 _ (hC.2 P hP)⟩

-- ---- 3-Qutrit Weyl Group & Clifford Hierarchy ----

def weyl3 (ω : R) (a0 a1 a2 b0 b1 b2 : Fin 3) : Mat R 27 :=
  kron3 (weyl1 ω a0 b0) (weyl1 ω a1 b1) (weyl1 ω a2 b2)

def X0_3 : Mat R 27 := kron3 X1Mat (matId 3) (matId 3)
def X1_3 : Mat R 27 := kron3 (matId 3) X1Mat (matId 3)
def X2_3 : Mat R 27 := kron3 (matId 3) (matId 3) X1Mat
def Z0_3 (ω : R) : Mat R 27 := kron3 (Z1Mat ω) (matId 3) (matId 3)
def Z1_3 (ω : R) : Mat R 27 := kron3 (matId 3) (Z1Mat ω) (matId 3)
def Z2_3 (ω : R) : Mat R 27 := kron3 (matId 3) (matId 3) (Z1Mat ω)

theorem weyl3_zero (ω : R) :
    weyl3 ω ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = matId 27 := by
  simp only [weyl3, weyl1_zero, kron3_id]

theorem weyl3_X0 (ω : R) : weyl3 ω ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = X0_3 := by
  simp only [weyl3, weyl1_X1, weyl1_zero, X0_3]
theorem weyl3_X1 (ω : R) : weyl3 ω ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = X1_3 := by
  simp only [weyl3, weyl1_X1, weyl1_zero, X1_3]
theorem weyl3_X2 (ω : R) : weyl3 ω ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = X2_3 := by
  simp only [weyl3, weyl1_X1, weyl1_zero, X2_3]
theorem weyl3_Z0 (ω : R) : weyl3 ω ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = Z0_3 ω := by
  simp only [weyl3, weyl1_Z1, weyl1_zero, Z0_3]
theorem weyl3_Z1 (ω : R) : weyl3 ω ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ = Z1_3 ω := by
  simp only [weyl3, weyl1_Z1, weyl1_zero, Z1_3]
theorem weyl3_Z2 (ω : R) : weyl3 ω ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = Z2_3 ω := by
  simp only [weyl3, weyl1_Z1, weyl1_zero, Z2_3]

theorem weyl3_mul {ω : R} (hω : IsPrimCubeRoot ω) (a0 a1 a2 b0 b1 b2 a0' a1' a2' b0' b1' b2' : Fin 3) :
    matMul (weyl3 ω a0 a1 a2 b0 b1 b2) (weyl3 ω a0' a1' a2' b0' b1' b2') =
      matSmul (w3Pow ω (b0.val * a0'.val + b1.val * a1'.val + b2.val * a2'.val))
        (weyl3 ω (add3 a0 a0') (add3 a1 a1') (add3 a2 a2') (add3 b0 b0') (add3 b1 b1') (add3 b2 b2')) := by
  simp only [weyl3, kron3_mul, weyl1_mul hω, kron3_smul_left, kron3_smul_mid, kron3_smul_right,
             matSmul_smul, w3Pow_add hω]
  congr 1; congr 1; omega

theorem weyl3_dag {ω : R} (hω : IsPrimCubeRoot ω) (a0 a1 a2 b0 b1 b2 : Fin 3) :
    matDag (weyl3 ω a0 a1 a2 b0 b1 b2) =
      matSmul (w3Pow ω (b0.val * a0.val + b1.val * a1.val + b2.val * a2.val))
        (weyl3 ω (neg3 a0) (neg3 a1) (neg3 a2) (neg3 b0) (neg3 b1) (neg3 b2)) := by
  simp only [weyl3, kron3_dag, weyl1_dag hω, kron3_smul_left, kron3_smul_mid, kron3_smul_right,
             matSmul_smul, w3Pow_add hω]
  congr 1; congr 1; omega

theorem weyl3_unitary {ω : R} (hω : IsPrimCubeRoot ω) (a0 a1 a2 b0 b1 b2 : Fin 3) :
    IsUnitary (weyl3 ω a0 a1 a2 b0 b1 b2) :=
  kron3_unitary (weyl1_unitary hω a0 b0) (weyl1_unitary hω a1 b1) (weyl1_unitary hω a2 b2)

theorem mapMat_weyl3 {S : Type v} [StarCommRing S] (f : StarRingHom R S) (ω : R)
    (a0 a1 a2 b0 b1 b2 : Fin 3) :
    mapMat f (weyl3 ω a0 a1 a2 b0 b1 b2) = weyl3 (f.toFun ω) a0 a1 a2 b0 b1 b2 := by
  simp only [weyl3, mapMat_kron3, mapMat_weyl1]

theorem weyl3_entry {ω : R} (hω : IsPrimCubeRoot ω) (a0 a1 a2 b0 b1 b2 : Fin 3) (r c : Fin 27) :
    weyl3 ω a0 a1 a2 b0 b1 b2 r c =
      if r = pack3 (add3 (d0 c) a0) (add3 (d1 c) a1) (add3 (d2 c) a2) then
        w3Pow ω (b0.val * (d0 c).val + b1.val * (d1 c).val + b2.val * (d2 c).val)
      else rzero := by
  simp only [weyl3, kron3, weyl1]
  have hiff : ((d0 r).val = ((d0 c).val + a0.val) % 3 ∧ (d1 r).val = ((d1 c).val + a1.val) % 3 ∧
               (d2 r).val = ((d2 c).val + a2.val) % 3) ↔
      r = pack3 (add3 (d0 c) a0) (add3 (d1 c) a1) (add3 (d2 c) a2) := by
    constructor
    · intro ⟨h0, h1, h2⟩; rw [← pack3_digits r]; congr 1 <;> exact Fin.ext (by simp only [add3]; assumption)
    · intro hr; subst hr; simp only [d0_pack3, d1_pack3, d2_pack3, add3, and_self]
  by_cases h : r = pack3 (add3 (d0 c) a0) (add3 (d1 c) a1) (add3 (d2 c) a2)
  · rcases hiff.mpr h with ⟨h0, h1, h2⟩
    rw [if_pos h0, if_pos h1, if_pos h2, if_pos h, w3Pow_add hω, w3Pow_add hω]
  · rw [if_neg h]
    by_cases h0 : (d0 r).val = ((d0 c).val + a0.val) % 3
    · by_cases h1 : (d1 r).val = ((d1 c).val + a1.val) % 3
      · have h2 : (d2 r).val ≠ ((d2 c).val + a2.val) % 3 := fun h2 => h (hiff.mp ⟨h0, h1, h2⟩)
        rw [if_neg h2, rmul_zero]
      · rw [if_neg h1, rmul_zero, rzero_mul]
    · rw [if_neg h0, rzero_mul, rzero_mul]

def IsWeyl3Proj (ω : R) (U : Mat R 27) : Prop :=
  ∃ (a0 a1 a2 b0 b1 b2 : Fin 3) (α : R), IsUnitScalar α ∧ U = matSmul α (weyl3 ω a0 a1 a2 b0 b1 b2)

def InCH3 (ω : R) : Nat → Mat R 27 → Prop
  | 0, U => IsWeyl3Proj ω U
  | k + 1, U => IsUnitary U ∧ ∀ P : Mat R 27, IsWeyl3Proj ω P → InCH3 ω k (matConj U P)

theorem isWeyl3Proj_unitary {ω : R} (hω : IsPrimCubeRoot ω) {U : Mat R 27} (h : IsWeyl3Proj ω U) :
    IsUnitary U := by
  rcases h with ⟨a0, a1, a2, b0, b1, b2, α, hα, rfl⟩
  exact isUnitary_smul hα (weyl3_unitary hω a0 a1 a2 b0 b1 b2)

theorem isWeyl3Proj_id (ω : R) : IsWeyl3Proj ω (matId 27) :=
  ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩,
   rone, isUnitScalar_one, by rw [weyl3_zero, matSmul_one]⟩

theorem isWeyl3Proj_weyl3 (ω : R) (a0 a1 a2 b0 b1 b2 : Fin 3) :
    IsWeyl3Proj ω (weyl3 ω a0 a1 a2 b0 b1 b2) :=
  ⟨a0, a1, a2, b0, b1, b2, rone, isUnitScalar_one, by rw [matSmul_one]⟩

theorem isWeyl3Proj_X0 (ω : R) : IsWeyl3Proj ω X0_3 := by rw [← weyl3_X0 ω]; exact isWeyl3Proj_weyl3 ..
theorem isWeyl3Proj_X1 (ω : R) : IsWeyl3Proj ω X1_3 := by rw [← weyl3_X1 ω]; exact isWeyl3Proj_weyl3 ..
theorem isWeyl3Proj_X2 (ω : R) : IsWeyl3Proj ω X2_3 := by rw [← weyl3_X2 ω]; exact isWeyl3Proj_weyl3 ..
theorem isWeyl3Proj_Z0 (ω : R) : IsWeyl3Proj ω (Z0_3 ω) := by rw [← weyl3_Z0 ω]; exact isWeyl3Proj_weyl3 ..
theorem isWeyl3Proj_Z1 (ω : R) : IsWeyl3Proj ω (Z1_3 ω) := by rw [← weyl3_Z1 ω]; exact isWeyl3Proj_weyl3 ..
theorem isWeyl3Proj_Z2 (ω : R) : IsWeyl3Proj ω (Z2_3 ω) := by rw [← weyl3_Z2 ω]; exact isWeyl3Proj_weyl3 ..

theorem isWeyl3Proj_smul {ω : R} {α : R} (hα : IsUnitScalar α) {U : Mat R 27} (h : IsWeyl3Proj ω U) :
    IsWeyl3Proj ω (matSmul α U) := by
  rcases h with ⟨a0, a1, a2, b0, b1, b2, β, hβ, rfl⟩
  exact ⟨a0, a1, a2, b0, b1, b2, rmul α β, isUnitScalar_mul hα hβ, by rw [matSmul_smul]⟩

theorem isWeyl3Proj_mul {ω : R} (hω : IsPrimCubeRoot ω) {A B : Mat R 27}
    (hA : IsWeyl3Proj ω A) (hB : IsWeyl3Proj ω B) : IsWeyl3Proj ω (matMul A B) := by
  rcases hA with ⟨a0, a1, a2, b0, b1, b2, α1, hα1, rfl⟩
  rcases hB with ⟨a0', a1', a2', b0', b1', b2', α2, hα2, rfl⟩
  rw [matSmul_mul, matMul_smul, weyl3_mul hω, matSmul_smul, matSmul_smul]
  exact ⟨_, _, _, _, _, _, _, isUnitScalar_mul (isUnitScalar_mul hα1 hα2) (w3Pow_unit hω _), rfl⟩

theorem isWeyl3Proj_dag {ω : R} (hω : IsPrimCubeRoot ω) {A : Mat R 27} (hA : IsWeyl3Proj ω A) :
    IsWeyl3Proj ω (matDag A) := by
  rcases hA with ⟨a0, a1, a2, b0, b1, b2, α, hα, rfl⟩
  rw [matDag_smul, weyl3_dag hω, matSmul_smul]
  exact ⟨_, _, _, _, _, _, _, isUnitScalar_mul (isUnitScalar_star hα) (w3Pow_unit hω _), rfl⟩

theorem isWeyl3Proj_kron3 {ω : R} {A B C : Mat R 3}
    (hA : IsWeyl1Proj ω A) (hB : IsWeyl1Proj ω B) (hC : IsWeyl1Proj ω C) :
    IsWeyl3Proj ω (kron3 A B C) := by
  rcases hA with ⟨a0, b0, α0, hα0, rfl⟩
  rcases hB with ⟨a1, b1, α1, hα1, rfl⟩
  rcases hC with ⟨a2, b2, α2, hα2, rfl⟩
  rw [kron3_smul_left, kron3_smul_mid, kron3_smul_right, matSmul_smul, matSmul_smul]
  exact ⟨a0, a1, a2, b0, b1, b2, _, isUnitScalar_mul (isUnitScalar_mul hα0 hα1) hα2, rfl⟩

theorem inCH3_unitary {ω : R} (hω : IsPrimCubeRoot ω) : ∀ {k} {U : Mat R 27}, InCH3 ω k U → IsUnitary U
  | 0, _, h => isWeyl3Proj_unitary hω h
  | _ + 1, _, h => h.1

theorem inCH3_smul {ω : R} {α : R} (hα : IsUnitScalar α) :
    ∀ {k} {U : Mat R 27}, InCH3 ω k U → InCH3 ω k (matSmul α U)
  | 0, _, h => isWeyl3Proj_smul hα h
  | _ + 1, _, h => ⟨isUnitary_smul hα h.1, fun P hP => by rw [matConj_smul_left hα]; exact h.2 P hP⟩

theorem inCH3_mono {ω : R} (hω : IsPrimCubeRoot ω) : ∀ k {U : Mat R 27}, InCH3 ω k U → InCH3 ω (k + 1) U
  | 0, _, h => ⟨isWeyl3Proj_unitary hω h, fun _ hP => isWeyl3Proj_mul hω (isWeyl3Proj_mul hω h hP) (isWeyl3Proj_dag hω h)⟩
  | k + 1, _, h => ⟨h.1, fun P hP => inCH3_mono hω k (h.2 P hP)⟩

theorem inCH3_id {ω : R} (hω : IsPrimCubeRoot ω) : ∀ k, InCH3 ω k (matId 27)
  | 0 => isWeyl3Proj_id ω
  | k + 1 => inCH3_mono hω k (inCH3_id hω k)

theorem inCH3_succ_iff {ω : R} {k : Nat} {U : Mat R 27} :
    InCH3 ω (k + 1) U ↔ IsUnitary U ∧ ∀ a0 a1 a2 b0 b1 b2 : Fin 3, InCH3 ω k (matConj U (weyl3 ω a0 a1 a2 b0 b1 b2)) := by
  constructor
  · intro h; exact ⟨h.1, fun a0 a1 a2 b0 b1 b2 => h.2 _ (isWeyl3Proj_weyl3 ω a0 a1 a2 b0 b1 b2)⟩
  · intro ⟨hU, h⟩; refine ⟨hU, fun P hP => ?_⟩
    rcases hP with ⟨a0, a1, a2, b0, b1, b2, α, hα, rfl⟩
    rw [matConj_smul_right]; exact inCH3_smul hα (h a0 a1 a2 b0 b1 b2)

theorem inC2_3_mul {ω : R} {A B : Mat R 27}
    (hA : InCH3 ω 1 A) (hB : InCH3 ω 1 B) : InCH3 ω 1 (matMul A B) :=
  ⟨isUnitary_mul hA.1 hB.1, fun P hP => by rw [matConj_comp]; exact hA.2 _ (hB.2 P hP)⟩

theorem weyl3_gen_induction {ω : R} (hω : IsPrimCubeRoot ω) {U : Mat R 27} (hU : IsUnitary U)
    (S : Mat R 27 → Prop) (hId : S (matId 27))
    (hMul : ∀ A B, S A → S B → S (matMul A B))
    (hX0 : S (matConj U X0_3)) (hX1 : S (matConj U X1_3)) (hX2 : S (matConj U X2_3))
    (hZ0 : S (matConj U (Z0_3 ω))) (hZ1 : S (matConj U (Z1_3 ω))) (hZ2 : S (matConj U (Z2_3 ω))) :
    ∀ a0 a1 a2 b0 b1 b2 : Fin 3, S (matConj U (weyl3 ω a0 a1 a2 b0 b1 b2)) := by
  have hpow : ∀ (P : Mat R 27), S (matConj U P) → ∀ k : Fin 3,
      S (matConj U (match k.val with | 0 => matId 27 | 1 => P | _ => matMul P P)) := by
    intro P hP ⟨k, hk⟩
    match k with
    | 0 => change S (matConj U (matId 27)); rw [matConj_id hU]; exact hId
    | 1 => exact hP
    | 2 => change S (matConj U (matMul P P)); rw [matConj_mul hU]; exact hMul _ _ hP hP
    | _ + 3 => omega
  have h1 : ∀ (a b : Fin 3), weyl1 ω a b =
      matMul (match a.val with | 0 => matId 3 | 1 => X1Mat | _ => matMul X1Mat X1Mat)
             (match b.val with | 0 => matId 3 | 1 => Z1Mat ω | _ => matMul (Z1Mat ω) (Z1Mat ω)) := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have hX : ∀ k : Fin 3, weyl1 ω k ⟨0, by decide⟩ =
        (match k.val with | 0 => matId 3 | 1 => X1Mat | _ => matMul X1Mat X1Mat) := by
      intro ⟨k, hk⟩; match k with
      | 0 => exact weyl1_zero ω
      | 1 => exact weyl1_X1 ω
      | 2 => rw [← weyl1_X1 ω, weyl1_mul hω]; simp only [add3, Nat.zero_mul, w3Pow_zero, matSmul_one]
      | _ + 3 => omega
    have hZ : ∀ k : Fin 3, weyl1 ω ⟨0, by decide⟩ k =
        (match k.val with | 0 => matId 3 | 1 => Z1Mat ω | _ => matMul (Z1Mat ω) (Z1Mat ω)) := by
      intro ⟨k, hk⟩; match k with
      | 0 => exact weyl1_zero ω
      | 1 => exact weyl1_Z1 ω
      | 2 => rw [← weyl1_Z1 ω, weyl1_mul hω]; simp only [add3, Nat.mul_zero, w3Pow_zero, matSmul_one]
      | _ + 3 => omega
    rw [← hX ⟨a, ha⟩, ← hZ ⟨b, hb⟩, weyl1_mul hω]
    simp only [add3, Nat.zero_mul, w3Pow_zero, matSmul_one, Nat.add_zero, Nat.zero_add]
    congr 1 <;> exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
  intro a0 a1 a2 b0 b1 b2
  let kX0 : Mat R 27 := match a0.val with | 0 => matId 27 | 1 => X0_3 | _ => matMul X0_3 X0_3
  let kX1 : Mat R 27 := match a1.val with | 0 => matId 27 | 1 => X1_3 | _ => matMul X1_3 X1_3
  let kX2 : Mat R 27 := match a2.val with | 0 => matId 27 | 1 => X2_3 | _ => matMul X2_3 X2_3
  let kZ0 := match b0.val with | 0 => matId 27 | 1 => Z0_3 ω | _ => matMul (Z0_3 ω) (Z0_3 ω)
  let kZ1 := match b1.val with | 0 => matId 27 | 1 => Z1_3 ω | _ => matMul (Z1_3 ω) (Z1_3 ω)
  let kZ2 := match b2.val with | 0 => matId 27 | 1 => Z2_3 ω | _ => matMul (Z2_3 ω) (Z2_3 ω)
  have hfac : weyl3 ω a0 a1 a2 b0 b1 b2 = matMul (matMul (matMul kX0 kZ0) (matMul kX1 kZ1)) (matMul kX2 kZ2) := by
    have hkX0 : kX0 = kron3 (match a0.val with | 0 => matId 3 | 1 => X1Mat | _ => matMul X1Mat X1Mat) (matId 3) (matId 3) := by
      simp only [kX0, X0_3]; rcases a0 with ⟨v, hv⟩; match v with
      | 0 => exact kron3_id.symm | 1 => rfl | 2 => rw [kron3_mul, matId_mul]; rfl | _ + 3 => omega
    have hkX1 : kX1 = kron3 (matId 3) (match a1.val with | 0 => matId 3 | 1 => X1Mat | _ => matMul X1Mat X1Mat) (matId 3) := by
      simp only [kX1, X1_3]; rcases a1 with ⟨v, hv⟩; match v with
      | 0 => exact kron3_id.symm | 1 => rfl | 2 => rw [kron3_mul, matId_mul]; rfl | _ + 3 => omega
    have hkX2 : kX2 = kron3 (matId 3) (matId 3) (match a2.val with | 0 => matId 3 | 1 => X1Mat | _ => matMul X1Mat X1Mat) := by
      simp only [kX2, X2_3]; rcases a2 with ⟨v, hv⟩; match v with
      | 0 => exact kron3_id.symm | 1 => rfl | 2 => rw [kron3_mul, matId_mul]; rfl | _ + 3 => omega
    have hkZ0 : kZ0 = kron3 (match b0.val with | 0 => matId 3 | 1 => Z1Mat ω | _ => matMul (Z1Mat ω) (Z1Mat ω)) (matId 3) (matId 3) := by
      simp only [kZ0, Z0_3]; rcases b0 with ⟨v, hv⟩; match v with
      | 0 => exact kron3_id.symm | 1 => rfl | 2 => rw [kron3_mul, matId_mul]; rfl | _ + 3 => omega
    have hkZ1 : kZ1 = kron3 (matId 3) (match b1.val with | 0 => matId 3 | 1 => Z1Mat ω | _ => matMul (Z1Mat ω) (Z1Mat ω)) (matId 3) := by
      simp only [kZ1, Z1_3]; rcases b1 with ⟨v, hv⟩; match v with
      | 0 => exact kron3_id.symm | 1 => rfl | 2 => rw [kron3_mul, matId_mul]; rfl | _ + 3 => omega
    have hkZ2 : kZ2 = kron3 (matId 3) (matId 3) (match b2.val with | 0 => matId 3 | 1 => Z1Mat ω | _ => matMul (Z1Mat ω) (Z1Mat ω)) := by
      simp only [kZ2, Z2_3]; rcases b2 with ⟨v, hv⟩; match v with
      | 0 => exact kron3_id.symm | 1 => rfl | 2 => rw [kron3_mul, matId_mul]; rfl | _ + 3 => omega
    rw [hkX0, hkZ0, hkX1, hkZ1, hkX2, hkZ2]
    simp only [kron3_mul, matId_mul, matMul_id, ← h1, weyl3]
  rw [hfac, matConj_mul hU, matConj_mul hU, matConj_mul hU, matConj_mul hU, matConj_mul hU]
  exact hMul _ _ (hMul _ _ (hMul _ _ (hpow _ hX0 a0) (hpow _ hZ0 b0))
                           (hMul _ _ (hpow _ hX1 a1) (hpow _ hZ1 b1)))
                 (hMul _ _ (hpow _ hX2 a2) (hpow _ hZ2 b2))

theorem inC2_3_of_generators {ω : R} (hω : IsPrimCubeRoot ω) {U : Mat R 27} (hU : IsUnitary U)
    (hX0 : IsWeyl3Proj ω (matConj U X0_3)) (hX1 : IsWeyl3Proj ω (matConj U X1_3)) (hX2 : IsWeyl3Proj ω (matConj U X2_3))
    (hZ0 : IsWeyl3Proj ω (matConj U (Z0_3 ω))) (hZ1 : IsWeyl3Proj ω (matConj U (Z1_3 ω))) (hZ2 : IsWeyl3Proj ω (matConj U (Z2_3 ω))) :
    InCH3 ω 1 U := by
  rw [inCH3_succ_iff]
  exact ⟨hU, weyl3_gen_induction hω hU (IsWeyl3Proj ω) (isWeyl3Proj_id ω)
    (fun _ _ => isWeyl3Proj_mul hω) hX0 hX1 hX2 hZ0 hZ1 hZ2⟩

theorem inC3_3_of_generators {ω : R} (hω : IsPrimCubeRoot ω) {U : Mat R 27} (hU : IsUnitary U)
    (hX0 : InCH3 ω 1 (matConj U X0_3)) (hX1 : InCH3 ω 1 (matConj U X1_3)) (hX2 : InCH3 ω 1 (matConj U X2_3))
    (hZ0 : InCH3 ω 1 (matConj U (Z0_3 ω))) (hZ1 : InCH3 ω 1 (matConj U (Z1_3 ω))) (hZ2 : InCH3 ω 1 (matConj U (Z2_3 ω))) :
    InCH3 ω 2 U := by
  rw [inCH3_succ_iff]
  exact ⟨hU, weyl3_gen_induction hω hU (InCH3 ω 1) (inCH3_id hω 1)
    (fun _ _ => inC2_3_mul) hX0 hX1 hX2 hZ0 hZ1 hZ2⟩

theorem kron3_in_C2 {ω : R} (hω : IsPrimCubeRoot ω) {A B C : Mat R 3}
    (hA : InCH1 ω 1 A) (hB : InCH1 ω 1 B) (hC : InCH1 ω 1 C) :
    InCH3 ω 1 (kron3 A B C) := by
  apply inC2_3_of_generators hω (kron3_unitary hA.1 hB.1 hC.1)
  · rw [X0_3, kron3_conj, matConj_id hB.1, matConj_id hC.1]
    exact isWeyl3Proj_kron3 (hA.2 _ (by rw [← weyl1_X1 ω]; exact isWeyl1Proj_weyl1 ..)) (isWeyl1Proj_id ω) (isWeyl1Proj_id ω)
  · rw [X1_3, kron3_conj, matConj_id hA.1, matConj_id hC.1]
    exact isWeyl3Proj_kron3 (isWeyl1Proj_id ω) (hB.2 _ (by rw [← weyl1_X1 ω]; exact isWeyl1Proj_weyl1 ..)) (isWeyl1Proj_id ω)
  · rw [X2_3, kron3_conj, matConj_id hA.1, matConj_id hB.1]
    exact isWeyl3Proj_kron3 (isWeyl1Proj_id ω) (isWeyl1Proj_id ω) (hC.2 _ (by rw [← weyl1_X1 ω]; exact isWeyl1Proj_weyl1 ..))
  · rw [Z0_3, kron3_conj, matConj_id hB.1, matConj_id hC.1]
    exact isWeyl3Proj_kron3 (hA.2 _ (by rw [← weyl1_Z1 ω]; exact isWeyl1Proj_weyl1 ..)) (isWeyl1Proj_id ω) (isWeyl1Proj_id ω)
  · rw [Z1_3, kron3_conj, matConj_id hA.1, matConj_id hC.1]
    exact isWeyl3Proj_kron3 (isWeyl1Proj_id ω) (hB.2 _ (by rw [← weyl1_Z1 ω]; exact isWeyl1Proj_weyl1 ..)) (isWeyl1Proj_id ω)
  · rw [Z2_3, kron3_conj, matConj_id hA.1, matConj_id hB.1]
    exact isWeyl3Proj_kron3 (isWeyl1Proj_id ω) (isWeyl1Proj_id ω) (hC.2 _ (by rw [← weyl1_Z1 ω]; exact isWeyl1Proj_weyl1 ..))

theorem kron3_in_C3 {ω : R} (hω : IsPrimCubeRoot ω) {A B C : Mat R 3}
    (hA : InCH1 ω 2 A) (hB : InCH1 ω 2 B) (hC : InCH1 ω 2 C) :
    InCH3 ω 2 (kron3 A B C) := by
  apply inC3_3_of_generators hω (kron3_unitary hA.1 hB.1 hC.1)
  · rw [X0_3, kron3_conj, matConj_id hB.1, matConj_id hC.1]
    exact kron3_in_C2 hω (hA.2 _ (by rw [← weyl1_X1 ω]; exact isWeyl1Proj_weyl1 ..)) (inCH1_id hω 1) (inCH1_id hω 1)
  · rw [X1_3, kron3_conj, matConj_id hA.1, matConj_id hC.1]
    exact kron3_in_C2 hω (inCH1_id hω 1) (hB.2 _ (by rw [← weyl1_X1 ω]; exact isWeyl1Proj_weyl1 ..)) (inCH1_id hω 1)
  · rw [X2_3, kron3_conj, matConj_id hA.1, matConj_id hB.1]
    exact kron3_in_C2 hω (inCH1_id hω 1) (inCH1_id hω 1) (hC.2 _ (by rw [← weyl1_X1 ω]; exact isWeyl1Proj_weyl1 ..))
  · rw [Z0_3, kron3_conj, matConj_id hB.1, matConj_id hC.1]
    exact kron3_in_C2 hω (hA.2 _ (by rw [← weyl1_Z1 ω]; exact isWeyl1Proj_weyl1 ..)) (inCH1_id hω 1) (inCH1_id hω 1)
  · rw [Z1_3, kron3_conj, matConj_id hA.1, matConj_id hC.1]
    exact kron3_in_C2 hω (inCH1_id hω 1) (hB.2 _ (by rw [← weyl1_Z1 ω]; exact isWeyl1Proj_weyl1 ..)) (inCH1_id hω 1)
  · rw [Z2_3, kron3_conj, matConj_id hA.1, matConj_id hB.1]
    exact kron3_in_C2 hω (inCH1_id hω 1) (inCH1_id hω 1) (hC.2 _ (by rw [← weyl1_Z1 ω]; exact isWeyl1Proj_weyl1 ..))

-- ---- Uniqueness, `inC2_3_dag`, and Clifford invariance ----

private theorem add3_zero (a : Fin 3) : add3 a ⟨0, by decide⟩ = a :=
  Fin.ext (by simp only [add3, Nat.add_zero]; exact Nat.mod_eq_of_lt a.isLt)

private theorem pack3_add3_zero (c : Fin 27) :
    pack3 (add3 (d0 c) ⟨0, by decide⟩) (add3 (d1 c) ⟨0, by decide⟩) (add3 (d2 c) ⟨0, by decide⟩) = c := by
  simp only [add3_zero, pack3_digits]

private theorem add3_zero_left (a : Fin 3) : add3 ⟨0, by decide⟩ a = a :=
  Fin.ext (by simp only [add3, Nat.zero_add]; exact Nat.mod_eq_of_lt a.isLt)

theorem weyl3_unique {ω : R} (hω : IsPrimCubeRoot ω)
    {a0 a1 a2 b0 b1 b2 a0' a1' a2' b0' b1' b2' : Fin 3} {α β : R}
    (hα : IsUnitScalar α)
    (h : matSmul α (weyl3 ω a0 a1 a2 b0 b1 b2) = matSmul β (weyl3 ω a0' a1' a2' b0' b1' b2')) :
    a0 = a0' ∧ a1 = a1' ∧ a2 = a2' ∧ b0 = b0' ∧ b1 = b1' ∧ b2 = b2' := by
  have hα_ne : α ≠ rzero := fun h0 => StarCommRing.one_ne_zero (by rw [← hα, h0, rmul_zero])
  have hc0 := congrFun (congrFun h (pack3 a0 a1 a2)) ⟨0, by decide⟩
  have hd00 : d0 ⟨0, by decide⟩ = ⟨0, by decide⟩ := rfl
  have hd10 : d1 ⟨0, by decide⟩ = ⟨0, by decide⟩ := rfl
  have hd20 : d2 ⟨0, by decide⟩ = ⟨0, by decide⟩ := rfl
  simp only [matSmul, weyl3_entry hω, hd00, hd10, hd20, add3_zero_left,
             Nat.mul_zero, Nat.add_zero, w3Pow_zero, ↓reduceIte] at hc0
  rw [rmul_one] at hc0
  have ha_pack : pack3 a0 a1 a2 = pack3 a0' a1' a2' := by
    by_cases hp : pack3 a0 a1 a2 = pack3 a0' a1' a2'
    · exact hp
    · rw [if_neg hp, rmul_zero] at hc0; exact absurd hc0 hα_ne
  have ha0 : a0 = a0' := by rw [← d0_pack3 a0 a1 a2, ha_pack, d0_pack3]
  have ha1 : a1 = a1' := by rw [← d1_pack3 a0 a1 a2, ha_pack, d1_pack3]
  have ha2 : a2 = a2' := by rw [← d2_pack3 a0 a1 a2, ha_pack, d2_pack3]
  subst ha0; subst ha1; subst ha2; rw [if_pos rfl, rmul_one] at hc0
  have hβ : α = β := hc0; subst hβ
  have hcheck_b : ∀ (c : Fin 27) (b b' : Fin 3),
      (d0 c).val * b0.val + (d1 c).val * b1.val + (d2 c).val * b2.val = b.val →
      (d0 c).val * b0'.val + (d1 c).val * b1'.val + (d2 c).val * b2'.val = b'.val →
      b = b' := by
    intro c b b' hL hR
    let r0 := pack3 (add3 (d0 c) a0) (add3 (d1 c) a1) (add3 (d2 c) a2)
    have hrc := congrFun (congrFun h r0) c
    simp only [matSmul, weyl3_entry hω, r0, ↓reduceIte] at hrc
    have hmul := congrArg (rmul (rstar α)) hrc
    rw [← CommRingTwoCancel.mul_assoc, ← CommRingTwoCancel.mul_assoc, hα,
        CommRingTwoCancel.one_mul, CommRingTwoCancel.one_mul] at hmul
    have hL' : b0.val * (d0 c).val + b1.val * (d1 c).val + b2.val * (d2 c).val = b.val := by
      rw [Nat.mul_comm b0.val, Nat.mul_comm b1.val, Nat.mul_comm b2.val]; exact hL
    have hR' : b0'.val * (d0 c).val + b1'.val * (d1 c).val + b2'.val * (d2 c).val = b'.val := by
      rw [Nat.mul_comm b0'.val, Nat.mul_comm b1'.val, Nat.mul_comm b2'.val]; exact hR
    rw [hL', hR'] at hmul
    by_cases hbe : b = b'
    · exact hbe
    · exfalso
      have hne : b.val % 3 ≠ b'.val % 3 := by
        have := b.isLt; have := b'.isLt; intro hm; exact hbe (Fin.ext (by omega))
      exact w3Pow_ne_of_mod_ne hω hne hmul
  have hb0 : b0 = b0' := hcheck_b ⟨9, by decide⟩ b0 b0' (by simp [d0, d1, d2]) (by simp [d0, d1, d2])
  have hb1 : b1 = b1' := hcheck_b ⟨3, by decide⟩ b1 b1' (by simp [d0, d1, d2]) (by simp [d0, d1, d2])
  have hb2 : b2 = b2' := hcheck_b ⟨1, by decide⟩ b2 b2' (by simp [d0, d1, d2]) (by simp [d0, d1, d2])
  exact ⟨rfl, rfl, rfl, hb0, hb1, hb2⟩

private def pack6 (a0 a1 a2 b0 b1 b2 : Fin 3) : Fin 729 :=
  ⟨243 * a0.val + 81 * a1.val + 27 * a2.val + 9 * b0.val + 3 * b1.val + b2.val,
   by have := a0.isLt; have := a1.isLt; have := a2.isLt; have := b0.isLt; have := b1.isLt; have := b2.isLt; omega⟩

private def w6_a0 (i : Fin 729) : Fin 3 := ⟨i.val / 243, by have := i.isLt; omega⟩
private def w6_a1 (i : Fin 729) : Fin 3 := ⟨(i.val / 81) % 3, Nat.mod_lt _ (by decide)⟩
private def w6_a2 (i : Fin 729) : Fin 3 := ⟨(i.val / 27) % 3, Nat.mod_lt _ (by decide)⟩
private def w6_b0 (i : Fin 729) : Fin 3 := ⟨(i.val / 9) % 3, Nat.mod_lt _ (by decide)⟩
private def w6_b1 (i : Fin 729) : Fin 3 := ⟨(i.val / 3) % 3, Nat.mod_lt _ (by decide)⟩
private def w6_b2 (i : Fin 729) : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

private def weyl3Idx (ω : R) (i : Fin 729) : Mat R 27 :=
  weyl3 ω (w6_a0 i) (w6_a1 i) (w6_a2 i) (w6_b0 i) (w6_b1 i) (w6_b2 i)

private theorem pack6_of (i : Fin 729) :
    pack6 (w6_a0 i) (w6_a1 i) (w6_a2 i) (w6_b0 i) (w6_b1 i) (w6_b2 i) = i :=
  Fin.ext (by simp only [pack6, w6_a0, w6_a1, w6_a2, w6_b0, w6_b1, w6_b2]; have := i.isLt; omega)

private theorem weyl3Idx_pack6 (ω : R) (a0 a1 a2 b0 b1 b2 : Fin 3) :
    weyl3Idx ω (pack6 a0 a1 a2 b0 b1 b2) = weyl3 ω a0 a1 a2 b0 b1 b2 := by
  have ha0 := a0.isLt; have ha1 := a1.isLt; have ha2 := a2.isLt
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt
  simp only [weyl3Idx, pack6, w6_a0, w6_a1, w6_a2, w6_b0, w6_b1, w6_b2]
  congr 1 <;> exact Fin.ext (by simp only; omega)

theorem inC2_3_dag {ω : R} (hω : IsPrimCubeRoot ω) {C : Mat R 27} (hC : InCH3 ω 1 C) :
    InCH3 ω 1 (matDag C) := by
  rw [inCH3_succ_iff]; refine ⟨isUnitary_dag hC.1, ?_⟩
  have hex : ∀ i : Fin 729, ∃ j : Fin 729, ∃ α : R, IsUnitScalar α ∧
      matConj C (weyl3Idx ω i) = matSmul α (weyl3Idx ω j) := by
    intro i
    rcases hC.2 _ (isWeyl3Proj_weyl3 ω (w6_a0 i) (w6_a1 i) (w6_a2 i) (w6_b0 i) (w6_b1 i) (w6_b2 i)) with
      ⟨a0', a1', a2', b0', b1', b2', α, hα, hEq⟩
    exact ⟨pack6 a0' a1' a2' b0' b1' b2', α, hα, by rw [weyl3Idx_pack6]; exact hEq⟩
  let g : Fin 729 → Fin 729 := fun i => Classical.choose (hex i)
  have hg_spec : ∀ i : Fin 729, ∃ α : R, IsUnitScalar α ∧
      matConj C (weyl3Idx ω i) = matSmul α (weyl3Idx ω (g i)) :=
    fun i => Classical.choose_spec (hex i)
  have hg_inj : ∀ i1 i2 : Fin 729, g i1 = g i2 → i1 = i2 := by
    intro i1 i2 hge
    rcases hg_spec i1 with ⟨α1, _, h1⟩; rcases hg_spec i2 with ⟨α2, hα2, h2⟩
    rw [hge] at h1
    have hc1 : weyl3Idx ω i1 = matSmul α1 (matConj (matDag C) (weyl3Idx ω (g i2))) := by
      rw [← matConj_smul_right, ← h1, ← matConj_comp, hC.1.1, matConj_id_left]
    have hc2 : weyl3Idx ω i2 = matSmul α2 (matConj (matDag C) (weyl3Idx ω (g i2))) := by
      rw [← matConj_smul_right, ← h2, ← matConj_comp, hC.1.1, matConj_id_left]
    have heq : matSmul α2 (weyl3Idx ω i1) = matSmul α1 (weyl3Idx ω i2) := by
      rw [hc1, hc2, matSmul_smul, matSmul_smul, CommRingTwoCancel.mul_comm α2 α1]
    have ⟨h0, h1', h2', h3, h4, h5⟩ := weyl3_unique hω hα2 heq
    rw [← pack6_of i1, ← pack6_of i2, h0, h1', h2', h3, h4, h5]
  intro a0 a1 a2 b0 b1 b2
  obtain ⟨i, hi⟩ := fin_surj_of_inj g hg_inj (pack6 a0 a1 a2 b0 b1 b2)
  rcases hg_spec i with ⟨α, hα, hEq⟩
  rw [hi, weyl3Idx_pack6] at hEq
  have hinv : matConj (matDag C) (weyl3 ω a0 a1 a2 b0 b1 b2) = matSmul (rstar α) (weyl3Idx ω i) := by
    have h1 := congrArg (matConj (matDag C)) hEq
    rw [← matConj_comp, hC.1.1, matConj_id_left, matConj_smul_right] at h1
    have h2 := congrArg (matSmul (rstar α)) h1
    rw [matSmul_smul, hα, matSmul_one] at h2; exact h2.symm
  exact ⟨w6_a0 i, w6_a1 i, w6_a2 i, w6_b0 i, w6_b1 i, w6_b2 i, rstar α, isUnitScalar_star hα, hinv⟩

theorem clifford3_mul_left {ω : R} (hω : IsPrimCubeRoot ω) :
    ∀ k {C U : Mat R 27}, InCH3 ω 1 C → InCH3 ω (k + 1) U → InCH3 ω (k + 1) (matMul C U)
  | 0, _, _, hC, hU => inC2_3_mul hC hU
  | k + 1, C, U, hC, hU => by
    refine ⟨isUnitary_mul hC.1 hU.1, fun P hP => ?_⟩
    rw [matConj_comp]
    have hleft := clifford3_mul_left hω k hC (hU.2 P hP)
    change InCH3 ω (k + 1) (matMul (matMul C (matConj U P)) (matDag C))
    refine ⟨isUnitary_mul (inCH3_unitary hω hleft) (isUnitary_dag hC.1), fun Q hQ => ?_⟩
    rw [matConj_comp]; exact hleft.2 _ ((inC2_3_dag hω hC).2 Q hQ)

theorem clifford3_mul_right {ω : R} {k : Nat} {U C : Mat R 27}
    (hU : InCH3 ω (k + 1) U) (hC : InCH3 ω 1 C) : InCH3 ω (k + 1) (matMul U C) :=
  ⟨isUnitary_mul hU.1 hC.1, fun P hP => by rw [matConj_comp]; exact hU.2 _ (hC.2 P hP)⟩

theorem clifford3_mul_left_iff {ω : R} (hω : IsPrimCubeRoot ω) (k : Nat) {C U : Mat R 27}
    (hC : InCH3 ω 1 C) : InCH3 ω (k + 1) (matMul C U) ↔ InCH3 ω (k + 1) U := by
  constructor
  · intro h
    have h2 := clifford3_mul_left hω k (inC2_3_dag hω hC) h
    rwa [← matMul_assoc, hC.1.1, matId_mul] at h2
  · exact clifford3_mul_left hω k hC

theorem clifford3_conj_iff {ω : R} (hω : IsPrimCubeRoot ω) (k : Nat) {C U : Mat R 27}
    (hC : InCH3 ω 1 C) : InCH3 ω (k + 1) (matConj C U) ↔ InCH3 ω (k + 1) U := by
  constructor
  · intro h
    have h1 := clifford3_mul_right (clifford3_mul_left hω k (inC2_3_dag hω hC) h) hC
    change InCH3 ω (k + 1) (matMul (matMul (matDag C) (matMul (matMul C U) (matDag C))) C) at h1
    rw [← matMul_assoc (matDag C), ← matMul_assoc (matDag C), hC.1.1, matId_mul,
        matMul_assoc, hC.1.1, matMul_id] at h1
    exact h1
  · intro h
    exact clifford3_mul_right (clifford3_mul_left hω k hC h) (inC2_3_dag hω hC)

-- ---- Ring-homomorphism preservation (`InCH3` over `DZ9` <-> over ANY injective extension `S`) ----

theorem isWeyl3Proj_iff_comm_gens {ω : R} (hω : IsPrimCubeRoot ω) {U : Mat R 27} (hU : IsUnitary U) :
    IsWeyl3Proj ω U ↔
      (∃ r : Fin 3, matConj U X0_3 = matSmul (w3Pow ω r.val) X0_3) ∧
      (∃ r : Fin 3, matConj U X1_3 = matSmul (w3Pow ω r.val) X1_3) ∧
      (∃ r : Fin 3, matConj U X2_3 = matSmul (w3Pow ω r.val) X2_3) ∧
      (∃ r : Fin 3, matConj U (Z0_3 ω) = matSmul (w3Pow ω r.val) (Z0_3 ω)) ∧
      (∃ r : Fin 3, matConj U (Z1_3 ω) = matSmul (w3Pow ω r.val) (Z1_3 ω)) ∧
      (∃ r : Fin 3, matConj U (Z2_3 ω) = matSmul (w3Pow ω r.val) (Z2_3 ω)) := by
  have hcomm_weyl : ∀ (a0 a1 a2 b0 b1 b2 a0' a1' a2' b0' b1' b2' : Fin 3),
      matConj (weyl3 ω a0 a1 a2 b0 b1 b2) (weyl3 ω a0' a1' a2' b0' b1' b2') =
      matSmul (w3Pow ω (b0.val * a0'.val + b1.val * a1'.val + b2.val * a2'.val +
                        2 * (b0'.val * a0.val + b1'.val * a1.val + b2'.val * a2.val)))
              (weyl3 ω a0' a1' a2' b0' b1' b2') := by
    intro a0 a1 a2 b0 b1 b2 a0' a1' a2' b0' b1' b2'
    rw [matConj_eq_iff_mul_eq (weyl3_unitary hω a0 a1 a2 b0 b1 b2)]
    rw [weyl3_mul hω, matSmul_mul, weyl3_mul hω, matSmul_smul, w3Pow_add hω]
    have hadd_c : ∀ x y : Fin 3, add3 x y = add3 y x := fun x y => Fin.ext (by simp only [add3, Nat.add_comm])
    rw [hadd_c a0' a0, hadd_c a1' a1, hadd_c a2' a2, hadd_c b0' b0, hadd_c b1' b1, hadd_c b2' b2]
    congr 1; simp only [w3Pow]
    have hm : (b0.val * a0'.val + b1.val * a1'.val + b2.val * a2'.val) % 3 =
              ((b0.val * a0'.val + b1.val * a1'.val + b2.val * a2'.val +
                2 * (b0'.val * a0.val + b1'.val * a1.val + b2'.val * a2.val)) +
               (b0'.val * a0.val + b1'.val * a1.val + b2'.val * a2.val)) % 3 := by omega
    rw [hm]
  constructor
  · intro ⟨a0, a1, a2, b0, b1, b2, α, hα, hEq⟩
    subst hEq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨b0, ?_⟩; rw [matConj_smul_left hα, ← weyl3_X0 ω, hcomm_weyl]
      congr 1; simp only [w3Pow]; congr 1; have := b0.isLt; omega
    · refine ⟨b1, ?_⟩; rw [matConj_smul_left hα, ← weyl3_X1 ω, hcomm_weyl]
      congr 1; simp only [w3Pow]; congr 1; have := b1.isLt; omega
    · refine ⟨b2, ?_⟩; rw [matConj_smul_left hα, ← weyl3_X2 ω, hcomm_weyl]
      congr 1; simp only [w3Pow]; congr 1; have := b2.isLt; omega
    · refine ⟨neg3 a0, ?_⟩; rw [matConj_smul_left hα, ← weyl3_Z0 ω, hcomm_weyl]
      congr 1; simp only [w3Pow, neg3]; congr 1; have := a0.isLt; omega
    · refine ⟨neg3 a1, ?_⟩; rw [matConj_smul_left hα, ← weyl3_Z1 ω, hcomm_weyl]
      congr 1; simp only [w3Pow, neg3]; congr 1; have := a1.isLt; omega
    · refine ⟨neg3 a2, ?_⟩; rw [matConj_smul_left hα, ← weyl3_Z2 ω, hcomm_weyl]
      congr 1; simp only [w3Pow, neg3]; congr 1; have := a2.isLt; omega
  · intro ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩, ⟨b2, hb2⟩, ⟨r0, hr0⟩, ⟨r1, hr1⟩, ⟨r2, hr2⟩⟩
    let a0 := neg3 r0; let a1 := neg3 r1; let a2 := neg3 r2
    let P := weyl3 ω a0 a1 a2 b0 b1 b2
    let W := matMul (matDag P) U
    have hP_u : IsUnitary P := weyl3_unitary hω a0 a1 a2 b0 b1 b2
    have hW_u : IsUnitary W := isUnitary_mul (isUnitary_dag hP_u) hU
    have hcomm_from : ∀ (G : Mat R 27) (k : Nat),
        matConj U G = matSmul (w3Pow ω k) G → matConj P G = matSmul (w3Pow ω k) G →
        matMul W G = matMul G W := by
      intro G k hUG hPG
      rw [← matConj_eq_iff_mul_eq hW_u]
      change matConj (matMul (matDag P) U) G = G
      rw [matConj_comp, hUG, matConj_smul_right]
      have h1 := congrArg (matConj (matDag P)) hPG
      rw [← matConj_comp, hP_u.1, matConj_id_left, matConj_smul_right] at h1
      exact h1.symm
    have hWZ0 : matMul W (Z0_3 ω) = matMul (Z0_3 ω) W := hcomm_from (Z0_3 ω) r0.val hr0 (by
      rw [← weyl3_Z0 ω, hcomm_weyl]; congr 1; simp only [w3Pow, a0, neg3]; congr 1; have := r0.isLt; omega)
    have hWZ1 : matMul W (Z1_3 ω) = matMul (Z1_3 ω) W := hcomm_from (Z1_3 ω) r1.val hr1 (by
      rw [← weyl3_Z1 ω, hcomm_weyl]; congr 1; simp only [w3Pow, a1, neg3]; congr 1; have := r1.isLt; omega)
    have hWZ2 : matMul W (Z2_3 ω) = matMul (Z2_3 ω) W := hcomm_from (Z2_3 ω) r2.val hr2 (by
      rw [← weyl3_Z2 ω, hcomm_weyl]; congr 1; simp only [w3Pow, a2, neg3]; congr 1; have := r2.isLt; omega)
    have hWX0 : matMul W X0_3 = matMul X0_3 W := hcomm_from X0_3 b0.val hb0 (by
      rw [← weyl3_X0 ω, hcomm_weyl]; congr 1; simp only [w3Pow]; congr 1; have := b0.isLt; omega)
    have hWX1 : matMul W X1_3 = matMul X1_3 W := hcomm_from X1_3 b1.val hb1 (by
      rw [← weyl3_X1 ω, hcomm_weyl]; congr 1; simp only [w3Pow]; congr 1; have := b1.isLt; omega)
    have hWX2 : matMul W X2_3 = matMul X2_3 W := hcomm_from X2_3 b2.val hb2 (by
      rw [← weyl3_X2 ω, hcomm_weyl]; congr 1; simp only [w3Pow]; congr 1; have := b2.isLt; omega)
    have hdiag_from : ∀ (d : Fin 27 → Fin 3),
        matMul W (diagMat (fun i => w3Pow ω (d i).val)) = matMul (diagMat (fun i => w3Pow ω (d i).val)) W →
        ∀ i j, d i ≠ d j → W i j = rzero := by
      intro d hcomm i j hne
      have hij := congrFun (congrFun hcomm i) j
      simp only [matMul, diagMat, monomialMat, id] at hij
      rw [sumFin_single j, sumFin_single i] at hij
      · rw [if_pos rfl, if_pos rfl] at hij
        have hsub : rmul (rsub (w3Pow ω (d j).val) (w3Pow ω (d i).val)) (W i j) = rzero := by
          rw [rsub, right_distrib, rneg_mul, CommRingTwoCancel.mul_comm (w3Pow ω (d j).val) (W i j),
              hij, radd_right_neg]
        have hmod : (d j).val % 3 ≠ (d i).val % 3 := by
          have := (d i).isLt; have := (d j).isLt; intro hm; exact hne (Fin.ext (by omega))
        exact w3Pow_sub_cancel hω hmod hsub
      · intro k hk; rw [if_neg (Ne.symm hk), rzero_mul]
      · intro k hk; rw [if_neg hk, rmul_zero]
    have hZ0_eq : Z0_3 ω = diagMat (fun i => w3Pow ω (d0 i).val) := by
      apply matExt; intro r c; rw [← weyl3_Z0 ω, weyl3_entry hω]; simp only [diagMat, monomialMat, id, pack3_add3_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    have hZ1_eq : Z1_3 ω = diagMat (fun i => w3Pow ω (d1 i).val) := by
      apply matExt; intro r c; rw [← weyl3_Z1 ω, weyl3_entry hω]; simp only [diagMat, monomialMat, id, pack3_add3_zero, Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    have hZ2_eq : Z2_3 ω = diagMat (fun i => w3Pow ω (d2 i).val) := by
      apply matExt; intro r c; rw [← weyl3_Z2 ω, weyl3_entry hω]; simp only [diagMat, monomialMat, id, pack3_add3_zero, Nat.one_mul, Nat.zero_mul, Nat.zero_add]
    have hW_diag : ∀ i j : Fin 27, i ≠ j → W i j = rzero := by
      intro i j hij
      by_cases h0 : d0 i = d0 j
      · by_cases h1 : d1 i = d1 j
        · have h2 : d2 i ≠ d2 j := fun heq => hij (by rw [← pack3_digits i, ← pack3_digits j, h0, h1, heq])
          exact hdiag_from d2 (by rw [← hZ2_eq]; exact hWZ2) i j h2
        · exact hdiag_from d1 (by rw [← hZ1_eq]; exact hWZ1) i j h1
      · exact hdiag_from d0 (by rw [← hZ0_eq]; exact hWZ0) i j h0
    have hshift_eq : ∀ (perm inv : Fin 27 → Fin 27),
        (∀ i, inv (perm i) = i) → (∀ i, perm (inv i) = i) →
        matMul W (monomialMat perm (fun _ => rone)) = matMul (monomialMat perm (fun _ => rone)) W →
        ∀ i : Fin 27, W (perm i) (perm i) = W i i := by
      intro perm inv hL hR hcomm i
      have hpi := congrFun (congrFun hcomm (perm i)) i
      simp only [matMul, monomialMat] at hpi
      rw [sumFin_single (perm i), sumFin_single i] at hpi
      · rw [if_pos rfl, rmul_one, CommRingTwoCancel.one_mul] at hpi; exact hpi
      · intro k hk; rw [if_neg (fun heq => hk (by rw [← hL i, ← hL k, heq])), rzero_mul]
      · intro k hk; rw [if_neg hk, rmul_zero]
    have hX0_mon : X0_3 = (monomialMat (fun c => pack3 (add3 (d0 c) ⟨1, by decide⟩) (d1 c) (d2 c)) (fun _ => rone) : Mat R 27) := by
      apply matExt; intro r c; rw [← weyl3_X0 ω, weyl3_entry hω]; simp only [monomialMat, Nat.zero_mul, Nat.add_zero, w3Pow_zero]
      have hd1 : add3 (d1 c) ⟨0, by decide⟩ = d1 c := Fin.ext (by simp only [add3, Nat.add_zero]; exact Nat.mod_eq_of_lt (d1 c).isLt)
      have hd2 : add3 (d2 c) ⟨0, by decide⟩ = d2 c := Fin.ext (by simp only [add3, Nat.add_zero]; exact Nat.mod_eq_of_lt (d2 c).isLt)
      rw [hd1, hd2]
    have hX1_mon : X1_3 = (monomialMat (fun c => pack3 (d0 c) (add3 (d1 c) ⟨1, by decide⟩) (d2 c)) (fun _ => rone) : Mat R 27) := by
      apply matExt; intro r c; rw [← weyl3_X1 ω, weyl3_entry hω]; simp only [monomialMat, Nat.zero_mul, Nat.add_zero, w3Pow_zero]
      have hd0 : add3 (d0 c) ⟨0, by decide⟩ = d0 c := Fin.ext (by simp only [add3, Nat.add_zero]; exact Nat.mod_eq_of_lt (d0 c).isLt)
      have hd2 : add3 (d2 c) ⟨0, by decide⟩ = d2 c := Fin.ext (by simp only [add3, Nat.add_zero]; exact Nat.mod_eq_of_lt (d2 c).isLt)
      rw [hd0, hd2]
    have hX2_mon : X2_3 = (monomialMat (fun c => pack3 (d0 c) (d1 c) (add3 (d2 c) ⟨1, by decide⟩)) (fun _ => rone) : Mat R 27) := by
      apply matExt; intro r c; rw [← weyl3_X2 ω, weyl3_entry hω]; simp only [monomialMat, Nat.zero_mul, Nat.add_zero, w3Pow_zero]
      have hd0 : add3 (d0 c) ⟨0, by decide⟩ = d0 c := Fin.ext (by simp only [add3, Nat.add_zero]; exact Nat.mod_eq_of_lt (d0 c).isLt)
      have hd1 : add3 (d1 c) ⟨0, by decide⟩ = d1 c := Fin.ext (by simp only [add3, Nat.add_zero]; exact Nat.mod_eq_of_lt (d1 c).isLt)
      rw [hd0, hd1]
    have hs0 : ∀ i, W (pack3 (add3 (d0 i) ⟨1, by decide⟩) (d1 i) (d2 i)) (pack3 (add3 (d0 i) ⟨1, by decide⟩) (d1 i) (d2 i)) = W i i :=
      hshift_eq _ (fun c => pack3 (add3 (d0 c) ⟨2, by decide⟩) (d1 c) (d2 c))
        (fun i => by rw [← pack3_digits i]; simp only [d0_pack3, d1_pack3, d2_pack3]; congr 1; exact Fin.ext (by simp [add3]; have := (d0 i).isLt; omega))
        (fun i => by rw [← pack3_digits i]; simp only [d0_pack3, d1_pack3, d2_pack3]; congr 1; exact Fin.ext (by simp [add3]; have := (d0 i).isLt; omega))
        (by rw [← hX0_mon]; exact hWX0)
    have hs1 : ∀ i, W (pack3 (d0 i) (add3 (d1 i) ⟨1, by decide⟩) (d2 i)) (pack3 (d0 i) (add3 (d1 i) ⟨1, by decide⟩) (d2 i)) = W i i :=
      hshift_eq _ (fun c => pack3 (d0 c) (add3 (d1 c) ⟨2, by decide⟩) (d2 c))
        (fun i => by rw [← pack3_digits i]; simp only [d0_pack3, d1_pack3, d2_pack3]; congr 1; exact Fin.ext (by simp [add3]; have := (d1 i).isLt; omega))
        (fun i => by rw [← pack3_digits i]; simp only [d0_pack3, d1_pack3, d2_pack3]; congr 1; exact Fin.ext (by simp [add3]; have := (d1 i).isLt; omega))
        (by rw [← hX1_mon]; exact hWX1)
    have hs2 : ∀ i, W (pack3 (d0 i) (d1 i) (add3 (d2 i) ⟨1, by decide⟩)) (pack3 (d0 i) (d1 i) (add3 (d2 i) ⟨1, by decide⟩)) = W i i :=
      hshift_eq _ (fun c => pack3 (d0 c) (d1 c) (add3 (d2 c) ⟨2, by decide⟩))
        (fun i => by rw [← pack3_digits i]; simp only [d0_pack3, d1_pack3, d2_pack3]; congr 1; exact Fin.ext (by simp [add3]; have := (d2 i).isLt; omega))
        (fun i => by rw [← pack3_digits i]; simp only [d0_pack3, d1_pack3, d2_pack3]; congr 1; exact Fin.ext (by simp [add3]; have := (d2 i).isLt; omega))
        (by rw [← hX2_mon]; exact hWX2)
    have hstep0 : ∀ x0 x1 x2 : Fin 3, W (pack3 x0 x1 x2) (pack3 x0 x1 x2) = W (pack3 ⟨0, by decide⟩ x1 x2) (pack3 ⟨0, by decide⟩ x1 x2) := by
      intro ⟨v, hv⟩ x1 x2; match v with
      | 0 => rfl
      | 1 => simpa [d0_pack3, d1_pack3, d2_pack3, add3] using hs0 (pack3 ⟨0, by decide⟩ x1 x2)
      | 2 =>
        have h1 := hs0 (pack3 ⟨1, by decide⟩ x1 x2); have h2 := hs0 (pack3 ⟨0, by decide⟩ x1 x2)
        simp only [d0_pack3, d1_pack3, d2_pack3, add3] at h1 h2; exact h1.trans h2
      | _ + 3 => omega
    have hstep1 : ∀ x1 x2 : Fin 3, W (pack3 ⟨0, by decide⟩ x1 x2) (pack3 ⟨0, by decide⟩ x1 x2) = W (pack3 ⟨0, by decide⟩ ⟨0, by decide⟩ x2) (pack3 ⟨0, by decide⟩ ⟨0, by decide⟩ x2) := by
      intro ⟨v, hv⟩ x2; match v with
      | 0 => rfl
      | 1 => simpa [d0_pack3, d1_pack3, d2_pack3, add3] using hs1 (pack3 ⟨0, by decide⟩ ⟨0, by decide⟩ x2)
      | 2 =>
        have h1 := hs1 (pack3 ⟨0, by decide⟩ ⟨1, by decide⟩ x2); have h2 := hs1 (pack3 ⟨0, by decide⟩ ⟨0, by decide⟩ x2)
        simp only [d0_pack3, d1_pack3, d2_pack3, add3] at h1 h2; exact h1.trans h2
      | _ + 3 => omega
    have hstep2 : ∀ x2 : Fin 3, W (pack3 ⟨0, by decide⟩ ⟨0, by decide⟩ x2) (pack3 ⟨0, by decide⟩ ⟨0, by decide⟩ x2) = W ⟨0, by decide⟩ ⟨0, by decide⟩ := by
      have hp0 : pack3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ := rfl
      intro ⟨v, hv⟩; match v with
      | 0 => exact congrFun (congrArg W hp0) _ ▸ rfl
      | 1 =>
        have h := hs2 (pack3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
        simp only [add3, hp0] at h; exact h
      | 2 =>
        have h1 := hs2 (pack3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)
        have h2 := hs2 (pack3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
        simp only [d0_pack3, d1_pack3, d2_pack3, add3, hp0] at h1 h2; exact h1.trans h2
      | _ + 3 => omega
    have hW_const : ∀ i : Fin 27, W i i = W ⟨0, by decide⟩ ⟨0, by decide⟩ := fun i => by
      rw [← pack3_digits i, hstep0, hstep1, hstep2]
    let α : R := W ⟨0, by decide⟩ ⟨0, by decide⟩
    have hW_eq : W = matSmul α (matId 27) := by
      apply matExt; intro r c; simp only [matSmul, matId]
      by_cases hrc : r = c
      · subst hrc; simp [rmul_one, hW_const r, α]
      · simp [hrc, rmul_zero, hW_diag r c hrc]
    have hα : IsUnitScalar α := by
      have h00 := congrFun (congrFun hW_u.1 ⟨0, by decide⟩) ⟨0, by decide⟩
      rw [hW_eq, matDag_smul, matDag_id, matSmul_mul, matMul_smul, matId_mul, matSmul_smul] at h00
      simp only [matSmul, matId, ↓reduceIte, rmul_one] at h00; exact h00
    have hU_eq : U = matSmul α P := by
      have h1 : matMul P W = U := by
        change matMul P (matMul (matDag P) U) = U; rw [← matMul_assoc, hP_u.2, matId_mul]
      rw [← h1, hW_eq, matMul_smul, matMul_id]
    exact ⟨a0, a1, a2, b0, b1, b2, α, hα, hU_eq⟩

theorem inCH3_iff_of_starRingHom_injective {S : Type v} [StarCommRing S]
    (f : StarRingHom R S) (hf : ∀ a b, f.toFun a = f.toFun b → a = b)
    {ω : R} (hω : IsPrimCubeRoot ω) :
    ∀ k (U : Mat R 27), InCH3 (f.toFun ω) k (mapMat f U) ↔ InCH3 ω k U
  | 0, U => by
    change IsWeyl3Proj (f.toFun ω) (mapMat f U) ↔ IsWeyl3Proj ω U
    have hωS : IsPrimCubeRoot (f.toFun ω) := hω.map f hf
    constructor
    · intro h
      have hU_S := isWeyl3Proj_unitary hωS h
      have hU_R := (isUnitary_mapMat_iff f hf U).mp hU_S
      rw [isWeyl3Proj_iff_comm_gens hω hU_R]
      have hgens := (isWeyl3Proj_iff_comm_gens hωS hU_S).mp h
      have hpull : ∀ (G : Mat R 27) (r : Fin 3),
          matConj (mapMat f U) (mapMat f G) = matSmul (w3Pow (f.toFun ω) r.val) (mapMat f G) →
          matConj U G = matSmul (w3Pow ω r.val) G := fun G r hEq => by
        rw [← mapMat_conj, ← map_w3Pow f ω r.val, ← mapMat_smul] at hEq
        exact mapMat_injective f hf hEq
      have hmapX0 : mapMat f (X0_3 : Mat R 27) = X0_3 := by
        rw [← weyl3_X0 ω, mapMat_weyl3, weyl3_X0]
      have hmapX1 : mapMat f (X1_3 : Mat R 27) = X1_3 := by
        rw [← weyl3_X1 ω, mapMat_weyl3, weyl3_X1]
      have hmapX2 : mapMat f (X2_3 : Mat R 27) = X2_3 := by
        rw [← weyl3_X2 ω, mapMat_weyl3, weyl3_X2]
      have hmapZ0 : mapMat f (Z0_3 ω) = Z0_3 (f.toFun ω) := by
        rw [← weyl3_Z0 ω, mapMat_weyl3, weyl3_Z0]
      have hmapZ1 : mapMat f (Z1_3 ω) = Z1_3 (f.toFun ω) := by
        rw [← weyl3_Z1 ω, mapMat_weyl3, weyl3_Z1]
      have hmapZ2 : mapMat f (Z2_3 ω) = Z2_3 (f.toFun ω) := by
        rw [← weyl3_Z2 ω, mapMat_weyl3, weyl3_Z2]
      rcases hgens with ⟨⟨r0, hr0⟩, ⟨r1, hr1⟩, ⟨r2, hr2⟩, ⟨s0, hs0⟩, ⟨s1, hs1⟩, ⟨s2, hs2⟩⟩
      have hx0 : matConj U X0_3 = matSmul (w3Pow ω r0.val) X0_3 := hpull X0_3 r0 (by rw [hmapX0]; exact hr0)
      have hx1 : matConj U X1_3 = matSmul (w3Pow ω r1.val) X1_3 := hpull X1_3 r1 (by rw [hmapX1]; exact hr1)
      have hx2 : matConj U X2_3 = matSmul (w3Pow ω r2.val) X2_3 := hpull X2_3 r2 (by rw [hmapX2]; exact hr2)
      have hz0 : matConj U (Z0_3 ω) = matSmul (w3Pow ω s0.val) (Z0_3 ω) := hpull (Z0_3 ω) s0 (by rw [hmapZ0]; exact hs0)
      have hz1 : matConj U (Z1_3 ω) = matSmul (w3Pow ω s1.val) (Z1_3 ω) := hpull (Z1_3 ω) s1 (by rw [hmapZ1]; exact hs1)
      have hz2 : matConj U (Z2_3 ω) = matSmul (w3Pow ω s2.val) (Z2_3 ω) := hpull (Z2_3 ω) s2 (by rw [hmapZ2]; exact hs2)
      exact ⟨⟨r0, hx0⟩, ⟨r1, hx1⟩, ⟨r2, hx2⟩, ⟨s0, hz0⟩, ⟨s1, hz1⟩, ⟨s2, hz2⟩⟩
    · intro ⟨a0, a1, a2, b0, b1, b2, α, hα, hU⟩
      exact ⟨a0, a1, a2, b0, b1, b2, f.toFun α,
             by simp only [IsUnitScalar]; rw [← f.map_star, ← f.map_mul, hα, f.map_one],
             by rw [hU, mapMat_smul, mapMat_weyl3]⟩
  | k + 1, U => by
    rw [inCH3_succ_iff, inCH3_succ_iff, isUnitary_mapMat_iff f hf U]
    constructor
    · intro ⟨hU, h⟩; refine ⟨hU, fun a0 a1 a2 b0 b1 b2 => ?_⟩
      have hw := h a0 a1 a2 b0 b1 b2; rw [← mapMat_weyl3 f ω, ← mapMat_conj] at hw
      exact (inCH3_iff_of_starRingHom_injective f hf hω k _).mp hw
    · intro ⟨hU, h⟩; refine ⟨hU, fun a0 a1 a2 b0 b1 b2 => ?_⟩
      rw [← mapMat_weyl3 f ω, ← mapMat_conj]
      exact (inCH3_iff_of_starRingHom_injective f hf hω k _).mpr (h a0 a1 a2 b0 b1 b2)

-- ---- Non-membership witnesses for `IsWeyl3Proj` ----

theorem not_isWeyl3Proj_of_two_nonzero_row0 {ω : R} (hω : IsPrimCubeRoot ω) {U : Mat R 27}
    (c1 c2 : Fin 27) (hne : c1 ≠ c2)
    (h1 : U ⟨0, by decide⟩ c1 ≠ rzero) (h2 : U ⟨0, by decide⟩ c2 ≠ rzero) :
    ¬ IsWeyl3Proj ω U := by
  intro ⟨a0, a1, a2, b0, b1, b2, α, _, hEq⟩
  rw [hEq] at h1 h2
  simp only [matSmul, weyl3_entry hω] at h1 h2
  have hc1 : (⟨0, by decide⟩ : Fin 27) = pack3 (add3 (d0 c1) a0) (add3 (d1 c1) a1) (add3 (d2 c1) a2) := by
    by_cases h : (⟨0, by decide⟩ : Fin 27) = pack3 (add3 (d0 c1) a0) (add3 (d1 c1) a1) (add3 (d2 c1) a2)
    · exact h
    · rw [if_neg h, rmul_zero] at h1; exact absurd rfl h1
  have hc2 : (⟨0, by decide⟩ : Fin 27) = pack3 (add3 (d0 c2) a0) (add3 (d1 c2) a1) (add3 (d2 c2) a2) := by
    by_cases h : (⟨0, by decide⟩ : Fin 27) = pack3 (add3 (d0 c2) a0) (add3 (d1 c2) a1) (add3 (d2 c2) a2)
    · exact h
    · rw [if_neg h, rmul_zero] at h2; exact absurd rfl h2
  have hadd_inj : ∀ x y a : Fin 3, add3 x a = add3 y a → x = y := fun x y a heq => by
    have hv := congrArg Fin.val heq; simp only [add3] at hv
    have := x.isLt; have := y.isLt; have := a.isLt; exact Fin.ext (by omega)
  have hpack_eq := hc1.symm.trans hc2
  have hd0 : d0 c1 = d0 c2 := hadd_inj _ _ a0 (by rw [← d0_pack3 (add3 (d0 c1) a0) _ _, hpack_eq, d0_pack3])
  have hd1 : d1 c1 = d1 c2 := hadd_inj _ _ a1 (by rw [← d1_pack3 _ (add3 (d1 c1) a1) _, hpack_eq, d1_pack3])
  have hd2 : d2 c1 = d2 c2 := hadd_inj _ _ a2 (by rw [← d2_pack3 _ _ (add3 (d2 c1) a2), hpack_eq, d2_pack3])
  exact hne (by rw [← pack3_digits c1, ← pack3_digits c2, hd0, hd1, hd2])

theorem not_isWeyl3Proj_of_phase_cross_ratio {ω : R} (hω : IsPrimCubeRoot ω) {U : Mat R 27}
    (r0 r1 r9 r10 : Fin 27)
    (h0 : U r0 ⟨0, by decide⟩ ≠ rzero) (h1 : U r1 ⟨1, by decide⟩ ≠ rzero)
    (h9 : U r9 ⟨9, by decide⟩ ≠ rzero) (h10 : U r10 ⟨10, by decide⟩ ≠ rzero)
    (hne : rmul (U r0 ⟨0, by decide⟩) (U r10 ⟨10, by decide⟩) ≠
           rmul (U r9 ⟨9, by decide⟩) (U r1 ⟨1, by decide⟩)) :
    ¬ IsWeyl3Proj ω U := by
  intro ⟨a0, a1, a2, b0, b1, b2, α, _, hEq⟩
  have hval : ∀ (r c : Fin 27), U r c ≠ rzero →
      U r c = rmul α (w3Pow ω (b0.val * (d0 c).val + b1.val * (d1 c).val + b2.val * (d2 c).val)) := by
    intro r c hnz; rw [hEq] at hnz ⊢; simp only [matSmul, weyl3_entry hω] at hnz ⊢
    by_cases hp : r = pack3 (add3 (d0 c) a0) (add3 (d1 c) a1) (add3 (d2 c) a2)
    · rw [if_pos hp]
    · rw [if_neg hp, rmul_zero] at hnz; exact absurd rfl hnz
  have e0 := hval r0 ⟨0, by decide⟩ h0
  have e1 := hval r1 ⟨1, by decide⟩ h1
  have e9 := hval r9 ⟨9, by decide⟩ h9
  have e10 := hval r10 ⟨10, by decide⟩ h10
  simp only [d0, d1, d2] at e0 e1 e9 e10
  apply hne; rw [e0, e1, e9, e10]
  have hm : ∀ x y z w : R, rmul (rmul x y) (rmul z w) = rmul (rmul x z) (rmul y w) := fun x y z w => by
    rw [CommRingTwoCancel.mul_assoc, ← CommRingTwoCancel.mul_assoc y z w,
        CommRingTwoCancel.mul_comm y z, CommRingTwoCancel.mul_assoc z y w, ← CommRingTwoCancel.mul_assoc]
  conv => lhs; rw [hm]
  conv => rhs; rw [hm]
  rw [w3Pow_add hω, w3Pow_add hω]
  congr 1; simp only [w3Pow]; congr 1; omega

theorem not_isWeyl3Proj_of_phase_quad_q2 {ω : R} (hω : IsPrimCubeRoot ω) {U : Mat R 27}
    (r0 r1 r2 : Fin 27)
    (h0 : U r0 ⟨0, by decide⟩ ≠ rzero) (h1 : U r1 ⟨1, by decide⟩ ≠ rzero)
    (h2 : U r2 ⟨2, by decide⟩ ≠ rzero)
    (hne : rmul (U r0 ⟨0, by decide⟩) (U r2 ⟨2, by decide⟩) ≠
           rmul (U r1 ⟨1, by decide⟩) (U r1 ⟨1, by decide⟩)) :
    ¬ IsWeyl3Proj ω U := by
  intro ⟨a0, a1, a2, b0, b1, b2, α, _, hEq⟩
  have hval : ∀ (r c : Fin 27), U r c ≠ rzero →
      U r c = rmul α (w3Pow ω (b0.val * (d0 c).val + b1.val * (d1 c).val + b2.val * (d2 c).val)) := by
    intro r c hnz; rw [hEq] at hnz ⊢; simp only [matSmul, weyl3_entry hω] at hnz ⊢
    by_cases hp : r = pack3 (add3 (d0 c) a0) (add3 (d1 c) a1) (add3 (d2 c) a2)
    · rw [if_pos hp]
    · rw [if_neg hp, rmul_zero] at hnz; exact absurd rfl hnz
  have e0 := hval r0 ⟨0, by decide⟩ h0
  have e1 := hval r1 ⟨1, by decide⟩ h1
  have e2 := hval r2 ⟨2, by decide⟩ h2
  simp only [d0, d1, d2] at e0 e1 e2
  apply hne; rw [e0, e1, e2]
  have hm : ∀ x y z w : R, rmul (rmul x y) (rmul z w) = rmul (rmul x z) (rmul y w) := fun x y z w => by
    rw [CommRingTwoCancel.mul_assoc, ← CommRingTwoCancel.mul_assoc y z w,
        CommRingTwoCancel.mul_comm y z, CommRingTwoCancel.mul_assoc z y w, ← CommRingTwoCancel.mul_assoc]
  conv => lhs; rw [hm]
  conv => rhs; rw [hm]
  rw [w3Pow_add hω, w3Pow_add hω]
  congr 1; simp only [w3Pow]; congr 1; omega

-- ---- Universal Diagonal Polynomial Closure (`diagPoly3_in_C2`, `diagPoly3_in_C3`) ----

def diagPoly3 (ω : R) (f : Fin 3 → Fin 3 → Fin 3 → Nat) : Mat R 27 :=
  diagMat (fun i => w3Pow ω (f (d0 i) (d1 i) (d2 i)))

theorem diagPoly3_unitary {ω : R} (hω : IsPrimCubeRoot ω) (f : Fin 3 → Fin 3 → Fin 3 → Nat) :
    IsUnitary (diagPoly3 ω f) :=
  diagMat_unitary _ (fun _ => w3Pow_unit hω _)

theorem diagPoly3_affine_in_Weyl {ω : R} (hω : IsPrimCubeRoot ω) (f : Fin 3 → Fin 3 → Fin 3 → Nat)
    (c : Nat) (b0 b1 b2 : Fin 3)
    (haff : ∀ x0 x1 x2 : Fin 3, f x0 x1 x2 % 3 = (c + b0.val * x0.val + b1.val * x1.val + b2.val * x2.val) % 3) :
    IsWeyl3Proj ω (diagPoly3 ω f) := by
  refine ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, b0, b1, b2, w3Pow ω c, w3Pow_unit hω c, ?_⟩
  apply matExt; intro r k; simp only [diagPoly3, diagMat, monomialMat, id, matSmul, weyl3_entry hω, pack3_add3_zero]
  by_cases h : r = k
  · simp only [h, ↓reduceIte]; rw [w3Pow_add hω]; simp only [w3Pow, haff (d0 k) (d1 k) (d2 k)]
    congr 1; omega
  · simp only [h, ↓reduceIte, rmul_zero]

theorem diagPoly3_conj_Z0 {ω : R} (hω : IsPrimCubeRoot ω) (f : Fin 3 → Fin 3 → Fin 3 → Nat) :
    matConj (diagPoly3 ω f) (Z0_3 ω) = Z0_3 ω := by
  have hZ : Z0_3 ω = diagMat (fun i => w3Pow ω (d0 i).val) := by
    apply matExt; intro r c; rw [← weyl3_Z0 ω, weyl3_entry hω]; simp only [diagMat, monomialMat, id, pack3_add3_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rw [matConj_eq_iff_mul_eq (diagPoly3_unitary hω f), diagPoly3, hZ, diagMat_comm]

theorem diagPoly3_conj_Z1 {ω : R} (hω : IsPrimCubeRoot ω) (f : Fin 3 → Fin 3 → Fin 3 → Nat) :
    matConj (diagPoly3 ω f) (Z1_3 ω) = Z1_3 ω := by
  have hZ : Z1_3 ω = diagMat (fun i => w3Pow ω (d1 i).val) := by
    apply matExt; intro r c; rw [← weyl3_Z1 ω, weyl3_entry hω]; simp only [diagMat, monomialMat, id, pack3_add3_zero, Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  rw [matConj_eq_iff_mul_eq (diagPoly3_unitary hω f), diagPoly3, hZ, diagMat_comm]

theorem diagPoly3_conj_Z2 {ω : R} (hω : IsPrimCubeRoot ω) (f : Fin 3 → Fin 3 → Fin 3 → Nat) :
    matConj (diagPoly3 ω f) (Z2_3 ω) = Z2_3 ω := by
  have hZ : Z2_3 ω = diagMat (fun i => w3Pow ω (d2 i).val) := by
    apply matExt; intro r c; rw [← weyl3_Z2 ω, weyl3_entry hω]; simp only [diagMat, monomialMat, id, pack3_add3_zero, Nat.one_mul, Nat.zero_mul, Nat.zero_add]
  rw [matConj_eq_iff_mul_eq (diagPoly3_unitary hω f), diagPoly3, hZ, diagMat_comm]

def deriv0 (f : Fin 3 → Fin 3 → Fin 3 → Nat) (x0 x1 x2 : Fin 3) : Nat :=
  f x0 x1 x2 + 2 * f (add3 x0 ⟨2, by decide⟩) x1 x2
def deriv1 (f : Fin 3 → Fin 3 → Fin 3 → Nat) (x0 x1 x2 : Fin 3) : Nat :=
  f x0 x1 x2 + 2 * f x0 (add3 x1 ⟨2, by decide⟩) x2
def deriv2 (f : Fin 3 → Fin 3 → Fin 3 → Nat) (x0 x1 x2 : Fin 3) : Nat :=
  f x0 x1 x2 + 2 * f x0 x1 (add3 x2 ⟨2, by decide⟩)

theorem diagPoly3_conj_X0 {ω : R} (hω : IsPrimCubeRoot ω) (f : Fin 3 → Fin 3 → Fin 3 → Nat) :
    matConj (diagPoly3 ω f) X0_3 = matMul (diagPoly3 ω (deriv0 f)) X0_3 := by
  have hX : X0_3 = (monomialMat (fun c => pack3 (add3 (d0 c) ⟨1, by decide⟩) (d1 c) (d2 c)) (fun _ => rone) : Mat R 27) := by
    apply matExt; intro r c; rw [← weyl3_X0 ω, weyl3_entry hω]; simp only [monomialMat, Nat.zero_mul, Nat.add_zero, w3Pow_zero, add3_zero]
  rw [matConj, diagPoly3, diagPoly3, diagMat_dag, hX, diagMat, diagMat, diagMat,
      monomialMat_mul, monomialMat_mul, monomialMat_mul]
  congr 1; funext c
  simp only [id, deriv0, d0_pack3, d1_pack3, d2_pack3, rmul_one, w3Pow_star hω, w3Pow_add hω]
  have hback : add3 (add3 (d0 c) ⟨1, by decide⟩) ⟨2, by decide⟩ = d0 c :=
    Fin.ext (by simp only [add3]; have := (d0 c).isLt; omega)
  rw [hback]

theorem diagPoly3_conj_X1 {ω : R} (hω : IsPrimCubeRoot ω) (f : Fin 3 → Fin 3 → Fin 3 → Nat) :
    matConj (diagPoly3 ω f) X1_3 = matMul (diagPoly3 ω (deriv1 f)) X1_3 := by
  have hX : X1_3 = (monomialMat (fun c => pack3 (d0 c) (add3 (d1 c) ⟨1, by decide⟩) (d2 c)) (fun _ => rone) : Mat R 27) := by
    apply matExt; intro r c; rw [← weyl3_X1 ω, weyl3_entry hω]; simp only [monomialMat, Nat.zero_mul, Nat.add_zero, w3Pow_zero, add3_zero]
  rw [matConj, diagPoly3, diagPoly3, diagMat_dag, hX, diagMat, diagMat, diagMat,
      monomialMat_mul, monomialMat_mul, monomialMat_mul]
  congr 1; funext c
  simp only [id, deriv1, d0_pack3, d1_pack3, d2_pack3, rmul_one, w3Pow_star hω, w3Pow_add hω]
  have hback : add3 (add3 (d1 c) ⟨1, by decide⟩) ⟨2, by decide⟩ = d1 c :=
    Fin.ext (by simp only [add3]; have := (d1 c).isLt; omega)
  rw [hback]

theorem diagPoly3_conj_X2 {ω : R} (hω : IsPrimCubeRoot ω) (f : Fin 3 → Fin 3 → Fin 3 → Nat) :
    matConj (diagPoly3 ω f) X2_3 = matMul (diagPoly3 ω (deriv2 f)) X2_3 := by
  have hX : X2_3 = (monomialMat (fun c => pack3 (d0 c) (d1 c) (add3 (d2 c) ⟨1, by decide⟩)) (fun _ => rone) : Mat R 27) := by
    apply matExt; intro r c; rw [← weyl3_X2 ω, weyl3_entry hω]; simp only [monomialMat, Nat.zero_mul, Nat.add_zero, w3Pow_zero, add3_zero]
  rw [matConj, diagPoly3, diagPoly3, diagMat_dag, hX, diagMat, diagMat, diagMat,
      monomialMat_mul, monomialMat_mul, monomialMat_mul]
  congr 1; funext c
  simp only [id, deriv2, d0_pack3, d1_pack3, d2_pack3, rmul_one, w3Pow_star hω, w3Pow_add hω]
  have hback : add3 (add3 (d2 c) ⟨1, by decide⟩) ⟨2, by decide⟩ = d2 c :=
    Fin.ext (by simp only [add3]; have := (d2 c).isLt; omega)
  rw [hback]

theorem diagPoly3_in_C2 {ω : R} (hω : IsPrimCubeRoot ω) (f : Fin 3 → Fin 3 → Fin 3 → Nat)
    (h0 : IsWeyl3Proj ω (diagPoly3 ω (deriv0 f)))
    (h1 : IsWeyl3Proj ω (diagPoly3 ω (deriv1 f)))
    (h2 : IsWeyl3Proj ω (diagPoly3 ω (deriv2 f))) :
    InCH3 ω 1 (diagPoly3 ω f) := by
  apply inC2_3_of_generators hω (diagPoly3_unitary hω f)
  · rw [diagPoly3_conj_X0 hω]; exact isWeyl3Proj_mul hω h0 (isWeyl3Proj_X0 ω)
  · rw [diagPoly3_conj_X1 hω]; exact isWeyl3Proj_mul hω h1 (isWeyl3Proj_X1 ω)
  · rw [diagPoly3_conj_X2 hω]; exact isWeyl3Proj_mul hω h2 (isWeyl3Proj_X2 ω)
  · rw [diagPoly3_conj_Z0 hω]; exact isWeyl3Proj_Z0 ω
  · rw [diagPoly3_conj_Z1 hω]; exact isWeyl3Proj_Z1 ω
  · rw [diagPoly3_conj_Z2 hω]; exact isWeyl3Proj_Z2 ω

theorem diagPoly3_in_C3 {ω : R} (hω : IsPrimCubeRoot ω) (f : Fin 3 → Fin 3 → Fin 3 → Nat)
    (h0 : InCH3 ω 1 (diagPoly3 ω (deriv0 f)))
    (h1 : InCH3 ω 1 (diagPoly3 ω (deriv1 f)))
    (h2 : InCH3 ω 1 (diagPoly3 ω (deriv2 f))) :
    InCH3 ω 2 (diagPoly3 ω f) := by
  apply inC3_3_of_generators hω (diagPoly3_unitary hω f)
  · rw [diagPoly3_conj_X0 hω]; exact inC2_3_mul h0 (inCH3_mono hω 0 (isWeyl3Proj_X0 ω))
  · rw [diagPoly3_conj_X1 hω]; exact inC2_3_mul h1 (inCH3_mono hω 0 (isWeyl3Proj_X1 ω))
  · rw [diagPoly3_conj_X2 hω]; exact inC2_3_mul h2 (inCH3_mono hω 0 (isWeyl3Proj_X2 ω))
  · rw [diagPoly3_conj_Z0 hω]; exact inCH3_mono hω 0 (isWeyl3Proj_Z0 ω)
  · rw [diagPoly3_conj_Z1 hω]; exact inCH3_mono hω 0 (isWeyl3Proj_Z1 ω)
  · rw [diagPoly3_conj_Z2 hω]; exact inCH3_mono hω 0 (isWeyl3Proj_Z2 ω)

end QutritHierarchy

-- ============================================================================
-- SECTION 3: 3-QUTRIT (L_3) WIRE-COLLISION REFUTATION (W_L3, U_L3) (THM. 6(2))
-- ============================================================================

private theorem scaleThird_dag {N : Nat} (M : Mat Z9 N) :
    matDag (scaleThird M) = scaleThird (matDag M) := by
  simp only [scaleThird, matDag_smul, third_star, mapMat_dag]

private theorem scaleThird_unitary {N : Nat} {M : Mat Z9 N}
    (hL : matMul (matDag M) M = matSmul (Z9.ofInt 9) (matId N))
    (hR : matMul M (matDag M) = matSmul (Z9.ofInt 9) (matId N)) :
    IsUnitary (scaleThird M) := by
  constructor
  · rw [scaleThird_dag]; simp only [scaleThird]
    rw [matSmul_mul, matMul_smul, matSmul_smul, ← mapMat_mul, hL,
        mapMat_smul, mapMat_id, matSmul_smul, third_sq_nine, matSmul_one]
  · rw [scaleThird_dag]; simp only [scaleThird]
    rw [matSmul_mul, matMul_smul, matSmul_smul, ← mapMat_mul, hR,
        mapMat_smul, mapMat_id, matSmul_smul, third_sq_nine, matSmul_one]

private theorem scaleThird_mul_eq {N : Nat} {A B C : Mat Z9 N}
    (h : matMul A B = matSmul (Z9.ofInt 3) C) :
    matMul (scaleThird A) (scaleThird B) = scaleThird C := by
  simp only [scaleThird]
  rw [matSmul_mul, matMul_smul, matSmul_smul, ← mapMat_mul, h, mapMat_smul, matSmul_smul, third_sq_three]

private theorem scaleThird_eq_id {N : Nat} {M : Mat Z9 N}
    (h : M = matSmul (Z9.ofInt 3) (matId N)) : scaleThird M = matId N := by
  simp only [scaleThird, h, mapMat_smul, mapMat_id, matSmul_smul, third_three, matSmul_one]

private theorem scaleThird_conj_eq_smul_weyl1 {M : Mat Z9 3} (hU : IsUnitary (scaleThird M))
    {a1 b1 a2 b2 : Fin 3} {α : Z9}
    (h : matMul M (weyl1 Z9.w3 a1 b1) = matMul (matSmul α (weyl1 Z9.w3 a2 b2)) M) :
    matConj (scaleThird M) (weyl1 dz9W3 a1 b1) = matSmul (z9ToDZ9.toFun α) (weyl1 dz9W3 a2 b2) := by
  rw [matConj_eq_iff_mul_eq hU]; simp only [scaleThird, dz9W3]
  rw [← mapMat_weyl1 z9ToDZ9 Z9.w3 a1 b1, ← mapMat_weyl1 z9ToDZ9 Z9.w3 a2 b2,
      matSmul_mul, matMul_smul, matSmul_mul, ← mapMat_mul, h, mapMat_mul, mapMat_smul, matSmul_mul]

/-- Exact unitary Fourier gate `G1 = ((omega_3 - omega_3^2) / 3) * DFT_3 = i * F_3 ∈ U(3) ∩ M_3(DZ9)`.
    Conjugation by `G1` equals conjugation by the standard qutrit DFT `F_3` identically. -/
def G1_int : Mat Z9 3 := fun r c =>
  rmul (rsub Z9.w3 (rmul Z9.w3 Z9.w3)) (w3Pow Z9.w3 (r.val * c.val))

def G1 : Mat DZ9 3 := scaleThird G1_int

theorem g1_unitary : IsUnitary G1 :=
  scaleThird_unitary (matExt (by decide)) (matExt (by decide))

theorem g1_conj_X1 : matConj G1 X1Mat = Z1Mat dz9W3 := by
  rw [← weyl1_X1 dz9W3, ← weyl1_Z1 dz9W3]
  have h := scaleThird_conj_eq_smul_weyl1 g1_unitary (a1 := ⟨1, by decide⟩) (b1 := ⟨0, by decide⟩)
    (a2 := ⟨0, by decide⟩) (b2 := ⟨1, by decide⟩) (α := rone) (matExt (by decide))
  rw [z9ToDZ9.map_one, matSmul_one] at h; exact h

theorem g1_conj_Z1 : matConj G1 (Z1Mat dz9W3) = weyl1 dz9W3 ⟨2, by decide⟩ ⟨0, by decide⟩ := by
  rw [← weyl1_Z1 dz9W3]
  have h := scaleThird_conj_eq_smul_weyl1 g1_unitary (a1 := ⟨0, by decide⟩) (b1 := ⟨1, by decide⟩)
    (a2 := ⟨2, by decide⟩) (b2 := ⟨0, by decide⟩) (α := rone) (matExt (by decide))
  rw [z9ToDZ9.map_one, matSmul_one] at h; exact h

theorem g1_in_C2 : InCH1 dz9W3 1 G1 := by
  apply inC2_1_of_generators dz9W3_isPrimCubeRoot g1_unitary
  · rw [g1_conj_X1, ← weyl1_Z1]; exact isWeyl1Proj_weyl1 ..
  · rw [g1_conj_Z1]; exact isWeyl1Proj_weyl1 ..

/-- Exact single-qutrit Clifford gate `A1 = G1 diag(1, omega_3, omega_3) G1†`, with `A1^3 = I_3`. -/
def A1_int : Mat Z9 3 := fun r c =>
  if r = c then radd rone (rmul (Z9.ofInt 2) Z9.w3) else rsub rone Z9.w3

def A1 : Mat DZ9 3 := scaleThird A1_int

theorem a1_unitary : IsUnitary A1 :=
  scaleThird_unitary (matExt (by decide)) (matExt (by decide))

private def A1sq_int : Mat Z9 3 := fun r c =>
  if r = c then radd rone (rmul (Z9.ofInt 2) (rmul Z9.w3 Z9.w3)) else rsub rone (rmul Z9.w3 Z9.w3)

theorem a1_cube_eq_id : matMul (matMul A1 A1) A1 = matId 3 := by
  have h2 : matMul A1 A1 = scaleThird A1sq_int := scaleThird_mul_eq (matExt (by decide))
  rw [h2]
  have h3 : matMul (scaleThird A1sq_int) A1 = scaleThird (matSmul (Z9.ofInt 3) (matId 3)) :=
    scaleThird_mul_eq (matExt (by decide))
  rw [h3]; exact scaleThird_eq_id rfl

theorem a1_in_C2 : InCH1 dz9W3 1 A1 := by
  apply inC2_1_of_generators dz9W3_isPrimCubeRoot a1_unitary
  · rw [← weyl1_X1 dz9W3]
    have h := scaleThird_conj_eq_smul_weyl1 a1_unitary (a1 := ⟨1, by decide⟩) (b1 := ⟨0, by decide⟩)
      (a2 := ⟨1, by decide⟩) (b2 := ⟨0, by decide⟩) (α := rone) (matExt (by decide))
    exact ⟨_, _, _, by unfold IsUnitScalar; decide, h⟩
  · rw [← weyl1_Z1 dz9W3]
    have h := scaleThird_conj_eq_smul_weyl1 a1_unitary (a1 := ⟨0, by decide⟩) (b1 := ⟨1, by decide⟩)
      (a2 := ⟨1, by decide⟩) (b2 := ⟨1, by decide⟩) (α := rmul Z9.w3 Z9.w3) (matExt (by decide))
    exact ⟨_, _, _, by unfold IsUnitScalar; decide, h⟩

/-- Single-qutrit diagonal `C^(3)_3(1)` gate `T3 = diag(1, omega_9, omega_9^8)`. -/
def t3Phase (x : Fin 3) : DZ9 :=
  match x.val with
  | 0 => rone
  | 1 => dz9W9
  | _ => rstar dz9W9

def T3 : Mat DZ9 3 := diagMat t3Phase

theorem t3Phase_unit (x : Fin 3) : IsUnitScalar (t3Phase x) := by
  unfold IsUnitScalar t3Phase; revert x; decide

theorem t3_unitary : IsUnitary T3 := diagMat_unitary t3Phase t3Phase_unit

def P1Mat : Mat DZ9 3 := diagMat (fun x => if x.val = 2 then w3Pow dz9W3 2 else rone)

theorem p1Mat_unitary : IsUnitary P1Mat :=
  diagMat_unitary _ (fun x => by unfold IsUnitScalar; revert x; decide)

private theorem mat3_conj_by_decide {U P Q : Mat DZ9 3} (hU : IsUnitary U)
    (h : matMul U P = matMul Q U) : matConj U P = Q :=
  (matConj_eq_iff_mul_eq hU P Q).mpr h

theorem p1Mat_in_C2 : InCH1 dz9W3 1 P1Mat := by
  apply inC2_1_of_generators dz9W3_isPrimCubeRoot p1Mat_unitary
  · refine ⟨⟨1, by decide⟩, ⟨2, by decide⟩, rone, isUnitScalar_one, ?_⟩
    exact mat3_conj_by_decide p1Mat_unitary (matExt (by decide))
  · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, rone, isUnitScalar_one, ?_⟩
    exact mat3_conj_by_decide p1Mat_unitary (matExt (by decide))

theorem t3_conj_X1 : matConj T3 X1Mat = matSmul dz9W9 (matMul P1Mat X1Mat) :=
  mat3_conj_by_decide t3_unitary (matExt (by decide))

theorem t3_conj_Z1 : matConj T3 (Z1Mat dz9W3) = Z1Mat dz9W3 :=
  mat3_conj_by_decide t3_unitary (matExt (by decide))

theorem t3_in_C3 : InCH1 dz9W3 2 T3 := by
  apply inC3_1_of_generators dz9W3_isPrimCubeRoot t3_unitary
  · rw [t3_conj_X1]
    exact inCH1_smul (by unfold IsUnitScalar; decide)
      (inC2_1_mul p1Mat_in_C2 (inCH1_mono dz9W3_isPrimCubeRoot 0 (by rw [← weyl1_X1 dz9W3]; exact isWeyl1Proj_weyl1 ..)))
  · rw [t3_conj_Z1]
    exact inCH1_mono dz9W3_isPrimCubeRoot 0 (by rw [← weyl1_Z1 dz9W3]; exact isWeyl1Proj_weyl1 ..)

theorem t3dag_conj_X1 : matConj (matDag T3) X1Mat = matSmul (rstar dz9W9) (matMul (matDag P1Mat) X1Mat) :=
  mat3_conj_by_decide (isUnitary_dag t3_unitary) (matExt (by decide))

theorem t3dag_in_C3 : InCH1 dz9W3 2 (matDag T3) := by
  apply inC3_1_of_generators dz9W3_isPrimCubeRoot (isUnitary_dag t3_unitary)
  · rw [t3dag_conj_X1]
    exact inCH1_smul (by unfold IsUnitScalar; decide)
      (inC2_1_mul (inC2_1_dag dz9W3_isPrimCubeRoot p1Mat_in_C2)
        (inCH1_mono dz9W3_isPrimCubeRoot 0 (by rw [← weyl1_X1 dz9W3]; exact isWeyl1Proj_weyl1 ..)))
  · have hZ : matConj (matDag T3) (Z1Mat dz9W3) = Z1Mat dz9W3 :=
      mat3_conj_by_decide (isUnitary_dag t3_unitary) (matExt (by decide))
    rw [hZ]; exact inCH1_mono dz9W3_isPrimCubeRoot 0 (by rw [← weyl1_Z1 dz9W3]; exact isWeyl1Proj_weyl1 ..)

/-- Cyclic wire permutation `CYC012 |x0, x1, x2> = |x2, x0, x1>`. -/
def cycPerm (i : Fin 27) : Fin 27 := pack3 (d2 i) (d0 i) (d1 i)
def cycInv (i : Fin 27) : Fin 27 := pack3 (d1 i) (d2 i) (d0 i)

theorem cycInv_cycPerm (i : Fin 27) : cycInv (cycPerm i) = i := by
  simp only [cycInv, cycPerm, d0_pack3, d1_pack3, d2_pack3, pack3_digits]

theorem cycPerm_cycInv (i : Fin 27) : cycPerm (cycInv i) = i := by
  simp only [cycInv, cycPerm, d0_pack3, d1_pack3, d2_pack3, pack3_digits]

def CYC012 : Mat DZ9 27 := monomialMat cycPerm (fun _ => rone)

theorem cyc012_unitary : IsUnitary CYC012 :=
  monomialMat_unitary cycPerm cycInv _ cycInv_cycPerm cycPerm_cycInv (fun _ => isUnitScalar_one)

theorem cyc012_dag_eq : matDag CYC012 = monomialMat cycInv (fun _ => rone) := by
  rw [CYC012, monomialMat_dag cycPerm cycInv _ cycInv_cycPerm cycPerm_cycInv]
  congr 1

theorem cyc012_cube_eq_id : matMul (matMul CYC012 CYC012) CYC012 = matId 27 := by
  simp only [CYC012, monomialMat_mul]
  apply matExt; intro r c; simp only [monomialMat, matId, CommRingTwoCancel.one_mul, cycPerm,
    d0_pack3, d1_pack3, d2_pack3, pack3_digits]

theorem cyc012_dag_sq_eq : matMul (matDag CYC012) (matDag CYC012) = CYC012 := by
  rw [cyc012_dag_eq, CYC012, monomialMat_mul]
  apply matExt; intro r c; simp only [monomialMat, CommRingTwoCancel.one_mul, cycInv, cycPerm,
    d0_pack3, d1_pack3, d2_pack3]
  rfl

theorem cyc012_dag_cube_eq_id : matMul (matMul (matDag CYC012) (matDag CYC012)) (matDag CYC012) = matId 27 := by
  rw [cyc012_dag_sq_eq]; exact cyc012_unitary.2

theorem cyc012_mul_kron3 (A B C : Mat DZ9 3) :
    matMul CYC012 (kron3 A B C) = matMul (kron3 C A B) CYC012 := by
  apply matExt; intro r c; simp only [matMul, CYC012, monomialMat, kron3]
  rw [sumFin_single (cycInv r), sumFin_single (cycPerm c)]
  · rw [if_pos (cycPerm_cycInv r).symm, if_pos rfl, CommRingTwoCancel.one_mul, rmul_one]
    simp only [cycInv, cycPerm, d0_pack3, d1_pack3, d2_pack3]
    rw [CommRingTwoCancel.mul_comm _ (C (d0 r) (d2 c)), ← CommRingTwoCancel.mul_assoc]
  · intro k hk; rw [if_neg hk, rmul_zero]
  · intro k hk
    have hne : r ≠ cycPerm k := fun heq => hk (by rw [heq, cycInv_cycPerm])
    rw [if_neg hne, rzero_mul]

theorem cyc012_conj_kron3 (A B C : Mat DZ9 3) :
    matConj CYC012 (kron3 A B C) = kron3 C A B :=
  (matConj_eq_iff_mul_eq cyc012_unitary _ _).mpr (cyc012_mul_kron3 A B C)

private theorem comm_conj_dag {R : Type u} [StarCommRing R] {N : Nat} {U A B : Mat R N}
    (hU : IsUnitary U) (h : matMul U A = matMul B U) : matMul (matDag U) B = matMul A (matDag U) := by
  have h1 := congrArg (fun M => matMul (matDag U) (matMul M (matDag U))) h
  rw [← matMul_assoc (matDag U) (matMul U A), ← matMul_assoc (matDag U) U A, hU.1, matId_mul,
      matMul_assoc B U (matDag U), hU.2, matMul_id] at h1
  exact h1.symm

theorem cyc012_dag_mul_kron3 (A B C : Mat DZ9 3) :
    matMul (matDag CYC012) (kron3 A B C) = matMul (kron3 B C A) (matDag CYC012) :=
  comm_conj_dag cyc012_unitary (cyc012_mul_kron3 B C A)

theorem cyc012_in_C2 : InCH3 dz9W3 1 CYC012 := by
  apply inC2_3_of_generators dz9W3_isPrimCubeRoot cyc012_unitary
  · rw [X0_3, cyc012_conj_kron3]; exact isWeyl3Proj_X1 dz9W3
  · rw [X1_3, cyc012_conj_kron3]; exact isWeyl3Proj_X2 dz9W3
  · rw [X2_3, cyc012_conj_kron3]; exact isWeyl3Proj_X0 dz9W3
  · rw [Z0_3, cyc012_conj_kron3]; exact isWeyl3Proj_Z1 dz9W3
  · rw [Z1_3, cyc012_conj_kron3]; exact isWeyl3Proj_Z2 dz9W3
  · rw [Z2_3, cyc012_conj_kron3]; exact isWeyl3Proj_Z0 dz9W3

def T0_3 : Mat DZ9 27 := kron3 T3 (matId 3) (matId 3)

theorem t0_unitary : IsUnitary T0_3 := kron3_unitary t3_unitary isUnitary_id isUnitary_id

/-- Exact 3-qutrit `(L_3)` wire-collision pair `(W_L3, U_L3)` (Thm. 6(2)):
    `W_L3 = T_0† CYC_{012} T_0`, `U_L3 = T_0† (A_1^{⊗3} CYC_{012}†) T_0`. -/
def W_L3 : Mat DZ9 27 := matConj (matDag T0_3) CYC012
def U_L3 : Mat DZ9 27 := matConj (matDag T0_3) (matMul (kron3 A1 A1 A1) (matDag CYC012))

theorem l3_W_unitary : IsUnitary W_L3 :=
  isUnitary_conj (isUnitary_dag t0_unitary) cyc012_unitary

theorem l3_U_unitary : IsUnitary U_L3 :=
  isUnitary_conj (isUnitary_dag t0_unitary)
    (isUnitary_mul (kron3_unitary a1_unitary a1_unitary a1_unitary) (isUnitary_dag cyc012_unitary))

theorem l3_W_cube_eq_id : matMul (matMul W_L3 W_L3) W_L3 = matId 27 := by
  simp only [W_L3, ← matConj_mul (isUnitary_dag t0_unitary), cyc012_cube_eq_id, matConj_id (isUnitary_dag t0_unitary)]

private theorem comm_cube_eq_id {R : Type u} [StarCommRing R] {N : Nat} {K C : Mat R N}
    (hcomm : matMul C K = matMul K C)
    (hK3 : matMul (matMul K K) K = matId N) (hC3 : matMul (matMul C C) C = matId N) :
    matMul (matMul (matMul K C) (matMul K C)) (matMul K C) = matId N := by
  calc matMul (matMul (matMul K C) (matMul K C)) (matMul K C)
      = matMul (matMul K (matMul (matMul C K) C)) (matMul K C) := by simp only [matMul_assoc]
    _ = matMul (matMul K (matMul (matMul K C) C)) (matMul K C) := by rw [hcomm]
    _ = matMul (matMul (matMul K K) (matMul C (matMul C K))) C := by simp only [matMul_assoc]
    _ = matMul (matMul (matMul K K) (matMul C (matMul K C))) C := by rw [hcomm]
    _ = matMul (matMul (matMul K K) (matMul (matMul C K) C)) C := by simp only [matMul_assoc]
    _ = matMul (matMul (matMul K K) (matMul (matMul K C) C)) C := by rw [hcomm]
    _ = matMul (matMul (matMul K K) K) (matMul (matMul C C) C) := by simp only [matMul_assoc]
    _ = matId N := by rw [hK3, hC3, matId_mul]

theorem l3_U_cube_eq_id : matMul (matMul U_L3 U_L3) U_L3 = matId 27 := by
  rw [U_L3, ← matConj_mul (isUnitary_dag t0_unitary), ← matConj_mul (isUnitary_dag t0_unitary)]
  have hK3 : matMul (matMul (kron3 A1 A1 A1) (kron3 A1 A1 A1)) (kron3 A1 A1 A1) = matId 27 := by
    rw [kron3_mul, kron3_mul, a1_cube_eq_id, kron3_id]
  rw [comm_cube_eq_id (cyc012_dag_mul_kron3 A1 A1 A1) hK3 cyc012_dag_cube_eq_id,
      matConj_id (isUnitary_dag t0_unitary)]

theorem l3_W_U_comm : matMul W_L3 U_L3 = matMul U_L3 W_L3 := by
  rw [W_L3, U_L3, ← matConj_mul (isUnitary_dag t0_unitary), ← matConj_mul (isUnitary_dag t0_unitary)]
  exact congrArg (matConj (matDag T0_3)) (comm_cyc_mul_comm cyc012_unitary (cyc012_mul_kron3 A1 A1 A1))

theorem l3_W_in_C3 : InCH3 dz9W3 2 W_L3 := by
  have hfac : W_L3 = matMul (kron3 (matDag T3) T3 (matId 3)) CYC012 := by
    simp only [W_L3, matConj, matDag_dag, T0_3, kron3_dag, matDag_id]
    rw [matMul_assoc, cyc012_mul_kron3, ← matMul_assoc, kron3_mul, matMul_id, matId_mul, matId_mul]
  rw [hfac]
  exact clifford3_mul_right
    (kron3_in_C3 dz9W3_isPrimCubeRoot t3dag_in_C3 t3_in_C3 (inCH1_id dz9W3_isPrimCubeRoot 2))
    cyc012_in_C2

theorem l3_U_in_C3 : InCH3 dz9W3 2 U_L3 := by
  have hfac : U_L3 = matMul (kron3 (matMul (matDag T3) A1) A1 (matMul A1 T3)) (matDag CYC012) := by
    simp only [U_L3, matConj, matDag_dag, T0_3, kron3_dag, matDag_id]
    rw [matMul_assoc (kron3 (matDag T3) (matId 3) (matId 3)),
        matMul_assoc (kron3 A1 A1 A1), cyc012_dag_mul_kron3,
        ← matMul_assoc (kron3 A1 A1 A1), ← matMul_assoc (kron3 (matDag T3) (matId 3) (matId 3)),
        kron3_mul, kron3_mul]
    simp only [matMul_id, matId_mul]
  rw [hfac]
  exact clifford3_mul_right
    (kron3_in_C3 dz9W3_isPrimCubeRoot
      (clifford1_mul_right t3dag_in_C3 a1_in_C2)
      (inCH1_mono dz9W3_isPrimCubeRoot 1 a1_in_C2)
      (clifford1_mul_left dz9W3_isPrimCubeRoot 1 a1_in_C2 t3_in_C3))
    (inC2_3_dag dz9W3_isPrimCubeRoot cyc012_in_C2)

theorem l3_WdagU_in_C3 : InCH3 dz9W3 2 (matMul (matDag W_L3) U_L3) := by
  have hfac : matMul (matDag W_L3) U_L3 = matMul (kron3 (matMul (matDag T3) A1) (matMul A1 T3) A1) CYC012 := by
    have hwd : matDag W_L3 = matConj (matDag T0_3) (matDag CYC012) := by
      simp only [W_L3, matConj_dag_eq]
    rw [hwd, U_L3, ← matConj_mul (isUnitary_dag t0_unitary)]
    rw [← matMul_assoc, cyc012_dag_mul_kron3, matMul_assoc, cyc012_dag_sq_eq]
    simp only [matConj, matDag_dag, T0_3, kron3_dag, matDag_id]
    rw [matMul_assoc (kron3 (matDag T3) (matId 3) (matId 3)),
        matMul_assoc (kron3 A1 A1 A1), cyc012_mul_kron3,
        ← matMul_assoc (kron3 A1 A1 A1), ← matMul_assoc (kron3 (matDag T3) (matId 3) (matId 3)),
        kron3_mul, kron3_mul]
    simp only [matMul_id, matId_mul]
  rw [hfac]
  exact clifford3_mul_right
    (kron3_in_C3 dz9W3_isPrimCubeRoot
      (clifford1_mul_right t3dag_in_C3 a1_in_C2)
      (clifford1_mul_left dz9W3_isPrimCubeRoot 1 a1_in_C2 t3_in_C3)
      (inCH1_mono dz9W3_isPrimCubeRoot 1 a1_in_C2))
    cyc012_in_C2

private def B1_l3_int : Mat Z9 3 := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨1, 0, 0, 2, 0, 0⟩   | 0, 1 => ⟨0, 1, 0, 0, -1, 0⟩  | 0, 2 => ⟨0, 0, -2, 0, 0, -1⟩
  | 1, 0 => ⟨0, 0, -2, 0, 0, -1⟩ | 1, 1 => ⟨1, 0, 0, 2, 0, 0⟩   | 1, 2 => ⟨0, -2, 0, 0, -1, 0⟩
  | 2, 0 => ⟨0, 1, 0, 0, -1, 0⟩  | 2, 1 => ⟨0, 0, 1, 0, 0, -1⟩  | 2, 2 => ⟨1, 0, 0, 2, 0, 0⟩
  | _, _ => rzero

private def C1_l3_int : Mat Z9 3 := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, -2, 0, 0, -1, 0⟩ | 0, 1 => ⟨0, 0, 1, 0, 0, 2⟩   | 0, 2 => ⟨1, 0, 0, -1, 0, 0⟩
  | 1, 0 => ⟨1, 0, 0, -1, 0, 0⟩  | 1, 1 => ⟨0, 1, 0, 0, 2, 0⟩   | 1, 2 => ⟨0, 0, 1, 0, 0, 2⟩
  | 2, 0 => ⟨0, 0, 1, 0, 0, -1⟩  | 2, 1 => ⟨1, 0, 0, 2, 0, 0⟩   | 2, 2 => ⟨0, 1, 0, 0, -1, 0⟩
  | _, _ => rzero

private def M1_l3_int : Mat Z9 3 := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, -2, 0, 0, -1, 0⟩ | 0, 1 => ⟨0, 0, 1, 0, 0, 2⟩   | 0, 2 => ⟨-2, 0, 0, -1, 0, 0⟩
  | 1, 0 => ⟨1, 0, 0, -1, 0, 0⟩  | 1, 1 => ⟨0, 1, 0, 0, 2, 0⟩   | 1, 2 => ⟨0, 0, 1, 0, 0, -1⟩
  | 2, 0 => ⟨0, 0, 1, 0, 0, 2⟩   | 2, 1 => ⟨-2, 0, 0, -1, 0, 0⟩ | 2, 2 => ⟨0, 1, 0, 0, -1, 0⟩
  | _, _ => rzero

private theorem scaleThird_conj_eq_scaleThird {V R0 P : Mat Z9 3} (hV : IsUnitary (scaleThird V))
    (h : matMul (matSmul (Z9.ofInt 3) V) P = matMul R0 V) :
    matConj (scaleThird V) (mapMat z9ToDZ9 P) = scaleThird R0 := by
  rw [matConj_eq_iff_mul_eq hV]; simp only [scaleThird]
  rw [matSmul_mul, matSmul_mul, matMul_smul, matSmul_smul]
  conv => rhs; rw [← mapMat_mul, ← h, mapMat_mul, mapMat_smul, matSmul_mul, matSmul_smul, third_sq_three]

/-- Exact 3x3 obstruction showing `T3† A1 T3 ∉ C^(3)_3(1)` and hence `W_L3 * U_L3 ∉ C^(3)_3(3)`. -/
theorem l3_WU_not_in_C3 : ¬ InCH3 dz9W3 2 (matMul W_L3 U_L3) := by
  have hWU : matMul W_L3 U_L3 = kron3 (matConj (matDag T3) A1) A1 A1 := by
    rw [W_L3, U_L3, ← matConj_mul (isUnitary_dag t0_unitary)]
    rw [← matMul_assoc, cyc012_mul_kron3, matMul_assoc, cyc012_unitary.2, matMul_id]
    simp only [T0_3, kron3_dag, matDag_id, kron3_conj, matConj_id_left]
  intro hC3
  rw [hWU] at hC3
  have hC2 := hC3.2 X0_3 (isWeyl3Proj_X0 dz9W3)
  have hC1 := hC2.2 X0_3 (isWeyl3Proj_X0 dz9W3)
  have hB1 : matConj (matDag T3) A1 = scaleThird B1_l3_int := by
    rw [matConj_eq_iff_mul_eq (isUnitary_dag t3_unitary)]
    have hT3d : matDag T3 = mapMat z9ToDZ9 (diagMat (fun x : Fin 3 => match x.val with | 0 => rone | 1 => rstar Z9.w9 | _ => Z9.w9)) :=
      matExt (by decide)
    rw [hT3d, A1, scaleThird, scaleThird, matMul_smul, matSmul_mul, ← mapMat_mul, ← mapMat_mul]
    exact congrArg (matSmul DZ9.third) (congrArg (mapMat z9ToDZ9) (matExt (by decide)))
  have hB1_u : IsUnitary (scaleThird B1_l3_int) := by rw [← hB1]; exact isUnitary_conj (isUnitary_dag t3_unitary) a1_unitary
  have hmapX1 : mapMat z9ToDZ9 (X1Mat : Mat Z9 3) = X1Mat := matExt (by decide)
  have hC1_eq : matConj (scaleThird B1_l3_int) X1Mat = scaleThird C1_l3_int := by
    rw [← hmapX1]; exact scaleThird_conj_eq_scaleThird hB1_u (matExt (by decide))
  have hC1_u : IsUnitary (scaleThird C1_l3_int) := by
    rw [← hC1_eq]; exact isUnitary_conj hB1_u (by rw [← weyl1_X1 dz9W3]; exact weyl1_unitary dz9W3_isPrimCubeRoot ..)
  have hM1_eq : matConj (scaleThird C1_l3_int) X1Mat = scaleThird M1_l3_int := by
    rw [← hmapX1]; exact scaleThird_conj_eq_scaleThird hC1_u (matExt (by decide))
  have hM : matConj (matConj (kron3 (matConj (matDag T3) A1) A1 A1) X0_3) X0_3 =
      kron3 (scaleThird M1_l3_int) (matId 3) (matId 3) := by
    simp only [X0_3, kron3_conj, matConj_id a1_unitary, matConj_id isUnitary_id, hB1, hC1_eq, hM1_eq]
  rw [hM] at hC1
  refine not_isWeyl3Proj_of_two_nonzero_row0 dz9W3_isPrimCubeRoot ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide) ?_ ?_ hC1
  · simp only [kron3, d0, d1, d2, matId, ↓reduceIte, rmul_one]; decide
  · simp only [kron3, d0, d1, d2, matId, ↓reduceIte, rmul_one]; decide

/-- Full 3-qutrit `(L_3)` refutation over ANY injective *-ring extension `S` of `DZ9` (in particular `C`). -/
theorem l3_refutes_over_any_extension {S : Type v} [StarCommRing S]
    (f : StarRingHom DZ9 S) (hf : ∀ a b, f.toFun a = f.toFun b → a = b) :
    let W := mapMat f W_L3
    let U := mapMat f U_L3
    let ω := f.toFun dz9W3
    IsUnitary W ∧ IsUnitary U ∧
    matMul (matMul W W) W = matId 27 ∧
    matMul (matMul U U) U = matId 27 ∧
    matMul W U = matMul U W ∧
    InCH3 ω 2 W ∧ InCH3 ω 2 U ∧ InCH3 ω 2 (matMul (matDag W) U) ∧
    ¬ InCH3 ω 2 (matMul W U) := by
  refine ⟨(isUnitary_mapMat_iff f hf W_L3).mpr l3_W_unitary,
          (isUnitary_mapMat_iff f hf U_L3).mpr l3_U_unitary,
          by rw [← mapMat_mul, ← mapMat_mul, l3_W_cube_eq_id, mapMat_id],
          by rw [← mapMat_mul, ← mapMat_mul, l3_U_cube_eq_id, mapMat_id],
          by rw [← mapMat_mul, ← mapMat_mul, l3_W_U_comm],
          (inCH3_iff_of_starRingHom_injective f hf dz9W3_isPrimCubeRoot 2 W_L3).mpr l3_W_in_C3,
          (inCH3_iff_of_starRingHom_injective f hf dz9W3_isPrimCubeRoot 2 U_L3).mpr l3_U_in_C3,
          by rw [← mapMat_dag, ← mapMat_mul]; exact (inCH3_iff_of_starRingHom_injective f hf dz9W3_isPrimCubeRoot 2 _).mpr l3_WdagU_in_C3,
          by rw [← mapMat_mul]; intro h; exact l3_WU_not_in_C3 ((inCH3_iff_of_starRingHom_injective f hf dz9W3_isPrimCubeRoot 2 _).mp h)⟩

-- ============================================================================
-- SECTION 4: MINIMAL 3-QUTRIT mu_3 = 5/9 WITNESS V59 IN U(27) (THM. O6)
-- ============================================================================

/-- `D1 = diag(omega_3^{x0^2 * x1})`. -/
def fD1 (x0 x1 _ : Fin 3) : Nat := x0.val * x0.val * x1.val
def D1 : Mat DZ9 27 := diagPoly3 dz9W3 fD1

/-- `D2 = T_{3,1} * diag(omega_3^{x0 * x2^2})`. -/
def D2 : Mat DZ9 27 :=
  diagMat (fun i => rmul (t3Phase (d1 i)) (w3Pow dz9W3 ((d0 i).val * (d2 i).val * (d2 i).val)))

def G3 : Mat DZ9 27 := kron3 G1 G1 G1
def U2 : Mat DZ9 27 := matConj G3 D2

/-- Minimal 3-qutrit `mu_3 = 5/9` gate `V59 = D1 * G3 * D2 * G3† ∈ U(27) ∩ M_27(DZ9)`.
    Identical entrywise to `D1 * F_3^{⊗3} * D2 * (F_3^{⊗3})†` over `C`. -/
def V59 : Mat DZ9 27 := matMul D1 U2

theorem d1_unitary : IsUnitary D1 := diagPoly3_unitary dz9W3_isPrimCubeRoot fD1

theorem d2_unitary : IsUnitary D2 :=
  diagMat_unitary _ (fun i => isUnitScalar_mul (t3Phase_unit (d1 i)) (w3Pow_unit dz9W3_isPrimCubeRoot _))

theorem g3_unitary : IsUnitary G3 := kron3_unitary g1_unitary g1_unitary g1_unitary
theorem g3_in_C2 : InCH3 dz9W3 1 G3 := kron3_in_C2 dz9W3_isPrimCubeRoot g1_in_C2 g1_in_C2 g1_in_C2
theorem u2_unitary : IsUnitary U2 := isUnitary_conj g3_unitary d2_unitary

/-- Exact unitarity of `V59 ∈ U(27)` over `DZ9 = Z[omega_9][1/3]`. -/
theorem v59_unitary : IsUnitary V59 := isUnitary_mul d1_unitary u2_unitary

-- ---- Step 4.1: `D1 ∈ C^(3)_3(3)` and `V59 X_j V59† = D1 X_j D1† ∈ C^(2)_3(3)` ----

private theorem d1_in_C3 : InCH3 dz9W3 2 D1 := by
  apply diagPoly3_in_C3 dz9W3_isPrimCubeRoot fD1
  · apply diagPoly3_in_C2 dz9W3_isPrimCubeRoot (deriv0 fD1)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 2 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
  · apply diagPoly3_in_C2 dz9W3_isPrimCubeRoot (deriv1 fD1)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 2 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
  · apply diagPoly3_in_C2 dz9W3_isPrimCubeRoot (deriv2 fD1)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)

private theorem g1dag_conj_X1 : matConj (matDag G1) X1Mat = matDag (Z1Mat dz9W3) :=
  mat3_conj_by_decide (isUnitary_dag g1_unitary) (matExt (by decide))

private theorem g1dag_conj_Z1 : matConj (matDag G1) (Z1Mat dz9W3) = X1Mat :=
  mat3_conj_by_decide (isUnitary_dag g1_unitary) (matExt (by decide))

private theorem g1_conj_Z1dag : matConj G1 (matDag (Z1Mat dz9W3)) = X1Mat := by
  have h := congrArg (matConj G1) g1dag_conj_X1
  rw [← matConj_comp, g1_unitary.2, matConj_id_left] at h; exact h.symm

private theorem u2_conj_X0 : matConj U2 X0_3 = X0_3 := by
  rw [U2, matConj_of_conj, X0_3, G3, kron3_dag, kron3_conj,
      g1dag_conj_X1, matConj_id (isUnitary_dag g1_unitary)]
  have hD : kron3 (matDag (Z1Mat dz9W3)) (matId 3) (matId 3) = diagMat (fun i => w3Pow dz9W3 (2 * (d0 i).val)) := by
    apply matExt; intro r c; simp only [kron3, matDag, Z1Mat, matId, diagMat, monomialMat, id]
    by_cases h : r = c
    · subst h; simp only [↓reduceIte, rmul_one, w3Pow_star dz9W3_isPrimCubeRoot]
    · rw [if_neg h]
      by_cases h0 : d0 r = d0 c
      · by_cases h1 : d1 r = d1 c
        · have h2 : d2 r ≠ d2 c := fun heq => h (by rw [← pack3_digits r, ← pack3_digits c, h0, h1, heq])
          simp only [h1, h2, ↓reduceIte, rmul_zero]
        · simp only [h1, ↓reduceIte, rmul_zero, rzero_mul]
      · simp only [Ne.symm h0, ↓reduceIte, StarCommRing.star_zero, rzero_mul]
  have hcomm : matConj D2 (kron3 (matDag (Z1Mat dz9W3)) (matId 3) (matId 3)) =
      kron3 (matDag (Z1Mat dz9W3)) (matId 3) (matId 3) := by
    rw [matConj_eq_iff_mul_eq d2_unitary, D2, hD, diagMat_comm]
  rw [hcomm, ← G3, G3, kron3_conj, g1_conj_Z1dag, matConj_id g1_unitary]

private theorem u2_conj_X1 : matConj U2 X1_3 = X1_3 := by
  rw [U2, matConj_of_conj, X1_3, G3, kron3_dag, kron3_conj,
      g1dag_conj_X1, matConj_id (isUnitary_dag g1_unitary)]
  have hD : kron3 (matId 3) (matDag (Z1Mat dz9W3)) (matId 3) = diagMat (fun i => w3Pow dz9W3 (2 * (d1 i).val)) := by
    apply matExt; intro r c; simp only [kron3, matDag, Z1Mat, matId, diagMat, monomialMat, id]
    by_cases h : r = c
    · subst h; simp only [↓reduceIte, rmul_one, CommRingTwoCancel.one_mul, w3Pow_star dz9W3_isPrimCubeRoot]
    · rw [if_neg h]
      by_cases h0 : d0 r = d0 c
      · by_cases h1 : d1 r = d1 c
        · have h2 : d2 r ≠ d2 c := fun heq => h (by rw [← pack3_digits r, ← pack3_digits c, h0, h1, heq])
          simp only [h2, ↓reduceIte, rmul_zero]
        · simp only [Ne.symm h1, ↓reduceIte, StarCommRing.star_zero, rmul_zero, rzero_mul]
      · simp only [h0, ↓reduceIte, rzero_mul]
  have hcomm : matConj D2 (kron3 (matId 3) (matDag (Z1Mat dz9W3)) (matId 3)) =
      kron3 (matId 3) (matDag (Z1Mat dz9W3)) (matId 3) := by
    rw [matConj_eq_iff_mul_eq d2_unitary, D2, hD, diagMat_comm]
  rw [hcomm, ← G3, G3, kron3_conj, g1_conj_Z1dag, matConj_id g1_unitary]

private theorem u2_conj_X2 : matConj U2 X2_3 = X2_3 := by
  rw [U2, matConj_of_conj, X2_3, G3, kron3_dag, kron3_conj,
      g1dag_conj_X1, matConj_id (isUnitary_dag g1_unitary)]
  have hD : kron3 (matId 3) (matId 3) (matDag (Z1Mat dz9W3)) = diagMat (fun i => w3Pow dz9W3 (2 * (d2 i).val)) := by
    apply matExt; intro r c; simp only [kron3, matDag, Z1Mat, matId, diagMat, monomialMat, id]
    by_cases h : r = c
    · subst h; simp only [↓reduceIte, CommRingTwoCancel.one_mul, w3Pow_star dz9W3_isPrimCubeRoot]
    · rw [if_neg h]
      by_cases h0 : d0 r = d0 c
      · by_cases h1 : d1 r = d1 c
        · have h2 : d2 r ≠ d2 c := fun heq => h (by rw [← pack3_digits r, ← pack3_digits c, h0, h1, heq])
          simp only [Ne.symm h2, ↓reduceIte, StarCommRing.star_zero, rmul_zero]
        · simp only [h1, ↓reduceIte, rmul_zero, rzero_mul]
      · simp only [h0, ↓reduceIte, rzero_mul]
  have hcomm : matConj D2 (kron3 (matId 3) (matId 3) (matDag (Z1Mat dz9W3))) =
      kron3 (matId 3) (matId 3) (matDag (Z1Mat dz9W3)) := by
    rw [matConj_eq_iff_mul_eq d2_unitary, D2, hD, diagMat_comm]
  rw [hcomm, ← G3, G3, kron3_conj, g1_conj_Z1dag, matConj_id g1_unitary]

private theorem v59_conj_X0_in_C2 : InCH3 dz9W3 1 (matConj V59 X0_3) := by
  rw [V59, matConj_comp, u2_conj_X0]; exact d1_in_C3.2 X0_3 (isWeyl3Proj_X0 dz9W3)
private theorem v59_conj_X1_in_C2 : InCH3 dz9W3 1 (matConj V59 X1_3) := by
  rw [V59, matConj_comp, u2_conj_X1]; exact d1_in_C3.2 X1_3 (isWeyl3Proj_X1 dz9W3)
private theorem v59_conj_X2_in_C2 : InCH3 dz9W3 1 (matConj V59 X2_3) := by
  rw [V59, matConj_comp, u2_conj_X2]; exact d1_in_C3.2 X2_3 (isWeyl3Proj_X2 dz9W3)

-- ---- Step 4.2: `V59 Z0 V59† = Z0 ⊗ I ⊗ A1 ∈ C^(2)_3(3)` ----

private def P3Mat : Mat DZ9 3 := diagMat (fun x => w3Pow dz9W3 (x.val * x.val))

private theorem g1_conj_P3 : matConj G1 P3Mat = A1 :=
  mat3_conj_by_decide g1_unitary (matExt (by decide))

private theorem u2_conj_Z0 : matConj U2 (Z0_3 dz9W3) = kron3 (Z1Mat dz9W3) (matId 3) A1 := by
  rw [U2, matConj_of_conj, Z0_3, G3, kron3_dag, kron3_conj,
      g1dag_conj_Z1, matConj_id (isUnitary_dag g1_unitary)]
  have hD2X0 : matConj D2 (kron3 X1Mat (matId 3) (matId 3)) = kron3 X1Mat (matId 3) P3Mat := by
    rw [matConj_eq_iff_mul_eq d2_unitary]
    apply matExt; intro r c; simp only [matMul, D2, diagMat, monomialMat, id]
    rw [sumFin_single r, sumFin_single c]
    · simp only [↓reduceIte, kron3, X1Mat, matId, P3Mat, diagMat, monomialMat, id]
      by_cases h0 : (d0 r).val = ((d0 c).val + 1) % 3
      · by_cases h1 : d1 r = d1 c
        · by_cases h2 : d2 r = d2 c
          · simp only [h0, h1, h2, ↓reduceIte, rmul_one, CommRingTwoCancel.one_mul]
            rw [← CommRingTwoCancel.mul_assoc,
                CommRingTwoCancel.mul_comm (w3Pow dz9W3 ((d2 c).val * (d2 c).val)) (t3Phase (d1 c)),
                CommRingTwoCancel.mul_assoc, w3Pow_add dz9W3_isPrimCubeRoot]
            congr 1; simp only [w3Pow]; congr 1
            exact (by decide : ∀ a b : Fin 3, (a.val + 1) % 3 * b.val * b.val % 3 = (b.val * b.val + a.val * b.val * b.val) % 3) (d0 c) (d2 c)
          · simp only [h2, ↓reduceIte, rmul_zero, rzero_mul]
        · simp only [h1, ↓reduceIte, rmul_zero, rzero_mul]
      · simp only [h0, ↓reduceIte, rzero_mul, rmul_zero]
    · intro k hk; rw [if_neg hk, rmul_zero]
    · intro k hk; rw [if_neg (Ne.symm hk), rzero_mul]
  rw [hD2X0, ← G3, G3, kron3_conj, g1_conj_X1, matConj_id g1_unitary, g1_conj_P3]

private theorem v59_conj_Z0_in_C2 : InCH3 dz9W3 1 (matConj V59 (Z0_3 dz9W3)) := by
  have hcomm : matConj D1 (kron3 (Z1Mat dz9W3) (matId 3) A1) = kron3 (Z1Mat dz9W3) (matId 3) A1 := by
    rw [matConj_eq_iff_mul_eq d1_unitary]
    apply matExt; intro r c; simp only [matMul, D1, diagPoly3, diagMat, monomialMat, id]
    rw [sumFin_single r, sumFin_single c]
    · simp only [↓reduceIte, kron3, Z1Mat, matId, fD1]
      by_cases h0 : d0 r = d0 c
      · by_cases h1 : d1 r = d1 c
        · rw [h0, h1, CommRingTwoCancel.mul_comm]
        · simp only [h1, ↓reduceIte, rmul_zero, rzero_mul]
      · simp only [h0, ↓reduceIte, rzero_mul, rmul_zero]
    · intro k hk; rw [if_neg hk, rmul_zero]
    · intro k hk; rw [if_neg (Ne.symm hk), rzero_mul]
  rw [V59, matConj_comp, u2_conj_Z0, hcomm]
  exact kron3_in_C2 dz9W3_isPrimCubeRoot
    (inCH1_mono dz9W3_isPrimCubeRoot 0 (by rw [← weyl1_Z1]; exact isWeyl1Proj_weyl1 ..))
    (inCH1_id dz9W3_isPrimCubeRoot 1) a1_in_C2

-- ---- Step 4.3: `V59 Z1^k V59† ∈ C^(3)_3(3)` for `k = 1, 2` ----

private def Cz1_int : Mat Z9 3 := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, 1, 0, 0, -1, 0⟩  | 0, 1 => ⟨0, 1, 0, 0, 2, 0⟩   | 0, 2 => ⟨0, 1, 0, 0, -1, 0⟩
  | 1, 0 => ⟨0, 1, 0, 0, 2, 0⟩   | 1, 1 => ⟨0, 1, 0, 0, 2, 0⟩   | 1, 2 => ⟨0, -2, 0, 0, -1, 0⟩
  | 2, 0 => ⟨0, 1, 0, 0, -1, 0⟩  | 2, 1 => ⟨0, -2, 0, 0, -1, 0⟩ | 2, 2 => ⟨0, -2, 0, 0, -1, 0⟩
  | _, _ => rzero

private def Cz1sq_int : Mat Z9 3 := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, 0, -1, 0, 0, -2⟩ | 0, 1 => ⟨0, 0, -1, 0, 0, 1⟩  | 0, 2 => ⟨0, 0, -1, 0, 0, -2⟩
  | 1, 0 => ⟨0, 0, -1, 0, 0, 1⟩  | 1, 1 => ⟨0, 0, -1, 0, 0, 1⟩  | 1, 2 => ⟨0, 0, 2, 0, 0, 1⟩
  | 2, 0 => ⟨0, 0, -1, 0, 0, -2⟩ | 2, 1 => ⟨0, 0, 2, 0, 0, 1⟩   | 2, 2 => ⟨0, 0, 2, 0, 0, 1⟩
  | _, _ => rzero

def Cz1 : Mat DZ9 3 := scaleThird Cz1_int

theorem cz1_eq_conj : Cz1 = matConj G1 (matConj T3 X1Mat) := by
  symm
  rw [t3_conj_X1, matConj_eq_iff_mul_eq g1_unitary]
  have hP1X1 : matSmul dz9W9 (matMul P1Mat X1Mat) =
      mapMat z9ToDZ9 (matSmul Z9.w9 (matMul (diagMat (fun x : Fin 3 => if x.val = 2 then w3Pow Z9.w3 2 else rone)) X1Mat)) :=
    matExt (by decide)
  rw [hP1X1, G1, Cz1, scaleThird, scaleThird, matSmul_mul, matSmul_mul, matMul_smul, matSmul_smul]
  conv => rhs; rw [← mapMat_mul]
  have hmul : matMul (matSmul (Z9.ofInt 3) G1_int)
      (matSmul Z9.w9 (matMul (diagMat (fun x : Fin 3 => if x.val = 2 then w3Pow Z9.w3 2 else rone)) X1Mat)) =
      matMul Cz1_int G1_int := matExt (by decide)
  rw [← hmul, mapMat_mul, mapMat_smul, mapMat_smul, matSmul_mul, matMul_smul, matSmul_smul, matSmul_smul, third_sq_three, matSmul_smul]

theorem cz1_unitary : IsUnitary Cz1 :=
  scaleThird_unitary (matExt (by decide)) (matExt (by decide))

theorem cz1_sq_eq : matMul Cz1 Cz1 = scaleThird Cz1sq_int :=
  scaleThird_mul_eq (matExt (by decide))

theorem cz1_in_C2 : InCH1 dz9W3 1 Cz1 := by
  rw [cz1_eq_conj]
  have htx : InCH1 dz9W3 1 (matConj T3 X1Mat) :=
    t3_in_C3.2 X1Mat (by rw [← weyl1_X1 dz9W3]; exact isWeyl1Proj_weyl1 ..)
  exact inC2_1_mul (inC2_1_mul g1_in_C2 htx) (inC2_1_dag dz9W3_isPrimCubeRoot g1_in_C2)

private theorem u2_conj_Z1 : matConj U2 (Z1_3 dz9W3) = kron3 (matId 3) Cz1 (matId 3) := by
  rw [U2, matConj_of_conj, Z1_3, G3, kron3_dag, kron3_conj,
      g1dag_conj_Z1, matConj_id (isUnitary_dag g1_unitary)]
  have hD2X1 : matConj D2 (kron3 (matId 3) X1Mat (matId 3)) = kron3 (matId 3) (matConj T3 X1Mat) (matId 3) := by
    rw [matConj_eq_iff_mul_eq d2_unitary]
    apply matExt; intro r c; simp only [matMul, D2, diagMat, monomialMat, id]
    rw [sumFin_single r, sumFin_single c]
    · simp only [↓reduceIte, kron3, X1Mat, matId]
      by_cases h0 : d0 r = d0 c
      · by_cases h2 : d2 r = d2 c
        · simp only [h0, h2, ↓reduceIte, CommRingTwoCancel.one_mul, rmul_one]
          have hT : matMul T3 X1Mat (d1 r) (d1 c) = matMul (matConj T3 X1Mat) T3 (d1 r) (d1 c) :=
            congrFun (congrFun ((matConj_eq_iff_mul_eq t3_unitary _ _).mp rfl) (d1 r)) (d1 c)
          rw [matMul, matMul] at hT
          rw [sumFin_single (d1 r), sumFin_single (d1 c)] at hT
          · have hTd : ∀ x, T3 x x = t3Phase x := fun x => by simp [T3, diagMat, monomialMat, id]
            simp only [hTd, X1Mat] at hT
            rw [CommRingTwoCancel.mul_comm (t3Phase (d1 r)), CommRingTwoCancel.mul_assoc, hT]
            rw [← CommRingTwoCancel.mul_assoc, CommRingTwoCancel.mul_comm (w3Pow dz9W3 _), CommRingTwoCancel.mul_assoc,
                CommRingTwoCancel.mul_comm (w3Pow dz9W3 _) (t3Phase (d1 c))]
          · intro k hk; simp only [T3, diagMat, monomialMat, id, hk, ↓reduceIte, rmul_zero]
          · intro k hk; simp only [T3, diagMat, monomialMat, id, Ne.symm hk, ↓reduceIte, rzero_mul]
        · simp only [h2, ↓reduceIte, rmul_zero, rzero_mul]
      · simp only [h0, ↓reduceIte, rzero_mul, rmul_zero]
    · intro k hk; rw [if_neg hk, rmul_zero]
    · intro k hk; rw [if_neg (Ne.symm hk), rzero_mul]
  rw [hD2X1, ← G3, G3, kron3_conj, matConj_id g1_unitary, ← cz1_eq_conj]

private theorem d1_conj_kron_mid (M : Mat DZ9 3) (hM : IsUnitary M)
    (W : Mat DZ9 3) (hW : matMul (matDag M) (matConj (Z1Mat dz9W3) M) = W) :
    matConj D1 (kron3 (matId 3) M (matId 3)) =
      matMul (kron3 (matId 3) M (matId 3))
        (fun r c => if d0 r = d0 c ∧ d2 r = d2 c then
          (if (d0 c).val = 0 then matId 3 (d1 r) (d1 c) else W (d1 r) (d1 c)) else rzero) := by
  have hL : matConj D1 (kron3 (matId 3) M (matId 3)) =
      fun r c => if d0 r = d0 c ∧ d2 r = d2 c then
        (if (d0 c).val = 0 then M (d1 r) (d1 c) else matConj (Z1Mat dz9W3) M (d1 r) (d1 c)) else rzero := by
    apply matExt; intro r c
    rw [matConj, D1, diagPoly3, diagMat_dag]
    simp only [matMul, diagMat, monomialMat, id]
    rw [sumFin_single c]
    · simp only [↓reduceIte]
      rw [sumFin_single r]
      · simp only [↓reduceIte, kron3, matId, fD1]
        by_cases h02 : d0 r = d0 c ∧ d2 r = d2 c
        · rcases h02 with ⟨h0, h2⟩
          rw [if_pos h0, if_pos h2, if_pos ⟨h0, h2⟩, CommRingTwoCancel.one_mul, rmul_one, h0]
          rcases d0 c with ⟨v, hv⟩; match v with
          | 0 => simp only [↓reduceIte, Nat.zero_mul, w3Pow_zero, StarCommRing.star_one, CommRingTwoCancel.one_mul, rmul_one]
          | 1 =>
            simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.one_mul, matConj, matMul, matDag, Z1Mat]
            rw [sumFin_single (d1 c)]; · simp only [↓reduceIte]; rw [sumFin_single (d1 r)]; · simp only [↓reduceIte]
                                         · intro k hk; rw [if_neg (Ne.symm hk), rzero_mul]
            · intro k hk; rw [if_neg (Ne.symm hk), StarCommRing.star_zero, rmul_zero]
          | 2 =>
            simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte, matConj, matMul, matDag, Z1Mat]
            have h4 : ∀ n : Nat, (2 * 2 * n) % 3 = n % 3 := fun n => by omega
            rw [sumFin_single (d1 c)]; · simp only [↓reduceIte]; rw [sumFin_single (d1 r)]; · simp only [↓reduceIte, w3Pow, h4]
                                         · intro k hk; rw [if_neg (Ne.symm hk), rzero_mul]
            · intro k hk; rw [if_neg (Ne.symm hk), StarCommRing.star_zero, rmul_zero]
          | _ + 3 => omega
        · rw [if_neg h02]
          by_cases h0 : d0 r = d0 c
          · have h2 : d2 r ≠ d2 c := fun h2 => h02 ⟨h0, h2⟩
            simp only [h2, ↓reduceIte, rmul_zero, rzero_mul]
          · simp only [h0, ↓reduceIte, rzero_mul, rmul_zero]
      · intro k hk; rw [if_neg (Ne.symm hk), rzero_mul]
    · intro k hk; rw [if_neg hk, rmul_zero]
  rw [hL]
  apply matExt; intro r c; simp only [matMul]
  rw [sumFin27_eq_triple]
  rw [sumFin_single (d0 c)]
  · rw [sumFin_comm]; rw [sumFin_single (d2 c)]
    · simp only [kron3, matId, d0_pack3, d1_pack3, d2_pack3, ↓reduceIte, and_self]
      by_cases h02 : d0 r = d0 c ∧ d2 r = d2 c
      · rcases h02 with ⟨h0, h2⟩
        rw [if_pos ⟨h0, h2⟩, if_pos h0, if_pos h2]
        simp only [CommRingTwoCancel.one_mul, rmul_one]
        by_cases hv : (d0 c).val = 0
        · simp only [hv, ↓reduceIte]
          change M (d1 r) (d1 c) = matMul M (matId 3) (d1 r) (d1 c)
          rw [matMul_id]
        · simp only [hv, ↓reduceIte]
          change matConj (Z1Mat dz9W3) M (d1 r) (d1 c) = matMul M W (d1 r) (d1 c)
          rw [← hW, ← matMul_assoc, hM.2, matId_mul]
      · rw [if_neg h02]
        symm
        rw [sumFin_congr (g := fun _ => rzero) (fun x1 => by
          by_cases h0 : d0 r = d0 c
          · have h2 : d2 r ≠ d2 c := fun h2 => h02 ⟨h0, h2⟩
            simp only [h2, ↓reduceIte, rmul_zero, rzero_mul]
          · simp only [h0, ↓reduceIte, rzero_mul]), sumFin_zero]
    · intro x2 hx2
      rw [sumFin_congr (g := fun _ => rzero) (fun x1 => by simp only [d0_pack3, d2_pack3, hx2, and_false, ↓reduceIte, rmul_zero]), sumFin_zero]
  · intro x0 hx0
    rw [sumFin_congr (g := fun _ => rzero) (fun x1 => by
      rw [sumFin_congr (g := fun _ => rzero) (fun x2 => by simp only [d0_pack3, hx0, false_and, ↓reduceIte, rmul_zero]), sumFin_zero]), sumFin_zero]

private theorem v59_conj_Z1_in_C3 : InCH3 dz9W3 2 (matConj V59 (Z1_3 dz9W3)) := by
  rw [V59, matConj_comp, u2_conj_Z1]
  have hW : matMul (matDag Cz1) (matConj (Z1Mat dz9W3) Cz1) = matMul X1Mat X1Mat := by
    have h1 : matConj (Z1Mat dz9W3) Cz1 = matMul Cz1 (matMul X1Mat X1Mat) := by
      rw [matConj_eq_iff_mul_eq (by rw [← weyl1_Z1 dz9W3]; exact weyl1_unitary dz9W3_isPrimCubeRoot ..)]
      have hZ : Z1Mat dz9W3 = mapMat z9ToDZ9 (Z1Mat Z9.w3) := matExt (by decide)
      have hX2 : matMul (X1Mat : Mat DZ9 3) X1Mat = mapMat z9ToDZ9 (matMul X1Mat X1Mat) := matExt (by decide)
      rw [hZ, hX2, Cz1, scaleThird, matMul_smul, matSmul_mul, matSmul_mul, ← mapMat_mul, ← mapMat_mul, ← mapMat_mul]
      apply congrArg (matSmul DZ9.third); apply congrArg (mapMat z9ToDZ9); exact matExt (by decide)
    rw [h1, ← matMul_assoc, cz1_unitary.1, matId_mul]
  rw [d1_conj_kron_mid Cz1 cz1_unitary (matMul X1Mat X1Mat) hW]
  apply clifford3_mul_left dz9W3_isPrimCubeRoot 1 (kron3_in_C2 dz9W3_isPrimCubeRoot (inCH1_id dz9W3_isPrimCubeRoot 1) cz1_in_C2 (inCH1_id dz9W3_isPrimCubeRoot 1))
  let Gmid := kron3 (matId 3) G1 (matId 3)
  have hGmid_c2 : InCH3 dz9W3 1 Gmid := kron3_in_C2 dz9W3_isPrimCubeRoot (inCH1_id dz9W3_isPrimCubeRoot 1) g1_in_C2 (inCH1_id dz9W3_isPrimCubeRoot 1)
  rw [← clifford3_conj_iff dz9W3_isPrimCubeRoot 1 hGmid_c2]
  have hdiag : matConj Gmid
      (fun r c => if d0 r = d0 c ∧ d2 r = d2 c then
        (if (d0 c).val = 0 then matId 3 (d1 r) (d1 c) else matMul X1Mat X1Mat (d1 r) (d1 c)) else rzero) =
      diagPoly3 dz9W3 (fun x0 x1 _ => 2 * x0.val * x0.val * x1.val) := by
    have hGX2 : matConj G1 (matMul X1Mat X1Mat) = matMul (Z1Mat dz9W3) (Z1Mat dz9W3) := by
      rw [matConj_mul g1_unitary, g1_conj_X1]
    rw [matConj_eq_iff_mul_eq hGmid_c2.1]
    apply matExt; intro r c; simp only [matMul, Gmid, diagPoly3, diagMat, monomialMat, id]
    rw [sumFin27_eq_triple, sumFin_single r]
    · simp only [↓reduceIte]
      rw [sumFin_single (d0 c)]
      · rw [sumFin_comm]; rw [sumFin_single (d2 c)]
        · simp only [kron3, matId, d0_pack3, d1_pack3, d2_pack3, ↓reduceIte, and_self]
          by_cases h02 : d0 r = d0 c ∧ d2 r = d2 c
          · rcases h02 with ⟨h0, h2⟩
            simp only [h0, h2, ↓reduceIte, CommRingTwoCancel.one_mul, rmul_one]
            rcases d0 c with ⟨v, hv⟩; match v with
            | 0 =>
              simp only [↓reduceIte, Nat.mul_zero, Nat.zero_mul, w3Pow_zero, CommRingTwoCancel.one_mul]
              rw [sumFin_single (d1 c)]
              · simp only [↓reduceIte, rmul_one]
              · intro x1 hx1; simp only [hx1, ↓reduceIte, rmul_zero]
            | 1 =>
              simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
              have heq := congrFun (congrFun ((matConj_eq_iff_mul_eq g1_unitary _ _).mp hGX2) (d1 r)) (d1 c)
              simp only [matMul] at heq
              rw [heq]; simp only [Z1Mat]
              rw [sumFin_single (d1 r), sumFin_single (d1 r)]
              · simp only [↓reduceIte, w3Pow_add dz9W3_isPrimCubeRoot]
                congr 1; simp only [w3Pow]; congr 1; omega
              · intro k hk; rw [if_neg (Ne.symm hk), rzero_mul]
              · intro k hk
                rw [sumFin_congr (g := fun _ => rzero) (fun k1 => by
                  by_cases h1 : d1 r = k1
                  · have h2 : k1 ≠ k := fun h2 => hk (h1.trans h2).symm
                    simp only [h2, ↓reduceIte, rmul_zero]
                  · simp only [h1, ↓reduceIte, rzero_mul]), sumFin_zero, rzero_mul]
            | 2 =>
              simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte]
              have heq := congrFun (congrFun ((matConj_eq_iff_mul_eq g1_unitary _ _).mp hGX2) (d1 r)) (d1 c)
              simp only [matMul] at heq
              rw [heq]; simp only [Z1Mat]
              rw [sumFin_single (d1 r), sumFin_single (d1 r)]
              · simp only [↓reduceIte, w3Pow_add dz9W3_isPrimCubeRoot]
                congr 1; simp only [w3Pow]; congr 1; omega
              · intro k hk; rw [if_neg (Ne.symm hk), rzero_mul]
              · intro k hk
                rw [sumFin_congr (g := fun _ => rzero) (fun k1 => by
                  by_cases h1 : d1 r = k1
                  · have h2 : k1 ≠ k := fun h2 => hk (h1.trans h2).symm
                    simp only [h2, ↓reduceIte, rmul_zero]
                  · simp only [h1, ↓reduceIte, rzero_mul]), sumFin_zero, rzero_mul]
            | _ + 3 => omega
          · by_cases h0 : d0 r = d0 c
            · have h2 : d2 r ≠ d2 c := fun h2 => h02 ⟨h0, h2⟩
              simp only [h2, ↓reduceIte, rmul_zero, rzero_mul, sumFin_zero]
            · simp only [h0, ↓reduceIte, rzero_mul, rmul_zero, sumFin_zero]
        · intro x2 hx2
          rw [sumFin_congr (g := fun _ => rzero) (fun x1 => by simp only [d0_pack3, d2_pack3, hx2, and_false, ↓reduceIte, rmul_zero]), sumFin_zero]
      · intro x0 hx0
        rw [sumFin_congr (g := fun _ => rzero) (fun x1 => by
          rw [sumFin_congr (g := fun _ => rzero) (fun x2 => by simp only [d0_pack3, hx0, false_and, ↓reduceIte, rmul_zero]), sumFin_zero]), sumFin_zero]
    · intro k hk; rw [if_neg (Ne.symm hk), rzero_mul]
  rw [hdiag]
  apply diagPoly3_in_C3 dz9W3_isPrimCubeRoot
  · apply diagPoly3_in_C2 dz9W3_isPrimCubeRoot
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 1 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
  · apply diagPoly3_in_C2 dz9W3_isPrimCubeRoot
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 1 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
  · apply diagPoly3_in_C2 dz9W3_isPrimCubeRoot
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)

private theorem v59_conj_Z1sq_in_C3 : InCH3 dz9W3 2 (matConj V59 (matMul (Z1_3 dz9W3) (Z1_3 dz9W3))) := by
  rw [V59, matConj_comp, matConj_mul u2_unitary, u2_conj_Z1, kron3_mul, matId_mul]
  have hCz2_u : IsUnitary (matMul Cz1 Cz1) := isUnitary_mul cz1_unitary cz1_unitary
  have hCz2_c2 : InCH1 dz9W3 1 (matMul Cz1 Cz1) := inC2_1_mul cz1_in_C2 cz1_in_C2
  have hW : matMul (matDag (matMul Cz1 Cz1)) (matConj (Z1Mat dz9W3) (matMul Cz1 Cz1)) = matSmul dz9W3 X1Mat := by
    have h1 : matConj (Z1Mat dz9W3) (matMul Cz1 Cz1) = matMul (matMul Cz1 Cz1) (matSmul dz9W3 X1Mat) := by
      rw [matConj_eq_iff_mul_eq (by rw [← weyl1_Z1 dz9W3]; exact weyl1_unitary dz9W3_isPrimCubeRoot ..)]
      have hZ : Z1Mat dz9W3 = mapMat z9ToDZ9 (Z1Mat Z9.w3) := matExt (by decide)
      have hX : matSmul dz9W3 (X1Mat : Mat DZ9 3) = mapMat z9ToDZ9 (matSmul Z9.w3 X1Mat) := matExt (by decide)
      rw [hZ, hX, cz1_sq_eq, scaleThird, matMul_smul, matSmul_mul, matSmul_mul, ← mapMat_mul, ← mapMat_mul, ← mapMat_mul]
      apply congrArg (matSmul DZ9.third); apply congrArg (mapMat z9ToDZ9); exact matExt (by decide)
    rw [h1, ← matMul_assoc, hCz2_u.1, matId_mul]
  rw [d1_conj_kron_mid (matMul Cz1 Cz1) hCz2_u (matSmul dz9W3 X1Mat) hW]
  apply clifford3_mul_left dz9W3_isPrimCubeRoot 1 (kron3_in_C2 dz9W3_isPrimCubeRoot (inCH1_id dz9W3_isPrimCubeRoot 1) hCz2_c2 (inCH1_id dz9W3_isPrimCubeRoot 1))
  let Gmid := kron3 (matId 3) G1 (matId 3)
  have hGmid_c2 : InCH3 dz9W3 1 Gmid := kron3_in_C2 dz9W3_isPrimCubeRoot (inCH1_id dz9W3_isPrimCubeRoot 1) g1_in_C2 (inCH1_id dz9W3_isPrimCubeRoot 1)
  rw [← clifford3_conj_iff dz9W3_isPrimCubeRoot 1 hGmid_c2]
  have hdiag : matConj Gmid
      (fun r c => if d0 r = d0 c ∧ d2 r = d2 c then
        (if (d0 c).val = 0 then matId 3 (d1 r) (d1 c) else matSmul dz9W3 X1Mat (d1 r) (d1 c)) else rzero) =
      diagPoly3 dz9W3 (fun x0 x1 _ => x0.val * x0.val * (x1.val + 1)) := by
    have hGX : matConj G1 (matSmul dz9W3 X1Mat) = matSmul dz9W3 (Z1Mat dz9W3) := by
      rw [matConj_smul_right, g1_conj_X1]
    rw [matConj_eq_iff_mul_eq hGmid_c2.1]
    apply matExt; intro r c; simp only [matMul, Gmid, diagPoly3, diagMat, monomialMat, id]
    rw [sumFin27_eq_triple, sumFin_single r]
    · simp only [↓reduceIte]
      rw [sumFin_single (d0 c)]
      · rw [sumFin_comm]; rw [sumFin_single (d2 c)]
        · simp only [kron3, matId, d0_pack3, d1_pack3, d2_pack3, ↓reduceIte, and_self]
          by_cases h02 : d0 r = d0 c ∧ d2 r = d2 c
          · rcases h02 with ⟨h0, h2⟩
            simp only [h0, h2, ↓reduceIte, CommRingTwoCancel.one_mul, rmul_one]
            rcases d0 c with ⟨v, hv⟩; match v with
            | 0 =>
              simp only [↓reduceIte, Nat.zero_mul, w3Pow_zero, CommRingTwoCancel.one_mul]
              rw [sumFin_single (d1 c)]
              · simp only [↓reduceIte, rmul_one]
              · intro x1 hx1; simp only [hx1, ↓reduceIte, rmul_zero]
            | 1 =>
              simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
              have heq := congrFun (congrFun ((matConj_eq_iff_mul_eq g1_unitary _ _).mp hGX) (d1 r)) (d1 c)
              simp only [matMul] at heq
              rw [heq]; simp only [matSmul, Z1Mat]
              rw [sumFin_single (d1 r)]
              · simp only [↓reduceIte]
                have hw : rmul dz9W3 (w3Pow dz9W3 (d1 r).val) = w3Pow dz9W3 (1 * 1 * ((d1 r).val + 1)) := by
                  change rmul (w3Pow dz9W3 1) (w3Pow dz9W3 (d1 r).val) = _
                  rw [w3Pow_add dz9W3_isPrimCubeRoot]; simp only [w3Pow]; congr 1; omega
                rw [hw]
              · intro k hk; rw [if_neg (Ne.symm hk), rmul_zero, rzero_mul]
            | 2 =>
              simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte]
              have heq := congrFun (congrFun ((matConj_eq_iff_mul_eq g1_unitary _ _).mp hGX) (d1 r)) (d1 c)
              simp only [matMul] at heq
              rw [heq]; simp only [matSmul, Z1Mat]
              rw [sumFin_single (d1 r)]
              · simp only [↓reduceIte]
                have hw : rmul dz9W3 (w3Pow dz9W3 (d1 r).val) = w3Pow dz9W3 (2 * 2 * ((d1 r).val + 1)) := by
                  change rmul (w3Pow dz9W3 1) (w3Pow dz9W3 (d1 r).val) = _
                  rw [w3Pow_add dz9W3_isPrimCubeRoot]; simp only [w3Pow]; congr 1; omega
                rw [hw]
              · intro k hk; rw [if_neg (Ne.symm hk), rmul_zero, rzero_mul]
            | _ + 3 => omega
          · by_cases h0 : d0 r = d0 c
            · have h2 : d2 r ≠ d2 c := fun h2 => h02 ⟨h0, h2⟩
              simp only [h2, ↓reduceIte, rmul_zero, rzero_mul, sumFin_zero]
            · simp only [h0, ↓reduceIte, rzero_mul, rmul_zero, sumFin_zero]
        · intro x2 hx2
          rw [sumFin_congr (g := fun _ => rzero) (fun x1 => by simp only [d0_pack3, d2_pack3, hx2, and_false, ↓reduceIte, rmul_zero]), sumFin_zero]
      · intro x0 hx0
        rw [sumFin_congr (g := fun _ => rzero) (fun x1 => by
          rw [sumFin_congr (g := fun _ => rzero) (fun x2 => by simp only [d0_pack3, hx0, false_and, ↓reduceIte, rmul_zero]), sumFin_zero]), sumFin_zero]
    · intro k hk; rw [if_neg (Ne.symm hk), rzero_mul]
  rw [hdiag]
  apply diagPoly3_in_C3 dz9W3_isPrimCubeRoot
  · apply diagPoly3_in_C2 dz9W3_isPrimCubeRoot
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 2 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 2 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
  · apply diagPoly3_in_C2 dz9W3_isPrimCubeRoot
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 2 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
  · apply diagPoly3_in_C2 dz9W3_isPrimCubeRoot
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)

-- ---- Step 4.4: `V59 Z2^k V59† ∈ C^(3)_3(3)` for `k = 1, 2` via exact permutation `R_k` ----

def permR (k : Fin 3) (i : Fin 27) : Fin 27 :=
  pack3 ⟨((d0 i).val + k.val * (d2 i).val + 2 * k.val * k.val) % 3, Nat.mod_lt _ (by decide)⟩
        (d1 i)
        (add3 (d2 i) k)

theorem permR_inv (k : Fin 3) (i : Fin 27) : permR (neg3 k) (permR k i) = i := by
  rw [← pack3_digits i]; simp only [permR, neg3, add3, d0_pack3, d1_pack3, d2_pack3]
  congr 1
  · apply Fin.ext
    exact (by decide : ∀ x y z : Fin 3,
      ((x.val + z.val * y.val + 2 * z.val * z.val) % 3 + (3 - z.val) % 3 * ((y.val + z.val) % 3) +
       2 * ((3 - z.val) % 3) * ((3 - z.val) % 3)) % 3 = x.val) (d0 i) (d2 i) k
  · apply Fin.ext
    exact (by decide : ∀ y z : Fin 3, ((y.val + z.val) % 3 + (3 - z.val) % 3) % 3 = y.val) (d2 i) k

theorem permR_inv2 (k : Fin 3) (i : Fin 27) : permR k (permR (neg3 k) i) = i := by
  rw [← pack3_digits i]; simp only [permR, neg3, add3, d0_pack3, d1_pack3, d2_pack3]
  congr 1
  · apply Fin.ext
    exact (by decide : ∀ x y z : Fin 3,
      ((x.val + (3 - z.val) % 3 * y.val + 2 * ((3 - z.val) % 3) * ((3 - z.val) % 3)) % 3 +
       z.val * ((y.val + (3 - z.val) % 3) % 3) + 2 * z.val * z.val) % 3 = x.val) (d0 i) (d2 i) k
  · apply Fin.ext
    exact (by decide : ∀ y z : Fin 3, ((y.val + (3 - z.val) % 3) % 3 + z.val) % 3 = y.val) (d2 i) k

def RMat (k : Fin 3) : Mat DZ9 27 := monomialMat (permR k) (fun _ => rone)

theorem rMat_unitary (k : Fin 3) : IsUnitary (RMat k) :=
  monomialMat_unitary (permR k) (permR (neg3 k)) _ (permR_inv k) (permR_inv2 k) (fun _ => isUnitScalar_one)

theorem rMat_dag (k : Fin 3) : matDag (RMat k) = RMat (neg3 k) := by
  rw [RMat, RMat, monomialMat_dag (permR k) (permR (neg3 k)) _ (permR_inv k) (permR_inv2 k)]
  congr 1

private def G2_3 : Mat DZ9 27 := kron3 (matId 3) (matId 3) G1

private theorem g2_3_in_C2 : InCH3 dz9W3 1 G2_3 :=
  kron3_in_C2 dz9W3_isPrimCubeRoot (inCH1_id dz9W3_isPrimCubeRoot 1) (inCH1_id dz9W3_isPrimCubeRoot 1) g1_in_C2

private theorem rMat_in_C2 (k : Fin 3) : InCH3 dz9W3 1 (RMat k) := by
  apply inC2_3_of_generators dz9W3_isPrimCubeRoot (rMat_unitary k)
  · have h : matConj (RMat k) X0_3 = X0_3 := by
      rw [matConj_eq_iff_mul_eq (rMat_unitary k)]
      have hX : X0_3 = (monomialMat (fun c => pack3 (add3 (d0 c) ⟨1, by decide⟩) (d1 c) (d2 c)) (fun _ => rone) : Mat DZ9 27) := by
        apply matExt; intro r c; rw [← weyl3_X0 dz9W3, weyl3_entry dz9W3_isPrimCubeRoot]
        simp only [monomialMat, Nat.zero_mul, Nat.add_zero, w3Pow_zero, add3_zero]
      rw [RMat, hX, monomialMat_mul, monomialMat_mul]
      congr 1; funext c; simp only [permR, add3, d0_pack3, d1_pack3, d2_pack3]; congr 1; apply Fin.ext
      exact (by decide : ∀ x y z : Fin 3, ((x.val + 1) % 3 + z.val * y.val + 2 * z.val * z.val) % 3 =
        ((x.val + z.val * y.val + 2 * z.val * z.val) % 3 + 1) % 3) (d0 c) (d2 c) k
    rw [h]; exact isWeyl3Proj_X0 dz9W3
  · have h : matConj (RMat k) X1_3 = X1_3 := by
      rw [matConj_eq_iff_mul_eq (rMat_unitary k)]
      have hX : X1_3 = (monomialMat (fun c => pack3 (d0 c) (add3 (d1 c) ⟨1, by decide⟩) (d2 c)) (fun _ => rone) : Mat DZ9 27) := by
        apply matExt; intro r c; rw [← weyl3_X1 dz9W3, weyl3_entry dz9W3_isPrimCubeRoot]
        simp only [monomialMat, Nat.zero_mul, Nat.add_zero, w3Pow_zero, add3_zero]
      rw [RMat, hX, monomialMat_mul, monomialMat_mul]
      congr 1; funext c; simp only [permR, d0_pack3, d1_pack3, d2_pack3]
    rw [h]; exact isWeyl3Proj_X1 dz9W3
  · have h : matConj (RMat k) X2_3 = weyl3 dz9W3 k ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ := by
      rw [matConj_eq_iff_mul_eq (rMat_unitary k)]
      have hX : X2_3 = (monomialMat (fun c => pack3 (d0 c) (d1 c) (add3 (d2 c) ⟨1, by decide⟩)) (fun _ => rone) : Mat DZ9 27) := by
        apply matExt; intro r c; rw [← weyl3_X2 dz9W3, weyl3_entry dz9W3_isPrimCubeRoot]
        simp only [monomialMat, Nat.zero_mul, Nat.add_zero, w3Pow_zero, add3_zero]
      have hW : weyl3 dz9W3 k ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ =
          monomialMat (fun c => pack3 (add3 (d0 c) k) (d1 c) (add3 (d2 c) ⟨1, by decide⟩)) (fun _ => rone) := by
        apply matExt; intro r c; rw [weyl3_entry dz9W3_isPrimCubeRoot]
        simp only [monomialMat, Nat.zero_mul, Nat.add_zero, w3Pow_zero, add3_zero]
      rw [RMat, hX, hW, monomialMat_mul, monomialMat_mul]
      congr 1; funext c; simp only [permR, add3, d0_pack3, d1_pack3, d2_pack3]; congr 1
      · apply Fin.ext
        exact (by decide : ∀ x y z : Fin 3, (x.val + z.val * ((y.val + 1) % 3) + 2 * z.val * z.val) % 3 =
          ((x.val + z.val * y.val + 2 * z.val * z.val) % 3 + z.val) % 3) (d0 c) (d2 c) k
      · apply Fin.ext
        exact (by decide : ∀ y z : Fin 3, ((y.val + 1) % 3 + z.val) % 3 = ((y.val + z.val) % 3 + 1) % 3) (d2 c) k
    rw [h]; exact isWeyl3Proj_weyl3 ..
  · have hZ0 : Z0_3 dz9W3 = diagMat (fun i => w3Pow dz9W3 (d0 i).val) := by
      apply matExt; intro r c; rw [← weyl3_Z0 dz9W3, weyl3_entry dz9W3_isPrimCubeRoot]
      simp only [diagMat, monomialMat, id, pack3_add3_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    rw [hZ0, RMat, monomialMat_conj_diag _ _ _ _ (permR_inv k) (permR_inv2 k) (fun _ => isUnitScalar_one)]
    have hEq : diagMat (fun i => w3Pow dz9W3 (d0 (permR (neg3 k) i)).val) =
        diagPoly3 dz9W3 (fun x0 _ x2 => (x0.val + (neg3 k).val * x2.val + 2 * (neg3 k).val * (neg3 k).val) % 3) := by
      apply matExt; intro r c; simp only [diagPoly3, diagMat, monomialMat, id, permR, d0_pack3]
    rw [hEq]
    exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ (2 * (neg3 k).val * (neg3 k).val) ⟨1, by decide⟩ ⟨0, by decide⟩ (neg3 k)
      (fun x0 x1 x2 => (by decide : ∀ a b c d : Fin 3,
        (a.val + (neg3 d).val * c.val + 2 * (neg3 d).val * (neg3 d).val) % 3 % 3 =
        (2 * (neg3 d).val * (neg3 d).val + 1 * a.val + 0 * b.val + (neg3 d).val * c.val) % 3) x0 x1 x2 k)
  · have hZ1 : Z1_3 dz9W3 = diagMat (fun i => w3Pow dz9W3 (d1 i).val) := by
      apply matExt; intro r c; rw [← weyl3_Z1 dz9W3, weyl3_entry dz9W3_isPrimCubeRoot]
      simp only [diagMat, monomialMat, id, pack3_add3_zero, Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [hZ1, RMat, monomialMat_conj_diag _ _ _ _ (permR_inv k) (permR_inv2 k) (fun _ => isUnitScalar_one)]
    have hEq : diagMat (fun i => w3Pow dz9W3 (d1 (permR (neg3 k) i)).val) = Z1_3 dz9W3 := by
      rw [hZ1]; congr 1; funext i; simp only [permR, d1_pack3]
    rw [hEq]; exact isWeyl3Proj_Z1 dz9W3
  · have hZ2 : Z2_3 dz9W3 = diagMat (fun i => w3Pow dz9W3 (d2 i).val) := by
      apply matExt; intro r c; rw [← weyl3_Z2 dz9W3, weyl3_entry dz9W3_isPrimCubeRoot]
      simp only [diagMat, monomialMat, id, pack3_add3_zero, Nat.one_mul, Nat.zero_mul, Nat.zero_add]
    rw [hZ2, RMat, monomialMat_conj_diag _ _ _ _ (permR_inv k) (permR_inv2 k) (fun _ => isUnitScalar_one)]
    have hEq : diagMat (fun i => w3Pow dz9W3 (d2 (permR (neg3 k) i)).val) =
        diagPoly3 dz9W3 (fun _ _ x2 => (x2.val + (neg3 k).val) % 3) := by
      apply matExt; intro r c; simp only [diagPoly3, diagMat, monomialMat, id, permR, add3, d2_pack3]
    rw [hEq]
    exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ (neg3 k).val ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
      (fun x0 x1 x2 => (by decide : ∀ a b c d : Fin 3,
        (c.val + (neg3 d).val) % 3 % 3 = ((neg3 d).val + 0 * a.val + 0 * b.val + 1 * c.val) % 3) x0 x1 x2 k)

private theorem u2_conj_Z2_pow (k : Fin 3) :
    matConj U2 (weyl3 dz9W3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ k) =
      matConj G2_3 (RMat k) := by
  have hG1_Z1k : ∀ m : Fin 3, matConj (matDag G1) (weyl1 dz9W3 ⟨0, by decide⟩ m) = weyl1 dz9W3 m ⟨0, by decide⟩ := by
    intro ⟨v, hv⟩; match v with
    | 0 => rw [weyl1_zero, matConj_id (isUnitary_dag g1_unitary)]
    | 1 => rw [weyl1_Z1, weyl1_X1, g1dag_conj_Z1]
    | 2 =>
      have hz2 : weyl1 dz9W3 ⟨0, by decide⟩ ⟨2, by decide⟩ = matMul (Z1Mat dz9W3) (Z1Mat dz9W3) := by
        rw [← weyl1_Z1 dz9W3, weyl1_mul dz9W3_isPrimCubeRoot]; simp [add3, w3Pow_zero, matSmul_one]
      have hx2 : weyl1 dz9W3 ⟨2, by decide⟩ ⟨0, by decide⟩ = matMul X1Mat X1Mat := by
        rw [← weyl1_X1 dz9W3, weyl1_mul dz9W3_isPrimCubeRoot]; simp [add3, w3Pow_zero, matSmul_one]
      rw [hz2, hx2, matConj_mul (isUnitary_dag g1_unitary), g1dag_conj_Z1]
    | _ + 3 => omega
  have hG1_Z0e : ∀ e : Fin 3, matConj G1 (weyl1 dz9W3 ⟨0, by decide⟩ e) = weyl1 dz9W3 (neg3 e) ⟨0, by decide⟩ := by
    intro ⟨v, hv⟩; match v with
    | 0 =>
      have hn : neg3 ⟨0, by decide⟩ = ⟨0, by decide⟩ := rfl
      rw [hn, weyl1_zero, matConj_id g1_unitary]
    | 1 => rw [weyl1_Z1, g1_conj_Z1]; rfl
    | 2 =>
      have hz2 : weyl1 dz9W3 ⟨0, by decide⟩ ⟨2, by decide⟩ = matMul (Z1Mat dz9W3) (Z1Mat dz9W3) := by
        rw [← weyl1_Z1 dz9W3, weyl1_mul dz9W3_isPrimCubeRoot]; simp [add3, w3Pow_zero, matSmul_one]
      rw [hz2, matConj_mul g1_unitary, g1_conj_Z1, weyl1_mul dz9W3_isPrimCubeRoot]
      simp only [add3, neg3, Nat.zero_mul, w3Pow_zero, matSmul_one]
    | _ + 3 => omega
  have hG3_fac : G3 = matMul G2_3 (kron3 G1 G1 (matId 3)) := by
    simp only [G3, G2_3, kron3_mul, matId_mul, matMul_id]
  have hmid : matConj (kron3 G1 G1 (matId 3)) (matConj D2 (weyl3 dz9W3 ⟨0, by decide⟩ ⟨0, by decide⟩ k ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)) = RMat k := by
    rw [matConj_eq_iff_mul_eq (kron3_unitary g1_unitary g1_unitary isUnitary_id)]
    have hD2Xk : matConj D2 (weyl3 dz9W3 ⟨0, by decide⟩ ⟨0, by decide⟩ k ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩) =
        monomialMat (fun c => pack3 (d0 c) (d1 c) (add3 (d2 c) k))
                    (fun c => w3Pow dz9W3 ((d0 c).val * ((add3 (d2 c) k).val * (add3 (d2 c) k).val + 2 * ((d2 c).val * (d2 c).val)))) := by
      have hXk : weyl3 dz9W3 ⟨0, by decide⟩ ⟨0, by decide⟩ k ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ =
          monomialMat (fun c => pack3 (d0 c) (d1 c) (add3 (d2 c) k)) (fun _ => rone) := by
        apply matExt; intro r c; rw [weyl3_entry dz9W3_isPrimCubeRoot]; simp only [monomialMat, Nat.zero_mul, Nat.add_zero, w3Pow_zero, add3_zero]
      rw [matConj, D2, diagMat_dag, hXk, diagMat, diagMat, monomialMat_mul, monomialMat_mul]
      congr 1; funext c
      simp only [id, d0_pack3, d1_pack3, d2_pack3, rmul_one, StarCommRing.star_mul, w3Pow_star dz9W3_isPrimCubeRoot]
      have hcomm : rmul (rmul (t3Phase (d1 c)) (w3Pow dz9W3 ((d0 c).val * (add3 (d2 c) k).val * (add3 (d2 c) k).val)))
                        (rmul (rstar (t3Phase (d1 c))) (w3Pow dz9W3 (2 * ((d0 c).val * (d2 c).val * (d2 c).val)))) =
                   rmul (rmul (rstar (t3Phase (d1 c))) (t3Phase (d1 c)))
                        (rmul (w3Pow dz9W3 ((d0 c).val * (add3 (d2 c) k).val * (add3 (d2 c) k).val))
                              (w3Pow dz9W3 (2 * ((d0 c).val * (d2 c).val * (d2 c).val)))) := by
        have hm : ∀ a b c d : DZ9, rmul (rmul a b) (rmul c d) = rmul (rmul c a) (rmul b d) := fun a b c d => by
          rw [CommRingTwoCancel.mul_assoc, ← CommRingTwoCancel.mul_assoc b c d,
              CommRingTwoCancel.mul_comm b c, CommRingTwoCancel.mul_assoc c b d, ← CommRingTwoCancel.mul_assoc,
              CommRingTwoCancel.mul_comm a c]
        exact hm ..
      rw [hcomm, t3Phase_unit (d1 c), CommRingTwoCancel.one_mul, w3Pow_add dz9W3_isPrimCubeRoot]
      simp only [w3Pow]; congr 1
      have : ((d0 c).val * (add3 (d2 c) k).val * (add3 (d2 c) k).val + 2 * ((d0 c).val * (d2 c).val * (d2 c).val)) % 3 =
          ((d0 c).val * ((add3 (d2 c) k).val * (add3 (d2 c) k).val + 2 * ((d2 c).val * (d2 c).val))) % 3 := by grind
      exact this
    rw [hD2Xk, RMat]
    apply matExt; intro r c; simp only [matMul, monomialMat]
    rw [sumFin_single (pack3 (d0 c) (d1 c) (add3 (d2 c) k)), sumFin_single (permR (neg3 k) r)]
    · rw [if_pos rfl, if_pos (permR_inv2 k r).symm, CommRingTwoCancel.one_mul]
      simp only [kron3, matId, permR, d0_pack3, d1_pack3, d2_pack3]
      by_cases h2 : d2 r = add3 (d2 c) k
      · have h2inv : d2 c = add3 (d2 r) (neg3 k) := by
          rw [h2]; apply Fin.ext
          exact (by decide : ∀ y z : Fin 3, y.val = ((y.val + z.val) % 3 + (3 - z.val) % 3) % 3) (d2 c) k
        rw [if_pos h2, if_pos h2inv.symm, rmul_one, rmul_one]
        let e : Fin 3 := ⟨((add3 (d2 c) k).val * (add3 (d2 c) k).val + 2 * ((d2 c).val * (d2 c).val)) % 3, Nat.mod_lt _ (by decide)⟩
        have heq_G1 := congrFun (congrFun ((matConj_eq_iff_mul_eq g1_unitary _ _).mp (hG1_Z0e e)) (d0 r)) (d0 c)
        simp only [matMul, weyl1] at heq_G1
        rw [sumFin_single (d0 c), sumFin_single ⟨((d0 r).val + (3 - (neg3 e).val) % 3) % 3, Nat.mod_lt _ (by decide)⟩] at heq_G1
        · simp only [Nat.add_zero, Nat.mod_eq_of_lt (d0 c).isLt, ↓reduceIte, Nat.zero_mul, w3Pow_zero] at heq_G1
          have hmod_r : (d0 r).val = (((d0 r).val + (3 - (neg3 e).val) % 3) % 3 + (neg3 e).val) % 3 :=
            (by decide : ∀ x y : Fin 3, x.val = ((x.val + (3 - (neg3 y).val) % 3) % 3 + (neg3 y).val) % 3) (d0 r) e
          rw [if_pos hmod_r, CommRingTwoCancel.one_mul] at heq_G1
          have hw_eq : w3Pow dz9W3 ((d0 c).val * ((add3 (d2 c) k).val * (add3 (d2 c) k).val + 2 * ((d2 c).val * (d2 c).val))) =
              w3Pow dz9W3 (e.val * (d0 c).val) := by
            simp only [w3Pow, e, add3]; congr 1
            exact (by decide : ∀ x y z : Fin 3,
              (x.val * ((y.val + z.val) % 3 * ((y.val + z.val) % 3) + 2 * (y.val * y.val))) % 3 =
              (((y.val + z.val) % 3 * ((y.val + z.val) % 3) + 2 * (y.val * y.val)) % 3 * x.val) % 3) (d0 c) (d2 c) k
          have hidx_eq : (⟨((d0 r).val + (3 - (neg3 e).val) % 3) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
              ⟨((d0 r).val + (neg3 k).val * (d2 r).val + 2 * (neg3 k).val * (neg3 k).val) % 3, Nat.mod_lt _ (by decide)⟩ := by
            apply Fin.ext; simp only [e, neg3, add3, h2]
            exact (by decide : ∀ x y z : Fin 3,
              (x.val + (3 - (3 - ((y.val + z.val) % 3 * ((y.val + z.val) % 3) + 2 * (y.val * y.val)) % 3) % 3) % 3) % 3 =
              (x.val + (3 - z.val) % 3 * ((y.val + z.val) % 3) + 2 * ((3 - z.val) % 3) * ((3 - z.val) % 3)) % 3) (d0 r) (d2 c) k
          rw [hw_eq, CommRingTwoCancel.mul_comm (G1 (d0 r) (d0 c)), CommRingTwoCancel.mul_assoc,
              heq_G1, hidx_eq, CommRingTwoCancel.mul_comm]
        · intro x hx
          have hne : (d0 r).val ≠ (x.val + (neg3 e).val) % 3 := fun hv => hx (Fin.ext (by
            exact (by decide : ∀ a b c : Fin 3, a.val = (b.val + (neg3 c).val) % 3 → b.val = (a.val + (3 - (neg3 c).val) % 3) % 3) (d0 r) x e hv))
          rw [if_neg hne, rzero_mul]
        · intro x hx
          have hne : x.val ≠ ((d0 c).val + 0) % 3 := fun hv => hx (Fin.ext (by have := (d0 c).isLt; omega))
          rw [if_neg hne, rmul_zero]
      · have h2inv : add3 (d2 r) (neg3 k) ≠ d2 c := fun heq => h2 (by
          rw [← heq]; apply Fin.ext
          exact (by decide : ∀ y z : Fin 3, y.val = ((y.val + (3 - z.val) % 3) % 3 + z.val) % 3) (d2 r) k)
        rw [if_neg h2, if_neg h2inv, rmul_zero, rzero_mul, rmul_zero]
    · intro x hx; rw [if_neg (fun heq => hx (by rw [heq, permR_inv])), rzero_mul]
    · intro x hx; rw [if_neg hx, rmul_zero]
  rw [U2, matConj_of_conj, G3, kron3_dag, weyl3, kron3_conj,
      weyl1_zero, matConj_id (isUnitary_dag g1_unitary), hG1_Z1k k,
      ← weyl1_zero dz9W3, ← weyl3, ← G3, hG3_fac, matConj_comp, hmid]

private theorem z2_diag_poly_in_C3 (k : Fin 3) :
    InCH3 dz9W3 2 (diagPoly3 dz9W3 (fun x0 x1 x2 =>
      let xp := (x0.val + k.val * x2.val + 2 * k.val * k.val) % 3
      (xp * xp + 2 * (x0.val * x0.val)) * x1.val)) := by
  have hk : k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ ∨ k = ⟨2, by decide⟩ := by
    rcases k with ⟨v, hv⟩; match v with
    | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl) | 2 => exact Or.inr (Or.inr rfl) | _ + 3 => omega
  rcases hk with rfl | rfl | rfl
  · have h0 : diagPoly3 dz9W3 (fun x0 x1 x2 =>
        let xp := (x0.val + 0 * x2.val + 2 * 0 * 0) % 3
        (xp * xp + 2 * (x0.val * x0.val)) * x1.val) = matId 27 := by
      apply matExt; intro r c; simp only [diagPoly3, diagMat, monomialMat, id, matId]
      by_cases h : r = c
      · rw [if_pos h, if_pos h]; simp only [w3Pow]
        have hm : (((d0 c).val + 0 * (d2 c).val + 2 * 0 * 0) % 3 * (((d0 c).val + 0 * (d2 c).val + 2 * 0 * 0) % 3) +
            2 * ((d0 c).val * (d0 c).val)) * (d1 c).val % 3 = 0 :=
          (by decide : ∀ x y z : Fin 3, ((x.val + 0 * z.val + 2 * 0 * 0) % 3 * ((x.val + 0 * z.val + 2 * 0 * 0) % 3) + 2 * (x.val * x.val)) * y.val % 3 = 0) (d0 c) (d1 c) (d2 c)
        rw [hm]; rfl
      · rw [if_neg h, if_neg h]
    rw [h0]; exact inCH3_id dz9W3_isPrimCubeRoot 2
  · apply diagPoly3_in_C3 dz9W3_isPrimCubeRoot
    · apply diagPoly3_in_C2 dz9W3_isPrimCubeRoot
      · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
      · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 1 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
      · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
    · apply diagPoly3_in_C2 dz9W3_isPrimCubeRoot
      · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 1 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
      · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
      · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
    · apply diagPoly3_in_C2 dz9W3_isPrimCubeRoot
      · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
      · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
      · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  · apply diagPoly3_in_C3 dz9W3_isPrimCubeRoot
    · apply diagPoly3_in_C2 dz9W3_isPrimCubeRoot
      · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
      · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 1 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
    · apply diagPoly3_in_C2 dz9W3_isPrimCubeRoot
      · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 1 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
      · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 1 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
    · apply diagPoly3_in_C2 dz9W3_isPrimCubeRoot
      · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
      · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 1 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
      · exact diagPoly3_affine_in_Weyl dz9W3_isPrimCubeRoot _ 0 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)

private theorem v59_conj_Z2_pow_in_C3 (k : Fin 3) :
    InCH3 dz9W3 2 (matConj V59 (weyl3 dz9W3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ k)) := by
  rw [V59, matConj_comp, u2_conj_Z2_pow k]
  let K := matConj G2_3 (RMat k)
  have hK_c2 : InCH3 dz9W3 1 K := (clifford3_conj_iff dz9W3_isPrimCubeRoot 0 g2_3_in_C2).mpr (rMat_in_C2 k)
  have hfac : matConj D1 K = matMul K (matConj G2_3 (matMul (matConj (matDag (RMat k)) D1) (matDag D1))) := by
    have hG2_D1 : matConj (matDag G2_3) D1 = D1 := by
      rw [matConj_eq_iff_mul_eq (isUnitary_dag g2_3_in_C2.1)]
      apply matExt; intro r c; simp only [matMul, D1, diagPoly3, diagMat, monomialMat, id]
      rw [sumFin_single c, sumFin_single r]
      · simp only [↓reduceIte, G2_3, kron3_dag, matDag_id, kron3, matId, fD1]
        by_cases h0 : d0 r = d0 c
        · by_cases h1 : d1 r = d1 c
          · rw [h0, h1, CommRingTwoCancel.mul_comm]
          · simp only [h1, ↓reduceIte, rmul_zero, rzero_mul]
        · simp only [h0, ↓reduceIte, rzero_mul, rmul_zero]
      · intro x hx; rw [if_neg (Ne.symm hx), rzero_mul]
      · intro x hx; rw [if_neg hx, rmul_zero]
    exact matConj_diag_conj_eq g2_3_in_C2.1 (rMat_unitary k) hG2_D1
  rw [hfac]
  apply clifford3_mul_left dz9W3_isPrimCubeRoot 1 hK_c2
  rw [clifford3_conj_iff dz9W3_isPrimCubeRoot 1 g2_3_in_C2]
  have hdiag : matMul (matConj (matDag (RMat k)) D1) (matDag D1) =
      diagPoly3 dz9W3 (fun x0 x1 x2 =>
        let xp := (x0.val + k.val * x2.val + 2 * k.val * k.val) % 3
        (xp * xp + 2 * (x0.val * x0.val)) * x1.val) := by
    rw [rMat_dag, RMat, D1, diagPoly3, diagMat_dag,
        monomialMat_conj_diag _ _ _ _ (permR_inv2 k) (permR_inv k) (fun _ => isUnitScalar_one), diagMat_mul]
    apply matExt; intro r c; simp only [diagPoly3, diagMat, monomialMat, id, permR, fD1, d0_pack3, d1_pack3]
    by_cases h : r = c
    · rw [if_pos h, if_pos h, w3Pow_star dz9W3_isPrimCubeRoot, w3Pow_add dz9W3_isPrimCubeRoot]
      simp only [w3Pow]; congr 1
      have hdist : ∀ a b t : Nat, (a * t + 2 * (b * t)) % 3 = ((a + 2 * b) * t) % 3 := fun a b t => by
        rw [Nat.add_mul, Nat.mul_assoc]
      exact hdist _ _ _
    · rw [if_neg h, if_neg h]
  rw [hdiag]
  exact z2_diag_poly_in_C3 k

/-- Exact 6/6 single-qutrit generators of `V59` lie in `C^(3)_3(3)`. -/
theorem v59_generators_in_C3 :
    InCH3 dz9W3 2 (matConj V59 X0_3) ∧
    InCH3 dz9W3 2 (matConj V59 X1_3) ∧
    InCH3 dz9W3 2 (matConj V59 X2_3) ∧
    InCH3 dz9W3 2 (matConj V59 (Z0_3 dz9W3)) ∧
    InCH3 dz9W3 2 (matConj V59 (Z1_3 dz9W3)) ∧
    InCH3 dz9W3 2 (matConj V59 (Z2_3 dz9W3)) :=
  ⟨inCH3_mono dz9W3_isPrimCubeRoot 1 v59_conj_X0_in_C2,
   inCH3_mono dz9W3_isPrimCubeRoot 1 v59_conj_X1_in_C2,
   inCH3_mono dz9W3_isPrimCubeRoot 1 v59_conj_X2_in_C2,
   inCH3_mono dz9W3_isPrimCubeRoot 1 v59_conj_Z0_in_C2,
   v59_conj_Z1_in_C3,
   by rw [← weyl3_Z2 dz9W3]; exact v59_conj_Z2_pow_in_C3 ⟨1, by decide⟩⟩

-- ---- Step 4.5: All 4 failing `(b1, b2) ∈ {1, 2}^2` witnesses via exact closed-form monomial `C_t` ----

private theorem cz1_conj_Z1_pow (b1 e : Fin 3) (hb1 : b1.val ≠ 0) :
    let Cm := if b1.val = 1 then Cz1 else matMul Cz1 Cz1
    let a : Fin 3 := ⟨(b1.val * e.val) % 3, Nat.mod_lt _ (by decide)⟩
    let p : Nat := if b1.val = 1 ∧ e.val = 1 then 1 else if b1.val = 2 ∧ e.val = 2 then 2 else 0
    matConj Cm (weyl1 dz9W3 ⟨0, by decide⟩ e) = matSmul (w3Pow dz9W3 p) (weyl1 dz9W3 a e) := by
  rcases b1 with ⟨bv, hbv⟩; rcases e with ⟨ev, hev⟩
  match bv with
  | 0 => exact absurd rfl hb1
  | 1 =>
    dsimp only; rw [if_pos rfl]
    match ev with
    | 0 =>
      have h := scaleThird_conj_eq_smul_weyl1 cz1_unitary (a1 := ⟨0, by decide⟩) (b1 := ⟨0, by decide⟩)
        (a2 := ⟨0, by decide⟩) (b2 := ⟨0, by decide⟩) (α := rone) (matExt (by decide))
      rw [z9ToDZ9.map_one] at h; exact h
    | 1 =>
      exact scaleThird_conj_eq_smul_weyl1 cz1_unitary (a1 := ⟨0, by decide⟩) (b1 := ⟨1, by decide⟩)
        (a2 := ⟨1, by decide⟩) (b2 := ⟨1, by decide⟩) (α := Z9.w3) (matExt (by decide))
    | 2 =>
      have h := scaleThird_conj_eq_smul_weyl1 cz1_unitary (a1 := ⟨0, by decide⟩) (b1 := ⟨2, by decide⟩)
        (a2 := ⟨2, by decide⟩) (b2 := ⟨2, by decide⟩) (α := rone) (matExt (by decide))
      rw [z9ToDZ9.map_one] at h; exact h
    | _ + 3 => omega
  | 2 =>
    have h2u : IsUnitary (scaleThird Cz1sq_int) := by rw [← cz1_sq_eq]; exact isUnitary_mul cz1_unitary cz1_unitary
    dsimp only; rw [if_neg (by decide), cz1_sq_eq]
    match ev with
    | 0 =>
      have h := scaleThird_conj_eq_smul_weyl1 h2u (a1 := ⟨0, by decide⟩) (b1 := ⟨0, by decide⟩)
        (a2 := ⟨0, by decide⟩) (b2 := ⟨0, by decide⟩) (α := rone) (matExt (by decide))
      rw [z9ToDZ9.map_one] at h; exact h
    | 1 =>
      have h := scaleThird_conj_eq_smul_weyl1 h2u (a1 := ⟨0, by decide⟩) (b1 := ⟨1, by decide⟩)
        (a2 := ⟨2, by decide⟩) (b2 := ⟨1, by decide⟩) (α := rone) (matExt (by decide))
      rw [z9ToDZ9.map_one] at h; exact h
    | 2 =>
      exact scaleThird_conj_eq_smul_weyl1 h2u (a1 := ⟨0, by decide⟩) (b1 := ⟨2, by decide⟩)
        (a2 := ⟨1, by decide⟩) (b2 := ⟨2, by decide⟩) (α := rmul Z9.w3 Z9.w3) (matExt (by decide))
    | _ + 3 => omega
  | _ + 3 => omega

private def v59FailCtExp (b1 b2 : Fin 3) (y : Fin 27) : Nat :=
  let e : Fin 3 := ⟨((d0 y).val + 2 * b2.val * (d2 y).val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  let a : Fin 3 := ⟨(b1.val * e.val) % 3, Nat.mod_lt _ (by decide)⟩
  let p : Nat := if b1.val = 1 ∧ e.val = 1 then 1 else if b1.val = 2 ∧ e.val = 2 then 2 else 0
  let ny0 := add3 (d0 y) ⟨1, by decide⟩
  let ny1 := add3 (d1 y) a
  p + e.val * (d1 y).val + ny0.val * ny0.val * ny1.val + 2 * ((d0 y).val * (d0 y).val * (d1 y).val)

private def v59FailCtInv (b1 b2 : Fin 3) (y : Fin 27) : Fin 27 :=
  let y0 := add3 (d0 y) ⟨2, by decide⟩
  let ev := (y0.val + 2 * b2.val * (d2 y).val + 1) % 3
  let av : Fin 3 := ⟨(b1.val * ev) % 3, Nat.mod_lt _ (by decide)⟩
  pack3 y0 (add3 (d1 y) (neg3 av)) (d2 y)

private def v59FailMExp (b1 b2 : Fin 3) (c : Fin 27) : Nat :=
  let ci := v59FailCtInv b1 b2 c
  v59FailCtExp b1 b2 (pack3 (add3 (d0 ci) ⟨1, by decide⟩) (d1 ci) (d2 ci)) + 2 * v59FailCtExp b1 b2 ci

private theorem v59FailMExp_cross_ne (b1 b2 : Fin 3) (hb1 : b1.val ≠ 0) (hb2 : b2.val ≠ 0) :
    (v59FailMExp b1 b2 ⟨0, by decide⟩ + v59FailMExp b1 b2 ⟨10, by decide⟩) % 3 ≠
    (v59FailMExp b1 b2 ⟨9, by decide⟩ + v59FailMExp b1 b2 ⟨1, by decide⟩) % 3 := by
  revert b1 b2 hb1 hb2; decide

/-- Exact refutation of ALL 4 failing `(b1, b2) ∈ {1, 2}^2` conjugates `V59 (Z1^{b1} Z2^{b2}) V59† ∉ C^(3)_3(3)`. -/
theorem v59_conj_Z1Z2_not_in_C3 (b1 b2 : Fin 3) (hb1 : b1.val ≠ 0) (hb2 : b2.val ≠ 0) :
    ¬ InCH3 dz9W3 2 (matConj V59 (weyl3 dz9W3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ b1 b2)) := by
  intro hC3
  -- Conjugate by `G2_3† = I ⊗ I ⊗ G1† ∈ C^(2)_3(3)` (preserves `C^(3)_3(3)` and commutes with `D1`, `X0`, `I ⊗ Cz1^{b1} ⊗ I`)!
  have hBt_C3 : InCH3 dz9W3 2 (matConj (matDag G2_3) (matConj V59 (weyl3 dz9W3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ b1 b2))) :=
    (clifford3_conj_iff dz9W3_isPrimCubeRoot 1 (inC2_3_dag dz9W3_isPrimCubeRoot g2_3_in_C2)).mpr hC3
  let Cm := if b1.val = 1 then Cz1 else matMul Cz1 Cz1
  have hCm_u : IsUnitary Cm := by
    simp only [Cm]; split; exact cz1_unitary; exact isUnitary_mul cz1_unitary cz1_unitary
  have hBt_eq : matConj (matDag G2_3) (matConj V59 (weyl3 dz9W3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ b1 b2)) =
      matConj D1 (matMul (kron3 (matId 3) Cm (matId 3)) (RMat b2)) := by
    have hsplit : weyl3 dz9W3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ b1 b2 =
        matMul (weyl3 dz9W3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ b1 ⟨0, by decide⟩)
               (weyl3 dz9W3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ b2) := by
      rw [weyl3_mul dz9W3_isPrimCubeRoot]; simp only [add3, Nat.mul_zero, Nat.add_zero, Nat.zero_add, w3Pow_zero, matSmul_one]
      congr 1 <;> exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
    have hU2_Z1b1 : matConj U2 (weyl3 dz9W3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ b1 ⟨0, by decide⟩) =
        kron3 (matId 3) Cm (matId 3) := by
      have hbv := b1.isLt
      by_cases h1 : b1.val = 1
      · have hb1eq : b1 = ⟨1, by decide⟩ := Fin.ext h1
        dsimp only [Cm]; rw [hb1eq, if_pos rfl, weyl3_Z1]; exact u2_conj_Z1
      · have h2 : b1.val = 2 := by omega
        have hb1eq : b1 = ⟨2, by decide⟩ := Fin.ext h2
        have hsq : weyl3 dz9W3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ =
            matMul (Z1_3 dz9W3) (Z1_3 dz9W3) := by
          rw [← weyl3_Z1 dz9W3, weyl3_mul dz9W3_isPrimCubeRoot]; simp [add3, w3Pow_zero, matSmul_one]
        dsimp only [Cm]; rw [hb1eq, if_neg (by decide : (2 : Nat) ≠ 1), hsq, matConj_mul u2_unitary, u2_conj_Z1, kron3_mul, matId_mul]
    have hG2_D1 : matConj (matDag G2_3) D1 = D1 := by
      rw [matConj_eq_iff_mul_eq (isUnitary_dag g2_3_in_C2.1)]
      apply matExt; intro r c; simp only [matMul, D1, diagPoly3, diagMat, monomialMat, id]
      rw [sumFin_single c, sumFin_single r]
      · simp only [↓reduceIte, G2_3, kron3_dag, matDag_id, kron3, matId, fD1]
        by_cases h0 : d0 r = d0 c
        · by_cases h1 : d1 r = d1 c
          · rw [h0, h1, CommRingTwoCancel.mul_comm]
          · simp only [h1, ↓reduceIte, rmul_zero, rzero_mul]
        · simp only [h0, ↓reduceIte, rzero_mul, rmul_zero]
      · intro x hx; rw [if_neg (Ne.symm hx), rzero_mul]
      · intro x hx; rw [if_neg hx, rmul_zero]
    have hG2_Cm : matConj (matDag G2_3) (kron3 (matId 3) Cm (matId 3)) = kron3 (matId 3) Cm (matId 3) := by
      simp only [G2_3, kron3_dag, matDag_id, kron3_conj, matConj_id_left, matConj_id (isUnitary_dag g1_unitary)]
    rw [hsplit, V59, matConj_comp, matConj_mul u2_unitary, hU2_Z1b1, u2_conj_Z2_pow b2]
    rw [matConj_conj_distrib (isUnitary_dag g2_3_in_C2.1), hG2_D1,
        matConj_mul (isUnitary_dag g2_3_in_C2.1), hG2_Cm,
        ← matConj_comp, g2_3_in_C2.1.1, matConj_id_left]
  rw [hBt_eq] at hBt_C3
  let Bt := matConj D1 (matMul (kron3 (matId 3) Cm (matId 3)) (RMat b2))
  have hCt_C2 : InCH3 dz9W3 1 (matConj Bt X0_3) := hBt_C3.2 X0_3 (isWeyl3Proj_X0 dz9W3)
  have hMt_C1 : IsWeyl3Proj dz9W3 (matConj (matConj Bt X0_3) X0_3) := hCt_C2.2 X0_3 (isWeyl3Proj_X0 dz9W3)
  -- Closed-form monomial expression for `Ct = Bt X0 Bt†`!
  let eFn (y : Fin 27) : Fin 3 := ⟨((d0 y).val + 2 * b2.val * (d2 y).val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  let aFn (y : Fin 27) : Fin 3 := ⟨(b1.val * (eFn y).val) % 3, Nat.mod_lt _ (by decide)⟩
  let pFn (y : Fin 27) : Nat :=
    let ev := (eFn y).val
    if b1.val = 1 ∧ ev = 1 then 1 else if b1.val = 2 ∧ ev = 2 then 2 else 0
  let ctPerm (y : Fin 27) : Fin 27 :=
    pack3 (add3 (d0 y) ⟨1, by decide⟩) (add3 (d1 y) (aFn y)) (d2 y)
  let ctInv (y : Fin 27) : Fin 27 :=
    let y0 := add3 (d0 y) ⟨2, by decide⟩
    let ev := (y0.val + 2 * b2.val * (d2 y).val + 1) % 3
    let av : Fin 3 := ⟨(b1.val * ev) % 3, Nat.mod_lt _ (by decide)⟩
    pack3 y0 (add3 (d1 y) (neg3 av)) (d2 y)
  let ctPh (y : Fin 27) : DZ9 :=
    let ny0 := add3 (d0 y) ⟨1, by decide⟩
    let ny1 := add3 (d1 y) (aFn y)
    w3Pow dz9W3 (pFn y + (eFn y).val * (d1 y).val + ny0.val * ny0.val * ny1.val + 2 * ((d0 y).val * (d0 y).val * (d1 y).val))
  have hCt_invL : ∀ y : Fin 27, ctInv (ctPerm y) = y := by
    intro y; rw [← pack3_digits y]; simp only [ctInv, ctPerm, aFn, eFn, add3, neg3, d0_pack3, d1_pack3, d2_pack3]
    congr 1
    · apply Fin.ext; exact (by decide : ∀ x : Fin 3, ((x.val + 1) % 3 + 2) % 3 = x.val) (d0 y)
    · apply Fin.ext
      exact (by decide : ∀ u v w p q : Fin 3,
        ((v.val + p.val * ((u.val + 2 * q.val * w.val + 1) % 3) % 3) % 3 +
          (3 - p.val * ((((u.val + 1) % 3 + 2) % 3 + 2 * q.val * w.val + 1) % 3) % 3) % 3) % 3 = v.val)
        (d0 y) (d1 y) (d2 y) b1 b2
  have hCt_invR : ∀ y : Fin 27, ctPerm (ctInv y) = y := by
    intro y; rw [← pack3_digits y]; simp only [ctInv, ctPerm, aFn, eFn, add3, neg3, d0_pack3, d1_pack3, d2_pack3]
    congr 1
    · apply Fin.ext; exact (by decide : ∀ x : Fin 3, ((x.val + 2) % 3 + 1) % 3 = x.val) (d0 y)
    · apply Fin.ext
      exact (by decide : ∀ u v w p q : Fin 3,
        ((v.val + (3 - p.val * (((u.val + 2) % 3 + 2 * q.val * w.val + 1) % 3) % 3) % 3) % 3 +
          p.val * (((u.val + 2) % 3 + 2 * q.val * w.val + 1) % 3) % 3) % 3 = v.val)
        (d0 y) (d1 y) (d2 y) b1 b2
  have hCt_eq : matConj Bt X0_3 = monomialMat ctPerm ctPh := by
    -- Compute step-by-step: `D1† X0 D1` -> `R_{b2} (...) R_{b2}†` -> `(I ⊗ Cm ⊗ I) (...) (I ⊗ Cm† ⊗ I)` -> `D1 (...) D1†`!
    have hX0_mon : X0_3 = (monomialMat (fun c => pack3 (add3 (d0 c) ⟨1, by decide⟩) (d1 c) (d2 c)) (fun _ => rone) : Mat DZ9 27) := by
      apply matExt; intro r c; rw [← weyl3_X0 dz9W3, weyl3_entry dz9W3_isPrimCubeRoot]
      simp only [monomialMat, Nat.zero_mul, Nat.add_zero, w3Pow_zero, add3_zero]
    have hstep1 : matConj (matDag D1) X0_3 =
        monomialMat (fun c => pack3 (add3 (d0 c) ⟨1, by decide⟩) (d1 c) (d2 c))
                    (fun c => w3Pow dz9W3 (((d0 c).val + 2) * (d1 c).val)) := by
      rw [matConj, matDag_dag, D1, diagPoly3, diagMat_dag, hX0_mon, diagMat, diagMat, monomialMat_mul, monomialMat_mul]
      congr 1; funext c; simp only [fD1, d0_pack3, d1_pack3, rmul_one, w3Pow_star dz9W3_isPrimCubeRoot, w3Pow_add dz9W3_isPrimCubeRoot]
      simp only [w3Pow, add3]; congr 1
      exact (by decide : ∀ x y : Fin 3, (2 * ((x.val + 1) % 3 * ((x.val + 1) % 3) * y.val) + x.val * x.val * y.val) % 3 = ((x.val + 2) * y.val) % 3) (d0 c) (d1 c)
    have hstep2 : matConj (RMat b2) (matConj (matDag D1) X0_3) =
        monomialMat (fun c => pack3 (add3 (d0 c) ⟨1, by decide⟩) (d1 c) (d2 c))
                    (fun c => w3Pow dz9W3 ((eFn c).val * (d1 c).val)) := by
      rw [hstep1, matConj, rMat_dag, RMat, RMat, monomialMat_mul, monomialMat_mul]
      congr 1
      · funext c; simp only [permR, neg3, add3, d0_pack3, d1_pack3, d2_pack3]; congr 1
        · apply Fin.ext
          exact (by decide : ∀ x z q : Fin 3,
            ((((x.val + (3 - q.val) % 3 * z.val + 2 * ((3 - q.val) % 3) * ((3 - q.val) % 3)) % 3 + 1) % 3 +
              q.val * ((z.val + (3 - q.val) % 3) % 3) + 2 * q.val * q.val) % 3) = (x.val + 1) % 3) (d0 c) (d2 c) b2
        · apply Fin.ext
          exact (by decide : ∀ z q : Fin 3, ((z.val + (3 - q.val) % 3) % 3 + q.val) % 3 = z.val) (d2 c) b2
      · funext c; simp only [permR, neg3, add3, eFn, d0_pack3, d1_pack3, CommRingTwoCancel.one_mul, rmul_one]
        simp only [w3Pow]; congr 1
        exact (by decide : ∀ x y z q : Fin 3, q.val ≠ 0 →
          (((x.val + (3 - q.val) % 3 * z.val + 2 * ((3 - q.val) % 3) * ((3 - q.val) % 3)) % 3 + 2) * y.val) % 3 =
          ((x.val + 2 * q.val * z.val + 1) % 3 * y.val) % 3) (d0 c) (d1 c) (d2 c) b2 hb2
    have hstep3 : matConj (kron3 (matId 3) Cm (matId 3)) (matConj (RMat b2) (matConj (matDag D1) X0_3)) =
        monomialMat ctPerm (fun c => w3Pow dz9W3 (pFn c + (eFn c).val * (d1 c).val)) := by
      rw [hstep2, matConj_eq_iff_mul_eq (kron3_unitary isUnitary_id hCm_u isUnitary_id)]
      apply matExt; intro r c; simp only [matMul, monomialMat]
      rw [sumFin_single (pack3 (add3 (d0 c) ⟨1, by decide⟩) (d1 c) (d2 c))]
      · rw [if_pos rfl, sumFin27_eq_triple]
        rw [sumFin_single (d0 c)]
        · rw [sumFin_comm]; rw [sumFin_single (d2 c)]
          · simp only [kron3, matId, ctPerm, d0_pack3, d1_pack3, d2_pack3, ↓reduceIte, CommRingTwoCancel.one_mul, rmul_one]
            by_cases h02 : d0 r = add3 (d0 c) ⟨1, by decide⟩ ∧ d2 r = d2 c
            · rcases h02 with ⟨h0, h2⟩
              rw [if_pos h0, if_pos h2, CommRingTwoCancel.one_mul, rmul_one]
              have hcm_eq := congrFun (congrFun ((matConj_eq_iff_mul_eq hCm_u _ _).mp (cz1_conj_Z1_pow b1 (eFn c) hb1)) (d1 r)) (d1 c)
              simp only [matMul, matSmul, weyl1] at hcm_eq
              rw [sumFin_single (d1 c)] at hcm_eq
              · simp only [Nat.add_zero, Nat.mod_eq_of_lt (d1 c).isLt, ↓reduceIte] at hcm_eq
                rw [hcm_eq]
                apply sumFin_congr; intro x1
                have he_eq : eFn (pack3 (d0 c) x1 (d2 c)) = eFn c := by
                  simp only [eFn, d0_pack3, d2_pack3]
                have ha_eq : aFn (pack3 (d0 c) x1 (d2 c)) = aFn c := by
                  simp only [aFn, he_eq]
                have hp_eq : pFn (pack3 (d0 c) x1 (d2 c)) = pFn c := by
                  simp only [pFn, he_eq]
                have hiff : r = pack3 (add3 (d0 c) ⟨1, by decide⟩) (add3 x1 (aFn c)) (d2 c) ↔
                    (d1 r).val = (x1.val + (aFn c).val) % 3 := by
                  constructor
                  · intro hr; rw [hr, d1_pack3]; rfl
                  · intro hv; rw [← pack3_digits r, h0, h2]; congr 1; exact Fin.ext hv
                rw [he_eq, ha_eq, hp_eq]
                by_cases hx : (d1 r).val = (x1.val + (aFn c).val) % 3
                · rw [if_pos hx, if_pos (hiff.mpr hx), w3Pow_add dz9W3_isPrimCubeRoot]
                · rw [if_neg hx, if_neg (fun h' => hx (hiff.mp h')), rmul_zero, rzero_mul]
              · intro k hk
                have hne : k.val ≠ ((d1 c).val + 0) % 3 := fun hv => hk (Fin.ext (by have := (d1 c).isLt; omega))
                rw [if_neg hne, rmul_zero]
            · have hL0 : rmul (rmul (rmul (if d0 r = add3 (d0 c) ⟨1, by decide⟩ then rone else rzero) (Cm (d1 r) (d1 c)))
                  (if d2 r = d2 c then rone else rzero)) (w3Pow dz9W3 ((eFn c).val * (d1 c).val)) = rzero := by
                by_cases h0 : d0 r = add3 (d0 c) ⟨1, by decide⟩
                · have h2 : d2 r ≠ d2 c := fun h2 => h02 ⟨h0, h2⟩
                  simp only [h2, ↓reduceIte, rmul_zero, rzero_mul]
                · simp only [h0, ↓reduceIte, rzero_mul]
              rw [hL0]
              rw [sumFin_congr (g := fun _ => rzero) (fun x1 => by
                have hne : r ≠ pack3 (add3 (d0 c) ⟨1, by decide⟩) (add3 x1 (aFn (pack3 (d0 c) x1 (d2 c)))) (d2 c) := fun hr =>
                  h02 ⟨by rw [hr, d0_pack3], by rw [hr, d2_pack3]⟩
                rw [if_neg hne, rzero_mul]), sumFin_zero]
          · intro x2 hx2
            rw [sumFin_congr (g := fun _ => rzero) (fun x1 => by simp only [kron3, matId, d2_pack3, hx2, ↓reduceIte, rmul_zero]), sumFin_zero]
        · intro x0 hx0
          rw [sumFin_congr (g := fun _ => rzero) (fun x1 => by
            rw [sumFin_congr (g := fun _ => rzero) (fun x2 => by simp only [kron3, matId, d0_pack3, hx0, ↓reduceIte, rzero_mul, rmul_zero]), sumFin_zero]),
            sumFin_zero]
      · intro k hk; rw [if_neg hk, rmul_zero]
    -- Now assemble `matConj Bt X0 = D1 * step3 * D1†`!
    have hBt_comp : matConj Bt X0_3 =
        matConj D1 (matConj (kron3 (matId 3) Cm (matId 3)) (matConj (RMat b2) (matConj (matDag D1) X0_3))) := by
      simp only [Bt, matConj_of_conj, matConj_comp]
    rw [hBt_comp, hstep3, matConj, D1, diagPoly3, diagMat_dag, diagMat, diagMat, monomialMat_mul, monomialMat_mul]
    congr 1; funext c
    simp only [ctPerm, ctPh, fD1, d0_pack3, d1_pack3,
               w3Pow_star dz9W3_isPrimCubeRoot, w3Pow_add dz9W3_isPrimCubeRoot]
    simp only [w3Pow]; congr 1
    exact (by intro a b c d; omega : ∀ a b c d : Nat, (a + (b + c) + d) % 3 = (b + c + a + d) % 3) _ _ _ _
  -- Now `Mt = Ct X0 Ct†` is a pure monomial matrix!
  rw [hCt_eq] at hMt_C1
  have hX0_mon : X0_3 = (monomialMat (fun c => pack3 (add3 (d0 c) ⟨1, by decide⟩) (d1 c) (d2 c)) (fun _ => rone) : Mat DZ9 27) := by
    apply matExt; intro r c; rw [← weyl3_X0 dz9W3, weyl3_entry dz9W3_isPrimCubeRoot]
    simp only [monomialMat, Nat.zero_mul, Nat.add_zero, w3Pow_zero, add3_zero]
  have hMt_eq : matConj (monomialMat ctPerm ctPh) X0_3 =
      monomialMat (fun c => ctPerm (pack3 (add3 (d0 (ctInv c)) ⟨1, by decide⟩) (d1 (ctInv c)) (d2 (ctInv c))))
                  (fun c => rmul (ctPh (pack3 (add3 (d0 (ctInv c)) ⟨1, by decide⟩) (d1 (ctInv c)) (d2 (ctInv c))))
                                 (rstar (ctPh (ctInv c)))) := by
    rw [matConj, monomialMat_dag ctPerm ctInv ctPh hCt_invL hCt_invR, hX0_mon, monomialMat_mul, monomialMat_mul]
    congr 1; funext c; simp only [rmul_one]
  rw [hMt_eq] at hMt_C1
  let mPerm := fun c : Fin 27 => ctPerm (pack3 (add3 (d0 (ctInv c)) ⟨1, by decide⟩) (d1 (ctInv c)) (d2 (ctInv c)))
  have hmPh_eq : ∀ c : Fin 27,
      rmul (ctPh (pack3 (add3 (d0 (ctInv c)) ⟨1, by decide⟩) (d1 (ctInv c)) (d2 (ctInv c))))
           (rstar (ctPh (ctInv c))) = w3Pow dz9W3 (v59FailMExp b1 b2 c) := fun c => by
    dsimp only [ctPh]
    rw [w3Pow_star dz9W3_isPrimCubeRoot, w3Pow_add dz9W3_isPrimCubeRoot]; rfl
  have hw_nz : ∀ n : Nat, w3Pow dz9W3 n ≠ rzero := fun n hz => by
    have hu := w3Pow_unit dz9W3_isPrimCubeRoot n
    unfold IsUnitScalar at hu; rw [hz, rmul_zero] at hu
    exact (by decide : (rzero : DZ9) ≠ rone) hu
  have hw_ne : ∀ m n : Nat, m % 3 ≠ n % 3 → w3Pow dz9W3 m ≠ w3Pow dz9W3 n := fun m n hne heq => by
    have hsub : rmul (rsub (w3Pow dz9W3 m) (w3Pow dz9W3 n)) rone = rzero := by
      rw [rmul_one, heq, rsub_self]
    exact (by decide : (rone : DZ9) ≠ rzero) (w3Pow_sub_cancel dz9W3_isPrimCubeRoot hne hsub)
  refine not_isWeyl3Proj_of_phase_cross_ratio dz9W3_isPrimCubeRoot
    (mPerm ⟨0, by decide⟩) (mPerm ⟨1, by decide⟩) (mPerm ⟨9, by decide⟩) (mPerm ⟨10, by decide⟩)
    ?_ ?_ ?_ ?_ ?_ hMt_C1
  · simp only [monomialMat, mPerm, ↓reduceIte, hmPh_eq]; exact hw_nz _
  · simp only [monomialMat, mPerm, ↓reduceIte, hmPh_eq]; exact hw_nz _
  · simp only [monomialMat, mPerm, ↓reduceIte, hmPh_eq]; exact hw_nz _
  · simp only [monomialMat, mPerm, ↓reduceIte, hmPh_eq]; exact hw_nz _
  · simp only [monomialMat, mPerm, ↓reduceIte, hmPh_eq, w3Pow_add dz9W3_isPrimCubeRoot]
    exact hw_ne _ _ (v59FailMExp_cross_ne b1 b2 hb1 hb2)

/-- Explicit minimal failing conjugate: `V59 (Z1 Z2) V59† ∉ C^(3)_3(3)` (hence `V59 ∉ C^(4)_3(3)`). -/
theorem v59_Z1Z2_not_in_C3 :
    ¬ InCH3 dz9W3 2 (matConj V59 (weyl3 dz9W3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩)) :=
  v59_conj_Z1Z2_not_in_C3 ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)

-- ---- Step 4.6: Full 729-Pauli Characterization (`405 / 729 = 5 / 9`) ----

/-- Exact 729-Pauli characterization of `S_3(V59)`:
    `V59 (X^{a} Z^{b}) V59† ∈ C^(3)_3(3)` iff `b_1 = 0 ∨ b_2 = 0` (`405 / 729 = 5 / 9`). -/
theorem v59_pauli_in_C3_iff (a0 a1 a2 b0 b1 b2 : Fin 3) :
    InCH3 dz9W3 2 (matConj V59 (weyl3 dz9W3 a0 a1 a2 b0 b1 b2)) ↔ (b1.val = 0 ∨ b2.val = 0) := by
  -- Factor `weyl3 a0 a1 a2 b0 b1 b2 = P_C2 * weyl3 0 0 0 0 b1 b2`, where `V59 P_C2 V59† ∈ C^(2)_3(3)`!
  have hfac : weyl3 dz9W3 a0 a1 a2 b0 b1 b2 =
      matMul (weyl3 dz9W3 a0 a1 a2 b0 ⟨0, by decide⟩ ⟨0, by decide⟩)
             (weyl3 dz9W3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ b1 b2) := by
    rw [weyl3_mul dz9W3_isPrimCubeRoot]; simp only [add3, Nat.mul_zero, Nat.add_zero, Nat.zero_add, w3Pow_zero, matSmul_one]
    congr 1 <;> exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
  have hC2_left : InCH3 dz9W3 1 (matConj V59 (weyl3 dz9W3 a0 a1 a2 b0 ⟨0, by decide⟩ ⟨0, by decide⟩)) := by
    have hpow : ∀ (P : Mat DZ9 27), InCH3 dz9W3 1 (matConj V59 P) → ∀ k : Fin 3,
        InCH3 dz9W3 1 (matConj V59 (match k.val with | 0 => matId 27 | 1 => P | _ => matMul P P)) := by
      intro P hP ⟨k, hk⟩; match k with
      | 0 => change InCH3 dz9W3 1 (matConj V59 (matId 27)); rw [matConj_id v59_unitary]; exact inCH3_id dz9W3_isPrimCubeRoot 1
      | 1 => exact hP
      | 2 => change InCH3 dz9W3 1 (matConj V59 (matMul P P)); rw [matConj_mul v59_unitary]; exact inC2_3_mul hP hP
      | _ + 3 => omega
    have hde : weyl3 dz9W3 a0 a1 a2 b0 ⟨0, by decide⟩ ⟨0, by decide⟩ =
        matMul (matMul (matMul (match a0.val with | 0 => matId 27 | 1 => X0_3 | _ => matMul X0_3 X0_3)
                               (match b0.val with | 0 => matId 27 | 1 => Z0_3 dz9W3 | _ => matMul (Z0_3 dz9W3) (Z0_3 dz9W3)))
                       (match a1.val with | 0 => matId 27 | 1 => X1_3 | _ => matMul X1_3 X1_3))
               (match a2.val with | 0 => matId 27 | 1 => X2_3 | _ => matMul X2_3 X2_3) := by
      have hx : ∀ k : Fin 3, weyl1 dz9W3 k ⟨0, by decide⟩ = (match k.val with | 0 => matId 3 | 1 => X1Mat | _ => matMul X1Mat X1Mat) := by
        intro ⟨v, hv⟩; match v with
        | 0 => exact weyl1_zero dz9W3
        | 1 => exact weyl1_X1 dz9W3
        | 2 => rw [← weyl1_X1 dz9W3, weyl1_mul dz9W3_isPrimCubeRoot]; simp [add3, w3Pow_zero, matSmul_one]
        | _ + 3 => omega
      have hz : ∀ k : Fin 3, weyl1 dz9W3 ⟨0, by decide⟩ k = (match k.val with | 0 => matId 3 | 1 => Z1Mat dz9W3 | _ => matMul (Z1Mat dz9W3) (Z1Mat dz9W3)) := by
        intro ⟨v, hv⟩; match v with
        | 0 => exact weyl1_zero dz9W3
        | 1 => exact weyl1_Z1 dz9W3
        | 2 => rw [← weyl1_Z1 dz9W3, weyl1_mul dz9W3_isPrimCubeRoot]; simp [add3, w3Pow_zero, matSmul_one]
        | _ + 3 => omega
      have hk0 : (match a0.val with | 0 => matId 27 | 1 => X0_3 | _ => matMul X0_3 X0_3 : Mat DZ9 27) =
          kron3 (weyl1 dz9W3 a0 ⟨0, by decide⟩) (matId 3) (matId 3) := by
        rw [hx]; rcases a0 with ⟨v, hv⟩; match v with
        | 0 => exact kron3_id.symm | 1 => rfl | 2 => simp [X0_3, kron3_mul, matId_mul] | _ + 3 => omega
      have hkz0 : (match b0.val with | 0 => matId 27 | 1 => Z0_3 dz9W3 | _ => matMul (Z0_3 dz9W3) (Z0_3 dz9W3)) =
          kron3 (weyl1 dz9W3 ⟨0, by decide⟩ b0) (matId 3) (matId 3) := by
        rw [hz]; rcases b0 with ⟨v, hv⟩; match v with
        | 0 => exact kron3_id.symm | 1 => rfl | 2 => simp [Z0_3, kron3_mul, matId_mul] | _ + 3 => omega
      have hk1 : (match a1.val with | 0 => matId 27 | 1 => X1_3 | _ => matMul X1_3 X1_3 : Mat DZ9 27) =
          kron3 (matId 3) (weyl1 dz9W3 a1 ⟨0, by decide⟩) (matId 3) := by
        rw [hx]; rcases a1 with ⟨v, hv⟩; match v with
        | 0 => exact kron3_id.symm | 1 => rfl | 2 => simp [X1_3, kron3_mul, matId_mul] | _ + 3 => omega
      have hk2 : (match a2.val with | 0 => matId 27 | 1 => X2_3 | _ => matMul X2_3 X2_3 : Mat DZ9 27) =
          kron3 (matId 3) (matId 3) (weyl1 dz9W3 a2 ⟨0, by decide⟩) := by
        rw [hx]; rcases a2 with ⟨v, hv⟩; match v with
        | 0 => exact kron3_id.symm | 1 => rfl | 2 => simp [X2_3, kron3_mul, matId_mul] | _ + 3 => omega
      rw [hk0, hkz0, hk1, hk2]
      simp only [kron3_mul, matId_mul, matMul_id, weyl1_mul dz9W3_isPrimCubeRoot, Nat.zero_mul,
                 w3Pow_zero, matSmul_one, weyl3, add3, Nat.add_zero, Nat.zero_add]
      have ha0 : (⟨a0.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = a0 := Fin.ext (Nat.mod_eq_of_lt a0.isLt)
      have hb0 : (⟨b0.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = b0 := Fin.ext (Nat.mod_eq_of_lt b0.isLt)
      rw [ha0, hb0]
    rw [hde, matConj_mul v59_unitary, matConj_mul v59_unitary, matConj_mul v59_unitary]
    exact inC2_3_mul (inC2_3_mul (inC2_3_mul (hpow _ v59_conj_X0_in_C2 a0) (hpow _ v59_conj_Z0_in_C2 b0))
                                 (hpow _ v59_conj_X1_in_C2 a1))
                     (hpow _ v59_conj_X2_in_C2 a2)
  rw [hfac, matConj_mul v59_unitary, clifford3_mul_left_iff dz9W3_isPrimCubeRoot 1 hC2_left]
  by_cases hb1 : b1.val = 0
  · have hb1e : b1 = ⟨0, by decide⟩ := Fin.ext hb1; subst hb1e
    exact ⟨fun _ => Or.inl rfl, fun _ => v59_conj_Z2_pow_in_C3 b2⟩
  · by_cases hb2 : b2.val = 0
    · have hb2e : b2 = ⟨0, by decide⟩ := Fin.ext hb2; subst hb2e
      refine ⟨fun _ => Or.inr rfl, fun _ => ?_⟩
      rcases b1 with ⟨bv, hbv⟩; match bv with
      | 0 => exact absurd rfl hb1
      | 1 => rw [weyl3_Z1]; exact v59_conj_Z1_in_C3
      | 2 =>
        have hsq : weyl3 dz9W3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ =
            matMul (Z1_3 dz9W3) (Z1_3 dz9W3) := by
          rw [← weyl3_Z1 dz9W3, weyl3_mul dz9W3_isPrimCubeRoot]; simp [add3, w3Pow_zero, matSmul_one]
        rw [hsq]; exact v59_conj_Z1sq_in_C3
      | _ + 3 => omega
    · exact ⟨fun h => absurd h (v59_conj_Z1Z2_not_in_C3 b1 b2 hb1 hb2),
             fun h => by rcases h with h1 | h2; exact absurd h1 hb1; exact absurd h2 hb2⟩

private theorem countFin_congr_dim {a b : Nat} (h : a = b) (P : Fin a → Bool) (Q : Fin b → Bool)
    (hPQ : ∀ i : Fin a, P i = Q ⟨i.val, h ▸ i.isLt⟩) : countFin P = countFin Q := by
  subst h; exact countFin_congr hPQ

private theorem countFin_add (a b : Nat) (P : Fin (a + b) → Bool) :
    countFin P = countFin (fun i : Fin a => P ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
                 countFin (fun j : Fin b => P ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero => simp only [countFin, Nat.add_zero]; exact countFin_congr (fun _ => rfl)
  | succ b ih =>
    simp only [Nat.add_succ, countFin, ih, Nat.add_assoc]; rfl

private theorem countFin_mul_mod (m k : Nat) (hk : 0 < k) (p : Fin k → Bool) :
    countFin (fun idx : Fin (m * k) => p ⟨idx.val % k, Nat.mod_lt _ hk⟩) = m * countFin p := by
  induction m with
  | zero =>
    have h0 : countFin (fun idx : Fin (0 * k) => p ⟨idx.val % k, Nat.mod_lt _ hk⟩) =
        countFin (fun _ : Fin 0 => false) :=
      countFin_congr_dim (Nat.zero_mul k) _ _
        (fun i => absurd (Eq.mp (congrArg (fun n => i.val < n) (Nat.zero_mul k)) i.isLt) (Nat.not_lt_zero _))
    rw [h0, Nat.zero_mul]; rfl
  | succ m ih =>
    have hdim := countFin_congr_dim (Nat.succ_mul m k)
      (fun idx : Fin ((m + 1) * k) => p ⟨idx.val % k, Nat.mod_lt _ hk⟩)
      (fun idx : Fin (m * k + k) => p ⟨idx.val % k, Nat.mod_lt _ hk⟩)
      (fun _ => rfl)
    rw [hdim, countFin_add (m * k) k, ih, Nat.succ_mul]
    congr 1
    apply countFin_congr; intro j
    have hmod : (m * k + j.val) % k = j.val := by
      rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt]
    have hfin : (⟨(m * k + j.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = j := Fin.ext hmod
    rw [hfin]

/-- Exact `405 / 729 = 5 / 9` passing Pauli count for `V59`. -/
theorem v59_exact_passing_count_405_of_729 :
    countFin (fun idx : Fin 729 => decide ((idx.val / 3) % 3 = 0 ∨ idx.val % 3 = 0)) = 405 := by
  let p9 : Fin 9 → Bool := fun j => decide (j.val / 3 = 0 ∨ j.val % 3 = 0)
  have hcongr : countFin (fun idx : Fin (81 * 9) => decide ((idx.val / 3) % 3 = 0 ∨ idx.val % 3 = 0)) =
      countFin (fun idx : Fin (81 * 9) => p9 ⟨idx.val % 9, Nat.mod_lt _ (by decide)⟩) := by
    apply countFin_congr; intro idx; dsimp only [p9]
    have h1 : (idx.val / 3) % 3 = (idx.val % 9) / 3 := by omega
    have h2 : idx.val % 3 = (idx.val % 9) % 3 := by omega
    simp only [h1, h2]
  have h9 : countFin p9 = 5 := by decide
  change countFin (fun idx : Fin (81 * 9) => decide ((idx.val / 3) % 3 = 0 ∨ idx.val % 3 = 0)) = 405
  rw [hcongr, countFin_mul_mod 81 9 (by decide) p9, h9]

-- ---- Step 4.7: Exact Adjoint Asymmetry Witness `V59† X_0 V59 ∉ C^(3)_3(3)` ----

private def c0P1 : DZ9 := rmul DZ9.third (z9ToDZ9.toFun (rsub rone Z9.w3))
private def c2P1 : DZ9 := rmul DZ9.third (z9ToDZ9.toFun (radd rone (rmul (Z9.ofInt 2) Z9.w3)))

/-- Universal 3-term spectral polynomial `polyP1(A) = c0 I + c0 A + c2 A^2`,
    which equals `P1Mat = diag(1, 1, omega_3^2)` when `A = Z1`. -/
private def polyP1 {N : Nat} (A : Mat DZ9 N) : Mat DZ9 N :=
  matAdd (matAdd (matSmul c0P1 (matId N)) (matSmul c0P1 A)) (matSmul c2P1 (matMul A A))

private theorem polyP1_Z1_eq : polyP1 (Z1Mat dz9W3) = P1Mat := matExt (by decide)

private theorem polyP1_conj {N : Nat} {U A : Mat DZ9 N} (hU : IsUnitary U) :
    matConj U (polyP1 A) = polyP1 (matConj U A) := by
  simp only [polyP1, matConj, matMul_add, matAdd_mul, matMul_smul, matSmul_mul,
             matMul_id, ← matMul_assoc]
  have h1 : matMul U (matDag U) = matId N := hU.2
  have h2 : matMul (matMul (matMul U A) A) (matDag U) =
      matMul (matMul (matMul (matMul (matMul U A) (matDag U)) U) A) (matDag U) := by
    simp only [matMul_assoc]
    congr 1; congr 1; rw [← matMul_assoc (matDag U) U, hU.1, matId_mul]
  rw [h1]
  congr 1; exact congrArg (matSmul c2P1) h2

private theorem polyP1_comm {N : Nat} {A B : Mat DZ9 N} (hAB : matMul A B = matMul B A) :
    matMul (polyP1 A) B = matMul B (polyP1 A) := by
  simp only [polyP1, matAdd_mul, matMul_add, matSmul_mul, matMul_smul, matId_mul, matMul_id]
  rw [hAB, matMul_assoc A A B, hAB, ← matMul_assoc A B A, hAB, matMul_assoc B A A]

private theorem ring_poly3_mul {R : Type u} [CommRingTwoCancel R]
    (c0 c2 b0 b1 b2 x y z : R) :
    radd (radd (rmul b0 (radd (radd (rmul c0 x) (rmul c0 y)) (rmul c2 z)))
               (rmul b2 (radd (radd (rmul c0 z) (rmul c0 x)) (rmul c2 y))))
         (rmul b1 (radd (radd (rmul c0 y) (rmul c0 z)) (rmul c2 x))) =
    radd (radd (rmul (radd (radd (rmul c0 b0) (rmul c0 b2)) (rmul c2 b1)) x)
               (rmul (radd (radd (rmul c0 b1) (rmul c0 b0)) (rmul c2 b2)) y))
         (rmul (radd (radd (rmul c0 b2) (rmul c0 b1)) (rmul c2 b0)) z) := by
  have htrip2 : ∀ x1 y1 z1 x2 y2 z2 : R,
      radd (radd (radd x1 y1) z1) (radd (radd x2 y2) z2) =
      radd (radd (radd x1 x2) (radd y1 y2)) (radd z1 z2) := fun x1 y1 z1 x2 y2 z2 => by
    rw [radd_swap4, radd_swap4 x1 y1 x2 y2]
  have hrot1 : ∀ a b c : R, radd (radd c a) b = radd (radd a b) c := fun a b c => by
    rw [CommRingTwoCancel.add_comm c a, CommRingTwoCancel.add_assoc, CommRingTwoCancel.add_comm c b, ← CommRingTwoCancel.add_assoc]
  have hrot2 : ∀ a b c : R, radd (radd b c) a = radd (radd a b) c := fun a b c => by
    rw [CommRingTwoCancel.add_comm _ a, ← CommRingTwoCancel.add_assoc]
  have hswap : ∀ a b t : R, rmul b (rmul a t) = rmul (rmul a b) t := fun a b t => by
    rw [← CommRingTwoCancel.mul_assoc, CommRingTwoCancel.mul_comm b a]
  simp only [CommRingTwoCancel.left_distrib, hswap]
  rw [hrot1 (rmul (rmul c0 b2) x) (rmul (rmul c2 b2) y) (rmul (rmul c0 b2) z)]
  rw [hrot2 (rmul (rmul c2 b1) x) (rmul (rmul c0 b1) y) (rmul (rmul c0 b1) z)]
  rw [htrip2 (rmul (rmul c0 b0) x), htrip2]
  rw [hrot2 (rmul (rmul c0 b1) y) (rmul (rmul c0 b0) y) (rmul (rmul c2 b2) y)]
  rw [hrot1 (rmul (rmul c0 b2) z) (rmul (rmul c0 b1) z) (rmul (rmul c2 b0) z)]
  simp only [← right_distrib]

private theorem polyP1_conj_X {N : Nat} {A X : Mat DZ9 N}
    (hA_u : IsUnitary A) (hA3 : matMul (matMul A A) A = matId N)
    (hAX : matMul A X = matSmul dz9W3 (matMul X A)) :
    matConj (polyP1 A) X = matSmul dz9W3 (matMul (matMul A A) X) := by
  have hAdag : matDag A = matMul A A := by
    have h1 := congrArg (matMul (matDag A)) hA3
    rw [← matMul_assoc, ← matMul_assoc, hA_u.1, matId_mul, matMul_id] at h1
    exact h1.symm
  have hA2dag : matDag (matMul A A) = A := by rw [matDag_mul, hAdag, ← matMul_assoc, hA3, matId_mul]
  have hA2X : matMul (matMul A A) X = matSmul (w3Pow dz9W3 2) (matMul X (matMul A A)) := by
    rw [matMul_assoc, hAX, matMul_smul, ← matMul_assoc, hAX, matSmul_mul, matSmul_smul, matMul_assoc]; rfl
  have hXA : matMul X A = matSmul (w3Pow dz9W3 2) (matMul A X) := by
    rw [hAX, matSmul_smul]; change matMul X A = matSmul (rmul (w3Pow dz9W3 2) (w3Pow dz9W3 1)) (matMul X A)
    rw [w3Pow_add dz9W3_isPrimCubeRoot]; simp [w3Pow, matSmul_one]
  have hXA2 : matMul X (matMul A A) = matSmul dz9W3 (matMul (matMul A A) X) := by
    rw [hA2X, matSmul_smul]; change matMul X (matMul A A) = matSmul (rmul (w3Pow dz9W3 1) (w3Pow dz9W3 2)) (matMul X (matMul A A))
    rw [w3Pow_add dz9W3_isPrimCubeRoot]; simp [w3Pow, matSmul_one]
  have hdag_poly : matDag (polyP1 A) =
      matAdd (matAdd (matSmul (rstar c0P1) (matId N)) (matSmul (rstar c0P1) (matMul A A))) (matSmul (rstar c2P1) A) := by
    simp only [polyP1, matDag_add, matDag_smul, matDag_id, hAdag, hA2dag]
  have hX_poly : matMul X (matDag (polyP1 A)) =
      matMul (matAdd (matAdd (matSmul (rstar c0P1) (matId N))
                             (matSmul (rmul (rstar c0P1) dz9W3) (matMul A A)))
                     (matSmul (rmul (rstar c2P1) (w3Pow dz9W3 2)) A)) X := by
    rw [hdag_poly]
    simp only [matMul_add, matAdd_mul, matMul_smul, matSmul_mul, matMul_id, matId_mul, hXA2, hXA, matSmul_smul]
  rw [matConj, matMul_assoc, hX_poly, ← matMul_assoc, ← matSmul_mul]
  congr 1
  -- Pure scalar expansion of `(c0 I + c0 A + c2 A^2)(c0* I + (c0* w3) A^2 + (c2* w3^2) A) = w3 A^2`!
  let b0 := rstar c0P1
  let b1 := rmul (rstar c2P1) (w3Pow dz9W3 2)
  let b2 := rmul (rstar c0P1) dz9W3
  have hcoeff0 : radd (radd (rmul c0P1 b0) (rmul c0P1 b2)) (rmul c2P1 b1) = rzero := by decide
  have hcoeff1 : radd (radd (rmul c0P1 b1) (rmul c0P1 b0)) (rmul c2P1 b2) = rzero := by decide
  have hcoeff2 : radd (radd (rmul c0P1 b2) (rmul c0P1 b1)) (rmul c2P1 b0) = dz9W3 := by decide
  have hA4 : matMul (matMul A A) (matMul A A) = A := by rw [← matMul_assoc, hA3, matId_mul]
  have hA3r : matMul A (matMul A A) = matId N := by rw [← matMul_assoc, hA3]
  dsimp only [b0, b1, b2] at hcoeff0 hcoeff1 hcoeff2
  dsimp only [polyP1]
  apply matExt; intro i j
  simp only [matAdd_mul, matMul_add, matSmul_mul, matMul_smul, matId_mul, matMul_id, hA3, hA3r, hA4,
             matAdd, matSmul]
  rw [ring_poly3_mul]
  rw [hcoeff0, hcoeff1, hcoeff2, rzero_mul, rzero_mul, CommRingTwoCancel.zero_add, CommRingTwoCancel.zero_add]

/-- Exact adjoint asymmetry witness: `V59† X_0 V59 ∉ C^(3)_3(3)` (even though `V59 X_0 V59† ∈ C^(2)_3(3)`!). -/
theorem v59_adj_X0_not_in_C3 : ¬ InCH3 dz9W3 2 (matConj (matDag V59) X0_3) := by
  intro hC3
  -- Conjugate by `G3† ∈ C^(2)_3(3)`: `Bat := G3† (V59† X0 V59) G3 = D2† Q D2`, where `Q = G3† (D1† X0 D1) G3`!
  have hBat_C3 : InCH3 dz9W3 2 (matConj (matDag G3) (matConj (matDag V59) X0_3)) :=
    (clifford3_conj_iff dz9W3_isPrimCubeRoot 1 (inC2_3_dag dz9W3_isPrimCubeRoot g3_in_C2)).mpr hC3
  let Q := matConj (matDag G3) (matConj (matDag D1) X0_3)
  have hQ_u : IsUnitary Q :=
    isUnitary_conj (isUnitary_dag g3_unitary)
      (isUnitary_conj (isUnitary_dag d1_unitary) (by rw [← weyl3_X0 dz9W3]; exact weyl3_unitary dz9W3_isPrimCubeRoot ..))
  have hBat_eq : matConj (matDag G3) (matConj (matDag V59) X0_3) = matConj (matDag D2) Q := by
    dsimp only [Q]
    rw [V59, matDag_mul, matConj_comp, U2, matConj_dag_eq, matConj_of_conj,
        ← matConj_comp (U := matDag G3), g3_unitary.1, matConj_id_left]
  rw [hBat_eq] at hBat_C3
  have hCat_C2 : InCH3 dz9W3 1 (matConj (matConj (matDag D2) Q) X1_3) := hBat_C3.2 X1_3 (isWeyl3Proj_X1 dz9W3)
  have hMat_C1 : IsWeyl3Proj dz9W3 (matConj (matConj (matConj (matDag D2) Q) X1_3) X1_3) :=
    hCat_C2.2 X1_3 (isWeyl3Proj_X1 dz9W3)
  -- Step 1: `Q X1 Q† = X1` and `Q Z1 Q† = w3^2 X0^2 Z1`!
  have hD1X0 : matConj (matDag D1) X0_3 =
      monomialMat (fun c => pack3 (add3 (d0 c) ⟨1, by decide⟩) (d1 c) (d2 c))
                  (fun c => w3Pow dz9W3 (((d0 c).val + 2) * (d1 c).val)) := by
    have hX0_mon : X0_3 = (monomialMat (fun c => pack3 (add3 (d0 c) ⟨1, by decide⟩) (d1 c) (d2 c)) (fun _ => rone) : Mat DZ9 27) := by
      apply matExt; intro r c; rw [← weyl3_X0 dz9W3, weyl3_entry dz9W3_isPrimCubeRoot]
      simp only [monomialMat, Nat.zero_mul, Nat.add_zero, w3Pow_zero, add3_zero]
    rw [matConj, matDag_dag, D1, diagPoly3, diagMat_dag, hX0_mon, diagMat, diagMat, monomialMat_mul, monomialMat_mul]
    congr 1; funext c
    simp only [fD1, d0_pack3, d1_pack3, rmul_one, w3Pow_star dz9W3_isPrimCubeRoot, w3Pow_add dz9W3_isPrimCubeRoot]
    simp only [w3Pow, add3]; congr 1
    exact (by decide : ∀ x y : Fin 3, (2 * ((x.val + 1) % 3 * ((x.val + 1) % 3) * y.val) + x.val * x.val * y.val) % 3 = ((x.val + 2) * y.val) % 3) (d0 c) (d1 c)
  have hQ_X1 : matConj Q X1_3 = X1_3 := by
    dsimp only [Q]
    rw [matConj_of_conj, X1_3, G3, matDag_dag, kron3_conj, g1_conj_X1, matConj_id g1_unitary]
    have hZ1_comm : matConj (matConj (matDag D1) X0_3) (Z1_3 dz9W3) = Z1_3 dz9W3 := by
      have hZ1 : Z1_3 dz9W3 = diagMat (fun i => w3Pow dz9W3 (d1 i).val) := by
        apply matExt; intro r c; rw [← weyl3_Z1 dz9W3, weyl3_entry dz9W3_isPrimCubeRoot]
        simp only [diagMat, monomialMat, id, pack3_add3_zero, Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      rw [hD1X0, hZ1, monomialMat_conj_diag _ (fun c => pack3 (add3 (d0 c) ⟨2, by decide⟩) (d1 c) (d2 c)) _ _
          (fun i => by rw [← pack3_digits i]; simp only [d0_pack3, d1_pack3, d2_pack3]; congr 1; apply Fin.ext; exact (by decide : ∀ x : Fin 3, ((x.val + 1) % 3 + 2) % 3 = x.val) (d0 i))
          (fun i => by rw [← pack3_digits i]; simp only [d0_pack3, d1_pack3, d2_pack3]; congr 1; apply Fin.ext; exact (by decide : ∀ x : Fin 3, ((x.val + 2) % 3 + 1) % 3 = x.val) (d0 i))
          (fun _ => w3Pow_unit dz9W3_isPrimCubeRoot _)]
      congr 1; funext i; simp only [d1_pack3]
    change matConj (matDag G3) (matConj (matConj (matDag D1) X0_3) (Z1_3 dz9W3)) = X1_3
    rw [hZ1_comm, Z1_3, G3, kron3_dag, kron3_conj, g1dag_conj_Z1, matConj_id (isUnitary_dag g1_unitary)]; rfl
  have hQ_Z1 : matConj Q (Z1_3 dz9W3) =
      matSmul (w3Pow dz9W3 2) (weyl3 dz9W3 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩) := by
    dsimp only [Q]
    rw [matConj_of_conj, Z1_3, G3, matDag_dag, kron3_conj, g1_conj_Z1, matConj_id g1_unitary]
    have hD1X0_X12 : matConj (matConj (matDag D1) X0_3) (kron3 (matId 3) (weyl1 dz9W3 ⟨2, by decide⟩ ⟨0, by decide⟩) (matId 3)) =
        matSmul (w3Pow dz9W3 2) (weyl3 dz9W3 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩) := by
      have hX12 : kron3 (matId 3) (weyl1 dz9W3 ⟨2, by decide⟩ ⟨0, by decide⟩) (matId 3) =
          monomialMat (fun c => pack3 (d0 c) (add3 (d1 c) ⟨2, by decide⟩) (d2 c)) (fun _ => rone) := by
        rw [← weyl1_zero dz9W3, ← weyl3]
        apply matExt; intro r c; rw [weyl3_entry dz9W3_isPrimCubeRoot]
        simp only [monomialMat, Nat.zero_mul, Nat.add_zero, w3Pow_zero, add3_zero]
      rw [hD1X0, hX12, matConj,
          monomialMat_dag _ (fun c => pack3 (add3 (d0 c) ⟨2, by decide⟩) (d1 c) (d2 c)) _
            (fun i => by rw [← pack3_digits i]; simp only [d0_pack3, d1_pack3, d2_pack3]; congr 1; apply Fin.ext; exact (by decide : ∀ x : Fin 3, ((x.val + 1) % 3 + 2) % 3 = x.val) (d0 i))
            (fun i => by rw [← pack3_digits i]; simp only [d0_pack3, d1_pack3, d2_pack3]; congr 1; apply Fin.ext; exact (by decide : ∀ x : Fin 3, ((x.val + 2) % 3 + 1) % 3 = x.val) (d0 i)),
          monomialMat_mul, monomialMat_mul]
      apply matExt; intro r c; simp only [monomialMat, matSmul, weyl3_entry dz9W3_isPrimCubeRoot,
        d0_pack3, d1_pack3, d2_pack3, rmul_one, w3Pow_star dz9W3_isPrimCubeRoot, w3Pow_add dz9W3_isPrimCubeRoot]
      have hp : pack3 (add3 (add3 (d0 c) ⟨2, by decide⟩) ⟨1, by decide⟩) (add3 (d1 c) ⟨2, by decide⟩) (d2 c) =
                pack3 (add3 (d0 c) ⟨0, by decide⟩) (add3 (d1 c) ⟨2, by decide⟩) (add3 (d2 c) ⟨0, by decide⟩) := by
        congr 1
        · apply Fin.ext; exact (by decide : ∀ x : Fin 3, ((x.val + 2) % 3 + 1) % 3 = (x.val + 0) % 3) (d0 c)
        · exact (add3_zero (d2 c)).symm
      rw [hp]
      by_cases hr : r = pack3 (add3 (d0 c) ⟨0, by decide⟩) (add3 (d1 c) ⟨2, by decide⟩) (add3 (d2 c) ⟨0, by decide⟩)
      · rw [if_pos hr, if_pos hr, w3Pow_add dz9W3_isPrimCubeRoot]; simp only [w3Pow, add3, Nat.zero_mul, Nat.add_zero]; congr 1
        exact (by decide : ∀ x y : Fin 3,
          (((x.val + 2) % 3 + 2) * ((y.val + 2) % 3) + 2 * (((x.val + 2) % 3 + 2) * y.val)) % 3 =
          (2 + 2 * x.val) % 3) (d0 c) (d1 c)
      · rw [if_neg hr, if_neg hr, rmul_zero]
    rw [hD1X0_X12, matConj_smul_right]
    apply congrArg (matSmul (w3Pow dz9W3 2))
    rw [weyl3, kron3_dag, kron3_conj]
    have hG1d_u : IsUnitary (scaleThird (matDag G1_int)) := by rw [← scaleThird_dag]; exact isUnitary_dag g1_unitary
    have hZ02 : matConj (matDag G1) (weyl1 dz9W3 ⟨0, by decide⟩ ⟨2, by decide⟩) = weyl1 dz9W3 ⟨2, by decide⟩ ⟨0, by decide⟩ := by
      rw [G1, scaleThird_dag]
      have h := scaleThird_conj_eq_smul_weyl1 hG1d_u (a1 := ⟨0, by decide⟩) (b1 := ⟨2, by decide⟩)
        (a2 := ⟨2, by decide⟩) (b2 := ⟨0, by decide⟩) (α := rone) (matExt (by decide))
      rw [z9ToDZ9.map_one, matSmul_one] at h; exact h
    have hX12 : matConj (matDag G1) (weyl1 dz9W3 ⟨2, by decide⟩ ⟨0, by decide⟩) = weyl1 dz9W3 ⟨0, by decide⟩ ⟨1, by decide⟩ := by
      rw [G1, scaleThird_dag]
      have h := scaleThird_conj_eq_smul_weyl1 hG1d_u (a1 := ⟨2, by decide⟩) (b1 := ⟨0, by decide⟩)
        (a2 := ⟨0, by decide⟩) (b2 := ⟨1, by decide⟩) (α := rone) (matExt (by decide))
      rw [z9ToDZ9.map_one, matSmul_one] at h; exact h
    rw [hZ02, hX12, weyl1_zero, matConj_id (isUnitary_dag g1_unitary), ← weyl1_zero dz9W3, weyl3]
  -- Step 2: Define `A := D2† (Q Z1 Q†) D2 = w3^2 diag(w3^{x2^2}) X0^2 Z1` and prove `Cat = w9 • polyP1(A) * (I ⊗ (T3† X1 T3) ⊗ I)`!
  let A : Mat DZ9 27 :=
    monomialMat (fun c => pack3 (add3 (d0 c) ⟨2, by decide⟩) (d1 c) (d2 c))
                (fun c => w3Pow dz9W3 (2 + (d2 c).val * (d2 c).val + (d1 c).val))
  have hA_eq : matConj (matDag D2) (matConj Q (Z1_3 dz9W3)) = A := by
    rw [hQ_Z1, matConj_smul_right]
    have hW : weyl3 dz9W3 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ =
        monomialMat (fun c => pack3 (add3 (d0 c) ⟨2, by decide⟩) (d1 c) (d2 c)) (fun c => w3Pow dz9W3 (d1 c).val) := by
      apply matExt; intro r c; rw [weyl3_entry dz9W3_isPrimCubeRoot]
      simp only [monomialMat, add3_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.add_zero]
    rw [hW, matConj, matDag_dag, D2, diagMat_dag, diagMat, diagMat, monomialMat_mul, monomialMat_mul]
    apply matExt; intro r c; simp only [matSmul, monomialMat, id, d0_pack3, d1_pack3, d2_pack3, A]
    by_cases hr : r = pack3 (add3 (d0 c) ⟨2, by decide⟩) (d1 c) (d2 c)
    · rw [if_pos hr, if_pos hr]
      simp only [StarCommRing.star_mul, w3Pow_star dz9W3_isPrimCubeRoot]
      have hre : rmul (w3Pow dz9W3 2) (rmul (rmul (rmul (rstar (t3Phase (d1 c))) (w3Pow dz9W3 (2 * ((add3 (d0 c) ⟨2, by decide⟩).val * (d2 c).val * (d2 c).val))))
                                                  (w3Pow dz9W3 (d1 c).val))
                                            (rmul (t3Phase (d1 c)) (w3Pow dz9W3 ((d0 c).val * (d2 c).val * (d2 c).val)))) =
                 rmul (rmul (rstar (t3Phase (d1 c))) (t3Phase (d1 c)))
                      (w3Pow dz9W3 (2 + (2 * ((add3 (d0 c) ⟨2, by decide⟩).val * (d2 c).val * (d2 c).val) + (d1 c).val + (d0 c).val * (d2 c).val * (d2 c).val))) := by
        have hm : ∀ x y z : DZ9, rmul x (rmul y z) = rmul y (rmul x z) := fun x y z => by
          rw [← CommRingTwoCancel.mul_assoc, CommRingTwoCancel.mul_comm x y, CommRingTwoCancel.mul_assoc]
        simp only [← w3Pow_add dz9W3_isPrimCubeRoot, CommRingTwoCancel.mul_assoc]
        rw [hm (w3Pow dz9W3 2) (rstar (t3Phase (d1 c)))]
        congr 1
        rw [hm (w3Pow dz9W3 2) (w3Pow dz9W3 _), hm (w3Pow dz9W3 2) (w3Pow dz9W3 _), hm (w3Pow dz9W3 2) (t3Phase _),
            hm (w3Pow dz9W3 _) (t3Phase _), hm (w3Pow dz9W3 _) (t3Phase _)]
        congr 1; rw [hm (w3Pow dz9W3 _) (w3Pow dz9W3 2), hm (w3Pow dz9W3 _) (w3Pow dz9W3 2)]
      rw [hre, t3Phase_unit (d1 c), CommRingTwoCancel.one_mul]
      simp only [w3Pow, add3]; congr 1
      exact (by decide : ∀ x y z : Fin 3,
        (2 + (2 * ((x.val + 2) % 3 * z.val * z.val) + y.val + x.val * z.val * z.val)) % 3 =
        (2 + z.val * z.val + y.val) % 3) (d0 c) (d1 c) (d2 c)
    · rw [if_neg hr, if_neg hr, rmul_zero]
  have hD2_X1 : matConj D2 X1_3 = matSmul dz9W9 (matMul (polyP1 (Z1_3 dz9W3)) X1_3) := by
    have hP1_3 : polyP1 (Z1_3 dz9W3) = kron3 (matId 3) P1Mat (matId 3) := by
      rw [← polyP1_Z1_eq]
      apply matExt; intro r c; simp only [polyP1, matAdd, matSmul, matMul, Z1_3, kron3, Z1Mat, matId]
      rw [sumFin27_eq_triple]
      by_cases h02 : d0 r = d0 c ∧ d2 r = d2 c
      · rcases h02 with ⟨h0, h2⟩
        rw [if_pos h0, if_pos h2, CommRingTwoCancel.one_mul, rmul_one]
        rw [sumFin_single (d0 c)]
        · rw [sumFin_comm]; rw [sumFin_single (d2 c)]
          · simp only [d0_pack3, d1_pack3, d2_pack3, h0, h2, ↓reduceIte, CommRingTwoCancel.one_mul, rmul_one]
            by_cases h1 : d1 r = d1 c
            · have hrc : r = c := by rw [← pack3_digits r, ← pack3_digits c, h0, h1, h2]
              simp only [hrc, ↓reduceIte]
            · have hrc : r ≠ c := fun h => h1 (by rw [h])
              simp only [h1, hrc, ↓reduceIte, rmul_zero]
          · intro x2 hx2
            rw [sumFin_congr (g := fun _ => rzero) (fun x1 => by simp only [d2_pack3, hx2, ↓reduceIte, rmul_zero]), sumFin_zero]
        · intro x0 hx0
          rw [sumFin_congr (g := fun _ => rzero) (fun x1 => by
            rw [sumFin_congr (g := fun _ => rzero) (fun x2 => by simp only [d0_pack3, hx0, ↓reduceIte, rzero_mul, rmul_zero]), sumFin_zero]),
            sumFin_zero]
      · have hrc : r ≠ c := fun h => h02 ⟨by rw [h], by rw [h]⟩
        have hRHS0 : ∀ x : DZ9, rmul (rmul (if d0 r = d0 c then (rone : DZ9) else rzero) x) (if d2 r = d2 c then rone else rzero) = rzero := fun x => by
          by_cases h0 : d0 r = d0 c
          · have h2 : d2 r ≠ d2 c := fun h2 => h02 ⟨h0, h2⟩; simp only [h2, ↓reduceIte, rmul_zero]
          · simp only [h0, ↓reduceIte, rzero_mul]
        rw [hRHS0, if_neg hrc, rmul_zero]
        have hZ0 : (if d0 r = d0 c then (rone : DZ9) else rzero) = rzero ∨ (if d2 r = d2 c then (rone : DZ9) else rzero) = rzero := by
          by_cases h0 : d0 r = d0 c
          · right; have h2 : d2 r ≠ d2 c := fun h2 => h02 ⟨h0, h2⟩; simp only [h2, ↓reduceIte]
          · left; simp only [h0, ↓reduceIte]
        have hsum0 : sumFin (fun x0 : Fin 3 => sumFin (fun x1 : Fin 3 => sumFin (fun x2 : Fin 3 =>
            rmul (rmul (rmul (if d0 r = x0 then rone else rzero) (if d1 r = x1 then w3Pow dz9W3 x1.val else rzero))
                       (if d2 r = x2 then rone else rzero))
                 (rmul (rmul (if x0 = d0 c then rone else rzero) (if x1 = d1 c then w3Pow dz9W3 (d1 c).val else rzero))
                       (if x2 = d2 c then rone else rzero))))) = rzero := by
          apply (sumFin_congr (fun x0 => by
            apply (sumFin_congr (fun x1 => by
              apply (sumFin_congr (fun x2 => by
                by_cases h0 : d0 r = x0
                · by_cases h0c : x0 = d0 c
                  · have h2ne : d2 r ≠ d2 c := fun h2 => h02 ⟨h0.trans h0c, h2⟩
                    by_cases h2 : d2 r = x2
                    · have h2c : x2 ≠ d2 c := fun hc => h2ne (h2.trans hc)
                      simp only [h2c, ↓reduceIte, rmul_zero]
                    · simp only [h2, ↓reduceIte, rmul_zero, rzero_mul]
                  · simp only [h0c, ↓reduceIte, rzero_mul, rmul_zero]
                · simp only [h0, ↓reduceIte, rzero_mul])).trans sumFin_zero)).trans sumFin_zero)).trans sumFin_zero
        simp only [d0_pack3, d1_pack3, d2_pack3, hsum0, rmul_zero, CommRingTwoCancel.zero_add]
        rcases hZ0 with hz | hz <;> simp only [hz, rzero_mul, rmul_zero]
    rw [hP1_3, X1_3, kron3_mul, matId_mul, ← kron3_smul_mid, ← t3_conj_X1]
    rw [matConj_eq_iff_mul_eq d2_unitary]
    apply matExt; intro r c; simp only [matMul, D2, diagMat, monomialMat, id]
    rw [sumFin_single r, sumFin_single c]
    · simp only [↓reduceIte, kron3, X1Mat, matId]
      by_cases h0 : d0 r = d0 c
      · by_cases h2 : d2 r = d2 c
        · simp only [h0, h2, ↓reduceIte, CommRingTwoCancel.one_mul, rmul_one]
          have hT := congrFun (congrFun ((matConj_eq_iff_mul_eq t3_unitary X1Mat (matConj T3 X1Mat)).mp rfl) (d1 r)) (d1 c)
          rw [matMul, matMul] at hT
          rw [sumFin_single (d1 r), sumFin_single (d1 c)] at hT
          · have hTd : ∀ x, T3 x x = t3Phase x := fun x => by simp [T3, diagMat, monomialMat, id]
            simp only [hTd, X1Mat] at hT
            rw [CommRingTwoCancel.mul_comm (t3Phase (d1 r)), CommRingTwoCancel.mul_assoc, hT]
            rw [← CommRingTwoCancel.mul_assoc, CommRingTwoCancel.mul_comm (w3Pow dz9W3 _), CommRingTwoCancel.mul_assoc,
                CommRingTwoCancel.mul_comm (w3Pow dz9W3 _) (t3Phase (d1 c))]
          · intro k hk; simp only [T3, diagMat, monomialMat, id, hk, ↓reduceIte, rmul_zero]
          · intro k hk; simp only [T3, diagMat, monomialMat, id, Ne.symm hk, ↓reduceIte, rzero_mul]
        · simp only [h2, ↓reduceIte, rmul_zero, rzero_mul]
      · simp only [h0, ↓reduceIte, rzero_mul, rmul_zero]
    · intro k hk; rw [if_neg hk, rmul_zero]
    · intro k hk; rw [if_neg (Ne.symm hk), rzero_mul]
  have hD2dag_X1 : matConj (matDag D2) X1_3 = kron3 (matId 3) (matConj (matDag T3) X1Mat) (matId 3) := by
    rw [matConj_eq_iff_mul_eq (isUnitary_dag d2_unitary), D2, diagMat_dag]
    apply matExt; intro r c; simp only [matMul, diagMat, monomialMat, id]
    rw [sumFin_single r, sumFin_single c]
    · simp only [↓reduceIte, X1_3, kron3, X1Mat, matId, StarCommRing.star_mul]
      by_cases h0 : d0 r = d0 c
      · by_cases h2 : d2 r = d2 c
        · simp only [h0, h2, ↓reduceIte, CommRingTwoCancel.one_mul, rmul_one]
          have hT := congrFun (congrFun ((matConj_eq_iff_mul_eq (isUnitary_dag t3_unitary) X1Mat (matConj (matDag T3) X1Mat)).mp rfl) (d1 r)) (d1 c)
          rw [matMul, matMul] at hT
          rw [sumFin_single (d1 r), sumFin_single (d1 c)] at hT
          · have hTd : ∀ x, matDag T3 x x = rstar (t3Phase x) := fun x => by simp [matDag, T3, diagMat, monomialMat, id]
            simp only [hTd, X1Mat] at hT
            rw [CommRingTwoCancel.mul_comm (rstar (t3Phase (d1 r))), CommRingTwoCancel.mul_assoc, hT]
            rw [← CommRingTwoCancel.mul_assoc, CommRingTwoCancel.mul_comm (rstar (w3Pow dz9W3 _)), CommRingTwoCancel.mul_assoc,
                CommRingTwoCancel.mul_comm (rstar (w3Pow dz9W3 _)) (rstar (t3Phase (d1 c)))]
          · intro k hk; simp only [matDag, T3, diagMat, monomialMat, id, Ne.symm hk, ↓reduceIte, StarCommRing.star_zero, rmul_zero]
          · intro k hk; simp only [matDag, T3, diagMat, monomialMat, id, hk, ↓reduceIte, StarCommRing.star_zero, rzero_mul]
        · simp only [h2, ↓reduceIte, rmul_zero, rzero_mul]
      · simp only [h0, ↓reduceIte, rzero_mul, rmul_zero]
    · intro k hk; rw [if_neg hk, rmul_zero]
    · intro k hk; rw [if_neg (Ne.symm hk), rzero_mul]
  have hCat_eq : matConj (matConj (matDag D2) Q) X1_3 =
      matSmul dz9W9 (matMul (polyP1 A) (kron3 (matId 3) (matConj (matDag T3) X1Mat) (matId 3))) := by
    rw [matConj_of_conj, matDag_dag, hD2_X1, matConj_smul_right, matConj_smul_right,
        matConj_mul hQ_u, polyP1_conj hQ_u, hQ_X1,
        matConj_mul (isUnitary_dag d2_unitary), polyP1_conj (isUnitary_dag d2_unitary), hA_eq, hD2dag_X1]
  -- Step 3: Compute `Mat = Cat X1 Cat† = Z1 * A^2 * X1` via `polyP1_conj_X`!
  have hT3X1_conj : matConj (matConj (matDag T3) X1Mat) X1Mat = matSmul (w3Pow dz9W3 2) (matMul (Z1Mat dz9W3) X1Mat) :=
    mat3_conj_by_decide (isUnitary_conj (isUnitary_dag t3_unitary) (by rw [← weyl1_X1 dz9W3]; exact weyl1_unitary dz9W3_isPrimCubeRoot ..)) (matExt (by decide))
  have hA_u : IsUnitary A :=
    monomialMat_unitary _ (fun c => pack3 (add3 (d0 c) ⟨1, by decide⟩) (d1 c) (d2 c)) _
      (fun i => by rw [← pack3_digits i]; simp only [d0_pack3, d1_pack3, d2_pack3]; congr 1; apply Fin.ext; exact (by decide : ∀ x : Fin 3, ((x.val + 2) % 3 + 1) % 3 = x.val) (d0 i))
      (fun i => by rw [← pack3_digits i]; simp only [d0_pack3, d1_pack3, d2_pack3]; congr 1; apply Fin.ext; exact (by decide : ∀ x : Fin 3, ((x.val + 1) % 3 + 2) % 3 = x.val) (d0 i))
      (fun _ => w3Pow_unit dz9W3_isPrimCubeRoot _)
  have hA3 : matMul (matMul A A) A = matId 27 := by
    simp only [A, monomialMat_mul]
    apply matExt; intro r c; simp only [monomialMat, matId, d0_pack3, d1_pack3, d2_pack3, w3Pow_add dz9W3_isPrimCubeRoot]
    have hp : pack3 (add3 (add3 (add3 (d0 c) ⟨2, by decide⟩) ⟨2, by decide⟩) ⟨2, by decide⟩) (d1 c) (d2 c) = c := by
      conv => rhs; rw [← pack3_digits c]
      congr 1; apply Fin.ext; simp only [add3]
      exact (by decide : ∀ x : Fin 3, (((x.val + 2) % 3 + 2) % 3 + 2) % 3 = x.val) (d0 c)
    rw [hp]
    by_cases h : r = c
    · rw [if_pos h, if_pos h]; simp only [w3Pow]
      have hm : (2 + (d2 c).val * (d2 c).val + (d1 c).val + (2 + (d2 c).val * (d2 c).val + (d1 c).val) +
                 (2 + (d2 c).val * (d2 c).val + (d1 c).val)) % 3 = 0 := by omega
      rw [hm]; rfl
    · rw [if_neg h, if_neg h]
  have hA_Z1 : matMul A (Z1_3 dz9W3) = matMul (Z1_3 dz9W3) A := by
    have hZ1 : Z1_3 dz9W3 = diagMat (fun i => w3Pow dz9W3 (d1 i).val) := by
      apply matExt; intro r c; rw [← weyl3_Z1 dz9W3, weyl3_entry dz9W3_isPrimCubeRoot]
      simp only [diagMat, monomialMat, id, pack3_add3_zero, Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    dsimp only [A]; rw [hZ1, diagMat, monomialMat_mul, monomialMat_mul]
    congr 1; funext c; simp only [id, d1_pack3, CommRingTwoCancel.mul_comm]
  have hA_X1 : matMul A X1_3 = matSmul dz9W3 (matMul X1_3 A) := by
    have hX1 : X1_3 = (monomialMat (fun c => pack3 (d0 c) (add3 (d1 c) ⟨1, by decide⟩) (d2 c)) (fun _ => rone) : Mat DZ9 27) := by
      apply matExt; intro r c; rw [← weyl3_X1 dz9W3, weyl3_entry dz9W3_isPrimCubeRoot]
      simp only [monomialMat, Nat.zero_mul, Nat.add_zero, w3Pow_zero, add3_zero]
    dsimp only [A]; rw [hX1, monomialMat_mul, monomialMat_mul]
    apply matExt; intro r c; simp only [matSmul, monomialMat, d0_pack3, d1_pack3, d2_pack3, CommRingTwoCancel.one_mul, rmul_one]
    by_cases h : r = pack3 (add3 (d0 c) ⟨2, by decide⟩) (add3 (d1 c) ⟨1, by decide⟩) (d2 c)
    · rw [if_pos h, if_pos h]; change _ = rmul (w3Pow dz9W3 1) _
      rw [w3Pow_add dz9W3_isPrimCubeRoot]; simp only [w3Pow, add3]; congr 1
      exact (by decide : ∀ y z : Fin 3, (2 + z.val * z.val + (y.val + 1) % 3) % 3 = (1 + (2 + z.val * z.val + y.val)) % 3) (d1 c) (d2 c)
    · rw [if_neg h, if_neg h, rmul_zero]
  have hMat_eq : matConj (matConj (matConj (matDag D2) Q) X1_3) X1_3 =
      matMul (matMul (Z1_3 dz9W3) (matMul A A)) X1_3 := by
    rw [hCat_eq, matConj_smul_left (by unfold IsUnitScalar; decide), matConj_comp]
    have hinner : matConj (kron3 (matId 3) (matConj (matDag T3) X1Mat) (matId 3)) X1_3 =
        matSmul (w3Pow dz9W3 2) (matMul (Z1_3 dz9W3) X1_3) := by
      rw [X1_3, kron3_conj, matConj_id isUnitary_id, hT3X1_conj, kron3_smul_mid, Z1_3, kron3_mul, matId_mul]
    rw [hinner, matConj_smul_right, matConj, ← matMul_assoc (polyP1 A), polyP1_comm hA_Z1,
        matMul_assoc (Z1_3 dz9W3), matMul_assoc (Z1_3 dz9W3)]
    change matSmul (w3Pow dz9W3 2) (matMul (Z1_3 dz9W3) (matConj (polyP1 A) X1_3)) = _
    rw [polyP1_conj_X hA_u hA3 hA_X1, matMul_smul, matSmul_smul, ← matMul_assoc]
    change matSmul (rmul (w3Pow dz9W3 2) (w3Pow dz9W3 1)) _ = _
    rw [w3Pow_add dz9W3_isPrimCubeRoot]; simp [w3Pow, matSmul_one]
  rw [hMat_eq] at hMat_C1
  -- Evaluate `M = Z1 * A^2 * X1` directly as a monomial matrix!
  have hZ1_mon : Z1_3 dz9W3 = diagMat (fun i => w3Pow dz9W3 (d1 i).val) := by
    apply matExt; intro r c; rw [← weyl3_Z1 dz9W3, weyl3_entry dz9W3_isPrimCubeRoot]
    simp only [diagMat, monomialMat, id, pack3_add3_zero, Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  have hX1_mon : X1_3 = (monomialMat (fun c => pack3 (d0 c) (add3 (d1 c) ⟨1, by decide⟩) (d2 c)) (fun _ => rone) : Mat DZ9 27) := by
    apply matExt; intro r c; rw [← weyl3_X1 dz9W3, weyl3_entry dz9W3_isPrimCubeRoot]
    simp only [monomialMat, Nat.zero_mul, Nat.add_zero, w3Pow_zero, add3_zero]
  dsimp only [A] at hMat_C1
  rw [hZ1_mon, hX1_mon, diagMat, monomialMat_mul, monomialMat_mul, monomialMat_mul] at hMat_C1
  refine not_isWeyl3Proj_of_phase_quad_q2 dz9W3_isPrimCubeRoot
    ⟨12, by decide⟩ ⟨13, by decide⟩ ⟨14, by decide⟩ ?_ ?_ ?_ ?_ hMat_C1
  · simp only [monomialMat, id, pack3, add3, d0, d1, d2]; decide
  · simp only [monomialMat, id, pack3, add3, d0, d1, d2]; decide
  · simp only [monomialMat, id, pack3, add3, d0, d1, d2]; decide
  · simp only [monomialMat, id, pack3, add3, d0, d1, d2]; decide

/-- Exact adjoint asymmetry theorem for `V59`:
    `V59 X_0 V59† ∈ C^(3)_3(3)` whereas `V59† X_0 V59 ∉ C^(3)_3(3)`. -/
theorem v59_adjoint_asymmetry :
    InCH3 dz9W3 2 (matConj V59 X0_3) ∧ ¬ InCH3 dz9W3 2 (matConj (matDag V59) X0_3) :=
  ⟨v59_generators_in_C3.1, v59_adj_X0_not_in_C3⟩

/-- Full extension theorem for `V59` over ANY injective *-ring extension `S` of `DZ9` (in particular `C`):
    unitarity, 6/6 generators in `C^(3)_3(3)`, exact 405/729 = 5/9 passing characterization,
    explicit `Z1 Z2` failure (hence `V59 ∉ C^(4)_3(3)`), and exact adjoint asymmetry on `X_0`. -/
theorem v59_refutes_over_any_extension {S : Type v} [StarCommRing S]
    (f : StarRingHom DZ9 S) (hf : ∀ a b, f.toFun a = f.toFun b → a = b) :
    let V := mapMat f V59
    let ω := f.toFun dz9W3
    IsUnitary V ∧
    (∀ a0 a1 a2 b0 b1 b2 : Fin 3, InCH3 ω 2 (matConj V (weyl3 ω a0 a1 a2 b0 b1 b2)) ↔ (b1.val = 0 ∨ b2.val = 0)) ∧
    ¬ InCH3 ω 2 (matConj V (weyl3 ω ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩)) ∧
    ¬ InCH3 ω 2 (matConj (matDag V) X0_3) ∧
    ¬ InCH3 ω 3 V := by
  have hU : IsUnitary (mapMat f V59) := (isUnitary_mapMat_iff f hf V59).mpr v59_unitary
  have hiff : ∀ a0 a1 a2 b0 b1 b2 : Fin 3,
      InCH3 (f.toFun dz9W3) 2 (matConj (mapMat f V59) (weyl3 (f.toFun dz9W3) a0 a1 a2 b0 b1 b2)) ↔ (b1.val = 0 ∨ b2.val = 0) := by
    intro a0 a1 a2 b0 b1 b2
    rw [← mapMat_weyl3 f dz9W3, ← mapMat_conj,
        inCH3_iff_of_starRingHom_injective f hf dz9W3_isPrimCubeRoot 2]
    exact v59_pauli_in_C3_iff a0 a1 a2 b0 b1 b2
  have hfail : ¬ InCH3 (f.toFun dz9W3) 2 (matConj (mapMat f V59)
      (weyl3 (f.toFun dz9W3) ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩)) := by
    rw [hiff]; decide
  have hadj : ¬ InCH3 (f.toFun dz9W3) 2 (matConj (matDag (mapMat f V59)) X0_3) := by
    have hX0 : (X0_3 : Mat S 27) = mapMat f X0_3 := by rw [← weyl3_X0 dz9W3, mapMat_weyl3, weyl3_X0]
    rw [hX0, ← mapMat_dag, ← mapMat_conj,
        inCH3_iff_of_starRingHom_injective f hf dz9W3_isPrimCubeRoot 2]
    exact v59_adj_X0_not_in_C3
  have hnotC4 : ¬ InCH3 (f.toFun dz9W3) 3 (mapMat f V59) := fun hC4 =>
    hfail (hC4.2 _ (isWeyl3Proj_weyl3 ..))
  exact ⟨hU, hiff, hfail, hadj, hnotC4⟩

end CliffordP5.WitnessQutrits
