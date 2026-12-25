/-
  AlgebraCores.lean
  Standalone Lean 4 (v4.33.1) universal algebraic theorems for BrightBurrow Labs'
  Clifford Hierarchy P^5 Closure & Odd-Prime Structure repository.
  Author: BrightBurrow Labs
  Zero Mathlib. Pure Lean 4 kernel verification.

  Contents:
  0. Shared Core Infrastructure: `CommRingTwoCancel`, `StarCommRing`, `StarRingHom`,
     `Mat`, `sumFin`, `matMul`, `matDag`, `matConj`, `IsUnitary`, `IsUnitScalar`, `mapMat`.
  1. Non-Adjoint Derivative Identity (Prop. 1.1) + Non-Adjoint Leibniz Identity (Thm. 2a)
     + Multiplicative Derivative Identity (Eq. 7) — valid for ALL dimensions & *-algebras.
  2. 4-Constraint Re-Association Combinatorial Pivot Lemma (Thm. 2b Steps 3 & 4):
     exact finite-set 4-translate union bound + exact 2-cocycle associativity cancellation.
  3. Universal 4-Line Degree-2 Collapse (Thm. O3, ALL odd primes p >= 3 / 2-cancellative rings).
  4. Universal 1-Control Qubit 2-Line Quadratic Collapse (Thm. 7(1), ALL char-2 rings).
  5. Universal Symplectic Parity Obstruction (Thm. 6 / O7, ALL odd primes / 2-cancellative rings).
  6. Universal Discrete-Derivative Zero-Set Lemma (Lemma 7.3, ALL finite abelian groups).
  7. Universal Wire-Collision Count (Thm. 6(4), ALL primes p >= 2 and ALL r >= 0).
  8. Universal Odd-Prime V_p^(7) Rank-1 Quadratic Syzygy (Thm. O6 over Z, hence ALL odd primes p >= 3).
  9. Universal 3-Line Linear Collapse Lemma (ALL primes p >= 2 via AbGroup; ALL odd primes p >= 3
     with NO I - N hypothesis, strictly upgrading Degree-2 Collapse).
  10. Exact Sharp P^(3),2_p Parity-Split Identity (ALL odd primes p >= 3 / 2-cancellative rings).
  11. Universal Block-Uniformity Core (ALL primes p >= 2, arbitrary levels r >= 2, bi-unitary form,
      and finite abelian group density > 1/2 difference-set covering).
  12. Z/4Z-Lift Weight Drop Core on F_2^k (exact mod-4 square, XOR-lift, binomial lift, 2-scaling,
      full weight-space derivative drop, (W+1)-fold annihilation, and 2g mod 4 -> deg_F2(g) <= W).
  13. Exterior-Brace Factorial Vanishing (exact p | (d-1)! for all d >= p+1, signed Mobius
      coefficient vanishing over Z, and exact prime cutoff iff).
  14. Z/9Z Cube-Carry Core (Lemma A.4: exact (c+3k)^3 - (c+3k) === c^3 - c - 3k (mod 9),
      cube invariance, S^3 === t_3(S mod 3) (mod 9), and 4th discrete derivative vanishing on F_3).
-/

namespace CliffordP5

-- ============================================================================
-- SECTION 0: SHARED CORE INFRASTRUCTURE (CommRingTwoCancel, StarCommRing, Mat)
-- ============================================================================

/-- Commutative unital ring with 2-cancellation (`a + a = 0 -> a = 0`).
    Covers Z, Q, C, and every odd prime field F_p (p >= 3). -/
class CommRingTwoCancel (R : Type u) where
  rzero : R
  rone : R
  radd : R → R → R
  rneg : R → R
  rmul : R → R → R
  add_assoc : ∀ a b c : R, radd (radd a b) c = radd a (radd b c)
  add_comm : ∀ a b : R, radd a b = radd b a
  zero_add : ∀ a : R, radd rzero a = a
  add_left_neg : ∀ a : R, radd (rneg a) a = rzero
  mul_assoc : ∀ a b c : R, rmul (rmul a b) c = rmul a (rmul b c)
  mul_comm : ∀ a b : R, rmul a b = rmul b a
  one_mul : ∀ a : R, rmul rone a = a
  left_distrib : ∀ a b c : R, rmul a (radd b c) = radd (rmul a b) (rmul a c)
  two_cancel : ∀ a : R, radd a a = rzero → a = rzero

/-- Commutative *-ring with `1 != 0` and 2-cancellation. -/
class StarCommRing (R : Type u) extends CommRingTwoCancel R where
  rstar : R → R
  star_zero : rstar rzero = rzero
  star_one : rstar rone = rone
  star_add : ∀ a b : R, rstar (radd a b) = radd (rstar a) (rstar b)
  star_neg : ∀ a : R, rstar (rneg a) = rneg (rstar a)
  star_mul : ∀ a b : R, rstar (rmul a b) = rmul (rstar a) (rstar b)
  star_star : ∀ a : R, rstar (rstar a) = a
  one_ne_zero : rone ≠ rzero

export CommRingTwoCancel (rzero rone radd rneg rmul)
export StarCommRing (rstar)

section CommRingLemmas
variable {R : Type u} [CommRingTwoCancel R]

def rsub (a b : R) : R := radd a (rneg b)

theorem radd_zero (a : R) : radd a rzero = a := by
  rw [CommRingTwoCancel.add_comm, CommRingTwoCancel.zero_add]

theorem radd_right_neg (a : R) : radd a (rneg a) = rzero := by
  rw [CommRingTwoCancel.add_comm, CommRingTwoCancel.add_left_neg]

theorem rmul_one (a : R) : rmul a rone = a := by
  rw [CommRingTwoCancel.mul_comm, CommRingTwoCancel.one_mul]

theorem right_distrib (a b c : R) : rmul (radd a b) c = radd (rmul a c) (rmul b c) := by
  rw [CommRingTwoCancel.mul_comm, CommRingTwoCancel.left_distrib,
      CommRingTwoCancel.mul_comm c a, CommRingTwoCancel.mul_comm c b]

theorem radd_left_cancel {a b c : R} (h : radd a b = radd a c) : b = c := by
  have h1 : radd (rneg a) (radd a b) = radd (rneg a) (radd a c) := congrArg (radd (rneg a)) h
  rw [← CommRingTwoCancel.add_assoc, ← CommRingTwoCancel.add_assoc, CommRingTwoCancel.add_left_neg,
      CommRingTwoCancel.zero_add, CommRingTwoCancel.zero_add] at h1
  exact h1

theorem radd_right_cancel {a b c : R} (h : radd b a = radd c a) : b = c := by
  rw [CommRingTwoCancel.add_comm b a, CommRingTwoCancel.add_comm c a] at h
  exact radd_left_cancel h

theorem rneg_eq_of_add_eq_zero {a b : R} (h : radd a b = rzero) : b = rneg a := by
  apply radd_left_cancel (a := a)
  rw [h, radd_right_neg]

theorem rneg_zero : rneg (rzero : R) = rzero :=
  (rneg_eq_of_add_eq_zero (CommRingTwoCancel.zero_add rzero)).symm

theorem rneg_neg (a : R) : rneg (rneg a) = a :=
  (rneg_eq_of_add_eq_zero (CommRingTwoCancel.add_left_neg a)).symm

theorem rneg_add (a b : R) : rneg (radd a b) = radd (rneg a) (rneg b) := by
  symm
  apply rneg_eq_of_add_eq_zero
  rw [CommRingTwoCancel.add_assoc, ← CommRingTwoCancel.add_assoc b (rneg a),
      CommRingTwoCancel.add_comm b (rneg a), CommRingTwoCancel.add_assoc (rneg a),
      radd_right_neg, radd_zero, radd_right_neg]

theorem rmul_zero (a : R) : rmul a rzero = rzero := by
  apply radd_left_cancel (a := rmul a rzero)
  rw [← CommRingTwoCancel.left_distrib, CommRingTwoCancel.zero_add, radd_zero]

theorem rzero_mul (a : R) : rmul rzero a = rzero := by
  rw [CommRingTwoCancel.mul_comm, rmul_zero]

theorem rmul_neg (a b : R) : rmul a (rneg b) = rneg (rmul a b) := by
  apply rneg_eq_of_add_eq_zero
  rw [← CommRingTwoCancel.left_distrib, radd_right_neg, rmul_zero]

theorem rneg_mul (a b : R) : rmul (rneg a) b = rneg (rmul a b) := by
  rw [CommRingTwoCancel.mul_comm, rmul_neg, CommRingTwoCancel.mul_comm]

theorem rneg_mul_neg (a b : R) : rmul (rneg a) (rneg b) = rmul a b := by
  rw [rneg_mul, rmul_neg, rneg_neg]

theorem rneg_one_mul (a : R) : rmul (rneg rone) a = rneg a := by
  rw [rneg_mul, CommRingTwoCancel.one_mul]

theorem rmul_neg_one (a : R) : rmul a (rneg rone) = rneg a := by
  rw [rmul_neg, rmul_one]

theorem eq_zero_of_eq_neg {a : R} (h : a = rneg a) : a = rzero := by
  apply CommRingTwoCancel.two_cancel
  conv => lhs; rhs; rw [h]
  exact radd_right_neg a

theorem radd_swap4 (p q r s : R) :
    radd (radd p q) (radd r s) = radd (radd p r) (radd q s) := by
  rw [CommRingTwoCancel.add_assoc p q, ← CommRingTwoCancel.add_assoc q r,
      CommRingTwoCancel.add_comm q r, CommRingTwoCancel.add_assoc r q,
      ← CommRingTwoCancel.add_assoc p r]

theorem eq_of_rsub_eq_zero {a b : R} (h : rsub a b = rzero) : a = b := by
  have h1 : radd a (rneg b) = radd b (rneg b) := by rw [radd_right_neg]; exact h
  exact radd_right_cancel h1

theorem rsub_self (a : R) : rsub a a = rzero := radd_right_neg a

end CommRingLemmas

section StarLemmas
variable {R : Type u} [StarCommRing R]

theorem one_ne_neg_one : (rone : R) ≠ rneg rone := by
  intro h
  exact StarCommRing.one_ne_zero (eq_zero_of_eq_neg h)

def signVal (b : Bool) : R := if b then rneg rone else rone

theorem signVal_false : (signVal false : R) = rone := rfl
theorem signVal_true : (signVal true : R) = rneg rone := rfl

theorem signVal_mul (a b : Bool) :
    rmul (signVal a : R) (signVal b) = signVal (xor a b) := by
  cases a <;> cases b <;>
    simp only [signVal, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true,
               Bool.not_false, Bool.not_true]
  · exact CommRingTwoCancel.one_mul rone
  · exact CommRingTwoCancel.one_mul (rneg rone)
  · exact rmul_one (rneg rone)
  · rw [rneg_mul_neg, CommRingTwoCancel.one_mul]

theorem signVal_sq (a : Bool) : rmul (signVal a : R) (signVal a) = rone := by
  rw [signVal_mul, Bool.xor_self]; rfl

theorem signVal_star (a : Bool) : rstar (signVal a : R) = signVal a := by
  cases a <;> simp only [signVal, Bool.false_eq_true, ↓reduceIte]
  · exact StarCommRing.star_one
  · rw [StarCommRing.star_neg, StarCommRing.star_one]

theorem signVal_injective {a b : Bool} (h : (signVal a : R) = signVal b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd h one_ne_neg_one
  · exact absurd h.symm one_ne_neg_one
  · rfl

end StarLemmas

/-- Unital *-ring homomorphism between `StarCommRing`s. -/
structure StarRingHom (R : Type u) (S : Type v) [StarCommRing R] [StarCommRing S] where
  toFun : R → S
  map_zero : toFun rzero = rzero
  map_one : toFun rone = rone
  map_add : ∀ a b, toFun (radd a b) = radd (toFun a) (toFun b)
  map_neg : ∀ a, toFun (rneg a) = rneg (toFun a)
  map_mul : ∀ a b, toFun (rmul a b) = rmul (toFun a) (toFun b)
  map_star : ∀ a, toFun (rstar a) = rstar (toFun a)

theorem StarRingHom.map_signVal {R : Type u} {S : Type v} [StarCommRing R] [StarCommRing S]
    (f : StarRingHom R S) (b : Bool) : f.toFun (signVal b) = signVal b := by
  cases b <;> simp only [signVal, Bool.false_eq_true, ↓reduceIte]
  · exact f.map_one
  · rw [f.map_neg, f.map_one]

instance : StarCommRing Int where
  rzero := 0
  rone := 1
  radd := (· + ·)
  rneg := (- ·)
  rmul := (· * ·)
  rstar := id
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  two_cancel _ h := by omega
  star_zero := rfl
  star_one := rfl
  star_add _ _ := rfl
  star_neg _ := rfl
  star_mul _ _ := rfl
  star_star _ := rfl
  one_ne_zero := by decide

-- ============================================================================
-- FINITE SUMS AND MATRICES OVER ANY CommRingTwoCancel / StarCommRing
-- ============================================================================

/-- `N x N` matrices over `R`. -/
abbrev Mat (R : Type u) (N : Nat) := Fin N → Fin N → R

theorem matExt {R : Type u} {N : Nat} {A B : Mat R N} (h : ∀ i j, A i j = B i j) : A = B :=
  funext (fun i => funext (fun j => h i j))

private theorem fin_castSucc_ne_last {m : Nat} (i : Fin m) : i.castSucc ≠ Fin.last m := by
  intro h
  have hv : i.val = m := congrArg Fin.val h
  have := i.isLt
  omega

section SumsAndMatrices
variable {R : Type u} [CommRingTwoCancel R]

/-- Finite sum `∑_{i : Fin m} f i`. -/
def sumFin : {m : Nat} → (Fin m → R) → R
  | 0, _ => rzero
  | m + 1, f => radd (sumFin (fun i : Fin m => f i.castSucc)) (f (Fin.last m))

theorem sumFin_congr {m : Nat} {f g : Fin m → R} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

theorem sumFin_zero {m : Nat} : sumFin (fun _ : Fin m => (rzero : R)) = rzero := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumFin, ih, CommRingTwoCancel.zero_add]

theorem sumFin_add {m : Nat} (f g : Fin m → R) :
    sumFin (fun i => radd (f i) (g i)) = radd (sumFin f) (sumFin g) := by
  induction m with
  | zero => simp only [sumFin, CommRingTwoCancel.zero_add]
  | succ m ih =>
    simp only [sumFin, ih]
    exact radd_swap4 _ _ _ _

theorem sumFin_neg {m : Nat} (f : Fin m → R) :
    sumFin (fun i => rneg (f i)) = rneg (sumFin f) := by
  induction m with
  | zero => exact rneg_zero.symm
  | succ m ih => simp only [sumFin, ih, rneg_add]

theorem sumFin_mul_left {m : Nat} (c : R) (f : Fin m → R) :
    sumFin (fun i => rmul c (f i)) = rmul c (sumFin f) := by
  induction m with
  | zero => exact (rmul_zero c).symm
  | succ m ih => simp only [sumFin, ih, CommRingTwoCancel.left_distrib]

theorem sumFin_mul_right {m : Nat} (f : Fin m → R) (c : R) :
    sumFin (fun i => rmul (f i) c) = rmul (sumFin f) c := by
  induction m with
  | zero => exact (rzero_mul c).symm
  | succ m ih => simp only [sumFin, ih, right_distrib]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → R) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumFin, sumFin_zero]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j), ← sumFin_add]

theorem sumFin_single {m : Nat} (k : Fin m) (f : Fin m → R) (h : ∀ i, i ≠ k → f i = rzero) :
    sumFin f = f k := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumFin]
    by_cases hk : k = Fin.last m
    · subst hk
      have hlo : sumFin (fun i : Fin m => f i.castSucc) = rzero := by
        rw [sumFin_congr (fun i => h i.castSucc (fin_castSucc_ne_last i)), sumFin_zero]
      rw [hlo, CommRingTwoCancel.zero_add]
    · have hklt : k.val < m := by
        have := k.isLt
        have hne : k.val ≠ m := fun hv => hk (Fin.ext hv)
        omega
      let k' : Fin m := ⟨k.val, hklt⟩
      have hk_eq : k'.castSucc = k := Fin.ext rfl
      have hlast : f (Fin.last m) = rzero := h (Fin.last m) (Ne.symm hk)
      rw [hlast, radd_zero]
      have hih := ih k' (fun i => f i.castSucc) (fun i hi => by
        apply h i.castSucc
        intro heq
        apply hi
        exact Fin.ext (by simpa [k'] using congrArg Fin.val heq))
      rw [hih, hk_eq]

theorem sumFin_congr_dim {m n : Nat} (h : m = n) (f : Fin m → R) (g : Fin n → R)
    (hfg : ∀ (i : Fin m) (j : Fin n), i.val = j.val → f i = g j) :
    sumFin f = sumFin g := by
  subst h
  exact sumFin_congr (fun i => hfg i i rfl)

theorem sumFin_add_split (a b : Nat) (f : Fin (a + b) → R) :
    sumFin f =
      radd (sumFin (fun i : Fin a => f ⟨i.val, by omega⟩))
           (sumFin (fun j : Fin b => f ⟨a + j.val, by omega⟩)) := by
  induction b with
  | zero =>
    simp only [sumFin, radd_zero]
    exact sumFin_congr_dim (Nat.add_zero a) f _ (fun _ _ h => congrArg f (Fin.ext h))
  | succ b ih =>
    have hsucc : a + (b + 1) = (a + b) + 1 := (Nat.add_assoc a b 1).symm
    rw [sumFin_congr_dim hsucc f (fun i : Fin ((a + b) + 1) => f ⟨i.val, by omega⟩)
          (fun _ _ hij => congrArg f (Fin.ext hij))]
    simp only [sumFin, Fin.val_castSucc, Fin.val_last]
    rw [ih (fun i : Fin (a + b) => f ⟨i.val, by omega⟩), CommRingTwoCancel.add_assoc]

theorem sumFin_split_hi {n : Nat} (f : Fin (2 ^ (n + 1)) → R) :
    sumFin f =
      radd (sumFin (fun i : Fin (2 ^ n) => f ⟨i.val, by rw [Nat.pow_succ]; omega⟩))
           (sumFin (fun i : Fin (2 ^ n) => f ⟨2 ^ n + i.val, by rw [Nat.pow_succ]; omega⟩)) := by
  have hdim : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  rw [sumFin_congr_dim hdim f (fun i : Fin (2 ^ n + 2 ^ n) => f ⟨i.val, by omega⟩)
        (fun _ _ hij => congrArg f (Fin.ext hij))]
  exact sumFin_add_split (2 ^ n) (2 ^ n) _

def matZero (N : Nat) : Mat R N := fun _ _ => rzero
def matId (N : Nat) : Mat R N := fun i j => if i = j then rone else rzero
def matAdd {N : Nat} (A B : Mat R N) : Mat R N := fun i j => radd (A i j) (B i j)
def matNeg {N : Nat} (A : Mat R N) : Mat R N := fun i j => rneg (A i j)
def matSmul {N : Nat} (c : R) (A : Mat R N) : Mat R N := fun i j => rmul c (A i j)
def matTranspose {N : Nat} (A : Mat R N) : Mat R N := fun i j => A j i
def matMul {N : Nat} (A B : Mat R N) : Mat R N :=
  fun i j => sumFin (fun k => rmul (A i k) (B k j))

theorem matMul_assoc {N : Nat} (A B C : Mat R N) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  apply matExt; intro i j
  simp only [matMul]
  calc sumFin (fun k => rmul (sumFin (fun l => rmul (A i l) (B l k))) (C k j))
      = sumFin (fun k => sumFin (fun l => rmul (rmul (A i l) (B l k)) (C k j))) :=
          sumFin_congr (fun k => (sumFin_mul_right _ _).symm)
    _ = sumFin (fun l => sumFin (fun k => rmul (rmul (A i l) (B l k)) (C k j))) :=
          sumFin_comm _
    _ = sumFin (fun l => sumFin (fun k => rmul (A i l) (rmul (B l k) (C k j)))) :=
          sumFin_congr (fun l => sumFin_congr (fun k => CommRingTwoCancel.mul_assoc _ _ _))
    _ = sumFin (fun l => rmul (A i l) (sumFin (fun k => rmul (B l k) (C k j)))) :=
          sumFin_congr (fun l => sumFin_mul_left _ _)

theorem matId_mul {N : Nat} (A : Mat R N) : matMul (matId N) A = A := by
  apply matExt; intro i j
  simp only [matMul, matId]
  rw [sumFin_single i]
  · simp [CommRingTwoCancel.one_mul]
  · intro k hk; simp [Ne.symm hk, rzero_mul]

theorem matMul_id {N : Nat} (A : Mat R N) : matMul A (matId N) = A := by
  apply matExt; intro i j
  simp only [matMul, matId]
  rw [sumFin_single j]
  · simp [rmul_one]
  · intro k hk; simp [hk, rmul_zero]

theorem matAdd_comm {N : Nat} (A B : Mat R N) : matAdd A B = matAdd B A :=
  matExt (fun i j => CommRingTwoCancel.add_comm (A i j) (B i j))

theorem matAdd_right_neg {N : Nat} (A : Mat R N) : matAdd A (matNeg A) = matZero N :=
  matExt (fun i j => radd_right_neg (A i j))

theorem matNeg_eq_of_add_zero {N : Nat} {A B : Mat R N} (h : matAdd A B = matZero N) :
    A = matNeg B := by
  apply matExt; intro i j
  have hij := congrFun (congrFun h i) j
  simp only [matAdd, matZero] at hij
  rw [CommRingTwoCancel.add_comm] at hij
  exact rneg_eq_of_add_eq_zero hij

theorem matNeg_neg {N : Nat} (A : Mat R N) : matNeg (matNeg A) = A :=
  matExt (fun i j => rneg_neg (A i j))

theorem matSmul_mul {N : Nat} (c : R) (A B : Mat R N) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  apply matExt; intro i j
  simp only [matMul, matSmul]
  rw [← sumFin_mul_left]
  exact sumFin_congr (fun k => CommRingTwoCancel.mul_assoc c (A i k) (B k j))

theorem matMul_smul {N : Nat} (c : R) (A B : Mat R N) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  apply matExt; intro i j
  simp only [matMul, matSmul]
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro k
  rw [← CommRingTwoCancel.mul_assoc, CommRingTwoCancel.mul_comm (A i k) c,
      CommRingTwoCancel.mul_assoc]

theorem matSmul_smul {N : Nat} (c d : R) (A : Mat R N) :
    matSmul c (matSmul d A) = matSmul (rmul c d) A :=
  matExt (fun i j => (CommRingTwoCancel.mul_assoc c d (A i j)).symm)

theorem matSmul_one {N : Nat} (A : Mat R N) : matSmul rone A = A :=
  matExt (fun i j => CommRingTwoCancel.one_mul (A i j))

theorem matNeg_eq_smul {N : Nat} (A : Mat R N) : matNeg A = matSmul (rneg rone) A :=
  matExt (fun i j => (rneg_one_mul (A i j)).symm)

theorem matNeg_mul {N : Nat} (A B : Mat R N) : matMul (matNeg A) B = matNeg (matMul A B) := by
  rw [matNeg_eq_smul, matSmul_mul, ← matNeg_eq_smul]

theorem matMul_neg {N : Nat} (A B : Mat R N) : matMul A (matNeg B) = matNeg (matMul A B) := by
  rw [matNeg_eq_smul, matMul_smul, ← matNeg_eq_smul]

theorem matSmul_neg {N : Nat} (c : R) (A : Mat R N) :
    matSmul c (matNeg A) = matNeg (matSmul c A) :=
  matExt (fun i j => rmul_neg c (A i j))

theorem matTranspose_mul {N : Nat} (A B : Mat R N) :
    matTranspose (matMul A B) = matMul (matTranspose B) (matTranspose A) := by
  apply matExt; intro i j
  simp only [matTranspose, matMul]
  exact sumFin_congr (fun k => CommRingTwoCancel.mul_comm (A j k) (B k i))

theorem matTranspose_neg {N : Nat} (A : Mat R N) :
    matTranspose (matNeg A) = matNeg (matTranspose A) := rfl

end SumsAndMatrices

section StarMatrices
variable {R : Type u} [StarCommRing R]

theorem sumFin_star {m : Nat} (f : Fin m → R) :
    rstar (sumFin f) = sumFin (fun i => rstar (f i)) := by
  induction m with
  | zero => exact StarCommRing.star_zero
  | succ m ih => simp only [sumFin, StarCommRing.star_add, ih]

theorem sumFin_mapHom {S : Type v} [StarCommRing S] (h : StarRingHom R S) {m : Nat}
    (f : Fin m → R) : h.toFun (sumFin f) = sumFin (fun i => h.toFun (f i)) := by
  induction m with
  | zero => exact h.map_zero
  | succ m ih => simp only [sumFin, h.map_add, ih]

def matDag {N : Nat} (A : Mat R N) : Mat R N := fun i j => rstar (A j i)
def matConj {N : Nat} (U A : Mat R N) : Mat R N := matMul (matMul U A) (matDag U)
def mapMat {S : Type v} [StarCommRing S] (f : StarRingHom R S) {N : Nat}
    (A : Mat R N) : Mat S N := fun i j => f.toFun (A i j)

def IsUnitary {N : Nat} (U : Mat R N) : Prop :=
  matMul (matDag U) U = matId N ∧ matMul U (matDag U) = matId N

def IsUnitScalar (α : R) : Prop := rmul (rstar α) α = rone

theorem isUnitScalar_comm {α : R} (h : IsUnitScalar α) : rmul α (rstar α) = rone := by
  rw [CommRingTwoCancel.mul_comm]; exact h

theorem isUnitScalar_one : IsUnitScalar (rone : R) := by
  simp [IsUnitScalar, StarCommRing.star_one, CommRingTwoCancel.one_mul]

theorem isUnitScalar_neg {α : R} (h : IsUnitScalar α) : IsUnitScalar (rneg α) := by
  simp only [IsUnitScalar, StarCommRing.star_neg, rneg_mul_neg]; exact h

theorem isUnitScalar_star {α : R} (h : IsUnitScalar α) : IsUnitScalar (rstar α) := by
  simp only [IsUnitScalar, StarCommRing.star_star]; exact isUnitScalar_comm h

theorem isUnitScalar_mul {α β : R} (hα : IsUnitScalar α) (hβ : IsUnitScalar β) :
    IsUnitScalar (rmul α β) := by
  simp only [IsUnitScalar, StarCommRing.star_mul]
  rw [CommRingTwoCancel.mul_assoc, ← CommRingTwoCancel.mul_assoc (rstar β) α,
      CommRingTwoCancel.mul_comm (rstar β) α, CommRingTwoCancel.mul_assoc α, hβ, rmul_one, hα]

theorem isUnitScalar_signVal (b : Bool) : IsUnitScalar (signVal b : R) := by
  simp [IsUnitScalar, signVal_star, signVal_sq]

theorem matDag_dag {N : Nat} (A : Mat R N) : matDag (matDag A) = A :=
  matExt (fun i j => StarCommRing.star_star (A i j))

theorem matDag_id {N : Nat} : matDag (matId N : Mat R N) = matId N := by
  apply matExt; intro i j
  simp only [matDag, matId]
  by_cases h : i = j
  · subst h; simp [StarCommRing.star_one]
  · simp [h, Ne.symm h, StarCommRing.star_zero]

theorem matDag_mul {N : Nat} (A B : Mat R N) :
    matDag (matMul A B) = matMul (matDag B) (matDag A) := by
  apply matExt; intro i j
  simp only [matDag, matMul, sumFin_star]
  apply sumFin_congr; intro k
  rw [StarCommRing.star_mul, CommRingTwoCancel.mul_comm]

theorem matDag_neg {N : Nat} (A : Mat R N) : matDag (matNeg A) = matNeg (matDag A) :=
  matExt (fun i j => StarCommRing.star_neg (A j i))

theorem matDag_smul {N : Nat} (c : R) (A : Mat R N) :
    matDag (matSmul c A) = matSmul (rstar c) (matDag A) :=
  matExt (fun i j => StarCommRing.star_mul c (A j i))

theorem matConj_comp {N : Nat} (U V A : Mat R N) :
    matConj (matMul U V) A = matConj U (matConj V A) := by
  simp only [matConj, matDag_mul, matMul_assoc]

theorem matConj_smul_right {N : Nat} (U : Mat R N) (c : R) (A : Mat R N) :
    matConj U (matSmul c A) = matSmul c (matConj U A) := by
  simp only [matConj, matMul_smul, matSmul_mul]

theorem matConj_neg_right {N : Nat} (U A : Mat R N) :
    matConj U (matNeg A) = matNeg (matConj U A) := by
  rw [matNeg_eq_smul, matConj_smul_right, ← matNeg_eq_smul]

theorem matConj_smul_left {N : Nat} {α : R} (hα : IsUnitScalar α) (U A : Mat R N) :
    matConj (matSmul α U) A = matConj U A := by
  simp only [matConj, matDag_smul, matSmul_mul, matMul_smul, matSmul_smul]
  rw [hα, matSmul_one]

theorem isUnitary_id {N : Nat} : IsUnitary (matId N : Mat R N) :=
  ⟨by rw [matDag_id, matId_mul], by rw [matDag_id, matId_mul]⟩

theorem isUnitary_dag {N : Nat} {U : Mat R N} (h : IsUnitary U) : IsUnitary (matDag U) :=
  ⟨by rw [matDag_dag]; exact h.2, by rw [matDag_dag]; exact h.1⟩

theorem isUnitary_mul {N : Nat} {U V : Mat R N} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (matMul U V) :=
  ⟨by rw [matDag_mul, matMul_assoc, ← matMul_assoc (matDag U) U, hU.1, matId_mul, hV.1],
   by rw [matDag_mul, matMul_assoc, ← matMul_assoc V (matDag V), hV.2, matId_mul, hU.2]⟩

theorem isUnitary_smul {N : Nat} {α : R} {U : Mat R N}
    (hα : IsUnitScalar α) (hU : IsUnitary U) : IsUnitary (matSmul α U) :=
  ⟨by rw [matDag_smul, matSmul_mul, matMul_smul, matSmul_smul, hα, matSmul_one, hU.1],
   by rw [matDag_smul, matSmul_mul, matMul_smul, matSmul_smul, isUnitScalar_comm hα,
          matSmul_one, hU.2]⟩

theorem isUnitary_neg {N : Nat} {U : Mat R N} (hU : IsUnitary U) : IsUnitary (matNeg U) := by
  rw [matNeg_eq_smul]
  exact isUnitary_smul (isUnitScalar_neg isUnitScalar_one) hU

theorem isUnitary_conj {N : Nat} {U A : Mat R N} (hU : IsUnitary U) (hA : IsUnitary A) :
    IsUnitary (matConj U A) :=
  isUnitary_mul (isUnitary_mul hU hA) (isUnitary_dag hU)

theorem matConj_id {N : Nat} {U : Mat R N} (hU : IsUnitary U) :
    matConj U (matId N) = matId N := by
  simp only [matConj, matMul_id, hU.2]

theorem matConj_mul {N : Nat} {U : Mat R N} (hU : IsUnitary U) (A B : Mat R N) :
    matConj U (matMul A B) = matMul (matConj U A) (matConj U B) := by
  simp only [matConj, matMul_assoc]
  rw [← matMul_assoc (matDag U) U, hU.1, matId_mul]

theorem matConj_dag_cancel {N : Nat} {U : Mat R N} (hU : IsUnitary U) (A : Mat R N) :
    matConj (matDag U) (matConj U A) = A := by
  rw [← matConj_comp, hU.1, matConj, matDag_id, matId_mul, matMul_id]

theorem matConj_eq_iff_mul_eq {N : Nat} {U : Mat R N} (hU : IsUnitary U) (A B : Mat R N) :
    matConj U A = B ↔ matMul U A = matMul B U := by
  constructor
  · intro h; rw [← h, matConj, matMul_assoc, hU.1, matMul_id]
  · intro h; rw [matConj, h, matMul_assoc, hU.2, matMul_id]

theorem matConj_dag_eq {N : Nat} (U A : Mat R N) :
    matDag (matConj U A) = matConj U (matDag A) := by
  simp only [matConj, matDag_mul, matDag_dag, matMul_assoc]

section MapMat
variable {S : Type v} [StarCommRing S] (f : StarRingHom R S)

theorem mapMat_id {N : Nat} : mapMat f (matId N) = matId N := by
  apply matExt; intro i j
  simp only [mapMat, matId]
  split
  · exact f.map_one
  · exact f.map_zero

theorem mapMat_neg {N : Nat} (A : Mat R N) : mapMat f (matNeg A) = matNeg (mapMat f A) :=
  matExt (fun i j => f.map_neg (A i j))

theorem mapMat_smul {N : Nat} (c : R) (A : Mat R N) :
    mapMat f (matSmul c A) = matSmul (f.toFun c) (mapMat f A) :=
  matExt (fun i j => f.map_mul c (A i j))

theorem mapMat_dag {N : Nat} (A : Mat R N) : mapMat f (matDag A) = matDag (mapMat f A) :=
  matExt (fun i j => f.map_star (A j i))

theorem mapMat_mul {N : Nat} (A B : Mat R N) :
    mapMat f (matMul A B) = matMul (mapMat f A) (mapMat f B) := by
  apply matExt; intro i j
  simp only [mapMat, matMul, sumFin_mapHom]
  exact sumFin_congr (fun k => f.map_mul (A i k) (B k j))

theorem mapMat_conj {N : Nat} (U A : Mat R N) :
    mapMat f (matConj U A) = matConj (mapMat f U) (mapMat f A) := by
  simp only [matConj, mapMat_mul, mapMat_dag]

theorem mapMat_injective (hf : ∀ a b, f.toFun a = f.toFun b → a = b) {N : Nat}
    {A B : Mat R N} (h : mapMat f A = mapMat f B) : A = B :=
  matExt (fun i j => hf _ _ (congrFun (congrFun h i) j))

theorem isUnitary_mapMat_iff (hf : ∀ a b, f.toFun a = f.toFun b → a = b) {N : Nat}
    (U : Mat R N) : IsUnitary (mapMat f U) ↔ IsUnitary U := by
  constructor
  · intro ⟨h1, h2⟩
    rw [← mapMat_dag, ← mapMat_mul, ← mapMat_id f] at h1 h2
    exact ⟨mapMat_injective f hf h1, mapMat_injective f hf h2⟩
  · intro ⟨h1, h2⟩
    exact ⟨by rw [← mapMat_dag, ← mapMat_mul, h1, mapMat_id],
           by rw [← mapMat_dag, ← mapMat_mul, h2, mapMat_id]⟩

end MapMat
end StarMatrices

-- ============================================================================
-- SECTION 1: NON-ADJOINT DERIVATIVE IDENTITY (PROP. 1.1), LEIBNIZ (THM. 2a),
--            AND MULTIPLICATIVE DERIVATIVE IDENTITY (EQ. 7)
-- ============================================================================

/-- Abstract unital *-monoid with central scalar action (models U(d^n), C*-algebras,
    and matrix algebras over any commutative *-ring). -/
structure StarScalarMonoid (K : Type u) (A : Type v) where
  kone : K
  kmul : K → K → K
  kstar : K → K
  kstar_mul : ∀ α β, kstar (kmul α β) = kmul (kstar α) (kstar β)
  kmul_comm : ∀ α β, kmul α β = kmul β α
  aone : A
  amul : A → A → A
  astar : A → A
  asmul : K → A → A
  amul_assoc : ∀ x y z, amul (amul x y) z = amul x (amul y z)
  aone_mul : ∀ x, amul aone x = x
  amul_aone : ∀ x, amul x aone = x
  astar_mul : ∀ x y, astar (amul x y) = amul (astar y) (astar x)
  astar_star : ∀ x, astar (astar x) = x
  astar_smul : ∀ α x, astar (asmul α x) = asmul (kstar α) (astar x)
  asmul_one : ∀ x, asmul kone x = x
  asmul_smul : ∀ α β x, asmul α (asmul β x) = asmul (kmul α β) x
  asmul_mul : ∀ α x y, amul (asmul α x) y = asmul α (amul x y)
  amul_asmul : ∀ α x y, amul x (asmul α y) = asmul α (amul x y)

def matStarScalarMonoid (R : Type u) [StarCommRing R] (N : Nat) : StarScalarMonoid R (Mat R N) where
  kone := rone
  kmul := rmul
  kstar := rstar
  kstar_mul := StarCommRing.star_mul
  kmul_comm := CommRingTwoCancel.mul_comm
  aone := matId N
  amul := matMul
  astar := matDag
  asmul := matSmul
  amul_assoc := matMul_assoc
  aone_mul := matId_mul
  amul_aone := matMul_id
  astar_mul := matDag_mul
  astar_star := matDag_dag
  astar_smul := matDag_smul
  asmul_one := matSmul_one
  asmul_smul := matSmul_smul
  asmul_mul := matSmul_mul
  amul_asmul := matMul_smul

section Prop1_1
variable {K : Type u} {A : Type v} (M : StarScalarMonoid K A)

/-- Abstract Pauli derivative `∂_W V := W V W* V*`. -/
def pauliDeriv (W V : A) : A :=
  M.amul (M.amul (M.amul W V) (M.astar W)) (M.astar V)

/-- Abstract conjugation `V W V*`. -/
def conjBy (V W : A) : A :=
  M.amul (M.amul V W) (M.astar V)

/-- Proposition 1.1 (Exact Non-Adjoint Derivative Identity — ALL primes, ALL dimensions):
    If `W_neg = α • W_h*` with `α α* = 1` and `W_h W_h* = 1`, then
      `W_h · (W_neg V W_neg* V*) = V W_h V*`
    without ever assuming inverse-closure of the target level `C^(k)`. -/
theorem prop1_1_non_adjoint_derivative_identity
    {α : K} {W_h W_neg V : A}
    (hα : M.kmul α (M.kstar α) = M.kone)
    (hWh : M.amul W_h (M.astar W_h) = M.aone)
    (hneg : W_neg = M.asmul α (M.astar W_h)) :
    M.amul W_h (pauliDeriv M W_neg V) = conjBy M V W_h := by
  simp only [pauliDeriv, conjBy, hneg, M.astar_smul, M.astar_star]
  rw [M.asmul_mul, M.asmul_mul, M.amul_asmul, M.asmul_smul, M.asmul_mul, M.amul_asmul,
      hα, M.asmul_one]
  simp only [M.amul_assoc]
  rw [← M.amul_assoc W_h (M.astar W_h), hWh, M.aone_mul]

/-- Corollary of Proposition 1.1: for ANY subset `S` invariant under left multiplication by
    `W_h` and `W_h*`, `V W_h V* ∈ S ↔ ∂_{-h} V ∈ S` (no inverse-closure of `S` required). -/
theorem prop1_1_conj_deriv_set_iff
    {α : K} {W_h W_neg V : A} {S : A → Prop}
    (hα : M.kmul α (M.kstar α) = M.kone)
    (hWhR : M.amul W_h (M.astar W_h) = M.aone)
    (hWhL : M.amul (M.astar W_h) W_h = M.aone)
    (hneg : W_neg = M.asmul α (M.astar W_h))
    (hS_left : ∀ X, S X → S (M.amul W_h X))
    (hS_left_dag : ∀ X, S X → S (M.amul (M.astar W_h) X)) :
    S (conjBy M V W_h) ↔ S (pauliDeriv M W_neg V) := by
  have hid := prop1_1_non_adjoint_derivative_identity M hα hWhR hneg (V := V)
  constructor
  · intro h
    have h1 := hS_left_dag _ h
    rw [← hid, ← M.amul_assoc, hWhL, M.aone_mul] at h1
    exact h1
  · intro h
    rw [← hid]
    exact hS_left _ h

/-- Theorem 2a Exact Non-Adjoint Leibniz Identity:
    `∂_W(U3 U1) = (∂_W U3) U3 (∂_W U1) U3*` for all unitaries `U3, U1` and `W`. -/
theorem thm2a_non_adjoint_leibniz_identity
    {W U3 U1 : A} (hW : M.amul (M.astar W) W = M.aone) (hU3 : M.amul (M.astar U3) U3 = M.aone) :
    pauliDeriv M W (M.amul U3 U1) =
      M.amul (M.amul (M.amul (pauliDeriv M W U3) U3) (pauliDeriv M W U1)) (M.astar U3) := by
  simp only [pauliDeriv, M.astar_mul]
  rw [M.amul_assoc (M.amul (M.amul W U3) (M.astar W)) (M.astar U3) U3, hU3, M.amul_aone]
  simp only [M.amul_assoc]
  rw [← M.amul_assoc (M.astar W) W, hW, M.aone_mul]

/-- Exact Multiplicative Derivative Identity (Eq. 7 of arXiv:2605.26983):
    If `W_{a+b} = τ • (W_b W_a)` with unit scalar `τ`, `W_b* W_b = 1`, and `U* U = 1`, then
      `∂_{W_{a+b}}(U) = (W_b (∂_{W_a} U) W_b*) (∂_{W_b} U)`. -/
theorem eq7_multiplicative_derivative_identity
    {τ : K} {W_a W_b W_ab U : A}
    (hτ : M.kmul τ (M.kstar τ) = M.kone)
    (hWbL : M.amul (M.astar W_b) W_b = M.aone)
    (hUL : M.amul (M.astar U) U = M.aone)
    (hWab : W_ab = M.asmul τ (M.amul W_b W_a)) :
    pauliDeriv M W_ab U =
      M.amul (conjBy M W_b (pauliDeriv M W_a U)) (pauliDeriv M W_b U) := by
  simp only [pauliDeriv, conjBy, hWab, M.astar_smul, M.astar_mul]
  rw [M.asmul_mul, M.asmul_mul, M.amul_asmul, M.asmul_smul, M.asmul_mul, hτ, M.asmul_one]
  symm
  calc M.amul (M.amul (M.amul W_b (M.amul (M.amul (M.amul W_a U) (M.astar W_a)) (M.astar U))) (M.astar W_b))
              (M.amul (M.amul (M.amul W_b U) (M.astar W_b)) (M.astar U))
      = M.amul (M.amul W_b (M.amul (M.amul (M.amul W_a U) (M.astar W_a)) (M.astar U)))
               (M.amul (M.amul (M.astar W_b) W_b) (M.amul (M.amul U (M.astar W_b)) (M.astar U))) := by
          simp only [M.amul_assoc]
    _ = M.amul (M.amul W_b (M.amul (M.amul (M.amul W_a U) (M.astar W_a)) (M.astar U)))
               (M.amul (M.amul U (M.astar W_b)) (M.astar U)) := by
          rw [hWbL, M.aone_mul]
    _ = M.amul (M.amul (M.amul W_b W_a) (M.amul U (M.astar W_a)))
               (M.amul (M.amul (M.astar U) U) (M.amul (M.astar W_b) (M.astar U))) := by
          simp only [M.amul_assoc]
    _ = M.amul (M.amul (M.amul W_b W_a) (M.amul U (M.astar W_a))) (M.amul (M.astar W_b) (M.astar U)) := by
          rw [hUL, M.aone_mul]
    _ = M.amul (M.amul (M.amul (M.amul W_b W_a) U) (M.amul (M.astar W_a) (M.astar W_b))) (M.astar U) := by
          simp only [M.amul_assoc]

end Prop1_1

-- ============================================================================
-- SECTION 2: 4-CONSTRAINT RE-ASSOCIATION COMBINATORIAL PIVOT LEMMA (THM. 2b)
-- ============================================================================

/-- Finite abelian group structure on `Fin N`. -/
structure FinAbGroup (N : Nat) where
  gzero : Fin N
  gadd : Fin N → Fin N → Fin N
  gneg : Fin N → Fin N
  add_assoc : ∀ a b c, gadd (gadd a b) c = gadd a (gadd b c)
  add_comm : ∀ a b, gadd a b = gadd b a
  zero_add : ∀ a, gadd gzero a = a
  add_left_neg : ∀ a, gadd (gneg a) a = gzero

namespace FinAbGroup

def gsub {N : Nat} (G : FinAbGroup N) (a b : Fin N) : Fin N := G.gadd a (G.gneg b)

theorem add_zero {N : Nat} (G : FinAbGroup N) (a : Fin N) : G.gadd a G.gzero = a := by
  rw [G.add_comm, G.zero_add]

theorem add_right_neg {N : Nat} (G : FinAbGroup N) (a : Fin N) : G.gadd a (G.gneg a) = G.gzero := by
  rw [G.add_comm, G.add_left_neg]

theorem neg_neg {N : Nat} (G : FinAbGroup N) (a : Fin N) : G.gneg (G.gneg a) = a := by
  have h1 : G.gadd (G.gneg (G.gneg a)) (G.gadd (G.gneg a) a) =
            G.gadd (G.gadd (G.gneg (G.gneg a)) (G.gneg a)) a := (G.add_assoc _ _ _).symm
  rw [G.add_left_neg, G.add_left_neg, G.add_zero, G.zero_add] at h1
  exact h1

theorem neg_add {N : Nat} (G : FinAbGroup N) (a b : Fin N) :
    G.gneg (G.gadd a b) = G.gadd (G.gneg a) (G.gneg b) := by
  have h : G.gadd (G.gadd a b) (G.gadd (G.gneg a) (G.gneg b)) = G.gzero := by
    rw [G.add_assoc, ← G.add_assoc b (G.gneg a), G.add_comm b (G.gneg a),
        G.add_assoc (G.gneg a), G.add_right_neg, G.add_zero, G.add_right_neg]
  have h1 : G.gadd (G.gneg (G.gadd a b)) (G.gadd (G.gadd a b) (G.gadd (G.gneg a) (G.gneg b))) =
            G.gadd (G.gneg (G.gadd a b)) G.gzero := congrArg (G.gadd (G.gneg (G.gadd a b))) h
  rw [← G.add_assoc, G.add_left_neg, G.zero_add, G.add_zero] at h1
  exact h1.symm

theorem add_cancel_left {N : Nat} (G : FinAbGroup N) (a x : Fin N) :
    G.gadd (G.gneg a) (G.gadd a x) = x := by
  rw [← G.add_assoc, G.add_left_neg, G.zero_add]

theorem add_cancel_right {N : Nat} (G : FinAbGroup N) (a x : Fin N) :
    G.gadd a (G.gadd (G.gneg a) x) = x := by
  rw [← G.add_assoc, G.add_right_neg, G.zero_add]

theorem sub_sub_self {N : Nat} (G : FinAbGroup N) (a x : Fin N) :
    G.gsub a (G.gsub a x) = x := by
  simp only [gsub, G.neg_add, G.neg_neg]
  rw [← G.add_assoc, G.add_right_neg, G.zero_add]

theorem sub_add_cancel {N : Nat} (G : FinAbGroup N) (a b : Fin N) :
    G.gadd (G.gsub a b) b = a := by
  simp only [gsub, G.add_assoc, G.add_left_neg, G.add_zero]

end FinAbGroup

/-- Count of elements `i : Fin N` satisfying `P i = true`. -/
def countFin : {N : Nat} → (Fin N → Bool) → Nat
  | 0, _ => 0
  | N + 1, P => countFin (fun i : Fin N => P i.castSucc) + (if P (Fin.last N) then 1 else 0)

theorem countFin_congr {N : Nat} {P Q : Fin N → Bool} (h : ∀ i, P i = Q i) :
    countFin P = countFin Q := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [countFin, ih (fun i => h i.castSucc), h (Fin.last N)]

theorem countFin_add_not {N : Nat} (P : Fin N → Bool) :
    countFin P + countFin (fun i => !P i) = N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [countFin]
    have hih := ih (fun i : Fin N => P i.castSucc)
    have hb : (if P (Fin.last N) then 1 else 0) + (if !P (Fin.last N) then 1 else 0) = 1 := by
      cases P (Fin.last N) <;> rfl
    omega

theorem countFin_le {N : Nat} (P : Fin N → Bool) : countFin P ≤ N := by
  have h := countFin_add_not P; omega

theorem countFin_all_true {N : Nat} (P : Fin N → Bool) (h : ∀ i, P i = true) :
    countFin P = N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [countFin, h (Fin.last N), ↓reduceIte]
    rw [ih (fun i => P i.castSucc) (fun i => h i.castSucc)]

theorem countFin_all_false {N : Nat} : countFin (fun _ : Fin N => false) = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [countFin, ih]

theorem exists_of_countFin_pos {N : Nat} {P : Fin N → Bool} (h : 0 < countFin P) :
    ∃ x : Fin N, P x = true := by
  induction N with
  | zero => simp [countFin] at h
  | succ N ih =>
    simp only [countFin] at h
    cases hlast : P (Fin.last N)
    · simp only [hlast, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨x, hx⟩ := ih h
      exact ⟨x.castSucc, hx⟩
    · exact ⟨Fin.last N, hlast⟩

theorem countFin_or_le {N : Nat} (P Q : Fin N → Bool) :
    countFin (fun i => P i || Q i) ≤ countFin P + countFin Q := by
  induction N with
  | zero => simp [countFin]
  | succ N ih =>
    simp only [countFin]
    have hih := ih (fun i => P i.castSucc) (fun i => Q i.castSucc)
    have hb : (if P (Fin.last N) || Q (Fin.last N) then 1 else 0) ≤
              (if P (Fin.last N) then 1 else 0) + (if Q (Fin.last N) then 1 else 0) := by
      cases P (Fin.last N) <;> cases Q (Fin.last N) <;> decide
    omega

theorem countFin_mono {N : Nat} {P Q : Fin N → Bool} (h : ∀ i, P i = true → Q i = true) :
    countFin P ≤ countFin Q := by
  induction N with
  | zero => simp [countFin]
  | succ N ih =>
    simp only [countFin]
    have hih := ih (fun i => h i.castSucc)
    cases hp : P (Fin.last N)
    · cases hq : Q (Fin.last N) <;> simp <;> omega
    · have hq := h (Fin.last N) hp
      simp [hq]; omega

private def swapLast {N : Nat} (a x : Fin (N + 1)) : Fin (N + 1) :=
  if x = Fin.last N then a else if x = a then Fin.last N else x

private theorem swapLast_inv {N : Nat} (a x : Fin (N + 1)) :
    swapLast a (swapLast a x) = x := by
  simp only [swapLast]
  by_cases h1 : x = Fin.last N
  · subst h1
    by_cases h2 : a = Fin.last N
    · simp [h2]
    · simp [h2]
  · by_cases h2 : x = a
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem countFin_update {N : Nat} (Q : Fin N → Bool) (a : Fin N) (v : Bool) :
    countFin (fun i => if i = a then v else Q i) + (if Q a then 1 else 0) =
      countFin Q + (if v then 1 else 0) := by
  induction N with
  | zero => exact Fin.elim0 a
  | succ N ih =>
    simp only [countFin]
    by_cases ha : a = Fin.last N
    · subst ha
      have hcongr : countFin (fun i : Fin N => if i.castSucc = Fin.last N then v else Q i.castSucc) =
                    countFin (fun i : Fin N => Q i.castSucc) :=
        countFin_congr (fun i => by simp [fin_castSucc_ne_last i])
      rw [hcongr]
      simp only [↓reduceIte]
      omega
    · have halt : a.val < N := by
        have := a.isLt
        have hne : a.val ≠ N := fun hv => ha (Fin.ext hv)
        omega
      let a' : Fin N := ⟨a.val, halt⟩
      have ha_eq : a'.castSucc = a := Fin.ext rfl
      have hne_last : Fin.last N ≠ a := Ne.symm ha
      simp only [hne_last, ↓reduceIte]
      have hcongr : countFin (fun i : Fin N => if i.castSucc = a then v else Q i.castSucc) =
                    countFin (fun i : Fin N => if i = a' then v else Q i.castSucc) := by
        apply countFin_congr; intro i
        have hiff : i.castSucc = a ↔ i = a' := by
          constructor
          · intro h; exact Fin.ext (by simpa [a'] using congrArg Fin.val h)
          · intro h; subst h; exact ha_eq
        by_cases hi : i = a'
        · rw [if_pos (hiff.mpr hi), if_pos hi]
        · rw [if_neg (fun h => hi (hiff.mp h)), if_neg hi]
      rw [hcongr]
      have hih := ih (fun i : Fin N => Q i.castSucc) a'
      rw [ha_eq] at hih
      omega

private theorem countFin_swapLast {N : Nat} (a : Fin (N + 1)) (P : Fin (N + 1) → Bool) :
    countFin (fun x => P (swapLast a x)) = countFin P := by
  by_cases ha : a = Fin.last N
  · subst ha
    apply countFin_congr; intro x
    simp only [swapLast]
    by_cases hx : x = Fin.last N
    · subst hx; simp
    · simp [hx]
  · have halt : a.val < N := by
      have := a.isLt
      have hne : a.val ≠ N := fun hv => ha (Fin.ext hv)
      omega
    let a' : Fin N := ⟨a.val, halt⟩
    have ha_eq : a'.castSucc = a := Fin.ext rfl
    simp only [countFin, swapLast, ↓reduceIte]
    have hcongr : countFin (fun i : Fin N => P (if i.castSucc = Fin.last N then a
                                                 else if i.castSucc = a then Fin.last N else i.castSucc)) =
                  countFin (fun i : Fin N => if i = a' then P (Fin.last N) else P i.castSucc) := by
      apply countFin_congr; intro i
      simp only [fin_castSucc_ne_last i, ↓reduceIte]
      have hiff : i.castSucc = a ↔ i = a' := by
        constructor
        · intro h; exact Fin.ext (by simpa [a'] using congrArg Fin.val h)
        · intro h; subst h; exact ha_eq
      by_cases hi : i = a'
      · rw [if_pos (hiff.mpr hi), if_pos hi]
      · rw [if_neg (fun h => hi (hiff.mp h)), if_neg hi]
    rw [hcongr]
    have hupd := countFin_update (fun i : Fin N => P i.castSucc) a' (P (Fin.last N))
    rw [ha_eq] at hupd
    exact hupd

/-- Exact bijection invariance of `countFin` on `Fin N` (100% constructive, zero Choice). -/
theorem countFin_bijection {N : Nat} (f g : Fin N → Fin N)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (P : Fin N → Bool) :
    countFin (fun x => P (f x)) = countFin P := by
  induction N with
  | zero => rfl
  | succ N ih =>
    let a := f (Fin.last N)
    let f' : Fin (N + 1) → Fin (N + 1) := fun x => swapLast a (f x)
    let g' : Fin (N + 1) → Fin (N + 1) := fun y => g (swapLast a y)
    have hf'_last : f' (Fin.last N) = Fin.last N := by
      simp only [f', swapLast, a]
      by_cases ha : f (Fin.last N) = Fin.last N
      · simp [ha]
      · simp [ha]
    have hg'_f' : ∀ x, g' (f' x) = x := by
      intro x; simp only [g', f', swapLast_inv, hgf]
    have hf'_g' : ∀ y, f' (g' y) = y := by
      intro y; simp only [f', g', hfg, swapLast_inv]
    have hf'_lt : ∀ i : Fin N, (f' i.castSucc).val < N := by
      intro i
      have hne : f' i.castSucc ≠ Fin.last N := by
        intro heq
        have h1 := congrArg g' heq
        rw [hg'_f'] at h1
        have h2 : g' (Fin.last N) = Fin.last N := by
          calc g' (Fin.last N) = g' (f' (Fin.last N)) := by rw [hf'_last]
            _ = Fin.last N := hg'_f' (Fin.last N)
        rw [h2] at h1
        exact fin_castSucc_ne_last i h1
      have hlt := (f' i.castSucc).isLt
      have hnv : (f' i.castSucc).val ≠ N := fun hv => hne (Fin.ext hv)
      omega
    have hg'_lt : ∀ j : Fin N, (g' j.castSucc).val < N := by
      intro j
      have hne : g' j.castSucc ≠ Fin.last N := by
        intro heq
        have h1 := congrArg f' heq
        rw [hf'_g', hf'_last] at h1
        exact fin_castSucc_ne_last j h1
      have hlt := (g' j.castSucc).isLt
      have hnv : (g' j.castSucc).val ≠ N := fun hv => hne (Fin.ext hv)
      omega
    let f0 : Fin N → Fin N := fun i => ⟨(f' i.castSucc).val, hf'_lt i⟩
    let g0 : Fin N → Fin N := fun j => ⟨(g' j.castSucc).val, hg'_lt j⟩
    have hg0f0 : ∀ i, g0 (f0 i) = i := by
      intro i; apply Fin.ext
      have hcs : (f0 i).castSucc = f' i.castSucc := Fin.ext rfl
      show (g' (f0 i).castSucc).val = i.val
      rw [hcs, hg'_f']; rfl
    have hf0g0 : ∀ j, f0 (g0 j) = j := by
      intro j; apply Fin.ext
      have hcs : (g0 j).castSucc = g' j.castSucc := Fin.ext rfl
      show (f' (g0 j).castSucc).val = j.val
      rw [hcs, hf'_g']; rfl
    let Q : Fin (N + 1) → Bool := fun y => P (swapLast a y)
    have hPQ : countFin (fun x => P (f x)) = countFin (fun x => Q (f' x)) :=
      countFin_congr (fun x => by simp only [Q, f', swapLast_inv])
    rw [hPQ]
    simp only [countFin, hf'_last]
    have hstep : countFin (fun i : Fin N => Q (f' i.castSucc)) =
                 countFin (fun i : Fin N => Q (f0 i).castSucc) :=
      countFin_congr (fun i => congrArg Q (Fin.ext rfl))
    rw [hstep, ih f0 g0 hg0f0 hf0g0 (fun j : Fin N => Q j.castSucc)]
    exact countFin_swapLast a P

/-- Theorem 2b Combinatorial Union Bound (ALL finite spaces `Fin N`):
    If the sum of the complement sizes of 4 predicates is strictly less than `N`,
    then their 4-fold intersection is non-empty. -/
theorem thm2b_four_translate_nonempty_intersection {N : Nat}
    (P1 P2 P3 P4 : Fin N → Bool)
    (h : countFin (fun x => !P1 x) + countFin (fun x => !P2 x) +
         countFin (fun x => !P3 x) + countFin (fun x => !P4 x) < N) :
    ∃ c : Fin N, P1 c = true ∧ P2 c = true ∧ P3 c = true ∧ P4 c = true := by
  let B : Fin N → Bool := fun x => !P1 x || !P2 x || !P3 x || !P4 x
  have h1 : countFin (fun x => (!P1 x || !P2 x) || (!P3 x || !P4 x)) ≤
            countFin (fun x => !P1 x || !P2 x) + countFin (fun x => !P3 x || !P4 x) :=
    countFin_or_le _ _
  have h2 : countFin (fun x => !P1 x || !P2 x) ≤
            countFin (fun x => !P1 x) + countFin (fun x => !P2 x) := countFin_or_le _ _
  have h3 : countFin (fun x => !P3 x || !P4 x) ≤
            countFin (fun x => !P3 x) + countFin (fun x => !P4 x) := countFin_or_le _ _
  have hB : countFin B = countFin (fun x => (!P1 x || !P2 x) || (!P3 x || !P4 x)) :=
    countFin_congr (fun x => by simp only [B, Bool.or_assoc])
  have hBlt : countFin B < N := by omega
  have hcomp : countFin (fun x => !B x) + countFin B = N := by
    have := countFin_add_not B; omega
  have hpos : 0 < countFin (fun x => !B x) := by omega
  obtain ⟨c, hc⟩ := exists_of_countFin_pos hpos
  refine ⟨c, ?_, ?_, ?_, ?_⟩ <;>
    (cases h1c : P1 c <;> cases h2c : P2 c <;> cases h3c : P3 c <;> cases h4c : P4 c <;>
      simp [B, h1c, h2c, h3c, h4c] at hc ⊢)

/-- Theorem 2b Step 3 Pivot Existence:
    On ANY finite abelian group `G` of order `N`, if `A ⊆ G` has complement `< N/4`
    (`4 * (N - |A|) < N`), then for any `a1 + b1 = a2 + b2` (`u := a2 - a1`),
    there exists `c` with `c, u - c, a1 + c, b2 + (u - c) = b1 - c ∈ A`. -/
theorem thm2b_step3_pivot_exists {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool)
    (hη : 4 * (N - countFin A) < N)
    (a1 b1 a2 b2 : Fin N) (hsum : G.gadd a1 b1 = G.gadd a2 b2) :
    ∃ c : Fin N,
      let d := G.gsub (G.gsub a2 a1) c
      A c = true ∧ A d = true ∧ A (G.gadd a1 c) = true ∧ A (G.gadd b2 d) = true ∧
      G.gadd b2 d = G.gsub b1 c ∧ G.gadd (G.gadd a1 c) d = a2 ∧
      G.gadd (G.gadd b2 d) c = b1 := by
  let u := G.gsub a2 a1
  have hcomp : countFin (fun x => !A x) = N - countFin A := by
    have := countFin_add_not A; omega
  have h1 : countFin (fun x => !A x) = N - countFin A := hcomp
  have h2 : countFin (fun x => !A (G.gsub u x)) = N - countFin A := by
    rw [countFin_bijection (fun x => G.gsub u x) (fun x => G.gsub u x)
          (G.sub_sub_self u) (G.sub_sub_self u) (fun y => !A y), hcomp]
  have h3 : countFin (fun x => !A (G.gadd a1 x)) = N - countFin A := by
    rw [countFin_bijection (fun x => G.gadd a1 x) (fun x => G.gadd (G.gneg a1) x)
          (G.add_cancel_left a1) (G.add_cancel_right a1) (fun y => !A y), hcomp]
  have h4 : countFin (fun x => !A (G.gsub b1 x)) = N - countFin A := by
    rw [countFin_bijection (fun x => G.gsub b1 x) (fun x => G.gsub b1 x)
          (G.sub_sub_self b1) (G.sub_sub_self b1) (fun y => !A y), hcomp]
  have hlt : countFin (fun x => !A x) + countFin (fun x => !A (G.gsub u x)) +
             countFin (fun x => !A (G.gadd a1 x)) + countFin (fun x => !A (G.gsub b1 x)) < N := by
    rw [h1, h2, h3, h4]; omega
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ :=
    thm2b_four_translate_nonempty_intersection
      A (fun x => A (G.gsub u x)) (fun x => A (G.gadd a1 x)) (fun x => A (G.gsub b1 x)) hlt
  have hub : G.gadd b2 u = b1 := by
    have hstep : G.gadd a1 (G.gadd b2 u) = G.gadd a1 b1 := by
      calc G.gadd a1 (G.gadd b2 u)
          = G.gadd (G.gadd u a1) b2 := by
              rw [G.add_comm b2 u, ← G.add_assoc, G.add_comm a1 u]
        _ = G.gadd a2 b2 := by rw [G.sub_add_cancel a2 a1]
        _ = G.gadd a1 b1 := hsum.symm
    have hc := congrArg (G.gadd (G.gneg a1)) hstep
    rw [G.add_cancel_left, G.add_cancel_left] at hc
    exact hc
  have hbd : G.gadd b2 (G.gsub u c) = G.gsub b1 c := by
    simp only [FinAbGroup.gsub, ← G.add_assoc, hub]
  have hacd : G.gadd (G.gadd a1 c) (G.gsub u c) = a2 := by
    calc G.gadd (G.gadd a1 c) (G.gsub u c)
        = G.gadd a1 (G.gadd u (G.gadd c (G.gneg c))) := by
            simp only [FinAbGroup.gsub]
            rw [G.add_assoc, ← G.add_assoc c u, G.add_comm c u, G.add_assoc u c]
      _ = G.gadd u a1 := by rw [G.add_right_neg, G.add_zero, G.add_comm]
      _ = a2 := G.sub_add_cancel a2 a1
  have hbdc : G.gadd (G.gadd b2 (G.gsub u c)) c = b1 := by
    rw [hbd, G.sub_add_cancel b1 c]
  refine ⟨c, hc1, hc2, hc3, ?_, hbd, hacd, hbdc⟩
  rw [hbd]; exact hc4

/-- Theorem 2b Step 4 Single-Pivot Existence:
    If `4 * (N - |A|) < N`, then for any `a, b, a', b' ∈ G`, there exists a pivot `r`
    such that `r, s := a' + b - r, b' + s, r + a ∈ A` and `(b' + s) + (r + a) = (a' + b') + (a + b)`. -/
theorem thm2b_step4_pivot_exists {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool)
    (hη : 4 * (N - countFin A) < N)
    (a b a' b' : Fin N) :
    ∃ r : Fin N,
      let s := G.gsub (G.gadd a' b) r
      A r = true ∧ A s = true ∧ A (G.gadd b' s) = true ∧ A (G.gadd r a) = true ∧
      G.gadd s r = G.gadd a' b ∧
      G.gadd (G.gadd b' s) (G.gadd r a) = G.gadd (G.gadd b' a') (G.gadd b a) := by
  let w1 := G.gadd a' b
  let w2 := G.gadd b' w1
  have hcomp : countFin (fun x => !A x) = N - countFin A := by
    have := countFin_add_not A; omega
  have h1 : countFin (fun x => !A x) = N - countFin A := hcomp
  have h2 : countFin (fun x => !A (G.gsub w1 x)) = N - countFin A := by
    rw [countFin_bijection (fun x => G.gsub w1 x) (fun x => G.gsub w1 x)
          (G.sub_sub_self w1) (G.sub_sub_self w1) (fun y => !A y), hcomp]
  have h3 : countFin (fun x => !A (G.gsub w2 x)) = N - countFin A := by
    rw [countFin_bijection (fun x => G.gsub w2 x) (fun x => G.gsub w2 x)
          (G.sub_sub_self w2) (G.sub_sub_self w2) (fun y => !A y), hcomp]
  have h4 : countFin (fun x => !A (G.gadd a x)) = N - countFin A := by
    rw [countFin_bijection (fun x => G.gadd a x) (fun x => G.gadd (G.gneg a) x)
          (G.add_cancel_left a) (G.add_cancel_right a) (fun y => !A y), hcomp]
  have hlt : countFin (fun x => !A x) + countFin (fun x => !A (G.gsub w1 x)) +
             countFin (fun x => !A (G.gsub w2 x)) + countFin (fun x => !A (G.gadd a x)) < N := by
    rw [h1, h2, h3, h4]; omega
  obtain ⟨r, hr1, hr2, hr3, hr4⟩ :=
    thm2b_four_translate_nonempty_intersection
      A (fun x => A (G.gsub w1 x)) (fun x => A (G.gsub w2 x)) (fun x => A (G.gadd a x)) hlt
  have hsr : G.gadd (G.gsub w1 r) r = w1 := G.sub_add_cancel w1 r
  have hbs : G.gadd b' (G.gsub w1 r) = G.gsub w2 r := by
    simp only [FinAbGroup.gsub, w2, G.add_assoc]
  have htot : G.gadd (G.gadd b' (G.gsub w1 r)) (G.gadd r a) = G.gadd (G.gadd b' a') (G.gadd b a) := by
    calc G.gadd (G.gadd b' (G.gsub w1 r)) (G.gadd r a)
        = G.gadd b' (G.gadd (G.gadd (G.gsub w1 r) r) a) := by simp only [G.add_assoc]
      _ = G.gadd b' (G.gadd (G.gadd a' b) a) := by rw [hsr]
      _ = G.gadd (G.gadd b' a') (G.gadd b a) := by simp only [G.add_assoc]
  refine ⟨r, hr1, hr2, ?_, ?_, hsr, htot⟩
  · rw [hbs]; exact hr3
  · rw [G.add_comm r a]; exact hr4

/-- Abstract abelian phase group `K` acting centrally on an associative monoid `M`
    for exact 2-cocycle re-association cancellation (Thm. 2b Steps 3 & 4). -/
structure PhaseAction (K : Type u) (M : Type v) where
  kone : K
  kmul : K → K → K
  kinv : K → K
  kmul_assoc : ∀ a b c, kmul (kmul a b) c = kmul a (kmul b c)
  kmul_comm : ∀ a b, kmul a b = kmul b a
  kone_mul : ∀ a, kmul kone a = a
  kinv_mul : ∀ a, kmul (kinv a) a = kone
  mmul : M → M → M
  msmul : K → M → M
  mmul_assoc : ∀ x y z, mmul (mmul x y) z = mmul x (mmul y z)
  msmul_one : ∀ x, msmul kone x = x
  msmul_smul : ∀ a b x, msmul a (msmul b x) = msmul (kmul a b) x
  msmul_mul : ∀ a x y, mmul (msmul a x) y = msmul a (mmul x y)
  mmul_msmul : ∀ a x y, mmul x (msmul a y) = msmul a (mmul x y)

section CocycleReassoc
variable {G : Type w} {K : Type u} {M : Type v} (PA : PhaseAction K M)

private theorem kmul_inv_right (a : K) : PA.kmul a (PA.kinv a) = PA.kone := by
  rw [PA.kmul_comm, PA.kinv_mul]

private theorem kmul_one_right (a : K) : PA.kmul a PA.kone = a := by
  rw [PA.kmul_comm, PA.kone_mul]

/-- Exact 4-Fold 2-Cocycle Associativity Identity:
    For any associative binary operation `gadd` on `G` and exact 2-cocycle `τ : G → G → K`
    obeying `τ(x+y, z) τ(x, y) = τ(x, y+z) τ(y, z)`:
      `τ(x+y+z, w) τ(x+y, z) τ(x, y) = τ(x, y+z+w) τ(y, z+w) τ(z, w)`. -/
theorem thm2b_cocycle_four_fold_assoc
    (gadd : G → G → G)
    (τ : G → G → K)
    (hcoc : ∀ x y z, PA.kmul (τ (gadd x y) z) (τ x y) = PA.kmul (τ x (gadd y z)) (τ y z))
    (x y z w : G) :
    PA.kmul (PA.kmul (τ (gadd (gadd x y) z) w) (τ (gadd x y) z)) (τ x y) =
      PA.kmul (PA.kmul (τ x (gadd y (gadd z w))) (τ y (gadd z w))) (τ z w) := by
  calc PA.kmul (PA.kmul (τ (gadd (gadd x y) z) w) (τ (gadd x y) z)) (τ x y)
      = PA.kmul (PA.kmul (τ (gadd x y) (gadd z w)) (τ z w)) (τ x y) := by
          rw [hcoc (gadd x y) z w]
    _ = PA.kmul (PA.kmul (τ (gadd x y) (gadd z w)) (τ x y)) (τ z w) := by
          rw [PA.kmul_assoc, PA.kmul_comm (τ z w) (τ x y), ← PA.kmul_assoc]
    _ = PA.kmul (PA.kmul (τ x (gadd y (gadd z w))) (τ y (gadd z w))) (τ z w) := by
          rw [hcoc x y (gadd z w)]

/-- Exact Middle-2-Cocycle Re-Association Identity (used in Step 4):
    `τ(b'+a', b+a) τ(b', a') τ(b, a) = τ(b', (a'+b)+a) τ(a'+b, a) τ(a', b)`. -/
theorem thm2b_cocycle_middle_reassoc
    (gadd : G → G → G) (gadd_assoc : ∀ a b c, gadd (gadd a b) c = gadd a (gadd b c))
    (τ : G → G → K)
    (hcoc : ∀ x y z, PA.kmul (τ (gadd x y) z) (τ x y) = PA.kmul (τ x (gadd y z)) (τ y z))
    (b' a' b a : G) :
    PA.kmul (PA.kmul (τ (gadd b' a') (gadd b a)) (τ b' a')) (τ b a) =
      PA.kmul (PA.kmul (τ b' (gadd (gadd a' b) a)) (τ (gadd a' b) a)) (τ a' b) := by
  calc PA.kmul (PA.kmul (τ (gadd b' a') (gadd b a)) (τ b' a')) (τ b a)
      = PA.kmul (PA.kmul (τ b' (gadd a' (gadd b a))) (τ a' (gadd b a))) (τ b a) := by
          rw [hcoc b' a' (gadd b a)]
    _ = PA.kmul (τ b' (gadd a' (gadd b a))) (PA.kmul (τ a' (gadd b a)) (τ b a)) := by
          rw [PA.kmul_assoc]
    _ = PA.kmul (τ b' (gadd (gadd a' b) a)) (PA.kmul (τ (gadd a' b) a) (τ a' b)) := by
          rw [← hcoc a' b a, gadd_assoc a' b a]
    _ = PA.kmul (PA.kmul (τ b' (gadd (gadd a' b) a)) (τ (gadd a' b) a)) (τ a' b) := by
          rw [← PA.kmul_assoc]

/-- Theorem 2b Step 3 Exact 2-Cocycle Cancellation:
    Given `b1 = (b2 + d) + c` and `a2 = d + (c + a1)` and the 4 Step-2 triple identities,
    all `τ`-cocycle factors cancel identically on 4-fold products, leaving the exact scalar ratio
    `θ4 * θ3 * θ2⁻¹ * θ1⁻¹`. -/
theorem thm2b_step3_reassociation_cancellation
    (gadd : G → G → G)
    (τ : G → G → K)
    (hcoc : ∀ x y z, PA.kmul (τ (gadd x y) z) (τ x y) = PA.kmul (τ x (gadd y z)) (τ y z))
    (ψ : G → M) (a1 b1 a2 b2 c d : G)
    (hb1 : b1 = gadd (gadd b2 d) c)
    (ha2 : a2 = gadd d (gadd c a1))
    (θ1 θ2 θ3 θ4 : K)
    (h1 : ψ (gadd c a1) = PA.msmul (PA.kmul θ1 (τ c a1)) (PA.mmul (ψ c) (ψ a1)))
    (h2 : ψ a2 = PA.msmul (PA.kmul θ2 (τ d (gadd c a1))) (PA.mmul (ψ d) (ψ (gadd c a1))))
    (h3 : ψ (gadd b2 d) = PA.msmul (PA.kmul θ3 (τ b2 d)) (PA.mmul (ψ b2) (ψ d)))
    (h4 : ψ b1 = PA.msmul (PA.kmul θ4 (τ (gadd b2 d) c)) (PA.mmul (ψ (gadd b2 d)) (ψ c))) :
    PA.msmul (τ b1 a1) (PA.mmul (ψ b1) (ψ a1)) =
      PA.msmul (PA.kmul (PA.kmul θ4 θ3) (PA.kmul (PA.kinv θ2) (PA.kinv θ1)))
               (PA.msmul (τ b2 a2) (PA.mmul (ψ b2) (ψ a2))) := by
  let P4 : M := PA.mmul (PA.mmul (PA.mmul (ψ b2) (ψ d)) (ψ c)) (ψ a1)
  have hreord5 : ∀ s t1 t2 x y : K,
      PA.kmul s (PA.kmul (PA.kmul t1 x) (PA.kmul t2 y)) =
      PA.kmul (PA.kmul t1 t2) (PA.kmul (PA.kmul s x) y) := by
    intro s t1 t2 x y
    calc PA.kmul s (PA.kmul (PA.kmul t1 x) (PA.kmul t2 y))
        = PA.kmul s (PA.kmul t1 (PA.kmul x (PA.kmul t2 y))) := by rw [PA.kmul_assoc]
      _ = PA.kmul s (PA.kmul t1 (PA.kmul t2 (PA.kmul x y))) := by
            rw [← PA.kmul_assoc x t2 y, PA.kmul_comm x t2, PA.kmul_assoc t2 x y]
      _ = PA.kmul s (PA.kmul (PA.kmul t1 t2) (PA.kmul x y)) := by rw [← PA.kmul_assoc t1 t2]
      _ = PA.kmul (PA.kmul t1 t2) (PA.kmul s (PA.kmul x y)) := by
            rw [← PA.kmul_assoc, PA.kmul_comm s (PA.kmul t1 t2), PA.kmul_assoc]
      _ = PA.kmul (PA.kmul t1 t2) (PA.kmul (PA.kmul s x) y) := by rw [← PA.kmul_assoc s x y]
  have hLHS : PA.msmul (τ b1 a1) (PA.mmul (ψ b1) (ψ a1)) =
      PA.msmul (PA.kmul (PA.kmul θ4 θ3)
                        (PA.kmul (PA.kmul (τ (gadd (gadd b2 d) c) a1) (τ (gadd b2 d) c)) (τ b2 d))) P4 := by
    rw [h4, h3, PA.msmul_mul, PA.msmul_mul, PA.msmul_mul, PA.msmul_smul, PA.msmul_smul, hb1]
    congr 1
    rw [PA.kmul_assoc]
    exact hreord5 _ _ _ _ _
  have hRHS_base : PA.msmul (τ b2 a2) (PA.mmul (ψ b2) (ψ a2)) =
      PA.msmul (PA.kmul (PA.kmul θ2 θ1)
                        (PA.kmul (PA.kmul (τ b2 (gadd d (gadd c a1))) (τ d (gadd c a1))) (τ c a1))) P4 := by
    rw [h2, h1, PA.mmul_msmul, PA.mmul_msmul, PA.mmul_msmul, PA.msmul_smul, PA.msmul_smul, ha2]
    simp only [P4, PA.mmul_assoc]
    congr 1
    rw [PA.kmul_assoc]
    exact hreord5 _ _ _ _ _
  rw [hLHS, hRHS_base, PA.msmul_smul]
  rw [thm2b_cocycle_four_fold_assoc PA gadd τ hcoc b2 d c a1]
  congr 1
  have hcancel : PA.kmul (PA.kmul (PA.kinv θ2) (PA.kinv θ1)) (PA.kmul θ2 θ1) = PA.kone := by
    calc PA.kmul (PA.kmul (PA.kinv θ2) (PA.kinv θ1)) (PA.kmul θ2 θ1)
        = PA.kmul (PA.kmul (PA.kinv θ2) θ2) (PA.kmul (PA.kinv θ1) θ1) := by
            simp only [PA.kmul_assoc]
            rw [← PA.kmul_assoc (PA.kinv θ1) θ2, PA.kmul_comm (PA.kinv θ1) θ2, PA.kmul_assoc θ2]
      _ = PA.kone := by rw [PA.kinv_mul, PA.kinv_mul, PA.kone_mul]
  calc PA.kmul (PA.kmul θ4 θ3)
               (PA.kmul (PA.kmul (τ b2 (gadd d (gadd c a1))) (τ d (gadd c a1))) (τ c a1))
      = PA.kmul (PA.kmul (PA.kmul θ4 θ3) PA.kone)
                (PA.kmul (PA.kmul (τ b2 (gadd d (gadd c a1))) (τ d (gadd c a1))) (τ c a1)) := by
          rw [kmul_one_right PA]
    _ = PA.kmul (PA.kmul (PA.kmul θ4 θ3) (PA.kmul (PA.kmul (PA.kinv θ2) (PA.kinv θ1)) (PA.kmul θ2 θ1)))
                (PA.kmul (PA.kmul (τ b2 (gadd d (gadd c a1))) (τ d (gadd c a1))) (τ c a1)) := by
          rw [hcancel]
    _ = PA.kmul (PA.kmul (PA.kmul θ4 θ3) (PA.kmul (PA.kinv θ2) (PA.kinv θ1)))
                (PA.kmul (PA.kmul θ2 θ1)
                         (PA.kmul (PA.kmul (τ b2 (gadd d (gadd c a1))) (τ d (gadd c a1))) (τ c a1))) := by
          simp only [PA.kmul_assoc]

/-- Theorem 2b Step 4 Single-Pivot Global Extension Cocycle:
    Combining two Step-3 transitions (`γ1, γ2`) and two Step-2 triples (`θ_bs, θ_ra`)
    around pivot `(s, r)` yields the exact global scalar relation
      `τ(h', h) • (Ψ(h') Ψ(h)) = (γ1 * γ2 * θ_bs⁻¹ * θ_ra⁻¹) • Ψ(h' + h)`. -/
theorem thm2b_step4_single_pivot_global_cocycle
    (gadd : G → G → G) (gadd_assoc : ∀ a b c, gadd (gadd a b) c = gadd a (gadd b c))
    (τ : G → G → K)
    (hcoc : ∀ x y z, PA.kmul (τ (gadd x y) z) (τ x y) = PA.kmul (τ x (gadd y z)) (τ y z))
    (ψ : G → M) (a b a' b' a'' b'' s r : G)
    (hsr : gadd s r = gadd a' b)
    (γ1 γ2 θ_bs θ_ra : K)
    (hstep3_1 : PA.msmul (τ a' b) (PA.mmul (ψ a') (ψ b)) =
                PA.msmul γ1 (PA.msmul (τ s r) (PA.mmul (ψ s) (ψ r))))
    (hstep2_bs : ψ (gadd b' s) = PA.msmul (PA.kmul θ_bs (τ b' s)) (PA.mmul (ψ b') (ψ s)))
    (hstep2_ra : ψ (gadd r a) = PA.msmul (PA.kmul θ_ra (τ r a)) (PA.mmul (ψ r) (ψ a)))
    (hstep3_2 : PA.msmul (τ (gadd b' s) (gadd r a)) (PA.mmul (ψ (gadd b' s)) (ψ (gadd r a))) =
                PA.msmul γ2 (PA.msmul (τ b'' a'') (PA.mmul (ψ b'') (ψ a'')))) :
    PA.msmul (τ (gadd b' a') (gadd b a))
             (PA.mmul (PA.msmul (τ b' a') (PA.mmul (ψ b') (ψ a')))
                      (PA.msmul (τ b a) (PA.mmul (ψ b) (ψ a)))) =
      PA.msmul (PA.kmul (PA.kmul γ1 γ2) (PA.kmul (PA.kinv θ_bs) (PA.kinv θ_ra)))
               (PA.msmul (τ b'' a'') (PA.mmul (ψ b'') (ψ a''))) := by
  have hL1 : PA.msmul (τ (gadd b' a') (gadd b a))
               (PA.mmul (PA.msmul (τ b' a') (PA.mmul (ψ b') (ψ a')))
                        (PA.msmul (τ b a) (PA.mmul (ψ b) (ψ a)))) =
      PA.msmul (PA.kmul (τ b' (gadd (gadd a' b) a)) (τ (gadd a' b) a))
               (PA.mmul (PA.mmul (ψ b') (PA.msmul (τ a' b) (PA.mmul (ψ a') (ψ b)))) (ψ a)) := by
    rw [PA.msmul_mul, PA.mmul_msmul, PA.msmul_smul, PA.msmul_smul]
    rw [thm2b_cocycle_middle_reassoc PA gadd gadd_assoc τ hcoc b' a' b a]
    rw [PA.mmul_msmul, PA.msmul_mul, PA.msmul_smul]
    simp only [PA.mmul_assoc]
  rw [hL1, hstep3_1, ← hsr]
  have hL2 : PA.msmul (PA.kmul (τ b' (gadd (gadd s r) a)) (τ (gadd s r) a))
               (PA.mmul (PA.mmul (ψ b') (PA.msmul γ1 (PA.msmul (τ s r) (PA.mmul (ψ s) (ψ r))))) (ψ a)) =
      PA.msmul γ1 (PA.msmul (τ (gadd b' s) (gadd r a))
                            (PA.mmul (PA.msmul (τ b' s) (PA.mmul (ψ b') (ψ s)))
                                     (PA.msmul (τ r a) (PA.mmul (ψ r) (ψ a))))) := by
    rw [PA.msmul_smul, PA.mmul_msmul, PA.msmul_mul, PA.msmul_smul]
    rw [PA.msmul_mul, PA.mmul_msmul, PA.msmul_smul, PA.msmul_smul, PA.msmul_smul]
    simp only [PA.mmul_assoc]
    congr 1
    have hcoc_mid :
        PA.kmul (PA.kmul (τ b' (gadd (gadd s r) a)) (τ (gadd s r) a)) (τ s r) =
        PA.kmul (PA.kmul (τ (gadd b' s) (gadd r a)) (τ b' s)) (τ r a) := by
      have h1 := hcoc s r a
      have h2 := hcoc b' s (gadd r a)
      calc PA.kmul (PA.kmul (τ b' (gadd (gadd s r) a)) (τ (gadd s r) a)) (τ s r)
          = PA.kmul (τ b' (gadd s (gadd r a))) (PA.kmul (τ (gadd s r) a) (τ s r)) := by
              rw [PA.kmul_assoc, gadd_assoc s r a]
        _ = PA.kmul (τ b' (gadd s (gadd r a))) (PA.kmul (τ s (gadd r a)) (τ r a)) := by
              rw [h1]
        _ = PA.kmul (PA.kmul (τ b' (gadd s (gadd r a))) (τ s (gadd r a))) (τ r a) := by
              rw [← PA.kmul_assoc]
        _ = PA.kmul (PA.kmul (τ (gadd b' s) (gadd r a)) (τ b' s)) (τ r a) := by
              rw [← h2]
    calc PA.kmul (PA.kmul (τ b' (gadd (gadd s r) a)) (τ (gadd s r) a)) (PA.kmul γ1 (τ s r))
        = PA.kmul γ1 (PA.kmul (PA.kmul (τ b' (gadd (gadd s r) a)) (τ (gadd s r) a)) (τ s r)) := by
            rw [PA.kmul_comm γ1 (τ s r), ← PA.kmul_assoc, PA.kmul_comm _ γ1]
      _ = PA.kmul γ1 (PA.kmul (PA.kmul (τ (gadd b' s) (gadd r a)) (τ b' s)) (τ r a)) := by
            rw [hcoc_mid]
      _ = PA.kmul (PA.kmul (PA.kmul γ1 (τ (gadd b' s) (gadd r a))) (τ b' s)) (τ r a) := by
            simp only [PA.kmul_assoc]
  rw [hL2]
  have hbs_inv : PA.msmul (τ b' s) (PA.mmul (ψ b') (ψ s)) = PA.msmul (PA.kinv θ_bs) (ψ (gadd b' s)) := by
    rw [hstep2_bs, PA.msmul_smul, ← PA.kmul_assoc, PA.kinv_mul, PA.kone_mul]
  have hra_inv : PA.msmul (τ r a) (PA.mmul (ψ r) (ψ a)) = PA.msmul (PA.kinv θ_ra) (ψ (gadd r a)) := by
    rw [hstep2_ra, PA.msmul_smul, ← PA.kmul_assoc, PA.kinv_mul, PA.kone_mul]
  rw [hbs_inv, hra_inv, PA.msmul_mul, PA.mmul_msmul, PA.msmul_smul, PA.msmul_smul, PA.msmul_smul]
  have hreord :
      PA.msmul (PA.kmul (PA.kmul (PA.kmul γ1 (τ (gadd b' s) (gadd r a))) (PA.kinv θ_bs)) (PA.kinv θ_ra))
               (PA.mmul (ψ (gadd b' s)) (ψ (gadd r a))) =
      PA.msmul (PA.kmul γ1 (PA.kmul (PA.kinv θ_bs) (PA.kinv θ_ra)))
               (PA.msmul (τ (gadd b' s) (gadd r a)) (PA.mmul (ψ (gadd b' s)) (ψ (gadd r a)))) := by
    rw [PA.msmul_smul]
    congr 1
    simp only [PA.kmul_assoc]
    rw [PA.kmul_comm (τ (gadd b' s) (gadd r a)) (PA.kmul (PA.kinv θ_bs) (PA.kinv θ_ra))]
    simp only [PA.kmul_assoc]
  rw [hreord, hstep3_2, PA.msmul_smul]
  congr 1
  simp only [PA.kmul_assoc]
  rw [PA.kmul_comm (PA.kinv θ_bs) (PA.kmul (PA.kinv θ_ra) γ2)]
  rw [PA.kmul_comm (PA.kinv θ_ra) γ2, PA.kmul_assoc γ2, PA.kmul_comm (PA.kinv θ_ra) (PA.kinv θ_bs)]

end CocycleReassoc

-- ============================================================================
-- SECTION 3: UNIVERSAL 4-LINE DEGREE-2 COLLAPSE (THM. O3, ALL ODD PRIMES p >= 3)
-- ============================================================================

section TheoremO3
variable {R : Type u} [CommRingTwoCancel R]

/-- Homogeneous degree-1, degree-2, degree-3 variations of a trilinear form `T` under `N`. -/
def trilinL1 {V : Type v} (N : V → V) (T : V → V → V → R) (u v w : V) : R :=
  radd (radd (T (N u) v w) (T u (N v) w)) (T u v (N w))

def trilinL2 {V : Type v} (N : V → V) (T : V → V → V → R) (u v w : V) : R :=
  radd (radd (T (N u) (N v) w) (T (N u) v (N w))) (T u (N v) (N w))

def trilinL3 {V : Type v} (N : V → V) (T : V → V → V → R) (u v w : V) : R :=
  T (N u) (N v) (N w)

/-- Theorem O3 (Universal 4-Line Degree-2 Collapse Core — ALL commutative rings with
    2-cancellation, including EVERY odd prime field F_p for p >= 3 and p = 3!):
    For any `T : V -> V -> V -> R` and `N : V -> V` with `N^2(V) ⊆ rad(T)`:
      `(L1 + L2 + L3 = 0  ∧  -L1 + L2 - L3 = 0)  →  L1 = 0 ∧ L2 = 0 ∧ L3 = 0`. -/
theorem thmO3_universal_degree2_collapse_core {V : Type v}
    (N : V → V) (T : V → V → V → R)
    (hrad1 : ∀ x y z, T (N (N x)) y z = rzero)
    (hrad2 : ∀ x y z, T x (N (N y)) z = rzero)
    (hplus : ∀ u v w, radd (radd (trilinL1 N T u v w) (trilinL2 N T u v w)) (trilinL3 N T u v w) = rzero)
    (hminus : ∀ u v w, radd (radd (rneg (trilinL1 N T u v w)) (trilinL2 N T u v w))
                            (rneg (trilinL3 N T u v w)) = rzero) :
    (∀ u v w, trilinL1 N T u v w = rzero) ∧
    (∀ u v w, trilinL2 N T u v w = rzero) ∧
    (∀ u v w, trilinL3 N T u v w = rzero) := by
  -- Step 1 & 2: Adding hplus and hminus gives L2 + L2 = 0, so L2 = 0; hence L1 + L3 = 0.
  have hL2 : ∀ u v w, trilinL2 N T u v w = rzero := by
    intro u v w
    apply CommRingTwoCancel.two_cancel
    have hsum : radd (radd (radd (trilinL1 N T u v w) (trilinL2 N T u v w)) (trilinL3 N T u v w))
                     (radd (radd (rneg (trilinL1 N T u v w)) (trilinL2 N T u v w))
                           (rneg (trilinL3 N T u v w))) = rzero := by
      rw [hplus u v w, hminus u v w, CommRingTwoCancel.zero_add]
    have hrearr :
        radd (radd (radd (trilinL1 N T u v w) (trilinL2 N T u v w)) (trilinL3 N T u v w))
             (radd (radd (rneg (trilinL1 N T u v w)) (trilinL2 N T u v w))
                   (rneg (trilinL3 N T u v w))) =
        radd (trilinL2 N T u v w) (trilinL2 N T u v w) := by
      rw [radd_swap4 (radd (trilinL1 N T u v w) (trilinL2 N T u v w)) (trilinL3 N T u v w)
                     (radd (rneg (trilinL1 N T u v w)) (trilinL2 N T u v w)) (rneg (trilinL3 N T u v w))]
      rw [radd_swap4 (trilinL1 N T u v w) (trilinL2 N T u v w)
                     (rneg (trilinL1 N T u v w)) (trilinL2 N T u v w)]
      rw [radd_right_neg, radd_right_neg, CommRingTwoCancel.zero_add, radd_zero]
    rw [hrearr] at hsum
    exact hsum
  have hL13 : ∀ u v w, radd (trilinL1 N T u v w) (trilinL3 N T u v w) = rzero := by
    intro u v w
    have hp := hplus u v w
    rw [hL2 u v w, radd_zero] at hp
    exact hp
  -- Step 3 & 4: Evaluate L1 + L3 = 0 at (N u, N v, w)!
  have hL3 : ∀ u v w, trilinL3 N T u v w = rzero := by
    intro u v w
    have hev := hL13 (N u) (N v) w
    simp only [trilinL1, trilinL3, hrad1, hrad2, CommRingTwoCancel.zero_add, radd_zero] at hev
    exact hev
  have hL1 : ∀ u v w, trilinL1 N T u v w = rzero := by
    intro u v w
    have h13 := hL13 u v w
    rw [hL3 u v w, radd_zero] at h13
    exact h13
  exact ⟨hL1, hL2, hL3⟩

/-- Full `Aut(T)` equivalence form of Theorem O3 for any symmetric trilinear form `T` on an
    abelian group `(V, +, -)` over a 2-cancellative commutative ring `R`. -/
theorem thmO3_universal_degree2_collapse_aut {V : Type v}
    (vadd : V → V → V) (vneg : V → V)
    (N : V → V) (T : V → V → V → R)
    (hT_add1 : ∀ a b y z, T (vadd a b) y z = radd (T a y z) (T b y z))
    (hT_add2 : ∀ x a b z, T x (vadd a b) z = radd (T x a z) (T x b z))
    (hT_add3 : ∀ x y a b, T x y (vadd a b) = radd (T x y a) (T x y b))
    (hT_neg1 : ∀ x y z, T (vneg x) y z = rneg (T x y z))
    (hT_neg2 : ∀ x y z, T x (vneg y) z = rneg (T x y z))
    (hT_neg3 : ∀ x y z, T x y (vneg z) = rneg (T x y z))
    (hrad1 : ∀ x y z, T (N (N x)) y z = rzero)
    (hrad2 : ∀ x y z, T x (N (N y)) z = rzero) :
    ((∀ u v w, T (vadd u (N u)) (vadd v (N v)) (vadd w (N w)) = T u v w) ∧
     (∀ u v w, T (vadd u (vneg (N u))) (vadd v (vneg (N v))) (vadd w (vneg (N w))) = T u v w)) ↔
    ((∀ u v w, trilinL1 N T u v w = rzero) ∧
     (∀ u v w, trilinL2 N T u v w = rzero)) := by
  have h8 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : R,
      radd (radd (radd a0 a1) (radd a2 a3)) (radd (radd a4 a5) (radd a6 a7)) =
      radd a0 (radd (radd (radd (radd a4 a2) a1) (radd (radd a6 a5) a3)) a7) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    rw [radd_swap4 (radd a0 a1) (radd a2 a3) (radd a4 a5) (radd a6 a7)]
    rw [CommRingTwoCancel.add_assoc a0 a1 (radd a4 a5), CommRingTwoCancel.add_assoc a0]
    congr 1
    rw [← CommRingTwoCancel.add_assoc (radd a2 a3) a6 a7,
        ← CommRingTwoCancel.add_assoc (radd a1 (radd a4 a5)) (radd (radd a2 a3) a6) a7]
    congr 1
    rw [CommRingTwoCancel.add_comm (radd a2 a3) a6, ← CommRingTwoCancel.add_assoc a1 a4 a5,
        CommRingTwoCancel.add_comm a1 a4, radd_swap4 (radd a4 a1) a5 a6 (radd a2 a3)]
    rw [CommRingTwoCancel.add_comm a5 (radd a2 a3), CommRingTwoCancel.add_assoc a2 a3 a5,
        CommRingTwoCancel.add_comm a3 a5, radd_swap4 (radd a4 a1) a6 a2 (radd a5 a3)]
    congr 1
    · rw [CommRingTwoCancel.add_assoc a4 a1 a2, CommRingTwoCancel.add_comm a1 a2,
          ← CommRingTwoCancel.add_assoc a4 a2 a1]
    · rw [← CommRingTwoCancel.add_assoc a6 a5 a3]
  have hexp_plus : ∀ u v w,
      T (vadd u (N u)) (vadd v (N v)) (vadd w (N w)) =
      radd (T u v w) (radd (radd (trilinL1 N T u v w) (trilinL2 N T u v w)) (trilinL3 N T u v w)) := by
    intro u v w
    simp only [hT_add1, hT_add2, hT_add3, trilinL1, trilinL2, trilinL3]
    exact h8 _ _ _ _ _ _ _ _
  have hexp_minus : ∀ u v w,
      T (vadd u (vneg (N u))) (vadd v (vneg (N v))) (vadd w (vneg (N w))) =
      radd (T u v w) (radd (radd (rneg (trilinL1 N T u v w)) (trilinL2 N T u v w))
                           (rneg (trilinL3 N T u v w))) := by
    intro u v w
    simp only [hT_add1, hT_add2, hT_add3, hT_neg1, hT_neg2, hT_neg3, rneg_neg,
               trilinL1, trilinL2, trilinL3, rneg_add]
    exact h8 _ _ _ _ _ _ _ _
  constructor
  · intro ⟨hp, hm⟩
    have h1 : ∀ u v w, radd (radd (trilinL1 N T u v w) (trilinL2 N T u v w)) (trilinL3 N T u v w) = rzero := by
      intro u v w
      apply radd_left_cancel (a := T u v w)
      rw [← hexp_plus, hp u v w, radd_zero]
    have h2 : ∀ u v w, radd (radd (rneg (trilinL1 N T u v w)) (trilinL2 N T u v w))
                            (rneg (trilinL3 N T u v w)) = rzero := by
      intro u v w
      apply radd_left_cancel (a := T u v w)
      rw [← hexp_minus, hm u v w, radd_zero]
    have ⟨hl1, hl2, _⟩ := thmO3_universal_degree2_collapse_core N T hrad1 hrad2 h1 h2
    exact ⟨hl1, hl2⟩
  · intro ⟨hL1, hL2⟩
    have hL3 : ∀ u v w, trilinL3 N T u v w = rzero := by
      intro u v w
      have h1 := hL1 (N u) (N v) w
      simp only [trilinL1, hrad1, hrad2, CommRingTwoCancel.zero_add] at h1
      exact h1
    constructor
    · intro u v w
      rw [hexp_plus, hL1, hL2, hL3, radd_zero, radd_zero, radd_zero]
    · intro u v w
      rw [hexp_minus, hL1, hL2, hL3, rneg_zero, radd_zero, radd_zero, radd_zero]

end TheoremO3

-- ============================================================================
-- SECTION 4: UNIVERSAL 1-CONTROL QUBIT 2-LINE QUADRATIC COLLAPSE (THM. 7(1))
-- ============================================================================

/-- Unital associative ring of characteristic 2 (`x + x = 0` for all `x`),
    e.g., `M_{2m}(F_2)` for all `m >= 1`. -/
class Char2Ring (R : Type u) where
  czero : R
  cone : R
  cadd : R → R → R
  cmul : R → R → R
  add_assoc : ∀ a b c : R, cadd (cadd a b) c = cadd a (cadd b c)
  add_comm : ∀ a b : R, cadd a b = cadd b a
  zero_add : ∀ a : R, cadd czero a = a
  add_self : ∀ a : R, cadd a a = czero
  mul_assoc : ∀ a b c : R, cmul (cmul a b) c = cmul a (cmul b c)
  one_mul : ∀ a : R, cmul cone a = a
  mul_one : ∀ a : R, cmul a cone = a
  left_distrib : ∀ a b c : R, cmul a (cadd b c) = cadd (cmul a b) (cmul a c)
  right_distrib : ∀ a b c : R, cmul (cadd a b) c = cadd (cmul a c) (cmul b c)

section Theorem7_1
variable {R : Type u} [Char2Ring R]
open Char2Ring

private theorem cadd_zero (a : R) : cadd a czero = a := by
  rw [add_comm, zero_add]

private theorem cadd_left_cancel {a b c : R} (h : cadd a b = cadd a c) : b = c := by
  have h1 := congrArg (cadd a) h
  rw [← add_assoc, ← add_assoc, add_self, zero_add, zero_add] at h1
  exact h1

private theorem cmul_zero (a : R) : cmul a czero = czero := by
  apply cadd_left_cancel (a := cmul a czero)
  rw [← Char2Ring.left_distrib, zero_add, cadd_zero]

private theorem czero_mul (a : R) : cmul czero a = czero := by
  apply cadd_left_cancel (a := cmul czero a)
  rw [← Char2Ring.right_distrib, zero_add, cadd_zero]

/-- In characteristic 2, `A^2 = 0` implies `(1 + A)^2 = 1` (involution). -/
theorem char2_unipotent_involution {A : R} (hsq : cmul A A = czero) :
    cmul (cadd cone A) (cadd cone A) = cone := by
  rw [Char2Ring.left_distrib, Char2Ring.right_distrib, Char2Ring.right_distrib,
      one_mul, mul_one, one_mul, hsq, cadd_zero, add_assoc, add_self, cadd_zero]

/-- Theorem 7(1) Sector 1 (Exact 2-Line Quadratic Collapse, ALL dimensions):
    For any `A0, A1` in a char-2 ring with `A0^2 = A1^2 = 0`:
      `((1 + A1)(1 + A0))^2 = 1  ↔  A1 A0 = A0 A1`. -/
theorem thm7_1_qubit_sector1_quadratic_collapse {A0 A1 : R}
    (h0 : cmul A0 A0 = czero) (h1 : cmul A1 A1 = czero) :
    cmul (cmul (cadd cone A1) (cadd cone A0)) (cmul (cadd cone A1) (cadd cone A0)) = cone ↔
      cmul A1 A0 = cmul A0 A1 := by
  have hi0 := char2_unipotent_involution h0
  have hi1 := char2_unipotent_involution h1
  have hcomm_iff : cmul (cadd cone A1) (cadd cone A0) = cmul (cadd cone A0) (cadd cone A1) ↔
                   cmul A1 A0 = cmul A0 A1 := by
    constructor
    · intro h
      simp only [Char2Ring.left_distrib, Char2Ring.right_distrib, one_mul, mul_one] at h
      have hL : cadd (cadd cone A1) (cadd A0 (cmul A1 A0)) =
                cadd (cadd cone (cadd A1 A0)) (cmul A1 A0) := by
        rw [← add_assoc (cadd cone A1) A0, add_assoc cone A1 A0]
      have hR : cadd (cadd cone A0) (cadd A1 (cmul A0 A1)) =
                cadd (cadd cone (cadd A1 A0)) (cmul A0 A1) := by
        rw [← add_assoc (cadd cone A0) A1, add_assoc cone A0 A1, add_comm A0 A1]
      rw [hL, hR] at h
      exact cadd_left_cancel h
    · intro h
      simp only [Char2Ring.left_distrib, Char2Ring.right_distrib, one_mul, mul_one, h]
      rw [← add_assoc (cadd cone A1) A0, add_assoc cone A1 A0, add_comm A1 A0,
          ← add_assoc cone A0 A1, add_assoc (cadd cone A0) A1]
  rw [← hcomm_iff]
  constructor
  · intro hsq
    have hL := congrArg (fun X => cmul X (cadd cone A0)) hsq
    simp only [mul_assoc, hi0, mul_one, one_mul] at hL
    have hL2 := congrArg (fun X => cmul X (cadd cone A1)) hL
    simp only [mul_assoc, hi1, mul_one] at hL2
    exact hL2
  · intro hc
    rw [mul_assoc (cadd cone A1), ← mul_assoc (cadd cone A0), ← hc,
        mul_assoc (cadd cone A1), ← mul_assoc (cadd cone A1) (cadd cone A1),
        hi1, one_mul, hi0]

/-- Theorem 7(1) Sector 2 (Exact 2-Line Quadratic Collapse, ALL dimensions):
    In ANY char-2 ring with invertible `S_C` (inverse `S_inv`) and `A0^2 = 0`, defining
    `A_{-k} := S_inv^k A0 S_C^k` (`k = 1, 2, 3`):
      `(S_C (1 + A0))^4 = 1  ↔  (1 + A_{-3})(1 + A_{-2}) = S_inv^4 (1 + A0)(1 + A_{-1})`. -/
theorem thm7_1_qubit_sector2_quadratic_collapse {S_C S_inv A0 : R}
    (hSR : cmul S_C S_inv = cone) (hSL : cmul S_inv S_C = cone)
    (hA0 : cmul A0 A0 = czero) :
    let U := cmul S_C (cadd cone A0)
    let S2 := cmul S_C S_C
    let S3 := cmul S2 S_C
    let Si2 := cmul S_inv S_inv
    let Si3 := cmul Si2 S_inv
    let Si4 := cmul Si3 S_inv
    let Am1 := cmul (cmul S_inv A0) S_C
    let Am2 := cmul (cmul Si2 A0) S2
    let Am3 := cmul (cmul Si3 A0) S3
    cmul (cmul (cmul U U) U) U = cone ↔
      cmul (cadd cone Am3) (cadd cone Am2) =
        cmul Si4 (cmul (cadd cone A0) (cadd cone Am1)) := by
  intro U S2 S3 Si2 Si3 Si4 Am1 Am2 Am3
  let S4 := cmul S3 S_C
  have hS4_invL : cmul Si4 S4 = cone := by
    simp only [Si4, S4, Si3, S3, Si2, S2, mul_assoc]
    rw [← mul_assoc S_inv S_C, hSL, one_mul, ← mul_assoc S_inv S_C, hSL, one_mul,
        ← mul_assoc S_inv S_C, hSL, one_mul, hSL]
  have hS4_invR : cmul S4 Si4 = cone := by
    simp only [Si4, S4, Si3, S3, Si2, S2, mul_assoc]
    rw [← mul_assoc S_C S_inv, hSR, one_mul, ← mul_assoc S_C S_inv, hSR, one_mul,
        ← mul_assoc S_C S_inv, hSR, one_mul, hSR]
  have hAm1_sq : cmul Am1 Am1 = czero := by
    simp only [Am1, mul_assoc]
    rw [← mul_assoc S_C S_inv, hSR, one_mul, ← mul_assoc A0 A0, hA0, czero_mul, cmul_zero]
  have hi0 := char2_unipotent_involution hA0
  have him1 := char2_unipotent_involution hAm1_sq
  have hpush_gen : ∀ X : R,
      cmul (cadd cone X) S_C = cmul S_C (cadd cone (cmul (cmul S_inv X) S_C)) := by
    intro X
    rw [Char2Ring.right_distrib, Char2Ring.left_distrib, one_mul, mul_one,
        ← mul_assoc S_C (cmul S_inv X) S_C, ← mul_assoc S_C S_inv X, hSR, one_mul]
  have hpush0 : cmul (cadd cone A0) S_C = cmul S_C (cadd cone Am1) := hpush_gen A0
  have hpush1 : cmul (cadd cone Am1) S_C = cmul S_C (cadd cone Am2) := by
    rw [hpush_gen Am1]
    congr 2
    simp only [Am1, Am2, Si2, S2, mul_assoc]
  have hpush2 : cmul (cadd cone Am2) S_C = cmul S_C (cadd cone Am3) := by
    rw [hpush_gen Am2]
    congr 2
    simp only [Am2, Am3, Si3, S3, Si2, S2, mul_assoc]
  have hexpand :
      cmul (cmul (cmul U U) U) U =
      cmul (cmul (cmul (cmul S4 (cadd cone Am3)) (cadd cone Am2)) (cadd cone Am1)) (cadd cone A0) := by
    simp only [U, S4, S3, S2]
    calc cmul (cmul (cmul (cmul S_C (cadd cone A0)) (cmul S_C (cadd cone A0)))
                    (cmul S_C (cadd cone A0))) (cmul S_C (cadd cone A0))
        = cmul S_C (cmul (cmul (cadd cone A0) S_C)
                         (cmul (cmul (cadd cone A0) S_C)
                               (cmul (cmul (cadd cone A0) S_C) (cadd cone A0)))) := by
            simp only [mul_assoc]
      _ = cmul (cmul S_C S_C)
               (cmul (cmul (cadd cone Am1) S_C)
                     (cmul (cmul (cadd cone Am1) S_C) (cmul (cadd cone Am1) (cadd cone A0)))) := by
            rw [hpush0]; simp only [mul_assoc]
      _ = cmul (cmul (cmul S_C S_C) S_C)
               (cmul (cmul (cadd cone Am2) S_C)
                     (cmul (cadd cone Am2) (cmul (cadd cone Am1) (cadd cone A0)))) := by
            rw [hpush1]; simp only [mul_assoc]
      _ = cmul (cmul (cmul (cmul (cmul (cmul (cmul S_C S_C) S_C) S_C)
                                 (cadd cone Am3)) (cadd cone Am2)) (cadd cone Am1)) (cadd cone A0) := by
            rw [hpush2]; simp only [mul_assoc]
  rw [hexpand]
  constructor
  · intro h
    have h1 := congrArg (fun X => cmul X (cadd cone A0)) h
    rw [mul_assoc _ (cadd cone A0) (cadd cone A0), hi0, mul_one, one_mul] at h1
    have h2 := congrArg (fun X => cmul X (cadd cone Am1)) h1
    rw [mul_assoc _ (cadd cone Am1) (cadd cone Am1), him1, mul_one] at h2
    have h3 := congrArg (fun X => cmul Si4 X) h2
    rw [← mul_assoc Si4, ← mul_assoc Si4, hS4_invL, one_mul] at h3
    exact h3
  · intro h
    have h1 := congrArg (fun X => cmul S4 X) h
    rw [← mul_assoc S4 Si4, hS4_invR, one_mul] at h1
    rw [mul_assoc S4 (cadd cone Am3) (cadd cone Am2), h1]
    simp only [mul_assoc]
    rw [← mul_assoc (cadd cone Am1) (cadd cone Am1), him1, one_mul, hi0]

end Theorem7_1

-- ============================================================================
-- SECTION 5: UNIVERSAL SYMPLECTIC PARITY OBSTRUCTION (THM. 6 / O7)
-- ============================================================================

section SymplecticParity
variable {R : Type u} [CommRingTwoCancel R]

/-- Quadratic form `u^T M u = ∑_i ∑_j u_i M_{ij} u_j`. -/
def quadForm {m : Nat} (M : Mat R m) (u : Fin m → R) : R :=
  sumFin (fun i => sumFin (fun j => rmul (u i) (rmul (M i j) (u j))))

/-- Theorem 6 / O7 Part 1 (Symplectic Parity Skew-Symmetry — ALL 2-cancellative rings):
    If `J^T = -J`, `N0^T J + J N0 = 0`, `N1^T J + J N1 = 0`, and `N0 N1 = N1 N0`,
    then `J N0 N1` is skew-symmetric: `(J N0 N1)^T = -(J N0 N1)`. -/
theorem thm6_O7_symplectic_parity_skew {m : Nat} (J N0 N1 : Mat R m)
    (hJ : matTranspose J = matNeg J)
    (hN0 : matAdd (matMul (matTranspose N0) J) (matMul J N0) = matZero m)
    (hN1 : matAdd (matMul (matTranspose N1) J) (matMul J N1) = matZero m)
    (hcomm : matMul N0 N1 = matMul N1 N0) :
    matTranspose (matMul (matMul J N0) N1) = matNeg (matMul (matMul J N0) N1) := by
  have h0 : matMul (matTranspose N0) J = matNeg (matMul J N0) := matNeg_eq_of_add_zero hN0
  have h1 : matMul (matTranspose N1) J = matNeg (matMul J N1) := matNeg_eq_of_add_zero hN1
  calc matTranspose (matMul (matMul J N0) N1)
      = matMul (matTranspose N1) (matMul (matTranspose N0) (matTranspose J)) := by
          rw [matTranspose_mul, matTranspose_mul]
    _ = matMul (matTranspose N1) (matMul (matTranspose N0) (matNeg J)) := by rw [hJ]
    _ = matMul (matTranspose N1) (matNeg (matMul (matTranspose N0) J)) := by rw [matMul_neg]
    _ = matMul (matTranspose N1) (matMul J N0) := by rw [h0, matNeg_neg]
    _ = matMul (matMul (matTranspose N1) J) N0 := by rw [← matMul_assoc]
    _ = matMul (matNeg (matMul J N1)) N0 := by rw [h1]
    _ = matNeg (matMul J (matMul N1 N0)) := by rw [matNeg_mul, matMul_assoc]
    _ = matNeg (matMul (matMul J N0) N1) := by rw [← hcomm, matMul_assoc]

/-- Theorem 6 / O7 Part 2 (Universal Symplectic Parity Obstruction):
    Over ANY commutative ring with 2-cancellation (hence EVERY odd prime F_p, p >= 3),
    for commuting `N0, N1 ∈ sp(J)`, `u^T J N0 N1 u = 0` identically for every vector `u`! -/
theorem thm6_O7_symplectic_parity_obstruction {m : Nat} (J N0 N1 : Mat R m)
    (hJ : matTranspose J = matNeg J)
    (hN0 : matAdd (matMul (matTranspose N0) J) (matMul J N0) = matZero m)
    (hN1 : matAdd (matMul (matTranspose N1) J) (matMul J N1) = matZero m)
    (hcomm : matMul N0 N1 = matMul N1 N0) (u : Fin m → R) :
    quadForm (matMul (matMul J N0) N1) u = rzero := by
  have hskew := thm6_O7_symplectic_parity_skew J N0 N1 hJ hN0 hN1 hcomm
  let M := matMul (matMul J N0) N1
  have hM : ∀ i j, M j i = rneg (M i j) := fun i j => congrFun (congrFun hskew i) j
  apply eq_zero_of_eq_neg
  calc quadForm M u
      = sumFin (fun j => sumFin (fun i => rmul (u i) (rmul (M i j) (u j)))) := sumFin_comm _
    _ = sumFin (fun i => sumFin (fun j => rmul (u j) (rmul (M j i) (u i)))) := rfl
    _ = sumFin (fun i => sumFin (fun j => rneg (rmul (u i) (rmul (M i j) (u j))))) := by
          apply sumFin_congr; intro i
          apply sumFin_congr; intro j
          rw [hM i j, rneg_mul, rmul_neg]
          congr 1
          calc rmul (u j) (rmul (M i j) (u i))
              = rmul (u j) (rmul (u i) (M i j)) := by rw [CommRingTwoCancel.mul_comm (M i j) (u i)]
            _ = rmul (rmul (u j) (u i)) (M i j) := (CommRingTwoCancel.mul_assoc _ _ _).symm
            _ = rmul (rmul (u i) (u j)) (M i j) := by rw [CommRingTwoCancel.mul_comm (u j) (u i)]
            _ = rmul (u i) (rmul (u j) (M i j)) := CommRingTwoCancel.mul_assoc _ _ _
            _ = rmul (u i) (rmul (M i j) (u j)) := by rw [CommRingTwoCancel.mul_comm (u j) (M i j)]
    _ = rneg (quadForm M u) := by
          simp only [quadForm, sumFin_neg]

end SymplecticParity

-- ============================================================================
-- SECTION 6: UNIVERSAL DISCRETE-DERIVATIVE ZERO-SET LEMMA (LEMMA 7.3)
-- ============================================================================

/-- Arbitrary abelian group (not required to be finite). -/
class AbGroup (H : Type u) where
  hzero : H
  hadd : H → H → H
  hneg : H → H
  add_assoc : ∀ a b c : H, hadd (hadd a b) c = hadd a (hadd b c)
  add_comm : ∀ a b : H, hadd a b = hadd b a
  zero_add : ∀ a : H, hadd hzero a = a
  add_left_neg : ∀ a : H, hadd (hneg a) a = hzero

section Lemma7_3
variable {H : Type u} [AbGroup H]
open AbGroup

def hsub (a b : H) : H := hadd a (hneg b)

private theorem hadd_zero (a : H) : hadd a hzero = a := by
  rw [add_comm, zero_add]

private theorem hadd_right_neg (a : H) : hadd a (hneg a) = hzero := by
  rw [add_comm, add_left_neg]

private theorem hsub_self (a : H) : hsub a a = hzero := hadd_right_neg a

private theorem eq_of_hsub_zero {a b : H} (h : hsub a b = hzero) : a = b := by
  have h1 : hadd (hadd a (hneg b)) b = hadd hzero b := congrArg (fun x => hadd x b) h
  rw [add_assoc, add_left_neg, hadd_zero, zero_add] at h1
  exact h1

/-- Discrete derivative `(Δ_u Φ)(x) := Φ(x + u) - Φ(x)`. -/
def discDeriv {N : Nat} (G : FinAbGroup N) (u : Fin N) (Φ : Fin N → H) : Fin N → H :=
  fun x => hsub (Φ (G.gadd x u)) (Φ x)

/-- `HasDerivDegree G D Φ` means every `(D + 1)`-fold discrete derivative of `Φ` vanishes:
    `Δ_{u_1} ... Δ_{u_{D+1}} Φ ≡ 0`. -/
def HasDerivDegree {N : Nat} (G : FinAbGroup N) : Nat → (Fin N → H) → Prop
  | 0, Φ => ∀ u x, discDeriv G u Φ x = hzero
  | D + 1, Φ => ∀ u, HasDerivDegree G D (discDeriv G u Φ)

/-- Count of points `x : Fin N` where `Φ(x) ≠ 0`. -/
def countNonZero [DecidableEq H] {N : Nat} (Φ : Fin N → H) : Nat :=
  countFin (fun x => decide (Φ x ≠ hzero))

/-- Lemma 7.3 (Universal Discrete-Derivative Zero-Set Lemma — ALL finite abelian groups `G`,
    ALL abelian groups `H`):
    If `Δ^{D+1} Φ ≡ 0` and `Φ ≢ 0`, then `2^D · |{x : Φ(x) ≠ 0}| ≥ |G|`
    (i.e. `Pr[Φ(x) = 0] ≤ 1 - 2^{-D}`). -/
theorem lemma7_3_discrete_deriv_zero_set_bound [DecidableEq H] {N : Nat} (G : FinAbGroup N)
    (D : Nat) (Φ : Fin N → H)
    (hdeg : HasDerivDegree G D Φ) (hne : ∃ x0 : Fin N, Φ x0 ≠ hzero) :
    N ≤ 2 ^ D * countNonZero Φ := by
  have hconst_case : ∀ Ψ : Fin N → H,
      (∀ u x, discDeriv G u Ψ x = hzero) → (∃ x0, Ψ x0 ≠ hzero) → countNonZero Ψ = N := by
    intro Ψ h0 ⟨x0, hx0⟩
    apply countFin_all_true
    intro y
    have heq : Ψ y = Ψ x0 := by
      have hu := h0 (G.gsub y x0) x0
      simp only [discDeriv] at hu
      have hxy : G.gadd x0 (G.gsub y x0) = y := by
        rw [G.add_comm, G.sub_add_cancel]
      rw [hxy] at hu
      exact eq_of_hsub_zero hu
    rw [heq]
    simp [hx0]
  have hsingle_count : ∀ (a : Fin N), countFin (fun y : Fin N => decide (y = a)) = 1 := by
    intro a
    have hupd := countFin_update (fun _ : Fin N => false) a true
    rw [countFin_all_false] at hupd
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add] at hupd
    have hceq : countFin (fun y : Fin N => decide (y = a)) =
                countFin (fun y : Fin N => if y = a then true else false) :=
      countFin_congr (fun y => by by_cases hy : y = a <;> simp [hy])
    rw [hceq, hupd]
  induction D generalizing Φ with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, hconst_case Φ hdeg hne]
    exact Nat.le_refl N
  | succ D ih =>
    let hasNZ (u : Fin N) : Bool := decide (0 < countNonZero (discDeriv G u Φ))
    by_cases hex : 0 < countFin hasNZ
    · obtain ⟨u, hu⟩ := exists_of_countFin_pos hex
      simp only [hasNZ, decide_eq_true_eq] at hu
      obtain ⟨x1, hx1⟩ := exists_of_countFin_pos hu
      simp only [decide_eq_true_eq] at hx1
      have hih := ih (discDeriv G u Φ) (hdeg u) ⟨x1, hx1⟩
      have hpoint : ∀ x : Fin N,
          decide (discDeriv G u Φ x ≠ hzero) = true →
          (decide (Φ x ≠ hzero) || decide (Φ (G.gadd x u) ≠ hzero)) = true := by
        intro x hx
        simp only [decide_eq_true_eq] at hx
        by_cases h1 : Φ x = hzero
        · by_cases h2 : Φ (G.gadd x u) = hzero
          · exfalso; apply hx
            simp only [discDeriv, h1, h2, hsub_self]
          · simp [h2]
        · simp [h1]
      have hmono := countFin_mono hpoint
      have hor := countFin_or_le (fun x => decide (Φ x ≠ hzero))
                                 (fun x => decide (Φ (G.gadd x u) ≠ hzero))
      have hshift : countFin (fun x => decide (Φ (G.gadd x u) ≠ hzero)) = countNonZero Φ :=
        countFin_bijection (fun x => G.gadd x u) (fun x => G.gadd x (G.gneg u))
          (fun x => by rw [G.add_assoc, G.add_right_neg, G.add_zero])
          (fun y => by rw [G.add_assoc, G.add_left_neg, G.add_zero])
          (fun y => decide (Φ y ≠ hzero))
      have hle2 : countNonZero (discDeriv G u Φ) ≤ 2 * countNonZero Φ := by
        change countFin (fun x => decide (discDeriv G u Φ x ≠ hzero)) ≤ _
        rw [hshift] at hor
        have : countFin (fun x => decide (Φ x ≠ hzero)) = countNonZero Φ := rfl
        omega
      calc N ≤ 2 ^ D * countNonZero (discDeriv G u Φ) := hih
        _ ≤ 2 ^ D * (2 * countNonZero Φ) := Nat.mul_le_mul_left (2 ^ D) hle2
        _ = 2 ^ (D + 1) * countNonZero Φ := by
            rw [Nat.pow_succ, Nat.mul_assoc]
    · have hall0 : ∀ u x, discDeriv G u Φ x = hzero := by
        intro u x
        by_cases hne_ux : discDeriv G u Φ x = hzero
        · exact hne_ux
        · exfalso
          have hpos_u : 0 < countNonZero (discDeriv G u Φ) := by
            have h1 : ∀ y : Fin N, decide (y = x) = true →
                      decide (discDeriv G u Φ y ≠ hzero) = true := by
              intro y hy
              simp only [decide_eq_true_eq] at hy ⊢
              subst hy; exact hne_ux
            have hm := countFin_mono h1
            have hs := hsingle_count x
            change countFin (fun y => decide (discDeriv G u Φ y ≠ hzero)) > 0
            omega
          have hpos_all : 0 < countFin hasNZ := by
            have h1 : ∀ v : Fin N, decide (v = u) = true → hasNZ v = true := by
              intro v hv
              simp only [decide_eq_true_eq] at hv
              subst hv
              simp [hasNZ, hpos_u]
            have hm := countFin_mono h1
            have hs := hsingle_count u
            omega
          exact hex hpos_all
      rw [hconst_case Φ hall0 hne]
      have hpow : 1 ≤ 2 ^ (D + 1) := Nat.two_pow_pos (D + 1)
      calc N = 1 * N := (Nat.one_mul N).symm
        _ ≤ 2 ^ (D + 1) * N := Nat.mul_le_mul_right N hpow

end Lemma7_3

-- ============================================================================
-- SECTION 7: UNIVERSAL WIRE-COLLISION COUNT (THM. 6(4), ALL p >= 2, ALL r)
-- ============================================================================

/-- Theorem 6(4) Part 1 (Mod-p Difference Criterion over `F_p^{r+1}`):
    For any `p >= 1`, `r : Nat`, and `a : Fin (r + 1) -> Fin p`:
      `(∀ j : Fin r, (a j.succ - a 0) mod p = 0)  ↔  (∀ i : Fin (r + 1), a i = a 0)`. -/
theorem thm6_4_wire_collision_iff_all_equal {p r : Nat} (a : Fin (r + 1) → Fin p) :
    (∀ j : Fin r, ((a j.succ).val + p - (a 0).val) % p = 0) ↔
      (∀ i : Fin (r + 1), a i = a 0) := by
  constructor
  · intro h i
    refine Fin.cases rfl (fun j => ?_) i
    have hj := h j
    have ha0 : (a 0).val < p := (a 0).isLt
    have haj : (a j.succ).val < p := (a j.succ).isLt
    apply Fin.ext
    by_cases hle : (a 0).val ≤ (a j.succ).val
    · have hval : (a j.succ).val + p - (a 0).val = p + ((a j.succ).val - (a 0).val) := by omega
      rw [hval, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hj
      omega
    · have hlt : (a j.succ).val + p - (a 0).val < p := by omega
      rw [Nat.mod_eq_of_lt hlt] at hj
      omega
  · intro h j
    rw [h j.succ]
    have ha0 : (a 0).val < p := (a 0).isLt
    have hval : (a 0).val + p - (a 0).val = p := by omega
    rw [hval, Nat.mod_self]

/-- Prepend `x` to a `k`-tuple `rest : Fin k → α`. -/
def finCons {α : Type u} {k : Nat} (x : α) (rest : Fin k → α) : Fin (k + 1) → α :=
  fun i => Fin.cases x rest i

/-- Recursive counting of `(Fin p)^k` tuples satisfying a predicate. -/
def countPowFin (p : Nat) : (k : Nat) → ((Fin k → Fin p) → Bool) → Nat
  | 0, P => if P Fin.elim0 then 1 else 0
  | k + 1, P =>
      let rec loop (m : Nat) (hm : m ≤ p) : Nat :=
        match m with
        | 0 => 0
        | m' + 1 =>
            loop m' (by omega) +
            countPowFin p k (fun rest => P (finCons ⟨m', by omega⟩ rest))
      loop p (Nat.le_refl p)

private theorem countPowFin_loop_const (p k c : Nat) (P : (Fin (k + 1) → Fin p) → Bool)
    (h : ∀ x : Fin p, countPowFin p k (fun rest => P (finCons x rest)) = c)
    (m : Nat) (hm : m ≤ p) :
    countPowFin.loop p k P m hm = m * c := by
  induction m with
  | zero => simp [countPowFin.loop]
  | succ m' ih =>
    simp only [countPowFin.loop, ih (by omega), h ⟨m', by omega⟩, Nat.succ_mul]

private theorem countPowFin_all_true (p k : Nat) :
    countPowFin p k (fun _ => true) = p ^ k := by
  induction k with
  | zero => simp [countPowFin]
  | succ k ih =>
    simp only [countPowFin]
    rw [countPowFin_loop_const p k (p ^ k) (fun _ => true) (fun _ => ih) p (Nat.le_refl p),
        Nat.pow_succ, Nat.mul_comm]

private theorem countPowFin_all_false (p k : Nat) :
    countPowFin p k (fun _ => false) = 0 := by
  induction k with
  | zero => simp [countPowFin]
  | succ k ih =>
    simp only [countPowFin]
    rw [countPowFin_loop_const p k 0 (fun _ => false) (fun _ => ih) p (Nat.le_refl p),
        Nat.mul_zero]

private theorem countPowFin_congr {p k : Nat} {P Q : (Fin k → Fin p) → Bool}
    (h : ∀ a, P a = Q a) : countPowFin p k P = countPowFin p k Q := by
  induction k with
  | zero =>
    simp only [countPowFin]
    have heq : P Fin.elim0 = Q Fin.elim0 := h Fin.elim0
    rw [heq]
  | succ k ih =>
    simp only [countPowFin]
    suffices ∀ m (hm : m ≤ p), countPowFin.loop p k P m hm = countPowFin.loop p k Q m hm from
      this p (Nat.le_refl p)
    intro m hm
    induction m with
    | zero => simp [countPowFin.loop]
    | succ m' ihm =>
      simp only [countPowFin.loop, ihm (by omega), ih (fun rest => h (finCons ⟨m', by omega⟩ rest))]

private theorem countPowFin_add_not (p k : Nat) (P : (Fin k → Fin p) → Bool) :
    countPowFin p k P + countPowFin p k (fun a => !P a) = p ^ k := by
  induction k with
  | zero =>
    simp only [countPowFin, Nat.pow_zero]
    cases P Fin.elim0 <;> simp
  | succ k ih =>
    simp only [countPowFin, Nat.pow_succ]
    suffices ∀ m (hm : m ≤ p),
        countPowFin.loop p k P m hm + countPowFin.loop p k (fun a => !P a) m hm = m * p ^ k by
      rw [this p (Nat.le_refl p), Nat.mul_comm]
    intro m hm
    induction m with
    | zero => simp [countPowFin.loop]
    | succ m' ihm =>
      simp only [countPowFin.loop]
      have h1 := ihm (by omega)
      have h2 := ih (fun rest => P (finCons ⟨m', by omega⟩ rest))
      rw [Nat.succ_mul]
      omega

private theorem countPowFin_single_const (p k : Nat) (v : Fin p) :
    countPowFin p k (fun a => decide (∀ i : Fin k, a i = v)) = 1 := by
  induction k with
  | zero =>
    simp only [countPowFin]
    have ht : (∀ i : Fin 0, Fin.elim0 i = v) := fun i => Fin.elim0 i
    simp [ht]
  | succ k ih =>
    simp only [countPowFin]
    suffices ∀ m (hm : m ≤ p),
        countPowFin.loop p k (fun a => decide (∀ i : Fin (k + 1), a i = v)) m hm =
        if v.val < m then 1 else 0 by
      rw [this p (Nat.le_refl p), if_pos v.isLt]
    intro m hm
    induction m with
    | zero => simp [countPowFin.loop]
    | succ m' ihm =>
      simp only [countPowFin.loop, ihm (by omega)]
      by_cases hv : v.val = m'
      · have hveq : (⟨m', by omega⟩ : Fin p) = v := Fin.ext hv.symm
        have hcongr : countPowFin p k (fun rest => decide (∀ i : Fin (k + 1), finCons ⟨m', by omega⟩ rest i = v)) =
                      countPowFin p k (fun rest => decide (∀ i : Fin k, rest i = v)) := by
          apply countPowFin_congr; intro rest
          apply propext_iff_bool
          · constructor
            · intro h i; exact h i.succ
            · intro h i; refine Fin.cases ?_ h i; exact hveq
        rw [hcongr, ih]
        have hlt1 : ¬ v.val < m' := by omega
        have hlt2 : v.val < m' + 1 := by omega
        simp [hlt1, hlt2]
      · have hne : (⟨m', by omega⟩ : Fin p) ≠ v := fun h => hv (congrArg Fin.val h).symm
        have hcongr : countPowFin p k (fun rest => decide (∀ i : Fin (k + 1), finCons ⟨m', by omega⟩ rest i = v)) =
                      countPowFin p k (fun _ => false) := by
          apply countPowFin_congr; intro rest
          simp only [decide_eq_false_iff_not]
          intro h
          exact hne (h 0)
        rw [hcongr, countPowFin_all_false, Nat.add_zero]
        have hiff : v.val < m' ↔ v.val < m' + 1 := by omega
        by_cases hlt : v.val < m'
        · simp [hlt, hiff.mp hlt]
        · simp [hlt, show ¬ v.val < m' + 1 from fun h => hlt (hiff.mpr h)]
where
  propext_iff_bool {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
      decide P = decide Q := by
    by_cases hp : P
    · simp [hp, h.mp hp]
    · simp [hp, show ¬ Q from fun hq => hp (h.mpr hq)]

/-- Wire-collision passing predicate on `F_p^{r+1}`:
    fails iff `a_0 = a_1 = ... = a_r ≠ 0`, passes otherwise. -/
def wireCollisionPass {p r : Nat} (a : Fin (r + 1) → Fin p) : Bool :=
  !decide ((a 0).val ≠ 0 ∧ ∀ i : Fin (r + 1), a i = a 0)

/-- Theorem 6(4) Part 2 (Exact Wire-Collision Count — ALL `p >= 1`, ALL `r : Nat`):
    Over `F_p^{r+1}`, the number of failing tuples is exactly `p - 1` and the number
    of passing tuples is exactly `p^(r + 1) - (p - 1)`. -/
theorem thm6_4_wire_collision_exact_count (p r : Nat) (hp : 1 ≤ p) :
    countPowFin p (r + 1) (fun a => !wireCollisionPass a) = p - 1 ∧
    countPowFin p (r + 1) wireCollisionPass = p ^ (r + 1) - (p - 1) := by
  have hfail : countPowFin p (r + 1) (fun a => !wireCollisionPass a) = p - 1 := by
    have hcongr : countPowFin p (r + 1) (fun a => !wireCollisionPass a) =
                  countPowFin p (r + 1) (fun a => decide ((a 0).val ≠ 0 ∧ ∀ i : Fin (r + 1), a i = a 0)) :=
      countPowFin_congr (fun a => by simp [wireCollisionPass])
    rw [hcongr]
    simp only [countPowFin]
    suffices ∀ m (hm : m ≤ p),
        countPowFin.loop p r (fun a => decide ((a 0).val ≠ 0 ∧ ∀ i : Fin (r + 1), a i = a 0)) m hm =
        m - 1 by
      exact this p (Nat.le_refl p)
    intro m hm
    induction m with
    | zero => simp [countPowFin.loop]
    | succ m' ihm =>
      simp only [countPowFin.loop, ihm (by omega)]
      cases m' with
      | zero =>
        have hz : countPowFin p r (fun rest => decide (((finCons ⟨0, by omega⟩ rest : Fin (r + 1) → Fin p) 0).val ≠ 0 ∧
                    ∀ i : Fin (r + 1), finCons ⟨0, by omega⟩ rest i = finCons ⟨0, by omega⟩ rest 0)) =
                  countPowFin p r (fun _ => false) :=
          countPowFin_congr (fun rest => by simp [finCons])
        rw [hz, countPowFin_all_false]
      | succ m'' =>
        have h1 : countPowFin p r (fun rest => decide (((finCons ⟨m'' + 1, by omega⟩ rest : Fin (r + 1) → Fin p) 0).val ≠ 0 ∧
                    ∀ i : Fin (r + 1), finCons ⟨m'' + 1, by omega⟩ rest i = finCons ⟨m'' + 1, by omega⟩ rest 0)) =
                  countPowFin p r (fun rest => decide (∀ i : Fin r, rest i = ⟨m'' + 1, by omega⟩)) := by
          apply countPowFin_congr; intro rest
          have h0 : (finCons (⟨m'' + 1, by omega⟩ : Fin p) rest 0) = ⟨m'' + 1, by omega⟩ := rfl
          rw [h0]
          by_cases hrest : ∀ i : Fin r, rest i = ⟨m'' + 1, by omega⟩
          · have hall : ∀ i : Fin (r + 1), finCons (⟨m'' + 1, by omega⟩ : Fin p) rest i = ⟨m'' + 1, by omega⟩ :=
              fun i => Fin.cases rfl hrest i
            simp [hrest, hall]
          · have hnot : ¬ ∀ i : Fin (r + 1), finCons (⟨m'' + 1, by omega⟩ : Fin p) rest i = ⟨m'' + 1, by omega⟩ :=
              fun hall => hrest (fun i => hall i.succ)
            simp [hrest, hnot]
        rw [h1, countPowFin_single_const p r ⟨m'' + 1, by omega⟩]
        omega
  have htot := countPowFin_add_not p (r + 1) wireCollisionPass
  refine ⟨hfail, ?_⟩
  omega

-- ============================================================================
-- SECTION 8: UNIVERSAL ODD-PRIME V_p^(7) RANK-1 QUADRATIC SYZYGY (THM. O6)
-- ============================================================================

/-- 7-dimensional integer vector `(x0, x1, y1, y2, y3, z, w)`. -/
abbrev Vec7 := Fin 7 → Int

private theorem fin7_val_0 : (0 : Fin 7).val = 0 := rfl
private theorem fin7_val_1 : (1 : Fin 7).val = 1 := rfl
private theorem fin7_val_2 : (2 : Fin 7).val = 2 := rfl
private theorem fin7_val_3 : (3 : Fin 7).val = 3 := rfl
private theorem fin7_val_4 : (4 : Fin 7).val = 4 := rfl
private theorem fin7_val_5 : (5 : Fin 7).val = 5 := rfl
private theorem fin7_val_6 : (6 : Fin 7).val = 6 := rfl

/-- Exact symmetric trilinear form `T_1(u, v, r)` over Z for
    `f_1 = y_1 x_0^2 + y_2 x_0 x_1 + y_3 x_1^2`. -/
def T1_Vp7 (u v r : Vec7) : Int :=
  2 * (u 2 * v 0 * r 0 + u 0 * v 2 * r 0 + u 0 * v 0 * r 2) +
  (u 3 * v 0 * r 1 + u 3 * v 1 * r 0 + u 0 * v 3 * r 1 +
   u 0 * v 1 * r 3 + u 1 * v 3 * r 0 + u 1 * v 0 * r 3) +
  2 * (u 4 * v 1 * r 1 + u 1 * v 4 * r 1 + u 1 * v 1 * r 4)

/-- Exact Hessian linear action `Q_1(g) u` over Z for `f_1 = y_1 x_0^2 + y_2 x_0 x_1 + y_3 x_1^2`. -/
def Q1_Vp7 (g u : Vec7) : Vec7 := fun i =>
  match i.val with
  | 0 => 2 * g 2 * u 0 + g 3 * u 1 + 2 * g 0 * u 2 + g 1 * u 3
  | 1 => g 3 * u 0 + 2 * g 4 * u 1 + g 0 * u 3 + 2 * g 1 * u 4
  | 2 => 2 * g 0 * u 0
  | 3 => g 1 * u 0 + g 0 * u 1
  | 4 => 2 * g 1 * u 1
  | _ => 0

/-- Exact Hessian linear action `B(b) u` over Z for `f_2 = w(y_1 y_3 - y_2^2) + x_0 z^2`. -/
def B_Vp7 (b u : Vec7) : Vec7 := fun i =>
  match i.val with
  | 0 => 2 * b 5 * u 5
  | 2 => b 6 * u 4 + b 4 * u 6
  | 3 => (-2) * b 6 * u 3 + (-2) * b 3 * u 6
  | 4 => b 6 * u 2 + b 2 * u 6
  | 5 => 2 * b 5 * u 0 + 2 * b 0 * u 5
  | 6 => b 4 * u 2 + (-2) * b 3 * u 3 + b 2 * u 4
  | _ => 0

/-- Composite operator `M(b, g) := B(b) Q_1(g)` on `Z^7`. -/
def M_Vp7 (b g u : Vec7) : Vec7 := B_Vp7 b (Q1_Vp7 g u)

/-- Exact verification that `Q_1(g)` is the exact Hessian of `T_1`:
    `∑_i u_i (Q_1(g) v)_i = T_1(g, u, v)` identically over Z. -/
theorem thmO6_Vp7_Q1_matches_T1 (g u v : Vec7) :
    u 0 * Q1_Vp7 g v 0 + u 1 * Q1_Vp7 g v 1 + u 2 * Q1_Vp7 g v 2 +
    u 3 * Q1_Vp7 g v 3 + u 4 * Q1_Vp7 g v 4 + u 5 * Q1_Vp7 g v 5 +
    u 6 * Q1_Vp7 g v 6 = T1_Vp7 g u v := by
  simp only [Q1_Vp7, T1_Vp7, fin7_val_0, fin7_val_1, fin7_val_2, fin7_val_3,
             fin7_val_4, fin7_val_5, fin7_val_6]
  grind

/-- Theorem O6 Part 1 (Rank-1 Quadratic Syzygy Kills `L_1` Over Z, hence ALL odd primes p >= 3):
    `L_1(B(b) Q_1(g); T_1) = 0` identically over Z for all `b, g, u, v, r ∈ Z^7`. -/
theorem thmO6_Vp7_L1_zero_over_Z (b g u v r : Vec7) :
    trilinL1 (M_Vp7 b g) T1_Vp7 u v r = 0 := by
  change T1_Vp7 (M_Vp7 b g u) v r + T1_Vp7 u (M_Vp7 b g v) r + T1_Vp7 u v (M_Vp7 b g r) = 0
  simp only [T1_Vp7, M_Vp7, B_Vp7, Q1_Vp7, fin7_val_0, fin7_val_1, fin7_val_2, fin7_val_3,
             fin7_val_4, fin7_val_5, fin7_val_6]
  grind

/-- Theorem O6 Part 2 (`L_2` Vanishes Identically Over Z, hence ALL odd primes p >= 3):
    `L_2(B(b) Q_1(g); T_1) = 0` identically over Z for all `b, g, u, v, r ∈ Z^7`. -/
theorem thmO6_Vp7_L2_zero_over_Z (b g u v r : Vec7) :
    trilinL2 (M_Vp7 b g) T1_Vp7 u v r = 0 := by
  change T1_Vp7 (M_Vp7 b g u) (M_Vp7 b g v) r + T1_Vp7 (M_Vp7 b g u) v (M_Vp7 b g r) +
         T1_Vp7 u (M_Vp7 b g v) (M_Vp7 b g r) = 0
  simp only [T1_Vp7, M_Vp7, B_Vp7, Q1_Vp7, fin7_val_0, fin7_val_1, fin7_val_2, fin7_val_3,
             fin7_val_4, fin7_val_5, fin7_val_6]
  grind

/-- Theorem O6 Part 3 (`L_3` Vanishes Identically Over Z, hence ALL odd primes p >= 3):
    `L_3(B(b) Q_1(g); T_1) = 0` identically over Z for all `b, g, u, v, r ∈ Z^7`. -/
theorem thmO6_Vp7_L3_zero_over_Z (b g u v r : Vec7) :
    trilinL3 (M_Vp7 b g) T1_Vp7 u v r = 0 := by
  change T1_Vp7 (M_Vp7 b g u) (M_Vp7 b g v) (M_Vp7 b g r) = 0
  simp only [T1_Vp7, M_Vp7, B_Vp7, Q1_Vp7, fin7_val_0, fin7_val_1, fin7_val_2, fin7_val_3,
             fin7_val_4, fin7_val_5, fin7_val_6]
  grind

/-- Theorem O6 Part 4 (Exact `B Q_1 B` Radical Obstruction Formula Over Z):
    `T_1(B(b) Q_1(g) B(b) u, v, r) = 4 b_w b_z u_z (-g_{x1}(v_{x0} r_{x1} + v_{x1} r_{x0}) + 2 g_{x0} v_{x1} r_{x1})`
    identically over Z! -/
theorem thmO6_Vp7_BQB_exact_formula (b g u v r : Vec7) :
    T1_Vp7 (B_Vp7 b (Q1_Vp7 g (B_Vp7 b u))) v r =
      4 * b 6 * b 5 * u 5 * (-(g 1) * (v 0 * r 1 + v 1 * r 0) + 2 * g 0 * v 1 * r 1) := by
  simp only [T1_Vp7, B_Vp7, Q1_Vp7, fin7_val_0, fin7_val_1, fin7_val_2, fin7_val_3,
             fin7_val_4, fin7_val_5, fin7_val_6]
  grind

/-- Theorem O6 Part 5 (Exact Failing Criterion `b_z b_w ≡ 0 (mod p)` for EVERY Odd Prime p >= 3):
    For every odd prime `p >= 3` (`3 ≤ p`, prime divisibility `p ∣ x * y → p ∣ x ∨ p ∣ y`):
      `(∀ g u v r, p ∣ T_1(B(b) Q_1(g) B(b) u, v, r))  ↔  p ∣ b_z * b_w`. -/
theorem thmO6_Vp7_radical_iff_mod_p (p : Int)
    (hp_ge3 : 3 ≤ p)
    (hp_prime : ∀ x y : Int, p ∣ x * y → p ∣ x ∨ p ∣ y)
    (b : Vec7) :
    (∀ g u v r : Vec7, p ∣ T1_Vp7 (B_Vp7 b (Q1_Vp7 g (B_Vp7 b u))) v r) ↔
      p ∣ b 5 * b 6 := by
  have hp_not_dvd_2 : ¬ (p ∣ 2) := by
    intro ⟨k, hk⟩
    have hk_cases : k ≤ 0 ∨ 1 ≤ k := by omega
    rcases hk_cases with hle | hge
    · have : p * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
      omega
    · have : 3 * 1 ≤ p * k := Int.mul_le_mul hp_ge3 hge (by decide) (by omega)
      omega
  constructor
  · intro hall
    let gx0 : Vec7 := fun i => if i.val = 0 then 1 else 0
    let uz : Vec7 := fun i => if i.val = 5 then 1 else 0
    let vx1 : Vec7 := fun i => if i.val = 1 then 1 else 0
    have hspec := hall gx0 uz vx1 vx1
    rw [thmO6_Vp7_BQB_exact_formula] at hspec
    have heval : 4 * b 6 * b 5 * uz 5 *
        (-(gx0 1) * (vx1 0 * vx1 1 + vx1 1 * vx1 0) + 2 * gx0 0 * vx1 1 * vx1 1) =
        2 * (2 * (2 * (b 5 * b 6))) := by
      simp only [gx0, uz, vx1, fin7_val_0, fin7_val_1, fin7_val_5]
      grind
    rw [heval] at hspec
    rcases hp_prime 2 (2 * (2 * (b 5 * b 6))) hspec with h2 | h1
    · exact absurd h2 hp_not_dvd_2
    · rcases hp_prime 2 (2 * (b 5 * b 6)) h1 with h2 | h2'
      · exact absurd h2 hp_not_dvd_2
      · rcases hp_prime 2 (b 5 * b 6) h2' with h2 | hfinal
        · exact absurd h2 hp_not_dvd_2
        · exact hfinal
  · intro ⟨k, hk⟩ g u v r
    rw [thmO6_Vp7_BQB_exact_formula]
    refine ⟨4 * k * u 5 * (-(g 1) * (v 0 * r 1 + v 1 * r 0) + 2 * g 0 * v 1 * r 1), ?_⟩
    have hcomm : b 6 * b 5 = p * k := by rw [Int.mul_comm, hk]
    calc 4 * b 6 * b 5 * u 5 * (-(g 1) * (v 0 * r 1 + v 1 * r 0) + 2 * g 0 * v 1 * r 1)
        = 4 * (b 6 * b 5) * u 5 * (-(g 1) * (v 0 * r 1 + v 1 * r 0) + 2 * g 0 * v 1 * r 1) := by grind
      _ = 4 * (p * k) * u 5 * (-(g 1) * (v 0 * r 1 + v 1 * r 0) + 2 * g 0 * v 1 * r 1) := by rw [hcomm]
      _ = p * (4 * k * u 5 * (-(g 1) * (v 0 * r 1 + v 1 * r 0) + 2 * g 0 * v 1 * r 1)) := by grind

/-- Theorem O6 Part 6 (Exact Passing Density `(2p - 1) / p^2` for EVERY prime `p >= 2`):
    The count of `(b_z, b_w) ∈ F_p × F_p` with `b_z = 0 ∨ b_w = 0` is exactly `2p - 1`
    (yielding `(2p - 1) p^12` passing Paulis out of `p^14`). -/
theorem thmO6_Vp7_exact_passing_count (p : Nat) (hp : 1 ≤ p) :
    countPowFin p 2 (fun a => decide ((a 0).val = 0 ∨ (a 1).val = 0)) = 2 * p - 1 := by
  have hfail : countPowFin p 2 (fun a => !decide ((a 0).val = 0 ∨ (a 1).val = 0)) = (p - 1) * (p - 1) := by
    have hcongr : countPowFin p 2 (fun a => !decide ((a 0).val = 0 ∨ (a 1).val = 0)) =
                  countPowFin p 2 (fun a => decide ((a 0).val ≠ 0 ∧ (a 1).val ≠ 0)) :=
      countPowFin_congr (fun a => by
        by_cases h0 : (a 0).val = 0 <;> by_cases h1 : (a 1).val = 0 <;> simp [h0, h1])
    rw [hcongr]
    simp only [countPowFin]
    have hinner : ∀ x : Fin p,
        countPowFin p 1 (fun rest => decide (x.val ≠ 0 ∧ (rest 0).val ≠ 0)) =
        if x.val = 0 then 0 else p - 1 := by
      intro x
      by_cases hx : x.val = 0
      · simp only [hx, ↓reduceIte]
        have h0 : countPowFin p 1 (fun rest => decide ((0 : Nat) ≠ 0 ∧ (rest 0).val ≠ 0)) =
                  countPowFin p 1 (fun _ => false) :=
          countPowFin_congr (fun rest => by simp)
        rw [h0, countPowFin_all_false]
      · simp only [hx, ↓reduceIte]
        simp only [countPowFin]
        suffices ∀ m (hm : m ≤ p),
            countPowFin.loop p 0 (fun rest => decide (x.val ≠ 0 ∧ (rest 0).val ≠ 0)) m hm = m - 1 from
          this p (Nat.le_refl p)
        intro m hm
        induction m with
        | zero => simp [countPowFin.loop]
        | succ m' ihm =>
          simp only [countPowFin.loop, ihm (by omega), countPowFin, finCons]
          cases m' with
          | zero => simp
          | succ m'' => simp [hx]
    suffices ∀ m (hm : m ≤ p),
        countPowFin.loop p 1 (fun a => decide ((a 0).val ≠ 0 ∧ (a 1).val ≠ 0)) m hm =
        (m - 1) * (p - 1) from
      this p (Nat.le_refl p)
    intro m hm
    induction m with
    | zero => simp [countPowFin.loop]
    | succ m' ihm =>
      simp only [countPowFin.loop, ihm (by omega)]
      have hev := hinner ⟨m', by omega⟩
      have hcon : countPowFin p 1 (fun rest => decide (((finCons ⟨m', by omega⟩ rest : Fin 2 → Fin p) 0).val ≠ 0 ∧
                    ((finCons ⟨m', by omega⟩ rest : Fin 2 → Fin p) 1).val ≠ 0)) =
                  countPowFin p 1 (fun rest => decide (m' ≠ 0 ∧ (rest 0).val ≠ 0)) :=
        countPowFin_congr (fun rest => rfl)
      rw [hcon]
      change (m' - 1) * (p - 1) + countPowFin p 1 (fun rest => decide ((⟨m', by omega⟩ : Fin p).val ≠ 0 ∧ (rest 0).val ≠ 0)) = _
      rw [hev]
      cases m' with
      | zero => simp
      | succ m'' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [Nat.succ_mul]
  have htot := countPowFin_add_not p 2 (fun a => decide ((a 0).val = 0 ∨ (a 1).val = 0))
  rw [hfail] at htot
  have hp2 : p ^ 2 = p * p := by rw [Nat.pow_succ, Nat.pow_one]
  rw [hp2] at htot
  have hexp : (p - 1) * (p - 1) + (2 * p - 1) = p * p := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega
  omega

/-- Theorem O6 Part 7 (ALL 14/14 Single-Qudit Generators Pass for EVERY Odd Prime p >= 3):
    For every single-qudit Weyl generator `e_k` (`k : Fin 14`, where `k < 7` is `X_k` with `b = 0`
    and `k >= 7` is `Z_{k-7}` with `b = e_{k-7}`), `b_z * b_w = 0`, hence all 14 generators pass! -/
theorem thmO6_Vp7_all_14_generators_pass (k : Fin 14) :
    let b : Vec7 := fun i => if k.val = 7 + i.val then 1 else 0
    b 5 * b 6 = 0 := by
  intro b
  simp only [b, fin7_val_5, fin7_val_6]
  by_cases h5 : k.val = 12
  · simp [h5]
  · simp [h5]

-- ============================================================================
-- SECTION 9: UNIVERSAL 3-LINE LINEAR COLLAPSE LEMMA (ALL p >= 2 & ODD p >= 3)
-- ============================================================================

section LinearCollapseAllPrimes
variable {H : Type u} [AbGroup H]
open AbGroup

/-- Homogeneous degree-1, degree-2, degree-3 variations of a trilinear form `T` taking
    values in ANY additive abelian group `H` (including ANY commutative ring of ANY
    characteristic, in particular `F_2` and `Z/4Z`). -/
def trilinL1_ab {V : Type v} (N : V → V) (T : V → V → V → H) (u v w : V) : H :=
  hadd (hadd (T (N u) v w) (T u (N v) w)) (T u v (N w))

def trilinL2_ab {V : Type v} (N : V → V) (T : V → V → V → H) (u v w : V) : H :=
  hadd (hadd (T (N u) (N v) w) (T (N u) v (N w))) (T u (N v) (N w))

def trilinL3_ab {V : Type v} (N : V → V) (T : V → V → V → H) (u v w : V) : H :=
  T (N u) (N v) (N w)

private theorem hadd_left_cancel_lc {a b c : H} (h : hadd a b = hadd a c) : b = c := by
  have h1 : hadd (hneg a) (hadd a b) = hadd (hneg a) (hadd a c) := congrArg (hadd (hneg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

private theorem hadd_swap4_lc (p q r s : H) :
    hadd (hadd p q) (hadd r s) = hadd (hadd p r) (hadd q s) := by
  rw [add_assoc p q, ← add_assoc q r, add_comm q r, add_assoc r q, ← add_assoc p r]

/-- Universal Linear Collapse Lemma — Part 1 (ALL primes `p >= 2`, ANY commutative ring
    or additive abelian group `H` of ANY characteristic):
    For any `T : V -> V -> V -> H` and `N : V -> V` with `N^2(V) ⊆ rad(T)`:
      `(L_1 + L_2 + L_3 = 0)  ↔  (L_1 + L_2 = 0  ∧  L_3 = 0)`.
    Moreover `L_1 + L_2 = 0` already forces `L_3 = 0` automatically! -/
theorem lem_linear_collapse_all_primes_core {V : Type v}
    (N : V → V) (T : V → V → V → H)
    (hrad1 : ∀ x y z, T (N (N x)) y z = hzero)
    (hrad2 : ∀ x y z, T x (N (N y)) z = hzero) :
    (∀ u v w, hadd (hadd (trilinL1_ab N T u v w) (trilinL2_ab N T u v w))
                   (trilinL3_ab N T u v w) = hzero) ↔
    ((∀ u v w, hadd (trilinL1_ab N T u v w) (trilinL2_ab N T u v w) = hzero) ∧
     (∀ u v w, trilinL3_ab N T u v w = hzero)) := by
  constructor
  · intro hall
    have hL3 : ∀ u v w, trilinL3_ab N T u v w = hzero := by
      intro u v w
      have hev := hall (N u) (N v) w
      simp only [trilinL1_ab, trilinL2_ab, trilinL3_ab, hrad1, hrad2, zero_add, hadd_zero] at hev
      exact hev
    have hL12 : ∀ u v w, hadd (trilinL1_ab N T u v w) (trilinL2_ab N T u v w) = hzero := by
      intro u v w
      have h := hall u v w
      rw [hL3 u v w, hadd_zero] at h
      exact h
    exact ⟨hL12, hL3⟩
  · intro ⟨hL12, hL3⟩ u v w
    rw [hL12 u v w, hL3 u v w, zero_add]

/-- Universal Linear Collapse Lemma — Full `I + N ∈ Aut(T)` Form (ALL primes `p >= 2`,
    including characteristic 2):
    If `T` is trilinear on `(V, vadd)` into ANY abelian group `H` and `N^2(V) ⊆ rad(T)`, then
      `I + N ∈ Aut(T)  ↔  L_1 + L_2 = 0`
    (with `L_3 = 0` automatic). -/
theorem lem_linear_collapse_all_primes_aut {V : Type v}
    (vadd : V → V → V) (N : V → V) (T : V → V → V → H)
    (hT_add1 : ∀ a b y z, T (vadd a b) y z = hadd (T a y z) (T b y z))
    (hT_add2 : ∀ x a b z, T x (vadd a b) z = hadd (T x a z) (T x b z))
    (hT_add3 : ∀ x y a b, T x y (vadd a b) = hadd (T x y a) (T x y b))
    (hrad1 : ∀ x y z, T (N (N x)) y z = hzero)
    (hrad2 : ∀ x y z, T x (N (N y)) z = hzero) :
    (∀ u v w, T (vadd u (N u)) (vadd v (N v)) (vadd w (N w)) = T u v w) ↔
    (∀ u v w, hadd (trilinL1_ab N T u v w) (trilinL2_ab N T u v w) = hzero) := by
  have h8 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : H,
      hadd (hadd (hadd a0 a1) (hadd a2 a3)) (hadd (hadd a4 a5) (hadd a6 a7)) =
      hadd a0 (hadd (hadd (hadd (hadd a4 a2) a1) (hadd (hadd a6 a5) a3)) a7) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    rw [hadd_swap4_lc (hadd a0 a1) (hadd a2 a3) (hadd a4 a5) (hadd a6 a7)]
    rw [add_assoc a0 a1 (hadd a4 a5), add_assoc a0]
    congr 1
    rw [← add_assoc (hadd a2 a3) a6 a7,
        ← add_assoc (hadd a1 (hadd a4 a5)) (hadd (hadd a2 a3) a6) a7]
    congr 1
    rw [add_comm (hadd a2 a3) a6, ← add_assoc a1 a4 a5,
        add_comm a1 a4, hadd_swap4_lc (hadd a4 a1) a5 a6 (hadd a2 a3)]
    rw [add_comm a5 (hadd a2 a3), add_assoc a2 a3 a5,
        add_comm a3 a5, hadd_swap4_lc (hadd a4 a1) a6 a2 (hadd a5 a3)]
    congr 1
    · rw [add_assoc a4 a1 a2, add_comm a1 a2, ← add_assoc a4 a2 a1]
    · rw [← add_assoc a6 a5 a3]
  have hexp : ∀ u v w,
      T (vadd u (N u)) (vadd v (N v)) (vadd w (N w)) =
      hadd (T u v w) (hadd (hadd (trilinL1_ab N T u v w) (trilinL2_ab N T u v w))
                           (trilinL3_ab N T u v w)) := by
    intro u v w
    simp only [hT_add1, hT_add2, hT_add3, trilinL1_ab, trilinL2_ab, trilinL3_ab]
    exact h8 _ _ _ _ _ _ _ _
  constructor
  · intro haut
    have hall : ∀ u v w, hadd (hadd (trilinL1_ab N T u v w) (trilinL2_ab N T u v w))
                              (trilinL3_ab N T u v w) = hzero := by
      intro u v w
      apply hadd_left_cancel_lc (a := T u v w)
      rw [← hexp, haut u v w, hadd_zero]
    exact ((lem_linear_collapse_all_primes_core N T hrad1 hrad2).mp hall).1
  · intro hL12
    have hL3 : ∀ u v w, trilinL3_ab N T u v w = hzero := by
      intro u v w
      have hev := hL12 (N u) (N v) w
      simp only [trilinL1_ab, trilinL2_ab, hrad1, hrad2, zero_add, hadd_zero] at hev
      exact hev
    intro u v w
    rw [hexp, hL12 u v w, hL3 u v w, zero_add, hadd_zero]

end LinearCollapseAllPrimes

section LinearCollapseOddPrimes
variable {R : Type u} [CommRingTwoCancel R]

/-- Universal Linear Collapse Lemma — Part 2 (ALL odd primes `p >= 3` / ANY 2-cancellative
    commutative ring `R`, NO `I - N` hypothesis needed!!):
    Strictly upgrades `thmO3_universal_degree2_collapse_core`: for any `T : V -> V -> V -> R`
    and `N : V -> V` with `N^2(V) ⊆ rad(T)`,
      `(L_1 + L_2 + L_3 = 0)  ↔  (L_1 = 0  ∧  L_2 = 0  ∧  L_3 = 0)`. -/
theorem lem_linear_collapse_odd_core {V : Type v}
    (N : V → V) (T : V → V → V → R)
    (hrad1 : ∀ x y z, T (N (N x)) y z = rzero)
    (hrad2 : ∀ x y z, T x (N (N y)) z = rzero)
    (hrad3 : ∀ x y z, T x y (N (N z)) = rzero) :
    (∀ u v w, radd (radd (trilinL1 N T u v w) (trilinL2 N T u v w)) (trilinL3 N T u v w) = rzero) ↔
    ((∀ u v w, trilinL1 N T u v w = rzero) ∧
     (∀ u v w, trilinL2 N T u v w = rzero) ∧
     (∀ u v w, trilinL3 N T u v w = rzero)) := by
  constructor
  · intro hall
    -- Step 1: Evaluate L1 + L2 + L3 = 0 at (N u, N v, w) to kill L2 and L3 and get L3 = 0.
    have hL3 : ∀ u v w, trilinL3 N T u v w = rzero := by
      intro u v w
      have hev := hall (N u) (N v) w
      simp only [trilinL1, trilinL2, trilinL3, hrad1, hrad2, CommRingTwoCancel.zero_add, radd_zero] at hev
      exact hev
    have hL12 : ∀ u v w, radd (trilinL1 N T u v w) (trilinL2 N T u v w) = rzero := by
      intro u v w
      have h := hall u v w
      rw [hL3 u v w, radd_zero] at h
      exact h
    -- Step 2: Evaluate L1 + L2 = 0 at (u, N v, w), (N u, v, w), (u, v, N w) to obtain
    -- A + B = 0, A + C = 0, C + B = 0; 2-cancellation kills A = B = C = 0, hence L2 = 0.
    have hL2 : ∀ u v w, trilinL2 N T u v w = rzero := by
      intro u v w
      let A := T (N u) (N v) w
      let B := T u (N v) (N w)
      let C := T (N u) v (N w)
      have hAB : radd A B = rzero := by
        have hev := hL12 u (N v) w
        simp only [trilinL1, trilinL2, hrad2, CommRingTwoCancel.zero_add, radd_zero] at hev
        have h3 := hL3 u v w
        simp only [trilinL3] at h3
        rw [h3, radd_zero] at hev
        exact hev
      have hAC : radd A C = rzero := by
        have hev := hL12 (N u) v w
        simp only [trilinL1, trilinL2, hrad1, CommRingTwoCancel.zero_add, radd_zero] at hev
        have h3 := hL3 u v w
        simp only [trilinL3] at h3
        rw [h3, radd_zero] at hev
        exact hev
      have hCB : radd C B = rzero := by
        have hev := hL12 u v (N w)
        simp only [trilinL1, trilinL2, hrad3, radd_zero] at hev
        have h3 := hL3 u v w
        simp only [trilinL3] at h3
        rw [h3, radd_zero] at hev
        exact hev
      have hBC : B = C := radd_left_cancel (hAB.trans hAC.symm)
      have hB0 : B = rzero := by
        apply CommRingTwoCancel.two_cancel
        rw [← hBC] at hCB
        exact hCB
      have hC0 : C = rzero := hBC.symm.trans hB0
      have hA0 : A = rzero := by
        rw [hB0, radd_zero] at hAB
        exact hAB
      change radd (radd A C) B = rzero
      rw [hA0, hC0, hB0, CommRingTwoCancel.zero_add, CommRingTwoCancel.zero_add]
    have hL1 : ∀ u v w, trilinL1 N T u v w = rzero := by
      intro u v w
      have h := hL12 u v w
      rw [hL2 u v w, radd_zero] at h
      exact h
    exact ⟨hL1, hL2, hL3⟩
  · intro ⟨hL1, hL2, hL3⟩ u v w
    rw [hL1 u v w, hL2 u v w, hL3 u v w, CommRingTwoCancel.zero_add, CommRingTwoCancel.zero_add]

/-- Universal Linear Collapse Lemma — Full `I + N ∈ Aut(T)` Form (ALL odd primes `p >= 3` /
    ANY 2-cancellative commutative ring `R`, NO `I - N` hypothesis needed!!):
    Strictly supersedes `thmO3_universal_degree2_collapse_aut`:
      `I + N ∈ Aut(T)  ↔  L_1(N; T) = 0`
    (with `L_2 = L_3 = 0` automatic). -/
theorem lem_linear_collapse_odd_aut {V : Type v}
    (vadd : V → V → V) (N : V → V) (T : V → V → V → R)
    (hT_add1 : ∀ a b y z, T (vadd a b) y z = radd (T a y z) (T b y z))
    (hT_add2 : ∀ x a b z, T x (vadd a b) z = radd (T x a z) (T x b z))
    (hT_add3 : ∀ x y a b, T x y (vadd a b) = radd (T x y a) (T x y b))
    (hrad1 : ∀ x y z, T (N (N x)) y z = rzero)
    (hrad2 : ∀ x y z, T x (N (N y)) z = rzero)
    (hrad3 : ∀ x y z, T x y (N (N z)) = rzero) :
    (∀ u v w, T (vadd u (N u)) (vadd v (N v)) (vadd w (N w)) = T u v w) ↔
    (∀ u v w, trilinL1 N T u v w = rzero) := by
  have h8 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : R,
      radd (radd (radd a0 a1) (radd a2 a3)) (radd (radd a4 a5) (radd a6 a7)) =
      radd a0 (radd (radd (radd (radd a4 a2) a1) (radd (radd a6 a5) a3)) a7) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    rw [radd_swap4 (radd a0 a1) (radd a2 a3) (radd a4 a5) (radd a6 a7)]
    rw [CommRingTwoCancel.add_assoc a0 a1 (radd a4 a5), CommRingTwoCancel.add_assoc a0]
    congr 1
    rw [← CommRingTwoCancel.add_assoc (radd a2 a3) a6 a7,
        ← CommRingTwoCancel.add_assoc (radd a1 (radd a4 a5)) (radd (radd a2 a3) a6) a7]
    congr 1
    rw [CommRingTwoCancel.add_comm (radd a2 a3) a6, ← CommRingTwoCancel.add_assoc a1 a4 a5,
        CommRingTwoCancel.add_comm a1 a4, radd_swap4 (radd a4 a1) a5 a6 (radd a2 a3)]
    rw [CommRingTwoCancel.add_comm a5 (radd a2 a3), CommRingTwoCancel.add_assoc a2 a3 a5,
        CommRingTwoCancel.add_comm a3 a5, radd_swap4 (radd a4 a1) a6 a2 (radd a5 a3)]
    congr 1
    · rw [CommRingTwoCancel.add_assoc a4 a1 a2, CommRingTwoCancel.add_comm a1 a2,
          ← CommRingTwoCancel.add_assoc a4 a2 a1]
    · rw [← CommRingTwoCancel.add_assoc a6 a5 a3]
  have hexp : ∀ u v w,
      T (vadd u (N u)) (vadd v (N v)) (vadd w (N w)) =
      radd (T u v w) (radd (radd (trilinL1 N T u v w) (trilinL2 N T u v w)) (trilinL3 N T u v w)) := by
    intro u v w
    simp only [hT_add1, hT_add2, hT_add3, trilinL1, trilinL2, trilinL3]
    exact h8 _ _ _ _ _ _ _ _
  constructor
  · intro haut
    have hall : ∀ u v w, radd (radd (trilinL1 N T u v w) (trilinL2 N T u v w))
                              (trilinL3 N T u v w) = rzero := by
      intro u v w
      apply radd_left_cancel (a := T u v w)
      rw [← hexp, haut u v w, radd_zero]
    exact ((lem_linear_collapse_odd_core N T hrad1 hrad2 hrad3).mp hall).1
  · intro hL1
    have hL3 : ∀ u v w, trilinL3 N T u v w = rzero := by
      intro u v w
      have hev := hL1 (N u) (N v) w
      simp only [trilinL1, hrad1, hrad2, CommRingTwoCancel.zero_add] at hev
      exact hev
    have hL2 : ∀ u v w, trilinL2 N T u v w = rzero := by
      intro u v w
      let A := T (N u) (N v) w
      let B := T u (N v) (N w)
      let C := T (N u) v (N w)
      have hAB : radd A B = rzero := by
        have hev := hL1 u (N v) w
        simp only [trilinL1, hrad2, radd_zero] at hev
        exact hev
      have hAC : radd A C = rzero := by
        have hev := hL1 (N u) v w
        simp only [trilinL1, hrad1, CommRingTwoCancel.zero_add] at hev
        exact hev
      have hCB : radd C B = rzero := by
        have hev := hL1 u v (N w)
        simp only [trilinL1, hrad3, radd_zero] at hev
        exact hev
      have hBC : B = C := radd_left_cancel (hAB.trans hAC.symm)
      have hB0 : B = rzero := by
        apply CommRingTwoCancel.two_cancel
        rw [← hBC] at hCB
        exact hCB
      have hC0 : C = rzero := hBC.symm.trans hB0
      have hA0 : A = rzero := by
        rw [hB0, radd_zero] at hAB
        exact hAB
      change radd (radd A C) B = rzero
      rw [hA0, hC0, hB0, CommRingTwoCancel.zero_add, CommRingTwoCancel.zero_add]
    intro u v w
    rw [hexp, hL1 u v w, hL2 u v w, hL3 u v w, radd_zero, radd_zero, radd_zero]

end LinearCollapseOddPrimes

-- ============================================================================
-- SECTION 10: EXACT SHARP P^(3),2_p PARITY-SPLIT IDENTITY (ALL ODD p >= 3)
-- ============================================================================

section P32ParitySplit
variable {R : Type u} [CommRingTwoCancel R]

/-- Exact Sharp `P^(3),2_p` Parity-Split Core (ALL rings with 2-cancellation, hence every
    ring with 2 invertible including every odd prime field `F_p`, `p >= 3`):
      `(c_1 + c_2 = 0  ∧  -c_1 + c_2 = 0)  ↔  (c_1 = 0  ∧  c_2 = 0)`. -/
theorem p32_parity_split_core (c1 c2 : R) :
    (radd c1 c2 = rzero ∧ radd (rneg c1) c2 = rzero) ↔
    (c1 = rzero ∧ c2 = rzero) := by
  constructor
  · intro ⟨hplus, hminus⟩
    have hc2 : c2 = rzero := by
      apply CommRingTwoCancel.two_cancel
      have hsum : radd (radd c1 c2) (radd (rneg c1) c2) = rzero := by
        rw [hplus, hminus, CommRingTwoCancel.zero_add]
      rw [radd_swap4 c1 c2 (rneg c1) c2, radd_right_neg, CommRingTwoCancel.zero_add] at hsum
      exact hsum
    have hc1 : c1 = rzero := by
      rw [hc2, radd_zero] at hplus
      exact hplus
    exact ⟨hc1, hc2⟩
  · intro ⟨hc1, hc2⟩
    rw [hc1, hc2, rneg_zero, CommRingTwoCancel.zero_add]
    exact ⟨rfl, rfl⟩

/-- Symmetric-Set Odd/Even Splitting for `S_3(D U_2) = -S_3(D U_2)`:
    If `S` is symmetric (`S h -> S (-h)`), `c_1` is odd (`c_1(-h) = -c_1(h)`), `c_2` is even
    (`c_2(-h) = c_2(h)`), and `S h ↔ c_1(h) + c_2(h) = 0`, then `S h ↔ (c_1(h) = 0 ∧ c_2(h) = 0)`. -/
theorem p32_symmetric_set_odd_even_split {H : Type v}
    (hneg : H → H) (S : H → Prop) (c1 c2 : H → R)
    (hS_sym : ∀ h, S h → S (hneg h))
    (hc1_odd : ∀ h, c1 (hneg h) = rneg (c1 h))
    (hc2_even : ∀ h, c2 (hneg h) = c2 h)
    (hS_iff : ∀ h, S h ↔ radd (c1 h) (c2 h) = rzero) (h : H) :
    S h ↔ (c1 h = rzero ∧ c2 h = rzero) := by
  constructor
  · intro hs
    have hplus : radd (c1 h) (c2 h) = rzero := (hS_iff h).mp hs
    have hminus : radd (rneg (c1 h)) (c2 h) = rzero := by
      have hs' := (hS_iff (hneg h)).mp (hS_sym h hs)
      rw [hc1_odd, hc2_even] at hs'
      exact hs'
    exact (p32_parity_split_core (c1 h) (c2 h)).mp ⟨hplus, hminus⟩
  · intro ⟨h1, h2⟩
    apply (hS_iff h).mpr
    rw [h1, h2, CommRingTwoCancel.zero_add]

/-- Matrix Parity Decomposition for `M(h, g) = N + [A(h), N] - A(h) N A(h)`:
    When `A(-h) = -A(h)`, the commutator `C_1(h) = A(h) N - N A(h)` is strictly odd and
    the quadratic term `C_2(h) = -A(h) N A(h)` is strictly even. -/
theorem p32_matrix_conjugation_parity {H : Type v} {m : Nat}
    (hneg : H → H) (N : Mat R m) (A : H → Mat R m)
    (hA_odd : ∀ h, A (hneg h) = matNeg (A h)) (h : H) :
    let C1 : H → Mat R m := fun x => matAdd (matMul (A x) N) (matNeg (matMul N (A x)))
    let C2 : H → Mat R m := fun x => matNeg (matMul (matMul (A x) N) (A x))
    C1 (hneg h) = matNeg (C1 h) ∧ C2 (hneg h) = C2 h := by
  intro C1 C2
  constructor
  · apply matExt; intro i j
    simp only [C1, hA_odd h, matNeg_mul, matMul_neg, matNeg_neg]
    simp only [matAdd, matNeg, rneg_add, rneg_neg]
  · simp only [C2, hA_odd h, matNeg_mul, matMul_neg, matNeg_neg]

end P32ParitySplit

-- ============================================================================
-- SECTION 11: UNIVERSAL BLOCK-UNIFORMITY CORE (ALL PRIMES p >= 2)
-- ============================================================================

section BlockUniformity
variable {K : Type u} {A : Type v} (M : StarScalarMonoid K A)

/-- Abstract Bi-Invariance Equivalence (`thm:block-uniformity` core):
    If `G` preserves a subset `C` under left and right multiplication and is closed under `*`,
    and `X = C_1 Y C_2*` with unitary `C_1, C_2 ∈ G`, then `X ∈ C ↔ Y ∈ C`. -/
theorem thm_block_uniformity_biinvariant_iff
    {C G : A → Prop} {X Y C1 C2 : A}
    (hG_dag : ∀ g, G g → G (M.astar g))
    (hC_left : ∀ g Z, G g → C Z → C (M.amul g Z))
    (hC_right : ∀ g Z, G g → C Z → C (M.amul Z g))
    (hC1_G : G C1) (hC2_G : G C2)
    (hC1_L : M.amul (M.astar C1) C1 = M.aone)
    (hC2_L : M.amul (M.astar C2) C2 = M.aone)
    (hrel : X = M.amul (M.amul C1 Y) (M.astar C2)) :
    C X ↔ C Y := by
  constructor
  · intro hX
    have hY_eq : Y = M.amul (M.amul (M.astar C1) X) C2 := by
      rw [hrel]
      simp only [M.amul_assoc]
      rw [← M.amul_assoc (M.astar C1) C1, hC1_L, M.aone_mul, hC2_L, M.amul_aone]
    rw [hY_eq]
    exact hC_right C2 _ hC2_G (hC_left (M.astar C1) X (hG_dag C1 hC1_G) hX)
  · intro hY
    rw [hrel]
    exact hC_right (M.astar C2) _ (hG_dag C2 hC2_G) (hC_left C1 Y hC1_G hY)

/-- Universal Block-Uniformity Single-Block Identity & Set Equivalence (`thm:block-uniformity`(1),
    ALL primes `p >= 2`, ALL hierarchy levels `r >= 2`):
    With `M_j(z) = V_{z+a} W_{h_j} V_z*`, `M_j(0) = V_a W_{h_j} V_0*`, `C̃_j = M_j(z)* M_j(0)`,
    and `W_{h_1}* W_{h_2} = α • W_u` (unit scalar `α`):
      `V_z W_u V_z* = C̃_1 (V_0 W_u V_0*) C̃_2*`  (exact, scalar `α` cancels identically!)
    and hence `V_z W_u V_z* ∈ C ↔ V_0 W_u V_0* ∈ C` for every `G`-bi-invariant set `C`. -/
theorem thm_block_uniformity_single_block
    {C G : A → Prop} {α : K}
    {V_z V_0 V_za V_0a W_h1 W_h2 W_u : A}
    (hα : M.kmul (M.kstar α) α = M.kone)
    (hVza_L : M.amul (M.astar V_za) V_za = M.aone)
    (hV0a_L : M.amul (M.astar V_0a) V_0a = M.aone)
    (hWrel : M.amul (M.astar W_h1) W_h2 = M.asmul α W_u)
    (hM10_R : M.amul (M.amul (M.amul V_0a W_h1) (M.astar V_0))
                     (M.astar (M.amul (M.amul V_0a W_h1) (M.astar V_0))) = M.aone)
    (hM20_R : M.amul (M.amul (M.amul V_0a W_h2) (M.astar V_0))
                     (M.astar (M.amul (M.amul V_0a W_h2) (M.astar V_0))) = M.aone)
    (hG_dag : ∀ g, G g → G (M.astar g))
    (hC_left : ∀ g Z, G g → C Z → C (M.amul g Z))
    (hC_right : ∀ g Z, G g → C Z → C (M.amul Z g))
    (hC1_G : G (M.amul (M.astar (M.amul (M.amul V_za W_h1) (M.astar V_z)))
                       (M.amul (M.amul V_0a W_h1) (M.astar V_0))))
    (hC2_G : G (M.amul (M.astar (M.amul (M.amul V_za W_h2) (M.astar V_z)))
                       (M.amul (M.amul V_0a W_h2) (M.astar V_0))))
    (hC1_L : M.amul (M.astar (M.amul (M.astar (M.amul (M.amul V_za W_h1) (M.astar V_z)))
                                     (M.amul (M.amul V_0a W_h1) (M.astar V_0))))
                    (M.amul (M.astar (M.amul (M.amul V_za W_h1) (M.astar V_z)))
                            (M.amul (M.amul V_0a W_h1) (M.astar V_0))) = M.aone)
    (hC2_L : M.amul (M.astar (M.amul (M.astar (M.amul (M.amul V_za W_h2) (M.astar V_z)))
                                     (M.amul (M.amul V_0a W_h2) (M.astar V_0))))
                    (M.amul (M.astar (M.amul (M.amul V_za W_h2) (M.astar V_z)))
                            (M.amul (M.amul V_0a W_h2) (M.astar V_0))) = M.aone) :
    let M1z := M.amul (M.amul V_za W_h1) (M.astar V_z)
    let M2z := M.amul (M.amul V_za W_h2) (M.astar V_z)
    let M10 := M.amul (M.amul V_0a W_h1) (M.astar V_0)
    let M20 := M.amul (M.amul V_0a W_h2) (M.astar V_0)
    let C1 := M.amul (M.astar M1z) M10
    let C2 := M.amul (M.astar M2z) M20
    conjBy M V_z W_u = M.amul (M.amul C1 (conjBy M V_0 W_u)) (M.astar C2) ∧
    (C (conjBy M V_z W_u) ↔ C (conjBy M V_0 W_u)) := by
  intro M1z M2z M10 M20 C1 C2
  have hprod_z : M.amul (M.astar M1z) M2z = M.asmul α (conjBy M V_z W_u) := by
    simp only [M1z, M2z, conjBy, M.astar_mul, M.astar_star]
    calc M.amul (M.amul V_z (M.amul (M.astar W_h1) (M.astar V_za)))
                (M.amul (M.amul V_za W_h2) (M.astar V_z))
        = M.amul V_z (M.amul (M.astar W_h1)
            (M.amul (M.amul (M.astar V_za) V_za) (M.amul W_h2 (M.astar V_z)))) := by
            simp only [M.amul_assoc]
      _ = M.amul V_z (M.amul (M.amul (M.astar W_h1) W_h2) (M.astar V_z)) := by
            rw [hVza_L, M.aone_mul]; simp only [M.amul_assoc]
      _ = M.asmul α (M.amul (M.amul V_z W_u) (M.astar V_z)) := by
            rw [hWrel, M.asmul_mul, M.amul_asmul, M.amul_assoc]
  have hprod_0 : M.amul (M.astar M10) M20 = M.asmul α (conjBy M V_0 W_u) := by
    simp only [M10, M20, conjBy, M.astar_mul, M.astar_star]
    calc M.amul (M.amul V_0 (M.amul (M.astar W_h1) (M.astar V_0a)))
                (M.amul (M.amul V_0a W_h2) (M.astar V_0))
        = M.amul V_0 (M.amul (M.astar W_h1)
            (M.amul (M.amul (M.astar V_0a) V_0a) (M.amul W_h2 (M.astar V_0)))) := by
            simp only [M.amul_assoc]
      _ = M.amul V_0 (M.amul (M.amul (M.astar W_h1) W_h2) (M.astar V_0)) := by
            rw [hV0a_L, M.aone_mul]; simp only [M.amul_assoc]
      _ = M.asmul α (M.amul (M.amul V_0 W_u) (M.astar V_0)) := by
            rw [hWrel, M.asmul_mul, M.amul_asmul, M.amul_assoc]
  have hfact : M.amul (M.astar M1z) M2z =
      M.amul (M.amul C1 (M.amul (M.astar M10) M20)) (M.astar C2) := by
    simp only [C1, C2, M.astar_mul, M.astar_star]
    calc M.amul (M.astar M1z) M2z
        = M.amul (M.amul (M.astar M1z) M.aone) (M.amul M.aone M2z) := by
            rw [M.amul_aone, M.aone_mul]
      _ = M.amul (M.amul (M.astar M1z) (M.amul M10 (M.astar M10)))
                 (M.amul (M.amul M20 (M.astar M20)) M2z) := by
            rw [hM10_R, hM20_R]
      _ = M.amul (M.amul (M.amul (M.astar M1z) M10) (M.amul (M.astar M10) M20))
                 (M.amul (M.astar M20) M2z) := by
            simp only [M.amul_assoc]
  have hid : conjBy M V_z W_u = M.amul (M.amul C1 (conjBy M V_0 W_u)) (M.astar C2) := by
    rw [hprod_z, hprod_0, M.amul_asmul, M.asmul_mul] at hfact
    have hc := congrArg (M.asmul (M.kstar α)) hfact
    rw [M.asmul_smul, M.asmul_smul, hα, M.asmul_one, M.asmul_one] at hc
    exact hc
  exact ⟨hid, thm_block_uniformity_biinvariant_iff M hG_dag hC_left hC_right hC1_G hC2_G hC1_L hC2_L hid⟩

/-- Universal Block-Uniformity Bi-Unitary Identity & Set Equivalence (`thm:block-uniformity`(2),
    ALL primes `p >= 2`):
    With `M_j(z) = V_{z+a_j} W_{h_j} V_z*`, `M_j(0) = V_{a_j} W_{h_j} V_0*`, `C_j = M_j(z) M_j(0)*`,
    and `W_{h_1} W_{h_2}* = α • W_u` (unit scalar `α`):
      `V_{z+a_1} W_u V_{z+a_2}* = C_1 (V_{a_1} W_u V_{a_2}*) C_2*`
    and hence `V_{z+a_1} W_u V_{z+a_2}* ∈ C ↔ V_{a_1} W_u V_{a_2}* ∈ C`. -/
theorem thm_block_uniformity_biunitary
    {C G : A → Prop} {α : K}
    {V_z V_0 V_za1 V_za2 V_a1 V_a2 W_h1 W_h2 W_u : A}
    (hα : M.kmul (M.kstar α) α = M.kone)
    (hVz_L : M.amul (M.astar V_z) V_z = M.aone)
    (hV0_L : M.amul (M.astar V_0) V_0 = M.aone)
    (hWrel : M.amul W_h1 (M.astar W_h2) = M.asmul α W_u)
    (hM10_L : M.amul (M.astar (M.amul (M.amul V_a1 W_h1) (M.astar V_0)))
                     (M.amul (M.amul V_a1 W_h1) (M.astar V_0)) = M.aone)
    (hM20_L : M.amul (M.astar (M.amul (M.amul V_a2 W_h2) (M.astar V_0)))
                     (M.amul (M.amul V_a2 W_h2) (M.astar V_0)) = M.aone)
    (hG_dag : ∀ g, G g → G (M.astar g))
    (hC_left : ∀ g Z, G g → C Z → C (M.amul g Z))
    (hC_right : ∀ g Z, G g → C Z → C (M.amul Z g))
    (hC1_G : G (M.amul (M.amul (M.amul V_za1 W_h1) (M.astar V_z))
                       (M.astar (M.amul (M.amul V_a1 W_h1) (M.astar V_0)))))
    (hC2_G : G (M.amul (M.amul (M.amul V_za2 W_h2) (M.astar V_z))
                       (M.astar (M.amul (M.amul V_a2 W_h2) (M.astar V_0)))))
    (hC1_L : M.amul (M.astar (M.amul (M.amul (M.amul V_za1 W_h1) (M.astar V_z))
                                     (M.astar (M.amul (M.amul V_a1 W_h1) (M.astar V_0)))))
                    (M.amul (M.amul (M.amul V_za1 W_h1) (M.astar V_z))
                            (M.astar (M.amul (M.amul V_a1 W_h1) (M.astar V_0)))) = M.aone)
    (hC2_L : M.amul (M.astar (M.amul (M.amul (M.amul V_za2 W_h2) (M.astar V_z))
                                     (M.astar (M.amul (M.amul V_a2 W_h2) (M.astar V_0)))))
                    (M.amul (M.amul (M.amul V_za2 W_h2) (M.astar V_z))
                            (M.astar (M.amul (M.amul V_a2 W_h2) (M.astar V_0)))) = M.aone) :
    let M1z := M.amul (M.amul V_za1 W_h1) (M.astar V_z)
    let M2z := M.amul (M.amul V_za2 W_h2) (M.astar V_z)
    let M10 := M.amul (M.amul V_a1 W_h1) (M.astar V_0)
    let M20 := M.amul (M.amul V_a2 W_h2) (M.astar V_0)
    let C1 := M.amul M1z (M.astar M10)
    let C2 := M.amul M2z (M.astar M20)
    let X := M.amul (M.amul V_za1 W_u) (M.astar V_za2)
    let Y := M.amul (M.amul V_a1 W_u) (M.astar V_a2)
    X = M.amul (M.amul C1 Y) (M.astar C2) ∧ (C X ↔ C Y) := by
  intro M1z M2z M10 M20 C1 C2 X Y
  have hprod_z : M.amul M1z (M.astar M2z) = M.asmul α X := by
    simp only [M1z, M2z, X, M.astar_mul, M.astar_star]
    calc M.amul (M.amul (M.amul V_za1 W_h1) (M.astar V_z))
                (M.amul V_z (M.amul (M.astar W_h2) (M.astar V_za2)))
        = M.amul V_za1 (M.amul W_h1
            (M.amul (M.amul (M.astar V_z) V_z) (M.amul (M.astar W_h2) (M.astar V_za2)))) := by
            simp only [M.amul_assoc]
      _ = M.amul V_za1 (M.amul (M.amul W_h1 (M.astar W_h2)) (M.astar V_za2)) := by
            rw [hVz_L, M.aone_mul]; simp only [M.amul_assoc]
      _ = M.asmul α (M.amul (M.amul V_za1 W_u) (M.astar V_za2)) := by
            rw [hWrel, M.asmul_mul, M.amul_asmul, M.amul_assoc]
  have hprod_0 : M.amul M10 (M.astar M20) = M.asmul α Y := by
    simp only [M10, M20, Y, M.astar_mul, M.astar_star]
    calc M.amul (M.amul (M.amul V_a1 W_h1) (M.astar V_0))
                (M.amul V_0 (M.amul (M.astar W_h2) (M.astar V_a2)))
        = M.amul V_a1 (M.amul W_h1
            (M.amul (M.amul (M.astar V_0) V_0) (M.amul (M.astar W_h2) (M.astar V_a2)))) := by
            simp only [M.amul_assoc]
      _ = M.amul V_a1 (M.amul (M.amul W_h1 (M.astar W_h2)) (M.astar V_a2)) := by
            rw [hV0_L, M.aone_mul]; simp only [M.amul_assoc]
      _ = M.asmul α (M.amul (M.amul V_a1 W_u) (M.astar V_a2)) := by
            rw [hWrel, M.asmul_mul, M.amul_asmul, M.amul_assoc]
  have hfact : M.amul M1z (M.astar M2z) =
      M.amul (M.amul C1 (M.amul M10 (M.astar M20))) (M.astar C2) := by
    simp only [C1, C2, M.astar_mul, M.astar_star]
    calc M.amul M1z (M.astar M2z)
        = M.amul (M.amul M1z M.aone) (M.amul M.aone (M.astar M2z)) := by
            rw [M.amul_aone, M.aone_mul]
      _ = M.amul (M.amul M1z (M.amul (M.astar M10) M10))
                 (M.amul (M.amul (M.astar M20) M20) (M.astar M2z)) := by
            rw [hM10_L, hM20_L]
      _ = M.amul (M.amul (M.amul M1z (M.astar M10)) (M.amul M10 (M.astar M20)))
                 (M.amul M20 (M.astar M2z)) := by
            simp only [M.amul_assoc]
  have hid : X = M.amul (M.amul C1 Y) (M.astar C2) := by
    rw [hprod_z, hprod_0, M.amul_asmul, M.asmul_mul] at hfact
    have hc := congrArg (M.asmul (M.kstar α)) hfact
    rw [M.asmul_smul, M.asmul_smul, hα, M.asmul_one, M.asmul_one] at hc
    exact hc
  exact ⟨hid, thm_block_uniformity_biinvariant_iff M hG_dag hC_left hC_right hC1_G hC2_G hC1_L hC2_L hid⟩

end BlockUniformity

/-- Finite Abelian Group Difference-Set Covering (`|A| > |G| / 2 → A - A = G`):
    Used in `thm:block-uniformity` to write every `u ∈ V_m` as `u = h_2 - h_1` with `h_1, h_2 ∈ A_a`. -/
theorem finAbGroup_diff_covers_of_gt_half {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool)
    (hgt : N < 2 * countFin A) (u : Fin N) :
    ∃ h1 h2 : Fin N, A h1 = true ∧ A h2 = true ∧ G.gsub h2 h1 = u := by
  have hcomp : countFin (fun x => !A x) = N - countFin A := by
    have := countFin_add_not A; omega
  have hshift : countFin (fun x => !A (G.gadd x u)) = N - countFin A := by
    rw [countFin_bijection (fun x => G.gadd x u) (fun x => G.gadd x (G.gneg u))
          (fun x => by rw [G.add_assoc, G.add_right_neg, G.add_zero])
          (fun y => by rw [G.add_assoc, G.add_left_neg, G.add_zero])
          (fun y => !A y), hcomp]
  let B : Fin N → Bool := fun x => !A x || !A (G.gadd x u)
  have hBle : countFin B ≤ countFin (fun x => !A x) + countFin (fun x => !A (G.gadd x u)) :=
    countFin_or_le _ _
  have hAle : countFin A ≤ N := countFin_le A
  have hBlt : countFin B < N := by rw [hcomp, hshift] at hBle; omega
  have hpos : 0 < countFin (fun x => !B x) := by
    have := countFin_add_not B; omega
  obtain ⟨h1, hh1⟩ := exists_of_countFin_pos hpos
  have h1t : A h1 = true := by
    cases h : A h1
    · simp [B, h] at hh1
    · rfl
  have h2t : A (G.gadd h1 u) = true := by
    cases h : A (G.gadd h1 u)
    · simp [B, h] at hh1
    · rfl
  refine ⟨h1, G.gadd h1 u, h1t, h2t, ?_⟩
  simp only [FinAbGroup.gsub]
  rw [G.add_comm h1 u, G.add_assoc u h1 (G.gneg h1), G.add_right_neg, G.add_zero]

-- ============================================================================
-- SECTION 12: Z/4Z-LIFT WEIGHT DROP CORE ON F_2^k (LEMMA `lem:z4-weight`)
-- ============================================================================

section Z4LiftWeight

/-- Binary vector `z ∈ F_2^k`. -/
abbrev VecF2 (k : Nat) := Fin k → Bool

/-- Canonical `{0, 1} ⊂ Z` embedding of `Bool`. -/
def boolToInt (b : Bool) : Int := if b then 1 else 0

/-- Componentwise XOR on `F_2^k`. -/
def vecXor {k : Nat} (a b : VecF2 k) : VecF2 k := fun i => xor (a i) (b i)

/-- Single XOR discrete derivative `(Δ_u F)(z) := F(z ⊕ u) - F(z)` in `Z`. -/
def xorDeriv {k : Nat} (u : VecF2 k) (F : VecF2 k → Int) : VecF2 k → Int :=
  fun z => F (vecXor z u) - F z

/-- Iterated `n`-fold XOR discrete derivative `Δ_{u_0} ... Δ_{u_{n-1}} F`. -/
def xorDerivIter {k : Nat} : (n : Nat) → (Fin n → VecF2 k) → (VecF2 k → Int) → VecF2 k → Int
  | 0, _, F => F
  | n + 1, us, F =>
      xorDerivIter n (fun i => us i.castSucc) (xorDeriv (us (Fin.last n)) F)

/-- Multilinear monomial `∏_{i ∈ mask} z_i` in `{0, 1} ⊂ Z`. -/
def monomF2 : {k : Nat} → (Fin k → Bool) → VecF2 k → Int
  | 0, _, _ => 1
  | k + 1, mask, z =>
      (if mask (Fin.last k) then boolToInt (z (Fin.last k)) else 1) *
      monomF2 (fun i : Fin k => mask i.castSucc) (fun i : Fin k => z i.castSucc)

/-- Hamming weight `|mask|` of a monomial support mask. -/
def maskWeight : {k : Nat} → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, mask =>
      maskWeight (fun i : Fin k => mask i.castSucc) + (if mask (Fin.last k) then 1 else 0)

/-- `Z/4Z`-span of even monomials `2 * m` with `|mask| ≤ d`. -/
inductive Z4EvenSpan {k : Nat} (d : Nat) : (VecF2 k → Int) → Prop
  | evenMonom (mask : Fin k → Bool) (h : maskWeight mask ≤ d) :
      Z4EvenSpan d (fun z => 2 * monomF2 mask z)
  | add {F G : VecF2 k → Int} :
      Z4EvenSpan d F → Z4EvenSpan d G → Z4EvenSpan d (fun z => F z + G z)
  | smul (c : Int) {F : VecF2 k → Int} :
      Z4EvenSpan d F → Z4EvenSpan d (fun z => c * F z)
  | mod4_congr {F G : VecF2 k → Int} :
      (∀ z, F z % 4 = G z % 4) → Z4EvenSpan d F → Z4EvenSpan d G

/-- `Z/4Z`-weight space `W_W` (`lem:z4-weight`): `Z/4Z`-span of constants (weight 0),
    `2 * m` with `|I| ≤ W` (weight `|I|`), and `m` with `|I| + 1 ≤ W` (weight `|I| + 1`). -/
inductive Z4WeightSpan {k : Nat} (W : Nat) : (VecF2 k → Int) → Prop
  | const (c : Int) : Z4WeightSpan W (fun _ => c)
  | evenMonom (mask : Fin k → Bool) (h : maskWeight mask ≤ W) :
      Z4WeightSpan W (fun z => 2 * monomF2 mask z)
  | oddMonom (mask : Fin k → Bool) (h : maskWeight mask + 1 ≤ W) :
      Z4WeightSpan W (fun z => monomF2 mask z)
  | add {F G : VecF2 k → Int} :
      Z4WeightSpan W F → Z4WeightSpan W G → Z4WeightSpan W (fun z => F z + G z)
  | smul (c : Int) {F : VecF2 k → Int} :
      Z4WeightSpan W F → Z4WeightSpan W (fun z => c * F z)
  | mod4_congr {F G : VecF2 k → Int} :
      (∀ z, F z % 4 = G z % 4) → Z4WeightSpan W F → Z4WeightSpan W G

/-- Elementary mod-4 square identity: `(a + b)^2 ≡ a^2 + b^2 + 2ab (mod 4)` for all `a, b ∈ Z`. -/
theorem lem_z4_square_mod4 (a b : Int) :
    ((a + b) ^ 2) % 4 = (a ^ 2 + b ^ 2 + 2 * a * b) % 4 := by
  have h : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b := by grind
  rw [h]

/-- Exact mod-4 doubled-XOR identity: `2(f_1 ⊕ f_2) ≡ 2 f_1 + 2 f_2 (mod 4)`. -/
theorem lem_z4_two_xor_mod4 (b1 b2 : Bool) :
    (2 * boolToInt (xor b1 b2)) % 4 = (2 * boolToInt b1 + 2 * boolToInt b2) % 4 := by
  cases b1 <;> cases b2 <;> decide

/-- Exact mod-2-to-mod-4 binomial lift identity (`lem:z4-weight`(2) core):
    For every integer `S ∈ Z`, `(S mod 2) ≡ S - 2 * C(S, 2) (mod 4)`. -/
theorem lem_z4_mod2_lift_binom (S : Int) :
    (S % 2) % 4 = (S - 2 * (S * (S - 1) / 2)) % 4 := by
  let q := S / 4
  let r := S % 4
  have h4 : S = 4 * q + r := by omega
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with hr | hr | hr | hr
  · have hS : S = 4 * q := by omega
    rw [hS]
    have hmul : 4 * q * (4 * q - 1) = 2 * (2 * (q * (4 * q - 1))) := by grind
    rw [hmul, Int.mul_ediv_cancel_left _ (by decide)]
    omega
  · have hS : S = 4 * q + 1 := by omega
    rw [hS]
    have hmul : (4 * q + 1) * (4 * q + 1 - 1) = 2 * (2 * ((4 * q + 1) * q)) := by grind
    rw [hmul, Int.mul_ediv_cancel_left _ (by decide)]
    omega
  · have hS : S = 4 * q + 2 := by omega
    rw [hS]
    have hmul : (4 * q + 2) * (4 * q + 2 - 1) = 2 * ((2 * q + 1) * (4 * q + 1)) := by grind
    rw [hmul, Int.mul_ediv_cancel_left _ (by decide)]
    have hbin : (2 * q + 1) * (4 * q + 1) = 2 * (4 * q * q + 3 * q) + 1 := by grind
    rw [hbin]
    omega
  · have hS : S = 4 * q + 3 := by omega
    rw [hS]
    have hmul : (4 * q + 3) * (4 * q + 3 - 1) = 2 * ((4 * q + 3) * (2 * q + 1)) := by grind
    rw [hmul, Int.mul_ediv_cancel_left _ (by decide)]
    have hbin : (4 * q + 3) * (2 * q + 1) = 2 * (4 * q * q + 5 * q + 1) + 1 := by grind
    rw [hbin]
    omega

private theorem xorDerivIter_congr {k : Nat} (n : Nat) (us : Fin n → VecF2 k)
    {F G : VecF2 k → Int} (h : ∀ z, F z = G z) (z : VecF2 k) :
    xorDerivIter n us F z = xorDerivIter n us G z := by
  induction n generalizing F G with
  | zero => exact h z
  | succ n ih =>
    simp only [xorDerivIter]
    exact ih (fun i => us i.castSucc) (fun x => by simp only [xorDeriv]; rw [h, h])

/-- Exact `2`-scaling of iterated XOR discrete derivatives (exact in `Z`, hence mod `4`):
    `Δ_{u_0} ... Δ_{u_{n-1}} (2g) = 2 · Δ_{u_0} ... Δ_{u_{n-1}} g`. -/
theorem lem_z4_deriv_two_mul {k : Nat} (n : Nat) (us : Fin n → VecF2 k)
    (g : VecF2 k → Int) (z : VecF2 k) :
    xorDerivIter n us (fun x => 2 * g x) z = 2 * xorDerivIter n us g z := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    simp only [xorDerivIter]
    rw [xorDerivIter_congr n (fun i => us i.castSucc)
          (fun x => by simp only [xorDeriv]; exact (Int.mul_sub 2 _ _).symm)]
    exact ih (fun i => us i.castSucc) (xorDeriv (us (Fin.last n)) g)

private def maskSnoc {k : Nat} (mask : Fin k → Bool) (b : Bool) : Fin (k + 1) → Bool :=
  fun i => if h : i.val < k then mask ⟨i.val, h⟩ else b

private theorem maskSnoc_castSucc {k : Nat} (mask : Fin k → Bool) (b : Bool) (i : Fin k) :
    maskSnoc mask b i.castSucc = mask i := by
  simp only [maskSnoc, Fin.val_castSucc, i.isLt, ↓reduceDIte]

private theorem maskSnoc_last {k : Nat} (mask : Fin k → Bool) (b : Bool) :
    maskSnoc mask b (Fin.last k) = b := by
  have h : ¬ ((Fin.last k).val < k) := by simp
  simp only [maskSnoc, h, ↓reduceDIte]

private theorem monomF2_congr {k : Nat} {m1 m2 : Fin k → Bool}
    (hm : ∀ i, m1 i = m2 i) (z : VecF2 k) :
    monomF2 m1 z = monomF2 m2 z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [monomF2, hm (Fin.last k)]
    rw [ih (fun i => hm i.castSucc)]

private theorem maskWeight_congr {k : Nat} {m1 m2 : Fin k → Bool}
    (hm : ∀ i, m1 i = m2 i) :
    maskWeight m1 = maskWeight m2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [maskWeight, hm (Fin.last k), ih (fun i => hm i.castSucc)]

private theorem maskWeight_snoc {k : Nat} (mask : Fin k → Bool) (b : Bool) :
    maskWeight (maskSnoc mask b) = maskWeight mask + (if b then 1 else 0) := by
  simp only [maskWeight, maskSnoc_last]
  rw [maskWeight_congr (fun i => maskSnoc_castSucc mask b i)]

private theorem monomF2_snoc_false {k : Nat} (mask : Fin k → Bool) (z : VecF2 (k + 1)) :
    monomF2 (maskSnoc mask false) z = monomF2 mask (fun i => z i.castSucc) := by
  simp only [monomF2, maskSnoc_last, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
  exact monomF2_congr (fun i => maskSnoc_castSucc mask false i) _

private theorem monomF2_snoc_true {k : Nat} (mask : Fin k → Bool) (z : VecF2 (k + 1)) :
    monomF2 (maskSnoc mask true) z =
      boolToInt (z (Fin.last k)) * monomF2 mask (fun i => z i.castSucc) := by
  simp only [monomF2, maskSnoc_last, ↓reduceIte]
  rw [monomF2_congr (fun i => maskSnoc_castSucc mask true i)]

private theorem monomF2_eq_one_of_weight_zero {k : Nat} (mask : Fin k → Bool)
    (hw : maskWeight mask = 0) (z : VecF2 k) : monomF2 mask z = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [maskWeight] at hw
    cases hlast : mask (Fin.last k)
    · simp only [monomF2, hlast, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
      exact ih (fun i => mask i.castSucc) (by simp [hlast] at hw; omega) (fun i => z i.castSucc)
    · simp [hlast] at hw

private theorem maskWeight_all_false (k : Nat) :
    maskWeight (fun _ : Fin k => false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [maskWeight, ih]

private theorem Z4EvenSpan_mono {k d1 d2 : Nat} (hle : d1 ≤ d2) {F : VecF2 k → Int}
    (h : Z4EvenSpan d1 F) : Z4EvenSpan d2 F := by
  induction h with
  | evenMonom mask hm => exact Z4EvenSpan.evenMonom mask (Nat.le_trans hm hle)
  | add _ _ ih1 ih2 => exact Z4EvenSpan.add ih1 ih2
  | smul c _ ih => exact Z4EvenSpan.smul c ih
  | mod4_congr heq _ ih => exact Z4EvenSpan.mod4_congr heq ih

private theorem Z4WeightSpan_mono {k W1 W2 : Nat} (hle : W1 ≤ W2) {F : VecF2 k → Int}
    (h : Z4WeightSpan W1 F) : Z4WeightSpan W2 F := by
  induction h with
  | const c => exact Z4WeightSpan.const c
  | evenMonom mask hm => exact Z4WeightSpan.evenMonom mask (Nat.le_trans hm hle)
  | oddMonom mask hm => exact Z4WeightSpan.oddMonom mask (Nat.le_trans hm hle)
  | add _ _ ih1 ih2 => exact Z4WeightSpan.add ih1 ih2
  | smul c _ ih => exact Z4WeightSpan.smul c ih
  | mod4_congr heq _ ih => exact Z4WeightSpan.mod4_congr heq ih

private theorem Z4EvenSpan_toWeight {k d : Nat} {F : VecF2 k → Int}
    (h : Z4EvenSpan d F) : Z4WeightSpan d F := by
  induction h with
  | evenMonom mask hm => exact Z4WeightSpan.evenMonom mask hm
  | add _ _ ih1 ih2 => exact Z4WeightSpan.add ih1 ih2
  | smul c _ ih => exact Z4WeightSpan.smul c ih
  | mod4_congr heq _ ih => exact Z4WeightSpan.mod4_congr heq ih

private theorem Z4EvenSpan_lift {k d : Nat} {F : VecF2 k → Int} (h : Z4EvenSpan d F) :
    Z4EvenSpan d (fun z : VecF2 (k + 1) => F (fun i => z i.castSucc)) := by
  induction h with
  | evenMonom mask hm =>
    apply Z4EvenSpan.mod4_congr (F := fun z : VecF2 (k + 1) => 2 * monomF2 (maskSnoc mask false) z)
    · intro z; rw [monomF2_snoc_false]
    · apply Z4EvenSpan.evenMonom
      rw [maskWeight_snoc]; simp [hm]
  | add _ _ ih1 ih2 => exact Z4EvenSpan.add ih1 ih2
  | smul c _ ih => exact Z4EvenSpan.smul c ih
  | mod4_congr heq _ ih => exact Z4EvenSpan.mod4_congr (fun z => heq (fun i => z i.castSucc)) ih

private theorem Z4EvenSpan_mulLast {k d : Nat} {F : VecF2 k → Int} (h : Z4EvenSpan d F) :
    Z4EvenSpan (d + 1) (fun z : VecF2 (k + 1) => boolToInt (z (Fin.last k)) * F (fun i => z i.castSucc)) := by
  induction h with
  | evenMonom mask hm =>
    apply Z4EvenSpan.mod4_congr (F := fun z : VecF2 (k + 1) => 2 * monomF2 (maskSnoc mask true) z)
    · intro z; rw [monomF2_snoc_true]; grind
    · apply Z4EvenSpan.evenMonom
      rw [maskWeight_snoc]; simp; omega
  | @add F1 G1 _ _ ih1 ih2 =>
    apply Z4EvenSpan.mod4_congr (F := fun z =>
      boolToInt (z (Fin.last k)) * F1 (fun i => z i.castSucc) +
      boolToInt (z (Fin.last k)) * G1 (fun i => z i.castSucc))
    · intro z; rw [← Int.mul_add]
    · exact Z4EvenSpan.add ih1 ih2
  | @smul c F1 _ ih =>
    apply Z4EvenSpan.mod4_congr (F := fun z => c * (boolToInt (z (Fin.last k)) * F1 (fun i => z i.castSucc)))
    · intro z
      have h1 : c * (boolToInt (z (Fin.last k)) * F1 (fun i => z i.castSucc)) =
                boolToInt (z (Fin.last k)) * (c * F1 (fun i => z i.castSucc)) := by grind
      rw [h1]
    · exact Z4EvenSpan.smul c ih
  | mod4_congr heq _ ih =>
    apply Z4EvenSpan.mod4_congr _ ih
    intro z
    have h1 := heq (fun i => z i.castSucc)
    cases z (Fin.last k) <;> simp [boolToInt, h1]

private theorem Z4WeightSpan_lift {k W : Nat} {F : VecF2 k → Int} (h : Z4WeightSpan W F) :
    Z4WeightSpan W (fun z : VecF2 (k + 1) => F (fun i => z i.castSucc)) := by
  induction h with
  | const c => exact Z4WeightSpan.const c
  | evenMonom mask hm =>
    apply Z4WeightSpan.mod4_congr (F := fun z : VecF2 (k + 1) => 2 * monomF2 (maskSnoc mask false) z)
    · intro z; rw [monomF2_snoc_false]
    · apply Z4WeightSpan.evenMonom
      rw [maskWeight_snoc]; simp [hm]
  | oddMonom mask hm =>
    apply Z4WeightSpan.mod4_congr (F := fun z : VecF2 (k + 1) => monomF2 (maskSnoc mask false) z)
    · intro z; rw [monomF2_snoc_false]
    · apply Z4WeightSpan.oddMonom
      rw [maskWeight_snoc]; simp [hm]
  | add _ _ ih1 ih2 => exact Z4WeightSpan.add ih1 ih2
  | smul c _ ih => exact Z4WeightSpan.smul c ih
  | mod4_congr heq _ ih => exact Z4WeightSpan.mod4_congr (fun z => heq (fun i => z i.castSucc)) ih

private theorem Z4WeightSpan_mulLast {k W : Nat} (hW : 1 ≤ W) {F : VecF2 k → Int}
    (h : Z4WeightSpan W F) :
    Z4WeightSpan (W + 1) (fun z : VecF2 (k + 1) => boolToInt (z (Fin.last k)) * F (fun i => z i.castSucc)) := by
  induction h with
  | const c =>
    let m1 : Fin (k + 1) → Bool := maskSnoc (fun _ => false) true
    apply Z4WeightSpan.mod4_congr (F := fun z => c * monomF2 m1 z)
    · intro z
      simp only [m1, monomF2_snoc_true]
      rw [monomF2_eq_one_of_weight_zero (fun _ => false) (maskWeight_all_false k)]
      grind
    · apply Z4WeightSpan.smul c
      apply Z4WeightSpan.oddMonom m1
      simp only [m1, maskWeight_snoc, maskWeight_all_false, ↓reduceIte]
      omega
  | evenMonom mask hm =>
    apply Z4WeightSpan.mod4_congr (F := fun z : VecF2 (k + 1) => 2 * monomF2 (maskSnoc mask true) z)
    · intro z; rw [monomF2_snoc_true]; grind
    · apply Z4WeightSpan.evenMonom
      rw [maskWeight_snoc]; simp; omega
  | oddMonom mask hm =>
    apply Z4WeightSpan.mod4_congr (F := fun z : VecF2 (k + 1) => monomF2 (maskSnoc mask true) z)
    · intro z; rw [monomF2_snoc_true]
    · apply Z4WeightSpan.oddMonom
      rw [maskWeight_snoc]; simp; omega
  | @add F1 G1 _ _ ih1 ih2 =>
    apply Z4WeightSpan.mod4_congr (F := fun z =>
      boolToInt (z (Fin.last k)) * F1 (fun i => z i.castSucc) +
      boolToInt (z (Fin.last k)) * G1 (fun i => z i.castSucc))
    · intro z; rw [← Int.mul_add]
    · exact Z4WeightSpan.add ih1 ih2
  | @smul c F1 _ ih =>
    apply Z4WeightSpan.mod4_congr (F := fun z => c * (boolToInt (z (Fin.last k)) * F1 (fun i => z i.castSucc)))
    · intro z
      have h1 : c * (boolToInt (z (Fin.last k)) * F1 (fun i => z i.castSucc)) =
                boolToInt (z (Fin.last k)) * (c * F1 (fun i => z i.castSucc)) := by grind
      rw [h1]
    · exact Z4WeightSpan.smul c ih
  | mod4_congr heq _ ih =>
    apply Z4WeightSpan.mod4_congr _ ih
    intro z
    have h1 := heq (fun i => z i.castSucc)
    cases z (Fin.last k) <;> simp [boolToInt, h1]

private theorem xorDeriv_evenMonom_drop {k : Nat} (mask : Fin k → Bool) (u : VecF2 k)
    (d : Nat) (hw : maskWeight mask = d + 1) :
    Z4EvenSpan d (xorDeriv u (fun x => 2 * monomF2 mask x)) := by
  induction k generalizing d with
  | zero => simp [maskWeight] at hw
  | succ k ih =>
    let mask_lo : Fin k → Bool := fun i => mask i.castSucc
    let u_lo : VecF2 k := fun i => u i.castSucc
    cases hlast : mask (Fin.last k)
    · have hw_lo : maskWeight mask_lo = d + 1 := by
        simp only [maskWeight, hlast, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hw
        exact hw
      have hih := ih mask_lo u_lo d hw_lo
      apply Z4EvenSpan.mod4_congr _ (Z4EvenSpan_lift hih)
      intro z
      simp only [xorDeriv, monomF2, hlast, Bool.false_eq_true, ↓reduceIte, Int.one_mul, vecXor,
                 mask_lo, u_lo]
      rfl
    · have hw_lo : maskWeight mask_lo = d := by
        simp only [maskWeight, hlast, ↓reduceIte] at hw
        exact Nat.succ.inj hw
      cases d with
      | zero =>
        cases hul : u (Fin.last k)
        · apply Z4EvenSpan.mod4_congr (F := fun z => 0 * (2 * monomF2 (fun _ => false) z))
          · intro z
            simp only [xorDeriv, monomF2, hlast, ↓reduceIte, vecXor, hul, Bool.xor_false]
            rw [monomF2_eq_one_of_weight_zero mask_lo hw_lo,
                monomF2_eq_one_of_weight_zero mask_lo hw_lo]
            omega
          · exact Z4EvenSpan.smul 0 (Z4EvenSpan.evenMonom (fun _ => false) (by rw [maskWeight_all_false]; exact Nat.le_refl 0))
        · apply Z4EvenSpan.mod4_congr (F := fun z => 2 * monomF2 (fun _ => false) z)
          · intro z
            rw [monomF2_eq_one_of_weight_zero (fun _ => false) (maskWeight_all_false (k + 1))]
            simp only [xorDeriv, monomF2, hlast, ↓reduceIte, vecXor, hul, Bool.xor_true]
            rw [monomF2_eq_one_of_weight_zero mask_lo hw_lo,
                monomF2_eq_one_of_weight_zero mask_lo hw_lo]
            cases z (Fin.last k) <;> decide
          · exact Z4EvenSpan.evenMonom (fun _ => false) (by rw [maskWeight_all_false]; exact Nat.le_refl 0)
      | succ d' =>
        have hih := ih mask_lo u_lo d' hw_lo
        cases hul : u (Fin.last k)
        · apply Z4EvenSpan.mod4_congr _ (Z4EvenSpan_mulLast hih)
          intro z
          simp only [xorDeriv, monomF2, hlast, ↓reduceIte, mask_lo, u_lo]
          unfold vecXor
          simp only [hul, Bool.xor_false]
          have h1 : boolToInt (z (Fin.last k)) *
                (2 * monomF2 (fun i => mask i.castSucc) (fun i => xor (z i.castSucc) (u i.castSucc)) -
                 2 * monomF2 (fun i => mask i.castSucc) (fun i => z i.castSucc)) =
              2 * (boolToInt (z (Fin.last k)) *
                monomF2 (fun i => mask i.castSucc) (fun i => xor (z i.castSucc) (u i.castSucc))) -
              2 * (boolToInt (z (Fin.last k)) *
                monomF2 (fun i => mask i.castSucc) (fun i => z i.castSucc)) := by grind
          rw [h1]
        · have h1 : Z4EvenSpan (d' + 1) (fun z : VecF2 (k + 1) => 2 * monomF2 mask_lo (fun i => z i.castSucc)) :=
            Z4EvenSpan_lift (Z4EvenSpan.evenMonom mask_lo (by omega))
          have h2 : Z4EvenSpan (d' + 1) (fun z : VecF2 (k + 1) =>
              xorDeriv u_lo (fun x => 2 * monomF2 mask_lo x) (fun i => z i.castSucc)) :=
            Z4EvenSpan_mono (Nat.le_succ d') (Z4EvenSpan_lift hih)
          have h3 : Z4EvenSpan (d' + 1) (fun z : VecF2 (k + 1) =>
              (-1 : Int) * (boolToInt (z (Fin.last k)) *
                xorDeriv u_lo (fun x => 2 * monomF2 mask_lo x) (fun i => z i.castSucc))) :=
            Z4EvenSpan.smul (-1) (Z4EvenSpan_mulLast hih)
          apply Z4EvenSpan.mod4_congr _ (Z4EvenSpan.add (Z4EvenSpan.add h1 h2) h3)
          intro z
          simp only [xorDeriv, monomF2, hlast, ↓reduceIte, mask_lo, u_lo]
          unfold vecXor
          simp only [hul, Bool.xor_true]
          cases z (Fin.last k) <;>
            simp only [boolToInt, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                       Int.zero_mul, Int.one_mul, Int.mul_zero] <;> omega

private theorem xorDeriv_oddMonom_drop {k : Nat} (mask : Fin k → Bool) (u : VecF2 k)
    (hw : 1 ≤ maskWeight mask) :
    Z4WeightSpan (maskWeight mask) (xorDeriv u (fun x => monomF2 mask x)) := by
  induction k with
  | zero => simp [maskWeight] at hw
  | succ k ih =>
    let mask_lo : Fin k → Bool := fun i => mask i.castSucc
    let u_lo : VecF2 k := fun i => u i.castSucc
    cases hlast : mask (Fin.last k)
    · have hw_eq : maskWeight mask = maskWeight mask_lo := by
        simp [maskWeight, hlast, mask_lo]
      have hih := ih mask_lo u_lo (by omega)
      rw [hw_eq]
      apply Z4WeightSpan.mod4_congr _ (Z4WeightSpan_lift hih)
      intro z
      simp only [xorDeriv, monomF2, hlast, Bool.false_eq_true, ↓reduceIte, Int.one_mul, vecXor,
                 mask_lo, u_lo]
      rfl
    · have hw_eq : maskWeight mask = maskWeight mask_lo + 1 := by
        simp [maskWeight, hlast, mask_lo]
      by_cases hw0 : maskWeight mask_lo = 0
      · cases hul : u (Fin.last k)
        · apply Z4WeightSpan.mod4_congr (F := fun _ => 0)
          · intro z
            simp only [xorDeriv, monomF2, hlast, ↓reduceIte, vecXor, hul, Bool.xor_false]
            rw [monomF2_eq_one_of_weight_zero mask_lo hw0,
                monomF2_eq_one_of_weight_zero mask_lo hw0]
            omega
          · exact Z4WeightSpan.const 0
        · apply Z4WeightSpan.mod4_congr (F := fun z => (1 : Int) + (-1 : Int) * (2 * monomF2 mask z))
          · intro z
            simp only [xorDeriv, monomF2, hlast, ↓reduceIte, vecXor, hul, Bool.xor_true]
            rw [monomF2_eq_one_of_weight_zero mask_lo hw0,
                monomF2_eq_one_of_weight_zero mask_lo hw0]
            cases z (Fin.last k) <;> simp [boolToInt]
          · exact Z4WeightSpan.add (Z4WeightSpan.const 1)
              (Z4WeightSpan.smul (-1) (Z4WeightSpan.evenMonom mask (Nat.le_refl _)))
      · have hw_pos : 1 ≤ maskWeight mask_lo := by omega
        have hih := ih mask_lo u_lo hw_pos
        rw [hw_eq]
        cases hul : u (Fin.last k)
        · apply Z4WeightSpan.mod4_congr _ (Z4WeightSpan_mulLast hw_pos hih)
          intro z
          simp only [xorDeriv, monomF2, hlast, ↓reduceIte, mask_lo, u_lo]
          unfold vecXor
          simp only [hul, Bool.xor_false]
          rw [Int.mul_sub]
        · have h1 : Z4WeightSpan (maskWeight mask_lo + 1) (fun z : VecF2 (k + 1) =>
              (-1 : Int) * (2 * monomF2 mask z)) :=
            Z4WeightSpan.smul (-1) (Z4WeightSpan.evenMonom mask (by omega))
          have h2 : Z4WeightSpan (maskWeight mask_lo + 1) (fun z : VecF2 (k + 1) =>
              monomF2 mask_lo (fun i => z i.castSucc)) :=
            Z4WeightSpan_lift (Z4WeightSpan.oddMonom mask_lo (Nat.le_refl _))
          have h3 : Z4WeightSpan (maskWeight mask_lo + 1) (fun z : VecF2 (k + 1) =>
              xorDeriv u_lo (fun x => monomF2 mask_lo x) (fun i => z i.castSucc)) :=
            Z4WeightSpan_mono (Nat.le_succ _) (Z4WeightSpan_lift hih)
          have h4 : Z4WeightSpan (maskWeight mask_lo + 1) (fun z : VecF2 (k + 1) =>
              (-1 : Int) * (boolToInt (z (Fin.last k)) *
                xorDeriv u_lo (fun x => monomF2 mask_lo x) (fun i => z i.castSucc))) :=
            Z4WeightSpan.smul (-1) (Z4WeightSpan_mulLast hw_pos hih)
          apply Z4WeightSpan.mod4_congr _ (Z4WeightSpan.add (Z4WeightSpan.add (Z4WeightSpan.add h1 h2) h3) h4)
          intro z
          simp only [xorDeriv, monomF2, hlast, ↓reduceIte, mask_lo, u_lo]
          unfold vecXor
          simp only [hul, Bool.xor_true]
          cases z (Fin.last k) <;>
            simp only [boolToInt, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                       Int.zero_mul, Int.one_mul, Int.mul_zero] <;> omega

/-- `lem:z4-weight`(1) Step Lemma (Exact Weight Drop Under XOR Discrete Derivatives):
    For every `k, W`, `u ∈ F_2^k`, and `F : F_2^k → Z`:
    - `F ∈ W_0  →  Δ_u F ≡ 0 (mod 4)`;
    - `F ∈ W_{W+1}  →  Δ_u F ∈ W_W`. -/
theorem lem_z4_weight_deriv_drop {k : Nat} (u : VecF2 k) :
    (∀ F, Z4WeightSpan 0 F → ∀ z, xorDeriv u F z % 4 = 0) ∧
    (∀ W F, Z4WeightSpan (W + 1) F → Z4WeightSpan W (xorDeriv u F)) := by
  constructor
  · intro F hF
    induction hF with
    | const c => intro z; simp [xorDeriv]
    | evenMonom mask hm =>
      have hw0 : maskWeight mask = 0 := Nat.eq_zero_of_le_zero hm
      intro z
      simp only [xorDeriv, monomF2_eq_one_of_weight_zero mask hw0]
      decide
    | oddMonom _ hm => omega
    | add _ _ ih1 ih2 =>
      intro z
      have h1 := ih1 z
      have h2 := ih2 z
      simp only [xorDeriv] at h1 h2 ⊢
      omega
    | @smul c F1 _ ih =>
      intro z
      have h1 := ih z
      simp only [xorDeriv] at h1 ⊢
      rw [← Int.mul_sub, Int.mul_emod, h1, Int.mul_zero, Int.zero_emod]
    | mod4_congr hcong _ ih =>
      intro z
      have h1 := ih z
      have ha := hcong (vecXor z u)
      have hb := hcong z
      simp only [xorDeriv] at h1 ⊢
      omega
  · intro W F hF
    induction hF with
    | const c =>
      apply Z4WeightSpan.mod4_congr (F := fun _ => 0)
      · intro z; simp [xorDeriv]
      · exact Z4WeightSpan.const 0
    | evenMonom mask hm =>
      cases hw : maskWeight mask with
      | zero =>
        apply Z4WeightSpan.mod4_congr (F := fun _ => 0)
        · intro z; simp [xorDeriv, monomF2_eq_one_of_weight_zero mask hw]
        · exact Z4WeightSpan.const 0
      | succ d =>
        exact Z4WeightSpan_mono (by omega)
          (Z4EvenSpan_toWeight (xorDeriv_evenMonom_drop mask u d hw))
    | oddMonom mask hm =>
      by_cases hw0 : maskWeight mask = 0
      · apply Z4WeightSpan.mod4_congr (F := fun _ => 0)
        · intro z; simp [xorDeriv, monomF2_eq_one_of_weight_zero mask hw0]
        · exact Z4WeightSpan.const 0
      · exact Z4WeightSpan_mono (by omega)
          (xorDeriv_oddMonom_drop mask u (by omega))
    | @add F1 G1 _ _ ih1 ih2 =>
      apply Z4WeightSpan.mod4_congr (F := fun z => xorDeriv u F1 z + xorDeriv u G1 z)
      · intro z; simp only [xorDeriv]; omega
      · exact Z4WeightSpan.add ih1 ih2
    | @smul c F1 _ ih =>
      apply Z4WeightSpan.mod4_congr (F := fun z => c * xorDeriv u F1 z)
      · intro z; simp only [xorDeriv]; rw [Int.mul_sub]
      · exact Z4WeightSpan.smul c ih
    | mod4_congr hcong _ ih =>
      apply Z4WeightSpan.mod4_congr _ ih
      intro z
      have ha := hcong (vecXor z u)
      have hb := hcong z
      simp only [xorDeriv]
      omega

/-- `lem:z4-weight`(1) Annihilation Theorem:
    Every `F ∈ W_W` on `F_2^k` is annihilated by ALL `(W + 1)`-fold XOR discrete derivatives mod 4:
      `Δ_{u_0} ... Δ_{u_W} F ≡ 0 (mod 4)`. -/
theorem lem_z4_weight_annihilated {k : Nat} (W : Nat) (F : VecF2 k → Int)
    (hF : Z4WeightSpan W F) (us : Fin (W + 1) → VecF2 k) (z : VecF2 k) :
    xorDerivIter (W + 1) us F z % 4 = 0 := by
  induction W generalizing F with
  | zero =>
    simp only [xorDerivIter]
    exact (lem_z4_weight_deriv_drop (us (Fin.last 0))).1 F hF z
  | succ W ih =>
    simp only [xorDerivIter]
    exact ih (xorDeriv (us (Fin.last (W + 1))) F)
      ((lem_z4_weight_deriv_drop (us (Fin.last (W + 1)))).2 W F hF)
      (fun i => us i.castSucc)

/-- `lem:z4-weight`(3) Mod-2 Degree Bound via `Z/4Z`-Lift:
    If `2g ∈ W_W` in `Z/4Z`, then every `(W + 1)`-fold XOR discrete derivative of `g` vanishes
    mod 2 (`deg_{F_2}(g) ≤ W`). -/
theorem lem_z4_two_mul_degree_bound {k : Nat} (W : Nat) (g : VecF2 k → Int)
    (hg : Z4WeightSpan W (fun x => 2 * g x)) (us : Fin (W + 1) → VecF2 k) (z : VecF2 k) :
    xorDerivIter (W + 1) us g z % 2 = 0 := by
  have h4 := lem_z4_weight_annihilated W (fun x => 2 * g x) hg us z
  rw [lem_z4_deriv_two_mul] at h4
  omega

end Z4LiftWeight

-- ============================================================================
-- SECTION 13: EXTERIOR-BRACE FACTORIAL VANISHING (`Pi_m ∈ C^(p+1)_p(2^m - 1)`)
-- ============================================================================

/-- Standard factorial `n!` on `Nat`. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

private theorem natFact_dvd_of_le {p n : Nat} (hp : 1 ≤ p) (hle : p ≤ n) : p ∣ natFact n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases heq : p = k + 1
    · subst heq
      exact ⟨natFact k, rfl⟩
    · obtain ⟨q, hq⟩ := ih (by omega)
      refine ⟨(k + 1) * q, ?_⟩
      simp only [natFact, hq]
      rw [← Nat.mul_assoc, Nat.mul_comm (k + 1) p, Nat.mul_assoc]

/-- Exterior-Brace Factorial Vanishing (ALL `p >= 1`, ALL `d >= p + 1`):
    `p ∣ (d - 1)!` and `(d - 1)! ≡ 0 (mod p)`, cutting off the partition-lattice Mobius inverse
    of `Pi_m ∈ C^(p+1)_p(2^m - 1)` uniformly at `deg(f) = min(m, p) ≤ p` while `deg(v) = m → ∞`! -/
theorem exterior_brace_factorial_vanishing (p d : Nat) (hp : 1 ≤ p) (hd : p + 1 ≤ d) :
    p ∣ natFact (d - 1) ∧ natFact (d - 1) % p = 0 := by
  have hdvd : p ∣ natFact (d - 1) := natFact_dvd_of_le hp (by omega)
  exact ⟨hdvd, Nat.mod_eq_zero_of_dvd hdvd⟩

/-- Signed Partition-Lattice Mobius Coefficient Vanishing over `Z`:
    For all `p >= 1` and `d >= p + 1`, `p ∣ (-1)^(d-1) * (d-1)!` in `Z`. -/
theorem exterior_brace_mobius_coeff_vanishing_int (p d : Nat) (hp : 1 ≤ p) (hd : p + 1 ≤ d) :
    (p : Int) ∣ ((-1 : Int) ^ (d - 1) * (natFact (d - 1) : Int)) := by
  obtain ⟨q, hq⟩ := (exterior_brace_factorial_vanishing p d hp hd).1
  refine ⟨(-1 : Int) ^ (d - 1) * (q : Int), ?_⟩
  have hqi : (natFact (d - 1) : Int) = (p : Int) * (q : Int) := by
    rw [hq]; exact Int.natCast_mul p q
  rw [hqi]
  grind

/-- Exact Prime Cutoff Equivalence for Exterior-Brace Mobius Coefficients:
    For every prime `p` (`p >= 2` with Euclid's lemma) and every `d >= 1`,
      `p ∣ (d - 1)!  ↔  d ≥ p + 1`,
    so `deg_{F_p}(f_m) = min(m, p)` is exact! -/
theorem exterior_brace_prime_cutoff_iff (p d : Nat)
    (hp_ge2 : 2 ≤ p)
    (hp_prime : ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b)
    (hd_pos : 1 ≤ d) :
    p ∣ natFact (d - 1) ↔ p + 1 ≤ d := by
  have hnot_dvd : ∀ k : Nat, k < p → ¬ (p ∣ natFact k) := by
    intro k
    induction k with
    | zero =>
      intro _ hdvd
      have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hdvd
      omega
    | succ k' ih =>
      intro hlt hdvd
      simp only [natFact] at hdvd
      rcases hp_prime (k' + 1) (natFact k') hdvd with h1 | h2
      · have hle : p ≤ k' + 1 := Nat.le_of_dvd (by omega) h1
        omega
      · exact ih (by omega) h2
  constructor
  · intro hdvd
    by_cases hge : p + 1 ≤ d
    · exact hge
    · exfalso
      exact hnot_dvd (d - 1) (by omega) hdvd
  · intro hge
    exact (exterior_brace_factorial_vanishing p d (by omega) hge).1

-- ============================================================================
-- SECTION 14: Z/9Z CUBE-CARRY CORE (`LEMMA A.4`, p = 3)
-- ============================================================================

/-- Canonical odd lift `t_3 : F_3 -> {-1, 0, 1} ⊂ Z` used in Lemma A.4. -/
def oddLift3 (S : Int) : Int :=
  if S % 3 = 0 then 0 else if S % 3 = 1 then 1 else -1

/-- Lemma A.4 Exact `Z/9Z` Cube-Carry Core:
    For ALL `c, k ∈ Z`,
      `(c + 3k)^3 - (c + 3k) ≡ (c^3 - c) - 3k (mod 9)`
    with exact `9`-divisibility witness `c^2 k + 3 c k^2 + 3 k^3`. -/
theorem lemmaA4_z9_cube_carry (c k : Int) :
    ((c + 3 * k) ^ 3 - (c + 3 * k)) % 9 = (c ^ 3 - c - 3 * k) % 9 ∧
    (9 : Int) ∣ (((c + 3 * k) ^ 3 - (c + 3 * k)) - (c ^ 3 - c - 3 * k)) := by
  have hdiff : ((c + 3 * k) ^ 3 - (c + 3 * k)) - (c ^ 3 - c - 3 * k) =
      9 * (c ^ 2 * k + 3 * c * k ^ 2 + 3 * k ^ 3) := by grind
  have heq : (c + 3 * k) ^ 3 - (c + 3 * k) =
      (c ^ 3 - c - 3 * k) + 9 * (c ^ 2 * k + 3 * c * k ^ 2 + 3 * k ^ 3) := by grind
  constructor
  · rw [heq, Int.add_mul_emod_self_left]
  · exact ⟨c ^ 2 * k + 3 * c * k ^ 2 + 3 * k ^ 3, hdiff⟩

/-- Lemma A.4 Exact `Z/9Z` Cube Invariance and Odd-Lift Congruence:
    For ALL `c, k, S ∈ Z`,
      `(c + 3k)^3 ≡ c^3 (mod 9)`  and  `S^3 ≡ t_3(S mod 3) (mod 9)`. -/
theorem lemmaA4_z9_cube_invariance_and_oddLift3 (c k S : Int) :
    ((c + 3 * k) ^ 3) % 9 = (c ^ 3) % 9 ∧
    (S ^ 3) % 9 = (oddLift3 S) % 9 := by
  have hcube : ∀ a b : Int, ((a + 3 * b) ^ 3) % 9 = (a ^ 3) % 9 := by
    intro a b
    have heq : (a + 3 * b) ^ 3 = a ^ 3 + 9 * (a ^ 2 * b + 3 * a * b ^ 2 + 3 * b ^ 3) := by grind
    rw [heq, Int.add_mul_emod_self_left]
  constructor
  · exact hcube c k
  · have hS : S = S % 3 + 3 * (S / 3) := by omega
    have hr_cases : S % 3 = 0 ∨ S % 3 = 1 ∨ S % 3 = 2 := by omega
    rw [hS, hcube (S % 3) (S / 3)]
    simp only [oddLift3]
    have hmod : (S % 3 + 3 * (S / 3)) % 3 = S % 3 := by
      rw [Int.add_mul_emod_self_left, Int.emod_emod]
    rw [hmod]
    rcases hr_cases with hr | hr | hr <;> rw [hr] <;> decide

/-- Lemma A.4 Exact `Δ^4 t_3 ≡ 0 (mod 9)` on `F_3`:
    Every 4th discrete derivative of `t_3` over `F_3` vanishes identically mod 9
    (`Δ-deg(t_3 mod 9) ≤ 3`). -/
theorem lemmaA4_z9_oddLift3_fourth_deriv_zero (x u1 u2 u3 u4 : Fin 3) :
    let t : Fin 3 → Int := fun a => oddLift3 a.val
    let d1 (a : Fin 3) : Int := t (a + u1) - t a
    let d2 (a : Fin 3) : Int := d1 (a + u2) - d1 a
    let d3 (a : Fin 3) : Int := d2 (a + u3) - d2 a
    let d4 (a : Fin 3) : Int := d3 (a + u4) - d3 a
    d4 x % 9 = 0 := by
  decide +revert

end CliffordP5
