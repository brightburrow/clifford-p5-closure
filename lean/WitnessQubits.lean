/-
  WitnessQubits.lean
  Standalone Lean 4 (v4.33.1) exact 8x8 Z[zeta_8] matrix certificates for BrightBurrow Labs'
  Clifford Hierarchy P^5 Closure repository.
  Author: BrightBurrow Labs
  Zero Mathlib. Pure Lean 4 kernel verification.

  Certifies over DZ8 = Z[zeta_8][1/2] (and over ANY injective StarRingHom DZ8 S, including C):
  1. `V_tiny = ctrl_hi(SWAP_{1,2} H_1) (I_hi ⊗ T_1 ⊗ I_2) ∈ U(8) \ C_∞(3)`:
     - `vtiny_int_unitary` & `vtiny_unitary` (exact unitarity over Z8 and DZ8)
     - `vtiny_generators_in_C3` (all 6/6 single-qubit generators conjugate into C_3(3))
     - `vtiny_pauli_in_C3_iff` (exact characterization of ALL 64 Paulis:
       passing iff `¬ (x_ctrl = 1 ∧ x_1 = 1)`)
     - `vtiny_exact_passing_count_48_of_64` (exact count 48/64 = 3/4)
     - `vtiny_XctrlX1_not_in_C_inf` & `vtiny_not_in_C_inf` (exact 2-cycle escape from C_∞(3)!)
     - `vtiny_refutes_over_any_extension` (exact lift to any injective *-ring extension S ⊇ DZ8)
  2. `V_3q_new = ctrl_hi((H_1 ⊗ H_2) SWAP_{1,2}) (I_hi ⊗ T_1 ⊗ T_2) ∈ U(8) \ C_∞(3)`:
     - `v3qnew_int_unitary` & `v3qnew_unitary` (exact unitarity over Z8 and DZ8)
     - `v3qnew_generators_in_C3` (all 6/6 single-qubit generators conjugate into C_3(3))
     - `v3qnew_pauli_in_C3_iff` (exact characterization of ALL 64 Paulis:
       passing iff `¬ (x_1 = 1 ∧ x_2 = 1)`)
     - `v3qnew_exact_passing_count_48_of_64` (exact count 48/64 = 3/4)
     - `v3qnew_X1X2_not_in_C_inf` & `v3qnew_not_in_C_inf` (exact 2-cycle escape from C_∞(3)!)
     - `v3qnew_refutes_over_any_extension` (exact lift to any injective *-ring extension S ⊇ DZ8)

  Qubit bit-indexing convention (matching `blkDiag` MSB control):
    - qubit 2 (MSB, bit 2, value 4): control qubit (paper q_0)
    - qubit 1 (bit 1, value 2):      first target qubit (paper q_1)
    - qubit 0 (LSB, bit 0, value 1): second target qubit (paper q_2)
-/

import AlgebraCores

namespace CliffordP5.WitnessQubits

open CliffordP5

-- ============================================================================
-- SECTION 1: EXACT RINGS Dyadic = Z[1/2], Z8 = Z[zeta_8], DZ8 = Z[zeta_8][1/2]
-- ============================================================================

/-- Exact normalized dyadic rational `num / 2^exp` in Z[1/2]. -/
structure Dyadic where
  num : Int
  exp : Nat
  reduced : exp = 0 ∨ num % 2 ≠ 0
  deriving DecidableEq, Repr

namespace Dyadic

theorem pow2_pos (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

theorem pow2_ne_zero (k : Nat) : (2 : Int) ^ k ≠ 0 := by
  have := pow2_pos k; omega

def mkNorm (n : Int) : Nat → Dyadic
  | 0 => ⟨n, 0, Or.inl rfl⟩
  | k + 1 =>
    if h : n % 2 = 0 then mkNorm (n / 2) k
    else ⟨n, k + 1, Or.inr h⟩

theorem mkNorm_spec (n : Int) (k : Nat) :
    (mkNorm n k).num * (2 : Int) ^ k = n * (2 : Int) ^ (mkNorm n k).exp := by
  induction k generalizing n with
  | zero => simp [mkNorm]
  | succ k ih =>
    simp only [mkNorm]
    split
    · rename_i h
      have hspec := ih (n / 2)
      have hdiv : (n / 2) * 2 = n := by omega
      rw [Int.pow_succ, ← Int.mul_assoc, hspec, Int.mul_assoc, Int.mul_comm ((2 : Int) ^ _) 2,
          ← Int.mul_assoc, hdiv]
    · rfl

theorem eq_of_cross (x y : Dyadic)
    (h : x.num * (2 : Int) ^ y.exp = y.num * (2 : Int) ^ x.exp) : x = y := by
  have hexp : x.exp = y.exp := by
    rcases Nat.lt_trichotomy x.exp y.exp with hlt | heq | hgt
    · exfalso
      rcases y.reduced with hy0 | hyodd
      · omega
      · obtain ⟨d, hd⟩ : ∃ d, y.exp = x.exp + (d + 1) := ⟨y.exp - x.exp - 1, by omega⟩
        rw [hd, Int.pow_add, Int.pow_succ] at h
        have hmul : x.num * (2 : Int) ^ d * 2 * (2 : Int) ^ x.exp = y.num * (2 : Int) ^ x.exp := by
          grind
        have hcancel := Int.eq_of_mul_eq_mul_right (pow2_ne_zero x.exp) hmul
        omega
    · exact heq
    · exfalso
      rcases x.reduced with hx0 | hxodd
      · omega
      · obtain ⟨d, hd⟩ : ∃ d, x.exp = y.exp + (d + 1) := ⟨x.exp - y.exp - 1, by omega⟩
        rw [hd, Int.pow_add, Int.pow_succ] at h
        have hmul : x.num * (2 : Int) ^ y.exp = y.num * (2 : Int) ^ d * 2 * (2 : Int) ^ y.exp := by
          grind
        have hcancel := Int.eq_of_mul_eq_mul_right (pow2_ne_zero y.exp) hmul
        omega
  cases x with | mk nx ex rx =>
  cases y with | mk ny ey ry =>
  simp only at hexp h
  subst hexp
  have hnum : nx = ny := Int.eq_of_mul_eq_mul_right (pow2_ne_zero ex) h
  subst hnum; rfl

def ofInt (n : Int) : Dyadic := ⟨n, 0, Or.inl rfl⟩
def zero : Dyadic := ofInt 0
def one : Dyadic := ofInt 1
def half : Dyadic := mkNorm 1 1

def neg (x : Dyadic) : Dyadic :=
  ⟨-x.num, x.exp, by rcases x.reduced with h | h; exact Or.inl h; exact Or.inr (by omega)⟩

def add (x y : Dyadic) : Dyadic :=
  mkNorm (x.num * (2 : Int) ^ y.exp + y.num * (2 : Int) ^ x.exp) (x.exp + y.exp)

def mul (x y : Dyadic) : Dyadic :=
  mkNorm (x.num * y.num) (x.exp + y.exp)

theorem add_cross (x y : Dyadic) :
    (add x y).num * (2 : Int) ^ (x.exp + y.exp) =
      (x.num * (2 : Int) ^ y.exp + y.num * (2 : Int) ^ x.exp) * (2 : Int) ^ (add x y).exp :=
  mkNorm_spec _ _

theorem mul_cross (x y : Dyadic) :
    (mul x y).num * (2 : Int) ^ (x.exp + y.exp) =
      (x.num * y.num) * (2 : Int) ^ (mul x y).exp :=
  mkNorm_spec _ _

theorem add_comm_d (x y : Dyadic) : add x y = add y x := by
  apply eq_of_cross
  have h1 := add_cross x y; have h2 := add_cross y x
  have hpow : (2 : Int) ^ (y.exp + x.exp) = (2 : Int) ^ (x.exp + y.exp) := by rw [Nat.add_comm]
  rw [hpow] at h2
  have h3 : (add x y).num * (2 : Int) ^ (add y x).exp * (2 : Int) ^ (x.exp + y.exp) =
            (add y x).num * (2 : Int) ^ (add x y).exp * (2 : Int) ^ (x.exp + y.exp) := by grind
  exact Int.eq_of_mul_eq_mul_right (pow2_ne_zero _) h3

theorem add_assoc_d (x y z : Dyadic) : add (add x y) z = add x (add y z) := by
  apply eq_of_cross
  have hxy := add_cross x y
  have hyz := add_cross y z
  have hL := add_cross (add x y) z
  have hR := add_cross x (add y z)
  have hp1 : (2 : Int) ^ ((add x y).exp + z.exp) = (2 : Int) ^ (add x y).exp * (2 : Int) ^ z.exp :=
    Int.pow_add 2 _ _
  have hp2 : (2 : Int) ^ (x.exp + (add y z).exp) = (2 : Int) ^ x.exp * (2 : Int) ^ (add y z).exp :=
    Int.pow_add 2 _ _
  have hp3 : (2 : Int) ^ (x.exp + y.exp) = (2 : Int) ^ x.exp * (2 : Int) ^ y.exp := Int.pow_add 2 _ _
  have hp4 : (2 : Int) ^ (y.exp + z.exp) = (2 : Int) ^ y.exp * (2 : Int) ^ z.exp := Int.pow_add 2 _ _
  have hnz : (2 : Int) ^ (x.exp + y.exp + z.exp + (add x y).exp + (add y z).exp) ≠ 0 :=
    pow2_ne_zero _
  have hpall : (2 : Int) ^ (x.exp + y.exp + z.exp + (add x y).exp + (add y z).exp) =
      (2 : Int) ^ x.exp * (2 : Int) ^ y.exp * (2 : Int) ^ z.exp *
      (2 : Int) ^ (add x y).exp * (2 : Int) ^ (add y z).exp := by
    simp only [Int.pow_add]
  have hmain :
      (add (add x y) z).num * (2 : Int) ^ (add x (add y z)).exp *
        ((2 : Int) ^ x.exp * (2 : Int) ^ y.exp * (2 : Int) ^ z.exp *
         (2 : Int) ^ (add x y).exp * (2 : Int) ^ (add y z).exp) =
      (add x (add y z)).num * (2 : Int) ^ (add (add x y) z).exp *
        ((2 : Int) ^ x.exp * (2 : Int) ^ y.exp * (2 : Int) ^ z.exp *
         (2 : Int) ^ (add x y).exp * (2 : Int) ^ (add y z).exp) := by
    rw [hp1] at hL; rw [hp2] at hR; rw [hp3] at hxy; rw [hp4] at hyz
    have haux : ∀ (nx ny nz nxy nyz nL nR px py pz pxy pyz pL pR : Int),
        nxy * (px * py) = (nx * py + ny * px) * pxy →
        nyz * (py * pz) = (ny * pz + nz * py) * pyz →
        nL * (pxy * pz) = (nxy * pz + nz * pxy) * pL →
        nR * (px * pyz) = (nx * pyz + nyz * px) * pR →
        nL * pR * (px * py * pz * pxy * pyz) = nR * pL * (px * py * pz * pxy * pyz) := by
      intro nx ny nz nxy nyz nL nR px py pz pxy pyz pL pR h1 h2 h3 h4
      calc nL * pR * (px * py * pz * pxy * pyz)
          = (nL * (pxy * pz)) * (px * py * pyz * pR) := by grind
        _ = ((nxy * pz + nz * pxy) * pL) * (px * py * pyz * pR) := by rw [h3]
        _ = (nxy * (px * py) * pz + nz * px * py * pxy) * (pyz * pL * pR) := by grind
        _ = ((nx * py + ny * px) * pxy * pz + nz * px * py * pxy) * (pyz * pL * pR) := by rw [h1]
        _ = (nx * py * pz * pyz + (ny * pz + nz * py) * pyz * px) * (pxy * pL * pR) := by grind
        _ = (nx * py * pz * pyz + nyz * (py * pz) * px) * (pxy * pL * pR) := by rw [← h2]
        _ = ((nx * pyz + nyz * px) * pR) * (py * pz * pxy * pL) := by grind
        _ = (nR * (px * pyz)) * (py * pz * pxy * pL) := by rw [← h4]
        _ = nR * pL * (px * py * pz * pxy * pyz) := by grind
    exact haux _ _ _ _ _ _ _ _ _ _ _ _ _ _ hxy hyz hL hR
  rw [← hpall] at hmain
  exact Int.eq_of_mul_eq_mul_right hnz hmain

theorem zero_add_d (x : Dyadic) : add zero x = x := by
  apply eq_of_cross
  have h := add_cross zero x
  simp only [zero, ofInt, Nat.zero_add, Int.pow_zero, Int.zero_mul, Int.zero_add, Int.mul_one] at h
  exact h

theorem add_left_neg_d (x : Dyadic) : add (neg x) x = zero := by
  apply eq_of_cross
  have h := add_cross (neg x) x
  simp only [neg, zero, ofInt, Int.pow_zero, Int.mul_one, Int.zero_mul] at h ⊢
  have hz : (-x.num) * (2 : Int) ^ x.exp + x.num * (2 : Int) ^ x.exp = 0 := by grind
  rw [hz, Int.zero_mul] at h
  exact Int.eq_of_mul_eq_mul_right (pow2_ne_zero _) (by simpa using h)

theorem mul_comm_d (x y : Dyadic) : mul x y = mul y x := by
  apply eq_of_cross
  have h1 := mul_cross x y; have h2 := mul_cross y x
  have hpow : (2 : Int) ^ (y.exp + x.exp) = (2 : Int) ^ (x.exp + y.exp) := by rw [Nat.add_comm]
  rw [hpow] at h2
  have h3 : (mul x y).num * (2 : Int) ^ (mul y x).exp * (2 : Int) ^ (x.exp + y.exp) =
            (mul y x).num * (2 : Int) ^ (mul x y).exp * (2 : Int) ^ (x.exp + y.exp) := by grind
  exact Int.eq_of_mul_eq_mul_right (pow2_ne_zero _) h3

theorem mul_assoc_d (x y z : Dyadic) : mul (mul x y) z = mul x (mul y z) := by
  apply eq_of_cross
  have hxy := mul_cross x y; have hyz := mul_cross y z
  have hL := mul_cross (mul x y) z; have hR := mul_cross x (mul y z)
  have hp1 : (2 : Int) ^ ((mul x y).exp + z.exp) = (2 : Int) ^ (mul x y).exp * (2 : Int) ^ z.exp :=
    Int.pow_add 2 _ _
  have hp2 : (2 : Int) ^ (x.exp + (mul y z).exp) = (2 : Int) ^ x.exp * (2 : Int) ^ (mul y z).exp :=
    Int.pow_add 2 _ _
  have hp3 : (2 : Int) ^ (x.exp + y.exp) = (2 : Int) ^ x.exp * (2 : Int) ^ y.exp := Int.pow_add 2 _ _
  have hp4 : (2 : Int) ^ (y.exp + z.exp) = (2 : Int) ^ y.exp * (2 : Int) ^ z.exp := Int.pow_add 2 _ _
  have hnz : (2 : Int) ^ (x.exp + y.exp + z.exp + (mul x y).exp + (mul y z).exp) ≠ 0 :=
    pow2_ne_zero _
  have hpall : (2 : Int) ^ (x.exp + y.exp + z.exp + (mul x y).exp + (mul y z).exp) =
      (2 : Int) ^ x.exp * (2 : Int) ^ y.exp * (2 : Int) ^ z.exp *
      (2 : Int) ^ (mul x y).exp * (2 : Int) ^ (mul y z).exp := by simp only [Int.pow_add]
  have hmain :
      (mul (mul x y) z).num * (2 : Int) ^ (mul x (mul y z)).exp *
        ((2 : Int) ^ x.exp * (2 : Int) ^ y.exp * (2 : Int) ^ z.exp *
         (2 : Int) ^ (mul x y).exp * (2 : Int) ^ (mul y z).exp) =
      (mul x (mul y z)).num * (2 : Int) ^ (mul (mul x y) z).exp *
        ((2 : Int) ^ x.exp * (2 : Int) ^ y.exp * (2 : Int) ^ z.exp *
         (2 : Int) ^ (mul x y).exp * (2 : Int) ^ (mul y z).exp) := by
    rw [hp1] at hL; rw [hp2] at hR; rw [hp3] at hxy; rw [hp4] at hyz
    grind
  rw [← hpall] at hmain
  exact Int.eq_of_mul_eq_mul_right hnz hmain

theorem one_mul_d (x : Dyadic) : mul one x = x := by
  apply eq_of_cross
  have h := mul_cross one x
  simp only [one, ofInt, Nat.zero_add, Int.one_mul] at h
  exact h

theorem left_distrib_d (x y z : Dyadic) : mul x (add y z) = add (mul x y) (mul x z) := by
  apply eq_of_cross
  have hyz := add_cross y z; have hxy := mul_cross x y; have hxz := mul_cross x z
  have hL := mul_cross x (add y z); have hR := add_cross (mul x y) (mul x z)
  have hp1 : (2 : Int) ^ (x.exp + (add y z).exp) = (2 : Int) ^ x.exp * (2 : Int) ^ (add y z).exp :=
    Int.pow_add 2 _ _
  have hp2 : (2 : Int) ^ ((mul x y).exp + (mul x z).exp) =
      (2 : Int) ^ (mul x y).exp * (2 : Int) ^ (mul x z).exp := Int.pow_add 2 _ _
  have hp3 : (2 : Int) ^ (y.exp + z.exp) = (2 : Int) ^ y.exp * (2 : Int) ^ z.exp := Int.pow_add 2 _ _
  have hp4 : (2 : Int) ^ (x.exp + y.exp) = (2 : Int) ^ x.exp * (2 : Int) ^ y.exp := Int.pow_add 2 _ _
  have hp5 : (2 : Int) ^ (x.exp + z.exp) = (2 : Int) ^ x.exp * (2 : Int) ^ z.exp := Int.pow_add 2 _ _
  have hnz : (2 : Int) ^ (x.exp + y.exp + z.exp + (add y z).exp + (mul x y).exp + (mul x z).exp) ≠ 0 :=
    pow2_ne_zero _
  have hpall : (2 : Int) ^ (x.exp + y.exp + z.exp + (add y z).exp + (mul x y).exp + (mul x z).exp) =
      (2 : Int) ^ x.exp * (2 : Int) ^ y.exp * (2 : Int) ^ z.exp *
      (2 : Int) ^ (add y z).exp * (2 : Int) ^ (mul x y).exp * (2 : Int) ^ (mul x z).exp := by
    simp only [Int.pow_add]
  have hmain :
      (mul x (add y z)).num * (2 : Int) ^ (add (mul x y) (mul x z)).exp *
        ((2 : Int) ^ x.exp * (2 : Int) ^ y.exp * (2 : Int) ^ z.exp *
         (2 : Int) ^ (add y z).exp * (2 : Int) ^ (mul x y).exp * (2 : Int) ^ (mul x z).exp) =
      (add (mul x y) (mul x z)).num * (2 : Int) ^ (mul x (add y z)).exp *
        ((2 : Int) ^ x.exp * (2 : Int) ^ y.exp * (2 : Int) ^ z.exp *
         (2 : Int) ^ (add y z).exp * (2 : Int) ^ (mul x y).exp * (2 : Int) ^ (mul x z).exp) := by
    rw [hp1] at hL; rw [hp2] at hR; rw [hp3] at hyz; rw [hp4] at hxy; rw [hp5] at hxz
    have haux : ∀ (nx ny nz nyz nxy nxz nL nR px py pz pyz pxy pxz pL pR : Int),
        nyz * (py * pz) = (ny * pz + nz * py) * pyz →
        nxy * (px * py) = nx * ny * pxy →
        nxz * (px * pz) = nx * nz * pxz →
        nL * (px * pyz) = nx * nyz * pL →
        nR * (pxy * pxz) = (nxy * pxz + nxz * pxy) * pR →
        nL * pR * (px * py * pz * pyz * pxy * pxz) = nR * pL * (px * py * pz * pyz * pxy * pxz) := by
      intro nx ny nz nyz nxy nxz nL nR px py pz pyz pxy pxz pL pR h1 h2 h3 h4 h5
      calc nL * pR * (px * py * pz * pyz * pxy * pxz)
          = (nL * (px * pyz)) * (py * pz * pxy * pxz * pR) := by grind
        _ = (nx * nyz * pL) * (py * pz * pxy * pxz * pR) := by rw [h4]
        _ = nx * (nyz * (py * pz)) * (pxy * pxz * pL * pR) := by grind
        _ = nx * ((ny * pz + nz * py) * pyz) * (pxy * pxz * pL * pR) := by rw [h1]
        _ = ((nx * ny * pxy) * (pz * pxz) + (nx * nz * pxz) * (py * pxy)) * (pyz * pL * pR) := by grind
        _ = ((nxy * (px * py)) * (pz * pxz) + (nxz * (px * pz)) * (py * pxy)) * (pyz * pL * pR) := by rw [← h2, ← h3]
        _ = ((nxy * pxz + nxz * pxy) * pR) * (px * py * pz * pyz * pL) := by grind
        _ = (nR * (pxy * pxz)) * (px * py * pz * pyz * pL) := by rw [← h5]
        _ = nR * pL * (px * py * pz * pyz * pxy * pxz) := by grind
    exact haux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hyz hxy hxz hL hR
  rw [← hpall] at hmain
  exact Int.eq_of_mul_eq_mul_right hnz hmain

theorem two_cancel_d (x : Dyadic) (h : add x x = zero) : x = zero := by
  apply eq_of_cross
  have hc := add_cross x x
  rw [h] at hc
  simp only [zero, ofInt, Int.pow_zero, Int.mul_one, Int.zero_mul] at hc ⊢
  have h2 : (2 * x.num) * (2 : Int) ^ x.exp = 0 * (2 : Int) ^ x.exp := by
    simp only [Int.zero_mul]; grind
  have h1 := Int.eq_of_mul_eq_mul_right (pow2_ne_zero x.exp) h2
  omega

end Dyadic

instance : StarCommRing Dyadic where
  rzero := Dyadic.zero
  rone := Dyadic.one
  radd := Dyadic.add
  rneg := Dyadic.neg
  rmul := Dyadic.mul
  rstar := id
  add_assoc := Dyadic.add_assoc_d
  add_comm := Dyadic.add_comm_d
  zero_add := Dyadic.zero_add_d
  add_left_neg := Dyadic.add_left_neg_d
  mul_assoc := Dyadic.mul_assoc_d
  mul_comm := Dyadic.mul_comm_d
  one_mul := Dyadic.one_mul_d
  left_distrib := Dyadic.left_distrib_d
  two_cancel := Dyadic.two_cancel_d
  star_zero := rfl
  star_one := rfl
  star_add _ _ := rfl
  star_neg _ := rfl
  star_mul _ _ := rfl
  star_star _ := rfl
  one_ne_zero := by decide

def intToDyadic : StarRingHom Int Dyadic where
  toFun := Dyadic.ofInt
  map_zero := rfl
  map_one := rfl
  map_add a b := by
    apply Dyadic.eq_of_cross
    have h := Dyadic.add_cross (Dyadic.ofInt a) (Dyadic.ofInt b)
    simp only [Dyadic.ofInt, Nat.add_zero, Int.pow_zero, Int.mul_one] at h ⊢
    exact h.symm
  map_neg _ := rfl
  map_mul a b := by
    apply Dyadic.eq_of_cross
    have h := Dyadic.mul_cross (Dyadic.ofInt a) (Dyadic.ofInt b)
    simp only [Dyadic.ofInt, Nat.add_zero, Int.pow_zero, Int.mul_one] at h ⊢
    exact h.symm
  map_star _ := rfl

theorem intToDyadic_injective : ∀ a b, intToDyadic.toFun a = intToDyadic.toFun b → a = b :=
  fun _ _ h => congrArg Dyadic.num h

/-- 8th cyclotomic ring `R[zeta_8] = R[z]/(z^4 + 1)` with `star(z) = -z^3`. -/
structure Cyc8 (R : Type u) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  deriving DecidableEq, Repr

namespace Cyc8
variable {R : Type u} [StarCommRing R]

def zero : Cyc8 R := ⟨rzero, rzero, rzero, rzero⟩
def one : Cyc8 R := ⟨rone, rzero, rzero, rzero⟩
def add (x y : Cyc8 R) : Cyc8 R :=
  ⟨radd x.c0 y.c0, radd x.c1 y.c1, radd x.c2 y.c2, radd x.c3 y.c3⟩
def neg (x : Cyc8 R) : Cyc8 R :=
  ⟨rneg x.c0, rneg x.c1, rneg x.c2, rneg x.c3⟩
def mul (x y : Cyc8 R) : Cyc8 R :=
  ⟨radd (radd (rmul x.c0 y.c0) (rneg (rmul x.c1 y.c3)))
        (radd (rneg (rmul x.c2 y.c2)) (rneg (rmul x.c3 y.c1))),
   radd (radd (rmul x.c0 y.c1) (rmul x.c1 y.c0))
        (radd (rneg (rmul x.c2 y.c3)) (rneg (rmul x.c3 y.c2))),
   radd (radd (rmul x.c0 y.c2) (rmul x.c1 y.c1))
        (radd (rmul x.c2 y.c0) (rneg (rmul x.c3 y.c3))),
   radd (radd (rmul x.c0 y.c3) (rmul x.c1 y.c2))
        (radd (rmul x.c2 y.c1) (rmul x.c3 y.c0))⟩
def star (x : Cyc8 R) : Cyc8 R :=
  ⟨rstar x.c0, rneg (rstar x.c3), rneg (rstar x.c2), rneg (rstar x.c1)⟩

private theorem rot4_1 (a b c d : R) :
    radd (radd a b) (radd c d) = radd (radd a d) (radd c b) := by
  rw [radd_swap4 a b c d, CommRingTwoCancel.add_comm b d, radd_swap4 a c d b]

private theorem rot4_2 (a b c d : R) :
    radd (radd a b) (radd c d) = radd (radd c b) (radd a d) := by
  rw [CommRingTwoCancel.add_comm (radd a b), radd_swap4 c d a b, CommRingTwoCancel.add_comm d b,
      radd_swap4 c a b d]

private theorem rot4_rev (a b c d : R) :
    radd (radd a b) (radd c d) = radd (radd d c) (radd b a) := by
  rw [CommRingTwoCancel.add_comm (radd a b), CommRingTwoCancel.add_comm c d,
      CommRingTwoCancel.add_comm a b]

private theorem rot4_cyc (a b c d : R) :
    radd (radd a b) (radd c d) = radd (radd d a) (radd b c) := by
  rw [CommRingTwoCancel.add_comm c d, radd_swap4 a b d c, CommRingTwoCancel.add_comm a d,
      CommRingTwoCancel.add_comm b c]

private theorem add_assoc_c (x y z : Cyc8 R) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; simp only [add, CommRingTwoCancel.add_assoc]

private theorem add_comm_c (x y : Cyc8 R) : add x y = add y x := by
  cases x; cases y; simp only [add, CommRingTwoCancel.add_comm]

private theorem zero_add_c (x : Cyc8 R) : add zero x = x := by
  cases x; simp only [add, zero, CommRingTwoCancel.zero_add]

private theorem add_left_neg_c (x : Cyc8 R) : add (neg x) x = zero := by
  cases x; simp only [add, neg, zero, CommRingTwoCancel.add_left_neg]

private theorem mul_comm_c (x y : Cyc8 R) : mul x y = mul y x := by
  cases x with | mk a0 a1 a2 a3 =>
  cases y with | mk b0 b1 b2 b3 =>
  simp only [mul]
  rw [CommRingTwoCancel.mul_comm a0 b0, CommRingTwoCancel.mul_comm a1 b3,
      CommRingTwoCancel.mul_comm a2 b2, CommRingTwoCancel.mul_comm a3 b1,
      CommRingTwoCancel.mul_comm a0 b1, CommRingTwoCancel.mul_comm a1 b0,
      CommRingTwoCancel.mul_comm a2 b3, CommRingTwoCancel.mul_comm a3 b2,
      CommRingTwoCancel.mul_comm a0 b2, CommRingTwoCancel.mul_comm a1 b1,
      CommRingTwoCancel.mul_comm a2 b0, CommRingTwoCancel.mul_comm a3 b3,
      CommRingTwoCancel.mul_comm a0 b3, CommRingTwoCancel.mul_comm a1 b2,
      CommRingTwoCancel.mul_comm a2 b1, CommRingTwoCancel.mul_comm a3 b0]
  congr 1
  · exact rot4_1 _ _ _ _
  · rw [CommRingTwoCancel.add_comm (rmul b1 a0), CommRingTwoCancel.add_comm (rneg (rmul b3 a2))]
  · exact rot4_2 _ _ _ _
  · exact rot4_rev _ _ _ _

private theorem one_mul_c (x : Cyc8 R) : mul one x = x := by
  cases x; simp only [mul, one, CommRingTwoCancel.one_mul, rzero_mul, rneg_zero, radd_zero]

private theorem left_distrib_c (x y z : Cyc8 R) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  cases x; cases y; cases z
  simp only [mul, add, CommRingTwoCancel.left_distrib, rneg_add]
  have h8 : ∀ p1 p2 q1 q2 r1 r2 s1 s2 : R,
      radd (radd (radd p1 p2) (radd q1 q2)) (radd (radd r1 r2) (radd s1 s2)) =
      radd (radd (radd p1 q1) (radd r1 s1)) (radd (radd p2 q2) (radd r2 s2)) := by
    intro p1 p2 q1 q2 r1 r2 s1 s2
    rw [radd_swap4 p1 p2 q1 q2, radd_swap4 r1 r2 s1 s2, radd_swap4]
  congr 1 <;> exact h8 _ _ _ _ _ _ _ _

private theorem right_distrib_c (x y z : Cyc8 R) :
    mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm_c, left_distrib_c, mul_comm_c z x, mul_comm_c z y]

private def scale (s : R) (x : Cyc8 R) : Cyc8 R :=
  ⟨rmul s x.c0, rmul s x.c1, rmul s x.c2, rmul s x.c3⟩
private def e0 : Cyc8 R := ⟨rone, rzero, rzero, rzero⟩
private def e1 : Cyc8 R := ⟨rzero, rone, rzero, rzero⟩
private def e2 : Cyc8 R := ⟨rzero, rzero, rone, rzero⟩
private def e3 : Cyc8 R := ⟨rzero, rzero, rzero, rone⟩

private theorem scale_mul_left (s : R) (x y : Cyc8 R) :
    mul (scale s x) y = scale s (mul x y) := by
  cases x; cases y
  simp only [mul, scale, CommRingTwoCancel.left_distrib, rmul_neg, CommRingTwoCancel.mul_assoc]

private theorem decomp (x : Cyc8 R) :
    x = add (add (scale x.c0 e0) (scale x.c1 e1)) (add (scale x.c2 e2) (scale x.c3 e3)) := by
  cases x
  simp only [add, scale, e0, e1, e2, e3, rmul_one, rmul_zero, radd_zero, CommRingTwoCancel.zero_add]

private theorem mul_e1 (x : Cyc8 R) : mul x e1 = ⟨rneg x.c3, x.c0, x.c1, x.c2⟩ := by
  cases x; simp only [mul, e1, rmul_one, rmul_zero, rneg_zero, radd_zero, CommRingTwoCancel.zero_add]

private theorem e1_mul (x : Cyc8 R) : mul e1 x = ⟨rneg x.c3, x.c0, x.c1, x.c2⟩ := by
  rw [mul_comm_c, mul_e1]

private theorem e2_eq : (e2 : Cyc8 R) = mul e1 e1 := by
  rw [mul_e1]; simp [e1, e2, rneg_zero]

private theorem e3_eq : (e3 : Cyc8 R) = mul e1 e2 := by
  rw [e1_mul]; simp [e2, e3, rneg_zero]

private theorem e1_mul_assoc (y z : Cyc8 R) : mul (mul e1 y) z = mul e1 (mul y z) := by
  cases y; cases z
  rw [e1_mul, e1_mul]
  simp only [mul, rneg_mul, rneg_add]
  congr 1 <;> exact (rot4_cyc (R := R) _ _ _ _).symm

private theorem mul_assoc_c (x y z : Cyc8 R) : mul (mul x y) z = mul x (mul y z) := by
  have he0 : ∀ u v : Cyc8 R, mul (mul e0 u) v = mul e0 (mul u v) := by
    intro u v; change mul (mul one u) v = mul one (mul u v); rw [one_mul_c, one_mul_c]
  have he1 : ∀ u v : Cyc8 R, mul (mul e1 u) v = mul e1 (mul u v) := e1_mul_assoc
  have he2 : ∀ u v : Cyc8 R, mul (mul e2 u) v = mul e2 (mul u v) := by
    intro u v; rw [e2_eq, he1, he1, he1, ← he1]
  have he3 : ∀ u v : Cyc8 R, mul (mul e3 u) v = mul e3 (mul u v) := by
    intro u v; rw [e3_eq, he1, he1, he2, ← he1]
  conv => lhs; arg 1; arg 1; rw [decomp x]
  conv => rhs; arg 1; rw [decomp x]
  simp only [right_distrib_c, scale_mul_left, he0, he1, he2, he3]

private theorem star_mul_c (x y : Cyc8 R) : star (mul x y) = mul (star x) (star y) := by
  cases x; cases y
  simp only [star, mul, StarCommRing.star_add, StarCommRing.star_neg, StarCommRing.star_mul,
             rneg_mul, rmul_neg, rneg_neg, rneg_add]
  congr 1 <;> exact rot4_1 (R := R) _ _ _ _

instance : StarCommRing (Cyc8 R) where
  rzero := zero
  rone := one
  radd := add
  rneg := neg
  rmul := mul
  rstar := star
  add_assoc := add_assoc_c
  add_comm := add_comm_c
  zero_add := zero_add_c
  add_left_neg := add_left_neg_c
  mul_assoc := mul_assoc_c
  mul_comm := mul_comm_c
  one_mul := one_mul_c
  left_distrib := left_distrib_c
  two_cancel x h := by
    cases x with | mk a0 a1 a2 a3 =>
    simp only [add, zero, Cyc8.mk.injEq] at h
    simp [zero, CommRingTwoCancel.two_cancel a0 h.1, CommRingTwoCancel.two_cancel a1 h.2.1,
          CommRingTwoCancel.two_cancel a2 h.2.2.1, CommRingTwoCancel.two_cancel a3 h.2.2.2]
  star_zero := by simp [star, zero, StarCommRing.star_zero, rneg_zero]
  star_one := by simp [star, one, StarCommRing.star_one, StarCommRing.star_zero, rneg_zero]
  star_add x y := by cases x; cases y; simp [star, add, StarCommRing.star_add, rneg_add]
  star_neg x := by cases x; simp [star, neg, StarCommRing.star_neg, rneg_neg]
  star_mul := star_mul_c
  star_star x := by
    cases x
    simp [star, StarCommRing.star_neg, StarCommRing.star_star, rneg_neg]
  one_ne_zero := by
    intro h; simp only [one, zero, Cyc8.mk.injEq] at h
    exact StarCommRing.one_ne_zero h.1

def mapHom {S : Type v} [StarCommRing S] (f : StarRingHom R S) :
    StarRingHom (Cyc8 R) (Cyc8 S) where
  toFun x := ⟨f.toFun x.c0, f.toFun x.c1, f.toFun x.c2, f.toFun x.c3⟩
  map_zero := by simp [rzero, zero, f.map_zero]
  map_one := by simp [rone, one, f.map_one, f.map_zero]
  map_add x y := by cases x; cases y; simp [radd, add, f.map_add]
  map_neg x := by cases x; simp [rneg, neg, f.map_neg]
  map_mul x y := by cases x; cases y; simp [rmul, mul, f.map_add, f.map_neg, f.map_mul]
  map_star x := by cases x; simp [rstar, star, f.map_star, f.map_neg]

end Cyc8

abbrev Z8 := Cyc8 Int
abbrev DZ8 := Cyc8 Dyadic

def z8ToDZ8 : StarRingHom Z8 DZ8 := Cyc8.mapHom intToDyadic

def dz8Half : DZ8 := ⟨Dyadic.half, Dyadic.zero, Dyadic.zero, Dyadic.zero⟩

-- ============================================================================
-- SECTION 2: N-QUBIT PAULI GROUP, CLIFFORD HIERARCHY, AND BLOCK LEMMAS
-- ============================================================================

section QubitHierarchy

def bitDot : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k + 1, a, b => xor (bitDot k a b) (((a >>> k) &&& 1 == 1) && ((b >>> k) &&& 1 == 1))

theorem bitDot_zero_left (k b : Nat) : bitDot k 0 b = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bitDot, ih]

theorem bitDot_zero_right (k a : Nat) : bitDot k a 0 = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bitDot, ih]

theorem bitDot_comm (k a b : Nat) : bitDot k a b = bitDot k b a := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [bitDot, ih, Bool.and_comm]

private theorem xor_and_one (x y : Nat) : (x ^^^ y) &&& 1 = (x &&& 1) ^^^ (y &&& 1) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> cases (1 : Nat).testBit i <;> rfl

private theorem bit_and_xor_one (x y : Nat) :
    (((x ^^^ y) &&& 1) == 1) = xor ((x &&& 1) == 1) ((y &&& 1) == 1) := by
  have hx : x &&& 1 = x % 2 := Nat.and_one_is_mod x
  have hy : y &&& 1 = y % 2 := Nat.and_one_is_mod y
  rw [xor_and_one, hx, hy]
  have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx2 with hx2 | hx2 <;> rcases hy2 with hy2 | hy2 <;> simp [hx2, hy2]

private theorem add_pow2_eq_xor (k a : Nat) (ha : a < 2 ^ k) : a + 2 ^ k = a ^^^ 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i < k
  · have hneq : decide (k = i) = false := by simp [show k ≠ i by omega]
    rw [hneq, Bool.xor_false, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_eq_div_pow]
    obtain ⟨d, hd⟩ : ∃ d, k = i + (d + 1) := ⟨k - i - 1, by omega⟩
    rw [hd, Nat.pow_add, Nat.pow_succ]
    have h1 : (a + 2 ^ i * (2 ^ d * 2)) / 2 ^ i = a / 2 ^ i + 2 ^ d * 2 := by
      rw [Nat.mul_comm (2 ^ i), Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    rw [h1, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]
    have h2 : (a / 2 ^ i + 2 ^ d * 2) % 2 = (a / 2 ^ i) % 2 := by omega
    rw [h2]
  · by_cases heq : i = k
    · subst heq
      rw [Nat.testBit_lt_two_pow ha, show decide (i = i) = true by simp, Bool.false_xor,
          Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
      have hdiv : (a + 2 ^ i) / 2 ^ i = 1 := by
        rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt ha]
      rw [hdiv]; rfl
    · have hgt : k < i := by omega
      have hneq : decide (k = i) = false := by simp [show k ≠ i by omega]
      have hlt1 : a < 2 ^ i := Nat.lt_trans ha (Nat.pow_lt_pow_right (by decide) hgt)
      have hlt2 : a + 2 ^ k < 2 ^ i := by
        have : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [hneq, Bool.xor_false, Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

theorem bitDot_xor_right (k a b c : Nat) :
    bitDot k a (b ^^^ c) = xor (bitDot k a b) (bitDot k a c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [bitDot, ih, Nat.shiftRight_xor_distrib, bit_and_xor_one]
    cases bitDot k a b <;> cases bitDot k a c <;>
      cases ((a >>> k) &&& 1 == 1) <;> cases ((b >>> k) &&& 1 == 1) <;>
      cases ((c >>> k) &&& 1 == 1) <;> rfl

theorem bitDot_xor_left (k a b c : Nat) :
    bitDot k (a ^^^ b) c = xor (bitDot k a c) (bitDot k b c) := by
  rw [bitDot_comm, bitDot_xor_right, bitDot_comm k c a, bitDot_comm k c b]

private theorem mod_mul_div_eq (x a b : Nat) : (x % (a * b)) / a = (x / a) % b := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have ha' : 0 < a := Nat.pos_of_ne_zero ha
      have hb' : 0 < b := Nat.pos_of_ne_zero hb
      have h1 : x = (x / a / b) * (a * b) + ((x / a) % b) * a + x % a := by
        have hd1 := Nat.div_add_mod x a
        have hd2 := Nat.div_add_mod (x / a) b
        grind
      have hlt : ((x / a) % b) * a + x % a < a * b := by
        have hm1 : (x / a) % b < b := Nat.mod_lt _ hb'
        have hm2 : x % a < a := Nat.mod_lt _ ha'
        have hle : ((x / a) % b + 1) * a ≤ b * a := Nat.mul_le_mul_right a hm1
        grind
      have hmod : x % (a * b) = ((x / a) % b) * a + x % a := by
        conv => lhs; rw [h1, Nat.add_assoc, Nat.mul_comm _ (a * b), Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt hlt
      rw [hmod, Nat.mul_comm ((x / a) % b) a, Nat.mul_add_div ha',
          Nat.div_eq_of_lt (Nat.mod_lt x ha'), Nat.add_zero]

theorem bitDot_congr_low (k a1 a2 b1 b2 : Nat)
    (ha : a1 % 2 ^ k = a2 % 2 ^ k) (hb : b1 % 2 ^ k = b2 % 2 ^ k) :
    bitDot k a1 b1 = bitDot k a2 b2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : ∀ x y, x % 2 ^ (k + 1) = y % 2 ^ (k + 1) →
        x % 2 ^ k = y % 2 ^ k ∧ (x >>> k) &&& 1 = (y >>> k) &&& 1 := by
      intro x y h
      constructor
      · have h1 : (x % 2 ^ (k + 1)) % 2 ^ k = x % 2 ^ k := by
          rw [Nat.pow_succ]; exact Nat.mod_mul_right_mod x (2 ^ k) 2
        have h2 : (y % 2 ^ (k + 1)) % 2 ^ k = y % 2 ^ k := by
          rw [Nat.pow_succ]; exact Nat.mod_mul_right_mod y (2 ^ k) 2
        rw [← h1, h, h2]
      · rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.and_one_is_mod, Nat.and_one_is_mod]
        have h1 : (x % 2 ^ (k + 1)) / 2 ^ k = (x / 2 ^ k) % 2 := by
          rw [Nat.pow_succ]; exact mod_mul_div_eq x (2 ^ k) 2
        have h2 : (y % 2 ^ (k + 1)) / 2 ^ k = (y / 2 ^ k) % 2 := by
          rw [Nat.pow_succ]; exact mod_mul_div_eq y (2 ^ k) 2
        rw [← h1, h, h2]
    have ha' := hstep a1 a2 ha; have hb' := hstep b1 b2 hb
    simp only [bitDot, ih ha'.1 hb'.1, ha'.2, hb'.2]

theorem bit_pow2_shift (q k : Nat) : ((2 ^ q >>> k) &&& 1 == 1) = (q == k) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  by_cases h : q = k
  · subst h; rw [Nat.div_self (Nat.two_pow_pos q)]; simp
  · rw [beq_false_of_ne h]
    rcases Nat.lt_or_gt_of_ne h with hlt | hgt
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlt)]; simp
    · obtain ⟨d, hd⟩ : ∃ d, q = k + (d + 1) := ⟨q - k - 1, by omega⟩
      rw [hd, Nat.pow_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k), Nat.pow_succ]
      have hmod : (2 ^ d * 2) % 2 = 0 := by omega
      rw [hmod]; simp

theorem bitDot_pow2 (n q r : Nat) (hq : q < n) :
    bitDot n (2 ^ q) r = (((r >>> q) &&& 1) == 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [bitDot, bit_pow2_shift]
    by_cases hqn : q = n
    · subst hqn
      have h0 : bitDot q (2 ^ q) r = false := by
        rw [bitDot_congr_low q (2 ^ q) 0 r r (by simp) rfl, bitDot_zero_left]
      simp [h0]
    · simp [beq_false_of_ne hqn, ih (by omega)]

def finXor {n : Nat} (a b : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩

theorem finXor_self {n : Nat} (a : Fin (2 ^ n)) : finXor a a = ⟨0, Nat.two_pow_pos n⟩ :=
  Fin.ext (Nat.xor_self a.val)

theorem finXor_zero_right {n : Nat} (a : Fin (2 ^ n)) :
    finXor a ⟨0, Nat.two_pow_pos n⟩ = a := Fin.ext (Nat.xor_zero a.val)

theorem finXor_zero_left {n : Nat} (a : Fin (2 ^ n)) :
    finXor ⟨0, Nat.two_pow_pos n⟩ a = a := Fin.ext (Nat.zero_xor a.val)

theorem finXor_comm {n : Nat} (a b : Fin (2 ^ n)) : finXor a b = finXor b a :=
  Fin.ext (Nat.xor_comm a.val b.val)

theorem finXor_assoc {n : Nat} (a b c : Fin (2 ^ n)) :
    finXor (finXor a b) c = finXor a (finXor b c) :=
  Fin.ext (Nat.xor_assoc a.val b.val c.val)

theorem finXor_cancel_right {n : Nat} (a b : Fin (2 ^ n)) :
    finXor (finXor a b) b = a := by
  rw [finXor_assoc, finXor_self, finXor_zero_right]

theorem finXor_eq_iff {n : Nat} (a b c : Fin (2 ^ n)) :
    finXor a b = c ↔ a = finXor c b :=
  ⟨fun h => by rw [← h, finXor_cancel_right], fun h => by rw [h, finXor_cancel_right]⟩

variable {R : Type u} [StarCommRing R]

/-- Standard n-qubit unsigned Pauli matrix `Z^z X^x` in `Mat R (2 ^ n)`. -/
def pauliMat (n : Nat) (z x : Fin (2 ^ n)) : Mat R (2 ^ n) :=
  fun r c => if c = finXor r x then signVal (bitDot n z.val r.val) else rzero

def pauliX (n : Nat) (q : Fin n) : Mat R (2 ^ n) :=
  pauliMat n ⟨0, Nat.two_pow_pos n⟩ ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩

def pauliZ (n : Nat) (q : Fin n) : Mat R (2 ^ n) :=
  pauliMat n ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩ ⟨0, Nat.two_pow_pos n⟩

theorem pauliMat_zero {n : Nat} :
    (pauliMat n ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩ : Mat R (2 ^ n)) = matId (2 ^ n) := by
  apply matExt; intro r c
  simp only [pauliMat, matId, finXor_zero_right, bitDot_zero_left, signVal_false]
  by_cases h : r = c
  · subst h; simp
  · simp [h, Ne.symm h]

theorem pauliMat_mul {n : Nat} (z1 x1 z2 x2 : Fin (2 ^ n)) :
    matMul (pauliMat n z1 x1 : Mat R (2 ^ n)) (pauliMat n z2 x2) =
      matSmul (signVal (bitDot n z2.val x1.val)) (pauliMat n (finXor z1 z2) (finXor x1 x2)) := by
  apply matExt; intro r c
  simp only [matMul, matSmul, pauliMat]
  rw [sumFin_single (finXor r x1)]
  · simp only [↓reduceIte]
    have heq : (c = finXor (finXor r x1) x2) ↔ (c = finXor r (finXor x1 x2)) := by rw [finXor_assoc]
    by_cases hc : c = finXor r (finXor x1 x2)
    · rw [if_pos (heq.mpr hc), if_pos hc]
      simp only [finXor]
      rw [signVal_mul, signVal_mul, bitDot_xor_right, bitDot_xor_left]
      congr 1
      cases bitDot n z1.val r.val <;> cases bitDot n z2.val r.val <;>
        cases bitDot n z2.val x1.val <;> rfl
    · rw [if_neg (fun h => hc (heq.mp h)), if_neg hc, rmul_zero, rmul_zero]
  · intro k hk; simp [hk, rzero_mul]

theorem pauliMat_dag {n : Nat} (z x : Fin (2 ^ n)) :
    matDag (pauliMat n z x : Mat R (2 ^ n)) =
      matSmul (signVal (bitDot n z.val x.val)) (pauliMat n z x) := by
  apply matExt; intro r c
  simp only [matDag, matSmul, pauliMat]
  have heq : (r = finXor c x) ↔ (c = finXor r x) :=
    ⟨fun h => by rw [h, finXor_cancel_right], fun h => by rw [h, finXor_cancel_right]⟩
  by_cases hc : c = finXor r x
  · rw [if_pos (heq.mpr hc), if_pos hc, signVal_star, signVal_mul]
    rw [congrArg Fin.val hc]; simp only [finXor]; rw [bitDot_xor_right]
    congr 1; cases bitDot n z.val r.val <;> cases bitDot n z.val x.val <;> rfl
  · rw [if_neg (fun h => hc (heq.mp h)), if_neg hc, StarCommRing.star_zero, rmul_zero]

theorem pauliMat_unitary {n : Nat} (z x : Fin (2 ^ n)) :
    IsUnitary (pauliMat n z x : Mat R (2 ^ n)) :=
  ⟨by rw [pauliMat_dag, matSmul_mul, pauliMat_mul, finXor_self, finXor_self, pauliMat_zero,
          matSmul_smul, signVal_sq, matSmul_one],
   by rw [pauliMat_dag, matMul_smul, pauliMat_mul, finXor_self, finXor_self, pauliMat_zero,
          matSmul_smul, signVal_sq, matSmul_one]⟩

theorem pauliMat_comm {n : Nat} (z1 x1 z2 x2 : Fin (2 ^ n)) :
    matMul (pauliMat n z1 x1 : Mat R (2 ^ n)) (pauliMat n z2 x2) =
      matSmul (signVal (xor (bitDot n z2.val x1.val) (bitDot n z1.val x2.val)))
              (matMul (pauliMat n z2 x2) (pauliMat n z1 x1)) := by
  rw [pauliMat_mul, pauliMat_mul, finXor_comm z2 z1, finXor_comm x2 x1, matSmul_smul, signVal_mul]
  congr 2; cases bitDot n z2.val x1.val <;> cases bitDot n z1.val x2.val <;> rfl

theorem pauliMat_conj_pauliMat {n : Nat} (z1 x1 z2 x2 : Fin (2 ^ n)) :
    matConj (pauliMat n z1 x1 : Mat R (2 ^ n)) (pauliMat n z2 x2) =
      matSmul (signVal (xor (bitDot n z2.val x1.val) (bitDot n z1.val x2.val)))
              (pauliMat n z2 x2) := by
  rw [matConj, pauliMat_comm z1 x1 z2 x2, matSmul_mul, matMul_assoc,
      (pauliMat_unitary z1 x1).2, matMul_id]

theorem pauliX_dag {n : Nat} (q : Fin n) : matDag (pauliX n q : Mat R (2 ^ n)) = pauliX n q := by
  simp only [pauliX, pauliMat_dag, bitDot_zero_left, signVal_false, matSmul_one]

theorem pauliZ_dag {n : Nat} (q : Fin n) : matDag (pauliZ n q : Mat R (2 ^ n)) = pauliZ n q := by
  simp only [pauliZ, pauliMat_dag, bitDot_zero_right, signVal_false, matSmul_one]

theorem pauliX_sq {n : Nat} (q : Fin n) :
    matMul (pauliX n q : Mat R (2 ^ n)) (pauliX n q) = matId (2 ^ n) := by
  have h := (pauliMat_unitary (R := R) (n := n) ⟨0, Nat.two_pow_pos n⟩
    ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩).2
  change matMul (pauliX n q) (matDag (pauliX n q)) = matId (2 ^ n) at h
  rwa [pauliX_dag] at h

theorem mapMat_pauliMat {S : Type v} [StarCommRing S] (f : StarRingHom R S)
    {n : Nat} (z x : Fin (2 ^ n)) : mapMat f (pauliMat n z x) = pauliMat n z x := by
  apply matExt; intro r c; simp only [mapMat, pauliMat]
  split
  · exact f.map_signVal _
  · exact f.map_zero

theorem mapMat_pauliX {S : Type v} [StarCommRing S] (f : StarRingHom R S)
    {n : Nat} (q : Fin n) : mapMat f (pauliX n q) = pauliX n q := mapMat_pauliMat f _ _

theorem mapMat_pauliZ {S : Type v} [StarCommRing S] (f : StarRingHom R S)
    {n : Nat} (q : Fin n) : mapMat f (pauliZ n q) = pauliZ n q := mapMat_pauliMat f _ _

/-- Projective n-qubit Pauli group `C_1(n)`. -/
def IsPauliProj {n : Nat} (U : Mat R (2 ^ n)) : Prop :=
  ∃ (z x : Fin (2 ^ n)) (α : R), IsUnitScalar α ∧ U = matSmul α (pauliMat n z x)

/-- Exact 0-indexed qubit Clifford hierarchy (`InCH k U` = `U ∈ C_{k+1}(n)`). -/
def InCH {n : Nat} : Nat → Mat R (2 ^ n) → Prop
  | 0, U => IsPauliProj U
  | k + 1, U => IsUnitary U ∧ ∀ P : Mat R (2 ^ n), IsPauliProj P → InCH k (matConj U P)

def InCInf {n : Nat} (U : Mat R (2 ^ n)) : Prop := ∃ k : Nat, InCH k U

theorem isPauliProj_pauliMat {n : Nat} (z x : Fin (2 ^ n)) :
    IsPauliProj (pauliMat n z x : Mat R (2 ^ n)) :=
  ⟨z, x, rone, isUnitScalar_one, (matSmul_one _).symm⟩

theorem isPauliProj_pauliX {n : Nat} (q : Fin n) : IsPauliProj (pauliX n q : Mat R (2 ^ n)) :=
  isPauliProj_pauliMat _ _

theorem isPauliProj_pauliZ {n : Nat} (q : Fin n) : IsPauliProj (pauliZ n q : Mat R (2 ^ n)) :=
  isPauliProj_pauliMat _ _

theorem isPauliProj_id {n : Nat} : IsPauliProj (matId (2 ^ n) : Mat R (2 ^ n)) := by
  rw [← pauliMat_zero]; exact isPauliProj_pauliMat _ _

theorem isPauliProj_unitary {n : Nat} {U : Mat R (2 ^ n)} (h : IsPauliProj U) : IsUnitary U := by
  rcases h with ⟨z, x, α, hα, rfl⟩; exact isUnitary_smul hα (pauliMat_unitary z x)

theorem isPauliProj_smul {n : Nat} {α : R} {U : Mat R (2 ^ n)}
    (hα : IsUnitScalar α) (hU : IsPauliProj U) : IsPauliProj (matSmul α U) := by
  rcases hU with ⟨z, x, β, hβ, rfl⟩
  exact ⟨z, x, rmul α β, isUnitScalar_mul hα hβ, matSmul_smul α β _⟩

theorem isPauliProj_neg {n : Nat} {U : Mat R (2 ^ n)} (hU : IsPauliProj U) :
    IsPauliProj (matNeg U) := by
  rw [matNeg_eq_smul]; exact isPauliProj_smul (isUnitScalar_neg isUnitScalar_one) hU

theorem isPauliProj_mul {n : Nat} {A B : Mat R (2 ^ n)}
    (hA : IsPauliProj A) (hB : IsPauliProj B) : IsPauliProj (matMul A B) := by
  rcases hA with ⟨z1, x1, α, hα, rfl⟩; rcases hB with ⟨z2, x2, β, hβ, rfl⟩
  rw [matSmul_mul, matMul_smul, pauliMat_mul, matSmul_smul, matSmul_smul]
  exact ⟨finXor z1 z2, finXor x1 x2, rmul (rmul α β) (signVal (bitDot n z2.val x1.val)),
         isUnitScalar_mul (isUnitScalar_mul hα hβ) (isUnitScalar_signVal _),
         by rw [CommRingTwoCancel.mul_assoc]⟩

theorem isPauliProj_dag {n : Nat} {A : Mat R (2 ^ n)} (hA : IsPauliProj A) :
    IsPauliProj (matDag A) := by
  rcases hA with ⟨z, x, α, hα, rfl⟩
  rw [matDag_smul, pauliMat_dag, matSmul_smul]
  exact ⟨z, x, rmul (rstar α) (signVal (bitDot n z.val x.val)),
         isUnitScalar_mul (isUnitScalar_star hα) (isUnitScalar_signVal _), rfl⟩

theorem isPauliProj_comm {n : Nat} {A B : Mat R (2 ^ n)}
    (hA : IsPauliProj A) (hB : IsPauliProj B) :
    matMul A B = matMul B A ∨ matMul A B = matNeg (matMul B A) := by
  rcases hA with ⟨z1, x1, α, _, rfl⟩; rcases hB with ⟨z2, x2, β, _, rfl⟩
  rw [matSmul_mul, matMul_smul, matSmul_smul, matSmul_mul, matMul_smul, matSmul_smul,
      CommRingTwoCancel.mul_comm β α, pauliMat_comm z1 x1 z2 x2,
      matSmul_smul, CommRingTwoCancel.mul_comm (rmul α β), ← matSmul_smul]
  cases xor (bitDot n z2.val x1.val) (bitDot n z1.val x2.val)
  · left; rw [signVal_false, matSmul_one]
  · right; rw [signVal_true, ← matNeg_eq_smul]

theorem not_isPauliProj_of_two_nonzero_row0 {n : Nat} {U : Mat R (2 ^ n)}
    (c1 c2 : Fin (2 ^ n)) (hne : c1 ≠ c2)
    (h1 : U ⟨0, Nat.two_pow_pos n⟩ c1 ≠ rzero)
    (h2 : U ⟨0, Nat.two_pow_pos n⟩ c2 ≠ rzero) : ¬ IsPauliProj U := by
  intro ⟨z, x, α, _, hU⟩
  have h1' : (matSmul α (pauliMat n z x)) ⟨0, Nat.two_pow_pos n⟩ c1 ≠ rzero := by rw [← hU]; exact h1
  have h2' : (matSmul α (pauliMat n z x)) ⟨0, Nat.two_pow_pos n⟩ c2 ≠ rzero := by rw [← hU]; exact h2
  simp only [matSmul, pauliMat, finXor_zero_left] at h1' h2'
  have hc1 : c1 = x := by
    by_cases h : c1 = x
    · exact h
    · simp [h, rmul_zero] at h1'
  have hc2 : c2 = x := by
    by_cases h : c2 = x
    · exact h
    · simp [h, rmul_zero] at h2'
  exact hne (hc1.trans hc2.symm)

theorem pauliMat_eq_smul_id_iff {n : Nat} {z x : Fin (2 ^ n)} {α : R}
    (h : matSmul α (pauliMat n z x) = matId (2 ^ n)) :
    z = ⟨0, Nat.two_pow_pos n⟩ ∧ x = ⟨0, Nat.two_pow_pos n⟩ := by
  have hx : x = ⟨0, Nat.two_pow_pos n⟩ := by
    have h00 := congrFun (congrFun h ⟨0, Nat.two_pow_pos n⟩) ⟨0, Nat.two_pow_pos n⟩
    simp only [matSmul, pauliMat, matId, finXor_zero_left, ↓reduceIte] at h00
    by_cases hxe : x = ⟨0, Nat.two_pow_pos n⟩
    · exact hxe
    · simp only [Ne.symm hxe, ↓reduceIte, rmul_zero] at h00
      exact absurd h00.symm StarCommRing.one_ne_zero
  subst hx
  have h00 := congrFun (congrFun h ⟨0, Nat.two_pow_pos n⟩) ⟨0, Nat.two_pow_pos n⟩
  simp only [matSmul, pauliMat, matId, finXor_zero_right, bitDot_zero_right,
             signVal_false, ↓reduceIte, rmul_one] at h00
  subst h00
  refine ⟨?_, rfl⟩
  apply Fin.ext
  have hbit : ∀ q : Nat, q < n → ((z.val >>> q) &&& 1) = 0 := by
    intro q hq
    let rq : Fin (2 ^ n) := ⟨2 ^ q, Nat.pow_lt_pow_right (by decide) hq⟩
    have hrr := congrFun (congrFun h rq) rq
    simp only [matSmul, pauliMat, matId, finXor_zero_right, ↓reduceIte,
               CommRingTwoCancel.one_mul] at hrr
    have hb : bitDot n z.val rq.val = false := signVal_injective hrr
    rw [bitDot_comm, bitDot_pow2 n q z.val hq] at hb
    have hmod : (z.val >>> q) &&& 1 = (z.val >>> q) % 2 := Nat.and_one_is_mod _
    have hcases : (z.val >>> q) &&& 1 = 0 ∨ (z.val >>> q) &&& 1 = 1 := by omega
    rcases hcases with h0 | h1
    · exact h0
    · simp [h1] at hb
  have hzero : ∀ k (m : Nat), m < 2 ^ k → (∀ q, q < k → ((m >>> q) &&& 1) = 0) → m = 0 := by
    intro k; induction k with
    | zero => intro m hm _; omega
    | succ k ih =>
      intro m hm hq
      have hm0 : m % 2 = 0 := by
        have := hq 0 (Nat.zero_lt_succ k)
        rwa [Nat.shiftRight_zero, Nat.and_one_is_mod] at this
      have hdiv : m / 2 = 0 := by
        apply ih (m / 2) (by rw [Nat.pow_succ] at hm; omega)
        intro q hqk
        have := hq (q + 1) (Nat.succ_lt_succ hqk)
        rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul] at this
        rwa [Nat.shiftRight_eq_div_pow]
      omega
  exact hzero n z.val z.isLt hbit

theorem inCH_smul {n : Nat} : ∀ k {α : R} {U : Mat R (2 ^ n)},
    IsUnitScalar α → InCH k U → InCH k (matSmul α U)
  | 0, _, _, hα, hU => isPauliProj_smul hα hU
  | _ + 1, α, U, hα, hU =>
    ⟨isUnitary_smul hα hU.1, fun P hP => by rw [matConj_smul_left hα]; exact hU.2 P hP⟩

theorem inCH_succ_iff_pauliMat {n : Nat} (k : Nat) (U : Mat R (2 ^ n)) :
    InCH (k + 1) U ↔ IsUnitary U ∧ ∀ z x : Fin (2 ^ n), InCH k (matConj U (pauliMat n z x)) := by
  constructor
  · intro ⟨hU, h⟩; exact ⟨hU, fun z x => h _ (isPauliProj_pauliMat z x)⟩
  · intro ⟨hU, h⟩
    refine ⟨hU, fun P hP => ?_⟩
    rcases hP with ⟨z, x, α, hα, rfl⟩
    rw [matConj_smul_right]; exact inCH_smul k hα (h z x)

theorem inC2_id {n : Nat} : InCH 1 (matId (2 ^ n) : Mat R (2 ^ n)) :=
  ⟨isUnitary_id, fun P hP => by rw [matConj, matDag_id, matId_mul, matMul_id]; exact hP⟩

theorem inC2_mul {n : Nat} {A B : Mat R (2 ^ n)}
    (hA : InCH 1 A) (hB : InCH 1 B) : InCH 1 (matMul A B) :=
  ⟨isUnitary_mul hA.1 hB.1, fun P hP => by rw [matConj_comp]; exact hA.2 _ (hB.2 P hP)⟩

private theorem fin_surj_of_inj {m : Nat} (f : Fin m → Fin m)
    (hinj : ∀ a b, f a = f b → a = b) : ∀ y : Fin m, ∃ x : Fin m, f x = y := by
  induction m with
  | zero => intro y; exact Fin.elim0 y
  | succ m ih =>
    intro y
    by_cases hy : y = f (Fin.last m)
    · exact ⟨Fin.last m, hy.symm⟩
    · let sw (z : Fin (m + 1)) : Fin (m + 1) :=
        if z = Fin.last m then f (Fin.last m)
        else if z = f (Fin.last m) then Fin.last m
        else z
      have hsw_inv : ∀ z, sw (sw z) = z := by
        intro z; simp only [sw]
        by_cases h1 : z = Fin.last m
        · subst h1; by_cases h2 : f (Fin.last m) = Fin.last m <;> simp [h2]
        · by_cases h2 : z = f (Fin.last m)
          · subst h2; simp [h1]
          · simp [h1, h2]
      have hsw_inj : ∀ a b, sw a = sw b → a = b := fun a b h => by
        have := congrArg sw h; rwa [hsw_inv, hsw_inv] at this
      have hg_lt : ∀ i : Fin m, (sw (f i.castSucc)).val < m := by
        intro i
        have hne : f i.castSucc ≠ f (Fin.last m) := fun heq => by
          have hv := congrArg Fin.val (hinj _ _ heq); have := i.isLt; simp at hv; omega
        have hne_last : sw (f i.castSucc) ≠ Fin.last m := fun heq => by
          have h1 := congrArg sw heq; rw [hsw_inv] at h1
          simp only [sw, ↓reduceIte] at h1; exact hne h1
        have hlt := (sw (f i.castSucc)).isLt
        have hnv : (sw (f i.castSucc)).val ≠ m := fun hv => hne_last (Fin.ext hv)
        omega
      let g (i : Fin m) : Fin m := ⟨(sw (f i.castSucc)).val, hg_lt i⟩
      have hginj : ∀ a b, g a = g b → a = b := fun a b hab => by
        have h1 : sw (f a.castSucc) = sw (f b.castSucc) := Fin.ext (by simpa [g] using congrArg Fin.val hab)
        exact Fin.ext (by simpa using congrArg Fin.val (hinj _ _ (hsw_inj _ _ h1)))
      have hsy_lt : (sw y).val < m := by
        have hne_last : sw y ≠ Fin.last m := fun heq => by
          have h1 := congrArg sw heq; rw [hsw_inv] at h1
          simp only [sw, ↓reduceIte] at h1; exact hy h1
        have hlt := (sw y).isLt
        have hnv : (sw y).val ≠ m := fun hv => hne_last (Fin.ext hv)
        omega
      obtain ⟨x, hx⟩ := ih g hginj ⟨(sw y).val, hsy_lt⟩
      exact ⟨x.castSucc, hsw_inj _ _ (Fin.ext (by simpa [g] using congrArg Fin.val hx))⟩

theorem inC2_dag {n : Nat} {U : Mat R (2 ^ n)} (hU : InCH 1 U) : InCH 1 (matDag U) := by
  rw [inCH_succ_iff_pauliMat]
  refine ⟨isUnitary_dag hU.1, fun z' x' => ?_⟩
  let N := 2 ^ n
  have hNpos : 0 < N := Nat.two_pow_pos n
  let dec (k : Fin (N * N)) : Fin N × Fin N :=
    (⟨k.val / N, Nat.div_lt_of_lt_mul k.isLt⟩, ⟨k.val % N, Nat.mod_lt k.val hNpos⟩)
  let enc (p : Fin N × Fin N) : Fin (N * N) :=
    ⟨p.1.val * N + p.2.val, by
      have h1 : (p.1.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N p.1.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; have := p.2.isLt; omega⟩
  have hdec_enc : ∀ p, dec (enc p) = p := fun ⟨a, b⟩ => Prod.ext
    (Fin.ext (by simp only [dec, enc]; rw [Nat.mul_comm, Nat.mul_add_div hNpos, Nat.div_eq_of_lt b.isLt, Nat.add_zero]))
    (Fin.ext (by simp only [dec, enc]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]))
  have henc_dec : ∀ k, enc (dec k) = k := fun k =>
    Fin.ext (by simp only [dec, enc]; rw [Nat.mul_comm]; exact Nat.div_add_mod k.val N)
  have hex : ∀ k : Fin (N * N), ∃ m : Fin (N * N), ∃ α : R, IsUnitScalar α ∧
      matConj U (pauliMat n (dec k).1 (dec k).2) = matSmul α (pauliMat n (dec m).1 (dec m).2) := by
    intro k
    rcases hU.2 _ (isPauliProj_pauliMat (dec k).1 (dec k).2) with ⟨zm, xm, α, hα, heq⟩
    exact ⟨enc (zm, xm), α, hα, by rw [hdec_enc]; exact heq⟩
  let f (k : Fin (N * N)) : Fin (N * N) := Classical.choose (hex k)
  have hf_spec : ∀ k, ∃ α : R, IsUnitScalar α ∧
      matConj U (pauliMat n (dec k).1 (dec k).2) = matSmul α (pauliMat n (dec (f k)).1 (dec (f k)).2) :=
    fun k => Classical.choose_spec (hex k)
  have hf_inj : ∀ k1 k2, f k1 = f k2 → k1 = k2 := by
    intro k1 k2 hfk
    rcases hf_spec k1 with ⟨α1, hα1, heq1⟩
    rcases hf_spec k2 with ⟨α2, hα2, heq2⟩
    rw [hfk] at heq1
    let P1 : Mat R (2 ^ n) := pauliMat n (dec k1).1 (dec k1).2
    let P2 : Mat R (2 ^ n) := pauliMat n (dec k2).1 (dec k2).2
    have hprod : matConj U (matMul P1 (matDag P2)) = matSmul (rmul α1 (rstar α2)) (matId (2 ^ n)) := by
      rw [matConj_mul hU.1, ← matConj_dag_eq, heq1, heq2, matDag_smul,
          matSmul_mul, matMul_smul, matSmul_smul, (pauliMat_unitary _ _).2]
    have hcancel := congrArg (matConj (matDag U)) hprod
    rw [matConj_dag_cancel hU.1, matConj_smul_right, matConj_id (isUnitary_dag hU.1)] at hcancel
    have hP12 : matMul P1 (matDag P2) =
        matSmul (rmul (signVal (bitDot n (dec k2).1.val (dec k2).2.val))
                      (signVal (bitDot n (dec k2).1.val (dec k1).2.val)))
                (pauliMat n (finXor (dec k1).1 (dec k2).1) (finXor (dec k1).2 (dec k2).2)) := by
      simp only [P1, P2, pauliMat_dag, matMul_smul, pauliMat_mul, matSmul_smul]
    rw [hP12] at hcancel
    have hsc := congrArg (matSmul (rstar (rmul α1 (rstar α2)))) hcancel
    rw [matSmul_smul, matSmul_smul] at hsc
    have hu : IsUnitScalar (rmul α1 (rstar α2)) := isUnitScalar_mul hα1 (isUnitScalar_star hα2)
    rw [hu, matSmul_one] at hsc
    have ⟨hz, hx⟩ := pauliMat_eq_smul_id_iff hsc
    have hz' : (dec k1).1 = (dec k2).1 := by
      have := (finXor_eq_iff (dec k1).1 (dec k2).1 ⟨0, Nat.two_pow_pos n⟩).mp hz
      rwa [finXor_zero_left] at this
    have hx' : (dec k1).2 = (dec k2).2 := by
      have := (finXor_eq_iff (dec k1).2 (dec k2).2 ⟨0, Nat.two_pow_pos n⟩).mp hx
      rwa [finXor_zero_left] at this
    rw [← henc_dec k1, ← henc_dec k2, Prod.ext hz' hx']
  obtain ⟨k, hk⟩ := fin_surj_of_inj f hf_inj (enc (z', x'))
  rcases hf_spec k with ⟨α, hα, heq⟩
  rw [hk, hdec_enc] at heq
  have hinv := congrArg (matConj (matDag U)) heq
  rw [matConj_dag_cancel hU.1, matConj_smul_right] at hinv
  have hres := congrArg (matSmul (rstar α)) hinv
  rw [matSmul_smul, hα, matSmul_one] at hres
  exact ⟨(dec k).1, (dec k).2, rstar α, isUnitScalar_star hα, hres.symm⟩

theorem c1_sub_c2 {n : Nat} {P : Mat R (2 ^ n)} (hP : IsPauliProj P) : InCH 1 P :=
  ⟨isPauliProj_unitary hP, fun _ hQ =>
    isPauliProj_mul (isPauliProj_mul hP hQ) (isPauliProj_dag hP)⟩

theorem inCH_mono {n : Nat} : ∀ k {U : Mat R (2 ^ n)}, InCH k U → InCH (k + 1) U
  | 0, _, h => c1_sub_c2 h
  | k + 1, _, h => ⟨h.1, fun P hP => inCH_mono k (h.2 P hP)⟩

theorem clifford_invariance {n : Nat} :
    ∀ k {C1 U C2 : Mat R (2 ^ n)},
      InCH 1 C1 → InCH (k + 1) U → InCH 1 C2 →
      InCH (k + 1) (matMul (matMul C1 U) C2)
  | 0, _, _, _, hC1, hU, hC2 => inC2_mul (inC2_mul hC1 hU) hC2
  | k + 1, C1, U, C2, hC1, hU, hC2 => by
    refine ⟨isUnitary_mul (isUnitary_mul hC1.1 hU.1) hC2.1, fun P hP => ?_⟩
    rw [matConj_comp, matConj_comp]
    exact clifford_invariance k hC1 (hU.2 _ (hC2.2 P hP)) (inC2_dag hC1)

theorem clifford_mul_left {n : Nat} (k : Nat) {C U : Mat R (2 ^ n)}
    (hC : InCH 1 C) (hU : InCH (k + 1) U) : InCH (k + 1) (matMul C U) := by
  have h := clifford_invariance k hC hU inC2_id; rwa [matMul_id] at h

theorem clifford_mul_left_iff {n : Nat} (k : Nat) {C U : Mat R (2 ^ n)} (hC : InCH 1 C) :
    InCH (k + 1) (matMul C U) ↔ InCH (k + 1) U := by
  constructor
  · intro h
    have h2 := clifford_mul_left k (inC2_dag hC) h
    rwa [← matMul_assoc, hC.1.1, matId_mul] at h2
  · exact clifford_mul_left k hC

private theorem split_top_bit {k m : Nat} (hge : 2 ^ k ≤ m) (hlt : m < 2 ^ (k + 1)) :
    m = (m % 2 ^ k) ^^^ 2 ^ k := by
  have hlt2 : m < 2 ^ k + 2 ^ k := by rw [Nat.pow_succ] at hlt; omega
  have hlo : m % 2 ^ k < 2 ^ k := Nat.mod_lt m (Nat.two_pow_pos k)
  have hmod : m % 2 ^ k = m - 2 ^ k := by
    have h1 : m = 2 ^ k + (m - 2 ^ k) := by omega
    conv => lhs; rw [h1]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hadd : m = m % 2 ^ k + 2 ^ k := by omega
  conv => lhs; rw [hadd]
  exact add_pow2_eq_xor k (m % 2 ^ k) hlo

theorem pauliMat_gen_induction {n : Nat} {U : Mat R (2 ^ n)} (hU : IsUnitary U)
    (S : Mat R (2 ^ n) → Prop) (hId : S (matId (2 ^ n)))
    (hMul : ∀ A B, S A → S B → S (matMul A B))
    (hX : ∀ q : Fin n, S (matConj U (pauliX n q)))
    (hZ : ∀ q : Fin n, S (matConj U (pauliZ n q))) :
    ∀ z x : Fin (2 ^ n), S (matConj U (pauliMat n z x)) := by
  have hZpart : ∀ k (hk : k ≤ n) (z : Nat) (hz : z < 2 ^ k),
      S (matConj U (pauliMat n ⟨z, Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) hk)⟩
                             ⟨0, Nat.two_pow_pos n⟩)) := by
    intro k; induction k with
    | zero =>
      intro _ z hz
      have hz0 : z = 0 := by omega
      subst hz0
      rw [pauliMat_zero, matConj_id hU]; exact hId
    | succ k ih =>
      intro hk z hz
      let zlo := z % 2 ^ k; have hzlo : zlo < 2 ^ k := Nat.mod_lt z (Nat.two_pow_pos k)
      by_cases hhi : z < 2 ^ k
      · exact ih (by omega) z hhi
      · have hmul_z :
            (pauliMat n ⟨z, Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) hk)⟩
                        ⟨0, Nat.two_pow_pos n⟩ : Mat R (2 ^ n)) =
            matMul (pauliMat n ⟨zlo, Nat.lt_of_lt_of_le hzlo (Nat.pow_le_pow_right (by decide) (by omega))⟩
                               ⟨0, Nat.two_pow_pos n⟩) (pauliZ n ⟨k, by omega⟩) := by
          simp only [pauliZ, pauliMat_mul, bitDot_zero_right, signVal_false, matSmul_one]
          congr 1
          · exact Fin.ext (split_top_bit (k := k) (m := z) (by omega) hz)
          · exact Fin.ext (Nat.xor_self 0).symm
        rw [hmul_z, matConj_mul hU]
        exact hMul _ _ (ih (by omega) zlo hzlo) (hZ ⟨k, by omega⟩)
  have hXpart : ∀ k (hk : k ≤ n) (x : Nat) (hx : x < 2 ^ k),
      S (matConj U (pauliMat n ⟨0, Nat.two_pow_pos n⟩
                             ⟨x, Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hk)⟩)) := by
    intro k; induction k with
    | zero =>
      intro _ x hx
      have hx0 : x = 0 := by omega
      subst hx0
      rw [pauliMat_zero, matConj_id hU]; exact hId
    | succ k ih =>
      intro hk x hx
      let xlo := x % 2 ^ k; have hxlo : xlo < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
      by_cases hhi : x < 2 ^ k
      · exact ih (by omega) x hhi
      · have hmul_x :
            (pauliMat n ⟨0, Nat.two_pow_pos n⟩
                        ⟨x, Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hk)⟩ : Mat R (2 ^ n)) =
            matMul (pauliMat n ⟨0, Nat.two_pow_pos n⟩
                               ⟨xlo, Nat.lt_of_lt_of_le hxlo (Nat.pow_le_pow_right (by decide) (by omega))⟩)
                   (pauliX n ⟨k, by omega⟩) := by
          simp only [pauliX, pauliMat_mul, bitDot_zero_left, signVal_false, matSmul_one]
          congr 1
          · exact Fin.ext (Nat.xor_self 0).symm
          · exact Fin.ext (split_top_bit (k := k) (m := x) (by omega) hx)
        rw [hmul_x, matConj_mul hU]
        exact hMul _ _ (ih (by omega) xlo hxlo) (hX ⟨k, by omega⟩)
  intro z x
  have hzx : (pauliMat n z x : Mat R (2 ^ n)) =
      matMul (pauliMat n z ⟨0, Nat.two_pow_pos n⟩) (pauliMat n ⟨0, Nat.two_pow_pos n⟩ x) := by
    rw [pauliMat_mul, bitDot_zero_left, signVal_false, matSmul_one]
    congr 1; exact (finXor_zero_right z).symm; exact (finXor_zero_left x).symm
  rw [hzx, matConj_mul hU]
  exact hMul _ _ (hZpart n (Nat.le_refl n) z.val z.isLt) (hXpart n (Nat.le_refl n) x.val x.isLt)

theorem inC2_of_generators {n : Nat} {U : Mat R (2 ^ n)} (hU : IsUnitary U)
    (hX : ∀ q : Fin n, IsPauliProj (matConj U (pauliX n q)))
    (hZ : ∀ q : Fin n, IsPauliProj (matConj U (pauliZ n q))) : InCH 1 U := by
  rw [inCH_succ_iff_pauliMat]
  exact ⟨hU, pauliMat_gen_induction hU IsPauliProj isPauliProj_id (fun _ _ => isPauliProj_mul) hX hZ⟩

theorem inC3_of_generators {n : Nat} {U : Mat R (2 ^ n)} (hU : IsUnitary U)
    (hX : ∀ q : Fin n, InCH 1 (matConj U (pauliX n q)))
    (hZ : ∀ q : Fin n, InCH 1 (matConj U (pauliZ n q))) : InCH 2 U := by
  rw [inCH_succ_iff_pauliMat]
  exact ⟨hU, pauliMat_gen_induction hU (InCH 1) inC2_id (fun _ _ => inC2_mul) hX hZ⟩

private def packBits {n : Nat} : (k : Nat) → (k ≤ n) → (Fin n → Bool) → Nat
  | 0, _, _ => 0
  | k + 1, hk, f => packBits k (by omega) f + if f ⟨k, hk⟩ then 2 ^ k else 0

theorem isPauliProj_iff_comm_gens {n : Nat} {U : Mat R (2 ^ n)} (hU : IsUnitary U) :
    IsPauliProj U ↔
      (∀ q : Fin n,
        (matConj U (pauliX n q) = pauliX n q ∨ matConj U (pauliX n q) = matNeg (pauliX n q)) ∧
        (matConj U (pauliZ n q) = pauliZ n q ∨ matConj U (pauliZ n q) = matNeg (pauliZ n q))) := by
  constructor
  · intro ⟨z, x, α, hα, hUeq⟩ q
    subst hUeq
    rw [matConj_smul_left hα, matConj_smul_left hα]
    constructor
    · simp only [pauliX, pauliMat_conj_pauliMat]
      cases xor (bitDot n 0 x.val) (bitDot n z.val (2 ^ q.val))
      · left; rw [signVal_false, matSmul_one]
      · right; rw [signVal_true, ← matNeg_eq_smul]
    · simp only [pauliZ, pauliMat_conj_pauliMat]
      cases xor (bitDot n (2 ^ q.val) x.val) (bitDot n z.val 0)
      · left; rw [signVal_false, matSmul_one]
      · right; rw [signVal_true, ← matNeg_eq_smul]
  · intro hgens
    have hz_ex : ∀ q : Fin n, ∃ b : Bool,
        matConj U (pauliX n q) = matSmul (signVal b) (pauliX n q) := fun q => by
      rcases (hgens q).1 with h | h
      · exact ⟨false, by rw [signVal_false, matSmul_one]; exact h⟩
      · exact ⟨true, by rw [signVal_true, ← matNeg_eq_smul]; exact h⟩
    have hx_ex : ∀ q : Fin n, ∃ b : Bool,
        matConj U (pauliZ n q) = matSmul (signVal b) (pauliZ n q) := fun q => by
      rcases (hgens q).2 with h | h
      · exact ⟨false, by rw [signVal_false, matSmul_one]; exact h⟩
      · exact ⟨true, by rw [signVal_true, ← matNeg_eq_smul]; exact h⟩
    let zb (q : Fin n) : Bool := Classical.choose (hz_ex q)
    let xb (q : Fin n) : Bool := Classical.choose (hx_ex q)
    have hzb : ∀ q : Fin n, matConj U (pauliX n q) = matSmul (signVal (zb q)) (pauliX n q) :=
      fun q => Classical.choose_spec (hz_ex q)
    have hxb : ∀ q : Fin n, matConj U (pauliZ n q) = matSmul (signVal (xb q)) (pauliZ n q) :=
      fun q => Classical.choose_spec (hx_ex q)
    have hpack_lt : ∀ k (hk : k ≤ n) (f : Fin n → Bool), packBits k hk f < 2 ^ k := by
      intro k; induction k with
      | zero => intro _ _; simp [packBits]
      | succ k ih => intro hk f; simp only [packBits, Nat.pow_succ]; have := ih (by omega) f; split <;> omega
    have hpack_bit : ∀ k (hk : k ≤ n) (f : Fin n → Bool) (q : Fin n), q.val < k →
        (((packBits k hk f >>> q.val) &&& 1) == 1) = f q := by
      intro k; induction k with
      | zero => intro _ _ _ hq; omega
      | succ k ih =>
        intro hk f q hq; simp only [packBits]
        have hlo_lt := hpack_lt k (by omega) f
        by_cases hqk : q.val = k
        · have hqeq : q = ⟨k, hk⟩ := Fin.ext hqk; subst hqeq
          rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
          split
          · rename_i htrue
            have hdiv : (packBits k (by omega) f + 2 ^ k) / 2 ^ k = 1 := by
              rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlo_lt]
            rw [hdiv, htrue]; rfl
          · rename_i hfalse
            rw [Nat.add_zero, Nat.div_eq_of_lt hlo_lt]
            cases hf : f ⟨k, hk⟩
            · rfl
            · exact absurd hf hfalse
        · have hqlt : q.val < k := by omega
          have hadd_bit : ∀ m : Nat, (((m + 2 ^ k) >>> q.val) &&& 1) = ((m >>> q.val) &&& 1) := by
            intro m
            obtain ⟨d, hd⟩ : ∃ d, k = q.val + (d + 1) := ⟨k - q.val - 1, by omega⟩
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
                Nat.and_one_is_mod, Nat.and_one_is_mod, hd, Nat.pow_add, Nat.pow_succ]
            have h1 : (m + 2 ^ q.val * (2 ^ d * 2)) / 2 ^ q.val = m / 2 ^ q.val + 2 ^ d * 2 := by
              rw [Nat.mul_comm (2 ^ q.val), Nat.add_mul_div_right _ _ (Nat.two_pow_pos q.val)]
            rw [h1]; omega
          split
          · rw [hadd_bit, ih (by omega) f q hqlt]
          · rw [Nat.add_zero, ih (by omega) f q hqlt]
    let z : Fin (2 ^ n) := ⟨packBits n (Nat.le_refl n) zb, hpack_lt n (Nat.le_refl n) zb⟩
    let x : Fin (2 ^ n) := ⟨packBits n (Nat.le_refl n) xb, hpack_lt n (Nat.le_refl n) xb⟩
    let P : Mat R (2 ^ n) := pauliMat n z x
    let W : Mat R (2 ^ n) := matMul (matDag P) U
    have hW_unit : IsUnitary W := isUnitary_mul (isUnitary_dag (pauliMat_unitary z x)) hU
    have hWZ : ∀ q : Fin n, matMul W (pauliZ n q) = matMul (pauliZ n q) W := by
      intro q; rw [← matConj_eq_iff_mul_eq hW_unit]; simp only [W]
      rw [matConj_comp, hxb q, matConj_smul_right]
      simp only [P, pauliMat_dag, matConj_smul_left (isUnitScalar_signVal _),
                 pauliZ, pauliMat_conj_pauliMat, matSmul_smul,
                 bitDot_zero_right, Bool.xor_false, bitDot_pow2 n q.val x.val q.isLt]
      rw [hpack_bit n (Nat.le_refl n) xb q q.isLt, signVal_sq, matSmul_one]
    have hWX : ∀ q : Fin n, matMul W (pauliX n q) = matMul (pauliX n q) W := by
      intro q; rw [← matConj_eq_iff_mul_eq hW_unit]; simp only [W]
      rw [matConj_comp, hzb q, matConj_smul_right]
      simp only [P, pauliMat_dag, matConj_smul_left (isUnitScalar_signVal _),
                 pauliX, pauliMat_conj_pauliMat, matSmul_smul,
                 bitDot_zero_left, Bool.false_xor, bitDot_comm n z.val (2 ^ q.val),
                 bitDot_pow2 n q.val z.val q.isLt]
      rw [hpack_bit n (Nat.le_refl n) zb q q.isLt, signVal_sq, matSmul_one]
    have hW_diag : ∀ r c : Fin (2 ^ n), r ≠ c → W r c = rzero := by
      intro r c hne
      have hdiff : ∀ k (a b : Nat), a < 2 ^ k → b < 2 ^ k → a ≠ b →
          ∃ q, q < k ∧ ((a >>> q) &&& 1) ≠ ((b >>> q) &&& 1) := by
        intro k; induction k with
        | zero => intro a b ha hb hne; omega
        | succ k ih =>
          intro a b ha hb hne
          by_cases h0 : a % 2 ≠ b % 2
          · exact ⟨0, Nat.zero_lt_succ k, by rw [Nat.shiftRight_zero, Nat.shiftRight_zero, Nat.and_one_is_mod, Nat.and_one_is_mod]; exact h0⟩
          · obtain ⟨q, hqk, hqdiff⟩ := ih (a / 2) (b / 2) (by rw [Nat.pow_succ] at ha; omega) (by rw [Nat.pow_succ] at hb; omega) (by omega)
            refine ⟨q + 1, Nat.succ_lt_succ hqk, ?_⟩
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm,
                ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
            rwa [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hqdiff
      obtain ⟨q, hqn, hqdiff⟩ := hdiff n r.val c.val r.isLt c.isLt (fun h => hne (Fin.ext h))
      have hrc := congrFun (congrFun (hWZ ⟨q, hqn⟩) r) c
      simp only [matMul, pauliZ, pauliMat, finXor_zero_right] at hrc
      rw [sumFin_single c, sumFin_single r] at hrc
      · simp only [↓reduceIte, bitDot_pow2 n q r.val hqn, bitDot_pow2 n q c.val hqn] at hrc
        have hr2 : (r.val >>> q) &&& 1 = 0 ∨ (r.val >>> q) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
        have hc2 : (c.val >>> q) &&& 1 = 0 ∨ (c.val >>> q) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
        rcases hr2 with hr2 | hr2 <;> rcases hc2 with hc2 | hc2
        · exact absurd (hr2.trans hc2.symm) hqdiff
        · rw [hr2, hc2] at hrc
          simp only [show (0 == 1) = false by decide, show (1 == 1) = true by decide,
                     signVal_false, signVal_true, rmul_neg_one, CommRingTwoCancel.one_mul] at hrc
          exact eq_zero_of_eq_neg hrc.symm
        · rw [hr2, hc2] at hrc
          simp only [show (0 == 1) = false by decide, show (1 == 1) = true by decide,
                     signVal_false, signVal_true, rmul_one, rneg_one_mul] at hrc
          exact eq_zero_of_eq_neg hrc
        · exact absurd (hr2.trans hc2.symm) hqdiff
      · intro k hk; rw [if_neg hk, rzero_mul]
      · intro k hk; rw [if_neg (Ne.symm hk), rmul_zero]
    have hW_flip : ∀ (q : Fin n) (r : Fin (2 ^ n)),
        W r r = W (finXor r ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩)
                  (finXor r ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩) := by
      intro q r
      let xq : Fin (2 ^ n) := ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩
      have hrx := congrFun (congrFun (hWX q) r) (finXor r xq)
      simp only [matMul, pauliX, pauliMat, bitDot_zero_left, signVal_false] at hrx
      rw [sumFin_single r, sumFin_single (finXor r xq)] at hrx
      · rw [if_pos rfl, rmul_one, CommRingTwoCancel.one_mul] at hrx; exact hrx
      · intro k hk; rw [if_neg hk, rzero_mul]
      · intro k hk
        have hne : finXor r xq ≠ finXor k xq := fun heq => hk (by
          have := congrArg (fun a => finXor a xq) heq
          rw [finXor_cancel_right, finXor_cancel_right] at this; exact this.symm)
        rw [if_neg hne, rmul_zero]
    have hW_const : ∀ r : Fin (2 ^ n), W r r = W ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩ := by
      have hstep : ∀ k (hk : k ≤ n) (r : Nat) (hr : r < 2 ^ k),
          W ⟨r, Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hk)⟩
            ⟨r, Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hk)⟩ =
          W ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩ := by
        intro k; induction k with
        | zero =>
          intro _ r hr
          have hr0 : r = 0 := by omega
          subst hr0; rfl
        | succ k ih =>
          intro hk r hr
          by_cases hlt : r < 2 ^ k
          · exact ih (by omega) r hlt
          · let rlo := r % 2 ^ k; have hrlo : rlo < 2 ^ k := Nat.mod_lt r (Nat.two_pow_pos k)
            have hxor : r ^^^ 2 ^ k = rlo := by
              rw [split_top_bit (by omega) hr, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
            have hf := hW_flip ⟨k, by omega⟩ ⟨r, Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hk)⟩
            have hfeq : finXor ⟨r, Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hk)⟩
                               ⟨2 ^ k, Nat.pow_lt_pow_right (by decide) (by omega)⟩ =
                        ⟨rlo, Nat.lt_of_lt_of_le hrlo (Nat.pow_le_pow_right (by decide) (by omega))⟩ :=
              Fin.ext hxor
            rw [hfeq] at hf
            exact hf.trans (ih (by omega) rlo hrlo)
      intro r; exact hstep n (Nat.le_refl n) r.val r.isLt
    let α : R := W ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩
    have hW_eq : W = matSmul α (matId (2 ^ n)) := by
      apply matExt; intro r c; simp only [matSmul, matId]
      by_cases hrc : r = c
      · subst hrc; simp [rmul_one, hW_const r, α]
      · simp [hrc, rmul_zero, hW_diag r c hrc]
    have hα : IsUnitScalar α := by
      have h00 := congrFun (congrFun hW_unit.1 ⟨0, Nat.two_pow_pos n⟩) ⟨0, Nat.two_pow_pos n⟩
      rw [hW_eq, matDag_smul, matDag_id, matSmul_mul, matMul_smul, matId_mul, matSmul_smul] at h00
      simp only [matSmul, matId, ↓reduceIte, rmul_one] at h00; exact h00
    have hU_eq : U = matSmul α P := by
      have h1 : matMul P W = U := by
        change matMul P (matMul (matDag P) U) = U
        rw [← matMul_assoc, (pauliMat_unitary z x).2, matId_mul]
      rw [← h1, hW_eq, matMul_smul, matMul_id]
    exact ⟨z, x, α, hα, hU_eq⟩

theorem inCH_iff_of_starRingHom_injective {S : Type v} [StarCommRing S]
    (f : StarRingHom R S) (hf : ∀ a b, f.toFun a = f.toFun b → a = b) {n : Nat} :
    ∀ k (U : Mat R (2 ^ n)), InCH k (mapMat f U) ↔ InCH k U
  | 0, U => by
    change IsPauliProj (mapMat f U) ↔ IsPauliProj U
    constructor
    · intro h
      have hU_S := isPauliProj_unitary h
      have hU_R := (isUnitary_mapMat_iff f hf U).mp hU_S
      rw [isPauliProj_iff_comm_gens hU_R]
      have hgens := (isPauliProj_iff_comm_gens hU_S).mp h
      intro q
      constructor
      · rcases (hgens q).1 with h1 | h1
        · left; rw [← mapMat_pauliX f q, ← mapMat_conj] at h1; exact mapMat_injective f hf h1
        · right; rw [← mapMat_pauliX f q, ← mapMat_conj, ← mapMat_neg] at h1; exact mapMat_injective f hf h1
      · rcases (hgens q).2 with h1 | h1
        · left; rw [← mapMat_pauliZ f q, ← mapMat_conj] at h1; exact mapMat_injective f hf h1
        · right; rw [← mapMat_pauliZ f q, ← mapMat_conj, ← mapMat_neg] at h1; exact mapMat_injective f hf h1
    · intro ⟨z, x, α, hα, hU⟩
      exact ⟨z, x, f.toFun α, by simp only [IsUnitScalar]; rw [← f.map_star, ← f.map_mul, hα, f.map_one],
             by rw [hU, mapMat_smul, mapMat_pauliMat]⟩
  | k + 1, U => by
    rw [inCH_succ_iff_pauliMat, inCH_succ_iff_pauliMat, isUnitary_mapMat_iff f hf U]
    constructor
    · intro ⟨hU, h⟩; refine ⟨hU, fun z x => ?_⟩
      have hzx := h z x; rw [← mapMat_pauliMat f z x, ← mapMat_conj] at hzx
      exact (inCH_iff_of_starRingHom_injective f hf k _).mp hzx
    · intro ⟨hU, h⟩; refine ⟨hU, fun z x => ?_⟩
      rw [← mapMat_pauliMat f z x, ← mapMat_conj]
      exact (inCH_iff_of_starRingHom_injective f hf k _).mpr (h z x)

theorem not_in_C_inf_of_orbit {n : Nat} {P : Mat R (2 ^ n)} (hP : IsPauliProj P)
    (R_seq : Nat → Mat R (2 ^ n))
    (hstep : ∀ m : Nat, R_seq (m + 1) = matConj (R_seq m) P)
    (hnotP : ∀ m : Nat, 1 ≤ m → ¬ IsPauliProj (R_seq m)) :
    ∀ k : Nat, ¬ InCH k (R_seq 0) := by
  have hshift : ∀ k m : Nat, ¬ InCH k (R_seq (m + 1)) := by
    intro k; induction k with
    | zero => intro m; exact hnotP (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    | succ k ih =>
      intro m hmem
      have hnext := hmem.2 P hP
      rw [← hstep (m + 1)] at hnext
      exact ih (m + 1) hnext
  intro k hmem
  have h1 := (inCH_mono k hmem).2 P hP
  rw [← hstep 0] at h1
  exact hshift k 0 h1

theorem not_in_C_inf_of_conj {n : Nat} {V P0 : Mat R (2 ^ n)} (hP0 : IsPauliProj P0)
    (hnot : ∀ k : Nat, ¬ InCH k (matConj V P0)) : ∀ k : Nat, ¬ InCH k V :=
  fun k hV => hnot k ((inCH_mono k hV).2 P0 hP0)

theorem not_in_C_inf_of_two_cycle {n : Nat} {V P0 P1 R0 R1 R2 : Mat R (2 ^ n)}
    (hP0 : IsPauliProj P0) (hP1 : IsPauliProj P1)
    (hR0 : R0 = matConj V P0) (h01 : R1 = matConj R0 P1)
    (h12 : R2 = matConj R1 P1) (h21 : R1 = matConj R2 P1)
    (hnot1 : ¬ IsPauliProj R1) (hnot2 : ¬ IsPauliProj R2) :
    (∀ k : Nat, ¬ InCH k R0) ∧ (∀ k : Nat, ¬ InCH k V) := by
  let R_seq : Nat → Mat R (2 ^ n)
    | 0 => R0
    | m + 1 => if m % 2 = 0 then R1 else R2
  have hstep : ∀ m : Nat, R_seq (m + 1) = matConj (R_seq m) P1 := by
    intro m; cases m with
    | zero => simp only [R_seq, Nat.zero_mod, ↓reduceIte]; exact h01
    | succ m =>
      simp only [R_seq]
      by_cases hm : m % 2 = 0
      · simp only [hm, show (m + 1) % 2 ≠ 0 by omega, ↓reduceIte]; exact h12
      · simp only [hm, show (m + 1) % 2 = 0 by omega, ↓reduceIte]; exact h21
  have hnotP : ∀ m : Nat, 1 ≤ m → ¬ IsPauliProj (R_seq m) := by
    intro m hm; cases m with
    | zero => omega
    | succ m => simp only [R_seq]; split; exact hnot1; exact hnot2
  have hR0_not := not_in_C_inf_of_orbit hP1 R_seq hstep hnotP
  exact ⟨hR0_not, not_in_C_inf_of_conj hP0 (by rw [← hR0]; exact hR0_not)⟩

-- ============================================================================
-- BLOCK-MATRIX CONSTRUCTIONS (MSB CONTROL) & C_3 STRUCTURAL LEMMAS
-- ============================================================================

private def loIdx {n : Nat} (i : Fin (2 ^ (n + 1))) : Fin (2 ^ n) :=
  ⟨i.val % 2 ^ n, Nat.mod_lt i.val (Nat.two_pow_pos n)⟩

private def hiBit {n : Nat} (i : Fin (2 ^ (n + 1))) : Bool := 2 ^ n ≤ i.val

def blkDiag {n : Nat} (A B : Mat R (2 ^ n)) : Mat R (2 ^ (n + 1)) :=
  fun i j =>
    if hiBit i = hiBit j then
      if hiBit i then B (loIdx i) (loIdx j) else A (loIdx i) (loIdx j)
    else rzero

def blkAntidiag {n : Nat} (A B : Mat R (2 ^ n)) : Mat R (2 ^ (n + 1)) :=
  fun i j =>
    if hiBit i ≠ hiBit j then
      if hiBit i then B (loIdx i) (loIdx j) else A (loIdx i) (loIdx j)
    else rzero

def kronId {n : Nat} (U : Mat R (2 ^ n)) : Mat R (2 ^ (n + 1)) := blkDiag U U
def ctrlHi {n : Nat} (W : Mat R (2 ^ n)) : Mat R (2 ^ (n + 1)) := blkDiag (matId (2 ^ n)) W
def pauliHiX (n : Nat) : Mat R (2 ^ (n + 1)) := pauliX (n + 1) ⟨n, Nat.lt_succ_self n⟩
def pauliHiZ (n : Nat) : Mat R (2 ^ (n + 1)) := pauliZ (n + 1) ⟨n, Nat.lt_succ_self n⟩

private theorem hiBit_lo {n : Nat} (k : Fin (2 ^ n)) :
    hiBit (⟨k.val, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (n + 1))) = false := by
  simp only [hiBit, decide_eq_false_iff_not]; have := k.isLt; omega

private theorem hiBit_hi {n : Nat} (k : Fin (2 ^ n)) :
    hiBit (⟨2 ^ n + k.val, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (n + 1))) = true := by
  simp only [hiBit, decide_eq_true_eq]; omega

private theorem loIdx_lo {n : Nat} (k : Fin (2 ^ n)) :
    loIdx (⟨k.val, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (n + 1))) = k :=
  Fin.ext (Nat.mod_eq_of_lt k.isLt)

private theorem loIdx_hi {n : Nat} (k : Fin (2 ^ n)) :
    loIdx (⟨2 ^ n + k.val, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (n + 1))) = k :=
  Fin.ext (by simp only [loIdx]; rw [Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt])

private theorem val_split_hi {n : Nat} (i : Fin (2 ^ (n + 1))) :
    i.val = (if 2 ^ n ≤ i.val then 2 ^ n else 0) + (loIdx i).val := by
  have hi : i.val < 2 ^ n * 2 := by simpa [Nat.pow_succ] using i.isLt
  simp only [loIdx]
  by_cases h : 2 ^ n ≤ i.val
  · simp only [h, ↓reduceIte]
    have hsub : i.val = 2 ^ n + (i.val - 2 ^ n) := by omega
    conv => rhs; rw [hsub]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [h, ↓reduceIte, Nat.zero_add]; exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem eq_of_hi_lo {n : Nat} {i j : Fin (2 ^ (n + 1))}
    (hhi : hiBit i = hiBit j) (hlo : loIdx i = loIdx j) : i = j := by
  apply Fin.ext
  rw [val_split_hi i, val_split_hi j, congrArg Fin.val hlo]
  simp only [hiBit, decide_eq_decide] at hhi
  by_cases h1 : 2 ^ n ≤ i.val
  · simp [h1, hhi.mp h1]
  · simp [h1, show ¬ 2 ^ n ≤ j.val from fun h2 => h1 (hhi.mpr h2)]

theorem blkDiag_id {n : Nat} :
    blkDiag (matId (2 ^ n) : Mat R (2 ^ n)) (matId (2 ^ n)) = matId (2 ^ (n + 1)) := by
  apply matExt; intro i j; simp only [blkDiag, matId]
  by_cases hhi : hiBit i = hiBit j
  · simp only [hhi, ↓reduceIte]
    have hiff : loIdx i = loIdx j ↔ i = j := ⟨eq_of_hi_lo hhi, fun hij => by subst hij; rfl⟩
    cases hiBit i <;> simp [hiff]
  · simp [hhi, show i ≠ j from fun h => hhi (by rw [h])]

theorem blkDiag_mul {n : Nat} (A B C D : Mat R (2 ^ n)) :
    matMul (blkDiag A B) (blkDiag C D) = blkDiag (matMul A C) (matMul B D) := by
  apply matExt; intro i j; simp only [matMul]; rw [sumFin_split_hi]
  simp only [blkDiag, hiBit_lo, hiBit_hi, loIdx_lo, loIdx_hi]
  cases hiBit i <;> cases hiBit j <;>
    simp [matMul, rmul_zero, rzero_mul, sumFin_zero, radd_zero, CommRingTwoCancel.zero_add]

theorem blkDiag_dag {n : Nat} (A B : Mat R (2 ^ n)) :
    matDag (blkDiag A B) = blkDiag (matDag A) (matDag B) := by
  apply matExt; intro i j; simp only [matDag, blkDiag]
  by_cases h : hiBit i = hiBit j
  · rw [if_pos h.symm, if_pos h, h]; cases hiBit j <;> rfl
  · rw [if_neg (Ne.symm h), if_neg h, StarCommRing.star_zero]

theorem blkDiag_smul {n : Nat} (c : R) (A B : Mat R (2 ^ n)) :
    matSmul c (blkDiag A B) = blkDiag (matSmul c A) (matSmul c B) := by
  apply matExt; intro i j; simp only [matSmul, blkDiag]
  by_cases h : hiBit i = hiBit j
  · rw [if_pos h, if_pos h]; cases hiBit i <;> rfl
  · rw [if_neg h, if_neg h, rmul_zero]

theorem blkDiag_neg {n : Nat} (A B : Mat R (2 ^ n)) :
    matNeg (blkDiag A B) = blkDiag (matNeg A) (matNeg B) := by
  rw [matNeg_eq_smul, blkDiag_smul, ← matNeg_eq_smul, ← matNeg_eq_smul]

theorem blkDiag_unitary {n : Nat} {A B : Mat R (2 ^ n)}
    (hA : IsUnitary A) (hB : IsUnitary B) : IsUnitary (blkDiag A B) :=
  ⟨by rw [blkDiag_dag, blkDiag_mul, hA.1, hB.1, blkDiag_id],
   by rw [blkDiag_dag, blkDiag_mul, hA.2, hB.2, blkDiag_id]⟩

theorem pauliHiX_eq_blkAntidiag {n : Nat} :
    (pauliHiX n : Mat R (2 ^ (n + 1))) = blkAntidiag (matId (2 ^ n)) (matId (2 ^ n)) := by
  apply matExt; intro i j
  simp only [pauliHiX, pauliX, pauliMat, blkAntidiag, matId, bitDot_zero_left, signVal_false]
  have hflip : ∀ a : Fin (2 ^ (n + 1)),
      (finXor a ⟨2 ^ n, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)⟩).val =
      if 2 ^ n ≤ a.val then a.val - 2 ^ n else a.val + 2 ^ n := by
    intro a; simp only [finXor]
    have ha : a.val < 2 ^ n * 2 := by simpa [Nat.pow_succ] using a.isLt
    by_cases h : 2 ^ n ≤ a.val
    · rw [if_pos h]
      have hmod : a.val % 2 ^ n = a.val - 2 ^ n := by
        have h1 : a.val = 2 ^ n + (a.val - 2 ^ n) := by omega
        conv => lhs; rw [h1]; rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      conv => lhs; rw [split_top_bit h a.isLt]
      rw [hmod, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · rw [if_neg h]; exact (add_pow2_eq_xor n a.val (by omega)).symm
  have hiff : (j = finXor i ⟨2 ^ n, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)⟩) ↔
      (hiBit i ≠ hiBit j ∧ loIdx i = loIdx j) := by
    have hi : i.val < 2 ^ n * 2 := by simpa [Nat.pow_succ] using i.isLt
    have hj : j.val < 2 ^ n * 2 := by simpa [Nat.pow_succ] using j.isLt
    constructor
    · intro heq; have hv := congrArg Fin.val heq; rw [hflip i] at hv
      by_cases h : 2 ^ n ≤ i.val
      · simp only [h, ↓reduceIte] at hv
        refine ⟨by simp [hiBit, h, show ¬ 2 ^ n ≤ j.val by omega], Fin.ext ?_⟩
        simp only [loIdx]
        have h1 : i.val = 2 ^ n + (i.val - 2 ^ n) := by omega
        have hmodi : i.val % 2 ^ n = i.val - 2 ^ n := by
          conv => lhs; rw [h1]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmodi, Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [h, ↓reduceIte] at hv
        refine ⟨by simp [hiBit, h, show 2 ^ n ≤ j.val by omega], Fin.ext ?_⟩
        simp only [loIdx]; rw [hv, Nat.add_comm i.val (2 ^ n), Nat.add_mod_left]
    · intro ⟨hneq, hlo⟩; apply Fin.ext; rw [hflip i]
      have hloV := congrArg Fin.val hlo; simp only [loIdx] at hloV
      by_cases h : 2 ^ n ≤ i.val
      · simp only [h, ↓reduceIte]
        have hjnot : ¬ 2 ^ n ≤ j.val := fun hjge => hneq (by simp [hiBit, h, hjge])
        have h1 : i.val = 2 ^ n + (i.val - 2 ^ n) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hloV
        omega
      · simp only [h, ↓reduceIte]
        have hjge : 2 ^ n ≤ j.val := by
          by_cases h2 : 2 ^ n ≤ j.val
          · exact h2
          · exfalso; exact hneq (by simp [hiBit, h, h2])
        have h2 : j.val = 2 ^ n + (j.val - 2 ^ n) := by omega
        have hmodj : j.val % 2 ^ n = j.val - 2 ^ n := by
          conv => lhs; rw [h2]; rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hmodi : i.val % 2 ^ n = i.val := Nat.mod_eq_of_lt (by omega)
        omega
  by_cases h1 : hiBit i ≠ hiBit j
  · rw [if_pos h1]
    by_cases h2 : loIdx i = loIdx j
    · rw [if_pos (hiff.mpr ⟨h1, h2⟩)]; cases hiBit i <;> simp [h2]
    · rw [if_neg (fun h => h2 (hiff.mp h).2)]; cases hiBit i <;> simp [h2]
  · rw [if_neg h1, if_neg (fun h => h1 (hiff.mp h).1)]

theorem pauliHiZ_eq_blkDiag {n : Nat} :
    (pauliHiZ n : Mat R (2 ^ (n + 1))) = blkDiag (matId (2 ^ n)) (matNeg (matId (2 ^ n))) := by
  apply matExt; intro i j
  simp only [pauliHiZ, pauliZ, pauliMat, blkDiag, matId, matNeg, finXor_zero_right]
  have hbit : bitDot (n + 1) (2 ^ n) i.val = hiBit i := by
    rw [bitDot_pow2 (n + 1) n i.val (Nat.lt_succ_self n), Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hi : i.val < 2 ^ n * 2 := by simpa [Nat.pow_succ] using i.isLt
    by_cases h : 2 ^ n ≤ i.val
    · have hdiv : i.val / 2 ^ n = 1 := by
        have h1 : i.val = 1 * 2 ^ n + (i.val - 2 ^ n) := by omega
        rw [h1, Nat.mul_comm 1, Nat.mul_add_div (Nat.two_pow_pos n), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      simp [hiBit, h, hdiv]
    · simp [hiBit, h, Nat.div_eq_of_lt (show i.val < 2 ^ n by omega)]
  rw [hbit]
  by_cases hhi : hiBit i = hiBit j
  · simp only [hhi, ↓reduceIte]
    have hiff : loIdx i = loIdx j ↔ j = i := ⟨fun hlo => (eq_of_hi_lo hhi hlo).symm, fun hji => by subst hji; rfl⟩
    cases hiBit j
    · simp only [signVal, Bool.false_eq_true, ↓reduceIte]
      by_cases hlo : loIdx i = loIdx j
      · rw [if_pos (hiff.mp hlo), if_pos hlo]
      · rw [if_neg (fun h => hlo (hiff.mpr h)), if_neg hlo]
    · simp only [signVal, ↓reduceIte]
      by_cases hlo : loIdx i = loIdx j
      · rw [if_pos (hiff.mp hlo), if_pos hlo]
      · rw [if_neg (fun h => hlo (hiff.mpr h)), if_neg hlo, rneg_zero]
  · simp [hhi, show j ≠ i from fun h => hhi (by rw [h])]

theorem pauliMat_kronId {n : Nat} (z x : Fin (2 ^ n)) :
    kronId (pauliMat n z x : Mat R (2 ^ n)) =
      pauliMat (n + 1) ⟨z.val, by rw [Nat.pow_succ]; have := z.isLt; omega⟩
                       ⟨x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩ := by
  apply matExt; intro i j; simp only [kronId, blkDiag, pauliMat]
  have hbit : bitDot (n + 1) z.val i.val = bitDot n z.val (loIdx i).val := by
    simp only [bitDot]
    have hz0 : (z.val >>> n) &&& 1 = 0 := by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt z.isLt]; rfl
    rw [hz0]; simp only [show (0 == 1) = false by decide, Bool.false_and, Bool.xor_false]
    exact bitDot_congr_low n z.val z.val i.val (i.val % 2 ^ n) rfl (Nat.mod_mod i.val (2 ^ n)).symm
  rw [hbit]
  have hxor_split :
      (j = finXor i ⟨x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) ↔
      (hiBit i = hiBit j ∧ loIdx j = finXor (loIdx i) x) := by
    have hi : i.val < 2 ^ n * 2 := by simpa [Nat.pow_succ] using i.isLt
    have hj : j.val < 2 ^ n * 2 := by simpa [Nat.pow_succ] using j.isLt
    have hlo_lt : (i.val % 2 ^ n) ^^^ x.val < 2 ^ n :=
      Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos n)) x.isLt
    have hval : i.val ^^^ x.val = (if 2 ^ n ≤ i.val then 2 ^ n else 0) + ((i.val % 2 ^ n) ^^^ x.val) := by
      by_cases h : 2 ^ n ≤ i.val
      · simp only [h, ↓reduceIte]
        have hrearr : i.val ^^^ x.val = ((i.val % 2 ^ n) ^^^ x.val) ^^^ 2 ^ n := by
          conv => lhs; rw [split_top_bit h i.isLt]
          rw [Nat.xor_assoc, Nat.xor_comm (2 ^ n) x.val, ← Nat.xor_assoc]
        rw [hrearr, ← add_pow2_eq_xor n _ hlo_lt, Nat.add_comm]
      · simp only [h, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt (show i.val < 2 ^ n by omega)]
    constructor
    · intro heq; have hv := congrArg Fin.val heq; simp only [finXor] at hv; rw [hval] at hv
      refine ⟨?_, Fin.ext ?_⟩
      · simp only [hiBit, decide_eq_decide]
        by_cases h : 2 ^ n ≤ i.val <;> simp only [h, ↓reduceIte, Nat.zero_add] at hv <;> omega
      · simp only [loIdx, finXor]; rw [hv]
        by_cases h : 2 ^ n ≤ i.val
        · simp only [h, ↓reduceIte, Nat.add_mod_left, Nat.mod_eq_of_lt hlo_lt]
        · simp only [h, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt hlo_lt]
    · intro ⟨hhi, hlo⟩; apply Fin.ext; simp only [finXor]; rw [hval, val_split_hi j]
      have hloV : (loIdx j).val = (i.val % 2 ^ n) ^^^ x.val := congrArg Fin.val hlo
      rw [hloV]; simp only [hiBit, decide_eq_decide] at hhi
      by_cases h : 2 ^ n ≤ i.val
      · simp [h, hhi.mp h]
      · simp [h, show ¬ 2 ^ n ≤ j.val from fun h2 => h (hhi.mpr h2)]
  by_cases hhi : hiBit i = hiBit j
  · rw [if_pos hhi]
    by_cases hlo : loIdx j = finXor (loIdx i) x
    · rw [if_pos (hxor_split.mpr ⟨hhi, hlo⟩)]; cases hiBit i <;> simp [hlo]
    · rw [if_neg (fun h => hlo (hxor_split.mp h).2)]; cases hiBit i <;> simp [hlo]
  · rw [if_neg hhi, if_neg (fun h => hhi (hxor_split.mp h).1)]

theorem pauliX_succ_lt {n : Nat} (q : Fin n) :
    (pauliX (n + 1) ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ : Mat R (2 ^ (n + 1))) = kronId (pauliX n q) := by
  simp only [pauliX]
  exact (pauliMat_kronId (R := R) ⟨0, Nat.two_pow_pos n⟩ ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩).symm

theorem pauliZ_succ_lt {n : Nat} (q : Fin n) :
    (pauliZ (n + 1) ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ : Mat R (2 ^ (n + 1))) = kronId (pauliZ n q) := by
  simp only [pauliZ]
  exact (pauliMat_kronId (R := R) ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩ ⟨0, Nat.two_pow_pos n⟩).symm

theorem blkAntidiag_eq_hiX_mul_blkDiag {n : Nat} (A B : Mat R (2 ^ n)) :
    blkAntidiag A B = matMul (pauliHiX n) (blkDiag B A) := by
  apply matExt; intro i j; rw [pauliHiX_eq_blkAntidiag]; simp only [matMul]; rw [sumFin_split_hi]
  simp only [blkAntidiag, blkDiag, matId, hiBit_lo, hiBit_hi, loIdx_lo, loIdx_hi]
  cases hiBit i <;> cases hiBit j <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_false_eq_true, not_true_eq_false,
               ↓reduceIte, rmul_zero, rzero_mul, sumFin_zero, radd_zero, CommRingTwoCancel.zero_add]
  · rw [sumFin_single (loIdx i)]; simp [CommRingTwoCancel.one_mul]; intro k hk; simp [Ne.symm hk, rzero_mul]
  · rw [sumFin_single (loIdx i)]; simp [CommRingTwoCancel.one_mul]; intro k hk; simp [Ne.symm hk, rzero_mul]

theorem blkDiag_mul_hiX {n : Nat} (A B : Mat R (2 ^ n)) :
    matMul (blkDiag A B) (pauliHiX n) = blkAntidiag A B := by
  apply matExt; intro i j; rw [pauliHiX_eq_blkAntidiag]; simp only [matMul]; rw [sumFin_split_hi]
  simp only [blkAntidiag, blkDiag, matId, hiBit_lo, hiBit_hi, loIdx_lo, loIdx_hi]
  cases hiBit i <;> cases hiBit j <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_false_eq_true, not_true_eq_false,
               ↓reduceIte, rmul_zero, rzero_mul, sumFin_zero, radd_zero, CommRingTwoCancel.zero_add]
  · rw [sumFin_single (loIdx j)]; simp [rmul_one]; intro k hk; simp [hk, rmul_zero]
  · rw [sumFin_single (loIdx j)]; simp [rmul_one]; intro k hk; simp [hk, rmul_zero]

theorem blkDiag_mul_blkAntidiag {n : Nat} (A B P Q : Mat R (2 ^ n)) :
    matMul (blkDiag A B) (blkAntidiag P Q) = blkAntidiag (matMul A P) (matMul B Q) := by
  rw [← blkDiag_mul_hiX P Q, ← matMul_assoc, blkDiag_mul, blkDiag_mul_hiX]

theorem blkAntidiag_mul_blkDiag {n : Nat} (P Q A B : Mat R (2 ^ n)) :
    matMul (blkAntidiag P Q) (blkDiag A B) = blkAntidiag (matMul P B) (matMul Q A) := by
  rw [blkAntidiag_eq_hiX_mul_blkDiag P Q, matMul_assoc, blkDiag_mul, ← blkAntidiag_eq_hiX_mul_blkDiag]

theorem blkDiag_conj_hiX {n : Nat} (A B : Mat R (2 ^ n)) :
    matConj (blkDiag A B) (pauliHiX n) =
      matMul (pauliHiX n) (blkDiag (matMul B (matDag A)) (matMul A (matDag B))) := by
  rw [matConj, blkDiag_dag, blkDiag_mul_hiX, blkAntidiag_eq_hiX_mul_blkDiag, matMul_assoc, blkDiag_mul]

theorem blkDiag_conj_hiZ {n : Nat} {A B : Mat R (2 ^ n)}
    (hA : IsUnitary A) (hB : IsUnitary B) : matConj (blkDiag A B) (pauliHiZ n) = pauliHiZ n := by
  rw [matConj, pauliHiZ_eq_blkDiag, blkDiag_dag, blkDiag_mul, blkDiag_mul,
      matMul_id, matMul_neg, matMul_id, matNeg_mul, hA.2, hB.2]

theorem blkDiag_conj_kronId {n : Nat} (A B G : Mat R (2 ^ n)) :
    matConj (blkDiag A B) (kronId G) = blkDiag (matConj A G) (matConj B G) := by
  simp only [matConj, kronId, blkDiag_dag, blkDiag_mul]

theorem blkAntidiag_herm_conj_hiX {n : Nat} (U : Mat R (2 ^ n)) :
    matConj (blkAntidiag U (matDag U)) (pauliHiX n) =
      blkAntidiag (matMul U U) (matDag (matMul U U)) := by
  have hdag : matDag (blkAntidiag U (matDag U)) = blkAntidiag U (matDag U) := by
    conv => lhs; arg 1; rw [blkAntidiag_eq_hiX_mul_blkDiag]
    rw [matDag_mul, blkDiag_dag, matDag_dag, pauliHiX, pauliX_dag, ← pauliHiX, blkDiag_mul_hiX]
  rw [matConj, hdag]
  conv => lhs; arg 1; arg 1; rw [← blkDiag_mul_hiX U (matDag U)]
  rw [matMul_assoc (blkDiag U (matDag U)) (pauliHiX n) (pauliHiX n),
      pauliHiX, pauliX_sq, matMul_id, blkDiag_mul_blkAntidiag, matDag_mul]

theorem kronId_isPauliProj {n : Nat} {P : Mat R (2 ^ n)} (hP : IsPauliProj P) :
    IsPauliProj (kronId P) := by
  rcases hP with ⟨z, x, α, hα, rfl⟩
  rw [kronId, ← blkDiag_smul, ← kronId, pauliMat_kronId]
  exact isPauliProj_smul hα (isPauliProj_pauliMat _ _)

private theorem fin_succ_cases {n : Nat} {P : Fin (n + 1) → Prop}
    (hlt : ∀ q : Fin n, P ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩)
    (hlast : P ⟨n, Nat.lt_succ_self n⟩) : ∀ q : Fin (n + 1), P q := by
  intro q
  by_cases h : q.val = n
  · have : q = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h; rw [this]; exact hlast
  · exact hlt ⟨q.val, by have := q.isLt; omega⟩

theorem kronId_inC2 {n : Nat} {U : Mat R (2 ^ n)} (hU : InCH 1 U) : InCH 1 (kronId U) := by
  apply inC2_of_generators (blkDiag_unitary hU.1 hU.1)
  · apply fin_succ_cases
    · intro q; rw [pauliX_succ_lt]; change IsPauliProj (matConj (blkDiag U U) (kronId (pauliX n q)))
      rw [blkDiag_conj_kronId]; exact kronId_isPauliProj (hU.2 _ (isPauliProj_pauliX q))
    · change IsPauliProj (matConj (blkDiag U U) (pauliHiX n))
      rw [blkDiag_conj_hiX, hU.1.2, blkDiag_id, matMul_id]; exact isPauliProj_pauliX _
  · apply fin_succ_cases
    · intro q; rw [pauliZ_succ_lt]; change IsPauliProj (matConj (blkDiag U U) (kronId (pauliZ n q)))
      rw [blkDiag_conj_kronId]; exact kronId_isPauliProj (hU.2 _ (isPauliProj_pauliZ q))
    · change IsPauliProj (matConj (blkDiag U U) (pauliHiZ n))
      rw [blkDiag_conj_hiZ hU.1 hU.1]; exact isPauliProj_pauliZ _

theorem blkDiag_pauli_inC2 {n : Nat} {P Q : Mat R (2 ^ n)}
    (hP : IsPauliProj P) (hQ : IsPauliProj Q)
    (hphase : matMul Q (matDag P) = matMul P (matDag Q) ∨
              matMul Q (matDag P) = matNeg (matMul P (matDag Q))) :
    InCH 1 (blkDiag P Q) := by
  have hPu := isPauliProj_unitary hP; have hQu := isPauliProj_unitary hQ
  have hPc := (isPauliProj_iff_comm_gens hPu).mp hP
  have hQc := (isPauliProj_iff_comm_gens hQu).mp hQ
  apply inC2_of_generators (blkDiag_unitary hPu hQu)
  · apply fin_succ_cases
    · intro q; rw [pauliX_succ_lt, blkDiag_conj_kronId]
      rcases (hPc q).1 with h1 | h1 <;> rcases (hQc q).1 with h2 | h2
      · rw [h1, h2]; exact kronId_isPauliProj (isPauliProj_pauliX q)
      · rw [h1, h2]
        have heq : blkDiag (pauliX n q : Mat R (2 ^ n)) (matNeg (pauliX n q)) =
            matMul (pauliHiZ n) (kronId (pauliX n q)) := by
          rw [pauliHiZ_eq_blkDiag, kronId, blkDiag_mul, matId_mul, matNeg_mul, matId_mul]
        rw [heq]; exact isPauliProj_mul (isPauliProj_pauliZ _) (kronId_isPauliProj (isPauliProj_pauliX q))
      · rw [h1, h2]
        have heq : blkDiag (matNeg (pauliX n q) : Mat R (2 ^ n)) (pauliX n q) =
            matNeg (matMul (pauliHiZ n) (kronId (pauliX n q))) := by
          rw [pauliHiZ_eq_blkDiag, kronId, blkDiag_mul, matId_mul, matNeg_mul, matId_mul,
              blkDiag_neg, matNeg_neg]
        rw [heq]; exact isPauliProj_neg (isPauliProj_mul (isPauliProj_pauliZ _) (kronId_isPauliProj (isPauliProj_pauliX q)))
      · rw [h1, h2, ← blkDiag_neg]; exact isPauliProj_neg (kronId_isPauliProj (isPauliProj_pauliX q))
    · change IsPauliProj (matConj (blkDiag P Q) (pauliHiX n))
      rw [blkDiag_conj_hiX]
      have hQP := isPauliProj_mul hQ (isPauliProj_dag hP)
      rcases hphase with hph | hph
      · rw [← hph]; exact isPauliProj_mul (isPauliProj_pauliX _) (kronId_isPauliProj hQP)
      · have hph' : matMul P (matDag Q) = matNeg (matMul Q (matDag P)) := by rw [hph, matNeg_neg]
        rw [hph']
        have heq : blkDiag (matMul Q (matDag P)) (matNeg (matMul Q (matDag P))) =
            matMul (pauliHiZ n) (kronId (matMul Q (matDag P))) := by
          rw [pauliHiZ_eq_blkDiag, kronId, blkDiag_mul, matId_mul, matNeg_mul, matId_mul]
        rw [heq]
        exact isPauliProj_mul (isPauliProj_pauliX _) (isPauliProj_mul (isPauliProj_pauliZ _) (kronId_isPauliProj hQP))
  · apply fin_succ_cases
    · intro q; rw [pauliZ_succ_lt, blkDiag_conj_kronId]
      rcases (hPc q).2 with h1 | h1 <;> rcases (hQc q).2 with h2 | h2
      · rw [h1, h2]; exact kronId_isPauliProj (isPauliProj_pauliZ q)
      · rw [h1, h2]
        have heq : blkDiag (pauliZ n q : Mat R (2 ^ n)) (matNeg (pauliZ n q)) =
            matMul (pauliHiZ n) (kronId (pauliZ n q)) := by
          rw [pauliHiZ_eq_blkDiag, kronId, blkDiag_mul, matId_mul, matNeg_mul, matId_mul]
        rw [heq]; exact isPauliProj_mul (isPauliProj_pauliZ _) (kronId_isPauliProj (isPauliProj_pauliZ q))
      · rw [h1, h2]
        have heq : blkDiag (matNeg (pauliZ n q) : Mat R (2 ^ n)) (pauliZ n q) =
            matNeg (matMul (pauliHiZ n) (kronId (pauliZ n q))) := by
          rw [pauliHiZ_eq_blkDiag, kronId, blkDiag_mul, matId_mul, matNeg_mul, matId_mul,
              blkDiag_neg, matNeg_neg]
        rw [heq]; exact isPauliProj_neg (isPauliProj_mul (isPauliProj_pauliZ _) (kronId_isPauliProj (isPauliProj_pauliZ q)))
      · rw [h1, h2, ← blkDiag_neg]; exact isPauliProj_neg (kronId_isPauliProj (isPauliProj_pauliZ q))
    · change IsPauliProj (matConj (blkDiag P Q) (pauliHiZ n))
      rw [blkDiag_conj_hiZ hPu hQu]; exact isPauliProj_pauliZ _

theorem ctrlHi_in_C3 {n : Nat} {W : Mat R (2 ^ n)}
    (hW : InCH 1 W) (hW2 : IsPauliProj (matMul W W))
    (hW2_sym : matMul W W = matDag (matMul W W) ∨ matMul W W = matNeg (matDag (matMul W W))) :
    InCH 2 (ctrlHi W) := by
  apply inC3_of_generators (blkDiag_unitary isUnitary_id hW.1)
  · apply fin_succ_cases
    · intro q; rw [pauliX_succ_lt]
      change InCH 1 (matConj (blkDiag (matId (2 ^ n)) W) (kronId (pauliX n q)))
      rw [blkDiag_conj_kronId, matConj, matDag_id, matId_mul, matMul_id]
      have hP : IsPauliProj (pauliX n q : Mat R (2 ^ n)) := isPauliProj_pauliX q
      have hQ := hW.2 _ hP
      apply blkDiag_pauli_inC2 hP hQ
      rw [pauliX_dag, matConj_dag_eq, pauliX_dag]; exact isPauliProj_comm hQ hP
    · change InCH 1 (matConj (blkDiag (matId (2 ^ n)) W) (pauliHiX n))
      rw [blkDiag_conj_hiX, matDag_id, matMul_id, matId_mul]
      have hfac : matMul (pauliHiX n) (blkDiag W (matDag W)) =
          matMul (matMul (pauliHiX n) (kronId (matDag W))) (blkDiag (matMul W W) (matId (2 ^ n))) := by
        rw [matMul_assoc, kronId, blkDiag_mul, ← matMul_assoc (matDag W) W, hW.1.1, matId_mul, matMul_id]
      rw [hfac]
      apply inC2_mul (inC2_mul (c1_sub_c2 (isPauliProj_pauliX _)) (kronId_inC2 (inC2_dag hW)))
      apply blkDiag_pauli_inC2 hW2 isPauliProj_id
      rw [matId_mul, matDag_id, matMul_id]
      rcases hW2_sym with hs | hs
      · left; exact hs.symm
      · right; have := congrArg matNeg hs; rw [matNeg_neg] at this; exact this.symm
  · apply fin_succ_cases
    · intro q; rw [pauliZ_succ_lt]
      change InCH 1 (matConj (blkDiag (matId (2 ^ n)) W) (kronId (pauliZ n q)))
      rw [blkDiag_conj_kronId, matConj, matDag_id, matId_mul, matMul_id]
      have hP : IsPauliProj (pauliZ n q : Mat R (2 ^ n)) := isPauliProj_pauliZ q
      have hQ := hW.2 _ hP
      apply blkDiag_pauli_inC2 hP hQ
      rw [pauliZ_dag, matConj_dag_eq, pauliZ_dag]; exact isPauliProj_comm hQ hP
    · change InCH 1 (matConj (blkDiag (matId (2 ^ n)) W) (pauliHiZ n))
      rw [blkDiag_conj_hiZ isUnitary_id hW.1]; exact c1_sub_c2 (isPauliProj_pauliZ _)

theorem blkDiag_in_C3 {n : Nat} {A B : Mat R (2 ^ n)}
    (hA : InCH 1 A) (hB : InCH 1 B)
    (hW2 : IsPauliProj (matMul (matMul (matDag A) B) (matMul (matDag A) B)))
    (hW2_sym : matMul (matMul (matDag A) B) (matMul (matDag A) B) =
               matDag (matMul (matMul (matDag A) B) (matMul (matDag A) B)) ∨
               matMul (matMul (matDag A) B) (matMul (matDag A) B) =
               matNeg (matDag (matMul (matMul (matDag A) B) (matMul (matDag A) B)))) :
    InCH 2 (blkDiag A B) := by
  have hfac : blkDiag A B = matMul (kronId A) (ctrlHi (matMul (matDag A) B)) := by
    rw [kronId, ctrlHi, blkDiag_mul, matMul_id, ← matMul_assoc, hA.1.2, matId_mul]
  rw [hfac]
  exact clifford_mul_left 1 (kronId_inC2 hA) (ctrlHi_in_C3 (inC2_mul (inC2_dag hA) hB) hW2 hW2_sym)

theorem blkAntidiag_in_C3 {n : Nat} {B : Mat R (2 ^ n)}
    (hB : InCH 1 B) (hB4 : IsPauliProj (matMul (matMul B B) (matMul B B)))
    (hB4_sym : matMul (matMul B B) (matMul B B) = matDag (matMul (matMul B B) (matMul B B)) ∨
               matMul (matMul B B) (matMul B B) = matNeg (matDag (matMul (matMul B B) (matMul B B)))) :
    InCH 2 (blkAntidiag B (matDag B)) := by
  have hfac : blkAntidiag B (matDag B) =
      matMul (matMul (pauliHiX n) (kronId (matDag B))) (ctrlHi (matMul B B)) := by
    rw [matMul_assoc, kronId, ctrlHi, blkDiag_mul, matMul_id, ← matMul_assoc (matDag B) B,
        hB.1.1, matId_mul, ← blkAntidiag_eq_hiX_mul_blkDiag]
  rw [hfac]
  exact clifford_mul_left 1
    (inC2_mul (c1_sub_c2 (isPauliProj_pauliX _)) (kronId_inC2 (inC2_dag hB)))
    (ctrlHi_in_C3 (inC2_mul hB hB) hB4 hB4_sym)

end QubitHierarchy

-- ============================================================================
-- SECTION 3: CLEARED-DENOMINATOR Z8 LIFTING HELPERS
-- ============================================================================

private def z8OfInt (n : Int) : Z8 := ⟨n, 0, 0, 0⟩
private def z8ImagI : Z8 := ⟨0, 0, 1, 0⟩
private def z8NegImagI : Z8 := ⟨0, 0, -1, 0⟩

/-- Lift `M : Mat Z8 N` scaled by `1/2` into `Mat DZ8 N`. -/
def scaleHalf {N : Nat} (M : Mat Z8 N) : Mat DZ8 N :=
  matSmul dz8Half (mapMat z8ToDZ8 M)

private theorem half_star : rstar dz8Half = dz8Half := by decide
private theorem half_sq_four : rmul (rmul dz8Half dz8Half) (z8ToDZ8.toFun (z8OfInt 4)) = rone := by decide
private theorem half_sq_two : rmul (rmul dz8Half dz8Half) (z8ToDZ8.toFun (z8OfInt 2)) = dz8Half := by decide
private theorem half_two : rmul dz8Half (z8ToDZ8.toFun (z8OfInt 2)) = rone := by decide
private theorem z8_unit_one : IsUnitScalar (z8ToDZ8.toFun (rone : Z8)) := by unfold IsUnitScalar; decide
private theorem z8_unit_neg_one : IsUnitScalar (z8ToDZ8.toFun (rneg (rone : Z8))) := by unfold IsUnitScalar; decide
private theorem z8_unit_i : IsUnitScalar (z8ToDZ8.toFun z8ImagI) := by unfold IsUnitScalar; decide
private theorem z8_unit_neg_i : IsUnitScalar (z8ToDZ8.toFun z8NegImagI) := by unfold IsUnitScalar; decide

private theorem scaleHalf_dag {N : Nat} (M : Mat Z8 N) :
    matDag (scaleHalf M) = scaleHalf (matDag M) := by
  simp only [scaleHalf, matDag_smul, half_star, mapMat_dag]

private theorem scaleHalf_unitary {N : Nat} {M : Mat Z8 N}
    (hL : matMul (matDag M) M = matSmul (z8OfInt 4) (matId N))
    (hR : matMul M (matDag M) = matSmul (z8OfInt 4) (matId N)) :
    IsUnitary (scaleHalf M) := by
  constructor
  · rw [scaleHalf_dag]; simp only [scaleHalf]
    rw [matSmul_mul, matMul_smul, matSmul_smul, ← mapMat_mul, hL,
        mapMat_smul, mapMat_id, matSmul_smul, half_sq_four, matSmul_one]
  · rw [scaleHalf_dag]; simp only [scaleHalf]
    rw [matSmul_mul, matMul_smul, matSmul_smul, ← mapMat_mul, hR,
        mapMat_smul, mapMat_id, matSmul_smul, half_sq_four, matSmul_one]

private theorem scaleHalf_mul_eq {N : Nat} {A B C : Mat Z8 N}
    (h : matMul A B = matSmul (z8OfInt 2) C) :
    matMul (scaleHalf A) (scaleHalf B) = scaleHalf C := by
  simp only [scaleHalf]
  rw [matSmul_mul, matMul_smul, matSmul_smul, ← mapMat_mul, h, mapMat_smul, matSmul_smul, half_sq_two]

private theorem scaleHalf_eq_id {N : Nat} {M : Mat Z8 N}
    (h : M = matSmul (z8OfInt 2) (matId N)) : scaleHalf M = matId N := by
  simp only [scaleHalf, h, mapMat_smul, mapMat_id, matSmul_smul, half_two, matSmul_one]

private theorem scaleHalf_conj_eq_smul_pauli {n : Nat} {M : Mat Z8 (2 ^ n)}
    (hU : IsUnitary (scaleHalf M)) {z1 x1 z2 x2 : Fin (2 ^ n)} {α : Z8}
    (h : matMul M (pauliMat n z1 x1) = matMul (matSmul α (pauliMat n z2 x2)) M) :
    matConj (scaleHalf M) (pauliMat n z1 x1) = matSmul (z8ToDZ8.toFun α) (pauliMat n z2 x2) := by
  rw [matConj_eq_iff_mul_eq hU]; simp only [scaleHalf]
  rw [← mapMat_pauliMat z8ToDZ8 z1 x1, ← mapMat_pauliMat z8ToDZ8 z2 x2,
      matSmul_mul, matMul_smul, matSmul_mul, ← mapMat_mul, h, mapMat_mul, mapMat_smul, matSmul_mul]

private theorem scaleHalf_inC2_4 {M : Mat Z8 (2 ^ 2)} (hU : IsUnitary (scaleHalf M))
    (zx0 xx0 zx1 xx1 zz0 xz0 zz1 xz1 : Fin (2 ^ 2)) (αx0 αx1 αz0 αz1 : Z8)
    (hαx0 : IsUnitScalar (z8ToDZ8.toFun αx0)) (hαx1 : IsUnitScalar (z8ToDZ8.toFun αx1))
    (hαz0 : IsUnitScalar (z8ToDZ8.toFun αz0)) (hαz1 : IsUnitScalar (z8ToDZ8.toFun αz1))
    (hx0 : matMul M (pauliX 2 ⟨0, by decide⟩) = matMul (matSmul αx0 (pauliMat 2 zx0 xx0)) M)
    (hx1 : matMul M (pauliX 2 ⟨1, by decide⟩) = matMul (matSmul αx1 (pauliMat 2 zx1 xx1)) M)
    (hz0 : matMul M (pauliZ 2 ⟨0, by decide⟩) = matMul (matSmul αz0 (pauliMat 2 zz0 xz0)) M)
    (hz1 : matMul M (pauliZ 2 ⟨1, by decide⟩) = matMul (matSmul αz1 (pauliMat 2 zz1 xz1)) M) :
    InCH 1 (scaleHalf M) := by
  apply inC2_of_generators hU
  · intro ⟨q, hq⟩
    match q with
    | 0 => exact ⟨zx0, xx0, z8ToDZ8.toFun αx0, hαx0, scaleHalf_conj_eq_smul_pauli hU hx0⟩
    | 1 => exact ⟨zx1, xx1, z8ToDZ8.toFun αx1, hαx1, scaleHalf_conj_eq_smul_pauli hU hx1⟩
    | _ + 2 => omega
  · intro ⟨q, hq⟩
    match q with
    | 0 => exact ⟨zz0, xz0, z8ToDZ8.toFun αz0, hαz0, scaleHalf_conj_eq_smul_pauli hU hz0⟩
    | 1 => exact ⟨zz1, xz1, z8ToDZ8.toFun αz1, hαz1, scaleHalf_conj_eq_smul_pauli hU hz1⟩
    | _ + 2 => omega

private theorem scaleHalf_blkDiag {n : Nat} (A B : Mat Z8 (2 ^ n)) :
    scaleHalf (blkDiag A B) = blkDiag (scaleHalf A) (scaleHalf B) := by
  apply matExt; intro i j
  simp only [scaleHalf, matSmul, mapMat, blkDiag]
  split
  · split <;> rfl
  · rw [z8ToDZ8.map_zero, rmul_zero]

/-- Helper: `V = blkDiag D (C * D)` with `D` diagonal and `C ∈ C_2(2)` conjugates every
    `pauliZ 3 q` into `C_2(3)` (and hence every `Z^z` into `C_2(3)`!). -/
private theorem ctrl_diag_conj_Z_inC2 {D C : Mat DZ8 (2 ^ 2)}
    (hC : InCH 1 C)
    (hD_commZ : ∀ z : Fin (2 ^ 2), matConj D (pauliMat 2 z ⟨0, by decide⟩) = pauliMat 2 z ⟨0, by decide⟩)
    (z : Fin (2 ^ 3)) :
    InCH 1 (matConj (blkDiag D (matMul C D)) (pauliMat 3 z ⟨0, by decide⟩)) := by
  let zlo : Fin (2 ^ 2) := ⟨z.val % 4, Nat.mod_lt z.val (by decide)⟩
  have hP : (pauliMat 3 z ⟨0, by decide⟩ : Mat DZ8 (2 ^ 3)) =
      blkDiag (pauliMat 2 zlo ⟨0, by decide⟩)
              (matSmul (signVal (4 ≤ z.val)) (pauliMat 2 zlo ⟨0, by decide⟩)) := by
    by_cases hz : 4 ≤ z.val
    · simp only [hz, decide_true, signVal_true, ← matNeg_eq_smul]
      have h1 : blkDiag (pauliMat 2 zlo ⟨0, by decide⟩ : Mat DZ8 (2 ^ 2))
                        (matNeg (pauliMat 2 zlo ⟨0, by decide⟩)) =
          matMul (pauliHiZ 2) (kronId (pauliMat 2 zlo ⟨0, by decide⟩)) := by
        rw [pauliHiZ_eq_blkDiag, kronId, blkDiag_mul, matId_mul, matNeg_mul, matId_mul]
      rw [h1, pauliMat_kronId, pauliHiZ, pauliZ, pauliMat_mul, bitDot_zero_right, signVal_false, matSmul_one]
      congr 1
      apply Fin.ext; simp only [finXor, zlo]
      have hlt := z.isLt
      have hcases : z.val = 4 ∨ z.val = 5 ∨ z.val = 6 ∨ z.val = 7 := by omega
      rcases hcases with h | h | h | h <;> simp [h]
    · simp only [hz, decide_false, signVal_false, matSmul_one]
      change _ = kronId (pauliMat 2 zlo ⟨0, by decide⟩)
      rw [pauliMat_kronId]
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
  rw [hP, matConj, blkDiag_dag, blkDiag_mul, blkDiag_mul]
  change InCH 1 (blkDiag (matConj D (pauliMat 2 zlo ⟨0, by decide⟩))
                         (matConj (matMul C D) (matSmul (signVal (4 ≤ z.val)) (pauliMat 2 zlo ⟨0, by decide⟩))))
  rw [hD_commZ zlo, matConj_smul_right, matConj_comp, hD_commZ zlo]
  have hP0 : IsPauliProj (pauliMat 2 zlo ⟨0, by decide⟩ : Mat DZ8 (2 ^ 2)) := isPauliProj_pauliMat _ _
  have hQ0 : IsPauliProj (matSmul (signVal (4 ≤ z.val)) (matConj C (pauliMat 2 zlo ⟨0, by decide⟩))) :=
    isPauliProj_smul (isUnitScalar_signVal _) (hC.2 _ hP0)
  have hP0_herm : matDag (pauliMat 2 zlo ⟨0, by decide⟩ : Mat DZ8 (2 ^ 2)) = pauliMat 2 zlo ⟨0, by decide⟩ := by
    rw [pauliMat_dag, bitDot_zero_right, signVal_false, matSmul_one]
  have hQ0_herm : matDag (matSmul (signVal (4 ≤ z.val)) (matConj C (pauliMat 2 zlo ⟨0, by decide⟩))) =
      matSmul (signVal (4 ≤ z.val)) (matConj C (pauliMat 2 zlo ⟨0, by decide⟩)) := by
    rw [matDag_smul, signVal_star, matConj_dag_eq, hP0_herm]
  apply blkDiag_pauli_inC2 hP0 hQ0
  rw [hP0_herm, hQ0_herm]
  exact isPauliProj_comm hQ0 hP0

/-- Factor `pauliMat 3 z x = (Z^z) * (X^x)` so left-Clifford invariance reduces `InCH 2 (matConj V (pauliMat 3 z x))`
    to `InCH 2 (matConj V (pauliMat 3 0 x))` whenever `V Z^z V† ∈ C_2(3)`! -/
private theorem inC3_conj_pauliMat_iff_X {V : Mat DZ8 (2 ^ 3)} (hV : IsUnitary V)
    (hZ : ∀ z : Fin (2 ^ 3), InCH 1 (matConj V (pauliMat 3 z ⟨0, by decide⟩)))
    (z x : Fin (2 ^ 3)) :
    InCH 2 (matConj V (pauliMat 3 z x)) ↔ InCH 2 (matConj V (pauliMat 3 ⟨0, by decide⟩ x)) := by
  have hfac : (pauliMat 3 z x : Mat DZ8 (2 ^ 3)) =
      matMul (pauliMat 3 z ⟨0, by decide⟩) (pauliMat 3 ⟨0, by decide⟩ x) := by
    rw [pauliMat_mul, bitDot_zero_left, signVal_false, matSmul_one]
    congr 1; exact (finXor_zero_right z).symm; exact (finXor_zero_left x).symm
  rw [hfac, matConj_mul hV]
  exact clifford_mul_left_iff 1 (hZ z)

-- ============================================================================
-- SECTION 4: EXACT 8x8 CERTIFICATE FOR V_tiny = ctrl_hi(SWAP_{1,2} H_1) T_1
-- ============================================================================

/-- `2 · D_tiny` over `Z8 = Z[zeta_8]`, where `D_tiny = T_1 ⊗ I_2 = diag(1, 1, zeta_8, zeta_8)`. -/
def Dtiny_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨2, 0, 0, 0⟩
  | 1, 1 => ⟨2, 0, 0, 0⟩
  | 2, 2 => ⟨0, 2, 0, 0⟩
  | 3, 3 => ⟨0, 2, 0, 0⟩
  | _, _ => rzero

/-- `2 · C_tiny` over `Z8`, where `C_tiny = SWAP_{1,2} (H_1 ⊗ I_2)`. -/
def Ctiny_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, 1, 0, -1⟩ | 0, 2 => ⟨0, 1, 0, -1⟩
  | 1, 0 => ⟨0, 1, 0, -1⟩ | 1, 2 => ⟨0, -1, 0, 1⟩
  | 2, 1 => ⟨0, 1, 0, -1⟩ | 2, 3 => ⟨0, 1, 0, -1⟩
  | 3, 1 => ⟨0, 1, 0, -1⟩ | 3, 3 => ⟨0, -1, 0, 1⟩
  | _, _ => rzero

/-- `2 · (C_tiny D_tiny)` over `Z8`. -/
def CDtiny_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, 1, 0, -1⟩ | 0, 2 => ⟨1, 0, 1, 0⟩
  | 1, 0 => ⟨0, 1, 0, -1⟩ | 1, 2 => ⟨-1, 0, -1, 0⟩
  | 2, 1 => ⟨0, 1, 0, -1⟩ | 2, 3 => ⟨1, 0, 1, 0⟩
  | 3, 1 => ⟨0, 1, 0, -1⟩ | 3, 3 => ⟨-1, 0, -1, 0⟩
  | _, _ => rzero

/-- Exact cleared-denominator 8x8 matrix `2 · V_tiny` over `Z8 = Z[zeta_8]`. -/
def Vtiny_int : Mat Z8 (2 ^ 3) := blkDiag Dtiny_int CDtiny_int

/-- Exact 8x8 unitary `V_tiny ∈ U(8) ∩ M_8((1/2) Z[zeta_8])`. -/
def Vtiny : Mat DZ8 (2 ^ 3) := scaleHalf Vtiny_int

private def Dtiny : Mat DZ8 (2 ^ 2) := scaleHalf Dtiny_int
private def Ctiny : Mat DZ8 (2 ^ 2) := scaleHalf Ctiny_int

/-- Cleared-denominator unitarity of `2 · V_tiny` over `Z[zeta_8]`: `(2 V_tiny)† (2 V_tiny) = 4 I_8`. -/
theorem vtiny_int_unitary :
    matMul (matDag Vtiny_int) Vtiny_int = matSmul (z8OfInt 4) (matId (2 ^ 3)) ∧
    matMul Vtiny_int (matDag Vtiny_int) = matSmul (z8OfInt 4) (matId (2 ^ 3)) :=
  ⟨matExt (by decide), matExt (by decide)⟩

/-- Exact unitarity of `V_tiny` over `DZ8 = Z[zeta_8][1/2]`. -/
theorem vtiny_unitary : IsUnitary Vtiny :=
  scaleHalf_unitary vtiny_int_unitary.1 vtiny_int_unitary.2

private theorem dtiny_unitary : IsUnitary Dtiny :=
  scaleHalf_unitary (matExt (by decide)) (matExt (by decide))

private theorem ctiny_unitary : IsUnitary Ctiny :=
  scaleHalf_unitary (matExt (by decide)) (matExt (by decide))

private theorem vtiny_eq_blkDiag : Vtiny = blkDiag Dtiny (matMul Ctiny Dtiny) := by
  have hmul : matMul Ctiny Dtiny = scaleHalf CDtiny_int := scaleHalf_mul_eq (matExt (by decide))
  rw [hmul]; exact scaleHalf_blkDiag Dtiny_int CDtiny_int

private theorem ctiny_inC2 : InCH 1 Ctiny :=
  scaleHalf_inC2_4 ctiny_unitary
    ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
    ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
    rone rone rone rone
    z8_unit_one z8_unit_one z8_unit_one z8_unit_one
    (matExt (by decide)) (matExt (by decide)) (matExt (by decide)) (matExt (by decide))

private theorem dtiny_commZ (z : Fin (2 ^ 2)) :
    matConj Dtiny (pauliMat 2 z ⟨0, by decide⟩) = pauliMat 2 z ⟨0, by decide⟩ := by
  rw [matConj_eq_iff_mul_eq dtiny_unitary]
  simp only [Dtiny, scaleHalf]
  rw [← mapMat_pauliMat z8ToDZ8 z ⟨0, by decide⟩, matSmul_mul, matMul_smul, ← mapMat_mul, ← mapMat_mul]
  congr 2
  exact matExt (by revert z; decide)

private theorem vtiny_conj_Z_inC2 (z : Fin (2 ^ 3)) :
    InCH 1 (matConj Vtiny (pauliMat 3 z ⟨0, by decide⟩)) := by
  rw [vtiny_eq_blkDiag]; exact ctrl_diag_conj_Z_inC2 ctiny_inC2 dtiny_commZ z

/-- `V_tiny X_2 V_tiny† ∈ C_2(3)` (qubit 0 = LSB bit 0 = paper q_2 commutes with T_1!). -/
private theorem vtiny_conj_X2_inC2 : InCH 1 (matConj Vtiny (pauliX 3 ⟨0, by decide⟩)) := by
  rw [vtiny_eq_blkDiag, pauliX_succ_lt ⟨0, by decide⟩, blkDiag_conj_kronId]
  have hD_X0 : matConj Dtiny (pauliX 2 ⟨0, by decide⟩) = pauliX 2 ⟨0, by decide⟩ := by
    rw [matConj_eq_iff_mul_eq dtiny_unitary]; simp only [Dtiny, scaleHalf]
    rw [← mapMat_pauliX z8ToDZ8 ⟨0, by decide⟩, matSmul_mul, matMul_smul, ← mapMat_mul, ← mapMat_mul]
    congr 2; exact matExt (by decide)
  rw [matConj_comp, hD_X0]
  have hP := isPauliProj_pauliX (R := DZ8) (n := 2) ⟨0, by decide⟩
  have hQ := ctiny_inC2.2 _ hP
  apply blkDiag_pauli_inC2 hP hQ
  rw [pauliX_dag, matConj_dag_eq, pauliX_dag]; exact isPauliProj_comm hQ hP

/-- `2 · A_1 = 2 · (D_tiny X_1 D_tiny†)` over `Z8`. -/
private def Atiny1_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 2 => ⟨0, 0, 0, -2⟩
  | 1, 3 => ⟨0, 0, 0, -2⟩
  | 2, 0 => ⟨0, 2, 0, 0⟩
  | 3, 1 => ⟨0, 2, 0, 0⟩
  | _, _ => rzero

/-- `2 · (C_tiny A_1 C_tiny†)` over `Z8`. -/
private def Btiny1_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, 1, 0, -1⟩ | 0, 1 => ⟨0, 1, 0, 1⟩
  | 1, 0 => ⟨0, -1, 0, -1⟩ | 1, 1 => ⟨0, -1, 0, 1⟩
  | 2, 2 => ⟨0, 1, 0, -1⟩ | 2, 3 => ⟨0, 1, 0, 1⟩
  | 3, 2 => ⟨0, -1, 0, -1⟩ | 3, 3 => ⟨0, -1, 0, 1⟩
  | _, _ => rzero

private theorem scaleHalf_conj_eq_scaleHalf {N : Nat} {V R0 P : Mat Z8 N}
    (hV : IsUnitary (scaleHalf V))
    (h : matMul (matSmul (z8OfInt 2) V) P = matMul R0 V) :
    matConj (scaleHalf V) (mapMat z8ToDZ8 P) = scaleHalf R0 := by
  rw [matConj_eq_iff_mul_eq hV]
  simp only [scaleHalf]
  rw [matSmul_mul, matSmul_mul, matMul_smul, matSmul_smul]
  conv => rhs; rw [← mapMat_mul, ← h, mapMat_mul, mapMat_smul, matSmul_mul, matSmul_smul, half_sq_two]

private theorem scaleHalf_blkAntidiag {n : Nat} (A B : Mat Z8 (2 ^ n)) :
    scaleHalf (blkAntidiag A B) = blkAntidiag (scaleHalf A) (scaleHalf B) := by
  apply matExt; intro i j
  simp only [scaleHalf, matSmul, mapMat, blkAntidiag]
  split
  · split <;> rfl
  · rw [z8ToDZ8.map_zero, rmul_zero]

private theorem scaleHalf_blkAntidiag_not_pauli {n : Nat} {A : Mat Z8 (2 ^ n)}
    (c1 c2 : Fin (2 ^ n)) (hne : c1 ≠ c2)
    (h1 : A ⟨0, Nat.two_pow_pos n⟩ c1 ≠ rzero)
    (h2 : A ⟨0, Nat.two_pow_pos n⟩ c2 ≠ rzero) :
    ¬ IsPauliProj (blkAntidiag (scaleHalf A) (matDag (scaleHalf A))) := by
  let k1 : Fin (2 ^ (n + 1)) := ⟨2 ^ n + c1.val, by rw [Nat.pow_succ]; have := c1.isLt; omega⟩
  let k2 : Fin (2 ^ (n + 1)) := ⟨2 ^ n + c2.val, by rw [Nat.pow_succ]; have := c2.isLt; omega⟩
  have hk_ne : k1 ≠ k2 := fun h => hne (Fin.ext (by have hv := congrArg Fin.val h; simp [k1, k2] at hv; omega))
  have hhalf_ne : ∀ x : Z8, x ≠ rzero → rmul dz8Half (z8ToDZ8.toFun x) ≠ rzero := by
    intro x hx hmul
    apply hx
    have h2 : rmul (z8ToDZ8.toFun (z8OfInt 2)) (rmul dz8Half (z8ToDZ8.toFun x)) = rzero := by
      rw [hmul, rmul_zero]
    rw [← CommRingTwoCancel.mul_assoc, CommRingTwoCancel.mul_comm _ dz8Half, half_two,
        CommRingTwoCancel.one_mul] at h2
    cases x with | mk a0 a1 a2 a3 =>
    simp only [z8ToDZ8, Cyc8.mapHom, rzero, Cyc8.zero, Cyc8.mk.injEq] at h2 ⊢
    exact ⟨intToDyadic_injective _ _ h2.1, intToDyadic_injective _ _ h2.2.1,
           intToDyadic_injective _ _ h2.2.2.1, intToDyadic_injective _ _ h2.2.2.2⟩
  have hhi0 : hiBit (⟨0, Nat.two_pow_pos (n + 1)⟩ : Fin (2 ^ (n + 1))) = false := by
    simp only [hiBit, decide_eq_false_iff_not]; have := Nat.two_pow_pos n; omega
  have hlo0 : loIdx (⟨0, Nat.two_pow_pos (n + 1)⟩ : Fin (2 ^ (n + 1))) = ⟨0, Nat.two_pow_pos n⟩ :=
    Fin.ext (Nat.zero_mod _)
  have hhi1 : hiBit k1 = true := hiBit_hi c1
  have hlo1 : loIdx k1 = c1 := loIdx_hi c1
  have hhi2 : hiBit k2 = true := hiBit_hi c2
  have hlo2 : loIdx k2 = c2 := loIdx_hi c2
  apply not_isPauliProj_of_two_nonzero_row0 k1 k2 hk_ne
  · simp only [blkAntidiag, hhi0, hhi1, hlo0, hlo1, Bool.false_eq_true, ne_eq,
               not_false_eq_true, ↓reduceIte, scaleHalf, matSmul, mapMat]
    exact hhalf_ne _ h1
  · simp only [blkAntidiag, hhi0, hhi2, hlo0, hlo2, Bool.false_eq_true, ne_eq,
               not_false_eq_true, ↓reduceIte, scaleHalf, matSmul, mapMat]
    exact hhalf_ne _ h2

private def Wtiny1_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 2 => ⟨1, 0, -1, 0⟩  | 0, 3 => ⟨1, 0, 1, 0⟩
  | 1, 2 => ⟨-1, 0, -1, 0⟩ | 1, 3 => ⟨-1, 0, 1, 0⟩
  | 2, 0 => ⟨1, 0, 1, 0⟩   | 2, 1 => ⟨-1, 0, 1, 0⟩
  | 3, 0 => ⟨1, 0, -1, 0⟩  | 3, 1 => ⟨-1, 0, -1, 0⟩
  | _, _ => rzero

private theorem vtiny_conj_X1_inC3 : InCH 2 (matConj Vtiny (pauliX 3 ⟨1, by decide⟩)) := by
  rw [vtiny_eq_blkDiag, pauliX_succ_lt ⟨1, by decide⟩, blkDiag_conj_kronId]
  have hA_eq : matConj Dtiny (pauliX 2 ⟨1, by decide⟩) = scaleHalf Atiny1_int := by
    have h := scaleHalf_conj_eq_scaleHalf dtiny_unitary
      (R0 := Atiny1_int) (P := pauliX 2 ⟨1, by decide⟩) (matExt (by decide))
    rwa [mapMat_pauliX] at h
  have hA_u : IsUnitary (scaleHalf Atiny1_int) :=
    scaleHalf_unitary (matExt (by decide)) (matExt (by decide))
  have hA_c2 : InCH 1 (scaleHalf Atiny1_int) :=
    scaleHalf_inC2_4 hA_u
      ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩
      ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩
      rone z8NegImagI rone (rneg rone)
      z8_unit_one z8_unit_neg_i z8_unit_one z8_unit_neg_one
      (matExt (by decide)) (matExt (by decide)) (matExt (by decide)) (matExt (by decide))
  rw [matConj_comp, hA_eq]
  have hB_c2 : InCH 1 (matConj Ctiny (scaleHalf Atiny1_int)) :=
    inC2_mul (inC2_mul ctiny_inC2 hA_c2) (inC2_dag ctiny_inC2)
  have hB_eq : matConj Ctiny (scaleHalf Atiny1_int) = scaleHalf Btiny1_int := by
    rw [matConj_eq_iff_mul_eq ctiny_unitary]
    have hmul : matMul Ctiny_int Atiny1_int = matMul Btiny1_int Ctiny_int := matExt (by decide)
    simp only [Ctiny, scaleHalf]
    rw [matSmul_mul, matMul_smul, matSmul_smul, ← mapMat_mul, hmul, mapMat_mul,
        ← matSmul_smul, ← matMul_smul, ← matSmul_mul]
  rw [hB_eq]
  have hW_sq : matMul (matMul (matDag (scaleHalf Atiny1_int)) (scaleHalf Btiny1_int))
                      (matMul (matDag (scaleHalf Atiny1_int)) (scaleHalf Btiny1_int)) = matId (2 ^ 2) := by
    have h1 : matMul (matDag (scaleHalf Atiny1_int)) (scaleHalf Btiny1_int) = scaleHalf Wtiny1_int := by
      rw [scaleHalf_dag]; exact scaleHalf_mul_eq (matExt (by decide))
    rw [h1]
    have h2 : matMul (scaleHalf Wtiny1_int) (scaleHalf Wtiny1_int) =
              scaleHalf (matSmul (z8OfInt 2) (matId (2 ^ 2))) := scaleHalf_mul_eq (matExt (by decide))
    rw [h2]; exact scaleHalf_eq_id rfl
  apply blkDiag_in_C3 hA_c2 (by rw [← hB_eq]; exact hB_c2)
  · rw [hW_sq]; exact isPauliProj_id
  · rw [hW_sq, matDag_id]; left; rfl

private def Ctinydag2_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨1, 0, 0, 0⟩ | 0, 1 => ⟨1, 0, 0, 0⟩  | 0, 2 => ⟨1, 0, 0, 0⟩  | 0, 3 => ⟨1, 0, 0, 0⟩
  | 1, 0 => ⟨1, 0, 0, 0⟩ | 1, 1 => ⟨-1, 0, 0, 0⟩ | 1, 2 => ⟨1, 0, 0, 0⟩  | 1, 3 => ⟨-1, 0, 0, 0⟩
  | 2, 0 => ⟨1, 0, 0, 0⟩ | 2, 1 => ⟨1, 0, 0, 0⟩  | 2, 2 => ⟨-1, 0, 0, 0⟩ | 2, 3 => ⟨-1, 0, 0, 0⟩
  | 3, 0 => ⟨1, 0, 0, 0⟩ | 3, 1 => ⟨-1, 0, 0, 0⟩ | 3, 2 => ⟨-1, 0, 0, 0⟩ | 3, 3 => ⟨1, 0, 0, 0⟩
  | _, _ => rzero

private theorem vtiny_conj_Xctrl_inC3 : InCH 2 (matConj Vtiny (pauliHiX 2)) := by
  rw [vtiny_eq_blkDiag, blkDiag_conj_hiX]
  have h1 : matMul (matMul Ctiny Dtiny) (matDag Dtiny) = Ctiny := by
    rw [matMul_assoc, dtiny_unitary.2, matMul_id]
  have h2 : matMul Dtiny (matDag (matMul Ctiny Dtiny)) = matDag Ctiny := by
    rw [matDag_mul, ← matMul_assoc, dtiny_unitary.2, matId_mul]
  rw [h1, h2, ← blkAntidiag_eq_hiX_mul_blkDiag]
  have hB : matDag (matDag Ctiny) = Ctiny := matDag_dag Ctiny
  conv => arg 2; arg 2; rw [← hB]
  have hCt2 : matMul (matDag Ctiny) (matDag Ctiny) = scaleHalf Ctinydag2_int := by
    rw [Ctiny, scaleHalf_dag]; exact scaleHalf_mul_eq (matExt (by decide))
  have hCt4 : matMul (matMul (matDag Ctiny) (matDag Ctiny)) (matMul (matDag Ctiny) (matDag Ctiny)) = matId (2 ^ 2) := by
    rw [hCt2]
    have hmul : matMul (scaleHalf Ctinydag2_int) (scaleHalf Ctinydag2_int) =
                scaleHalf (matSmul (z8OfInt 2) (matId (2 ^ 2))) := scaleHalf_mul_eq (matExt (by decide))
    rw [hmul]; exact scaleHalf_eq_id rfl
  apply blkAntidiag_in_C3 (inC2_dag ctiny_inC2)
  · rw [hCt4]; exact isPauliProj_id
  · rw [hCt4, matDag_id]; left; rfl

/-- Exact 6/6 single-qubit generators of `V_tiny` lie in `C_3(3)`. -/
theorem vtiny_generators_in_C3 :
    (∀ q : Fin 3, InCH 2 (matConj Vtiny (pauliX 3 q))) ∧
    (∀ q : Fin 3, InCH 2 (matConj Vtiny (pauliZ 3 q))) := by
  constructor
  · intro ⟨q, hq⟩
    match q with
    | 0 => exact inCH_mono 1 vtiny_conj_X2_inC2
    | 1 => exact vtiny_conj_X1_inC3
    | 2 => exact vtiny_conj_Xctrl_inC3
    | _ + 3 => omega
  · intro q
    exact inCH_mono 1 (vtiny_conj_Z_inC2 ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩)

private def Ftiny1_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨1, 0, -1, 0⟩ | 0, 1 => ⟨-1, 0, 1, 0⟩
  | 1, 2 => ⟨1, 0, -1, 0⟩ | 1, 3 => ⟨-1, 0, 1, 0⟩
  | 2, 0 => ⟨1, 0, 1, 0⟩  | 2, 1 => ⟨1, 0, 1, 0⟩
  | 3, 2 => ⟨1, 0, 1, 0⟩  | 3, 3 => ⟨1, 0, 1, 0⟩
  | _, _ => rzero

private def Ftiny2_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, 0, -1, 0⟩ | 0, 1 => ⟨0, 0, 1, 0⟩  | 0, 2 => ⟨0, 0, 1, 0⟩  | 0, 3 => ⟨0, 0, -1, 0⟩
  | 1, 0 => ⟨1, 0, 0, 0⟩  | 1, 1 => ⟨1, 0, 0, 0⟩  | 1, 2 => ⟨-1, 0, 0, 0⟩ | 1, 3 => ⟨-1, 0, 0, 0⟩
  | 2, 0 => ⟨1, 0, 0, 0⟩  | 2, 1 => ⟨-1, 0, 0, 0⟩ | 2, 2 => ⟨1, 0, 0, 0⟩  | 2, 3 => ⟨-1, 0, 0, 0⟩
  | 3, 0 => ⟨0, 0, 1, 0⟩  | 3, 1 => ⟨0, 0, 1, 0⟩  | 3, 2 => ⟨0, 0, 1, 0⟩  | 3, 3 => ⟨0, 0, 1, 0⟩
  | _, _ => rzero

private def Ftiny4_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, 0, 1, 0⟩  | 0, 1 => ⟨1, 0, 0, 0⟩  | 0, 2 => ⟨1, 0, 0, 0⟩  | 0, 3 => ⟨0, 0, -1, 0⟩
  | 1, 0 => ⟨0, 0, -1, 0⟩ | 1, 1 => ⟨1, 0, 0, 0⟩  | 1, 2 => ⟨-1, 0, 0, 0⟩ | 1, 3 => ⟨0, 0, -1, 0⟩
  | 2, 0 => ⟨0, 0, -1, 0⟩ | 2, 1 => ⟨-1, 0, 0, 0⟩ | 2, 2 => ⟨1, 0, 0, 0⟩  | 2, 3 => ⟨0, 0, -1, 0⟩
  | 3, 0 => ⟨0, 0, 1, 0⟩  | 3, 1 => ⟨-1, 0, 0, 0⟩ | 3, 2 => ⟨-1, 0, 0, 0⟩ | 3, 3 => ⟨0, 0, -1, 0⟩
  | _, _ => rzero

/-- Exact 2-cycle escape of `V_tiny (X_ctrl X_1) V_tiny†` and `V_tiny` from `C_∞(3)`
    (in particular `V_tiny (X_ctrl X_1) V_tiny† ∉ C_3(3)` and `V_tiny ∉ C_4(3)`). -/
theorem vtiny_XctrlX1_not_in_C_inf :
    (∀ k : Nat, ¬ InCH k (matConj Vtiny (pauliMat 3 ⟨0, by decide⟩ ⟨6, by decide⟩))) ∧
    (∀ k : Nat, ¬ InCH k Vtiny) := by
  let F1 := scaleHalf Ftiny1_int
  let F2 := scaleHalf Ftiny2_int
  let F4 := scaleHalf Ftiny4_int
  let R0 : Mat DZ8 (2 ^ 3) := blkAntidiag F1 (matDag F1)
  let R1 : Mat DZ8 (2 ^ 3) := blkAntidiag F2 (matDag F2)
  let R2 : Mat DZ8 (2 ^ 3) := blkAntidiag F4 (matDag F4)
  have hR0 : R0 = matConj Vtiny (pauliMat 3 ⟨0, by decide⟩ ⟨6, by decide⟩) := by
    symm
    have h := scaleHalf_conj_eq_scaleHalf vtiny_unitary
      (R0 := blkAntidiag Ftiny1_int (matDag Ftiny1_int))
      (P := pauliMat 3 ⟨0, by decide⟩ ⟨6, by decide⟩) (matExt (by decide))
    rw [mapMat_pauliMat, scaleHalf_blkAntidiag, ← scaleHalf_dag] at h
    exact h
  have hF12 : matMul F1 F1 = F2 := scaleHalf_mul_eq (matExt (by decide))
  have hF24 : matMul F2 F2 = F4 := scaleHalf_mul_eq (matExt (by decide))
  have hF42 : matMul F4 F4 = F2 := scaleHalf_mul_eq (matExt (by decide))
  have h01 : R1 = matConj R0 (pauliHiX 2) := by
    rw [blkAntidiag_herm_conj_hiX, hF12]
  have h12 : R2 = matConj R1 (pauliHiX 2) := by
    rw [blkAntidiag_herm_conj_hiX, hF24]
  have h21 : R1 = matConj R2 (pauliHiX 2) := by
    rw [blkAntidiag_herm_conj_hiX, hF42]
  have hnot1 : ¬ IsPauliProj R1 :=
    scaleHalf_blkAntidiag_not_pauli ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide)
  have hnot2 : ¬ IsPauliProj R2 :=
    scaleHalf_blkAntidiag_not_pauli ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide)
  have ⟨hR0_not, hV_not⟩ := not_in_C_inf_of_two_cycle
    (isPauliProj_pauliMat ⟨0, by decide⟩ ⟨6, by decide⟩)
    (isPauliProj_pauliX ⟨2, by decide⟩) hR0 h01 h12 h21 hnot1 hnot2
  exact ⟨by rw [← hR0]; exact hR0_not, hV_not⟩

/-- Exact 64-Pauli characterization of `S_3(V_tiny)`:
    `V_tiny (Z^z X^x) V_tiny† ∈ C_3(3)` iff `¬ (x_ctrl = 1 ∧ x_1 = 1)` (i.e. `x.val < 6`). -/
theorem vtiny_pauli_in_C3_iff (z x : Fin (2 ^ 3)) :
    InCH 2 (matConj Vtiny (pauliMat 3 z x)) ↔ x.val < 6 := by
  rw [inC3_conj_pauliMat_iff_X vtiny_unitary vtiny_conj_Z_inC2 z x]
  have hX2_shift : ∀ y : Fin (2 ^ 3),
      InCH 2 (matConj Vtiny (pauliMat 3 ⟨0, by decide⟩ (finXor ⟨1, by decide⟩ y))) ↔
      InCH 2 (matConj Vtiny (pauliMat 3 ⟨0, by decide⟩ y)) := by
    intro y
    have hfac : (pauliMat 3 ⟨0, by decide⟩ (finXor ⟨1, by decide⟩ y) : Mat DZ8 (2 ^ 3)) =
        matMul (pauliX 3 ⟨0, by decide⟩) (pauliMat 3 ⟨0, by decide⟩ y) := by
      simp only [pauliX, pauliMat_mul, bitDot_zero_left, signVal_false, matSmul_one, finXor_self]
    rw [hfac, matConj_mul vtiny_unitary]
    exact clifford_mul_left_iff 1 vtiny_conj_X2_inC2
  have hpass0 : InCH 2 (matConj Vtiny (pauliMat 3 ⟨0, by decide⟩ ⟨0, by decide⟩)) := by
    rw [pauliMat_zero, matConj_id vtiny_unitary]; exact inCH_mono 1 inC2_id
  have hpass2 : InCH 2 (matConj Vtiny (pauliMat 3 ⟨0, by decide⟩ ⟨2, by decide⟩)) :=
    vtiny_conj_X1_inC3
  have hpass4 : InCH 2 (matConj Vtiny (pauliMat 3 ⟨0, by decide⟩ ⟨4, by decide⟩)) :=
    vtiny_conj_Xctrl_inC3
  have hfail6 : ¬ InCH 2 (matConj Vtiny (pauliMat 3 ⟨0, by decide⟩ ⟨6, by decide⟩)) :=
    vtiny_XctrlX1_not_in_C_inf.1 2
  have hx := x.isLt
  match hxv : x.val with
  | 0 =>
    have hxe : x = ⟨0, by decide⟩ := Fin.ext hxv; subst hxe
    exact ⟨fun _ => by decide, fun _ => hpass0⟩
  | 1 =>
    have hxe : x = finXor ⟨1, by decide⟩ ⟨0, by decide⟩ := Fin.ext (by simp only [finXor, hxv]; decide)
    rw [hxe, hX2_shift]; exact ⟨fun _ => by decide, fun _ => hpass0⟩
  | 2 =>
    have hxe : x = ⟨2, by decide⟩ := Fin.ext hxv; subst hxe
    exact ⟨fun _ => by decide, fun _ => hpass2⟩
  | 3 =>
    have hxe : x = finXor ⟨1, by decide⟩ ⟨2, by decide⟩ := Fin.ext (by simp only [finXor, hxv]; decide)
    rw [hxe, hX2_shift]; exact ⟨fun _ => by decide, fun _ => hpass2⟩
  | 4 =>
    have hxe : x = ⟨4, by decide⟩ := Fin.ext hxv; subst hxe
    exact ⟨fun _ => by decide, fun _ => hpass4⟩
  | 5 =>
    have hxe : x = finXor ⟨1, by decide⟩ ⟨4, by decide⟩ := Fin.ext (by simp only [finXor, hxv]; decide)
    rw [hxe, hX2_shift]; exact ⟨fun _ => by decide, fun _ => hpass4⟩
  | 6 =>
    have hxe : x = ⟨6, by decide⟩ := Fin.ext hxv; subst hxe
    exact ⟨fun h => absurd h hfail6, fun h => absurd h (by decide)⟩
  | 7 =>
    have hxe : x = finXor ⟨1, by decide⟩ ⟨6, by decide⟩ := Fin.ext (by simp only [finXor, hxv]; decide)
    rw [hxe, hX2_shift]; exact ⟨fun h => absurd h hfail6, fun h => absurd h (by decide)⟩
  | _ + 8 => omega

/-- Exact 48/64 = 3/4 passing Pauli count for `V_tiny`. -/
theorem vtiny_exact_passing_count_48_of_64 :
    countFin (fun idx : Fin 64 => decide ((idx.val % 8) < 6)) = 48 := by decide

/-- Exact extension theorem for `V_tiny` over ANY injective *-ring extension `S` (in particular `C`). -/
theorem vtiny_refutes_over_any_extension {S : Type v} [StarCommRing S]
    (f : StarRingHom DZ8 S) (hf : ∀ a b, f.toFun a = f.toFun b → a = b) :
    IsUnitary (mapMat f Vtiny) ∧
    (∀ z x : Fin (2 ^ 3), InCH 2 (matConj (mapMat f Vtiny) (pauliMat 3 z x)) ↔ x.val < 6) ∧
    (∀ k : Nat, ¬ InCH k (mapMat f Vtiny)) := by
  refine ⟨(isUnitary_mapMat_iff f hf Vtiny).mpr vtiny_unitary, ?_, ?_⟩
  · intro z x
    rw [← mapMat_pauliMat f z x, ← mapMat_conj, inCH_iff_of_starRingHom_injective f hf 2]
    exact vtiny_pauli_in_C3_iff z x
  · intro k hk
    exact vtiny_XctrlX1_not_in_C_inf.2 k ((inCH_iff_of_starRingHom_injective f hf k Vtiny).mp hk)

-- ============================================================================
-- SECTION 5: EXACT 8x8 CERTIFICATE FOR V_3q_new = ctrl_hi((H_1 ⊗ H_2) SWAP) (T_1 ⊗ T_2)
-- ============================================================================

private def Dnew_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨2, 0, 0, 0⟩
  | 1, 1 => ⟨0, 2, 0, 0⟩
  | 2, 2 => ⟨0, 2, 0, 0⟩
  | 3, 3 => ⟨0, 0, 2, 0⟩
  | _, _ => rzero

private def Cnew_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨1, 0, 0, 0⟩ | 0, 1 => ⟨1, 0, 0, 0⟩  | 0, 2 => ⟨1, 0, 0, 0⟩  | 0, 3 => ⟨1, 0, 0, 0⟩
  | 1, 0 => ⟨1, 0, 0, 0⟩ | 1, 1 => ⟨1, 0, 0, 0⟩  | 1, 2 => ⟨-1, 0, 0, 0⟩ | 1, 3 => ⟨-1, 0, 0, 0⟩
  | 2, 0 => ⟨1, 0, 0, 0⟩ | 2, 1 => ⟨-1, 0, 0, 0⟩ | 2, 2 => ⟨1, 0, 0, 0⟩  | 2, 3 => ⟨-1, 0, 0, 0⟩
  | 3, 0 => ⟨1, 0, 0, 0⟩ | 3, 1 => ⟨-1, 0, 0, 0⟩ | 3, 2 => ⟨-1, 0, 0, 0⟩ | 3, 3 => ⟨1, 0, 0, 0⟩
  | _, _ => rzero

private def CDnew_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨1, 0, 0, 0⟩ | 0, 1 => ⟨0, 1, 0, 0⟩  | 0, 2 => ⟨0, 1, 0, 0⟩  | 0, 3 => ⟨0, 0, 1, 0⟩
  | 1, 0 => ⟨1, 0, 0, 0⟩ | 1, 1 => ⟨0, 1, 0, 0⟩  | 1, 2 => ⟨0, -1, 0, 0⟩ | 1, 3 => ⟨0, 0, -1, 0⟩
  | 2, 0 => ⟨1, 0, 0, 0⟩ | 2, 1 => ⟨0, -1, 0, 0⟩ | 2, 2 => ⟨0, 1, 0, 0⟩  | 2, 3 => ⟨0, 0, -1, 0⟩
  | 3, 0 => ⟨1, 0, 0, 0⟩ | 3, 1 => ⟨0, -1, 0, 0⟩ | 3, 2 => ⟨0, -1, 0, 0⟩ | 3, 3 => ⟨0, 0, 1, 0⟩
  | _, _ => rzero

/-- Exact cleared-denominator 8x8 matrix `2 · V_3q_new` over `Z8 = Z[zeta_8]`. -/
def V3qnew_int : Mat Z8 (2 ^ 3) := blkDiag Dnew_int CDnew_int

/-- Exact 8x8 unitary `V_3q_new ∈ U(8) ∩ M_8((1/2) Z[zeta_8])`. -/
def V3qnew : Mat DZ8 (2 ^ 3) := scaleHalf V3qnew_int

private def Dnew : Mat DZ8 (2 ^ 2) := scaleHalf Dnew_int
private def Cnew : Mat DZ8 (2 ^ 2) := scaleHalf Cnew_int

/-- Cleared-denominator unitarity of `2 · V_3q_new` over `Z[zeta_8]`. -/
theorem v3qnew_int_unitary :
    matMul (matDag V3qnew_int) V3qnew_int = matSmul (z8OfInt 4) (matId (2 ^ 3)) ∧
    matMul V3qnew_int (matDag V3qnew_int) = matSmul (z8OfInt 4) (matId (2 ^ 3)) :=
  ⟨matExt (by decide), matExt (by decide)⟩

/-- Exact unitarity of `V_3q_new` over `DZ8 = Z[zeta_8][1/2]`. -/
theorem v3qnew_unitary : IsUnitary V3qnew :=
  scaleHalf_unitary v3qnew_int_unitary.1 v3qnew_int_unitary.2

private theorem dnew_unitary : IsUnitary Dnew :=
  scaleHalf_unitary (matExt (by decide)) (matExt (by decide))

private theorem cnew_unitary : IsUnitary Cnew :=
  scaleHalf_unitary (matExt (by decide)) (matExt (by decide))

private theorem v3qnew_eq_blkDiag : V3qnew = blkDiag Dnew (matMul Cnew Dnew) := by
  have hmul : matMul Cnew Dnew = scaleHalf CDnew_int := scaleHalf_mul_eq (matExt (by decide))
  rw [hmul]; exact scaleHalf_blkDiag Dnew_int CDnew_int

private theorem cnew_inC2 : InCH 1 Cnew :=
  scaleHalf_inC2_4 cnew_unitary
    ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
    ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
    rone rone rone rone
    z8_unit_one z8_unit_one z8_unit_one z8_unit_one
    (matExt (by decide)) (matExt (by decide)) (matExt (by decide)) (matExt (by decide))

private theorem dnew_commZ (z : Fin (2 ^ 2)) :
    matConj Dnew (pauliMat 2 z ⟨0, by decide⟩) = pauliMat 2 z ⟨0, by decide⟩ := by
  rw [matConj_eq_iff_mul_eq dnew_unitary]
  simp only [Dnew, scaleHalf]
  rw [← mapMat_pauliMat z8ToDZ8 z ⟨0, by decide⟩, matSmul_mul, matMul_smul, ← mapMat_mul, ← mapMat_mul]
  congr 2; exact matExt (by revert z; decide)

private theorem v3qnew_conj_Z_inC2 (z : Fin (2 ^ 3)) :
    InCH 1 (matConj V3qnew (pauliMat 3 z ⟨0, by decide⟩)) := by
  rw [v3qnew_eq_blkDiag]; exact ctrl_diag_conj_Z_inC2 cnew_inC2 dnew_commZ z

/-- `V_3q_new X_ctrl V_3q_new† = X_ctrl ⊗ C_new ∈ C_2(3)` (since `C_new† = C_new`!). -/
private theorem v3qnew_conj_Xctrl_inC2 : InCH 1 (matConj V3qnew (pauliHiX 2)) := by
  rw [v3qnew_eq_blkDiag, blkDiag_conj_hiX]
  have h1 : matMul (matMul Cnew Dnew) (matDag Dnew) = Cnew := by
    rw [matMul_assoc, dnew_unitary.2, matMul_id]
  have h2 : matMul Dnew (matDag (matMul Cnew Dnew)) = matDag Cnew := by
    rw [matDag_mul, ← matMul_assoc, dnew_unitary.2, matId_mul]
  have hc_herm : matDag Cnew = Cnew := by
    change matDag (scaleHalf Cnew_int) = scaleHalf Cnew_int
    rw [scaleHalf_dag]
    exact congrArg scaleHalf (matExt (by decide))
  rw [h1, h2, hc_herm]
  change InCH 1 (matMul (pauliHiX 2) (kronId Cnew))
  exact inC2_mul (c1_sub_c2 (isPauliProj_pauliX ⟨2, Nat.lt_succ_self 2⟩)) (kronId_inC2 cnew_inC2)

private def Anew0_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 1 => ⟨0, 0, 0, -2⟩ | 1, 0 => ⟨0, 2, 0, 0⟩
  | 2, 3 => ⟨0, 0, 0, -2⟩ | 3, 2 => ⟨0, 2, 0, 0⟩
  | _, _ => rzero

private def Bnew0_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, 1, 0, -1⟩  | 0, 2 => ⟨0, 1, 0, 1⟩
  | 1, 1 => ⟨0, 1, 0, -1⟩  | 1, 3 => ⟨0, 1, 0, 1⟩
  | 2, 0 => ⟨0, -1, 0, -1⟩ | 2, 2 => ⟨0, -1, 0, 1⟩
  | 3, 1 => ⟨0, -1, 0, -1⟩ | 3, 3 => ⟨0, -1, 0, 1⟩
  | _, _ => rzero

private def Wnew0_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 1 => ⟨1, 0, -1, 0⟩  | 0, 3 => ⟨1, 0, 1, 0⟩
  | 1, 0 => ⟨1, 0, 1, 0⟩   | 1, 2 => ⟨-1, 0, 1, 0⟩
  | 2, 1 => ⟨-1, 0, -1, 0⟩ | 2, 3 => ⟨-1, 0, 1, 0⟩
  | 3, 0 => ⟨1, 0, -1, 0⟩  | 3, 2 => ⟨-1, 0, -1, 0⟩
  | _, _ => rzero

private def Anew1_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 2 => ⟨0, 0, 0, -2⟩ | 1, 3 => ⟨0, 0, 0, -2⟩
  | 2, 0 => ⟨0, 2, 0, 0⟩  | 3, 1 => ⟨0, 2, 0, 0⟩
  | _, _ => rzero

private def Bnew1_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, 1, 0, -1⟩  | 0, 1 => ⟨0, 1, 0, 1⟩
  | 1, 0 => ⟨0, -1, 0, -1⟩ | 1, 1 => ⟨0, -1, 0, 1⟩
  | 2, 2 => ⟨0, 1, 0, -1⟩  | 2, 3 => ⟨0, 1, 0, 1⟩
  | 3, 2 => ⟨0, -1, 0, -1⟩ | 3, 3 => ⟨0, -1, 0, 1⟩
  | _, _ => rzero

private def Wnew1_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 2 => ⟨1, 0, -1, 0⟩  | 0, 3 => ⟨1, 0, 1, 0⟩
  | 1, 2 => ⟨-1, 0, -1, 0⟩ | 1, 3 => ⟨-1, 0, 1, 0⟩
  | 2, 0 => ⟨1, 0, 1, 0⟩   | 2, 1 => ⟨-1, 0, 1, 0⟩
  | 3, 0 => ⟨1, 0, -1, 0⟩  | 3, 1 => ⟨-1, 0, -1, 0⟩
  | _, _ => rzero

private theorem v3qnew_conj_X2_inC3 : InCH 2 (matConj V3qnew (pauliX 3 ⟨0, by decide⟩)) := by
  rw [v3qnew_eq_blkDiag, pauliX_succ_lt ⟨0, by decide⟩, blkDiag_conj_kronId]
  have hA_eq : matConj Dnew (pauliX 2 ⟨0, by decide⟩) = scaleHalf Anew0_int := by
    have h := scaleHalf_conj_eq_scaleHalf dnew_unitary
      (R0 := Anew0_int) (P := pauliX 2 ⟨0, by decide⟩) (matExt (by decide))
    rwa [mapMat_pauliX] at h
  have hA_u : IsUnitary (scaleHalf Anew0_int) :=
    scaleHalf_unitary (matExt (by decide)) (matExt (by decide))
  have hA_c2 : InCH 1 (scaleHalf Anew0_int) :=
    scaleHalf_inC2_4 hA_u
      ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩
      ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩
      z8NegImagI rone (rneg rone) rone
      z8_unit_neg_i z8_unit_one z8_unit_neg_one z8_unit_one
      (matExt (by decide)) (matExt (by decide)) (matExt (by decide)) (matExt (by decide))
  rw [matConj_comp, hA_eq]
  have hB_c2 : InCH 1 (matConj Cnew (scaleHalf Anew0_int)) :=
    inC2_mul (inC2_mul cnew_inC2 hA_c2) (inC2_dag cnew_inC2)
  have hB_eq : matConj Cnew (scaleHalf Anew0_int) = scaleHalf Bnew0_int := by
    rw [matConj_eq_iff_mul_eq cnew_unitary]
    have hmul : matMul Cnew_int Anew0_int = matMul Bnew0_int Cnew_int := matExt (by decide)
    simp only [Cnew, scaleHalf]
    rw [matSmul_mul, matMul_smul, matSmul_smul, ← mapMat_mul, hmul, mapMat_mul,
        ← matSmul_smul, ← matMul_smul, ← matSmul_mul]
  rw [hB_eq]
  have hW_sq : matMul (matMul (matDag (scaleHalf Anew0_int)) (scaleHalf Bnew0_int))
                      (matMul (matDag (scaleHalf Anew0_int)) (scaleHalf Bnew0_int)) = matId (2 ^ 2) := by
    have h1 : matMul (matDag (scaleHalf Anew0_int)) (scaleHalf Bnew0_int) = scaleHalf Wnew0_int := by
      rw [scaleHalf_dag]; exact scaleHalf_mul_eq (matExt (by decide))
    rw [h1]
    have h2 : matMul (scaleHalf Wnew0_int) (scaleHalf Wnew0_int) =
              scaleHalf (matSmul (z8OfInt 2) (matId (2 ^ 2))) := scaleHalf_mul_eq (matExt (by decide))
    rw [h2]; exact scaleHalf_eq_id rfl
  apply blkDiag_in_C3 hA_c2 (by rw [← hB_eq]; exact hB_c2)
  · rw [hW_sq]; exact isPauliProj_id
  · rw [hW_sq, matDag_id]; left; rfl

private theorem v3qnew_conj_X1_inC3 : InCH 2 (matConj V3qnew (pauliX 3 ⟨1, by decide⟩)) := by
  rw [v3qnew_eq_blkDiag, pauliX_succ_lt ⟨1, by decide⟩, blkDiag_conj_kronId]
  have hA_eq : matConj Dnew (pauliX 2 ⟨1, by decide⟩) = scaleHalf Anew1_int := by
    have h := scaleHalf_conj_eq_scaleHalf dnew_unitary
      (R0 := Anew1_int) (P := pauliX 2 ⟨1, by decide⟩) (matExt (by decide))
    rwa [mapMat_pauliX] at h
  have hA_u : IsUnitary (scaleHalf Anew1_int) :=
    scaleHalf_unitary (matExt (by decide)) (matExt (by decide))
  have hA_c2 : InCH 1 (scaleHalf Anew1_int) :=
    scaleHalf_inC2_4 hA_u
      ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩
      ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩
      rone z8NegImagI rone (rneg rone)
      z8_unit_one z8_unit_neg_i z8_unit_one z8_unit_neg_one
      (matExt (by decide)) (matExt (by decide)) (matExt (by decide)) (matExt (by decide))
  rw [matConj_comp, hA_eq]
  have hB_c2 : InCH 1 (matConj Cnew (scaleHalf Anew1_int)) :=
    inC2_mul (inC2_mul cnew_inC2 hA_c2) (inC2_dag cnew_inC2)
  have hB_eq : matConj Cnew (scaleHalf Anew1_int) = scaleHalf Bnew1_int := by
    rw [matConj_eq_iff_mul_eq cnew_unitary]
    have hmul : matMul Cnew_int Anew1_int = matMul Bnew1_int Cnew_int := matExt (by decide)
    simp only [Cnew, scaleHalf]
    rw [matSmul_mul, matMul_smul, matSmul_smul, ← mapMat_mul, hmul, mapMat_mul,
        ← matSmul_smul, ← matMul_smul, ← matSmul_mul]
  rw [hB_eq]
  have hW_sq : matMul (matMul (matDag (scaleHalf Anew1_int)) (scaleHalf Bnew1_int))
                      (matMul (matDag (scaleHalf Anew1_int)) (scaleHalf Bnew1_int)) = matId (2 ^ 2) := by
    have h1 : matMul (matDag (scaleHalf Anew1_int)) (scaleHalf Bnew1_int) = scaleHalf Wnew1_int := by
      rw [scaleHalf_dag]; exact scaleHalf_mul_eq (matExt (by decide))
    rw [h1]
    have h2 : matMul (scaleHalf Wnew1_int) (scaleHalf Wnew1_int) =
              scaleHalf (matSmul (z8OfInt 2) (matId (2 ^ 2))) := scaleHalf_mul_eq (matExt (by decide))
    rw [h2]; exact scaleHalf_eq_id rfl
  apply blkDiag_in_C3 hA_c2 (by rw [← hB_eq]; exact hB_c2)
  · rw [hW_sq]; exact isPauliProj_id
  · rw [hW_sq, matDag_id]; left; rfl

/-- Exact 6/6 single-qubit generators of `V_3q_new` lie in `C_3(3)`. -/
theorem v3qnew_generators_in_C3 :
    (∀ q : Fin 3, InCH 2 (matConj V3qnew (pauliX 3 q))) ∧
    (∀ q : Fin 3, InCH 2 (matConj V3qnew (pauliZ 3 q))) := by
  constructor
  · intro ⟨q, hq⟩
    match q with
    | 0 => exact v3qnew_conj_X2_inC3
    | 1 => exact v3qnew_conj_X1_inC3
    | 2 => exact inCH_mono 1 v3qnew_conj_Xctrl_inC2
    | _ + 3 => omega
  · intro q
    exact inCH_mono 1 (v3qnew_conj_Z_inC2 ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩)

private def Fnew1_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, 0, -1, 0⟩ | 0, 1 => ⟨0, 0, 1, 0⟩  | 0, 2 => ⟨0, 0, 1, 0⟩  | 0, 3 => ⟨0, 0, -1, 0⟩
  | 1, 0 => ⟨1, 0, 0, 0⟩  | 1, 1 => ⟨-1, 0, 0, 0⟩ | 1, 2 => ⟨1, 0, 0, 0⟩  | 1, 3 => ⟨-1, 0, 0, 0⟩
  | 2, 0 => ⟨1, 0, 0, 0⟩  | 2, 1 => ⟨1, 0, 0, 0⟩  | 2, 2 => ⟨-1, 0, 0, 0⟩ | 2, 3 => ⟨-1, 0, 0, 0⟩
  | 3, 0 => ⟨0, 0, 1, 0⟩  | 3, 1 => ⟨0, 0, 1, 0⟩  | 3, 2 => ⟨0, 0, 1, 0⟩  | 3, 3 => ⟨0, 0, 1, 0⟩
  | _, _ => rzero

private def Fnew2_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, 0, 1, 0⟩  | 0, 1 => ⟨1, 0, 0, 0⟩  | 0, 2 => ⟨1, 0, 0, 0⟩  | 0, 3 => ⟨0, 0, -1, 0⟩
  | 1, 0 => ⟨0, 0, -1, 0⟩ | 1, 1 => ⟨1, 0, 0, 0⟩  | 1, 2 => ⟨-1, 0, 0, 0⟩ | 1, 3 => ⟨0, 0, -1, 0⟩
  | 2, 0 => ⟨0, 0, -1, 0⟩ | 2, 1 => ⟨-1, 0, 0, 0⟩ | 2, 2 => ⟨1, 0, 0, 0⟩  | 2, 3 => ⟨0, 0, -1, 0⟩
  | 3, 0 => ⟨0, 0, 1, 0⟩  | 3, 1 => ⟨-1, 0, 0, 0⟩ | 3, 2 => ⟨-1, 0, 0, 0⟩ | 3, 3 => ⟨0, 0, -1, 0⟩
  | _, _ => rzero

private def Fnew4_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, 0, -1, 0⟩ | 0, 1 => ⟨0, 0, 1, 0⟩  | 0, 2 => ⟨0, 0, 1, 0⟩  | 0, 3 => ⟨0, 0, -1, 0⟩
  | 1, 0 => ⟨1, 0, 0, 0⟩  | 1, 1 => ⟨1, 0, 0, 0⟩  | 1, 2 => ⟨-1, 0, 0, 0⟩ | 1, 3 => ⟨-1, 0, 0, 0⟩
  | 2, 0 => ⟨1, 0, 0, 0⟩  | 2, 1 => ⟨-1, 0, 0, 0⟩ | 2, 2 => ⟨1, 0, 0, 0⟩  | 2, 3 => ⟨-1, 0, 0, 0⟩
  | 3, 0 => ⟨0, 0, 1, 0⟩  | 3, 1 => ⟨0, 0, 1, 0⟩  | 3, 2 => ⟨0, 0, 1, 0⟩  | 3, 3 => ⟨0, 0, 1, 0⟩
  | _, _ => rzero

/-- Exact 2-cycle escape of `V_3q_new (X_ctrl X_1 X_2) V_3q_new†`, `V_3q_new (X_1 X_2) V_3q_new†`,
    and `V_3q_new` from `C_∞(3)`! -/
theorem v3qnew_not_in_C_inf :
    (∀ k : Nat, ¬ InCH k (matConj V3qnew (pauliMat 3 ⟨0, by decide⟩ ⟨7, by decide⟩))) ∧
    (∀ k : Nat, ¬ InCH k (matConj V3qnew (pauliMat 3 ⟨0, by decide⟩ ⟨3, by decide⟩))) ∧
    (∀ k : Nat, ¬ InCH k V3qnew) := by
  let F1 := scaleHalf Fnew1_int
  let F2 := scaleHalf Fnew2_int
  let F4 := scaleHalf Fnew4_int
  let R0 : Mat DZ8 (2 ^ 3) := blkAntidiag F1 (matDag F1)
  let R1 : Mat DZ8 (2 ^ 3) := blkAntidiag F2 (matDag F2)
  let R2 : Mat DZ8 (2 ^ 3) := blkAntidiag F4 (matDag F4)
  have hR0 : R0 = matConj V3qnew (pauliMat 3 ⟨0, by decide⟩ ⟨7, by decide⟩) := by
    symm
    have h := scaleHalf_conj_eq_scaleHalf v3qnew_unitary
      (R0 := blkAntidiag Fnew1_int (matDag Fnew1_int))
      (P := pauliMat 3 ⟨0, by decide⟩ ⟨7, by decide⟩) (matExt (by decide))
    rw [mapMat_pauliMat, scaleHalf_blkAntidiag, ← scaleHalf_dag] at h
    exact h
  have hF12 : matMul F1 F1 = F2 := scaleHalf_mul_eq (matExt (by decide))
  have hF24 : matMul F2 F2 = F4 := scaleHalf_mul_eq (matExt (by decide))
  have hF42 : matMul F4 F4 = F2 := scaleHalf_mul_eq (matExt (by decide))
  have h01 : R1 = matConj R0 (pauliHiX 2) := by rw [blkAntidiag_herm_conj_hiX, hF12]
  have h12 : R2 = matConj R1 (pauliHiX 2) := by rw [blkAntidiag_herm_conj_hiX, hF24]
  have h21 : R1 = matConj R2 (pauliHiX 2) := by rw [blkAntidiag_herm_conj_hiX, hF42]
  have hnot1 : ¬ IsPauliProj R1 :=
    scaleHalf_blkAntidiag_not_pauli ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide)
  have hnot2 : ¬ IsPauliProj R2 :=
    scaleHalf_blkAntidiag_not_pauli ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide)
  have ⟨hR0_not, hV_not⟩ := not_in_C_inf_of_two_cycle
    (isPauliProj_pauliMat ⟨0, by decide⟩ ⟨7, by decide⟩)
    (isPauliProj_pauliX ⟨2, by decide⟩) hR0 h01 h12 h21 hnot1 hnot2
  have h7_not : ∀ k : Nat, ¬ InCH k (matConj V3qnew (pauliMat 3 ⟨0, by decide⟩ ⟨7, by decide⟩)) := by
    rw [← hR0]; exact hR0_not
  have h3_not : ∀ k : Nat, ¬ InCH k (matConj V3qnew (pauliMat 3 ⟨0, by decide⟩ ⟨3, by decide⟩)) := by
    intro k hk
    have hfac : (pauliMat 3 ⟨0, by decide⟩ ⟨7, by decide⟩ : Mat DZ8 (2 ^ 3)) =
        matMul (pauliHiX 2) (pauliMat 3 ⟨0, by decide⟩ ⟨3, by decide⟩) := by
      simp only [pauliHiX, pauliX, pauliMat_mul, bitDot_zero_left, signVal_false, matSmul_one]
      congr 1 <;> exact Fin.ext (by decide)
    have h7 : InCH (k + 1) (matConj V3qnew (pauliMat 3 ⟨0, by decide⟩ ⟨7, by decide⟩)) := by
      rw [hfac, matConj_mul v3qnew_unitary]
      exact clifford_mul_left k v3qnew_conj_Xctrl_inC2 (inCH_mono k hk)
    exact h7_not (k + 1) h7
  exact ⟨h7_not, h3_not, hV_not⟩

/-- Exact 64-Pauli characterization of `S_3(V_3q_new)`:
    `V_3q_new (Z^z X^x) V_3q_new† ∈ C_3(3)` iff `¬ (x_1 = 1 ∧ x_2 = 1)` (i.e. `x.val % 4 ≠ 3`). -/
theorem v3qnew_pauli_in_C3_iff (z x : Fin (2 ^ 3)) :
    InCH 2 (matConj V3qnew (pauliMat 3 z x)) ↔ x.val % 4 ≠ 3 := by
  rw [inC3_conj_pauliMat_iff_X v3qnew_unitary v3qnew_conj_Z_inC2 z x]
  have hXctrl_shift : ∀ y : Fin (2 ^ 3),
      InCH 2 (matConj V3qnew (pauliMat 3 ⟨0, by decide⟩ (finXor ⟨4, by decide⟩ y))) ↔
      InCH 2 (matConj V3qnew (pauliMat 3 ⟨0, by decide⟩ y)) := by
    intro y
    have hfac : (pauliMat 3 ⟨0, by decide⟩ (finXor ⟨4, by decide⟩ y) : Mat DZ8 (2 ^ 3)) =
        matMul (pauliHiX 2) (pauliMat 3 ⟨0, by decide⟩ y) := by
      simp only [pauliHiX, pauliX, pauliMat_mul, bitDot_zero_left, signVal_false, matSmul_one, finXor_self]
    rw [hfac, matConj_mul v3qnew_unitary]
    exact clifford_mul_left_iff 1 v3qnew_conj_Xctrl_inC2
  have hpass0 : InCH 2 (matConj V3qnew (pauliMat 3 ⟨0, by decide⟩ ⟨0, by decide⟩)) := by
    rw [pauliMat_zero, matConj_id v3qnew_unitary]; exact inCH_mono 1 inC2_id
  have hpass1 : InCH 2 (matConj V3qnew (pauliMat 3 ⟨0, by decide⟩ ⟨1, by decide⟩)) := v3qnew_conj_X2_inC3
  have hpass2 : InCH 2 (matConj V3qnew (pauliMat 3 ⟨0, by decide⟩ ⟨2, by decide⟩)) := v3qnew_conj_X1_inC3
  have hfail3 : ¬ InCH 2 (matConj V3qnew (pauliMat 3 ⟨0, by decide⟩ ⟨3, by decide⟩)) :=
    v3qnew_not_in_C_inf.2.1 2
  have hx := x.isLt
  match hxv : x.val with
  | 0 =>
    have hxe : x = ⟨0, by decide⟩ := Fin.ext hxv; subst hxe
    exact ⟨fun _ => by decide, fun _ => hpass0⟩
  | 1 =>
    have hxe : x = ⟨1, by decide⟩ := Fin.ext hxv; subst hxe
    exact ⟨fun _ => by decide, fun _ => hpass1⟩
  | 2 =>
    have hxe : x = ⟨2, by decide⟩ := Fin.ext hxv; subst hxe
    exact ⟨fun _ => by decide, fun _ => hpass2⟩
  | 3 =>
    have hxe : x = ⟨3, by decide⟩ := Fin.ext hxv; subst hxe
    exact ⟨fun h => absurd h hfail3, fun h => absurd rfl h⟩
  | 4 =>
    have hxe : x = finXor ⟨4, by decide⟩ ⟨0, by decide⟩ := Fin.ext (by simp only [finXor, hxv]; decide)
    rw [hxe, hXctrl_shift]; exact ⟨fun _ => by decide, fun _ => hpass0⟩
  | 5 =>
    have hxe : x = finXor ⟨4, by decide⟩ ⟨1, by decide⟩ := Fin.ext (by simp only [finXor, hxv]; decide)
    rw [hxe, hXctrl_shift]; exact ⟨fun _ => by decide, fun _ => hpass1⟩
  | 6 =>
    have hxe : x = finXor ⟨4, by decide⟩ ⟨2, by decide⟩ := Fin.ext (by simp only [finXor, hxv]; decide)
    rw [hxe, hXctrl_shift]; exact ⟨fun _ => by decide, fun _ => hpass2⟩
  | 7 =>
    have hxe : x = finXor ⟨4, by decide⟩ ⟨3, by decide⟩ := Fin.ext (by simp only [finXor, hxv]; decide)
    rw [hxe, hXctrl_shift]; exact ⟨fun h => absurd h hfail3, fun h => absurd rfl h⟩
  | _ + 8 => omega

/-- Exact 48/64 = 3/4 passing Pauli count for `V_3q_new`. -/
theorem v3qnew_exact_passing_count_48_of_64 :
    countFin (fun idx : Fin 64 => decide (((idx.val % 8) % 4) ≠ 3)) = 48 := by decide

/-- Exact extension theorem for `V_3q_new` over ANY injective *-ring extension `S` (in particular `C`). -/
theorem v3qnew_refutes_over_any_extension {S : Type v} [StarCommRing S]
    (f : StarRingHom DZ8 S) (hf : ∀ a b, f.toFun a = f.toFun b → a = b) :
    IsUnitary (mapMat f V3qnew) ∧
    (∀ z x : Fin (2 ^ 3), InCH 2 (matConj (mapMat f V3qnew) (pauliMat 3 z x)) ↔ x.val % 4 ≠ 3) ∧
    (∀ k : Nat, ¬ InCH k (mapMat f V3qnew)) := by
  refine ⟨(isUnitary_mapMat_iff f hf V3qnew).mpr v3qnew_unitary, ?_, ?_⟩
  · intro z x
    rw [← mapMat_pauliMat f z x, ← mapMat_conj, inCH_iff_of_starRingHom_injective f hf 2]
    exact v3qnew_pauli_in_C3_iff z x
  · intro k hk
    exact v3qnew_not_in_C_inf.2.2 k ((inCH_iff_of_starRingHom_injective f hf k V3qnew).mp hk)

end CliffordP5.WitnessQubits
