/-
  CubicThueEngine.lean
  --------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Entry 051 (exploratory): a reusable algebraic skeleton for the pure-integer cubic-unit /
  Cholesky / Skolem engine used in Entries 038 and 040.

  The two cubic rings of those entries are instances of one two-parameter family
      T^3 = P + Q T,
  with (P, Q) = (1, -3) for Entry 038 (theta^3 = 1 - 3 theta, disc -135) and
  (P, Q) = (2, -3) for Entry 040 (alpha^3 = 2 - 3 alpha, disc -216).  This module provides:

  * `Cubic P Q`: canonical integer-coordinate representation a + b T + c T^2, ring laws,
    powers, scalar multiplication, `T^3 = P + Q T`, and coordinates of x*T and x*T^2;
  * `Cubic.norm`: the cubic norm form (determinant of multiplication by x),
    `norm T = P`, `norm (x * T) = P * norm x`, and full multiplicativity
    `norm (x * y) = norm x * norm y`;
  * for P = 1 and arbitrary Q: the inverse `T^{-1} = -Q + T^2`,
    `T * T^{-1} = 1`, and norm preservation under multiplication by T^{-1};
  * concrete instances `W5Ring = Cubic 1 (-3)` and `MordellRing = Cubic 2 (-3)`, including
    norm computations: T has norm 1 resp. 2, and the Entry 040 fundamental unit
    `1 - alpha - alpha^2` has norm 1;
  * `WeightedSos3`: a certificate structure for exact weighted sums of three squares
    (the Cholesky positive-definite form layer) with the generic nonnegativity theorem;
  * `exists_small_of_descent`: the well-founded height-descent template underlying unit
    orbit minimization;
  * `cubicForm_emod` / `cubicForm_no_value_of_residue_check`: the modular local-obstruction
    template used at the final step of the cubic Thue workflow.

  Scope and limitations (stated honestly): the Euclidean/UFD property and coprime ideal
  splitting are ring-specific and are not abstracted here; the unit-group exponent
  classification (`ztheta_unit_is_pow`, `zalpha_unit_is_pow`) and the Skolem p-adic
  vanishing proofs remain in the source entries 038 and 040.  This file provides the shared
  ring / norm / certificate / obstruction layer, not a fully generic unit-group theorem.
  No new endpoint branch is solved in this file.
-/

set_option maxHeartbeats 4000000

namespace CubicThueEngine

/-! ### 1. A two-parameter family of monogenic cubic orders -/

@[ext]
structure Cubic (P Q : Int) where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr

namespace Cubic

variable {P Q : Int}

def zero : Cubic P Q := ⟨0, 0, 0⟩
def one : Cubic P Q := ⟨1, 0, 0⟩
def theta : Cubic P Q := ⟨0, 1, 0⟩
def ofInt (n : Int) : Cubic P Q := ⟨n, 0, 0⟩
def add (x y : Cubic P Q) : Cubic P Q := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def sub (x y : Cubic P Q) : Cubic P Q := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
def neg (x : Cubic P Q) : Cubic P Q := ⟨-x.a, -x.b, -x.c⟩
def scale (k : Int) (x : Cubic P Q) : Cubic P Q := ⟨k * x.a, k * x.b, k * x.c⟩

/-- Multiplication in `Cubic P Q` using `T^3 = P + Q T` and `T^4 = P T + Q T^2`. -/
def mul (x y : Cubic P Q) : Cubic P Q :=
  ⟨x.a * y.a + P * (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a + Q * (x.b * y.c + x.c * y.b) + P * (x.c * y.c),
   x.a * y.c + x.b * y.b + x.c * y.a + Q * (x.c * y.c)⟩

def pow (x : Cubic P Q) : Nat → Cubic P Q
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero (Cubic P Q) := ⟨zero⟩
instance : One (Cubic P Q) := ⟨one⟩
instance : Add (Cubic P Q) := ⟨add⟩
instance : Sub (Cubic P Q) := ⟨sub⟩
instance : Neg (Cubic P Q) := ⟨neg⟩
instance : Mul (Cubic P Q) := ⟨mul⟩
instance : HPow (Cubic P Q) Nat (Cubic P Q) := ⟨pow⟩

local macro "cubic_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    OfNat.ofNat, Zero.zero, One.one, mul, add, sub, zero, one, theta, ofInt, scale, neg] <;> grind))

theorem mul_comm (x y : Cubic P Q) : x * y = y * x := by cubic_ring
theorem mul_assoc (x y z : Cubic P Q) : (x * y) * z = x * (y * z) := by cubic_ring
theorem one_mul (x : Cubic P Q) : (1 : Cubic P Q) * x = x := by cubic_ring
theorem mul_one (x : Cubic P Q) : x * (1 : Cubic P Q) = x := by rw [mul_comm, one_mul]
theorem add_comm (x y : Cubic P Q) : x + y = y + x := by cubic_ring
theorem add_assoc (x y z : Cubic P Q) : (x + y) + z = x + (y + z) := by cubic_ring
theorem zero_add (x : Cubic P Q) : 0 + x = x := by cubic_ring
theorem add_zero (x : Cubic P Q) : x + 0 = x := by cubic_ring
theorem mul_add (x y z : Cubic P Q) : x * (y + z) = x * y + x * z := by cubic_ring
theorem add_mul (x y z : Cubic P Q) : (x + y) * z = x * z + y * z := by cubic_ring

theorem scale_mul_left (k : Int) (x y : Cubic P Q) : scale k x * y = scale k (x * y) := by cubic_ring
theorem scale_mul_right (k : Int) (x y : Cubic P Q) : x * scale k y = scale k (x * y) := by cubic_ring
theorem scale_add (k : Int) (x y : Cubic P Q) : scale k (x + y) = scale k x + scale k y := by cubic_ring
theorem scale_scale (j k : Int) (x : Cubic P Q) : scale j (scale k x) = scale (j * k) x := by cubic_ring
theorem scale_one (x : Cubic P Q) : scale 1 x = x := by cubic_ring
theorem scale_zero (x : Cubic P Q) : scale 0 x = 0 := by cubic_ring
theorem add_scale (j k : Int) (x : Cubic P Q) : scale j x + scale k x = scale (j + k) x := by cubic_ring
theorem ofInt_mul (a b : Int) :
    (ofInt (P := P) (Q := Q) a) * (ofInt (P := P) (Q := Q) b) =
      ofInt (P := P) (Q := Q) (a * b) := by cubic_ring

theorem pow_zero (x : Cubic P Q) : x ^ 0 = 1 := rfl
theorem pow_succ (x : Cubic P Q) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : Cubic P Q) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]
theorem pow_add (x : Cubic P Q) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by rw [Nat.add_zero, pow_zero, mul_one]
  | n + 1 => by rw [Nat.add_succ, pow_succ, pow_add x m n, pow_succ, mul_assoc]
theorem pow_mul (x : Cubic P Q) (m : Nat) : ∀ n : Nat, x ^ (m * n) = (x ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, pow_zero, pow_zero]
  | n + 1 => by rw [Nat.mul_succ, pow_add, pow_mul x m n, pow_succ]
theorem mul_pow (x y : Cubic P Q) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by simp [pow_zero, one_mul]
  | n + 1 => by
      rw [pow_succ, mul_pow x y n, pow_succ, pow_succ]
      rw [mul_assoc]
      rw [← mul_assoc (y ^ n) x y]
      rw [mul_comm (y ^ n) x]
      rw [mul_assoc]
      rw [← mul_assoc]

theorem theta_cube : (theta : Cubic P Q) ^ 3 = ⟨P, Q, 0⟩ := by
  have h2 : (theta : Cubic P Q) ^ 2 = theta * theta := by
    rw [show (2 : Nat) = 1 + 1 by decide, pow_add, pow_one]
  rw [show (3 : Nat) = 2 + 1 by decide, pow_add, h2, pow_one]
  cubic_ring

theorem mul_theta_coords (x : Cubic P Q) :
    x * theta = ⟨P * x.c, x.a + Q * x.c, x.b⟩ := by cubic_ring

theorem mul_theta_sq_coords (x : Cubic P Q) :
    x * (theta * theta) = ⟨P * x.b, Q * x.b + P * x.c, x.a + Q * x.c⟩ := by cubic_ring

/-! ### 2. The cubic norm form and its multiplicativity -/

/-- Norm of `a + b T + c T^2`: the determinant of multiplication by `x` in the basis
    `1, T, T^2`. -/
def norm (x : Cubic P Q) : Int :=
  let a := x.a; let b := x.b; let c := x.c
  a * ((a + Q * c) * (a + Q * c) - (Q * b + P * c) * b) -
  P * c * (b * (a + Q * c) - (Q * b + P * c) * c) +
  P * b * (b * b - (a + Q * c) * c)

theorem norm_theta : norm (theta : Cubic P Q) = P := by
  unfold norm theta
  grind

theorem norm_one : norm (one : Cubic P Q) = 1 := by
  unfold norm one
  grind

theorem norm_zero : norm (zero : Cubic P Q) = 0 := by
  unfold norm zero
  grind

theorem norm_mul_theta (x : Cubic P Q) : norm (x * theta) = P * norm x := by
  rw [mul_theta_coords]
  simp [norm]
  grind

theorem norm_mul (x y : Cubic P Q) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul, HMul.hMul, Mul.mul, HAdd.hAdd, Add.add]
  grind

/-! ### 3. The P = 1 slice: the inverses `T^{-1} = -Q + T^2` -/

/-- For `P = 1`, `T^{-1} = -Q + T^2` because `T^3 = 1 + Q T`. -/
def thetaInv (Q : Int) : Cubic 1 Q := ⟨-Q, 0, 1⟩

theorem theta_mul_thetaInv (Q : Int) :
    (theta : Cubic 1 Q) * thetaInv Q = 1 := by
  show mul (P := 1) (Q := Q) ⟨0, 1, 0⟩ ⟨-Q, 0, 1⟩ = (⟨1, 0, 0⟩ : Cubic 1 Q)
  ext <;> simp [mul] <;> omega

theorem thetaInv_mul_theta (Q : Int) :
    thetaInv Q * (theta : Cubic 1 Q) = 1 := by
  rw [mul_comm, theta_mul_thetaInv]

theorem norm_thetaInv (Q : Int) : norm (thetaInv Q) = 1 := by
  unfold norm thetaInv
  grind

theorem norm_mul_thetaInv (Q : Int) (x : Cubic 1 Q) : norm (x * thetaInv Q) = norm x := by
  rw [norm_mul, norm_thetaInv, Int.mul_one]

end Cubic

open Cubic

/-! ### 4. Instances: Entry 038 (`P = 1, Q = -3`) and Entry 040 (`P = 2, Q = -3`) -/

/-- The cubic ring of Entry 038 (`theta^3 = 1 - 3 theta`, discriminant `-135`). -/
abbrev W5Ring : Type := Cubic 1 (-3)

/-- The cubic ring of Entry 040 (`alpha^3 = 2 - 3 alpha`, discriminant `-216`). -/
abbrev MordellRing : Type := Cubic 2 (-3)

theorem W5_theta_cube : (theta : W5Ring) ^ 3 = (⟨1, -3, 0⟩ : W5Ring) :=
  theta_cube

theorem Mordell_theta_cube : (theta : MordellRing) ^ 3 = (⟨2, -3, 0⟩ : MordellRing) :=
  theta_cube

theorem W5_theta_mul_inv : (theta : W5Ring) * thetaInv (-3) = 1 :=
  theta_mul_thetaInv (-3)

theorem W5_norm_theta : norm (theta : W5Ring) = 1 :=
  norm_theta

theorem W5_norm_thetaInv : norm (thetaInv (-3)) = 1 :=
  norm_thetaInv (-3)

theorem Mordell_norm_theta : norm (theta : MordellRing) = 2 :=
  norm_theta

/-- The Entry 040 fundamental unit `1 - alpha - alpha^2` has norm `1`. -/
theorem Mordell_fundUnit_norm :
    norm (⟨1, -1, -1⟩ : MordellRing) = 1 := by
  decide

/-! ### 5. The Cholesky certificate template: exact weighted sums of three squares -/

private theorem nonneg_of_pos_mul {K X : Int} (hK : 0 < K) (h : 0 ≤ K * X) : 0 ≤ X := by
  by_cases hX : 0 ≤ X
  · exact hX
  · exfalso
    have hpos : 0 < K * (-X) := Int.mul_pos hK (by omega)
    have hneg : K * (-X) = -(K * X) := by grind
    omega

/-- A certificate that `den * Qform` is an exact nonnegative weighted sum of three squares
    (with `den > 0`).  This is the shape of the explicit integer Cholesky certificates in
    Entries 038 and 040. -/
structure WeightedSos3 (Qform : Int → Int → Int → Int) where
  L : Int → Int → Int → Int
  U : Int → Int → Int → Int
  V : Int → Int → Int → Int
  wL : Int
  wU : Int
  wV : Int
  den : Int
  hden : 0 < den
  hwL : 0 ≤ wL
  hwU : 0 ≤ wU
  hwV : 0 ≤ wV
  hident : ∀ a b c : Int,
    den * Qform a b c = wL * L a b c ^ 2 + wU * U a b c ^ 2 + wV * V a b c ^ 2

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem int_pow2_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by simp [Int.pow_succ, Int.pow_zero]
  rw [h]
  exact int_sq_nonneg x

/-- Any form carrying an exact weighted sum-of-three-squares certificate is nonnegative. -/
theorem WeightedSos3.nonneg {Qform : Int → Int → Int → Int}
    (C : WeightedSos3 Qform) (a b c : Int) : 0 ≤ Qform a b c := by
  apply nonneg_of_pos_mul C.hden
  rw [C.hident a b c]
  have hL : 0 ≤ C.wL * C.L a b c ^ 2 :=
    Int.mul_nonneg C.hwL (int_pow2_nonneg (C.L a b c))
  have hU : 0 ≤ C.wU * C.U a b c ^ 2 :=
    Int.mul_nonneg C.hwU (int_pow2_nonneg (C.U a b c))
  have hV : 0 ≤ C.wV * C.V a b c ^ 2 :=
    Int.mul_nonneg C.hwV (int_pow2_nonneg (C.V a b c))
  omega

/-! #### A concrete certificate: the first Cholesky form of Entry 038 -/

def F1Form (a b c : Int) : Int :=
  2014375 * a ^ 2 + 5797522 * b ^ 2 + 17838628 * c ^ 2 +
    (-500000) * (a * b) + (-11342500) * (a * c) + (-1637000) * (b * c)

def F1L (a b c : Int) : Int := 3223 * a - 400 * b - 9074 * c
def F1U (_a b c : Int) : Int := 1032522967 * b - 272584750 * c
def F1V (_a _b c : Int) : Int := c

theorem F1Form_sos (a b c : Int) :
    (3223 * 1032522967) * F1Form a b c =
      (625 * 1032522967) * F1L a b c ^ 2 + 18 * F1U a b c ^ 2 +
        (3223 * 1517760403891776) * F1V a b c ^ 2 := by
  unfold F1Form F1L F1U F1V
  simp [Int.pow_succ, Int.pow_zero]
  grind

/-- The exact Entry 038 first Cholesky certificate, packaged as an instance of the template. -/
def F1Certificate : WeightedSos3 F1Form where
  L := F1L
  U := F1U
  V := F1V
  wL := 625 * 1032522967
  wU := 18
  wV := 3223 * 1517760403891776
  den := 3223 * 1032522967
  hden := by decide
  hwL := by decide
  hwU := by decide
  hwV := by decide
  hident := F1Form_sos

theorem F1Form_nonneg (a b c : Int) : 0 ≤ F1Form a b c :=
  WeightedSos3.nonneg F1Certificate a b c

/-! ### 6. The height-descent template for unit orbits -/

universe u

/-- Iterate a function `n` times. -/
def iter {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

/-- **Height-descent template**: if every point above the bound `B` is lowered by `next`,
    then every point reaches the sublevel set `{x | height x ≤ B}` after finitely many steps. -/
theorem exists_small_of_descent {α : Type u} (next : α → α) (height : α → Nat) (B : Nat)
    (hstep : ∀ x, B < height x → height (next x) < height x) :
    ∀ x, ∃ k : Nat, height (iter next k x) ≤ B := by
  intro x
  have main : ∀ n : Nat, ∀ y : α, height y = n →
      ∃ k : Nat, height (iter next k y) ≤ B := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro y hy
      by_cases hle : height y ≤ B
      · exact ⟨0, by simpa [iter] using hle⟩
      · have hlt : B < height y := by omega
        have hnext : height (next y) < n := by
          have := hstep y hlt
          omega
        rcases ih (height (next y)) hnext (next y) rfl with ⟨k, hk⟩
        exact ⟨k + 1, by simpa [iter] using hk⟩
  exact main (height x) x rfl

/-- Logical core of the local-minimum step: if failure of both neighbour descents forces
    `height x ≤ B`, then any point above `B` has a strictly descending neighbour. -/
theorem descending_neighbour_of_local_min_bound {α : Type u}
    (f g : α → α) (height : α → Nat) (B : Nat)
    (hmin : ∀ x, height x ≤ height (f x) → height x ≤ height (g x) → height x ≤ B)
    (x : α) (hx : B < height x) :
    height (f x) < height x ∨ height (g x) < height x := by
  rcases Nat.lt_or_ge (height (f x)) (height x) with hf | hf
  · exact Or.inl hf
  · right
    rcases Nat.lt_or_ge (height (g x)) (height x) with hg | hg
    · exact hg
    · exfalso
      exact absurd (hmin x (by omega) (by omega)) (by omega)

/-! ### 7. Modular local-obstruction template for binary cubic forms -/

/-- A binary cubic form `c0 x^3 + c1 x^2 y + c2 x y^2 + c3 y^3`. -/
def cubicForm (c0 c1 c2 c3 : Int) (x y : Int) : Int :=
  c0 * x ^ 3 + c1 * x ^ 2 * y + c2 * x * y ^ 2 + c3 * y ^ 3

theorem cubicForm_emod (c0 c1 c2 c3 : Int) (m : Nat) (x y : Int) :
    cubicForm c0 c1 c2 c3 x y % (m : Int) =
      cubicForm c0 c1 c2 c3 (x % (m : Int)) (y % (m : Int)) % (m : Int) := by
  unfold cubicForm
  simp only [Int.pow_succ, Int.pow_zero, Int.mul_emod, Int.add_emod, Int.emod_emod]

/-- **Local-obstruction template**: a finite residue check on a binary cubic form excludes
    an exact value over all integers. -/
theorem cubicForm_no_value_of_residue_check (c0 c1 c2 c3 target : Int) (m : Nat)
    (hm : 0 < m)
    (hcheck : ∀ r s : Int, 0 ≤ r → r < (m : Int) → 0 ≤ s → s < (m : Int) →
      cubicForm c0 c1 c2 c3 r s % (m : Int) ≠ target % (m : Int)) :
    ∀ x y : Int, cubicForm c0 c1 c2 c3 x y ≠ target := by
  intro x y hxy
  have hmpos : (0 : Int) < (m : Int) := by exact_mod_cast hm
  have hx0 : 0 ≤ x % (m : Int) := Int.emod_nonneg x (by omega)
  have hxm : x % (m : Int) < (m : Int) := Int.emod_lt_of_pos x hmpos
  have hy0 : 0 ≤ y % (m : Int) := Int.emod_nonneg y (by omega)
  have hym : y % (m : Int) < (m : Int) := Int.emod_lt_of_pos y hmpos
  apply hcheck (x % (m : Int)) (y % (m : Int)) hx0 hxm hy0 hym
  have h := cubicForm_emod c0 c1 c2 c3 m x y
  rw [hxy] at h
  exact h.symm

#print axioms Cubic.mul_comm
#print axioms Cubic.norm_mul
#print axioms Cubic.norm_mul_theta
#print axioms Cubic.theta_mul_thetaInv
#print axioms Cubic.norm_mul_thetaInv
#print axioms WeightedSos3.nonneg
#print axioms exists_small_of_descent
#print axioms descending_neighbour_of_local_min_bound
#print axioms cubicForm_no_value_of_residue_check
#print axioms W5_theta_cube
#print axioms W5_norm_theta
#print axioms Mordell_norm_theta
#print axioms Mordell_fundUnit_norm
#print axioms F1Form_sos
#print axioms F1Form_nonneg

end CubicThueEngine
