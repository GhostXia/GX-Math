/-
  B5S1Alternate.lean
  ------------------
  Entry 058 (alternate route, conditional): the endpoint branch (b, s) = (5, 1),
  i.e. the Mordell-type equation

      125 * t^2 = a^3 + 2        (a, t in Int).

  Zero-dependency pure Lean 4.36.0 (no Mathlib, no Real, no sorry, no native_decide).

  ROUTE: factor in Z[sqrt 10].

  Set X = 25 t.  Then (25 t)^2 - 10 = 5 a^3.  Conversely, any solution of
  X^2 - 10 = 5 a^3 has a odd and 5 not dividing a and (with X = 5s) leads
  back to 5 s^2 = a^3 + 2, so the stronger equation suffices.  In R, for
  beta = X + sqrt 10 we have Norm(beta) = 5 a^3.
  The classical class-group computation of Q(sqrt 10) is as follows:
    * every ideal class contains an integral ideal of norm <= 3
      (Minkowski bound sqrt(40)/2 < 4);
    * p_2 = (2, sqrt 10), p_3^+ = (3, sqrt 10 - 1), p_3^- = (3, sqrt 10 + 1)
      satisfy (2 + sqrt 10) = p_2 p_3^+, (1 + sqrt 10) = (p_3^-)^2, and
      p_3^+ is nonprincipal (x^2 - 10 y^2 = +-3 is impossible mod 5);
      hence Cl(R) has order 2;
    * p_5 = (5, sqrt 10) satisfies p_5^2 = (5) and is nonprincipal
      (x^2 - 10 y^2 = +-5 is impossible mod 5), so [p_5] is the unique
      non-trivial class.
  For any solution, with J = (a, X + sqrt 10), ideal factorization gives
      (beta) = p_5 * J^3.
  Since [J] = [p_5] and [p_5]^2 = 1, the ideal J * p_5 is principal, say
  (delta).  Then (beta) = p_5 J^3 = (delta)^3 / (5), i.e. (5 beta) = (delta^3),
  so
      5 beta = u * delta^3
  for a unit u of R.  The unit group of R is { +- (3 + sqrt 10)^n }, and
  modulo cubes only the three cosets 1, eps = 3 + sqrt 10 and
  eps^2 = 19 + 6 sqrt 10 remain.  Comparing the coefficient of sqrt 10 gives
      u = 1:   3 m^2 n + 10 n^3 = 5
      u = eps: m^3 + 9 m^2 n + 30 m n^2 + 30 n^3 = 5
      u = eps^2: 6 m^3 + 57 m^2 n + 180 m n^2 + 190 n^3 = 5.
  The last two cubics have no solution modulo 9 (see F1_ne_five, F2_ne_five),
  and the first equation has no integer solution (u1_branch_impossible).
  Thus, once the ideal-class descent is available, the branch is empty.

  WHAT IS PROVED UNCONDITIONALLY HERE
  ------------------------------------
  * the ring R = Z[sqrt 10], the cube formula and the three coefficient
    formulas for 1 * delta^3, eps * delta^3 and eps^2 * delta^3;
  * `u1_branch_impossible`: 3 m^2 n + 10 n^3 != 5 for all integers m, n;
  * `F1_ne_five`, `F2_ne_five`: the two cubic forms above never take the
    value 5 (checked modulo 9);
  * `no_five_mul_beta_cube`: for every integer X, every coset u in
    {1, eps, eps^2} and all integers m, n,
        5 (X + sqrt 10) != u (m + n sqrt 10)^3;
  * `a_odd_of_X2`, `not_five_dvd_of_X2`: every integer solution of
    X^2 - 10 = 5 a^3 has a odd and 5 not dividing a.

  WHAT IS NOT PROVED HERE
  -----------------------
  The single interface proposition `Z10CubeDescent` below packages the
  ideal-class-group descent and the unit-group-modulo-cubes reduction in
  R = Z[sqrt 10].  It is NOT proved in this file.  The theorems
  `no_solution_X2_of_cubeDescent` and `b5_s1_no_solution_of_cubeDescent`
  are explicitly conditional on it.  No unconditional proof of the
  (5, 1) branch is claimed here; the main Entry 055 pursues a different
  Z[cuberoot 2] route with its own explicit missing square-extraction step.

  Main theorems:
    * F1_ne_five, F2_ne_five, u1_branch_impossible
    * no_five_mul_beta_cube
    * a_odd_of_X2, not_five_dvd_of_X2
    * no_solution_X2_of_cubeDescent           (conditional on Z10CubeDescent)
    * b5_s1_no_solution_of_cubeDescent        (conditional on Z10CubeDescent)
-/

set_option maxHeartbeats 2000000

namespace B5S1Alternate

/-! ### 1. The ring Z[sqrt 10] -/

structure Z10 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Z10

def zero : Z10 := ⟨0, 0⟩
def one : Z10 := ⟨1, 0⟩
def sqrt10 : Z10 := ⟨0, 1⟩

def add (x y : Z10) : Z10 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Z10) : Z10 := ⟨-x.a, -x.b⟩

def mul (x y : Z10) : Z10 :=
  ⟨x.a * y.a + 10 * x.b * y.b, x.a * y.b + x.b * y.a⟩

/-- The cube of `x`, written out without type-class power notation. -/
def cube (x : Z10) : Z10 := mul (mul x x) x

/-- The element `X + sqrt 10`. -/
def beta (X : Int) : Z10 := ⟨X, 1⟩

/-- The element `5 (X + sqrt 10)`. -/
def fiveBeta (X : Int) : Z10 := ⟨5 * X, 5⟩

end Z10

open Z10

/-- The three unit cosets modulo cubes in `Z[sqrt 10]`:
`1`, `eps = 3 + sqrt 10`, `eps^2 = 19 + 6 sqrt 10`. -/
inductive UnitCoset where
  | one
  | eps
  | eps2
  deriving DecidableEq, Repr

namespace UnitCoset

def toZ10 : UnitCoset → Z10
  | one => ⟨1, 0⟩
  | eps => ⟨3, 1⟩
  | eps2 => ⟨19, 6⟩

end UnitCoset

/-! ### 2. Coefficient formulas -/

/-- The coefficient of `sqrt 10` in `(m + n sqrt 10)^3`. -/
def cubeB (m n : Int) : Int := 3 * m ^ 2 * n + 10 * n ^ 3

/-- The two residual cubic forms, in the variables `(m, n)`. -/
def F1 (m n : Int) : Int := m ^ 3 + 9 * m ^ 2 * n + 30 * m * n ^ 2 + 30 * n ^ 3
def F2 (m n : Int) : Int :=
  6 * m ^ 3 + 57 * m ^ 2 * n + 180 * m * n ^ 2 + 190 * n ^ 3

theorem cube_b (m n : Int) : (Z10.cube ⟨m, n⟩).b = cubeB m n := by
  simp [Z10.cube, Z10.mul, cubeB]
  grind

theorem one_cube_b (m n : Int) :
    (Z10.mul (UnitCoset.toZ10 UnitCoset.one) (Z10.cube ⟨m, n⟩)).b = cubeB m n := by
  simp [Z10.cube, Z10.mul, UnitCoset.toZ10, cubeB]
  grind

theorem eps_cube_b (m n : Int) :
    (Z10.mul (UnitCoset.toZ10 UnitCoset.eps) (Z10.cube ⟨m, n⟩)).b = F1 m n := by
  simp [Z10.cube, Z10.mul, UnitCoset.toZ10, F1]
  grind

theorem eps2_cube_b (m n : Int) :
    (Z10.mul (UnitCoset.toZ10 UnitCoset.eps2) (Z10.cube ⟨m, n⟩)).b = F2 m n := by
  simp [Z10.cube, Z10.mul, UnitCoset.toZ10, F2]
  grind

/-! ### 3. The three coefficient obstructions -/

/-- The `u = 1` branch has no integer solution. -/
theorem u1_branch_impossible (m n : Int) : cubeB m n ≠ 5 := by
  intro h
  unfold cubeB at h
  have hfac : n * (3 * m ^ 2 + 10 * n ^ 2) = 5 := by grind
  have hdvd : n ∣ 5 := ⟨3 * m ^ 2 + 10 * n ^ 2, hfac.symm⟩
  have hdvdNat : n.natAbs ∣ 5 := by
    simpa using (Int.natAbs_dvd_natAbs.mpr hdvd)
  have hnle : n.natAbs ≤ 5 := Nat.le_of_dvd (by decide) hdvdNat
  have hcases : n.natAbs = 1 ∨ n.natAbs = 5 := by
    have hzero : n.natAbs ≠ 0 := by
      intro hn
      have hn0 : n = 0 := Int.natAbs_eq_zero.mp hn
      subst n
      grind
    have : n.natAbs = 0 ∨ n.natAbs = 1 ∨ n.natAbs = 2 ∨ n.natAbs = 3 ∨
        n.natAbs = 4 ∨ n.natAbs = 5 := by omega
    rcases this with h0 | h1 | h2 | h3 | h4 | h5
    · exact absurd h0 hzero
    · exact Or.inl h1
    · rcases hdvdNat with ⟨k, hk⟩
      rw [h2] at hk
      omega
    · rcases hdvdNat with ⟨k, hk⟩
      rw [h3] at hk
      omega
    · rcases hdvdNat with ⟨k, hk⟩
      rw [h4] at hk
      omega
    · exact Or.inr h5
  rcases hcases with h1 | h5
  · have hnabs := Int.natAbs_eq n
    rw [h1] at hnabs
    rcases hnabs with hn | hn
    · subst n
      simp at h
      have hm := Int.sq_nonneg m
      omega
    · subst n
      simp at h
      have hm := Int.sq_nonneg m
      omega
  · have hnabs := Int.natAbs_eq n
    rw [h5] at hnabs
    rcases hnabs with hn | hn
    · subst n
      simp at h
      have hm := Int.sq_nonneg m
      omega
    · subst n
      simp at h
      have hm := Int.sq_nonneg m
      omega

theorem F1_mod9_shift (q r s t : Int) :
    F1 (9 * q + r) (9 * s + t) % 9 = F1 r t % 9 := by
  simp [F1]
  grind

theorem F2_mod9_shift (q r s t : Int) :
    F2 (9 * q + r) (9 * s + t) % 9 = F2 r t % 9 := by
  simp [F2]
  grind

theorem F1_mod9 (m n : Int) : F1 m n % 9 = F1 (m % 9) (n % 9) % 9 := by
  have hm : 9 * (m / 9) + m % 9 = m := Int.mul_ediv_add_emod m 9
  have hn : 9 * (n / 9) + n % 9 = n := Int.mul_ediv_add_emod n 9
  calc
    F1 m n % 9 = F1 (9 * (m / 9) + m % 9) (9 * (n / 9) + n % 9) % 9 := by rw [hm, hn]
    _ = F1 (m % 9) (n % 9) % 9 := F1_mod9_shift (m / 9) (m % 9) (n / 9) (n % 9)

theorem F2_mod9 (m n : Int) : F2 m n % 9 = F2 (m % 9) (n % 9) % 9 := by
  have hm : 9 * (m / 9) + m % 9 = m := Int.mul_ediv_add_emod m 9
  have hn : 9 * (n / 9) + n % 9 = n := Int.mul_ediv_add_emod n 9
  calc
    F2 m n % 9 = F2 (9 * (m / 9) + m % 9) (9 * (n / 9) + n % 9) % 9 := by rw [hm, hn]
    _ = F2 (m % 9) (n % 9) % 9 := F2_mod9_shift (m / 9) (m % 9) (n / 9) (n % 9)

theorem F1_mod9_check (rm rn : Fin 9) :
    F1 ((rm.val : Nat) : Int) ((rn.val : Nat) : Int) % 9 ≠ 5 % 9 := by
  decide +revert

theorem F2_mod9_check (rm rn : Fin 9) :
    F2 ((rm.val : Nat) : Int) ((rn.val : Nat) : Int) % 9 ≠ 5 % 9 := by
  decide +revert

/-! ### 4. Modular facts about the transformed equation -/

theorem int_pow_emod (x m : Int) : ∀ n : Nat, x ^ n % m = (x % m) ^ n % m := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, Int.mul_emod, ih, Int.emod_emod]
    rw [← Int.mul_emod]

/-- The residue of `x` modulo `n` as an element of `Fin n`. -/
def modFin (x : Int) (n : Nat) (hn : 0 < n) : Fin n :=
  ⟨(x % (n : Int)).toNat, by
    have h0 : 0 ≤ x % (n : Int) :=
      Int.emod_nonneg x (by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn))
    have h1 : x % (n : Int) < (n : Int) :=
      Int.emod_lt_of_pos x (by exact_mod_cast hn)
    exact (Int.toNat_lt h0).mpr h1⟩

theorem modFin_val (x : Int) (n : Nat) (hn : 0 < n) :
    ((modFin x n hn).val : Int) = x % (n : Int) := by
  unfold modFin
  have h0 : 0 ≤ x % (n : Int) :=
    Int.emod_nonneg x (by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn))
  exact Int.toNat_of_nonneg h0

theorem sq_sub_ten_mod (X : Int) (m : Int) :
    ((X % m) ^ 2 - 10) % m = (X ^ 2 - 10) % m := by
  have h : X ^ 2 % m = (X % m) ^ 2 % m := int_pow_emod X m 2
  rw [Int.sub_emod ((X % m) ^ 2) 10 m, Int.sub_emod (X ^ 2) 10 m, h]

theorem X2_mod4_check (r : Fin 4) :
    ((((r.val : Nat) : Int) ^ 2 - 10) % 4 = 0) → False := by
  decide +revert

theorem X2_mod25_check (r : Fin 25) :
    ((((r.val : Nat) : Int) ^ 2 - 10) % 25 = 0) → False := by
  decide +revert

/-- Any solution of `X^2 - 10 = 5 a^3` has `a` odd. -/
theorem a_odd_of_X2 {a X : Int} (h : X ^ 2 - 10 = 5 * a ^ 3) : a % 2 = 1 := by
  have ha0 : 0 ≤ a % 2 := Int.emod_nonneg a (by decide)
  have ha1 : a % 2 < 2 := Int.emod_lt_of_pos a (by decide)
  have ha_cases : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha_cases with ha_even | ha_odd
  · exfalso
    have hdvd : (2 : Int) ∣ a := Int.dvd_iff_emod_eq_zero.mpr ha_even
    rcases hdvd with ⟨k, rfl⟩
    have hmod : (X ^ 2 - 10) % 4 = 0 := by
      rw [h]
      have h40 : 5 * (2 * k) ^ 3 = 40 * k ^ 3 := by grind
      rw [h40]
      exact Int.dvd_iff_emod_eq_zero.mp ⟨10 * k ^ 3, by grind⟩
    have hmod' : ((X % 4) ^ 2 - 10) % 4 = 0 := by
      rw [sq_sub_ten_mod X 4]
      exact hmod
    let rX := modFin X 4 (by decide)
    have hXval : ((rX.val : Nat) : Int) = X % 4 := modFin_val X 4 (by decide)
    have hcheck := X2_mod4_check rX
    apply hcheck
    simpa [hXval] using hmod'
  · exact ha_odd

/-- Any solution of `X^2 - 10 = 5 a^3` has `5` not dividing `a`. -/
theorem not_five_dvd_of_X2 {a X : Int} (h : X ^ 2 - 10 = 5 * a ^ 3) :
    ¬ (5 : Int) ∣ a := by
  intro h5
  rcases h5 with ⟨k, rfl⟩
  have hmod : (X ^ 2 - 10) % 25 = 0 := by
    rw [h]
    have h625 : 5 * (5 * k) ^ 3 = 625 * k ^ 3 := by grind
    rw [h625]
    exact Int.dvd_iff_emod_eq_zero.mp ⟨25 * k ^ 3, by grind⟩
  have hmod' : ((X % 25) ^ 2 - 10) % 25 = 0 := by
    rw [sq_sub_ten_mod X 25]
    exact hmod
  let rX := modFin X 25 (by decide)
  have hXval : ((rX.val : Nat) : Int) = X % 25 := modFin_val X 25 (by decide)
  have hcheck := X2_mod25_check rX
  apply hcheck
  simpa [hXval] using hmod'

/-- The `u = eps` branch has no integer solution. -/
theorem F1_ne_five (m n : Int) : F1 m n ≠ 5 := by
  intro h
  have hmod : F1 m n % 9 = 5 % 9 := by rw [h]
  rw [F1_mod9] at hmod
  let rm := modFin m 9 (by decide)
  let rn := modFin n 9 (by decide)
  have hrm : ((rm.val : Nat) : Int) = m % 9 := modFin_val m 9 (by decide)
  have hrn : ((rn.val : Nat) : Int) = n % 9 := modFin_val n 9 (by decide)
  have hcheck := F1_mod9_check rm rn
  apply hcheck
  simpa [hrm, hrn] using hmod

/-- The `u = eps^2` branch has no integer solution. -/
theorem F2_ne_five (m n : Int) : F2 m n ≠ 5 := by
  intro h
  have hmod : F2 m n % 9 = 5 % 9 := by rw [h]
  rw [F2_mod9] at hmod
  let rm := modFin m 9 (by decide)
  let rn := modFin n 9 (by decide)
  have hrm : ((rm.val : Nat) : Int) = m % 9 := modFin_val m 9 (by decide)
  have hrn : ((rn.val : Nat) : Int) = n % 9 := modFin_val n 9 (by decide)
  have hcheck := F2_mod9_check rm rn
  apply hcheck
  simpa [hrm, hrn] using hmod

/-- No element of the form `5 (X + sqrt 10)` can equal `u (m + n sqrt 10)^3`
with `u` one of the three unit cosets modulo cubes. -/
theorem no_five_mul_beta_cube (X : Int) (u : UnitCoset) (m n : Int) :
    Z10.fiveBeta X ≠ Z10.mul (u.toZ10) (Z10.cube ⟨m, n⟩) := by
  intro h
  have hb : (5 : Int) = (Z10.mul (u.toZ10) (Z10.cube ⟨m, n⟩)).b := by
    simpa [Z10.fiveBeta] using congrArg Z10.b h
  cases u with
  | one =>
      have h1 : (Z10.mul (UnitCoset.toZ10 UnitCoset.one) (Z10.cube ⟨m, n⟩)).b = 5 :=
        hb.symm
      rw [one_cube_b] at h1
      exact u1_branch_impossible m n h1
  | eps =>
      have h1 : (Z10.mul (UnitCoset.toZ10 UnitCoset.eps) (Z10.cube ⟨m, n⟩)).b = 5 :=
        hb.symm
      rw [eps_cube_b] at h1
      exact F1_ne_five m n h1
  | eps2 =>
      have h1 : (Z10.mul (UnitCoset.toZ10 UnitCoset.eps2) (Z10.cube ⟨m, n⟩)).b = 5 :=
        hb.symm
      rw [eps2_cube_b] at h1
      exact F2_ne_five m n h1

/-! ### 5. The explicit missing interface -/

/-- The class-group / cube-descent input for `R = Z[sqrt 10]`.

For every integer solution of `X^2 - 10 = 5 a^3` with `a` odd and `5` not
dividing `a`, there exist a unit coset `u` in `{1, eps, eps^2}` and integers
`m, n` such that `5 (X + sqrt 10) = u (m + n sqrt 10)^3`.

This is the formalization gap of the present entry: mathematically it follows
from the ideal-class computation `Cl(Z[sqrt 10]) = C_2` and the description of
the units of `Z[sqrt 10]`, but neither that class-group computation nor the
unit-group theorem is proved in this file.  See `notes/058.md`. -/
def Z10CubeDescent : Prop :=
  ∀ a X : Int, a % 2 = 1 → ¬ (5 : Int) ∣ a → X ^ 2 - 10 = 5 * a ^ 3 →
    ∃ (u : UnitCoset) (m n : Int),
      Z10.fiveBeta X = Z10.mul (u.toZ10) (Z10.cube ⟨m, n⟩)

/-! ### 6. Conditional main theorems -/

/-- Conditional on `Z10CubeDescent`, `X^2 - 10 = 5 a^3` has no integer solution. -/
theorem no_solution_X2_of_cubeDescent (h : Z10CubeDescent) :
    ∀ a X : Int, X ^ 2 - 10 ≠ 5 * a ^ 3 := by
  intro a X hX
  have ha_odd := a_odd_of_X2 hX
  have ha5 := not_five_dvd_of_X2 hX
  rcases h a X ha_odd ha5 hX with ⟨u, m, n, hfac⟩
  exact no_five_mul_beta_cube X u m n hfac

/-- Conditional on `Z10CubeDescent`, the endpoint equation `125 t^2 = a^3 + 2`
has no integer solution. -/
theorem b5_s1_no_solution_of_cubeDescent (h : Z10CubeDescent) :
    ∀ a t : Int, 125 * t ^ 2 ≠ a ^ 3 + 2 := by
  intro a t ht
  have hX : (25 * t) ^ 2 - 10 = 5 * a ^ 3 := by grind
  exact no_solution_X2_of_cubeDescent h a (25 * t) hX

/-! ### 7. Axiom footprints -/

#print axioms u1_branch_impossible
#print axioms F1_ne_five
#print axioms F2_ne_five
#print axioms no_five_mul_beta_cube
#print axioms a_odd_of_X2
#print axioms not_five_dvd_of_X2
#print axioms no_solution_X2_of_cubeDescent
#print axioms b5_s1_no_solution_of_cubeDescent

end B5S1Alternate
