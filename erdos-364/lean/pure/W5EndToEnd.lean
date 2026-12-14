/-
  W5EndToEnd.lean
  --------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Entry 045: single-file end-to-end synthesis of the degree-5 Chebyshev cube branches.

  The file contains, in one kernel file and without cross-file assumptions:
    * Entry 035 (`ZPhiW5CubicReduction`): the norm-Euclidean ring `Z[φ]`, coprime cubic
      splitting, unit descent modulo cubes, and the reduction of
      `W_5(y) = 16 y^4 - 20 y^2 + 5 = v^3` (for `5 ∤ y`) to the cubic Thue system
      `A^3 + 3 A^2 B + 6 A B^2 + 3 B^3 = -1`, `4 y^2 - 2 = 3 A^2 B + 3 A B^2 + 2 B^3`;
    * Entry 038 (`W5CubicThueComplete`): the complete solution of that cubic Thue equation
      by pure-integer `Z[θ]` unit descent (Cholesky sum-of-squares certificates) and
      Skolem's 3-adic method, giving `y = ±1` and hence excluding every even `y` with `5 ∤ y`;
    * Entry 039 (`Q5CubicThueComplete`): the complete solution of the `5 ∣ y` cofactor
      equation `Q_5(z) = 2000 z^4 - 100 z^2 + 1 = v^3`, giving `z = 0`;
    * the new glue theorems in namespace `W5EndToEnd` below.

  Top theorem (`T5_cofactor_no_cube`): for every nonzero even integer `y`, the 5-branch
  cofactor of `T_5(y) = 16 y^5 - 20 y^3 + 5 y` is never a cube:
    - if `5 ∤ y`, the cofactor `W_5(y) = 16 y^4 - 20 y^2 + 5` is not a cube
      (Entries 035 + 038);
    - if `5 ∣ y`, writing `y = 5 z` with `z ≠ 0`, the coprime cofactor
      `Q_5(z) = W_5(5 z) / 5 = 2000 z^4 - 100 z^2 + 1` is not a cube (Entry 039).
  `W5Cofactor_no_cube` states the same fact for the piecewise cofactor function
  `W5Cofactor`.  We also record `chebT5_dvd5` (the decomposition
  `T_5(5 z) = 25 z Q_5(z)`) and the direct 5-adic exclusion
  `W5_cube_no_sol_of_dvd5` (for every `y` with `5 ∣ y`, `W_5(y)` itself is not a cube).
-/



/-! ============================================================================
    Source part: ZPhiW5CubicReduction.lean
    ============================================================================ -/


/-
  ZPhiW5CubicReduction.lean
  -------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no sorry, no native_decide).

  Constructs the golden-ratio ring of integers `Z[φ]` (`φ = (1 + √5)/2`, `φ^2 = φ + 1`)
  as a norm-Euclidean domain and UFD from scratch, proves complete unit descent modulo
  cubes (`u = ε_0 * c^3`, `ε_0 ∈ {1, φ, φ⁻¹}`), eliminates `ε_0 = 1` and `ε_0 = φ⁻¹`
  unconditionally by parity, and reduces the cubic equation `W_5(y) = 16 y^4 - 20 y^2 + 5 = v^3`
  (for any even `y` with `5 ∤ y`) to the single cubic Thue equation
    `A^3 + 3 A^2 B + 6 A B^2 + 3 B^3 = -1`
  with `4 y^2 - 2 = 3 A^2 B + 3 A B^2 + 2 B^3`.

  Main theorems (all verified over standard axioms [propext, Classical.choice, Quot.sound]):
  1. `zphi_euclid_div`: `Z[φ]` is norm-Euclidean (`|N(r)| < |N(β)|`).
  2. `zphi_coprime_mul_eq_cube`: coprime cubic splitting in `Z[φ]`.
  3. `zphi_unit_mod_cubes`: every unit in `Z[φ]` has the form `ε_0 * c^3`
     with `ε_0 ∈ {1, φ, φ⁻¹}`.
  4. `W5_even_cube_implies_thue`: for any even `y` with `5 ∤ y`,
     `16 y^4 - 20 y^2 + 5 = v^3` implies `∃ A B : Int,
       A^3 + 3*A^2*B + 6*A*B^2 + 3*B^3 = -1 ∧ 4*y^2 - 2 = 3*A^2*B + 3*A*B^2 + 2*B^3`.
-/

namespace ZPhiW5CubicReduction

/-! ### 1. Ring `Z[φ]` (`a + b φ`, `φ^2 = φ + 1`) -/

@[ext]
structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZPhi

def zero : ZPhi := ⟨0, 0⟩
def one  : ZPhi := ⟨1, 0⟩
def phi  : ZPhi := ⟨0, 1⟩
def phiInv : ZPhi := ⟨-1, 1⟩
def ofInt (n : Int) : ZPhi := ⟨n, 0⟩
def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZPhi) : ZPhi := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def conj (x : ZPhi) : ZPhi := ⟨x.a + x.b, -x.b⟩
def norm (x : ZPhi) : Int := x.a * x.a + x.a * x.b - x.b * x.b
def natNorm (x : ZPhi) : Nat := (norm x).natAbs

def pow (x : ZPhi) : Nat → ZPhi
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero ZPhi := ⟨zero⟩
instance : One ZPhi := ⟨one⟩
instance : Add ZPhi := ⟨add⟩
instance : Neg ZPhi := ⟨neg⟩
instance : Sub ZPhi := ⟨sub⟩
instance : Mul ZPhi := ⟨mul⟩
instance : HPow ZPhi Nat ZPhi := ⟨pow⟩

local macro "zphi_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    Neg.neg, OfNat.ofNat, Zero.zero, One.one, mul, add, sub, neg, zero, one, conj, ofInt, norm] <;> grind))

theorem mul_comm (x y : ZPhi) : x * y = y * x := by zphi_ring
theorem mul_assoc (x y z : ZPhi) : (x * y) * z = x * (y * z) := by zphi_ring
theorem one_mul (x : ZPhi) : (1 : ZPhi) * x = x := by zphi_ring
theorem mul_one (x : ZPhi) : x * (1 : ZPhi) = x := by rw [mul_comm, one_mul]
theorem zero_mul (x : ZPhi) : (0 : ZPhi) * x = 0 := by zphi_ring
theorem mul_zero (x : ZPhi) : x * (0 : ZPhi) = 0 := by rw [mul_comm, zero_mul]
theorem mul_add (x y z : ZPhi) : x * (y + z) = x * y + x * z := by zphi_ring
theorem add_mul (x y z : ZPhi) : (x + y) * z = x * z + y * z := by zphi_ring
theorem mul_sub (x y z : ZPhi) : x * (y - z) = x * y - x * z := by zphi_ring
theorem sub_mul (x y z : ZPhi) : (x - y) * z = x * z - y * z := by zphi_ring
theorem add_comm (x y : ZPhi) : x + y = y + x := by zphi_ring
theorem sub_add_cancel (x y : ZPhi) : (x - y) + y = x := by zphi_ring
theorem ofInt_mul (m n : Int) : ofInt m * ofInt n = ofInt (m * n) := by zphi_ring

theorem ofInt_pow (m : Int) : ∀ n : Nat, (ofInt m) ^ n = ofInt (m ^ n)
  | 0 => by rw [Int.pow_zero]; rfl
  | n + 1 => by
    have ih : pow (ofInt m) n = ofInt (m ^ n) := ofInt_pow m n
    show mul (pow (ofInt m) n) (ofInt m) = ofInt (m ^ (n + 1))
    rw [ih, Int.pow_succ]; exact ofInt_mul (m ^ n) m

theorem pow_zero (x : ZPhi) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZPhi) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZPhi) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]
theorem pow_two (x : ZPhi) : x ^ 2 = x * x := by rw [pow_succ, pow_one]
theorem pow_three (x : ZPhi) : x ^ 3 = x * x * x := by rw [pow_succ, pow_two]

theorem mul_pow (x y : ZPhi) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by rw [pow_zero, pow_zero, pow_zero, one_mul]
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow x y n]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc (y ^ n) x y, mul_comm (y ^ n) x, mul_assoc]

theorem norm_mul (x y : ZPhi) : norm (x * y) = norm x * norm y := by
  show (x.a * y.a + x.b * y.b) * (x.a * y.a + x.b * y.b) +
       (x.a * y.a + x.b * y.b) * (x.a * y.b + x.b * y.a + x.b * y.b) -
       (x.a * y.b + x.b * y.a + x.b * y.b) * (x.a * y.b + x.b * y.a + x.b * y.b) =
       (x.a * x.a + x.a * x.b - x.b * x.b) * (y.a * y.a + y.a * y.b - y.b * y.b)
  grind

theorem natNorm_mul (x y : ZPhi) : natNorm (x * y) = natNorm x * natNorm y := by
  unfold natNorm; rw [norm_mul, Int.natAbs_mul]

theorem natNorm_one : natNorm 1 = 1 := rfl
theorem natNorm_zero : natNorm 0 = 0 := rfl

theorem mul_conj (x : ZPhi) : x * conj x = ofInt (norm x) := by zphi_ring

/-- `a^2 + a b - b^2 = 0 → a = 0 ∧ b = 0` (irrationality of `√5`, by descent on `|b|`). -/
theorem norm_eq_zero_imp : ∀ (n : Nat) (a b : Int), Int.natAbs b = n →
    a * a + a * b - b * b = 0 → a = 0 ∧ b = 0 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hbn h0
    by_cases hb : b = 0
    · subst hb
      have ha0 : a * a = 0 := by omega
      by_cases ha : a = 0
      · exact ⟨ha, rfl⟩
      · exfalso
        have hpos := Int.natAbs_pos.mpr ha
        have h1 : (a * a).natAbs = a.natAbs * a.natAbs := Int.natAbs_mul a a
        rw [ha0] at h1
        have := Nat.mul_pos hpos hpos
        omega
    · exfalso
      -- (2a + b)^2 = 5 b^2 ⇒ 5 ∣ (2a + b) ⇒ 5 ∣ b
      let c := 2 * a + b
      have hc_sq : c * c = 5 * (b * b) := by dsimp only [c]; grind
      have h5_c : (5 : Int) ∣ c := by
        let q := c / 5; let r := c % 5
        have hq : c = 5 * q + r := by have := Int.emod_add_mul_ediv c 5; omega
        have hr : 0 ≤ r ∧ r < 5 := ⟨Int.emod_nonneg c (by decide), Int.emod_lt_of_pos c (by decide)⟩
        have hmod : (r * r) % 5 = 0 := by
          have : c * c = 5 * (5 * q * q + 2 * q * r) + r * r := by rw [hq]; grind
          have h0' : (c * c) % 5 = 0 := by rw [hc_sq]; exact Int.mul_emod_right 5 _
          rw [this, Int.mul_add_emod_self_left] at h0'; exact h0'
        have hr0 : r = 0 := by
          have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases this with h | h | h | h | h <;> rw [h] at hmod <;> omega
        exact ⟨q, by omega⟩
      rcases h5_c with ⟨c1, hc1⟩
      have hb_sq : b * b = 5 * (c1 * c1) := by
        have : 5 * (5 * (c1 * c1)) = 5 * (b * b) := by rw [← hc_sq, hc1]; grind
        omega
      have h5_b : (5 : Int) ∣ b := by
        let q := b / 5; let r := b % 5
        have hq : b = 5 * q + r := by have := Int.emod_add_mul_ediv b 5; omega
        have hr : 0 ≤ r ∧ r < 5 := ⟨Int.emod_nonneg b (by decide), Int.emod_lt_of_pos b (by decide)⟩
        have hmod : (r * r) % 5 = 0 := by
          have : b * b = 5 * (5 * q * q + 2 * q * r) + r * r := by rw [hq]; grind
          have h0' : (b * b) % 5 = 0 := by rw [hb_sq]; exact Int.mul_emod_right 5 _
          rw [this, Int.mul_add_emod_self_left] at h0'; exact h0'
        have hr0 : r = 0 := by
          have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases this with h | h | h | h | h <;> rw [h] at hmod <;> omega
        exact ⟨q, by omega⟩
      rcases h5_b with ⟨b1, hb1⟩
      -- Since 2a + 5 b1 = 5 c1, 5 ∣ 2a ⇒ 5 ∣ a
      have h5_a : (5 : Int) ∣ a := by
        have h2a : 2 * a = 5 * (c1 - b1) := by
          have : 2 * a + b = 5 * c1 := hc1
          rw [hb1] at this; omega
        let q := a / 5; let r := a % 5
        have hq : a = 5 * q + r := by have := Int.emod_add_mul_ediv a 5; omega
        have hr : 0 ≤ r ∧ r < 5 := ⟨Int.emod_nonneg a (by decide), Int.emod_lt_of_pos a (by decide)⟩
        have : (2 * r) % 5 = 0 := by
          have h1 : (2 * a) % 5 = 0 := by rw [h2a]; exact Int.mul_emod_right 5 _
          have h2 : 2 * a = 5 * (2 * q) + 2 * r := by rw [hq]; grind
          rw [h2, Int.mul_add_emod_self_left] at h1; exact h1
        have hr0 : r = 0 := by
          have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases this with h | h | h | h | h <;> rw [h] at this <;> omega
        exact ⟨q, by omega⟩
      rcases h5_a with ⟨a1, ha1⟩
      have hlt : Int.natAbs b1 < n := by
        have hpos : 0 < Int.natAbs b := Int.natAbs_pos.mpr hb
        have heq : Int.natAbs b = 5 * Int.natAbs b1 := by rw [hb1, Int.natAbs_mul]; rfl
        omega
      have h0' : a1 * a1 + a1 * b1 - b1 * b1 = 0 := by
        have : 25 * (a1 * a1 + a1 * b1 - b1 * b1) = 0 := by rw [ha1, hb1] at h0; grind
        omega
      have ⟨_, hb1_0⟩ := ih (Int.natAbs b1) hlt a1 b1 rfl h0'
      rw [hb1_0] at hb1; exact hb (by omega)

theorem natNorm_eq_zero_iff (x : ZPhi) : natNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hn0 : norm x = 0 := Int.natAbs_eq_zero.mp h
    have ⟨ha, hb⟩ := norm_eq_zero_imp x.b.natAbs x.a x.b rfl hn0
    ext <;> assumption
  · rintro rfl; rfl

theorem mul_eq_zero_iff (x y : ZPhi) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have hn : natNorm x * natNorm y = 0 := by rw [← natNorm_mul, h, natNorm_zero]
    rcases Nat.mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((natNorm_eq_zero_iff x).mp hx)
    · exact Or.inr ((natNorm_eq_zero_iff y).mp hy)
  · rintro (rfl | rfl)
    · exact zero_mul _
    · exact mul_zero _

theorem mul_left_cancel {a b c : ZPhi} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have hsub : a * (b - c) = 0 := by
    rw [mul_sub, h]
    ext <;> show _ - _ = 0 <;> omega
  rcases (mul_eq_zero_iff a (b - c)).mp hsub with ha0 | hbc
  · exact absurd ha0 ha
  · have := sub_add_cancel b c
    rw [hbc] at this
    ext
    · have h1 := congrArg ZPhi.a this; show b.a = c.a; exact h1.symm.trans (Int.zero_add c.a)
    · have h2 := congrArg ZPhi.b this; show b.b = c.b; exact h2.symm.trans (Int.zero_add c.b)

/-! ### 2. Units, Divisibility, and Norm-Euclidean Division -/

def IsUnit (u : ZPhi) : Prop := ∃ v : ZPhi, u * v = 1
def Dvd (a b : ZPhi) : Prop := ∃ c : ZPhi, b = a * c
def Coprime (a b : ZPhi) : Prop := ∀ d : ZPhi, Dvd d a → Dvd d b → IsUnit d
def Irred (p : ZPhi) : Prop :=
  1 < natNorm p ∧ ∀ a b : ZPhi, p = a * b → IsUnit a ∨ IsUnit b

theorem isUnit_iff_natNorm_eq_one (u : ZPhi) : IsUnit u ↔ natNorm u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have h1 : natNorm u * natNorm v = 1 := by rw [← natNorm_mul, hv, natNorm_one]
    exact Nat.eq_one_of_mul_eq_one_right h1
  · intro h1
    have hnorm : norm u = 1 ∨ norm u = -1 := by
      have : Int.natAbs (norm u) = 1 := h1
      omega
    rcases hnorm with hp | hn
    · refine ⟨conj u, ?_⟩
      rw [mul_conj, hp]; rfl
    · refine ⟨neg (conj u), ?_⟩
      have hmul : u * neg (conj u) = neg (u * conj u) := by zphi_ring
      rw [hmul, mul_conj, hn]; ext <;> decide

theorem isUnit_mul {u v : ZPhi} (hu : IsUnit u) (hv : IsUnit v) : IsUnit (u * v) := by
  rw [isUnit_iff_natNorm_eq_one] at hu hv ⊢
  rw [natNorm_mul, hu, hv]

theorem dvd_refl (a : ZPhi) : Dvd a a := ⟨1, (mul_one a).symm⟩
theorem dvd_trans {a b c : ZPhi} (h1 : Dvd a b) (h2 : Dvd b c) : Dvd a c := by
  rcases h1 with ⟨k1, rfl⟩; rcases h2 with ⟨k2, rfl⟩; exact ⟨k1 * k2, mul_assoc _ _ _⟩
theorem dvd_mul_right (a b : ZPhi) : Dvd a (a * b) := ⟨b, rfl⟩
theorem dvd_mul_left (a b : ZPhi) : Dvd b (a * b) := ⟨a, mul_comm a b⟩
theorem dvd_add {d a b : ZPhi} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a + b) := by
  rcases ha with ⟨k1, rfl⟩; rcases hb with ⟨k2, rfl⟩; exact ⟨k1 + k2, (mul_add _ _ _).symm⟩
theorem dvd_sub {d a b : ZPhi} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a - b) := by
  rcases ha with ⟨k1, rfl⟩; rcases hb with ⟨k2, rfl⟩; exact ⟨k1 - k2, (mul_sub _ _ _).symm⟩
theorem natNorm_dvd_of_dvd {a b : ZPhi} (h : Dvd a b) : natNorm a ∣ natNorm b := by
  rcases h with ⟨c, rfl⟩; exact ⟨natNorm c, natNorm_mul a c⟩

/-- Nearest integer quotient `q` with `2 * |n - d * q| ≤ |d|`. -/
def nearestDiv (n d : Int) : Int :=
  if 0 < d then (n + d / 2) / d else -((n + (-d) / 2) / (-d))

theorem nearestDiv_spec (n d : Int) (hd : d ≠ 0) :
    2 * Int.natAbs (n - d * nearestDiv n d) ≤ Int.natAbs d := by
  unfold nearestDiv
  by_cases hpos : 0 < d
  · simp only [hpos, ite_true]
    have hrem := Int.emod_add_mul_ediv (n + d / 2) d
    have hlo : 0 ≤ (n + d / 2) % d := Int.emod_nonneg _ (by omega)
    have hhi : (n + d / 2) % d < d := Int.emod_lt_of_pos _ hpos
    omega
  · simp only [hpos, ite_false]
    have hpos' : 0 < -d := by omega
    have hrem := Int.emod_add_mul_ediv (n + (-d) / 2) (-d)
    have hlo : 0 ≤ (n + (-d) / 2) % (-d) := Int.emod_nonneg _ (by omega)
    have hhi : (n + (-d) / 2) % (-d) < -d := Int.emod_lt_of_pos _ hpos'
    have hmul : d * -((n + (-d) / 2) / (-d)) = (-d) * ((n + (-d) / 2) / (-d)) := by grind
    rw [hmul]; omega

/-- **Norm-Euclidean Division in `Z[φ]`**:
    for all `α, β ∈ Z[φ]` with `β ≠ 0`, `∃ q r, α = β * q + r ∧ natNorm r < natNorm β`. -/
theorem zphi_euclid_div (α β : ZPhi) (hβ : β ≠ 0) :
    ∃ q r : ZPhi, α = β * q + r ∧ natNorm r < natNorm β := by
  let d : Int := norm β
  have hd_ne : d ≠ 0 := by
    intro h0; exact hβ ((natNorm_eq_zero_iff β).mp (by unfold natNorm; dsimp only [d] at h0; rw [h0]; rfl))
  have hd_abs_pos : 0 < Int.natAbs d := Int.natAbs_pos.mpr hd_ne
  let γ : ZPhi := α * conj β
  let qa : Int := nearestDiv γ.a d
  let qb : Int := nearestDiv γ.b d
  let q : ZPhi := ⟨qa, qb⟩
  let r : ZPhi := α - β * q
  refine ⟨q, r, ?_, ?_⟩
  · rw [add_comm]; exact (sub_add_cancel α (β * q)).symm
  · let u : Int := γ.a - d * qa
    let v : Int := γ.b - d * qb
    have hu : 2 * Int.natAbs u ≤ Int.natAbs d := nearestDiv_spec γ.a d hd_ne
    have hv : 2 * Int.natAbs v ≤ Int.natAbs d := nearestDiv_spec γ.b d hd_ne
    have hr_conj : r * conj β = ⟨u, v⟩ := by
      have h1 : r * conj β = γ - (β * conj β) * q := by
        dsimp only [r, γ]
        rw [sub_mul]
        congr 1
        rw [mul_assoc, mul_comm q (conj β), ← mul_assoc]
      rw [h1, mul_conj]
      ext
      · show γ.a - (d * qa + 0 * qb) = γ.a - d * qa; grind
      · show γ.b - (d * qb + 0 * qa + 0 * qb) = γ.b - d * qb; grind
    have hnorm_eq : natNorm r * Int.natAbs d = Int.natAbs (u * u + u * v - v * v) := by
      have h1 : natNorm (r * conj β) = natNorm ⟨u, v⟩ := congrArg natNorm hr_conj
      rw [natNorm_mul] at h1
      have hconj : natNorm (conj β) = Int.natAbs d := by
        unfold natNorm norm conj
        dsimp only [d, norm]
        have : (β.a + β.b) * (β.a + β.b) + (β.a + β.b) * -β.b - -β.b * -β.b =
               β.a * β.a + β.a * β.b - β.b * β.b := by grind
        rw [this]
      rw [hconj] at h1
      exact h1
    -- Triangle inequality: |4 (u^2 + u v - v^2)| ≤ 4 u^2 + 4 |u| |v| + 4 v^2 ≤ 3 d^2 < 4 d^2
    have hbound : 4 * Int.natAbs (u * u + u * v - v * v) ≤ 3 * (Int.natAbs d * Int.natAbs d) := by
      have h2u_sq : (2 * Int.natAbs u) * (2 * Int.natAbs u) ≤ Int.natAbs d * Int.natAbs d :=
        Nat.mul_le_mul hu hu
      have h2v_sq : (2 * Int.natAbs v) * (2 * Int.natAbs v) ≤ Int.natAbs d * Int.natAbs d :=
        Nat.mul_le_mul hv hv
      have h2uv : (2 * Int.natAbs u) * (2 * Int.natAbs v) ≤ Int.natAbs d * Int.natAbs d :=
        Nat.mul_le_mul hu hv
      have h4u : 4 * (u * u) = ((2 * Int.natAbs u) * (2 * Int.natAbs u) : Nat) := by
        have h1 : ((Int.natAbs u * Int.natAbs u : Nat) : Int) = u * u := Int.natAbs_mul_self
        have h2 : (2 * Int.natAbs u) * (2 * Int.natAbs u) = 4 * (Int.natAbs u * Int.natAbs u) := by grind
        rw [h2, Int.natCast_mul, h1]; rfl
      have h4v : 4 * (v * v) = ((2 * Int.natAbs v) * (2 * Int.natAbs v) : Nat) := by
        have h1 : ((Int.natAbs v * Int.natAbs v : Nat) : Int) = v * v := Int.natAbs_mul_self
        have h2 : (2 * Int.natAbs v) * (2 * Int.natAbs v) = 4 * (Int.natAbs v * Int.natAbs v) := by grind
        rw [h2, Int.natCast_mul, h1]; rfl
      have h4uv_abs : Int.natAbs (4 * (u * v)) = (2 * Int.natAbs u) * (2 * Int.natAbs v) := by
        rw [Int.natAbs_mul, Int.natAbs_mul]
        show 4 * (Int.natAbs u * Int.natAbs v) = (2 * Int.natAbs u) * (2 * Int.natAbs v); grind
      have h4_eq : 4 * Int.natAbs (u * u + u * v - v * v) = Int.natAbs (4 * (u * u) + 4 * (u * v) - 4 * (v * v)) := by
        have : 4 * (u * u + u * v - v * v) = 4 * (u * u) + 4 * (u * v) - 4 * (v * v) := by grind
        rw [← this, Int.natAbs_mul]; rfl
      rw [h4_eq]
      omega
    have hdd_pos : 0 < Int.natAbs d * Int.natAbs d := Nat.mul_pos hd_abs_pos hd_abs_pos
    have hlt4 : 4 * (natNorm r * Int.natAbs d) < 4 * (Int.natAbs d * Int.natAbs d) := by
      rw [hnorm_eq]; omega
    have hlt : natNorm r * Int.natAbs d < Int.natAbs d * Int.natAbs d := by omega
    by_cases hlt' : natNorm r < Int.natAbs d
    · exact hlt'
    · exfalso
      have hle : Int.natAbs d ≤ natNorm r := by omega
      have := Nat.mul_le_mul_right (Int.natAbs d) hle
      omega

/-! ### 3. Bézout, Irreducible = Prime, and Coprime Cubic Splitting in `Z[φ]` -/

theorem zphi_bezout : ∀ (n : Nat) (a b : ZPhi), natNorm b = n →
    ∃ g s t : ZPhi, g = s * a + t * b ∧ Dvd g a ∧ Dvd g b := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hbn
    by_cases hb0 : b = 0
    · subst hb0
      refine ⟨a, 1, 0, ?_, dvd_refl a, ⟨0, (mul_zero a).symm⟩⟩
      rw [one_mul, zero_mul]
      ext <;> show _ = _ + 0 <;> omega
    · rcases zphi_euclid_div a b hb0 with ⟨q, r, hqr, hrlt⟩
      rw [hbn] at hrlt
      rcases ih (natNorm r) hrlt b r rfl with ⟨g, s, t, hgst, hgb, hgr⟩
      refine ⟨g, t, s - t * q, ?_, ?_, hgb⟩
      · have hr_eq : r = a - b * q := by
          rw [hqr, add_comm]
          ext <;> show _ = (_ + _) - _ <;> omega
        rw [hgst, hr_eq, mul_sub, sub_mul]; zphi_ring
      · rw [hqr]
        exact dvd_add (dvd_trans hgb (dvd_mul_right b q)) hgr

theorem zphi_coprime_bezout {a b : ZPhi} (hcop : Coprime a b) :
    ∃ s t : ZPhi, s * a + t * b = 1 := by
  rcases zphi_bezout (natNorm b) a b rfl with ⟨g, s, t, hgst, hga, hgb⟩
  have hg_unit : IsUnit g := hcop g hga hgb
  rcases hg_unit with ⟨gInv, hgInv⟩
  refine ⟨gInv * s, gInv * t, ?_⟩
  calc (gInv * s) * a + (gInv * t) * b
      = gInv * (s * a + t * b) := by rw [mul_add, mul_assoc, mul_assoc]
    _ = gInv * g := by rw [hgst]
    _ = 1 := by rw [mul_comm, hgInv]

theorem zphi_euclid_lemma {a b c : ZPhi} (hcop : Coprime a b) (h : Dvd a (b * c)) : Dvd a c := by
  rcases zphi_coprime_bezout hcop with ⟨s, t, hst⟩
  rcases h with ⟨k, hk⟩
  refine ⟨s * c + t * k, ?_⟩
  calc c = 1 * c := (one_mul c).symm
    _ = (s * a + t * b) * c := by rw [hst]
    _ = s * a * c + t * (b * c) := by rw [add_mul]; congr 1; rw [mul_assoc]
    _ = s * a * c + t * (a * k) := by rw [hk]
    _ = a * (s * c + t * k) := by zphi_ring

theorem zphi_coprime_of_irred_not_dvd {p a : ZPhi} (hp : Irred p) (hndvd : ¬ Dvd p a) :
    Coprime p a := by
  intro d hdp hda
  rcases hdp with ⟨c, hc⟩
  rcases hp.2 d c hc with hdu | hcu
  · exact hdu
  · exfalso
    rcases hcu with ⟨cInv, hcInv⟩
    have hpd : Dvd p d := ⟨cInv, by rw [hc, mul_assoc, hcInv, mul_one]⟩
    exact hndvd (dvd_trans hpd hda)

theorem zphi_irred_dvd_mul {p a b : ZPhi} (hp : Irred p) (h : Dvd p (a * b)) :
    Dvd p a ∨ Dvd p b := by
  by_cases ha : Dvd p a
  · exact Or.inl ha
  · exact Or.inr (zphi_euclid_lemma (zphi_coprime_of_irred_not_dvd hp ha) h)

theorem zphi_coprime_mul_left {a b c : ZPhi} (hab : Coprime a c) (hbc : Coprime b c) :
    Coprime (a * b) c := by
  intro d hdab hdc
  rcases zphi_coprime_bezout hab with ⟨s1, t1, h1⟩
  rcases zphi_coprime_bezout hbc with ⟨s2, t2, h2⟩
  have hprod : (s1 * s2) * (a * b) + (s1 * a * t2 + t1 * s2 * b + t1 * t2 * c) * c = 1 := by
    have : (s1 * a + t1 * c) * (s2 * b + t2 * c) = 1 := by rw [h1, h2, one_mul]
    rw [← this]; zphi_ring
  have hd1 : Dvd d 1 := by
    rw [← hprod]
    exact dvd_add (dvd_trans hdab (dvd_mul_left _ _)) (dvd_trans hdc (dvd_mul_left _ _))
  rcases hd1 with ⟨inv, hinv⟩
  exact ⟨inv, hinv.symm⟩

theorem zphi_coprime_cube_left {a c : ZPhi} (hac : Coprime a c) : Coprime (a ^ 3) c := by
  rw [pow_three]
  exact zphi_coprime_mul_left (zphi_coprime_mul_left hac hac) hac

theorem zphi_exists_irred_factor : ∀ (n : Nat) (z : ZPhi), natNorm z = n → 1 < n →
    ∃ p : ZPhi, Irred p ∧ Dvd p z := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hzn h1
    by_cases hirr : Irred z
    · exact ⟨z, hirr, dvd_refl z⟩
    · have hdecomp : ∃ a b : ZPhi, z = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
        apply Classical.byContradiction
        intro hno
        apply hirr
        refine ⟨by rw [hzn]; exact h1, fun a b hab => ?_⟩
        apply Classical.byContradiction
        intro hneither
        apply hno
        exact ⟨a, b, hab, fun ha => hneither (Or.inl ha), fun hb => hneither (Or.inr hb)⟩
      rcases hdecomp with ⟨a, b, hab, hna, hnb⟩
      have hna1 : natNorm a ≠ 1 := fun h => hna ((isUnit_iff_natNorm_eq_one a).mpr h)
      have hnb1 : natNorm b ≠ 1 := fun h => hnb ((isUnit_iff_natNorm_eq_one b).mpr h)
      have hmul : natNorm a * natNorm b = n := by rw [← natNorm_mul, ← hab, hzn]
      have hna0 : natNorm a ≠ 0 := by intro h0; rw [h0, Nat.zero_mul] at hmul; omega
      have hnb0 : natNorm b ≠ 0 := by intro h0; rw [h0, Nat.mul_zero] at hmul; omega
      have ha_gt1 : 1 < natNorm a := by omega
      have ha_lt : natNorm a < n := by
        have hb_ge2 : 2 ≤ natNorm b := by omega
        have := Nat.mul_le_mul_left (natNorm a) hb_ge2
        omega
      rcases ih (natNorm a) ha_lt a rfl ha_gt1 with ⟨p, hp, hpa⟩
      exact ⟨p, hp, dvd_trans hpa ⟨b, hab⟩⟩

theorem zphi_coprime_comm {a b : ZPhi} (h : Coprime a b) : Coprime b a :=
  fun d hdb hda => h d hda hdb

theorem zphi_coprime_of_dvd_left {a a' b : ZPhi} (hd : Dvd a' a) (hcop : Coprime a b) :
    Coprime a' b :=
  fun d hda' hdb => hcop d (dvd_trans hda' hd) hdb

/-- **UFD Coprime Cubic Splitting in `Z[φ]`**:
    if `Coprime a b` and `a * b = c ^ 3` (with `c ≠ 0`), then `∃ u α, IsUnit u ∧ a = u * α ^ 3`. -/
theorem zphi_coprime_mul_eq_cube :
    ∀ (n : Nat) (a b c : ZPhi), natNorm a = n → c ≠ 0 → Coprime a b → a * b = c ^ 3 →
      ∃ u α : ZPhi, IsUnit u ∧ a = u * α ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b c han hc0 hcop heq
    have ha0 : a ≠ 0 := by
      intro h; subst h; rw [zero_mul] at heq
      have : natNorm (c ^ 3) = 0 := by rw [← heq, natNorm_zero]
      rw [pow_three, natNorm_mul, natNorm_mul] at this
      have hc_n0 : natNorm c ≠ 0 := fun h0 => hc0 ((natNorm_eq_zero_iff c).mp h0)
      rcases Nat.mul_eq_zero.mp this with h1 | h2
      · rcases Nat.mul_eq_zero.mp h1 with h3 | h4 <;> exact hc_n0 (by assumption)
      · exact hc_n0 h2
    have han_pos : 0 < natNorm a := Nat.pos_of_ne_zero (fun h0 => ha0 ((natNorm_eq_zero_iff a).mp h0))
    by_cases ha1 : n = 1
    · refine ⟨a, 1, (isUnit_iff_natNorm_eq_one a).mpr (by omega), ?_⟩
      rw [pow_three, one_mul, one_mul, mul_one]
    · have hgt1 : 1 < n := by omega
      rcases zphi_exists_irred_factor n a han hgt1 with ⟨p, hp, hpa⟩
      have hp0 : p ≠ 0 := by
        intro h; subst h; have := hp.1; rw [natNorm_zero] at this; omega
      have hpc3 : Dvd p (c ^ 3) := dvd_trans hpa ⟨b, heq.symm⟩
      have hpc : Dvd p c := by
        rw [pow_three] at hpc3
        rcases zphi_irred_dvd_mul hp hpc3 with h2 | h1
        · rcases zphi_irred_dvd_mul hp h2 with h1' | h1' <;> exact h1'
        · exact h1
      rcases hpc with ⟨c', hc'⟩
      have hp3_ab : Dvd (p ^ 3) (a * b) := ⟨c' ^ 3, by rw [heq, hc', mul_pow]⟩
      have hp_ndvd_b : ¬ Dvd p b := by
        intro hpb
        have hpu : IsUnit p := hcop p hpa hpb
        have h1 := (isUnit_iff_natNorm_eq_one p).mp hpu
        have := hp.1; omega
      have hp3_cop_b : Coprime (p ^ 3) b :=
        zphi_coprime_cube_left (zphi_coprime_of_irred_not_dvd hp hp_ndvd_b)
      have hp3_a : Dvd (p ^ 3) a := by
        rw [mul_comm] at hp3_ab
        exact zphi_euclid_lemma hp3_cop_b hp3_ab
      rcases hp3_a with ⟨a', ha'⟩
      have hc'0 : c' ≠ 0 := by
        intro h0; subst h0; rw [mul_zero] at hc'; exact hc0 hc'
      have heq' : a' * b = c' ^ 3 := by
        have hp3_ne0 : p ^ 3 ≠ 0 := by
          rw [pow_three]
          intro h0
          rcases (mul_eq_zero_iff _ _).mp h0 with h2 | h1
          · rcases (mul_eq_zero_iff _ _).mp h2 with h | h <;> exact hp0 h
          · exact hp0 h1
        apply mul_left_cancel hp3_ne0
        calc p ^ 3 * (a' * b) = (p ^ 3 * a') * b := (mul_assoc _ _ _).symm
          _ = a * b := by rw [← ha']
          _ = c ^ 3 := heq
          _ = (p * c') ^ 3 := by rw [hc']
          _ = p ^ 3 * c' ^ 3 := mul_pow p c' 3
      have ha'_cop : Coprime a' b := zphi_coprime_of_dvd_left ⟨p ^ 3, by rw [ha', mul_comm]⟩ hcop
      have ha'_lt : natNorm a' < n := by
        have hnm : natNorm a = natNorm (p ^ 3) * natNorm a' := by rw [ha', natNorm_mul]
        have hp3_gt1 : 1 < natNorm (p ^ 3) := by
          rw [pow_three, natNorm_mul, natNorm_mul]
          have := hp.1
          have h2 : 2 * 2 ≤ natNorm p * natNorm p := Nat.mul_le_mul (by omega) (by omega)
          have h3 : 4 * 2 ≤ (natNorm p * natNorm p) * natNorm p := Nat.mul_le_mul h2 (by omega)
          omega
        have ha'_pos : 0 < natNorm a' := by
          by_cases h0 : natNorm a' = 0
          · rw [h0, Nat.mul_zero] at hnm; omega
          · omega
        have := Nat.mul_le_mul_right (natNorm a') (by omega : 2 ≤ natNorm (p ^ 3))
        omega
      rcases ih (natNorm a') ha'_lt a' b c' rfl hc'0 ha'_cop heq' with ⟨u, α, hu, ha'_eq⟩
      refine ⟨u, p * α, hu, ?_⟩
      rw [ha', ha'_eq, mul_pow]
      rw [← mul_assoc, mul_comm (p ^ 3) u, mul_assoc]

/-! ### 4. Complete Unit Descent Modulo Cubes in `Z[φ]` -/

theorem phi_mul_inv : phi * phiInv = 1 := by ext <;> decide
theorem phiInv_mul : phiInv * phi = 1 := by ext <;> decide

theorem unit_step_phi_mod_cubes {ε0 c : ZPhi} (hε : ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) :
    ∃ ε1 c1 : ZPhi, (ε1 = 1 ∨ ε1 = phi ∨ ε1 = phiInv) ∧ (ε0 * c ^ 3) * phi = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * phi = (ε0 * phi) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) phi, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨phi, c, Or.inr (Or.inl rfl), by rw [one_mul]⟩
  · refine ⟨phiInv, phi * c, Or.inr (Or.inr rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1
  · exact ⟨1, c, Or.inl rfl, by rw [phiInv_mul]⟩

theorem unit_step_phiInv_mod_cubes {ε0 c : ZPhi} (hε : ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) :
    ∃ ε1 c1 : ZPhi, (ε1 = 1 ∨ ε1 = phi ∨ ε1 = phiInv) ∧ (ε0 * c ^ 3) * phiInv = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * phiInv = (ε0 * phiInv) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) phiInv, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨phiInv, c, Or.inr (Or.inr rfl), by rw [one_mul]⟩
  · exact ⟨1, c, Or.inl rfl, by rw [phi_mul_inv]⟩
  · refine ⟨phi, phiInv * c, Or.inr (Or.inl rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1

theorem unit_neg_mod_cubes {ε0 c : ZPhi} (hε : ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) :
    ∃ ε1 c1 : ZPhi, (ε1 = 1 ∨ ε1 = phi ∨ ε1 = phiInv) ∧ neg (ε0 * c ^ 3) = ε1 * c1 ^ 3 := by
  refine ⟨ε0, neg c, hε, ?_⟩
  have hneg3 : (neg c) ^ 3 = neg (c ^ 3) := by
    rw [pow_three, pow_three]; zphi_ring
  rw [hneg3]; zphi_ring

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- **Complete Unit Descent Modulo Cubes in `Z[φ]`**:
    every unit `u` of `Z[φ]` can be written as `u = ε_0 * c^3` with `ε_0 ∈ {1, φ, φ⁻¹}`. -/
theorem zphi_unit_mod_cubes_aux : ∀ (n : Nat) (u : ZPhi), Int.natAbs u.a + Int.natAbs u.b = n →
    IsUnit u → ∃ ε0 c : ZPhi, (ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) ∧ u = ε0 * c ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hsz hu
    have hn1 : norm u = 1 ∨ norm u = -1 := by
      have : Int.natAbs (norm u) = 1 := (isUnit_iff_natNorm_eq_one u).mp hu
      omega
    have hnorm_eq : u.a * u.a + u.a * u.b - u.b * u.b = 1 ∨
                    u.a * u.a + u.a * u.b - u.b * u.b = -1 := hn1
    by_cases hb0 : u.b = 0
    · have ha1 : u.a = 1 ∨ u.a = -1 := by
        rw [hb0] at hnorm_eq
        have hsq : u.a * u.a = 1 := by
          have : 0 ≤ u.a * u.a := int_sq_nonneg u.a
          omega
        have : Int.natAbs u.a * Int.natAbs u.a = 1 := by
          have h1 : (u.a * u.a).natAbs = u.a.natAbs * u.a.natAbs := Int.natAbs_mul u.a u.a
          rw [hsq] at h1; exact h1.symm
        have := Nat.eq_one_of_mul_eq_one_right this
        omega
      rcases ha1 with ha | ha
      · exact ⟨1, 1, Or.inl rfl, by ext; exact ha; exact hb0⟩
      · refine ⟨1, neg 1, Or.inl rfl, ?_⟩
        ext
        · rw [ha]; decide
        · rw [hb0]; decide
    · by_cases hb_pos : 0 < u.b
      · by_cases ha0 : u.a = 0
        · have hb1 : u.b = 1 := by
            rw [ha0] at hnorm_eq
            have hsq : u.b * u.b = 1 := by
              have : 0 ≤ u.b * u.b := int_sq_nonneg u.b
              omega
            have : Int.natAbs u.b * Int.natAbs u.b = 1 := by
              have h1 : (u.b * u.b).natAbs = u.b.natAbs * u.b.natAbs := Int.natAbs_mul u.b u.b
              rw [hsq] at h1; exact h1.symm
            have := Nat.eq_one_of_mul_eq_one_right this
            omega
          exact ⟨phi, 1, Or.inr (Or.inl rfl), by ext; exact ha0; exact hb1⟩
        · by_cases ha_pos : 0 < u.a
          · by_cases hge : u.b ≤ u.a
            · -- u.a ≥ u.b > 0 forces u.a = 1, u.b = 1, i.e. u = φ^2 = φ⁻¹ * φ^3
              have h11 : u.a = 1 ∧ u.b = 1 := by
                have hsq : u.b * u.b ≤ u.a * u.a := Int.mul_le_mul hge hge (by omega) (by omega)
                have hab : u.b * u.b ≤ u.a * u.b := Int.mul_le_mul_of_nonneg_right hge (by omega)
                have hbb : 1 ≤ u.b * u.b := by
                  have := Int.mul_le_mul (by omega : (1 : Int) ≤ u.b) (by omega : (1 : Int) ≤ u.b) (by decide) (by omega)
                  omega
                have hbb1 : u.b * u.b = 1 := by omega
                have hb1 : u.b = 1 := by
                  have h1 : (u.b * u.b).natAbs = u.b.natAbs * u.b.natAbs := Int.natAbs_mul u.b u.b
                  rw [hbb1] at h1
                  have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
                rw [hb1] at hnorm_eq
                have haa1 : u.a * u.a + u.a = 2 := by
                  have : 0 ≤ u.a * u.a := int_sq_nonneg u.a; omega
                have : u.a = 1 := by
                  by_cases h2 : 2 ≤ u.a
                  · have := Int.mul_le_mul h2 h2 (by decide) (by omega); omega
                  · omega
                exact ⟨this, hb1⟩
              refine ⟨phiInv, phi, Or.inr (Or.inr rfl), ?_⟩
              ext
              · rw [h11.1]; decide
              · rw [h11.2]; decide
            · -- 0 < u.a < u.b: u' = u * φ⁻¹ = (u.b - u.a) + u.a * φ strictly shrinks |a| + |b|
              let u' := u * phiInv
              have hu'_a : u'.a = u.b - u.a := by show u.a * (-1) + u.b * 1 = u.b - u.a; grind
              have hu'_b : u'.b = u.a := by show u.a * 1 + u.b * (-1) + u.b * 1 = u.a; grind
              have hlt : Int.natAbs u'.a + Int.natAbs u'.b < n := by rw [hu'_a, hu'_b]; omega
              have hu'_unit : IsUnit u' := isUnit_mul hu ⟨phi, phiInv_mul⟩
              rcases ih (Int.natAbs u'.a + Int.natAbs u'.b) hlt u' rfl hu'_unit with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_phi_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (phiInv * phi) := by rw [phiInv_mul]
                _ = u' * phi := (mul_assoc u phiInv phi).symm
                _ = (ε0 * c ^ 3) * phi := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
          · -- u.a < 0, u.b > 0
            have ha_neg : u.a < 0 := by omega
            by_cases hle : -u.a ≤ u.b
            · -- 0 < -u.a ≤ u.b forces u.a = -1, u.b = 1, i.e. u = φ⁻¹
              have h11 : u.a = -1 ∧ u.b = 1 := by
                let c := -u.a
                have hc_pos : 0 < c := by omega
                have hcb : c ≤ u.b := hle
                have hnorm_c : c * c - c * u.b - u.b * u.b = 1 ∨ c * c - c * u.b - u.b * u.b = -1 := by
                  have : u.a * u.a + u.a * u.b - u.b * u.b = c * c - c * u.b - u.b * u.b := by
                    dsimp only [c]; grind
                  rwa [← this]
                have hcc : c * c ≤ c * u.b := Int.mul_le_mul_of_nonneg_left hcb (by omega)
                have hbb : 1 ≤ u.b * u.b := by
                  have := Int.mul_le_mul (by omega : (1 : Int) ≤ u.b) (by omega : (1 : Int) ≤ u.b) (by decide) (by omega)
                  omega
                have hbb1 : u.b * u.b = 1 := by omega
                have hb1 : u.b = 1 := by
                  have h1 : (u.b * u.b).natAbs = u.b.natAbs * u.b.natAbs := Int.natAbs_mul u.b u.b
                  rw [hbb1] at h1
                  have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
                exact ⟨by omega, hb1⟩
              exact ⟨phiInv, 1, Or.inr (Or.inr rfl), by ext; exact h11.1; exact h11.2⟩
            · -- u.b < -u.a: u' = u * φ = u.b + (u.a + u.b) * φ strictly shrinks |a| + |b|
              let u' := u * phi
              have hu'_a : u'.a = u.b := by show u.a * 0 + u.b * 1 = u.b; grind
              have hu'_b : u'.b = u.a + u.b := by show u.a * 1 + u.b * 0 + u.b * 1 = u.a + u.b; grind
              have hlt : Int.natAbs u'.a + Int.natAbs u'.b < n := by rw [hu'_a, hu'_b]; omega
              have hu'_unit : IsUnit u' := isUnit_mul hu ⟨phiInv, phi_mul_inv⟩
              rcases ih (Int.natAbs u'.a + Int.natAbs u'.b) hlt u' rfl hu'_unit with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_phiInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (phi * phiInv) := by rw [phi_mul_inv]
                _ = u' * phiInv := (mul_assoc u phi phiInv).symm
                _ = (ε0 * c ^ 3) * phiInv := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
      · -- u.b < 0: negate u, reducing to u.b > 0 with same size (handled directly by one more step)
        let v := neg u
        have hv_b : 0 < v.b := by show 0 < -u.b; omega
        have hv_unit : IsUnit v := by
          rw [isUnit_iff_natNorm_eq_one] at hu ⊢
          have : norm v = norm u := by unfold norm v neg; grind
          unfold natNorm; rw [this]; exact hu
        have hv_norm : v.a * v.a + v.a * v.b - v.b * v.b = 1 ∨
                       v.a * v.a + v.a * v.b - v.b * v.b = -1 := by
          have : norm v = norm u := by unfold norm v neg; grind
          change norm v = 1 ∨ norm v = -1
          rw [this]; exact hn1
        have hv_sz : Int.natAbs v.a + Int.natAbs v.b = n := by
          show Int.natAbs (-u.a) + Int.natAbs (-u.b) = n
          rw [Int.natAbs_neg, Int.natAbs_neg]; exact hsz
        -- Solve for v (which has v.b > 0) then negate back via unit_neg_mod_cubes
        have hv_res : ∃ ε0 c : ZPhi, (ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) ∧ v = ε0 * c ^ 3 := by
          by_cases ha0 : v.a = 0
          · have hb1 : v.b = 1 := by
              rw [ha0] at hv_norm
              have hsq : v.b * v.b = 1 := by have := int_sq_nonneg v.b; omega
              have h1 : (v.b * v.b).natAbs = v.b.natAbs * v.b.natAbs := Int.natAbs_mul v.b v.b
              rw [hsq] at h1; have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
            exact ⟨phi, 1, Or.inr (Or.inl rfl), by ext; exact ha0; exact hb1⟩
          · by_cases ha_pos : 0 < v.a
            · by_cases hge : v.b ≤ v.a
              · have h11 : v.a = 1 ∧ v.b = 1 := by
                  have hsq : v.b * v.b ≤ v.a * v.a := Int.mul_le_mul hge hge (by omega) (by omega)
                  have hab : v.b * v.b ≤ v.a * v.b := Int.mul_le_mul_of_nonneg_right hge (by omega)
                  have hbb : 1 ≤ v.b * v.b := by
                    have := Int.mul_le_mul (by omega : (1 : Int) ≤ v.b) (by omega : (1 : Int) ≤ v.b) (by decide) (by omega)
                    omega
                  have hbb1 : v.b * v.b = 1 := by omega
                  have hb1 : v.b = 1 := by
                    have h1 : (v.b * v.b).natAbs = v.b.natAbs * v.b.natAbs := Int.natAbs_mul v.b v.b
                    rw [hbb1] at h1; have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
                  rw [hb1] at hv_norm
                  have : v.a = 1 := by
                    by_cases h2 : 2 ≤ v.a
                    · have := Int.mul_le_mul h2 h2 (by decide) (by omega); omega
                    · omega
                  exact ⟨this, hb1⟩
                refine ⟨phiInv, phi, Or.inr (Or.inr rfl), ?_⟩
                ext
                · rw [h11.1]; decide
                · rw [h11.2]; decide
              · let v' := v * phiInv
                have hv'_a : v'.a = v.b - v.a := by show v.a * (-1) + v.b * 1 = v.b - v.a; grind
                have hv'_b : v'.b = v.a := by show v.a * 1 + v.b * (-1) + v.b * 1 = v.a; grind
                have hlt : Int.natAbs v'.a + Int.natAbs v'.b < n := by rw [hv'_a, hv'_b]; omega
                rcases ih (Int.natAbs v'.a + Int.natAbs v'.b) hlt v' rfl
                  (isUnit_mul hv_unit ⟨phi, phiInv_mul⟩) with ⟨ε0, c, hε, hv'_eq⟩
                rcases unit_step_phi_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
                refine ⟨ε1, c1, hε1, ?_⟩
                calc v = v * 1 := (mul_one v).symm
                  _ = v * (phiInv * phi) := by rw [phiInv_mul]
                  _ = v' * phi := (mul_assoc v phiInv phi).symm
                  _ = (ε0 * c ^ 3) * phi := by rw [hv'_eq]
                  _ = ε1 * c1 ^ 3 := hstep
            · have ha_neg : v.a < 0 := by omega
              by_cases hle : -v.a ≤ v.b
              · have h11 : v.a = -1 ∧ v.b = 1 := by
                  let c := -v.a
                  have hnorm_c : c * c - c * v.b - v.b * v.b = 1 ∨ c * c - c * v.b - v.b * v.b = -1 := by
                    have : v.a * v.a + v.a * v.b - v.b * v.b = c * c - c * v.b - v.b * v.b := by
                      dsimp only [c]; grind
                    rwa [← this]
                  have hcc : c * c ≤ c * v.b := Int.mul_le_mul_of_nonneg_left hle (by omega)
                  have hbb : 1 ≤ v.b * v.b := by
                    have := Int.mul_le_mul (by omega : (1 : Int) ≤ v.b) (by omega : (1 : Int) ≤ v.b) (by decide) (by omega)
                    omega
                  have hbb1 : v.b * v.b = 1 := by omega
                  have hb1 : v.b = 1 := by
                    have h1 : (v.b * v.b).natAbs = v.b.natAbs * v.b.natAbs := Int.natAbs_mul v.b v.b
                    rw [hbb1] at h1; have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
                  exact ⟨by omega, hb1⟩
                exact ⟨phiInv, 1, Or.inr (Or.inr rfl), by ext; exact h11.1; exact h11.2⟩
              · let v' := v * phi
                have hv'_a : v'.a = v.b := by show v.a * 0 + v.b * 1 = v.b; grind
                have hv'_b : v'.b = v.a + v.b := by show v.a * 1 + v.b * 0 + v.b * 1 = v.a + v.b; grind
                have hlt : Int.natAbs v'.a + Int.natAbs v'.b < n := by rw [hv'_a, hv'_b]; omega
                rcases ih (Int.natAbs v'.a + Int.natAbs v'.b) hlt v' rfl
                  (isUnit_mul hv_unit ⟨phiInv, phi_mul_inv⟩) with ⟨ε0, c, hε, hv'_eq⟩
                rcases unit_step_phiInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
                refine ⟨ε1, c1, hε1, ?_⟩
                calc v = v * 1 := (mul_one v).symm
                  _ = v * (phi * phiInv) := by rw [phi_mul_inv]
                  _ = v' * phiInv := (mul_assoc v phi phiInv).symm
                  _ = (ε0 * c ^ 3) * phiInv := by rw [hv'_eq]
                  _ = ε1 * c1 ^ 3 := hstep
        rcases hv_res with ⟨ε0, c, hε, hv_eq⟩
        rcases unit_neg_mod_cubes hε with ⟨ε1, c1, hε1, hneg⟩
        refine ⟨ε1, c1, hε1, ?_⟩
        have hu_neg : u = neg v := by ext <;> show _ = -(-_) <;> omega
        rw [hu_neg, hv_eq, hneg]

theorem zphi_unit_mod_cubes (u : ZPhi) (hu : IsUnit u) :
    ∃ ε0 c : ZPhi, (ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) ∧ u = ε0 * c ^ 3 :=
  zphi_unit_mod_cubes_aux (Int.natAbs u.a + Int.natAbs u.b) u rfl hu

/-! ### 5. Exact Reduction of `W_5(y) = v^3` (Even `y`, `5 ∤ y`) to the Cubic Thue Equation -/

/-- When `5 ∤ y`, the element `α = (4 y^2 - 2) - φ` is coprime to its conjugate `conj α`. -/
theorem coprime_W5_factor {y : Int} (hnd5 : ¬ (5 : Int) ∣ y) :
    Coprime ⟨4 * y * y - 2, -1⟩ (conj ⟨4 * y * y - 2, -1⟩) := by
  let α : ZPhi := ⟨4 * y * y - 2, -1⟩
  intro d hd1 hd2
  -- conj α - α = ⟨-1, 2⟩, whose natNorm is 5
  have hd_diff : Dvd d ⟨-1, 2⟩ := by
    have heq : conj α - α = ⟨-1, 2⟩ := by zphi_ring
    rw [← heq]
    exact dvd_sub hd2 hd1
  have hdvd5 : natNorm d ∣ 5 := by
    have h := natNorm_dvd_of_dvd hd_diff
    have hn5 : natNorm ⟨-1, 2⟩ = 5 := by decide
    rwa [hn5] at h
  have hnorm_α : norm α = 16 * y ^ 4 - 20 * y ^ 2 + 5 := by
    unfold α norm; simp [Int.pow_succ, Int.pow_zero]; grind
  have hdvd_W5 : natNorm d ∣ (16 * y ^ 4 - 20 * y ^ 2 + 5).natAbs := by
    have h := natNorm_dvd_of_dvd hd1
    unfold natNorm at h; rw [hnorm_α] at h; exact h
  have hd_eq1 : natNorm d = 1 := by
    have hle := Nat.le_of_dvd (by decide) hdvd5
    have hpos : 0 < natNorm d := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0] at hdvd5; rcases hdvd5 with ⟨k, hk⟩; simp at hk)
    have hcases : natNorm d = 1 ∨ natNorm d = 2 ∨ natNorm d = 3 ∨ natNorm d = 4 ∨ natNorm d = 5 := by omega
    rcases hcases with h1 | h2 | h3 | h4 | h5
    · exact h1
    · rw [h2] at hdvd5; exact absurd hdvd5 (by decide)
    · rw [h3] at hdvd5; exact absurd hdvd5 (by decide)
    · rw [h4] at hdvd5; exact absurd hdvd5 (by decide)
    · exfalso
      rw [h5] at hdvd_W5
      have h5_W5 : (5 : Int) ∣ (16 * y ^ 4 - 20 * y ^ 2 + 5) := Int.ofNat_dvd_left.mpr hdvd_W5
      have h5_y4 : (5 : Int) ∣ (16 * y ^ 4) := by
        rcases h5_W5 with ⟨k, hk⟩
        refine ⟨k + 4 * y ^ 2 - 1, ?_⟩; grind
      -- 5 ∣ 16 y^4 ⇒ 5 ∣ y
      let q := y / 5; let r := y % 5
      have hq : y = 5 * q + r := by have := Int.emod_add_mul_ediv y 5; omega
      have hr : 0 ≤ r ∧ r < 5 := ⟨Int.emod_nonneg y (by decide), Int.emod_lt_of_pos y (by decide)⟩
      have hmod0 : (16 * (r * r * r * r)) % 5 = 0 := by
        rcases h5_y4 with ⟨m, hm⟩
        have h1 : (16 * y ^ 4) % 5 = 0 := by rw [hm]; exact Int.mul_emod_right 5 m
        have hy4 : y ^ 4 = y * y * y * y := by simp [Int.pow_succ, Int.pow_zero]
        rw [hy4, hq] at h1
        have hexp : 16 * ((5 * q + r) * (5 * q + r) * (5 * q + r) * (5 * q + r)) =
                    5 * (16 * (125 * q * q * q * q + 100 * q * q * q * r + 30 * q * q * r * r + 4 * q * r * r * r)) +
                    16 * (r * r * r * r) := by grind
        rw [hexp, Int.mul_add_emod_self_left] at h1; exact h1
      have hr0 : r = 0 := by
        have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rcases this with h | h | h | h | h <;> rw [h] at hmod0 <;> omega
      exact hnd5 ⟨q, by omega⟩
  exact (isUnit_iff_natNorm_eq_one d).mpr hd_eq1

/-- Helper: `3 * A^2 * B + 3 * A * B^2 + 2 * B^3` is always even. -/
private theorem cube_b_coord_even (A B : Int) :
    (3 * A * A * B + 3 * A * B * B + 2 * B * B * B) % 2 = 0 := by
  have h1 : A % 2 = 0 ∨ A % 2 = 1 := by omega
  have h2 : B % 2 = 0 ∨ B % 2 = 1 := by omega
  let qA := A / 2; let rA := A % 2
  let qB := B / 2; let rB := B % 2
  have hA : A = 2 * qA + rA := by have := Int.emod_add_mul_ediv A 2; omega
  have hB : B = 2 * qB + rB := by have := Int.emod_add_mul_ediv B 2; omega
  have hmod : (3 * A * A * B + 3 * A * B * B + 2 * B * B * B) % 2 =
              (3 * rA * rA * rB + 3 * rA * rB * rB + 2 * rB * rB * rB) % 2 := by
    have : 3 * A * A * B + 3 * A * B * B + 2 * B * B * B =
           2 * (12 * qA * qA * qB + 6 * qA * qA * rB + 12 * qA * rA * qB + 6 * qA * rA * rB +
                3 * rA * rA * qB + 12 * qA * qB * qB + 12 * qA * qB * rB + 3 * qA * rB * rB +
                6 * rA * qB * qB + 6 * rA * qB * rB + 8 * qB * qB * qB + 12 * qB * qB * rB + 6 * qB * rB * rB) +
           (3 * rA * rA * rB + 3 * rA * rB * rB + 2 * rB * rB * rB) := by rw [hA, hB]; grind
    rw [this, Int.mul_add_emod_self_left]
  rw [hmod]
  rcases h1 with ha | ha <;> rcases h2 with hb | hb <;>
    (show (3 * rA * rA * rB + 3 * rA * rB * rB + 2 * rB * rB * rB) % 2 = 0;
     dsimp only [rA, rB]; rw [ha, hb]; decide)

/-- **Main Theorem (`W_5(y) = v^3` Exact Cubic Thue Reduction)**:
    for EVERY even integer `y` with `5 ∤ y`, if `16 y^4 - 20 y^2 + 5 = v^3`,
    then `ε_0 = 1` and `ε_0 = φ⁻¹` are unconditionally impossible by parity,
    forcing `ε_0 = φ` and integers `A, B` satisfying the cubic Thue equation
      `A^3 + 3 A^2 B + 6 A B^2 + 3 B^3 = -1`
    together with `4 y^2 - 2 = 3 A^2 B + 3 A B^2 + 2 B^3`. -/
theorem W5_cube_implies_thue {y v : Int} (hnd5 : ¬ (5 : Int) ∣ y)
    (heq : 16 * y ^ 4 - 20 * y ^ 2 + 5 = v ^ 3) :
    ∃ A B : Int,
      A ^ 3 + 3 * A ^ 2 * B + 6 * A * B ^ 2 + 3 * B ^ 3 = -1 ∧
      4 * y ^ 2 - 2 = 3 * A ^ 2 * B + 3 * A * B ^ 2 + 2 * B ^ 3 := by
  let α : ZPhi := ⟨4 * y * y - 2, -1⟩
  have hprod : α * conj α = (ofInt v) ^ 3 := by
    rw [mul_conj, ofInt_pow]
    congr 1
    have hn : norm α = 16 * y ^ 4 - 20 * y ^ 2 + 5 := by
      unfold α norm; simp [Int.pow_succ, Int.pow_zero]; grind
    rw [hn, heq]
  have hv_ne0 : ofInt v ≠ 0 := by
    intro h0
    have hv0 : v = 0 := congrArg ZPhi.a h0
    rw [hv0] at heq
    have hodd : (16 * y ^ 4 - 20 * y ^ 2 + 5) % 2 = 1 := by
      have : 16 * y ^ 4 - 20 * y ^ 2 + 5 = 2 * (8 * y ^ 4 - 10 * y ^ 2 + 2) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; decide
    rw [heq] at hodd; simp at hodd
  have hcop : Coprime α (conj α) := coprime_W5_factor hnd5
  rcases zphi_coprime_mul_eq_cube (natNorm α) α (conj α) (ofInt v) rfl hv_ne0 hcop hprod with
    ⟨u, γ, hu, hα_eq⟩
  rcases zphi_unit_mod_cubes u hu with ⟨ε0, c, hε0, hu_eq⟩
  let δ : ZPhi := c * γ
  have hmain : α = ε0 * δ ^ 3 := by
    rw [hα_eq, hu_eq, mul_assoc, ← mul_pow]
  let A : Int := δ.a
  let B : Int := δ.b
  have hcube_a : (δ ^ 3).a = A * A * A + 3 * A * B * B + B * B * B := by
    rw [pow_three]
    dsimp only [A, B, HMul.hMul, Mul.mul, mul]; grind
  have hcube_b : (δ ^ 3).b = 3 * A * A * B + 3 * A * B * B + 2 * B * B * B := by
    rw [pow_three]
    dsimp only [A, B, HMul.hMul, Mul.mul, mul]; grind
  have hb_even : (δ ^ 3).b % 2 = 0 := by rw [hcube_b]; exact cube_b_coord_even A B
  rcases hε0 with rfl | rfl | rfl
  · -- Case ε0 = 1: b-coord gives -1 = (δ^3).b, impossible since (δ^3).b is even!
    exfalso
    rw [one_mul] at hmain
    have hb_eq : (-1 : Int) = (δ ^ 3).b := congrArg ZPhi.b hmain
    rw [← hb_eq] at hb_even
    omega
  · -- Case ε0 = φ: yields the exact cubic Thue equation!
    have ha_eq : 4 * y * y - 2 = (δ ^ 3).b := by
      have h0 : 4 * y * y - 2 = (phi * δ ^ 3).a := congrArg ZPhi.a hmain
      have h1 : (phi * δ ^ 3).a = (δ ^ 3).b := by show 0 * (δ ^ 3).a + 1 * (δ ^ 3).b = (δ ^ 3).b; grind
      exact h0.trans h1
    have hb_eq : (-1 : Int) = (δ ^ 3).a + (δ ^ 3).b := by
      have h0 : (-1 : Int) = (phi * δ ^ 3).b := congrArg ZPhi.b hmain
      have h1 : (phi * δ ^ 3).b = (δ ^ 3).a + (δ ^ 3).b := by
        show 0 * (δ ^ 3).b + 1 * (δ ^ 3).a + 1 * (δ ^ 3).b = (δ ^ 3).a + (δ ^ 3).b; grind
      exact h0.trans h1
    rw [hcube_a, hcube_b] at hb_eq
    rw [hcube_b] at ha_eq
    refine ⟨A, B, ?_, ?_⟩
    · simp [Int.pow_succ, Int.pow_zero]; grind
    · simp [Int.pow_succ, Int.pow_zero]; grind
  · -- Case ε0 = φ⁻¹: a-coord gives 4 y^2 - 2 = (δ^3).b - (δ^3).a, b-coord gives -1 = (δ^3).a
    -- Since (δ^3).b is even and (δ^3).a = -1 is odd, RHS is odd while 4 y^2 - 2 is even!
    exfalso
    have ha_eq : 4 * y * y - 2 = (δ ^ 3).b - (δ ^ 3).a := by
      have h0 : 4 * y * y - 2 = (phiInv * δ ^ 3).a := congrArg ZPhi.a hmain
      have h1 : (phiInv * δ ^ 3).a = (δ ^ 3).b - (δ ^ 3).a := by
        show (-1) * (δ ^ 3).a + 1 * (δ ^ 3).b = (δ ^ 3).b - (δ ^ 3).a; grind
      exact h0.trans h1
    have hb_eq : (-1 : Int) = (δ ^ 3).a := by
      have h0 : (-1 : Int) = (phiInv * δ ^ 3).b := congrArg ZPhi.b hmain
      have h1 : (phiInv * δ ^ 3).b = (δ ^ 3).a := by
        show (-1) * (δ ^ 3).b + 1 * (δ ^ 3).a + 1 * (δ ^ 3).b = (δ ^ 3).a; grind
      exact h0.trans h1
    rw [← hb_eq] at ha_eq
    have hlhs_even : (4 * y * y - 2) % 2 = 0 := by
      have : 4 * y * y - 2 = 2 * (2 * y * y - 1) := by grind
      rw [this]; exact Int.mul_emod_right 2 _
    rw [ha_eq] at hlhs_even
    omega

end ZPhi

#print axioms ZPhi.zphi_euclid_div
#print axioms ZPhi.zphi_coprime_mul_eq_cube
#print axioms ZPhi.zphi_unit_mod_cubes
#print axioms ZPhi.W5_cube_implies_thue

end ZPhiW5CubicReduction


/-! ============================================================================
    Source part: W5CubicThueComplete.lean
    ============================================================================ -/


/-
  W5CubicThueComplete.lean
  ------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Complete, unconditional solution of the cubic Thue equation from Entry 035:
    `A^3 + 3 A^2 B + 6 A B^2 + 3 B^3 = -1`
  via:
  1. Pure-integer fundamental-unit descent in the negative-discriminant cubic ring
     `Z[θ]` (`θ^3 + 3θ - 1 = 0`, discriminant `-135`), using exact integer Cholesky
     sum-of-squares certificates for the positive-definite quadratic form `Q_Z(a, b, c)`
     at `t_0 = 8/25` (zero Real analysis needed!);
  2. Elementary positivity induction ruling out all negative powers `θ^(-n)` (`n ≥ 1`);
  3. Skolem's 3-adic method on `θ^(3k+r) = θ^r (1 - 3θ)^k` via exact 3-adic valuations
     of binomial coefficients `C(k, j) * 3^j`, proving `c_2(θ^n) = 0 ↔ n ∈ {0, 1, 3}`.

  Combined with Entry 035 (`ZPhiW5CubicReduction.W5_cube_implies_thue`), this
  unconditionally proves that for EVERY integer `y` with `5 ∤ y`:
    `W_5(y) = 16 y^4 - 20 y^2 + 5 = v^3  ↔  y = ±1` (and `v = 1`),
  and in particular `W_5(y)` is NEVER a cube for any even integer `y` with `5 ∤ y`!

  Main theorems (all verified over standard axioms [propext, Classical.choice, Quot.sound]):
  1. `ztheta_unit_is_pow`: every `v ∈ Z[θ]` with `norm v = 1` is `θ^n` or `(θ⁻¹)^(n+1)`.
  2. `thetaInv_pow_c_pos`: `(θ⁻¹)^(n+1)` has strictly positive `θ^2`-coordinate.
  3. `theta_pow_c_eq_zero_iff`: `(θ^n).c = 0 ↔ n = 0 ∨ n = 1 ∨ n = 3`.
  4. `thue_W5_all_solutions`:
     `A^3 + 3 A^2 B + 6 A B^2 + 3 B^3 = -1 ↔ (A, B) ∈ {(-1, 0), (-1, 1), (2, -3)}`.
  5. `W5_thue_implies_y_pm_one` & `W5_thue_no_even_y`:
     the coupled system from Entry 035 forces `y = 1 ∨ y = -1`, ruling out all even `y`.
-/

namespace W5CubicThueComplete

/-! ### 1. Cubic Ring `Z[θ]` (`θ^3 = 1 - 3θ`) -/

@[ext]
structure ZTheta where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr

namespace ZTheta

def zero : ZTheta := ⟨0, 0, 0⟩
def one  : ZTheta := ⟨1, 0, 0⟩
def theta : ZTheta := ⟨0, 1, 0⟩
def thetaInv : ZTheta := ⟨3, 0, 1⟩
def ofInt (n : Int) : ZTheta := ⟨n, 0, 0⟩
def add (x y : ZTheta) : ZTheta := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def sub (x y : ZTheta) : ZTheta := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
def scale (k : Int) (x : ZTheta) : ZTheta := ⟨k * x.a, k * x.b, k * x.c⟩

/-- Multiplication in `Z[θ]` using `θ^3 = 1 - 3θ` and `θ^4 = θ - 3θ^2`. -/
def mul (x y : ZTheta) : ZTheta :=
  ⟨x.a * y.a + x.b * y.c + x.c * y.b,
   x.a * y.b + x.b * y.a - 3 * (x.b * y.c + x.c * y.b) + x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - 3 * x.c * y.c⟩

def pow (x : ZTheta) : Nat → ZTheta
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- Norm in `Z[θ]`: determinant of multiplication by `a + bθ + cθ^2`. -/
def norm (x : ZTheta) : Int :=
  let a := x.a; let b := x.b; let c := x.c
  a * ((a - 3 * c) * (a - 3 * c) - (c - 3 * b) * b) -
  c * (b * (a - 3 * c) - (c - 3 * b) * c) +
  b * (b * b - (a - 3 * c) * c)

instance : Zero ZTheta := ⟨zero⟩
instance : One ZTheta := ⟨one⟩
instance : Add ZTheta := ⟨add⟩
instance : Sub ZTheta := ⟨sub⟩
instance : Mul ZTheta := ⟨mul⟩
instance : HPow ZTheta Nat ZTheta := ⟨pow⟩

local macro "zt_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    OfNat.ofNat, Zero.zero, One.one, mul, add, sub, zero, one, scale, ofInt, theta, thetaInv] <;> grind))

theorem mul_comm (x y : ZTheta) : x * y = y * x := by zt_ring
theorem mul_assoc (x y z : ZTheta) : (x * y) * z = x * (y * z) := by zt_ring
theorem one_mul (x : ZTheta) : (1 : ZTheta) * x = x := by zt_ring
theorem mul_one (x : ZTheta) : x * (1 : ZTheta) = x := by rw [mul_comm, one_mul]
theorem add_zero (x : ZTheta) : x + 0 = x := by zt_ring
theorem zero_add (x : ZTheta) : 0 + x = x := by zt_ring
theorem add_comm (x y : ZTheta) : x + y = y + x := by zt_ring
theorem add_assoc (x y z : ZTheta) : (x + y) + z = x + (y + z) := by zt_ring
theorem mul_add (x y z : ZTheta) : x * (y + z) = x * y + x * z := by zt_ring
theorem add_mul (x y z : ZTheta) : (x + y) * z = x * z + y * z := by zt_ring
theorem scale_mul_left (k : Int) (x y : ZTheta) : scale k x * y = scale k (x * y) := by zt_ring
theorem scale_mul_right (k : Int) (x y : ZTheta) : x * scale k y = scale k (x * y) := by zt_ring
theorem scale_add (k : Int) (x y : ZTheta) : scale k (x + y) = scale k x + scale k y := by zt_ring
theorem scale_scale (j k : Int) (x : ZTheta) : scale j (scale k x) = scale (j * k) x := by zt_ring
theorem scale_one (x : ZTheta) : scale 1 x = x := by zt_ring
theorem scale_zero (x : ZTheta) : scale 0 x = 0 := by zt_ring
theorem add_scale (j k : Int) (x : ZTheta) : scale j x + scale k x = scale (j + k) x := by zt_ring

theorem theta_mul_inv : theta * thetaInv = 1 := by ext <;> decide
theorem thetaInv_mul : thetaInv * theta = 1 := by ext <;> decide
theorem theta_cube : theta ^ 3 = ⟨1, -3, 0⟩ := by ext <;> decide

theorem pow_zero (x : ZTheta) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZTheta) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZTheta) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]

theorem pow_add (x : ZTheta) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by rw [Nat.add_zero, pow_zero, mul_one]
  | n + 1 => by rw [Nat.add_succ, pow_succ, pow_add x m n, pow_succ, mul_assoc]

theorem pow_mul (x : ZTheta) (m : Nat) : ∀ n : Nat, x ^ (m * n) = (x ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, pow_zero, pow_zero]
  | n + 1 => by rw [Nat.mul_succ, pow_add, pow_mul x m n, pow_succ]

theorem mul_theta_coords (v : ZTheta) : v * theta = ⟨v.c, v.a - 3 * v.c, v.b⟩ := by zt_ring
theorem mul_thetaInv_coords (v : ZTheta) : v * thetaInv = ⟨3 * v.a + v.b, v.c, v.a⟩ := by zt_ring

theorem norm_mul_theta (v : ZTheta) : norm (v * theta) = norm v := by
  rw [mul_theta_coords]; unfold norm; grind

theorem norm_mul_thetaInv (v : ZTheta) : norm (v * thetaInv) = norm v := by
  rw [mul_thetaInv_coords]; unfold norm; grind

/-! ### 2. Pure-Integer Fundamental Unit Descent in `Z[θ]` (Zero `Real` Needed!) -/

def Lz (a b c : Int) : Int := 625 * a + 200 * b + 64 * c
def Mz (a b c : Int) : Int := (625 * a - 100 * b - 1907 * c) ^ 2 + 1923 * (25 * b - 8 * c) ^ 2
def Qz (a b c : Int) : Int := Lz a b c ^ 2 + 2 * Mz a b c
def QzV (v : ZTheta) : Int := Qz v.a v.b v.c

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem int_pow2_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  have : x ^ 2 = x * x := by simp [Int.pow_succ, Int.pow_zero]
  rw [this]; exact int_sq_nonneg x

theorem Mz_nonneg (a b c : Int) : 0 ≤ Mz a b c := by
  unfold Mz
  have h1 := int_pow2_nonneg (625 * a - 100 * b - 1907 * c)
  have h2 := int_pow2_nonneg (25 * b - 8 * c)
  omega

theorem Qz_nonneg (a b c : Int) : 0 ≤ Qz a b c := by
  unfold Qz
  have h1 := int_pow2_nonneg (Lz a b c)
  have h2 := Mz_nonneg a b c
  omega

private theorem nonneg_of_pos_mul {K X : Int} (hK : 0 < K) (h : 0 ≤ K * X) : 0 ≤ X := by
  by_cases hX : 0 ≤ X
  · exact hX
  · exfalso
    have hpos : 0 < K * (-X) := Int.mul_pos hK (by omega)
    have hneg : K * (-X) = -(K * X) := by grind
    omega

private theorem quad_expand_sq (p q r a b c : Int) :
    (p * a + q * b + r * c) ^ 2 =
    (p * p) * a ^ 2 + (q * q) * b ^ 2 + (r * r) * c ^ 2 +
    (2 * p * q) * (a * b) + (2 * p * r) * (a * c) + (2 * q * r) * (b * c) := by
  simp [Int.pow_succ, Int.pow_zero]; grind

private theorem quad_sos_nonneg
    {A B C D E F K c1 c2 c3 p1 q1 r1 p2 q2 r2 : Int}
    (hK : 0 < K) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hA : K * A = c1 * (p1 * p1) + c2 * (p2 * p2))
    (hB : K * B = c1 * (q1 * q1) + c2 * (q2 * q2))
    (hC : K * C = c1 * (r1 * r1) + c2 * (r2 * r2) + c3)
    (hD : K * D = c1 * (2 * p1 * q1) + c2 * (2 * p2 * q2))
    (hE : K * E = c1 * (2 * p1 * r1) + c2 * (2 * p2 * r2))
    (hF : K * F = c1 * (2 * q1 * r1) + c2 * (2 * q2 * r2))
    (a b c : Int) :
    0 ≤ A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * (a * b) + E * (a * c) + F * (b * c) := by
  apply nonneg_of_pos_mul hK
  have h1 : 0 ≤ c1 * (p1 * a + q1 * b + r1 * c) ^ 2 := Int.mul_nonneg hc1 (int_pow2_nonneg _)
  have h2 : 0 ≤ c2 * (p2 * a + q2 * b + r2 * c) ^ 2 := Int.mul_nonneg hc2 (int_pow2_nonneg _)
  have h3 : 0 ≤ c3 * c ^ 2 := Int.mul_nonneg hc3 (int_pow2_nonneg _)
  have hid :
      K * (A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * (a * b) + E * (a * c) + F * (b * c)) =
      c1 * (p1 * a + q1 * b + r1 * c) ^ 2 + c2 * (p2 * a + q2 * b + r2 * c) ^ 2 + c3 * c ^ 2 := by
    rw [quad_expand_sq p1 q1 r1 a b c, quad_expand_sq p2 q2 r2 a b c]
    calc
      K * (A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * (a * b) + E * (a * c) + F * (b * c))
          = (K * A) * a ^ 2 + (K * B) * b ^ 2 + (K * C) * c ^ 2 +
            (K * D) * (a * b) + (K * E) * (a * c) + (K * F) * (b * c) := by grind
      _ = (c1 * (p1 * p1) + c2 * (p2 * p2)) * a ^ 2 +
          (c1 * (q1 * q1) + c2 * (q2 * q2)) * b ^ 2 +
          (c1 * (r1 * r1) + c2 * (r2 * r2) + c3) * c ^ 2 +
          (c1 * (2 * p1 * q1) + c2 * (2 * p2 * q2)) * (a * b) +
          (c1 * (2 * p1 * r1) + c2 * (2 * p2 * r2)) * (a * c) +
          (c1 * (2 * q1 * r1) + c2 * (2 * q2 * r2)) * (b * c) := by
        rw [hA, hB, hC, hD, hE, hF]
      _ = c1 * ((p1 * p1) * a ^ 2 + (q1 * q1) * b ^ 2 + (r1 * r1) * c ^ 2 +
                (2 * p1 * q1) * (a * b) + (2 * p1 * r1) * (a * c) + (2 * q1 * r1) * (b * c)) +
          c2 * ((p2 * p2) * a ^ 2 + (q2 * q2) * b ^ 2 + (r2 * r2) * c ^ 2 +
                (2 * p2 * q2) * (a * b) + (2 * p2 * r2) * (a * c) + (2 * q2 * r2) * (b * c)) +
          c3 * c ^ 2 := by grind
  rw [hid]; omega

/-- Exact integer Cholesky SOS certificate 1:
    `Qz(v * θ) ≥ Qz(v) → Lz^2 ≤ 6 * Mz`. -/
theorem F1_sos (a b c : Int) :
    0 ≤ 5 * (6 * Mz a b c - Lz a b c ^ 2) - 6 * (Qz c (a - 3 * c) b - Qz a b c) := by
  have hL :
      5 * (6 * Mz a b c - Lz a b c ^ 2) - 6 * (Qz c (a - 3 * c) b - Qz a b c) =
      2014375 * a ^ 2 + 5797522 * b ^ 2 + 17838628 * c ^ 2 +
      (-500000) * (a * b) + (-11342500) * (a * c) + (-1637000) * (b * c) := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  rw [hL]
  exact quad_sos_nonneg
    (K := 3223 * 1032522967) (c1 := 625 * 1032522967) (c2 := 18) (c3 := 3223 * 1517760403891776)
    (p1 := 3223) (q1 := -400) (r1 := -9074)
    (p2 := 0) (q2 := 1032522967) (r2 := -272584750)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a b c

/-- Exact integer Cholesky SOS certificate 2:
    `Qz(v * θ⁻¹) ≥ Qz(v) → Mz ≤ 7 * Lz^2`. -/
theorem F2_sos (a b c : Int) :
    0 ≤ 4 * (7 * Lz a b c ^ 2 - Mz a b c) - 3 * (Qz (3 * a + b) c a - Qz a b c) := by
  have hL :
      4 * (7 * Lz a b c ^ 2 - Mz a b c) - 3 * (Qz (3 * a + b) c a - Qz a b c) =
      866886 * a ^ 2 + 148125 * b ^ 2 + 255168 * c ^ 2 +
      468750 * (a * b) + (-37500) * (a * c) + 18000 * (b * c) := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  rw [hL]
  exact quad_sos_nonneg
    (K := 288962 * 65311865) (c1 := 3 * 65311865) (c2 := 375) (c3 := 288962 * 5 * 3297296122764)
    (p1 := 288962) (q1 := 78125) (r1 := -6250)
    (p2 := 0) (q2 := 65311865) (r2 := 10841338)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a b c

/-- Exact integer Cholesky SOS certificate 3 (Box lower bound):
    `625^2 * (2*(a - 2c)^2 + 5*b^2 + 5*c^2) ≤ Qz(a, b, c)`. -/
theorem Qbox_sos (a b c : Int) :
    390625 * (2 * (a - 2 * c) ^ 2 + 5 * b ^ 2 + 5 * c ^ 2) ≤ Qz a b c := by
  have hid :
      817 * (Qz a b c - 390625 * (2 * (a - 2 * c) ^ 2 + 5 * b ^ 2 + 5 * c ^ 2)) =
      817 * 390625 * (a - 2 * c) ^ 2 + 625 * (817 * b - 600 * c) ^ 2 + 496339921 * c ^ 2 := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  have h1 := int_pow2_nonneg (a - 2 * c)
  have h2 := int_pow2_nonneg (817 * b - 600 * c)
  have h3 := int_pow2_nonneg c
  omega

/-- Exact algebraic remainder bound:
    `400 * (625^3 * norm ⟨a, b, c⟩ - Lz * Mz)^2 ≤ Qz^3`. -/
theorem norm_remainder_bound (a b c : Int) :
    400 * (244140625 * norm ⟨a, b, c⟩ - Lz a b c * Mz a b c) ^ 2 ≤ Qz a b c ^ 3 := by
  let x := a - 2 * c
  let R := 2 * x ^ 2 + 5 * b ^ 2 + 5 * c ^ 2
  have hx2 : 0 ≤ x ^ 2 := int_pow2_nonneg x
  have hb2 : 0 ≤ b ^ 2 := int_pow2_nonneg b
  have hc2 : 0 ≤ c ^ 2 := int_pow2_nonneg c
  have hR_nonneg : 0 ≤ R := by dsimp only [R]; omega
  have hbox : 390625 * R ≤ Qz a b c := Qbox_sos a b c
  have hQ3 : (390625 * R) ^ 3 ≤ Qz a b c ^ 3 := by
    have hsq : (390625 * R) * (390625 * R) ≤ Qz a b c * Qz a b c :=
      Int.mul_le_mul hbox hbox (by omega) (Qz_nonneg a b c)
    have hcu : (390625 * R) * (390625 * R) * (390625 * R) ≤ Qz a b c * Qz a b c * Qz a b c :=
      Int.mul_le_mul hsq hbox (by omega) (Int.mul_nonneg (Qz_nonneg a b c) (Qz_nonneg a b c))
    simpa [Int.pow_succ, Int.pow_zero] using hcu
  have herr_eq :
      244140625 * norm ⟨a, b, c⟩ - Lz a b c * Mz a b c =
      -5296875 * x * b * c + 1765625 * b ^ 3 - 5296875 * b * c ^ 2 + 3518481 * c ^ 3 := by
    dsimp only [x]; unfold norm Lz Mz; simp [Int.pow_succ, Int.pow_zero]; grind
  -- Cauchy-Schwarz: (u1 + u2 + u3 + u4)^2 ≤ 4*(u1^2 + u2^2 + u3^2 + u4^2)
  let u1 := -5296875 * x * b * c
  let u2 := 1765625 * b ^ 3
  let u3 := -5296875 * b * c ^ 2
  let u4 := 3518481 * c ^ 3
  have hcs : (u1 + u2 + u3 + u4) ^ 2 ≤ 4 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) := by
    have hdiff :
        4 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) - (u1 + u2 + u3 + u4) ^ 2 =
        (u1 - u2) ^ 2 + (u1 - u3) ^ 2 + (u1 - u4) ^ 2 +
        (u2 - u3) ^ 2 + (u2 - u4) ^ 2 + (u3 - u4) ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    have h1 := int_pow2_nonneg (u1 - u2); have h2 := int_pow2_nonneg (u1 - u3)
    have h3 := int_pow2_nonneg (u1 - u4); have h4 := int_pow2_nonneg (u2 - u3)
    have h5 := int_pow2_nonneg (u2 - u4); have h6 := int_pow2_nonneg (u3 - u4)
    omega
  -- Monomial bounds in terms of R^3:
  have hR_x : 2 * x ^ 2 ≤ R := by dsimp only [R]; omega
  have hR_b : 5 * b ^ 2 ≤ R := by dsimp only [R]; omega
  have hR_c : 5 * c ^ 2 ≤ R := by dsimp only [R]; omega
  have hxb_c : 50 * (x ^ 2 * b ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (2 * x ^ 2) * (5 * b ^ 2) ≤ R * R := Int.mul_le_mul hR_x hR_b (by omega) hR_nonneg
    have h2 : ((2 * x ^ 2) * (5 * b ^ 2)) * (5 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((2 * x ^ 2) * (5 * b ^ 2)) * (5 * c ^ 2) = 50 * (x ^ 2 * b ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hb6 : 125 * (b ^ 2 * b ^ 2 * b ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * b ^ 2) * (5 * b ^ 2) ≤ R * R := Int.mul_le_mul hR_b hR_b (by omega) hR_nonneg
    have h2 : ((5 * b ^ 2) * (5 * b ^ 2)) * (5 * b ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_b (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * b ^ 2) * (5 * b ^ 2)) * (5 * b ^ 2) = 125 * (b ^ 2 * b ^ 2 * b ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hb2c4 : 125 * (b ^ 2 * c ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * b ^ 2) * (5 * c ^ 2) ≤ R * R := Int.mul_le_mul hR_b hR_c (by omega) hR_nonneg
    have h2 : ((5 * b ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * b ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) = 125 * (b ^ 2 * c ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hc6 : 125 * (c ^ 2 * c ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * c ^ 2) * (5 * c ^ 2) ≤ R * R := Int.mul_le_mul hR_c hR_c (by omega) hR_nonneg
    have h2 : ((5 * c ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * c ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) = 125 * (c ^ 2 * c ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hu1 : u1 ^ 2 = 28056884765625 * (x ^ 2 * b ^ 2 * c ^ 2) := by
    dsimp only [u1]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu2 : u2 ^ 2 = 3117431640625 * (b ^ 2 * b ^ 2 * b ^ 2) := by
    dsimp only [u2]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu3 : u3 ^ 2 = 28056884765625 * (b ^ 2 * c ^ 2 * c ^ 2) := by
    dsimp only [u3]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu4 : u4 ^ 2 = 12379708547361 * (c ^ 2 * c ^ 2 * c ^ 2) := by
    dsimp only [u4]; simp [Int.pow_succ, Int.pow_zero]; grind
  -- Combine: 250 * 1600 * (u1^2 + u2^2 + u3^2 + u4^2) ≤ 250 * (390625^3) * R^3
  have hcomb : 400 * (u1 + u2 + u3 + u4) ^ 2 ≤ (390625 * R) ^ 3 := by
    have hpow390 : (390625 * R) ^ 3 = 59604644775390625 * R ^ 3 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    rw [hpow390]
    have h1 : 250 * u1 ^ 2 ≤ 5 * 28056884765625 * R ^ 3 := by rw [hu1]; omega
    have h2 : 250 * u2 ^ 2 ≤ 2 * 3117431640625 * R ^ 3 := by rw [hu2]; omega
    have h3 : 250 * u3 ^ 2 ≤ 2 * 28056884765625 * R ^ 3 := by rw [hu3]; omega
    have h4 : 250 * u4 ^ 2 ≤ 2 * 12379708547361 * R ^ 3 := by rw [hu4]; omega
    have hR3_nn : 0 ≤ R ^ 3 := by
      have : R ^ 3 = (R * R) * R := by simp [Int.pow_succ, Int.pow_zero]
      rw [this]; exact Int.mul_nonneg (Int.mul_nonneg hR_nonneg hR_nonneg) hR_nonneg
    omega
  rw [herr_eq]
  have hcomb' : 400 * (-5296875 * x * b * c + 1765625 * b ^ 3 - 5296875 * b * c ^ 2 + 3518481 * c ^ 3) ^ 2 ≤
      (390625 * R) ^ 3 := by
    have hequ : u1 + u2 + u3 + u4 =
        -5296875 * x * b * c + 1765625 * b ^ 3 - 5296875 * b * c ^ 2 + 3518481 * c ^ 3 := by
      dsimp only [u1, u2, u3, u4]; grind
    rwa [hequ] at hcomb
  exact Int.le_trans hcomb' hQ3

/-- If `v` is a local minimum of `QzV` under multiplication by `θ` and `θ⁻¹` and `norm v = 1`,
    then `QzV v ≤ 10 * 625^2` (forcing `|v.c| ≤ 1`, `|v.b| ≤ 1`, `|v.a - 2*v.c| ≤ 1`). -/
theorem local_min_unit_bounded {v : ZTheta} (hn : norm v = 1)
    (h1 : QzV v ≤ QzV (v * theta)) (h2 : QzV v ≤ QzV (v * thetaInv)) :
    QzV v ≤ 10 * 390625 := by
  let a := v.a; let b := v.b; let c := v.c
  have h1' : Qz a b c ≤ Qz c (a - 3 * c) b := by
    unfold QzV at h1; rw [mul_theta_coords] at h1; exact h1
  have h2' : Qz a b c ≤ Qz (3 * a + b) c a := by
    unfold QzV at h2; rw [mul_thetaInv_coords] at h2; exact h2
  have hF1 := F1_sos a b c
  have hF2 := F2_sos a b c
  have hL2_le : Lz a b c ^ 2 ≤ 6 * Mz a b c := by omega
  have hM_le : Mz a b c ≤ 7 * Lz a b c ^ 2 := by omega
  let S := Lz a b c ^ 2
  let W := Mz a b c
  have hS_nn : 0 ≤ S := int_pow2_nonneg (Lz a b c)
  have hW_nn : 0 ≤ W := Mz_nonneg a b c
  -- (S + 2W)^3 ≤ 140 * S * W^2
  have hQ3_le : Qz a b c ^ 3 ≤ 140 * (Lz a b c * Mz a b c) ^ 2 := by
    have hSW2 : (Lz a b c * Mz a b c) ^ 2 = S * W ^ 2 := by
      dsimp only [S, W]; simp [Int.pow_succ, Int.pow_zero]; grind
    have hQ_eq : Qz a b c ^ 3 = S ^ 3 + 6 * (S ^ 2 * W) + 12 * (S * W ^ 2) + 8 * W ^ 3 := by
      dsimp only [S, W]; unfold Qz; simp [Int.pow_succ, Int.pow_zero]; grind
    have hS3 : S ^ 3 ≤ 36 * (S * W ^ 2) := by
      have hsq : S * S ≤ (6 * W) * (6 * W) := Int.mul_le_mul hL2_le hL2_le hS_nn (by omega)
      have hcu : S * (S * S) ≤ S * ((6 * W) * (6 * W)) := Int.mul_le_mul_of_nonneg_left hsq hS_nn
      have hL : S * (S * S) = S ^ 3 := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : S * ((6 * W) * (6 * W)) = 36 * (S * W ^ 2) := by simp [Int.pow_succ, Int.pow_zero]; grind
      rw [hL, hR] at hcu; exact hcu
    have hS2W : S ^ 2 * W ≤ 6 * (S * W ^ 2) := by
      have h1 : S * (S * W) ≤ (6 * W) * (S * W) :=
        Int.mul_le_mul_of_nonneg_right hL2_le (Int.mul_nonneg hS_nn hW_nn)
      have hL : S * (S * W) = S ^ 2 * W := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : (6 * W) * (S * W) = 6 * (S * W ^ 2) := by simp [Int.pow_succ, Int.pow_zero]; grind
      rw [hL, hR] at h1; exact h1
    have hW3 : W ^ 3 ≤ 7 * (S * W ^ 2) := by
      have h1 : W * W ^ 2 ≤ (7 * S) * W ^ 2 :=
        Int.mul_le_mul_of_nonneg_right hM_le (int_pow2_nonneg W)
      have hL : W * W ^ 2 = W ^ 3 := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : (7 * S) * W ^ 2 = 7 * (S * W ^ 2) := by grind
      rw [hL, hR] at h1; exact h1
    rw [hSW2, hQ_eq]; omega
  -- Combine with norm_remainder_bound:
  have hrem := norm_remainder_bound a b c
  have hn_eq : norm ⟨a, b, c⟩ = 1 := hn
  rw [hn_eq, Int.mul_one] at hrem
  -- (LM)^2 ≤ 2 * 244140625^2 + 2 * (244140625 - LM)^2
  have hLM_sq : (Lz a b c * Mz a b c) ^ 2 ≤
      2 * (244140625 : Int) ^ 2 + 2 * (244140625 - Lz a b c * Mz a b c) ^ 2 := by
    have hsq : 0 ≤ (2 * (244140625 : Int) - Lz a b c * Mz a b c) ^ 2 := int_pow2_nonneg _
    have h2 : 2 * (244140625 : Int) ^ 2 + 2 * (244140625 - Lz a b c * Mz a b c) ^ 2 -
              (Lz a b c * Mz a b c) ^ 2 = (2 * 244140625 - Lz a b c * Mz a b c) ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    omega
  -- 3/10 * Q^3 ≤ 280 * 244140625^2 ⇒ Q^3 ≤ 1000 * 390625^3 = (10 * 390625)^3 ⇒ Q ≤ 10 * 390625
  have hQ3_num : Qz a b c ^ 3 ≤ (10 * 390625 : Int) ^ 3 := by omega
  by_cases hle : Qz a b c ≤ 10 * 390625
  · exact hle
  · exfalso
    have hgt : 10 * 390625 + 1 ≤ Qz a b c := by omega
    have hsq : (10 * 390625 + 1 : Int) * (10 * 390625 + 1) ≤ Qz a b c * Qz a b c :=
      Int.mul_le_mul hgt hgt (by decide) (Qz_nonneg a b c)
    have hcu : (10 * 390625 + 1 : Int) * (10 * 390625 + 1) * (10 * 390625 + 1) ≤
               Qz a b c * Qz a b c * Qz a b c :=
      Int.mul_le_mul hsq hgt (by decide) (Int.mul_nonneg (Qz_nonneg a b c) (Qz_nonneg a b c))
    have hQ_pow : Qz a b c ^ 3 = Qz a b c * Qz a b c * Qz a b c := by simp [Int.pow_succ, Int.pow_zero]
    rw [hQ_pow] at hQ3_num
    omega

/-- Finite box classification: the ONLY units `v ∈ Z[θ]` with `QzV v ≤ 10 * 625^2` are
    `1 = θ^0`, `θ = θ^1`, `θ^2 = ⟨0, 0, 1⟩`, and `θ⁻¹ = ⟨3, 0, 1⟩`. -/
theorem small_unit_classification {v : ZTheta} (hn : norm v = 1) (hQ : QzV v ≤ 10 * 390625) :
    v = 1 ∨ v = theta ∨ v = theta ^ 2 ∨ v = thetaInv := by
  have hbox := Qbox_sos v.a v.b v.c
  have hR : 2 * (v.a - 2 * v.c) ^ 2 + 5 * v.b ^ 2 + 5 * v.c ^ 2 ≤ 10 := by
    unfold QzV at hQ; omega
  have hx2 : (v.a - 2 * v.c) ^ 2 ≤ 5 := by
    have := int_pow2_nonneg v.b; have := int_pow2_nonneg v.c; omega
  have hb2 : v.b ^ 2 ≤ 2 := by
    have := int_pow2_nonneg (v.a - 2 * v.c); have := int_pow2_nonneg v.c; omega
  have hc2 : v.c ^ 2 ≤ 2 := by
    have := int_pow2_nonneg (v.a - 2 * v.c); have := int_pow2_nonneg v.b; omega
  have hbound1 : ∀ z : Int, z ^ 2 ≤ 2 → z = -1 ∨ z = 0 ∨ z = 1 := by
    intro z hz
    by_cases hle : -1 ≤ z ∧ z ≤ 1
    · omega
    · exfalso
      have h2 : 2 ≤ z.natAbs := by omega
      have hsq : 4 ≤ z.natAbs * z.natAbs := Nat.mul_le_mul h2 h2
      have hcast : ((z.natAbs * z.natAbs : Nat) : Int) = z ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
  have hbound2 : ∀ z : Int, z ^ 2 ≤ 5 → z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by
    intro z hz
    by_cases hle : -2 ≤ z ∧ z ≤ 2
    · omega
    · exfalso
      have h3 : 3 ≤ z.natAbs := by omega
      have hsq : 9 ≤ z.natAbs * z.natAbs := Nat.mul_le_mul h3 h3
      have hcast : ((z.natAbs * z.natAbs : Nat) : Int) = z ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
  rcases hbound1 v.c hc2 with hc | hc | hc <;>
  rcases hbound1 v.b hb2 with hb | hb | hb <;>
  rcases hbound2 (v.a - 2 * v.c) hx2 with hx | hx | hx | hx | hx
  all_goals
    have ha : v.a = 2 * v.c + (v.a - 2 * v.c) := by omega
    rw [hx, hc] at ha
    have hv_eq : v = ⟨v.a, v.b, v.c⟩ := rfl
    rw [ha, hb, hc] at hv_eq
    rw [hv_eq] at hn ⊢
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))
    | exact absurd hn (by decide)

/-- **Fundamental Unit Theorem in `Z[θ]` (100% Pure `Int`, Zero `Real`!)**:
    every `v ∈ Z[θ]` with `norm v = 1` is either `θ^n` (`n : Nat`) or `(θ⁻¹)^(n + 1)` (`n : Nat`). -/
theorem ztheta_unit_is_pow_aux : ∀ (M : Nat) (v : ZTheta), (QzV v).natAbs = M → norm v = 1 →
    (∃ n : Nat, v = theta ^ n) ∨ (∃ n : Nat, v = thetaInv ^ (n + 1)) := by
  intro M; induction M using Nat.strongRecOn with
  | ind M ih =>
    intro v hM hn
    have hQ_nn : 0 ≤ QzV v := Qz_nonneg v.a v.b v.c
    by_cases h1 : QzV (v * theta) < QzV v
    · have hQ1_nn : 0 ≤ QzV (v * theta) := Qz_nonneg _ _ _
      have hlt : (QzV (v * theta)).natAbs < M := by omega
      rcases ih (QzV (v * theta)).natAbs hlt (v * theta) rfl (by rw [norm_mul_theta]; exact hn) with
        ⟨n, hvn⟩ | ⟨n, hvn⟩
      · cases n with
        | zero =>
          right; refine ⟨0, ?_⟩
          rw [pow_zero] at hvn
          calc v = v * 1 := (mul_one v).symm
            _ = v * (theta * thetaInv) := by rw [theta_mul_inv]
            _ = (v * theta) * thetaInv := (mul_assoc _ _ _).symm
            _ = 1 * thetaInv := by rw [hvn]
            _ = thetaInv ^ 1 := by rw [one_mul, pow_one]
        | succ n' =>
          left; refine ⟨n', ?_⟩
          calc v = v * 1 := (mul_one v).symm
            _ = v * (theta * thetaInv) := by rw [theta_mul_inv]
            _ = (v * theta) * thetaInv := (mul_assoc _ _ _).symm
            _ = (theta ^ n' * theta) * thetaInv := by rw [hvn, pow_succ]
            _ = theta ^ n' * (theta * thetaInv) := mul_assoc _ _ _
            _ = theta ^ n' := by rw [theta_mul_inv, mul_one]
      · right; refine ⟨n + 1, ?_⟩
        calc v = v * 1 := (mul_one v).symm
          _ = v * (theta * thetaInv) := by rw [theta_mul_inv]
          _ = (v * theta) * thetaInv := (mul_assoc _ _ _).symm
          _ = thetaInv ^ (n + 1) * thetaInv := by rw [hvn]
          _ = thetaInv ^ (n + 2) := rfl
    · by_cases h2 : QzV (v * thetaInv) < QzV v
      · have hQ2_nn : 0 ≤ QzV (v * thetaInv) := Qz_nonneg _ _ _
        have hlt : (QzV (v * thetaInv)).natAbs < M := by omega
        rcases ih (QzV (v * thetaInv)).natAbs hlt (v * thetaInv) rfl
          (by rw [norm_mul_thetaInv]; exact hn) with ⟨n, hvn⟩ | ⟨n, hvn⟩
        · left; refine ⟨n + 1, ?_⟩
          calc v = v * 1 := (mul_one v).symm
            _ = v * (thetaInv * theta) := by rw [thetaInv_mul]
            _ = (v * thetaInv) * theta := (mul_assoc _ _ _).symm
            _ = theta ^ n * theta := by rw [hvn]
            _ = theta ^ (n + 1) := rfl
        · cases n with
          | zero =>
            left; refine ⟨0, ?_⟩
            calc v = v * 1 := (mul_one v).symm
              _ = v * (thetaInv * theta) := by rw [thetaInv_mul]
              _ = (v * thetaInv) * theta := (mul_assoc _ _ _).symm
              _ = thetaInv * theta := by rw [hvn, pow_one]
              _ = theta ^ 0 := thetaInv_mul
          | succ n' =>
            right; refine ⟨n', ?_⟩
            calc v = v * 1 := (mul_one v).symm
              _ = v * (thetaInv * theta) := by rw [thetaInv_mul]
              _ = (v * thetaInv) * theta := (mul_assoc _ _ _).symm
              _ = (thetaInv ^ (n' + 1) * thetaInv) * theta := by rw [hvn, pow_succ]
              _ = thetaInv ^ (n' + 1) * (thetaInv * theta) := mul_assoc _ _ _
              _ = thetaInv ^ (n' + 1) := by rw [thetaInv_mul, mul_one]
      · have hle : QzV v ≤ 10 * 390625 :=
          local_min_unit_bounded hn (by omega) (by omega)
        rcases small_unit_classification hn hle with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inl ⟨1, (pow_one theta).symm⟩
        · exact Or.inl ⟨2, rfl⟩
        · exact Or.inr ⟨0, (pow_one thetaInv).symm⟩

theorem ztheta_unit_is_pow (v : ZTheta) (hn : norm v = 1) :
    (∃ n : Nat, v = theta ^ n) ∨ (∃ n : Nat, v = thetaInv ^ (n + 1)) :=
  ztheta_unit_is_pow_aux (QzV v).natAbs v rfl hn

/-! ### 3. Negative Powers `(θ⁻¹)^(n + 1)` Never Have `c = 0` -/

theorem thetaInv_pow_pos : ∀ n : Nat,
    0 < (thetaInv ^ (n + 1)).a ∧ 0 ≤ (thetaInv ^ (n + 1)).b ∧ 0 < (thetaInv ^ (n + 1)).c
  | 0 => by refine ⟨by decide, by decide, by decide⟩
  | n + 1 => by
    rcases thetaInv_pow_pos n with ⟨ha, hb, hc⟩
    rw [pow_succ, mul_thetaInv_coords]
    dsimp only
    exact ⟨by omega, by omega, ha⟩

theorem thetaInv_pow_c_ne_zero (n : Nat) : (thetaInv ^ (n + 1)).c ≠ 0 := by
  have := (thetaInv_pow_pos n).2.2; omega

/-! ### 4. Skolem's 3-Adic Method on `θ^n` (`c_2(θ^n) = 0 ↔ n ∈ {0, 1, 3}`) -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    have hgt : ∀ a b : Nat, a < b → choose a b = 0 := by
      intro a; induction a with
      | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
      | succ a ih =>
        intro b hb; cases b with
        | zero => omega
        | succ b' => simp only [choose, ih b' (by omega), ih (b' + 1) (by omega)]
    simp only [choose, choose_self n, hgt n (n + 1) (by omega)]

theorem choose_gt : ∀ a b : Nat, a < b → choose a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    simp only [choose, choose_gt a b (by omega), choose_gt a (b + 1) (by omega)]

theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by simp only [choose, choose_one n]; omega

theorem choose_two : ∀ n : Nat, 2 * choose n 2 = n * (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := choose_two (n + 1)
    have hdef : choose (n + 2) 2 = choose (n + 1) 1 + choose (n + 1) 2 := rfl
    rw [hdef, choose_one]
    have : 2 * (n + 1 + choose (n + 1) 2) = 2 * (n + 1) + 2 * choose (n + 1) 2 := by omega
    rw [this, ih]
    have h1 : (n + 1) - 1 = n := by omega
    have h2 : (n + 2) - 1 = n + 1 := by omega
    rw [h1, h2]; grind

theorem mul_choose_succ : ∀ n j : Nat, (j + 1) * choose (n + 1) (j + 1) = (n + 1) * choose n j
  | 0, 0 => rfl
  | 0, j + 1 => by simp [choose]
  | n + 1, 0 => by simp [choose, choose_one]; omega
  | n + 1, j + 1 => by
    have ih1 := mul_choose_succ n j
    have ih2 := mul_choose_succ n (j + 1)
    have hdef : choose (n + 2) (j + 2) = choose (n + 1) (j + 1) + choose (n + 1) (j + 2) := rfl
    rw [hdef, Nat.mul_add]
    have h1 : (j + 2) * choose (n + 1) (j + 1) =
              choose (n + 1) (j + 1) + (j + 1) * choose (n + 1) (j + 1) := by grind
    have h2 : (j + 2) * choose (n + 1) (j + 2) = (n + 1) * choose n (j + 1) := ih2
    have h3 : (n + 2) * choose (n + 1) (j + 1) =
              choose (n + 1) (j + 1) + (n + 1) * choose (n + 1) (j + 1) := by grind
    have h4 : choose (n + 1) (j + 1) = choose n j + choose n (j + 1) := rfl
    rw [h1, ih1, h2, h3, h4, Nat.mul_add]; grind

def sum_range (f : Nat → ZTheta) : Nat → ZTheta
  | 0 => 0
  | n + 1 => sum_range f n + f n

theorem sum_range_add (f g : Nat → ZTheta) :
    ∀ n : Nat, sum_range (fun j => f j + g j) n = sum_range f n + sum_range g n
  | 0 => by simp [sum_range, add_zero]
  | n + 1 => by
    simp only [sum_range, sum_range_add f g n]
    zt_ring

theorem mul_sum_range (x : ZTheta) (f : Nat → ZTheta) :
    ∀ n : Nat, x * sum_range f n = sum_range (fun j => x * f j) n
  | 0 => by simp only [sum_range]; zt_ring
  | n + 1 => by simp only [sum_range, mul_add, mul_sum_range x f n]

theorem sum_range_c (f : Nat → ZTheta) :
    ∀ n : Nat, (sum_range f n).c = Nat.rec (0 : Int) (fun j acc => acc + (f j).c) n
  | 0 => rfl
  | n + 1 => by
    simp only [sum_range]
    show (sum_range f n).c + (f n).c = _
    rw [sum_range_c f n]

/-- Exact binomial expansion of `(1 - 3θ)^k` in `Z[θ]`. -/
def binomTerm (k j : Nat) : ZTheta :=
  scale ((choose k j : Int) * (-3 : Int) ^ j) (theta ^ j)

theorem theta_three_mul_pow (k : Nat) :
    theta ^ (3 * k) = sum_range (binomTerm k) (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : theta ^ (3 * (k + 1)) = (⟨1, -3, 0⟩ : ZTheta) * theta ^ (3 * k) := by
      rw [Nat.mul_succ, pow_add, mul_comm, theta_cube]
    rw [hstep, ih]
    have hsplit : (⟨1, -3, 0⟩ : ZTheta) = 1 + scale (-3) theta := by ext <;> decide
    rw [hsplit, add_mul, one_mul, mul_sum_range]
    -- Re-index: sum_{j=0}^k binomTerm k j + sum_{j=0}^k (-3θ) * binomTerm k j = sum_{j=0}^{k+1} binomTerm (k+1) j
    have hshift : ∀ m : Nat,
        sum_range (binomTerm k) (m + 1) + sum_range (fun j => scale (-3) theta * binomTerm k j) m =
        sum_range (binomTerm (k + 1)) (m + 1) := by
      intro m; induction m with
      | zero =>
        simp only [sum_range, zero_add, add_zero, binomTerm, choose]
      | succ m ihm =>
        have hstep_m :
            sum_range (binomTerm k) (m + 2) +
            sum_range (fun j => scale (-3) theta * binomTerm k j) (m + 1) =
            (sum_range (binomTerm k) (m + 1) +
             sum_range (fun j => scale (-3) theta * binomTerm k j) m) +
            (binomTerm k (m + 1) + scale (-3) theta * binomTerm k m) := by
          simp only [sum_range]
          zt_ring
        rw [hstep_m, ihm]
        simp only [sum_range]
        congr 1
        unfold binomTerm
        rw [scale_mul_left, scale_mul_right, scale_scale, mul_comm theta (theta ^ m), ← pow_succ]
        have hpow_m : (-3 : Int) * ((choose k m : Int) * (-3 : Int) ^ m) =
                      (choose k m : Int) * (-3 : Int) ^ (m + 1) := by
          rw [Int.pow_succ]; grind
        rw [hpow_m, add_scale]
        congr 1
        have hch : (choose (k + 1) (m + 1) : Int) = (choose k m : Int) + (choose k (m + 1) : Int) := by
          simp [choose, Int.natCast_add]
        rw [hch]; grind
    have hfinal := hshift k
    have hlast : scale (-3) theta * binomTerm k k = binomTerm (k + 1) (k + 1) := by
      unfold binomTerm
      rw [scale_mul_left, scale_mul_right, scale_scale, mul_comm theta (theta ^ k), ← pow_succ]
      congr 1
      rw [choose_self k, choose_self (k + 1), Int.pow_succ]; grind
    have hsplit2 : sum_range (fun j => scale (-3) theta * binomTerm k j) (k + 1) =
                   sum_range (fun j => scale (-3) theta * binomTerm k j) k +
                   scale (-3) theta * binomTerm k k := rfl
    rw [hsplit2, ← add_assoc, hfinal, hlast]
    rfl

/-- 3-adic valuation helper for `Nat` (`n > 0`): returns `(e, m)` with `n = 3^e * m` and `3 ∤ m`. -/
theorem exists_three_val : ∀ n : Nat, 0 < n → ∃ e m : Nat, n = 3 ^ e * m ∧ m % 3 ≠ 0 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos
    by_cases h3 : n % 3 = 0
    · have hlt : n / 3 < n := by omega
      have hpos' : 0 < n / 3 := by omega
      rcases ih (n / 3) hlt hpos' with ⟨e, m, heq, hm⟩
      refine ⟨e + 1, m, ?_, hm⟩
      have : n = 3 * (n / 3) := by omega
      rw [this, heq, Nat.pow_succ, Nat.mul_comm (3 ^ e) 3, Nat.mul_assoc]
    · exact ⟨0, n, by simp, h3⟩

/-- `3 ^ v ≤ n` implies `v + 2 ≤ n` for `n ≥ 4`, and `v + 1 ≤ n` for `n ≥ 2`. -/
theorem three_pow_le_imp_add1_le (v : Nat) : ∀ n : Nat, 2 ≤ n → 3 ^ v ≤ n → v + 1 ≤ n := by
  induction v with
  | zero => intro n hn _; omega
  | succ v ih =>
    intro n hn hle
    have h3v : 3 ^ v ≥ 1 := Nat.one_le_pow v 3 (by decide)
    have hv_le : 3 ^ v ≤ n / 3 := by rw [Nat.pow_succ] at hle; omega
    by_cases h2 : 2 ≤ n / 3
    · have := ih (n / 3) h2 hv_le; omega
    · have : 3 ^ v = 1 := by omega
      have : v = 0 := by
        cases v with
        | zero => rfl
        | succ v' => rw [Nat.pow_succ] at this; have := Nat.one_le_pow v' 3 (by decide); omega
      rw [this] at hle; omega

theorem three_pow_le_imp_add2_le (v : Nat) : ∀ n : Nat, 3 ≤ n → 3 ^ v ≤ n → v + 2 ≤ n := by
  induction v with
  | zero => intro n hn _; omega
  | succ v ih =>
    intro n hn hle
    have hv_le : 3 ^ v ≤ n / 3 := by rw [Nat.pow_succ] at hle; omega
    by_cases h3 : 3 ≤ n / 3
    · have := ih (n / 3) h3 hv_le; omega
    · have h1 : 3 ^ v ≤ 2 := by omega
      have hv0 : v = 0 := by
        cases v with
        | zero => rfl
        | succ v' => rw [Nat.pow_succ] at h1; have := Nat.one_le_pow v' 3 (by decide); omega
      subst hv0; rw [Nat.pow_one] at hle; omega

/-- Key 3-adic divisibility 1: for all `k ≥ 1`, `j ≥ 2`, if `3^e ∣ k` then `3^(e+2) ∣ choose k j * 3^j`. -/
theorem three_val_choose_ge2 {k e j : Nat} (hk : 3 ^ e ∣ k) (hj : 2 ≤ j) :
    3 ^ (e + 2) ∣ choose k j * 3 ^ j := by
  cases k with
  | zero => simp [choose_gt 0 j (by omega)]
  | succ k' =>
    cases j with
    | zero => omega
    | succ j' =>
      have hmul := mul_choose_succ k' j'
      rcases exists_three_val (j' + 1) (by omega) with ⟨v, m, hjm, hm3⟩
      have h3v_le : 3 ^ v ≤ j' + 1 := by
        have hm1 : 1 ≤ m := by omega
        have := Nat.mul_le_mul_left (3 ^ v) hm1
        rw [Nat.mul_one, ← hjm] at this; exact this
      have hv_bound : v + 1 ≤ j' + 1 := three_pow_le_imp_add1_le v (j' + 1) hj h3v_le
      -- Multiply hmul by 3^(j'+1): (3^v * m) * (choose (k'+1) (j'+1) * 3^(j'+1)) = (k'+1) * choose k' j' * 3^(j'+1)
      have hdiv_rhs : 3 ^ (e + (j' + 1)) ∣ (k' + 1) * choose k' j' * 3 ^ (j' + 1) := by
        rcases hk with ⟨q, hq⟩
        refine ⟨q * choose k' j', ?_⟩
        rw [hq, Nat.pow_add]; grind
      have hdiv_lhs : 3 ^ (e + (j' + 1)) ∣ (3 ^ v * m) * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) := by
        rw [← hjm, ← Nat.mul_assoc, hmul]; exact hdiv_rhs
      have hcancel_v : 3 ^ (e + (j' + 1) - v) ∣ m * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) := by
        rcases hdiv_lhs with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hpow : 3 ^ (e + (j' + 1)) = 3 ^ v * 3 ^ (e + (j' + 1) - v) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, Nat.mul_assoc, Nat.mul_assoc] at hq
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by have := Nat.one_le_pow v 3 (by decide); omega)) hq
      -- Since gcd(3^d, m) = 1, 3^(e + (j'+1) - v) ∣ choose * 3^(j'+1)
      have hcop : ∀ d : Nat, Nat.gcd (3 ^ d) m = 1 := by
        have h3_dvd_g : ∀ n g : Nat, g ∣ 3 ^ n → 1 < g → 3 ∣ g := by
          intro n; induction n with
          | zero => intro g hd hgt; have := Nat.le_of_dvd (by decide) hd; omega
          | succ n ihn =>
            intro g hd hgt
            by_cases h3g : 3 ∣ g
            · exact h3g
            · exfalso
              have hcop_g : Nat.gcd 3 g = 1 := by
                have hle : Nat.gcd 3 g ≤ 3 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 3 g)
                have hpos : 0 < Nat.gcd 3 g := Nat.gcd_pos_of_pos_left g (by decide)
                have : Nat.gcd 3 g = 1 ∨ Nat.gcd 3 g = 2 ∨ Nat.gcd 3 g = 3 := by omega
                rcases this with h1 | h2 | h3
                · exact h1
                · have := Nat.gcd_dvd_left 3 g; rw [h2] at this; exact absurd this (by decide)
                · have := Nat.gcd_dvd_right 3 g; rw [h3] at this; exact absurd this h3g
              have hd' : g ∣ 3 ^ n := by
                rw [Nat.pow_succ] at hd
                have h1 : g ∣ g * 3 ^ n := Nat.dvd_mul_right g _
                have h2 : g ∣ Nat.gcd (g * 3 ^ n) (3 * 3 ^ n) := Nat.dvd_gcd h1 (by rwa [Nat.mul_comm])
                rw [Nat.gcd_mul_right, Nat.gcd_comm g 3, hcop_g, Nat.one_mul] at h2; exact h2
              exact h3g (ihn g hd' hgt)
        intro d
        by_cases hg : Nat.gcd (3 ^ d) m = 1
        · exact hg
        · exfalso
          have hg_pos : 0 < Nat.gcd (3 ^ d) m :=
            Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero (by have := Nat.one_le_pow d 3 (by decide); omega))
          have h3m := Nat.dvd_trans (h3_dvd_g d (Nat.gcd (3 ^ d) m) (Nat.gcd_dvd_left _ _) (by omega)) (Nat.gcd_dvd_right _ _)
          rcases h3m with ⟨c, hc⟩; omega
      have hdiv_fin : 3 ^ (e + (j' + 1) - v) ∣ choose (k' + 1) (j' + 1) * 3 ^ (j' + 1) := by
        have h1 : 3 ^ (e + (j' + 1) - v) ∣ 3 ^ (e + (j' + 1) - v) * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) :=
          Nat.dvd_mul_right _ _
        have h2 := Nat.dvd_gcd h1 hcancel_v
        rw [Nat.gcd_mul_right, hcop _, Nat.one_mul] at h2; exact h2
      have hge : e + 2 ≤ e + (j' + 1) - v := by
        -- For j' + 1 = 2: v = 0, e + 2 ≤ e + 2. For j' + 1 ≥ 3: v + 2 ≤ j' + 1!
        by_cases h2 : j' + 1 = 2
        · have hv0 : v = 0 := by
            rw [h2] at h3v_le
            cases v with | zero => rfl | succ v' => rw [Nat.pow_succ] at h3v_le; have := Nat.one_le_pow v' 3 (by decide); omega
          omega
        · have := three_pow_le_imp_add2_le v (j' + 1) (by omega) h3v_le; omega
      exact Nat.dvd_trans (Nat.pow_dvd_pow 3 hge) hdiv_fin

/-- Key 3-adic divisibility 2: for all `k ≥ 2`, `j ≥ 4`, if `3^e ∣ k * (k - 1)` then
    `3^(e+3) ∣ choose k j * 3^j`. -/
theorem three_val_choose_ge4 {k e j : Nat} (hk : 3 ^ e ∣ k * (k - 1)) (hj : 4 ≤ j) :
    3 ^ (e + 3) ∣ choose k j * 3 ^ j := by
  cases k with
  | zero => simp [choose_gt 0 j (by omega)]
  | succ k' =>
    cases k' with
    | zero => simp [choose_gt 1 j (by omega)]
    | succ k'' =>
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero => omega
        | succ j'' =>
          have hmul1 := mul_choose_succ (k'' + 1) (j'' + 1)
          have hmul2 := mul_choose_succ k'' j''
          have hmul : ((j'' + 2) * (j'' + 1)) * choose (k'' + 2) (j'' + 2) =
                      ((k'' + 2) * (k'' + 1)) * choose k'' j'' := by
            calc ((j'' + 2) * (j'' + 1)) * choose (k'' + 2) (j'' + 2)
                = (j'' + 1) * ((j'' + 2) * choose (k'' + 2) (j'' + 2)) := by grind
              _ = (j'' + 1) * ((k'' + 2) * choose (k'' + 1) (j'' + 1)) := by rw [hmul1]
              _ = (k'' + 2) * ((j'' + 1) * choose (k'' + 1) (j'' + 1)) := by grind
              _ = (k'' + 2) * ((k'' + 1) * choose k'' j'') := by rw [hmul2]
              _ = ((k'' + 2) * (k'' + 1)) * choose k'' j'' := by grind
          rcases exists_three_val ((j'' + 2) * (j'' + 1)) (Nat.mul_pos (by omega) (by omega)) with ⟨v, m, hjm, hm3⟩
          -- Helper: if 3 ∤ x then gcd(3^d, x) = 1
          have hcop_three_pow : ∀ (d x : Nat), ¬ 3 ∣ x → Nat.gcd (3 ^ d) x = 1 := by
            have h3_dvd_g : ∀ n g : Nat, g ∣ 3 ^ n → 1 < g → 3 ∣ g := by
              intro n; induction n with
              | zero => intro g hd hgt; have := Nat.le_of_dvd (by decide) hd; omega
              | succ n ihn =>
                intro g hd hgt
                by_cases h3g' : 3 ∣ g
                · exact h3g'
                · exfalso
                  have hcg : Nat.gcd 3 g = 1 := by
                    have hle : Nat.gcd 3 g ≤ 3 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 3 g)
                    have hpos : 0 < Nat.gcd 3 g := Nat.gcd_pos_of_pos_left g (by decide)
                    have : Nat.gcd 3 g = 1 ∨ Nat.gcd 3 g = 2 ∨ Nat.gcd 3 g = 3 := by omega
                    rcases this with h1 | h2 | h3
                    · exact h1
                    · have := Nat.gcd_dvd_left 3 g; rw [h2] at this; exact absurd this (by decide)
                    · have := Nat.gcd_dvd_right 3 g; rw [h3] at this; exact absurd this h3g'
                  have hd' : g ∣ 3 ^ n := by
                    rw [Nat.pow_succ] at hd
                    have h1 := Nat.dvd_mul_right g (3 ^ n)
                    have h2 := Nat.dvd_gcd h1 (by rwa [Nat.mul_comm] : g ∣ 3 * 3 ^ n)
                    rw [Nat.gcd_mul_right, Nat.gcd_comm g 3, hcg, Nat.one_mul] at h2; exact h2
                  exact h3g' (ihn g hd' hgt)
            intro d x hnx
            by_cases hg : Nat.gcd (3 ^ d) x = 1
            · exact hg
            · exfalso
              have hg_pos : 0 < Nat.gcd (3 ^ d) x :=
                Nat.gcd_pos_of_pos_left x (Nat.pos_of_ne_zero (by have := Nat.one_le_pow d 3 (by decide); omega))
              exact hnx (Nat.dvd_trans (h3_dvd_g d _ (Nat.gcd_dvd_left _ _) (by omega)) (Nat.gcd_dvd_right _ _))
          -- Since gcd(j''+2, j''+1) = 1, 3^v divides either (j''+2) or (j''+1), so 3^v ≤ j'' + 2!
          have h3v_le : 3 ^ v ≤ j'' + 2 := by
            have h3v_dvd : 3 ^ v ∣ (j'' + 2) * (j'' + 1) := ⟨m, hjm⟩
            have hcop_adj : Nat.gcd (j'' + 2) (j'' + 1) = 1 := by
              have h1 := Nat.gcd_dvd_left (j'' + 2) (j'' + 1)
              have h2 := Nat.gcd_dvd_right (j'' + 2) (j'' + 1)
              have h3 : Nat.gcd (j'' + 2) (j'' + 1) ∣ ((j'' + 2) - (j'' + 1)) := Nat.dvd_sub h1 h2
              have h4 : (j'' + 2) - (j'' + 1) = 1 := by omega
              rw [h4] at h3; exact Nat.eq_one_of_dvd_one h3
            have hor : 3 ^ v ∣ (j'' + 2) ∨ 3 ^ v ∣ (j'' + 1) := by
              by_cases h3a : 3 ∣ (j'' + 2)
              · left
                have hnd : ¬ 3 ∣ (j'' + 1) := by
                  intro h3b
                  have : 3 ∣ Nat.gcd (j'' + 2) (j'' + 1) := Nat.dvd_gcd h3a h3b
                  rw [hcop_adj] at this; exact absurd this (by decide)
                have hcop_b : Nat.gcd (3 ^ v) (j'' + 1) = 1 := hcop_three_pow v (j'' + 1) hnd
                have h1 := Nat.dvd_mul_right (3 ^ v) (j'' + 2)
                have h2 := Nat.dvd_gcd h1 (by rwa [Nat.mul_comm] : 3 ^ v ∣ (j'' + 1) * (j'' + 2))
                rw [Nat.gcd_mul_right, hcop_b, Nat.one_mul] at h2; exact h2
              · right
                have hcop_a : Nat.gcd (3 ^ v) (j'' + 2) = 1 := hcop_three_pow v (j'' + 2) h3a
                have h1 := Nat.dvd_mul_right (3 ^ v) (j'' + 1)
                have h2 := Nat.dvd_gcd h1 h3v_dvd
                rw [Nat.gcd_mul_right, hcop_a, Nat.one_mul] at h2; exact h2
            rcases hor with ha | hb
            · exact Nat.le_of_dvd (by omega) ha
            · exact Nat.le_trans (Nat.le_of_dvd (by omega) hb) (by omega)
          have hv_bound : v + 3 ≤ j'' + 2 := by
            have := three_pow_le_imp_add2_le v (j'' + 2) (by omega) h3v_le
            by_cases h4 : j'' + 2 = 4
            · have : v ≤ 1 := by
                rw [h4] at h3v_le
                cases v with
                | zero => omega
                | succ v' =>
                  cases v' with
                  | zero => omega
                  | succ v'' =>
                    rw [Nat.pow_succ, Nat.pow_succ] at h3v_le
                    have := Nat.one_le_pow v'' 3 (by decide)
                    omega
              omega
            · have h5 : 5 ≤ j'' + 2 := by omega
              cases v with
              | zero => omega
              | succ v' =>
                rw [Nat.pow_succ] at h3v_le
                have hv_le2 : 3 ^ v' ≤ (j'' + 2) / 3 := by omega
                by_cases h3d : 3 ≤ (j'' + 2) / 3
                · have := three_pow_le_imp_add2_le v' ((j'' + 2) / 3) h3d hv_le2
                  omega
                · have h1 : 3 ^ v' ≤ 2 := by omega
                  have : v' = 0 := by
                    cases v' with
                    | zero => rfl
                    | succ v'' => rw [Nat.pow_succ] at h1; have := Nat.one_le_pow v'' 3 (by decide); omega
                  omega
          -- Now cancel 3^v * m identically to three_val_choose_ge2:
          have hk_eq : (k'' + 2) - 1 = k'' + 1 := by omega
          rw [hk_eq] at hk
          have hdiv_rhs : 3 ^ (e + (j'' + 2)) ∣ ((k'' + 2) * (k'' + 1)) * choose k'' j'' * 3 ^ (j'' + 2) := by
            rcases hk with ⟨q, hq⟩
            refine ⟨q * choose k'' j'', ?_⟩
            rw [hq, Nat.pow_add]; grind
          have hdiv_lhs : 3 ^ (e + (j'' + 2)) ∣ (3 ^ v * m) * (choose (k'' + 2) (j'' + 2) * 3 ^ (j'' + 2)) := by
            rw [← hjm, ← Nat.mul_assoc, hmul]; exact hdiv_rhs
          have hcancel_v : 3 ^ (e + (j'' + 2) - v) ∣ m * (choose (k'' + 2) (j'' + 2) * 3 ^ (j'' + 2)) := by
            rcases hdiv_lhs with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            have hpow : 3 ^ (e + (j'' + 2)) = 3 ^ v * 3 ^ (e + (j'' + 2) - v) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [hpow, Nat.mul_assoc, Nat.mul_assoc] at hq
            exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by have := Nat.one_le_pow v 3 (by decide); omega)) hq
          have hcop : Nat.gcd (3 ^ (e + (j'' + 2) - v)) m = 1 :=
            hcop_three_pow (e + (j'' + 2) - v) m (by intro ⟨c, hc⟩; omega)
          have hdiv_fin : 3 ^ (e + (j'' + 2) - v) ∣ choose (k'' + 2) (j'' + 2) * 3 ^ (j'' + 2) := by
            have h1 := Nat.dvd_mul_right (3 ^ (e + (j'' + 2) - v)) (choose (k'' + 2) (j'' + 2) * 3 ^ (j'' + 2))
            have h2 := Nat.dvd_gcd h1 hcancel_v
            rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h2; exact h2
          exact Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : e + 3 ≤ e + (j'' + 2) - v)) hdiv_fin

/-- Helper: if `d ∣ (f j).c` for all `j ∈ [s, n)`, then `d ∣ (sum_range f n).c - (sum_range f s).c`. -/
theorem dvd_sum_range_c_tail {d : Int} {f : Nat → ZTheta} {s : Nat}
    (h : ∀ j : Nat, s ≤ j → d ∣ (f j).c) :
    ∀ n : Nat, s ≤ n → d ∣ ((sum_range f n).c - (sum_range f s).c) := by
  intro n; induction n with
  | zero =>
    intro hle; have hs0 : s = 0 := by omega
    subst hs0; exact ⟨0, by omega⟩
  | succ n ih =>
    intro hle
    by_cases hsn : s ≤ n
    · rcases ih hsn with ⟨q1, hq1⟩
      rcases h n hsn with ⟨q2, hq2⟩
      refine ⟨q1 + q2, ?_⟩
      show (sum_range f n).c + (f n).c - (sum_range f s).c = d * (q1 + q2)
      grind
    · have hseq : s = n + 1 := by omega
      subst hseq; exact ⟨0, by omega⟩

theorem dvd_scale_c {d k : Int} {x : ZTheta} (h : d ∣ k) : d ∣ (scale k x).c := by
  rcases h with ⟨q, hq⟩
  refine ⟨q * x.c, ?_⟩
  show k * x.c = d * (q * x.c); rw [hq]; grind

theorem three_pow_nat_dvd_int {d a b : Nat} (h : 3 ^ d ∣ a * 3 ^ b) :
    ((3 ^ d : Nat) : Int) ∣ ((a : Int) * (-3 : Int) ^ b) := by
  have habs : ((a * 3 ^ b : Nat) : Int) ∣ ((a : Int) * (-3 : Int) ^ b) := by
    refine ⟨(-1 : Int) ^ b, ?_⟩
    have hneg : (-3 : Int) ^ b = (3 ^ b : Nat) * (-1 : Int) ^ b := by
      clear h
      induction b with
      | zero => simp
      | succ n ih => rw [Int.pow_succ, Nat.pow_succ, Int.natCast_mul, Int.pow_succ, ih]; grind
    rw [hneg, Int.natCast_mul]; grind
  exact Int.dvd_trans (Int.ofNat_dvd.mpr h) habs

/-- **Skolem's 3-Adic Theorem for `θ^n`**:
    for all `n : Nat`, `(θ^n).c = 0 ↔ n = 0 ∨ n = 1 ∨ n = 3`. -/
theorem theta_pow_c_eq_zero_iff (n : Nat) :
    (theta ^ n).c = 0 ↔ n = 0 ∨ n = 1 ∨ n = 3 := by
  constructor
  · intro hc0
    let k := n / 3
    let r := n % 3
    have hn : n = 3 * k + r := by omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with hr0 | hr1 | hr2
    · -- Case r = 0: n = 3k
      rw [hn, hr0, Nat.add_zero, theta_three_mul_pow k] at hc0
      by_cases hk2 : 2 ≤ k
      · exfalso
        rcases exists_three_val (k * (k - 1)) (by
          have : 1 ≤ k - 1 := by omega
          exact Nat.mul_pos (by omega) this) with ⟨e, m, hkm, hm3⟩
        have htail : ((3 ^ (e + 3) : Nat) : Int) ∣
            ((sum_range (binomTerm k) (k + 1)).c - (sum_range (binomTerm k) 3).c) := by
          apply dvd_sum_range_c_tail _ (k + 1) (by omega)
          intro j hj
          by_cases hj3 : j = 3
          · subst hj3
            have hc3 : (binomTerm k 3).c = 0 := by
              unfold binomTerm; rw [theta_cube]; show _ * 0 = 0; grind
            rw [hc3]; exact ⟨0, by grind⟩
          · have hj4 : 4 ≤ j := by omega
            apply dvd_scale_c
            exact three_pow_nat_dvd_int (three_val_choose_ge4 ⟨m, hkm⟩ hj4)
        -- (sum_range (binomTerm k) 3).c = 9 * choose k 2
        have hhead : (sum_range (binomTerm k) 3).c = 9 * (choose k 2 : Int) := by
          have hadd_c : ∀ x y : ZTheta, (x + y).c = x.c + y.c := fun _ _ => rfl
          have hscale_c : ∀ s : Int, ∀ x : ZTheta, (scale s x).c = s * x.c := fun _ _ => rfl
          simp only [sum_range, binomTerm, hadd_c, hscale_c]
          have h0 : (theta ^ 0).c = 0 := rfl
          have h1 : (theta ^ 1).c = 0 := rfl
          have h2 : (theta ^ 2).c = 1 := rfl
          have hz : (0 : ZTheta).c = 0 := rfl
          have hneg9 : (-3 : Int) ^ 2 = 9 := by decide
          rw [hz, h0, h1, h2, hneg9]; grind
        rw [hc0, hhead] at htail
        have hdiv : ((3 ^ (e + 3) : Nat) : Int) ∣ (9 * (choose k 2 : Int)) := by
          rcases htail with ⟨q, hq⟩; exact ⟨-q, by grind⟩
        have hdiv_nat : 3 ^ (e + 3) ∣ 9 * choose k 2 := Int.ofNat_dvd.mp hdiv
        have hdiv2 : 3 ^ (e + 3) ∣ 9 * (2 * choose k 2) := by
          rcases hdiv_nat with ⟨q, hq⟩; exact ⟨2 * q, by grind⟩
        rw [choose_two k, hkm] at hdiv2
        have h9 : 9 * (3 ^ e * m) = 3 ^ (e + 2) * m := by
          rw [Nat.pow_succ, Nat.pow_succ]; grind
        rw [h9] at hdiv2
        rcases hdiv2 with ⟨q, hq⟩
        have hpow_split : 3 ^ (e + 3) = 3 ^ (e + 2) * 3 := Nat.pow_succ 3 (e + 2)
        rw [hpow_split, Nat.mul_assoc] at hq
        have h3m : m = 3 * q :=
          Nat.eq_of_mul_eq_mul_left
            (Nat.pos_of_ne_zero (by have := Nat.one_le_pow (e + 2) 3 (by decide); omega)) hq
        omega
      · have : k = 0 ∨ k = 1 := by omega
        rcases this with hk | hk
        · left; omega
        · right; right; omega
    · -- Case r = 1: n = 3k + 1
      rw [hn, hr1, pow_add, pow_one, mul_comm, theta_three_mul_pow k, mul_sum_range] at hc0
      by_cases hk1 : 1 ≤ k
      · exfalso
        rcases exists_three_val k hk1 with ⟨e, m, hkm, hm3⟩
        have htail : ((3 ^ (e + 2) : Nat) : Int) ∣
            ((sum_range (fun j => theta * binomTerm k j) (k + 1)).c -
             (sum_range (fun j => theta * binomTerm k j) 2).c) := by
          apply dvd_sum_range_c_tail _ (k + 1) (by omega)
          intro j hj
          have hscale : theta * binomTerm k j =
              scale ((choose k j : Int) * (-3 : Int) ^ j) (theta * theta ^ j) := by
            unfold binomTerm; exact scale_mul_right _ _ _
          rw [hscale]
          apply dvd_scale_c
          exact three_pow_nat_dvd_int (three_val_choose_ge2 ⟨m, hkm⟩ hj)
        have hhead : (sum_range (fun j => theta * binomTerm k j) 2).c = -3 * (k : Int) := by
          simp only [sum_range, binomTerm]
          have h0 : (theta * scale ((choose k 0 : Int) * (-3 : Int) ^ 0) (theta ^ 0)).c = 0 := by
            rw [scale_mul_right]; show _ * 0 = 0; grind
          have h1 : (theta * scale ((choose k 1 : Int) * (-3 : Int) ^ 1) (theta ^ 1)).c = -3 * (k : Int) := by
            rw [scale_mul_right, choose_one k]
            have ht2 : (theta * theta ^ 1).c = 1 := by decide
            show ((k : Int) * (-3 : Int) ^ 1) * (theta * theta ^ 1).c = -3 * (k : Int)
            rw [ht2, Int.pow_one]; grind
          show (0 + (theta * scale _ (theta ^ 0))).c + (theta * scale _ (theta ^ 1)).c = _
          rw [zero_add, h0, h1]; omega
        rw [hc0, hhead] at htail
        have hdiv : ((3 ^ (e + 2) : Nat) : Int) ∣ (3 * (k : Int)) := by
          rcases htail with ⟨q, hq⟩; exact ⟨q, by omega⟩
        have hdiv_nat : 3 ^ (e + 2) ∣ 3 * k := Int.ofNat_dvd.mp hdiv
        rw [hkm] at hdiv_nat
        have h3 : 3 * (3 ^ e * m) = 3 ^ (e + 1) * m := by rw [Nat.pow_succ]; grind
        rw [h3] at hdiv_nat
        rcases hdiv_nat with ⟨q, hq⟩
        have hpow_split : 3 ^ (e + 2) = 3 ^ (e + 1) * 3 := Nat.pow_succ 3 (e + 1)
        rw [hpow_split, Nat.mul_assoc] at hq
        have h3m : m = 3 * q :=
          Nat.eq_of_mul_eq_mul_left
            (Nat.pos_of_ne_zero (by have := Nat.one_le_pow (e + 1) 3 (by decide); omega)) hq
        omega
      · right; left; omega
    · -- Case r = 2: n = 3k + 2 → c ≡ 1 (mod 3), impossible!
      exfalso
      rw [hn, hr2, pow_add, mul_comm, theta_three_mul_pow k, mul_sum_range] at hc0
      have htail : (3 : Int) ∣
          ((sum_range (fun j => theta ^ 2 * binomTerm k j) (k + 1)).c -
           (sum_range (fun j => theta ^ 2 * binomTerm k j) 1).c) := by
        apply dvd_sum_range_c_tail _ (k + 1) (by omega)
        intro j hj
        have hscale : theta ^ 2 * binomTerm k j =
            scale ((choose k j : Int) * (-3 : Int) ^ j) (theta ^ 2 * theta ^ j) := by
          unfold binomTerm; exact scale_mul_right _ _ _
        rw [hscale]
        apply dvd_scale_c
        cases j with
        | zero => omega
        | succ j' =>
          refine ⟨-(choose k (j' + 1) : Int) * (-3 : Int) ^ j', ?_⟩
          rw [Int.pow_succ]; grind
      have hhead : (sum_range (fun j => theta ^ 2 * binomTerm k j) 1).c = 1 := by
        simp only [sum_range, binomTerm, zero_add]
        rw [scale_mul_right]
        show ((choose k 0 : Int) * (-3 : Int) ^ 0) * (theta ^ 2 * theta ^ 0).c = 1
        have h1 : (theta ^ 2 * theta ^ 0).c = 1 := by decide
        rw [h1]; simp [choose]
      rw [hc0, hhead] at htail
      rcases htail with ⟨q, hq⟩; omega
  · rintro (rfl | rfl | rfl) <;> decide

/-! ### 5. Complete Solution of the Cubic Thue Equation & Exclusion of Even `W_5(y) = v^3` -/

/-- **Complete Solution of the Entry 035 Cubic Thue Equation**:
    `A^3 + 3 A^2 B + 6 A B^2 + 3 B^3 = -1 ↔ (A, B) ∈ {(-1, 0), (-1, 1), (2, -3)}`. -/
theorem thue_W5_all_solutions (A B : Int) :
    A ^ 3 + 3 * A ^ 2 * B + 6 * A * B ^ 2 + 3 * B ^ 3 = -1 ↔
    (A = -1 ∧ B = 0) ∨ (A = -1 ∧ B = 1) ∨ (A = 2 ∧ B = -3) := by
  constructor
  · intro heq
    let v : ZTheta := ⟨-(A + B), B, 0⟩
    have hn : norm v = 1 := by
      dsimp only [v]; unfold norm
      simp only [Int.pow_succ, Int.pow_zero] at heq
      grind
    rcases ztheta_unit_is_pow v hn with ⟨n, hvn⟩ | ⟨n, hvn⟩
    · have hc0 : (theta ^ n).c = 0 := by rw [← hvn]
      rcases (theta_pow_c_eq_zero_iff n).mp hc0 with rfl | rfl | rfl
      · have ha : -(A + B) = 1 := congrArg ZTheta.a hvn
        have hb : B = 0 := congrArg ZTheta.b hvn
        left; omega
      · have ha : -(A + B) = 0 := congrArg ZTheta.a hvn
        have hb : B = 1 := congrArg ZTheta.b hvn
        right; left; omega
      · have ha : -(A + B) = 1 := by rw [theta_cube] at hvn; exact congrArg ZTheta.a hvn
        have hb : B = -3 := by rw [theta_cube] at hvn; exact congrArg ZTheta.b hvn
        right; right; omega
    · exfalso
      have hc0 : (thetaInv ^ (n + 1)).c = 0 := by rw [← hvn]
      exact thetaInv_pow_c_ne_zero n hc0
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- **Complete Characterization of `W_5(y) = v^3` Solutions from Entry 035's Thue System**:
    the ONLY integer `y` satisfying the Entry 035 Thue system is `y = 1 ∨ y = -1`. -/
theorem W5_thue_implies_y_pm_one {y A B : Int}
    (hthue : A ^ 3 + 3 * A ^ 2 * B + 6 * A * B ^ 2 + 3 * B ^ 3 = -1)
    (hy : 4 * y ^ 2 - 2 = 3 * A ^ 2 * B + 3 * A * B ^ 2 + 2 * B ^ 3) :
    y = 1 ∨ y = -1 := by
  rcases (thue_W5_all_solutions A B).mp hthue with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- (A, B) = (-1, 0) → 4 y^2 - 2 = 0, impossible!
    have h4 : 4 * y ^ 2 = 2 := by omega
    have : (4 * y ^ 2) % 4 = 0 := by
      have : 4 * y ^ 2 = 4 * (y ^ 2) := rfl
      exact Int.mul_emod_right 4 _
    omega
  · -- (A, B) = (-1, 1) → 4 y^2 - 2 = 2 → y^2 = 1 → y = ±1
    have hsq : y ^ 2 = 1 := by omega
    have h1 : (y.natAbs * y.natAbs : Nat) = 1 := by
      have : ((y.natAbs * y.natAbs : Nat) : Int) = y ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
    have := Nat.eq_one_of_mul_eq_one_right h1
    omega
  · -- (A, B) = (2, -3) → 4 y^2 - 2 = -36 → 4 y^2 = -34 < 0, impossible!
    have := int_pow2_nonneg y
    omega

/-- **Unconditional Exclusion for Even `y`**:
    no even integer `y` can satisfy Entry 035's Thue system (hence for EVERY even `y` with
    `5 ∤ y`, `W_5(y) = 16 y^4 - 20 y^2 + 5` is NEVER a cube!). -/
theorem W5_thue_no_even_y {y A B : Int} (hy_even : 2 ∣ y)
    (hthue : A ^ 3 + 3 * A ^ 2 * B + 6 * A * B ^ 2 + 3 * B ^ 3 = -1)
    (hy : 4 * y ^ 2 - 2 = 3 * A ^ 2 * B + 3 * A * B ^ 2 + 2 * B ^ 3) : False := by
  rcases W5_thue_implies_y_pm_one hthue hy with rfl | rfl <;>
    (rcases hy_even with ⟨k, hk⟩; omega)

end ZTheta

#print axioms ZTheta.ztheta_unit_is_pow
#print axioms ZTheta.thetaInv_pow_c_ne_zero
#print axioms ZTheta.theta_pow_c_eq_zero_iff
#print axioms ZTheta.thue_W5_all_solutions
#print axioms ZTheta.W5_thue_implies_y_pm_one
#print axioms ZTheta.W5_thue_no_even_y

end W5CubicThueComplete


/-! ============================================================================
    Source part: Q5CubicThueComplete.lean
    ============================================================================ -/


/-
  Q5CubicThueComplete.lean
  ------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Complete, unconditional solution of the `5 ∣ y` branch of the degree-5 Chebyshev quotient
  cube equation (Entry 039):
    `Q_5(z) = 2000 * z ^ 4 - 100 * z ^ 2 + 1 = v ^ 3`
  proving that `z = 0` is the ONLY integer solution.

  Proof architecture (100% self-contained):
  1. Part 1 (`ZPhi`, `φ^2 = φ + 1`): Norm-Euclidean UFD, coprime cubic splitting, and complete
     unit descent modulo cubes (`u = ε_0 * c^3`, `ε_0 ∈ {1, φ, φ⁻¹}`). For
     `α = (1 - 20 z^2) + (40 z^2 - 1) φ`, we have `α + conj α = 1` (hence `Coprime α (conj α)`
     immediately) and `α * conj α = (-v)^3`. Both `ε_0 = 1` and `ε_0 = φ` are eliminated
     unconditionally by parity, leaving `ε_0 = φ⁻¹` and the cubic Thue system
       `-A^3 + 6 A^2 B + 3 A B^2 + 3 B^3 = 1`
       `40 z^2 - 1 = A^3 + 3 A B^2 + B^3`.
  2. Part 2 (`ZTheta`, `θ^3 = 1 - 3θ`): Pure-integer fundamental-unit descent via exact
     integer Cholesky sum-of-squares certificates (zero `Real` analysis), elementary positivity
     induction ruling out all negative powers `(θ⁻¹)^(n + 1)` via `2 b < c`, and Skolem's
     3-adic method on `θ^(3k + r) = θ^r (1 - 3θ)^k` proving `2 b - c = 0 ↔ n = 0`.
     Embedding `(A, B) ↦ ⟨-A + 6 B, B, 2 B⟩` yields the unique solution `(A, B) = (-1, 0)`.
  3. Part 3 (Final theorems): Substituting `(A, B) = (-1, 0)` into `40 z^2 - 1 = A^3 + 3 A B^2 + B^3`
     gives `40 z^2 = 0`, hence `z = 0`.

  Main theorems (all verified over standard axioms `[propext, Classical.choice, Quot.sound]`):
  1. `thue_Q5_unique_solution`:
     `-A ^ 3 + 6 * A ^ 2 * B + 3 * A * B ^ 2 + 3 * B ^ 3 = 1 ↔ A = -1 ∧ B = 0`.
  2. `Q5_cube_implies_z_zero`:
     `2000 * z ^ 4 - 100 * z ^ 2 + 1 = v ^ 3 → z = 0`.
  3. `Q5_cube_no_nonzero_z`:
     `z ≠ 0 → 2000 * z ^ 4 - 100 * z ^ 2 + 1 ≠ v ^ 3`.
-/

namespace Q5CubicThueComplete

/-! ============================================================================
    PART 1: Golden-Ratio Ring `Z[φ]` (`φ^2 = φ + 1`) and Cubic Thue Reduction
    ============================================================================ -/

@[ext]
structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZPhi

def zero : ZPhi := ⟨0, 0⟩
def one  : ZPhi := ⟨1, 0⟩
def phi  : ZPhi := ⟨0, 1⟩
def phiInv : ZPhi := ⟨-1, 1⟩
def ofInt (n : Int) : ZPhi := ⟨n, 0⟩
def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZPhi) : ZPhi := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def conj (x : ZPhi) : ZPhi := ⟨x.a + x.b, -x.b⟩
def norm (x : ZPhi) : Int := x.a * x.a + x.a * x.b - x.b * x.b
def natNorm (x : ZPhi) : Nat := (norm x).natAbs

def pow (x : ZPhi) : Nat → ZPhi
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero ZPhi := ⟨zero⟩
instance : One ZPhi := ⟨one⟩
instance : Add ZPhi := ⟨add⟩
instance : Neg ZPhi := ⟨neg⟩
instance : Sub ZPhi := ⟨sub⟩
instance : Mul ZPhi := ⟨mul⟩
instance : HPow ZPhi Nat ZPhi := ⟨pow⟩

local macro "zphi_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    Neg.neg, OfNat.ofNat, Zero.zero, One.one, mul, add, sub, neg, zero, one, conj, ofInt, norm] <;> grind))

theorem mul_comm (x y : ZPhi) : x * y = y * x := by zphi_ring
theorem mul_assoc (x y z : ZPhi) : (x * y) * z = x * (y * z) := by zphi_ring
theorem one_mul (x : ZPhi) : (1 : ZPhi) * x = x := by zphi_ring
theorem mul_one (x : ZPhi) : x * (1 : ZPhi) = x := by rw [mul_comm, one_mul]
theorem zero_mul (x : ZPhi) : (0 : ZPhi) * x = 0 := by zphi_ring
theorem mul_zero (x : ZPhi) : x * (0 : ZPhi) = 0 := by rw [mul_comm, zero_mul]
theorem mul_add (x y z : ZPhi) : x * (y + z) = x * y + x * z := by zphi_ring
theorem add_mul (x y z : ZPhi) : (x + y) * z = x * z + y * z := by zphi_ring
theorem mul_sub (x y z : ZPhi) : x * (y - z) = x * y - x * z := by zphi_ring
theorem sub_mul (x y z : ZPhi) : (x - y) * z = x * z - y * z := by zphi_ring
theorem add_comm (x y : ZPhi) : x + y = y + x := by zphi_ring
theorem sub_add_cancel (x y : ZPhi) : (x - y) + y = x := by zphi_ring
theorem ofInt_mul (m n : Int) : ofInt m * ofInt n = ofInt (m * n) := by zphi_ring

theorem ofInt_pow (m : Int) : ∀ n : Nat, (ofInt m) ^ n = ofInt (m ^ n)
  | 0 => by rw [Int.pow_zero]; rfl
  | n + 1 => by
    have ih : pow (ofInt m) n = ofInt (m ^ n) := ofInt_pow m n
    show mul (pow (ofInt m) n) (ofInt m) = ofInt (m ^ (n + 1))
    rw [ih, Int.pow_succ]; exact ofInt_mul (m ^ n) m

theorem pow_zero (x : ZPhi) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZPhi) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZPhi) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]
theorem pow_two (x : ZPhi) : x ^ 2 = x * x := by rw [pow_succ, pow_one]
theorem pow_three (x : ZPhi) : x ^ 3 = x * x * x := by rw [pow_succ, pow_two]

theorem mul_pow (x y : ZPhi) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by rw [pow_zero, pow_zero, pow_zero, one_mul]
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow x y n]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc (y ^ n) x y, mul_comm (y ^ n) x, mul_assoc]

theorem norm_mul (x y : ZPhi) : norm (x * y) = norm x * norm y := by
  show (x.a * y.a + x.b * y.b) * (x.a * y.a + x.b * y.b) +
       (x.a * y.a + x.b * y.b) * (x.a * y.b + x.b * y.a + x.b * y.b) -
       (x.a * y.b + x.b * y.a + x.b * y.b) * (x.a * y.b + x.b * y.a + x.b * y.b) =
       (x.a * x.a + x.a * x.b - x.b * x.b) * (y.a * y.a + y.a * y.b - y.b * y.b)
  grind

theorem natNorm_mul (x y : ZPhi) : natNorm (x * y) = natNorm x * natNorm y := by
  unfold natNorm; rw [norm_mul, Int.natAbs_mul]

theorem natNorm_one : natNorm 1 = 1 := rfl
theorem natNorm_zero : natNorm 0 = 0 := rfl

theorem mul_conj (x : ZPhi) : x * conj x = ofInt (norm x) := by zphi_ring

/-- `a^2 + a b - b^2 = 0 → a = 0 ∧ b = 0` (irrationality of `√5`, by descent on `|b|`). -/
theorem norm_eq_zero_imp : ∀ (n : Nat) (a b : Int), Int.natAbs b = n →
    a * a + a * b - b * b = 0 → a = 0 ∧ b = 0 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hbn h0
    by_cases hb : b = 0
    · subst hb
      have ha0 : a * a = 0 := by omega
      by_cases ha : a = 0
      · exact ⟨ha, rfl⟩
      · exfalso
        have hpos := Int.natAbs_pos.mpr ha
        have h1 : (a * a).natAbs = a.natAbs * a.natAbs := Int.natAbs_mul a a
        rw [ha0] at h1
        have := Nat.mul_pos hpos hpos
        omega
    · exfalso
      let c := 2 * a + b
      have hc_sq : c * c = 5 * (b * b) := by dsimp only [c]; grind
      have h5_c : (5 : Int) ∣ c := by
        let q := c / 5; let r := c % 5
        have hq : c = 5 * q + r := by have := Int.emod_add_mul_ediv c 5; omega
        have hr : 0 ≤ r ∧ r < 5 := ⟨Int.emod_nonneg c (by decide), Int.emod_lt_of_pos c (by decide)⟩
        have hmod : (r * r) % 5 = 0 := by
          have : c * c = 5 * (5 * q * q + 2 * q * r) + r * r := by rw [hq]; grind
          have h0' : (c * c) % 5 = 0 := by rw [hc_sq]; exact Int.mul_emod_right 5 _
          rw [this, Int.mul_add_emod_self_left] at h0'; exact h0'
        have hr0 : r = 0 := by
          have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases this with h | h | h | h | h <;> rw [h] at hmod <;> omega
        exact ⟨q, by omega⟩
      rcases h5_c with ⟨c1, hc1⟩
      have hb_sq : b * b = 5 * (c1 * c1) := by
        have : 5 * (5 * (c1 * c1)) = 5 * (b * b) := by rw [← hc_sq, hc1]; grind
        omega
      have h5_b : (5 : Int) ∣ b := by
        let q := b / 5; let r := b % 5
        have hq : b = 5 * q + r := by have := Int.emod_add_mul_ediv b 5; omega
        have hr : 0 ≤ r ∧ r < 5 := ⟨Int.emod_nonneg b (by decide), Int.emod_lt_of_pos b (by decide)⟩
        have hmod : (r * r) % 5 = 0 := by
          have : b * b = 5 * (5 * q * q + 2 * q * r) + r * r := by rw [hq]; grind
          have h0' : (b * b) % 5 = 0 := by rw [hb_sq]; exact Int.mul_emod_right 5 _
          rw [this, Int.mul_add_emod_self_left] at h0'; exact h0'
        have hr0 : r = 0 := by
          have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases this with h | h | h | h | h <;> rw [h] at hmod <;> omega
        exact ⟨q, by omega⟩
      rcases h5_b with ⟨b1, hb1⟩
      have h5_a : (5 : Int) ∣ a := by
        have h2a : 2 * a = 5 * (c1 - b1) := by
          have : 2 * a + b = 5 * c1 := hc1
          rw [hb1] at this; omega
        let q := a / 5; let r := a % 5
        have hq : a = 5 * q + r := by have := Int.emod_add_mul_ediv a 5; omega
        have hr : 0 ≤ r ∧ r < 5 := ⟨Int.emod_nonneg a (by decide), Int.emod_lt_of_pos a (by decide)⟩
        have : (2 * r) % 5 = 0 := by
          have h1 : (2 * a) % 5 = 0 := by rw [h2a]; exact Int.mul_emod_right 5 _
          have h2 : 2 * a = 5 * (2 * q) + 2 * r := by rw [hq]; grind
          rw [h2, Int.mul_add_emod_self_left] at h1; exact h1
        have hr0 : r = 0 := by
          have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases this with h | h | h | h | h <;> rw [h] at this <;> omega
        exact ⟨q, by omega⟩
      rcases h5_a with ⟨a1, ha1⟩
      have hlt : Int.natAbs b1 < n := by
        have hpos : 0 < Int.natAbs b := Int.natAbs_pos.mpr hb
        have heq : Int.natAbs b = 5 * Int.natAbs b1 := by rw [hb1, Int.natAbs_mul]; rfl
        omega
      have h0' : a1 * a1 + a1 * b1 - b1 * b1 = 0 := by
        have : 25 * (a1 * a1 + a1 * b1 - b1 * b1) = 0 := by rw [ha1, hb1] at h0; grind
        omega
      have ⟨_, hb1_0⟩ := ih (Int.natAbs b1) hlt a1 b1 rfl h0'
      rw [hb1_0] at hb1; exact hb (by omega)

theorem natNorm_eq_zero_iff (x : ZPhi) : natNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hn0 : norm x = 0 := Int.natAbs_eq_zero.mp h
    have ⟨ha, hb⟩ := norm_eq_zero_imp x.b.natAbs x.a x.b rfl hn0
    ext <;> assumption
  · rintro rfl; rfl

theorem mul_eq_zero_iff (x y : ZPhi) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have hn : natNorm x * natNorm y = 0 := by rw [← natNorm_mul, h, natNorm_zero]
    rcases Nat.mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((natNorm_eq_zero_iff x).mp hx)
    · exact Or.inr ((natNorm_eq_zero_iff y).mp hy)
  · rintro (rfl | rfl)
    · exact zero_mul _
    · exact mul_zero _

theorem mul_left_cancel {a b c : ZPhi} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have hsub : a * (b - c) = 0 := by
    rw [mul_sub, h]
    ext <;> show _ - _ = 0 <;> omega
  rcases (mul_eq_zero_iff a (b - c)).mp hsub with ha0 | hbc
  · exact absurd ha0 ha
  · have := sub_add_cancel b c
    rw [hbc] at this
    ext
    · have h1 := congrArg ZPhi.a this; show b.a = c.a; exact h1.symm.trans (Int.zero_add c.a)
    · have h2 := congrArg ZPhi.b this; show b.b = c.b; exact h2.symm.trans (Int.zero_add c.b)

/-! ### 1.2 Units, Divisibility, and Norm-Euclidean Division in `Z[φ]` -/

def IsUnit (u : ZPhi) : Prop := ∃ v : ZPhi, u * v = 1
def Dvd (a b : ZPhi) : Prop := ∃ c : ZPhi, b = a * c
def Coprime (a b : ZPhi) : Prop := ∀ d : ZPhi, Dvd d a → Dvd d b → IsUnit d
def Irred (p : ZPhi) : Prop :=
  1 < natNorm p ∧ ∀ a b : ZPhi, p = a * b → IsUnit a ∨ IsUnit b

theorem isUnit_iff_natNorm_eq_one (u : ZPhi) : IsUnit u ↔ natNorm u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have h1 : natNorm u * natNorm v = 1 := by rw [← natNorm_mul, hv, natNorm_one]
    exact Nat.eq_one_of_mul_eq_one_right h1
  · intro h1
    have hnorm : norm u = 1 ∨ norm u = -1 := by
      have : Int.natAbs (norm u) = 1 := h1
      omega
    rcases hnorm with hp | hn
    · refine ⟨conj u, ?_⟩
      rw [mul_conj, hp]; rfl
    · refine ⟨neg (conj u), ?_⟩
      have hmul : u * neg (conj u) = neg (u * conj u) := by zphi_ring
      rw [hmul, mul_conj, hn]; ext <;> decide

theorem isUnit_mul {u v : ZPhi} (hu : IsUnit u) (hv : IsUnit v) : IsUnit (u * v) := by
  rw [isUnit_iff_natNorm_eq_one] at hu hv ⊢
  rw [natNorm_mul, hu, hv]

theorem dvd_refl (a : ZPhi) : Dvd a a := ⟨1, (mul_one a).symm⟩
theorem dvd_trans {a b c : ZPhi} (h1 : Dvd a b) (h2 : Dvd b c) : Dvd a c := by
  rcases h1 with ⟨k1, rfl⟩; rcases h2 with ⟨k2, rfl⟩; exact ⟨k1 * k2, mul_assoc _ _ _⟩
theorem dvd_mul_right (a b : ZPhi) : Dvd a (a * b) := ⟨b, rfl⟩
theorem dvd_mul_left (a b : ZPhi) : Dvd b (a * b) := ⟨a, mul_comm a b⟩
theorem dvd_add {d a b : ZPhi} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a + b) := by
  rcases ha with ⟨k1, rfl⟩; rcases hb with ⟨k2, rfl⟩; exact ⟨k1 + k2, (mul_add _ _ _).symm⟩

def nearestDiv (n d : Int) : Int :=
  if 0 < d then (n + d / 2) / d else -((n + (-d) / 2) / (-d))

theorem nearestDiv_spec (n d : Int) (hd : d ≠ 0) :
    2 * Int.natAbs (n - d * nearestDiv n d) ≤ Int.natAbs d := by
  unfold nearestDiv
  by_cases hpos : 0 < d
  · simp only [hpos, ite_true]
    have hrem := Int.emod_add_mul_ediv (n + d / 2) d
    have hlo : 0 ≤ (n + d / 2) % d := Int.emod_nonneg _ (by omega)
    have hhi : (n + d / 2) % d < d := Int.emod_lt_of_pos _ hpos
    omega
  · simp only [hpos, ite_false]
    have hpos' : 0 < -d := by omega
    have hrem := Int.emod_add_mul_ediv (n + (-d) / 2) (-d)
    have hlo : 0 ≤ (n + (-d) / 2) % (-d) := Int.emod_nonneg _ (by omega)
    have hhi : (n + (-d) / 2) % (-d) < -d := Int.emod_lt_of_pos _ hpos'
    have hmul : d * -((n + (-d) / 2) / (-d)) = (-d) * ((n + (-d) / 2) / (-d)) := by grind
    rw [hmul]; omega

theorem zphi_euclid_div (α β : ZPhi) (hβ : β ≠ 0) :
    ∃ q r : ZPhi, α = β * q + r ∧ natNorm r < natNorm β := by
  let d : Int := norm β
  have hd_ne : d ≠ 0 := by
    intro h0; exact hβ ((natNorm_eq_zero_iff β).mp (by unfold natNorm; dsimp only [d] at h0; rw [h0]; rfl))
  have hd_abs_pos : 0 < Int.natAbs d := Int.natAbs_pos.mpr hd_ne
  let γ : ZPhi := α * conj β
  let qa : Int := nearestDiv γ.a d
  let qb : Int := nearestDiv γ.b d
  let q : ZPhi := ⟨qa, qb⟩
  let r : ZPhi := α - β * q
  refine ⟨q, r, ?_, ?_⟩
  · rw [add_comm]; exact (sub_add_cancel α (β * q)).symm
  · let u : Int := γ.a - d * qa
    let v : Int := γ.b - d * qb
    have hu : 2 * Int.natAbs u ≤ Int.natAbs d := nearestDiv_spec γ.a d hd_ne
    have hv : 2 * Int.natAbs v ≤ Int.natAbs d := nearestDiv_spec γ.b d hd_ne
    have hr_conj : r * conj β = ⟨u, v⟩ := by
      have h1 : r * conj β = γ - (β * conj β) * q := by
        dsimp only [r, γ]
        rw [sub_mul]
        congr 1
        rw [mul_assoc, mul_comm q (conj β), ← mul_assoc]
      rw [h1, mul_conj]
      ext
      · show γ.a - (d * qa + 0 * qb) = γ.a - d * qa; grind
      · show γ.b - (d * qb + 0 * qa + 0 * qb) = γ.b - d * qb; grind
    have hnorm_eq : natNorm r * Int.natAbs d = Int.natAbs (u * u + u * v - v * v) := by
      have h1 : natNorm (r * conj β) = natNorm ⟨u, v⟩ := congrArg natNorm hr_conj
      rw [natNorm_mul] at h1
      have hconj : natNorm (conj β) = Int.natAbs d := by
        unfold natNorm norm conj
        dsimp only [d, norm]
        have : (β.a + β.b) * (β.a + β.b) + (β.a + β.b) * -β.b - -β.b * -β.b =
               β.a * β.a + β.a * β.b - β.b * β.b := by grind
        rw [this]
      rw [hconj] at h1
      exact h1
    have hbound : 4 * Int.natAbs (u * u + u * v - v * v) ≤ 3 * (Int.natAbs d * Int.natAbs d) := by
      have h2u_sq : (2 * Int.natAbs u) * (2 * Int.natAbs u) ≤ Int.natAbs d * Int.natAbs d :=
        Nat.mul_le_mul hu hu
      have h2v_sq : (2 * Int.natAbs v) * (2 * Int.natAbs v) ≤ Int.natAbs d * Int.natAbs d :=
        Nat.mul_le_mul hv hv
      have h2uv : (2 * Int.natAbs u) * (2 * Int.natAbs v) ≤ Int.natAbs d * Int.natAbs d :=
        Nat.mul_le_mul hu hv
      have h4u : 4 * (u * u) = ((2 * Int.natAbs u) * (2 * Int.natAbs u) : Nat) := by
        have h1 : ((Int.natAbs u * Int.natAbs u : Nat) : Int) = u * u := Int.natAbs_mul_self
        have h2 : (2 * Int.natAbs u) * (2 * Int.natAbs u) = 4 * (Int.natAbs u * Int.natAbs u) := by grind
        rw [h2, Int.natCast_mul, h1]; rfl
      have h4v : 4 * (v * v) = ((2 * Int.natAbs v) * (2 * Int.natAbs v) : Nat) := by
        have h1 : ((Int.natAbs v * Int.natAbs v : Nat) : Int) = v * v := Int.natAbs_mul_self
        have h2 : (2 * Int.natAbs v) * (2 * Int.natAbs v) = 4 * (Int.natAbs v * Int.natAbs v) := by grind
        rw [h2, Int.natCast_mul, h1]; rfl
      have h4uv_abs : Int.natAbs (4 * (u * v)) = (2 * Int.natAbs u) * (2 * Int.natAbs v) := by
        rw [Int.natAbs_mul, Int.natAbs_mul]
        show 4 * (Int.natAbs u * Int.natAbs v) = (2 * Int.natAbs u) * (2 * Int.natAbs v); grind
      have h4_eq : 4 * Int.natAbs (u * u + u * v - v * v) = Int.natAbs (4 * (u * u) + 4 * (u * v) - 4 * (v * v)) := by
        have : 4 * (u * u + u * v - v * v) = 4 * (u * u) + 4 * (u * v) - 4 * (v * v) := by grind
        rw [← this, Int.natAbs_mul]; rfl
      rw [h4_eq]
      omega
    have hdd_pos : 0 < Int.natAbs d * Int.natAbs d := Nat.mul_pos hd_abs_pos hd_abs_pos
    have hlt4 : 4 * (natNorm r * Int.natAbs d) < 4 * (Int.natAbs d * Int.natAbs d) := by
      rw [hnorm_eq]; omega
    have hlt : natNorm r * Int.natAbs d < Int.natAbs d * Int.natAbs d := by omega
    by_cases hlt' : natNorm r < Int.natAbs d
    · exact hlt'
    · exfalso
      have hle : Int.natAbs d ≤ natNorm r := by omega
      have := Nat.mul_le_mul_right (Int.natAbs d) hle
      omega

/-! ### 1.3 Bézout, Irreducible = Prime, and Coprime Cubic Splitting in `Z[φ]` -/

theorem zphi_bezout : ∀ (n : Nat) (a b : ZPhi), natNorm b = n →
    ∃ g s t : ZPhi, g = s * a + t * b ∧ Dvd g a ∧ Dvd g b := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hbn
    by_cases hb0 : b = 0
    · subst hb0
      refine ⟨a, 1, 0, ?_, dvd_refl a, ⟨0, (mul_zero a).symm⟩⟩
      rw [one_mul, zero_mul]
      ext <;> show _ = _ + 0 <;> omega
    · rcases zphi_euclid_div a b hb0 with ⟨q, r, hqr, hrlt⟩
      rw [hbn] at hrlt
      rcases ih (natNorm r) hrlt b r rfl with ⟨g, s, t, hgst, hgb, hgr⟩
      refine ⟨g, t, s - t * q, ?_, ?_, hgb⟩
      · have hr_eq : r = a - b * q := by
          rw [hqr, add_comm]
          ext <;> show _ = (_ + _) - _ <;> omega
        rw [hgst, hr_eq, mul_sub, sub_mul]; zphi_ring
      · rw [hqr]
        exact dvd_add (dvd_trans hgb (dvd_mul_right b q)) hgr

theorem zphi_coprime_bezout {a b : ZPhi} (hcop : Coprime a b) :
    ∃ s t : ZPhi, s * a + t * b = 1 := by
  rcases zphi_bezout (natNorm b) a b rfl with ⟨g, s, t, hgst, hga, hgb⟩
  have hg_unit : IsUnit g := hcop g hga hgb
  rcases hg_unit with ⟨gInv, hgInv⟩
  refine ⟨gInv * s, gInv * t, ?_⟩
  calc (gInv * s) * a + (gInv * t) * b
      = gInv * (s * a + t * b) := by rw [mul_add, mul_assoc, mul_assoc]
    _ = gInv * g := by rw [hgst]
    _ = 1 := by rw [mul_comm, hgInv]

theorem zphi_euclid_lemma {a b c : ZPhi} (hcop : Coprime a b) (h : Dvd a (b * c)) : Dvd a c := by
  rcases zphi_coprime_bezout hcop with ⟨s, t, hst⟩
  rcases h with ⟨k, hk⟩
  refine ⟨s * c + t * k, ?_⟩
  calc c = 1 * c := (one_mul c).symm
    _ = (s * a + t * b) * c := by rw [hst]
    _ = s * a * c + t * (b * c) := by rw [add_mul]; congr 1; rw [mul_assoc]
    _ = s * a * c + t * (a * k) := by rw [hk]
    _ = a * (s * c + t * k) := by zphi_ring

theorem zphi_coprime_of_irred_not_dvd {p a : ZPhi} (hp : Irred p) (hndvd : ¬ Dvd p a) :
    Coprime p a := by
  intro d hdp hda
  rcases hdp with ⟨c, hc⟩
  rcases hp.2 d c hc with hdu | hcu
  · exact hdu
  · exfalso
    rcases hcu with ⟨cInv, hcInv⟩
    have hpd : Dvd p d := ⟨cInv, by rw [hc, mul_assoc, hcInv, mul_one]⟩
    exact hndvd (dvd_trans hpd hda)

theorem zphi_irred_dvd_mul {p a b : ZPhi} (hp : Irred p) (h : Dvd p (a * b)) :
    Dvd p a ∨ Dvd p b := by
  by_cases ha : Dvd p a
  · exact Or.inl ha
  · exact Or.inr (zphi_euclid_lemma (zphi_coprime_of_irred_not_dvd hp ha) h)

theorem zphi_coprime_mul_left {a b c : ZPhi} (hab : Coprime a c) (hbc : Coprime b c) :
    Coprime (a * b) c := by
  intro d hdab hdc
  rcases zphi_coprime_bezout hab with ⟨s1, t1, h1⟩
  rcases zphi_coprime_bezout hbc with ⟨s2, t2, h2⟩
  have hprod : (s1 * s2) * (a * b) + (s1 * a * t2 + t1 * s2 * b + t1 * t2 * c) * c = 1 := by
    have : (s1 * a + t1 * c) * (s2 * b + t2 * c) = 1 := by rw [h1, h2, one_mul]
    rw [← this]; zphi_ring
  have hd1 : Dvd d 1 := by
    rw [← hprod]
    exact dvd_add (dvd_trans hdab (dvd_mul_left _ _)) (dvd_trans hdc (dvd_mul_left _ _))
  rcases hd1 with ⟨inv, hinv⟩
  exact ⟨inv, hinv.symm⟩

theorem zphi_coprime_cube_left {a c : ZPhi} (hac : Coprime a c) : Coprime (a ^ 3) c := by
  rw [pow_three]
  exact zphi_coprime_mul_left (zphi_coprime_mul_left hac hac) hac

theorem zphi_exists_irred_factor : ∀ (n : Nat) (z : ZPhi), natNorm z = n → 1 < n →
    ∃ p : ZPhi, Irred p ∧ Dvd p z := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hzn h1
    by_cases hirr : Irred z
    · exact ⟨z, hirr, dvd_refl z⟩
    · have hdecomp : ∃ a b : ZPhi, z = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
        apply Classical.byContradiction
        intro hno
        apply hirr
        refine ⟨by rw [hzn]; exact h1, fun a b hab => ?_⟩
        apply Classical.byContradiction
        intro hneither
        apply hno
        exact ⟨a, b, hab, fun ha => hneither (Or.inl ha), fun hb => hneither (Or.inr hb)⟩
      rcases hdecomp with ⟨a, b, hab, hna, hnb⟩
      have hna1 : natNorm a ≠ 1 := fun h => hna ((isUnit_iff_natNorm_eq_one a).mpr h)
      have hnb1 : natNorm b ≠ 1 := fun h => hnb ((isUnit_iff_natNorm_eq_one b).mpr h)
      have hmul : natNorm a * natNorm b = n := by rw [← natNorm_mul, ← hab, hzn]
      have hna0 : natNorm a ≠ 0 := by intro h0; rw [h0, Nat.zero_mul] at hmul; omega
      have hnb0 : natNorm b ≠ 0 := by intro h0; rw [h0, Nat.mul_zero] at hmul; omega
      have ha_gt1 : 1 < natNorm a := by omega
      have ha_lt : natNorm a < n := by
        have hb_ge2 : 2 ≤ natNorm b := by omega
        have := Nat.mul_le_mul_left (natNorm a) hb_ge2
        omega
      rcases ih (natNorm a) ha_lt a rfl ha_gt1 with ⟨p, hp, hpa⟩
      exact ⟨p, hp, dvd_trans hpa ⟨b, hab⟩⟩

theorem zphi_coprime_of_dvd_left {a a' b : ZPhi} (hd : Dvd a' a) (hcop : Coprime a b) :
    Coprime a' b :=
  fun d hda' hdb => hcop d (dvd_trans hda' hd) hdb

theorem zphi_coprime_mul_eq_cube :
    ∀ (n : Nat) (a b c : ZPhi), natNorm a = n → c ≠ 0 → Coprime a b → a * b = c ^ 3 →
      ∃ u α : ZPhi, IsUnit u ∧ a = u * α ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b c han hc0 hcop heq
    have ha0 : a ≠ 0 := by
      intro h; subst h; rw [zero_mul] at heq
      have : natNorm (c ^ 3) = 0 := by rw [← heq, natNorm_zero]
      rw [pow_three, natNorm_mul, natNorm_mul] at this
      have hc_n0 : natNorm c ≠ 0 := fun h0 => hc0 ((natNorm_eq_zero_iff c).mp h0)
      rcases Nat.mul_eq_zero.mp this with h1 | h2
      · rcases Nat.mul_eq_zero.mp h1 with h3 | h4 <;> exact hc_n0 (by assumption)
      · exact hc_n0 h2
    have han_pos : 0 < natNorm a := Nat.pos_of_ne_zero (fun h0 => ha0 ((natNorm_eq_zero_iff a).mp h0))
    by_cases ha1 : n = 1
    · refine ⟨a, 1, (isUnit_iff_natNorm_eq_one a).mpr (by omega), ?_⟩
      rw [pow_three, one_mul, one_mul, mul_one]
    · have hgt1 : 1 < n := by omega
      rcases zphi_exists_irred_factor n a han hgt1 with ⟨p, hp, hpa⟩
      have hp0 : p ≠ 0 := by
        intro h; subst h; have := hp.1; rw [natNorm_zero] at this; omega
      have hpc3 : Dvd p (c ^ 3) := dvd_trans hpa ⟨b, heq.symm⟩
      have hpc : Dvd p c := by
        rw [pow_three] at hpc3
        rcases zphi_irred_dvd_mul hp hpc3 with h2 | h1
        · rcases zphi_irred_dvd_mul hp h2 with h1' | h1' <;> exact h1'
        · exact h1
      rcases hpc with ⟨c', hc'⟩
      have hp3_ab : Dvd (p ^ 3) (a * b) := ⟨c' ^ 3, by rw [heq, hc', mul_pow]⟩
      have hp_ndvd_b : ¬ Dvd p b := by
        intro hpb
        have hpu : IsUnit p := hcop p hpa hpb
        have h1 := (isUnit_iff_natNorm_eq_one p).mp hpu
        have := hp.1; omega
      have hp3_cop_b : Coprime (p ^ 3) b :=
        zphi_coprime_cube_left (zphi_coprime_of_irred_not_dvd hp hp_ndvd_b)
      have hp3_a : Dvd (p ^ 3) a := by
        rw [mul_comm] at hp3_ab
        exact zphi_euclid_lemma hp3_cop_b hp3_ab
      rcases hp3_a with ⟨a', ha'⟩
      have hc'0 : c' ≠ 0 := by
        intro h0; subst h0; rw [mul_zero] at hc'; exact hc0 hc'
      have heq' : a' * b = c' ^ 3 := by
        have hp3_ne0 : p ^ 3 ≠ 0 := by
          rw [pow_three]
          intro h0
          rcases (mul_eq_zero_iff _ _).mp h0 with h2 | h1
          · rcases (mul_eq_zero_iff _ _).mp h2 with h | h <;> exact hp0 h
          · exact hp0 h1
        apply mul_left_cancel hp3_ne0
        calc p ^ 3 * (a' * b) = (p ^ 3 * a') * b := (mul_assoc _ _ _).symm
          _ = a * b := by rw [← ha']
          _ = c ^ 3 := heq
          _ = (p * c') ^ 3 := by rw [hc']
          _ = p ^ 3 * c' ^ 3 := mul_pow p c' 3
      have ha'_cop : Coprime a' b := zphi_coprime_of_dvd_left ⟨p ^ 3, by rw [ha', mul_comm]⟩ hcop
      have ha'_lt : natNorm a' < n := by
        have hnm : natNorm a = natNorm (p ^ 3) * natNorm a' := by rw [ha', natNorm_mul]
        have hp3_gt1 : 1 < natNorm (p ^ 3) := by
          rw [pow_three, natNorm_mul, natNorm_mul]
          have := hp.1
          have h2 : 2 * 2 ≤ natNorm p * natNorm p := Nat.mul_le_mul (by omega) (by omega)
          have h3 : 4 * 2 ≤ (natNorm p * natNorm p) * natNorm p := Nat.mul_le_mul h2 (by omega)
          omega
        have ha'_pos : 0 < natNorm a' := by
          by_cases h0 : natNorm a' = 0
          · rw [h0, Nat.mul_zero] at hnm; omega
          · omega
        have := Nat.mul_le_mul_right (natNorm a') (by omega : 2 ≤ natNorm (p ^ 3))
        omega
      rcases ih (natNorm a') ha'_lt a' b c' rfl hc'0 ha'_cop heq' with ⟨u, α, hu, ha'_eq⟩
      refine ⟨u, p * α, hu, ?_⟩
      rw [ha', ha'_eq, mul_pow]
      rw [← mul_assoc, mul_comm (p ^ 3) u, mul_assoc]

/-! ### 1.4 Complete Unit Descent Modulo Cubes in `Z[φ]` -/

theorem phi_mul_inv : phi * phiInv = 1 := by ext <;> decide
theorem phiInv_mul : phiInv * phi = 1 := by ext <;> decide

theorem unit_step_phi_mod_cubes {ε0 c : ZPhi} (hε : ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) :
    ∃ ε1 c1 : ZPhi, (ε1 = 1 ∨ ε1 = phi ∨ ε1 = phiInv) ∧ (ε0 * c ^ 3) * phi = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * phi = (ε0 * phi) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) phi, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨phi, c, Or.inr (Or.inl rfl), by rw [one_mul]⟩
  · refine ⟨phiInv, phi * c, Or.inr (Or.inr rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1
  · exact ⟨1, c, Or.inl rfl, by rw [phiInv_mul]⟩

theorem unit_step_phiInv_mod_cubes {ε0 c : ZPhi} (hε : ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) :
    ∃ ε1 c1 : ZPhi, (ε1 = 1 ∨ ε1 = phi ∨ ε1 = phiInv) ∧ (ε0 * c ^ 3) * phiInv = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * phiInv = (ε0 * phiInv) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) phiInv, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨phiInv, c, Or.inr (Or.inr rfl), by rw [one_mul]⟩
  · exact ⟨1, c, Or.inl rfl, by rw [phi_mul_inv]⟩
  · refine ⟨phi, phiInv * c, Or.inr (Or.inl rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1

theorem unit_neg_mod_cubes {ε0 c : ZPhi} (hε : ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) :
    ∃ ε1 c1 : ZPhi, (ε1 = 1 ∨ ε1 = phi ∨ ε1 = phiInv) ∧ neg (ε0 * c ^ 3) = ε1 * c1 ^ 3 := by
  refine ⟨ε0, neg c, hε, ?_⟩
  have hneg3 : (neg c) ^ 3 = neg (c ^ 3) := by
    rw [pow_three, pow_three]; zphi_ring
  rw [hneg3]; zphi_ring

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem zphi_unit_mod_cubes_aux : ∀ (n : Nat) (u : ZPhi), Int.natAbs u.a + Int.natAbs u.b = n →
    IsUnit u → ∃ ε0 c : ZPhi, (ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) ∧ u = ε0 * c ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hsz hu
    have hn1 : norm u = 1 ∨ norm u = -1 := by
      have : Int.natAbs (norm u) = 1 := (isUnit_iff_natNorm_eq_one u).mp hu
      omega
    have hnorm_eq : u.a * u.a + u.a * u.b - u.b * u.b = 1 ∨
                    u.a * u.a + u.a * u.b - u.b * u.b = -1 := hn1
    by_cases hb0 : u.b = 0
    · have ha1 : u.a = 1 ∨ u.a = -1 := by
        rw [hb0] at hnorm_eq
        have hsq : u.a * u.a = 1 := by
          have : 0 ≤ u.a * u.a := int_sq_nonneg u.a
          omega
        have : Int.natAbs u.a * Int.natAbs u.a = 1 := by
          have h1 : (u.a * u.a).natAbs = u.a.natAbs * u.a.natAbs := Int.natAbs_mul u.a u.a
          rw [hsq] at h1; exact h1.symm
        have := Nat.eq_one_of_mul_eq_one_right this
        omega
      rcases ha1 with ha | ha
      · exact ⟨1, 1, Or.inl rfl, by ext; exact ha; exact hb0⟩
      · refine ⟨1, neg 1, Or.inl rfl, ?_⟩
        ext
        · rw [ha]; decide
        · rw [hb0]; decide
    · by_cases hb_pos : 0 < u.b
      · by_cases ha0 : u.a = 0
        · have hb1 : u.b = 1 := by
            rw [ha0] at hnorm_eq
            have hsq : u.b * u.b = 1 := by
              have : 0 ≤ u.b * u.b := int_sq_nonneg u.b
              omega
            have : Int.natAbs u.b * Int.natAbs u.b = 1 := by
              have h1 : (u.b * u.b).natAbs = u.b.natAbs * u.b.natAbs := Int.natAbs_mul u.b u.b
              rw [hsq] at h1; exact h1.symm
            have := Nat.eq_one_of_mul_eq_one_right this
            omega
          exact ⟨phi, 1, Or.inr (Or.inl rfl), by ext; exact ha0; exact hb1⟩
        · by_cases ha_pos : 0 < u.a
          · by_cases hge : u.b ≤ u.a
            · have h11 : u.a = 1 ∧ u.b = 1 := by
                have hsq : u.b * u.b ≤ u.a * u.a := Int.mul_le_mul hge hge (by omega) (by omega)
                have hab : u.b * u.b ≤ u.a * u.b := Int.mul_le_mul_of_nonneg_right hge (by omega)
                have hbb : 1 ≤ u.b * u.b := by
                  have := Int.mul_le_mul (by omega : (1 : Int) ≤ u.b) (by omega : (1 : Int) ≤ u.b) (by decide) (by omega)
                  omega
                have hbb1 : u.b * u.b = 1 := by omega
                have hb1 : u.b = 1 := by
                  have h1 : (u.b * u.b).natAbs = u.b.natAbs * u.b.natAbs := Int.natAbs_mul u.b u.b
                  rw [hbb1] at h1
                  have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
                rw [hb1] at hnorm_eq
                have haa1 : u.a * u.a + u.a = 2 := by
                  have : 0 ≤ u.a * u.a := int_sq_nonneg u.a; omega
                have : u.a = 1 := by
                  by_cases h2 : 2 ≤ u.a
                  · have := Int.mul_le_mul h2 h2 (by decide) (by omega); omega
                  · omega
                exact ⟨this, hb1⟩
              refine ⟨phiInv, phi, Or.inr (Or.inr rfl), ?_⟩
              ext
              · rw [h11.1]; decide
              · rw [h11.2]; decide
            · let u' := u * phiInv
              have hu'_a : u'.a = u.b - u.a := by show u.a * (-1) + u.b * 1 = u.b - u.a; grind
              have hu'_b : u'.b = u.a := by show u.a * 1 + u.b * (-1) + u.b * 1 = u.a; grind
              have hlt : Int.natAbs u'.a + Int.natAbs u'.b < n := by rw [hu'_a, hu'_b]; omega
              have hu'_unit : IsUnit u' := isUnit_mul hu ⟨phi, phiInv_mul⟩
              rcases ih (Int.natAbs u'.a + Int.natAbs u'.b) hlt u' rfl hu'_unit with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_phi_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (phiInv * phi) := by rw [phiInv_mul]
                _ = u' * phi := (mul_assoc u phiInv phi).symm
                _ = (ε0 * c ^ 3) * phi := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
          · have ha_neg : u.a < 0 := by omega
            by_cases hle : -u.a ≤ u.b
            · have h11 : u.a = -1 ∧ u.b = 1 := by
                let c := -u.a
                have hc_pos : 0 < c := by omega
                have hcb : c ≤ u.b := hle
                have hnorm_c : c * c - c * u.b - u.b * u.b = 1 ∨ c * c - c * u.b - u.b * u.b = -1 := by
                  have : u.a * u.a + u.a * u.b - u.b * u.b = c * c - c * u.b - u.b * u.b := by
                    dsimp only [c]; grind
                  rwa [← this]
                have hcc : c * c ≤ c * u.b := Int.mul_le_mul_of_nonneg_left hcb (by omega)
                have hbb : 1 ≤ u.b * u.b := by
                  have := Int.mul_le_mul (by omega : (1 : Int) ≤ u.b) (by omega : (1 : Int) ≤ u.b) (by decide) (by omega)
                  omega
                have hbb1 : u.b * u.b = 1 := by omega
                have hb1 : u.b = 1 := by
                  have h1 : (u.b * u.b).natAbs = u.b.natAbs * u.b.natAbs := Int.natAbs_mul u.b u.b
                  rw [hbb1] at h1
                  have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
                exact ⟨by omega, hb1⟩
              exact ⟨phiInv, 1, Or.inr (Or.inr rfl), by ext; exact h11.1; exact h11.2⟩
            · let u' := u * phi
              have hu'_a : u'.a = u.b := by show u.a * 0 + u.b * 1 = u.b; grind
              have hu'_b : u'.b = u.a + u.b := by show u.a * 1 + u.b * 0 + u.b * 1 = u.a + u.b; grind
              have hlt : Int.natAbs u'.a + Int.natAbs u'.b < n := by rw [hu'_a, hu'_b]; omega
              have hu'_unit : IsUnit u' := isUnit_mul hu ⟨phiInv, phi_mul_inv⟩
              rcases ih (Int.natAbs u'.a + Int.natAbs u'.b) hlt u' rfl hu'_unit with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_phiInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (phi * phiInv) := by rw [phi_mul_inv]
                _ = u' * phiInv := (mul_assoc u phi phiInv).symm
                _ = (ε0 * c ^ 3) * phiInv := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
      · let v := neg u
        have hv_b : 0 < v.b := by show 0 < -u.b; omega
        have hv_unit : IsUnit v := by
          rw [isUnit_iff_natNorm_eq_one] at hu ⊢
          have : norm v = norm u := by unfold norm v neg; grind
          unfold natNorm; rw [this]; exact hu
        have hv_norm : v.a * v.a + v.a * v.b - v.b * v.b = 1 ∨
                       v.a * v.a + v.a * v.b - v.b * v.b = -1 := by
          have : norm v = norm u := by unfold norm v neg; grind
          change norm v = 1 ∨ norm v = -1
          rw [this]; exact hn1
        have hv_sz : Int.natAbs v.a + Int.natAbs v.b = n := by
          show Int.natAbs (-u.a) + Int.natAbs (-u.b) = n
          rw [Int.natAbs_neg, Int.natAbs_neg]; exact hsz
        have hv_res : ∃ ε0 c : ZPhi, (ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) ∧ v = ε0 * c ^ 3 := by
          by_cases ha0 : v.a = 0
          · have hb1 : v.b = 1 := by
              rw [ha0] at hv_norm
              have hsq : v.b * v.b = 1 := by have := int_sq_nonneg v.b; omega
              have h1 : (v.b * v.b).natAbs = v.b.natAbs * v.b.natAbs := Int.natAbs_mul v.b v.b
              rw [hsq] at h1; have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
            exact ⟨phi, 1, Or.inr (Or.inl rfl), by ext; exact ha0; exact hb1⟩
          · by_cases ha_pos : 0 < v.a
            · by_cases hge : v.b ≤ v.a
              · have h11 : v.a = 1 ∧ v.b = 1 := by
                  have hsq : v.b * v.b ≤ v.a * v.a := Int.mul_le_mul hge hge (by omega) (by omega)
                  have hab : v.b * v.b ≤ v.a * v.b := Int.mul_le_mul_of_nonneg_right hge (by omega)
                  have hbb : 1 ≤ v.b * v.b := by
                    have := Int.mul_le_mul (by omega : (1 : Int) ≤ v.b) (by omega : (1 : Int) ≤ v.b) (by decide) (by omega)
                    omega
                  have hbb1 : v.b * v.b = 1 := by omega
                  have hb1 : v.b = 1 := by
                    have h1 : (v.b * v.b).natAbs = v.b.natAbs * v.b.natAbs := Int.natAbs_mul v.b v.b
                    rw [hbb1] at h1; have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
                  rw [hb1] at hv_norm
                  have : v.a = 1 := by
                    by_cases h2 : 2 ≤ v.a
                    · have := Int.mul_le_mul h2 h2 (by decide) (by omega); omega
                    · omega
                  exact ⟨this, hb1⟩
                refine ⟨phiInv, phi, Or.inr (Or.inr rfl), ?_⟩
                ext
                · rw [h11.1]; decide
                · rw [h11.2]; decide
              · let v' := v * phiInv
                have hv'_a : v'.a = v.b - v.a := by show v.a * (-1) + v.b * 1 = v.b - v.a; grind
                have hv'_b : v'.b = v.a := by show v.a * 1 + v.b * (-1) + v.b * 1 = v.a; grind
                have hlt : Int.natAbs v'.a + Int.natAbs v'.b < n := by rw [hv'_a, hv'_b]; omega
                rcases ih (Int.natAbs v'.a + Int.natAbs v'.b) hlt v' rfl
                  (isUnit_mul hv_unit ⟨phi, phiInv_mul⟩) with ⟨ε0, c, hε, hv'_eq⟩
                rcases unit_step_phi_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
                refine ⟨ε1, c1, hε1, ?_⟩
                calc v = v * 1 := (mul_one v).symm
                  _ = v * (phiInv * phi) := by rw [phiInv_mul]
                  _ = v' * phi := (mul_assoc v phiInv phi).symm
                  _ = (ε0 * c ^ 3) * phi := by rw [hv'_eq]
                  _ = ε1 * c1 ^ 3 := hstep
            · have ha_neg : v.a < 0 := by omega
              by_cases hle : -v.a ≤ v.b
              · have h11 : v.a = -1 ∧ v.b = 1 := by
                  let c := -v.a
                  have hnorm_c : c * c - c * v.b - v.b * v.b = 1 ∨ c * c - c * v.b - v.b * v.b = -1 := by
                    have : v.a * v.a + v.a * v.b - v.b * v.b = c * c - c * v.b - v.b * v.b := by
                      dsimp only [c]; grind
                    rwa [← this]
                  have hcc : c * c ≤ c * v.b := Int.mul_le_mul_of_nonneg_left hle (by omega)
                  have hbb : 1 ≤ v.b * v.b := by
                    have := Int.mul_le_mul (by omega : (1 : Int) ≤ v.b) (by omega : (1 : Int) ≤ v.b) (by decide) (by omega)
                    omega
                  have hbb1 : v.b * v.b = 1 := by omega
                  have hb1 : v.b = 1 := by
                    have h1 : (v.b * v.b).natAbs = v.b.natAbs * v.b.natAbs := Int.natAbs_mul v.b v.b
                    rw [hbb1] at h1; have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
                  exact ⟨by omega, hb1⟩
                exact ⟨phiInv, 1, Or.inr (Or.inr rfl), by ext; exact h11.1; exact h11.2⟩
              · let v' := v * phi
                have hv'_a : v'.a = v.b := by show v.a * 0 + v.b * 1 = v.b; grind
                have hv'_b : v'.b = v.a + v.b := by show v.a * 1 + v.b * 0 + v.b * 1 = v.a + v.b; grind
                have hlt : Int.natAbs v'.a + Int.natAbs v'.b < n := by rw [hv'_a, hv'_b]; omega
                rcases ih (Int.natAbs v'.a + Int.natAbs v'.b) hlt v' rfl
                  (isUnit_mul hv_unit ⟨phiInv, phi_mul_inv⟩) with ⟨ε0, c, hε, hv'_eq⟩
                rcases unit_step_phiInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
                refine ⟨ε1, c1, hε1, ?_⟩
                calc v = v * 1 := (mul_one v).symm
                  _ = v * (phi * phiInv) := by rw [phi_mul_inv]
                  _ = v' * phiInv := (mul_assoc v phi phiInv).symm
                  _ = (ε0 * c ^ 3) * phiInv := by rw [hv'_eq]
                  _ = ε1 * c1 ^ 3 := hstep
        rcases hv_res with ⟨ε0, c, hε, hv_eq⟩
        rcases unit_neg_mod_cubes hε with ⟨ε1, c1, hε1, hneg⟩
        refine ⟨ε1, c1, hε1, ?_⟩
        have hu_neg : u = neg v := by ext <;> show _ = -(-_) <;> omega
        rw [hu_neg, hv_eq, hneg]

theorem zphi_unit_mod_cubes (u : ZPhi) (hu : IsUnit u) :
    ∃ ε0 c : ZPhi, (ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) ∧ u = ε0 * c ^ 3 :=
  zphi_unit_mod_cubes_aux (Int.natAbs u.a + Int.natAbs u.b) u rfl hu

/-! ### 1.5 Exact Reduction of `Q_5(z) = v^3` to the Cubic Thue System -/

/-- `α = (1 - 20 z^2) + (40 z^2 - 1) φ` is coprime to `conj α` since `α + conj α = 1`. -/
theorem coprime_Q5_factor (z : Int) :
    Coprime ⟨1 - 20 * z * z, 40 * z * z - 1⟩ (conj ⟨1 - 20 * z * z, 40 * z * z - 1⟩) := by
  let α : ZPhi := ⟨1 - 20 * z * z, 40 * z * z - 1⟩
  intro d hd1 hd2
  have hsum : α + conj α = 1 := by zphi_ring
  have hd1' : Dvd d 1 := by rw [← hsum]; exact dvd_add hd1 hd2
  rcases hd1' with ⟨inv, hinv⟩
  exact ⟨inv, hinv.symm⟩

private theorem cube_b_coord_even (A B : Int) :
    (3 * A * A * B + 3 * A * B * B + 2 * B * B * B) % 2 = 0 := by
  have h1 : A % 2 = 0 ∨ A % 2 = 1 := by omega
  have h2 : B % 2 = 0 ∨ B % 2 = 1 := by omega
  let qA := A / 2; let rA := A % 2
  let qB := B / 2; let rB := B % 2
  have hA : A = 2 * qA + rA := by have := Int.emod_add_mul_ediv A 2; omega
  have hB : B = 2 * qB + rB := by have := Int.emod_add_mul_ediv B 2; omega
  have hmod : (3 * A * A * B + 3 * A * B * B + 2 * B * B * B) % 2 =
              (3 * rA * rA * rB + 3 * rA * rB * rB + 2 * rB * rB * rB) % 2 := by
    have : 3 * A * A * B + 3 * A * B * B + 2 * B * B * B =
           2 * (12 * qA * qA * qB + 6 * qA * qA * rB + 12 * qA * rA * qB + 6 * qA * rA * rB +
                3 * rA * rA * qB + 12 * qA * qB * qB + 12 * qA * qB * rB + 3 * qA * rB * rB +
                6 * rA * qB * qB + 6 * rA * qB * rB + 8 * qB * qB * qB + 12 * qB * qB * rB + 6 * qB * rB * rB) +
           (3 * rA * rA * rB + 3 * rA * rB * rB + 2 * rB * rB * rB) := by rw [hA, hB]; grind
    rw [this, Int.mul_add_emod_self_left]
  rw [hmod]
  rcases h1 with ha | ha <;> rcases h2 with hb | hb <;>
    (show (3 * rA * rA * rB + 3 * rA * rB * rB + 2 * rB * rB * rB) % 2 = 0;
     dsimp only [rA, rB]; rw [ha, hb]; decide)

/-- **Exact Cubic Thue Reduction for `Q_5(z) = v^3`**:
    if `2000 * z ^ 4 - 100 * z ^ 2 + 1 = v ^ 3`, then both `ε_0 = 1` and `ε_0 = φ` are
    eliminated unconditionally by parity, forcing `ε_0 = φ⁻¹` and integers `A, B` with
      `-A^3 + 6 A^2 B + 3 A B^2 + 3 B^3 = 1`
      `40 z^2 - 1 = A^3 + 3 A B^2 + B^3`. -/
theorem Q5_cube_implies_thue {z v : Int} (heq : 2000 * z ^ 4 - 100 * z ^ 2 + 1 = v ^ 3) :
    ∃ A B : Int,
      -A ^ 3 + 6 * A ^ 2 * B + 3 * A * B ^ 2 + 3 * B ^ 3 = 1 ∧
      40 * z ^ 2 - 1 = A ^ 3 + 3 * A * B ^ 2 + B ^ 3 := by
  let α : ZPhi := ⟨1 - 20 * z * z, 40 * z * z - 1⟩
  have hprod : α * conj α = (ofInt (-v)) ^ 3 := by
    rw [mul_conj, ofInt_pow]
    congr 1
    have hn : norm α = -(2000 * z ^ 4 - 100 * z ^ 2 + 1) := by
      unfold α norm; simp [Int.pow_succ, Int.pow_zero]; grind
    rw [hn, heq]
    simp [Int.pow_succ, Int.pow_zero]; grind
  have hv_ne0 : ofInt (-v) ≠ 0 := by
    intro h0
    have hv0 : -v = 0 := congrArg ZPhi.a h0
    have hv0' : v = 0 := by omega
    rw [hv0'] at heq
    have hodd : (2000 * z ^ 4 - 100 * z ^ 2 + 1) % 2 = 1 := by
      have : 2000 * z ^ 4 - 100 * z ^ 2 + 1 = 2 * (1000 * z ^ 4 - 50 * z ^ 2) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; decide
    rw [heq] at hodd; simp at hodd
  have hcop : Coprime α (conj α) := coprime_Q5_factor z
  rcases zphi_coprime_mul_eq_cube (natNorm α) α (conj α) (ofInt (-v)) rfl hv_ne0 hcop hprod with
    ⟨u, γ, hu, hα_eq⟩
  rcases zphi_unit_mod_cubes u hu with ⟨ε0, c, hε0, hu_eq⟩
  let δ : ZPhi := c * γ
  have hmain : α = ε0 * δ ^ 3 := by
    rw [hα_eq, hu_eq, mul_assoc, ← mul_pow]
  let A : Int := δ.a
  let B : Int := δ.b
  have hcube_a : (δ ^ 3).a = A * A * A + 3 * A * B * B + B * B * B := by
    rw [pow_three]
    dsimp only [A, B, HMul.hMul, Mul.mul, mul]; grind
  have hcube_b : (δ ^ 3).b = 3 * A * A * B + 3 * A * B * B + 2 * B * B * B := by
    rw [pow_three]
    dsimp only [A, B, HMul.hMul, Mul.mul, mul]; grind
  have hb_even : (δ ^ 3).b % 2 = 0 := by rw [hcube_b]; exact cube_b_coord_even A B
  rcases hε0 with rfl | rfl | rfl
  · -- Case ε0 = 1: b-coord gives 40 z^2 - 1 = (δ^3).b, impossible since LHS is odd and RHS is even!
    exfalso
    rw [one_mul] at hmain
    have hb_eq : 40 * z * z - 1 = (δ ^ 3).b := congrArg ZPhi.b hmain
    have hodd : (40 * z * z - 1) % 2 = 1 := by
      have : 40 * z * z - 1 = 2 * (20 * z * z - 1) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; decide
    rw [hb_eq] at hodd
    omega
  · -- Case ε0 = φ: a-coord gives 1 - 20 z^2 = (δ^3).b, impossible since LHS is odd and RHS is even!
    exfalso
    have ha_eq : 1 - 20 * z * z = (δ ^ 3).b := by
      have h0 : 1 - 20 * z * z = (phi * δ ^ 3).a := congrArg ZPhi.a hmain
      have h1 : (phi * δ ^ 3).a = (δ ^ 3).b := by show 0 * (δ ^ 3).a + 1 * (δ ^ 3).b = (δ ^ 3).b; grind
      exact h0.trans h1
    have hodd : (1 - 20 * z * z) % 2 = 1 := by
      have : 1 - 20 * z * z = 2 * (-10 * z * z) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; decide
    rw [ha_eq] at hodd
    omega
  · -- Case ε0 = φ⁻¹: yields the exact cubic Thue system!
    have ha_eq : 1 - 20 * z * z = (δ ^ 3).b - (δ ^ 3).a := by
      have h0 : 1 - 20 * z * z = (phiInv * δ ^ 3).a := congrArg ZPhi.a hmain
      have h1 : (phiInv * δ ^ 3).a = (δ ^ 3).b - (δ ^ 3).a := by
        show (-1) * (δ ^ 3).a + 1 * (δ ^ 3).b = (δ ^ 3).b - (δ ^ 3).a; grind
      exact h0.trans h1
    have hb_eq : 40 * z * z - 1 = (δ ^ 3).a := by
      have h0 : 40 * z * z - 1 = (phiInv * δ ^ 3).b := congrArg ZPhi.b hmain
      have h1 : (phiInv * δ ^ 3).b = (δ ^ 3).a := by
        show (-1) * (δ ^ 3).b + 1 * (δ ^ 3).a + 1 * (δ ^ 3).b = (δ ^ 3).a; grind
      exact h0.trans h1
    rw [hcube_a, hcube_b] at ha_eq
    rw [hcube_a] at hb_eq
    refine ⟨A, B, ?_, ?_⟩
    · simp [Int.pow_succ, Int.pow_zero]; grind
    · simp [Int.pow_succ, Int.pow_zero]; grind

end ZPhi

/-! ============================================================================
    PART 2: Cubic Ring `Z[θ]` (`θ^3 = 1 - 3θ`), Unit Descent, and Skolem 3-Adic Method
    ============================================================================ -/

@[ext]
structure ZTheta where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr

namespace ZTheta

def zero : ZTheta := ⟨0, 0, 0⟩
def one  : ZTheta := ⟨1, 0, 0⟩
def theta : ZTheta := ⟨0, 1, 0⟩
def thetaInv : ZTheta := ⟨3, 0, 1⟩
def ofInt (n : Int) : ZTheta := ⟨n, 0, 0⟩
def add (x y : ZTheta) : ZTheta := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def sub (x y : ZTheta) : ZTheta := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
def scale (k : Int) (x : ZTheta) : ZTheta := ⟨k * x.a, k * x.b, k * x.c⟩

def mul (x y : ZTheta) : ZTheta :=
  ⟨x.a * y.a + x.b * y.c + x.c * y.b,
   x.a * y.b + x.b * y.a - 3 * (x.b * y.c + x.c * y.b) + x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - 3 * x.c * y.c⟩

def pow (x : ZTheta) : Nat → ZTheta
  | 0 => one
  | n + 1 => mul (pow x n) x

def norm (x : ZTheta) : Int :=
  let a := x.a; let b := x.b; let c := x.c
  a * ((a - 3 * c) * (a - 3 * c) - (c - 3 * b) * b) -
  c * (b * (a - 3 * c) - (c - 3 * b) * c) +
  b * (b * b - (a - 3 * c) * c)

/-- Target linear functional `2 * b - c`, vanishing on the embedded solutions `⟨-A + 6 B, B, 2 B⟩`. -/
def lin (x : ZTheta) : Int := 2 * x.b - x.c

instance : Zero ZTheta := ⟨zero⟩
instance : One ZTheta := ⟨one⟩
instance : Add ZTheta := ⟨add⟩
instance : Sub ZTheta := ⟨sub⟩
instance : Mul ZTheta := ⟨mul⟩
instance : HPow ZTheta Nat ZTheta := ⟨pow⟩

local macro "zt_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    OfNat.ofNat, Zero.zero, One.one, mul, add, sub, zero, one, scale, ofInt, theta, thetaInv] <;> grind))

theorem mul_comm (x y : ZTheta) : x * y = y * x := by zt_ring
theorem mul_assoc (x y z : ZTheta) : (x * y) * z = x * (y * z) := by zt_ring
theorem one_mul (x : ZTheta) : (1 : ZTheta) * x = x := by zt_ring
theorem mul_one (x : ZTheta) : x * (1 : ZTheta) = x := by rw [mul_comm, one_mul]
theorem add_zero (x : ZTheta) : x + 0 = x := by zt_ring
theorem zero_add (x : ZTheta) : 0 + x = x := by zt_ring
theorem add_assoc (x y z : ZTheta) : (x + y) + z = x + (y + z) := by zt_ring
theorem mul_add (x y z : ZTheta) : x * (y + z) = x * y + x * z := by zt_ring
theorem add_mul (x y z : ZTheta) : (x + y) * z = x * z + y * z := by zt_ring
theorem scale_mul_left (k : Int) (x y : ZTheta) : scale k x * y = scale k (x * y) := by zt_ring
theorem scale_mul_right (k : Int) (x y : ZTheta) : x * scale k y = scale k (x * y) := by zt_ring
theorem scale_scale (j k : Int) (x : ZTheta) : scale j (scale k x) = scale (j * k) x := by zt_ring
theorem add_scale (j k : Int) (x : ZTheta) : scale j x + scale k x = scale (j + k) x := by zt_ring

theorem theta_mul_inv : theta * thetaInv = 1 := by ext <;> decide
theorem thetaInv_mul : thetaInv * theta = 1 := by ext <;> decide
theorem theta_cube : theta ^ 3 = ⟨1, -3, 0⟩ := by ext <;> decide

theorem pow_zero (x : ZTheta) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZTheta) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZTheta) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]

theorem pow_add (x : ZTheta) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by rw [Nat.add_zero, pow_zero, mul_one]
  | n + 1 => by rw [Nat.add_succ, pow_succ, pow_add x m n, pow_succ, mul_assoc]

theorem mul_theta_coords (v : ZTheta) : v * theta = ⟨v.c, v.a - 3 * v.c, v.b⟩ := by zt_ring
theorem mul_thetaInv_coords (v : ZTheta) : v * thetaInv = ⟨3 * v.a + v.b, v.c, v.a⟩ := by zt_ring

theorem norm_mul_theta (v : ZTheta) : norm (v * theta) = norm v := by
  rw [mul_theta_coords]; unfold norm; grind

theorem norm_mul_thetaInv (v : ZTheta) : norm (v * thetaInv) = norm v := by
  rw [mul_thetaInv_coords]; unfold norm; grind

theorem lin_add (x y : ZTheta) : lin (x + y) = lin x + lin y := by
  unfold lin; show 2 * (x.b + y.b) - (x.c + y.c) = (2 * x.b - x.c) + (2 * y.b - y.c); omega

theorem lin_scale (k : Int) (x : ZTheta) : lin (scale k x) = k * lin x := by
  unfold lin; show 2 * (k * x.b) - (k * x.c) = k * (2 * x.b - x.c); grind

/-! ### 2.2 Pure-Integer Fundamental Unit Descent in `Z[θ]` -/

def Lz (a b c : Int) : Int := 625 * a + 200 * b + 64 * c
def Mz (a b c : Int) : Int := (625 * a - 100 * b - 1907 * c) ^ 2 + 1923 * (25 * b - 8 * c) ^ 2
def Qz (a b c : Int) : Int := Lz a b c ^ 2 + 2 * Mz a b c
def QzV (v : ZTheta) : Int := Qz v.a v.b v.c

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem int_pow2_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  have : x ^ 2 = x * x := by simp [Int.pow_succ, Int.pow_zero]
  rw [this]; exact int_sq_nonneg x

theorem Mz_nonneg (a b c : Int) : 0 ≤ Mz a b c := by
  unfold Mz
  have h1 := int_pow2_nonneg (625 * a - 100 * b - 1907 * c)
  have h2 := int_pow2_nonneg (25 * b - 8 * c)
  omega

theorem Qz_nonneg (a b c : Int) : 0 ≤ Qz a b c := by
  unfold Qz
  have h1 := int_pow2_nonneg (Lz a b c)
  have h2 := Mz_nonneg a b c
  omega

private theorem nonneg_of_pos_mul {K X : Int} (hK : 0 < K) (h : 0 ≤ K * X) : 0 ≤ X := by
  by_cases hX : 0 ≤ X
  · exact hX
  · exfalso
    have hpos : 0 < K * (-X) := Int.mul_pos hK (by omega)
    have hneg : K * (-X) = -(K * X) := by grind
    omega

private theorem quad_expand_sq (p q r a b c : Int) :
    (p * a + q * b + r * c) ^ 2 =
    (p * p) * a ^ 2 + (q * q) * b ^ 2 + (r * r) * c ^ 2 +
    (2 * p * q) * (a * b) + (2 * p * r) * (a * c) + (2 * q * r) * (b * c) := by
  simp [Int.pow_succ, Int.pow_zero]; grind

private theorem quad_sos_nonneg
    {A B C D E F K c1 c2 c3 p1 q1 r1 p2 q2 r2 : Int}
    (hK : 0 < K) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hA : K * A = c1 * (p1 * p1) + c2 * (p2 * p2))
    (hB : K * B = c1 * (q1 * q1) + c2 * (q2 * q2))
    (hC : K * C = c1 * (r1 * r1) + c2 * (r2 * r2) + c3)
    (hD : K * D = c1 * (2 * p1 * q1) + c2 * (2 * p2 * q2))
    (hE : K * E = c1 * (2 * p1 * r1) + c2 * (2 * p2 * r2))
    (hF : K * F = c1 * (2 * q1 * r1) + c2 * (2 * q2 * r2))
    (a b c : Int) :
    0 ≤ A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * (a * b) + E * (a * c) + F * (b * c) := by
  apply nonneg_of_pos_mul hK
  have h1 : 0 ≤ c1 * (p1 * a + q1 * b + r1 * c) ^ 2 := Int.mul_nonneg hc1 (int_pow2_nonneg _)
  have h2 : 0 ≤ c2 * (p2 * a + q2 * b + r2 * c) ^ 2 := Int.mul_nonneg hc2 (int_pow2_nonneg _)
  have h3 : 0 ≤ c3 * c ^ 2 := Int.mul_nonneg hc3 (int_pow2_nonneg _)
  have hid :
      K * (A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * (a * b) + E * (a * c) + F * (b * c)) =
      c1 * (p1 * a + q1 * b + r1 * c) ^ 2 + c2 * (p2 * a + q2 * b + r2 * c) ^ 2 + c3 * c ^ 2 := by
    rw [quad_expand_sq p1 q1 r1 a b c, quad_expand_sq p2 q2 r2 a b c]
    calc
      K * (A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * (a * b) + E * (a * c) + F * (b * c))
          = (K * A) * a ^ 2 + (K * B) * b ^ 2 + (K * C) * c ^ 2 +
            (K * D) * (a * b) + (K * E) * (a * c) + (K * F) * (b * c) := by grind
      _ = (c1 * (p1 * p1) + c2 * (p2 * p2)) * a ^ 2 +
          (c1 * (q1 * q1) + c2 * (q2 * q2)) * b ^ 2 +
          (c1 * (r1 * r1) + c2 * (r2 * r2) + c3) * c ^ 2 +
          (c1 * (2 * p1 * q1) + c2 * (2 * p2 * q2)) * (a * b) +
          (c1 * (2 * p1 * r1) + c2 * (2 * p2 * r2)) * (a * c) +
          (c1 * (2 * q1 * r1) + c2 * (2 * q2 * r2)) * (b * c) := by
        rw [hA, hB, hC, hD, hE, hF]
      _ = c1 * ((p1 * p1) * a ^ 2 + (q1 * q1) * b ^ 2 + (r1 * r1) * c ^ 2 +
                (2 * p1 * q1) * (a * b) + (2 * p1 * r1) * (a * c) + (2 * q1 * r1) * (b * c)) +
          c2 * ((p2 * p2) * a ^ 2 + (q2 * q2) * b ^ 2 + (r2 * r2) * c ^ 2 +
                (2 * p2 * q2) * (a * b) + (2 * p2 * r2) * (a * c) + (2 * q2 * r2) * (b * c)) +
          c3 * c ^ 2 := by grind
  rw [hid]; omega

theorem F1_sos (a b c : Int) :
    0 ≤ 5 * (6 * Mz a b c - Lz a b c ^ 2) - 6 * (Qz c (a - 3 * c) b - Qz a b c) := by
  have hL :
      5 * (6 * Mz a b c - Lz a b c ^ 2) - 6 * (Qz c (a - 3 * c) b - Qz a b c) =
      2014375 * a ^ 2 + 5797522 * b ^ 2 + 17838628 * c ^ 2 +
      (-500000) * (a * b) + (-11342500) * (a * c) + (-1637000) * (b * c) := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  rw [hL]
  exact quad_sos_nonneg
    (K := 3223 * 1032522967) (c1 := 625 * 1032522967) (c2 := 18) (c3 := 3223 * 1517760403891776)
    (p1 := 3223) (q1 := -400) (r1 := -9074)
    (p2 := 0) (q2 := 1032522967) (r2 := -272584750)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a b c

theorem F2_sos (a b c : Int) :
    0 ≤ 4 * (7 * Lz a b c ^ 2 - Mz a b c) - 3 * (Qz (3 * a + b) c a - Qz a b c) := by
  have hL :
      4 * (7 * Lz a b c ^ 2 - Mz a b c) - 3 * (Qz (3 * a + b) c a - Qz a b c) =
      866886 * a ^ 2 + 148125 * b ^ 2 + 255168 * c ^ 2 +
      468750 * (a * b) + (-37500) * (a * c) + 18000 * (b * c) := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  rw [hL]
  exact quad_sos_nonneg
    (K := 288962 * 65311865) (c1 := 3 * 65311865) (c2 := 375) (c3 := 288962 * 5 * 3297296122764)
    (p1 := 288962) (q1 := 78125) (r1 := -6250)
    (p2 := 0) (q2 := 65311865) (r2 := 10841338)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a b c

theorem Qbox_sos (a b c : Int) :
    390625 * (2 * (a - 2 * c) ^ 2 + 5 * b ^ 2 + 5 * c ^ 2) ≤ Qz a b c := by
  have hid :
      817 * (Qz a b c - 390625 * (2 * (a - 2 * c) ^ 2 + 5 * b ^ 2 + 5 * c ^ 2)) =
      817 * 390625 * (a - 2 * c) ^ 2 + 625 * (817 * b - 600 * c) ^ 2 + 496339921 * c ^ 2 := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  have h1 := int_pow2_nonneg (a - 2 * c)
  have h2 := int_pow2_nonneg (817 * b - 600 * c)
  have h3 := int_pow2_nonneg c
  omega

theorem norm_remainder_bound (a b c : Int) :
    400 * (244140625 * norm ⟨a, b, c⟩ - Lz a b c * Mz a b c) ^ 2 ≤ Qz a b c ^ 3 := by
  let x := a - 2 * c
  let R := 2 * x ^ 2 + 5 * b ^ 2 + 5 * c ^ 2
  have hx2 : 0 ≤ x ^ 2 := int_pow2_nonneg x
  have hb2 : 0 ≤ b ^ 2 := int_pow2_nonneg b
  have hc2 : 0 ≤ c ^ 2 := int_pow2_nonneg c
  have hR_nonneg : 0 ≤ R := by dsimp only [R]; omega
  have hbox : 390625 * R ≤ Qz a b c := Qbox_sos a b c
  have hQ3 : (390625 * R) ^ 3 ≤ Qz a b c ^ 3 := by
    have hsq : (390625 * R) * (390625 * R) ≤ Qz a b c * Qz a b c :=
      Int.mul_le_mul hbox hbox (by omega) (Qz_nonneg a b c)
    have hcu : (390625 * R) * (390625 * R) * (390625 * R) ≤ Qz a b c * Qz a b c * Qz a b c :=
      Int.mul_le_mul hsq hbox (by omega) (Int.mul_nonneg (Qz_nonneg a b c) (Qz_nonneg a b c))
    simpa [Int.pow_succ, Int.pow_zero] using hcu
  have herr_eq :
      244140625 * norm ⟨a, b, c⟩ - Lz a b c * Mz a b c =
      -5296875 * x * b * c + 1765625 * b ^ 3 - 5296875 * b * c ^ 2 + 3518481 * c ^ 3 := by
    dsimp only [x]; unfold norm Lz Mz; simp [Int.pow_succ, Int.pow_zero]; grind
  let u1 := -5296875 * x * b * c
  let u2 := 1765625 * b ^ 3
  let u3 := -5296875 * b * c ^ 2
  let u4 := 3518481 * c ^ 3
  have hcs : (u1 + u2 + u3 + u4) ^ 2 ≤ 4 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) := by
    have hdiff :
        4 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) - (u1 + u2 + u3 + u4) ^ 2 =
        (u1 - u2) ^ 2 + (u1 - u3) ^ 2 + (u1 - u4) ^ 2 +
        (u2 - u3) ^ 2 + (u2 - u4) ^ 2 + (u3 - u4) ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    have h1 := int_pow2_nonneg (u1 - u2); have h2 := int_pow2_nonneg (u1 - u3)
    have h3 := int_pow2_nonneg (u1 - u4); have h4 := int_pow2_nonneg (u2 - u3)
    have h5 := int_pow2_nonneg (u2 - u4); have h6 := int_pow2_nonneg (u3 - u4)
    omega
  have hR_x : 2 * x ^ 2 ≤ R := by dsimp only [R]; omega
  have hR_b : 5 * b ^ 2 ≤ R := by dsimp only [R]; omega
  have hR_c : 5 * c ^ 2 ≤ R := by dsimp only [R]; omega
  have hxb_c : 50 * (x ^ 2 * b ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (2 * x ^ 2) * (5 * b ^ 2) ≤ R * R := Int.mul_le_mul hR_x hR_b (by omega) hR_nonneg
    have h2 : ((2 * x ^ 2) * (5 * b ^ 2)) * (5 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((2 * x ^ 2) * (5 * b ^ 2)) * (5 * c ^ 2) = 50 * (x ^ 2 * b ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hb6 : 125 * (b ^ 2 * b ^ 2 * b ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * b ^ 2) * (5 * b ^ 2) ≤ R * R := Int.mul_le_mul hR_b hR_b (by omega) hR_nonneg
    have h2 : ((5 * b ^ 2) * (5 * b ^ 2)) * (5 * b ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_b (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * b ^ 2) * (5 * b ^ 2)) * (5 * b ^ 2) = 125 * (b ^ 2 * b ^ 2 * b ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hb2c4 : 125 * (b ^ 2 * c ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * b ^ 2) * (5 * c ^ 2) ≤ R * R := Int.mul_le_mul hR_b hR_c (by omega) hR_nonneg
    have h2 : ((5 * b ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * b ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) = 125 * (b ^ 2 * c ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hc6 : 125 * (c ^ 2 * c ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * c ^ 2) * (5 * c ^ 2) ≤ R * R := Int.mul_le_mul hR_c hR_c (by omega) hR_nonneg
    have h2 : ((5 * c ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * c ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) = 125 * (c ^ 2 * c ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hu1 : u1 ^ 2 = 28056884765625 * (x ^ 2 * b ^ 2 * c ^ 2) := by
    dsimp only [u1]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu2 : u2 ^ 2 = 3117431640625 * (b ^ 2 * b ^ 2 * b ^ 2) := by
    dsimp only [u2]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu3 : u3 ^ 2 = 28056884765625 * (b ^ 2 * c ^ 2 * c ^ 2) := by
    dsimp only [u3]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu4 : u4 ^ 2 = 12379708547361 * (c ^ 2 * c ^ 2 * c ^ 2) := by
    dsimp only [u4]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hcomb : 400 * (u1 + u2 + u3 + u4) ^ 2 ≤ (390625 * R) ^ 3 := by
    have hpow390 : (390625 * R) ^ 3 = 59604644775390625 * R ^ 3 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    rw [hpow390]
    have h1 : 250 * u1 ^ 2 ≤ 5 * 28056884765625 * R ^ 3 := by rw [hu1]; omega
    have h2 : 250 * u2 ^ 2 ≤ 2 * 3117431640625 * R ^ 3 := by rw [hu2]; omega
    have h3 : 250 * u3 ^ 2 ≤ 2 * 28056884765625 * R ^ 3 := by rw [hu3]; omega
    have h4 : 250 * u4 ^ 2 ≤ 2 * 12379708547361 * R ^ 3 := by rw [hu4]; omega
    have hR3_nn : 0 ≤ R ^ 3 := by
      have : R ^ 3 = (R * R) * R := by simp [Int.pow_succ, Int.pow_zero]
      rw [this]; exact Int.mul_nonneg (Int.mul_nonneg hR_nonneg hR_nonneg) hR_nonneg
    omega
  rw [herr_eq]
  have hcomb' : 400 * (-5296875 * x * b * c + 1765625 * b ^ 3 - 5296875 * b * c ^ 2 + 3518481 * c ^ 3) ^ 2 ≤
      (390625 * R) ^ 3 := by
    have hequ : u1 + u2 + u3 + u4 =
        -5296875 * x * b * c + 1765625 * b ^ 3 - 5296875 * b * c ^ 2 + 3518481 * c ^ 3 := by
      dsimp only [u1, u2, u3, u4]; grind
    rwa [hequ] at hcomb
  exact Int.le_trans hcomb' hQ3

theorem local_min_unit_bounded {v : ZTheta} (hn : norm v = 1)
    (h1 : QzV v ≤ QzV (v * theta)) (h2 : QzV v ≤ QzV (v * thetaInv)) :
    QzV v ≤ 10 * 390625 := by
  let a := v.a; let b := v.b; let c := v.c
  have h1' : Qz a b c ≤ Qz c (a - 3 * c) b := by
    unfold QzV at h1; rw [mul_theta_coords] at h1; exact h1
  have h2' : Qz a b c ≤ Qz (3 * a + b) c a := by
    unfold QzV at h2; rw [mul_thetaInv_coords] at h2; exact h2
  have hF1 := F1_sos a b c
  have hF2 := F2_sos a b c
  have hL2_le : Lz a b c ^ 2 ≤ 6 * Mz a b c := by omega
  have hM_le : Mz a b c ≤ 7 * Lz a b c ^ 2 := by omega
  let S := Lz a b c ^ 2
  let W := Mz a b c
  have hS_nn : 0 ≤ S := int_pow2_nonneg (Lz a b c)
  have hW_nn : 0 ≤ W := Mz_nonneg a b c
  have hQ3_le : Qz a b c ^ 3 ≤ 140 * (Lz a b c * Mz a b c) ^ 2 := by
    have hSW2 : (Lz a b c * Mz a b c) ^ 2 = S * W ^ 2 := by
      dsimp only [S, W]; simp [Int.pow_succ, Int.pow_zero]; grind
    have hQ_eq : Qz a b c ^ 3 = S ^ 3 + 6 * (S ^ 2 * W) + 12 * (S * W ^ 2) + 8 * W ^ 3 := by
      dsimp only [S, W]; unfold Qz; simp [Int.pow_succ, Int.pow_zero]; grind
    have hS3 : S ^ 3 ≤ 36 * (S * W ^ 2) := by
      have hsq : S * S ≤ (6 * W) * (6 * W) := Int.mul_le_mul hL2_le hL2_le hS_nn (by omega)
      have hcu : S * (S * S) ≤ S * ((6 * W) * (6 * W)) := Int.mul_le_mul_of_nonneg_left hsq hS_nn
      have hL : S * (S * S) = S ^ 3 := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : S * ((6 * W) * (6 * W)) = 36 * (S * W ^ 2) := by simp [Int.pow_succ, Int.pow_zero]; grind
      rw [hL, hR] at hcu; exact hcu
    have hS2W : S ^ 2 * W ≤ 6 * (S * W ^ 2) := by
      have h1 : S * (S * W) ≤ (6 * W) * (S * W) :=
        Int.mul_le_mul_of_nonneg_right hL2_le (Int.mul_nonneg hS_nn hW_nn)
      have hL : S * (S * W) = S ^ 2 * W := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : (6 * W) * (S * W) = 6 * (S * W ^ 2) := by simp [Int.pow_succ, Int.pow_zero]; grind
      rw [hL, hR] at h1; exact h1
    have hW3 : W ^ 3 ≤ 7 * (S * W ^ 2) := by
      have h1 : W * W ^ 2 ≤ (7 * S) * W ^ 2 :=
        Int.mul_le_mul_of_nonneg_right hM_le (int_pow2_nonneg W)
      have hL : W * W ^ 2 = W ^ 3 := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : (7 * S) * W ^ 2 = 7 * (S * W ^ 2) := by grind
      rw [hL, hR] at h1; exact h1
    rw [hSW2, hQ_eq]; omega
  have hrem := norm_remainder_bound a b c
  have hn_eq : norm ⟨a, b, c⟩ = 1 := hn
  rw [hn_eq, Int.mul_one] at hrem
  have hLM_sq : (Lz a b c * Mz a b c) ^ 2 ≤
      2 * (244140625 : Int) ^ 2 + 2 * (244140625 - Lz a b c * Mz a b c) ^ 2 := by
    have hsq : 0 ≤ (2 * (244140625 : Int) - Lz a b c * Mz a b c) ^ 2 := int_pow2_nonneg _
    have h2 : 2 * (244140625 : Int) ^ 2 + 2 * (244140625 - Lz a b c * Mz a b c) ^ 2 -
              (Lz a b c * Mz a b c) ^ 2 = (2 * 244140625 - Lz a b c * Mz a b c) ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    omega
  have hQ3_num : Qz a b c ^ 3 ≤ (10 * 390625 : Int) ^ 3 := by omega
  by_cases hle : Qz a b c ≤ 10 * 390625
  · exact hle
  · exfalso
    have hgt : 10 * 390625 + 1 ≤ Qz a b c := by omega
    have hsq : (10 * 390625 + 1 : Int) * (10 * 390625 + 1) ≤ Qz a b c * Qz a b c :=
      Int.mul_le_mul hgt hgt (by decide) (Qz_nonneg a b c)
    have hcu : (10 * 390625 + 1 : Int) * (10 * 390625 + 1) * (10 * 390625 + 1) ≤
               Qz a b c * Qz a b c * Qz a b c :=
      Int.mul_le_mul hsq hgt (by decide) (Int.mul_nonneg (Qz_nonneg a b c) (Qz_nonneg a b c))
    have hQ_pow : Qz a b c ^ 3 = Qz a b c * Qz a b c * Qz a b c := by simp [Int.pow_succ, Int.pow_zero]
    rw [hQ_pow] at hQ3_num
    omega

theorem small_unit_classification {v : ZTheta} (hn : norm v = 1) (hQ : QzV v ≤ 10 * 390625) :
    v = 1 ∨ v = theta ∨ v = theta ^ 2 ∨ v = thetaInv := by
  have hbox := Qbox_sos v.a v.b v.c
  have hR : 2 * (v.a - 2 * v.c) ^ 2 + 5 * v.b ^ 2 + 5 * v.c ^ 2 ≤ 10 := by
    unfold QzV at hQ; omega
  have hx2 : (v.a - 2 * v.c) ^ 2 ≤ 5 := by
    have := int_pow2_nonneg v.b; have := int_pow2_nonneg v.c; omega
  have hb2 : v.b ^ 2 ≤ 2 := by
    have := int_pow2_nonneg (v.a - 2 * v.c); have := int_pow2_nonneg v.c; omega
  have hc2 : v.c ^ 2 ≤ 2 := by
    have := int_pow2_nonneg (v.a - 2 * v.c); have := int_pow2_nonneg v.b; omega
  have hbound1 : ∀ z : Int, z ^ 2 ≤ 2 → z = -1 ∨ z = 0 ∨ z = 1 := by
    intro z hz
    by_cases hle : -1 ≤ z ∧ z ≤ 1
    · omega
    · exfalso
      have h2 : 2 ≤ z.natAbs := by omega
      have hsq : 4 ≤ z.natAbs * z.natAbs := Nat.mul_le_mul h2 h2
      have hcast : ((z.natAbs * z.natAbs : Nat) : Int) = z ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
  have hbound2 : ∀ z : Int, z ^ 2 ≤ 5 → z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by
    intro z hz
    by_cases hle : -2 ≤ z ∧ z ≤ 2
    · omega
    · exfalso
      have h3 : 3 ≤ z.natAbs := by omega
      have hsq : 9 ≤ z.natAbs * z.natAbs := Nat.mul_le_mul h3 h3
      have hcast : ((z.natAbs * z.natAbs : Nat) : Int) = z ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
  rcases hbound1 v.c hc2 with hc | hc | hc <;>
  rcases hbound1 v.b hb2 with hb | hb | hb <;>
  rcases hbound2 (v.a - 2 * v.c) hx2 with hx | hx | hx | hx | hx
  all_goals
    have ha : v.a = 2 * v.c + (v.a - 2 * v.c) := by omega
    rw [hx, hc] at ha
    have hv_eq : v = ⟨v.a, v.b, v.c⟩ := rfl
    rw [ha, hb, hc] at hv_eq
    rw [hv_eq] at hn ⊢
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))
    | exact absurd hn (by decide)

theorem ztheta_unit_is_pow_aux : ∀ (M : Nat) (v : ZTheta), (QzV v).natAbs = M → norm v = 1 →
    (∃ n : Nat, v = theta ^ n) ∨ (∃ n : Nat, v = thetaInv ^ (n + 1)) := by
  intro M; induction M using Nat.strongRecOn with
  | ind M ih =>
    intro v hM hn
    have hQ_nn : 0 ≤ QzV v := Qz_nonneg v.a v.b v.c
    by_cases h1 : QzV (v * theta) < QzV v
    · have hQ1_nn : 0 ≤ QzV (v * theta) := Qz_nonneg _ _ _
      have hlt : (QzV (v * theta)).natAbs < M := by omega
      rcases ih (QzV (v * theta)).natAbs hlt (v * theta) rfl (by rw [norm_mul_theta]; exact hn) with
        ⟨n, hvn⟩ | ⟨n, hvn⟩
      · cases n with
        | zero =>
          right; refine ⟨0, ?_⟩
          rw [pow_zero] at hvn
          calc v = v * 1 := (mul_one v).symm
            _ = v * (theta * thetaInv) := by rw [theta_mul_inv]
            _ = (v * theta) * thetaInv := (mul_assoc _ _ _).symm
            _ = 1 * thetaInv := by rw [hvn]
            _ = thetaInv ^ 1 := by rw [one_mul, pow_one]
        | succ n' =>
          left; refine ⟨n', ?_⟩
          calc v = v * 1 := (mul_one v).symm
            _ = v * (theta * thetaInv) := by rw [theta_mul_inv]
            _ = (v * theta) * thetaInv := (mul_assoc _ _ _).symm
            _ = (theta ^ n' * theta) * thetaInv := by rw [hvn, pow_succ]
            _ = theta ^ n' * (theta * thetaInv) := mul_assoc _ _ _
            _ = theta ^ n' := by rw [theta_mul_inv, mul_one]
      · right; refine ⟨n + 1, ?_⟩
        calc v = v * 1 := (mul_one v).symm
          _ = v * (theta * thetaInv) := by rw [theta_mul_inv]
          _ = (v * theta) * thetaInv := (mul_assoc _ _ _).symm
          _ = thetaInv ^ (n + 1) * thetaInv := by rw [hvn]
          _ = thetaInv ^ (n + 2) := rfl
    · by_cases h2 : QzV (v * thetaInv) < QzV v
      · have hQ2_nn : 0 ≤ QzV (v * thetaInv) := Qz_nonneg _ _ _
        have hlt : (QzV (v * thetaInv)).natAbs < M := by omega
        rcases ih (QzV (v * thetaInv)).natAbs hlt (v * thetaInv) rfl
          (by rw [norm_mul_thetaInv]; exact hn) with ⟨n, hvn⟩ | ⟨n, hvn⟩
        · left; refine ⟨n + 1, ?_⟩
          calc v = v * 1 := (mul_one v).symm
            _ = v * (thetaInv * theta) := by rw [thetaInv_mul]
            _ = (v * thetaInv) * theta := (mul_assoc _ _ _).symm
            _ = theta ^ n * theta := by rw [hvn]
            _ = theta ^ (n + 1) := rfl
        · cases n with
          | zero =>
            left; refine ⟨0, ?_⟩
            calc v = v * 1 := (mul_one v).symm
              _ = v * (thetaInv * theta) := by rw [thetaInv_mul]
              _ = (v * thetaInv) * theta := (mul_assoc _ _ _).symm
              _ = thetaInv * theta := by rw [hvn, pow_one]
              _ = theta ^ 0 := thetaInv_mul
          | succ n' =>
            right; refine ⟨n', ?_⟩
            calc v = v * 1 := (mul_one v).symm
              _ = v * (thetaInv * theta) := by rw [thetaInv_mul]
              _ = (v * thetaInv) * theta := (mul_assoc _ _ _).symm
              _ = (thetaInv ^ (n' + 1) * thetaInv) * theta := by rw [hvn, pow_succ]
              _ = thetaInv ^ (n' + 1) * (thetaInv * theta) := mul_assoc _ _ _
              _ = thetaInv ^ (n' + 1) := by rw [thetaInv_mul, mul_one]
      · have hle : QzV v ≤ 10 * 390625 :=
          local_min_unit_bounded hn (by omega) (by omega)
        rcases small_unit_classification hn hle with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inl ⟨1, (pow_one theta).symm⟩
        · exact Or.inl ⟨2, rfl⟩
        · exact Or.inr ⟨0, (pow_one thetaInv).symm⟩

theorem ztheta_unit_is_pow (v : ZTheta) (hn : norm v = 1) :
    (∃ n : Nat, v = theta ^ n) ∨ (∃ n : Nat, v = thetaInv ^ (n + 1)) :=
  ztheta_unit_is_pow_aux (QzV v).natAbs v rfl hn

/-! ### 2.3 Negative Powers `(θ⁻¹)^(n + 1)` Never Have `2 * b - c = 0` -/

theorem thetaInv_pow_ineq : ∀ n : Nat,
    0 ≤ (thetaInv ^ (n + 1)).b ∧
    2 * (thetaInv ^ (n + 1)).b < (thetaInv ^ (n + 1)).c ∧
    2 * (thetaInv ^ (n + 1)).c < (thetaInv ^ (n + 1)).a
  | 0 => ⟨by decide, by decide, by decide⟩
  | n + 1 => by
    rcases thetaInv_pow_ineq n with ⟨hb, hbc, hca⟩
    rw [pow_succ, mul_thetaInv_coords]
    dsimp only
    exact ⟨by omega, hca, by omega⟩

theorem thetaInv_pow_lin_ne_zero (n : Nat) : lin (thetaInv ^ (n + 1)) ≠ 0 := by
  have h := (thetaInv_pow_ineq n).2.1
  unfold lin; omega

/-! ### 2.4 Skolem's 3-Adic Method on `θ^n` (`2 * b - c = 0 ↔ n = 0`) -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_gt : ∀ a b : Nat, a < b → choose a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    simp only [choose, choose_gt a b (by omega), choose_gt a (b + 1) (by omega)]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by simp only [choose, choose_self n, choose_gt n (n + 1) (by omega)]

theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by simp only [choose, choose_one n]; omega

theorem mul_choose_succ : ∀ n j : Nat, (j + 1) * choose (n + 1) (j + 1) = (n + 1) * choose n j
  | 0, 0 => rfl
  | 0, j + 1 => by simp [choose]
  | n + 1, 0 => by simp [choose, choose_one]; omega
  | n + 1, j + 1 => by
    have ih1 := mul_choose_succ n j
    have ih2 := mul_choose_succ n (j + 1)
    have hdef : choose (n + 2) (j + 2) = choose (n + 1) (j + 1) + choose (n + 1) (j + 2) := rfl
    rw [hdef, Nat.mul_add]
    have h1 : (j + 2) * choose (n + 1) (j + 1) =
              choose (n + 1) (j + 1) + (j + 1) * choose (n + 1) (j + 1) := by grind
    have h2 : (j + 2) * choose (n + 1) (j + 2) = (n + 1) * choose n (j + 1) := ih2
    have h3 : (n + 2) * choose (n + 1) (j + 1) =
              choose (n + 1) (j + 1) + (n + 1) * choose (n + 1) (j + 1) := by grind
    have h4 : choose (n + 1) (j + 1) = choose n j + choose n (j + 1) := rfl
    rw [h1, ih1, h2, h3, h4, Nat.mul_add]; grind

def sum_range (f : Nat → ZTheta) : Nat → ZTheta
  | 0 => 0
  | n + 1 => sum_range f n + f n

theorem mul_sum_range (x : ZTheta) (f : Nat → ZTheta) :
    ∀ n : Nat, x * sum_range f n = sum_range (fun j => x * f j) n
  | 0 => by simp only [sum_range]; zt_ring
  | n + 1 => by simp only [sum_range, mul_add, mul_sum_range x f n]

def binomTerm (k j : Nat) : ZTheta :=
  scale ((choose k j : Int) * (-3 : Int) ^ j) (theta ^ j)

theorem theta_three_mul_pow (k : Nat) :
    theta ^ (3 * k) = sum_range (binomTerm k) (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : theta ^ (3 * (k + 1)) = (⟨1, -3, 0⟩ : ZTheta) * theta ^ (3 * k) := by
      rw [Nat.mul_succ, pow_add, mul_comm, theta_cube]
    rw [hstep, ih]
    have hsplit : (⟨1, -3, 0⟩ : ZTheta) = 1 + scale (-3) theta := by ext <;> decide
    rw [hsplit, add_mul, one_mul, mul_sum_range]
    have hshift : ∀ m : Nat,
        sum_range (binomTerm k) (m + 1) + sum_range (fun j => scale (-3) theta * binomTerm k j) m =
        sum_range (binomTerm (k + 1)) (m + 1) := by
      intro m; induction m with
      | zero =>
        simp only [sum_range, zero_add, add_zero, binomTerm, choose]
      | succ m ihm =>
        have hstep_m :
            sum_range (binomTerm k) (m + 2) +
            sum_range (fun j => scale (-3) theta * binomTerm k j) (m + 1) =
            (sum_range (binomTerm k) (m + 1) +
             sum_range (fun j => scale (-3) theta * binomTerm k j) m) +
            (binomTerm k (m + 1) + scale (-3) theta * binomTerm k m) := by
          simp only [sum_range]
          zt_ring
        rw [hstep_m, ihm]
        simp only [sum_range]
        congr 1
        unfold binomTerm
        rw [scale_mul_left, scale_mul_right, scale_scale, mul_comm theta (theta ^ m), ← pow_succ]
        have hpow_m : (-3 : Int) * ((choose k m : Int) * (-3 : Int) ^ m) =
                      (choose k m : Int) * (-3 : Int) ^ (m + 1) := by
          rw [Int.pow_succ]; grind
        rw [hpow_m, add_scale]
        congr 1
        have hch : (choose (k + 1) (m + 1) : Int) = (choose k m : Int) + (choose k (m + 1) : Int) := by
          simp [choose, Int.natCast_add]
        rw [hch]; grind
    have hfinal := hshift k
    have hlast : scale (-3) theta * binomTerm k k = binomTerm (k + 1) (k + 1) := by
      unfold binomTerm
      rw [scale_mul_left, scale_mul_right, scale_scale, mul_comm theta (theta ^ k), ← pow_succ]
      congr 1
      rw [choose_self k, choose_self (k + 1), Int.pow_succ]; grind
    have hsplit2 : sum_range (fun j => scale (-3) theta * binomTerm k j) (k + 1) =
                   sum_range (fun j => scale (-3) theta * binomTerm k j) k +
                   scale (-3) theta * binomTerm k k := rfl
    rw [hsplit2, ← add_assoc, hfinal, hlast]
    rfl

theorem exists_three_val : ∀ n : Nat, 0 < n → ∃ e m : Nat, n = 3 ^ e * m ∧ m % 3 ≠ 0 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos
    by_cases h3 : n % 3 = 0
    · have hlt : n / 3 < n := by omega
      have hpos' : 0 < n / 3 := by omega
      rcases ih (n / 3) hlt hpos' with ⟨e, m, heq, hm⟩
      refine ⟨e + 1, m, ?_, hm⟩
      have : n = 3 * (n / 3) := by omega
      rw [this, heq, Nat.pow_succ, Nat.mul_comm (3 ^ e) 3, Nat.mul_assoc]
    · exact ⟨0, n, by simp, h3⟩

theorem three_pow_le_imp_add1_le (v : Nat) : ∀ n : Nat, 2 ≤ n → 3 ^ v ≤ n → v + 1 ≤ n := by
  induction v with
  | zero => intro n hn _; omega
  | succ v ih =>
    intro n hn hle
    have h3v : 3 ^ v ≥ 1 := Nat.one_le_pow v 3 (by decide)
    have hv_le : 3 ^ v ≤ n / 3 := by rw [Nat.pow_succ] at hle; omega
    by_cases h2 : 2 ≤ n / 3
    · have := ih (n / 3) h2 hv_le; omega
    · have : 3 ^ v = 1 := by omega
      have : v = 0 := by
        cases v with
        | zero => rfl
        | succ v' => rw [Nat.pow_succ] at this; have := Nat.one_le_pow v' 3 (by decide); omega
      rw [this] at hle; omega

theorem three_pow_le_imp_add2_le (v : Nat) : ∀ n : Nat, 3 ≤ n → 3 ^ v ≤ n → v + 2 ≤ n := by
  induction v with
  | zero => intro n hn _; omega
  | succ v ih =>
    intro n hn hle
    have hv_le : 3 ^ v ≤ n / 3 := by rw [Nat.pow_succ] at hle; omega
    by_cases h3 : 3 ≤ n / 3
    · have := ih (n / 3) h3 hv_le; omega
    · have h1 : 3 ^ v ≤ 2 := by omega
      have hv0 : v = 0 := by
        cases v with
        | zero => rfl
        | succ v' => rw [Nat.pow_succ] at h1; have := Nat.one_le_pow v' 3 (by decide); omega
      subst hv0; rw [Nat.pow_one] at hle; omega

theorem three_val_choose_ge2 {k e j : Nat} (hk : 3 ^ e ∣ k) (hj : 2 ≤ j) :
    3 ^ (e + 2) ∣ choose k j * 3 ^ j := by
  cases k with
  | zero => simp [choose_gt 0 j (by omega)]
  | succ k' =>
    cases j with
    | zero => omega
    | succ j' =>
      have hmul := mul_choose_succ k' j'
      rcases exists_three_val (j' + 1) (by omega) with ⟨v, m, hjm, hm3⟩
      have h3v_le : 3 ^ v ≤ j' + 1 := by
        have hm1 : 1 ≤ m := by omega
        have := Nat.mul_le_mul_left (3 ^ v) hm1
        rw [Nat.mul_one, ← hjm] at this; exact this
      have hv_bound : v + 1 ≤ j' + 1 := three_pow_le_imp_add1_le v (j' + 1) hj h3v_le
      have hdiv_rhs : 3 ^ (e + (j' + 1)) ∣ (k' + 1) * choose k' j' * 3 ^ (j' + 1) := by
        rcases hk with ⟨q, hq⟩
        refine ⟨q * choose k' j', ?_⟩
        rw [hq, Nat.pow_add]; grind
      have hdiv_lhs : 3 ^ (e + (j' + 1)) ∣ (3 ^ v * m) * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) := by
        rw [← hjm, ← Nat.mul_assoc, hmul]; exact hdiv_rhs
      have hcancel_v : 3 ^ (e + (j' + 1) - v) ∣ m * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) := by
        rcases hdiv_lhs with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hpow : 3 ^ (e + (j' + 1)) = 3 ^ v * 3 ^ (e + (j' + 1) - v) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, Nat.mul_assoc, Nat.mul_assoc] at hq
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by have := Nat.one_le_pow v 3 (by decide); omega)) hq
      have hcop : ∀ d : Nat, Nat.gcd (3 ^ d) m = 1 := by
        have h3_dvd_g : ∀ n g : Nat, g ∣ 3 ^ n → 1 < g → 3 ∣ g := by
          intro n; induction n with
          | zero => intro g hd hgt; have := Nat.le_of_dvd (by decide) hd; omega
          | succ n ihn =>
            intro g hd hgt
            by_cases h3g : 3 ∣ g
            · exact h3g
            · exfalso
              have hcop_g : Nat.gcd 3 g = 1 := by
                have hle : Nat.gcd 3 g ≤ 3 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 3 g)
                have hpos : 0 < Nat.gcd 3 g := Nat.gcd_pos_of_pos_left g (by decide)
                have : Nat.gcd 3 g = 1 ∨ Nat.gcd 3 g = 2 ∨ Nat.gcd 3 g = 3 := by omega
                rcases this with h1 | h2 | h3
                · exact h1
                · have := Nat.gcd_dvd_left 3 g; rw [h2] at this; exact absurd this (by decide)
                · have := Nat.gcd_dvd_right 3 g; rw [h3] at this; exact absurd this h3g
              have hd' : g ∣ 3 ^ n := by
                rw [Nat.pow_succ] at hd
                have h1 : g ∣ g * 3 ^ n := Nat.dvd_mul_right g _
                have h2 : g ∣ Nat.gcd (g * 3 ^ n) (3 * 3 ^ n) := Nat.dvd_gcd h1 (by rwa [Nat.mul_comm])
                rw [Nat.gcd_mul_right, Nat.gcd_comm g 3, hcop_g, Nat.one_mul] at h2; exact h2
              exact h3g (ihn g hd' hgt)
        intro d
        by_cases hg : Nat.gcd (3 ^ d) m = 1
        · exact hg
        · exfalso
          have hg_pos : 0 < Nat.gcd (3 ^ d) m :=
            Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero (by have := Nat.one_le_pow d 3 (by decide); omega))
          have h3m := Nat.dvd_trans (h3_dvd_g d (Nat.gcd (3 ^ d) m) (Nat.gcd_dvd_left _ _) (by omega)) (Nat.gcd_dvd_right _ _)
          rcases h3m with ⟨c, hc⟩; omega
      have hdiv_fin : 3 ^ (e + (j' + 1) - v) ∣ choose (k' + 1) (j' + 1) * 3 ^ (j' + 1) := by
        have h1 : 3 ^ (e + (j' + 1) - v) ∣ 3 ^ (e + (j' + 1) - v) * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) :=
          Nat.dvd_mul_right _ _
        have h2 := Nat.dvd_gcd h1 hcancel_v
        rw [Nat.gcd_mul_right, hcop _, Nat.one_mul] at h2; exact h2
      have hge : e + 2 ≤ e + (j' + 1) - v := by
        by_cases h2 : j' + 1 = 2
        · have hv0 : v = 0 := by
            rw [h2] at h3v_le
            cases v with | zero => rfl | succ v' => rw [Nat.pow_succ] at h3v_le; have := Nat.one_le_pow v' 3 (by decide); omega
          omega
        · have := three_pow_le_imp_add2_le v (j' + 1) (by omega) h3v_le; omega
      exact Nat.dvd_trans (Nat.pow_dvd_pow 3 hge) hdiv_fin

theorem dvd_sum_range_lin_tail {d : Int} {f : Nat → ZTheta} {s : Nat}
    (h : ∀ j : Nat, s ≤ j → d ∣ lin (f j)) :
    ∀ n : Nat, s ≤ n → d ∣ (lin (sum_range f n) - lin (sum_range f s)) := by
  intro n; induction n with
  | zero =>
    intro hle; have hs0 : s = 0 := by omega
    subst hs0; exact ⟨0, by omega⟩
  | succ n ih =>
    intro hle
    by_cases hsn : s ≤ n
    · rcases ih hsn with ⟨q1, hq1⟩
      rcases h n hsn with ⟨q2, hq2⟩
      refine ⟨q1 + q2, ?_⟩
      simp only [sum_range, lin_add]
      grind
    · have hseq : s = n + 1 := by omega
      subst hseq; exact ⟨0, by omega⟩

theorem dvd_scale_lin {d k : Int} {x : ZTheta} (h : d ∣ k) : d ∣ lin (scale k x) := by
  rcases h with ⟨q, hq⟩
  refine ⟨q * lin x, ?_⟩
  rw [lin_scale, hq]; grind

theorem three_pow_nat_dvd_int {d a b : Nat} (h : 3 ^ d ∣ a * 3 ^ b) :
    ((3 ^ d : Nat) : Int) ∣ ((a : Int) * (-3 : Int) ^ b) := by
  have habs : ((a * 3 ^ b : Nat) : Int) ∣ ((a : Int) * (-3 : Int) ^ b) := by
    refine ⟨(-1 : Int) ^ b, ?_⟩
    have hneg : (-3 : Int) ^ b = (3 ^ b : Nat) * (-1 : Int) ^ b := by
      clear h
      induction b with
      | zero => simp
      | succ n ih => rw [Int.pow_succ, Nat.pow_succ, Int.natCast_mul, Int.pow_succ, ih]; grind
    rw [hneg, Int.natCast_mul]; grind
  exact Int.dvd_trans (Int.ofNat_dvd.mpr h) habs

/-- **Skolem's 3-Adic Theorem for `2 * b - c = 0` on `θ^n`**:
    for all `n : Nat`, `lin (θ^n) = 0 ↔ n = 0`. -/
theorem theta_pow_lin_eq_zero_iff (n : Nat) : lin (theta ^ n) = 0 ↔ n = 0 := by
  constructor
  · intro hlin0
    let k := n / 3
    let r := n % 3
    have hn : n = 3 * k + r := by omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with hr0 | hr1 | hr2
    · -- Case r = 0: n = 3k
      rw [hn, hr0, Nat.add_zero, theta_three_mul_pow k] at hlin0
      by_cases hk1 : 1 ≤ k
      · exfalso
        rcases exists_three_val k hk1 with ⟨e, m, hkm, hm3⟩
        have htail : ((3 ^ (e + 2) : Nat) : Int) ∣
            (lin (sum_range (binomTerm k) (k + 1)) - lin (sum_range (binomTerm k) 2)) := by
          apply dvd_sum_range_lin_tail _ (k + 1) (by omega)
          intro j hj
          unfold binomTerm
          apply dvd_scale_lin
          exact three_pow_nat_dvd_int (three_val_choose_ge2 ⟨m, hkm⟩ hj)
        have hhead : lin (sum_range (binomTerm k) 2) = -6 * (k : Int) := by
          simp only [sum_range, binomTerm, lin_add, lin_scale]
          have h0 : lin (0 : ZTheta) = 0 := by decide
          have h1 : lin (theta ^ 0) = 0 := by decide
          have h2 : lin (theta ^ 1) = 2 := by decide
          rw [h0, h1, h2, choose_one k, Int.pow_one]; grind
        rw [hlin0, hhead] at htail
        have hdiv : ((3 ^ (e + 2) : Nat) : Int) ∣ (6 * (k : Int)) := by
          rcases htail with ⟨q, hq⟩; exact ⟨q, by omega⟩
        have hdiv_nat : 3 ^ (e + 2) ∣ 6 * k := Int.ofNat_dvd.mp hdiv
        rw [hkm] at hdiv_nat
        have h6 : 6 * (3 ^ e * m) = 3 ^ (e + 1) * (2 * m) := by rw [Nat.pow_succ]; grind
        rw [h6] at hdiv_nat
        rcases hdiv_nat with ⟨q, hq⟩
        have hpow_split : 3 ^ (e + 2) = 3 ^ (e + 1) * 3 := Nat.pow_succ 3 (e + 1)
        rw [hpow_split, Nat.mul_assoc] at hq
        have h3m : 2 * m = 3 * q :=
          Nat.eq_of_mul_eq_mul_left
            (Nat.pos_of_ne_zero (by have := Nat.one_le_pow (e + 1) 3 (by decide); omega)) hq
        omega
      · omega
    · -- Case r = 1: n = 3k + 1 → lin ≡ 2 (mod 3), impossible!
      exfalso
      rw [hn, hr1, pow_add, pow_one, mul_comm, theta_three_mul_pow k, mul_sum_range] at hlin0
      have htail : (3 : Int) ∣
          (lin (sum_range (fun j => theta * binomTerm k j) (k + 1)) -
           lin (sum_range (fun j => theta * binomTerm k j) 1)) := by
        apply dvd_sum_range_lin_tail _ (k + 1) (by omega)
        intro j hj
        have hscale : theta * binomTerm k j =
            scale ((choose k j : Int) * (-3 : Int) ^ j) (theta * theta ^ j) := by
          unfold binomTerm; exact scale_mul_right _ _ _
        rw [hscale]
        apply dvd_scale_lin
        cases j with
        | zero => omega
        | succ j' =>
          refine ⟨-(choose k (j' + 1) : Int) * (-3 : Int) ^ j', ?_⟩
          rw [Int.pow_succ]; grind
      have hhead : lin (sum_range (fun j => theta * binomTerm k j) 1) = 2 := by
        simp only [sum_range, binomTerm, zero_add]
        rw [scale_mul_right, lin_scale]
        have h1 : lin (theta * theta ^ 0) = 2 := by decide
        rw [h1]; simp [choose]
      rw [hlin0, hhead] at htail
      rcases htail with ⟨q, hq⟩; omega
    · -- Case r = 2: n = 3k + 2 → lin ≡ -1 (mod 3), impossible!
      exfalso
      rw [hn, hr2, pow_add, mul_comm, theta_three_mul_pow k, mul_sum_range] at hlin0
      have htail : (3 : Int) ∣
          (lin (sum_range (fun j => theta ^ 2 * binomTerm k j) (k + 1)) -
           lin (sum_range (fun j => theta ^ 2 * binomTerm k j) 1)) := by
        apply dvd_sum_range_lin_tail _ (k + 1) (by omega)
        intro j hj
        have hscale : theta ^ 2 * binomTerm k j =
            scale ((choose k j : Int) * (-3 : Int) ^ j) (theta ^ 2 * theta ^ j) := by
          unfold binomTerm; exact scale_mul_right _ _ _
        rw [hscale]
        apply dvd_scale_lin
        cases j with
        | zero => omega
        | succ j' =>
          refine ⟨-(choose k (j' + 1) : Int) * (-3 : Int) ^ j', ?_⟩
          rw [Int.pow_succ]; grind
      have hhead : lin (sum_range (fun j => theta ^ 2 * binomTerm k j) 1) = -1 := by
        simp only [sum_range, binomTerm, zero_add]
        rw [scale_mul_right, lin_scale]
        have h1 : lin (theta ^ 2 * theta ^ 0) = -1 := by decide
        rw [h1]; simp [choose]
      rw [hlin0, hhead] at htail
      rcases htail with ⟨q, hq⟩; omega
  · rintro rfl; decide

end ZTheta

/-! ============================================================================
    PART 3: Complete Solution of the Thue Equation and `Q_5(z) = v^3`
    ============================================================================ -/

/-- **Unique Solution of the Entry 039 Cubic Thue Equation**:
    `-A^3 + 6 A^2 B + 3 A B^2 + 3 B^3 = 1 ↔ A = -1 ∧ B = 0`. -/
theorem thue_Q5_unique_solution (A B : Int) :
    -A ^ 3 + 6 * A ^ 2 * B + 3 * A * B ^ 2 + 3 * B ^ 3 = 1 ↔ A = -1 ∧ B = 0 := by
  constructor
  · intro heq
    let v : ZTheta := ⟨-A + 6 * B, B, 2 * B⟩
    have hn : ZTheta.norm v = 1 := by
      dsimp only [v]; unfold ZTheta.norm
      simp only [Int.pow_succ, Int.pow_zero] at heq
      grind
    have hlin : ZTheta.lin v = 0 := by
      show 2 * B - 2 * B = 0; omega
    rcases ZTheta.ztheta_unit_is_pow v hn with ⟨n, hvn⟩ | ⟨n, hvn⟩
    · have hlin0 : ZTheta.lin (ZTheta.theta ^ n) = 0 := by rw [← hvn]; exact hlin
      have hn0 : n = 0 := (ZTheta.theta_pow_lin_eq_zero_iff n).mp hlin0
      subst hn0
      have ha : -A + 6 * B = 1 := congrArg ZTheta.a hvn
      have hb : B = 0 := congrArg ZTheta.b hvn
      omega
    · exfalso
      have hlin0 : ZTheta.lin (ZTheta.thetaInv ^ (n + 1)) = 0 := by rw [← hvn]; exact hlin
      exact ZTheta.thetaInv_pow_lin_ne_zero n hlin0
  · rintro ⟨rfl, rfl⟩; decide

/-- **Complete Unconditional Solution of `Q_5(z) = v^3`**:
    for EVERY pair of integers `z, v`, `2000 * z ^ 4 - 100 * z ^ 2 + 1 = v ^ 3` implies `z = 0`. -/
theorem Q5_cube_implies_z_zero {z v : Int} (heq : 2000 * z ^ 4 - 100 * z ^ 2 + 1 = v ^ 3) :
    z = 0 := by
  rcases ZPhi.Q5_cube_implies_thue heq with ⟨A, B, hthue, hz⟩
  rcases (thue_Q5_unique_solution A B).mp hthue with ⟨rfl, rfl⟩
  have hz2 : z ^ 2 = 0 := by omega
  have hnat : z.natAbs * z.natAbs = 0 := by
    have hcast : ((z.natAbs * z.natAbs : Nat) : Int) = z ^ 2 := by
      rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
    omega
  rcases Nat.mul_eq_zero.mp hnat with h0 | h0 <;> exact Int.natAbs_eq_zero.mp h0

/-- **Unconditional Non-Existence for Nonzero `z`**:
    for EVERY nonzero integer `z`, `2000 * z ^ 4 - 100 * z ^ 2 + 1 ≠ v ^ 3`. -/
theorem Q5_cube_no_nonzero_z {z v : Int} (hz : z ≠ 0) :
    2000 * z ^ 4 - 100 * z ^ 2 + 1 ≠ v ^ 3 :=
  fun heq => hz (Q5_cube_implies_z_zero heq)

#print axioms ZPhi.Q5_cube_implies_thue
#print axioms ZTheta.ztheta_unit_is_pow
#print axioms ZTheta.thetaInv_pow_lin_ne_zero
#print axioms ZTheta.theta_pow_lin_eq_zero_iff
#print axioms thue_Q5_unique_solution
#print axioms Q5_cube_implies_z_zero
#print axioms Q5_cube_no_nonzero_z

end Q5CubicThueComplete


/-! ### Entry 045 glue: the unified 5-branch cofactor theorem -/

namespace W5EndToEnd

def chebT5 (y : Int) : Int := 16 * y ^ 5 - 20 * y ^ 3 + 5 * y

def chebW5 (y : Int) : Int := 16 * y ^ 4 - 20 * y ^ 2 + 5

def chebW5Div5 (z : Int) : Int := 2000 * z ^ 4 - 100 * z ^ 2 + 1

theorem chebT5_eq_mul_chebW5 (y : Int) : chebT5 y = y * chebW5 y := by
  unfold chebT5 chebW5
  simp [Int.pow_succ, Int.pow_zero]
  grind

/-- The `5 ∣ y` branch factorisation `T_5(5 z) = 25 z Q_5(z)`. -/
theorem chebT5_dvd5 (z : Int) : chebT5 (5 * z) = 25 * z * chebW5Div5 z := by
  unfold chebT5 chebW5Div5
  simp [Int.pow_succ, Int.pow_zero]
  grind

/-- **Branch `5 ∤ y` (Entries 035 + 038)**: for even `y` with `5 ∤ y`, `W_5(y)` is not a cube. -/
theorem W5_cube_no_sol_of_not_dvd5 {y v : Int} (hy_even : 2 ∣ y)
    (h5 : ¬ (5 : Int) ∣ y) (heq : chebW5 y = v ^ 3) : False := by
  have heq' : 16 * y ^ 4 - 20 * y ^ 2 + 5 = v ^ 3 := by
    simpa [chebW5] using heq
  rcases ZPhiW5CubicReduction.ZPhi.W5_cube_implies_thue h5 heq' with ⟨A, B, hthue, hsys⟩
  exact W5CubicThueComplete.ZTheta.W5_thue_no_even_y hy_even hthue hsys

/-- Powers modulo 5 only depend on the residue of the base. -/
private theorem pow_emod_five (v : Int) : ∀ n : Nat, v ^ n % 5 = (v % 5) ^ n % 5 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, Int.mul_emod, ih, Int.emod_emod,
      ← Int.mul_emod]

/-- **Direct 5-adic exclusion**: for every `y` with `5 ∣ y`, `W_5(y)` itself is not a cube. -/
theorem W5_cube_no_sol_of_dvd5 {y v : Int} (h5 : (5 : Int) ∣ y)
    (heq : chebW5 y = v ^ 3) : False := by
  rcases h5 with ⟨z, rfl⟩
  have hfactor : chebW5 (5 * z) = 5 * chebW5Div5 z := by
    unfold chebW5 chebW5Div5
    simp [Int.pow_succ, Int.pow_zero]
    grind
  have h5v3 : (5 : Int) ∣ v ^ 3 := by
    refine ⟨chebW5Div5 z, ?_⟩
    rw [← heq, hfactor]
  have hv5 : (5 : Int) ∣ v := by
    have hmod : v ^ 3 % 5 = 0 := Int.emod_eq_zero_of_dvd h5v3
    have hpow : v ^ 3 % 5 = (v % 5) ^ 3 % 5 := pow_emod_five v 3
    rw [hpow] at hmod
    have hr0 : 0 ≤ v % 5 := Int.emod_nonneg v (by decide)
    have hr5 : v % 5 < 5 := Int.emod_lt_of_pos v (by decide)
    have hr : v % 5 = 0 ∨ v % 5 = 1 ∨ v % 5 = 2 ∨ v % 5 = 3 ∨ v % 5 = 4 := by omega
    rcases hr with h | h | h | h | h
    · exact Int.dvd_of_emod_eq_zero h
    · exfalso; rw [h] at hmod; exact absurd hmod (by decide)
    · exfalso; rw [h] at hmod; exact absurd hmod (by decide)
    · exfalso; rw [h] at hmod; exact absurd hmod (by decide)
    · exfalso; rw [h] at hmod; exact absurd hmod (by decide)
  rcases hv5 with ⟨w, rfl⟩
  have hEq : 5 * chebW5Div5 z = (5 * w) ^ 3 := by
    rw [← hfactor, heq]
  have hCube : (5 * w) ^ 3 = 125 * w ^ 3 := by
    simp [Int.pow_succ, Int.pow_zero]
    grind
  have hQeq : chebW5Div5 z = 25 * w ^ 3 := by
    rw [hCube] at hEq
    omega
  have hQ25 : chebW5Div5 z % 25 = 1 := by
    unfold chebW5Div5
    have h : 2000 * z ^ 4 - 100 * z ^ 2 + 1 = 25 * (80 * z ^ 4 - 4 * z ^ 2) + 1 := by
      simp [Int.pow_succ, Int.pow_zero]
      grind
    rw [h, Int.mul_add_emod_self_left]
    decide
  have hQmod0 : chebW5Div5 z % 25 = 0 := Int.emod_eq_zero_of_dvd ⟨w ^ 3, hQeq⟩
  omega

/-- **Branch `5 ∣ y` (Entry 039)**: the coprime cofactor `Q_5(z)` is never a cube for `z ≠ 0`. -/
theorem Q5_cube_no_sol_of_ne_zero {z v : Int} (hz : z ≠ 0)
    (heq : chebW5Div5 z = v ^ 3) : False := by
  have heq' : 2000 * z ^ 4 - 100 * z ^ 2 + 1 = v ^ 3 := by
    simpa [chebW5Div5] using heq
  exact hz (Q5CubicThueComplete.Q5_cube_implies_z_zero heq')

/-- The branch-wise 5-cofactor: `W_5(y)` if `5 ∤ y`, and `Q_5(y / 5)` if `5 ∣ y`. -/
def W5Cofactor (y : Int) : Int :=
  if (5 : Int) ∣ y then chebW5Div5 (y / 5) else chebW5 y

/-- **Top theorem (Entry 045)**: for every nonzero even integer `y`, the branch-wise
    5-cofactor of `T_5(y)` is never a cube. -/
theorem T5_cofactor_no_cube {y v : Int} (hy_even : 2 ∣ y) (hy0 : y ≠ 0) :
    (¬ (5 : Int) ∣ y → chebW5 y ≠ v ^ 3) ∧
      ((5 : Int) ∣ y → chebW5Div5 (y / 5) ≠ v ^ 3) := by
  constructor
  · intro h5 heq
    exact W5_cube_no_sol_of_not_dvd5 hy_even h5 heq
  · intro h5 heq
    have hz0 : y / 5 ≠ 0 := by
      intro hz
      have hmod : y % 5 = 0 := Int.emod_eq_zero_of_dvd h5
      have hdiv := Int.emod_add_mul_ediv y 5
      rw [hmod] at hdiv
      rw [hz] at hdiv
      omega
    exact Q5_cube_no_sol_of_ne_zero hz0 heq

/-- **Top theorem (Entry 045, piecewise form)**: for every nonzero even integer `y`,
    `W5Cofactor y` is not a cube. -/
theorem W5Cofactor_no_cube {y v : Int} (hy_even : 2 ∣ y) (hy0 : y ≠ 0) :
    W5Cofactor y ≠ v ^ 3 := by
  intro heq
  unfold W5Cofactor at heq
  by_cases h5 : (5 : Int) ∣ y
  · rw [ite_eq_left h5] at heq
    have hz0 : y / 5 ≠ 0 := by
      intro hz
      have hmod : y % 5 = 0 := Int.emod_eq_zero_of_dvd h5
      have hdiv := Int.emod_add_mul_ediv y 5
      rw [hmod] at hdiv
      rw [hz] at hdiv
      omega
    exact Q5_cube_no_sol_of_ne_zero hz0 heq
  · rw [ite_eq_right h5] at heq
    exact W5_cube_no_sol_of_not_dvd5 hy_even h5 heq

#print axioms chebT5_eq_mul_chebW5
#print axioms chebT5_dvd5
#print axioms W5_cube_no_sol_of_not_dvd5
#print axioms W5_cube_no_sol_of_dvd5
#print axioms Q5_cube_no_sol_of_ne_zero
#print axioms T5_cofactor_no_cube
#print axioms W5Cofactor_no_cube

end W5EndToEnd
