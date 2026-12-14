/-
  Entry 040: Complete Unconditional Solution of Mordell's Equation `t^2 - 2 = a^3`
  (The `b = 1, s = 1` Branch of the Erdős 364 Endpoint Equation `b^3 t^2 = a^3 s^2 + 2`)

  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Mathematical architecture:
  1. Part 1 (`ZSqrt2`): Norm-Euclidean UFD + coprime cubic splitting + unit descent modulo cubes
     (`ε_0 ∈ {1, 1 + √2, -1 + √2}`). Parity mod 4 forces `t` odd, making `t + √2` and `t - √2`
     coprime in `Z[√2]`. Eliminating `ε_0 = 1` and unifying `ε_0 = ±1 + √2` reduces
     `t^2 - 2 = a^3` to the single cubic Thue equation `x^3 + 3 x v^2 - 2 v^3 = 1`.
  2. Part 2 (`ZAlpha`, `α^3 + 3α - 2 = 0`, discriminant `-216`, unit rank 1):
     Pure-integer Cholesky sum-of-squares fundamental unit theorem (`zalpha_unit_is_pow`)
     at `t_0 = 31/52` (`S = 5408`, `D = 35331`), proving every norm-1 unit is `u^n` or
     `(u⁻¹)^(n+1)` for `u = 1 - α - α^2`, `u⁻¹ = 17 + 3α + 5α^2`.
  3. Part 3 (Negative powers & Skolem 3-adic):
     All negative powers `(u⁻¹)^(n+1)` have strictly positive coordinates (`c > 0`), and
     for positive powers `u^3 = 1 + 3 γ` (`γ = 8 - 11α - 5α^2`), Skolem's 3-adic method
     proves `(u^n).c = 0 ↔ n = 0`, yielding `x = 1, v = 0`, hence `a = -1, t = ±1`.

  Main theorems (all verified over standard axioms `[propext, Classical.choice, Quot.sound]`):
  - `mordell_t2_sub_2_eq_a3_iff (a t : Int) : t ^ 2 - 2 = a ^ 3 ↔ a = -1 ∧ (t = 1 ∨ t = -1)`
  - `b1_s1_no_pos_solution {a t : Int} (ha : 0 < a) : t ^ 2 ≠ a ^ 3 + 2`
-/

namespace MordellB1S1Complete

/-! ============================================================================
    PART 1: Norm-Euclidean UFD & Cubic Reduction in `Z[√2]`
    ============================================================================ -/

@[ext]
structure ZSqrt2 where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace ZSqrt2

def zero : ZSqrt2 := ⟨0, 0⟩
def one : ZSqrt2 := ⟨1, 0⟩
def eps : ZSqrt2 := ⟨1, 1⟩
def epsInv : ZSqrt2 := ⟨-1, 1⟩
def ofInt (n : Int) : ZSqrt2 := ⟨n, 0⟩
def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : ZSqrt2) : ZSqrt2 := ⟨-x.re, -x.im⟩
def sub (x y : ZSqrt2) : ZSqrt2 := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : ZSqrt2) : ZSqrt2 :=
  ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : ZSqrt2) : ZSqrt2 := ⟨x.re, -x.im⟩
def norm (x : ZSqrt2) : Int := x.re * x.re - 2 * x.im * x.im
def natNorm (x : ZSqrt2) : Nat := Int.natAbs (norm x)

def pow (x : ZSqrt2) : Nat → ZSqrt2
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero ZSqrt2 := ⟨zero⟩
instance : One ZSqrt2 := ⟨one⟩
instance : Add ZSqrt2 := ⟨add⟩
instance : Neg ZSqrt2 := ⟨neg⟩
instance : Sub ZSqrt2 := ⟨sub⟩
instance : Mul ZSqrt2 := ⟨mul⟩
instance : HPow ZSqrt2 Nat ZSqrt2 := ⟨pow⟩

local macro "zs2_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    Neg.neg, OfNat.ofNat, Zero.zero, One.one, mul, add, sub, neg, zero, one, conj, ofInt,
    eps, epsInv, norm] <;> grind))

theorem mul_comm (x y : ZSqrt2) : x * y = y * x := by zs2_ring
theorem mul_assoc (x y z : ZSqrt2) : (x * y) * z = x * (y * z) := by zs2_ring
theorem one_mul (x : ZSqrt2) : (1 : ZSqrt2) * x = x := by zs2_ring
theorem mul_one (x : ZSqrt2) : x * (1 : ZSqrt2) = x := by rw [mul_comm, one_mul]
theorem zero_mul (x : ZSqrt2) : (0 : ZSqrt2) * x = 0 := by zs2_ring
theorem mul_zero (x : ZSqrt2) : x * (0 : ZSqrt2) = 0 := by rw [mul_comm, zero_mul]
theorem mul_add (x y z : ZSqrt2) : x * (y + z) = x * y + x * z := by zs2_ring
theorem add_mul (x y z : ZSqrt2) : (x + y) * z = x * z + y * z := by zs2_ring
theorem mul_sub (x y z : ZSqrt2) : x * (y - z) = x * y - x * z := by zs2_ring
theorem sub_mul (x y z : ZSqrt2) : (x - y) * z = x * z - y * z := by zs2_ring
theorem add_comm (x y : ZSqrt2) : x + y = y + x := by zs2_ring
theorem sub_add_cancel (x y : ZSqrt2) : (x - y) + y = x := by zs2_ring
theorem ofInt_mul (a b : Int) : ofInt a * ofInt b = ofInt (a * b) := by zs2_ring

theorem ofInt_pow (a : Int) : ∀ n : Nat, (ofInt a) ^ n = ofInt (a ^ n)
  | 0 => by rw [Int.pow_zero]; rfl
  | n + 1 => by
    show pow (ofInt a) n * ofInt a = ofInt (a ^ (n + 1))
    have ih : pow (ofInt a) n = ofInt (a ^ n) := ofInt_pow a n
    rw [ih, ofInt_mul, Int.pow_succ]

theorem pow_zero (x : ZSqrt2) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZSqrt2) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZSqrt2) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]
theorem pow_two (x : ZSqrt2) : x ^ 2 = x * x := by rw [pow_succ, pow_one]
theorem pow_three (x : ZSqrt2) : x ^ 3 = x * x * x := by rw [pow_succ, pow_two]

theorem mul_pow (x y : ZSqrt2) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by rw [pow_zero, pow_zero, pow_zero, one_mul]
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow x y n]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc (y ^ n) x y, mul_comm (y ^ n) x, mul_assoc]

theorem norm_mul (x y : ZSqrt2) : norm (x * y) = norm x * norm y := by
  simp only [norm, HMul.hMul, Mul.mul, mul]
  grind

theorem natNorm_mul (x y : ZSqrt2) : natNorm (x * y) = natNorm x * natNorm y := by
  simp only [natNorm, norm_mul, Int.natAbs_mul]

theorem natNorm_one : natNorm 1 = 1 := rfl
theorem natNorm_zero : natNorm 0 = 0 := rfl

theorem mul_conj (x : ZSqrt2) : x * conj x = ofInt (norm x) := by zs2_ring

/-- Irrationality of `√2`: `a^2 = 2 b^2 → a = 0 ∧ b = 0`. -/
theorem sq_eq_two_sq_zero : ∀ (n : Nat) (a b : Int), Int.natAbs a = n →
    a * a = 2 * b * b → a = 0 ∧ b = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hna h
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by
        by_cases hb : b = 0
        · exact hb
        · exfalso
          have hpos : 0 < Int.natAbs b := Int.natAbs_pos.mpr hb
          have hbb : b * b = ((Int.natAbs b * Int.natAbs b : Nat) : Int) :=
            (Int.natAbs_mul_self (a := b)).symm
          have hgt : 0 < Int.natAbs b * Int.natAbs b := Nat.mul_pos hpos hpos
          have h2bb : 2 * b * b = 2 * (b * b) := by grind
          omega
      exact ⟨rfl, hb0⟩
    · have ha_even : a % 2 = 0 := by
        have hmod : (a * a) % 2 = 0 := by
          rw [h]; have : 2 * b * b = 2 * (b * b) := by grind
          rw [this, Int.mul_emod_right]
        rw [Int.mul_emod] at hmod
        have hr : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rcases hr with h0 | h1
        · exact h0
        · rw [h1] at hmod; simp at hmod
      let a' := a / 2
      have ha_eq : a = 2 * a' := by omega
      have hb_eq : b * b = 2 * a' * a' := by rw [ha_eq] at h; grind
      have hb_even : b % 2 = 0 := by
        have hmod : (b * b) % 2 = 0 := by
          rw [hb_eq]; have : 2 * a' * a' = 2 * (a' * a') := by grind
          rw [this, Int.mul_emod_right]
        rw [Int.mul_emod] at hmod
        have hr : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases hr with h0 | h1
        · exact h0
        · rw [h1] at hmod; simp at hmod
      let b' := b / 2
      have hb_eq2 : b = 2 * b' := by omega
      have hnew : a' * a' = 2 * b' * b' := by rw [hb_eq2] at hb_eq; grind
      have hlt : Int.natAbs a' < n := by
        have hpos : 0 < Int.natAbs a := Int.natAbs_pos.mpr ha0
        omega
      have ⟨ha'0, hb'0⟩ := ih (Int.natAbs a') hlt a' b' rfl hnew
      omega

theorem natNorm_eq_zero_iff (x : ZSqrt2) : natNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : norm x = 0 := Int.natAbs_eq_zero.mp h
    unfold norm at h0
    have ⟨hre, him⟩ := sq_eq_two_sq_zero (Int.natAbs x.re) x.re x.im rfl (by omega)
    ext <;> assumption
  · rintro rfl; rfl

theorem mul_eq_zero_iff (x y : ZSqrt2) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have hn : natNorm (x * y) = 0 := by rw [h]; rfl
    rw [natNorm_mul] at hn
    rcases Nat.mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((natNorm_eq_zero_iff x).mp hx)
    · exact Or.inr ((natNorm_eq_zero_iff y).mp hy)
  · rintro (rfl | rfl)
    · exact zero_mul y
    · exact mul_zero x

theorem mul_left_cancel {a b c : ZSqrt2} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h0 : a * (b - c) = 0 := by
    rw [mul_sub, h]
    ext <;> show _ - _ = 0 <;> omega
  rcases (mul_eq_zero_iff a (b - c)).mp h0 with ha0 | hbc
  · exact absurd ha0 ha
  · have h1 := sub_add_cancel b c
    rw [hbc] at h1
    ext
    · have := congrArg ZSqrt2.re h1; show b.re = c.re; exact this.symm.trans (Int.zero_add c.re)
    · have := congrArg ZSqrt2.im h1; show b.im = c.im; exact this.symm.trans (Int.zero_add c.im)

/-! ### 1.2 Divisibility, Units, and Norm-Euclidean Division -/

def Dvd (a b : ZSqrt2) : Prop := ∃ c : ZSqrt2, b = a * c
def IsUnit (u : ZSqrt2) : Prop := ∃ v : ZSqrt2, u * v = 1
def Coprime (a b : ZSqrt2) : Prop := ∀ d : ZSqrt2, Dvd d a → Dvd d b → IsUnit d
def Irred (p : ZSqrt2) : Prop :=
  1 < natNorm p ∧ ∀ a b : ZSqrt2, p = a * b → IsUnit a ∨ IsUnit b

theorem isUnit_iff_natNorm_eq_one (u : ZSqrt2) : IsUnit u ↔ natNorm u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have h : natNorm u * natNorm v = 1 := by rw [← natNorm_mul, hv]; rfl
    exact Nat.eq_one_of_mul_eq_one_right h
  · intro h
    have hnorm : norm u = 1 ∨ norm u = -1 := by unfold natNorm at h; omega
    rcases hnorm with h1 | hm1
    · refine ⟨conj u, ?_⟩; rw [mul_conj, h1]; rfl
    · refine ⟨neg (conj u), ?_⟩
      have hmul : u * neg (conj u) = neg (u * conj u) := by zs2_ring
      rw [hmul, mul_conj, hm1]; ext <;> decide

theorem isUnit_mul {u v : ZSqrt2} (hu : IsUnit u) (hv : IsUnit v) : IsUnit (u * v) := by
  rw [isUnit_iff_natNorm_eq_one] at hu hv ⊢
  rw [natNorm_mul, hu, hv]

theorem dvd_refl (a : ZSqrt2) : Dvd a a := ⟨1, (mul_one a).symm⟩
theorem dvd_trans {a b c : ZSqrt2} (h1 : Dvd a b) (h2 : Dvd b c) : Dvd a c := by
  rcases h1 with ⟨x, rfl⟩; rcases h2 with ⟨y, rfl⟩; exact ⟨x * y, mul_assoc a x y⟩
theorem dvd_mul_right (a b : ZSqrt2) : Dvd a (a * b) := ⟨b, rfl⟩
theorem dvd_mul_left (a b : ZSqrt2) : Dvd b (a * b) := ⟨a, mul_comm a b⟩
theorem dvd_add {d a b : ZSqrt2} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a + b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x + y, (mul_add d x y).symm⟩
theorem dvd_sub {d a b : ZSqrt2} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a - b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x - y, (mul_sub d x y).symm⟩
theorem natNorm_dvd_of_dvd {a b : ZSqrt2} (h : Dvd a b) : natNorm a ∣ natNorm b := by
  rcases h with ⟨c, rfl⟩; exact ⟨natNorm c, natNorm_mul a c⟩

def nearestDiv (n d : Int) : Int :=
  if 0 < d then (2 * n + d) / (2 * d)
  else (2 * (-n) + (-d)) / (2 * (-d))

theorem nearestDiv_spec (n d : Int) (hd : d ≠ 0) :
    Int.natAbs (2 * (n - nearestDiv n d * d)) ≤ Int.natAbs d := by
  unfold nearestDiv
  by_cases hpos : 0 < d
  · simp only [hpos, ite_true]
    have hrem_nn : 0 ≤ (2 * n + d) % (2 * d) := Int.emod_nonneg _ (by omega)
    have hrem_lt : (2 * n + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ (by omega)
    have hdiv : (2 * n + d) % (2 * d) + (2 * d) * ((2 * n + d) / (2 * d)) = 2 * n + d :=
      Int.emod_add_mul_ediv (2 * n + d) (2 * d)
    have hdiff : 2 * (n - (2 * n + d) / (2 * d) * d) = (2 * n + d) % (2 * d) - d := by grind
    omega
  · simp only [hpos, ite_false]
    have hrem_nn : 0 ≤ (2 * (-n) + (-d)) % (2 * (-d)) := Int.emod_nonneg _ (by omega)
    have hrem_lt : (2 * (-n) + (-d)) % (2 * (-d)) < 2 * (-d) := Int.emod_lt_of_pos _ (by omega)
    have hdiv : (2 * (-n) + (-d)) % (2 * (-d)) + (2 * (-d)) * ((2 * (-n) + (-d)) / (2 * (-d))) =
                2 * (-n) + (-d) :=
      Int.emod_add_mul_ediv (2 * (-n) + (-d)) (2 * (-d))
    have hdiff : 2 * (n - (2 * (-n) + (-d)) / (2 * (-d)) * d) =
                 (-d) - (2 * (-n) + (-d)) % (2 * (-d)) := by grind
    omega

/-- Norm-Euclidean division in `Z[√2]`. -/
theorem zsqrt2_euclid_div (α β : ZSqrt2) (hβ : β ≠ 0) :
    ∃ q r : ZSqrt2, α = β * q + r ∧ natNorm r < natNorm β := by
  let d := norm β
  have hd_ne : d ≠ 0 := by
    intro h0
    have : natNorm β = 0 := by unfold natNorm; change Int.natAbs d = 0; rw [h0]; rfl
    exact hβ ((natNorm_eq_zero_iff β).mp this)
  let prod := α * conj β
  let q1 := nearestDiv prod.re d
  let q2 := nearestDiv prod.im d
  let q : ZSqrt2 := ⟨q1, q2⟩
  let r : ZSqrt2 := α - β * q
  refine ⟨q, r, ?_, ?_⟩
  · rw [add_comm, sub_add_cancel]
  · have hr_conj : r * conj β = ⟨prod.re - q1 * d, prod.im - q2 * d⟩ := by
      have h1 : r * conj β = α * conj β - (β * q) * conj β := sub_mul α (β * q) (conj β)
      rw [h1]
      have h2 : (β * q) * conj β = q * ofInt d := by
        rw [mul_assoc, mul_comm q (conj β), ← mul_assoc, mul_conj, mul_comm]
      rw [h2]
      ext <;> simp only [HSub.hSub, Sub.sub, sub, HMul.hMul, Mul.mul, mul, ofInt, prod, q, d] <;> grind
    have h1 := nearestDiv_spec prod.re d hd_ne
    have h2 := nearestDiv_spec prod.im d hd_ne
    let u := 2 * (prod.re - q1 * d)
    let v := 2 * (prod.im - q2 * d)
    have h4norm : 4 * norm (r * conj β) = u * u - 2 * v * v := by
      rw [hr_conj]; simp only [norm, u, v]; grind
    have hu_sq : u * u ≤ d * d := by
      have hu_le : Int.natAbs u ≤ Int.natAbs d := h1
      have hnat := Nat.mul_le_mul hu_le hu_le
      have e1 : u * u = ((Int.natAbs u * Int.natAbs u : Nat) : Int) := (Int.natAbs_mul_self (a := u)).symm
      have e2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
      omega
    have hv_sq : v * v ≤ d * d := by
      have hv_le : Int.natAbs v ≤ Int.natAbs d := h2
      have hnat := Nat.mul_le_mul hv_le hv_le
      have e1 : v * v = ((Int.natAbs v * Int.natAbs v : Nat) : Int) := (Int.natAbs_mul_self (a := v)).symm
      have e2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
      omega
    have hu_nn : 0 ≤ u * u := by have := (Int.natAbs_mul_self (a := u)).symm; omega
    have hv_nn : 0 ≤ v * v := by have := (Int.natAbs_mul_self (a := v)).symm; omega
    have hbound : Int.natAbs (4 * norm (r * conj β)) ≤ 2 * (Int.natAbs d * Int.natAbs d) := by
      have ed2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
      have hv2 : 2 * v * v = 2 * (v * v) := by grind
      omega
    have h4eq : Int.natAbs (4 * norm (r * conj β)) = 4 * (natNorm r * Int.natAbs d) := by
      rw [Int.natAbs_mul]
      have hrc : Int.natAbs (norm (r * conj β)) = natNorm r * Int.natAbs d := by
        show natNorm (r * conj β) = natNorm r * Int.natAbs d
        rw [natNorm_mul]
        have hconj : natNorm (conj β) = Int.natAbs d := by
          unfold natNorm norm conj d
          have h1 : β.re * β.re - 2 * (-β.im) * (-β.im) = β.re * β.re - 2 * β.im * β.im := by grind
          rw [h1]; rfl
        rw [hconj]
      rw [hrc]; rfl
    have hd_pos : 0 < Int.natAbs d := Int.natAbs_pos.mpr hd_ne
    have hmul_lt : 4 * (natNorm r * Int.natAbs d) < 4 * (Int.natAbs d * Int.natAbs d) := by
      have : 0 < Int.natAbs d * Int.natAbs d := Nat.mul_pos hd_pos hd_pos
      omega
    have hlt1 : natNorm r * Int.natAbs d < Int.natAbs d * Int.natAbs d := by omega
    exact Nat.lt_of_mul_lt_mul_right hlt1

/-! ### 1.3 Bézout, Irreducible = Prime, and Coprime Cubic Splitting -/

theorem zsqrt2_bezout : ∀ (n : Nat) (a b : ZSqrt2), natNorm b = n →
    ∃ g u v : ZSqrt2, g = u * a + v * b ∧ Dvd g a ∧ Dvd g b := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hnb
    by_cases hb0 : b = 0
    · subst hb0
      refine ⟨a, 1, 0, ?_, dvd_refl a, ⟨0, (mul_zero a).symm⟩⟩
      rw [one_mul, zero_mul]; zs2_ring
    · rcases zsqrt2_euclid_div a b hb0 with ⟨q, r, heq, hlt⟩
      rw [hnb] at hlt
      rcases ih (natNorm r) hlt b r rfl with ⟨g, u, v, hguv, hgb, hgr⟩
      refine ⟨g, v, u - v * q, ?_, ?_, hgb⟩
      · have hr_eq : r = a - b * q := by rw [heq, add_comm]; zs2_ring
        rw [hguv, hr_eq, mul_sub, sub_mul]; zs2_ring
      · rw [heq]; exact dvd_add (dvd_trans hgb (dvd_mul_right b q)) hgr

theorem zsqrt2_coprime_bezout {a b : ZSqrt2} (hcop : Coprime a b) :
    ∃ u v : ZSqrt2, u * a + v * b = 1 := by
  rcases zsqrt2_bezout (natNorm b) a b rfl with ⟨g, u, v, hguv, hga, hgb⟩
  rcases hcop g hga hgb with ⟨w, hw⟩
  refine ⟨w * u, w * v, ?_⟩
  calc (w * u) * a + (w * v) * b
      = w * (u * a + v * b) := by rw [mul_add, mul_assoc, mul_assoc]
    _ = w * g := by rw [← hguv]
    _ = 1 := by rw [mul_comm, hw]

theorem zsqrt2_euclid_lemma {a b c : ZSqrt2} (hcop : Coprime a b) (h : Dvd a (b * c)) :
    Dvd a c := by
  rcases zsqrt2_coprime_bezout hcop with ⟨u, v, huv⟩
  rcases h with ⟨k, hk⟩
  refine ⟨u * c + v * k, ?_⟩
  calc c = 1 * c := (one_mul c).symm
    _ = (u * a + v * b) * c := by rw [huv]
    _ = u * a * c + v * (b * c) := by rw [add_mul]; congr 1; rw [mul_assoc]
    _ = u * a * c + v * (a * k) := by rw [hk]
    _ = a * (u * c + v * k) := by zs2_ring

theorem zsqrt2_coprime_of_irred_not_dvd {p a : ZSqrt2} (hp : Irred p) (hndvd : ¬ Dvd p a) :
    Coprime p a := by
  intro d hdp hda
  rcases hdp with ⟨c, hc⟩
  rcases hp.2 d c hc with hdu | hcu
  · exact hdu
  · exfalso
    rcases hcu with ⟨cInv, hcInv⟩
    have hpd : Dvd p d := ⟨cInv, by rw [hc, mul_assoc, hcInv, mul_one]⟩
    exact hndvd (dvd_trans hpd hda)

theorem zsqrt2_irred_dvd_mul {p a b : ZSqrt2} (hp : Irred p) (h : Dvd p (a * b)) :
    Dvd p a ∨ Dvd p b := by
  by_cases ha : Dvd p a
  · exact Or.inl ha
  · exact Or.inr (zsqrt2_euclid_lemma (zsqrt2_coprime_of_irred_not_dvd hp ha) h)

theorem zsqrt2_coprime_mul_left {a b c : ZSqrt2} (hab : Coprime a c) (hbc : Coprime b c) :
    Coprime (a * b) c := by
  intro d hdab hdc
  rcases zsqrt2_coprime_bezout hab with ⟨s1, t1, h1⟩
  rcases zsqrt2_coprime_bezout hbc with ⟨s2, t2, h2⟩
  have hprod : (s1 * s2) * (a * b) + (s1 * a * t2 + t1 * s2 * b + t1 * t2 * c) * c = 1 := by
    have : (s1 * a + t1 * c) * (s2 * b + t2 * c) = 1 := by rw [h1, h2, one_mul]
    rw [← this]; zs2_ring
  have hd1 : Dvd d 1 := by
    rw [← hprod]
    exact dvd_add (dvd_trans hdab (dvd_mul_left _ _)) (dvd_trans hdc (dvd_mul_left _ _))
  rcases hd1 with ⟨inv, hinv⟩
  exact ⟨inv, hinv.symm⟩

theorem zsqrt2_coprime_cube_left {a c : ZSqrt2} (hac : Coprime a c) : Coprime (a ^ 3) c := by
  rw [pow_three]
  exact zsqrt2_coprime_mul_left (zsqrt2_coprime_mul_left hac hac) hac

theorem zsqrt2_exists_irred_factor : ∀ (n : Nat) (z : ZSqrt2), natNorm z = n → 1 < n →
    ∃ p : ZSqrt2, Irred p ∧ Dvd p z := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hzn h1
    by_cases hirr : Irred z
    · exact ⟨z, hirr, dvd_refl z⟩
    · have hdecomp : ∃ a b : ZSqrt2, z = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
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

theorem zsqrt2_coprime_of_dvd_left {a a' b : ZSqrt2} (hd : Dvd a' a) (hcop : Coprime a b) :
    Coprime a' b :=
  fun d hda' hdb => hcop d (dvd_trans hda' hd) hdb

/-- UFD coprime cubic splitting in `Z[√2]`. -/
theorem zsqrt2_coprime_mul_eq_cube :
    ∀ (n : Nat) (a b c : ZSqrt2), natNorm a = n → c ≠ 0 → Coprime a b → a * b = c ^ 3 →
      ∃ u α : ZSqrt2, IsUnit u ∧ a = u * α ^ 3 := by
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
      rcases zsqrt2_exists_irred_factor n a han hgt1 with ⟨p, hp, hpa⟩
      have hp0 : p ≠ 0 := by
        intro h; subst h; have := hp.1; rw [natNorm_zero] at this; omega
      have hpc3 : Dvd p (c ^ 3) := dvd_trans hpa ⟨b, heq.symm⟩
      have hpc : Dvd p c := by
        rw [pow_three] at hpc3
        rcases zsqrt2_irred_dvd_mul hp hpc3 with h2 | h1
        · rcases zsqrt2_irred_dvd_mul hp h2 with h1' | h1' <;> exact h1'
        · exact h1
      rcases hpc with ⟨c', hc'⟩
      have hp3_ab : Dvd (p ^ 3) (a * b) := ⟨c' ^ 3, by rw [heq, hc', mul_pow]⟩
      have hp_ndvd_b : ¬ Dvd p b := by
        intro hpb
        have hpu : IsUnit p := hcop p hpa hpb
        have h1 := (isUnit_iff_natNorm_eq_one p).mp hpu
        have := hp.1; omega
      have hp3_cop_b : Coprime (p ^ 3) b :=
        zsqrt2_coprime_cube_left (zsqrt2_coprime_of_irred_not_dvd hp hp_ndvd_b)
      have hp3_a : Dvd (p ^ 3) a := by
        rw [mul_comm] at hp3_ab
        exact zsqrt2_euclid_lemma hp3_cop_b hp3_ab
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
      have ha'_cop : Coprime a' b := zsqrt2_coprime_of_dvd_left ⟨p ^ 3, by rw [ha', mul_comm]⟩ hcop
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

/-! ### 1.4 Complete Unit Descent Modulo Cubes in `Z[√2]` -/

theorem eps_mul_inv : eps * epsInv = 1 := by ext <;> decide
theorem epsInv_mul : epsInv * eps = 1 := by ext <;> decide

theorem unit_step_eps_mod_cubes {ε0 c : ZSqrt2} (hε : ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) :
    ∃ ε1 c1 : ZSqrt2, (ε1 = 1 ∨ ε1 = eps ∨ ε1 = epsInv) ∧ (ε0 * c ^ 3) * eps = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * eps = (ε0 * eps) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) eps, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨eps, c, Or.inr (Or.inl rfl), by rw [one_mul]⟩
  · refine ⟨epsInv, eps * c, Or.inr (Or.inr rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1
  · exact ⟨1, c, Or.inl rfl, by rw [epsInv_mul]⟩

theorem unit_step_epsInv_mod_cubes {ε0 c : ZSqrt2} (hε : ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) :
    ∃ ε1 c1 : ZSqrt2, (ε1 = 1 ∨ ε1 = eps ∨ ε1 = epsInv) ∧ (ε0 * c ^ 3) * epsInv = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * epsInv = (ε0 * epsInv) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) epsInv, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨epsInv, c, Or.inr (Or.inr rfl), by rw [one_mul]⟩
  · exact ⟨1, c, Or.inl rfl, by rw [eps_mul_inv]⟩
  · refine ⟨eps, epsInv * c, Or.inr (Or.inl rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Helper: if `x > 0`, `y > 0`, `x^2 - 2 y^2 = ±1`, then either `(x, y) = (1, 1)` or `y < x < 2 y`. -/
private theorem pell2_pos_bounds {x y : Int} (hx : 0 < x) (hy : 0 < y)
    (hn : x * x - 2 * y * y = 1 ∨ x * x - 2 * y * y = -1) :
    (x = 1 ∧ y = 1) ∨ (y < x ∧ x < 2 * y) := by
  by_cases h1 : x = 1 ∧ y = 1
  · exact Or.inl h1
  · right
    have hgt : y < x := by
      by_cases hle : x ≤ y
      · exfalso
        have hsq : x * x ≤ y * y := Int.mul_le_mul hle hle (by omega) (by omega)
        have hyy : 1 ≤ y * y := Int.mul_le_mul (by omega : (1 : Int) ≤ y) (by omega : (1 : Int) ≤ y) (by decide) (by omega)
        have h2yy : 2 * y * y = 2 * (y * y) := by grind
        have hyy1 : y * y = 1 := by omega
        have hy1 : y = 1 := by
          have h1' : (y * y).natAbs = y.natAbs * y.natAbs := Int.natAbs_mul y y
          rw [hyy1] at h1'
          have := Nat.eq_one_of_mul_eq_one_right h1'.symm
          omega
        have hx1 : x = 1 := by omega
        exact h1 ⟨hx1, hy1⟩
      · omega
    have hlt : x < 2 * y := by
      by_cases hge : 2 * y ≤ x
      · exfalso
        have hsq : (2 * y) * (2 * y) ≤ x * x := Int.mul_le_mul hge hge (by omega) (by omega)
        have h4 : (2 * y) * (2 * y) = 4 * (y * y) := by grind
        have hyy : 1 ≤ y * y := Int.mul_le_mul (by omega : (1 : Int) ≤ y) (by omega : (1 : Int) ≤ y) (by decide) (by omega)
        have h2yy : 2 * y * y = 2 * (y * y) := by grind
        omega
      · omega
    exact ⟨hgt, hlt⟩

/-- Complete unit descent modulo cubes in `Z[√2]`:
    every unit `u` of `Z[√2]` has the form `u = ε_0 * c^3` with `ε_0 ∈ {1, 1 + √2, -1 + √2}`. -/
theorem zsqrt2_unit_mod_cubes_aux : ∀ (n : Nat) (u : ZSqrt2),
    Int.natAbs u.re + Int.natAbs u.im = n → IsUnit u →
    ∃ ε0 c : ZSqrt2, (ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) ∧ u = ε0 * c ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hsz hu
    have hn1 : u.re * u.re - 2 * u.im * u.im = 1 ∨ u.re * u.re - 2 * u.im * u.im = -1 := by
      have : Int.natAbs (norm u) = 1 := (isUnit_iff_natNorm_eq_one u).mp hu
      unfold norm at this; omega
    by_cases him0 : u.im = 0
    · have hre1 : u.re = 1 ∨ u.re = -1 := by
        rw [him0] at hn1
        have hsq : u.re * u.re = 1 := by have := int_sq_nonneg u.re; omega
        have h1 : (u.re * u.re).natAbs = u.re.natAbs * u.re.natAbs := Int.natAbs_mul u.re u.re
        rw [hsq] at h1
        have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
      rcases hre1 with hre | hre
      · exact ⟨1, 1, Or.inl rfl, by ext; exact hre; exact him0⟩
      · refine ⟨1, neg 1, Or.inl rfl, ?_⟩
        ext
        · rw [hre]; decide
        · rw [him0]; decide
    · by_cases hre0 : u.re = 0
      · exfalso
        rw [hre0] at hn1
        have hsq := int_sq_nonneg u.im
        have h2 : 2 * u.im * u.im = 2 * (u.im * u.im) := by grind
        omega
      · -- Both u.re ≠ 0 and u.im ≠ 0; handle the 4 sign quadrants cleanly
        by_cases hre_pos : 0 < u.re
        · by_cases him_pos : 0 < u.im
          · -- Quadrant (+, +): base (1, 1) = eps, else multiply by epsInv
            rcases pell2_pos_bounds hre_pos him_pos hn1 with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · exact ⟨eps, 1, Or.inr (Or.inl rfl), by ext; exact h1; exact h2⟩
            · let u' := u * epsInv
              have hu'_re : u'.re = 2 * u.im - u.re := by show u.re * (-1) + 2 * u.im * 1 = 2 * u.im - u.re; grind
              have hu'_im : u'.im = u.re - u.im := by show u.re * 1 + u.im * (-1) = u.re - u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨eps, epsInv_mul⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_eps_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (epsInv * eps) := by rw [epsInv_mul]
                _ = u' * eps := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * eps := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
          · -- Quadrant (+, -): base (1, -1) = epsInv * (-1)^3, else multiply by eps
            have him_neg : 0 < -u.im := by omega
            have hn' : u.re * u.re - 2 * (-u.im) * (-u.im) = 1 ∨ u.re * u.re - 2 * (-u.im) * (-u.im) = -1 := by
              have : 2 * (-u.im) * (-u.im) = 2 * u.im * u.im := by grind
              rw [this]; exact hn1
            rcases pell2_pos_bounds hre_pos him_neg hn' with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · refine ⟨epsInv, neg 1, Or.inr (Or.inr rfl), ?_⟩
              ext
              · rw [h1]; decide
              · have : u.im = -1 := by omega
                rw [this]; decide
            · let u' := u * eps
              have hu'_re : u'.re = u.re + 2 * u.im := by show u.re * 1 + 2 * u.im * 1 = u.re + 2 * u.im; grind
              have hu'_im : u'.im = u.re + u.im := by show u.re * 1 + u.im * 1 = u.re + u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨epsInv, eps_mul_inv⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_epsInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (eps * epsInv) := by rw [eps_mul_inv]
                _ = u' * epsInv := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * epsInv := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
        · have hre_neg : 0 < -u.re := by omega
          by_cases him_pos : 0 < u.im
          · -- Quadrant (-, +): base (-1, 1) = epsInv, else multiply by eps
            have hn' : (-u.re) * (-u.re) - 2 * u.im * u.im = 1 ∨ (-u.re) * (-u.re) - 2 * u.im * u.im = -1 := by
              have : (-u.re) * (-u.re) = u.re * u.re := by grind
              rw [this]; exact hn1
            rcases pell2_pos_bounds hre_neg him_pos hn' with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · exact ⟨epsInv, 1, Or.inr (Or.inr rfl), by ext; (show u.re = -1; omega); exact h2⟩
            · let u' := u * eps
              have hu'_re : u'.re = u.re + 2 * u.im := by show u.re * 1 + 2 * u.im * 1 = u.re + 2 * u.im; grind
              have hu'_im : u'.im = u.re + u.im := by show u.re * 1 + u.im * 1 = u.re + u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨epsInv, eps_mul_inv⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_epsInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (eps * epsInv) := by rw [eps_mul_inv]
                _ = u' * epsInv := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * epsInv := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
          · -- Quadrant (-, -): base (-1, -1) = eps * (-1)^3, else multiply by epsInv
            have him_neg : 0 < -u.im := by omega
            have hn' : (-u.re) * (-u.re) - 2 * (-u.im) * (-u.im) = 1 ∨
                       (-u.re) * (-u.re) - 2 * (-u.im) * (-u.im) = -1 := by
              have h1 : (-u.re) * (-u.re) = u.re * u.re := by grind
              have h2 : 2 * (-u.im) * (-u.im) = 2 * u.im * u.im := by grind
              rw [h1, h2]; exact hn1
            rcases pell2_pos_bounds hre_neg him_neg hn' with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · refine ⟨eps, neg 1, Or.inr (Or.inl rfl), ?_⟩
              ext
              · have : u.re = -1 := by omega
                rw [this]; decide
              · have : u.im = -1 := by omega
                rw [this]; decide
            · let u' := u * epsInv
              have hu'_re : u'.re = 2 * u.im - u.re := by show u.re * (-1) + 2 * u.im * 1 = 2 * u.im - u.re; grind
              have hu'_im : u'.im = u.re - u.im := by show u.re * 1 + u.im * (-1) = u.re - u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨eps, epsInv_mul⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_eps_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (epsInv * eps) := by rw [epsInv_mul]
                _ = u' * eps := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * eps := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep

theorem zsqrt2_unit_mod_cubes (u : ZSqrt2) (hu : IsUnit u) :
    ∃ ε0 c : ZSqrt2, (ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) ∧ u = ε0 * c ^ 3 :=
  zsqrt2_unit_mod_cubes_aux (Int.natAbs u.re + Int.natAbs u.im) u rfl hu

/-! ### 1.5 Exact Reduction of `t^2 - 2 = a^3` to `x^3 + 3 x v^2 - 2 v^3 = 1` -/

/-- If `t^2 - 2 = a^3`, then `t` must be odd (since cubes mod 4 are `0, 1, 3`, never `2`). -/
theorem mordell_t_odd {a t : Int} (h : t ^ 2 - 2 = a ^ 3) : t % 2 = 1 := by
  by_cases he : t % 2 = 0
  · exfalso
    let qt := t / 2
    have ht : t = 2 * qt := by omega
    have hlhs : (t ^ 2 - 2) % 4 = 2 := by
      have : t ^ 2 - 2 = 4 * (qt * qt - 1) + 2 := by
        rw [ht]; simp [Int.pow_succ, Int.pow_zero]; grind
      rw [this, Int.mul_add_emod_self_left]; decide
    let qa := a / 4; let ra := a % 4
    have ha : a = 4 * qa + ra := by have := Int.emod_add_mul_ediv a 4; omega
    have hra : 0 ≤ ra ∧ ra < 4 := ⟨Int.emod_nonneg a (by decide), Int.emod_lt_of_pos a (by decide)⟩
    have hrhs : (a ^ 3) % 4 = (ra * ra * ra) % 4 := by
      have : a ^ 3 = 4 * (16 * qa * qa * qa + 12 * qa * qa * ra + 3 * qa * ra * ra) + ra * ra * ra := by
        rw [ha]; simp [Int.pow_succ, Int.pow_zero]; grind
      rw [this, Int.mul_add_emod_self_left]
    rw [h] at hlhs
    rw [hrhs] at hlhs
    have hcases : ra = 0 ∨ ra = 1 ∨ ra = 2 ∨ ra = 3 := by omega
    rcases hcases with r | r | r | r <;> rw [r] at hlhs <;> omega
  · omega

/-- For odd `t`, `⟨t, 1⟩` and `⟨t, -1⟩` are coprime in `Z[√2]`. -/
theorem coprime_t_sqrt2 {t : Int} (ht : t % 2 = 1) :
    Coprime ⟨t, 1⟩ (conj ⟨t, 1⟩) := by
  let α : ZSqrt2 := ⟨t, 1⟩
  intro d hd1 hd2
  have hd_diff : Dvd d ⟨0, 2⟩ := by
    have heq : α - conj α = ⟨0, 2⟩ := by zs2_ring
    rw [← heq]
    exact dvd_sub hd1 hd2
  have hdvd8 : natNorm d ∣ 8 := by
    have h := natNorm_dvd_of_dvd hd_diff
    have hn8 : natNorm ⟨0, 2⟩ = 8 := by decide
    rwa [hn8] at h
  have hdvd_α : natNorm d ∣ natNorm α := natNorm_dvd_of_dvd hd1
  have hα_odd : natNorm α % 2 = 1 := by
    have h1 : norm α % 2 = 1 := by
      unfold norm α
      let q := t / 2
      have htq : t = 2 * q + 1 := by omega
      have : t * t - 2 * 1 * 1 = 2 * (2 * q * q + 2 * q - 1) + 1 := by rw [htq]; grind
      rw [this, Int.mul_add_emod_self_left]; decide
    unfold natNorm
    have h2 : ((norm α).natAbs : Int) = norm α ∨ ((norm α).natAbs : Int) = -norm α := by omega
    rcases h2 with heq | heq <;> omega
  have hd_eq1 : natNorm d = 1 := by
    have hle := Nat.le_of_dvd (by decide) hdvd8
    have hpos : 0 < natNorm d := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0] at hdvd8; rcases hdvd8 with ⟨k, hk⟩; simp at hk)
    have hcases : natNorm d = 1 ∨ natNorm d = 2 ∨ natNorm d = 3 ∨ natNorm d = 4 ∨
                  natNorm d = 5 ∨ natNorm d = 6 ∨ natNorm d = 7 ∨ natNorm d = 8 := by omega
    rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact h1
    · rw [h2] at hdvd_α; rcases hdvd_α with ⟨k, hk⟩; omega
    · rw [h3] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h4] at hdvd_α; rcases hdvd_α with ⟨k, hk⟩; omega
    · rw [h5] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h6] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h7] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h8] at hdvd_α; rcases hdvd_α with ⟨k, hk⟩; omega
  exact (isUnit_iff_natNorm_eq_one d).mpr hd_eq1

/-- Exact reduction of `t^2 - 2 = a^3` to the cubic Thue equation `x^3 + 3 x v^2 - 2 v^3 = 1`
    with explicit reconstruction of `t` (up to sign). -/
theorem mordell_implies_cubic_thue {a t : Int} (heq : t ^ 2 - 2 = a ^ 3) :
    ∃ x v : Int, x ^ 3 + 3 * x * v ^ 2 - 2 * v ^ 3 = 1 ∧
      (t = (x - v) ^ 3 + 6 * (x - v) ^ 2 * v + 6 * (x - v) * v ^ 2 + 4 * v ^ 3 ∨
       t = -((x - v) ^ 3 + 6 * (x - v) ^ 2 * v + 6 * (x - v) * v ^ 2 + 4 * v ^ 3)) := by
  have ht_odd : t % 2 = 1 := mordell_t_odd heq
  let α : ZSqrt2 := ⟨t, 1⟩
  have hprod : α * conj α = (ofInt a) ^ 3 := by
    rw [mul_conj, ofInt_pow]
    congr 1
    have hn : norm α = t ^ 2 - 2 := by
      unfold α norm; simp [Int.pow_succ, Int.pow_zero]
    rw [hn, heq]
  have ha_ne0 : ofInt a ≠ 0 := by
    intro h0
    have ha0 : a = 0 := congrArg ZSqrt2.re h0
    rw [ha0] at heq
    let q := t / 2
    have htq : t = 2 * q + 1 := by omega
    have hodd : (t ^ 2 - 2) % 2 = 1 := by
      have : t ^ 2 - 2 = 2 * (2 * q * q + 2 * q - 1) + 1 := by
        rw [htq]; simp [Int.pow_succ, Int.pow_zero]; grind
      rw [this, Int.mul_add_emod_self_left]; decide
    rw [heq] at hodd; simp at hodd
  have hcop : Coprime α (conj α) := coprime_t_sqrt2 ht_odd
  rcases zsqrt2_coprime_mul_eq_cube (natNorm α) α (conj α) (ofInt a) rfl ha_ne0 hcop hprod with
    ⟨u, γ, hu, hα_eq⟩
  rcases zsqrt2_unit_mod_cubes u hu with ⟨ε0, c, hε0, hu_eq⟩
  let δ : ZSqrt2 := c * γ
  have hmain : α = ε0 * δ ^ 3 := by rw [hα_eq, hu_eq, mul_assoc, ← mul_pow]
  let U : Int := δ.re
  let V : Int := δ.im
  have hcube_re : (δ ^ 3).re = U * U * U + 6 * U * V * V := by
    rw [pow_three]; dsimp only [U, V, HMul.hMul, Mul.mul, mul]; grind
  have hcube_im : (δ ^ 3).im = 3 * U * U * V + 2 * V * V * V := by
    rw [pow_three]; dsimp only [U, V, HMul.hMul, Mul.mul, mul]; grind
  rcases hε0 with rfl | rfl | rfl
  · -- Case ε0 = 1: Im part gives V * (3 U^2 + 2 V^2) = 1, impossible!
    exfalso
    rw [one_mul] at hmain
    have him : (1 : Int) = 3 * U * U * V + 2 * V * V * V := by
      have h0 : (1 : Int) = (δ ^ 3).im := congrArg ZSqrt2.im hmain
      exact h0.trans hcube_im
    have hU2 : 0 ≤ U * U := int_sq_nonneg U
    have hV2 : 0 ≤ V * V := int_sq_nonneg V
    have hfac : V * (3 * (U * U) + 2 * (V * V)) = 1 := by grind
    have hpos : 0 < V := by
      by_cases hv : V ≤ 0
      · have hle : V * (3 * (U * U) + 2 * (V * V)) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg hv (by omega)
        omega
      · omega
    have hV1 : V = 1 := by
      have h1 : (V * (3 * (U * U) + 2 * (V * V))).natAbs =
                V.natAbs * (3 * (U * U) + 2 * (V * V)).natAbs := Int.natAbs_mul _ _
      rw [hfac] at h1
      have := Nat.eq_one_of_mul_eq_one_right h1.symm
      omega
    rw [hV1] at hfac; omega
  · -- Case ε0 = 1 + √2: substitute x = U + V, v = V
    have hre : t = (δ ^ 3).re + 2 * (δ ^ 3).im := by
      have h0 : t = (eps * δ ^ 3).re := congrArg ZSqrt2.re hmain
      have h1 : (eps * δ ^ 3).re = (δ ^ 3).re + 2 * (δ ^ 3).im := by
        show 1 * (δ ^ 3).re + 2 * 1 * (δ ^ 3).im = _; grind
      exact h0.trans h1
    have him : (1 : Int) = (δ ^ 3).re + (δ ^ 3).im := by
      have h0 : (1 : Int) = (eps * δ ^ 3).im := congrArg ZSqrt2.im hmain
      have h1 : (eps * δ ^ 3).im = (δ ^ 3).re + (δ ^ 3).im := by
        show 1 * (δ ^ 3).im + 1 * (δ ^ 3).re = _; grind
      exact h0.trans h1
    rw [hcube_re, hcube_im] at hre him
    refine ⟨U + V, V, ?_, Or.inl ?_⟩
    · simp [Int.pow_succ, Int.pow_zero]; grind
    · simp [Int.pow_succ, Int.pow_zero]; grind
  · -- Case ε0 = -1 + √2: substitute x = U - V, v = -V
    have hre : t = -(δ ^ 3).re + 2 * (δ ^ 3).im := by
      have h0 : t = (epsInv * δ ^ 3).re := congrArg ZSqrt2.re hmain
      have h1 : (epsInv * δ ^ 3).re = -(δ ^ 3).re + 2 * (δ ^ 3).im := by
        show (-1) * (δ ^ 3).re + 2 * 1 * (δ ^ 3).im = _; grind
      exact h0.trans h1
    have him : (1 : Int) = (δ ^ 3).re - (δ ^ 3).im := by
      have h0 : (1 : Int) = (epsInv * δ ^ 3).im := congrArg ZSqrt2.im hmain
      have h1 : (epsInv * δ ^ 3).im = (δ ^ 3).re - (δ ^ 3).im := by
        show (-1) * (δ ^ 3).im + 1 * (δ ^ 3).re = _; grind
      exact h0.trans h1
    rw [hcube_re, hcube_im] at hre him
    refine ⟨U - V, -V, ?_, Or.inr ?_⟩
    · simp [Int.pow_succ, Int.pow_zero]; grind
    · simp [Int.pow_succ, Int.pow_zero]; grind

end ZSqrt2

/-! ============================================================================
    PART 2: Cubic Ring `Z[α]` (`α^3 = 2 - 3α`, Discriminant `-216`)
            & Pure-Integer Fundamental Unit Theorem
    ============================================================================ -/

@[ext]
structure ZAlpha where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr

namespace ZAlpha

def zero : ZAlpha := ⟨0, 0, 0⟩
def one  : ZAlpha := ⟨1, 0, 0⟩
def fundU : ZAlpha := ⟨1, -1, -1⟩
def fundUInv : ZAlpha := ⟨17, 3, 5⟩
def gamma : ZAlpha := ⟨8, -11, -5⟩
def add (x y : ZAlpha) : ZAlpha := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def sub (x y : ZAlpha) : ZAlpha := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
def scale (k : Int) (x : ZAlpha) : ZAlpha := ⟨k * x.a, k * x.b, k * x.c⟩

/-- Multiplication in `Z[α]` using `α^3 = 2 - 3α` and `α^4 = 2α - 3α^2`. -/
def mul (x y : ZAlpha) : ZAlpha :=
  ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a - 3 * (x.b * y.c + x.c * y.b) + 2 * x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - 3 * x.c * y.c⟩

def pow (x : ZAlpha) : Nat → ZAlpha
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- Norm in `Z[α]`: determinant of multiplication by `a + bα + cα^2`. -/
def norm (x : ZAlpha) : Int :=
  let a := x.a; let b := x.b; let c := x.c
  a * ((a - 3 * c) * (a - 3 * c) - (2 * c - 3 * b) * b) -
  (2 * c) * (b * (a - 3 * c) - (2 * c - 3 * b) * c) +
  (2 * b) * (b * b - (a - 3 * c) * c)

instance : Zero ZAlpha := ⟨zero⟩
instance : One ZAlpha := ⟨one⟩
instance : Add ZAlpha := ⟨add⟩
instance : Sub ZAlpha := ⟨sub⟩
instance : Mul ZAlpha := ⟨mul⟩
instance : HPow ZAlpha Nat ZAlpha := ⟨pow⟩

local macro "za_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    OfNat.ofNat, Zero.zero, One.one, mul, add, sub, zero, one, scale, fundU, fundUInv, gamma] <;> grind))

theorem mul_comm (x y : ZAlpha) : x * y = y * x := by za_ring
theorem mul_assoc (x y z : ZAlpha) : (x * y) * z = x * (y * z) := by za_ring
theorem one_mul (x : ZAlpha) : (1 : ZAlpha) * x = x := by za_ring
theorem mul_one (x : ZAlpha) : x * (1 : ZAlpha) = x := by rw [mul_comm, one_mul]
theorem add_zero (x : ZAlpha) : x + 0 = x := by za_ring
theorem zero_add (x : ZAlpha) : 0 + x = x := by za_ring
theorem add_comm (x y : ZAlpha) : x + y = y + x := by za_ring
theorem add_assoc (x y z : ZAlpha) : (x + y) + z = x + (y + z) := by za_ring
theorem mul_add (x y z : ZAlpha) : x * (y + z) = x * y + x * z := by za_ring
theorem add_mul (x y z : ZAlpha) : (x + y) * z = x * z + y * z := by za_ring
theorem scale_mul_left (k : Int) (x y : ZAlpha) : scale k x * y = scale k (x * y) := by za_ring
theorem scale_mul_right (k : Int) (x y : ZAlpha) : x * scale k y = scale k (x * y) := by za_ring
theorem scale_add (k : Int) (x y : ZAlpha) : scale k (x + y) = scale k x + scale k y := by za_ring
theorem scale_scale (j k : Int) (x : ZAlpha) : scale j (scale k x) = scale (j * k) x := by za_ring
theorem add_scale (j k : Int) (x : ZAlpha) : scale j x + scale k x = scale (j + k) x := by za_ring

theorem fundU_mul_inv : fundU * fundUInv = 1 := by ext <;> decide
theorem fundUInv_mul : fundUInv * fundU = 1 := by ext <;> decide
theorem fundU_sq : fundU ^ 2 = ⟨5, -6, -4⟩ := by ext <;> decide
theorem fundU_cube : fundU ^ 3 = ⟨25, -33, -15⟩ := by ext <;> decide
theorem fundU_cube_eq : fundU ^ 3 = 1 + scale 3 gamma := by ext <;> decide

theorem pow_zero (x : ZAlpha) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZAlpha) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZAlpha) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]

theorem pow_add (x : ZAlpha) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by rw [Nat.add_zero, pow_zero, mul_one]
  | n + 1 => by rw [Nat.add_succ, pow_succ, pow_add x m n, pow_succ, mul_assoc]

theorem mul_fundU_coords (v : ZAlpha) :
    v * fundU = ⟨v.a - 2 * v.b - 2 * v.c, -v.a + 4 * v.b + v.c, -v.a - v.b + 4 * v.c⟩ := by
  za_ring

theorem mul_fundUInv_coords (v : ZAlpha) :
    v * fundUInv = ⟨17 * v.a + 10 * v.b + 6 * v.c, 3 * v.a + 2 * v.b + v.c, 5 * v.a + 3 * v.b + 2 * v.c⟩ := by
  za_ring

theorem norm_mul_fundU (v : ZAlpha) : norm (v * fundU) = norm v := by
  rw [mul_fundU_coords]; unfold norm; grind

theorem norm_mul_fundUInv (v : ZAlpha) : norm (v * fundUInv) = norm v := by
  rw [mul_fundUInv_coords]; unfold norm; grind

/-! ### 2.1 Pure-Integer Cholesky SOS Fundamental Unit Descent (`t_0 = 31/52`, `S = 5408`, `D = 35331`) -/

def Lz (a b c : Int) : Int := 5408 * a + 3224 * b + 1922 * c
def Mz (a b c : Int) : Int := (5408 * a - 1612 * b - 17185 * c) ^ 2 + 35331 * (52 * b - 31 * c) ^ 2
def Qz (a b c : Int) : Int := Lz a b c ^ 2 + 2 * Mz a b c
def QzV (v : ZAlpha) : Int := Qz v.a v.b v.c

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem int_pow2_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  have : x ^ 2 = x * x := by simp [Int.pow_succ, Int.pow_zero]
  rw [this]; exact int_sq_nonneg x

theorem Mz_nonneg (a b c : Int) : 0 ≤ Mz a b c := by
  unfold Mz
  have h1 := int_pow2_nonneg (5408 * a - 1612 * b - 17185 * c)
  have h2 := int_pow2_nonneg (52 * b - 31 * c)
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
    `Qz(v * u) ≥ Qz(v) → Lz^2 ≤ 44 * Mz`. -/
theorem F1_sos (a b c : Int) :
    0 ≤ 10 * (44 * Mz a b c - Lz a b c ^ 2) -
        11 * (Qz (a - 2 * b - 2 * c) (-a + 4 * b + c) (-a - b + 4 * c) - Qz a b c) := by
  have hL :
      10 * (44 * Mz a b c - Lz a b c ^ 2) -
      11 * (Qz (a - 2 * b - 2 * c) (-a + 4 * b + c) (-a - b + 4 * c) - Qz a b c) =
      308171836 * a ^ 2 + 948565564 * b ^ 2 + 3158909884 * c ^ 2 +
      (-134697736) * (a * b) + (-1758029920) * (a * c) + (-547392544) * (b * c) := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  rw [hL]
  exact quad_sos_nonneg
    (K := 55069594060614455) (c1 := 2859162980) (c2 := 4136) (c3 := 23091230451580673440134076)
    (p1 := 77042959) (q1 := -16837217) (r1 := -219753740)
    (p2 := 0) (q2 := 111507356220) (r2 := -55619414723)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a b c

/-- Exact integer Cholesky SOS certificate 2:
    `Qz(v * u⁻¹) ≥ Qz(v) → Mz ≤ 260 * Lz^2`. -/
theorem F2_sos (a b c : Int) :
    0 ≤ 10 * (260 * Lz a b c ^ 2 - Mz a b c) -
        6 * (Qz (17 * a + 10 * b + 6 * c) (3 * a + 2 * b + c) (5 * a + 3 * b + 2 * c) - Qz a b c) := by
  have hL :
      10 * (260 * Lz a b c ^ 2 - Mz a b c) -
      6 * (Qz (17 * a + 10 * b + 6 * c) (3 * a + 2 * b + c) (5 * a + 3 * b + 2 * c) - Qz a b c) =
      2041125496 * a ^ 2 + 856959352 * b ^ 2 + 723984928 * c ^ 2 +
      2371743632 * (a * b) + 1172151776 * (a * c) + 777201536 * (b * c) := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  rw [hL]
  exact quad_sos_nonneg
    (K := 168500350551325004849) (c1 := 5283370599416) (c2 := 6) (c3 := 91315635933495941780789002986)
    (p1 := 255140687) (q1 := 148233977) (r1 := 73259486)
    (p2 := 0) (q2 := 68683817792408) (r2 := 19665876945835)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a b c

/-- Exact integer Cholesky SOS certificate 3 (Box lower bound):
    `5408^2 * (2*(a - 2c)^2 + 5*b^2 + 6*c^2) ≤ Qz(a, b, c)`. -/
theorem Qbox_sos (a b c : Int) :
    29246464 * (2 * (a - 2 * c) ^ 2 + 5 * b ^ 2 + 6 * c ^ 2) ≤ Qz a b c := by
  have hid :
      5587 * (Qz a b c - 29246464 * (2 * (a - 2 * c) ^ 2 + 5 * b ^ 2 + 6 * c ^ 2)) =
      163399994368 * (a - 2 * c) ^ 2 + 10816 * (5587 * b - 4836 * c) ^ 2 + 505831010532 * c ^ 2 := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  have h1 := int_pow2_nonneg (a - 2 * c)
  have h2 := int_pow2_nonneg (5587 * b - 4836 * c)
  have h3 := int_pow2_nonneg c
  omega

/-- Exact algebraic remainder bound:
    `5000000 * (5408^3 * norm ⟨a, b, c⟩ - Lz * Mz)^2 ≤ Qz^3`. -/
theorem norm_remainder_bound (a b c : Int) :
    5000000 * (158164877312 * norm ⟨a, b, c⟩ - Lz a b c * Mz a b c) ^ 2 ≤ Qz a b c ^ 3 := by
  let x := a - 2 * c
  let R := 2 * x ^ 2 + 5 * b ^ 2 + 6 * c ^ 2
  have hx2 : 0 ≤ x ^ 2 := int_pow2_nonneg x
  have hb2 : 0 ≤ b ^ 2 := int_pow2_nonneg b
  have hc2 : 0 ≤ c ^ 2 := int_pow2_nonneg c
  have hR_nonneg : 0 ≤ R := by dsimp only [R]; omega
  have hbox : 29246464 * R ≤ Qz a b c := Qbox_sos a b c
  have hQ3 : (29246464 * R) ^ 3 ≤ Qz a b c ^ 3 := by
    have hsq : (29246464 * R) * (29246464 * R) ≤ Qz a b c * Qz a b c :=
      Int.mul_le_mul hbox hbox (by omega) (Qz_nonneg a b c)
    have hcu : (29246464 * R) * (29246464 * R) * (29246464 * R) ≤ Qz a b c * Qz a b c * Qz a b c :=
      Int.mul_le_mul hsq hbox (by omega) (Int.mul_nonneg (Qz_nonneg a b c) (Qz_nonneg a b c))
    simpa [Int.pow_succ, Int.pow_zero] using hcu
  have herr_eq :
      158164877312 * norm ⟨a, b, c⟩ - Lz a b c * Mz a b c =
      158605824 * x * b * c - 52868608 * b ^ 3 + 158605824 * b * c ^ 2 - 211492104 * c ^ 3 := by
    dsimp only [x]; unfold norm Lz Mz; simp [Int.pow_succ, Int.pow_zero]; grind
  let u1 := 158605824 * x * b * c
  let u2 := -52868608 * b ^ 3
  let u3 := 158605824 * b * c ^ 2
  let u4 := -211492104 * c ^ 3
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
  have hR_c : 6 * c ^ 2 ≤ R := by dsimp only [R]; omega
  have hxb_c : 60 * (x ^ 2 * b ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (2 * x ^ 2) * (5 * b ^ 2) ≤ R * R := Int.mul_le_mul hR_x hR_b (by omega) hR_nonneg
    have h2 : ((2 * x ^ 2) * (5 * b ^ 2)) * (6 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((2 * x ^ 2) * (5 * b ^ 2)) * (6 * c ^ 2) = 60 * (x ^ 2 * b ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hb6 : 125 * (b ^ 2 * b ^ 2 * b ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * b ^ 2) * (5 * b ^ 2) ≤ R * R := Int.mul_le_mul hR_b hR_b (by omega) hR_nonneg
    have h2 : ((5 * b ^ 2) * (5 * b ^ 2)) * (5 * b ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_b (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * b ^ 2) * (5 * b ^ 2)) * (5 * b ^ 2) = 125 * (b ^ 2 * b ^ 2 * b ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hb2c4 : 180 * (b ^ 2 * c ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * b ^ 2) * (6 * c ^ 2) ≤ R * R := Int.mul_le_mul hR_b hR_c (by omega) hR_nonneg
    have h2 : ((5 * b ^ 2) * (6 * c ^ 2)) * (6 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * b ^ 2) * (6 * c ^ 2)) * (6 * c ^ 2) = 180 * (b ^ 2 * c ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hc6 : 216 * (c ^ 2 * c ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (6 * c ^ 2) * (6 * c ^ 2) ≤ R * R := Int.mul_le_mul hR_c hR_c (by omega) hR_nonneg
    have h2 : ((6 * c ^ 2) * (6 * c ^ 2)) * (6 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((6 * c ^ 2) * (6 * c ^ 2)) * (6 * c ^ 2) = 216 * (c ^ 2 * c ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hu1 : u1 ^ 2 = 25155807406718976 * (x ^ 2 * b ^ 2 * c ^ 2) := by
    dsimp only [u1]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu2 : u2 ^ 2 = 2795089711857664 * (b ^ 2 * b ^ 2 * b ^ 2) := by
    dsimp only [u2]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu3 : u3 ^ 2 = 25155807406718976 * (b ^ 2 * c ^ 2 * c ^ 2) := by
    dsimp only [u3]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu4 : u4 ^ 2 = 44728910054346816 * (c ^ 2 * c ^ 2 * c ^ 2) := by
    dsimp only [u4]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hcomb : 5000000 * (u1 + u2 + u3 + u4) ^ 2 ≤ (29246464 * R) ^ 3 := by
    have hpow : (29246464 * R) ^ 3 = 25016128415120012345344 * R ^ 3 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    rw [hpow]
    have h1 : 27000 * u1 ^ 2 ≤ 450 * 25155807406718976 * R ^ 3 := by rw [hu1]; omega
    have h2 : 27000 * u2 ^ 2 ≤ 216 * 2795089711857664 * R ^ 3 := by rw [hu2]; omega
    have h3 : 27000 * u3 ^ 2 ≤ 150 * 25155807406718976 * R ^ 3 := by rw [hu3]; omega
    have h4 : 27000 * u4 ^ 2 ≤ 125 * 44728910054346816 * R ^ 3 := by rw [hu4]; omega
    have hR3_nn : 0 ≤ R ^ 3 := by
      have : R ^ 3 = (R * R) * R := by simp [Int.pow_succ, Int.pow_zero]
      rw [this]; exact Int.mul_nonneg (Int.mul_nonneg hR_nonneg hR_nonneg) hR_nonneg
    omega
  rw [herr_eq]
  have hcomb' : 5000000 * (158605824 * x * b * c - 52868608 * b ^ 3 + 158605824 * b * c ^ 2 - 211492104 * c ^ 3) ^ 2 ≤
      (29246464 * R) ^ 3 := by
    have hequ : u1 + u2 + u3 + u4 =
        158605824 * x * b * c - 52868608 * b ^ 3 + 158605824 * b * c ^ 2 - 211492104 * c ^ 3 := by
      dsimp only [u1, u2, u3, u4]; grind
    rwa [hequ] at hcomb
  exact Int.le_trans hcomb' hQ3

/-- If `v` is a local minimum of `QzV` under multiplication by `u` and `u⁻¹` and `norm v = 1`,
    then `QzV v ≤ 17 * 5408^2` (forcing `|v.c| ≤ 1`, `|v.b| ≤ 1`, `|v.a - 2*v.c| ≤ 2`). -/
theorem local_min_unit_bounded {v : ZAlpha} (hn : norm v = 1)
    (h1 : QzV v ≤ QzV (v * fundU)) (h2 : QzV v ≤ QzV (v * fundUInv)) :
    QzV v ≤ 17 * 29246464 := by
  let a := v.a; let b := v.b; let c := v.c
  have h1' : Qz a b c ≤ Qz (a - 2 * b - 2 * c) (-a + 4 * b + c) (-a - b + 4 * c) := by
    unfold QzV at h1; rw [mul_fundU_coords] at h1; exact h1
  have h2' : Qz a b c ≤ Qz (17 * a + 10 * b + 6 * c) (3 * a + 2 * b + c) (5 * a + 3 * b + 2 * c) := by
    unfold QzV at h2; rw [mul_fundUInv_coords] at h2; exact h2
  have hF1 := F1_sos a b c
  have hF2 := F2_sos a b c
  have hL2_le : Lz a b c ^ 2 ≤ 44 * Mz a b c := by omega
  have hM_le : Mz a b c ≤ 260 * Lz a b c ^ 2 := by omega
  let S := Lz a b c ^ 2
  let W := Mz a b c
  have hS_nn : 0 ≤ S := int_pow2_nonneg (Lz a b c)
  have hW_nn : 0 ≤ W := Mz_nonneg a b c
  -- (S + 2W)^3 ≤ 4292 * S * W^2
  have hQ3_le : Qz a b c ^ 3 ≤ 4292 * (Lz a b c * Mz a b c) ^ 2 := by
    have hSW2 : (Lz a b c * Mz a b c) ^ 2 = S * W ^ 2 := by
      dsimp only [S, W]; simp [Int.pow_succ, Int.pow_zero]; grind
    have hQ_eq : Qz a b c ^ 3 = S ^ 3 + 6 * (S ^ 2 * W) + 12 * (S * W ^ 2) + 8 * W ^ 3 := by
      dsimp only [S, W]; unfold Qz; simp [Int.pow_succ, Int.pow_zero]; grind
    have hS3 : S ^ 3 ≤ 1936 * (S * W ^ 2) := by
      have hsq : S * S ≤ (44 * W) * (44 * W) := Int.mul_le_mul hL2_le hL2_le hS_nn (by omega)
      have hcu : S * (S * S) ≤ S * ((44 * W) * (44 * W)) := Int.mul_le_mul_of_nonneg_left hsq hS_nn
      have hL : S * (S * S) = S ^ 3 := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : S * ((44 * W) * (44 * W)) = 1936 * (S * W ^ 2) := by simp [Int.pow_succ, Int.pow_zero]; grind
      rw [hL, hR] at hcu; exact hcu
    have hS2W : S ^ 2 * W ≤ 44 * (S * W ^ 2) := by
      have h1 : S * (S * W) ≤ (44 * W) * (S * W) :=
        Int.mul_le_mul_of_nonneg_right hL2_le (Int.mul_nonneg hS_nn hW_nn)
      have hL : S * (S * W) = S ^ 2 * W := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : (44 * W) * (S * W) = 44 * (S * W ^ 2) := by simp [Int.pow_succ, Int.pow_zero]; grind
      rw [hL, hR] at h1; exact h1
    have hW3 : W ^ 3 ≤ 260 * (S * W ^ 2) := by
      have h1 : W * W ^ 2 ≤ (260 * S) * W ^ 2 :=
        Int.mul_le_mul_of_nonneg_right hM_le (int_pow2_nonneg W)
      have hL : W * W ^ 2 = W ^ 3 := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : (260 * S) * W ^ 2 = 260 * (S * W ^ 2) := by grind
      rw [hL, hR] at h1; exact h1
    rw [hSW2, hQ_eq]; omega
  have hrem := norm_remainder_bound a b c
  have hn_eq : norm ⟨a, b, c⟩ = 1 := hn
  rw [hn_eq, Int.mul_one] at hrem
  -- 10 * (LM)^2 ≤ 11 * (5408^3)^2 + 110 * (5408^3 - LM)^2
  have hLM_sq : 10 * (Lz a b c * Mz a b c) ^ 2 ≤
      11 * (158164877312 : Int) ^ 2 + 110 * (158164877312 - Lz a b c * Mz a b c) ^ 2 := by
    have hsq : 0 ≤ (11 * (158164877312 : Int) - 10 * (Lz a b c * Mz a b c)) ^ 2 := int_pow2_nonneg _
    have h2 : 11 * (158164877312 : Int) ^ 2 + 110 * (158164877312 - Lz a b c * Mz a b c) ^ 2 -
              10 * (Lz a b c * Mz a b c) ^ 2 =
              (11 * 158164877312 - 10 * (Lz a b c * Mz a b c)) ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    omega
  have hQ3_num : Qz a b c ^ 3 ≤ (17 * 29246464 : Int) ^ 3 := by omega
  by_cases hle : Qz a b c ≤ 17 * 29246464
  · exact hle
  · exfalso
    have hgt : 17 * 29246464 + 1 ≤ Qz a b c := by omega
    have hsq : (17 * 29246464 + 1 : Int) * (17 * 29246464 + 1) ≤ Qz a b c * Qz a b c :=
      Int.mul_le_mul hgt hgt (by decide) (Qz_nonneg a b c)
    have hcu : (17 * 29246464 + 1 : Int) * (17 * 29246464 + 1) * (17 * 29246464 + 1) ≤
               Qz a b c * Qz a b c * Qz a b c :=
      Int.mul_le_mul hsq hgt (by decide) (Int.mul_nonneg (Qz_nonneg a b c) (Qz_nonneg a b c))
    have hQ_pow : Qz a b c ^ 3 = Qz a b c * Qz a b c * Qz a b c := by simp [Int.pow_succ, Int.pow_zero]
    rw [hQ_pow] at hQ3_num
    omega

/-- Finite 45-point box classification: the ONLY unit `v ∈ Z[α]` with `QzV v ≤ 17 * 5408^2` is `1`. -/
theorem small_unit_classification {v : ZAlpha} (hn : norm v = 1) (hQ : QzV v ≤ 17 * 29246464) :
    v = 1 := by
  have hbox := Qbox_sos v.a v.b v.c
  have hR : 2 * (v.a - 2 * v.c) ^ 2 + 5 * v.b ^ 2 + 6 * v.c ^ 2 ≤ 17 := by
    unfold QzV at hQ; omega
  have hx2 : (v.a - 2 * v.c) ^ 2 ≤ 8 := by
    have := int_pow2_nonneg v.b; have := int_pow2_nonneg v.c; omega
  have hb2 : v.b ^ 2 ≤ 3 := by
    have := int_pow2_nonneg (v.a - 2 * v.c); have := int_pow2_nonneg v.c; omega
  have hc2 : v.c ^ 2 ≤ 2 := by
    have := int_pow2_nonneg (v.a - 2 * v.c); have := int_pow2_nonneg v.b; omega
  have hbound1 : ∀ z : Int, z ^ 2 ≤ 3 → z = -1 ∨ z = 0 ∨ z = 1 := by
    intro z hz
    by_cases hle : -1 ≤ z ∧ z ≤ 1
    · omega
    · exfalso
      have h2 : 2 ≤ z.natAbs := by omega
      have hsq : 4 ≤ z.natAbs * z.natAbs := Nat.mul_le_mul h2 h2
      have hcast : ((z.natAbs * z.natAbs : Nat) : Int) = z ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
  have hbound2 : ∀ z : Int, z ^ 2 ≤ 8 → z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by
    intro z hz
    by_cases hle : -2 ≤ z ∧ z ≤ 2
    · omega
    · exfalso
      have h3 : 3 ≤ z.natAbs := by omega
      have hsq : 9 ≤ z.natAbs * z.natAbs := Nat.mul_le_mul h3 h3
      have hcast : ((z.natAbs * z.natAbs : Nat) : Int) = z ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
  rcases hbound1 v.c (by omega) with hc | hc | hc <;>
  rcases hbound1 v.b hb2 with hb | hb | hb <;>
  rcases hbound2 (v.a - 2 * v.c) hx2 with hx | hx | hx | hx | hx
  all_goals
    have ha : v.a = 2 * v.c + (v.a - 2 * v.c) := by omega
    rw [hx, hc] at ha
    have hv_eq : v = ⟨v.a, v.b, v.c⟩ := rfl
    rw [ha, hb, hc] at hv_eq
    rw [hv_eq] at hn ⊢
    first
    | rfl
    | exact absurd hn (by decide)

/-- **Fundamental Unit Theorem in `Z[α]` (100% Pure `Int`, Zero `Real`!)**:
    every `v ∈ Z[α]` with `norm v = 1` is either `u^n` (`n : Nat`) or `(u⁻¹)^(n + 1)` (`n : Nat`). -/
theorem zalpha_unit_is_pow_aux : ∀ (M : Nat) (v : ZAlpha), (QzV v).natAbs = M → norm v = 1 →
    (∃ n : Nat, v = fundU ^ n) ∨ (∃ n : Nat, v = fundUInv ^ (n + 1)) := by
  intro M; induction M using Nat.strongRecOn with
  | ind M ih =>
    intro v hM hn
    have hQ_nn : 0 ≤ QzV v := Qz_nonneg v.a v.b v.c
    by_cases h1 : QzV (v * fundU) < QzV v
    · have hQ1_nn : 0 ≤ QzV (v * fundU) := Qz_nonneg _ _ _
      have hlt : (QzV (v * fundU)).natAbs < M := by omega
      rcases ih (QzV (v * fundU)).natAbs hlt (v * fundU) rfl (by rw [norm_mul_fundU]; exact hn) with
        ⟨n, hvn⟩ | ⟨n, hvn⟩
      · cases n with
        | zero =>
          right; refine ⟨0, ?_⟩
          rw [pow_zero] at hvn
          calc v = v * 1 := (mul_one v).symm
            _ = v * (fundU * fundUInv) := by rw [fundU_mul_inv]
            _ = (v * fundU) * fundUInv := (mul_assoc _ _ _).symm
            _ = 1 * fundUInv := by rw [hvn]
            _ = fundUInv ^ 1 := by rw [one_mul, pow_one]
        | succ n' =>
          left; refine ⟨n', ?_⟩
          calc v = v * 1 := (mul_one v).symm
            _ = v * (fundU * fundUInv) := by rw [fundU_mul_inv]
            _ = (v * fundU) * fundUInv := (mul_assoc _ _ _).symm
            _ = (fundU ^ n' * fundU) * fundUInv := by rw [hvn, pow_succ]
            _ = fundU ^ n' * (fundU * fundUInv) := mul_assoc _ _ _
            _ = fundU ^ n' := by rw [fundU_mul_inv, mul_one]
      · right; refine ⟨n + 1, ?_⟩
        calc v = v * 1 := (mul_one v).symm
          _ = v * (fundU * fundUInv) := by rw [fundU_mul_inv]
          _ = (v * fundU) * fundUInv := (mul_assoc _ _ _).symm
          _ = fundUInv ^ (n + 1) * fundUInv := by rw [hvn]
          _ = fundUInv ^ (n + 2) := rfl
    · by_cases h2 : QzV (v * fundUInv) < QzV v
      · have hQ2_nn : 0 ≤ QzV (v * fundUInv) := Qz_nonneg _ _ _
        have hlt : (QzV (v * fundUInv)).natAbs < M := by omega
        rcases ih (QzV (v * fundUInv)).natAbs hlt (v * fundUInv) rfl
          (by rw [norm_mul_fundUInv]; exact hn) with ⟨n, hvn⟩ | ⟨n, hvn⟩
        · left; refine ⟨n + 1, ?_⟩
          calc v = v * 1 := (mul_one v).symm
            _ = v * (fundUInv * fundU) := by rw [fundUInv_mul]
            _ = (v * fundUInv) * fundU := (mul_assoc _ _ _).symm
            _ = fundU ^ n * fundU := by rw [hvn]
            _ = fundU ^ (n + 1) := rfl
        · cases n with
          | zero =>
            left; refine ⟨0, ?_⟩
            calc v = v * 1 := (mul_one v).symm
              _ = v * (fundUInv * fundU) := by rw [fundUInv_mul]
              _ = (v * fundUInv) * fundU := (mul_assoc _ _ _).symm
              _ = fundUInv * fundU := by rw [hvn, pow_one]
              _ = fundU ^ 0 := fundUInv_mul
          | succ n' =>
            right; refine ⟨n', ?_⟩
            calc v = v * 1 := (mul_one v).symm
              _ = v * (fundUInv * fundU) := by rw [fundUInv_mul]
              _ = (v * fundUInv) * fundU := (mul_assoc _ _ _).symm
              _ = (fundUInv ^ (n' + 1) * fundUInv) * fundU := by rw [hvn, pow_succ]
              _ = fundUInv ^ (n' + 1) * (fundUInv * fundU) := mul_assoc _ _ _
              _ = fundUInv ^ (n' + 1) := by rw [fundUInv_mul, mul_one]
      · have hle : QzV v ≤ 17 * 29246464 :=
          local_min_unit_bounded hn (by omega) (by omega)
        have hv1 : v = 1 := small_unit_classification hn hle
        exact Or.inl ⟨0, hv1⟩

theorem zalpha_unit_is_pow (v : ZAlpha) (hn : norm v = 1) :
    (∃ n : Nat, v = fundU ^ n) ∨ (∃ n : Nat, v = fundUInv ^ (n + 1)) :=
  zalpha_unit_is_pow_aux (QzV v).natAbs v rfl hn

/-! ============================================================================
    PART 3: Negative Powers Positivity & Skolem's 3-Adic Method
    ============================================================================ -/

/-- Every negative power `(u⁻¹)^(n + 1)` has strictly positive coordinates. -/
theorem fundUInv_pow_pos : ∀ n : Nat,
    0 < (fundUInv ^ (n + 1)).a ∧ 0 < (fundUInv ^ (n + 1)).b ∧ 0 < (fundUInv ^ (n + 1)).c
  | 0 => by refine ⟨by decide, by decide, by decide⟩
  | n + 1 => by
    rcases fundUInv_pow_pos n with ⟨ha, hb, hc⟩
    rw [pow_succ, mul_fundUInv_coords]
    dsimp only
    exact ⟨by omega, by omega, by omega⟩

theorem fundUInv_pow_c_ne_zero (n : Nat) : (fundUInv ^ (n + 1)).c ≠ 0 := by
  have := (fundUInv_pow_pos n).2.2; omega

/-! ### 3.1 Skolem's 3-Adic Method on `u^n` (`(u^n).c = 0 ↔ n = 0`) -/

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

def sum_range (f : Nat → ZAlpha) : Nat → ZAlpha
  | 0 => 0
  | n + 1 => sum_range f n + f n

theorem mul_sum_range (x : ZAlpha) (f : Nat → ZAlpha) :
    ∀ n : Nat, x * sum_range f n = sum_range (fun j => x * f j) n
  | 0 => by simp only [sum_range]; za_ring
  | n + 1 => by simp only [sum_range, mul_add, mul_sum_range x f n]

/-- Exact binomial expansion of `u^(3k) = (1 + 3 γ)^k` in `Z[α]`. -/
def binomTerm (k j : Nat) : ZAlpha :=
  scale ((choose k j : Int) * (3 : Int) ^ j) (gamma ^ j)

theorem fundU_three_mul_pow (k : Nat) :
    fundU ^ (3 * k) = sum_range (binomTerm k) (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : fundU ^ (3 * (k + 1)) = (1 + scale 3 gamma) * fundU ^ (3 * k) := by
      rw [Nat.mul_succ, pow_add, mul_comm, fundU_cube_eq]
    rw [hstep, ih, add_mul, one_mul, mul_sum_range]
    have hshift : ∀ m : Nat,
        sum_range (binomTerm k) (m + 1) + sum_range (fun j => scale 3 gamma * binomTerm k j) m =
        sum_range (binomTerm (k + 1)) (m + 1) := by
      intro m; induction m with
      | zero => simp only [sum_range, zero_add, add_zero, binomTerm, choose]
      | succ m ihm =>
        have hstep_m :
            sum_range (binomTerm k) (m + 2) +
            sum_range (fun j => scale 3 gamma * binomTerm k j) (m + 1) =
            (sum_range (binomTerm k) (m + 1) +
             sum_range (fun j => scale 3 gamma * binomTerm k j) m) +
            (binomTerm k (m + 1) + scale 3 gamma * binomTerm k m) := by
          simp only [sum_range]; za_ring
        rw [hstep_m, ihm]
        simp only [sum_range]
        congr 1
        unfold binomTerm
        rw [scale_mul_left, scale_mul_right, scale_scale, mul_comm gamma (gamma ^ m), ← pow_succ]
        have hpow_m : (3 : Int) * ((choose k m : Int) * (3 : Int) ^ m) =
                      (choose k m : Int) * (3 : Int) ^ (m + 1) := by
          rw [Int.pow_succ]; grind
        rw [hpow_m, add_scale]
        congr 1
        have hch : (choose (k + 1) (m + 1) : Int) = (choose k m : Int) + (choose k (m + 1) : Int) := by
          simp [choose, Int.natCast_add]
        rw [hch]; grind
    have hfinal := hshift k
    have hlast : scale 3 gamma * binomTerm k k = binomTerm (k + 1) (k + 1) := by
      unfold binomTerm
      rw [scale_mul_left, scale_mul_right, scale_scale, mul_comm gamma (gamma ^ k), ← pow_succ]
      congr 1
      rw [choose_self k, choose_self (k + 1), Int.pow_succ]; grind
    have hsplit2 : sum_range (fun j => scale 3 gamma * binomTerm k j) (k + 1) =
                   sum_range (fun j => scale 3 gamma * binomTerm k j) k +
                   scale 3 gamma * binomTerm k k := rfl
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

/-- Key 3-adic divisibility: for all `k ≥ 1`, `j ≥ 2`, if `3^e ∣ k` then `3^(e+2) ∣ choose k j * 3^j`. -/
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
      have hdiv_rhs : 3 ^ (e + (j' + 1)) ∣ (k' + 1) * choose k' j' * 3 ^ (j' + 1) := by
        rcases hk with ⟨q, hq⟩
        refine ⟨q * choose k' j', ?_⟩
        rw [hq, Nat.pow_add]; grind
      have hdiv_lhs : 3 ^ (e + (j' + 1)) ∣ (3 ^ v * m) * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) := by
        rw [← hjm, ← Nat.mul_assoc, hmul]; exact hdiv_rhs
      have hge : e + 2 ≤ e + (j' + 1) - v := by
        by_cases h2 : j' + 1 = 2
        · have hv0 : v = 0 := by
            rw [h2] at h3v_le
            cases v with
            | zero => rfl
            | succ v' => rw [Nat.pow_succ] at h3v_le; have := Nat.one_le_pow v' 3 (by decide); omega
          omega
        · have := three_pow_le_imp_add2_le v (j' + 1) (by omega) h3v_le; omega
      have hv_le_j : v ≤ j' + 1 := by omega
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
      exact Nat.dvd_trans (Nat.pow_dvd_pow 3 hge) hdiv_fin

theorem dvd_sum_range_c_tail {d : Int} {f : Nat → ZAlpha} {s : Nat}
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

theorem dvd_scale_c {d k : Int} {x : ZAlpha} (h : d ∣ k) : d ∣ (scale k x).c := by
  rcases h with ⟨q, hq⟩
  refine ⟨q * x.c, ?_⟩
  show k * x.c = d * (q * x.c); rw [hq]; grind

theorem three_pow_nat_dvd_int {d a b : Nat} (h : 3 ^ d ∣ a * 3 ^ b) :
    ((3 ^ d : Nat) : Int) ∣ ((a : Int) * (3 : Int) ^ b) := by
  have heq : ((a * 3 ^ b : Nat) : Int) = (a : Int) * (3 : Int) ^ b := by
    rw [Int.natCast_mul]
    congr 1
  rw [← heq]
  exact Int.ofNat_dvd.mpr h

/-- **Skolem's 3-Adic Theorem for `u^n`**: for all `n : Nat`, `(u^n).c = 0 ↔ n = 0`. -/
theorem fundU_pow_c_eq_zero_iff (n : Nat) : (fundU ^ n).c = 0 ↔ n = 0 := by
  constructor
  · intro hc0
    let k := n / 3
    let r := n % 3
    have hn : n = 3 * k + r := by omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with hr0 | hr1 | hr2
    · -- Case r = 0: n = 3k
      rw [hn, hr0, Nat.add_zero, fundU_three_mul_pow k] at hc0
      by_cases hk1 : 1 ≤ k
      · exfalso
        rcases exists_three_val k hk1 with ⟨e, m, hkm, hm3⟩
        have htail : ((3 ^ (e + 2) : Nat) : Int) ∣
            ((sum_range (binomTerm k) (k + 1)).c - (sum_range (binomTerm k) 2).c) := by
          apply dvd_sum_range_c_tail _ (k + 1) (by omega)
          intro j hj
          apply dvd_scale_c
          exact three_pow_nat_dvd_int (three_val_choose_ge2 ⟨m, hkm⟩ hj)
        have hhead : (sum_range (binomTerm k) 2).c = -15 * (k : Int) := by
          have hadd_c : ∀ x y : ZAlpha, (x + y).c = x.c + y.c := fun _ _ => rfl
          have hscale_c : ∀ s : Int, ∀ x : ZAlpha, (scale s x).c = s * x.c := fun _ _ => rfl
          simp only [sum_range, binomTerm, hadd_c, hscale_c, choose_one]
          have h0 : (gamma ^ 0).c = 0 := rfl
          have h1 : (gamma ^ 1).c = -5 := rfl
          have hz : (0 : ZAlpha).c = 0 := rfl
          rw [hz, h0, h1, Int.pow_one]; grind
        rw [hc0, hhead] at htail
        have hdiv : ((3 ^ (e + 2) : Nat) : Int) ∣ (15 * (k : Int)) := by
          rcases htail with ⟨q, hq⟩; exact ⟨q, by omega⟩
        have hdiv_nat : 3 ^ (e + 2) ∣ 15 * k := Int.ofNat_dvd.mp hdiv
        rw [hkm] at hdiv_nat
        have h15 : 15 * (3 ^ e * m) = 3 ^ (e + 1) * (5 * m) := by rw [Nat.pow_succ]; grind
        rw [h15] at hdiv_nat
        rcases hdiv_nat with ⟨q, hq⟩
        have hpow_split : 3 ^ (e + 2) = 3 ^ (e + 1) * 3 := Nat.pow_succ 3 (e + 1)
        rw [hpow_split, Nat.mul_assoc] at hq
        have h3m : 5 * m = 3 * q :=
          Nat.eq_of_mul_eq_mul_left
            (Nat.pos_of_ne_zero (by have := Nat.one_le_pow (e + 1) 3 (by decide); omega)) hq
        omega
      · omega
    · -- Case r = 1: n = 3k + 1 → c ≡ -1 (mod 3), impossible!
      exfalso
      rw [hn, hr1, pow_add, pow_one, mul_comm, fundU_three_mul_pow k, mul_sum_range] at hc0
      have htail : (3 : Int) ∣
          ((sum_range (fun j => fundU * binomTerm k j) (k + 1)).c -
           (sum_range (fun j => fundU * binomTerm k j) 1).c) := by
        apply dvd_sum_range_c_tail _ (k + 1) (by omega)
        intro j hj
        have hscale : fundU * binomTerm k j =
            scale ((choose k j : Int) * (3 : Int) ^ j) (fundU * gamma ^ j) := by
          unfold binomTerm; exact scale_mul_right _ _ _
        rw [hscale]
        apply dvd_scale_c
        cases j with
        | zero => omega
        | succ j' =>
          refine ⟨(choose k (j' + 1) : Int) * (3 : Int) ^ j', ?_⟩
          rw [Int.pow_succ]; grind
      have hhead : (sum_range (fun j => fundU * binomTerm k j) 1).c = -1 := by
        simp only [sum_range, binomTerm, zero_add]
        rw [scale_mul_right]
        show ((choose k 0 : Int) * (3 : Int) ^ 0) * (fundU * gamma ^ 0).c = -1
        have h1 : (fundU * gamma ^ 0).c = -1 := by decide
        rw [h1]; simp [choose]
      rw [hc0, hhead] at htail
      rcases htail with ⟨q, hq⟩; omega
    · -- Case r = 2: n = 3k + 2 → c ≡ -4 ≡ 2 (mod 3), impossible!
      exfalso
      rw [hn, hr2, pow_add, mul_comm, fundU_three_mul_pow k, mul_sum_range] at hc0
      have htail : (3 : Int) ∣
          ((sum_range (fun j => fundU ^ 2 * binomTerm k j) (k + 1)).c -
           (sum_range (fun j => fundU ^ 2 * binomTerm k j) 1).c) := by
        apply dvd_sum_range_c_tail _ (k + 1) (by omega)
        intro j hj
        have hscale : fundU ^ 2 * binomTerm k j =
            scale ((choose k j : Int) * (3 : Int) ^ j) (fundU ^ 2 * gamma ^ j) := by
          unfold binomTerm; exact scale_mul_right _ _ _
        rw [hscale]
        apply dvd_scale_c
        cases j with
        | zero => omega
        | succ j' =>
          refine ⟨(choose k (j' + 1) : Int) * (3 : Int) ^ j', ?_⟩
          rw [Int.pow_succ]; grind
      have hhead : (sum_range (fun j => fundU ^ 2 * binomTerm k j) 1).c = -4 := by
        simp only [sum_range, binomTerm, zero_add]
        rw [scale_mul_right]
        show ((choose k 0 : Int) * (3 : Int) ^ 0) * (fundU ^ 2 * gamma ^ 0).c = -4
        have h1 : (fundU ^ 2 * gamma ^ 0).c = -4 := by decide
        rw [h1]; simp [choose]
      rw [hc0, hhead] at htail
      rcases htail with ⟨q, hq⟩; omega
  · rintro rfl; decide

/-! ============================================================================
    PART 4: Complete Solution of the Cubic Thue Equation & Mordell `t^2 - 2 = a^3`
    ============================================================================ -/

/-- **Complete Solution of the Cubic Thue Equation `x^3 + 3 x v^2 - 2 v^3 = 1`**:
    the ONLY integer solution is `(x, v) = (1, 0)`. -/
theorem thue_mordell_all_solutions (x v : Int) :
    x ^ 3 + 3 * x * v ^ 2 - 2 * v ^ 3 = 1 ↔ x = 1 ∧ v = 0 := by
  constructor
  · intro heq
    let w : ZAlpha := ⟨x, -v, 0⟩
    have hn : norm w = 1 := by
      dsimp only [w]; unfold norm
      simp only [Int.pow_succ, Int.pow_zero] at heq
      grind
    rcases zalpha_unit_is_pow w hn with ⟨n, hwn⟩ | ⟨n, hwn⟩
    · have hc0 : (fundU ^ n).c = 0 := by rw [← hwn]
      have hn0 : n = 0 := (fundU_pow_c_eq_zero_iff n).mp hc0
      rw [hn0, pow_zero] at hwn
      have ha : x = 1 := congrArg ZAlpha.a hwn
      have hb : -v = 0 := congrArg ZAlpha.b hwn
      exact ⟨ha, by omega⟩
    · exfalso
      have hc0 : (fundUInv ^ (n + 1)).c = 0 := by rw [← hwn]
      exact fundUInv_pow_c_ne_zero n hc0
  · rintro ⟨rfl, rfl⟩; decide

end ZAlpha

/-- Helper: `a^3 = -1 → a = -1`. -/
private theorem int_cube_eq_neg_one {a : Int} (h : a ^ 3 = -1) : a = -1 := by
  have hpow : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
  rw [hpow] at h
  by_cases hge : 0 ≤ a
  · have h2 : 0 ≤ a * a := Int.mul_nonneg hge hge
    have h3 : 0 ≤ a * a * a := Int.mul_nonneg h2 hge
    omega
  · by_cases hle : a ≤ -2
    · have h2 : 4 ≤ a * a := by
        have := Int.mul_le_mul (by omega : (2 : Int) ≤ -a) (by omega : (2 : Int) ≤ -a) (by decide) (by omega)
        have heq : (-a) * (-a) = a * a := by grind
        omega
      have h3 : 8 ≤ (-a) * (a * a) := by
        have := Int.mul_le_mul (by omega : (2 : Int) ≤ -a) h2 (by decide) (by omega)
        omega
      have heq : (-a) * (a * a) = -(a * a * a) := by grind
      omega
    · omega

/-- **Main Theorem 1 (Entry 040)**:
    Complete unconditional solution of Mordell's equation `t^2 - 2 = a^3` in `Int`:
    `t^2 - 2 = a^3 ↔ a = -1 ∧ (t = 1 ∨ t = -1)`. -/
theorem mordell_t2_sub_2_eq_a3_iff (a t : Int) :
    t ^ 2 - 2 = a ^ 3 ↔ a = -1 ∧ (t = 1 ∨ t = -1) := by
  constructor
  · intro heq
    rcases ZSqrt2.mordell_implies_cubic_thue heq with ⟨x, v, hthue, ht_cases⟩
    have ⟨hx, hv⟩ := (ZAlpha.thue_mordell_all_solutions x v).mp hthue
    subst hx; subst hv
    have ht : t = 1 ∨ t = -1 := by
      rcases ht_cases with ht1 | ht2
      · left; simpa [Int.pow_succ, Int.pow_zero] using ht1
      · right; simpa [Int.pow_succ, Int.pow_zero] using ht2
    have ha3 : a ^ 3 = -1 := by
      rcases ht with rfl | rfl
      · have h1 : (1 : Int) ^ 2 - 2 = -1 := by decide
        omega
      · have h1 : (-1 : Int) ^ 2 - 2 = -1 := by decide
        omega
    exact ⟨int_cube_eq_neg_one ha3, ht⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> decide

/-- **Main Theorem 2 (Erdős 364, `b = 1, s = 1` Branch)**:
    There is NO positive integer `a > 0` and integer `t` with `t^2 = a^3 + 2`. -/
theorem b1_s1_no_pos_solution {a t : Int} (ha : 0 < a) : t ^ 2 ≠ a ^ 3 + 2 := by
  intro heq
  have hsub : t ^ 2 - 2 = a ^ 3 := by omega
  have ⟨ha1, _⟩ := (mordell_t2_sub_2_eq_a3_iff a t).mp hsub
  omega

#print axioms ZSqrt2.zsqrt2_euclid_div
#print axioms ZSqrt2.zsqrt2_coprime_mul_eq_cube
#print axioms ZSqrt2.zsqrt2_unit_mod_cubes
#print axioms ZSqrt2.mordell_implies_cubic_thue
#print axioms ZAlpha.zalpha_unit_is_pow
#print axioms ZAlpha.fundUInv_pow_c_ne_zero
#print axioms ZAlpha.fundU_pow_c_eq_zero_iff
#print axioms ZAlpha.thue_mordell_all_solutions
#print axioms mordell_t2_sub_2_eq_a3_iff
#print axioms b1_s1_no_pos_solution

end MordellB1S1Complete
