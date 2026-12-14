/-
  B1SevenDividedFamily.lean
  -------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Entry 050: exploratory study of the `b = 1`, `7 ∣ s` family and a general
  split-prime descent template for the endpoint equation `t^2 - 2 = s^2 a^3`
  (`b^3 t^2 = a^3 s^2 + 2` with `b = 1`).

  Important scope note.  The whole family `b = 1, 7 ∣ s` is NOT empty.  For
  example, the Pell orbit `(3 + √7)(8 + 3√7)^24 = t + y√7` has `y = 7 s` with
  `7 ∣ s` and gives `a = 7`, `b = 1`, `t^2 - 2 = 7^3 s^2`; similarly
  `(39 + 7√31)(1520 + 273√31)^15` gives `a = 31 ≡ 7 (mod 8)`, `b = 1`, and
  `t^2 - 2 = 31^3 s^2` with `7 ∣ s`.  Thus Entry 043's `s = 7` emptiness does
  not extend to `s = 7 s'` for arbitrary `s'`.  The proofs below therefore give
  a *descent reduction template*, not an emptiness theorem for the family.

  Main results:
  1. `ZSqrt2.irred_of_norm_prime`: an element `π ∈ Z[√2]` with `norm π = p` and
     `p` prime is irreducible.
  2. `ZSqrt2.dvd_or_conj_dvd_of_prime_dvd_norm`: if `p ∣ norm x`, then `π ∣ x`
     or `conj π ∣ x`.
  3. `ZSqrt2.split_prime_descent`: for any odd prime `p`, prime element `π` of
     norm `p`, and integers `a, s', t` with `a, s' ≠ 0`, `t` odd and
     `t^2 - 2 = (p s')^2 a^3`, there are `P ∈ {π, conj π}`, `η, α, β` with
         `t + √2 = P^2 η`,  `η = α^3 β^2`,  `norm η = s'^2 a^3`.
     This is the split-prime square-extraction descent: the residual factor
     after removing the square of the prime above `p` is a cube times a square
     (for `s' = 1` the square factor is a unit and one recovers the Entry 043
     form; for general `s'` the square factor `β^2` is nontrivial).
  4. `seven_family_square_extraction`: the `p = 7` instance with `P = 3 ± √2`.

  The module reuses the UFD infrastructure of Entry 026/043 (copied so that the
  file is self-contained) and adds the general prime-element descent lemmas.
-/


namespace B1SevenDividedFamily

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

theorem zsqrt2_coprime_pow_left {a c : ZSqrt2} (hac : Coprime a c) :
    ∀ k : Nat, Coprime (a ^ k) c
  | 0 => by
    intro d hd _
    rcases hd with ⟨x, hx⟩
    exact ⟨x, hx.symm⟩
  | k + 1 => by
    rw [pow_succ]
    exact zsqrt2_coprime_mul_left (zsqrt2_coprime_pow_left hac k) hac

theorem zsqrt2_coprime_comm {a b : ZSqrt2} (h : Coprime a b) : Coprime b a :=
  fun d hdb hda => h d hda hdb

theorem zsqrt2_coprime_mul_eq_pow (k : Nat) :
    ∀ (n : Nat) (x y u z : ZSqrt2), natNorm z = n → 0 < n →
      IsUnit u → Coprime x y → x * y = u * z ^ (k + 1) →
      ∃ u1 w : ZSqrt2, IsUnit u1 ∧ x = u1 * w ^ (k + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y u z hnz hn0 hu hcop hxy
    by_cases hn1 : n = 1
    · have hzu : IsUnit z := (isUnit_iff_natNorm_eq_one z).mpr (by omega)
      have hzk : IsUnit (z ^ (k + 1)) := by
        have hall : ∀ m : Nat, IsUnit (z ^ m) := by
          intro m; induction m with
          | zero => exact ⟨1, one_mul 1⟩
          | succ m' ihm => rw [pow_succ]; exact isUnit_mul ihm hzu
        exact hall (k + 1)
      have hxyu : IsUnit (x * y) := by rw [hxy]; exact isUnit_mul hu hzk
      rcases hxyu with ⟨w, hw⟩
      have hxu : IsUnit x := ⟨y * w, by rw [← mul_assoc, hw]⟩
      refine ⟨x, 1, hxu, ?_⟩
      have h1k : ∀ m : Nat, (1 : ZSqrt2) ^ m = 1 := by
        intro m; induction m with
        | zero => rfl
        | succ m' ihm => rw [pow_succ, ihm, one_mul]
      rw [h1k (k + 1), mul_one]
    · have hgt1 : 1 < n := by omega
      rcases zsqrt2_exists_irred_factor n z hnz hgt1 with ⟨p, hp, ⟨z', hz'⟩⟩
      have hpk_ne0 : p ^ (k + 1) ≠ 0 := by
        intro h0
        have hnp : natNorm (p ^ (k + 1)) = 0 := by rw [h0]; rfl
        have hpos : ∀ m : Nat, 0 < natNorm (p ^ m) := by
          intro m; induction m with
          | zero => simp [pow_zero, natNorm_one]
          | succ m' ihm => rw [pow_succ, natNorm_mul]; exact Nat.mul_pos ihm (by have := hp.1; omega)
        have := hpos (k + 1); omega
      have hprod : natNorm p * natNorm z' = n := by rw [← natNorm_mul, ← hz', hnz]
      have hz'_pos : 0 < natNorm z' := by
        by_cases h0 : natNorm z' = 0
        · rw [h0, Nat.mul_zero] at hprod; omega
        · omega
      have hz'_lt : natNorm z' < n := by
        have : 2 * natNorm z' ≤ natNorm p * natNorm z' := Nat.mul_le_mul_right _ hp.1
        omega
      have hpk_dvd : Dvd (p ^ (k + 1)) (x * y) := by
        refine ⟨u * z' ^ (k + 1), ?_⟩
        rw [hxy, hz', mul_pow]
        rw [← mul_assoc u (p ^ (k + 1)) (z' ^ (k + 1)), mul_comm u (p ^ (k + 1)),
            mul_assoc (p ^ (k + 1)) u (z' ^ (k + 1))]
      have hp_dvd_xy : Dvd p (x * y) := dvd_trans (dvd_mul_left (p ^ k) p) hpk_dvd
      rcases zsqrt2_irred_dvd_mul hp hp_dvd_xy with hpx | hpy
      · -- p ∣ x, so ¬ p ∣ y (since Coprime x y), hence Coprime (p^(k+1)) y, hence p^(k+1) ∣ x
        have hnp_y : ¬ Dvd p y := by
          intro hpy'
          have hpu : IsUnit p := hcop p hpx hpy'
          have : natNorm p = 1 := (isUnit_iff_natNorm_eq_one p).mp hpu
          have := hp.1; omega
        have hcop_pk_y : Coprime (p ^ (k + 1)) y :=
          zsqrt2_coprime_pow_left (zsqrt2_coprime_of_irred_not_dvd hp hnp_y) (k + 1)
        have hpk_dvd_x : Dvd (p ^ (k + 1)) x := by
          rw [mul_comm] at hpk_dvd
          exact zsqrt2_euclid_lemma hcop_pk_y hpk_dvd
        rcases hpk_dvd_x with ⟨x', hx'⟩
        have hxy' : x' * y = u * z' ^ (k + 1) := by
          apply mul_left_cancel hpk_ne0
          calc p ^ (k + 1) * (x' * y) = (p ^ (k + 1) * x') * y := (mul_assoc _ _ _).symm
            _ = x * y := by rw [← hx']
            _ = u * (p * z') ^ (k + 1) := by rw [hxy, hz']
            _ = u * (p ^ (k + 1) * z' ^ (k + 1)) := by rw [mul_pow]
            _ = p ^ (k + 1) * (u * z' ^ (k + 1)) := by
                rw [← mul_assoc, mul_comm u (p ^ (k + 1)), mul_assoc]
        have hcop' : Coprime x' y :=
          zsqrt2_coprime_of_dvd_left ⟨p ^ (k + 1), by rw [hx', mul_comm]⟩ hcop
        rcases ih (natNorm z') hz'_lt x' y u z' rfl hz'_pos hu hcop' hxy' with ⟨u1, w, hu1, hw⟩
        refine ⟨u1, p * w, hu1, ?_⟩
        rw [hx', hw, mul_pow]
        rw [← mul_assoc (p ^ (k + 1)) u1 (w ^ (k + 1)), mul_comm (p ^ (k + 1)) u1,
            mul_assoc u1 (p ^ (k + 1)) (w ^ (k + 1))]
      · -- p ∣ y, so ¬ p ∣ x, hence Coprime (p^(k+1)) x, hence p^(k+1) ∣ y
        have hnp_x : ¬ Dvd p x := by
          intro hpx'
          have hpu : IsUnit p := hcop p hpx' hpy
          have : natNorm p = 1 := (isUnit_iff_natNorm_eq_one p).mp hpu
          have := hp.1; omega
        have hcop_pk_x : Coprime (p ^ (k + 1)) x :=
          zsqrt2_coprime_pow_left (zsqrt2_coprime_of_irred_not_dvd hp hnp_x) (k + 1)
        have hpk_dvd_y : Dvd (p ^ (k + 1)) y := zsqrt2_euclid_lemma hcop_pk_x hpk_dvd
        rcases hpk_dvd_y with ⟨y', hy'⟩
        have hxy' : x * y' = u * z' ^ (k + 1) := by
          apply mul_left_cancel hpk_ne0
          calc p ^ (k + 1) * (x * y') = x * (p ^ (k + 1) * y') := by
                rw [← mul_assoc, mul_comm (p ^ (k + 1)) x, mul_assoc]
            _ = x * y := by rw [← hy']
            _ = u * (p * z') ^ (k + 1) := by rw [hxy, hz']
            _ = u * (p ^ (k + 1) * z' ^ (k + 1)) := by rw [mul_pow]
            _ = p ^ (k + 1) * (u * z' ^ (k + 1)) := by
                rw [← mul_assoc, mul_comm u (p ^ (k + 1)), mul_assoc]
        have hcop' : Coprime x y' :=
          zsqrt2_coprime_comm (zsqrt2_coprime_of_dvd_left ⟨p ^ (k + 1), by rw [hy', mul_comm]⟩
            (zsqrt2_coprime_comm hcop))
        exact ih (natNorm z') hz'_lt x y' u z' rfl hz'_pos hu hcop' hxy'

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


/-! ### 2. Prime 7 arithmetic and the two primes over 7 -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem dvd_mul_of_coprime_nat {a b c : Nat} (hcop : Nat.gcd a b = 1) (h : a ∣ b * c) : a ∣ c := by
  have h1 : a ∣ a * c := Nat.dvd_mul_right a c
  have h2 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd h1 h
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h2
  exact h2

theorem prime_dvd_mul_nat {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | heq
      · exact h1
      · exfalso; exact ha (by rw [← heq]; exact Nat.gcd_dvd_right p a)
    exact dvd_mul_of_coprime_nat hcop h

theorem prime_dvd_mul_int {p : Nat} (hp : IsPrime p) {x y : Int}
    (h : (p : Int) ∣ x * y) : (p : Int) ∣ x ∨ (p : Int) ∣ y := by
  have hnat : p ∣ (x * y).natAbs := Int.ofNat_dvd_left.mp h
  rw [Int.natAbs_mul] at hnat
  rcases prime_dvd_mul_nat hp hnat with hx | hy
  · exact Or.inl (Int.ofNat_dvd_left.mpr hx)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hy)

theorem isPrime7 : IsPrime 7 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 7 := Nat.le_of_dvd (by decide) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hd (by decide)
  · exact Or.inl rfl
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact Or.inr rfl


theorem zsqrt2_coprime_mul_eq_cube_sq :
    ∀ (n : Nat) (x y u A B : ZSqrt2), natNorm A = n → 0 < n → B ≠ 0 →
      IsUnit u → Coprime x y → x * y = u * A ^ 3 * B ^ 2 →
      ∃ u1 α β : ZSqrt2, IsUnit u1 ∧ x = u1 * α ^ 3 * β ^ 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y u A B hna hn0 hB hu hcop hxy
    by_cases hn1 : n = 1
    · -- A is a unit, so x * y = (u * A^3) * B^2; apply k = 2 splitting!
      have hAu : IsUnit A := (isUnit_iff_natNorm_eq_one A).mpr (by omega)
      have hA3u : IsUnit (A ^ 3) := by
        rw [pow_three]; exact isUnit_mul (isUnit_mul hAu hAu) hAu
      have hu' : IsUnit (u * A ^ 3) := isUnit_mul hu hA3u
      have hB_pos : 0 < natNorm B := by
        by_cases h0 : natNorm B = 0
        · exact absurd ((natNorm_eq_zero_iff B).mp h0) hB
        · omega
      rcases zsqrt2_coprime_mul_eq_pow 1 (natNorm B) x y (u * A ^ 3) B rfl hB_pos hu' hcop hxy with
        ⟨u1, β, hu1, hx⟩
      refine ⟨u1, 1, β, hu1, ?_⟩
      have h13 : (1 : ZSqrt2) ^ 3 = 1 := by rw [pow_three, one_mul, one_mul]
      rw [h13, mul_one]; exact hx
    · have hgt1 : 1 < n := by omega
      rcases zsqrt2_exists_irred_factor n A hna hgt1 with ⟨p, hp, ⟨A', hA'⟩⟩
      have hp3_ne0 : p ^ 3 ≠ 0 := by
        intro h0
        have hnp : natNorm (p ^ 3) = 0 := by rw [h0]; rfl
        rw [pow_three, natNorm_mul, natNorm_mul] at hnp
        have := hp.1
        have : 0 < natNorm p * natNorm p * natNorm p :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        omega
      have hprod : natNorm p * natNorm A' = n := by rw [← natNorm_mul, ← hA', hna]
      have hA'_pos : 0 < natNorm A' := by
        by_cases h0 : natNorm A' = 0
        · rw [h0, Nat.mul_zero] at hprod; omega
        · omega
      have hA'_lt : natNorm A' < n := by
        have : 2 * natNorm A' ≤ natNorm p * natNorm A' := Nat.mul_le_mul_right _ hp.1
        omega
      have hp3_dvd : Dvd (p ^ 3) (x * y) := by
        refine ⟨u * A' ^ 3 * B ^ 2, ?_⟩
        rw [hxy, hA', mul_pow]
        -- u * (p^3 * A'^3) * B^2 = p^3 * (u * A'^3 * B^2)
        rw [← mul_assoc u (p ^ 3) (A' ^ 3), mul_comm u (p ^ 3),
            mul_assoc (p ^ 3) u (A' ^ 3), mul_assoc (p ^ 3) (u * A' ^ 3) (B ^ 2)]
      have hp_dvd_xy : Dvd p (x * y) := dvd_trans (dvd_mul_left (p ^ 2) p) hp3_dvd
      rcases zsqrt2_irred_dvd_mul hp hp_dvd_xy with hpx | hpy
      · have hnp_y : ¬ Dvd p y := by
          intro hpy'
          have hpu : IsUnit p := hcop p hpx hpy'
          have : natNorm p = 1 := (isUnit_iff_natNorm_eq_one p).mp hpu
          have := hp.1; omega
        have hcop_p3_y : Coprime (p ^ 3) y :=
          zsqrt2_coprime_pow_left (zsqrt2_coprime_of_irred_not_dvd hp hnp_y) 3
        have hp3_dvd_x : Dvd (p ^ 3) x := by
          rw [mul_comm] at hp3_dvd
          exact zsqrt2_euclid_lemma hcop_p3_y hp3_dvd
        rcases hp3_dvd_x with ⟨x', hx'⟩
        have hxy' : x' * y = u * A' ^ 3 * B ^ 2 := by
          apply mul_left_cancel hp3_ne0
          calc p ^ 3 * (x' * y) = (p ^ 3 * x') * y := (mul_assoc _ _ _).symm
            _ = x * y := by rw [← hx']
            _ = u * (p * A') ^ 3 * B ^ 2 := by rw [hxy, hA']
            _ = u * (p ^ 3 * A' ^ 3) * B ^ 2 := by rw [mul_pow]
            _ = p ^ 3 * (u * A' ^ 3 * B ^ 2) := by
                rw [← mul_assoc u (p ^ 3) (A' ^ 3), mul_comm u (p ^ 3),
                    mul_assoc (p ^ 3) u (A' ^ 3), mul_assoc (p ^ 3) (u * A' ^ 3) (B ^ 2)]
        have hcop' : Coprime x' y :=
          zsqrt2_coprime_of_dvd_left ⟨p ^ 3, by rw [hx', mul_comm]⟩ hcop
        rcases ih (natNorm A') hA'_lt x' y u A' B rfl hA'_pos hB hu hcop' hxy' with
          ⟨u1, α, β, hu1, hw⟩
        refine ⟨u1, p * α, β, hu1, ?_⟩
        rw [hx', hw, mul_pow]
        rw [← mul_assoc (p ^ 3) (u1 * α ^ 3) (β ^ 2)]
        rw [← mul_assoc (p ^ 3) u1 (α ^ 3), mul_comm (p ^ 3) u1,
            mul_assoc u1 (p ^ 3) (α ^ 3)]
      · have hnp_x : ¬ Dvd p x := by
          intro hpx'
          have hpu : IsUnit p := hcop p hpx' hpy
          have : natNorm p = 1 := (isUnit_iff_natNorm_eq_one p).mp hpu
          have := hp.1; omega
        have hcop_p3_x : Coprime (p ^ 3) x :=
          zsqrt2_coprime_pow_left (zsqrt2_coprime_of_irred_not_dvd hp hnp_x) 3
        have hp3_dvd_y : Dvd (p ^ 3) y := zsqrt2_euclid_lemma hcop_p3_x hp3_dvd
        rcases hp3_dvd_y with ⟨y', hy'⟩
        have hxy' : x * y' = u * A' ^ 3 * B ^ 2 := by
          apply mul_left_cancel hp3_ne0
          calc p ^ 3 * (x * y') = x * (p ^ 3 * y') := by
                rw [← mul_assoc, mul_comm (p ^ 3) x, mul_assoc]
            _ = x * y := by rw [← hy']
            _ = u * (p * A') ^ 3 * B ^ 2 := by rw [hxy, hA']
            _ = u * (p ^ 3 * A' ^ 3) * B ^ 2 := by rw [mul_pow]
            _ = p ^ 3 * (u * A' ^ 3 * B ^ 2) := by
                rw [← mul_assoc u (p ^ 3) (A' ^ 3), mul_comm u (p ^ 3),
                    mul_assoc (p ^ 3) u (A' ^ 3), mul_assoc (p ^ 3) (u * A' ^ 3) (B ^ 2)]
        have hcop' : Coprime x y' :=
          zsqrt2_coprime_comm (zsqrt2_coprime_of_dvd_left ⟨p ^ 3, by rw [hy', mul_comm]⟩
            (zsqrt2_coprime_comm hcop))
        exact ih (natNorm A') hA'_lt x y' u A' B rfl hA'_pos hB hu hcop' hxy'

/-! ### 4. Unit Absorption (`u = u^3 * (u⁻¹)^2`) and Unconditional `b = 1` Factorization -/

/-- Because `gcd(3, 2) = 1`, every unit `u` satisfies `u = u^3 * (u⁻¹)^2`,
    so `u * α^3 * β^2 = (u * α)^3 * (u⁻¹ * β)^2` with zero unit classification needed! -/
theorem absorb_unit_into_cube_sq {u α β : ZSqrt2} (hu : IsUnit u) :
    ∃ α' β' : ZSqrt2, u * α ^ 3 * β ^ 2 = α' ^ 3 * β' ^ 2 := by
  rcases hu with ⟨v, hv⟩
  refine ⟨u * α, v * β, ?_⟩
  rw [mul_pow, mul_pow]
  have huv2 : u ^ 3 * v ^ 2 = u := by
    rw [pow_three, pow_two]
    calc u * u * u * (v * v) = u * (u * (u * v) * v) := by
          rw [mul_assoc u u u, mul_assoc u (u * u) (v * v), ← mul_assoc (u * u) v v, mul_assoc u u v]
      _ = u * (u * 1 * v) := by rw [hv]
      _ = u * (u * v) := by rw [mul_one]
      _ = u * 1 := by rw [hv]
      _ = u := mul_one u
  calc u * α ^ 3 * β ^ 2
      = (u ^ 3 * v ^ 2) * α ^ 3 * β ^ 2 := by rw [huv2]
    _ = (u ^ 3 * α ^ 3) * (v ^ 2 * β ^ 2) := by
        rw [mul_assoc (u ^ 3) (v ^ 2) (α ^ 3), mul_comm (v ^ 2) (α ^ 3),
            ← mul_assoc (u ^ 3) (α ^ 3) (v ^ 2), mul_assoc (u ^ 3 * α ^ 3) (v ^ 2) (β ^ 2)]


/-! ### 3. General split-prime square extraction and residual cube-square factorization -/

theorem conj_mul (x y : ZSqrt2) : conj (x * y) = conj x * conj y := by
  zs2_ring

theorem conj_conj (x : ZSqrt2) : conj (conj x) = x := by
  ext <;> simp [conj]

theorem norm_conj (x : ZSqrt2) : norm (conj x) = norm x := by
  unfold norm conj
  grind

/-- If `p` is a prime natural number and `π ∈ Z[√2]` has `norm π = p`, then `π` is
    irreducible.  This is the only arithmetic input needed to treat an arbitrary
    split prime `p` in place of `7`. -/
theorem irred_of_norm_prime {p : Nat} (hp : IsPrime p) {π : ZSqrt2}
    (hπ : norm π = (p : Int)) : Irred π := by
  have hnp : natNorm π = p := by
    unfold natNorm
    rw [hπ]
    exact Int.natAbs_natCast p
  refine ⟨?_, ?_⟩
  · rw [hnp]; exact hp.1
  · intro a b hab
    have hprod : natNorm a * natNorm b = p := by
      rw [← natNorm_mul, ← hab, hnp]
    have hdvd : natNorm a ∣ p := ⟨natNorm b, hprod.symm⟩
    rcases hp.2 (natNorm a) hdvd with ha1 | hap
    · exact Or.inl ((isUnit_iff_natNorm_eq_one a).mpr ha1)
    · right
      have hb1 : natNorm b = 1 := by
        rw [hap] at hprod
        have hp_pos : 0 < p := by have := hp.1; omega
        exact Nat.eq_of_mul_eq_mul_left hp_pos (by simpa using hprod)
      exact (isUnit_iff_natNorm_eq_one b).mpr hb1

/-- If `p` is prime and `π ∈ Z[√2]` has `norm π = p`, then every element whose norm is
    divisible by `p` is divisible by `π` or by the conjugate prime `conj π`. -/
theorem dvd_or_conj_dvd_of_prime_dvd_norm {p : Nat} (hp : IsPrime p) {π x : ZSqrt2}
    (hπ : norm π = (p : Int)) (hpdvd : (p : Int) ∣ norm x) :
    Dvd π x ∨ Dvd (conj π) x := by
  have hπirr : Irred π := irred_of_norm_prime hp hπ
  have hmul : ofInt (p : Int) = π * conj π := by
    rw [mul_conj, hπ]
  have hxprod : Dvd (π * conj π) (x * conj x) := by
    rcases hpdvd with ⟨k, hk⟩
    refine ⟨ofInt k, ?_⟩
    rw [mul_conj, hk, ← ofInt_mul, hmul]
  rcases hxprod with ⟨k, hk⟩
  have hπxprod : Dvd π (x * conj x) := by
    refine ⟨conj π * k, ?_⟩
    rw [hk, mul_assoc]
  rcases zsqrt2_irred_dvd_mul hπirr hπxprod with hπx | hπcx
  · exact Or.inl hπx
  · right
    rcases hπcx with ⟨u, hu⟩
    refine ⟨conj u, ?_⟩
    have hconj : conj (conj x) = conj (π * u) := congrArg conj hu
    have hleft : conj (conj x) = x := conj_conj x
    have hright : conj (π * u) = conj π * conj u := conj_mul π u
    rw [hleft, hright] at hconj
    exact hconj

/-- A prime natural number dividing `8` must be `2`. -/
theorem prime_dvd_eight {p : Nat} (hp : IsPrime p) (h : p ∣ 8) : p = 2 := by
  have h24 : p ∣ 2 * 4 := by simpa using h
  rcases prime_dvd_mul_nat hp h24 with h2 | h4
  · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
    have := hp.1; omega
  · have h22 : p ∣ 2 * 2 := by simpa using h4
    rcases prime_dvd_mul_nat hp h22 with h2 | h2
    · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
      have := hp.1; omega
    · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
      have := hp.1; omega

/-- For an odd prime `p` and a prime element `π` of norm `p`, the two conjugate primes
    `π` and `conj π` cannot both divide `t + √2`. -/
theorem not_dvd_both_t_sqrt2 {p : Nat} (hp : IsPrime p) (hp2 : p ≠ 2)
    {π : ZSqrt2} (hπ : norm π = (p : Int)) (t : Int)
    (h1 : Dvd π (⟨t, 1⟩ : ZSqrt2)) (h2 : Dvd (conj π) (⟨t, 1⟩ : ZSqrt2)) : False := by
  rcases h2 with ⟨u, hu⟩
  have hcx : Dvd π (⟨t, -1⟩ : ZSqrt2) := by
    refine ⟨conj u, ?_⟩
    have hconj : conj (⟨t, 1⟩ : ZSqrt2) = conj (conj π * u) := congrArg conj hu
    have hneg : conj (⟨t, 1⟩ : ZSqrt2) = (⟨t, -1⟩ : ZSqrt2) := by ext <;> simp [conj]
    have hmul : conj (conj π * u) = π * conj u := by rw [conj_mul, conj_conj]
    rw [hneg, hmul] at hconj
    exact hconj
  have hdiff : Dvd π (⟨0, 2⟩ : ZSqrt2) := by
    have hsub := dvd_sub h1 hcx
    have heq : (⟨t, 1⟩ : ZSqrt2) - (⟨t, -1⟩ : ZSqrt2) = (⟨0, 2⟩ : ZSqrt2) := by
      zs2_ring
    rwa [heq] at hsub
  have hn := natNorm_dvd_of_dvd hdiff
  have hnormπ : natNorm π = p := by
    unfold natNorm
    rw [hπ]
    exact Int.natAbs_natCast p
  have hn8 : natNorm (⟨0, 2⟩ : ZSqrt2) = 8 := by decide
  rw [hnormπ, hn8] at hn
  exact hp2 (prime_dvd_eight hp hn)

/-- Residual factorization: if `t + √2 = P^2 η` (with `P` arbitrary) and `η` has norm
    `s'^2 a^3`, then `η` is a cube times a square. -/
theorem factor_cube_sq_of_square_factor {a s' t : Int} (ha : a ≠ 0) (hs' : s' ≠ 0)
    (ht : t % 2 = 1) {P η : ZSqrt2}
    (hX : (⟨t, 1⟩ : ZSqrt2) = P ^ 2 * η)
    (hnormη : norm η = s' ^ 2 * a ^ 3) :
    ∃ α β : ZSqrt2, η = α ^ 3 * β ^ 2 := by
  have hcopη : Coprime η (conj η) := by
    intro d hd1 hd2
    apply coprime_t_sqrt2 ht d
    · rcases hd1 with ⟨c, hc⟩
      refine ⟨P ^ 2 * c, ?_⟩
      rw [hX, hc, ← mul_assoc (P ^ 2) d c, mul_comm (P ^ 2) d, mul_assoc d (P ^ 2) c]
    · rcases hd2 with ⟨c, hc⟩
      have hXc : conj (⟨t, 1⟩ : ZSqrt2) = conj (P ^ 2 * η) := by rw [hX]
      refine ⟨conj (P ^ 2) * c, ?_⟩
      rw [hXc, conj_mul, hc, ← mul_assoc (conj (P ^ 2)) d c, mul_comm (conj (P ^ 2)) d,
        mul_assoc d (conj (P ^ 2)) c]
  have hne_a : ofInt a ≠ 0 := by
    intro h0; exact ha (congrArg ZSqrt2.re h0)
  have hne_s : ofInt s' ≠ 0 := by
    intro h0; exact hs' (congrArg ZSqrt2.re h0)
  have hA_pos : 0 < natNorm (ofInt a) := by
    by_cases h0 : natNorm (ofInt a) = 0
    · exact absurd ((natNorm_eq_zero_iff _).mp h0) hne_a
    · omega
  have hprod : η * conj η = (1 : ZSqrt2) * (ofInt a) ^ 3 * (ofInt s') ^ 2 := by
    rw [mul_conj, hnormη, ofInt_pow, ofInt_pow, one_mul, Int.mul_comm (s' ^ 2) (a ^ 3),
      ← ofInt_mul]
  rcases zsqrt2_coprime_mul_eq_cube_sq (natNorm (ofInt a)) η (conj η) 1 (ofInt a) (ofInt s')
    rfl hA_pos hne_s ⟨1, one_mul 1⟩ hcopη hprod with ⟨u, α, β, hu, hfac⟩
  rcases absorb_unit_into_cube_sq hu with ⟨α', β', habs⟩
  exact ⟨α', β', by rw [hfac, habs]⟩

/-- **General split-prime descent template (Entry 050)**.  Let `p ≠ 2` be a prime and
    let `π ∈ Z[√2]` satisfy `norm π = p`.  For any integer solution of
    `t^2 - 2 = (p s')^2 a^3` (with `t` odd and `a, s' ≠ 0`), one of the two primes
    `π`, `conj π` above `p` has its square dividing `t + √2`; the residual factor `η`
    has norm `s'^2 a^3` and is itself a cube times a square.  This is the split-prime
    descent step behind Entry 043; it is a reduction template, not an emptiness claim
    (the family `7 ∣ s` is nonempty — see `notes/050.md`). -/
theorem split_prime_descent {p : Nat} (hp : IsPrime p) (hp2 : p ≠ 2)
    {π : ZSqrt2} (hπ : norm π = (p : Int))
    {a s' t : Int} (ha : a ≠ 0) (hs' : s' ≠ 0) (ht : t % 2 = 1)
    (heq : t ^ 2 - 2 = ((p : Int) * s') ^ 2 * a ^ 3) :
    ∃ P η α β : ZSqrt2,
      (P = π ∨ P = conj π) ∧
      (⟨t, 1⟩ : ZSqrt2) = P ^ 2 * η ∧
      η = α ^ 3 * β ^ 2 ∧
      norm η = s' ^ 2 * a ^ 3 := by
  have hp_ne : (p : Int) ≠ 0 := by
    have := hp.1; omega
  have hnorm_t : norm (⟨t, 1⟩ : ZSqrt2) = t ^ 2 - 2 := by
    unfold norm
    simp [Int.pow_succ, Int.pow_zero]
  have hp_dvd_norm : (p : Int) ∣ norm (⟨t, 1⟩ : ZSqrt2) := by
    rw [hnorm_t, heq]
    refine ⟨(p : Int) * s' ^ 2 * a ^ 3, ?_⟩
    simp [Int.pow_succ, Int.pow_zero]
    grind
  rcases dvd_or_conj_dvd_of_prime_dvd_norm hp hπ hp_dvd_norm with hπX | hconjX
  · rcases hπX with ⟨q, hq⟩
    have hmuln : norm (⟨t, 1⟩ : ZSqrt2) = norm π * norm q := by rw [hq, norm_mul]
    have hqnorm : norm q = (p : Int) * s' ^ 2 * a ^ 3 := by
      have hm := hmuln
      rw [hnorm_t, heq, hπ] at hm
      have hm2 : (p : Int) * norm q = (p : Int) * ((p : Int) * s' ^ 2 * a ^ 3) := by
        rw [← hm]
        simp [Int.pow_succ, Int.pow_zero]
        grind
      exact Int.eq_of_mul_eq_mul_left hp_ne hm2
    have hpdvd_q : (p : Int) ∣ norm q := by
      refine ⟨s' ^ 2 * a ^ 3, ?_⟩
      rw [hqnorm, Int.mul_assoc]
    rcases dvd_or_conj_dvd_of_prime_dvd_norm hp hπ hpdvd_q with hπq | hcq
    · rcases hπq with ⟨η, hη⟩
      have hX : (⟨t, 1⟩ : ZSqrt2) = π ^ 2 * η := by
        rw [hq, hη, pow_two, mul_assoc]
      have hnorm_eta : norm η = s' ^ 2 * a ^ 3 := by
        have hqnorm2 : norm q = norm π * norm η := by rw [hη, norm_mul]
        rw [hπ] at hqnorm2
        have hm2 : (p : Int) * norm η = (p : Int) * (s' ^ 2 * a ^ 3) := by
          rw [← hqnorm2, hqnorm]
          grind
        exact Int.eq_of_mul_eq_mul_left hp_ne hm2
      rcases factor_cube_sq_of_square_factor ha hs' ht hX hnorm_eta with ⟨α, β, hfac⟩
      exact ⟨π, η, α, β, Or.inl rfl, hX, hfac, hnorm_eta⟩
    · rcases hcq with ⟨c, hc⟩
      have hcX : Dvd (conj π) (⟨t, 1⟩ : ZSqrt2) := by
        refine ⟨π * c, ?_⟩
        rw [hq, hc]
        zs2_ring
      exact (not_dvd_both_t_sqrt2 hp hp2 hπ t ⟨q, hq⟩ hcX).elim
  · rcases hconjX with ⟨q, hq⟩
    have hmuln : norm (⟨t, 1⟩ : ZSqrt2) = norm (conj π) * norm q := by rw [hq, norm_mul]
    rw [norm_conj] at hmuln
    have hqnorm : norm q = (p : Int) * s' ^ 2 * a ^ 3 := by
      have hm := hmuln
      rw [hnorm_t, heq, hπ] at hm
      have hm2 : (p : Int) * norm q = (p : Int) * ((p : Int) * s' ^ 2 * a ^ 3) := by
        rw [← hm]
        simp [Int.pow_succ, Int.pow_zero]
        grind
      exact Int.eq_of_mul_eq_mul_left hp_ne hm2
    have hpdvd_q : (p : Int) ∣ norm q := by
      refine ⟨s' ^ 2 * a ^ 3, ?_⟩
      rw [hqnorm, Int.mul_assoc]
    rcases dvd_or_conj_dvd_of_prime_dvd_norm hp hπ hpdvd_q with hπq | hcq
    · rcases hπq with ⟨c, hc⟩
      have hcX : Dvd π (⟨t, 1⟩ : ZSqrt2) := by
        refine ⟨conj π * c, ?_⟩
        rw [hq, hc]
        zs2_ring
      exact (not_dvd_both_t_sqrt2 hp hp2 hπ t hcX ⟨q, hq⟩).elim
    · rcases hcq with ⟨η, hη⟩
      have hX : (⟨t, 1⟩ : ZSqrt2) = (conj π) ^ 2 * η := by
        rw [hq, hη, pow_two, mul_assoc]
      have hnorm_eta : norm η = s' ^ 2 * a ^ 3 := by
        have hqnorm2 : norm q = norm (conj π) * norm η := by rw [hη, norm_mul]
        rw [norm_conj, hπ] at hqnorm2
        have hm2 : (p : Int) * norm η = (p : Int) * (s' ^ 2 * a ^ 3) := by
          rw [← hqnorm2, hqnorm]
          grind
        exact Int.eq_of_mul_eq_mul_left hp_ne hm2
      rcases factor_cube_sq_of_square_factor ha hs' ht hX hnorm_eta with ⟨α, β, hfac⟩
      exact ⟨conj π, η, α, β, Or.inr rfl, hX, hfac, hnorm_eta⟩

#print axioms irred_of_norm_prime
#print axioms dvd_or_conj_dvd_of_prime_dvd_norm
#print axioms not_dvd_both_t_sqrt2
#print axioms factor_cube_sq_of_square_factor
#print axioms split_prime_descent

end ZSqrt2

/-- **Corollary for the `7 ∣ s` family**: writing `s = 7 s'`, every integer solution of
    `t^2 - 2 = (7 s')^2 a^3` has `(3 + δ√2)^2` extracting a square from `t + √2`
    (`δ = ±1`), leaving a residual `η` of norm `s'^2 a^3` which factors as a cube times
    a square.  For `s' = 1` this is the Entry 043 setup; for general `s'` the residual
    factor is usually nontrivial. -/
theorem seven_family_square_extraction {a s' t : Int} (ha : a ≠ 0) (hs' : s' ≠ 0)
    (ht : t % 2 = 1) (heq : t ^ 2 - 2 = (7 * s') ^ 2 * a ^ 3) :
    ∃ P η α β : ZSqrt2,
      (P = (⟨3, 1⟩ : ZSqrt2) ∨ P = (⟨3, -1⟩ : ZSqrt2)) ∧
      (⟨t, 1⟩ : ZSqrt2) = P ^ 2 * η ∧
      η = α ^ 3 * β ^ 2 ∧
      ZSqrt2.norm η = s' ^ 2 * a ^ 3 := by
  have hp : ZSqrt2.IsPrime 7 := ZSqrt2.isPrime7
  have hπ : ZSqrt2.norm (⟨3, 1⟩ : ZSqrt2) = (7 : Int) := by decide
  have hπ2 : (7 : Nat) ≠ 2 := by decide
  rcases ZSqrt2.split_prime_descent hp hπ2 hπ ha hs' ht heq with ⟨P, η, α, β, hP, hX, hfac, hnorm⟩
  refine ⟨P, η, α, β, ?_, hX, hfac, hnorm⟩
  rcases hP with rfl | hP
  · exact Or.inl rfl
  · right
    simpa [ZSqrt2.conj] using hP

/-- **Machine-checked counterexample to emptiness of the `7 ∣ s` family**: a genuine
    `b = 1` endpoint solution with `a = 7`, `7 ∣ s`, and `s, t > 0`. -/
theorem seven_family_counterexample :
    ∃ a b s t : Int, a = 7 ∧ b = 1 ∧ (7 : Int) ∣ s ∧ 0 < s ∧ 0 < t ∧
      t ^ 2 - 2 = s ^ 2 * a ^ 3 := by
  refine ⟨7, 1, 10989261475548146660753375863, 203523970695941744514335799363,
    rfl, rfl, ?_, by decide, by decide, ?_⟩
  · exact ⟨1569894496506878094393339409, by decide⟩
  · decide

/-- A second machine-checked counterexample with `7 ∤ a` (`a = 31 ≡ 7 mod 8`,
    `b = 1`, `7 ∣ s`), showing the failure is not an artefact of `a = 7`. -/
theorem seven_family_counterexample_not_seven_dvd_a :
    ∃ a b s t : Int, a = 31 ∧ b = 1 ∧ (7 : Int) ∣ s ∧ 0 < s ∧ 0 < t ∧
      t ^ 2 - 2 = s ^ 2 * a ^ 3 ∧ ¬ (7 : Int) ∣ a := by
  refine ⟨31, 1, 3953504877721607840443422455874923305549978909951463,
    682377690560043979881351787435055940035725424475928359,
    rfl, rfl, ?_, by decide, by decide, ?_, ?_⟩
  · exact ⟨564786411103086834349060350839274757935711272850209, by decide⟩
  · decide
  · intro h
    rcases h with ⟨k, hk⟩
    omega

#print axioms seven_family_square_extraction
#print axioms seven_family_counterexample
#print axioms seven_family_counterexample_not_seven_dvd_a

end B1SevenDividedFamily
