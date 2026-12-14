/-
  B1S23Complete.lean
  ---------------------
  Entry 054: self-contained reduction for the endpoint branch
    (b, s) = (1, 23):  t^2 - 2 = 529 * a^3,
  with the Z[√2] descent of Entry 047 (s = 23 and s = 17 retained for context),
  plus new field-theoretic norm identities for the two open cubic Thue forms.
  The final unconditional emptiness theorem is NOT proved here; see the header
  of the PART 3 field-theoretic section and notes/054 for the exact open gap.

  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  The file reuses the self-contained Z[√2] UFD / unit-descent framework of Entry 043.
  For each s ∈ {17, 23} it proves the complete descent
    t + √2 = P_s^2 * ε * (x + y√2)^3,   ε ∈ {1, 1 + √2, -1 + √2},
  with P_17 = 5 + 2√2 (norm 17) and P_23 = 5 + √2 (norm 23), and expands the
  coefficient of √2 into three cubic Thue equations A_s(x,y)=1, B_s(x,y)=1, C_s(x,y)=1.

  For both s the C-form is eliminated by a local congruence (mod 9 for s = 17,
  mod 7 for s = 23).  The A- and B-forms are NOT solved in this file: they are left
  as explicit hypotheses `hA`, `hB` in the conditional main theorems
    `b1_s17_no_solution_of_thue`, `b1_s23_no_solution_of_thue`,
  and the equivalence theorems show exactly that the corresponding branches are
  empty iff those two Thue equations have no integer solution.
-/

namespace B1S23Complete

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

/-! ### 2. Primes 17 and 23, and the prime elements over them -/

theorem isPrime17 : IsPrime 17 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 17 := Nat.le_of_dvd (by decide) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hd (by decide)
  · exact Or.inl rfl
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact Or.inr rfl

theorem isPrime23 : IsPrime 23 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 23 := Nat.le_of_dvd (by decide) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hd (by decide)
  · exact Or.inl rfl
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact Or.inr rfl

theorem seventeen_dvd_mul_int {x y : Int} (h : (17 : Int) ∣ x * y) :
    (17 : Int) ∣ x ∨ (17 : Int) ∣ y :=
  prime_dvd_mul_int isPrime17 h

theorem twentythree_dvd_mul_int {x y : Int} (h : (23 : Int) ∣ x * y) :
    (23 : Int) ∣ x ∨ (23 : Int) ∣ y :=
  prime_dvd_mul_int isPrime23 h

/-- The two prime elements `5 + 2δ√2` over `17`. -/
def P17 (δ : Int) : ZSqrt2 := ⟨5, 2 * δ⟩

@[simp] theorem norm_P17_one : norm (P17 1) = 17 := by decide
@[simp] theorem natNorm_P17_one : natNorm (P17 1) = 17 := by decide
@[simp] theorem norm_P17_neg_one : norm (P17 (-1)) = 17 := by decide
@[simp] theorem natNorm_P17_neg_one : natNorm (P17 (-1)) = 17 := by decide

theorem P17_one_mul_P17_neg_one : P17 1 * P17 (-1) = ofInt 17 := by decide
theorem P17_neg_one_mul_P17_one : P17 (-1) * P17 1 = ofInt 17 := by decide
theorem P17_sub_P17_neg_one : P17 1 - P17 (-1) = (⟨0, 4⟩ : ZSqrt2) := by decide

theorem coprime_P17_one_P17_neg_one : Coprime (P17 1) (P17 (-1)) := by
  intro d hd1 hd2
  have hdiff : Dvd d (⟨0, 4⟩ : ZSqrt2) := by
    rw [← P17_sub_P17_neg_one]
    exact dvd_sub hd1 hd2
  have h32 : natNorm d ∣ 32 := by
    have := natNorm_dvd_of_dvd hdiff
    have hnd : natNorm (⟨0, 4⟩ : ZSqrt2) = 32 := by decide
    rwa [hnd] at this
  have h17 : natNorm d ∣ 17 := by
    have := natNorm_dvd_of_dvd hd1
    rwa [natNorm_P17_one] at this
  have hg : natNorm d ∣ Nat.gcd 17 32 := Nat.dvd_gcd h17 h32
  have hg1 : Nat.gcd 17 32 = 1 := by decide
  rw [hg1] at hg
  exact (isUnit_iff_natNorm_eq_one d).mpr (Nat.dvd_one.mp hg)

/-- If `17` divides the norm of `q ∈ Z[√2]`, then one of the two primes over `17`
    divides `q` (explicit congruence `2 ≡ 6^2 mod 17`). -/
theorem P17_dvd_or_P17_neg_dvd_of_norm_dvd_seventeen (q : ZSqrt2)
    (h17 : (17 : Int) ∣ norm q) : Dvd (P17 1) q ∨ Dvd (P17 (-1)) q := by
  rcases q with ⟨u, v⟩
  unfold norm at h17
  have hprod : (17 : Int) ∣ (u - 6 * v) * (u + 6 * v) := by
    have he : (u - 6 * v) * (u + 6 * v) = (u * u - 2 * v * v) - 17 * (2 * v * v) := by grind
    rw [he]
    exact Int.dvd_sub h17 (Int.dvd_mul_right 17 (2 * v * v))
  rcases seventeen_dvd_mul_int hprod with h | h
  · rcases h with ⟨k, hk⟩
    refine Or.inr ⟨⟨5 * k + 2 * v, 2 * k + v⟩, ?_⟩
    unfold P17
    zs2_ring
  · rcases h with ⟨k, hk⟩
    refine Or.inl ⟨⟨5 * k - 2 * v, -2 * k + v⟩, ?_⟩
    unfold P17
    zs2_ring

/-- The two prime elements `5 + δ√2` over `23`. -/
def P23 (δ : Int) : ZSqrt2 := ⟨5, δ⟩

@[simp] theorem norm_P23_one : norm (P23 1) = 23 := by decide
@[simp] theorem natNorm_P23_one : natNorm (P23 1) = 23 := by decide
@[simp] theorem norm_P23_neg_one : norm (P23 (-1)) = 23 := by decide
@[simp] theorem natNorm_P23_neg_one : natNorm (P23 (-1)) = 23 := by decide

theorem P23_one_mul_P23_neg_one : P23 1 * P23 (-1) = ofInt 23 := by decide
theorem P23_neg_one_mul_P23_one : P23 (-1) * P23 1 = ofInt 23 := by decide
theorem P23_sub_P23_neg_one : P23 1 - P23 (-1) = (⟨0, 2⟩ : ZSqrt2) := by decide

theorem coprime_P23_one_P23_neg_one : Coprime (P23 1) (P23 (-1)) := by
  intro d hd1 hd2
  have hdiff : Dvd d (⟨0, 2⟩ : ZSqrt2) := by
    rw [← P23_sub_P23_neg_one]
    exact dvd_sub hd1 hd2
  have h8 : natNorm d ∣ 8 := by
    have := natNorm_dvd_of_dvd hdiff
    have hnd : natNorm (⟨0, 2⟩ : ZSqrt2) = 8 := by decide
    rwa [hnd] at this
  have h23 : natNorm d ∣ 23 := by
    have := natNorm_dvd_of_dvd hd1
    rwa [natNorm_P23_one] at this
  have hg : natNorm d ∣ Nat.gcd 23 8 := Nat.dvd_gcd h23 h8
  have hg1 : Nat.gcd 23 8 = 1 := by decide
  rw [hg1] at hg
  exact (isUnit_iff_natNorm_eq_one d).mpr (Nat.dvd_one.mp hg)

/-- If `23` divides the norm of `q ∈ Z[√2]`, then one of the two primes over `23`
    divides `q` (explicit congruence `2 ≡ 5^2 mod 23`). -/
theorem P23_dvd_or_P23_neg_dvd_of_norm_dvd_twentythree (q : ZSqrt2)
    (h23 : (23 : Int) ∣ norm q) : Dvd (P23 1) q ∨ Dvd (P23 (-1)) q := by
  rcases q with ⟨u, v⟩
  unfold norm at h23
  have hprod : (23 : Int) ∣ (u - 5 * v) * (u + 5 * v) := by
    have he : (u - 5 * v) * (u + 5 * v) = (u * u - 2 * v * v) - 23 * (v * v) := by grind
    rw [he]
    exact Int.dvd_sub h23 (Int.dvd_mul_right 23 (v * v))
  rcases twentythree_dvd_mul_int hprod with h | h
  · rcases h with ⟨k, hk⟩
    refine Or.inl ⟨⟨5 * k + v, -k⟩, ?_⟩
    unfold P23
    zs2_ring
  · rcases h with ⟨k, hk⟩
    refine Or.inr ⟨⟨5 * k - v, k⟩, ?_⟩
    unfold P23
    zs2_ring

/-- No integer `t` makes `17` divide `t + √2`. -/
theorem not_ofInt17_dvd_t_sqrt2 (t : Int) : ¬ Dvd (ofInt 17) (⟨t, 1⟩ : ZSqrt2) := by
  intro h
  rcases h with ⟨w, hw⟩
  have h := congrArg im hw
  have him2 : (1 : Int) = (mul (ofInt 17) w).im := h
  simp only [ofInt, mul] at him2
  have him3 : (1 : Int) = 17 * w.im + 0 * w.re := him2
  rw [Int.zero_mul, Int.add_zero] at him3
  omega

/-- No integer `t` makes `23` divide `t + √2`. -/
theorem not_ofInt23_dvd_t_sqrt2 (t : Int) : ¬ Dvd (ofInt 23) (⟨t, 1⟩ : ZSqrt2) := by
  intro h
  rcases h with ⟨w, hw⟩
  have h := congrArg im hw
  have him2 : (1 : Int) = (mul (ofInt 23) w).im := h
  simp only [ofInt, mul] at him2
  have him3 : (1 : Int) = 23 * w.im + 0 * w.re := him2
  rw [Int.zero_mul, Int.add_zero] at him3
  omega

theorem dvd_ofInt17_of_dvd_P_both {x : ZSqrt2}
    (h1 : Dvd (P17 1) x) (h2 : Dvd (P17 (-1)) x) : Dvd (ofInt 17) x := by
  rcases h2 with ⟨w, hw⟩
  have h1w : Dvd (P17 1) w := by
    have h1' : Dvd (P17 1) (P17 (-1) * w) := by
      rw [← hw]
      exact h1
    exact zsqrt2_euclid_lemma coprime_P17_one_P17_neg_one h1'
  rcases h1w with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  rw [hw, hv]
  rw [← mul_assoc, P17_neg_one_mul_P17_one]

theorem dvd_ofInt23_of_dvd_P_both {x : ZSqrt2}
    (h1 : Dvd (P23 1) x) (h2 : Dvd (P23 (-1)) x) : Dvd (ofInt 23) x := by
  rcases h2 with ⟨w, hw⟩
  have h1w : Dvd (P23 1) w := by
    have h1' : Dvd (P23 1) (P23 (-1) * w) := by
      rw [← hw]
      exact h1
    exact zsqrt2_euclid_lemma coprime_P23_one_P23_neg_one h1'
  rcases h1w with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  rw [hw, hv]
  rw [← mul_assoc, P23_neg_one_mul_P23_one]

/-! ### 3. General modular and parity helpers -/

theorem pow_emod_int (x : Int) (n : Nat) (m : Int) : x ^ n % m = (x % m) ^ n % m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, Int.mul_emod, ih, Int.emod_emod, ← Int.mul_emod]

theorem sq_ne_two (t : Int) : t ^ 2 ≠ 2 := by
  intro h
  have h4 : t ^ 2 % 4 = 2 := by rw [h]; decide
  rw [pow_emod_int t 2 4] at h4
  have ht : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases ht with h0 | h1 | h2 | h3
  · rw [h0] at h4; exact absurd h4 (by decide)
  · rw [h1] at h4; exact absurd h4 (by decide)
  · rw [h2] at h4; exact absurd h4 (by decide)
  · rw [h3] at h4; exact absurd h4 (by decide)

/-- For odd `s`, any solution of `t^2 - 2 = s^2 * a^3` has `t` odd. -/
theorem b1_odd_s_t_odd {s a t : Int} (hs : s % 2 = 1) (heq : t ^ 2 - 2 = s ^ 2 * a ^ 3) :
    t % 2 = 1 := by
  rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with ht | ht
  · exfalso
    let q := t / 2
    have htq : t = 2 * q := by
      have := Int.emod_add_mul_ediv t 2
      rw [ht] at this
      omega
    have hL : (t ^ 2 - 2) % 4 = 2 := by
      have h : t ^ 2 - 2 = 4 * (q * q - 1) + 2 := by
        rw [htq]; simp [Int.pow_succ, Int.pow_zero]; grind
      rw [h, Int.mul_add_emod_self_left]
      decide
    have hR : (s ^ 2 * a ^ 3) % 4 = 2 := by rw [← heq]; exact hL
    have hs2 : (s ^ 2) % 4 = 1 := by
      have h4 : s % 4 = 1 ∨ s % 4 = 3 := by omega
      have hpow : s ^ 2 % 4 = (s % 4) ^ 2 % 4 := pow_emod_int s 2 4
      rcases h4 with h | h <;> rw [hpow, h] <;> decide
    have hRred : (s ^ 2 * a ^ 3) % 4 = (a % 4) ^ 3 % 4 := by
      rw [Int.mul_emod, pow_emod_int a 3 4, hs2, Int.one_mul, Int.emod_emod]
    rw [hRred] at hR
    have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases ha with h0 | h1 | h2 | h3
    · rw [h0] at hR; exact absurd hR (by decide)
    · rw [h1] at hR; exact absurd hR (by decide)
    · rw [h2] at hR; exact absurd hR (by decide)
    · rw [h3] at hR; exact absurd hR (by decide)
  · exact ht

theorem b1_a_ne_zero_of_eq {s a t : Int} (heq : t ^ 2 - 2 = s ^ 2 * a ^ 3) : a ≠ 0 := by
  intro ha
  have ht2 : t ^ 2 = 2 := by
    rw [ha] at heq
    simp at heq
    omega
  exact sq_ne_two t ht2

end ZSqrt2

namespace ZSqrt2

local macro "zs2_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    Neg.neg, OfNat.ofNat, Zero.zero, One.one, mul, add, sub, neg, zero, one, conj, ofInt,
    eps, epsInv, norm] <;> grind))

/-! ### 4. Residue classes of `t` modulo 17 and 23, and divisibility by `P_s` -/

theorem b1s17_t_mod17 {a t : Int} (heq : t ^ 2 - 2 = 289 * a ^ 3) :
    t % 17 = 6 ∨ t % 17 = 11 := by
  have hp : (17 : Int) ∣ t ^ 2 - 2 := by
    rw [heq]
    refine ⟨17 * a ^ 3, ?_⟩
    grind
  have h0 : (t ^ 2 - 2) % 17 = 0 := Int.emod_eq_zero_of_dvd hp
  have hred : (t ^ 2 - 2) % 17 = ((t % 17) ^ 2 - 2) % 17 := by
    rw [Int.sub_emod, Int.sub_emod, pow_emod_int t 2 17, Int.emod_emod, Int.emod_emod, ← Int.sub_emod]
  rw [hred] at h0
  have ht : t % 17 = 0 ∨ t % 17 = 1 ∨ t % 17 = 2 ∨ t % 17 = 3 ∨ t % 17 = 4 ∨ t % 17 = 5 ∨ t % 17 = 6 ∨ t % 17 = 7 ∨ t % 17 = 8 ∨ t % 17 = 9 ∨ t % 17 = 10 ∨ t % 17 = 11 ∨ t % 17 = 12 ∨ t % 17 = 13 ∨ t % 17 = 14 ∨ t % 17 = 15 ∨ t % 17 = 16 := by omega
  rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · left; exact h
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · right; exact h
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)

theorem b1s23_t_mod23 {a t : Int} (heq : t ^ 2 - 2 = 529 * a ^ 3) :
    t % 23 = 5 ∨ t % 23 = 18 := by
  have hp : (23 : Int) ∣ t ^ 2 - 2 := by
    rw [heq]
    refine ⟨23 * a ^ 3, ?_⟩
    grind
  have h0 : (t ^ 2 - 2) % 23 = 0 := Int.emod_eq_zero_of_dvd hp
  have hred : (t ^ 2 - 2) % 23 = ((t % 23) ^ 2 - 2) % 23 := by
    rw [Int.sub_emod, Int.sub_emod, pow_emod_int t 2 23, Int.emod_emod, Int.emod_emod, ← Int.sub_emod]
  rw [hred] at h0
  have ht : t % 23 = 0 ∨ t % 23 = 1 ∨ t % 23 = 2 ∨ t % 23 = 3 ∨ t % 23 = 4 ∨ t % 23 = 5 ∨ t % 23 = 6 ∨ t % 23 = 7 ∨ t % 23 = 8 ∨ t % 23 = 9 ∨ t % 23 = 10 ∨ t % 23 = 11 ∨ t % 23 = 12 ∨ t % 23 = 13 ∨ t % 23 = 14 ∨ t % 23 = 15 ∨ t % 23 = 16 ∨ t % 23 = 17 ∨ t % 23 = 18 ∨ t % 23 = 19 ∨ t % 23 = 20 ∨ t % 23 = 21 ∨ t % 23 = 22 := by omega
  rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · left; exact h
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · right; exact h
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)

theorem P17_one_dvd_add_of_mod_eleven {t : Int} (ht : t % 17 = 11) :
    Dvd (P17 1) (⟨t, 1⟩ : ZSqrt2) := by
  let k := t / 17
  have htk : t = 17 * k + 11 := by
    have := Int.emod_add_mul_ediv t 17
    rw [ht] at this
    omega
  refine ⟨⟨5 * (k + 1) - 2, -2 * (k + 1) + 1⟩, ?_⟩
  unfold P17
  zs2_ring

theorem P17_neg_one_dvd_sub_of_mod_eleven {t : Int} (ht : t % 17 = 11) :
    Dvd (P17 (-1)) (⟨t, -1⟩ : ZSqrt2) := by
  let k := t / 17
  have htk : t = 17 * k + 11 := by
    have := Int.emod_add_mul_ediv t 17
    rw [ht] at this
    omega
  refine ⟨⟨5 * (k + 1) - 2, 2 * (k + 1) - 1⟩, ?_⟩
  unfold P17
  zs2_ring

theorem P23_one_dvd_add_of_mod_five {t : Int} (ht : t % 23 = 5) :
    Dvd (P23 1) (⟨t, 1⟩ : ZSqrt2) := by
  let k := t / 23
  have htk : t = 23 * k + 5 := by
    have := Int.emod_add_mul_ediv t 23
    rw [ht] at this
    omega
  refine ⟨⟨5 * k + 1, -k⟩, ?_⟩
  unfold P23
  zs2_ring

theorem P23_neg_one_dvd_sub_of_mod_five {t : Int} (ht : t % 23 = 5) :
    Dvd (P23 (-1)) (⟨t, -1⟩ : ZSqrt2) := by
  let k := t / 23
  have htk : t = 23 * k + 5 := by
    have := Int.emod_add_mul_ediv t 23
    rw [ht] at this
    omega
  refine ⟨⟨5 * k + 1, k⟩, ?_⟩
  unfold P23
  zs2_ring

/-! ### 5. Squaring the prime over 17 and 23 -/

theorem P17_one_sq_mul_P17_neg_one_sq : (P17 1) ^ 2 * (P17 (-1)) ^ 2 = ofInt 289 := by decide

theorem P17_one_sq_ne_zero : (P17 1) ^ 2 ≠ 0 := by
  intro h
  have hn : natNorm ((P17 1) ^ 2) = 289 := by decide
  have h0 : natNorm ((P17 1) ^ 2) = 0 := by
    rw [h]
    rfl
  omega

theorem P17_neg_one_sq_ne_zero : (P17 (-1)) ^ 2 ≠ 0 := by
  intro h
  have hn : natNorm ((P17 (-1)) ^ 2) = 289 := by decide
  have h0 : natNorm ((P17 (-1)) ^ 2) = 0 := by
    rw [h]
    rfl
  omega

/-- For `t ≡ 11 (mod 17)`, `(5 + 2√2)^2` divides `t + √2`. -/
theorem P17_one_sq_dvd_of_mod_eleven {a t : Int} (heq : t ^ 2 - 2 = 289 * a ^ 3)
    (ht17 : t % 17 = 11) :
    ∃ γ : ZSqrt2, (⟨t, 1⟩ : ZSqrt2) = (P17 1) ^ 2 * γ := by
  obtain ⟨q, hq⟩ := P17_one_dvd_add_of_mod_eleven ht17
  have hnorm : norm q = 17 * a ^ 3 := by
    have hn := congrArg norm hq
    have hL : norm (⟨t, 1⟩ : ZSqrt2) = t ^ 2 - 2 := by
      simp [norm, Int.pow_succ, Int.pow_zero]
    have hR : norm (P17 1 * q) = 17 * norm q := by rw [norm_mul, norm_P17_one]
    rw [hL, heq, hR] at hn
    omega
  have h17dvd : (17 : Int) ∣ norm q := ⟨a ^ 3, hnorm⟩
  rcases P17_dvd_or_P17_neg_dvd_of_norm_dvd_seventeen q h17dvd with hq1 | hq2
  · rcases hq1 with ⟨γ, hγ⟩
    refine ⟨γ, ?_⟩
    rw [hq, hγ, ← mul_assoc, ← pow_two]
  · exfalso
    rcases hq2 with ⟨w, hw⟩
    have h17x : Dvd (ofInt 17) (⟨t, 1⟩ : ZSqrt2) := by
      refine ⟨w, ?_⟩
      rw [hq, hw, ← mul_assoc, P17_one_mul_P17_neg_one]
    exact not_ofInt17_dvd_t_sqrt2 t h17x

theorem P23_one_sq_mul_P23_neg_one_sq : (P23 1) ^ 2 * (P23 (-1)) ^ 2 = ofInt 529 := by decide

theorem P23_one_sq_ne_zero : (P23 1) ^ 2 ≠ 0 := by
  intro h
  have hn : natNorm ((P23 1) ^ 2) = 529 := by decide
  have h0 : natNorm ((P23 1) ^ 2) = 0 := by
    rw [h]
    rfl
  omega

theorem P23_neg_one_sq_ne_zero : (P23 (-1)) ^ 2 ≠ 0 := by
  intro h
  have hn : natNorm ((P23 (-1)) ^ 2) = 529 := by decide
  have h0 : natNorm ((P23 (-1)) ^ 2) = 0 := by
    rw [h]
    rfl
  omega

/-- For `t ≡ 5 (mod 23)`, `(5 + √2)^2` divides `t + √2`. -/
theorem P23_one_sq_dvd_of_mod_five {a t : Int} (heq : t ^ 2 - 2 = 529 * a ^ 3)
    (ht23 : t % 23 = 5) :
    ∃ γ : ZSqrt2, (⟨t, 1⟩ : ZSqrt2) = (P23 1) ^ 2 * γ := by
  obtain ⟨q, hq⟩ := P23_one_dvd_add_of_mod_five ht23
  have hnorm : norm q = 23 * a ^ 3 := by
    have hn := congrArg norm hq
    have hL : norm (⟨t, 1⟩ : ZSqrt2) = t ^ 2 - 2 := by
      simp [norm, Int.pow_succ, Int.pow_zero]
    have hR : norm (P23 1 * q) = 23 * norm q := by rw [norm_mul, norm_P23_one]
    rw [hL, heq, hR] at hn
    omega
  have h23dvd : (23 : Int) ∣ norm q := ⟨a ^ 3, hnorm⟩
  rcases P23_dvd_or_P23_neg_dvd_of_norm_dvd_twentythree q h23dvd with hq1 | hq2
  · rcases hq1 with ⟨γ, hγ⟩
    refine ⟨γ, ?_⟩
    rw [hq, hγ, ← mul_assoc, ← pow_two]
  · exfalso
    rcases hq2 with ⟨w, hw⟩
    have h23x : Dvd (ofInt 23) (⟨t, 1⟩ : ZSqrt2) := by
      refine ⟨w, ?_⟩
      rw [hq, hw, ← mul_assoc, P23_one_mul_P23_neg_one]
    exact not_ofInt23_dvd_t_sqrt2 t h23x

end ZSqrt2

namespace ZSqrt2

local macro "zs2_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    Neg.neg, OfNat.ofNat, Zero.zero, One.one, mul, add, sub, neg, zero, one, conj, ofInt,
    eps, epsInv, norm] <;> grind))

/-- For `t ≡ 11 (mod 17)` and `t + √2 = (P17 1)^2 γ`, the residual `γ` is a unit times a cube. -/
theorem gamma_cube_of_mod_eleven {a t : Int} (heq : t ^ 2 - 2 = 289 * a ^ 3)
    (ht : t % 17 = 11) (γ : ZSqrt2)
    (hγ : (⟨t, 1⟩ : ZSqrt2) = (P17 1) ^ 2 * γ) :
    ∃ ε η : ZSqrt2, (ε = 1 ∨ ε = eps ∨ ε = epsInv) ∧ γ = ε * η ^ 3 := by
  have heq17 : t ^ 2 - 2 = (17 : Int) ^ 2 * a ^ 3 := by
    have hsq : (17 : Int) ^ 2 = 289 := by decide
    rw [hsq]
    exact heq
  have ht_odd : t % 2 = 1 := b1_odd_s_t_odd (by decide) heq17
  have ha_ne : a ≠ 0 := b1_a_ne_zero_of_eq heq17
  let y0 : ZSqrt2 := ⟨t, -1⟩
  have hP2_dvd : Dvd (P17 (-1)) y0 := P17_neg_one_dvd_sub_of_mod_eleven ht
  have hcop_t : Coprime (⟨t, 1⟩ : ZSqrt2) y0 := coprime_t_sqrt2 ht_odd
  have hcop_γ_y0 : Coprime γ y0 := by
    intro d hdγ hdy0
    apply hcop_t d
    · rcases hdγ with ⟨c, hc⟩
      refine ⟨(P17 1) ^ 2 * c, ?_⟩
      rw [hγ, hc]
      zs2_ring
    · exact hdy0
  have hcop_γ_P2 : Coprime γ (P17 (-1)) := by
    intro d hdγ hdP2
    exact hcop_γ_y0 d hdγ (dvd_trans hdP2 hP2_dvd)
  have hcop_γ_y0_comm : Coprime y0 γ := zsqrt2_coprime_comm hcop_γ_y0
  have hcop_γ_P2_comm : Coprime (P17 (-1)) γ := zsqrt2_coprime_comm hcop_γ_P2
  have hcop_prod0 : Coprime (P17 (-1) * y0) γ :=
    zsqrt2_coprime_mul_left hcop_γ_P2_comm hcop_γ_y0_comm
  have hcop_prod : Coprime γ (P17 (-1) * y0) := zsqrt2_coprime_comm hcop_prod0
  have hconj : (⟨t, 1⟩ : ZSqrt2) * y0 = ofInt (289 * a ^ 3) := by
    have hm := mul_conj (⟨t, 1⟩ : ZSqrt2)
    have hnorm : norm (⟨t, 1⟩ : ZSqrt2) = 289 * a ^ 3 := by
      rw [show norm (⟨t, 1⟩ : ZSqrt2) = t ^ 2 - 2 by simp [norm, Int.pow_succ, Int.pow_zero]]
      exact heq
    rw [hnorm] at hm
    simpa [conj, y0] using hm
  have hprod : (P17 1) ^ 2 * (γ * y0) = (P17 1) ^ 2 * ((P17 (-1)) ^ 2 * ofInt (a ^ 3)) := by
    rw [← mul_assoc, ← hγ, hconj, ← ofInt_mul, ← mul_assoc, P17_one_sq_mul_P17_neg_one_sq]
  have hγy : γ * y0 = (P17 (-1)) ^ 2 * ofInt (a ^ 3) :=
    mul_left_cancel P17_one_sq_ne_zero hprod
  let z : ZSqrt2 := P17 (-1) * ofInt a
  have hz_ne : z ≠ 0 := by
    intro hz
    have hzero := (mul_eq_zero_iff (P17 (-1)) (ofInt a)).mp hz
    rcases hzero with hP | ha0
    · exact absurd hP (by decide)
    · have : a = 0 := by
        have hre := congrArg re ha0
        have h0 : (0 : ZSqrt2).re = 0 := by decide
        rw [h0] at hre
        exact hre
      exact ha_ne this
  have hz_pos : 0 < natNorm z := by
    by_cases h0 : natNorm z = 0
    · exact absurd ((natNorm_eq_zero_iff z).mp h0) hz_ne
    · omega
  have hcube : γ * (P17 (-1) * y0) = (1 : ZSqrt2) * z ^ 3 := by
    have hmain : γ * (P17 (-1) * y0) = (P17 (-1) * ofInt a) ^ 3 := by
      calc γ * (P17 (-1) * y0) = (γ * y0) * P17 (-1) := by zs2_ring
        _ = ((P17 (-1)) ^ 2 * ofInt (a ^ 3)) * P17 (-1) := by rw [hγy]
        _ = ((P17 (-1)) ^ 2 * (ofInt a) ^ 3) * P17 (-1) := by rw [ofInt_pow]
        _ = (P17 (-1)) ^ 3 * (ofInt a) ^ 3 := by
          rw [show (P17 (-1)) ^ 2 = P17 (-1) * P17 (-1) from pow_two _,
            show (P17 (-1)) ^ 3 = P17 (-1) * P17 (-1) * P17 (-1) from pow_three _]
          calc ((P17 (-1) * P17 (-1)) * (ofInt a) ^ 3) * P17 (-1)
              = (P17 (-1) * P17 (-1)) * ((ofInt a) ^ 3 * P17 (-1)) := mul_assoc _ _ _
            _ = (P17 (-1) * P17 (-1)) * (P17 (-1) * (ofInt a) ^ 3) := by
                rw [mul_comm ((ofInt a) ^ 3) (P17 (-1))]
            _ = ((P17 (-1) * P17 (-1)) * P17 (-1)) * (ofInt a) ^ 3 := by rw [← mul_assoc]
        _ = (P17 (-1) * ofInt a) ^ 3 := by rw [mul_pow]
    rw [one_mul]
    exact hmain
  have h1u : IsUnit (1 : ZSqrt2) := ⟨1, one_mul 1⟩
  rcases zsqrt2_coprime_mul_eq_pow 2 (natNorm z) γ (P17 (-1) * y0) 1 z
      rfl hz_pos h1u hcop_prod hcube with ⟨u1, w, hu1, hγu⟩
  rcases zsqrt2_unit_mod_cubes u1 hu1 with ⟨ε, c, hε, hu1eq⟩
  refine ⟨ε, c * w, hε, ?_⟩
  rw [hγu, hu1eq, mul_pow]
  zs2_ring

/-- For `t ≡ 5 (mod 23)` and `t + √2 = (P23 1)^2 γ`, the residual `γ` is a unit times a cube. -/
theorem gamma_cube_of_mod_five {a t : Int} (heq : t ^ 2 - 2 = 529 * a ^ 3)
    (ht : t % 23 = 5) (γ : ZSqrt2)
    (hγ : (⟨t, 1⟩ : ZSqrt2) = (P23 1) ^ 2 * γ) :
    ∃ ε η : ZSqrt2, (ε = 1 ∨ ε = eps ∨ ε = epsInv) ∧ γ = ε * η ^ 3 := by
  have heq17 : t ^ 2 - 2 = (23 : Int) ^ 2 * a ^ 3 := by
    have hsq : (23 : Int) ^ 2 = 529 := by decide
    rw [hsq]
    exact heq
  have ht_odd : t % 2 = 1 := b1_odd_s_t_odd (by decide) heq17
  have ha_ne : a ≠ 0 := b1_a_ne_zero_of_eq heq17
  let y0 : ZSqrt2 := ⟨t, -1⟩
  have hP2_dvd : Dvd (P23 (-1)) y0 := P23_neg_one_dvd_sub_of_mod_five ht
  have hcop_t : Coprime (⟨t, 1⟩ : ZSqrt2) y0 := coprime_t_sqrt2 ht_odd
  have hcop_γ_y0 : Coprime γ y0 := by
    intro d hdγ hdy0
    apply hcop_t d
    · rcases hdγ with ⟨c, hc⟩
      refine ⟨(P23 1) ^ 2 * c, ?_⟩
      rw [hγ, hc]
      zs2_ring
    · exact hdy0
  have hcop_γ_P2 : Coprime γ (P23 (-1)) := by
    intro d hdγ hdP2
    exact hcop_γ_y0 d hdγ (dvd_trans hdP2 hP2_dvd)
  have hcop_γ_y0_comm : Coprime y0 γ := zsqrt2_coprime_comm hcop_γ_y0
  have hcop_γ_P2_comm : Coprime (P23 (-1)) γ := zsqrt2_coprime_comm hcop_γ_P2
  have hcop_prod0 : Coprime (P23 (-1) * y0) γ :=
    zsqrt2_coprime_mul_left hcop_γ_P2_comm hcop_γ_y0_comm
  have hcop_prod : Coprime γ (P23 (-1) * y0) := zsqrt2_coprime_comm hcop_prod0
  have hconj : (⟨t, 1⟩ : ZSqrt2) * y0 = ofInt (529 * a ^ 3) := by
    have hm := mul_conj (⟨t, 1⟩ : ZSqrt2)
    have hnorm : norm (⟨t, 1⟩ : ZSqrt2) = 529 * a ^ 3 := by
      rw [show norm (⟨t, 1⟩ : ZSqrt2) = t ^ 2 - 2 by simp [norm, Int.pow_succ, Int.pow_zero]]
      exact heq
    rw [hnorm] at hm
    simpa [conj, y0] using hm
  have hprod : (P23 1) ^ 2 * (γ * y0) = (P23 1) ^ 2 * ((P23 (-1)) ^ 2 * ofInt (a ^ 3)) := by
    rw [← mul_assoc, ← hγ, hconj, ← ofInt_mul, ← mul_assoc, P23_one_sq_mul_P23_neg_one_sq]
  have hγy : γ * y0 = (P23 (-1)) ^ 2 * ofInt (a ^ 3) :=
    mul_left_cancel P23_one_sq_ne_zero hprod
  let z : ZSqrt2 := P23 (-1) * ofInt a
  have hz_ne : z ≠ 0 := by
    intro hz
    have hzero := (mul_eq_zero_iff (P23 (-1)) (ofInt a)).mp hz
    rcases hzero with hP | ha0
    · exact absurd hP (by decide)
    · have : a = 0 := by
        have hre := congrArg re ha0
        have h0 : (0 : ZSqrt2).re = 0 := by decide
        rw [h0] at hre
        exact hre
      exact ha_ne this
  have hz_pos : 0 < natNorm z := by
    by_cases h0 : natNorm z = 0
    · exact absurd ((natNorm_eq_zero_iff z).mp h0) hz_ne
    · omega
  have hcube : γ * (P23 (-1) * y0) = (1 : ZSqrt2) * z ^ 3 := by
    have hmain : γ * (P23 (-1) * y0) = (P23 (-1) * ofInt a) ^ 3 := by
      calc γ * (P23 (-1) * y0) = (γ * y0) * P23 (-1) := by zs2_ring
        _ = ((P23 (-1)) ^ 2 * ofInt (a ^ 3)) * P23 (-1) := by rw [hγy]
        _ = ((P23 (-1)) ^ 2 * (ofInt a) ^ 3) * P23 (-1) := by rw [ofInt_pow]
        _ = (P23 (-1)) ^ 3 * (ofInt a) ^ 3 := by
          rw [show (P23 (-1)) ^ 2 = P23 (-1) * P23 (-1) from pow_two _,
            show (P23 (-1)) ^ 3 = P23 (-1) * P23 (-1) * P23 (-1) from pow_three _]
          calc ((P23 (-1) * P23 (-1)) * (ofInt a) ^ 3) * P23 (-1)
              = (P23 (-1) * P23 (-1)) * ((ofInt a) ^ 3 * P23 (-1)) := mul_assoc _ _ _
            _ = (P23 (-1) * P23 (-1)) * (P23 (-1) * (ofInt a) ^ 3) := by
                rw [mul_comm ((ofInt a) ^ 3) (P23 (-1))]
            _ = ((P23 (-1) * P23 (-1)) * P23 (-1)) * (ofInt a) ^ 3 := by rw [← mul_assoc]
        _ = (P23 (-1) * ofInt a) ^ 3 := by rw [mul_pow]
    rw [one_mul]
    exact hmain
  have h1u : IsUnit (1 : ZSqrt2) := ⟨1, one_mul 1⟩
  rcases zsqrt2_coprime_mul_eq_pow 2 (natNorm z) γ (P23 (-1) * y0) 1 z
      rfl hz_pos h1u hcop_prod hcube with ⟨u1, w, hu1, hγu⟩
  rcases zsqrt2_unit_mod_cubes u1 hu1 with ⟨ε, c, hε, hu1eq⟩
  refine ⟨ε, c * w, hε, ?_⟩
  rw [hγu, hu1eq, mul_pow]
  zs2_ring

end ZSqrt2

namespace ZSqrt2

local macro "zs2_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    Neg.neg, OfNat.ofNat, Zero.zero, One.one, mul, add, sub, neg, zero, one, conj, ofInt,
    eps, epsInv, norm] <;> grind))

/-! ### 6. Expanding the cube: the three Thue forms for `s = 17` and `s = 23` -/

def formA17 (x y : Int) : Int := 20 * x ^ 3 + 99 * x ^ 2 * y + 120 * x * y ^ 2 + 66 * y ^ 3
def formB17 (x y : Int) : Int := 53 * x ^ 3 + 219 * x ^ 2 * y + 318 * x * y ^ 2 + 146 * y ^ 3
def formC17 (x y : Int) : Int := 13 * x ^ 3 + 21 * x ^ 2 * y + 78 * x * y ^ 2 + 14 * y ^ 3

def formA23 (x y : Int) : Int := 10 * x ^ 3 + 81 * x ^ 2 * y + 60 * x * y ^ 2 + 54 * y ^ 3
def formB23 (x y : Int) : Int := 37 * x ^ 3 + 141 * x ^ 2 * y + 222 * x * y ^ 2 + 94 * y ^ 3
def formC23 (x y : Int) : Int := 17 * x ^ 3 - 21 * x ^ 2 * y + 102 * x * y ^ 2 - 14 * y ^ 3

theorem cube_coords (x y : Int) :
    (⟨x, y⟩ : ZSqrt2) ^ 3 = ⟨x ^ 3 + 6 * x * y ^ 2, 3 * x ^ 2 * y + 2 * y ^ 3⟩ := by
  rw [pow_three]
  ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul] <;> grind

theorem P17_one_sq : (P17 1) ^ 2 = (⟨33, 20⟩ : ZSqrt2) := by decide
theorem P23_one_sq : (P23 1) ^ 2 = (⟨27, 10⟩ : ZSqrt2) := by decide

theorem im_P17_eps1 (x y : Int) :
    ((P17 1) ^ 2 * (1 : ZSqrt2) * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formA17 x y := by
  rw [P17_one_sq, cube_coords, mul_one]
  unfold formA17
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_P17_eps (x y : Int) :
    ((P17 1) ^ 2 * eps * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formB17 x y := by
  rw [P17_one_sq, cube_coords]
  unfold eps formB17
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_P17_epsInv (x y : Int) :
    ((P17 1) ^ 2 * epsInv * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formC17 x y := by
  rw [P17_one_sq, cube_coords]
  unfold epsInv formC17
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_P23_eps1 (x y : Int) :
    ((P23 1) ^ 2 * (1 : ZSqrt2) * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formA23 x y := by
  rw [P23_one_sq, cube_coords, mul_one]
  unfold formA23
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_P23_eps (x y : Int) :
    ((P23 1) ^ 2 * eps * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formB23 x y := by
  rw [P23_one_sq, cube_coords]
  unfold eps formB23
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_P23_epsInv (x y : Int) :
    ((P23 1) ^ 2 * epsInv * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formC23 x y := by
  rw [P23_one_sq, cube_coords]
  unfold epsInv formC23
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, mul]
  grind

/-! ### 7. Local obstructions on the `C` forms -/

theorem formC17_mod9_ne (x y : Int) : formC17 x y % 9 ≠ 1 := by
  have hred : formC17 x y % 9 = formC17 (x % 9) (y % 9) % 9 := by
    unfold formC17
    simp only [Int.pow_succ, Int.pow_zero, Int.mul_emod, Int.add_emod, Int.emod_emod]
  rw [hred]
  have hxr : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  have hyr : y % 9 = 0 ∨ y % 9 = 1 ∨ y % 9 = 2 ∨ y % 9 = 3 ∨ y % 9 = 4 ∨ y % 9 = 5 ∨ y % 9 = 6 ∨ y % 9 = 7 ∨ y % 9 = 8 := by omega
  rcases hxr with hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
    rw [hx] <;>
    rcases hyr with hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
    rw [hy] <;> decide

theorem formC23_mod7_ne (x y : Int) : formC23 x y % 7 ≠ 1 := by
  have hred : formC23 x y % 7 = formC23 (x % 7) (y % 7) % 7 := by
    unfold formC23
    simp only [Int.pow_succ, Int.pow_zero, Int.mul_emod, Int.add_emod, Int.sub_emod, Int.emod_emod]
  rw [hred]
  have hxr : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  have hyr : y % 7 = 0 ∨ y % 7 = 1 ∨ y % 7 = 2 ∨ y % 7 = 3 ∨ y % 7 = 4 ∨ y % 7 = 5 ∨ y % 7 = 6 := by omega
  rcases hxr with hx | hx | hx | hx | hx | hx | hx <;>
    rw [hx] <;>
    rcases hyr with hy | hy | hy | hy | hy | hy | hy <;>
    rw [hy] <;> decide

end ZSqrt2

namespace ZSqrt2

local macro "zs2_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    Neg.neg, OfNat.ofNat, Zero.zero, One.one, mul, add, sub, neg, zero, one, conj, ofInt,
    eps, epsInv, norm] <;> grind))

/-! ### 8. Complete descent for `s = 17` and `s = 23` (conditional on the two open Thue forms) -/

theorem b1_s17_no_solution_of_mod_eleven {a t : Int} (heq : t ^ 2 - 2 = 289 * a ^ 3)
    (ht : t % 17 = 11) (hA : ∀ x y : Int, formA17 x y ≠ 1)
    (hB : ∀ x y : Int, formB17 x y ≠ 1) : False := by
  obtain ⟨γ, hγ⟩ := P17_one_sq_dvd_of_mod_eleven heq ht
  obtain ⟨ε, η, hε, hγε⟩ := gamma_cube_of_mod_eleven heq ht γ hγ
  rcases η with ⟨x, y⟩
  have hEq : (⟨t, 1⟩ : ZSqrt2) = (P17 1) ^ 2 * ε * (⟨x, y⟩ : ZSqrt2) ^ 3 := by
    rw [hγ, hγε, ← mul_assoc]
  have him : ((P17 1) ^ 2 * ε * (⟨x, y⟩ : ZSqrt2) ^ 3).im = 1 := by
    rw [← hEq]
  rcases hε with hε | hε | hε
  · rw [hε] at him
    have hAeq : formA17 x y = 1 := by
      rw [← im_P17_eps1 x y]
      exact him
    exact hA x y hAeq
  · rw [hε] at him
    have hBeq : formB17 x y = 1 := by
      rw [← im_P17_eps x y]
      exact him
    exact hB x y hBeq
  · rw [hε] at him
    have hCeq : formC17 x y = 1 := by
      rw [← im_P17_epsInv x y]
      exact him
    have hmod : formC17 x y % 9 = 1 := by rw [hCeq]; decide
    exact formC17_mod9_ne x y hmod

/-- **Entry 047, `s = 17` (conditional on the two open cubic Thue forms)**:
    if `formA17` and `formB17` represent no `1`, then `t^2 - 2 = 289 a^3` has no integer solution. -/
theorem b1_s17_no_solution_of_thue (hA : ∀ x y : Int, formA17 x y ≠ 1)
    (hB : ∀ x y : Int, formB17 x y ≠ 1) :
    ∀ a t : Int, t ^ 2 - 2 ≠ 289 * a ^ 3 := by
  intro a t heq
  rcases b1s17_t_mod17 heq with ht6 | ht11
  · have heq' : (-t) ^ 2 - 2 = 289 * a ^ 3 := by
      have hsq : (-t) ^ 2 = t ^ 2 := by
        simp [Int.pow_succ, Int.pow_zero]
        grind
      rw [hsq]
      exact heq
    have ht' : (-t) % 17 = 11 := by
      have h := Int.emod_add_mul_ediv t 17
      rw [ht6] at h
      have hneg : -t = 17 * (-(t / 17) - 1) + 11 := by omega
      rw [hneg, Int.mul_add_emod_self_left]
      decide
    exact b1_s17_no_solution_of_mod_eleven heq' ht' hA hB
  · exact b1_s17_no_solution_of_mod_eleven heq ht11 hA hB

theorem b1_s23_no_solution_of_mod_five {a t : Int} (heq : t ^ 2 - 2 = 529 * a ^ 3)
    (ht : t % 23 = 5) (hA : ∀ x y : Int, formA23 x y ≠ 1)
    (hB : ∀ x y : Int, formB23 x y ≠ 1) : False := by
  obtain ⟨γ, hγ⟩ := P23_one_sq_dvd_of_mod_five heq ht
  obtain ⟨ε, η, hε, hγε⟩ := gamma_cube_of_mod_five heq ht γ hγ
  rcases η with ⟨x, y⟩
  have hEq : (⟨t, 1⟩ : ZSqrt2) = (P23 1) ^ 2 * ε * (⟨x, y⟩ : ZSqrt2) ^ 3 := by
    rw [hγ, hγε, ← mul_assoc]
  have him : ((P23 1) ^ 2 * ε * (⟨x, y⟩ : ZSqrt2) ^ 3).im = 1 := by
    rw [← hEq]
  rcases hε with hε | hε | hε
  · rw [hε] at him
    have hAeq : formA23 x y = 1 := by
      rw [← im_P23_eps1 x y]
      exact him
    exact hA x y hAeq
  · rw [hε] at him
    have hBeq : formB23 x y = 1 := by
      rw [← im_P23_eps x y]
      exact him
    exact hB x y hBeq
  · rw [hε] at him
    have hCeq : formC23 x y = 1 := by
      rw [← im_P23_epsInv x y]
      exact him
    have hmod : formC23 x y % 7 = 1 := by rw [hCeq]; decide
    exact formC23_mod7_ne x y hmod

/-- **Entry 047, `s = 23` (conditional on the two open cubic Thue forms)**:
    if `formA23` and `formB23` represent no `1`, then `t^2 - 2 = 529 a^3` has no integer solution. -/
theorem b1_s23_no_solution_of_thue (hA : ∀ x y : Int, formA23 x y ≠ 1)
    (hB : ∀ x y : Int, formB23 x y ≠ 1) :
    ∀ a t : Int, t ^ 2 - 2 ≠ 529 * a ^ 3 := by
  intro a t heq
  rcases b1s23_t_mod23 heq with ht5 | ht18
  · exact b1_s23_no_solution_of_mod_five heq ht5 hA hB
  · have heq' : (-t) ^ 2 - 2 = 529 * a ^ 3 := by
      have hsq : (-t) ^ 2 = t ^ 2 := by
        simp [Int.pow_succ, Int.pow_zero]
        grind
      rw [hsq]
      exact heq
    have ht' : (-t) % 23 = 5 := by
      have h := Int.emod_add_mul_ediv t 23
      rw [ht18] at h
      have hneg : -t = 23 * (-(t / 23) - 1) + 5 := by omega
      rw [hneg, Int.mul_add_emod_self_left]
      decide
    exact b1_s23_no_solution_of_mod_five heq' ht' hA hB

end ZSqrt2

namespace ZSqrt2

local macro "zs2_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    Neg.neg, OfNat.ofNat, Zero.zero, One.one, mul, add, sub, neg, zero, one, conj, ofInt,
    eps, epsInv, norm] <;> grind))

/-! ### 9. Converse: an `im = 1` cubic representation produces an endpoint solution -/

theorem endpoint_of_im_one {s : Int} {P ε : ZSqrt2} {x y : Int}
    (hP : norm P = s) (hε : norm ε = 1 ∨ norm ε = -1)
    (him : (P ^ 2 * ε * (⟨x, y⟩ : ZSqrt2) ^ 3).im = 1) :
    ∃ a t : Int, t ^ 2 - 2 = s ^ 2 * a ^ 3 := by
  let z : ZSqrt2 := ⟨x, y⟩
  let w : ZSqrt2 := P ^ 2 * ε * z ^ 3
  have himw : w.im = 1 := him
  have hw : w = (⟨w.re, 1⟩ : ZSqrt2) := by
    ext
    · rfl
    · simp [himw]
  have hnormw : norm w = w.re ^ 2 - 2 := by
    rw [hw]
    simp [norm, Int.pow_succ, Int.pow_zero]
  have hcalc : norm w = norm (P ^ 2) * norm ε * norm (z ^ 3) := by
    rw [show w = P ^ 2 * ε * z ^ 3 from rfl, norm_mul, norm_mul]
  have hnP2 : norm (P ^ 2) = s ^ 2 := by
    rw [pow_two, norm_mul, hP]
    grind
  have hnz3 : norm (z ^ 3) = (norm z) ^ 3 := by
    rw [pow_three, norm_mul, norm_mul]
    grind
  rcases hε with h1 | hneg
  · refine ⟨norm z, w.re, ?_⟩
    rw [← hnormw, hcalc, hnP2, hnz3, h1]
    grind
  · refine ⟨- norm z, w.re, ?_⟩
    rw [← hnormw, hcalc, hnP2, hnz3, hneg]
    have hcube : (-norm z) ^ 3 = - (norm z) ^ 3 := by
      simp [Int.pow_succ, Int.pow_zero]
      grind
    rw [hcube]
    grind

/-- The two Thue obligations still open for `s = 17`. -/
def OpenThue17 : Prop :=
  (∀ x y : Int, formA17 x y ≠ 1) ∧ (∀ x y : Int, formB17 x y ≠ 1)

/-- The two Thue obligations still open for `s = 23`. -/
def OpenThue23 : Prop :=
  (∀ x y : Int, formA23 x y ≠ 1) ∧ (∀ x y : Int, formB23 x y ≠ 1)

theorem b1_s17_formA_solution {x y : Int} (h : formA17 x y = 1) :
    ∃ a t : Int, t ^ 2 - 2 = 289 * a ^ 3 := by
  obtain ⟨a, t, ht⟩ := endpoint_of_im_one (s := 17) (P := P17 1) (ε := 1) (x := x) (y := y)
    (by decide) (Or.inl (by decide))
    (by rw [im_P17_eps1 x y]; exact h)
  refine ⟨a, t, ?_⟩
  have hsq : (17 : Int) ^ 2 = 289 := by decide
  rwa [hsq] at ht

theorem b1_s17_formB_solution {x y : Int} (h : formB17 x y = 1) :
    ∃ a t : Int, t ^ 2 - 2 = 289 * a ^ 3 := by
  obtain ⟨a, t, ht⟩ := endpoint_of_im_one (s := 17) (P := P17 1) (ε := eps) (x := x) (y := y)
    (by decide) (Or.inr (by decide))
    (by rw [im_P17_eps x y]; exact h)
  refine ⟨a, t, ?_⟩
  have hsq : (17 : Int) ^ 2 = 289 := by decide
  rwa [hsq] at ht

theorem b1_s23_formA_solution {x y : Int} (h : formA23 x y = 1) :
    ∃ a t : Int, t ^ 2 - 2 = 529 * a ^ 3 := by
  obtain ⟨a, t, ht⟩ := endpoint_of_im_one (s := 23) (P := P23 1) (ε := 1) (x := x) (y := y)
    (by decide) (Or.inl (by decide))
    (by rw [im_P23_eps1 x y]; exact h)
  refine ⟨a, t, ?_⟩
  have hsq : (23 : Int) ^ 2 = 529 := by decide
  rwa [hsq] at ht

theorem b1_s23_formB_solution {x y : Int} (h : formB23 x y = 1) :
    ∃ a t : Int, t ^ 2 - 2 = 529 * a ^ 3 := by
  obtain ⟨a, t, ht⟩ := endpoint_of_im_one (s := 23) (P := P23 1) (ε := eps) (x := x) (y := y)
    (by decide) (Or.inr (by decide))
    (by rw [im_P23_eps x y]; exact h)
  refine ⟨a, t, ?_⟩
  have hsq : (23 : Int) ^ 2 = 529 := by decide
  rwa [hsq] at ht

/-- **Exact equivalence for `s = 17`**: the endpoint branch is empty iff the two open
    Thue equations `formA17 = 1` and `formB17 = 1` have no integer solution. -/
theorem b1_s17_iff_openThue :
    (∀ a t : Int, t ^ 2 - 2 ≠ 289 * a ^ 3) ↔ OpenThue17 := by
  constructor
  · intro hno
    constructor
    · intro x y hxy
      obtain ⟨a, t, ht⟩ := b1_s17_formA_solution hxy
      exact hno a t ht
    · intro x y hxy
      obtain ⟨a, t, ht⟩ := b1_s17_formB_solution hxy
      exact hno a t ht
  · intro h
    exact b1_s17_no_solution_of_thue h.1 h.2

/-- **Exact equivalence for `s = 23`**: the endpoint branch is empty iff the two open
    Thue equations `formA23 = 1` and `formB23 = 1` have no integer solution. -/
theorem b1_s23_iff_openThue :
    (∀ a t : Int, t ^ 2 - 2 ≠ 529 * a ^ 3) ↔ OpenThue23 := by
  constructor
  · intro hno
    constructor
    · intro x y hxy
      obtain ⟨a, t, ht⟩ := b1_s23_formA_solution hxy
      exact hno a t ht
    · intro x y hxy
      obtain ⟨a, t, ht⟩ := b1_s23_formB_solution hxy
      exact hno a t ht
  · intro h
    exact b1_s23_no_solution_of_thue h.1 h.2

end ZSqrt2

/-- Root-level alias: conditional no-solution theorem for the `(b,s) = (1,17)` branch. -/
theorem b1_s17_no_solution_of_thue (hA : ∀ x y : Int, ZSqrt2.formA17 x y ≠ 1)
    (hB : ∀ x y : Int, ZSqrt2.formB17 x y ≠ 1) :
    ∀ a t : Int, t ^ 2 - 2 ≠ 289 * a ^ 3 :=
  ZSqrt2.b1_s17_no_solution_of_thue hA hB

/-- Root-level alias: conditional no-solution theorem for the `(b,s) = (1,23)` branch. -/
theorem b1_s23_no_solution_of_thue (hA : ∀ x y : Int, ZSqrt2.formA23 x y ≠ 1)
    (hB : ∀ x y : Int, ZSqrt2.formB23 x y ≠ 1) :
    ∀ a t : Int, t ^ 2 - 2 ≠ 529 * a ^ 3 :=
  ZSqrt2.b1_s23_no_solution_of_thue hA hB

/-- Root-level exact equivalences. -/
theorem b1_s17_iff_openThue :
    (∀ a t : Int, t ^ 2 - 2 ≠ 289 * a ^ 3) ↔ ZSqrt2.OpenThue17 :=
  ZSqrt2.b1_s17_iff_openThue

theorem b1_s23_iff_openThue :
    (∀ a t : Int, t ^ 2 - 2 ≠ 529 * a ^ 3) ↔ ZSqrt2.OpenThue23 :=
  ZSqrt2.b1_s23_iff_openThue

#print axioms b1_s17_no_solution_of_thue
#print axioms b1_s23_no_solution_of_thue
#print axioms b1_s17_iff_openThue
#print axioms b1_s23_iff_openThue
#print axioms ZSqrt2.b1_s17_no_solution_of_thue
#print axioms ZSqrt2.b1_s23_no_solution_of_thue
#print axioms ZSqrt2.b1_s17_iff_openThue
#print axioms ZSqrt2.b1_s23_iff_openThue
#print axioms ZSqrt2.b1s17_t_mod17
#print axioms ZSqrt2.b1s23_t_mod23
#print axioms ZSqrt2.P17_one_sq_dvd_of_mod_eleven
#print axioms ZSqrt2.P23_one_sq_dvd_of_mod_five
#print axioms ZSqrt2.gamma_cube_of_mod_eleven
#print axioms ZSqrt2.gamma_cube_of_mod_five
#print axioms ZSqrt2.formC17_mod9_ne
#print axioms ZSqrt2.formC23_mod7_ne

/-! ============================================================================
    PART 3: Field-theoretic analysis of the two open s = 23 Thue forms
    ============================================================================

    The reduction of Entry 047 leaves the two binary cubic forms

      formA23(x,y) = 10 x^3 + 81 x^2 y + 60 x y^2 + 54 y^3,
      formB23(x,y) = 37 x^3 + 141 x^2 y + 222 x y^2 + 94 y^3.

    Both have discriminant -216 * 23^4 (checked by `decide` below).  The
    present section records two new, self-contained field-theoretic norm
    identities, which give a second precise formulation of the remaining gap.
    They do NOT solve the two forms.

    Field A: rho^3 - rho^2 + 8 rho + 40 = 0.  The element
      betaA = -40 + 9 rho - 2 rho^2
    satisfies betaA^3 + 81 betaA^2 + 600 betaA + 5400 = 0, so theta_A = betaA/10
    satisfies the y = 1 slice 10 theta^3 + 81 theta^2 + 60 theta + 54 = 0 of
    formA23.  With ZRho.norm the determinant norm on this cubic ring we prove
      norm(10 x - y betaA) = 100 * formA23(x,y).

    Field B: psi^3 + 69 psi - 138 = 0.  Put betaB4 = -142 + 23 psi + psi^2:
      betaB4^3 + 564 betaB4^2 + 131424 betaB4 + 8235904 = 0,
    and, since betaB4 = 4 * 37 * theta_B with 37 theta_B a root of the y = 1
    slice 37 theta^3 + 141 theta^2 + 222 theta + 94 = 0 of formB23, we prove
      norm(148 x - y betaB4) = 87616 * formB23(x,y) = 64 * 37^2 * formB23(x,y).

    Consequently the open statement `OpenThue23` is equivalent to the two
    explicit norm-avoidance statements in `OpenNorm23` below.  No unconditional
    emptiness theorem for these norm equations is proved in this file.

    LMFDB data for the two cubic fields (not formalized here):
      * field of formA23: label 3.1.12696.1, polynomial x^3 - x^2 + 8x + 40,
        class number 1, regulator ~58.242896521;
      * field of formB23: label 3.1.114264.1, polynomial x^3 + 69x - 138,
        class number 3, regulator ~23.564043424;
      * the elliptic curve Y^2 = X^3 + 2 * 23^4 (X = 529a, Y = 529t) has
        conductor 304704, rank 0, trivial torsion and no affine rational points.
    These computations explain why the branch is expected to be empty, but
    they are not a Lean proof and are reported only in notes/054.
    ============================================================================ -/

/-- Discriminant of the binary cubic form `a x^3 + b x^2 y + c x y^2 + d y^3`. -/
def cubicDisc (a b c d : Int) : Int :=
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2
    + 18 * a * b * c * d

theorem formA23_disc : cubicDisc 10 81 60 54 = -216 * (23 : Int) ^ 4 := by decide
theorem formB23_disc : cubicDisc 37 141 222 94 = -216 * (23 : Int) ^ 4 := by decide

/-- The cubic ring `Z[rho]` with `rho^3 = rho^2 - 8 rho - 40`. -/
@[ext]
structure ZRho where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr

namespace ZRho

def zero : ZRho := ⟨0, 0, 0⟩
def one : ZRho := ⟨1, 0, 0⟩
def add (x y : ZRho) : ZRho := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def scale (k : Int) (x : ZRho) : ZRho := ⟨k * x.a, k * x.b, k * x.c⟩

/-- Multiplication using `rho^3 = rho^2 - 8 rho - 40` and
`rho^4 = -7 rho^2 - 48 rho - 40`. -/
def mul (x y : ZRho) : ZRho :=
  ⟨x.a * y.a - 40 * (x.b * y.c + x.c * y.b) - 40 * x.c * y.c,
   x.a * y.b + x.b * y.a - 8 * (x.b * y.c + x.c * y.b) - 48 * x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a + (x.b * y.c + x.c * y.b) - 7 * x.c * y.c⟩

def cube (x : ZRho) : ZRho := mul (mul x x) x

/-- Determinant of multiplication by `a + b rho + c rho^2`. -/
def norm (x : ZRho) : Int :=
  x.a ^ 3 + x.a ^ 2 * x.b - 15 * x.a ^ 2 * x.c + 8 * x.a * x.b ^ 2
    + 128 * x.a * x.b * x.c + 144 * x.a * x.c ^ 2 - 40 * x.b ^ 3
    - 40 * x.b ^ 2 * x.c - 320 * x.b * x.c ^ 2 + 1600 * x.c ^ 3

def betaA : ZRho := ⟨-40, 9, -2⟩
def elemA (x y : Int) : ZRho := ⟨10 * x + 40 * y, -9 * y, 2 * y⟩

end ZRho

/-- The cubic ring `Z[psi]` with `psi^3 = -69 psi + 138`. -/
@[ext]
structure ZPsi where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr

namespace ZPsi

def zero : ZPsi := ⟨0, 0, 0⟩
def one : ZPsi := ⟨1, 0, 0⟩
def add (x y : ZPsi) : ZPsi := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def scale (k : Int) (x : ZPsi) : ZPsi := ⟨k * x.a, k * x.b, k * x.c⟩

/-- Multiplication using `psi^3 = -69 psi + 138` and `psi^4 = -69 psi^2 + 138 psi`. -/
def mul (x y : ZPsi) : ZPsi :=
  ⟨x.a * y.a + 138 * (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a - 69 * (x.b * y.c + x.c * y.b) + 138 * x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - 69 * x.c * y.c⟩

def cube (x : ZPsi) : ZPsi := mul (mul x x) x

/-- Determinant of multiplication by `a + b psi + c psi^2`. -/
def norm (x : ZPsi) : Int :=
  x.a ^ 3 + 69 * x.a * x.b ^ 2 - 138 * x.a ^ 2 * x.c - 414 * x.a * x.b * x.c
    + 4761 * x.a * x.c ^ 2 + 138 * x.b ^ 3 + 9522 * x.b * x.c ^ 2
    + 19044 * x.c ^ 3

def betaB4 : ZPsi := ⟨-142, 23, 1⟩
def elemB (x y : Int) : ZPsi := ⟨148 * x + 142 * y, -23 * y, -y⟩

end ZPsi

theorem norm_elemA (x y : Int) :
    ZRho.norm (ZRho.elemA x y) = 100 * ZSqrt2.formA23 x y := by
  unfold ZRho.norm ZRho.elemA ZSqrt2.formA23
  grind

theorem norm_elemB (x y : Int) :
    ZPsi.norm (ZPsi.elemB x y) = 87616 * ZSqrt2.formB23 x y := by
  unfold ZPsi.norm ZPsi.elemB ZSqrt2.formB23
  grind

theorem betaA_cubic_relation :
    ZRho.add
      (ZRho.add (ZRho.cube ZRho.betaA)
        (ZRho.scale 81 (ZRho.mul ZRho.betaA ZRho.betaA)))
      (ZRho.add (ZRho.scale 600 ZRho.betaA) (ZRho.scale 5400 ZRho.one))
      = ZRho.zero := by
  decide

theorem betaB4_cubic_relation :
    ZPsi.add
      (ZPsi.add (ZPsi.cube ZPsi.betaB4)
        (ZPsi.scale 564 (ZPsi.mul ZPsi.betaB4 ZPsi.betaB4)))
      (ZPsi.add (ZPsi.scale 131424 ZPsi.betaB4) (ZPsi.scale 8235904 ZPsi.one))
      = ZPsi.zero := by
  decide

/-- Concrete norm-avoidance form of the two open Thue equations. -/
def OpenNorm23 : Prop :=
  (∀ x y : Int, ZRho.norm (ZRho.elemA x y) ≠ 100) ∧
  (∀ x y : Int, ZPsi.norm (ZPsi.elemB x y) ≠ 87616)

theorem openThue23_iff_openNorm23 :
    ZSqrt2.OpenThue23 ↔ OpenNorm23 := by
  constructor
  · intro h
    constructor
    · intro x y hx
      have h1 : 100 * ZSqrt2.formA23 x y = 100 := by
        rw [← norm_elemA x y, hx]
      have h2 : ZSqrt2.formA23 x y = 1 := by omega
      exact h.1 x y h2
    · intro x y hx
      have h1 : 87616 * ZSqrt2.formB23 x y = 87616 := by
        rw [← norm_elemB x y, hx]
      have h2 : ZSqrt2.formB23 x y = 1 := by omega
      exact h.2 x y h2
  · intro h
    constructor
    · intro x y hf
      apply h.1 x y
      rw [norm_elemA x y, hf]
      simp
    · intro x y hf
      apply h.2 x y
      rw [norm_elemB x y, hf]
      simp

theorem b1_s23_no_solution_iff_openNorm23 :
    (∀ a t : Int, t ^ 2 - 2 ≠ 529 * a ^ 3) ↔ OpenNorm23 :=
  b1_s23_iff_openThue.trans openThue23_iff_openNorm23

/-- Conditional closure: if the two explicit norm equations have no integer
solutions, then `t^2 - 2 = 529 a^3` has no integer solution. -/
theorem b1_s23_no_solution_of_openNorm (h : OpenNorm23) :
    ∀ a t : Int, t ^ 2 - 2 ≠ 529 * a ^ 3 :=
  b1_s23_no_solution_iff_openNorm23.2 h

#print axioms formA23_disc
#print axioms formB23_disc
#print axioms norm_elemA
#print axioms norm_elemB
#print axioms betaA_cubic_relation
#print axioms betaB4_cubic_relation
#print axioms openThue23_iff_openNorm23
#print axioms b1_s23_no_solution_iff_openNorm23
#print axioms b1_s23_no_solution_of_openNorm

end B1S23Complete
