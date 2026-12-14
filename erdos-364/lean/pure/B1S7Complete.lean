/-
  B1S7Complete.lean
  ----------------
  Entry 043: Complete solution of the `(b, s) = (1, 7)` branch of the
  Erdős 364 endpoint equation:
    `t^2 - 2 = 49 * a^3`.

  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  The file reuses the norm-Euclidean UFD structure of `Z[√2]` (Entry 026),
  unit reduction modulo cubes, and coprime perfect-power splitting. It proves:
  1. `t` is odd and `t^2 - 2 = 49 a^3` has `a ≠ 0`, `t % 7 = 3 ∨ t % 7 = 4`.
  2. Exactly one of the primes `3 + √2`, `3 - √2` over `7` divides `t + √2`,
     and in fact its square divides `t + √2`:
       `t + √2 = (3 + δ√2)^2 * γ`,  δ ∈ {1, -1}.
  3. `γ = ε * η^3` for a unit coset `ε ∈ {1, 1 + √2, -1 + √2}` and `η ∈ Z[√2]`.
  4. Writing `η = x + y√2` yields one of six explicit cubic Thue equations.
     Every one of them has no integer solution by a congruence modulo 9 or 7.
  5. Consequently the `(b, s) = (1, 7)` branch has no integer solution at all.

  Main theorems:
  - `b1_s7_no_solution`, `b1_s7_no_pos_solution`
  - `ZSqrt2.P_one_sq_dvd_of_mod_three`, `P_neg_one_sq_dvd_of_mod_four`
  - `ZSqrt2.gamma_cube_of_mod_three`, `gamma_cube_of_mod_four`
-/

namespace B1S7Complete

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

/-- The two prime elements `3 + δ√2` over `7`. -/
def P (δ : Int) : ZSqrt2 := ⟨3, δ⟩

@[simp] theorem norm_P_one : norm (P 1) = 7 := by decide
@[simp] theorem natNorm_P_one : natNorm (P 1) = 7 := by decide
@[simp] theorem norm_P_neg_one : norm (P (-1)) = 7 := by decide
@[simp] theorem natNorm_P_neg_one : natNorm (P (-1)) = 7 := by decide

theorem P_one_mul_P_neg_one : P 1 * P (-1) = ofInt 7 := by decide
theorem P_neg_one_mul_P_one : P (-1) * P 1 = ofInt 7 := by decide

theorem P_sub_P_neg_one : P 1 - P (-1) = (⟨0, 2⟩ : ZSqrt2) := by decide

/-- The two prime elements over `7` are coprime. -/
theorem coprime_P_one_P_neg_one : Coprime (P 1) (P (-1)) := by
  intro d hd1 hd2
  have hdiff : Dvd d (⟨0, 2⟩ : ZSqrt2) := by
    rw [← P_sub_P_neg_one]
    exact dvd_sub hd1 hd2
  have h8 : natNorm d ∣ 8 := by
    have := natNorm_dvd_of_dvd hdiff
    have hnd : natNorm (⟨0, 2⟩ : ZSqrt2) = 8 := by decide
    rwa [hnd] at this
  have h7 : natNorm d ∣ 7 := by
    have := natNorm_dvd_of_dvd hd1
    rwa [natNorm_P_one] at this
  have hg : natNorm d ∣ Nat.gcd 7 8 := Nat.dvd_gcd h7 h8
  have hg1 : Nat.gcd 7 8 = 1 := by decide
  rw [hg1] at hg
  exact (isUnit_iff_natNorm_eq_one d).mpr (Nat.dvd_one.mp hg)

/-- `7` is prime in `Int`. -/
theorem seven_dvd_mul_int {x y : Int} (h : (7 : Int) ∣ x * y) : (7 : Int) ∣ x ∨ (7 : Int) ∣ y :=
  prime_dvd_mul_int isPrime7 h

/-- If `7` divides the norm of `q ∈ Z[√2]`, then one of the two primes over `7`
    divides `q`. This is an explicit mod-7 computation. -/
theorem P_dvd_or_P_neg_dvd_of_norm_dvd_seven (q : ZSqrt2)
    (h7 : (7 : Int) ∣ norm q) : Dvd (P 1) q ∨ Dvd (P (-1)) q := by
  rcases q with ⟨u, v⟩
  unfold norm at h7
  have hprod : (7 : Int) ∣ (u - 3 * v) * (u + 3 * v) := by
    have he : (u - 3 * v) * (u + 3 * v) = (u * u - 2 * v * v) - 7 * (v * v) := by grind
    rw [he]
    exact Int.dvd_sub h7 (Int.dvd_mul_right 7 (v * v))
  rcases seven_dvd_mul_int hprod with h | h
  · rcases h with ⟨k, hk⟩
    refine Or.inl ⟨⟨v + 3 * k, -k⟩, ?_⟩
    unfold P
    zs2_ring
  · rcases h with ⟨k, hk⟩
    refine Or.inr ⟨⟨3 * k - v, k⟩, ?_⟩
    unfold P
    zs2_ring

/-- No integer `t` makes `7` divide `t + √2` (coefficient `1` obstructs it). -/
theorem not_seven_dvd_t_sqrt2 (t : Int) : ¬ Dvd (ofInt 7) (⟨t, 1⟩ : ZSqrt2) := by
  intro h
  rcases h with ⟨w, hw⟩
  have h := congrArg im hw
  have him2 : (1 : Int) = (mul (ofInt 7) w).im := h
  simp only [ofInt, mul] at him2
  have him3 : (1 : Int) = 7 * w.im + 0 * w.re := him2
  rw [Int.zero_mul, Int.add_zero] at him3
  omega

/-- If both primes over `7` divide `x`, then `7` itself divides `x`. -/
theorem dvd_ofInt_seven_of_dvd_P_both {x : ZSqrt2}
    (h1 : Dvd (P 1) x) (h2 : Dvd (P (-1)) x) : Dvd (ofInt 7) x := by
  rcases h2 with ⟨w, hw⟩
  have h1w : Dvd (P 1) w := by
    have h1' : Dvd (P 1) (P (-1) * w) := by
      rw [← hw]
      exact h1
    exact zsqrt2_euclid_lemma coprime_P_one_P_neg_one h1'
  rcases h1w with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  rw [hw, hv]
  rw [← mul_assoc, P_neg_one_mul_P_one]


/-! ### 3. Parity, nonzero `a`, and `t` modulo `7` -/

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

/-- Any solution of `t^2 - 2 = 49 a^3` has `t` odd. -/
theorem b1s7_t_odd {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3) : t % 2 = 1 := by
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
    have hR : (49 * a ^ 3) % 4 = 2 := by rw [← heq]; exact hL
    have hRred : (49 * a ^ 3) % 4 = (a % 4) ^ 3 % 4 := by
      rw [Int.mul_emod, pow_emod_int a 3 4, show (49 : Int) % 4 = 1 by decide,
        Int.one_mul, Int.emod_emod]
    rw [hRred] at hR
    have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases ha with h0 | h1 | h2 | h3
    · rw [h0] at hR; exact absurd hR (by decide)
    · rw [h1] at hR; exact absurd hR (by decide)
    · rw [h2] at hR; exact absurd hR (by decide)
    · rw [h3] at hR; exact absurd hR (by decide)
  · exact ht

/-- Any solution of `t^2 - 2 = 49 a^3` has `a ≠ 0`. -/
theorem b1s7_a_ne_zero {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3) : a ≠ 0 := by
  intro ha
  have ht2 : t ^ 2 = 2 := by
    rw [ha] at heq
    simp at heq
    omega
  exact sq_ne_two t ht2

/-- Any solution of `t^2 - 2 = 49 a^3` has `t ≡ 3` or `4` modulo `7`. -/
theorem b1s7_t_mod7 {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3) :
    t % 7 = 3 ∨ t % 7 = 4 := by
  have h7 : (7 : Int) ∣ t ^ 2 - 2 := by
    rw [heq]
    refine ⟨7 * a ^ 3, ?_⟩
    grind
  have h0 : (t ^ 2 - 2) % 7 = 0 := Int.emod_eq_zero_of_dvd h7
  have hred : (t ^ 2 - 2) % 7 = ((t % 7) ^ 2 - 2) % 7 := by
    rw [Int.sub_emod, Int.sub_emod, pow_emod_int t 2 7, Int.emod_emod, Int.emod_emod, ← Int.sub_emod]
  rw [hred] at h0
  have ht : t % 7 = 0 ∨ t % 7 = 1 ∨ t % 7 = 2 ∨ t % 7 = 3 ∨ t % 7 = 4 ∨
      t % 7 = 5 ∨ t % 7 = 6 := by omega
  rcases ht with h | h | h | h | h | h | h
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · left; exact h
  · right; exact h
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)

/-! ### 4. Which prime over `7` divides `t ± √2` -/

theorem P_one_dvd_add_of_mod_three {t : Int} (ht : t % 7 = 3) :
    Dvd (P 1) (⟨t, 1⟩ : ZSqrt2) := by
  let k := t / 7
  have htk : t = 7 * k + 3 := by
    have := Int.emod_add_mul_ediv t 7
    rw [ht] at this
    omega
  refine ⟨⟨3 * k + 1, -k⟩, ?_⟩
  unfold P
  zs2_ring

theorem P_neg_one_dvd_sub_of_mod_three {t : Int} (ht : t % 7 = 3) :
    Dvd (P (-1)) (⟨t, -1⟩ : ZSqrt2) := by
  let k := t / 7
  have htk : t = 7 * k + 3 := by
    have := Int.emod_add_mul_ediv t 7
    rw [ht] at this
    omega
  refine ⟨⟨3 * k + 1, k⟩, ?_⟩
  unfold P
  zs2_ring

theorem P_neg_one_dvd_add_of_mod_four {t : Int} (ht : t % 7 = 4) :
    Dvd (P (-1)) (⟨t, 1⟩ : ZSqrt2) := by
  let k := t / 7
  have htk : t = 7 * k + 4 := by
    have := Int.emod_add_mul_ediv t 7
    rw [ht] at this
    omega
  refine ⟨⟨3 * k + 2, k + 1⟩, ?_⟩
  unfold P
  zs2_ring

theorem P_one_dvd_sub_of_mod_four {t : Int} (ht : t % 7 = 4) :
    Dvd (P 1) (⟨t, -1⟩ : ZSqrt2) := by
  let k := t / 7
  have htk : t = 7 * k + 4 := by
    have := Int.emod_add_mul_ediv t 7
    rw [ht] at this
    omega
  refine ⟨⟨3 * k + 2, -(k + 1)⟩, ?_⟩
  unfold P
  zs2_ring

/-! ### 5. The square of the prime over `7` divides `t + √2` -/

/-- For `t ≡ 3 (mod 7)`, `(3 + √2)^2` divides `t + √2`. -/
theorem P_one_sq_dvd_of_mod_three {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3)
    (ht7 : t % 7 = 3) :
    ∃ γ : ZSqrt2, (⟨t, 1⟩ : ZSqrt2) = (P 1) ^ 2 * γ := by
  obtain ⟨q, hq⟩ := P_one_dvd_add_of_mod_three ht7
  have hnorm : norm q = 7 * a ^ 3 := by
    have hn := congrArg norm hq
    have hL : norm (⟨t, 1⟩ : ZSqrt2) = t ^ 2 - 2 := by
      simp [norm, Int.pow_succ, Int.pow_zero]
    have hR : norm (P 1 * q) = 7 * norm q := by rw [norm_mul, norm_P_one]
    rw [hL, heq, hR] at hn
    omega
  have h7dvd : (7 : Int) ∣ norm q := ⟨a ^ 3, hnorm⟩
  rcases P_dvd_or_P_neg_dvd_of_norm_dvd_seven q h7dvd with hq1 | hq2
  · rcases hq1 with ⟨γ, hγ⟩
    refine ⟨γ, ?_⟩
    rw [hq, hγ, ← mul_assoc, ← pow_two]
  · exfalso
    rcases hq2 with ⟨w, hw⟩
    have h7x : Dvd (ofInt 7) (⟨t, 1⟩ : ZSqrt2) := by
      refine ⟨w, ?_⟩
      rw [hq, hw, ← mul_assoc, P_one_mul_P_neg_one]
    exact not_seven_dvd_t_sqrt2 t h7x

/-- For `t ≡ 4 (mod 7)`, `(3 - √2)^2` divides `t + √2`. -/
theorem P_neg_one_sq_dvd_of_mod_four {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3)
    (ht7 : t % 7 = 4) :
    ∃ γ : ZSqrt2, (⟨t, 1⟩ : ZSqrt2) = (P (-1)) ^ 2 * γ := by
  obtain ⟨q, hq⟩ := P_neg_one_dvd_add_of_mod_four ht7
  have hnorm : norm q = 7 * a ^ 3 := by
    have hn := congrArg norm hq
    have hL : norm (⟨t, 1⟩ : ZSqrt2) = t ^ 2 - 2 := by
      simp [norm, Int.pow_succ, Int.pow_zero]
    have hR : norm (P (-1) * q) = 7 * norm q := by rw [norm_mul, norm_P_neg_one]
    rw [hL, heq, hR] at hn
    omega
  have h7dvd : (7 : Int) ∣ norm q := ⟨a ^ 3, hnorm⟩
  rcases P_dvd_or_P_neg_dvd_of_norm_dvd_seven q h7dvd with hq1 | hq2
  · exfalso
    rcases hq1 with ⟨w, hw⟩
    have h7x : Dvd (ofInt 7) (⟨t, 1⟩ : ZSqrt2) := by
      refine ⟨w, ?_⟩
      rw [hq, hw, ← mul_assoc, P_neg_one_mul_P_one]
    exact not_seven_dvd_t_sqrt2 t h7x
  · rcases hq2 with ⟨γ, hγ⟩
    refine ⟨γ, ?_⟩
    rw [hq, hγ, ← mul_assoc, ← pow_two]


/-! ### 6. Removing the square of the prime over `7`: the residual is a cube -/

theorem P_one_sq_mul_P_neg_one_sq : (P 1) ^ 2 * (P (-1)) ^ 2 = ofInt 49 := by decide

theorem P_one_sq_ne_zero : (P 1) ^ 2 ≠ 0 := by
  intro h
  have hn : natNorm ((P 1) ^ 2) = 49 := by
    rw [pow_two, natNorm_mul, natNorm_P_one]
  have h0 : natNorm ((P 1) ^ 2) = 0 := by rw [h]; rfl
  omega

theorem P_neg_one_sq_ne_zero : (P (-1)) ^ 2 ≠ 0 := by
  intro h
  have hn : natNorm ((P (-1)) ^ 2) = 49 := by
    rw [pow_two, natNorm_mul, natNorm_P_neg_one]
  have h0 : natNorm ((P (-1)) ^ 2) = 0 := by rw [h]; rfl
  omega

/-- For `t ≡ 3 (mod 7)` and `t + √2 = (3 + √2)^2 γ`, the residual `γ` is a unit
    times a cube. -/
theorem gamma_cube_of_mod_three {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3)
    (ht7 : t % 7 = 3) (γ : ZSqrt2)
    (hγ : (⟨t, 1⟩ : ZSqrt2) = (P 1) ^ 2 * γ) :
    ∃ ε η : ZSqrt2, (ε = 1 ∨ ε = eps ∨ ε = epsInv) ∧ γ = ε * η ^ 3 := by
  have ht_odd : t % 2 = 1 := b1s7_t_odd heq
  have ha_ne : a ≠ 0 := b1s7_a_ne_zero heq
  let y0 : ZSqrt2 := ⟨t, -1⟩
  have hP2_dvd : Dvd (P (-1)) y0 := P_neg_one_dvd_sub_of_mod_three ht7
  have hcop_t : Coprime (⟨t, 1⟩ : ZSqrt2) y0 := coprime_t_sqrt2 ht_odd
  have hcop_γ_y0 : Coprime γ y0 := by
    intro d hdγ hdy0
    apply hcop_t d
    · rcases hdγ with ⟨c, hc⟩
      refine ⟨(P 1) ^ 2 * c, ?_⟩
      rw [hγ, hc]
      zs2_ring
    · exact hdy0
  have hcop_γ_P2 : Coprime γ (P (-1)) := by
    intro d hdγ hdP2
    exact hcop_γ_y0 d hdγ (dvd_trans hdP2 hP2_dvd)
  have hcop_γ_y0_comm : Coprime y0 γ := zsqrt2_coprime_comm hcop_γ_y0
  have hcop_γ_P2_comm : Coprime (P (-1)) γ := zsqrt2_coprime_comm hcop_γ_P2
  have hcop_prod0 : Coprime (P (-1) * y0) γ :=
    zsqrt2_coprime_mul_left hcop_γ_P2_comm hcop_γ_y0_comm
  have hcop_prod : Coprime γ (P (-1) * y0) := zsqrt2_coprime_comm hcop_prod0
  have hconj : (⟨t, 1⟩ : ZSqrt2) * y0 = ofInt (49 * a ^ 3) := by
    have hm := mul_conj (⟨t, 1⟩ : ZSqrt2)
    have hnorm : norm (⟨t, 1⟩ : ZSqrt2) = 49 * a ^ 3 := by
      rw [show norm (⟨t, 1⟩ : ZSqrt2) = t ^ 2 - 2 by simp [norm, Int.pow_succ, Int.pow_zero]]
      exact heq
    rw [hnorm] at hm
    simpa [conj, y0] using hm
  have hprod : (P 1) ^ 2 * (γ * y0) = (P 1) ^ 2 * ((P (-1)) ^ 2 * ofInt (a ^ 3)) := by
    rw [← mul_assoc, ← hγ, hconj, ← ofInt_mul, ← mul_assoc, P_one_sq_mul_P_neg_one_sq]
  have hγy : γ * y0 = (P (-1)) ^ 2 * ofInt (a ^ 3) :=
    mul_left_cancel P_one_sq_ne_zero hprod
  let z : ZSqrt2 := P (-1) * ofInt a
  have hz_ne : z ≠ 0 := by
    intro hz
    have hzero := (mul_eq_zero_iff (P (-1)) (ofInt a)).mp hz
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
  have hcube : γ * (P (-1) * y0) = (1 : ZSqrt2) * z ^ 3 := by
    have hmain : γ * (P (-1) * y0) = (P (-1) * ofInt a) ^ 3 := by
      calc γ * (P (-1) * y0) = (γ * y0) * P (-1) := by zs2_ring
        _ = ((P (-1)) ^ 2 * ofInt (a ^ 3)) * P (-1) := by rw [hγy]
        _ = ((P (-1)) ^ 2 * (ofInt a) ^ 3) * P (-1) := by rw [ofInt_pow]
        _ = (P (-1)) ^ 3 * (ofInt a) ^ 3 := by
          rw [show (P (-1)) ^ 2 = P (-1) * P (-1) from pow_two _,
            show (P (-1)) ^ 3 = P (-1) * P (-1) * P (-1) from pow_three _]
          calc ((P (-1) * P (-1)) * (ofInt a) ^ 3) * P (-1)
              = (P (-1) * P (-1)) * ((ofInt a) ^ 3 * P (-1)) := mul_assoc _ _ _
            _ = (P (-1) * P (-1)) * (P (-1) * (ofInt a) ^ 3) := by
                rw [mul_comm ((ofInt a) ^ 3) (P (-1))]
            _ = ((P (-1) * P (-1)) * P (-1)) * (ofInt a) ^ 3 := by rw [← mul_assoc]
        _ = (P (-1) * ofInt a) ^ 3 := by rw [mul_pow]
    rw [one_mul]
    exact hmain
  have h1u : IsUnit (1 : ZSqrt2) := ⟨1, one_mul 1⟩
  rcases zsqrt2_coprime_mul_eq_pow 2 (natNorm z) γ (P (-1) * y0) 1 z
      rfl hz_pos h1u hcop_prod hcube with ⟨u1, w, hu1, hγu⟩
  rcases zsqrt2_unit_mod_cubes u1 hu1 with ⟨ε, c, hε, hu1eq⟩
  refine ⟨ε, c * w, hε, ?_⟩
  rw [hγu, hu1eq, mul_pow]
  zs2_ring

/-- For `t ≡ 4 (mod 7)` and `t + √2 = (3 - √2)^2 γ`, the residual `γ` is a unit
    times a cube. -/
theorem gamma_cube_of_mod_four {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3)
    (ht7 : t % 7 = 4) (γ : ZSqrt2)
    (hγ : (⟨t, 1⟩ : ZSqrt2) = (P (-1)) ^ 2 * γ) :
    ∃ ε η : ZSqrt2, (ε = 1 ∨ ε = eps ∨ ε = epsInv) ∧ γ = ε * η ^ 3 := by
  have ht_odd : t % 2 = 1 := b1s7_t_odd heq
  have ha_ne : a ≠ 0 := b1s7_a_ne_zero heq
  let y0 : ZSqrt2 := ⟨t, -1⟩
  have hP1_dvd : Dvd (P 1) y0 := P_one_dvd_sub_of_mod_four ht7
  have hcop_t : Coprime (⟨t, 1⟩ : ZSqrt2) y0 := coprime_t_sqrt2 ht_odd
  have hcop_γ_y0 : Coprime γ y0 := by
    intro d hdγ hdy0
    apply hcop_t d
    · rcases hdγ with ⟨c, hc⟩
      refine ⟨(P (-1)) ^ 2 * c, ?_⟩
      rw [hγ, hc]
      zs2_ring
    · exact hdy0
  have hcop_γ_P1 : Coprime γ (P 1) := by
    intro d hdγ hdP1
    exact hcop_γ_y0 d hdγ (dvd_trans hdP1 hP1_dvd)
  have hcop_γ_y0_comm : Coprime y0 γ := zsqrt2_coprime_comm hcop_γ_y0
  have hcop_γ_P1_comm : Coprime (P 1) γ := zsqrt2_coprime_comm hcop_γ_P1
  have hcop_prod0 : Coprime (P 1 * y0) γ :=
    zsqrt2_coprime_mul_left hcop_γ_P1_comm hcop_γ_y0_comm
  have hcop_prod : Coprime γ (P 1 * y0) := zsqrt2_coprime_comm hcop_prod0
  have hconj : (⟨t, 1⟩ : ZSqrt2) * y0 = ofInt (49 * a ^ 3) := by
    have hm := mul_conj (⟨t, 1⟩ : ZSqrt2)
    have hnorm : norm (⟨t, 1⟩ : ZSqrt2) = 49 * a ^ 3 := by
      rw [show norm (⟨t, 1⟩ : ZSqrt2) = t ^ 2 - 2 by simp [norm, Int.pow_succ, Int.pow_zero]]
      exact heq
    rw [hnorm] at hm
    simpa [conj, y0] using hm
  have hprod : (P (-1)) ^ 2 * (γ * y0) =
      (P (-1)) ^ 2 * ((P 1) ^ 2 * ofInt (a ^ 3)) := by
    rw [← mul_assoc, ← hγ, hconj, ← ofInt_mul, ← mul_assoc]
    rw [show (P (-1)) ^ 2 * (P 1) ^ 2 = ofInt 49 by decide]
  have hγy : γ * y0 = (P 1) ^ 2 * ofInt (a ^ 3) :=
    mul_left_cancel P_neg_one_sq_ne_zero hprod
  let z : ZSqrt2 := P 1 * ofInt a
  have hz_ne : z ≠ 0 := by
    intro hz
    have hzero := (mul_eq_zero_iff (P 1) (ofInt a)).mp hz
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
  have hcube : γ * (P 1 * y0) = (1 : ZSqrt2) * z ^ 3 := by
    have hmain : γ * (P 1 * y0) = (P 1 * ofInt a) ^ 3 := by
      calc γ * (P 1 * y0) = (γ * y0) * P 1 := by zs2_ring
        _ = ((P 1) ^ 2 * ofInt (a ^ 3)) * P 1 := by rw [hγy]
        _ = ((P 1) ^ 2 * (ofInt a) ^ 3) * P 1 := by rw [ofInt_pow]
        _ = (P 1) ^ 3 * (ofInt a) ^ 3 := by
          rw [show (P 1) ^ 2 = P 1 * P 1 from pow_two _,
            show (P 1) ^ 3 = P 1 * P 1 * P 1 from pow_three _]
          calc ((P 1 * P 1) * (ofInt a) ^ 3) * P 1
              = (P 1 * P 1) * ((ofInt a) ^ 3 * P 1) := mul_assoc _ _ _
            _ = (P 1 * P 1) * (P 1 * (ofInt a) ^ 3) := by
                rw [mul_comm ((ofInt a) ^ 3) (P 1)]
            _ = ((P 1 * P 1) * P 1) * (ofInt a) ^ 3 := by rw [← mul_assoc]
        _ = (P 1 * ofInt a) ^ 3 := by rw [mul_pow]
    rw [one_mul]
    exact hmain
  have h1u : IsUnit (1 : ZSqrt2) := ⟨1, one_mul 1⟩
  rcases zsqrt2_coprime_mul_eq_pow 2 (natNorm z) γ (P 1 * y0) 1 z
      rfl hz_pos h1u hcop_prod hcube with ⟨u1, w, hu1, hγu⟩
  rcases zsqrt2_unit_mod_cubes u1 hu1 with ⟨ε, c, hε, hu1eq⟩
  refine ⟨ε, c * w, hε, ?_⟩
  rw [hγu, hu1eq, mul_pow]
  zs2_ring



/-! ### 7. Expanding the cube: six cubic Thue forms -/

def formA (x y : Int) : Int := 6 * x ^ 3 + 33 * x ^ 2 * y + 36 * x * y ^ 2 + 22 * y ^ 3
def formB (x y : Int) : Int := 17 * x ^ 3 + 69 * x ^ 2 * y + 102 * x * y ^ 2 + 46 * y ^ 3
def formC (x y : Int) : Int := 5 * x ^ 3 + 3 * x ^ 2 * y + 30 * x * y ^ 2 + 2 * y ^ 3

theorem cube_coords (x y : Int) :
    (⟨x, y⟩ : ZSqrt2) ^ 3 = ⟨x ^ 3 + 6 * x * y ^ 2, 3 * x ^ 2 * y + 2 * y ^ 3⟩ := by
  rw [pow_three]
  ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul] <;> grind

theorem P_one_sq : (P 1) ^ 2 = (⟨11, 6⟩ : ZSqrt2) := by decide
theorem P_neg_one_sq : (P (-1)) ^ 2 = (⟨11, -6⟩ : ZSqrt2) := by decide

theorem im_P1_sq_eps1 (x y : Int) :
    ((P 1) ^ 2 * (1 : ZSqrt2) * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formA x y := by
  rw [P_one_sq, cube_coords, mul_one]
  unfold formA
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_P1_sq_eps (x y : Int) :
    ((P 1) ^ 2 * eps * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formB x y := by
  rw [P_one_sq, cube_coords]
  unfold eps formB
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_P1_sq_epsInv (x y : Int) :
    ((P 1) ^ 2 * epsInv * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formC x y := by
  rw [P_one_sq, cube_coords]
  unfold epsInv formC
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_Pm1_sq_eps1 (x y : Int) :
    ((P (-1)) ^ 2 * (1 : ZSqrt2) * (⟨x, y⟩ : ZSqrt2) ^ 3).im = -(formA x (-y)) := by
  rw [P_neg_one_sq, cube_coords, mul_one]
  unfold formA
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_Pm1_sq_eps (x y : Int) :
    ((P (-1)) ^ 2 * eps * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formC x (-y) := by
  rw [P_neg_one_sq, cube_coords]
  unfold eps formC
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_Pm1_sq_epsInv (x y : Int) :
    ((P (-1)) ^ 2 * epsInv * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formB x (-y) := by
  rw [P_neg_one_sq, cube_coords]
  unfold epsInv formB
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind


/-! ### 8. Local obstructions on the six cubic Thue forms -/

/-- `formA x y` is never `1` or `-1` modulo `9`. -/
theorem formA_mod9_ne (x y : Int) : formA x y % 9 ≠ 1 ∧ formA x y % 9 ≠ 8 := by
  have hred : formA x y % 9 = formA (x % 9) (y % 9) % 9 := by
    unfold formA
    simp only [Int.pow_succ, Int.pow_zero, Int.mul_emod, Int.add_emod, Int.emod_emod]
  rw [hred]
  have hxr : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨
      x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  have hyr : y % 9 = 0 ∨ y % 9 = 1 ∨ y % 9 = 2 ∨ y % 9 = 3 ∨ y % 9 = 4 ∨
      y % 9 = 5 ∨ y % 9 = 6 ∨ y % 9 = 7 ∨ y % 9 = 8 := by omega
  rcases hxr with hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
    rw [hx] <;>
    rcases hyr with hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
    rw [hy] <;> decide

/-- `formB x y` is never `1` modulo `7`. -/
theorem formB_mod7_ne (x y : Int) : formB x y % 7 ≠ 1 := by
  have hred : formB x y % 7 = formB (x % 7) (y % 7) % 7 := by
    unfold formB
    simp only [Int.pow_succ, Int.pow_zero, Int.mul_emod, Int.add_emod, Int.emod_emod]
  rw [hred]
  have hxr : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨
      x % 7 = 5 ∨ x % 7 = 6 := by omega
  have hyr : y % 7 = 0 ∨ y % 7 = 1 ∨ y % 7 = 2 ∨ y % 7 = 3 ∨ y % 7 = 4 ∨
      y % 7 = 5 ∨ y % 7 = 6 := by omega
  rcases hxr with hx | hx | hx | hx | hx | hx | hx <;>
    rw [hx] <;>
    rcases hyr with hy | hy | hy | hy | hy | hy | hy <;>
    rw [hy] <;> decide

/-- `formC x y` is never `1` modulo `7`. -/
theorem formC_mod7_ne (x y : Int) : formC x y % 7 ≠ 1 := by
  have hred : formC x y % 7 = formC (x % 7) (y % 7) % 7 := by
    unfold formC
    simp only [Int.pow_succ, Int.pow_zero, Int.mul_emod, Int.add_emod, Int.emod_emod]
  rw [hred]
  have hxr : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨
      x % 7 = 5 ∨ x % 7 = 6 := by omega
  have hyr : y % 7 = 0 ∨ y % 7 = 1 ∨ y % 7 = 2 ∨ y % 7 = 3 ∨ y % 7 = 4 ∨
      y % 7 = 5 ∨ y % 7 = 6 := by omega
  rcases hxr with hx | hx | hx | hx | hx | hx | hx <;>
    rw [hx] <;>
    rcases hyr with hy | hy | hy | hy | hy | hy | hy <;>
    rw [hy] <;> decide

/-! ### 9. Complete solution of the `(b, s) = (1, 7)` branch -/

/-- **Main Theorem (Entry 043)**: the equation `t^2 - 2 = 49 a^3` has no integer solution
    `(a, t)` whatsoever. In particular the `(b, s) = (1, 7)` branch of the Erdős 364
    endpoint equation is empty. -/
theorem b1_s7_no_solution (a t : Int) : t ^ 2 - 2 ≠ 49 * a ^ 3 := by
  intro heq
  have ht7 := b1s7_t_mod7 heq
  rcases ht7 with ht7 | ht7
  · obtain ⟨γ, hγ⟩ := P_one_sq_dvd_of_mod_three heq ht7
    obtain ⟨ε, η, hε, hγε⟩ := gamma_cube_of_mod_three heq ht7 γ hγ
    rcases η with ⟨x, y⟩
    have hEq : (⟨t, 1⟩ : ZSqrt2) = (P 1) ^ 2 * ε * (⟨x, y⟩ : ZSqrt2) ^ 3 := by
      rw [hγ, hγε, ← mul_assoc]
    have him : ((P 1) ^ 2 * ε * (⟨x, y⟩ : ZSqrt2) ^ 3).im = 1 := by
      rw [← hEq]
    rcases hε with hε | hε | hε
    · rw [hε] at him
      have hA : formA x y = 1 := by
        rw [← im_P1_sq_eps1 x y]
        exact him
      have hmod : formA x y % 9 = 1 := by rw [hA]; decide
      exact (formA_mod9_ne x y).1 hmod
    · rw [hε] at him
      have hB : formB x y = 1 := by
        rw [← im_P1_sq_eps x y]
        exact him
      have hmod : formB x y % 7 = 1 := by rw [hB]; decide
      exact formB_mod7_ne x y hmod
    · rw [hε] at him
      have hC : formC x y = 1 := by
        rw [← im_P1_sq_epsInv x y]
        exact him
      have hmod : formC x y % 7 = 1 := by rw [hC]; decide
      exact formC_mod7_ne x y hmod
  · obtain ⟨γ, hγ⟩ := P_neg_one_sq_dvd_of_mod_four heq ht7
    obtain ⟨ε, η, hε, hγε⟩ := gamma_cube_of_mod_four heq ht7 γ hγ
    rcases η with ⟨x, y⟩
    have hEq : (⟨t, 1⟩ : ZSqrt2) = (P (-1)) ^ 2 * ε * (⟨x, y⟩ : ZSqrt2) ^ 3 := by
      rw [hγ, hγε, ← mul_assoc]
    have him : ((P (-1)) ^ 2 * ε * (⟨x, y⟩ : ZSqrt2) ^ 3).im = 1 := by
      rw [← hEq]
    rcases hε with hε | hε | hε
    · rw [hε] at him
      have hA : -(formA x (-y)) = 1 := by
        rw [← im_Pm1_sq_eps1 x y]
        exact him
      have hA' : formA x (-y) = -1 := by omega
      have hmod : formA x (-y) % 9 = 8 := by rw [hA']; decide
      exact (formA_mod9_ne x (-y)).2 hmod
    · rw [hε] at him
      have hC : formC x (-y) = 1 := by
        rw [← im_Pm1_sq_eps x y]
        exact him
      have hmod : formC x (-y) % 7 = 1 := by rw [hC]; decide
      exact formC_mod7_ne x (-y) hmod
    · rw [hε] at him
      have hB : formB x (-y) = 1 := by
        rw [← im_Pm1_sq_epsInv x y]
        exact him
      have hmod : formB x (-y) % 7 = 1 := by rw [hB]; decide
      exact formB_mod7_ne x (-y) hmod

end ZSqrt2

/-- Root-level alias of the main theorem: `t^2 - 2 = 49 a^3` has no integer solution. -/
theorem b1_s7_no_solution (a t : Int) : t ^ 2 - 2 ≠ 49 * a ^ 3 :=
  ZSqrt2.b1_s7_no_solution a t

/-- No positive `a` and integer `t` satisfy `t^2 = 49 a^3 + 2`. -/
theorem b1_s7_no_pos_solution {a t : Int} (_ha : 0 < a) : t ^ 2 ≠ 49 * a ^ 3 + 2 := by
  intro h
  exact ZSqrt2.b1_s7_no_solution a t (by omega)

#print axioms B1S7Complete.b1_s7_no_solution
#print axioms B1S7Complete.ZSqrt2.b1_s7_no_solution
#print axioms B1S7Complete.b1_s7_no_pos_solution
#print axioms B1S7Complete.ZSqrt2.b1s7_t_odd
#print axioms B1S7Complete.ZSqrt2.b1s7_a_ne_zero
#print axioms B1S7Complete.ZSqrt2.b1s7_t_mod7
#print axioms B1S7Complete.ZSqrt2.P_one_sq_dvd_of_mod_three
#print axioms B1S7Complete.ZSqrt2.P_neg_one_sq_dvd_of_mod_four
#print axioms B1S7Complete.ZSqrt2.gamma_cube_of_mod_three
#print axioms B1S7Complete.ZSqrt2.gamma_cube_of_mod_four
#print axioms B1S7Complete.ZSqrt2.formA_mod9_ne
#print axioms B1S7Complete.ZSqrt2.formB_mod7_ne
#print axioms B1S7Complete.ZSqrt2.formC_mod7_ne

end B1S7Complete
