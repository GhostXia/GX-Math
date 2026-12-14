/-
  Entry 026: Euclidean Domain & Unconditional Z[sqrt(2)] Factorization for the b = 1 Branch
  Zero-dependency pure Lean 4 (no Mathlib, no sorry, standard axioms only).

  Closes the factorization gap in Entries 019–021: previously, `SquareUpperSplit.lean`,
  `ZSqrt2Coupling.lean`, and `ZSqrt2UnifiedMod8.lean` assumed the existence of
  `α, β ∈ Z[√2]` with `t + √2 = α^3 * β^2`. Here we prove from Lean 4 Core alone that
  `Z[√2]` is a norm-Euclidean domain, derive Bézout's identity and unique prime-power
  splitting for coprime factors, and absorb any unit `u` via the one-line identity
  `u = u^3 * (u⁻¹)^2`, yielding the completely unconditional theorem:

    `t % 2 = 1 → a ≠ 0 → s ≠ 0 → t^2 = a^3 * s^2 + 2 → ∃ α β : ZSqrt2, ⟨t, 1⟩ = α^3 * β^2`

  Combined with the unified mod-8 dichotomy law (Entry 021), this gives an unconditional
  end-to-end derivation from `t^2 = a^3 * s^2 + 2` directly to the mod-8 lock on `t` and `α`.

  Main theorems:
  1. `zsqrt2_euclid_div`: Norm-Euclidean division in `Z[√2]`.
  2. `zsqrt2_bezout` & `zsqrt2_coprime_bezout`: Bézout's identity in `Z[√2]`.
  3. `zsqrt2_irred_dvd_mul`: Every irreducible in `Z[√2]` is prime.
  4. `zsqrt2_coprime_mul_eq_cube_sq`: Coprime factorization of `u * A^3 * B^2`.
  5. `zsqrt2_b1_unconditional_factorization`: Unconditional `⟨t, 1⟩ = α^3 * β^2`
       from `t^2 = a^3 * s^2 + 2` (`t` odd, `a, s ≠ 0`).
  6. `zsqrt2_b1_unconditional_mod8`: Unconditional mod-8 dichotomy directly from
       `t^2 = a^3 * s^2 + 2`.
-/

namespace ZSqrt2UFD

/-! ### 1. The Ring `Z[√2]` and Its Norm -/

structure ZSqrt2 where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace ZSqrt2

def zero : ZSqrt2 := ⟨0, 0⟩
def one : ZSqrt2 := ⟨1, 0⟩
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

@[ext] theorem ext {x y : ZSqrt2} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

theorem mul_comm (x y : ZSqrt2) : x * y = y * x := by
  ext <;> show _ = _ <;> simp only [HMul.hMul, Mul.mul, mul] <;> grind

theorem mul_assoc (x y z : ZSqrt2) : (x * y) * z = x * (y * z) := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul] <;> grind

theorem one_mul (x : ZSqrt2) : (1 : ZSqrt2) * x = x := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, OfNat.ofNat, One.one, one] <;> grind

theorem mul_one (x : ZSqrt2) : x * (1 : ZSqrt2) = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : ZSqrt2) : (0 : ZSqrt2) * x = 0 := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, OfNat.ofNat, Zero.zero, zero] <;> grind

theorem mul_zero (x : ZSqrt2) : x * (0 : ZSqrt2) = 0 := by
  rw [mul_comm, zero_mul]

theorem mul_add (x y z : ZSqrt2) : x * (y + z) = x * y + x * z := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add, add] <;> grind

theorem add_mul (x y z : ZSqrt2) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem mul_sub (x y z : ZSqrt2) : x * (y - z) = x * y - x * z := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, HSub.hSub, Sub.sub, sub] <;> grind

theorem sub_mul (x y z : ZSqrt2) : (x - y) * z = x * z - y * z := by
  rw [mul_comm, mul_sub, mul_comm z x, mul_comm z y]

theorem add_comm (x y : ZSqrt2) : x + y = y + x := by
  ext <;> simp only [HAdd.hAdd, Add.add, add] <;> grind

theorem add_assoc (x y z : ZSqrt2) : (x + y) + z = x + (y + z) := by
  ext <;> simp only [HAdd.hAdd, Add.add, add] <;> grind

theorem sub_add_cancel (x y : ZSqrt2) : (x - y) + y = x := by
  ext <;> simp only [HAdd.hAdd, Add.add, add, HSub.hSub, Sub.sub, sub] <;> grind

theorem ofInt_mul (a b : Int) : ofInt a * ofInt b = ofInt (a * b) := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, ofInt] <;> grind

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
  | 0 => by simp [pow_zero, one_mul]
  | n + 1 => by
    rw [pow_succ, mul_pow x y n, pow_succ, pow_succ]
    rw [mul_assoc (x ^ n) (y ^ n) (x * y), ← mul_assoc (y ^ n) x y]
    rw [mul_comm (y ^ n) x, mul_assoc x (y ^ n) y, ← mul_assoc (x ^ n) x (y ^ n * y)]

theorem norm_mul (x y : ZSqrt2) : norm (x * y) = norm x * norm y := by
  simp only [norm, HMul.hMul, Mul.mul, mul]
  grind

theorem natNorm_mul (x y : ZSqrt2) : natNorm (x * y) = natNorm x * natNorm y := by
  simp only [natNorm, norm_mul, Int.natAbs_mul]

theorem natNorm_one : natNorm 1 = 1 := rfl
theorem natNorm_zero : natNorm 0 = 0 := rfl

theorem mul_conj (x : ZSqrt2) : x * conj x = ofInt (norm x) := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, conj, ofInt, norm] <;> grind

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
    · -- a ≠ 0, and 2 ∣ a*a → 2 ∣ a → write a = 2 a', then 2 a'^2 = b^2 → 2 ∣ b → smaller |a'|
      have ha_even : a % 2 = 0 := by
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
      have hb_eq : b * b = 2 * a' * a' := by
        rw [ha_eq] at h; grind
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
      have hnew : a' * a' = 2 * b' * b' := by
        rw [hb_eq2] at hb_eq; grind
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
  · intro h; subst h; rfl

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
    ext <;> simp only [HSub.hSub, Sub.sub, sub, OfNat.ofNat, Zero.zero, zero] <;> grind
  rcases (mul_eq_zero_iff a (b - c)).mp h0 with ha0 | hbc
  · exact absurd ha0 ha
  · have : b - c = 0 := hbc
    have h1 : (b - c) + c = 0 + c := by rw [this]
    rw [sub_add_cancel] at h1
    ext <;> have := congrArg re h1 <;> have := congrArg im h1 <;>
      simp only [HAdd.hAdd, Add.add, add, OfNat.ofNat, Zero.zero, zero] at * <;> grind

/-! ### 2. Divisibility, Units, and Norm-Euclidean Division -/

def Dvd (a b : ZSqrt2) : Prop := ∃ c : ZSqrt2, b = a * c
def IsUnit (u : ZSqrt2) : Prop := ∃ v : ZSqrt2, u * v = 1
def Coprime (a b : ZSqrt2) : Prop := ∀ d : ZSqrt2, Dvd d a → Dvd d b → IsUnit d
def Irred (p : ZSqrt2) : Prop :=
  1 < natNorm p ∧ ∀ d : ZSqrt2, Dvd d p → IsUnit d ∨ Dvd p d

theorem isUnit_iff_natNorm_eq_one (u : ZSqrt2) : IsUnit u ↔ natNorm u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have h : natNorm u * natNorm v = 1 := by rw [← natNorm_mul, hv]; rfl
    exact Nat.eq_one_of_mul_eq_one_right h
  · intro h
    have hnorm : norm u = 1 ∨ norm u = -1 := by
      unfold natNorm at h
      omega
    rcases hnorm with h1 | hm1
    · refine ⟨conj u, ?_⟩
      rw [mul_conj, h1]; rfl
    · refine ⟨neg (conj u), ?_⟩
      ext <;> simp only [HMul.hMul, Mul.mul, mul, neg, conj, OfNat.ofNat, One.one, one, norm] at hm1 ⊢ <;> grind

theorem isUnit_mul {u v : ZSqrt2} (hu : IsUnit u) (hv : IsUnit v) : IsUnit (u * v) := by
  rw [isUnit_iff_natNorm_eq_one] at hu hv ⊢
  rw [natNorm_mul, hu, hv]

theorem dvd_refl (a : ZSqrt2) : Dvd a a := ⟨1, (mul_one a).symm⟩

theorem dvd_trans {a b c : ZSqrt2} (h1 : Dvd a b) (h2 : Dvd b c) : Dvd a c := by
  rcases h1 with ⟨x, rfl⟩
  rcases h2 with ⟨y, rfl⟩
  exact ⟨x * y, mul_assoc a x y⟩

theorem dvd_mul_right (a b : ZSqrt2) : Dvd a (a * b) := ⟨b, rfl⟩
theorem dvd_mul_left (a b : ZSqrt2) : Dvd b (a * b) := ⟨a, mul_comm a b⟩

theorem dvd_add {d a b : ZSqrt2} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a + b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩
  exact ⟨x + y, (mul_add d x y).symm⟩

theorem dvd_sub {d a b : ZSqrt2} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a - b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩
  exact ⟨x - y, (mul_sub d x y).symm⟩

theorem natNorm_dvd_of_dvd {a b : ZSqrt2} (h : Dvd a b) : natNorm a ∣ natNorm b := by
  rcases h with ⟨c, rfl⟩
  exact ⟨natNorm c, natNorm_mul a c⟩

/-- Nearest integer quotient `q` to `n / d` (`d ≠ 0`), satisfying `|2 (n - q d)| ≤ |d|`. -/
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
    -- 2*(n - q*d) = (2*n + d) % (2*d) - d ∈ [-d, d)
    have hdiff : 2 * (n - (2 * n + d) / (2 * d) * d) = (2 * n + d) % (2 * d) - d := by grind
    omega
  · simp only [hpos, ite_false]
    have hneg : 0 < -d := by omega
    have hrem_nn : 0 ≤ (2 * (-n) + (-d)) % (2 * (-d)) := Int.emod_nonneg _ (by omega)
    have hrem_lt : (2 * (-n) + (-d)) % (2 * (-d)) < 2 * (-d) := Int.emod_lt_of_pos _ (by omega)
    have hdiv : (2 * (-n) + (-d)) % (2 * (-d)) + (2 * (-d)) * ((2 * (-n) + (-d)) / (2 * (-d))) =
                2 * (-n) + (-d) :=
      Int.emod_add_mul_ediv (2 * (-n) + (-d)) (2 * (-d))
    have hdiff : 2 * (n - (2 * (-n) + (-d)) / (2 * (-d)) * d) =
                 (-d) - (2 * (-n) + (-d)) % (2 * (-d)) := by grind
    omega

/-- **Norm-Euclidean division in `Z[√2]`**:
    for all `α, β` with `β ≠ 0`, there exist `q, r` with `α = β * q + r` and `natNorm r < natNorm β`. -/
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
  · -- α = β * q + (α - β * q)
    rw [add_comm, sub_add_cancel]
  · -- Show 4 * natNorm (r * conj β) ≤ 2 * (natNorm β)^2 < 4 * (natNorm β)^2
    have hr_conj : r * conj β = ⟨prod.re - q1 * d, prod.im - q2 * d⟩ := by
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
      have hnat : Int.natAbs u * Int.natAbs u ≤ Int.natAbs d * Int.natAbs d :=
        Nat.mul_le_mul hu_le hu_le
      have e1 : u * u = ((Int.natAbs u * Int.natAbs u : Nat) : Int) :=
        (Int.natAbs_mul_self (a := u)).symm
      have e2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) :=
        (Int.natAbs_mul_self (a := d)).symm
      omega
    have hv_sq : v * v ≤ d * d := by
      have hv_le : Int.natAbs v ≤ Int.natAbs d := h2
      have hnat : Int.natAbs v * Int.natAbs v ≤ Int.natAbs d * Int.natAbs d :=
        Nat.mul_le_mul hv_le hv_le
      have e1 : v * v = ((Int.natAbs v * Int.natAbs v : Nat) : Int) :=
        (Int.natAbs_mul_self (a := v)).symm
      have e2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) :=
        (Int.natAbs_mul_self (a := d)).symm
      omega
    have hu_nn : 0 ≤ u * u := by
      have := (Int.natAbs_mul_self (a := u)).symm; omega
    have hv_nn : 0 ≤ v * v := by
      have := (Int.natAbs_mul_self (a := v)).symm; omega
    -- Hence -2 d^2 ≤ 4 * norm (r * conj β) ≤ d^2, so |4 * norm(r * conj β)| ≤ 2 d^2
    have hbound : Int.natAbs (4 * norm (r * conj β)) ≤ 2 * (Int.natAbs d * Int.natAbs d) := by
      have ed2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) :=
        (Int.natAbs_mul_self (a := d)).symm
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
    have hlt2 : natNorm r < Int.natAbs d := Nat.lt_of_mul_lt_mul_right hlt1
    exact hlt2

/-! ### 3. Bézout's Identity, Euclid's Lemma, and Unique Prime Splitting -/

/-- **Bézout's identity in `Z[√2]`**: for any `a, b`, there exist `g, u, v` with
    `g = u * a + v * b`, `g ∣ a`, and `g ∣ b`. -/
theorem zsqrt2_bezout : ∀ (n : Nat) (a b : ZSqrt2), natNorm b = n →
    ∃ g u v : ZSqrt2, g = u * a + v * b ∧ Dvd g a ∧ Dvd g b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hnb
    by_cases hb0 : b = 0
    · subst hb0
      refine ⟨a, 1, 0, ?_, dvd_refl a, ⟨0, (mul_zero a).symm⟩⟩
      rw [one_mul, zero_mul]
      ext <;> simp only [HAdd.hAdd, Add.add, add, OfNat.ofNat, Zero.zero, zero] <;> grind
    · rcases zsqrt2_euclid_div a b hb0 with ⟨q, r, heq, hlt⟩
      rw [hnb] at hlt
      rcases ih (natNorm r) hlt b r rfl with ⟨g, u, v, hguv, hgb, hgr⟩
      refine ⟨g, v, u - v * q, ?_, ?_, hgb⟩
      · have hr_eq : r = a - b * q := by
          rw [heq, add_comm]
          ext <;> simp only [HAdd.hAdd, Add.add, add, HSub.hSub, Sub.sub, sub] <;> grind
        rw [hguv, hr_eq, mul_sub, sub_mul]
        ext <;> simp only [HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add, add, HSub.hSub, Sub.sub, sub] <;> grind
      · -- g ∣ b and g ∣ r → g ∣ b * q + r = a
        rw [heq]
        exact dvd_add (dvd_trans hgb (dvd_mul_right b q)) hgr

theorem zsqrt2_coprime_bezout {a b : ZSqrt2} (hcop : Coprime a b) :
    ∃ u v : ZSqrt2, u * a + v * b = 1 := by
  rcases zsqrt2_bezout (natNorm b) a b rfl with ⟨g, u, v, hguv, hga, hgb⟩
  have hgu : IsUnit g := hcop g hga hgb
  rcases hgu with ⟨w, hw⟩
  refine ⟨w * u, w * v, ?_⟩
  calc (w * u) * a + (w * v) * b
      = w * (u * a) + w * (v * b) := by rw [mul_assoc, mul_assoc]
    _ = w * (u * a + v * b) := (mul_add w _ _).symm
    _ = w * g := by rw [← hguv]
    _ = g * w := mul_comm w g
    _ = 1 := hw

theorem zsqrt2_euclid_lemma {a b c : ZSqrt2} (hcop : Coprime a b) (h : Dvd a (b * c)) :
    Dvd a c := by
  rcases zsqrt2_coprime_bezout hcop with ⟨u, v, huv⟩
  rcases h with ⟨k, hk⟩
  refine ⟨u * c + v * k, ?_⟩
  calc c = 1 * c := (one_mul c).symm
    _ = (u * a + v * b) * c := by rw [huv]
    _ = (u * a) * c + (v * b) * c := add_mul _ _ _
    _ = a * (u * c) + v * (b * c) := by
        rw [mul_comm u a, mul_assoc a u c, mul_assoc v b c]
    _ = a * (u * c) + v * (a * k) := by rw [hk]
    _ = a * (u * c) + a * (v * k) := by rw [← mul_assoc v a k, mul_comm v a, mul_assoc a v k]
    _ = a * (u * c + v * k) := (mul_add a _ _).symm

theorem zsqrt2_coprime_of_irred_not_dvd {p a : ZSqrt2} (hp : Irred p) (hndvd : ¬ Dvd p a) :
    Coprime p a := by
  intro d hdp hda
  rcases hp.2 d hdp with hu | hpd
  · exact hu
  · exact absurd (dvd_trans hpd hda) hndvd

theorem zsqrt2_irred_dvd_mul {p a b : ZSqrt2} (hp : Irred p) (h : Dvd p (a * b)) :
    Dvd p a ∨ Dvd p b := by
  by_cases ha : Dvd p a
  · exact Or.inl ha
  · exact Or.inr (zsqrt2_euclid_lemma (zsqrt2_coprime_of_irred_not_dvd hp ha) h)

theorem zsqrt2_coprime_mul_left {a b c : ZSqrt2} (hab : Coprime a c) (hbc : Coprime b c) :
    Coprime (a * b) c := by
  intro d hdab hdc
  rcases zsqrt2_coprime_bezout hab with ⟨u1, v1, h1⟩
  rcases zsqrt2_coprime_bezout hbc with ⟨u2, v2, h2⟩
  -- 1 = (u1*a + v1*c)*(u2*b + v2*c) = (u1*u2)*(a*b) + (...) * c
  have h12 : (u1 * u2) * (a * b) + (u1 * a * v2 + v1 * u2 * b + v1 * v2 * c) * c = 1 := by
    have hm : (u1 * a + v1 * c) * (u2 * b + v2 * c) = 1 := by rw [h1, h2, one_mul]
    rw [← hm]
    ext <;> simp only [HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add, add] <;> grind
  rcases hdab with ⟨k1, hk1⟩
  rcases hdc with ⟨k2, hk2⟩
  refine ⟨u1 * u2 * k1 + (u1 * a * v2 + v1 * u2 * b + v1 * v2 * c) * k2, ?_⟩
  rw [← h12, hk1, hk2]
  ext <;> simp only [HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add, add] <;> grind

theorem zsqrt2_coprime_pow_left {a c : ZSqrt2} (hac : Coprime a c) :
    ∀ k : Nat, Coprime (a ^ k) c
  | 0 => by
    intro d hd _
    rcases hd with ⟨x, hx⟩
    exact ⟨x, hx.symm⟩
  | k + 1 => by
    rw [pow_succ]
    exact zsqrt2_coprime_mul_left (zsqrt2_coprime_pow_left hac k) hac

theorem zsqrt2_exists_irred_factor : ∀ (n : Nat) (z : ZSqrt2), natNorm z = n → 1 < n →
    ∃ p : ZSqrt2, Irred p ∧ Dvd p z := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hnz hn1
    by_cases hirr : Irred z
    · exact ⟨z, hirr, dvd_refl z⟩
    · unfold Irred at hirr
      have hnot : ¬ ∀ d : ZSqrt2, Dvd d z → IsUnit d ∨ Dvd z d := by
        intro hall; exact hirr ⟨by omega, hall⟩
      have hex : ∃ d : ZSqrt2, Dvd d z ∧ ¬ IsUnit d ∧ ¬ Dvd z d := by
        by_cases h : ∃ d : ZSqrt2, Dvd d z ∧ ¬ IsUnit d ∧ ¬ Dvd z d
        · exact h
        · exfalso
          apply hnot
          intro d hd
          by_cases hu : IsUnit d
          · exact Or.inl hu
          · by_cases hzd : Dvd z d
            · exact Or.inr hzd
            · exact False.elim (h ⟨d, hd, hu, hzd⟩)
      rcases hex with ⟨d, hd, hnu, hnzd⟩
      rcases hd with ⟨c, hzc⟩
      have hnorm_prod : natNorm d * natNorm c = n := by
        rw [← natNorm_mul, ← hzc, hnz]
      have hd_gt1 : 1 < natNorm d := by
        have hd_ne0 : natNorm d ≠ 0 := by
          intro h0; rw [h0, Nat.zero_mul] at hnorm_prod; omega
        have hd_ne1 : natNorm d ≠ 1 := by
          intro h1; exact hnu ((isUnit_iff_natNorm_eq_one d).mpr h1)
        omega
      have hc_gt1 : 1 < natNorm c := by
        have hc_ne0 : natNorm c ≠ 0 := by
          intro h0; rw [h0, Nat.mul_zero] at hnorm_prod; omega
        have hc_ne1 : natNorm c ≠ 1 := by
          intro h1
          have hcu : IsUnit c := (isUnit_iff_natNorm_eq_one c).mpr h1
          rcases hcu with ⟨w, hw⟩
          apply hnzd
          refine ⟨w, ?_⟩
          rw [hzc, mul_assoc, hw, mul_one]
        omega
      have hd_lt : natNorm d < n := by
        have : natNorm d * 2 ≤ natNorm d * natNorm c := Nat.mul_le_mul_left (natNorm d) hc_gt1
        omega
      rcases ih (natNorm d) hd_lt d rfl hd_gt1 with ⟨p, hpi, hpd⟩
      exact ⟨p, hpi, dvd_trans hpd ⟨c, hzc⟩⟩

theorem zsqrt2_coprime_comm {a b : ZSqrt2} (h : Coprime a b) : Coprime b a :=
  fun d hdb hda => h d hda hdb

theorem zsqrt2_coprime_of_dvd_left {a a' b : ZSqrt2} (hd : Dvd a' a) (hcop : Coprime a b) :
    Coprime a' b :=
  fun d hda' hdb => hcop d (dvd_trans hda' hd) hdb

/-- **Coprime `(k + 1)`-th power splitting in `Z[√2]`**:
    if `Coprime x y` and `x * y = u * z^(k + 1)` (`IsUnit u`, `z ≠ 0`), then
    `∃ u1 w, IsUnit u1 ∧ x = u1 * w^(k + 1)`. -/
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

/-- **Coprime cube-times-square splitting in `Z[√2]`**:
    if `Coprime x y` and `x * y = u * A^3 * B^2` (`IsUnit u`, `A ≠ 0`, `B ≠ 0`), then
    `∃ u1 α β, IsUnit u1 ∧ x = u1 * α^3 * β^2`. -/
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

/-- For odd `t`, `t + √2` and `t - √2` are coprime in `Z[√2]`. -/
theorem coprime_t_add_sub_sqrt2 {t : Int} (ht : t % 2 = 1) :
    Coprime ⟨t, 1⟩ ⟨t, -1⟩ := by
  intro d hd1 hd2
  -- d ∣ (t + √2) - (t - √2) = 2 √2, whose natNorm is 8
  have hdiff : Dvd d ⟨0, 2⟩ := by
    have hsub : (⟨t, 1⟩ : ZSqrt2) - ⟨t, -1⟩ = ⟨0, 2⟩ := by
      ext <;> simp only [HSub.hSub, Sub.sub, sub] <;> grind
    rw [← hsub]
    exact dvd_sub hd1 hd2
  have hdvd8 : natNorm d ∣ 8 := by
    have := natNorm_dvd_of_dvd hdiff
    have h8 : natNorm ⟨0, 2⟩ = 8 := rfl
    rwa [h8] at this
  -- Also natNorm d ∣ natNorm (t + √2) = |t^2 - 2|, which is odd!
  have hdvd_odd : natNorm d ∣ natNorm ⟨t, 1⟩ := natNorm_dvd_of_dvd hd1
  have hodd_norm : natNorm ⟨t, 1⟩ % 2 = 1 := by
    have hnorm : norm ⟨t, 1⟩ = t * t - 2 := by simp [norm]
    have hmod2 : (t * t - 2) % 2 = 1 := by
      rw [Int.sub_emod, Int.mul_emod, ht]; rfl
    unfold natNorm
    rw [hnorm]
    omega
  -- A divisor of 8 that also divides an odd number must be 1!
  have hd_odd : natNorm d % 2 = 1 := by
    rcases hdvd_odd with ⟨k, hk⟩
    have : (natNorm d % 2 * (k % 2)) % 2 = 1 := by
      rw [← Nat.mul_mod, ← hk]; exact hodd_norm
    rcases (by omega : natNorm d % 2 = 0 ∨ natNorm d % 2 = 1) with h0 | h1
    · rw [h0] at this; simp at this
    · exact h1
  have hd_eq1 : natNorm d = 1 := by
    rcases hdvd8 with ⟨k, hk⟩
    have hle : natNorm d ≤ 8 := by
      cases k with
      | zero => omega
      | succ k' =>
        have : natNorm d * 1 ≤ natNorm d * (k' + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos k')
        omega
    -- Check odd divisors of 8: only 1!
    have hcases : natNorm d = 1 ∨ natNorm d = 3 ∨ natNorm d = 5 ∨ natNorm d = 7 := by omega
    rcases hcases with h1 | h3 | h5 | h7
    · exact h1
    · rw [h3] at hk; omega
    · rw [h5] at hk; omega
    · rw [h7] at hk; omega
  exact (isUnit_iff_natNorm_eq_one d).mpr hd_eq1

/-- **Main Theorem (Entry 026 — Unconditional `Z[√2]` Factorization for `b = 1`)**:
    For any integers `t, a, s` with `t` odd, `a ≠ 0`, `s ≠ 0`, and `t^2 = a^3 * s^2 + 2`,
    there unconditionally exist `α, β ∈ Z[√2]` such that `t + √2 = α^3 * β^2`. -/
theorem zsqrt2_b1_unconditional_factorization {t a s : Int}
    (ht : t % 2 = 1) (ha : a ≠ 0) (hs : s ≠ 0) (heq : t ^ 2 = a ^ 3 * s ^ 2 + 2) :
    ∃ α β : ZSqrt2, (⟨t, 1⟩ : ZSqrt2) = α ^ 3 * β ^ 2 := by
  have hprod : (⟨t, 1⟩ : ZSqrt2) * ⟨t, -1⟩ = (1 : ZSqrt2) * (ofInt a) ^ 3 * (ofInt s) ^ 2 := by
    rw [one_mul, ofInt_pow, ofInt_pow, ofInt_mul]
    ext
    · simp only [HMul.hMul, Mul.mul, mul, ofInt]
      have hsq : t ^ 2 = t * t := by simp [Int.pow_succ, Int.pow_zero]
      grind
    · simp only [HMul.hMul, Mul.mul, mul, ofInt]
      grind
  have hA_pos : 0 < natNorm (ofInt a) := by
    have hne : ofInt a ≠ 0 := by
      intro h0; exact ha (congrArg re h0)
    by_cases h0 : natNorm (ofInt a) = 0
    · exact absurd ((natNorm_eq_zero_iff _).mp h0) hne
    · omega
  have hB_ne : ofInt s ≠ 0 := fun h0 => hs (congrArg re h0)
  have h1u : IsUnit (1 : ZSqrt2) := ⟨1, one_mul 1⟩
  have hcop : Coprime ⟨t, 1⟩ ⟨t, -1⟩ := coprime_t_add_sub_sqrt2 ht
  rcases zsqrt2_coprime_mul_eq_cube_sq (natNorm (ofInt a)) ⟨t, 1⟩ ⟨t, -1⟩ 1 (ofInt a) (ofInt s)
    rfl hA_pos hB_ne h1u hcop hprod with ⟨u, α, β, hu, hfac⟩
  rcases absorb_unit_into_cube_sq hu with ⟨α', β', habs⟩
  exact ⟨α', β', by rw [hfac, habs]⟩

/-! ### 5. Unconditional End-to-End Parity & Mod-8 Lock for `t^2 = a^3 * s^2 + 2` -/

private theorem hpoly1 (a b c d x1 x2 x3 m : Int)
    (e1 : a * a = 8 * x1 + 1) (e2 : b * b = 8 * x2 + 1) (e3 : c * c = 8 * x3 + 1) (e4 : d = 2 * m) :
    (a * a * a + 6 * a * b * b) * (2 * c * d) +
    (3 * a * a * b + 2 * b * b * b) * (c * c + 2 * d * d) - b =
    4 * ((a * (8 * x1 + 1) + 6 * a * (8 * x2 + 1)) * (c * m) +
    ((6 * x1 + 4 * x2 + 1) * b) * (8 * x3 + 1 + 8 * m * m) +
    b * (2 * x3 + 2 * m * m)) := by
  have ha3 : a * a * a = a * (8 * x1 + 1) := by rw [e1]; grind
  have hb3 : 2 * b * b * b = 2 * (8 * x2 + 1) * b := by
    have : 2 * b * b * b = 2 * (b * b) * b := by grind
    rw [this, e2]
  have hab2 : 6 * a * b * b = 6 * a * (8 * x2 + 1) := by
    have : 6 * a * b * b = 6 * a * (b * b) := by grind
    rw [this, e2]
  have ha2b : 3 * a * a * b = 3 * (8 * x1 + 1) * b := by
    have : 3 * a * a * b = 3 * (a * a) * b := by grind
    rw [this, e1]
  rw [ha3, hab2, ha2b, hb3, e3, e4]; grind

private theorem hpoly2 (a b c d x1 x2 x3 x4 q : Int)
    (e1 : a * a = 8 * x1 + 1) (e2 : b * b = 8 * x2 + 1) (e3 : c * c = 8 * x3 + 1) (e4 : d * d = 8 * x4 + 1)
    (e5 : a * c * d = 2 * q + 1) :
    (a * a * a + 6 * a * b * b) * (2 * c * d) +
    (3 * a * a * b + 2 * b * b * b) * (c * c + 2 * d * d) - (2 + 3 * b) =
    4 * ((8 * x1 + 48 * x2 + 7) * q + (4 * x1 + 24 * x2 + 3) +
    (6 * x1 + 4 * x2) * b * (8 * x3 + 16 * x4 + 3) +
    5 * b * (2 * x3 + 4 * x4) + 3 * b) := by
  have hterm1 : (a * a * a + 6 * a * b * b) * (2 * c * d) =
                2 * (8 * x1 + 48 * x2 + 7) * (2 * q + 1) := by
    have : (a * a * a + 6 * a * b * b) * (2 * c * d) = 2 * (a * a + 6 * (b * b)) * (a * c * d) := by grind
    rw [this, e1, e2, e5]; grind
  have hterm2 : (3 * a * a * b + 2 * b * b * b) * (c * c + 2 * d * d) =
                (3 * (8 * x1 + 1) + 2 * (8 * x2 + 1)) * b * ((8 * x3 + 1) + 2 * (8 * x4 + 1)) := by
    have : 3 * a * a * b + 2 * b * b * b = (3 * (a * a) + 2 * (b * b)) * b := by grind
    have hcd : c * c + 2 * d * d = (c * c) + 2 * (d * d) := by grind
    rw [this, hcd, e1, e2, e3, e4]
  rw [hterm1, hterm2]; grind

private theorem hpoly3 (a b c d x1 x2 x3 m : Int)
    (e1 : a * a = 8 * x1 + 1) (e2 : b * b = 8 * x2 + 1) (e3 : c * c = 8 * x3 + 1) (e4 : d = 2 * m) :
    (a * a * a + 6 * a * b * b) * (c * c + 2 * d * d) +
    4 * (3 * a * a * b + 2 * b * b * b) * (c * d) + a =
    8 * ((x1 + 6 * x2) * a * (8 * x3 + 1 + 8 * m * m) +
    7 * a * (x3 + m * m) + a +
    (3 * (8 * x1 + 1) * b + 2 * (8 * x2 + 1) * b) * (c * m)) := by
  have ha3 : a * a * a + 6 * a * b * b = (8 * x1 + 48 * x2 + 7) * a := by
    have : a * a * a + 6 * a * b * b = (a * a + 6 * (b * b)) * a := by grind
    rw [this, e1, e2]; grind
  have hb3 : 3 * a * a * b + 2 * b * b * b = 3 * (8 * x1 + 1) * b + 2 * (8 * x2 + 1) * b := by
    have : 3 * a * a * b = 3 * (a * a) * b := by grind
    have : 2 * b * b * b = 2 * (b * b) * b := by grind
    rw [‹3 * a * a * b = _›, ‹2 * b * b * b = _›, e1, e2]
  rw [ha3, hb3, e3, e4]; grind

private theorem hodd_aux (a b x1 : Int) (e1 : a * a = 8 * x1 + 1) :
    3 * a * a * b + 2 * b * b * b = 2 * (12 * x1 * b + b + b * b * b) + b := by
  have : 3 * a * a * b = 3 * (a * a) * b := by grind
  rw [this, e1]; grind

private theorem hpoly4 (a b c d x1 x2 x3 x4 q r : Int)
    (e1 : a * a = 8 * x1 + 1) (e2 : b * b = 8 * x2 + 1) (e3 : c * c = 8 * x3 + 1) (e4 : d * d = 8 * x4 + 1)
    (e5 : (3 * a * a * b + 2 * b * b * b) * (c * d) = 2 * q + 1) (e6 : a = 2 * r + 1) :
    (a * a * a + 6 * a * b * b) * (c * c + 2 * d * d) +
    4 * (3 * a * a * b + 2 * b * b * b) * (c * d) - a =
    8 * ((x1 + 6 * x2) * a * (8 * x3 + 16 * x4 + 3) +
    7 * a * (x3 + 2 * x4) + q + 5 * r + 3) := by
  have ha3 : a * a * a + 6 * a * b * b = (8 * x1 + 48 * x2 + 7) * a := by
    have : a * a * a + 6 * a * b * b = (a * a + 6 * (b * b)) * a := by grind
    rw [this, e1, e2]; grind
  have hcd : c * c + 2 * d * d = 8 * x3 + 16 * x4 + 3 := by
    have : c * c + 2 * d * d = (c * c) + 2 * (d * d) := by grind
    rw [this, e3, e4]; grind
  have h4term : 4 * (3 * a * a * b + 2 * b * b * b) * (c * d) = 4 * (2 * q + 1) := by
    rw [Int.mul_assoc 4, e5]
  rw [ha3, hcd, h4term]
  have h20 : 20 * a + 4 = 8 * (5 * r + 3) := by rw [e6]; grind
  grind

/-- Unconditional parity + unified mod-8 dichotomy directly from `t^2 = a^3 * s^2 + 2`:
    there exist `α, β ∈ Z[√2]` with `t + √2 = α^3 * β^2`, `α.re` odd, `α.im % 4 = 1`,
    and `(β.im % 2 = 0 → (t + α.re) % 8 = 0) ∧ (β.im % 2 = 1 → (t - α.re) % 8 = 0)`. -/
theorem zsqrt2_b1_unconditional_mod8 {t a s : Int}
    (ht : t % 2 = 1) (ha : a ≠ 0) (hs : s ≠ 0) (heq : t ^ 2 = a ^ 3 * s ^ 2 + 2) :
    ∃ α β : ZSqrt2,
      (⟨t, 1⟩ : ZSqrt2) = α ^ 3 * β ^ 2 ∧
      α.re % 2 = 1 ∧
      α.im % 4 = 1 ∧
      (β.im % 2 = 0 → (t + α.re) % 8 = 0) ∧
      (β.im % 2 = 1 → (t - α.re) % 8 = 0) := by
  rcases zsqrt2_b1_unconditional_factorization ht ha hs heq with ⟨α, β, hfac⟩
  have hre : t = (α ^ 3 * β ^ 2).re := congrArg re hfac
  have him : 1 = (α ^ 3 * β ^ 2).im := congrArg im hfac
  let u1 := α.re
  let u2 := α.im
  let v1 := β.re
  let v2 := β.im
  have hre_exp : t = (u1 * u1 * u1 + 6 * u1 * u2 * u2) * (v1 * v1 + 2 * v2 * v2) +
                     4 * (3 * u1 * u1 * u2 + 2 * u2 * u2 * u2) * (v1 * v2) := by
    rw [hre, pow_three, pow_two]
    simp only [HMul.hMul, Mul.mul, mul, u1, u2, v1, v2]
    grind
  have him_exp : 1 = (u1 * u1 * u1 + 6 * u1 * u2 * u2) * (2 * v1 * v2) +
                     (3 * u1 * u1 * u2 + 2 * u2 * u2 * u2) * (v1 * v1 + 2 * v2 * v2) := by
    rw [him, pow_three, pow_two]
    simp only [HMul.hMul, Mul.mul, mul, u1, u2, v1, v2]
    grind
  have hu1_odd : u1 % 2 = 1 := by
    by_cases h0 : u1 % 2 = 0
    · exfalso
      have : t % 2 = 0 := by
        rw [hre_exp]
        have hu1_eq : u1 = 2 * (u1 / 2) := by omega
        rw [hu1_eq]
        have : (2 * (u1 / 2) * (2 * (u1 / 2)) * (2 * (u1 / 2)) + 6 * (2 * (u1 / 2)) * u2 * u2) *
                 (v1 * v1 + 2 * v2 * v2) +
               4 * (3 * (2 * (u1 / 2)) * (2 * (u1 / 2)) * u2 + 2 * u2 * u2 * u2) * (v1 * v2) =
               2 * (((4 * (u1 / 2) * (u1 / 2) * (u1 / 2) + 6 * (u1 / 2) * u2 * u2) *
                 (v1 * v1 + 2 * v2 * v2)) +
               2 * (3 * (2 * (u1 / 2)) * (2 * (u1 / 2)) * u2 + 2 * u2 * u2 * u2) * (v1 * v2)) := by grind
        rw [this, Int.mul_emod_right]
      omega
    · omega
  have hv1_odd : v1 % 2 = 1 := by
    by_cases h0 : v1 % 2 = 0
    · exfalso
      have : t % 2 = 0 := by
        rw [hre_exp]
        have hv1_eq : v1 = 2 * (v1 / 2) := by omega
        rw [hv1_eq]
        have : (u1 * u1 * u1 + 6 * u1 * u2 * u2) * (2 * (v1 / 2) * (2 * (v1 / 2)) + 2 * v2 * v2) +
               4 * (3 * u1 * u1 * u2 + 2 * u2 * u2 * u2) * (2 * (v1 / 2) * v2) =
               2 * ((u1 * u1 * u1 + 6 * u1 * u2 * u2) * (2 * (v1 / 2) * (v1 / 2) + v2 * v2) +
               4 * (3 * u1 * u1 * u2 + 2 * u2 * u2 * u2) * ((v1 / 2) * v2)) := by grind
        rw [this, Int.mul_emod_right]
      omega
    · omega
  have hu2_odd : u2 % 2 = 1 := by
    by_cases h0 : u2 % 2 = 0
    · exfalso
      have : (1 : Int) % 2 = 0 := by
        rw [him_exp]
        have hu2_eq : u2 = 2 * (u2 / 2) := by omega
        rw [hu2_eq]
        have : (u1 * u1 * u1 + 6 * u1 * (2 * (u2 / 2)) * (2 * (u2 / 2))) * (2 * v1 * v2) +
               (3 * u1 * u1 * (2 * (u2 / 2)) + 2 * (2 * (u2 / 2)) * (2 * (u2 / 2)) * (2 * (u2 / 2))) *
                 (v1 * v1 + 2 * v2 * v2) =
               2 * ((u1 * u1 * u1 + 6 * u1 * (2 * (u2 / 2)) * (2 * (u2 / 2))) * (v1 * v2) +
               (3 * u1 * u1 * (u2 / 2) + 8 * (u2 / 2) * (u2 / 2) * (u2 / 2)) *
                 (v1 * v1 + 2 * v2 * v2)) := by grind
        rw [this, Int.mul_emod_right]
      omega
    · omega
  -- Odd squares are ≡ 1 (mod 8)
  have odd_sq_mod8 : ∀ z : Int, z % 2 = 1 → (z * z) % 8 = 1 := by
    intro z hz
    let q := z / 2
    have hq : z = 2 * q + 1 := by omega
    have hzz : z * z = 4 * (q * (q + 1)) + 1 := by rw [hq]; grind
    have heven : (q * (q + 1)) % 2 = 0 := by
      rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with h0 | h1
      · let c := q / 2
        have hc : q = 2 * c := by omega
        have : q * (q + 1) = 2 * (c * (q + 1)) := by rw [hc]; grind
        rw [this, Int.mul_emod_right]
      · let c := q / 2 + 1
        have hc : q + 1 = 2 * c := by omega
        have : q * (q + 1) = 2 * (q * c) := by rw [hc]; grind
        rw [this, Int.mul_emod_right]
    have hdiv8 : (8 : Int) ∣ (z * z - 1) := ⟨(q * (q + 1)) / 2, by omega⟩
    rcases hdiv8 with ⟨k, hk⟩
    have : z * z = 8 * k + 1 := by omega
    rw [this, Int.mul_add_emod_self_left]; rfl
  have hu1_sq : (u1 * u1) % 8 = 1 := odd_sq_mod8 u1 hu1_odd
  have hu2_sq : (u2 * u2) % 8 = 1 := odd_sq_mod8 u2 hu2_odd
  have hv1_sq : (v1 * v1) % 8 = 1 := odd_sq_mod8 v1 hv1_odd
  obtain ⟨k1, hk1⟩ : ∃ k1 : Int, u1 * u1 = 8 * k1 + 1 := ⟨(u1 * u1) / 8, by omega⟩
  obtain ⟨k2, hk2⟩ : ∃ k2 : Int, u2 * u2 = 8 * k2 + 1 := ⟨(u2 * u2) / 8, by omega⟩
  obtain ⟨k3, hk3⟩ : ∃ k3 : Int, v1 * v1 = 8 * k3 + 1 := ⟨(v1 * v1) / 8, by omega⟩
  have hu2_mod4 : u2 % 4 = 1 := by
    by_cases hv2e : v2 % 2 = 0
    · obtain ⟨m, hm⟩ : ∃ m : Int, v2 = 2 * m := ⟨v2 / 2, by omega⟩
      have hdiv4 : (4 : Int) ∣ (1 - u2) := by
        rw [him_exp]
        exact ⟨_, hpoly1 u1 u2 v1 v2 k1 k2 k3 m hk1 hk2 hk3 hm⟩
      omega
    · have hv2o : v2 % 2 = 1 := by omega
      have hv2_sq : (v2 * v2) % 8 = 1 := odd_sq_mod8 v2 hv2o
      obtain ⟨k4, hk4⟩ : ∃ k4 : Int, v2 * v2 = 8 * k4 + 1 := ⟨(v2 * v2) / 8, by omega⟩
      have hdiv4 : (4 : Int) ∣ (1 - (2 + 3 * u2)) := by
        rw [him_exp]
        have huv_odd : (u1 * v1 * v2) % 2 = 1 := by
          rw [Int.mul_emod, Int.mul_emod u1 v1, hu1_odd, hv1_odd, hv2o]; rfl
        obtain ⟨q, hq⟩ : ∃ q : Int, u1 * v1 * v2 = 2 * q + 1 := ⟨(u1 * v1 * v2) / 2, by omega⟩
        exact ⟨_, hpoly2 u1 u2 v1 v2 k1 k2 k3 k4 q hk1 hk2 hk3 hk4 hq⟩
      omega
  refine ⟨α, β, hfac, hu1_odd, hu2_mod4, ?_, ?_⟩
  · intro hv2e
    obtain ⟨m, hm⟩ : ∃ m : Int, v2 = 2 * m := ⟨v2 / 2, by omega⟩
    have hdiv8 : (8 : Int) ∣ (t + u1) := by
      rw [hre_exp]
      exact ⟨_, hpoly3 u1 u2 v1 v2 k1 k2 k3 m hk1 hk2 hk3 hm⟩
    rcases hdiv8 with ⟨k, hk⟩
    rw [hk, Int.mul_emod_right]
  · intro hv2o
    have hv2_sq : (v2 * v2) % 8 = 1 := odd_sq_mod8 v2 hv2o
    obtain ⟨k4, hk4⟩ : ∃ k4 : Int, v2 * v2 = 8 * k4 + 1 := ⟨(v2 * v2) / 8, by omega⟩
    have hdiv8 : (8 : Int) ∣ (t - u1) := by
      rw [hre_exp]
      have hodd_term : ((3 * u1 * u1 * u2 + 2 * u2 * u2 * u2) * (v1 * v2)) % 2 = 1 := by
        have h1 : (3 * u1 * u1 * u2 + 2 * u2 * u2 * u2) % 2 = 1 := by
          rw [hodd_aux u1 u2 k1 hk1, Int.mul_add_emod_self_left]; exact hu2_odd
        have h2 : (v1 * v2) % 2 = 1 := by rw [Int.mul_emod, hv1_odd, hv2o]; rfl
        rw [Int.mul_emod, h1, h2]; rfl
      obtain ⟨q, hq⟩ : ∃ q : Int, (3 * u1 * u1 * u2 + 2 * u2 * u2 * u2) * (v1 * v2) = 2 * q + 1 :=
        ⟨((3 * u1 * u1 * u2 + 2 * u2 * u2 * u2) * (v1 * v2)) / 2, by omega⟩
      obtain ⟨r, hr⟩ : ∃ r : Int, u1 = 2 * r + 1 := ⟨u1 / 2, by omega⟩
      exact ⟨_, hpoly4 u1 u2 v1 v2 k1 k2 k3 k4 q r hk1 hk2 hk3 hk4 hq hr⟩
    rcases hdiv8 with ⟨k, hk⟩
    rw [hk, Int.mul_emod_right]

#print axioms zsqrt2_euclid_div
#print axioms zsqrt2_bezout
#print axioms zsqrt2_coprime_bezout
#print axioms zsqrt2_irred_dvd_mul
#print axioms zsqrt2_coprime_mul_eq_cube_sq
#print axioms zsqrt2_b1_unconditional_factorization
#print axioms zsqrt2_b1_unconditional_mod8

end ZSqrt2

end ZSqrt2UFD
