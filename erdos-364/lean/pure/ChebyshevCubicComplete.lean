/-
  Entry 031: Euclidean Domain Z[sqrt(3)] & Complete Cubic Exclusion for W_3(a_0) = 4 a_0^2 - 3
  Zero-dependency pure Lean 4 (no Mathlib, no sorry, standard axioms only).

  Completes Phase 2 of our Erdős #364 roadmap by proving from Lean 4 Core alone:
    `∀ x y : Int, 2 ∣ x → x ≠ 0 → 4 * x^2 ≠ 3 * y^3 + 3`
  (equivalently, for every nonzero even `a_0`, `W_3(a_0) = 4 a_0^2 - 3 ≠ 3 * y^3`),
  and more generally:
    `∀ y v : Int, 2 ∣ v → v ≠ 0 → y^3 + 1 ≠ 3 * v^2`.

  Proof method (completely elementary, zero Mathlib):
  1. Prove `Z[√3]` is a norm-Euclidean domain (`|4 * N(r * conj β)| ≤ 3 * N(β)^2 < 4 * N(β)^2`).
  2. Derive Bézout's identity, Euclid's lemma, irreducible = prime, and coprime cube splitting
     in `Z[√3]`.
  3. Classify units of `Z[√3]` modulo cubes: every unit `u` has norm `+1` (since `a^2 - 3b^2 ≠ -1`
     mod 3), and unit descent by `2 ± √3` shows `u = ± (2 + √3)^k`, hence modulo cubes every unit
     reduces to `ε_0 ∈ {1, 2 + √3, 2 - √3}`.
  4. For even `v ≠ 0` with `3 v^2 - 1 = y^3`, `1 + v√3` and `1 - v√3` are coprime (common divisor
     norm divides both `4` and the odd number `y^3`), giving `1 + v√3 = ε_0 * (A + B√3)^3`:
     - `ε_0 = 1`: real part `1 = A (A^2 + 9 B^2)` forces `A = 1, B = 0`, hence `v = 0` (contradiction).
     - `ε_0 = 2 ± √3`: real part gives `1 ≡ 2 A^3 (mod 9)`, impossible since `2 A^3 % 9 ∈ {0, 2, 7}`!

  Combined with Entry 024 (`4 x^2 ≠ y^3 + 3` and `W_3(a_0) ≠ y^2`), this completely seals both
  `3 ∤ W_3` and `3 ∥ W_3` pure-cube obstructions for `W_3(a_0) = 4 a_0^2 - 3` (even `a_0 ≠ 0`).
-/

namespace ChebyshevCubicComplete

/-! ### 1. The Ring `Z[√3]` and Its Norm -/

structure ZSqrt3 where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace ZSqrt3

def zero : ZSqrt3 := ⟨0, 0⟩
def one : ZSqrt3 := ⟨1, 0⟩
def ofInt (n : Int) : ZSqrt3 := ⟨n, 0⟩
def add (x y : ZSqrt3) : ZSqrt3 := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : ZSqrt3) : ZSqrt3 := ⟨-x.re, -x.im⟩
def sub (x y : ZSqrt3) : ZSqrt3 := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : ZSqrt3) : ZSqrt3 :=
  ⟨x.re * y.re + 3 * x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : ZSqrt3) : ZSqrt3 := ⟨x.re, -x.im⟩
def norm (x : ZSqrt3) : Int := x.re * x.re - 3 * x.im * x.im
def natNorm (x : ZSqrt3) : Nat := Int.natAbs (norm x)

def pow (x : ZSqrt3) : Nat → ZSqrt3
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero ZSqrt3 := ⟨zero⟩
instance : One ZSqrt3 := ⟨one⟩
instance : Add ZSqrt3 := ⟨add⟩
instance : Neg ZSqrt3 := ⟨neg⟩
instance : Sub ZSqrt3 := ⟨sub⟩
instance : Mul ZSqrt3 := ⟨mul⟩
instance : HPow ZSqrt3 Nat ZSqrt3 := ⟨pow⟩

@[ext] theorem ext {x y : ZSqrt3} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

theorem mul_comm (x y : ZSqrt3) : x * y = y * x := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul] <;> grind

theorem mul_assoc (x y z : ZSqrt3) : (x * y) * z = x * (y * z) := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul] <;> grind

theorem one_mul (x : ZSqrt3) : (1 : ZSqrt3) * x = x := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, OfNat.ofNat, One.one, one] <;> grind

theorem mul_one (x : ZSqrt3) : x * (1 : ZSqrt3) = x := by rw [mul_comm, one_mul]

theorem zero_mul (x : ZSqrt3) : (0 : ZSqrt3) * x = 0 := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, OfNat.ofNat, Zero.zero, zero] <;> grind

theorem mul_zero (x : ZSqrt3) : x * (0 : ZSqrt3) = 0 := by rw [mul_comm, zero_mul]

theorem mul_add (x y z : ZSqrt3) : x * (y + z) = x * y + x * z := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add, add] <;> grind

theorem add_mul (x y z : ZSqrt3) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem mul_sub (x y z : ZSqrt3) : x * (y - z) = x * y - x * z := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, HSub.hSub, Sub.sub, sub] <;> grind

theorem sub_mul (x y z : ZSqrt3) : (x - y) * z = x * z - y * z := by
  rw [mul_comm, mul_sub, mul_comm z x, mul_comm z y]

theorem add_comm (x y : ZSqrt3) : x + y = y + x := by
  ext <;> simp only [HAdd.hAdd, Add.add, add] <;> grind

theorem sub_add_cancel (x y : ZSqrt3) : (x - y) + y = x := by
  ext <;> simp only [HAdd.hAdd, Add.add, add, HSub.hSub, Sub.sub, sub] <;> grind

theorem ofInt_mul (a b : Int) : ofInt a * ofInt b = ofInt (a * b) := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, ofInt] <;> grind

theorem ofInt_pow (a : Int) : ∀ n : Nat, (ofInt a) ^ n = ofInt (a ^ n)
  | 0 => by rw [Int.pow_zero]; rfl
  | n + 1 => by
    show pow (ofInt a) n * ofInt a = ofInt (a ^ (n + 1))
    have ih : pow (ofInt a) n = ofInt (a ^ n) := ofInt_pow a n
    rw [ih, ofInt_mul, Int.pow_succ]

theorem pow_zero (x : ZSqrt3) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZSqrt3) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZSqrt3) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]
theorem pow_two (x : ZSqrt3) : x ^ 2 = x * x := by rw [pow_succ, pow_one]
theorem pow_three (x : ZSqrt3) : x ^ 3 = x * x * x := by rw [pow_succ, pow_two]

theorem mul_pow (x y : ZSqrt3) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by simp [pow_zero, one_mul]
  | n + 1 => by
    rw [pow_succ, mul_pow x y n, pow_succ, pow_succ]
    rw [mul_assoc (x ^ n) (y ^ n) (x * y), ← mul_assoc (y ^ n) x y]
    rw [mul_comm (y ^ n) x, mul_assoc x (y ^ n) y, ← mul_assoc (x ^ n) x (y ^ n * y)]

theorem norm_mul (x y : ZSqrt3) : norm (x * y) = norm x * norm y := by
  simp only [norm, HMul.hMul, Mul.mul, mul]; grind

theorem natNorm_mul (x y : ZSqrt3) : natNorm (x * y) = natNorm x * natNorm y := by
  simp only [natNorm, norm_mul, Int.natAbs_mul]

theorem natNorm_one : natNorm 1 = 1 := rfl
theorem natNorm_zero : natNorm 0 = 0 := rfl

theorem mul_conj (x : ZSqrt3) : x * conj x = ofInt (norm x) := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, conj, ofInt, norm] <;> grind

/-- Irrationality of `√3`: `a^2 = 3 b^2 → a = 0 ∧ b = 0`. -/
theorem sq_eq_three_sq_zero : ∀ (n : Nat) (a b : Int), Int.natAbs a = n →
    a * a = 3 * b * b → a = 0 ∧ b = 0 := by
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
          have hbb : b * b = ((Int.natAbs b * Int.natAbs b : Nat) : Int) := (Int.natAbs_mul_self (a := b)).symm
          have hgt : 0 < Int.natAbs b * Int.natAbs b := Nat.mul_pos hpos hpos
          have h3bb : 3 * b * b = 3 * (b * b) := by grind
          omega
      exact ⟨rfl, hb0⟩
    · have ha_mod3 : a % 3 = 0 := by
        have hmod : (a * a) % 3 = 0 := by
          rw [h]
          have h3 : 3 * b * b = 3 * (b * b) := by grind
          rw [h3, Int.mul_emod_right]
        rw [Int.mul_emod] at hmod
        rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h0 | h1 | h2
        · exact h0
        · rw [h1] at hmod; simp at hmod
        · rw [h2] at hmod; simp at hmod
      let a' := a / 3
      have ha_eq : a = 3 * a' := by omega
      have hb_eq : b * b = 3 * a' * a' := by rw [ha_eq] at h; grind
      have hb_mod3 : b % 3 = 0 := by
        have hmod : (b * b) % 3 = 0 := by
          rw [hb_eq]
          have h3 : 3 * a' * a' = 3 * (a' * a') := by grind
          rw [h3, Int.mul_emod_right]
        rw [Int.mul_emod] at hmod
        rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with h0 | h1 | h2
        · exact h0
        · rw [h1] at hmod; simp at hmod
        · rw [h2] at hmod; simp at hmod
      let b' := b / 3
      have hb_eq2 : b = 3 * b' := by omega
      have hnew : a' * a' = 3 * b' * b' := by rw [hb_eq2] at hb_eq; grind
      have hlt : Int.natAbs a' < n := by
        have hpos : 0 < Int.natAbs a := Int.natAbs_pos.mpr ha0
        omega
      have ⟨ha'0, hb'0⟩ := ih (Int.natAbs a') hlt a' b' rfl hnew
      omega

theorem natNorm_eq_zero_iff (x : ZSqrt3) : natNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : norm x = 0 := Int.natAbs_eq_zero.mp h
    unfold norm at h0
    have ⟨hre, him⟩ := sq_eq_three_sq_zero (Int.natAbs x.re) x.re x.im rfl (by omega)
    ext <;> assumption
  · intro h; subst h; rfl

theorem mul_eq_zero_iff (x y : ZSqrt3) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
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

theorem mul_left_cancel {a b c : ZSqrt3} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h0 : a * (b - c) = 0 := by
    rw [mul_sub, h]
    ext <;> simp only [HSub.hSub, Sub.sub, sub, OfNat.ofNat, Zero.zero, zero] <;> grind
  rcases (mul_eq_zero_iff a (b - c)).mp h0 with ha0 | hbc
  · exact absurd ha0 ha
  · have h1 : (b - c) + c = 0 + c := by rw [hbc]
    rw [sub_add_cancel] at h1
    ext <;> have := congrArg re h1 <;> have := congrArg im h1 <;>
      simp only [HAdd.hAdd, Add.add, add, OfNat.ofNat, Zero.zero, zero] at * <;> grind

/-! ### 2. Divisibility, Units (Always Norm `+1`), and Norm-Euclidean Division -/

def Dvd (a b : ZSqrt3) : Prop := ∃ c : ZSqrt3, b = a * c
def IsUnit (u : ZSqrt3) : Prop := ∃ v : ZSqrt3, u * v = 1
def Coprime (a b : ZSqrt3) : Prop := ∀ d : ZSqrt3, Dvd d a → Dvd d b → IsUnit d
def Irred (p : ZSqrt3) : Prop :=
  1 < natNorm p ∧ ∀ d : ZSqrt3, Dvd d p → IsUnit d ∨ Dvd p d

/-- No element of `Z[√3]` has norm `-1` (`a^2 ≡ 2 mod 3` is impossible). -/
theorem norm_ne_neg_one (u : ZSqrt3) : norm u ≠ -1 := by
  intro h
  unfold norm at h
  have hmod : (u.re * u.re) % 3 = 2 := by
    have : u.re * u.re = 3 * (u.im * u.im - 1) + 2 := by grind
    rw [this, Int.mul_add_emod_self_left]; rfl
  rw [Int.mul_emod] at hmod
  rcases (by omega : u.re % 3 = 0 ∨ u.re % 3 = 1 ∨ u.re % 3 = 2) with h0 | h1 | h2
  · rw [h0] at hmod; simp at hmod
  · rw [h1] at hmod; simp at hmod
  · rw [h2] at hmod; simp at hmod

theorem isUnit_iff_norm_eq_one (u : ZSqrt3) : IsUnit u ↔ norm u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have h : natNorm u * natNorm v = 1 := by rw [← natNorm_mul, hv]; rfl
    have hu1 : natNorm u = 1 := Nat.eq_one_of_mul_eq_one_right h
    have hpm : norm u = 1 ∨ norm u = -1 := by unfold natNorm at hu1; omega
    rcases hpm with h1 | hm1
    · exact h1
    · exact absurd hm1 (norm_ne_neg_one u)
  · intro h
    refine ⟨conj u, ?_⟩
    rw [mul_conj, h]; rfl

theorem isUnit_iff_natNorm_eq_one (u : ZSqrt3) : IsUnit u ↔ natNorm u = 1 := by
  rw [isUnit_iff_norm_eq_one]
  constructor
  · intro h; unfold natNorm; rw [h]; rfl
  · intro h
    have hpm : norm u = 1 ∨ norm u = -1 := by unfold natNorm at h; omega
    rcases hpm with h1 | hm1
    · exact h1
    · exact absurd hm1 (norm_ne_neg_one u)

theorem isUnit_mul {u v : ZSqrt3} (hu : IsUnit u) (hv : IsUnit v) : IsUnit (u * v) := by
  rw [isUnit_iff_norm_eq_one] at hu hv ⊢; rw [norm_mul, hu, hv]; rfl

theorem dvd_refl (a : ZSqrt3) : Dvd a a := ⟨1, (mul_one a).symm⟩
theorem dvd_trans {a b c : ZSqrt3} (h1 : Dvd a b) (h2 : Dvd b c) : Dvd a c := by
  rcases h1 with ⟨x, rfl⟩; rcases h2 with ⟨y, rfl⟩; exact ⟨x * y, mul_assoc a x y⟩
theorem dvd_mul_right (a b : ZSqrt3) : Dvd a (a * b) := ⟨b, rfl⟩
theorem dvd_mul_left (a b : ZSqrt3) : Dvd b (a * b) := ⟨a, mul_comm a b⟩
theorem dvd_add {d a b : ZSqrt3} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a + b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x + y, (mul_add d x y).symm⟩
theorem dvd_sub {d a b : ZSqrt3} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a - b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x - y, (mul_sub d x y).symm⟩
theorem natNorm_dvd_of_dvd {a b : ZSqrt3} (h : Dvd a b) : natNorm a ∣ natNorm b := by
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
    have hdiv := Int.emod_add_mul_ediv (2 * n + d) (2 * d)
    have hdiff : 2 * (n - (2 * n + d) / (2 * d) * d) = (2 * n + d) % (2 * d) - d := by grind
    omega
  · simp only [hpos, ite_false]
    have hneg : 0 < -d := by omega
    have hrem_nn : 0 ≤ (2 * (-n) + (-d)) % (2 * (-d)) := Int.emod_nonneg _ (by omega)
    have hrem_lt : (2 * (-n) + (-d)) % (2 * (-d)) < 2 * (-d) := Int.emod_lt_of_pos _ (by omega)
    have hdiv := Int.emod_add_mul_ediv (2 * (-n) + (-d)) (2 * (-d))
    have hdiff : 2 * (n - (2 * (-n) + (-d)) / (2 * (-d)) * d) = (-d) - (2 * (-n) + (-d)) % (2 * (-d)) := by grind
    omega

/-- **Norm-Euclidean division in `Z[√3]`**:
    `|4 * N(r * conj β)| = |u^2 - 3 v^2| ≤ 3 d^2 < 4 d^2`, hence `natNorm r < natNorm β`. -/
theorem zsqrt3_euclid_div (α β : ZSqrt3) (hβ : β ≠ 0) :
    ∃ q r : ZSqrt3, α = β * q + r ∧ natNorm r < natNorm β := by
  let d := norm β
  have hd_ne : d ≠ 0 := by
    intro h0
    have : natNorm β = 0 := by unfold natNorm; change Int.natAbs d = 0; rw [h0]; rfl
    exact hβ ((natNorm_eq_zero_iff β).mp this)
  let prod := α * conj β
  let q1 := nearestDiv prod.re d
  let q2 := nearestDiv prod.im d
  let q : ZSqrt3 := ⟨q1, q2⟩
  let r : ZSqrt3 := α - β * q
  refine ⟨q, r, by rw [add_comm, sub_add_cancel], ?_⟩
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
  have h4norm : 4 * norm (r * conj β) = u * u - 3 * v * v := by
    rw [hr_conj]; simp only [norm, u, v]; grind
  have hu_sq : u * u ≤ d * d := by
    have hle : Int.natAbs u ≤ Int.natAbs d := h1
    have hnat : Int.natAbs u * Int.natAbs u ≤ Int.natAbs d * Int.natAbs d := Nat.mul_le_mul hle hle
    have e1 : u * u = ((Int.natAbs u * Int.natAbs u : Nat) : Int) := (Int.natAbs_mul_self (a := u)).symm
    have e2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
    omega
  have hv_sq : v * v ≤ d * d := by
    have hle : Int.natAbs v ≤ Int.natAbs d := h2
    have hnat : Int.natAbs v * Int.natAbs v ≤ Int.natAbs d * Int.natAbs d := Nat.mul_le_mul hle hle
    have e1 : v * v = ((Int.natAbs v * Int.natAbs v : Nat) : Int) := (Int.natAbs_mul_self (a := v)).symm
    have e2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
    omega
  have hu_nn : 0 ≤ u * u := by have := (Int.natAbs_mul_self (a := u)).symm; omega
  have hv_nn : 0 ≤ v * v := by have := (Int.natAbs_mul_self (a := v)).symm; omega
  have hbound : Int.natAbs (4 * norm (r * conj β)) ≤ 3 * (Int.natAbs d * Int.natAbs d) := by
    have ed2 := (Int.natAbs_mul_self (a := d)).symm
    have hv3 : 3 * v * v = 3 * (v * v) := by grind
    omega
  have h4eq : Int.natAbs (4 * norm (r * conj β)) = 4 * (natNorm r * Int.natAbs d) := by
    rw [Int.natAbs_mul]
    have hrc : Int.natAbs (norm (r * conj β)) = natNorm r * Int.natAbs d := by
      show natNorm (r * conj β) = natNorm r * Int.natAbs d
      rw [natNorm_mul]
      have hconj : natNorm (conj β) = Int.natAbs d := by
        unfold natNorm norm conj d
        have h1 : β.re * β.re - 3 * (-β.im) * (-β.im) = β.re * β.re - 3 * β.im * β.im := by grind
        rw [h1]; rfl
      rw [hconj]
    rw [hrc]; rfl
  have hd_pos : 0 < Int.natAbs d := Int.natAbs_pos.mpr hd_ne
  have hmul_lt : 4 * (natNorm r * Int.natAbs d) < 4 * (Int.natAbs d * Int.natAbs d) := by
    have : 0 < Int.natAbs d * Int.natAbs d := Nat.mul_pos hd_pos hd_pos
    omega
  exact Nat.lt_of_mul_lt_mul_right (by omega : natNorm r * Int.natAbs d < Int.natAbs d * Int.natAbs d)

/-! ### 3. Bézout, Irreducible = Prime, and Coprime Cube Splitting in `Z[√3]` -/

theorem zsqrt3_bezout : ∀ (n : Nat) (a b : ZSqrt3), natNorm b = n →
    ∃ g u v : ZSqrt3, g = u * a + v * b ∧ Dvd g a ∧ Dvd g b := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hnb
    by_cases hb0 : b = 0
    · subst hb0
      refine ⟨a, 1, 0, ?_, dvd_refl a, ⟨0, (mul_zero a).symm⟩⟩
      rw [one_mul, zero_mul]
      ext <;> simp only [HAdd.hAdd, Add.add, add, OfNat.ofNat, Zero.zero, zero] <;> grind
    · rcases zsqrt3_euclid_div a b hb0 with ⟨q, r, heq, hlt⟩
      rw [hnb] at hlt
      rcases ih (natNorm r) hlt b r rfl with ⟨g, u, v, hguv, hgb, hgr⟩
      refine ⟨g, v, u - v * q, ?_, ?_, hgb⟩
      · have hr_eq : r = a - b * q := by
          rw [heq, add_comm]
          ext <;> simp only [HAdd.hAdd, Add.add, add, HSub.hSub, Sub.sub, sub] <;> grind
        rw [hguv, hr_eq, mul_sub, sub_mul]
        ext <;> simp only [HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add, add, HSub.hSub, Sub.sub, sub] <;> grind
      · rw [heq]; exact dvd_add (dvd_trans hgb (dvd_mul_right b q)) hgr

theorem zsqrt3_coprime_bezout {a b : ZSqrt3} (hcop : Coprime a b) :
    ∃ u v : ZSqrt3, u * a + v * b = 1 := by
  rcases zsqrt3_bezout (natNorm b) a b rfl with ⟨g, u, v, hguv, hga, hgb⟩
  rcases hcop g hga hgb with ⟨w, hw⟩
  refine ⟨w * u, w * v, ?_⟩
  calc (w * u) * a + (w * v) * b = w * (u * a) + w * (v * b) := by rw [mul_assoc, mul_assoc]
    _ = w * (u * a + v * b) := (mul_add w _ _).symm
    _ = g * w := by rw [← hguv, mul_comm]
    _ = 1 := hw

theorem zsqrt3_euclid_lemma {a b c : ZSqrt3} (hcop : Coprime a b) (h : Dvd a (b * c)) :
    Dvd a c := by
  rcases zsqrt3_coprime_bezout hcop with ⟨u, v, huv⟩
  rcases h with ⟨k, hk⟩
  refine ⟨u * c + v * k, ?_⟩
  calc c = 1 * c := (one_mul c).symm
    _ = (u * a + v * b) * c := by rw [huv]
    _ = (u * a) * c + (v * b) * c := add_mul _ _ _
    _ = a * (u * c) + v * (b * c) := by rw [mul_comm u a, mul_assoc a u c, mul_assoc v b c]
    _ = a * (u * c) + v * (a * k) := by rw [hk]
    _ = a * (u * c) + a * (v * k) := by rw [← mul_assoc v a k, mul_comm v a, mul_assoc a v k]
    _ = a * (u * c + v * k) := (mul_add a _ _).symm

theorem zsqrt3_coprime_of_irred_not_dvd {p a : ZSqrt3} (hp : Irred p) (hndvd : ¬ Dvd p a) :
    Coprime p a := by
  intro d hdp hda
  rcases hp.2 d hdp with hu | hpd
  · exact hu
  · exact absurd (dvd_trans hpd hda) hndvd

theorem zsqrt3_irred_dvd_mul {p a b : ZSqrt3} (hp : Irred p) (h : Dvd p (a * b)) :
    Dvd p a ∨ Dvd p b := by
  by_cases ha : Dvd p a
  · exact Or.inl ha
  · exact Or.inr (zsqrt3_euclid_lemma (zsqrt3_coprime_of_irred_not_dvd hp ha) h)

theorem zsqrt3_coprime_mul_left {a b c : ZSqrt3} (hab : Coprime a c) (hbc : Coprime b c) :
    Coprime (a * b) c := by
  intro d hdab hdc
  rcases zsqrt3_coprime_bezout hab with ⟨u1, v1, h1⟩
  rcases zsqrt3_coprime_bezout hbc with ⟨u2, v2, h2⟩
  have h12 : (u1 * u2) * (a * b) + (u1 * a * v2 + v1 * u2 * b + v1 * v2 * c) * c = 1 := by
    have hm : (u1 * a + v1 * c) * (u2 * b + v2 * c) = 1 := by rw [h1, h2, one_mul]
    rw [← hm]; ext <;> simp only [HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add, add] <;> grind
  rcases hdab with ⟨k1, hk1⟩; rcases hdc with ⟨k2, hk2⟩
  refine ⟨u1 * u2 * k1 + (u1 * a * v2 + v1 * u2 * b + v1 * v2 * c) * k2, ?_⟩
  rw [← h12, hk1, hk2]; ext <;> simp only [HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add, add] <;> grind

theorem zsqrt3_coprime_cube_left {a c : ZSqrt3} (hac : Coprime a c) :
    Coprime (a ^ 3) c := by
  rw [pow_three]
  exact zsqrt3_coprime_mul_left (zsqrt3_coprime_mul_left hac hac) hac

theorem zsqrt3_exists_irred_factor : ∀ (n : Nat) (z : ZSqrt3), natNorm z = n → 1 < n →
    ∃ p : ZSqrt3, Irred p ∧ Dvd p z := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hnz hn1
    by_cases hirr : Irred z
    · exact ⟨z, hirr, dvd_refl z⟩
    · unfold Irred at hirr
      have hnot : ¬ ∀ d : ZSqrt3, Dvd d z → IsUnit d ∨ Dvd z d := fun hall => hirr ⟨by omega, hall⟩
      have hex : ∃ d : ZSqrt3, Dvd d z ∧ ¬ IsUnit d ∧ ¬ Dvd z d := by
        by_cases h : ∃ d : ZSqrt3, Dvd d z ∧ ¬ IsUnit d ∧ ¬ Dvd z d
        · exact h
        · exfalso; apply hnot; intro d hd
          by_cases hu : IsUnit d
          · exact Or.inl hu
          · by_cases hzd : Dvd z d
            · exact Or.inr hzd
            · exact False.elim (h ⟨d, hd, hu, hzd⟩)
      rcases hex with ⟨d, ⟨c, hzc⟩, hnu, hnzd⟩
      have hprod : natNorm d * natNorm c = n := by rw [← natNorm_mul, ← hzc, hnz]
      have hd_gt1 : 1 < natNorm d := by
        have h0 : natNorm d ≠ 0 := by intro h; rw [h, Nat.zero_mul] at hprod; omega
        have h1 : natNorm d ≠ 1 := fun h => hnu ((isUnit_iff_natNorm_eq_one d).mpr h)
        omega
      have hc_gt1 : 1 < natNorm c := by
        have h0 : natNorm c ≠ 0 := by intro h; rw [h, Nat.mul_zero] at hprod; omega
        have h1 : natNorm c ≠ 1 := by
          intro h; rcases (isUnit_iff_natNorm_eq_one c).mpr h with ⟨w, hw⟩
          exact hnzd ⟨w, by rw [hzc, mul_assoc, hw, mul_one]⟩
        omega
      have hd_lt : natNorm d < n := by
        have := Nat.mul_le_mul_left (natNorm d) hc_gt1; omega
      rcases ih (natNorm d) hd_lt d rfl hd_gt1 with ⟨p, hpi, hpd⟩
      exact ⟨p, hpi, dvd_trans hpd ⟨c, hzc⟩⟩

theorem zsqrt3_coprime_comm {a b : ZSqrt3} (h : Coprime a b) : Coprime b a :=
  fun d hdb hda => h d hda hdb

theorem zsqrt3_coprime_of_dvd_left {a a' b : ZSqrt3} (hd : Dvd a' a) (hcop : Coprime a b) :
    Coprime a' b := fun d hda' hdb => hcop d (dvd_trans hda' hd) hdb

/-- **Coprime cube splitting in `Z[√3]`**:
    if `Coprime x y` and `x * y = u * z^3` (`IsUnit u`, `z ≠ 0`), then
    `∃ u1 w, IsUnit u1 ∧ x = u1 * w^3`. -/
theorem zsqrt3_coprime_mul_eq_cube :
    ∀ (n : Nat) (x y u z : ZSqrt3), natNorm z = n → 0 < n →
      IsUnit u → Coprime x y → x * y = u * z ^ 3 →
      ∃ u1 w : ZSqrt3, IsUnit u1 ∧ x = u1 * w ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y u z hnz hn0 hu hcop hxy
    by_cases hn1 : n = 1
    · have hzu : IsUnit z := (isUnit_iff_natNorm_eq_one z).mpr (by omega)
      have hz3u : IsUnit (z ^ 3) := by rw [pow_three]; exact isUnit_mul (isUnit_mul hzu hzu) hzu
      rcases isUnit_mul hu hz3u with ⟨w, hw⟩
      have hxu : IsUnit x := ⟨y * w, by rw [← mul_assoc, hxy, hw]⟩
      refine ⟨x, 1, hxu, ?_⟩
      have h13 : (1 : ZSqrt3) ^ 3 = 1 := by rw [pow_three, one_mul, one_mul]
      rw [h13, mul_one]
    · rcases zsqrt3_exists_irred_factor n z hnz (by omega) with ⟨p, hp, ⟨z', hz'⟩⟩
      have hp3_ne0 : p ^ 3 ≠ 0 := by
        intro h0; have hnp : natNorm (p ^ 3) = 0 := by rw [h0]; rfl
        rw [pow_three, natNorm_mul, natNorm_mul] at hnp
        have hp1 := hp.1
        have hpos3 : 0 < natNorm p * natNorm p * natNorm p :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        omega
      have hprod : natNorm p * natNorm z' = n := by rw [← natNorm_mul, ← hz', hnz]
      have hz'_pos : 0 < natNorm z' := by
        by_cases h0 : natNorm z' = 0
        · rw [h0, Nat.mul_zero] at hprod; omega
        · omega
      have hz'_lt : natNorm z' < n := by have := Nat.mul_le_mul_right (natNorm z') hp.1; omega
      have hp3_dvd : Dvd (p ^ 3) (x * y) := by
        refine ⟨u * z' ^ 3, ?_⟩
        rw [hxy, hz', mul_pow, ← mul_assoc u (p ^ 3), mul_comm u (p ^ 3), mul_assoc]
      have hp_dvd_xy : Dvd p (x * y) := dvd_trans (dvd_mul_left (p ^ 2) p) hp3_dvd
      rcases zsqrt3_irred_dvd_mul hp hp_dvd_xy with hpx | hpy
      · have hnp_y : ¬ Dvd p y := by
          intro hpy'; have := (isUnit_iff_natNorm_eq_one p).mp (hcop p hpx hpy'); have := hp.1; omega
        have hp3_x : Dvd (p ^ 3) x := by
          rw [mul_comm] at hp3_dvd
          exact zsqrt3_euclid_lemma (zsqrt3_coprime_cube_left (zsqrt3_coprime_of_irred_not_dvd hp hnp_y)) hp3_dvd
        rcases hp3_x with ⟨x', hx'⟩
        have hxy' : x' * y = u * z' ^ 3 := by
          apply mul_left_cancel hp3_ne0
          calc p ^ 3 * (x' * y) = x * y := by rw [← mul_assoc, ← hx']
            _ = u * (p ^ 3 * z' ^ 3) := by rw [hxy, hz', mul_pow]
            _ = p ^ 3 * (u * z' ^ 3) := by rw [← mul_assoc, mul_comm u (p ^ 3), mul_assoc]
        have hcop' := zsqrt3_coprime_of_dvd_left ⟨p ^ 3, by rw [hx', mul_comm]⟩ hcop
        rcases ih (natNorm z') hz'_lt x' y u z' rfl hz'_pos hu hcop' hxy' with ⟨u1, w, hu1, hw⟩
        refine ⟨u1, p * w, hu1, ?_⟩
        rw [hx', hw, mul_pow, ← mul_assoc (p ^ 3) u1, mul_comm (p ^ 3) u1, mul_assoc]
      · have hnp_x : ¬ Dvd p x := by
          intro hpx'; have := (isUnit_iff_natNorm_eq_one p).mp (hcop p hpx' hpy); have := hp.1; omega
        have hp3_y : Dvd (p ^ 3) y :=
          zsqrt3_euclid_lemma (zsqrt3_coprime_cube_left (zsqrt3_coprime_of_irred_not_dvd hp hnp_x)) hp3_dvd
        rcases hp3_y with ⟨y', hy'⟩
        have hxy' : x * y' = u * z' ^ 3 := by
          apply mul_left_cancel hp3_ne0
          calc p ^ 3 * (x * y') = x * y := by rw [← mul_assoc, mul_comm (p ^ 3) x, mul_assoc, ← hy']
            _ = u * (p ^ 3 * z' ^ 3) := by rw [hxy, hz', mul_pow]
            _ = p ^ 3 * (u * z' ^ 3) := by rw [← mul_assoc, mul_comm u (p ^ 3), mul_assoc]
        have hcop' := zsqrt3_coprime_comm (zsqrt3_coprime_of_dvd_left ⟨p ^ 3, by rw [hy', mul_comm]⟩ (zsqrt3_coprime_comm hcop))
        exact ih (natNorm z') hz'_lt x y' u z' rfl hz'_pos hu hcop' hxy'

/-! ### 4. Unit Classification Modulo Cubes in `Z[√3]` (`ε_0 ∈ {1, 2 + √3, 2 - √3}`) -/

def eta : ZSqrt3 := ⟨2, 1⟩
def etaInv : ZSqrt3 := ⟨2, -1⟩

theorem eta_mul_inv : eta * etaInv = 1 := by ext <;> decide
theorem etaInv_mul : etaInv * eta = 1 := by ext <;> decide

theorem unit_step_eta_mod_cubes {ε0 c : ZSqrt3} (hε : ε0 = 1 ∨ ε0 = eta ∨ ε0 = etaInv) :
    ∃ ε1 c1 : ZSqrt3, (ε1 = 1 ∨ ε1 = eta ∨ ε1 = etaInv) ∧ (ε0 * c ^ 3) * eta = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * eta = (ε0 * eta) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) eta, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨eta, c, Or.inr (Or.inl rfl), by rw [one_mul]⟩
  · refine ⟨etaInv, eta * c, Or.inr (Or.inr rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1
  · exact ⟨1, c, Or.inl rfl, by rw [etaInv_mul]⟩

theorem unit_step_etaInv_mod_cubes {ε0 c : ZSqrt3} (hε : ε0 = 1 ∨ ε0 = eta ∨ ε0 = etaInv) :
    ∃ ε1 c1 : ZSqrt3, (ε1 = 1 ∨ ε1 = eta ∨ ε1 = etaInv) ∧ (ε0 * c ^ 3) * etaInv = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * etaInv = (ε0 * etaInv) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) etaInv, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨etaInv, c, Or.inr (Or.inr rfl), by rw [one_mul]⟩
  · exact ⟨1, c, Or.inl rfl, by rw [eta_mul_inv]⟩
  · refine ⟨eta, etaInv * c, Or.inr (Or.inl rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1

theorem unit_im_shrink_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) (hnorm : a * a - 3 * b * b = 1) :
    Int.natAbs (2 * b - a) < Int.natAbs b := by
  have h1 : b < a := by
    by_cases hle : a ≤ b
    · exfalso
      have hsq : a * a ≤ b * b := Int.mul_le_mul hle hle (by omega) (by omega)
      have hbb : 0 ≤ b * b := Int.mul_nonneg (by omega) (by omega)
      have h3 : 3 * b * b = 3 * (b * b) := by grind
      omega
    · omega
  have h2 : a ≤ 2 * b := by
    by_cases hle : 2 * b + 1 ≤ a
    · exfalso
      have hsq : (2 * b + 1) * (2 * b + 1) ≤ a * a := Int.mul_le_mul hle hle (by omega) (by omega)
      have h4 : (2 * b + 1) * (2 * b + 1) = 4 * (b * b) + 4 * b + 1 := by grind
      have h3 : 3 * b * b = 3 * (b * b) := by grind
      have hbb : 0 ≤ b * b := Int.mul_nonneg (by omega) (by omega)
      omega
    · omega
  omega

/-- Positive-real-part unit descent in `Z[√3]`. -/
theorem unit_pos_mod_cubes : ∀ (n : Nat) (u : ZSqrt3), Int.natAbs u.im = n → 0 < u.re → IsUnit u →
    ∃ ε0 c : ZSqrt3, (ε0 = 1 ∨ ε0 = eta ∨ ε0 = etaInv) ∧ u = ε0 * c ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hni hre_pos hu
    have hnorm : u.re * u.re - 3 * u.im * u.im = 1 := (isUnit_iff_norm_eq_one u).mp hu
    by_cases hi0 : u.im = 0
    · have hre_1 : u.re = 1 := by
        rw [hi0] at hnorm
        have h1 : Int.natAbs u.re * Int.natAbs u.re = 1 := by
          have := Int.natAbs_mul_self (a := u.re)
          have : ((Int.natAbs u.re * Int.natAbs u.re : Nat) : Int) = 1 := by omega
          exact Int.ofNat.inj this
        have := Nat.eq_one_of_mul_eq_one_right h1; omega
      refine ⟨1, 1, Or.inl rfl, ?_⟩
      ext
      · rw [hre_1]; rfl
      · rw [hi0]; rfl
    · by_cases hipos : 0 < u.im
      · let u' := u * etaInv
        have hu'_im : u'.im = 2 * u.im - u.re := by
          show u.re * (-1) + u.im * 2 = 2 * u.im - u.re; grind
        have hu'_re : u'.re = 2 * u.re - 3 * u.im := by
          show u.re * 2 + 3 * u.im * (-1) = 2 * u.re - 3 * u.im; grind
        have hre'_pos : 0 < u'.re := by
          by_cases hle : 2 * u.re ≤ 3 * u.im
          · exfalso
            have hsq := Int.mul_le_mul hle hle (by omega) (by omega)
            have h4 : (2 * u.re) * (2 * u.re) = 4 * (u.re * u.re) := by grind
            have h9 : (3 * u.im) * (3 * u.im) = 9 * (u.im * u.im) := by grind
            have h3 : 3 * u.im * u.im = 3 * (u.im * u.im) := by grind
            have hbb : 0 ≤ u.im * u.im := Int.mul_nonneg (by omega) (by omega)
            omega
          · omega
        have hlt : Int.natAbs u'.im < n := by
          rw [hu'_im, ← hni]; exact unit_im_shrink_pos hre_pos hipos hnorm
        have hu'_u : IsUnit u' := isUnit_mul hu ⟨eta, etaInv_mul⟩
        rcases ih (Int.natAbs u'.im) hlt u' rfl hre'_pos hu'_u with ⟨ε0, c, hε, hu'eq⟩
        rcases unit_step_eta_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
        refine ⟨ε1, c1, hε1, ?_⟩
        rw [← hstep, ← hu'eq, mul_assoc, etaInv_mul, mul_one]
      · have hineg : u.im < 0 := by omega
        let u' := u * eta
        have hu'_im : u'.im = u.re + 2 * u.im := by
          show u.re * 1 + u.im * 2 = u.re + 2 * u.im; grind
        have hu'_re : u'.re = 2 * u.re + 3 * u.im := by
          show u.re * 2 + 3 * u.im * 1 = 2 * u.re + 3 * u.im; grind
        have hre'_pos : 0 < u'.re := by
          let m := -u.im
          by_cases hle : 2 * u.re ≤ 3 * m
          · exfalso
            have hsq := Int.mul_le_mul hle hle (by omega) (by omega)
            have h4 : (2 * u.re) * (2 * u.re) = 4 * (u.re * u.re) := by grind
            have h9 : (3 * m) * (3 * m) = 9 * (m * m) := by grind
            have h3 : 3 * u.im * u.im = 3 * (m * m) := by grind
            have hbb : 0 ≤ m * m := Int.mul_nonneg (by omega) (by omega)
            omega
          · omega
        have hlt : Int.natAbs u'.im < n := by
          let m := -u.im
          have hnorm' : u.re * u.re - 3 * m * m = 1 := by grind
          have hs := unit_im_shrink_pos hre_pos (by omega : 0 < m) hnorm'
          have h1 : Int.natAbs u'.im = Int.natAbs (2 * m - u.re) := by
            rw [hu'_im]; have : u.re + 2 * u.im = -(2 * m - u.re) := by omega
            rw [this, Int.natAbs_neg]
          have h2 : Int.natAbs m = n := by rw [← hni]; exact Int.natAbs_neg u.im
          omega
        have hu'_u : IsUnit u' := isUnit_mul hu ⟨etaInv, eta_mul_inv⟩
        rcases ih (Int.natAbs u'.im) hlt u' rfl hre'_pos hu'_u with ⟨ε0, c, hε, hu'eq⟩
        rcases unit_step_etaInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
        refine ⟨ε1, c1, hε1, ?_⟩
        rw [← hstep, ← hu'eq, mul_assoc, eta_mul_inv, mul_one]

/-- Every unit `u` in `Z[√3]` reduces to `ε_0 * c^3` with `ε_0 ∈ {1, 2 + √3, 2 - √3}`. -/
theorem unit_mod_cubes (u : ZSqrt3) (hu : IsUnit u) :
    ∃ ε0 c : ZSqrt3, (ε0 = 1 ∨ ε0 = eta ∨ ε0 = etaInv) ∧ u = ε0 * c ^ 3 := by
  have hnorm : u.re * u.re - 3 * u.im * u.im = 1 := (isUnit_iff_norm_eq_one u).mp hu
  have hre_ne0 : u.re ≠ 0 := by
    intro h0; rw [h0] at hnorm
    have hbb : 0 ≤ u.im * u.im := by have := (Int.natAbs_mul_self (a := u.im)).symm; omega
    have h3 : 3 * u.im * u.im = 3 * (u.im * u.im) := by grind
    omega
  by_cases hre_pos : 0 < u.re
  · exact unit_pos_mod_cubes (Int.natAbs u.im) u rfl hre_pos hu
  · have hneg_u : IsUnit (neg u) := by
      rw [isUnit_iff_norm_eq_one]; unfold norm neg; grind
    rcases unit_pos_mod_cubes (Int.natAbs (neg u).im) (neg u) rfl (by show 0 < -u.re; omega) hneg_u with
      ⟨ε0, c, hε, hneg_eq⟩
    refine ⟨ε0, neg c, hε, ?_⟩
    have hneg_cube : (neg c) ^ 3 = neg (c ^ 3) := by
      rw [pow_three, pow_three]; ext <;> simp only [HMul.hMul, Mul.mul, mul, neg] <;> grind
    rw [hneg_cube]
    have h1 : ε0 * neg (c ^ 3) = neg (ε0 * c ^ 3) := by
      ext <;> simp only [HMul.hMul, Mul.mul, mul, neg] <;> grind
    rw [h1, ← hneg_eq]
    ext <;> simp only [neg] <;> omega

/-! ### 5. Main Theorems: `y^3 + 1 ≠ 3 v^2` (even `v ≠ 0`) and `4 x^2 ≠ 3 y^3 + 3` (even `x ≠ 0`) -/

/-- For even `v`, `1 + v√3` and `1 - v√3` are coprime in `Z[√3]`. -/
theorem coprime_one_pm_v_sqrt3 {v : Int} (hv : 2 ∣ v) :
    Coprime ⟨1, v⟩ ⟨1, -v⟩ := by
  intro d hd1 hd2
  have hsum : Dvd d ⟨2, 0⟩ := by
    have hadd : (⟨1, v⟩ : ZSqrt3) + ⟨1, -v⟩ = ⟨2, 0⟩ := by
      ext <;> simp only [HAdd.hAdd, Add.add, add] <;> grind
    rw [← hadd]; exact dvd_add hd1 hd2
  have hdvd4 : natNorm d ∣ 4 := by
    have := natNorm_dvd_of_dvd hsum
    have h4 : natNorm ⟨2, 0⟩ = 4 := rfl
    rwa [h4] at this
  have hdvd_odd : natNorm d ∣ natNorm ⟨1, v⟩ := natNorm_dvd_of_dvd hd1
  have hodd_norm : natNorm ⟨1, v⟩ % 2 = 1 := by
    rcases hv with ⟨w, rfl⟩
    have hnorm : norm ⟨1, 2 * w⟩ = 1 - 12 * w * w := by unfold norm; grind
    have hmod2 : (1 - 12 * w * w) % 2 = 1 := by
      have : 1 - 12 * w * w = 2 * (-6 * w * w) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; rfl
    unfold natNorm; rw [hnorm]; omega
  have hd_odd : natNorm d % 2 = 1 := by
    rcases hdvd_odd with ⟨k, hk⟩
    have : (natNorm d % 2 * (k % 2)) % 2 = 1 := by rw [← Nat.mul_mod, ← hk]; exact hodd_norm
    rcases (by omega : natNorm d % 2 = 0 ∨ natNorm d % 2 = 1) with h0 | h1
    · rw [h0] at this; simp at this
    · exact h1
  have hd_eq1 : natNorm d = 1 := by
    rcases hdvd4 with ⟨k, hk⟩
    have hle : natNorm d ≤ 4 := by
      cases k with
      | zero => simp at hk
      | succ k' =>
        have hmul := Nat.mul_le_mul_left (natNorm d) (Nat.succ_pos k')
        rw [Nat.mul_one, ← hk] at hmul
        exact hmul
    have : natNorm d = 1 ∨ natNorm d = 3 := by omega
    rcases this with h1 | h3
    · exact h1
    · rw [h3] at hk; omega
  exact (isUnit_iff_natNorm_eq_one d).mpr hd_eq1

/-- `2 * A^3 % 9` can never equal `1`. -/
theorem two_cube_mod9_ne_one (A : Int) : (2 * (A * A * A)) % 9 ≠ 1 := by
  have hmod : (2 * (A * A * A)) % 9 = (2 * ((A % 9) * (A % 9) * (A % 9))) % 9 := by
    let q := A / 9
    let r := A % 9
    have hq : A = 9 * q + r := by have := Int.emod_add_mul_ediv A 9; omega
    have hdiv : (9 : Int) ∣ (2 * (A * A * A) - 2 * (r * r * r)) := by
      refine ⟨2 * q * (81 * q * q + 27 * q * r + 3 * r * r), ?_⟩
      rw [hq]; grind
    rcases hdiv with ⟨k, hk⟩
    have : 2 * (A * A * A) = 9 * k + 2 * (r * r * r) := by omega
    rw [this, Int.mul_add_emod_self_left]
  rw [hmod]
  have hr_ge : 0 ≤ A % 9 := Int.emod_nonneg A (by omega)
  have hr_lt : A % 9 < 9 := Int.emod_lt_of_pos A (by omega)
  have hc : A % 9 = 0 ∨ A % 9 = 1 ∨ A % 9 = 2 ∨ A % 9 = 3 ∨ A % 9 = 4 ∨
            A % 9 = 5 ∨ A % 9 = 6 ∨ A % 9 = 7 ∨ A % 9 = 8 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- **Main Theorem 1**: For all integers `y, v` with `2 ∣ v` and `v ≠ 0`, `y^3 + 1 ≠ 3 * v^2`. -/
theorem cube_add_one_ne_three_sq_even (y v : Int) (hv_even : 2 ∣ v) (hv_ne0 : v ≠ 0) :
    y ^ 3 + 1 ≠ 3 * v ^ 2 := by
  intro heq
  have hy_ne0 : y ≠ 0 := by
    intro h0; rw [h0] at heq
    have h3 : (3 : Int) * v ^ 2 = 1 := by
      have : (0 : Int) ^ 3 = 0 := rfl; omega
    have : (3 * v ^ 2) % 3 = 0 := Int.mul_emod_right 3 _
    omega
  have hprod : (⟨1, v⟩ : ZSqrt3) * ⟨1, -v⟩ = (1 : ZSqrt3) * (ofInt (-y)) ^ 3 := by
    rw [one_mul, ofInt_pow]
    ext
    · simp only [HMul.hMul, Mul.mul, mul, ofInt]
      have hsq : v ^ 2 = v * v := by simp [Int.pow_succ, Int.pow_zero]
      have hcu1 : y ^ 3 = y * y * y := by simp [Int.pow_succ, Int.pow_zero]
      have hcu2 : (-y) ^ 3 = -(y * y * y) := by simp [Int.pow_succ, Int.pow_zero]; grind
      grind
    · simp only [HMul.hMul, Mul.mul, mul, ofInt]; grind
  have hz_pos : 0 < natNorm (ofInt (-y)) := by
    have hne : ofInt (-y) ≠ 0 := by
      intro h0
      have hre0 : -y = 0 := congrArg re h0
      omega
    by_cases h0 : natNorm (ofInt (-y)) = 0
    · exact absurd ((natNorm_eq_zero_iff _).mp h0) hne
    · omega
  have hcop := coprime_one_pm_v_sqrt3 hv_even
  rcases zsqrt3_coprime_mul_eq_cube (natNorm (ofInt (-y))) ⟨1, v⟩ ⟨1, -v⟩ 1 (ofInt (-y))
    rfl hz_pos ⟨1, one_mul 1⟩ hcop hprod with ⟨u, w, hu, hfac⟩
  rcases unit_mod_cubes u hu with ⟨ε0, c, hε, hueq⟩
  -- 1 + v√3 = ε0 * (c * w)^3
  let α := c * w
  have hmain : (⟨1, v⟩ : ZSqrt3) = ε0 * α ^ 3 := by
    rw [hfac, hueq, mul_assoc, ← mul_pow]
  let A := α.re
  let B := α.im
  have hcube_re : (α ^ 3).re = A * A * A + 9 * A * B * B := by
    rw [pow_three]; simp only [HMul.hMul, Mul.mul, mul, A, B]; grind
  have hcube_im : (α ^ 3).im = 3 * A * A * B + 3 * B * B * B := by
    rw [pow_three]; simp only [HMul.hMul, Mul.mul, mul, A, B]; grind
  rcases hε with rfl | rfl | rfl
  · -- Case ε0 = 1: 1 = A * (A^2 + 9 B^2) → A = 1, B = 0 → v = 0!
    rw [one_mul] at hmain
    have h1 : (1 : Int) = A * A * A + 9 * A * B * B := by
      have := congrArg re hmain; rwa [hcube_re] at this
    have hv_eq : v = 3 * A * A * B + 3 * B * B * B := by
      have := congrArg im hmain; rwa [hcube_im] at this
    have hfac1 : A * (A * A + 9 * B * B) = 1 := by grind
    have hA_dvd : Int.natAbs A * Int.natAbs (A * A + 9 * B * B) = 1 := by
      have := congrArg Int.natAbs hfac1
      rwa [Int.natAbs_mul] at this
    have hA1 : Int.natAbs A = 1 := Nat.eq_one_of_mul_eq_one_right hA_dvd
    have hB0 : B = 0 := by
      have hAA : A * A = 1 := by
        have := Int.natAbs_mul_self (a := A)
        rw [hA1] at this; exact this.symm
      have hBB_nn : 0 ≤ B * B := by have := (Int.natAbs_mul_self (a := B)).symm; omega
      have hpos_rhs : 1 ≤ A * A + 9 * B * B := by
        have h9 : 9 * B * B = 9 * (B * B) := by grind
        omega
      have hA_pos : A = 1 := by
        rcases (by omega : A = 1 ∨ A = -1) with h | h
        · exact h
        · rw [h] at hfac1; omega
      rw [hA_pos] at hfac1
      have hBB0 : B * B = 0 := by grind
      by_cases hb : B = 0
      · exact hb
      · exfalso
        have hpos := Int.natAbs_pos.mpr hb
        have := (Int.natAbs_mul_self (a := B)).symm
        have := Nat.mul_pos hpos hpos
        omega
    rw [hB0] at hv_eq
    have : v = 0 := by grind
    exact hv_ne0 this
  · -- Case ε0 = 2 + √3: real part gives 1 ≡ 2 * A^3 (mod 9), impossible!
    have hre1 : (1 : Int) = 2 * (α ^ 3).re + 3 * (α ^ 3).im := by
      have h0 : (1 : Int) = (eta * α ^ 3).re := congrArg re hmain
      have h2 : (eta * α ^ 3).re = 2 * (α ^ 3).re + 3 * (α ^ 3).im := by
        show 2 * (α ^ 3).re + 3 * 1 * (α ^ 3).im = 2 * (α ^ 3).re + 3 * (α ^ 3).im; grind
      exact h0.trans h2
    rw [hcube_re, hcube_im] at hre1
    have hmod9 : (2 * (A * A * A)) % 9 = 1 := by
      have : 2 * (A * A * A) = 9 * (-2 * A * B * B - A * A * B - B * B * B) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; rfl
    exact two_cube_mod9_ne_one A hmod9
  · -- Case ε0 = 2 - √3: real part gives 1 ≡ 2 * A^3 (mod 9), impossible!
    have hre1 : (1 : Int) = 2 * (α ^ 3).re - 3 * (α ^ 3).im := by
      have h0 : (1 : Int) = (etaInv * α ^ 3).re := congrArg re hmain
      have h2 : (etaInv * α ^ 3).re = 2 * (α ^ 3).re - 3 * (α ^ 3).im := by
        show 2 * (α ^ 3).re + 3 * (-1) * (α ^ 3).im = 2 * (α ^ 3).re - 3 * (α ^ 3).im; grind
      exact h0.trans h2
    rw [hcube_re, hcube_im] at hre1
    have hmod9 : (2 * (A * A * A)) % 9 = 1 := by
      have : 2 * (A * A * A) = 9 * (-2 * A * B * B + A * A * B + B * B * B) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; rfl
    exact two_cube_mod9_ne_one A hmod9

/-- **Main Theorem 2 (Completing `W_3(a_0) = 4 a_0^2 - 3` Cubic Exclusion)**:
    for all integers `x, y` with `2 ∣ x` and `x ≠ 0`, `4 * x^2 ≠ 3 * y^3 + 3`.
    Equivalently, `W_3(a_0) = 4 a_0^2 - 3 ≠ 3 * y^3` for every nonzero even `a_0`. -/
theorem four_sq_ne_three_cube_add_three (x y : Int) (hx_even : 2 ∣ x) (hx_ne0 : x ≠ 0) :
    4 * x ^ 2 ≠ 3 * y ^ 3 + 3 := by
  intro heq
  rcases hx_even with ⟨u, rfl⟩
  have h16 : 16 * u ^ 2 = 3 * (y ^ 3 + 1) := by
    have : 4 * (2 * u) ^ 2 = 16 * u ^ 2 := by simp [Int.pow_succ, Int.pow_zero]; grind
    omega
  -- 3 ∣ 16 * u^2 → 3 ∣ u
  have h3u : (3 : Int) ∣ u := by
    have hmod : (16 * (u * u)) % 3 = 0 := by
      have hsq : u ^ 2 = u * u := by simp [Int.pow_succ, Int.pow_zero]
      rw [← hsq, h16, Int.mul_emod_right]
    have hmod2 : (u % 3 * (u % 3)) % 3 = 0 := by
      have h1 : (16 * (u * u)) % 3 = (u * u) % 3 := by
        have : 16 * (u * u) = 3 * (5 * (u * u)) + (u * u) := by grind
        rw [this, Int.mul_add_emod_self_left]
      rw [h1, Int.mul_emod] at hmod
      exact hmod
    rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with h0 | h1 | h2
    · exact ⟨u / 3, by omega⟩
    · rw [h1] at hmod2; simp at hmod2
    · rw [h2] at hmod2; simp at hmod2
  rcases h3u with ⟨w, rfl⟩
  have hw_ne0 : w ≠ 0 := by intro h0; subst h0; exact hx_ne0 rfl
  have hv_eq : y ^ 3 + 1 = 3 * (4 * w) ^ 2 := by
    have h1 : 16 * (3 * w) ^ 2 = 3 * (3 * (4 * w) ^ 2) := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    omega
  exact cube_add_one_ne_three_sq_even y (4 * w) ⟨2 * w, by omega⟩ (by omega) hv_eq

#print axioms zsqrt3_euclid_div
#print axioms zsqrt3_coprime_mul_eq_cube
#print axioms unit_mod_cubes
#print axioms cube_add_one_ne_three_sq_even
#print axioms four_sq_ne_three_cube_add_three

end ZSqrt3

end ChebyshevCubicComplete
