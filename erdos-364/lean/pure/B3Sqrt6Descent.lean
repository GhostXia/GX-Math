/-
  B3Sqrt6Descent.lean
  -------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Entry 048: the (b, s) = (3, 5) and (3, 23) kernel pairs of the Erdős 364 endpoint
  equation, a Z[√6] norm-descent setup, and exact corrections to the raw-equation reading.

  Main findings formalized here:
  1. The raw `(3, 5)` equation `27 t^2 = 25 a^3 + 2` is NOT empty: `(a, t) = (1, 1)` and
     `(1, -1)` are positive/nonzero integer solutions.
  2. In the actual endpoint reduction (Entry 013), a `CubePairSolution` forces
     `b % 8 = 5 ∨ b % 8 = 1`; hence `b = 3` is inadmissible. Both kernel pairs
     `(3, 5)` and `(3, 23)` are therefore not genuine endpoint branches.
  3. For the Z[√6] attempt we set up the ring, its norm, the ramified prime `P = 3 + √6`,
     the unit `ε = 5 + 2√6`, and the splitting elements `1 + √6` (norm -5) and
     `1 + 2√6` (norm -23). For `27 t^2 = s^2 a^3 + 2` we prove unconditionally
     `N(9t + √6) = 3 s^2 a^3` and the factorization `9t + √6 = P * ((9t-2) + (1-3t)√6)`.
  4. The coefficient of `√6` in `(A + B√6)(x + y√6)^3` is the cubic form
     `B x^3 + 3 A x^2 y + 18 B x y^2 + 6 A y^3`.
     The 12 possible descent parameters `(A, B) = P * η * δ^2` (η ∈ {1, ε, ε^2},
     δ a prime over s) split into 8 forms whose values are never `1 mod 9` (they are
     `0, 4, 5 mod 9`) and 4 surviving forms (`A ≡ 0 mod 9`, `B ≡ 1 mod 9`) that reduce
     to `x^3 mod 9`.
  5. Conditional on the not-yet-formalized UFD cube-square factorization
     `β = η * γ^3 * δ^2` in Z[√6], any solution of the `s = 5` equation satisfies one
     of the two surviving Thue equations `x^3 + 27x^2y + 18xy^2 + 54y^3 = 1` or
     `1297x^3 + 9531x^2y + 23346xy^2 + 19062y^3 = 1`; for `s = 23` the residuals are
     `37x^3 + 297x^2y + 666xy^2 + 594y^3 = 1` and
     `1657x^3 + 12177x^2y + 29826xy^2 + 24354y^3 = 1`.
     The UFD factorization hypothesis itself is NOT proved in this file. The `s = 5`
     residual forms contain the explicit solution, while the `s = 23` residual forms
     remain open.
-/

namespace B3Sqrt6Descent

structure ZSqrt6 where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace ZSqrt6

def zero : ZSqrt6 := ⟨0, 0⟩
def one : ZSqrt6 := ⟨1, 0⟩
def ofInt (n : Int) : ZSqrt6 := ⟨n, 0⟩

def add (x y : ZSqrt6) : ZSqrt6 := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : ZSqrt6) : ZSqrt6 := ⟨-x.re, -x.im⟩
def sub (x y : ZSqrt6) : ZSqrt6 := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : ZSqrt6) : ZSqrt6 :=
  ⟨x.re * y.re + 6 * x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : ZSqrt6) : ZSqrt6 := ⟨x.re, -x.im⟩
def norm (x : ZSqrt6) : Int := x.re * x.re - 6 * x.im * x.im
def natNorm (x : ZSqrt6) : Nat := Int.natAbs (norm x)

def pow (x : ZSqrt6) : Nat → ZSqrt6
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero ZSqrt6 := ⟨zero⟩
instance : One ZSqrt6 := ⟨one⟩
instance : Add ZSqrt6 := ⟨add⟩
instance : Neg ZSqrt6 := ⟨neg⟩
instance : Sub ZSqrt6 := ⟨sub⟩
instance : Mul ZSqrt6 := ⟨mul⟩
instance : HPow ZSqrt6 Nat ZSqrt6 := ⟨pow⟩

@[ext] theorem ext {x y : ZSqrt6} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

theorem mul_comm (x y : ZSqrt6) : x * y = y * x := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul] <;> grind

theorem one_mul (x : ZSqrt6) : (1 : ZSqrt6) * x = x := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, OfNat.ofNat, One.one, one] <;> grind

theorem mul_one (x : ZSqrt6) : x * (1 : ZSqrt6) = x := by
  rw [mul_comm, one_mul]

theorem add_comm (x y : ZSqrt6) : x + y = y + x := by
  ext <;> simp only [HAdd.hAdd, Add.add, add] <;> grind

theorem add_assoc (x y z : ZSqrt6) : (x + y) + z = x + (y + z) := by
  ext <;> simp only [HAdd.hAdd, Add.add, add] <;> grind

theorem mul_assoc (x y z : ZSqrt6) : (x * y) * z = x * (y * z) := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul] <;> grind

theorem mul_add (x y z : ZSqrt6) : x * (y + z) = x * y + x * z := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add, add] <;> grind

theorem add_mul (x y z : ZSqrt6) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem mul_sub (x y z : ZSqrt6) : x * (y - z) = x * y - x * z := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, HSub.hSub, Sub.sub, sub] <;> grind

theorem pow_zero (x : ZSqrt6) : x ^ 0 = 1 := rfl

theorem pow_succ (x : ZSqrt6) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl

theorem pow_one (x : ZSqrt6) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]

theorem pow_two (x : ZSqrt6) : x ^ 2 = x * x := by rw [pow_succ, pow_one]

theorem pow_three (x : ZSqrt6) : x ^ 3 = x * x * x := by rw [pow_succ, pow_two]

theorem ofInt_mul (a b : Int) : ofInt a * ofInt b = ofInt (a * b) := by
  ext <;> simp only [ofInt, HMul.hMul, Mul.mul, mul] <;> grind

theorem norm_mul (x y : ZSqrt6) : norm (x * y) = norm x * norm y := by
  unfold norm
  simp only [HMul.hMul, Mul.mul, mul]
  grind

theorem mul_conj (x : ZSqrt6) : x * conj x = ⟨norm x, 0⟩ := by
  ext
  · simp only [HMul.hMul, Mul.mul, mul, conj, norm, HAdd.hAdd, Add.add]
    grind
  · simp only [HMul.hMul, Mul.mul, mul, conj, HAdd.hAdd, Add.add]
    grind

/-- The fixed factor `P = 3 + √6` of norm 3. -/
def P : ZSqrt6 := ⟨3, 1⟩
/-- The fundamental unit `ε = 5 + 2√6` of norm 1. -/
def eps : ZSqrt6 := ⟨5, 2⟩
def epsInv : ZSqrt6 := ⟨5, -2⟩
/-- A prime above 5: `N(1 + √6) = -5`. -/
def pi5 : ZSqrt6 := ⟨1, 1⟩
/-- A prime above 23: `N(1 + 2√6) = -23`. -/
def pi23 : ZSqrt6 := ⟨1, 2⟩

theorem norm_P : norm P = 3 := by decide
theorem norm_eps : norm eps = 1 := by decide
theorem norm_epsInv : norm epsInv = 1 := by decide
theorem norm_pi5 : norm pi5 = -5 := by decide
theorem norm_pi23 : norm pi23 = -23 := by decide

theorem eps_mul_inv : eps * epsInv = 1 := by
  ext <;> simp only [eps, epsInv, HMul.hMul, Mul.mul, mul, OfNat.ofNat] <;> decide

theorem P_sq : P ^ 2 = ofInt 3 * eps := by
  rw [pow_two]
  ext <;> simp only [P, eps, ofInt, HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add] <;> decide

theorem pi5_mul_conj : pi5 * conj pi5 = ofInt (-5) := by
  rw [mul_conj, norm_pi5]; rfl

theorem pi23_mul_conj : pi23 * conj pi23 = ofInt (-23) := by
  rw [mul_conj, norm_pi23]; rfl

/-- `α_t = 9t + √6`; its norm is the left side of the `b = 3` endpoint equation. -/
def alpha (t : Int) : ZSqrt6 := ⟨9 * t, 1⟩

/-- `β_t = α_t / P = (9t - 2) + (1 - 3t)√6`. -/
def beta (t : Int) : ZSqrt6 := ⟨9 * t - 2, 1 - 3 * t⟩

theorem alpha_eq_P_mul_beta (t : Int) : alpha t = P * beta t := by
  ext
  · simp only [alpha, beta, P, HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add]
    grind
  · simp only [alpha, beta, P, HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add]
    grind

theorem norm_alpha {a s t : Int} (heq : 27 * t ^ 2 = s ^ 2 * a ^ 3 + 2) :
    norm (alpha t) = 3 * s ^ 2 * a ^ 3 := by
  unfold norm alpha
  simp only [Int.pow_succ, Int.pow_zero]
  grind

theorem norm_beta {a s t : Int} (heq : 27 * t ^ 2 = s ^ 2 * a ^ 3 + 2) :
    norm (beta t) = s ^ 2 * a ^ 3 := by
  unfold norm beta
  simp only [Int.pow_succ, Int.pow_zero]
  grind

/-- The imaginary part of `(A + B√6)(x + y√6)^3`. -/
def thueForm (A B x y : Int) : Int :=
  B * x ^ 3 + 3 * A * x ^ 2 * y + 18 * B * x * y ^ 2 + 6 * A * y ^ 3

theorem cube_expr (x y : Int) :
    (⟨x, y⟩ : ZSqrt6) ^ 3 = ⟨x ^ 3 + 18 * x * y ^ 2, 3 * x ^ 2 * y + 6 * y ^ 3⟩ := by
  rw [pow_three]
  ext
  · simp only [HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add, OfNat.ofNat]
    grind
  · simp only [HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add, OfNat.ofNat]
    grind

theorem im_mul_cube (A B x y : Int) :
    (((⟨A, B⟩ : ZSqrt6) * (⟨x, y⟩ : ZSqrt6) ^ 3).im) = thueForm A B x y := by
  rw [cube_expr]
  unfold thueForm
  simp only [HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add]
  grind


theorem pow_emod_nine (x : Int) : ∀ n : Nat, x ^ n % 9 = (x % 9) ^ n % 9 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, Int.mul_emod, ih, Int.emod_emod, ← Int.mul_emod]

theorem cube_mod9_int (x : Int) : x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have hx0 : 0 ≤ x % 9 := Int.emod_nonneg x (by decide)
  have hx9 : x % 9 < 9 := Int.emod_lt_of_pos x (by decide)
  have hpow := pow_emod_nine x 3
  rw [hpow]
  have hx : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨
      x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  rcases hx with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

theorem thueForm_emod9 (A B x y : Int) :
    thueForm A B x y % 9 =
      (B % 9 * (x % 9) ^ 3 + 3 * (A % 9) * (x % 9) ^ 2 * (y % 9) +
        18 * (B % 9) * (x % 9) * (y % 9) ^ 2 +
        6 * (A % 9) * (y % 9) ^ 3) % 9 := by
  unfold thueForm
  simp only [Int.add_emod, Int.mul_emod, pow_emod_nine, Int.emod_emod]


private theorem emod_eq_of_sub_dvd {a b m : Int} (h : m ∣ a - b) : a % m = b % m := by
  rcases h with ⟨k, hk⟩
  have ha : a = b + m * k := by omega
  rw [ha, Int.add_emod, Int.mul_emod_right]
  simp only [Int.add_zero, Int.emod_emod]

theorem thueForm_mod9_killed {A B : Int} (hA : A % 9 = 3 ∨ A % 9 = 6)
    (hB : B % 9 = 4 ∨ B % 9 = 5) (x y : Int) : thueForm A B x y % 9 ≠ 1 := by
  have h3A : (3 : Int) ∣ A := by
    rw [Int.dvd_iff_emod_eq_zero]
    rcases hA with h | h <;> omega
  rcases h3A with ⟨k, rfl⟩
  have hmod : thueForm (3 * k) B x y % 9 = (B * x ^ 3) % 9 := by
    apply emod_eq_of_sub_dvd
    unfold thueForm
    refine ⟨k * x ^ 2 * y + 2 * B * x * y ^ 2 + 2 * k * y ^ 3, ?_⟩
    grind
  rw [hmod]
  rcases hB with hB | hB
  · rw [Int.mul_emod, hB]
    rcases cube_mod9_int x with hx | hx | hx <;> rw [hx] <;> decide
  · rw [Int.mul_emod, hB]
    rcases cube_mod9_int x with hx | hx | hx <;> rw [hx] <;> decide

theorem thueForm_ne_one_of_mod9_killed {A B : Int} (hA : A % 9 = 3 ∨ A % 9 = 6)
    (hB : B % 9 = 4 ∨ B % 9 = 5) (x y : Int) : thueForm A B x y ≠ 1 := by
  intro heq
  have h9 : thueForm A B x y % 9 = 1 := by rw [heq]; decide
  exact thueForm_mod9_killed hA hB x y h9

theorem thueForm_mod9_survivor {A B x y : Int} (hA : A % 9 = 0) (hB : B % 9 = 1) :
    thueForm A B x y % 9 = x ^ 3 % 9 := by
  have h3A : (3 : Int) ∣ A := by
    rw [Int.dvd_iff_emod_eq_zero]; omega
  have hmod : thueForm A B x y % 9 = (B * x ^ 3) % 9 := by
    apply emod_eq_of_sub_dvd
    rcases h3A with ⟨k, rfl⟩
    unfold thueForm
    refine ⟨k * x ^ 2 * y + 2 * B * x * y ^ 2 + 2 * k * y ^ 3, ?_⟩
    grind
  rw [hmod, Int.mul_emod, hB, Int.one_mul, Int.emod_emod]

end ZSqrt6


/-! ### Forced residues, the `(3, 5)` counterexample, and the conditional Thue residuals -/

/-- The two forced residue classes of Entry 013 for `(a, b)`. -/
def ForcedResidue (a b : Nat) : Prop :=
  (a % 8 = 3 ∧ b % 8 = 5) ∨ (a % 8 = 7 ∧ b % 8 = 1)

theorem forcedResidue_b_mod8 {a b : Nat} (h : ForcedResidue a b) :
    b % 8 = 5 ∨ b % 8 = 1 := by
  rcases h with ⟨_, hb⟩ | ⟨_, hb⟩
  · exact Or.inl hb
  · exact Or.inr hb

/-- No forced residue class has `b = 3`: both `(3, 5)` and `(3, 23)` are inadmissible. -/
theorem no_forcedResidue_of_b_eq_three (a : Nat) : ¬ ForcedResidue a 3 := by
  unfold ForcedResidue
  omega

/-- The raw `(3, 5)` equation has the positive solution `(a, t) = (1, 1)`. -/
theorem b3_s5_has_positive_solution :
    ∃ a t : Int, 0 < a ∧ 27 * t ^ 2 = 25 * a ^ 3 + 2 :=
  ⟨1, 1, by decide, by decide⟩

/-- The raw `(3, 5)` solution is not in a forced residue class. -/
theorem b3_s5_solution_not_forcedResidue : ¬ ForcedResidue 1 3 := by
  unfold ForcedResidue
  decide

/-- The six descent parameters `P * η * δ^2` for `s = 5`. -/
def IsDescentParameter5 (A B : Int) : Prop :=
  (A = 33 ∧ B = 13) ∨ (A = 321 ∧ B = 131) ∨ (A = 3177 ∧ B = 1297) ∨
    (A = 9 ∧ B = 1) ∨ (A = 57 ∧ B = 23) ∨ (A = 561 ∧ B = 229)

/-- The six descent parameters `P * η * δ^2` for `s = 23`. -/
def IsDescentParameter23 (A B : Int) : Prop :=
  (A = 99 ∧ B = 37) ∨ (A = 939 ∧ B = 383) ∨ (A = 9291 ∧ B = 3793) ∨
    (A = 51 ∧ B = 13) ∨ (A = 411 ∧ B = 167) ∨ (A = 4059 ∧ B = 1657)

theorem b3_s5_forms_of_descent {t : Int}
    (hdes : ∃ A B x y : Int, IsDescentParameter5 A B ∧
      ZSqrt6.alpha t = (⟨A, B⟩ : ZSqrt6) * (⟨x, y⟩ : ZSqrt6) ^ 3) :
    ∃ x y : Int, ZSqrt6.thueForm 9 1 x y = 1 ∨ ZSqrt6.thueForm 3177 1297 x y = 1 := by
  rcases hdes with ⟨A, B, x, y, hK, hα⟩
  have him : ZSqrt6.thueForm A B x y = 1 := by
    have h := congrArg ZSqrt6.im hα
    rw [ZSqrt6.im_mul_cube] at h
    simpa [ZSqrt6.alpha] using h.symm
  rcases hK with h | h | h | h | h | h
  · rcases h with ⟨rfl, rfl⟩
    exfalso
    exact ZSqrt6.thueForm_ne_one_of_mod9_killed (A := 33) (B := 13) (by decide) (by decide) x y him
  · rcases h with ⟨rfl, rfl⟩
    exfalso
    exact ZSqrt6.thueForm_ne_one_of_mod9_killed (A := 321) (B := 131) (by decide) (by decide) x y him
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨x, y, Or.inr him⟩
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨x, y, Or.inl him⟩
  · rcases h with ⟨rfl, rfl⟩
    exfalso
    exact ZSqrt6.thueForm_ne_one_of_mod9_killed (A := 57) (B := 23) (by decide) (by decide) x y him
  · rcases h with ⟨rfl, rfl⟩
    exfalso
    exact ZSqrt6.thueForm_ne_one_of_mod9_killed (A := 561) (B := 229) (by decide) (by decide) x y him

theorem b3_s23_forms_of_descent {t : Int}
    (hdes : ∃ A B x y : Int, IsDescentParameter23 A B ∧
      ZSqrt6.alpha t = (⟨A, B⟩ : ZSqrt6) * (⟨x, y⟩ : ZSqrt6) ^ 3) :
    ∃ x y : Int, ZSqrt6.thueForm 99 37 x y = 1 ∨ ZSqrt6.thueForm 4059 1657 x y = 1 := by
  rcases hdes with ⟨A, B, x, y, hK, hα⟩
  have him : ZSqrt6.thueForm A B x y = 1 := by
    have h := congrArg ZSqrt6.im hα
    rw [ZSqrt6.im_mul_cube] at h
    simpa [ZSqrt6.alpha] using h.symm
  rcases hK with h | h | h | h | h | h
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨x, y, Or.inl him⟩
  · rcases h with ⟨rfl, rfl⟩
    exfalso
    exact ZSqrt6.thueForm_ne_one_of_mod9_killed (A := 939) (B := 383) (by decide) (by decide) x y him
  · rcases h with ⟨rfl, rfl⟩
    exfalso
    exact ZSqrt6.thueForm_ne_one_of_mod9_killed (A := 9291) (B := 3793) (by decide) (by decide) x y him
  · rcases h with ⟨rfl, rfl⟩
    exfalso
    exact ZSqrt6.thueForm_ne_one_of_mod9_killed (A := 51) (B := 13) (by decide) (by decide) x y him
  · rcases h with ⟨rfl, rfl⟩
    exfalso
    exact ZSqrt6.thueForm_ne_one_of_mod9_killed (A := 411) (B := 167) (by decide) (by decide) x y him
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨x, y, Or.inr him⟩


/-- The eight mod-9-obstructed descent parameters. -/
def IsKilledDescentParameter (A B : Int) : Prop :=
  (A = 33 ∧ B = 13) ∨ (A = 321 ∧ B = 131) ∨ (A = 57 ∧ B = 23) ∨ (A = 561 ∧ B = 229) ∨
    (A = 939 ∧ B = 383) ∨ (A = 9291 ∧ B = 3793) ∨ (A = 51 ∧ B = 13) ∨ (A = 411 ∧ B = 167)

theorem no_solution_of_killed_descent_parameter {A B x y : Int}
    (hK : IsKilledDescentParameter A B) (heq : ZSqrt6.thueForm A B x y = 1) : False := by
  rcases hK with h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl, rfl⟩ <;>
    exact ZSqrt6.thueForm_ne_one_of_mod9_killed (by decide) (by decide) x y heq

#print axioms ZSqrt6.thueForm_mod9_survivor
#print axioms ZSqrt6.thueForm_ne_one_of_mod9_killed
#print axioms no_solution_of_killed_descent_parameter


/-- The six parameters for `s = 5` are exactly the products `P * η * δ^2`
    with `η ∈ {1, ε, ε^2}` and `δ ∈ {1 + √6, 1 - √6}`. -/
theorem isDescentParameter5_of_unit_delta :
    ∀ η : ZSqrt6, (η = 1 ∨ η = ZSqrt6.eps ∨ η = ZSqrt6.eps ^ 2) →
      ∀ δ : ZSqrt6, (δ = ⟨(1 : Int), (1 : Int)⟩ ∨ δ = ⟨(1 : Int), (-1 : Int)⟩) →
        IsDescentParameter5 (ZSqrt6.P * η * δ ^ 2).re (ZSqrt6.P * η * δ ^ 2).im := by
  intro η hη δ hδ
  rcases hη with rfl | rfl | rfl <;> rcases hδ with rfl | rfl <;>
    simp only [IsDescentParameter5, ZSqrt6.P, ZSqrt6.eps, HMul.hMul, Mul.mul, ZSqrt6.mul,
      HPow.hPow, ZSqrt6.pow, OfNat.ofNat, One.one, ZSqrt6.one, HAdd.hAdd, Add.add] <;> decide

/-- The six parameters for `s = 23` are exactly the products `P * η * δ^2`
    with `η ∈ {1, ε, ε^2}` and `δ ∈ {1 + 2√6, 1 - 2√6}`. -/
theorem isDescentParameter23_of_unit_delta :
    ∀ η : ZSqrt6, (η = 1 ∨ η = ZSqrt6.eps ∨ η = ZSqrt6.eps ^ 2) →
      ∀ δ : ZSqrt6, (δ = ⟨(1 : Int), (2 : Int)⟩ ∨ δ = ⟨(1 : Int), (-2 : Int)⟩) →
        IsDescentParameter23 (ZSqrt6.P * η * δ ^ 2).re (ZSqrt6.P * η * δ ^ 2).im := by
  intro η hη δ hδ
  rcases hη with rfl | rfl | rfl <;> rcases hδ with rfl | rfl <;>
    simp only [IsDescentParameter23, ZSqrt6.P, ZSqrt6.eps, HMul.hMul, Mul.mul, ZSqrt6.mul,
      HPow.hPow, ZSqrt6.pow, OfNat.ofNat, One.one, ZSqrt6.one, HAdd.hAdd, Add.add] <;> decide

/-- Conditional reduction with the unit/prime form of the descent input. -/
theorem b3_s5_forms_of_unit_descent {t : Int}
    (hdes : ∃ η δ x : ZSqrt6,
      (η = 1 ∨ η = ZSqrt6.eps ∨ η = ZSqrt6.eps ^ 2) ∧
      (δ = ⟨(1 : Int), (1 : Int)⟩ ∨ δ = ⟨(1 : Int), (-1 : Int)⟩) ∧
      ZSqrt6.alpha t = ZSqrt6.P * η * δ ^ 2 * x ^ 3) :
    ∃ x y : Int, ZSqrt6.thueForm 9 1 x y = 1 ∨ ZSqrt6.thueForm 3177 1297 x y = 1 := by
  rcases hdes with ⟨η, δ, x, hη, hδ, hα⟩
  have hlist := isDescentParameter5_of_unit_delta η hη δ hδ
  let K : ZSqrt6 := ZSqrt6.P * η * δ ^ 2
  have hK : IsDescentParameter5 K.re K.im := hlist
  have hα' : ZSqrt6.alpha t = (⟨K.re, K.im⟩ : ZSqrt6) * x ^ 3 := by
    simpa [K] using hα
  exact b3_s5_forms_of_descent ⟨K.re, K.im, x.re, x.im, hK, hα'⟩

theorem b3_s23_forms_of_unit_descent {t : Int}
    (hdes : ∃ η δ x : ZSqrt6,
      (η = 1 ∨ η = ZSqrt6.eps ∨ η = ZSqrt6.eps ^ 2) ∧
      (δ = ⟨(1 : Int), (2 : Int)⟩ ∨ δ = ⟨(1 : Int), (-2 : Int)⟩) ∧
      ZSqrt6.alpha t = ZSqrt6.P * η * δ ^ 2 * x ^ 3) :
    ∃ x y : Int, ZSqrt6.thueForm 99 37 x y = 1 ∨ ZSqrt6.thueForm 4059 1657 x y = 1 := by
  rcases hdes with ⟨η, δ, x, hη, hδ, hα⟩
  have hlist := isDescentParameter23_of_unit_delta η hη δ hδ
  let K : ZSqrt6 := ZSqrt6.P * η * δ ^ 2
  have hK : IsDescentParameter23 K.re K.im := hlist
  have hα' : ZSqrt6.alpha t = (⟨K.re, K.im⟩ : ZSqrt6) * x ^ 3 := by
    simpa [K] using hα
  exact b3_s23_forms_of_descent ⟨K.re, K.im, x.re, x.im, hK, hα'⟩

#print axioms ZSqrt6.norm_alpha
#print axioms ZSqrt6.norm_beta
#print axioms ZSqrt6.alpha_eq_P_mul_beta
#print axioms ZSqrt6.im_mul_cube
#print axioms ZSqrt6.thueForm_mod9_killed
#print axioms b3_s5_has_positive_solution
#print axioms no_forcedResidue_of_b_eq_three
#print axioms b3_s5_forms_of_descent
#print axioms b3_s23_forms_of_descent
#print axioms isDescentParameter5_of_unit_delta
#print axioms isDescentParameter23_of_unit_delta
#print axioms b3_s5_forms_of_unit_descent
#print axioms b3_s23_forms_of_unit_descent

end B3Sqrt6Descent
