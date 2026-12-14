/-
  B7Sqrt14Descent.lean
  --------------------
  Entry 049 (partial): descent for the `(b, s) = (7, 11)` and `(7, 25)` branches of the
  Erdős 364 endpoint equation
    `343 * t^2 = 121 * a^3 + 2`,      `343 * t^2 = 625 * a^3 + 2`.

  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Multiplying by 7 gives `(49 t)^2 - 14 = 7 a^3 s^2`, i.e. in `Z[√14]`
    `Norm (49 t + √14) = 7 s^2 a^3`.
  Fixed factorisations in `Z[√14]`:
    `7 = (7 + 2√14)(7 - 2√14) / (-1)`,  `Norm(7 + 2√14) = -7`,
    `11 = (5 + √14)(5 - √14)`,          `Norm(5 ± √14) = 11`,
    `5 = (3 + √14)(√14 - 3)`,           `Norm(3 ± √14) = -5`,
    `ε = 15 + 4√14` has `Norm ε = 1`.

  What is proved unconditionally below:
  1. The elementary congruences: `t` odd, `a ≡ 5 (mod 8)`, `7 ∤ a`, `t ≡ ±1 (mod 11)`
     (s = 11) and `t ≡ ±2 (mod 5)` (s = 25).
  2. Explicit factorisations `49t + √14 = π * Q^m * β` with fixed `π, Q` and explicit
     integral `β`, whose norm is `-a^3` (s = 11) or `(5a)^3` (s = 25); the only common
     divisors of `β` and its conjugate are units.
  3. Conditional on the explicit hypothesis `CubeExtraction` (the unique-factorisation
     step of `Z[√14]`, which is true because the class number is one but is NOT proved
     here), the unit cosets reduce the branches to 12 explicit cubic Thue equations.
     Eight of these have no integer solution by a congruence modulo 9; the remaining four
     are displayed in the reduction theorems.  Whether these four equations have any
     integer solution is not settled here.

  Main theorems:
  - `s11_reduction_to_two_thue`, `s25_reduction_to_two_thue` (conditional on `CubeExtraction`)
  - the eight mod-9 exclusion theorems `no_form_...` (unconditional)
  - `s11_fixed_factorization`, `s25_fixed_factorization` (unconditional)
-/

namespace B7Sqrt14Descent

@[ext]
structure Z14 where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace Z14

def zero : Z14 := ⟨0, 0⟩
def one : Z14 := ⟨1, 0⟩
def add (x y : Z14) : Z14 := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : Z14) : Z14 := ⟨-x.re, -x.im⟩
def sub (x y : Z14) : Z14 := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : Z14) : Z14 :=
  ⟨x.re * y.re + 14 * x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : Z14) : Z14 := ⟨x.re, -x.im⟩
def norm (x : Z14) : Int := x.re * x.re - 14 * x.im * x.im

def pow (x : Z14) : Nat → Z14
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero Z14 := ⟨zero⟩
instance : One Z14 := ⟨one⟩
instance : Add Z14 := ⟨add⟩
instance : Neg Z14 := ⟨neg⟩
instance : Sub Z14 := ⟨sub⟩
instance : Mul Z14 := ⟨mul⟩
instance : HPow Z14 Nat Z14 := ⟨pow⟩

local macro "z14_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    Neg.neg, OfNat.ofNat, Zero.zero, One.one, mul, add, sub, neg, zero, one, conj,
    norm, pow] <;> grind))

theorem mul_comm (x y : Z14) : x * y = y * x := by z14_ring
theorem mul_assoc (x y z : Z14) : (x * y) * z = x * (y * z) := by z14_ring
theorem one_mul (x : Z14) : (1 : Z14) * x = x := by z14_ring
theorem mul_one (x : Z14) : x * (1 : Z14) = x := by rw [mul_comm, one_mul]
theorem zero_mul (x : Z14) : (0 : Z14) * x = 0 := by z14_ring
theorem mul_zero (x : Z14) : x * (0 : Z14) = 0 := by rw [mul_comm, zero_mul]
theorem mul_add (x y z : Z14) : x * (y + z) = x * y + x * z := by z14_ring
theorem add_mul (x y z : Z14) : (x + y) * z = x * z + y * z := by z14_ring
theorem mul_sub (x y z : Z14) : x * (y - z) = x * y - x * z := by z14_ring
theorem sub_mul (x y z : Z14) : (x - y) * z = x * z - y * z := by z14_ring
theorem add_comm (x y : Z14) : x + y = y + x := by z14_ring
theorem add_assoc (x y z : Z14) : (x + y) + z = x + (y + z) := by z14_ring
theorem sub_add_cancel (x y : Z14) : (x - y) + y = x := by z14_ring

theorem pow_zero (x : Z14) : x ^ 0 = 1 := rfl
theorem pow_succ (x : Z14) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : Z14) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]
theorem pow_two (x : Z14) : x ^ 2 = x * x := by rw [pow_succ, pow_one]
theorem pow_three (x : Z14) : x ^ 3 = x * x * x := by rw [pow_succ, pow_two]

theorem norm_mul (x y : Z14) : norm (x * y) = norm x * norm y := by
  simp only [norm, HMul.hMul, Mul.mul, mul]
  grind

theorem norm_one : norm (1 : Z14) = 1 := by decide
theorem norm_zero : norm (0 : Z14) = 0 := by decide

theorem mul_conj (x : Z14) : x * conj x = ⟨norm x, 0⟩ := by z14_ring

theorem norm_conj (x : Z14) : norm (conj x) = norm x := by
  unfold norm conj; grind

/-- `Dvd a b` means `b = a * c` for some `c ∈ Z[√14]`. -/
def Dvd (a b : Z14) : Prop := ∃ c : Z14, b = a * c

/-- Units are characterised by `Norm = ±1`. -/
def IsUnit (u : Z14) : Prop := norm u = 1 ∨ norm u = -1

theorem norm_dvd_of_dvd {a b : Z14} (h : Dvd a b) : norm a ∣ norm b := by
  rcases h with ⟨c, rfl⟩
  exact ⟨norm c, norm_mul a c⟩

theorem isUnit_mul {u v : Z14} (hu : IsUnit u) (hv : IsUnit v) : IsUnit (u * v) := by
  unfold IsUnit at hu hv ⊢
  rw [norm_mul]
  rcases hu with h | h <;> rcases hv with h' | h' <;> rw [h, h'] <;> decide

/-- `Primitive β`: every common divisor of `β` and its conjugate is a unit. -/
def Primitive (b : Z14) : Prop :=
  ∀ d : Z14, Dvd d b → Dvd d (conj b) → IsUnit d

end Z14

local macro "z14_ring" : tactic =>
  `(tactic| (ext <;> simp only [Z14.mul, Z14.add, Z14.sub, Z14.neg, Z14.conj, Z14.norm,
    Z14.zero, Z14.one, Z14.pow, HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    Neg.neg, OfNat.ofNat, Zero.zero, One.one] <;> grind))

open Z14

def pi7 : Z14 := ⟨7, 2⟩
def pi7Conj : Z14 := ⟨7, -2⟩
def eps : Z14 := ⟨15, 4⟩
def epsInv : Z14 := ⟨15, -4⟩
def eps2 : Z14 := ⟨449, 120⟩
def q11p : Z14 := ⟨5, 1⟩
def q11m : Z14 := ⟨5, -1⟩
def q5p : Z14 := ⟨3, 1⟩
def q5m : Z14 := ⟨3, -1⟩
def sqrt14 : Z14 := ⟨0, 1⟩

theorem norm_pi7 : Z14.norm pi7 = -7 := by
  unfold Z14.norm pi7; decide
theorem norm_pi7Conj : Z14.norm pi7Conj = -7 := by
  unfold Z14.norm pi7Conj; decide
theorem norm_eps : Z14.norm eps = 1 := by
  unfold Z14.norm eps; decide
theorem norm_epsInv : Z14.norm epsInv = 1 := by
  unfold Z14.norm epsInv; decide
theorem norm_eps2 : Z14.norm eps2 = 1 := by
  unfold Z14.norm eps2; decide
theorem norm_q11p : Z14.norm q11p = 11 := by
  unfold Z14.norm q11p; decide
theorem norm_q11m : Z14.norm q11m = 11 := by
  unfold Z14.norm q11m; decide
theorem norm_q5p : Z14.norm q5p = -5 := by
  unfold Z14.norm q5p; decide
theorem norm_q5m : Z14.norm q5m = -5 := by
  unfold Z14.norm q5m; decide
theorem norm_sqrt14 : Z14.norm sqrt14 = -14 := by
  unfold Z14.norm sqrt14; decide

theorem mul_pi7_pi7Conj : pi7 * pi7Conj = ⟨-7, 0⟩ := by
  unfold pi7 pi7Conj; z14_ring
theorem mul_q11p_q11m : q11p * q11m = ⟨11, 0⟩ := by
  unfold q11p q11m; z14_ring
theorem mul_q5p_q5m : q5p * q5m = ⟨-5, 0⟩ := by
  unfold q5p q5m; z14_ring
theorem mul_eps_epsInv : eps * epsInv = 1 := by
  unfold eps epsInv; z14_ring
theorem eps_pow_two : eps ^ 2 = eps2 := by
  rw [pow_two]; unfold eps eps2; z14_ring

theorem pi7_sq : pi7 * pi7 = ⟨7, 0⟩ * eps := by
  unfold pi7 eps; z14_ring

def cubicForm (p q x y : Int) : Int :=
  q * (x ^ 3 + 42 * x * y ^ 2) + p * (3 * x ^ 2 * y + 14 * y ^ 3)

theorem int_pow_emod (x m : Int) : ∀ n : Nat, x ^ n % m = (x % m) ^ n % m := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, Int.mul_emod, ih, Int.emod_emod]
    rw [← Int.mul_emod]

theorem cubicForm_emod (p q x y m : Int) :
    cubicForm p q x y % m = cubicForm (p % m) (q % m) (x % m) (y % m) % m := by
  unfold cubicForm
  simp only [Int.add_emod, Int.mul_emod, int_pow_emod, Int.emod_emod]

theorem cube_coords (x y : Int) :
    (⟨x, y⟩ : Z14) ^ 3 = ⟨x ^ 3 + 42 * x * y ^ 2, 3 * x ^ 2 * y + 14 * y ^ 3⟩ := by
  rw [Z14.pow_three]
  simp only [Z14.mul, HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, Int.pow_succ, Int.pow_zero]
  grind

theorem coeff_mul_cube (p q x y : Int) :
    ((⟨p, q⟩ : Z14) * (⟨x, y⟩ : Z14) ^ 3).im = cubicForm p q x y := by
  rw [cube_coords]
  simp only [Z14.mul, HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, cubicForm, Int.pow_succ, Int.pow_zero]
  grind


/-! ### 2. Elementary congruences -/

theorem sq_emod_eq_one_mod11 {x : Int} (h : x ^ 2 % 11 = 1) :
    x % 11 = 1 ∨ x % 11 = 10 := by
  rw [int_pow_emod x 11 2] at h
  have h0 : 0 ≤ x % 11 := Int.emod_nonneg x (by decide)
  have h11 : x % 11 < 11 := Int.emod_lt_of_pos x (by decide)
  have hcases : x % 11 = 0 ∨ x % 11 = 1 ∨ x % 11 = 2 ∨ x % 11 = 3 ∨
      x % 11 = 4 ∨ x % 11 = 5 ∨ x % 11 = 6 ∨ x % 11 = 7 ∨ x % 11 = 8 ∨
      x % 11 = 9 ∨ x % 11 = 10 := by omega
  rcases hcases with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  · exfalso; rw [hc] at h; exact absurd h (by decide)
  · left; exact hc
  · exfalso; rw [hc] at h; exact absurd h (by decide)
  · exfalso; rw [hc] at h; exact absurd h (by decide)
  · exfalso; rw [hc] at h; exact absurd h (by decide)
  · exfalso; rw [hc] at h; exact absurd h (by decide)
  · exfalso; rw [hc] at h; exact absurd h (by decide)
  · exfalso; rw [hc] at h; exact absurd h (by decide)
  · exfalso; rw [hc] at h; exact absurd h (by decide)
  · exfalso; rw [hc] at h; exact absurd h (by decide)
  · right; exact hc

theorem t_mod11_of_eq {a t : Int} (h : 343 * t ^ 2 = 121 * a ^ 3 + 2) :
    t % 11 = 1 ∨ t % 11 = 10 := by
  have hmod : (343 * t ^ 2) % 11 = (121 * a ^ 3 + 2) % 11 := by rw [h]
  simp only [Int.mul_emod, Int.add_emod, int_pow_emod, Int.emod_emod] at hmod
  have h343 : (343 : Int) % 11 = 2 := by decide
  have h121 : (121 : Int) % 11 = 0 := by decide
  have h0 : (0 : Int) % 11 = 0 := by decide
  have h2 : (2 : Int) % 11 = 2 := by decide
  rw [h343, h121, h0, h2] at hmod
  simp only [Int.zero_mul, Int.emod_emod] at hmod
  rw [h0, h2] at hmod
  have hmod2 : 2 * ((t % 11) ^ 2 % 11) % 11 = 2 := by
    have hz : (0 : Int) + 2 = 2 := by decide
    rw [hz] at hmod
    exact hmod
  have hr0 : 0 ≤ (t % 11) ^ 2 % 11 := Int.emod_nonneg _ (by decide : (11:Int) ≠ 0)
  have hr11 : (t % 11) ^ 2 % 11 < 11 := Int.emod_lt_of_pos _ (by decide : (0:Int) < 11)
  have hr : (t % 11) ^ 2 % 11 = 1 := by omega
  apply sq_emod_eq_one_mod11
  rw [int_pow_emod]
  exact hr

theorem sq_11_mul_add_one_emod (j : Int) : ((11 * j + 1) ^ 2) % 121 = (22 * j + 1) % 121 := by
  have h : (11 * j + 1) ^ 2 = 121 * (j ^ 2) + (22 * j + 1) := by
    simp [Int.pow_succ, Int.pow_zero]; grind
  rw [h]
  exact Int.mul_add_emod_self_left 121 (j ^ 2) (22 * j + 1)

theorem sq_11_mul_add_ten_emod (j : Int) :
    ((11 * j + 10) ^ 2) % 121 = (99 * j + 100) % 121 := by
  have h : (11 * j + 10) ^ 2 = 121 * (j ^ 2 + j) + (99 * j + 100) := by
    simp [Int.pow_succ, Int.pow_zero]; grind
  rw [h]
  exact Int.mul_add_emod_self_left 121 (j ^ 2 + j) (99 * j + 100)

theorem t_mod121_of_mod11_one {a t : Int} (h : 343 * t ^ 2 = 121 * a ^ 3 + 2)
    (ht : t % 11 = 1) : t % 121 = 67 := by
  have hmod : (343 * t ^ 2) % 121 = (121 * a ^ 3 + 2) % 121 := by rw [h]
  simp only [Int.mul_emod, Int.add_emod, int_pow_emod, Int.emod_emod] at hmod
  have h343 : (343 : Int) % 121 = 101 := by decide
  have h121 : (121 : Int) % 121 = 0 := by decide
  have h0 : (0 : Int) % 121 = 0 := by decide
  have h2 : (2 : Int) % 121 = 2 := by decide
  rw [h343, h121, h0, h2] at hmod
  simp only [Int.zero_mul, Int.emod_emod] at hmod
  rw [h0, h2] at hmod
  have hmod2 : 101 * (((t % 121) ^ 2) % 121) % 121 = 2 := by
    have hz : (0 : Int) + 2 = 2 := by decide
    rw [hz] at hmod
    exact hmod
  let k := t / 11
  have htk : t = 11 * k + 1 := by
    have hh := Int.emod_add_mul_ediv t 11
    rw [ht] at hh
    dsimp [k]; omega
  let j := k % 11
  have hk : k = 11 * (k / 11) + j := by
    have hh := Int.emod_add_mul_ediv k 11
    dsimp [j]; omega
  have ht_eq : t = 121 * (k / 11) + (11 * j + 1) := by
    rw [htk, hk]; grind
  have hj0 : 0 ≤ j := Int.emod_nonneg k (by decide : (11:Int) ≠ 0)
  have hj11 : j < 11 := Int.emod_lt_of_pos k (by decide : (0:Int) < 11)
  have htmod : t % 121 = 11 * j + 1 := by
    rw [ht_eq, show 121 * (k / 11) + (11 * j + 1) = (11 * j + 1) + (k / 11) * 121 by grind]
    rw [Int.add_mul_emod_self_right]
    have : 11 * j + 1 < 121 := by omega
    rw [Int.emod_eq_of_lt (by omega) this]
  rw [htmod] at hmod2
  rw [sq_11_mul_add_one_emod] at hmod2
  have hmul : 101 * ((22 * j + 1) % 121) % 121 = (44 * j + 101) % 121 := by
    have h101 : (101 : Int) % 121 = 101 := by decide
    have h1 : 101 * (22 * j + 1) = 44 * j + 101 + 121 * (18 * j) := by grind
    calc
      101 * ((22 * j + 1) % 121) % 121
          = (101 * (22 * j + 1)) % 121 := by
              rw [Int.mul_emod 101 (22 * j + 1) 121, h101]
      _ = (44 * j + 101) % 121 := by
              rw [h1]
              rw [show 44 * j + 101 + 121 * (18 * j) = (44 * j + 101) + (18 * j) * 121 by grind]
              rw [Int.add_mul_emod_self_right]
  rw [hmul] at hmod2
  have hj6 : j = 6 := by omega
  rw [hj6] at htmod
  exact htmod

theorem t_mod121_of_mod11_ten {a t : Int} (h : 343 * t ^ 2 = 121 * a ^ 3 + 2)
    (ht : t % 11 = 10) : t % 121 = 54 := by
  have hmod : (343 * t ^ 2) % 121 = (121 * a ^ 3 + 2) % 121 := by rw [h]
  simp only [Int.mul_emod, Int.add_emod, int_pow_emod, Int.emod_emod] at hmod
  have h343 : (343 : Int) % 121 = 101 := by decide
  have h121 : (121 : Int) % 121 = 0 := by decide
  have h0 : (0 : Int) % 121 = 0 := by decide
  have h2 : (2 : Int) % 121 = 2 := by decide
  rw [h343, h121, h0, h2] at hmod
  simp only [Int.zero_mul, Int.emod_emod] at hmod
  rw [h0, h2] at hmod
  have hmod2 : 101 * (((t % 121) ^ 2) % 121) % 121 = 2 := by
    have hz : (0 : Int) + 2 = 2 := by decide
    rw [hz] at hmod
    exact hmod
  let k := t / 11
  have htk : t = 11 * k + 10 := by
    have hh := Int.emod_add_mul_ediv t 11
    rw [ht] at hh
    dsimp [k]; omega
  let j := k % 11
  have hk : k = 11 * (k / 11) + j := by
    have hh := Int.emod_add_mul_ediv k 11
    dsimp [j]; omega
  have ht_eq : t = 121 * (k / 11) + (11 * j + 10) := by
    rw [htk, hk]; grind
  have hj0 : 0 ≤ j := Int.emod_nonneg k (by decide : (11:Int) ≠ 0)
  have hj11 : j < 11 := Int.emod_lt_of_pos k (by decide : (0:Int) < 11)
  have htmod : t % 121 = 11 * j + 10 := by
    rw [ht_eq, show 121 * (k / 11) + (11 * j + 10) = (11 * j + 10) + (k / 11) * 121 by grind]
    rw [Int.add_mul_emod_self_right]
    have : 11 * j + 10 < 121 := by omega
    rw [Int.emod_eq_of_lt (by omega) this]
  rw [htmod] at hmod2
  rw [sq_11_mul_add_ten_emod] at hmod2
  have hmul : 101 * ((99 * j + 100) % 121) % 121 = (77 * j + 57) % 121 := by
    have h101 : (101 : Int) % 121 = 101 := by decide
    have h1 : 101 * (99 * j + 100) = 77 * j + 57 + 121 * (82 * j + 83) := by grind
    calc
      101 * ((99 * j + 100) % 121) % 121
          = (101 * (99 * j + 100)) % 121 := by
              rw [Int.mul_emod 101 (99 * j + 100) 121, h101]
      _ = (77 * j + 57) % 121 := by
              rw [h1]
              rw [show 77 * j + 57 + 121 * (82 * j + 83) = (77 * j + 57) + (82 * j + 83) * 121 by grind]
              rw [Int.add_mul_emod_self_right]
  rw [hmul] at hmod2
  have hj4 : j = 4 := by omega
  rw [hj4] at htmod
  exact htmod

theorem t_mod5_of_eq {a t : Int} (h : 343 * t ^ 2 = 625 * a ^ 3 + 2) :
    t % 5 = 2 ∨ t % 5 = 3 := by
  have hmod : (343 * t ^ 2) % 5 = (625 * a ^ 3 + 2) % 5 := by rw [h]
  simp only [Int.mul_emod, Int.add_emod, int_pow_emod, Int.emod_emod] at hmod
  have h343 : (343 : Int) % 5 = 3 := by decide
  have h625 : (625 : Int) % 5 = 0 := by decide
  have h0 : (0 : Int) % 5 = 0 := by decide
  have h2 : (2 : Int) % 5 = 2 := by decide
  rw [h343, h625, h0, h2] at hmod
  simp only [Int.zero_mul, Int.emod_emod] at hmod
  rw [h0, h2] at hmod
  have hmod2 : 3 * ((t % 5) ^ 2 % 5) % 5 = 2 := by
    have hz : (0 : Int) + 2 = 2 := by decide
    rw [hz] at hmod
    exact hmod
  have hr0 : 0 ≤ (t % 5) ^ 2 % 5 := Int.emod_nonneg _ (by decide : (5:Int) ≠ 0)
  have hr5 : (t % 5) ^ 2 % 5 < 5 := Int.emod_lt_of_pos _ (by decide : (0:Int) < 5)
  have hr : (t % 5) ^ 2 % 5 = 4 := by omega
  have hcases : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by
    have h0 := Int.emod_nonneg t (by decide : (5:Int) ≠ 0)
    have h5 := Int.emod_lt_of_pos t (by decide : (0:Int) < 5)
    omega
  rcases hcases with hc | hc | hc | hc | hc
  · exfalso; rw [hc] at hr; exact absurd hr (by decide)
  · exfalso; rw [hc] at hr; exact absurd hr (by decide)
  · left; exact hc
  · right; exact hc
  · exfalso; rw [hc] at hr; exact absurd hr (by decide)

theorem t_odd_of_eq {q a t : Int} (hq : q % 4 = 1) (h : 343 * t ^ 2 = q * a ^ 3 + 2) :
    t % 2 = 1 := by
  have ht2 : t % 2 = 0 ∨ t % 2 = 1 := by
    have h0 := Int.emod_nonneg t (by decide : (2:Int) ≠ 0)
    have h2 := Int.emod_lt_of_pos t (by decide : (0:Int) < 2)
    omega
  rcases ht2 with ht0 | ht1
  · exfalso
    have hmod : (343 * t ^ 2) % 4 = (q * a ^ 3 + 2) % 4 := by rw [h]
    simp only [Int.mul_emod, Int.add_emod, int_pow_emod, Int.emod_emod] at hmod
    have h343 : (343 : Int) % 4 = 3 := by decide
    have h2m : (2 : Int) % 4 = 2 := by decide
    rw [hq, h343, h2m] at hmod
    have ht4 : t % 4 = 0 ∨ t % 4 = 2 := by omega
    have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by
      have h0 := Int.emod_nonneg a (by decide : (4:Int) ≠ 0)
      have h4 := Int.emod_lt_of_pos a (by decide : (0:Int) < 4)
      omega
    rcases ht4 with ht4 | ht4 <;> rcases ha4 with ha4 | ha4 | ha4 | ha4
    all_goals
      rw [ht4, ha4] at hmod
      exact absurd hmod (by decide)
  · exact ht1

theorem int_odd_sq_mod8 {t : Int} (ht : t % 2 = 1) : t ^ 2 % 8 = 1 := by
  have hpow : t ^ 2 % 8 = (t % 8) ^ 2 % 8 := int_pow_emod t 8 2
  have hcases : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by
    have h0 := Int.emod_nonneg t (by decide : (8:Int) ≠ 0)
    have h8 := Int.emod_lt_of_pos t (by decide : (0:Int) < 8)
    omega
  rcases hcases with h | h | h | h <;> rw [hpow, h] <;> decide

theorem a_mod8_of_eq {q a t : Int} (hq : q % 8 = 1) (ht : t % 2 = 1)
    (h : 343 * t ^ 2 = q * a ^ 3 + 2) : a % 8 = 5 := by
  have hmod : (343 * t ^ 2) % 8 = (q * a ^ 3 + 2) % 8 := by rw [h]
  simp only [Int.mul_emod, Int.add_emod, int_pow_emod, Int.emod_emod] at hmod
  have h343 : (343 : Int) % 8 = 7 := by decide
  have h2m : (2 : Int) % 8 = 2 := by decide
  have h1 : (1 : Int) % 8 = 1 := by decide
  rw [hq, h343, h2m] at hmod
  rw [h1] at hmod
  simp only [Int.emod_emod] at hmod
  have ht2 : (t % 8) ^ 2 % 8 = 1 := by
    have := int_odd_sq_mod8 ht
    rwa [int_pow_emod t 8 2] at this
  rw [ht2] at hmod
  simp only [Int.mul_one] at hmod
  rw [h2m] at hmod
  simp only [Int.one_mul] at hmod
  have hr0 : 0 ≤ (a % 8) ^ 3 % 8 := Int.emod_nonneg _ (by decide : (8:Int) ≠ 0)
  have hr8 : (a % 8) ^ 3 % 8 < 8 := Int.emod_lt_of_pos _ (by decide : (0:Int) < 8)
  have hr : (a % 8) ^ 3 % 8 = 5 := by omega
  have hcases : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨
      a % 8 = 4 ∨ a % 8 = 5 ∨ a % 8 = 6 ∨ a % 8 = 7 := by
    have h0 := Int.emod_nonneg a (by decide : (8:Int) ≠ 0)
    have h8 := Int.emod_lt_of_pos a (by decide : (0:Int) < 8)
    omega
  rcases hcases with hc | hc | hc | hc | hc | hc | hc | hc
  · exfalso; rw [hc] at hr; exact absurd hr (by decide)
  · exfalso; rw [hc] at hr; exact absurd hr (by decide)
  · exfalso; rw [hc] at hr; exact absurd hr (by decide)
  · exfalso; rw [hc] at hr; exact absurd hr (by decide)
  · exfalso; rw [hc] at hr; exact absurd hr (by decide)
  · exact hc
  · exfalso; rw [hc] at hr; exact absurd hr (by decide)
  · exfalso; rw [hc] at hr; exact absurd hr (by decide)

theorem not_seven_dvd_a_of_eq {q a t : Int} (hq : q % 7 = 2)
    (h : 343 * t ^ 2 = q * a ^ 3 + 2) : ¬ (7 : Int) ∣ a := by
  intro ha
  have hmod : (343 * t ^ 2) % 7 = (q * a ^ 3 + 2) % 7 := by rw [h]
  simp only [Int.mul_emod, Int.add_emod, int_pow_emod, Int.emod_emod] at hmod
  have h343 : (343 : Int) % 7 = 0 := by decide
  have h2m : (2 : Int) % 7 = 2 := by decide
  have h0 : (0 : Int) % 7 = 0 := by decide
  rw [hq, h343, h2m] at hmod
  have ha0 : a % 7 = 0 := Int.emod_eq_zero_of_dvd ha
  rw [ha0] at hmod
  rw [h0, h2m] at hmod
  simp only [Int.zero_mul, Int.emod_emod] at hmod
  exact absurd hmod (by decide)



/-! ### 3. Divisibility and primitivity helpers -/

theorem conj_mul (x y : Z14) : Z14.conj (x * y) = Z14.conj x * Z14.conj y := by z14_ring

theorem conj_conj (x : Z14) : Z14.conj (Z14.conj x) = x := by z14_ring

theorem dvd_sub {d a b : Z14} (ha : Z14.Dvd d a) (hb : Z14.Dvd d b) :
    Z14.Dvd d (a - b) := by
  rcases ha with ⟨x, rfl⟩
  rcases hb with ⟨y, rfl⟩
  exact ⟨x - y, (Z14.mul_sub d x y).symm⟩

theorem int_natAbs_mod_two_of {m : Int} (h : m % 2 = 1) : Int.natAbs m % 2 = 1 := by
  have hh := Int.natAbs_emod m (by decide : (2:Int) ≠ 0)
  rw [h] at hh
  split at hh <;> omega

theorem nat_odd_dvd_56 {n : Nat} (h : n ∣ 56) (hodd : n % 2 = 1) : n = 1 ∨ n = 7 := by
  have hcop2 : Nat.Coprime n 2 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg2 : Nat.gcd n 2 ∣ 2 := Nat.gcd_dvd_right n 2
    have hle : Nat.gcd n 2 ≤ 2 := Nat.le_of_dvd (by decide) hg2
    have hpos : 0 < Nat.gcd n 2 := Nat.gcd_pos_of_pos_right n (by decide)
    have hg : Nat.gcd n 2 = 1 ∨ Nat.gcd n 2 = 2 := by omega
    rcases hg with h1 | h2
    · exact h1
    · exfalso
      have h2n : 2 ∣ n := by
        rw [← h2]; exact Nat.gcd_dvd_left n 2
      have hzero : n % 2 = 0 := Nat.mod_eq_zero_of_dvd h2n
      omega
  have hcop8 : Nat.Coprime n 8 := by
    have h := hcop2.pow_right 3
    simpa using h
  have h56 : n ∣ 8 * 7 := by simpa using h
  have hn7 : n ∣ 7 := hcop8.dvd_of_dvd_mul_left h56
  have hnle : n ≤ 7 := Nat.le_of_dvd (by decide) hn7
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases hcases with hc | hc | hc | hc | hc | hc | hc | hc
  · exfalso; rw [hc] at hodd; exact absurd hodd (by decide)
  · exact Or.inl hc
  · exfalso; rw [hc] at hodd; exact absurd hodd (by decide)
  · exfalso; rw [hc] at hn7; exact absurd hn7 (by decide)
  · exfalso; rw [hc] at hodd; exact absurd hodd (by decide)
  · exfalso; rw [hc] at hn7; exact absurd hn7 (by decide)
  · exfalso; rw [hc] at hodd; exact absurd hodd (by decide)
  · exact Or.inr hc

theorem seven_dvd_of_dvd_cube {x : Int} (h : (7 : Int) ∣ x ^ 3) : (7 : Int) ∣ x := by
  have hmod : x ^ 3 % 7 = 0 := Int.emod_eq_zero_of_dvd h
  rw [int_pow_emod x 7 3] at hmod
  have h0 : 0 ≤ x % 7 := Int.emod_nonneg x (by decide)
  have h7 : x % 7 < 7 := Int.emod_lt_of_pos x (by decide)
  have hcases : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨
      x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  rcases hcases with hc | hc | hc | hc | hc | hc | hc
  · exact Int.dvd_of_emod_eq_zero hc
  · exfalso; rw [hc] at hmod; exact absurd hmod (by decide)
  · exfalso; rw [hc] at hmod; exact absurd hmod (by decide)
  · exfalso; rw [hc] at hmod; exact absurd hmod (by decide)
  · exfalso; rw [hc] at hmod; exact absurd hmod (by decide)
  · exfalso; rw [hc] at hmod; exact absurd hmod (by decide)
  · exfalso; rw [hc] at hmod; exact absurd hmod (by decide)

theorem seven_dvd_of_dvd_125_mul_cube {x : Int} (h : (7 : Int) ∣ 125 * x ^ 3) : (7 : Int) ∣ x := by
  have hmod : (125 * x ^ 3) % 7 = 0 := Int.emod_eq_zero_of_dvd h
  rw [Int.mul_emod, int_pow_emod x 7 3] at hmod
  have h125 : (125 : Int) % 7 = 6 := by decide
  rw [h125] at hmod
  have h0 : 0 ≤ x % 7 := Int.emod_nonneg x (by decide)
  have h7 : x % 7 < 7 := Int.emod_lt_of_pos x (by decide)
  have hcases : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨
      x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  rcases hcases with hc | hc | hc | hc | hc | hc | hc
  · exact Int.dvd_of_emod_eq_zero hc
  · exfalso; rw [hc] at hmod; exact absurd hmod (by decide)
  · exfalso; rw [hc] at hmod; exact absurd hmod (by decide)
  · exfalso; rw [hc] at hmod; exact absurd hmod (by decide)
  · exfalso; rw [hc] at hmod; exact absurd hmod (by decide)
  · exfalso; rw [hc] at hmod; exact absurd hmod (by decide)
  · exfalso; rw [hc] at hmod; exact absurd hmod (by decide)

theorem norm_odd_of_branch {β : Z14} {a : Int} (ha2 : a % 2 = 1)
    (hβnorm : Z14.norm β = -a ^ 3 ∨ Z14.norm β = 125 * a ^ 3) :
    Z14.norm β % 2 = 1 := by
  have ha3 : a ^ 3 % 2 = 1 := by
    rw [int_pow_emod a 2 3, ha2]; decide
  rcases hβnorm with h | h
  · rw [h]
    have hneg : (-a ^ 3) % 2 = a ^ 3 % 2 := by
      rw [show -a ^ 3 = a ^ 3 + (-a ^ 3) * 2 by grind]
      exact Int.add_mul_emod_self_right (a ^ 3) (-a ^ 3) 2
    rw [hneg, ha3]
  · rw [h, Int.mul_emod]
    have h125 : (125 : Int) % 2 = 1 := by decide
    rw [h125, ha3]
    decide

theorem primitive_of_factor {F β : Z14} {u a : Int}
    (hα : F * β = (⟨u, 1⟩ : Z14))
    (hβnorm : Z14.norm β = -a ^ 3 ∨ Z14.norm β = 125 * a ^ 3)
    (hnormodd : Z14.norm β % 2 = 1)
    (ha7 : ¬ (7 : Int) ∣ a) : Z14.Primitive β := by
  intro d hdβ hdconjβ
  have hdα : Z14.Dvd d (⟨u, 1⟩ : Z14) := by
    rcases hdβ with ⟨c, hc⟩
    refine ⟨F * c, ?_⟩
    rw [← hα, hc, ← Z14.mul_assoc, Z14.mul_comm F d, Z14.mul_assoc]
  have hdconjα : Z14.Dvd d (Z14.conj (⟨u, 1⟩ : Z14)) := by
    rcases hdconjβ with ⟨c, hc⟩
    refine ⟨Z14.conj F * c, ?_⟩
    have hconj : Z14.conj (⟨u, 1⟩ : Z14) = Z14.conj F * Z14.conj β := by
      rw [← hα, conj_mul]
    rw [hconj, hc, ← Z14.mul_assoc, Z14.mul_comm (Z14.conj F) d, Z14.mul_assoc]
  have hddiff : Z14.Dvd d (⟨u, 1⟩ - Z14.conj (⟨u, 1⟩)) := dvd_sub hdα hdconjα
  have hdiffeq : (⟨u, 1⟩ : Z14) - Z14.conj (⟨u, 1⟩ : Z14) = ⟨0, 2⟩ := by z14_ring
  rw [hdiffeq] at hddiff
  have hndvd56 : Z14.norm d ∣ -56 := by
    have := Z14.norm_dvd_of_dvd hddiff
    simpa [Z14.norm] using this
  have hndvdβ : Z14.norm d ∣ Z14.norm β := Z14.norm_dvd_of_dvd hdβ
  have hndod : Z14.norm d % 2 = 1 := by
    have hdvd_beta : Z14.norm d ∣ Z14.norm β := hndvdβ
    rcases hdvd_beta with ⟨k, hk⟩
    have hmod : Z14.norm β % 2 = (Z14.norm d % 2) * (k % 2) % 2 := by
      rw [hk, Int.mul_emod]
    rw [hnormodd] at hmod
    have h0 : 0 ≤ Z14.norm d % 2 ∧ Z14.norm d % 2 < 2 :=
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have h1 : 0 ≤ k % 2 ∧ k % 2 < 2 :=
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hd0 : Z14.norm d % 2 = 0 ∨ Z14.norm d % 2 = 1 := by omega
    have hk0 : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hd0 with hd0 | hd0 <;> rcases hk0 with hk0 | hk0
    · exfalso; rw [hd0, hk0] at hmod; exact absurd hmod (by decide)
    · exfalso; rw [hd0, hk0] at hmod; exact absurd hmod (by decide)
    · exfalso; rw [hd0, hk0] at hmod; exact absurd hmod (by decide)
    · exact hd0
  have hndvdNat : Int.natAbs (Z14.norm d) ∣ 56 := by
    have h := Int.natAbs_dvd_natAbs.mpr hndvd56
    simpa using h
  have hndodNat : Int.natAbs (Z14.norm d) % 2 = 1 := int_natAbs_mod_two_of hndod
  have hcasesNat := nat_odd_dvd_56 hndvdNat hndodNat
  have hcases : Z14.norm d = 1 ∨ Z14.norm d = -1 ∨ Z14.norm d = 7 ∨ Z14.norm d = -7 := by
    rcases hcasesNat with h | h
    · have h' := Int.natAbs_eq_iff.mp h
      rcases h' with h1 | h1
      · left; exact h1
      · right; left; exact h1
    · have h' := Int.natAbs_eq_iff.mp h
      rcases h' with h1 | h1
      · right; right; left; exact h1
      · right; right; right; exact h1
  rcases hcases with h1 | h1 | h7 | h7
  · exact Or.inl h1
  · exact Or.inr h1
  · exfalso
    have h7dvdβ : (7 : Int) ∣ Z14.norm β := by
      rcases hndvdβ with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hk, h7]
    rcases hβnorm with hb | hb
    · rw [hb] at h7dvdβ
      have hcube : (7 : Int) ∣ a ^ 3 := by
        rcases h7dvdβ with ⟨k, hk⟩
        refine ⟨-k, ?_⟩; grind
      exact ha7 (seven_dvd_of_dvd_cube hcube)
    · rw [hb] at h7dvdβ
      exact ha7 (seven_dvd_of_dvd_125_mul_cube h7dvdβ)
  · exfalso
    have h7dvdβ : (7 : Int) ∣ Z14.norm β := by
      rcases hndvdβ with ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      rw [hk, h7]; grind
    rcases hβnorm with hb | hb
    · rw [hb] at h7dvdβ
      have hcube : (7 : Int) ∣ a ^ 3 := by
        rcases h7dvdβ with ⟨k, hk⟩
        refine ⟨-k, ?_⟩; grind
      exact ha7 (seven_dvd_of_dvd_cube hcube)
    · rw [hb] at h7dvdβ
      exact ha7 (seven_dvd_of_dvd_125_mul_cube h7dvdβ)



/-! ### 4. Fixed factorisations of the two endpoint branches -/

def F11p : Z14 := ⟨553, 148⟩
def F11m : Z14 := ⟨-7, 8⟩
def F25p : Z14 := ⟨49, 13⟩
def F25m : Z14 := ⟨-7, -1⟩

theorem norm_F11p : Z14.norm F11p = -847 := by unfold F11p Z14.norm; decide
theorem norm_F11m : Z14.norm F11m = -847 := by unfold F11m Z14.norm; decide
theorem norm_F25p : Z14.norm F25p = 35 := by unfold F25p Z14.norm; decide
theorem norm_F25m : Z14.norm F25m = 35 := by unfold F25m Z14.norm; decide

theorem norm_alpha_of_eq {q a t : Int} (h : 343 * t ^ 2 = q * a ^ 3 + 2) :
    Z14.norm (⟨49 * t, 1⟩ : Z14) = 7 * q * a ^ 3 := by
  unfold Z14.norm
  have h2 : (49 * t) * (49 * t) - 14 * 1 * 1 = 7 * (343 * t ^ 2 - 2) := by
    simp [Int.pow_succ, Int.pow_zero]; grind
  rw [h2, h]
  grind

theorem s11_factorization_one {a t : Int} (h : 343 * t ^ 2 = 121 * a ^ 3 + 2)
    (ht : t % 11 = 1) :
    ∃ β : Z14, Z14.Primitive β ∧ F11p * β = (⟨49 * t, 1⟩ : Z14) ∧
      Z14.norm β = -a ^ 3 := by
  have htodd : t % 2 = 1 := t_odd_of_eq (q := 121) (by decide) h
  have ha8 : a % 8 = 5 := a_mod8_of_eq (q := 121) (by decide) htodd h
  have ha7 : ¬ (7 : Int) ∣ a := not_seven_dvd_a_of_eq (q := 121) (by decide) h
  have ha2 : a % 2 = 1 := by omega
  have ht121 : t % 121 = 67 := t_mod121_of_mod11_one h ht
  let k : Int := t / 121
  have htk : t = 121 * k + 67 := by
    have hh := Int.emod_add_mul_ediv t 121
    rw [ht121] at hh
    dsimp [k]; omega
  let β : Z14 := ⟨-3871 * k - 2141, 1036 * k + 573⟩
  have hαeq : F11p * β = (⟨49 * t, 1⟩ : Z14) := by
    dsimp [β]
    rw [htk]
    unfold F11p
    z14_ring
  have hαnorm : Z14.norm (⟨49 * t, 1⟩ : Z14) = 7 * 121 * a ^ 3 :=
    norm_alpha_of_eq (q := 121) h
  have hnormβ : Z14.norm β = -a ^ 3 := by
    have hprod : Z14.norm F11p * Z14.norm β = 7 * 121 * a ^ 3 := by
      have := congrArg Z14.norm hαeq
      rw [Z14.norm_mul, hαnorm] at this
      exact this
    rw [norm_F11p] at hprod
    omega
  have hnormodd : Z14.norm β % 2 = 1 := norm_odd_of_branch ha2 (Or.inl hnormβ)
  have hprim : Z14.Primitive β :=
    primitive_of_factor (F := F11p) (u := 49 * t) (a := a) hαeq (Or.inl hnormβ) hnormodd ha7
  exact ⟨β, hprim, hαeq, hnormβ⟩

theorem s11_factorization_ten {a t : Int} (h : 343 * t ^ 2 = 121 * a ^ 3 + 2)
    (ht : t % 11 = 10) :
    ∃ β : Z14, Z14.Primitive β ∧ F11m * β = (⟨49 * t, 1⟩ : Z14) ∧
      Z14.norm β = -a ^ 3 := by
  have htodd : t % 2 = 1 := t_odd_of_eq (q := 121) (by decide) h
  have ha8 : a % 8 = 5 := a_mod8_of_eq (q := 121) (by decide) htodd h
  have ha7 : ¬ (7 : Int) ∣ a := not_seven_dvd_a_of_eq (q := 121) (by decide) h
  have ha2 : a % 2 = 1 := by omega
  have ht121 : t % 121 = 54 := t_mod121_of_mod11_ten h ht
  let k : Int := t / 121
  have htk : t = 121 * k + 54 := by
    have hh := Int.emod_add_mul_ediv t 121
    rw [ht121] at hh
    dsimp [k]; omega
  let β : Z14 := ⟨49 * k + 22, 56 * k + 25⟩
  have hαeq : F11m * β = (⟨49 * t, 1⟩ : Z14) := by
    dsimp [β]
    rw [htk]
    unfold F11m
    z14_ring
  have hαnorm : Z14.norm (⟨49 * t, 1⟩ : Z14) = 7 * 121 * a ^ 3 :=
    norm_alpha_of_eq (q := 121) h
  have hnormβ : Z14.norm β = -a ^ 3 := by
    have hprod : Z14.norm F11m * Z14.norm β = 7 * 121 * a ^ 3 := by
      have := congrArg Z14.norm hαeq
      rw [Z14.norm_mul, hαnorm] at this
      exact this
    rw [norm_F11m] at hprod
    omega
  have hnormodd : Z14.norm β % 2 = 1 := norm_odd_of_branch ha2 (Or.inl hnormβ)
  have hprim : Z14.Primitive β :=
    primitive_of_factor (F := F11m) (u := 49 * t) (a := a) hαeq (Or.inl hnormβ) hnormodd ha7
  exact ⟨β, hprim, hαeq, hnormβ⟩

theorem s25_factorization_two {a t : Int} (h : 343 * t ^ 2 = 625 * a ^ 3 + 2)
    (ht : t % 5 = 2) :
    ∃ β : Z14, Z14.Primitive β ∧ F25p * β = (⟨49 * t, 1⟩ : Z14) ∧
      Z14.norm β = 125 * a ^ 3 := by
  have htodd : t % 2 = 1 := t_odd_of_eq (q := 625) (by decide) h
  have ha8 : a % 8 = 5 := a_mod8_of_eq (q := 625) (by decide) htodd h
  have ha7 : ¬ (7 : Int) ∣ a := not_seven_dvd_a_of_eq (q := 625) (by decide) h
  have ha2 : a % 2 = 1 := by omega
  let k : Int := t / 5
  have htk : t = 5 * k + 2 := by
    have hh := Int.emod_add_mul_ediv t 5
    rw [ht] at hh
    dsimp [k]; omega
  let β : Z14 := ⟨343 * k + 132, -91 * k - 35⟩
  have hαeq : F25p * β = (⟨49 * t, 1⟩ : Z14) := by
    dsimp [β]
    rw [htk]
    unfold F25p
    z14_ring
  have hαnorm : Z14.norm (⟨49 * t, 1⟩ : Z14) = 7 * 625 * a ^ 3 :=
    norm_alpha_of_eq (q := 625) h
  have hnormβ : Z14.norm β = 125 * a ^ 3 := by
    have hprod : Z14.norm F25p * Z14.norm β = 7 * 625 * a ^ 3 := by
      have := congrArg Z14.norm hαeq
      rw [Z14.norm_mul, hαnorm] at this
      exact this
    rw [norm_F25p] at hprod
    omega
  have hnormodd : Z14.norm β % 2 = 1 := norm_odd_of_branch ha2 (Or.inr hnormβ)
  have hprim : Z14.Primitive β :=
    primitive_of_factor (F := F25p) (u := 49 * t) (a := a) hαeq (Or.inr hnormβ) hnormodd ha7
  exact ⟨β, hprim, hαeq, hnormβ⟩

theorem s25_factorization_three {a t : Int} (h : 343 * t ^ 2 = 625 * a ^ 3 + 2)
    (ht : t % 5 = 3) :
    ∃ β : Z14, Z14.Primitive β ∧ F25m * β = (⟨49 * t, 1⟩ : Z14) ∧
      Z14.norm β = 125 * a ^ 3 := by
  have htodd : t % 2 = 1 := t_odd_of_eq (q := 625) (by decide) h
  have ha8 : a % 8 = 5 := a_mod8_of_eq (q := 625) (by decide) htodd h
  have ha7 : ¬ (7 : Int) ∣ a := not_seven_dvd_a_of_eq (q := 625) (by decide) h
  have ha2 : a % 2 = 1 := by omega
  let k : Int := t / 5
  have htk : t = 5 * k + 3 := by
    have hh := Int.emod_add_mul_ediv t 5
    rw [ht] at hh
    dsimp [k]; omega
  let β : Z14 := ⟨-49 * k - 29, 7 * k + 4⟩
  have hαeq : F25m * β = (⟨49 * t, 1⟩ : Z14) := by
    dsimp [β]
    rw [htk]
    unfold F25m
    z14_ring
  have hαnorm : Z14.norm (⟨49 * t, 1⟩ : Z14) = 7 * 625 * a ^ 3 :=
    norm_alpha_of_eq (q := 625) h
  have hnormβ : Z14.norm β = 125 * a ^ 3 := by
    have hprod : Z14.norm F25m * Z14.norm β = 7 * 625 * a ^ 3 := by
      have := congrArg Z14.norm hαeq
      rw [Z14.norm_mul, hαnorm] at this
      exact this
    rw [norm_F25m] at hprod
    omega
  have hnormodd : Z14.norm β % 2 = 1 := norm_odd_of_branch ha2 (Or.inr hnormβ)
  have hprim : Z14.Primitive β :=
    primitive_of_factor (F := F25m) (u := 49 * t) (a := a) hαeq (Or.inr hnormβ) hnormodd ha7
  exact ⟨β, hprim, hαeq, hnormβ⟩



/-! ### 5. Cube extraction hypothesis, mod-9 sieve, and branch reductions -/

/-- The unique-factorisation step for `Z[√14]` used as an explicit hypothesis:
    every primitive element whose norm is a cube and is prime to `7` is a cube
    times one of the three unit cosets `1, ε, ε²`.  This is true (the ring has
    class number one) but is not proved in this file. -/
def CubeExtraction : Prop :=
  ∀ β : Z14, (∃ c : Int, Z14.norm β = c ^ 3) →
    (¬ (7 : Int) ∣ Z14.norm β) → Z14.Primitive β →
    ∃ k : Nat, k < 3 ∧ ∃ γ : Z14, β = eps ^ k * γ ^ 3

def cubicResidueSolvable (p q : Int) : Bool :=
  (List.range 9).any fun a =>
    (List.range 9).any fun b =>
      (cubicForm p q (a : Int) (b : Int)) % 9 == 1

theorem no_solution_of_cubicResidue_false {p q : Int}
    (h : cubicResidueSolvable p q = false) :
    ∀ x y : Int, cubicForm p q x y ≠ 1 := by
  intro x y hxy
  have hmod : cubicForm p q x y % 9 = 1 := by rw [hxy]; decide
  have hx0 : 0 ≤ x % 9 := Int.emod_nonneg x (by decide : (9:Int) ≠ 0)
  have hx9 : x % 9 < 9 := Int.emod_lt_of_pos x (by decide : (0:Int) < 9)
  have hy0 : 0 ≤ y % 9 := Int.emod_nonneg y (by decide : (9:Int) ≠ 0)
  have hy9 : y % 9 < 9 := Int.emod_lt_of_pos y (by decide : (0:Int) < 9)
  let rx : Nat := (x % 9).toNat
  let ry : Nat := (y % 9).toNat
  have hrxcast : (rx : Int) = x % 9 := Int.toNat_of_nonneg hx0
  have hrycast : (ry : Int) = y % 9 := Int.toNat_of_nonneg hy0
  have hrxlt : rx < 9 := by dsimp [rx]; omega
  have hrylt : ry < 9 := by dsimp [ry]; omega
  have hany := List.any_eq_false.mp h
  have hno_inner : ¬ (((List.range 9).any fun b =>
      (cubicForm p q (rx : Int) (b : Int)) % 9 == 1) = true) :=
    hany rx (List.mem_range.mpr hrxlt)
  have hinner_false : (((List.range 9).any fun b =>
      (cubicForm p q (rx : Int) (b : Int)) % 9 == 1) = false) := by
    cases hh : ((List.range 9).any fun b =>
      (cubicForm p q (rx : Int) (b : Int)) % 9 == 1) with
    | false => rfl
    | true => exact absurd hh hno_inner
  have hany2 := List.any_eq_false.mp hinner_false
  have hno_y : ¬ (((cubicForm p q (rx : Int) (ry : Int)) % 9 == 1) = true) :=
    hany2 ry (List.mem_range.mpr hrylt)
  have hred := cubicForm_emod p q x y 9
  have hred2 : cubicForm p q (x % 9) (y % 9) % 9 =
      cubicForm (p % 9) (q % 9) (x % 9) (y % 9) % 9 := by
    have hh := cubicForm_emod p q (x % 9) (y % 9) 9
    rwa [Int.emod_emod, Int.emod_emod] at hh
  have hmodr : cubicForm p q (rx : Int) (ry : Int) % 9 = 1 := by
    rw [hrxcast, hrycast]
    calc cubicForm p q (x % 9) (y % 9) % 9
        = cubicForm (p % 9) (q % 9) (x % 9) (y % 9) % 9 := hred2
      _ = cubicForm p q x y % 9 := hred.symm
      _ = 1 := hmod
  exact hno_y (beq_iff_eq.mpr hmodr)

theorem no_form_553_148 : ∀ x y : Int, cubicForm 553 148 x y ≠ 1 :=
  no_solution_of_cubicResidue_false (by decide)

theorem no_form_16583_4432 : ∀ x y : Int, cubicForm 16583 4432 x y ≠ 1 :=
  no_solution_of_cubicResidue_false (by decide)

theorem no_form_343_92 : ∀ x y : Int, cubicForm 343 92 x y ≠ 1 :=
  no_solution_of_cubicResidue_false (by decide)

theorem no_form_10297_2752 : ∀ x y : Int, cubicForm 10297 2752 x y ≠ 1 :=
  no_solution_of_cubicResidue_false (by decide)

theorem no_form_49_13 : ∀ x y : Int, cubicForm 49 13 x y ≠ 1 :=
  no_solution_of_cubicResidue_false (by decide)

theorem no_form_1463_391 : ∀ x y : Int, cubicForm 1463 391 x y ≠ 1 :=
  no_solution_of_cubicResidue_false (by decide)

theorem no_form_neg161_neg43 : ∀ x y : Int, cubicForm (-161) (-43) x y ≠ 1 :=
  no_solution_of_cubicResidue_false (by decide)

theorem no_form_neg4823_neg1289 : ∀ x y : Int, cubicForm (-4823) (-1289) x y ≠ 1 :=
  no_solution_of_cubicResidue_false (by decide)

theorem not_seven_dvd_neg_cube {a : Int} (ha : ¬ (7 : Int) ∣ a) :
    ¬ (7 : Int) ∣ -a ^ 3 := by
  intro h
  apply ha
  apply seven_dvd_of_dvd_cube
  rcases h with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  grind

theorem not_seven_dvd_125_mul_cube {a : Int} (ha : ¬ (7 : Int) ∣ a) :
    ¬ (7 : Int) ∣ 125 * a ^ 3 := by
  intro h
  exact ha (seven_dvd_of_dvd_125_mul_cube h)



theorem coeff_mul_cube' (e γ : Z14) :
    (e * γ ^ 3).im = cubicForm e.re e.im γ.re γ.im := by
  have h : (⟨e.re, e.im⟩ : Z14) = e := by ext <;> rfl
  rw [← h]
  exact coeff_mul_cube e.re e.im γ.re γ.im

theorem s11_reduction_one (hCube : CubeExtraction) {a t : Int}
    (h : 343 * t ^ 2 = 121 * a ^ 3 + 2) (ht : t % 11 = 1) :
    ∃ x y : Int, cubicForm 496937 132812 x y = 1 := by
  rcases s11_factorization_one h ht with ⟨β, hprim, hFβ, hnormβ⟩
  have ha7 : ¬ (7 : Int) ∣ a := not_seven_dvd_a_of_eq (q := 121) (by decide) h
  have hnot7 : ¬ (7 : Int) ∣ Z14.norm β := by
    rw [hnormβ]; exact not_seven_dvd_neg_cube ha7
  have hcube : ∃ c : Int, Z14.norm β = c ^ 3 := by
    refine ⟨-a, ?_⟩
    rw [hnormβ]
    simp [Int.pow_succ, Int.pow_zero]; grind
  rcases hCube β hcube hnot7 hprim with ⟨k, hk, γ, hγ⟩
  have hα : (⟨49 * t, 1⟩ : Z14) = (eps ^ k * F11p) * γ ^ 3 := by
    rw [← hFβ, hγ, ← Z14.mul_assoc, Z14.mul_comm F11p (eps ^ k)]
  have hk03 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk03 with hk0 | hk1 | hk2
  · subst k
    have hE : eps ^ 0 * F11p = (⟨553, 148⟩ : Z14) := by decide
    have him : ((eps ^ 0 * F11p) * γ ^ 3).im = 1 := by
      rw [← hα]
    rw [coeff_mul_cube'] at him
    exfalso
    apply no_form_553_148 γ.re γ.im
    simpa [hE] using him
  · subst k
    have hE : eps ^ 1 * F11p = (⟨16583, 4432⟩ : Z14) := by decide
    have him : ((eps ^ 1 * F11p) * γ ^ 3).im = 1 := by
      rw [← hα]
    rw [coeff_mul_cube'] at him
    exfalso
    apply no_form_16583_4432 γ.re γ.im
    simpa [hE] using him
  · subst k
    have hE : eps ^ 2 * F11p = (⟨496937, 132812⟩ : Z14) := by decide
    have him : ((eps ^ 2 * F11p) * γ ^ 3).im = 1 := by
      rw [← hα]
    rw [coeff_mul_cube'] at him
    refine ⟨γ.re, γ.im, ?_⟩
    simpa [hE] using him

theorem s11_reduction_ten (hCube : CubeExtraction) {a t : Int}
    (h : 343 * t ^ 2 = 121 * a ^ 3 + 2) (ht : t % 11 = 10) :
    ∃ x y : Int, cubicForm (-7) 8 x y = 1 := by
  rcases s11_factorization_ten h ht with ⟨β, hprim, hFβ, hnormβ⟩
  have ha7 : ¬ (7 : Int) ∣ a := not_seven_dvd_a_of_eq (q := 121) (by decide) h
  have hnot7 : ¬ (7 : Int) ∣ Z14.norm β := by
    rw [hnormβ]; exact not_seven_dvd_neg_cube ha7
  have hcube : ∃ c : Int, Z14.norm β = c ^ 3 := by
    refine ⟨-a, ?_⟩
    rw [hnormβ]
    simp [Int.pow_succ, Int.pow_zero]; grind
  rcases hCube β hcube hnot7 hprim with ⟨k, hk, γ, hγ⟩
  have hα : (⟨49 * t, 1⟩ : Z14) = (eps ^ k * F11m) * γ ^ 3 := by
    rw [← hFβ, hγ, ← Z14.mul_assoc, Z14.mul_comm F11m (eps ^ k)]
  have hk03 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk03 with hk0 | hk1 | hk2
  · subst k
    have hE : eps ^ 0 * F11m = (⟨-7, 8⟩ : Z14) := by decide
    have him : ((eps ^ 0 * F11m) * γ ^ 3).im = 1 := by
      rw [← hα]
    rw [coeff_mul_cube'] at him
    refine ⟨γ.re, γ.im, ?_⟩
    simpa [hE] using him
  · subst k
    have hE : eps ^ 1 * F11m = (⟨343, 92⟩ : Z14) := by decide
    have him : ((eps ^ 1 * F11m) * γ ^ 3).im = 1 := by
      rw [← hα]
    rw [coeff_mul_cube'] at him
    exfalso
    apply no_form_343_92 γ.re γ.im
    simpa [hE] using him
  · subst k
    have hE : eps ^ 2 * F11m = (⟨10297, 2752⟩ : Z14) := by decide
    have him : ((eps ^ 2 * F11m) * γ ^ 3).im = 1 := by
      rw [← hα]
    rw [coeff_mul_cube'] at him
    exfalso
    apply no_form_10297_2752 γ.re γ.im
    simpa [hE] using him

theorem s25_reduction_two (hCube : CubeExtraction) {a t : Int}
    (h : 343 * t ^ 2 = 625 * a ^ 3 + 2) (ht : t % 5 = 2) :
    ∃ x y : Int, cubicForm 43841 11717 x y = 1 := by
  rcases s25_factorization_two h ht with ⟨β, hprim, hFβ, hnormβ⟩
  have ha7 : ¬ (7 : Int) ∣ a := not_seven_dvd_a_of_eq (q := 625) (by decide) h
  have hnot7 : ¬ (7 : Int) ∣ Z14.norm β := by
    rw [hnormβ]; exact not_seven_dvd_125_mul_cube ha7
  have hcube : ∃ c : Int, Z14.norm β = c ^ 3 := by
    refine ⟨5 * a, ?_⟩
    rw [hnormβ]
    simp [Int.pow_succ, Int.pow_zero]; grind
  rcases hCube β hcube hnot7 hprim with ⟨k, hk, γ, hγ⟩
  have hα : (⟨49 * t, 1⟩ : Z14) = (eps ^ k * F25p) * γ ^ 3 := by
    rw [← hFβ, hγ, ← Z14.mul_assoc, Z14.mul_comm F25p (eps ^ k)]
  have hk03 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk03 with hk0 | hk1 | hk2
  · subst k
    have hE : eps ^ 0 * F25p = (⟨49, 13⟩ : Z14) := by decide
    have him : ((eps ^ 0 * F25p) * γ ^ 3).im = 1 := by
      rw [← hα]
    rw [coeff_mul_cube'] at him
    exfalso
    apply no_form_49_13 γ.re γ.im
    simpa [hE] using him
  · subst k
    have hE : eps ^ 1 * F25p = (⟨1463, 391⟩ : Z14) := by decide
    have him : ((eps ^ 1 * F25p) * γ ^ 3).im = 1 := by
      rw [← hα]
    rw [coeff_mul_cube'] at him
    exfalso
    apply no_form_1463_391 γ.re γ.im
    simpa [hE] using him
  · subst k
    have hE : eps ^ 2 * F25p = (⟨43841, 11717⟩ : Z14) := by decide
    have him : ((eps ^ 2 * F25p) * γ ^ 3).im = 1 := by
      rw [← hα]
    rw [coeff_mul_cube'] at him
    refine ⟨γ.re, γ.im, ?_⟩
    simpa [hE] using him

theorem s25_reduction_three (hCube : CubeExtraction) {a t : Int}
    (h : 343 * t ^ 2 = 625 * a ^ 3 + 2) (ht : t % 5 = 3) :
    ∃ x y : Int, cubicForm (-7) (-1) x y = 1 := by
  rcases s25_factorization_three h ht with ⟨β, hprim, hFβ, hnormβ⟩
  have ha7 : ¬ (7 : Int) ∣ a := not_seven_dvd_a_of_eq (q := 625) (by decide) h
  have hnot7 : ¬ (7 : Int) ∣ Z14.norm β := by
    rw [hnormβ]; exact not_seven_dvd_125_mul_cube ha7
  have hcube : ∃ c : Int, Z14.norm β = c ^ 3 := by
    refine ⟨5 * a, ?_⟩
    rw [hnormβ]
    simp [Int.pow_succ, Int.pow_zero]; grind
  rcases hCube β hcube hnot7 hprim with ⟨k, hk, γ, hγ⟩
  have hα : (⟨49 * t, 1⟩ : Z14) = (eps ^ k * F25m) * γ ^ 3 := by
    rw [← hFβ, hγ, ← Z14.mul_assoc, Z14.mul_comm F25m (eps ^ k)]
  have hk03 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk03 with hk0 | hk1 | hk2
  · subst k
    have hE : eps ^ 0 * F25m = (⟨-7, -1⟩ : Z14) := by decide
    have him : ((eps ^ 0 * F25m) * γ ^ 3).im = 1 := by
      rw [← hα]
    rw [coeff_mul_cube'] at him
    refine ⟨γ.re, γ.im, ?_⟩
    simpa [hE] using him
  · subst k
    have hE : eps ^ 1 * F25m = (⟨-161, -43⟩ : Z14) := by decide
    have him : ((eps ^ 1 * F25m) * γ ^ 3).im = 1 := by
      rw [← hα]
    rw [coeff_mul_cube'] at him
    exfalso
    apply no_form_neg161_neg43 γ.re γ.im
    simpa [hE] using him
  · subst k
    have hE : eps ^ 2 * F25m = (⟨-4823, -1289⟩ : Z14) := by decide
    have him : ((eps ^ 2 * F25m) * γ ^ 3).im = 1 := by
      rw [← hα]
    rw [coeff_mul_cube'] at him
    exfalso
    apply no_form_neg4823_neg1289 γ.re γ.im
    simpa [hE] using him

theorem s11_reduction_to_two_thue (hCube : CubeExtraction) {a t : Int}
    (h : 343 * t ^ 2 = 121 * a ^ 3 + 2) :
    (∃ x y : Int, cubicForm 496937 132812 x y = 1) ∨
    (∃ x y : Int, cubicForm (-7) 8 x y = 1) := by
  have ht := t_mod11_of_eq h
  rcases ht with ht1 | ht10
  · exact Or.inl (s11_reduction_one hCube h ht1)
  · exact Or.inr (s11_reduction_ten hCube h ht10)

theorem s25_reduction_to_two_thue (hCube : CubeExtraction) {a t : Int}
    (h : 343 * t ^ 2 = 625 * a ^ 3 + 2) :
    (∃ x y : Int, cubicForm 43841 11717 x y = 1) ∨
    (∃ x y : Int, cubicForm (-7) (-1) x y = 1) := by
  have ht := t_mod5_of_eq h
  rcases ht with ht2 | ht3
  · exact Or.inl (s25_reduction_two hCube h ht2)
  · exact Or.inr (s25_reduction_three hCube h ht3)



theorem b7_reduction_to_four_thue (hCube : CubeExtraction) {a t : Int}
    (h : 343 * t ^ 2 = 121 * a ^ 3 + 2 ∨ 343 * t ^ 2 = 625 * a ^ 3 + 2) :
    (∃ x y : Int, cubicForm 496937 132812 x y = 1) ∨
    (∃ x y : Int, cubicForm (-7) 8 x y = 1) ∨
    (∃ x y : Int, cubicForm 43841 11717 x y = 1) ∨
    (∃ x y : Int, cubicForm (-7) (-1) x y = 1) := by
  rcases h with h11 | h25
  · rcases s11_reduction_to_two_thue hCube h11 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases s25_reduction_to_two_thue hCube h25 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

#print axioms primitive_of_factor
#print axioms norm_alpha_of_eq
#print axioms s11_factorization_one
#print axioms s11_factorization_ten
#print axioms s25_factorization_two
#print axioms s25_factorization_three
#print axioms no_solution_of_cubicResidue_false
#print axioms no_form_553_148
#print axioms no_form_16583_4432
#print axioms no_form_343_92
#print axioms no_form_10297_2752
#print axioms no_form_49_13
#print axioms no_form_1463_391
#print axioms no_form_neg161_neg43
#print axioms no_form_neg4823_neg1289
#print axioms s11_reduction_to_two_thue
#print axioms s25_reduction_to_two_thue
#print axioms b7_reduction_to_four_thue

end B7Sqrt14Descent
