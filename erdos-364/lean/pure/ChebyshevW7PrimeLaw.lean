/-
  ChebyshevW7PrimeLaw.lean
  ------------------------
  Entry 044: Prime-factor law for the degree-7 Chebyshev quotient `W_7`, cube-kernel
  bounds, and the Runge square squeeze.

  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no `Real`, no `sorry`,
  no `native_decide`).

  Main theorems (all over standard axioms `[propext, Classical.choice, Quot.sound]`):

  1. `W7_prime_factor_mod28`: for every prime `p` and integer `y`, if `p ≠ 7`
     and `p ∣ W_7(y) = 64 y^6 - 112 y^4 + 56 y^2 - 7`, then
       `p % 28 = 1 ∨ p % 28 = 27`   (i.e. `p ≡ ±1 (mod 28)`).

     Proof architecture (all self-contained):
     - In the ring `R = (Z/pZ)[W]/(W^2 - d)` with `d = y^2 - 1`, represented by
       pairs `(a, b)` with multiplication `(a + bW)(c + eW) = ac + be d + (ae + bc) W`,
       let `z = y + W`. One has `z^{-1} = y - W`, and `z + z^{-1} = 2y`.
     - `p ∣ W_7(y)` and `p ≠ 7` force `p ∤ y`, `p ∤ y^2 - 1` and `p ≠ 2`.
     - Exact power computation gives `z^7 = (T_7(y), U_6(y))`,
       `z^14 = (2 T_7(y)^2 - 1, 2 T_7(y) U_6(y)) ≡ (-1, 0)`,
       hence `z^14 ≡ -1` and `z^28 ≡ 1`, while `z^k ≠ 1 (mod p)` for every
       proper divisor `k ∈ {1, 2, 4, 7, 14}` of `28`.
     - A self-contained binomial theorem in `R` (with Pascal's rule and prime
       divisibility of `C(p,k)` for `0 < k < p`) yields Freshman's dream
       `(a + b)^p ≡ a^p + b^p`, hence `z^p ≡ (y^p, d^{(p-1)/2})`.
     - Fermat's little theorem (also derived from the same binomial theorem) and
       `r^2 ≡ 1 (mod p) ⇒ r ≡ ±1 (mod p)` give `z^p ≡ z` or `z^p ≡ z^{-1}`.
       Thus `z^{p-1} ≡ 1` or `z^{p+1} ≡ 1`; the exact order `28` of `z` gives
       `28 ∣ p - 1` or `28 ∣ p + 1`.

  2. `W7_cube_kernel_mod56`: if `W_7(y) = u^2 v^3` with `v > 0`, then `v ≡ 1 (mod 56)`.
     This combines the mod-8 cube-kernel lock with the prime-factor law above
     (every prime factor of `v` lies in `±1 mod 28`).

  3. `W7_cube_kernel_lower_bound`: `W_7(y) = u^2 v^3`, `v > 0` ⇒ `v = 1 ∨ 113 ≤ v`; and `2 ≤ |y|` ⇒ `W7_cube_kernel_lower_bound_abs_ge_two` gives `113 ≤ v`.
     Runge: with `A(y) = 8 y^3 - 7 y`, `W_7(y) - A(y)^2 = 7 (y^2 - 1)` and
     `(A(y) + 1)^2 - W_7(y) = 16 y^3 - 7 y^2 - 14 y + 8`; for `y ≥ 2`, `A(y)^2 < W_7(y) < (A(y) + 1)^2`,
     giving `W7_not_square_of_abs_ge_two` (using `W_7(-y) = W_7(y)`); at `y = ±1`, `W_7(±1) = 1` realizes `v = 1`.

  Auxiliary APIs exported by this file include
  `RPow`, `RMul`, `RAdd`, `ZEq`, `scalar_add_pow_binomial`,
  `sumR_binomial_prime_mod`, `nat_pow_prime_mod`, `int_pow_prime_mod`,
  `sq_eq_one_emod`, `W7_seven_valuation_one`, `W7_cube_kernel_mod8`,
  `W7_cube_kernel_prime_dvd_property`, `W7RungeA`, `W7_runge_identity_one`, `W7_runge_identity_two`, `W7_not_square_of_abs_ge_two`.
-/

set_option maxRecDepth 100000

namespace ChebyshevW7PrimeLaw


def RMul (d : Int) (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 + x.2 * y.2 * d, x.1 * y.2 + x.2 * y.1)

def RAdd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)

def RZero : Int × Int := (0, 0)
def ROne : Int × Int := (1, 0)

def RSmul (c : Int) (x : Int × Int) : Int × Int := (c * x.1, c * x.2)

theorem RMul_comm (d : Int) (x y : Int × Int) : RMul d x y = RMul d y x := by
  simp [RMul]; grind

theorem RMul_assoc (d : Int) (x y z : Int × Int) :
    RMul d (RMul d x y) z = RMul d x (RMul d y z) := by
  simp [RMul]; grind

theorem RMul_add_left (d : Int) (x y z : Int × Int) :
    RMul d x (RAdd y z) = RAdd (RMul d x y) (RMul d x z) := by
  simp [RMul, RAdd]; grind

theorem RMul_add_right (d : Int) (x y z : Int × Int) :
    RMul d (RAdd x y) z = RAdd (RMul d x z) (RMul d y z) := by
  simp [RMul, RAdd]; grind

theorem RMul_one_left (d : Int) (x : Int × Int) : RMul d ROne x = x := by
  ext <;> simp [RMul, ROne]

theorem RMul_one_right (d : Int) (x : Int × Int) : RMul d x ROne = x := by
  ext <;> simp [RMul, ROne]

theorem RMul_zero_left (d : Int) (x : Int × Int) : RMul d RZero x = RZero := by
  ext <;> simp [RMul, RZero]

theorem RMul_zero_right (d : Int) (x : Int × Int) : RMul d x RZero = RZero := by
  ext <;> simp [RMul, RZero]

theorem RAdd_comm (x y : Int × Int) : RAdd x y = RAdd y x := by
  ext <;> simp [RAdd] <;> grind

theorem RAdd_assoc (x y z : Int × Int) : RAdd (RAdd x y) z = RAdd x (RAdd y z) := by
  ext <;> simp [RAdd] <;> grind

theorem RAdd_zero (x : Int × Int) : RAdd x RZero = x := by
  ext <;> simp [RAdd, RZero]

theorem RAdd_comm_assoc (x y z : Int × Int) : RAdd x (RAdd y z) = RAdd y (RAdd x z) := by
  ext <;> simp [RAdd] <;> grind

theorem RSmul_add (c : Int) (x y : Int × Int) :
    RSmul c (RAdd x y) = RAdd (RSmul c x) (RSmul c y) := by
  ext <;> simp [RSmul, RAdd] <;> grind

theorem RSmul_smul (c e : Int) (x : Int × Int) : RSmul c (RSmul e x) = RSmul (c * e) x := by
  ext <;> simp [RSmul] <;> grind

theorem RSmul_zero (c : Int) : RSmul c RZero = RZero := by
  ext <;> simp [RSmul, RZero]

theorem RSmul_mul_left (d : Int) (c : Int) (x y : Int × Int) :
    RMul d (RSmul c x) y = RSmul c (RMul d x y) := by
  ext <;> simp [RMul, RSmul] <;> grind

theorem RSmul_mul_right (d : Int) (c : Int) (x y : Int × Int) :
    RMul d x (RSmul c y) = RSmul c (RMul d x y) := by
  ext <;> simp [RMul, RSmul] <;> grind

def RPow (d : Int) (x : Int × Int) : Nat → Int × Int
  | 0 => ROne
  | n + 1 => RMul d (RPow d x n) x

theorem RPow_zero (d : Int) (x : Int × Int) : RPow d x 0 = ROne := rfl

theorem RPow_succ (d : Int) (x : Int × Int) (n : Nat) :
    RPow d x (n + 1) = RMul d (RPow d x n) x := rfl

theorem RPow_add (d : Int) (x : Int × Int) (m n : Nat) :
    RPow d x (m + n) = RMul d (RPow d x m) (RPow d x n) := by
  induction n with
  | zero => simp [RPow, RMul_one_right]
  | succ n ih =>
      rw [show m + (n + 1) = (m + n) + 1 by omega, RPow_succ, ih, RPow_succ,
        RMul_assoc]

def sumR (f : Nat → Int × Int) : Nat → Int × Int
  | 0 => RZero
  | n + 1 => RAdd (sumR f n) (f n)

theorem sumR_succ (f : Nat → Int × Int) (n : Nat) :
    sumR f (n + 1) = RAdd (sumR f n) (f n) := rfl

theorem sumR_congr (f g : Nat → Int × Int) (n : Nat)
    (h : ∀ k, k < n → f k = g k) : sumR f n = sumR g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumR_succ, sumR_succ, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem sumR_add (f g : Nat → Int × Int) (n : Nat) :
    sumR (fun k => RAdd (f k) (g k)) n = RAdd (sumR f n) (sumR g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumR_succ, sumR_succ, ih, sumR_succ]
      -- (F + G) + (f n + g n) = (F + f n) + (G + g n)
      simp only [RAdd]
      grind

theorem sumR_mul_right (d : Int) (f : Nat → Int × Int) (x : Int × Int) (n : Nat) :
    RMul d (sumR f n) x = sumR (fun k => RMul d (f k) x) n := by
  induction n with
  | zero => exact RMul_zero_left d x
  | succ n ih =>
      rw [sumR_succ, RMul_add_right, ih, sumR_succ]

theorem sumR_shift_zero (f : Nat → Int × Int) (n : Nat) (h0 : f 0 = RZero) :
    sumR f (n + 1) = sumR (fun k => f (k + 1)) n := by
  induction n with
  | zero => simp [sumR, h0, RAdd, RZero]
  | succ n ih =>
      rw [show n + 1 + 1 = (n + 1) + 1 by omega, sumR_succ, ih, sumR_succ]

theorem sumR_RSmul (c : Int) (f : Nat → Int × Int) (n : Nat) :
    RSmul c (sumR f n) = sumR (fun k => RSmul c (f k)) n := by
  induction n with
  | zero => ext <;> simp [RSmul, RZero, sumR]
  | succ n ih =>
      rw [sumR_succ, RSmul_add, ih, sumR_succ]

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

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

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

def RScalar (c : Int) : Int × Int := (c, 0)

theorem RMul_RScalar_left (d : Int) (c : Int) (x : Int × Int) :
    RMul d (RScalar c) x = RSmul c x := by
  ext <;> simp [RMul, RScalar, RSmul] <;> grind

theorem RMul_RScalar_right (d : Int) (c : Int) (x : Int × Int) :
    RMul d x (RScalar c) = RSmul c x := by
  ext <;> simp [RMul, RScalar, RSmul] <;> grind

theorem RSmul_RSmul_comm (c e : Int) (x : Int × Int) :
    RSmul c (RSmul e x) = RSmul e (RSmul c x) := by
  ext <;> simp [RSmul] <;> grind

theorem RAdd_RSmul_same (c e : Int) (x : Int × Int) :
    RAdd (RSmul c x) (RSmul e x) = RSmul (c + e) x := by
  ext <;> simp [RAdd, RSmul] <;> grind

theorem RSmul_one (x : Int × Int) : RSmul 1 x = x := by
  ext <;> simp [RSmul]

def term (d : Int) (a : Int) (w : Int × Int) (n k : Nat) : Int × Int :=
  RSmul ((choose n k : Nat) : Int) (RSmul (a ^ (n - k)) (RPow d w k))

def termA (d : Int) (a : Int) (w : Int × Int) (n k : Nat) : Int × Int :=
  RSmul ((choose n k : Nat) : Int) (RSmul (a ^ (n + 1 - k)) (RPow d w k))

def termW (d : Int) (a : Int) (w : Int × Int) (n k : Nat) : Int × Int :=
  RSmul ((choose n k : Nat) : Int) (RSmul (a ^ (n - k)) (RPow d w (k + 1)))

theorem term_mul_scalar (d : Int) (a : Int) (w : Int × Int) (n k : Nat) (hk : k ≤ n) :
    RMul d (term d a w n k) (RScalar a) = termA d a w n k := by
  unfold term termA
  rw [RSmul_mul_left, RSmul_mul_left, RMul_RScalar_right]
  have hpow : a ^ (n - k) * a = a ^ (n + 1 - k) := by
    rw [show a ^ (n + 1 - k) = a ^ ((n - k) + 1) by congr 1; omega, Int.pow_succ]
  have hinner : RSmul (a ^ (n - k)) (RSmul a (RPow d w k)) =
      RSmul (a ^ (n - k) * a) (RPow d w k) := RSmul_smul _ _ _
  rw [hinner, hpow]

theorem term_mul_w (d : Int) (a : Int) (w : Int × Int) (n k : Nat) :
    RMul d (term d a w n k) w = termW d a w n k := by
  unfold term termW
  rw [RSmul_mul_left, RSmul_mul_left, RPow_succ]

theorem termA_add_termW (d : Int) (a : Int) (w : Int × Int) (n j : Nat) (hj : j + 1 ≤ n + 1) :
    RAdd (termA d a w n (j + 1)) (termW d a w n j) = term d a w (n + 1) (j + 1) := by
  have hcoeff : choose (n + 1) (j + 1) = choose n j + choose n (j + 1) := rfl
  have hcast : ((choose (n + 1) (j + 1) : Nat) : Int) =
      ((choose n j : Nat) : Int) + ((choose n (j + 1) : Nat) : Int) := by
    rw [hcoeff, Int.natCast_add]
  have hexp : n + 1 - (j + 1) = n - j := by omega
  have hA : termA d a w n (j + 1) =
      RSmul ((choose n (j + 1) : Nat) : Int) (RSmul (a ^ (n - j)) (RPow d w (j + 1))) := by
    unfold termA; rw [hexp]
  have hW : termW d a w n j =
      RSmul ((choose n j : Nat) : Int) (RSmul (a ^ (n - j)) (RPow d w (j + 1))) := rfl
  rw [hA, hW, RAdd_RSmul_same]
  unfold term
  rw [hcast, hexp, Int.add_comm]

theorem termA_zero (d : Int) (a : Int) (w : Int × Int) (n : Nat) :
    termA d a w n 0 = term d a w (n + 1) 0 := by
  unfold termA term
  simp [choose_zero, RSmul_one, RPow, ROne]

theorem termW_self (d : Int) (a : Int) (w : Int × Int) (n : Nat) :
    termW d a w n n = term d a w (n + 1) (n + 1) := by
  unfold termW term
  simp [choose_self, RSmul_one]

theorem hshift_le (d : Int) (a : Int) (w : Int × Int) (n : Nat) :
    ∀ m : Nat, m ≤ n + 1 →
      RAdd (sumR (termA d a w n) (m + 1)) (sumR (termW d a w n) m) =
        sumR (term d a w (n + 1)) (m + 1) := by
  intro m hm
  induction m with
  | zero => simp [sumR, termA_zero, RAdd_zero]
  | succ m ih =>
      have hm' : m ≤ n + 1 := by omega
      have ih' := ih hm'
      have hstep : m + 1 ≤ n + 1 := by omega
      rw [sumR_succ (termA d a w n) (m + 1), sumR_succ (termW d a w n) m,
        sumR_succ (term d a w (n + 1)) (m + 1)]
      -- LHS = ((sumA m+1 + A) + (sumW m + W))
      -- rearrange
      have hassoc : RAdd (RAdd (sumR (termA d a w n) (m + 1)) (termA d a w n (m + 1)))
          (RAdd (sumR (termW d a w n) m) (termW d a w n m)) =
          RAdd (RAdd (sumR (termA d a w n) (m + 1)) (sumR (termW d a w n) m))
            (RAdd (termA d a w n (m + 1)) (termW d a w n m)) := by
        ext <;> simp [RAdd] <;> grind
      rw [hassoc, ih', termA_add_termW d a w n m hstep]

theorem scalar_add_pow_binomial (d : Int) (a : Int) (w : Int × Int) :
    ∀ n : Nat, RPow d (RAdd (RScalar a) w) n =
      sumR (term d a w n) (n + 1) := by
  intro n
  induction n with
  | zero =>
      simp [RPow, ROne, sumR, term, choose, RSmul, RAdd, RZero]
  | succ n ih =>
      rw [RPow_succ, ih]
      rw [RMul_add_left d (sumR (term d a w n) (n + 1)) (RScalar a) w]
      rw [sumR_mul_right d (term d a w n) (RScalar a) (n + 1)]
      rw [sumR_mul_right d (term d a w n) w (n + 1)]
      have hA : sumR (fun k => RMul d (term d a w n k) (RScalar a)) (n + 1) =
          sumR (termA d a w n) (n + 1) := by
        apply sumR_congr
        intro k hk
        exact term_mul_scalar d a w n k (by omega)
      have hW : sumR (fun k => RMul d (term d a w n k) w) (n + 1) =
          sumR (termW d a w n) (n + 1) := by
        apply sumR_congr
        intro k hk
        exact term_mul_w d a w n k
      rw [hA, hW]
      -- split sum W
      rw [sumR_succ (termW d a w n) n]
      have hsh := hshift_le d a w n n (by omega)
      rw [← RAdd_assoc, hsh, termW_self, sumR_succ (term d a w (n + 1)) (n + 1)]

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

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

theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ choose p k := by
  have hp2 : 2 ≤ p := hp.1
  have hmul : k * choose p k = p * choose (p - 1) (k - 1) := by
    have h := mul_choose_succ (p - 1) (k - 1)
    have hk : k - 1 + 1 = k := by omega
    have hp' : p - 1 + 1 = p := by omega
    simpa [hk, hp'] using h
  have hdvd : p ∣ k * choose p k := ⟨choose (p - 1) (k - 1), by rw [hmul]⟩
  rcases prime_dvd_mul_nat hp hdvd with hk' | hc
  · have hle : p ≤ k := Nat.le_of_dvd hk0 hk'
    omega
  · exact hc

def ZEq (p : Nat) (x y : Int × Int) : Prop :=
  x.1 % (p : Int) = y.1 % (p : Int) ∧ x.2 % (p : Int) = y.2 % (p : Int)

theorem ZEq_refl (p : Nat) (x : Int × Int) : ZEq p x x := ⟨rfl, rfl⟩

theorem ZEq_symm {p : Nat} {x y : Int × Int} (h : ZEq p x y) : ZEq p y x := ⟨h.1.symm, h.2.symm⟩

theorem ZEq_trans {p : Nat} {x y z : Int × Int} (h1 : ZEq p x y) (h2 : ZEq p y z) : ZEq p x z :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

instance zEqDecidable (p : Nat) (x y : Int × Int) : Decidable (ZEq p x y) :=
  inferInstanceAs (Decidable (x.1 % (p : Int) = y.1 % (p : Int) ∧ x.2 % (p : Int) = y.2 % (p : Int)))

theorem int_add_mod_congr {p : Nat} {a b c d : Int}
    (h1 : a % (p : Int) = c % (p : Int)) (h2 : b % (p : Int) = d % (p : Int)) :
    (a + b) % (p : Int) = (c + d) % (p : Int) := by
  rw [Int.add_emod a b (p : Int), Int.add_emod c d (p : Int), h1, h2]

theorem int_mul_mod_congr {p : Nat} {a b c d : Int}
    (h1 : a % (p : Int) = c % (p : Int)) (h2 : b % (p : Int) = d % (p : Int)) :
    (a * b) % (p : Int) = (c * d) % (p : Int) := by
  rw [Int.mul_emod a b (p : Int), Int.mul_emod c d (p : Int), h1, h2]

theorem RAdd_eq {p : Nat} {x x' y y' : Int × Int} (hx : ZEq p x x') (hy : ZEq p y y') :
    ZEq p (RAdd x y) (RAdd x' y') := by
  constructor
  · exact int_add_mod_congr hx.1 hy.1
  · exact int_add_mod_congr hx.2 hy.2

theorem RMul_eq {p : Nat} {d : Int} {x x' y y' : Int × Int}
    (hx : ZEq p x x') (hy : ZEq p y y') :
    ZEq p (RMul d x y) (RMul d x' y') := by
  constructor
  · exact int_add_mod_congr (int_mul_mod_congr hx.1 hy.1)
      (int_mul_mod_congr (int_mul_mod_congr hx.2 hy.2) rfl)
  · exact int_add_mod_congr (int_mul_mod_congr hx.1 hy.2)
      (int_mul_mod_congr hx.2 hy.1)

theorem RSmul_eq {p : Nat} (c : Int) {x x' : Int × Int} (hx : ZEq p x x') :
    ZEq p (RSmul c x) (RSmul c x') := by
  constructor
  · exact int_mul_mod_congr rfl hx.1
  · exact int_mul_mod_congr rfl hx.2

def chebT7 (y : Int) : Int := 64 * y ^ 7 - 112 * y ^ 5 + 56 * y ^ 3 - 7 * y

def chebW7 (y : Int) : Int := 64 * y ^ 6 - 112 * y ^ 4 + 56 * y ^ 2 - 7

def U6 (y : Int) : Int := 64 * y ^ 6 - 80 * y ^ 4 + 24 * y ^ 2 - 1

theorem rpow2_eq (y : Int) :
    RPow (y ^ 2 - 1) (y, 1) 2 = (2 * y ^ 2 - 1, 2 * y) := by
  simp [RPow, RMul, ROne]
  grind

theorem rpow7_eq (y : Int) :
    RPow (y ^ 2 - 1) (y, 1) 7 = (chebT7 y, U6 y) := by
  simp [RPow, RMul, ROne, chebT7, U6]
  grind

theorem cheb_T7_mul (y : Int) : chebT7 y = y * chebW7 y := by
  unfold chebT7 chebW7; simp [Int.pow_succ, Int.pow_zero]; grind

theorem cheb_identity (y : Int) : chebT7 y ^ 2 + (1 - y ^ 2) * U6 y ^ 2 = 1 := by
  unfold chebT7 U6; grind

theorem rpow14_eq (y : Int) :
    RPow (y ^ 2 - 1) (y, 1) 14 = (2 * chebT7 y ^ 2 - 1, 2 * chebT7 y * U6 y) := by
  rw [show (14 : Nat) = 7 + 7 by decide, RPow_add, rpow7_eq]
  simp only [RMul]
  have hid := cheb_identity y
  ext <;> grind

theorem rpow28_eq (y : Int) :
    RPow (y ^ 2 - 1) (y, 1) 28 =
      ((2 * chebT7 y ^ 2 - 1) ^ 2 + (2 * chebT7 y * U6 y) ^ 2 * (y ^ 2 - 1),
       2 * (2 * chebT7 y ^ 2 - 1) * (2 * chebT7 y * U6 y)) := by
  rw [show (28 : Nat) = 14 + 14 by decide, RPow_add, rpow14_eq]
  simp only [RMul]
  ext <;> simp [Int.pow_succ, Int.pow_zero] <;> grind

theorem RAdd_zero_left (x : Int × Int) : RAdd RZero x = x := by
  rw [RAdd_comm, RAdd_zero]

theorem sumR_shift_right (f : Nat → Int × Int) (n : Nat) :
    sumR f (n + 1) = RAdd (f 0) (sumR (fun k => f (k + 1)) n) := by
  induction n with
  | zero => simp [sumR, RAdd_zero, RAdd_zero_left]
  | succ n ih =>
      rw [sumR_succ, ih, RAdd_assoc, sumR_succ]

theorem sumR_ZEq_congr {p : Nat} (f g : Nat → Int × Int) (n : Nat)
    (h : ∀ k, k < n → ZEq p (f k) (g k)) : ZEq p (sumR f n) (sumR g n) := by
  induction n with
  | zero => exact ZEq_refl p RZero
  | succ n ih =>
      rw [sumR_succ, sumR_succ]
      exact RAdd_eq (ih (fun k hk => h k (by omega))) (h n (by omega))

theorem sumR_prefix_zero (f : Nat → Int × Int) (n : Nat)
    (h : ∀ k, k < n → f k = RZero) : sumR f n = RZero := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumR_succ, ih (fun k hk => h k (by omega)), h n (by omega), RAdd_zero]

theorem sumR_last (f : Nat → Int × Int) (n : Nat)
    (h : ∀ k, k < n → f k = RZero) : sumR f (n + 1) = f n := by
  rw [sumR_succ, sumR_prefix_zero f n h, RAdd_zero_left]

theorem sumR_middle_zero (g : Nat → Int × Int) (p : Nat) (hp : 1 ≤ p)
    (hzero : ∀ k, 0 < k → k < p → g k = RZero) :
    sumR g (p + 1) = RAdd (g 0) (g p) := by
  rw [sumR_shift_right]
  have hshift : sumR (fun k => g (k + 1)) p = g p := by
    cases p with
    | zero => omega
    | succ n =>
        have := sumR_last (fun k => g (k + 1)) n (fun k hk => by
          apply hzero (k + 1)
          · omega
          · omega)
        simpa using this
  rw [hshift]

theorem RSmul_dvd_zero {p : Nat} {c : Nat} (hc : p ∣ c) (x : Int × Int) :
    ZEq p (RSmul (c : Int) x) RZero := by
  constructor
  · have hd : (p : Int) ∣ (c : Int) := Int.ofNat_dvd.mpr hc
    have hd1 : (p : Int) ∣ (c : Int) * x.1 := Int.dvd_mul_of_dvd_left (c := x.1) hd
    have h0 : (c : Int) * x.1 % (p : Int) = 0 := Int.emod_eq_zero_of_dvd hd1
    show (c : Int) * x.1 % (p : Int) = RZero.1 % (p : Int)
    rw [h0]; simp [RZero]
  · have hd : (p : Int) ∣ (c : Int) := Int.ofNat_dvd.mpr hc
    have hd1 : (p : Int) ∣ (c : Int) * x.2 := Int.dvd_mul_of_dvd_left (c := x.2) hd
    have h0 : (c : Int) * x.2 % (p : Int) = 0 := Int.emod_eq_zero_of_dvd hd1
    show (c : Int) * x.2 % (p : Int) = RZero.2 % (p : Int)
    rw [h0]; simp [RZero]

theorem term_mid_zero {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p)
    (d : Int) (a : Int) (w : Int × Int) :
    ZEq p (term d a w p k) RZero := by
  unfold term
  exact RSmul_dvd_zero (prime_dvd_choose hp hk0 hkp) _

theorem sumR_binomial_prime_mod (d : Int) (a : Int) (w : Int × Int) {p : Nat}
    (hp : IsPrime p) :
    ZEq p (sumR (term d a w p) (p + 1))
      (RAdd (term d a w p 0) (term d a w p p)) := by
  let g : Nat → Int × Int := fun k =>
    if k = 0 then term d a w p 0
    else if k = p then term d a w p p
    else RZero
  have hcongr : ZEq p (sumR (term d a w p) (p + 1)) (sumR g (p + 1)) := by
    apply sumR_ZEq_congr
    intro k hk
    by_cases hk0 : k = 0
    · rw [hk0]
      have hg0 : g 0 = term d a w p 0 := by simp [g]
      rw [hg0]
      exact ZEq_refl p _
    · by_cases hkp : k = p
      · rw [hkp]
        have hgp : g p = term d a w p p := by
          simp [g, Nat.ne_of_gt (show 0 < p by have := hp.1; omega)]
        rw [hgp]
        exact ZEq_refl p _
      · have hpos : 0 < k := by omega
        have hlt : k < p := by omega
        have hz := term_mid_zero hp hpos hlt d a w
        have hgk : g k = RZero := by simp [g, hk0, hkp]
        rw [hgk]
        exact hz
  have hg : sumR g (p + 1) = RAdd (g 0) (g p) := by
    apply sumR_middle_zero g p (by have := hp.1; omega)
    intro k hk0 hkp
    simp [g, Nat.ne_of_gt hk0, Nat.ne_of_lt hkp]
  have hg0 : g 0 = term d a w p 0 := by simp [g]
  have hgp : g p = term d a w p p := by
    simp [g, Nat.ne_of_gt (show 0 < p by have := hp.1; omega)]
  have hgeq : sumR g (p + 1) = RAdd (term d a w p 0) (term d a w p p) := by
    rw [hg, hg0, hgp]
  rw [hgeq] at hcongr
  exact hcongr

theorem RPow_scalar (d a : Int) (n : Nat) : RPow d (RScalar a) n = RScalar (a ^ n) := by
  induction n with
  | zero => simp [RPow, ROne, RScalar]
  | succ n ih =>
      rw [RPow_succ, ih]
      ext <;> simp [RMul, RScalar, Int.pow_succ] <;> grind

theorem RAdd_scalar (a b : Int) : RAdd (RScalar a) (RScalar b) = RScalar (a + b) := by
  ext <;> simp [RAdd, RScalar]

theorem rpow_W_two (d : Int) : RPow d (0, 1) 2 = (d, 0) := by
  simp [RPow, RMul, ROne]

theorem rpow_W_even (d : Int) (k : Nat) : RPow d (0, 1) (2 * k) = (d ^ k, 0) := by
  induction k with
  | zero => simp [RPow, ROne]
  | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, RPow_add, rpow_W_two, ih]
      ext <;> simp [RMul, Int.pow_succ]

theorem rpow_W_odd (d : Int) (k : Nat) : RPow d (0, 1) (2 * k + 1) = (0, d ^ k) := by
  rw [RPow_succ, rpow_W_even]
  ext <;> simp [RMul]

theorem term_zero (d : Int) (a : Int) (w : Int × Int) (n : Nat) :
    term d a w n 0 = RScalar (a ^ n) := by
  unfold term RScalar
  simp [choose_zero, RPow, ROne, RSmul]

theorem term_last (d : Int) (a : Int) (w : Int × Int) (n : Nat) :
    term d a w n n = RPow d w n := by
  unfold term
  simp [choose_self, RSmul]

theorem nat_pow_prime_mod {p : Nat} (hp : IsPrime p) : ∀ r : Nat, r ^ p % p = r % p := by
  intro r
  induction r with
  | zero =>
      have hp_pos : 0 < p := by have := hp.1; omega
      rw [Nat.zero_pow hp_pos]
  | succ r ih =>
      have hbin := scalar_add_pow_binomial 0 r (RScalar 1) p
      have hcol := sumR_binomial_prime_mod 0 r (RScalar 1) hp
      rw [← hbin] at hcol
      have hL : RPow 0 (RAdd (RScalar r) (RScalar 1)) p = RScalar ((r + 1) ^ p) := by
        rw [RAdd_scalar, RPow_scalar]
      have hR : RAdd (term 0 r (RScalar 1) p 0) (term 0 r (RScalar 1) p p) =
          RScalar (r ^ p + 1) := by
        rw [term_zero, term_last, RPow_scalar]
        have h1 : (1 : Int) ^ p = 1 := Int.one_pow
        rw [RAdd_scalar]
        congr 1
        rw [h1]
      rw [hL, hR] at hcol
      have hmod : (r + 1) ^ p % p = (r ^ p + 1) % p := by
        apply Int.natCast_inj.mp
        rw [Int.natCast_emod, Int.natCast_emod]
        have h' : ((↑r + 1 : Int)) ^ p % (p : Int) = ((↑r) ^ p + 1) % (p : Int) := by
          have h := hcol.1
          simpa [RScalar] using h
        simpa [Int.natCast_pow, Int.natCast_add, Int.natCast_one] using h'
      rw [hmod, Nat.add_mod, ih, ← Nat.add_mod]

theorem int_pow_mod_congr {p : Nat} {a b : Int} (h : a % (p : Int) = b % (p : Int)) :
    ∀ n : Nat, a ^ n % (p : Int) = b ^ n % (p : Int) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Int.pow_succ, Int.pow_succ]
      exact int_mul_mod_congr ih h

theorem int_pow_prime_mod {p : Nat} (hp : IsPrime p) (a : Int) :
    a ^ p % (p : Int) = a % (p : Int) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  let n : Nat := (a % (p : Int)).toNat
  have hn0 : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  have hn_cast : (n : Int) = a % (p : Int) := Int.toNat_of_nonneg hn0
  have hmod : a % (p : Int) = (n : Int) % (p : Int) := by
    rw [hn_cast, Int.emod_emod]
  have h1 : a ^ p % (p : Int) = (n : Int) ^ p % (p : Int) := int_pow_mod_congr hmod p
  rw [h1]
  rw [← Int.natCast_pow n p]
  rw [← Int.natCast_emod (n ^ p) p]
  rw [nat_pow_prime_mod hp n]
  rw [Int.natCast_emod n p, hn_cast, Int.emod_emod]

theorem neg_one_emod (p : Nat) (hp : 2 ≤ p) : (-1 : Int) % (p : Int) = (p : Int) - 1 := by
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp
  have h : (-1 : Int) = ((p : Int) - 1) + (p : Int) * (-1) := by grind
  rw [h, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem emod_eq_one_of_dvd_sub_one {p : Nat} (hp : 2 ≤ p) {r : Int}
    (h : (p : Int) ∣ r - 1) : r % (p : Int) = 1 := by
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp
  have h0 : (r - 1) % (p : Int) = 0 := Int.emod_eq_zero_of_dvd h
  have hr : r = (r - 1) + 1 := by grind
  rw [hr, Int.add_emod, h0]
  have h1 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1]
  have h1' : (0 : Int) ≤ 0 + 1 := by omega
  have h2' : 0 + 1 < (p : Int) := by omega
  simpa using Int.emod_eq_of_lt h1' h2'

theorem emod_eq_neg_one_of_dvd_add_one {p : Nat} (hp : 2 ≤ p) {r : Int}
    (h : (p : Int) ∣ r + 1) : r % (p : Int) = (p : Int) - 1 := by
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp
  have h0 : (r + 1) % (p : Int) = 0 := Int.emod_eq_zero_of_dvd h
  have hr : r = (r + 1) + (-1) := by grind
  rw [hr, Int.add_emod, h0, neg_one_emod p hp]
  have h1 : (0 : Int) ≤ 0 + ((p : Int) - 1) := by omega
  have h2 : 0 + ((p : Int) - 1) < (p : Int) := by omega
  simpa using Int.emod_eq_of_lt h1 h2

theorem sq_eq_one_emod {p : Nat} (hp : IsPrime p) (r : Int)
    (h : (r ^ 2) % (p : Int) = 1 % (p : Int)) :
    r % (p : Int) = 1 % (p : Int) ∨ r % (p : Int) = (p : Int) - 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp2
  have h1p : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  have hsub : (r ^ 2 - 1) % (p : Int) = 0 := by
    have h1 : (r ^ 2 - 1) = r ^ 2 + (-1) := by grind
    rw [h1, Int.add_emod, h, h1p, neg_one_emod p hp2]
    have h2 : (1 : Int) + ((p : Int) - 1) = (p : Int) := by omega
    rw [h2, Int.emod_self]
  have hfac : r ^ 2 - 1 = (r - 1) * (r + 1) := by grind
  rw [hfac] at hsub
  rcases prime_dvd_mul_int hp (Int.dvd_of_emod_eq_zero hsub) with hd | hd
  · left
    rw [h1p]
    exact emod_eq_one_of_dvd_sub_one hp2 hd
  · right
    exact emod_eq_neg_one_of_dvd_add_one hp2 hd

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

theorem eq_of_dvd_prime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q) : p = q := by
  rcases hq.2 p h with h1 | h2
  · have := hp.1; omega
  · exact h2

theorem W7_sub_one_factor (y : Int) :
    chebW7 y - 1 = 8 * (y ^ 2 - 1) * (8 * y ^ 4 - 6 * y ^ 2 + 1) := by
  unfold chebW7; grind

theorem W7_y_form (y : Int) :
    chebW7 y = y ^ 2 * (64 * y ^ 4 - 112 * y ^ 2 + 56) - 7 := by
  unfold chebW7; grind

theorem rpow4_eq (y : Int) :
    RPow (y ^ 2 - 1) (y, 1) 4 = (8 * y ^ 4 - 8 * y ^ 2 + 1, 8 * y ^ 3 - 4 * y) := by
  rw [show (4 : Nat) = 2 + 2 by decide, RPow_add, rpow2_eq]
  simp only [RMul]
  ext <;> grind


theorem W7_mod_eight (y : Int) : chebW7 y % 8 = 1 := by
  have h : chebW7 y = 8 * (8 * y ^ 6 - 14 * y ^ 4 + 7 * y ^ 2 - 1) + 1 := by
    unfold chebW7
    simp [Int.pow_succ, Int.pow_zero]
    grind
  rw [h, Int.mul_add_emod_self_left]
  decide

theorem W7_odd (y : Int) : chebW7 y % 2 = 1 := by
  have h1 := Int.emod_add_mul_ediv (chebW7 y) 8
  rw [W7_mod_eight y] at h1
  have h2 : chebW7 y = 8 * (chebW7 y / 8) + 1 := by omega
  have h3 : chebW7 y = 2 * (4 * (chebW7 y / 8)) + 1 := by rw [h2]; grind
  rw [h3, Int.mul_add_emod_self_left]
  decide

/-- `W_7(y) ≡ y^6 (mod 7)`. -/
theorem W7_mod_seven (y : Int) : chebW7 y % 7 = y ^ 6 % 7 := by
  have h : chebW7 y = 7 * (9 * y ^ 6 - 16 * y ^ 4 + 8 * y ^ 2 - 1) + y ^ 6 := by
    unfold chebW7
    simp [Int.pow_succ, Int.pow_zero]
    grind
  rw [h, Int.mul_add_emod_self_left]

/-- Powers modulo `7` depend only on the residue of the base. -/
theorem pow_emod_seven (y : Int) : ∀ n : Nat, y ^ n % 7 = (y % 7) ^ n % 7 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, Int.mul_emod, ih, Int.emod_emod, ← Int.mul_emod]

/-- If `7 ∤ y` then `y^6 ≡ 1 (mod 7)`. -/
theorem pow_six_mod_seven {y : Int} (hy : ¬ (7 : Int) ∣ y) : y ^ 6 % 7 = 1 := by
  have hr0 : 0 ≤ y % 7 := Int.emod_nonneg y (by decide)
  have hr7 : y % 7 < 7 := Int.emod_lt_of_pos y (by decide)
  have hne : y % 7 ≠ 0 := fun h0 => hy (Int.dvd_of_emod_eq_zero h0)
  have hp := pow_emod_seven y 6
  rw [hp]
  have hr : y % 7 = 1 ∨ y % 7 = 2 ∨ y % 7 = 3 ∨ y % 7 = 4 ∨ y % 7 = 5 ∨ y % 7 = 6 := by omega
  rcases hr with h | h | h | h | h | h <;> rw [h] <;> decide

/-- `7 ∣ W_7(y) ↔ 7 ∣ y`. -/
theorem W7_seven_dvd_iff {y : Int} : (7 : Int) ∣ chebW7 y ↔ (7 : Int) ∣ y := by
  constructor
  · intro h
    have h0 : chebW7 y % 7 = 0 := Int.emod_eq_zero_of_dvd h
    rw [W7_mod_seven] at h0
    have hdvd6 : (7 : Int) ∣ y ^ 6 := Int.dvd_of_emod_eq_zero h0
    have h3 : (7 : Int) ∣ y ^ 3 := by
      have h6 := hdvd6
      rw [show (6 : Nat) = 3 + 3 by decide, Int.pow_add] at h6
      rcases prime_dvd_mul_int isPrime7 h6 with h3 | h3 <;> exact h3
    have h3' : (7 : Int) ∣ y * (y * y) := by
      have h2 : y ^ 2 = y * y := by simp [Int.pow_succ, Int.pow_zero]
      rw [show (3 : Nat) = 1 + 2 by decide, Int.pow_add, Int.pow_one, h2] at h3
      exact h3
    rcases prime_dvd_mul_int isPrime7 h3' with hy | hy2
    · exact hy
    · rcases prime_dvd_mul_int isPrime7 hy2 with hy | hy <;> exact hy
  · intro h
    have hy2 : (7 : Int) ∣ y ^ 2 := by
      have h2 : y ^ 2 = y * y := by simp [Int.pow_succ, Int.pow_zero]
      rw [h2]
      exact Int.dvd_mul_of_dvd_left (c := y) h
    have hmul : (7 : Int) ∣ y ^ 6 := by
      have he : y ^ 6 = y ^ 2 * y ^ 2 * y ^ 2 := by
        simp [Int.pow_succ, Int.pow_zero]
        grind
      rw [he]
      exact Int.dvd_mul_of_dvd_left (c := y ^ 2) (Int.dvd_mul_of_dvd_left (c := y ^ 2) hy2)
    have hmod := W7_mod_seven y
    rw [Int.emod_eq_zero_of_dvd hmul] at hmod
    exact Int.dvd_of_emod_eq_zero hmod

/-- If `7 ∤ y` then `W_7(y) ≡ 1 (mod 7)`. -/
theorem W7_seven_ndvd_mod_seven {y : Int} (hy : ¬ (7 : Int) ∣ y) : chebW7 y % 7 = 1 := by
  rw [W7_mod_seven]
  exact pow_six_mod_seven hy

/-! ### 4. Exact 7-adic valuation and exclusion of the `7 ∣ y` branch -/

/-- **Exact 7-adic valuation**: if `7 ∣ y`, then `7 ∣ W_7(y)` but `49 ∤ W_7(y)`. -/
theorem W7_seven_valuation_one {y : Int} (h7 : (7 : Int) ∣ y) :
    (7 : Int) ∣ chebW7 y ∧ ¬ (49 : Int) ∣ chebW7 y := by
  rcases h7 with ⟨z, rfl⟩
  let B : Int := 64 * 7 ^ 5 * z ^ 6 - 112 * 7 ^ 3 * z ^ 4 + 56 * 7 * z ^ 2 - 1
  have h : chebW7 (7 * z) = 7 * B := by
    unfold chebW7 B
    simp [Int.pow_succ, Int.pow_zero]
    grind
  have hBmod : B % 7 = 6 := by
    have hB : B = 7 * (64 * 7 ^ 4 * z ^ 6 - 112 * 7 ^ 2 * z ^ 4 + 56 * z ^ 2) + (-1) := by
      unfold B
      grind
    rw [hB, Int.mul_add_emod_self_left]
    decide
  have hBnot : ¬ (7 : Int) ∣ B := by
    intro hd
    have h0 : B % 7 = 0 := Int.emod_eq_zero_of_dvd hd
    omega
  constructor
  · exact ⟨B, h⟩
  · intro h49
    rcases h49 with ⟨k, hk⟩
    have hB7 : (7 : Int) ∣ B := by
      refine ⟨7 * k, ?_⟩
      have h2 : 7 * B = 7 * (7 * k) := by omega
      omega
    exact hBnot hB7

/-- If `7 ∣ y` then `W_7(y)` is not a cube. -/

private theorem odd_sq_mod8 (u : Int) (hu : u % 2 = 1) : (u * u) % 8 = 1 := by
  let q := u / 8
  let r := u % 8
  have hq : u = 8 * q + r := by have := Int.emod_add_mul_ediv u 8; omega
  have hr_range : 0 ≤ r ∧ r < 8 := ⟨Int.emod_nonneg u (by decide), Int.emod_lt_of_pos u (by decide)⟩
  have hr_odd : r % 2 = 1 := by
    have : u % 2 = r % 2 := by
      rw [hq]; have : 8 * q + r = 2 * (4 * q) + r := by grind
      rw [this, Int.mul_add_emod_self_left]
    omega
  have hmod : (u * u) % 8 = (r * r) % 8 := by
    have : u * u = 8 * (8 * q * q + 2 * q * r) + r * r := by rw [hq]; grind
    rw [this, Int.mul_add_emod_self_left]
  rw [hmod]
  have : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

private theorem cube_mod8_of_odd (v : Int) (hv : v % 2 = 1) : (v ^ 3) % 8 = v % 8 := by
  have hsq := odd_sq_mod8 v hv
  have hv3 : v ^ 3 = (v * v) * v := by simp [Int.pow_succ, Int.pow_zero]
  rw [hv3]
  have h1 := Int.emod_add_mul_ediv (v * v) 8
  rw [hsq] at h1
  let q := (v * v) / 8
  have hvv : v * v = 8 * q + 1 := by omega
  have : (v * v) * v = 8 * (q * v) + v := by rw [hvv]; grind
  rw [this, Int.mul_add_emod_self_left]

/-- **Mod-8 cube-kernel lock (Entry 042)**: for every `y` and every decomposition
    `W_7(y) = u^2 * v^3`, the cube kernel satisfies `v ≡ 1 (mod 8)`. -/
theorem W7_cube_kernel_mod8 {y u v : Int} (heq : chebW7 y = u ^ 2 * v ^ 3) :
    v % 8 = 1 := by
  have hprod2 : (u ^ 2 * v ^ 3) % 2 = 1 := by
    rw [← heq]
    exact W7_odd y
  have hu_odd : u % 2 = 1 := by
    rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with h0 | h1
    · exfalso
      have h2u : (2 : Int) ∣ u := Int.dvd_of_emod_eq_zero h0
      have h2prod : (2 : Int) ∣ u ^ 2 * v ^ 3 := by
        rcases h2u with ⟨k, rfl⟩
        refine ⟨2 * k * k * v ^ 3, ?_⟩
        simp [Int.pow_succ, Int.pow_zero]
        grind
      have h0prod : (u ^ 2 * v ^ 3) % 2 = 0 := Int.emod_eq_zero_of_dvd h2prod
      omega
    · exact h1
  have hv_odd : v % 2 = 1 := by
    rcases (by omega : v % 2 = 0 ∨ v % 2 = 1) with h0 | h1
    · exfalso
      have h2v : (2 : Int) ∣ v := Int.dvd_of_emod_eq_zero h0
      have h2prod : (2 : Int) ∣ u ^ 2 * v ^ 3 := by
        rcases h2v with ⟨k, rfl⟩
        refine ⟨u ^ 2 * 4 * k * k * k, ?_⟩
        simp [Int.pow_succ, Int.pow_zero]
        grind
      have h0prod : (u ^ 2 * v ^ 3) % 2 = 0 := Int.emod_eq_zero_of_dvd h2prod
      omega
    · exact h1
  have hu8 : (u ^ 2) % 8 = 1 := by
    have : u ^ 2 = u * u := by simp [Int.pow_succ, Int.pow_zero]
    rw [this]
    exact odd_sq_mod8 u hu_odd
  have hv8 : (v ^ 3) % 8 = v % 8 := cube_mod8_of_odd v hv_odd
  have hprod8 : (u ^ 2 * v ^ 3) % 8 = v % 8 := by
    rw [Int.mul_emod, hu8, hv8, Int.one_mul, Int.emod_emod]
  have h1 : (u ^ 2 * v ^ 3) % 8 = 1 := by
    rw [← heq]
    exact W7_mod_eight y
  rw [← hprod8]
  exact h1

theorem neg_one_not_ZEq_one {p : Nat} (hp2 : 2 < p) : ¬ ZEq p (-1, 0) ROne := by
  intro h
  have h1 : (-1 : Int) % (p : Int) = (1 : Int) % (p : Int) := by simpa [ROne] using h.1
  have hp2le : 2 ≤ p := by omega
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp2le
  have h1p : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1p, neg_one_emod p hp2le] at h1
  have hp_eq2 : (p : Int) = 2 := by omega
  have hp_eq2n : p = 2 := by exact_mod_cast hp_eq2
  omega

theorem RPow_inv_mul {d : Int} {z zi : Int × Int} (hinv : RMul d z zi = ROne) :
    ∀ n : Nat, RMul d (RPow d z n) (RPow d zi n) = ROne := by
  intro n
  induction n with
  | zero => simp [RPow, RMul, ROne]
  | succ n ih =>
      rw [RPow_succ, RPow_succ]
      have hring : RMul d (RMul d (RPow d z n) z) (RMul d (RPow d zi n) zi) =
          RMul d (RMul d (RPow d z n) (RPow d zi n)) (RMul d z zi) := by
        ext <;> simp [RMul] <;> grind
      rw [hring, ih, hinv, RMul_one_left]

theorem zinv_pow_eq {p : Nat} {d : Int} {z zi : Int × Int}
    (hinv : RMul d z zi = ROne) {m : Nat} (hm : ZEq p (RPow d z m) ROne) :
    ZEq p (RPow d zi m) ROne := by
  have hprod := RPow_inv_mul hinv m
  have h := RMul_eq (p := p) (d := d) hm (ZEq_refl p (RPow d zi m))
  rw [hprod, RMul_one_left d (RPow d zi m)] at h
  exact ZEq_symm h

theorem RPow_mul_zinv {d : Int} {z zi : Int × Int}
    (hinv : RMul d z zi = ROne) {N m : Nat} (hm : m ≤ N) :
    RMul d (RPow d z N) (RPow d zi m) = RPow d z (N - m) := by
  have hN : RPow d z N = RMul d (RPow d z (N - m)) (RPow d z m) := by
    have h := RPow_add d z (N - m) m
    rwa [show N - m + m = N by omega] at h
  rw [hN, RMul_assoc, RPow_inv_mul hinv m, RMul_one_right]

theorem minimal_order_dvd {p : Nat} {d : Int} {z zi : Int × Int}
    (hinv : RMul d z zi = ROne) {m : Nat}
    (hmpos : 0 < m) (hm : ZEq p (RPow d z m) ROne)
    (hmin : ∀ k, k < m → ¬ (0 < k ∧ ZEq p (RPow d z k) ROne)) :
    ∀ N, ZEq p (RPow d z N) ROne → m ∣ N := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro hN
    by_cases hlt : N < m
    · by_cases hN0 : N = 0
      · subst hN0
        exact Nat.dvd_zero m
      · exfalso
        exact hmin N hlt ⟨Nat.pos_of_ne_zero hN0, hN⟩
    · have hNm : m ≤ N := Nat.le_of_not_lt hlt
      by_cases heq : N = m
      · rw [heq]
        exact Nat.dvd_refl m
      · have hgt : m < N := by omega
        have hzi_m : ZEq p (RPow d zi m) ROne := zinv_pow_eq hinv hm
        have hNmul := RPow_mul_zinv hinv hNm
        have hcongr : ZEq p (RMul d (RPow d z N) (RPow d zi m)) (RMul d ROne ROne) :=
          RMul_eq (p := p) (d := d) hN hzi_m
        have hone : RMul d ROne ROne = ROne := by ext <;> simp [RMul, ROne]
        rw [hone, hNmul] at hcongr
        have hsub := ih (N - m) (by omega) hcongr
        have hNm' : N = (N - m) + m := by omega
        rw [hNm']
        exact Nat.dvd_add hsub (Nat.dvd_refl m)

theorem divisors_28 {m : Nat} (hpos : 0 < m) (h : m ∣ 28) :
    m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 7 ∨ m = 14 ∨ m = 28 := by
  have hle : m ≤ 28 := Nat.le_of_dvd (by decide) h
  have hmem : m ∈ List.range 29 := List.mem_range.mpr (by omega)
  have hall : (List.range 29).all
      (fun k => decide (k ∣ 28 → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 7 ∨ k = 14 ∨ k = 28)) = true := by
    decide
  have hk := List.all_eq_true.mp hall m hmem
  exact of_decide_eq_true hk h

theorem int_pow_sub_one_mod_eq_one {p : Nat} (hp : IsPrime p) {d : Int}
    (hnd : d % (p : Int) ≠ 0) : (d ^ (p - 1)) % (p : Int) = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp2
  have hp_pos : 0 < p := by omega
  have hp_eq : p = (p - 1) + 1 := by omega
  have hmul : d ^ p = d * d ^ (p - 1) := by
    rw [hp_eq, Int.pow_succ]; grind
  have hF := int_pow_prime_mod hp d
  rw [hmul] at hF
  have hzero : (d * d ^ (p - 1) - d) % (p : Int) = 0 := by
    rw [Int.sub_emod, hF, Int.sub_self]; simp
  have heq : d * d ^ (p - 1) - d = d * (d ^ (p - 1) - 1) := by grind
  rw [heq] at hzero
  have hdvd : (p : Int) ∣ d * (d ^ (p - 1) - 1) := Int.dvd_of_emod_eq_zero hzero
  rcases prime_dvd_mul_int hp hdvd with hd | hdm
  · exact absurd (Int.emod_eq_zero_of_dvd hd) hnd
  · exact emod_eq_one_of_dvd_sub_one hp2 hdm

def orderVal (p : Nat) (d : Int) (z : Int × Int) : Nat → Nat → Nat
  | 0, best => best
  | n + 1, best =>
      if (0 < n + 1 ∧ ZEq p (RPow d z (n + 1)) ROne) then
        orderVal p d z n (n + 1)
      else
        orderVal p d z n best

theorem orderVal_spec (p : Nat) (d : Int) (z : Int × Int) :
    ∀ (n best : Nat), n + 1 ≤ best → 0 < best →
      ZEq p (RPow d z best) ROne →
      (let r := orderVal p d z n best
       0 < r ∧ ZEq p (RPow d z r) ROne ∧ r ≤ best ∧
         (∀ k, 0 < k → k ≤ n → ZEq p (RPow d z k) ROne → r ≤ k)) := by
  intro n
  induction n with
  | zero =>
      intro best hle hpos hP
      simp only [orderVal]
      exact ⟨hpos, hP, Nat.le_refl best, fun k hk0 hk _ => by omega⟩
  | succ n ih =>
      intro best hle hpos hP
      simp only [orderVal]
      by_cases h : 0 < n + 1 ∧ ZEq p (RPow d z (n + 1)) ROne
      · rw [ite_eq_left h]
        have hle' : n + 1 ≤ n + 1 := Nat.le_refl _
        have ih' := ih (n + 1) hle' h.1 h.2
        rcases ih' with ⟨hr0, hrP, hrle, hrmin⟩
        refine ⟨hr0, hrP, by omega, ?_⟩
        intro k hk0 hkP hkZ
        by_cases hk : k ≤ n
        · exact hrmin k hk0 hk hkZ
        · have hk_eq : k = n + 1 := by omega
          subst hk_eq
          exact hrle
      · rw [ite_eq_right h]
        have hle' : n + 1 ≤ best := by omega
        have ih' := ih best hle' hpos hP
        rcases ih' with ⟨hr0, hrP, hrle, hrmin⟩
        refine ⟨hr0, hrP, hrle, ?_⟩
        intro k hk0 hkP hkZ
        by_cases hk : k ≤ n
        · exact hrmin k hk0 hk hkZ
        · have hk_eq : k = n + 1 := by omega
          subst hk_eq
          exact absurd ⟨hk0, hkZ⟩ h


theorem W7_prime_factor_mod28 {p : Nat} (hp : IsPrime p) (hp7 : p ≠ 7)
    {y : Int} (hdvd : (p : Int) ∣ chebW7 y) :
    p % 28 = 1 ∨ p % 28 = 27 := by
  have hp2 : 2 ≤ p := hp.1
  have hp_ne2 : p ≠ 2 := by
    intro h
    subst h
    have h0 : chebW7 y % (2 : Int) = 0 := Int.emod_eq_zero_of_dvd hdvd
    have h1 := W7_odd y
    omega
  have hp_gt2 : 2 < p := by omega
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp2
  have hp_int_gt : (2 : Int) < (p : Int) := by exact_mod_cast hp_gt2
  have hp_odd : p % 2 = 1 := by
    rcases (by omega : p % 2 = 0 ∨ p % 2 = 1) with h | h
    · exfalso
      have h2dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
      rcases hp.2 2 h2dvd with h1 | h2
      · omega
      · exact hp_ne2 h2.symm
    · exact h
  have hpnd2 : ¬ ((p : Int) ∣ 2) := by
    intro h
    have hnat : p ∣ 2 := Int.ofNat_dvd.mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hnat
    omega
  have hpnd8 : ¬ ((p : Int) ∣ 8) := by
    intro h8
    have hnat : p ∣ 8 := Int.ofNat_dvd.mp h8
    have h24 : p ∣ 2 * 4 := by simpa using hnat
    rcases prime_dvd_mul_nat hp h24 with h | h
    · exact hpnd2 (by simpa using Int.ofNat_dvd.mpr h)
    · have h22 : p ∣ 2 * 2 := by simpa using h
      rcases prime_dvd_mul_nat hp h22 with h | h <;> exact hpnd2 (by simpa using Int.ofNat_dvd.mpr h)
  have hy0 : ¬ ((p : Int) ∣ y) := by
    intro hy
    have h7 : (p : Int) ∣ 7 := by
      have hy2 : (p : Int) ∣ y ^ 2 := by
        rw [show y ^ 2 = y * y by simp [Int.pow_succ, Int.pow_zero]]
        exact Int.dvd_mul_of_dvd_left (c := y) hy
      have hterm : (p : Int) ∣ y ^ 2 * (64 * y ^ 4 - 112 * y ^ 2 + 56) :=
        Int.dvd_mul_of_dvd_left (c := 64 * y ^ 4 - 112 * y ^ 2 + 56) hy2
      have hsub := Int.dvd_sub hterm hdvd
      have heq : y ^ 2 * (64 * y ^ 4 - 112 * y ^ 2 + 56) - chebW7 y = 7 := by
        rw [W7_y_form y]; grind
      rwa [heq] at hsub
    have hp7' : p ∣ 7 := Int.ofNat_dvd.mp h7
    exact hp7 (eq_of_dvd_prime hp isPrime7 hp7')
  have hd0 : ¬ ((p : Int) ∣ y ^ 2 - 1) := by
    intro hd
    have hw1 : (p : Int) ∣ chebW7 y - 1 := by
      rw [W7_sub_one_factor y]
      have h8 : (p : Int) ∣ 8 * (y ^ 2 - 1) := Int.dvd_mul_of_dvd_right (b := 8) hd
      exact Int.dvd_mul_of_dvd_left (c := 8 * y ^ 4 - 6 * y ^ 2 + 1) h8
    have hone : (p : Int) ∣ 1 := by
      have hsub := Int.dvd_sub hdvd hw1
      have heq : chebW7 y - (chebW7 y - 1) = 1 := by grind
      rwa [heq] at hsub
    have hp_le1 : p ≤ 1 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hone)
    omega
  let d : Int := y ^ 2 - 1
  let z : Int × Int := (y, 1)
  let zi : Int × Int := (y, -1)
  have hd_emod_ne : d % (p : Int) ≠ 0 := by
    intro h
    apply hd0
    have hdvd' : (p : Int) ∣ d := Int.dvd_of_emod_eq_zero h
    simpa [d] using hdvd'
  have hzinv : RMul d z zi = ROne := by
    ext <;> simp [RMul, z, zi, d, ROne] <;> grind
  have hT7dvd : (p : Int) ∣ chebT7 y := by
    rw [cheb_T7_mul y]
    exact Int.dvd_mul_of_dvd_right (b := y) hdvd
  have hT7zero : chebT7 y % (p : Int) = 0 := Int.emod_eq_zero_of_dvd hT7dvd
  have h14 : ZEq p (RPow d z 14) (-1, 0) := by
    rw [rpow14_eq y]
    constructor
    · have hsq : (p : Int) ∣ 2 * chebT7 y ^ 2 := by
        have h1 : (p : Int) ∣ chebT7 y ^ 2 := by
          rw [show chebT7 y ^ 2 = chebT7 y * chebT7 y by simp [Int.pow_succ, Int.pow_zero]]
          exact Int.dvd_mul_of_dvd_left (c := chebT7 y) hT7dvd
        exact Int.dvd_mul_of_dvd_right (b := 2) h1
      have he : 2 * chebT7 y ^ 2 - 1 = 2 * chebT7 y ^ 2 + (-1) := by grind
      show (2 * chebT7 y ^ 2 - 1) % (p : Int) = (-1) % (p : Int)
      rw [he, Int.add_emod, Int.emod_eq_zero_of_dvd hsq, Int.zero_add, Int.emod_emod]
    · have hd : (p : Int) ∣ 2 * chebT7 y * U6 y := by
        have h2 : (p : Int) ∣ 2 * chebT7 y := Int.dvd_mul_of_dvd_right (b := 2) hT7dvd
        exact Int.dvd_mul_of_dvd_left (c := U6 y) h2
      have h0 : (2 * chebT7 y * U6 y) % (p : Int) = 0 := Int.emod_eq_zero_of_dvd hd
      show (2 * chebT7 y * U6 y) % (p : Int) = (0 : Int) % (p : Int)
      rw [h0]; simp
  have h28 : ZEq p (RPow d z 28) ROne := by
    rw [show (28 : Nat) = 14 + 14 by decide, RPow_add]
    have h := RMul_eq (p := p) (d := d) h14 h14
    have hneg : RMul d (-1, 0) (-1, 0) = ROne := by ext <;> simp [RMul, ROne]
    rw [hneg] at h
    exact h
  have hz1 : ¬ ZEq p (RPow d z 1) ROne := by
    intro h
    rw [show (1 : Nat) = 0 + 1 by decide, RPow_succ, RPow_zero, RMul_one_left] at h
    have h2 : (1 : Int) % (p : Int) = 0 := by simpa [z, ROne] using h.2
    have hp_dvd1 : (p : Int) ∣ 1 := Int.dvd_of_emod_eq_zero h2
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hp_dvd1)
    omega
  have hz2 : ¬ ZEq p (RPow d z 2) ROne := by
    intro h
    rw [rpow2_eq y] at h
    have h2 : (2 * y) % (p : Int) = 0 := by simpa [ROne] using h.2
    have hdvd2y : (p : Int) ∣ 2 * y := Int.dvd_of_emod_eq_zero h2
    rcases prime_dvd_mul_int hp hdvd2y with h2d | hyd
    · have hnat : p ∣ 2 := Int.ofNat_dvd.mp h2d
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hnat
      omega
    · exact hy0 hyd
  have hz4 : ¬ ZEq p (RPow d z 4) ROne := by
    intro h
    rw [rpow4_eq y] at h
    have h1 : (8 * y ^ 4 - 8 * y ^ 2 + 1) % (p : Int) = 1 % (p : Int) := by
      simpa [ROne] using h.1
    have hT4sub : (8 * y ^ 4 - 8 * y ^ 2 + 1 - 1) % (p : Int) = 0 := by
      rw [Int.sub_emod, h1, Int.sub_self]; simp
    have hfac : 8 * y ^ 4 - 8 * y ^ 2 + 1 - 1 = 8 * y ^ 2 * (y ^ 2 - 1) := by grind
    rw [hfac] at hT4sub
    have hdvdT4 : (p : Int) ∣ 8 * y ^ 2 * (y ^ 2 - 1) := Int.dvd_of_emod_eq_zero hT4sub
    rcases prime_dvd_mul_int hp hdvdT4 with h8y | hdy
    · rcases prime_dvd_mul_int hp h8y with h8 | hy2
      · exact hpnd8 h8
      · apply hy0
        rw [show y ^ 2 = y * y by simp [Int.pow_succ, Int.pow_zero]] at hy2
        rcases prime_dvd_mul_int hp hy2 with hy | hy <;> exact hy
    · exact hd0 hdy
  have hz7 : ¬ ZEq p (RPow d z 7) ROne := by
    intro h
    rw [rpow7_eq y] at h
    have h1 : chebT7 y % (p : Int) = 1 % (p : Int) := by simpa [ROne] using h.1
    have h1p : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hT7zero, h1p] at h1
    omega
  have hz14 : ¬ ZEq p (RPow d z 14) ROne := by
    intro h
    exact neg_one_not_ZEq_one hp_gt2 (ZEq_trans (ZEq_symm h14) h)
  let m := orderVal p d z 27 28
  have hm_spec := orderVal_spec p d z 27 28 (by omega) (by omega) h28
  have hmpos : 0 < m := hm_spec.1
  have hm_eq : ZEq p (RPow d z m) ROne := hm_spec.2.1
  have hm_le28 : m ≤ 28 := hm_spec.2.2.1
  have hmin : ∀ k, k < m → ¬ (0 < k ∧ ZEq p (RPow d z k) ROne) := by
    intro k hk hkP
    have hk27 : k ≤ 27 := by omega
    have hle := hm_spec.2.2.2 k hkP.1 hk27 hkP.2
    omega
  have hmdvd28 : m ∣ 28 := minimal_order_dvd hzinv hmpos hm_eq hmin 28 h28
  have hm_cases := divisors_28 hmpos hmdvd28
  have hm28 : m = 28 := by
    rcases hm_cases with h | h | h | h | h | h
    · rw [h] at hm_eq; exact absurd hm_eq hz1
    · rw [h] at hm_eq; exact absurd hm_eq hz2
    · rw [h] at hm_eq; exact absurd hm_eq hz4
    · rw [h] at hm_eq; exact absurd hm_eq hz7
    · rw [h] at hm_eq; exact absurd hm_eq hz14
    · exact h
  have order_dvd : ∀ N, ZEq p (RPow d z N) ROne → 28 ∣ N := by
    intro N hN
    have h := minimal_order_dvd hzinv hmpos hm_eq hmin N hN
    rwa [hm28] at h
  -- Frobenius computation
  have hFd : (d ^ (p - 1)) % (p : Int) = 1 := int_pow_sub_one_mod_eq_one hp hd_emod_ne
  have hhalf : (p - 1) = ((p - 1) / 2) * 2 := by omega
  have hsq : (d ^ ((p - 1) / 2)) ^ 2 % (p : Int) = 1 % (p : Int) := by
    have hpoweq : d ^ (p - 1) = (d ^ ((p - 1) / 2)) ^ 2 := by
      calc
        d ^ (p - 1) = d ^ (((p - 1) / 2) * 2) := congrArg (fun n : Nat => d ^ n) hhalf
        _ = (d ^ ((p - 1) / 2)) ^ 2 := Int.pow_mul
    have h1 : (d ^ (p - 1)) % (p : Int) = 1 := hFd
    rw [hpoweq] at h1
    rw [h1]
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  have hbin := scalar_add_pow_binomial d y (0, 1) p
  have hz : RAdd (RScalar y) (0, 1) = z := by ext <;> simp [RAdd, RScalar, z]
  rw [hz] at hbin
  have hbase : ZEq p (RPow d z p) (y ^ p, d ^ ((p - 1) / 2)) := by
    rw [hbin]
    have hcol := sumR_binomial_prime_mod d y (0, 1) hp
    have hterm0 : term d y (0, 1) p 0 = (y ^ p, 0) := by
      rw [term_zero]; rfl
    have hp_eq_odd : p = 2 * ((p - 1) / 2) + 1 := by omega
    have htermP : term d y (0, 1) p p = (0, d ^ ((p - 1) / 2)) := by
      rw [term_last]
      calc
        RPow d (0, 1) p = RPow d (0, 1) (2 * ((p - 1) / 2) + 1) :=
          congrArg (fun n : Nat => RPow d (0, 1) n) hp_eq_odd
        _ = (0, d ^ ((p - 1) / 2)) := rpow_W_odd d ((p - 1) / 2)
    have hend : RAdd (term d y (0, 1) p 0) (term d y (0, 1) p p) =
        (y ^ p, d ^ ((p - 1) / 2)) := by
      rw [hterm0, htermP]; ext <;> simp [RAdd]
    rw [hend] at hcol
    exact hcol
  have hyF : y ^ p % (p : Int) = y % (p : Int) := int_pow_prime_mod hp y
  have hzp : ZEq p (RPow d z p) z ∨ ZEq p (RPow d z p) zi := by
    rcases sq_eq_one_emod hp (d ^ ((p - 1) / 2)) hsq with hs | hs
    · left
      have hEq : ZEq p (y ^ p, d ^ ((p - 1) / 2)) z := by
        constructor
        · exact hyF
        · simpa [z] using hs
      exact ZEq_trans hbase hEq
    · right
      have hEq : ZEq p (y ^ p, d ^ ((p - 1) / 2)) zi := by
        constructor
        · exact hyF
        · show d ^ ((p - 1) / 2) % (p : Int) = (-1) % (p : Int)
          rw [hs, neg_one_emod p hp2]
      exact ZEq_trans hbase hEq
  -- convert to 28 | p - 1 or 28 | p + 1
  rcases hzp with hzp | hzp
  · have hpm1 : 28 ∣ p - 1 := by
      apply order_dvd (p - 1)
      have hp_eq : p = (p - 1) + 1 := by omega
      have hsplit : RPow d z p = RMul d (RPow d z (p - 1)) z := by
        calc
          RPow d z p = RPow d z ((p - 1) + 1) := congrArg (fun n : Nat => RPow d z n) hp_eq
          _ = RMul d (RPow d z (p - 1)) z := RPow_succ d z (p - 1)
      -- z^p ≈ z implies z^(p-1) ≈ 1: multiply by zi
      have hcongr : ZEq p (RMul d (RPow d z p) zi) (RMul d z zi) := RMul_eq hzp (ZEq_refl p zi)
      rw [hzinv] at hcongr
      -- LHS: z^p * zi = z^(p-1)
      have hleft : RMul d (RPow d z p) zi = RPow d z (p - 1) := by
        rw [hsplit, RMul_assoc, hzinv, RMul_one_right]
      rw [hleft] at hcongr
      exact hcongr
    rcases hpm1 with ⟨q, hq⟩
    left
    have hp_eq : p = 28 * q + 1 := by omega
    rw [hp_eq, Nat.mul_add_mod]
  · have hp1 : 28 ∣ p + 1 := by
      apply order_dvd (p + 1)
      have hsplit : RPow d z (p + 1) = RMul d (RPow d z p) z := by
        rw [show p + 1 = p + 1 by rfl, RPow_succ]
      -- zi * z = 1
      have hziz : RMul d zi z = ROne := by rw [RMul_comm, hzinv]
      have hcongr : ZEq p (RMul d (RPow d z p) z) (RMul d zi z) := RMul_eq hzp (ZEq_refl p z)
      rw [hziz] at hcongr
      rw [hsplit]
      exact hcongr
    rcases hp1 with ⟨q, hq⟩
    right
    cases q with
    | zero => omega
    | succ q' =>
        have hp_eq : p = 28 * q' + 27 := by omega
        rw [hp_eq, Nat.mul_add_mod]

theorem isPrime3 : IsPrime 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact absurd hd (by decide)
  · exact Or.inl rfl
  · exact absurd hd (by decide)
  · exact Or.inr rfl

theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) :
    ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        by_cases hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
        · exact hex
        · exfalso
          apply hp
          refine ⟨hn, fun d hd => ?_⟩
          by_cases h1 : d = 1
          · left; exact h1
          · right
            by_cases hdn : d = n
            · exact hdn
            · exfalso; exact hex ⟨d, hd, h1, hdn⟩
      rcases hex with ⟨d, hd, hd1, hdn⟩
      have hdpos : 0 < d := by
        by_cases h0 : d = 0
        · subst h0
          rcases hd with ⟨k, hk⟩
          simp at hk
          omega
        · omega
      have hd2 : 2 ≤ d := by omega
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hd
      have hdlt : d < n := by omega
      rcases ih d hdlt hd2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hd⟩

theorem prime_factors_mod28 {n : Nat} (hn : 0 < n)
    (h : ∀ p : Nat, IsPrime p → p ∣ n → p % 28 = 1 ∨ p % 28 = 27) :
    n % 28 = 1 ∨ n % 28 = 27 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; left; decide
    · have hn2 : 2 ≤ n := by omega
      rcases exists_prime_dvd hn2 with ⟨p, hp, hpd⟩
      have hp2 : 2 ≤ p := hp.1
      have hpgt1 : 1 < p := by omega
      have hdecomp : n = p * (n / p) := (Nat.mul_div_cancel' hpd).symm
      have hrest_pos : 0 < n / p := by
        by_cases h0 : n / p = 0
        · rw [hdecomp, h0] at hn; omega
        · exact Nat.pos_of_ne_zero h0
      have hrest_lt : n / p < n := by
        calc
          n / p = (n / p) * 1 := (Nat.mul_one (n / p)).symm
          _ < (n / p) * p := Nat.mul_lt_mul_of_pos_left hpgt1 hrest_pos
          _ = p * (n / p) := Nat.mul_comm (n / p) p
          _ = n := hdecomp.symm
      have hrest_prop : ∀ q : Nat, IsPrime q → q ∣ n / p → q % 28 = 1 ∨ q % 28 = 27 := by
        intro q hq hqd
        apply h q hq
        rw [hdecomp]
        rcases hqd with ⟨k, hk⟩
        refine ⟨p * k, ?_⟩
        rw [hk]; grind
      have hrest := ih (n / p) hrest_lt hrest_pos hrest_prop
      have hpmod := h p hp hpd
      have hmulres : (p * (n / p)) % 28 = 1 ∨ (p * (n / p)) % 28 = 27 := by
        rw [Nat.mul_mod]
        rcases hpmod with hp1 | hp27
        · rcases hrest with hr1 | hr27
          · rw [hp1, hr1]; decide
          · rw [hp1, hr27]; decide
        · rcases hrest with hr1 | hr27
          · rw [hp27, hr1]; decide
          · rw [hp27, hr27]; decide
      rw [hdecomp]
      exact hmulres

theorem mod56_of_mod8_mod28 {n : Nat} (h8 : n % 8 = 1)
    (h28 : n % 28 = 1 ∨ n % 28 = 27) : n % 56 = 1 := by
  have h28eq : n % 28 = 1 := by
    rcases h28 with h | h
    · exact h
    · exfalso
      have h4 : n % 4 = 1 := by
        have hmod := Nat.mod_mod_of_dvd n (by decide : 4 ∣ 8)
        rw [h8] at hmod
        have h14 : (1 : Nat) % 4 = 1 := by decide
        rw [h14] at hmod
        exact hmod.symm
      have h4' : (n % 28) % 4 = n % 4 := Nat.mod_mod_of_dvd n (by decide : 4 ∣ 28)
      rw [h, h4] at h4'
      have h27 : (27 : Nat) % 4 = 3 := by decide
      rw [h27] at h4'
      omega
  let r := n % 56
  have hr : r < 56 := Nat.mod_lt n (by decide)
  have hr8 : r % 8 = 1 := by
    have hmod := Nat.mod_mod_of_dvd n (by decide : 8 ∣ 56)
    rw [h8] at hmod
    exact hmod
  have hr28 : r % 28 = 1 := by
    have hmod := Nat.mod_mod_of_dvd n (by decide : 28 ∣ 56)
    rw [h28eq] at hmod
    exact hmod
  have hall : (List.range 56).all
      (fun k => decide (k % 8 = 1 → k % 28 = 1 → k = 1)) = true := by decide
  have hmem : r ∈ List.range 56 := List.mem_range.mpr hr
  have hk := List.all_eq_true.mp hall r hmem
  have hr1 : r = 1 := of_decide_eq_true hk hr8 hr28
  exact hr1

theorem mod56_residue_cases {n : Nat} (hn : n % 56 = 1) :
    n = 1 ∨ n = 57 ∨ 113 ≤ n := by
  have h := Nat.div_add_mod n 56
  rw [hn] at h
  have hdecomp : n = 56 * (n / 56) + 1 := h.symm
  by_cases hq0 : n / 56 = 0
  · left; rw [hdecomp, hq0]
  · by_cases hq1 : n / 56 = 1
    · right; left; rw [hdecomp, hq1]
    · right; right
      have hq2 : 2 ≤ n / 56 := by omega
      have hmul := Nat.mul_le_mul_left 56 hq2
      omega

theorem W7_cube_kernel_prime_dvd_property {y u v : Int} (hv : 0 < v)
    (heq : chebW7 y = u ^ 2 * v ^ 3) :
    ∀ p : Nat, IsPrime p → p ∣ v.toNat → p % 28 = 1 ∨ p % 28 = 27 := by
  have hv_nonneg : 0 ≤ v := by omega
  have hv_cast : ((v.toNat : Nat) : Int) = v := Int.toNat_of_nonneg hv_nonneg
  have hv_dvd_W7 : (v : Int) ∣ chebW7 y := by
    refine ⟨u ^ 2 * v ^ 2, ?_⟩
    rw [heq]
    simp [Int.pow_succ, Int.pow_zero]
    grind
  have h7y : ¬ ((7 : Int) ∣ y) := by
    intro h7
    have hval := W7_seven_valuation_one h7
    have h7W : (7 : Int) ∣ chebW7 y := hval.1
    have h49W : ¬ (49 : Int) ∣ chebW7 y := hval.2
    rw [heq] at h7W
    have h7u_or_h7v : (7 : Int) ∣ u ∨ (7 : Int) ∣ v := by
      rcases prime_dvd_mul_int isPrime7 h7W with hu2 | hv3
      · left
        rw [show u ^ 2 = u * u by simp [Int.pow_succ, Int.pow_zero]] at hu2
        rcases prime_dvd_mul_int isPrime7 hu2 with hu | hu <;> exact hu
      · right
        have hv3eq : v ^ 3 = v * (v * v) := by
          rw [show (3 : Nat) = 1 + 2 by decide, Int.pow_add, Int.pow_one]
          rw [show v ^ 2 = v * v by simp [Int.pow_succ, Int.pow_zero]]
        rw [hv3eq] at hv3
        rcases prime_dvd_mul_int isPrime7 hv3 with hv7' | hv2
        · exact hv7'
        · rcases prime_dvd_mul_int isPrime7 hv2 with hv7' | hv7' <;> exact hv7'
    rcases h7u_or_h7v with hu | hv7
    · have h49u2 : (49 : Int) ∣ u ^ 2 := by
        rcases hu with ⟨k, rfl⟩
        refine ⟨k ^ 2, ?_⟩
        simp [Int.pow_succ, Int.pow_zero]
        grind
      have : (49 : Int) ∣ chebW7 y := by
        rw [heq]
        exact Int.dvd_mul_of_dvd_left (c := v ^ 3) h49u2
      exact h49W this
    · have h49v3 : (49 : Int) ∣ v ^ 3 := by
        rcases hv7 with ⟨k, rfl⟩
        refine ⟨7 * k ^ 3, ?_⟩
        simp [Int.pow_succ, Int.pow_zero]
        grind
      have : (49 : Int) ∣ chebW7 y := by
        rw [heq]
        exact Int.dvd_mul_of_dvd_right (b := u ^ 2) h49v3
      exact h49W this
  have h7W0 : ¬ ((7 : Int) ∣ chebW7 y) := fun h => h7y (W7_seven_dvd_iff.mp h)
  have h7v : ¬ ((7 : Int) ∣ v) := fun hv7 => h7W0 (Int.dvd_trans hv7 hv_dvd_W7)
  intro p hpp hpd
  have hpv_int : (p : Int) ∣ v := by
    have h : (p : Int) ∣ ((v.toNat : Nat) : Int) := Int.ofNat_dvd.mpr hpd
    rwa [hv_cast] at h
  have hp7 : p ≠ 7 := by
    intro h
    rw [h] at hpv_int
    exact h7v hpv_int
  have hpW : (p : Int) ∣ chebW7 y := Int.dvd_trans hpv_int hv_dvd_W7
  exact W7_prime_factor_mod28 hpp hp7 hpW

theorem W7_cube_kernel_mod56 {y u v : Int} (hv : 0 < v)
    (heq : chebW7 y = u ^ 2 * v ^ 3) : v % 56 = 1 := by
  have hv_nonneg : 0 ≤ v := by omega
  have hv_cast : ((v.toNat : Nat) : Int) = v := Int.toNat_of_nonneg hv_nonneg
  have h8_int : v % 8 = 1 := W7_cube_kernel_mod8 heq
  have h8n : v.toNat % 8 = 1 := by
    have h1 : ((v.toNat % 8 : Nat) : Int) = ((1 : Nat) : Int) := by
      rw [Int.natCast_emod, hv_cast]
      exact h8_int
    exact Int.natCast_inj.mp h1
  have hv_nat_pos : 0 < v.toNat := by
    by_cases h0 : v.toNat = 0
    · have : v = 0 := by rw [← hv_cast, h0]; simp
      omega
    · exact Nat.pos_of_ne_zero h0
  have hprime := W7_cube_kernel_prime_dvd_property hv heq
  have hv28 := prime_factors_mod28 hv_nat_pos hprime
  have hv56 := mod56_of_mod8_mod28 h8n hv28
  have hcast : ((v.toNat % 56 : Nat) : Int) = (1 : Int) := by
    rw [hv56]; rfl
  rw [Int.natCast_emod, hv_cast] at hcast
  simpa using hcast

theorem W7_cube_kernel_lower_bound {y u v : Int} (hv : 0 < v)
    (heq : chebW7 y = u ^ 2 * v ^ 3) : v = 1 ∨ 113 ≤ v := by
  have hv_nonneg : 0 ≤ v := by omega
  have hv_cast : ((v.toNat : Nat) : Int) = v := Int.toNat_of_nonneg hv_nonneg
  have hv56 : v % 56 = 1 := W7_cube_kernel_mod56 hv heq
  have hv56n : v.toNat % 56 = 1 := by
    have h1 : ((v.toNat % 56 : Nat) : Int) = ((1 : Nat) : Int) := by
      rw [Int.natCast_emod, hv_cast]
      exact hv56
    exact Int.natCast_inj.mp h1
  have hcases := mod56_residue_cases hv56n
  rcases hcases with h1 | h57 | h113
  · left
    rw [← hv_cast, h1]
    rfl
  · exfalso
    have h3d : 3 ∣ v.toNat := by rw [h57]; decide
    have hprime := W7_cube_kernel_prime_dvd_property hv heq
    have h3mod := hprime 3 isPrime3 h3d
    have h3val : (3 % 28 : Nat) = 3 := by decide
    rw [h3val] at h3mod
    omega
  · right
    have h113int : (113 : Int) ≤ (v.toNat : Int) := by exact_mod_cast h113
    rwa [hv_cast] at h113int


/-! ### 8. Runge square squeeze for `W_7(y)` -/

/-- The auxiliary polynomial `A(y) = 8 y^3 - 7 y` of the Runge square squeeze. -/
def W7RungeA (y : Int) : Int := 8 * y ^ 3 - 7 * y

/-- **Runge identity (lower gap)**: `W_7(y) - A(y)^2 = 7 (y^2 - 1)`. -/
theorem W7_runge_identity_one (y : Int) : chebW7 y - (W7RungeA y) ^ 2 = 7 * (y ^ 2 - 1) := by
  unfold chebW7 W7RungeA
  simp [Int.pow_succ, Int.pow_zero]
  grind

/-- **Runge identity (upper gap)**: `(A(y) + 1)^2 - W_7(y) = 16 y^3 - 7 y^2 - 14 y + 8`. -/
theorem W7_runge_identity_two (y : Int) :
    (W7RungeA y + 1) ^ 2 - chebW7 y = 16 * y ^ 3 - 7 * y ^ 2 - 14 * y + 8 := by
  unfold chebW7 W7RungeA
  simp [Int.pow_succ, Int.pow_zero]
  grind

theorem W7RungeA_nonneg {y : Int} (hy : 2 ≤ y) : 0 ≤ W7RungeA y := by
  unfold W7RungeA
  have hy0 : 0 ≤ y := by omega
  have hy2 : 4 ≤ y ^ 2 := by
    have h : (2 : Int) * 2 ≤ y * y := Int.mul_le_mul hy hy (by decide) (by omega)
    simpa [Int.pow_succ, Int.pow_zero] using h
  have hpos : 0 ≤ 8 * y ^ 2 - 7 := by omega
  have heq : 8 * y ^ 3 - 7 * y = y * (8 * y ^ 2 - 7) := by
    simp [Int.pow_succ, Int.pow_zero]
    grind
  rw [heq]
  exact Int.mul_nonneg hy0 hpos

/-- **Lower Runge gap** for `y ≥ 2`: `A(y)^2 < W_7(y)`. -/
theorem W7_runge_gap_one {y : Int} (hy : 2 ≤ y) : (W7RungeA y) ^ 2 < chebW7 y := by
  have h := W7_runge_identity_one y
  have hy2 : 4 ≤ y ^ 2 := by
    have h' : (2 : Int) * 2 ≤ y * y := Int.mul_le_mul hy hy (by decide) (by omega)
    simpa [Int.pow_succ, Int.pow_zero] using h'
  have h1 : 0 < y ^ 2 - 1 := by omega
  have hpos : 0 < 7 * (y ^ 2 - 1) := Int.mul_pos (by decide) h1
  omega

/-- **Upper Runge gap** for `y ≥ 2`: `W_7(y) < (A(y) + 1)^2`. -/
theorem W7_runge_gap_two {y : Int} (hy : 2 ≤ y) : chebW7 y < (W7RungeA y + 1) ^ 2 := by
  have h := W7_runge_identity_two y
  have hfac :
      16 * y ^ 3 - 7 * y ^ 2 - 14 * y + 8 =
        (y - 2) * (16 * y ^ 2 + 25 * y + 36) + 80 := by
    simp [Int.pow_succ, Int.pow_zero]
    grind
  have hpos : 0 < 16 * y ^ 3 - 7 * y ^ 2 - 14 * y + 8 := by
    rw [hfac]
    have hy0 : 0 ≤ y := by omega
    have hy2n : 0 ≤ y ^ 2 := Int.sq_nonneg y
    have h1 : 0 ≤ y - 2 := by omega
    have h2 : 0 ≤ 16 * y ^ 2 + 25 * y + 36 := by
      have a : 0 ≤ 16 * y ^ 2 := Int.mul_nonneg (by decide) hy2n
      have b : 0 ≤ 25 * y := Int.mul_nonneg (by decide) hy0
      omega
    have hmul : 0 ≤ (y - 2) * (16 * y ^ 2 + 25 * y + 36) := Int.mul_nonneg h1 h2
    omega
  omega

/-- `W_7` is even: `W_7(-y) = W_7(y)`. -/
theorem W7_neg (y : Int) : chebW7 (-y) = chebW7 y := by
  unfold chebW7
  simp [Int.pow_succ, Int.pow_zero]
  grind

/-- **Runge square exclusion for `y ≥ 2`**: `W_7(y)` is never a square. -/
theorem W7_not_square_of_two_le {y u : Int} (hy : 2 ≤ y) : chebW7 y ≠ u ^ 2 := by
  intro heq
  have hA0 : 0 ≤ W7RungeA y := W7RungeA_nonneg hy
  have h1 : (W7RungeA y) ^ 2 < chebW7 y := W7_runge_gap_one hy
  have h2 : chebW7 y < (W7RungeA y + 1) ^ 2 := W7_runge_gap_two hy
  let n : Nat := (W7RungeA y).toNat
  let m : Nat := u.natAbs
  have hAcast : (n : Int) = W7RungeA y := by
    dsimp [n]
    exact Int.toNat_of_nonneg hA0
  have hA2 : ((n * n : Nat) : Int) = (W7RungeA y) ^ 2 := by
    rw [← hAcast]
    simp [Int.pow_succ, Int.pow_zero]
  have hu2 : ((m * m : Nat) : Int) = u ^ 2 := by
    dsimp [m]
    rw [show u ^ 2 = u * u by simp [Int.pow_succ, Int.pow_zero]]
    exact Int.natAbs_mul_self
  have hA1cast : (((n + 1 : Nat)) : Int) = W7RungeA y + 1 := by
    rw [← hAcast]
    simp
  have hA12 : (((n + 1) * (n + 1) : Nat) : Int) = (W7RungeA y + 1) ^ 2 := by
    rw [← hA1cast]
    simp [Int.pow_succ, Int.pow_zero]
  have h1int : ((n * n : Nat) : Int) < ((m * m : Nat) : Int) := by
    rw [hA2, hu2, ← heq]
    exact h1
  have h2int : ((m * m : Nat) : Int) < (((n + 1) * (n + 1) : Nat) : Int) := by
    rw [hA12, hu2, ← heq]
    exact h2
  have h1nat : n * n < m * m := Int.ofNat_lt.mp h1int
  have h2nat : m * m < (n + 1) * (n + 1) := Int.ofNat_lt.mp h2int
  have hnm : n < m := by
    by_cases hlt : n < m
    · exact hlt
    · exfalso
      have hle : m ≤ n := Nat.le_of_not_lt hlt
      have h' : m * m ≤ n * n := Nat.mul_le_mul hle hle
      omega
  have hm : m < n + 1 := by
    by_cases hlt : m < n + 1
    · exact hlt
    · exfalso
      have hle : n + 1 ≤ m := Nat.le_of_not_lt hlt
      have h' : (n + 1) * (n + 1) ≤ m * m := Nat.mul_le_mul hle hle
      omega
  omega

/-- **Main Runge theorem (Entry 044 upgrade)**: for every integer `y` with `|y| ≥ 2`
    and every integer `u`, `W_7(y) ≠ u^2`. -/
theorem W7_not_square_of_abs_ge_two (y u : Int) (hy : 2 ≤ y.natAbs) :
    chebW7 y ≠ u ^ 2 := by
  intro heq
  rcases Int.natAbs_eq y with hypos | hyneg
  · have hy2 : 2 ≤ y := by
      have h : ((2 : Nat) : Int) ≤ (y.natAbs : Int) := by exact_mod_cast hy
      omega
    exact W7_not_square_of_two_le hy2 heq
  · have hy2 : 2 ≤ -y := by
      have h : ((2 : Nat) : Int) ≤ (y.natAbs : Int) := by exact_mod_cast hy
      omega
    have heq' : chebW7 (-y) = u ^ 2 := by rw [W7_neg]; exact heq
    exact W7_not_square_of_two_le hy2 heq'

/-- **Strengthened cube-kernel lower bound for `|y| ≥ 2`**: if `W_7(y) = u^2 v^3`
    with `v > 0` and `2 ≤ |y|`, then `113 ≤ v` (the exceptional kernel `v = 1` is
    excluded by the Runge square squeeze). -/
theorem W7_cube_kernel_lower_bound_abs_ge_two {y u v : Int} (hv : 0 < v)
    (hy : 2 ≤ y.natAbs) (heq : chebW7 y = u ^ 2 * v ^ 3) : 113 ≤ v := by
  rcases W7_cube_kernel_lower_bound hv heq with hv1 | hv113
  · exfalso
    have hsquare : chebW7 y = u ^ 2 := by
      rw [heq, hv1]
      simp
    exact W7_not_square_of_abs_ge_two y u hy hsquare
  · exact hv113

#print axioms W7_runge_identity_one
#print axioms W7_runge_identity_two
#print axioms W7_not_square_of_abs_ge_two
#print axioms W7_cube_kernel_lower_bound_abs_ge_two

#print axioms W7_prime_factor_mod28
#print axioms W7_cube_kernel_prime_dvd_property
#print axioms W7_cube_kernel_mod56
#print axioms W7_cube_kernel_lower_bound
#print axioms W7_cube_kernel_mod8
#print axioms W7_seven_valuation_one

end ChebyshevW7PrimeLaw
