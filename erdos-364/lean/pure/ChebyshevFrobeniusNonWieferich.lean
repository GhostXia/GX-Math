/-
  ChebyshevWpPrimeLaw.lean
  ------------------------
  Entry 061: Prime-factor law for the prime-index Chebyshev quotient W_p,
  exact p-adic valuation, mod-8 dichotomy, and cube-kernel locks.

  For an odd prime p and integer y, write T_p(y) for the Chebyshev polynomial
  of the first kind and W_p(y) = T_p(y) / y.  This file defines T_p and W_p by
  integer recurrences (no division), and proves:

  1. p-adic structure.
     - `chebW_mod_p`: p ∤ y => W_p(y) ≡ 1 (mod p).
     - `chebW_mod_p_all`: W_p(y) ≡ y^(p-1) (mod p) for all y.
     - `chebW_p_dvd_iff`: p ∣ W_p(y) ↔ p ∣ y.
     - `chebW_exact_vp_one`: p ∣ y => p ∣ W_p(y) and p^2 ∤ W_p(y).
     - `chebW_gcd_y`: gcd(W_p(y), y) ∣ p.
     - `chebW_not_square_of_p_dvd`, `chebW_not_cube_of_p_dvd`,
       `chebW_not_powerful_of_p_dvd`: in the p ∣ y branch, W_p(y) is neither a
       square, a cube, nor a powerful number.

  2. Mod-8 dichotomy and the even-y non-square theorem.
     - `chebW_mod8_of_mod8_17`: p ≡ 1, 7 (mod 8) => W_p(y) ≡ 1 (mod 8)
       for all integers y.
     - `chebW_even_mod8_of_mod8_35`: p ≡ 3, 5 (mod 8) and y even =>
       W_p(y) ≡ 5 (mod 8).
     - `chebW_even_not_square_of_mod8_35`: p ≡ 3, 5 (mod 8) and y even =>
       W_p(y) ≠ u^2 for every integer u.

  3. Prime-factor law (`chebW_prime_factor_mod4p`).  If p and q are distinct
     primes and q ∣ W_p(y), then q ≡ ±1 (mod 4p).  At p = 7 this recovers
     Entry 044's q ≡ ±1 (mod 28).

  4. Cube-kernel consequences.  If W_p(y) = u^2 * v^3 with v > 0 and p ∤ y:
     - `chebW_cube_kernel_prime_law`: every prime divisor of v is ±1 (mod 4p);
     - `chebW_cube_kernel_mod8p_of_mod8_17`: for p ≡ 1, 7 (mod 8),
       v ≡ 1 (mod 8p), hence v = 1 or v >= 8p + 1 (at p = 7: v = 1 or v >= 113);
     - `chebW_even_cube_kernel_lower_bound_of_mod8_35`: for p ≡ 3, 5 (mod 8)
       and y even, v ≡ 5 (mod 8) and v >= 4p - 1.

  Proof architecture (all self-contained, zero imports):
  - The quadratic ring R = (Z/qZ)[W]/(W^2 - d), d = y^2 - 1, is represented by
    integer pairs; all ring arithmetic is proved directly.
  - A self-contained binomial theorem in R, specialized at a prime q, yields
    Frobenius `(a + b)^q ≡ a^q + b^q` and Fermat for integers.  These give
    `chebT q y ≡ y^q (mod q)` and `chebW q y ≡ y^(q-1) (mod q)`.
  - Order argument: if q ∣ W_p(y) with q ≠ p, put z = (y, 1), z^(-1) = (y, -1).
    Binomial expansion and T_p(y) ≡ 0 (mod q) give z^p ≡ (0, V), z^(2p) ≡ -1,
    z^(4p) ≡ 1; z^4 ≠ 1 and p odd force ord(z) = 4p.  Frobenius gives
    z^q ≡ z or z^(-1), hence 4p ∣ q - 1 or 4p ∣ q + 1.
  - The mod-8 and cube-kernel statements reduce to finite residue checks mod 8
    and to prime factorization of v with all prime factors ±1 (mod 4p).

  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no `Real`, no `sorry`,
  no `native_decide`, no imports).  All main theorems depend only on
  `[propext, Classical.choice, Quot.sound]`.
-/
namespace ChebyshevWpPrimeLaw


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

/-- Chebyshev polynomial of the first kind `T_n` (integer recurrence, `T_0 = 1`, `T_1 = y`). -/
def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, y => y
  | n + 2, y => 2 * y * chebT (n + 1) y - chebT n y

/-- Chebyshev polynomial of the second kind `V_n` with `V_0 = 0`, `V_1 = 1`. -/
def chebV : Nat → Int → Int
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, y => 2 * y * chebV (n + 1) y - chebV n y

/-- The odd Chebyshev quotient `W_k`, with `T_{2k+1}(y) = y * W_k(y)`. -/
def chebWk : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 4 * x ^ 2 - 3
  | k + 2, x => (4 * x ^ 2 - 2) * chebWk (k + 1) x - chebWk k x

/-- `W_p(y)` for an odd `p = 2k+1`; for arbitrary `p` this is `chebWk ((p-1)/2) y`. -/
def chebW (p : Nat) (y : Int) : Int := chebWk ((p - 1) / 2) y

theorem rpow_two_step (y : Int) (n : Nat) :
    RPow (y ^ 2 - 1) (y, 1) (n + 2) =
      RAdd (RSmul (2 * y) (RPow (y ^ 2 - 1) (y, 1) (n + 1)))
        (RSmul (-1) (RPow (y ^ 2 - 1) (y, 1) n)) := by
  rw [RPow_add]
  have h2 : RPow (y ^ 2 - 1) (y, 1) 2 = (2 * y ^ 2 - 1, 2 * y) := by
    ext <;> simp [RPow, RMul, ROne] <;> grind
  rw [h2, RPow_succ]
  cases h : RPow (y ^ 2 - 1) (y, 1) n with
  | mk a b =>
      ext <;> simp [RMul, RAdd, RSmul] <;> grind

theorem rpow_eq_cheb (y : Int) : ∀ n : Nat,
    RPow (y ^ 2 - 1) (y, 1) n = (chebT n y, chebV n y)
  | 0 => by simp [RPow, ROne, chebT, chebV]
  | 1 => by simp [RPow, RMul, ROne, chebT, chebV]
  | n + 2 => by
      rw [rpow_two_step y n]
      rw [rpow_eq_cheb y (n + 1), rpow_eq_cheb y n]
      ext <;> simp [RAdd, RSmul, chebT, chebV] <;> grind

theorem chebT_add_four (y : Int) (n : Nat) :
    chebT (n + 4) y = (4 * y ^ 2 - 2) * chebT (n + 2) y - chebT n y := by
  have h1 : chebT (n + 2) y = 2 * y * chebT (n + 1) y - chebT n y := rfl
  have h2 : chebT (n + 3) y = 2 * y * chebT (n + 2) y - chebT (n + 1) y := rfl
  have h3 : chebT (n + 4) y = 2 * y * chebT (n + 3) y - chebT (n + 2) y := rfl
  rw [h3, h2]
  have h1' : 2 * y * chebT (n + 1) y = chebT (n + 2) y + chebT n y := by omega
  rw [show 2 * y * (2 * y * chebT (n + 2) y - chebT (n + 1) y) =
      4 * y ^ 2 * chebT (n + 2) y - 2 * y * chebT (n + 1) y by grind, h1']
  grind

theorem chebT_odd : ∀ (k : Nat) (y : Int),
    chebT (2 * k + 1) y = y * chebWk k y
  | 0, y => by simp [chebT, chebWk]
  | 1, y => by simp [chebT, chebWk]; grind
  | k + 2, y => by
      have h2 := chebT_odd (k + 1) y
      have h0 := chebT_odd k y
      have hT := chebT_add_four y (2 * k + 1)
      have hidx : 2 * (k + 2) + 1 = 2 * k + 1 + 4 := by omega
      rw [hidx, hT]
      have hidx2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
      rw [hidx2, h2, h0]
      simp [chebWk]
      grind

theorem chebT_mul_chebW {p : Nat} (hp : p % 2 = 1) (y : Int) :
    chebT p y = y * chebW p y := by
  have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by omega
  have hk : (2 * ((p - 1) / 2) + 1 - 1) / 2 = (p - 1) / 2 := by omega
  rw [hp_eq, chebT_odd]
  simp only [chebW]
  rw [hk]

-- ==== centre congruence, parity, mod-8 structure ====

/-- Sign of the constant term `W_k(0) = (-1)^k (2k+1)`. -/
def altSign (k : Nat) : Int := if k % 2 = 0 then 1 else -1

theorem altSign_cases (k : Nat) : altSign k = 1 ∨ altSign k = -1 := by
  unfold altSign
  by_cases h : k % 2 = 0 <;> simp [h]

theorem altSign_zero : altSign 0 = 1 := by simp [altSign]

theorem altSign_succ (k : Nat) : altSign (k + 1) = -altSign k := by
  unfold altSign
  by_cases h : k % 2 = 0
  · have h' : (k + 1) % 2 = 1 := by omega
    rw [ite_eq_left h, ite_eq_right (by omega : ¬ (k + 1) % 2 = 0)]
  · have h' : (k + 1) % 2 = 0 := by omega
    rw [ite_eq_right h, ite_eq_left h']
    omega

theorem altSign_add_two (k : Nat) : altSign (k + 2) = altSign k := by
  have h : (k + 2) % 2 = k % 2 := by omega
  unfold altSign
  rw [h]

theorem chebWk_zero : ∀ k : Nat, chebWk k 0 = altSign k * (2 * k + 1)
  | 0 => by simp [chebWk, altSign]
  | 1 => by simp [chebWk, altSign]
  | k + 2 => by
      have h1 := chebWk_zero (k + 1)
      have h0 := chebWk_zero k
      have hs1 : altSign (k + 1) = -altSign k := altSign_succ k
      have hs2 : altSign (k + 2) = altSign k := altSign_add_two k
      rw [chebWk, h1, h0, hs1, hs2]
      grind

theorem chebWk_center : ∀ (k : Nat) (y : Int),
    ∃ R : Int, chebWk k y = altSign k * (2 * k + 1) + 2 * y ^ 2 * R
  | 0, y => ⟨0, by simp [chebWk, altSign]⟩
  | 1, y => ⟨2, by simp [chebWk, altSign]; grind⟩
  | k + 2, y => by
      rcases chebWk_center (k + 1) y with ⟨R1, h1⟩
      rcases chebWk_center k y with ⟨R0, h0⟩
      have hs1 : altSign (k + 1) = -altSign k := altSign_succ k
      have hs2 : altSign (k + 2) = altSign k := altSign_add_two k
      refine ⟨(4 * y ^ 2 - 2) * R1 - R0 - 2 * altSign k * (2 * k + 3), ?_⟩
      rw [chebWk, h1, h0, hs1, hs2]
      grind

theorem chebWk_center_dvd (k : Nat) (y : Int) :
    (2 * y ^ 2 : Int) ∣ chebWk k y - altSign k * (2 * k + 1) := by
  rcases chebWk_center k y with ⟨R, hR⟩
  refine ⟨R, ?_⟩
  rw [hR]
  grind

theorem emod_eq_of_dvd_sub {m : Int} (_hm : 0 < m) {a b : Int} (h : m ∣ a - b) :
    a % m = b % m := by
  have h0 : (a - b) % m = 0 := Int.emod_eq_zero_of_dvd h
  have ha : a = (a - b) + b := by omega
  rw [ha, Int.add_emod, h0, Int.zero_add, Int.emod_emod]

theorem chebWk_mod8_even {k : Nat} {y : Int} (hy : y % 2 = 0) :
    chebWk k y % 8 = chebWk k 0 % 8 := by
  apply emod_eq_of_dvd_sub (by decide : (0 : Int) < 8)
  have hy2 : y = 2 * (y / 2) := by omega
  have h8 : (8 : Int) ∣ 2 * y ^ 2 := by
    refine ⟨(y / 2) * (y / 2), ?_⟩
    rw [hy2]
    grind
  have h := chebWk_center_dvd k y
  rw [chebWk_zero k]
  exact Int.dvd_trans h8 h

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

theorem chebWk_mod8_odd : ∀ (k : Nat) (y : Int), y % 2 = 1 → chebWk k y % 8 = 1
  | 0, y, _ => by simp [chebWk]
  | 1, y, hy => by
      have hy2 : (y * y) % 8 = 1 := odd_sq_mod8 y hy
      have hsq : y ^ 2 = y * y := by simp [Int.pow_succ, Int.pow_zero]
      show (4 * y ^ 2 - 3) % 8 = 1
      rw [hsq, Int.sub_emod, Int.mul_emod, hy2]
      decide
  | k + 2, y, hy => by
      have h1 := chebWk_mod8_odd (k + 1) y hy
      have h0 := chebWk_mod8_odd k y hy
      have hy2 : (y * y) % 8 = 1 := odd_sq_mod8 y hy
      have hsq : y ^ 2 = y * y := by simp [Int.pow_succ, Int.pow_zero]
      have hcoef : (4 * y ^ 2 - 2) % 8 = 2 := by
        rw [hsq, Int.sub_emod, Int.mul_emod, hy2]
        decide
      show ((4 * y ^ 2 - 2) * chebWk (k + 1) y - chebWk k y) % 8 = 1
      rw [Int.sub_emod, Int.mul_emod, hcoef, h1, h0]
      decide

theorem chebWk_mod8_zero_cases (k : Nat) :
    (k % 4 = 0 ∨ k % 4 = 3 → chebWk k 0 % 8 = 1) ∧
    (k % 4 = 1 ∨ k % 4 = 2 → chebWk k 0 % 8 = 5) := by
  have hk : chebWk k 0 = altSign k * (2 * k + 1) := chebWk_zero k
  constructor
  · intro h
    rw [hk]
    rcases h with h | h
    · have h2k : 2 * k + 1 = 8 * (k / 4) + 1 := by omega
      have h2kI : (2 : Int) * (k : Int) + 1 = 8 * ((k / 4 : Nat) : Int) + 1 := by exact_mod_cast h2k
      have hs : altSign k = 1 := by unfold altSign; rw [ite_eq_left (by omega : k % 2 = 0)]
      rw [hs, Int.one_mul, h2kI, Int.mul_add_emod_self_left]
      decide
    · have h2k : 2 * k + 1 = 8 * (k / 4) + 7 := by omega
      have h2kI : (2 : Int) * (k : Int) + 1 = 8 * ((k / 4 : Nat) : Int) + 7 := by exact_mod_cast h2k
      have hs : altSign k = -1 := by unfold altSign; rw [ite_eq_right (by omega : ¬ k % 2 = 0)]
      have hneg : (-1 : Int) * (8 * ((k / 4 : Nat) : Int) + 7) = 8 * (-((k / 4 : Nat) : Int) - 1) + 1 := by grind
      rw [hs, h2kI, hneg, Int.mul_add_emod_self_left]
      decide
  · intro h
    rw [hk]
    rcases h with h | h
    · have h2k : 2 * k + 1 = 8 * (k / 4) + 3 := by omega
      have h2kI : (2 : Int) * (k : Int) + 1 = 8 * ((k / 4 : Nat) : Int) + 3 := by exact_mod_cast h2k
      have hs : altSign k = -1 := by unfold altSign; rw [ite_eq_right (by omega : ¬ k % 2 = 0)]
      have hneg : (-1 : Int) * (8 * ((k / 4 : Nat) : Int) + 3) = 8 * (-((k / 4 : Nat) : Int) - 1) + 5 := by grind
      rw [hs, h2kI, hneg, Int.mul_add_emod_self_left]
      decide
    · have h2k : 2 * k + 1 = 8 * (k / 4) + 5 := by omega
      have h2kI : (2 : Int) * (k : Int) + 1 = 8 * ((k / 4 : Nat) : Int) + 5 := by exact_mod_cast h2k
      have hs : altSign k = 1 := by unfold altSign; rw [ite_eq_left (by omega : k % 2 = 0)]
      rw [hs, Int.one_mul, h2kI, Int.mul_add_emod_self_left]
      decide

-- ==== norm identity and mod-8 laws for W_p ====

def RNorm (d : Int) (x : Int × Int) : Int := x.1 ^ 2 - d * x.2 ^ 2

theorem RNorm_mul (d : Int) (x y : Int × Int) :
    RNorm d (RMul d x y) = RNorm d x * RNorm d y := by
  cases x with
  | mk a b =>
    cases y with
    | mk c e =>
      simp [RNorm, RMul]
      grind

theorem RNorm_rpow (d : Int) (z : Int × Int) (n : Nat) :
    RNorm d (RPow d z n) = (RNorm d z) ^ n := by
  induction n with
  | zero => simp [RNorm, RPow, ROne]
  | succ n ih =>
      rw [RPow_succ, RNorm_mul, ih, Int.pow_succ]

theorem cheb_norm (y : Int) (n : Nat) :
    chebT n y ^ 2 - (y ^ 2 - 1) * chebV n y ^ 2 = 1 := by
  have h := RNorm_rpow (y ^ 2 - 1) (y, 1) n
  have hz : RNorm (y ^ 2 - 1) (y, 1) = 1 := by simp [RNorm]; grind
  rw [hz, Int.one_pow, rpow_eq_cheb] at h
  simpa [RNorm] using h

theorem chebWk_odd (k : Nat) (y : Int) : chebWk k y % 2 = 1 := by
  rcases chebWk_center k y with ⟨R, h⟩
  rw [h]
  have hc : (altSign k * (2 * (k : Int) + 1)) % 2 = 1 := by
    unfold altSign
    by_cases hk : k % 2 = 0
    · rw [ite_eq_left hk]
      omega
    · rw [ite_eq_right hk]
      omega
  have h2 : (2 * y ^ 2 * R) % 2 = 0 := by
    have hEq : 2 * y ^ 2 * R = 2 * (y ^ 2 * R) := by grind
    rw [hEq, Int.mul_emod]
    simp
  rw [Int.add_emod, hc, h2, Int.add_zero]
  decide

theorem chebW_odd (p : Nat) (y : Int) : chebW p y % 2 = 1 :=
  chebWk_odd ((p - 1) / 2) y

theorem chebW_mod8_of_mod8_17 {p : Nat} (hp : IsPrime p)
    (hp8 : p % 8 = 1 ∨ p % 8 = 7) (y : Int) : chebW p y % 8 = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by
    rcases hp8 with h | h <;> omega
  have hk : ((p - 1) / 2) % 4 = 0 ∨ ((p - 1) / 2) % 4 = 3 := by
    rcases hp8 with h | h
    · left; omega
    · right; omega
  by_cases hy : y % 2 = 1
  · have h := chebWk_mod8_odd ((p - 1) / 2) y hy
    simpa [chebW] using h
  · have hy0 : y % 2 = 0 := by omega
    have h := chebWk_mod8_even (k := (p - 1) / 2) hy0
    have hz := (chebWk_mod8_zero_cases ((p - 1) / 2)).1 hk
    have h' : chebWk ((p - 1) / 2) y % 8 = 1 := h.trans hz
    simpa [chebW] using h'

theorem chebW_even_mod8_of_mod8_35 {p : Nat} (hp : IsPrime p)
    (hp8 : p % 8 = 3 ∨ p % 8 = 5) {y : Int} (hy : y % 2 = 0) :
    chebW p y % 8 = 5 := by
  have hp2 : 2 ≤ p := hp.1
  have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by
    rcases hp8 with h | h <;> omega
  have hk : ((p - 1) / 2) % 4 = 1 ∨ ((p - 1) / 2) % 4 = 2 := by
    rcases hp8 with h | h
    · left; omega
    · right; omega
  have h := chebWk_mod8_even (k := (p - 1) / 2) hy
  have hz := (chebWk_mod8_zero_cases ((p - 1) / 2)).2 hk
  have h' : chebWk ((p - 1) / 2) y % 8 = 5 := h.trans hz
  simpa [chebW] using h'

private theorem sq_mod8_cases (u : Int) :
    u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 1 ∨ u ^ 2 % 8 = 4 := by
  let r := u % 8
  have hq : u = 8 * (u / 8) + r := by have := Int.emod_add_mul_ediv u 8; omega
  have hr_range : 0 ≤ r ∧ r < 8 := ⟨Int.emod_nonneg u (by decide), Int.emod_lt_of_pos u (by decide)⟩
  have hmod : u ^ 2 % 8 = r ^ 2 % 8 := by
    have : u ^ 2 = 8 * (8 * (u / 8) * (u / 8) + 2 * (u / 8) * r) + r ^ 2 := by rw [hq]; grind
    rw [this, Int.mul_add_emod_self_left]
  rw [hmod]
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

theorem chebW_even_not_square_of_mod8_35 {p : Nat} (hp : IsPrime p)
    (hp8 : p % 8 = 3 ∨ p % 8 = 5) {y : Int} (hy : y % 2 = 0) :
    ∀ u : Int, chebW p y ≠ u ^ 2 := by
  intro u heq
  have h5 : chebW p y % 8 = 5 := chebW_even_mod8_of_mod8_35 hp hp8 hy
  have hu := sq_mod8_cases u
  rw [← heq] at hu
  rcases hu with h | h | h <;> omega

-- ==== Frobenius congruence for T_p and p-adic structure ====

theorem chebT_mod_p {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) (y : Int) :
    chebT p y % (p : Int) = (y ^ p) % (p : Int) := by
  have hp2 : 2 ≤ p := hp.1
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp2
  have hp_pos : 0 < p := by omega
  let d : Int := y ^ 2 - 1
  let z : Int × Int := (y, 1)
  have hbin := scalar_add_pow_binomial d y (0, 1) p
  have hz : RAdd (RScalar y) (0, 1) = z := by ext <;> simp [RAdd, RScalar, z]
  rw [hz] at hbin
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
  have hbase : ZEq p (RPow d z p) (y ^ p, d ^ ((p - 1) / 2)) := by
    rw [hbin]
    exact hcol
  have hT := hbase.1
  rw [rpow_eq_cheb] at hT
  simpa [d] using hT

theorem chebW_mod_p {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) {y : Int}
    (hy : ¬ (p : Int) ∣ y) : chebW p y % (p : Int) = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp2
  have hT := chebT_mod_p hp hpodd y
  have hTY : chebT p y = y * chebW p y := chebT_mul_chebW hpodd y
  rw [hTY] at hT
  have hF : y ^ p % (p : Int) = y % (p : Int) := int_pow_prime_mod hp y
  have hdiv : (p : Int) ∣ y * chebW p y - y := by
    have h0 : (y * chebW p y - y) % (p : Int) = 0 := by
      rw [Int.sub_emod, hT, hF, Int.sub_self]; simp
    exact Int.dvd_of_emod_eq_zero h0
  have hfac : y * chebW p y - y = y * (chebW p y - 1) := by grind
  rw [hfac] at hdiv
  have hnot : y % (p : Int) ≠ 0 := by
    intro h0
    exact hy (Int.dvd_of_emod_eq_zero h0)
  rcases prime_dvd_mul_int hp hdiv with hyd | hW
  · exact absurd (Int.emod_eq_zero_of_dvd hyd) hnot
  · exact emod_eq_one_of_dvd_sub_one hp2 hW

theorem chebW_mod_p_all {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) (y : Int) :
    chebW p y % (p : Int) = (y ^ (p - 1)) % (p : Int) := by
  have hp2 : 2 ≤ p := hp.1
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp2
  have hp_pos : 0 < p := by omega
  by_cases hy : (p : Int) ∣ y
  · rcases hy with ⟨z, hyz⟩
    subst hyz
    have hk_eq : (2 : Int) * (((p - 1) / 2 : Nat) : Int) + 1 = (p : Int) := by
      have h : p = 2 * ((p - 1) / 2) + 1 := by omega
      exact_mod_cast h.symm
    have hW0 : chebW p ((p : Int) * z) % (p : Int) = 0 := by
      rcases chebWk_center ((p - 1) / 2) ((p : Int) * z) with ⟨R, hR⟩
      have hW : chebW p ((p : Int) * z) =
          altSign ((p - 1) / 2) * (p : Int) + 2 * ((p : Int) * z) ^ 2 * R := by
        simp only [chebW]
        rw [hR]
        rw [hk_eq]
      rw [hW]
      have hdiv : (p : Int) ∣
          altSign ((p - 1) / 2) * (p : Int) + 2 * ((p : Int) * z) ^ 2 * R := by
        refine ⟨altSign ((p - 1) / 2) + 2 * (p : Int) * z ^ 2 * R, ?_⟩
        grind
      exact Int.emod_eq_zero_of_dvd hdiv
    have hpow0 : (((p : Int) * z) ^ (p - 1)) % (p : Int) = 0 := by
      have hdvd : (p : Int) ∣ ((p : Int) * z) ^ (p - 1) := by
        have hpow : ((p : Int) * z) ^ (p - 1) =
            (p : Int) ^ (p - 1) * z ^ (p - 1) := by
          rw [Int.mul_pow]
        rw [hpow]
        have hp_pow : (p : Int) ∣ (p : Int) ^ (p - 1) := by
          have hsucc : p - 1 = (p - 2) + 1 := by omega
          rw [hsucc, Int.pow_succ]
          simp [Int.mul_comm]
        exact Int.dvd_mul_of_dvd_left hp_pow
      exact Int.emod_eq_zero_of_dvd hdvd
    rw [hW0, hpow0]
  · have h1 := chebW_mod_p hp hpodd hy
    have hnot : y % (p : Int) ≠ 0 := by
      intro h0; exact hy (Int.dvd_of_emod_eq_zero h0)
    have hF := int_pow_sub_one_mod_eq_one hp hnot
    rw [h1, hF]

-- ==== p-adic structure: p | y branch ====

theorem chebW_p_dvd_iff {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) (y : Int) :
    (p : Int) ∣ chebW p y ↔ (p : Int) ∣ y := by
  constructor
  · intro hW
    by_cases hy : (p : Int) ∣ y
    · exact hy
    · exfalso
      have h1 := chebW_mod_p hp hpodd hy
      have hW0 : chebW p y % (p : Int) = 0 := Int.emod_eq_zero_of_dvd hW
      rw [h1] at hW0
      omega
  · intro hy
    rcases hy with ⟨z, hyz⟩
    subst hyz
    have hk_eq : (2 : Int) * (((p - 1) / 2 : Nat) : Int) + 1 = (p : Int) := by
      have h : p = 2 * ((p - 1) / 2) + 1 := by omega
      exact_mod_cast h.symm
    rcases chebWk_center ((p - 1) / 2) ((p : Int) * z) with ⟨R, hR⟩
    have hW : chebW p ((p : Int) * z) =
        altSign ((p - 1) / 2) * (p : Int) + 2 * ((p : Int) * z) ^ 2 * R := by
      simp only [chebW]
      rw [hR, hk_eq]
    rw [hW]
    exact ⟨altSign ((p - 1) / 2) + 2 * (p : Int) * z ^ 2 * R, by grind⟩

theorem chebW_exact_vp_one {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) {y : Int}
    (hy : (p : Int) ∣ y) :
    (p : Int) ∣ chebW p y ∧ ¬ (p : Int) ^ 2 ∣ chebW p y := by
  have hp2 : 2 ≤ p := hp.1
  have hp2i : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp2
  rcases hy with ⟨z, hyz⟩
  subst hyz
  have hk_eq : (2 : Int) * (((p - 1) / 2 : Nat) : Int) + 1 = (p : Int) := by
    have h : p = 2 * ((p - 1) / 2) + 1 := by omega
    exact_mod_cast h.symm
  rcases chebWk_center ((p - 1) / 2) ((p : Int) * z) with ⟨R, hR⟩
  let A : Int := altSign ((p - 1) / 2) + (p : Int) * (2 * z ^ 2 * R)
  have hW : chebW p ((p : Int) * z) = (p : Int) * A := by
    simp only [chebW]
    rw [hR, hk_eq]
    simp only [A]
    grind
  have hAmod : A % (p : Int) = altSign ((p - 1) / 2) % (p : Int) := by
    simp only [A]
    rw [Int.add_mul_emod_self_left]
  have hAne : A % (p : Int) ≠ 0 := by
    rw [hAmod]
    rcases altSign_cases ((p - 1) / 2) with hs | hs
    · rw [hs]
      have h1p : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [h1p]; omega
    · rw [hs]
      have hneg : (-1 : Int) % (p : Int) = (p : Int) - 1 := by
        rw [show (-1 : Int) = -(1 : Int) by rfl, Int.neg_emod]
        have hnd : ¬ (p : Int) ∣ 1 := by
          intro h
          have := Int.le_of_dvd (by decide) h
          omega
        rw [ite_eq_right hnd]
        have h1p : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
        rw [h1p]
        simp
      rw [hneg]
      omega
  constructor
  · rw [hW]
    exact ⟨A, rfl⟩
  · intro h2
    rcases h2 with ⟨m, hm⟩
    have hmul : (p : Int) * A = (p : Int) * ((p : Int) * m) := by
      rw [← hW, hm]
      grind
    have hpne : (p : Int) ≠ 0 := by omega
    have hAeq : A = (p : Int) * m := Int.eq_of_mul_eq_mul_left hpne hmul
    have hWA : (p : Int) ∣ A := ⟨m, hAeq⟩
    have hmod0 : A % (p : Int) = 0 := Int.emod_eq_zero_of_dvd hWA
    exact hAne hmod0

theorem chebWk_gcd_y (k : Nat) (y : Int) :
    (chebWk k y).gcd y ∣ 2 * k + 1 := by
  have hInt : ((chebWk k y).gcd y : Int) ∣ ((2 * k + 1 : Nat) : Int) := by
    rcases chebWk_center k y with ⟨R, hR⟩
    let g : Int := ((chebWk k y).gcd y : Int)
    change g ∣ ((2 * k + 1 : Nat) : Int)
    have hgW : g ∣ chebWk k y := Int.gcd_dvd_left (chebWk k y) y
    have hgy : g ∣ y := Int.gcd_dvd_right (chebWk k y) y
    have hgy2 : g ∣ y ^ 2 := by
      have h2 : y ^ 2 = y * y := by
        rw [Int.pow_succ, Int.pow_one]
      rw [h2]
      exact Int.dvd_mul_of_dvd_left hgy
    have hg2y : g ∣ 2 * y ^ 2 := Int.dvd_mul_of_dvd_right hgy2
    have hg2yR : g ∣ 2 * y ^ 2 * R := Int.dvd_mul_of_dvd_left hg2y
    have hAlt : g ∣ altSign k * ((2 * k + 1 : Nat) : Int) := by
      have hsub := Int.dvd_sub hgW hg2yR
      have hEq : chebWk k y - 2 * y ^ 2 * R =
          altSign k * ((2 * k + 1 : Nat) : Int) := by
        rw [hR]
        grind
      rw [hEq] at hsub
      exact hsub
    rcases altSign_cases k with hs | hs
    · rw [hs] at hAlt
      simpa using hAlt
    · rw [hs] at hAlt
      have hneg : g ∣ -((2 * k + 1 : Nat) : Int) := by
        simpa using hAlt
      exact Int.dvd_neg.mp hneg
  exact Int.ofNat_dvd.mp hInt

theorem chebW_gcd_y {p : Nat} (hpodd : p % 2 = 1) (y : Int) :
    (chebW p y).gcd y ∣ p := by
  have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by omega
  have h := chebWk_gcd_y ((p - 1) / 2) y
  show (chebWk ((p - 1) / 2) y).gcd y ∣ p
  rw [← hp_eq] at h
  exact h

theorem prime_dvd_pow_int {p : Nat} (hp : IsPrime p) {a : Int} :
    ∀ {n : Nat}, 0 < n → (p : Int) ∣ a ^ n → (p : Int) ∣ a := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
      intro _ h
      rw [Int.pow_succ] at h
      rcases prime_dvd_mul_int hp h with hm | ha
      · cases m with
        | zero =>
            rw [Int.pow_zero] at hm
            exfalso
            have hle := Int.le_of_dvd (by decide) hm
            have := hp.1
            omega
        | succ k => exact ih (by omega) hm
      · exact ha

theorem chebW_not_square_of_p_dvd {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1)
    {y : Int} (hy : (p : Int) ∣ y) : ∀ u : Int, chebW p y ≠ u ^ 2 := by
  intro u heq
  have hW := (chebW_exact_vp_one hp hpodd hy).1
  have hW2 := (chebW_exact_vp_one hp hpodd hy).2
  have hpu2 : (p : Int) ∣ u ^ 2 := by rw [← heq]; exact hW
  have hpu : (p : Int) ∣ u := prime_dvd_pow_int hp (n := 2) (by decide) hpu2
  rcases hpu with ⟨t, ht⟩
  apply hW2
  refine ⟨t ^ 2, ?_⟩
  rw [heq, ht, Int.mul_pow]

theorem chebW_not_cube_of_p_dvd {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1)
    {y : Int} (hy : (p : Int) ∣ y) : ∀ c : Int, chebW p y ≠ c ^ 3 := by
  intro c heq
  have hW := (chebW_exact_vp_one hp hpodd hy).1
  have hW2 := (chebW_exact_vp_one hp hpodd hy).2
  have hpc3 : (p : Int) ∣ c ^ 3 := by rw [← heq]; exact hW
  have hpc : (p : Int) ∣ c := prime_dvd_pow_int hp (n := 3) (by decide) hpc3
  rcases hpc with ⟨t, ht⟩
  apply hW2
  refine ⟨p * t ^ 3, ?_⟩
  rw [heq, ht, Int.mul_pow]
  grind

/-- A (positive) integer is *powerful* if every prime divisor divides it squared. -/
def Powerful (n : Int) : Prop :=
  ∀ q : Nat, IsPrime q → (q : Int) ∣ n → (q : Int) ^ 2 ∣ n

/-- In the `p ∣ y` branch, `v_p(chebW p y) = 1`, so `chebW p y` is not powerful. -/
theorem chebW_not_powerful_of_p_dvd {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1)
    {y : Int} (hy : (p : Int) ∣ y) : ¬ Powerful (chebW p y) := by
  intro h
  have hW : (p : Int) ∣ chebW p y := (chebW_p_dvd_iff hp hpodd y).mpr hy
  have hp2 : (p : Int) ^ 2 ∣ chebW p y := h p hp hW
  exact (chebW_exact_vp_one hp hpodd hy).2 hp2

-- ==== prime factor law for W_p ====

theorem rpow_two_step_neg (y : Int) (n : Nat) :
    RPow (y ^ 2 - 1) (y, -1) (n + 2) =
      RAdd (RSmul (2 * y) (RPow (y ^ 2 - 1) (y, -1) (n + 1)))
        (RSmul (-1) (RPow (y ^ 2 - 1) (y, -1) n)) := by
  rw [RPow_add]
  have h2 : RPow (y ^ 2 - 1) (y, -1) 2 = (2 * y ^ 2 - 1, -2 * y) := by
    ext <;> simp [RPow, RMul, ROne] <;> grind
  rw [h2, RPow_succ]
  cases h : RPow (y ^ 2 - 1) (y, -1) n with
  | mk a b =>
      ext <;> simp [RMul, RAdd, RSmul] <;> grind

theorem rpow_eq_cheb_neg (y : Int) : ∀ n : Nat,
    RPow (y ^ 2 - 1) (y, -1) n = (chebT n y, -chebV n y)
  | 0 => by simp [RPow, ROne, chebT, chebV]
  | 1 => by simp [RPow, RMul, ROne, chebT, chebV]
  | n + 2 => by
      rw [rpow_two_step_neg y n]
      rw [rpow_eq_cheb_neg y (n + 1), rpow_eq_cheb_neg y n]
      ext <;> simp [RAdd, RSmul, chebT, chebV] <;> grind

theorem chebT_two (y : Int) : chebT 2 y = 2 * y ^ 2 - 1 := by
  simp [chebT]; grind

theorem chebT_four (y : Int) : chebT 4 y = 8 * y ^ 4 - 8 * y ^ 2 + 1 := by
  simp [chebT]; grind

theorem ZEq_RPow_mul {q : Nat} {d : Int} {z : Int × Int} {m : Nat}
    (hm : ZEq q (RPow d z m) ROne) (k : Nat) :
    ZEq q (RPow d z (m * k)) ROne := by
  induction k with
  | zero =>
      have h : m * 0 = 0 := by omega
      rw [h, RPow_zero]
      exact ZEq_refl q ROne
  | succ k ih =>
      rw [Nat.mul_succ, show m * k + m = m + m * k by omega, RPow_add]
      have h := RMul_eq (d := d) hm ih
      have hone : RMul d ROne ROne = ROne := by ext <;> simp [RMul, ROne]
      rw [hone] at h
      exact h


theorem chebW_prime_factor_mod4p {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1)
    {q : Nat} (hq : IsPrime q) (hqp : q ≠ p) {y : Int}
    (hdvd : (q : Int) ∣ chebW p y) :
    q % (4 * p) = 1 ∨ q % (4 * p) = 4 * p - 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hq2 : 2 ≤ q := hq.1
  have hq_not_even : ¬ q % 2 = 0 := by
    intro he
    have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero he
    rcases hq.2 2 h2q with h21 | h2qeq
    · omega
    · have hqeq2 : q = 2 := by omega
      have h2dvdW : (2 : Int) ∣ chebW p y := by
        have hh := hdvd
        rw [hqeq2] at hh
        exact hh
      have h0 := Int.emod_eq_zero_of_dvd h2dvdW
      have h1 := chebW_odd p y
      rw [h1] at h0
      omega
  have hqodd : q % 2 = 1 := by
    have hlt : q % 2 < 2 := Nat.mod_lt q (by decide)
    omega
  have hqgt2 : 2 < q := by omega
  have hqy : ¬ (q : Int) ∣ y := by
    intro hqyd
    have hqg : q ∣ (chebW p y).gcd y := Int.dvd_gcd hdvd hqyd
    have hqpn : q ∣ p := Nat.dvd_trans hqg (chebW_gcd_y hpodd y)
    have hqeqp : q = p := eq_of_dvd_prime hq hp hqpn
    exact hqp hqeqp
  have hqT : (q : Int) ∣ chebT p y := by
    rw [chebT_mul_chebW hpodd y]
    exact Int.dvd_mul_of_dvd_right hdvd
  have hTzero : (chebT p y) % (q : Int) = 0 := Int.emod_eq_zero_of_dvd hqT
  have hqd0 : ¬ (q : Int) ∣ y ^ 2 - 1 := by
    intro hd
    have hT2 : (q : Int) ∣ chebT p y ^ 2 := by
      rw [show chebT p y ^ 2 = chebT p y * chebT p y by rw [Int.pow_succ, Int.pow_one]]
      exact Int.dvd_mul_of_dvd_left hqT
    have hdV2 : (q : Int) ∣ (y ^ 2 - 1) * chebV p y ^ 2 := Int.dvd_mul_of_dvd_left hd
    have hone : (q : Int) ∣ (1 : Int) := by
      have hsub := Int.dvd_sub hT2 hdV2
      have hnorm := cheb_norm y p
      rw [hnorm] at hsub
      exact hsub
    have hle := Int.le_of_dvd (by decide : (0 : Int) < 1) hone
    have hq2i : (2 : Int) ≤ (q : Int) := by exact_mod_cast hq2
    omega
  let d : Int := y ^ 2 - 1
  let z : Int × Int := (y, 1)
  let zi : Int × Int := (y, -1)
  have hzinv : RMul d z zi = ROne := by
    ext <;> simp [d, z, zi, RMul, ROne] <;> grind
  have hbeta : ZEq q (RPow d z p) (0, chebV p y) := by
    have h := rpow_eq_cheb y p
    have hc : chebT p y % (q : Int) = (0 : Int) % (q : Int) := by
      rw [hTzero]
      simp
    rw [show RPow d z p = (chebT p y, chebV p y) by simpa [d, z] using h]
    exact ⟨hc, rfl⟩
  have hgamma : ZEq q (RPow d zi p) (0, -chebV p y) := by
    have h := rpow_eq_cheb_neg y p
    have hc : chebT p y % (q : Int) = (0 : Int) % (q : Int) := by
      rw [hTzero]
      simp
    rw [show RPow d zi p = (chebT p y, -chebV p y) by simpa [d, zi] using h]
    exact ⟨hc, rfl⟩
  have h2p : ZEq q (RPow d z (2 * p)) (-1, 0) := by
    have hbeta_beta : ZEq q (RPow d z (2 * p)) (RMul d (0, chebV p y) (0, chebV p y)) := by
      rw [show 2 * p = p + p by omega, RPow_add]
      exact RMul_eq (d := d) hbeta hbeta
    have hcoord : ZEq q (RMul d (0, chebV p y) (0, chebV p y)) (-1, 0) := by
      have hRM : RMul d (0, chebV p y) (0, chebV p y) = (d * chebV p y ^ 2, 0) := by
        ext <;> simp [RMul] <;> grind
      rw [hRM]
      have hdV : d * chebV p y ^ 2 = chebT p y ^ 2 - 1 := by
        have hnorm := cheb_norm y p
        simp only [d] at hnorm ⊢
        grind
      have hT2 : (chebT p y ^ 2) % (q : Int) = 0 := by
        rw [show chebT p y ^ 2 = chebT p y * chebT p y by rw [Int.pow_succ, Int.pow_one]]
        rw [Int.mul_emod, hTzero]
        simp
      have hmod : (d * chebV p y ^ 2) % (q : Int) = (-1 : Int) % (q : Int) := by
        rw [hdV, Int.sub_emod, hT2]
        have h1mod : (1 : Int) % (q : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
        rw [h1mod, show (0 : Int) - 1 = -1 by omega]
      exact ⟨hmod, rfl⟩
    exact ZEq_trans hbeta_beta hcoord
  have h4p : ZEq q (RPow d z (4 * p)) ROne := by
    rw [show 4 * p = 2 * p + 2 * p by omega, RPow_add]
    have h := RMul_eq (d := d) h2p h2p
    have hneg : RMul d (-1, 0) (-1, 0) = ROne := by
      ext <;> simp [RMul, ROne] <;> grind
    rw [hneg] at h
    exact h
  have h2p_ne_one : ¬ ZEq q (RPow d z (2 * p)) ROne := by
    intro h
    have hneg : ZEq q (-1, 0) ROne := ZEq_trans (ZEq_symm h2p) h
    exact neg_one_not_ZEq_one hqgt2 hneg
  have hq_not_dvd_8 : ¬ (q : Int) ∣ 8 := by
    intro h8
    have h8nat : q ∣ 8 := Int.ofNat_dvd.mp h8
    have h24 : q ∣ 2 * 4 := by
      rw [show (2 : Nat) * 4 = 8 by decide]
      exact h8nat
    rcases prime_dvd_mul_nat hq h24 with h2 | h4
    · have hle := Nat.le_of_dvd (by decide : 0 < 2) h2
      omega
    · have h22 : q ∣ 2 * 2 := by
        rw [show (2 : Nat) * 2 = 4 by decide]
        exact h4
      rcases prime_dvd_mul_nat hq h22 with h2 | h2
      · have hle := Nat.le_of_dvd (by decide : 0 < 2) h2
        omega
      · have hle := Nat.le_of_dvd (by decide : 0 < 2) h2
        omega
  have hqy2 : ¬ (q : Int) ∣ y ^ 2 := by
    intro hy2
    have h2eq : y ^ 2 = y * y := by rw [Int.pow_succ, Int.pow_one]
    rw [h2eq] at hy2
    rcases prime_dvd_mul_int hq hy2 with hy | hy
    · exact hqy hy
    · exact hqy hy
  have hz4 : ¬ ZEq q (RPow d z 4) ROne := by
    intro h4
    have hfirst : (chebT 4 y) % (q : Int) = (1 : Int) % (q : Int) := by
      have h4' : RPow d z 4 = (chebT 4 y, chebV 4 y) := by
        simpa [d, z] using rpow_eq_cheb (y := y) 4
      have hcoord := h4.1
      rw [h4'] at hcoord
      simpa [ROne] using hcoord
    have hdiff : (chebT 4 y - 1) % (q : Int) = 0 := by
      rw [Int.sub_emod, hfirst]
      have h1mod : (1 : Int) % (q : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [h1mod, Int.sub_self]
      exact Int.zero_emod _
    have hfac : chebT 4 y - 1 = 8 * y ^ 2 * d := by
      rw [chebT_four]
      simp only [d]
      grind
    rw [hfac] at hdiff
    have hdvd8 : (q : Int) ∣ 8 * y ^ 2 * d := Int.dvd_of_emod_eq_zero hdiff
    rcases prime_dvd_mul_int hq hdvd8 with h8y | hd
    · rcases prime_dvd_mul_int hq h8y with h8 | hy2
      · exact hq_not_dvd_8 h8
      · exact hqy2 hy2
    · exact hqd0 hd
  let m : Nat := orderVal q d z (4 * p - 1) (4 * p)
  have hspec := orderVal_spec q d z (4 * p - 1) (4 * p) (by omega) (by omega) h4p
  have hmpos : 0 < m := hspec.1
  have hmpow : ZEq q (RPow d z m) ROne := hspec.2.1
  have hmle : m ≤ 4 * p := hspec.2.2.1
  have hmin : ∀ k, k < m → ¬ (0 < k ∧ ZEq q (RPow d z k) ROne) := by
    intro k hk h
    have hk_le : k ≤ 4 * p - 1 := by omega
    have := hspec.2.2.2 k h.1 hk_le h.2
    omega
  have hmdvd : m ∣ 4 * p := minimal_order_dvd hzinv hmpos hmpow hmin (4 * p) h4p
  have hm_not_dvd_2p : ¬ m ∣ 2 * p := by
    intro hdiv
    rcases hdiv with ⟨k, hk⟩
    have h2pm : ZEq q (RPow d z (2 * p)) ROne := by
      rw [hk]
      exact ZEq_RPow_mul (q := q) (d := d) (z := z) hmpow k
    exact h2p_ne_one h2pm
  have hm_cases : m = 4 ∨ m = 4 * p := by
    rcases hmdvd with ⟨k, hk⟩
    have hk_dvd : k ∣ 4 * p := by
      refine ⟨m, ?_⟩
      rw [Nat.mul_comm k m]
      exact hk
    have hk_odd : k % 2 = 1 := by
      have hlt : k % 2 < 2 := Nat.mod_lt k (by decide)
      rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
      · exfalso
        have hke : k = 2 * (k / 2) := by
          have h := Nat.mod_add_div k 2
          rw [h0] at h
          omega
        apply hm_not_dvd_2p
        refine ⟨k / 2, ?_⟩
        have h2 : 4 * p = 2 * (m * (k / 2)) := by
          rw [hke] at hk
          rw [hk]
          rw [Nat.mul_left_comm m 2 (k / 2)]
        omega
      · exact h1
    by_cases hk1 : k = 1
    · right
      rw [hk1, Nat.mul_one] at hk
      omega
    · left
      have hk2 : 2 ≤ k := by omega
      rcases exists_prime_dvd hk2 with ⟨r, hr, hrdvdk⟩
      have hrdvd4p : r ∣ 4 * p := Nat.dvd_trans hrdvdk hk_dvd
      have hr_odd : r % 2 = 1 := by
        have h2r : ¬ 2 ∣ r := by
          intro h2r
          have h2k : 2 ∣ k := Nat.dvd_trans h2r hrdvdk
          have hk0 : k % 2 = 0 := Nat.mod_eq_zero_of_dvd h2k
          omega
        have hlt : r % 2 < 2 := Nat.mod_lt r (by decide)
        rcases (by omega : r % 2 = 0 ∨ r % 2 = 1) with h0 | h1
        · exfalso
          exact h2r (Nat.dvd_of_mod_eq_zero h0)
        · exact h1
      rcases prime_dvd_mul_nat hr hrdvd4p with hr4 | hrp
      · exfalso
        have hle : r ≤ 4 := Nat.le_of_dvd (by decide : 0 < 4) hr4
        have hr2le : 2 ≤ r := hr.1
        have hr3 : r ≠ 3 := by
          intro h3
          rw [h3] at hr4
          exact absurd hr4 (by decide)
        by_cases h2 : r = 2
        · rw [h2] at hr_odd
          exact absurd hr_odd (by decide)
        · by_cases h3 : r = 3
          · exact absurd h3 hr3
          · have hgt : 3 < r := by omega
            have h4 : r = 4 := by omega
            have h2r : 2 ∣ r := by rw [h4]; decide
            rcases hr.2 2 h2r with h21 | h24
            · omega
            · omega
      · have hreq : r = p := eq_of_dvd_prime hr hp hrp
        have hpk : p ∣ k := by
          rw [← hreq]
          exact hrdvdk
        rcases hpk with ⟨s, hs⟩
        have hp_pos : 0 < p := by omega
        have hms : 4 = m * s := by
          have h1 : p * 4 = p * (m * s) := by
            rw [Nat.mul_comm p 4, hk, hs]
            rw [Nat.mul_left_comm m p s]
          exact Nat.mul_left_cancel hp_pos h1
        have hs_dvd : s ∣ 4 := by
          refine ⟨m, ?_⟩
          rw [Nat.mul_comm s m]
          exact hms
        have hs_odd : s % 2 = 1 := by
          have h2s : ¬ 2 ∣ s := by
            intro h2s
            rcases h2s with ⟨t, ht⟩
            have h2k : 2 ∣ k := by
              refine ⟨p * t, ?_⟩
              rw [hs, ht, Nat.mul_left_comm p 2 t]
            have hk0 : k % 2 = 0 := Nat.mod_eq_zero_of_dvd h2k
            omega
          have hlt : s % 2 < 2 := Nat.mod_lt s (by decide)
          rcases (by omega : s % 2 = 0 ∨ s % 2 = 1) with h0 | h1
          · exfalso
            exact h2s (Nat.dvd_of_mod_eq_zero h0)
          · exact h1
        have hs1 : s = 1 := by
          have hle : s ≤ 4 := Nat.le_of_dvd (by decide : 0 < 4) hs_dvd
          by_cases h0 : s = 0
          · rw [h0] at hs_odd
            exact absurd hs_odd (by decide)
          · by_cases h1 : s = 1
            · exact h1
            · by_cases h2 : s = 2
              · rw [h2] at hs_odd
                exact absurd hs_odd (by decide)
              · by_cases h3 : s = 3
                · rw [h3] at hs_dvd
                  exact absurd hs_dvd (by decide)
                · have h4 : s = 4 := by omega
                  rw [h4] at hs_odd
                  exact absurd hs_odd (by decide)
        have hkp : k = p := by
          rw [hs, hs1, Nat.mul_one]
        have hk' : 4 * p = m * p := by
          rw [hkp] at hk
          exact hk
        have hm4 : 4 = m := Nat.mul_right_cancel hp_pos hk'
        omega
  rcases hm_cases with hm4 | hm4p
  · exfalso
    rw [hm4] at hmpow
    exact hz4 hmpow
  · have hm_gt1 : 1 < m := by omega
    have hFrob : ZEq q (RPow d z q) z ∨ ZEq q (RPow d z q) zi := by
      have hTq : (chebT q y) % (q : Int) = y % (q : Int) := by
        have h1 := chebT_mod_p hq hqodd y
        have h2 := int_pow_prime_mod hq y
        rw [h1, h2]
      have hT2mod : (chebT q y ^ 2) % (q : Int) = (y ^ 2) % (q : Int) := by
        have hsq : chebT q y ^ 2 = chebT q y * chebT q y := by
          rw [Int.pow_succ, Int.pow_one]
        have hy2 : y ^ 2 = y * y := by
          rw [Int.pow_succ, Int.pow_one]
        rw [hsq, hy2]
        exact int_mul_mod_congr hTq hTq
      have hq_T2y2 : (q : Int) ∣ chebT q y ^ 2 - y ^ 2 := by
        have hdiff : (chebT q y ^ 2 - y ^ 2) % (q : Int) = 0 := by
          rw [Int.sub_emod, hT2mod, Int.sub_self]
          exact Int.zero_emod _
        exact Int.dvd_of_emod_eq_zero hdiff
      have hfac : d * (chebV q y ^ 2 - 1) = chebT q y ^ 2 - y ^ 2 := by
        have hnorm := cheb_norm y q
        simp only [d] at hnorm ⊢
        grind
      have hqV : (q : Int) ∣ chebV q y ^ 2 - 1 := by
        have h := hq_T2y2
        rw [← hfac] at h
        rcases prime_dvd_mul_int hq h with hd | hV
        · exact absurd hd hqd0
        · exact hV
      have hVmod : chebV q y ^ 2 % (q : Int) = 1 := emod_eq_one_of_dvd_sub_one hq.1 hqV
      have hV2 : chebV q y ^ 2 % (q : Int) = 1 % (q : Int) := by
        rw [hVmod]
        have h1 : (1 : Int) % (q : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
        rw [h1]
      have hVsq := sq_eq_one_emod hq (chebV q y) hV2
      have hTV : RPow d z q = (chebT q y, chebV q y) := by
        simpa [d, z] using rpow_eq_cheb y q
      rw [hTV]
      rcases hVsq with hV1 | hVneg
      · left
        exact ⟨hTq, hV1⟩
      · right
        have hneg : (-1 : Int) % (q : Int) = (q : Int) - 1 := neg_one_emod q hq.1
        have hVneg' : chebV q y % (q : Int) = (-1 : Int) % (q : Int) := by
          rw [hneg]
          exact hVneg
        exact ⟨hTq, hVneg'⟩
    rcases hFrob with hFz | hFzi
    · have hqminus : ZEq q (RPow d z (q - 1)) ROne := by
        have hzi1 : RPow d zi 1 = zi := by rw [RPow_succ, RPow_zero, RMul_one_left]
        have hmul := RMul_eq (d := d) hFz (ZEq_refl q (RPow d zi 1))
        have hL : RMul d (RPow d z q) (RPow d zi 1) = RPow d z (q - 1) :=
          RPow_mul_zinv (d := d) (z := z) (zi := zi) hzinv (N := q) (m := 1) (by omega)
        have hR : RMul d z (RPow d zi 1) = ROne := by
          rw [hzi1]
          exact hzinv
        rw [hL, hR] at hmul
        exact hmul
      have hmdvd_qm1 : m ∣ q - 1 := minimal_order_dvd hzinv hmpos hmpow hmin (q - 1) hqminus
      rcases hmdvd_qm1 with ⟨t, ht⟩
      have hqeq : q = m * t + 1 := by omega
      have hqmod : q % m = 1 := by
        rw [hqeq, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt hm_gt1
      left
      rw [← hm4p]
      exact hqmod
    · have hqplus : ZEq q (RPow d z (q + 1)) ROne := by
        have hmul := RMul_eq (d := d) hFzi (ZEq_refl q z)
        have hL : RMul d (RPow d z q) z = RPow d z (q + 1) := by
          rw [RPow_succ]
        have hR : RMul d zi z = ROne := by
          rw [RMul_comm]
          exact hzinv
        rw [hL, hR] at hmul
        exact hmul
      have hmdvd_qp1 : m ∣ q + 1 := minimal_order_dvd hzinv hmpos hmpow hmin (q + 1) hqplus
      rcases hmdvd_qp1 with ⟨t, ht⟩
      have htpos : 0 < t := by
        by_cases h0 : t = 0
        · rw [h0, Nat.mul_zero] at ht
          omega
        · omega
      have hqeq : q = m * (t - 1) + (m - 1) := by
        have htm : t = (t - 1) + 1 := by omega
        rw [htm] at ht
        have hmul : m * ((t - 1) + 1) = m * (t - 1) + m := by rw [Nat.mul_add, Nat.mul_one]
        rw [hmul] at ht
        omega
      right
      rw [← hm4p]
      rw [hqeq, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega : m - 1 < m)




-- ==== cube-kernel consequences of the prime-factor law ====
--
-- These results are conditional on a prime-factor law for `chebW p y`:
-- every prime divisor `q ≠ p` of `chebW p y` is `±1 mod 4p`.
-- They are designed to be appended inside the `ChebyshevWpPrimeLaw` namespace.

/-- Product of two residues `±1 mod m` is again `±1 mod m` (`m ≥ 2`). -/
theorem cube_mul_mod_residue_neg_one {m a b : Nat} (hm : 2 ≤ m)
    (ha : a % m = 1 ∨ a % m = m - 1)
    (hb : b % m = 1 ∨ b % m = m - 1) :
    (a * b) % m = 1 ∨ (a * b) % m = m - 1 := by
  rw [Nat.mul_mod]
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [ha, hb, Nat.one_mul]
    exact Or.inl (Nat.mod_eq_of_lt (by omega))
  · rw [ha, hb, Nat.one_mul]
    exact Or.inr (Nat.mod_eq_of_lt (by omega))
  · rw [ha, hb, Nat.mul_one]
    exact Or.inr (Nat.mod_eq_of_lt (by omega))
  · rw [ha, hb]
    left
    have hs : m = (m - 1) + 1 := by omega
    have hmul : m * (m - 1) = (m - 1) * (m - 1) + (m - 1) := by
      have h2 := congrArg (fun x => x * (m - 1)) hs
      rw [Nat.add_mul, Nat.one_mul] at h2
      exact h2
    have hcalc : (m - 1) * (m - 1) + m = m * (m - 1) + 1 := by
      rw [hmul]
      omega
    have h1 : ((m - 1) * (m - 1) + m) % m = (m - 1) * (m - 1) % m := by
      rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
    have h2 : (m * (m - 1) + 1) % m = 1 := by
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [← h1, hcalc, h2]

/-- If every prime factor of `n` is `±1 mod m` (`m ≥ 2`), then so is `n`. -/
theorem cube_prime_factors_mod {m n : Nat} (hm : 2 ≤ m) (hn : 0 < n)
    (h : ∀ q : Nat, IsPrime q → q ∣ n → q % m = 1 ∨ q % m = m - 1) :
    n % m = 1 ∨ n % m = m - 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      left
      exact Nat.mod_eq_of_lt (by omega)
    · have hn2 : 2 ≤ n := by omega
      rcases exists_prime_dvd hn2 with ⟨p, hp, hpd⟩
      have hp2 : 2 ≤ p := hp.1
      have hpgt1 : 1 < p := Nat.lt_of_succ_le hp2
      have hdecomp : n = p * (n / p) := (Nat.mul_div_cancel' hpd).symm
      have hrest_pos : 0 < n / p := by
        by_cases h0 : n / p = 0
        · rw [hdecomp, h0] at hn
          omega
        · exact Nat.pos_of_ne_zero h0
      have hrest_lt : n / p < n := by
        calc
          n / p = (n / p) * 1 := (Nat.mul_one (n / p)).symm
          _ < (n / p) * p := Nat.mul_lt_mul_of_pos_left hpgt1 hrest_pos
          _ = p * (n / p) := Nat.mul_comm (n / p) p
          _ = n := hdecomp.symm
      have hrest_prop : ∀ q : Nat, IsPrime q → q ∣ n / p → q % m = 1 ∨ q % m = m - 1 := by
        intro q hq hqd
        apply h q hq
        rw [hdecomp]
        rcases hqd with ⟨k, hk⟩
        refine ⟨p * k, ?_⟩
        rw [hk]
        exact Nat.mul_left_comm p q k
      have hrest := ih (n / p) hrest_lt hrest_pos hrest_prop
      have hpmod := h p hp hpd
      have hmulres : (p * (n / p)) % m = 1 ∨ (p * (n / p)) % m = m - 1 :=
        cube_mul_mod_residue_neg_one hm hpmod hrest
      rw [hdecomp]
      exact hmulres

/-- Integer squares are `0`, `1` or `4` modulo `8`. -/
theorem cube_sq_mod8_cases (u : Int) : u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 1 ∨ u ^ 2 % 8 = 4 := by
  have hsq : u ^ 2 = u * u := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hsq' : (u % 8) ^ 2 = (u % 8) * (u % 8) := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hmod : u ^ 2 % 8 = (u % 8) ^ 2 % 8 := by
    calc
      u ^ 2 % 8 = (u * u) % 8 := by rw [hsq]
      _ = (u % 8) * (u % 8) % 8 := Int.mul_emod u u 8
      _ = (u % 8) ^ 2 % 8 := by rw [hsq']
  have h0 : 0 ≤ u % 8 := Int.emod_nonneg u (by decide)
  have hlt : u % 8 < 8 := Int.emod_lt_of_pos u (by decide)
  have hcases : u % 8 = 0 ∨ u % 8 = 1 ∨ u % 8 = 2 ∨ u % 8 = 3 ∨
      u % 8 = 4 ∨ u % 8 = 5 ∨ u % 8 = 6 ∨ u % 8 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;> rw [hmod, h] <;> decide

/-- For odd `u`, `u * u ≡ 1 (mod 8)`. -/
theorem cube_odd_sq_mod8 (u : Int) (hu : u % 2 = 1) : (u * u) % 8 = 1 := by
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

/-- For odd `v`, `v ^ 3 ≡ v (mod 8)`. -/
theorem cube_cube_mod8_of_odd (v : Int) (hv : v % 2 = 1) : (v ^ 3) % 8 = v % 8 := by
  have hsq := cube_odd_sq_mod8 v hv
  have hv3 : v ^ 3 = (v * v) * v := by simp [Int.pow_succ, Int.pow_zero]
  rw [hv3]
  have h1 := Int.emod_add_mul_ediv (v * v) 8
  rw [hsq] at h1
  let q := (v * v) / 8
  have hvv : v * v = 8 * q + 1 := by omega
  have : (v * v) * v = 8 * (q * v) + v := by rw [hvv]; grind
  rw [this, Int.mul_add_emod_self_left]

/-- If `u ^ 2 * v ^ 3 ≡ r (mod 8)` with `r ∈ {1, 5}`, then `v ≡ r (mod 8)`. -/
theorem cube_v_mod8_of_prod {u v r : Int} (hr : r = 1 ∨ r = 5)
    (h : (u ^ 2 * v ^ 3) % 8 = r) : v % 8 = r := by
  have hvodd : v % 2 = 1 := by
    have h0 : 0 ≤ v % 2 := Int.emod_nonneg v (by decide)
    have hlt : v % 2 < 2 := Int.emod_lt_of_pos v (by decide)
    by_cases heven : v % 2 = 0
    · exfalso
      have hv2 : v = 2 * (v / 2) := by
        have hh := Int.emod_add_mul_ediv v 2
        rw [heven] at hh
        omega
      have hv3 : v ^ 3 = 8 * (v / 2) ^ 3 := by
        rw [hv2, Int.mul_pow]
        simp [Int.pow_succ]
      have hzero : (u ^ 2 * v ^ 3) % 8 = 0 := by
        rw [hv3]
        have hre : u ^ 2 * (8 * (v / 2) ^ 3) = 8 * (u ^ 2 * (v / 2) ^ 3) := by grind
        rw [hre]
        exact Int.mul_emod_right 8 _
      rw [h] at hzero
      rcases hr with rfl | rfl <;> omega
    · omega
  have hprod' : (u ^ 2 % 8 * (v % 8)) % 8 = r := by
    have h1 := h
    rw [Int.mul_emod, cube_cube_mod8_of_odd v hvodd] at h1
    exact h1
  have h0 : 0 ≤ v % 8 := Int.emod_nonneg v (by decide)
  have hlt : v % 8 < 8 := Int.emod_lt_of_pos v (by decide)
  rcases cube_sq_mod8_cases u with hu | hu | hu
  · rw [hu, Int.zero_mul, Int.zero_emod] at hprod'
    rcases hr with rfl | rfl <;> omega
  · rw [hu, Int.one_mul, Int.emod_eq_of_lt h0 hlt] at hprod'
    exact hprod'
  · rw [hu] at hprod'
    rcases hr with rfl | rfl <;> omega

/-- Integer form of `mod_8p_of_mod8_mod4p_odd`: if `n ≡ 1 (mod 8)` and
`n ≡ 1 (mod 4p)` with `p` odd, then `n ≡ 1 (mod 8p)`. -/
theorem mod_8p_int_of_mod8_mod4p_odd {p : Nat} (hp : p % 2 = 1) {n : Int}
    (h8 : n % 8 = 1) (h4p : n % (4 * p) = 1) : n % (8 * p) = 1 := by
  have hm8 : (0 : Int) < 8 * (p : Int) := by omega
  let r := n % (8 * (p : Int))
  have hrlt : r < 8 * (p : Int) := Int.emod_lt_of_pos n hm8
  have hr8 : r % 8 = 1 := by
    have hd : (8 : Int) ∣ 8 * (p : Int) := ⟨(p : Int), by grind⟩
    have h := Int.emod_emod_of_dvd n hd
    rw [h8] at h
    exact h
  have hr4p : r % (4 * (p : Int)) = 1 := by
    have hd : (4 * (p : Int)) ∣ 8 * (p : Int) := ⟨2, by grind⟩
    have h := Int.emod_emod_of_dvd n hd
    rw [h4p] at h
    exact h
  let t := r / (4 * (p : Int))
  have hdecomp : r = 4 * (p : Int) * t + 1 := by
    have h := Int.emod_add_mul_ediv r (4 * (p : Int))
    rw [hr4p] at h
    change 1 + 4 * (p : Int) * t = r at h
    omega
  have ht0 : 0 ≤ t := by
    have hr0 : 0 ≤ r := Int.emod_nonneg n (by omega)
    have h4p0 : (0 : Int) ≤ 4 * (p : Int) := by omega
    exact Int.ediv_nonneg hr0 h4p0
  have htlt : t < 2 := by
    have hlt : 4 * (p : Int) * t + 1 < 8 * (p : Int) := by
      rw [← hdecomp]
      exact hrlt
    have h2 : 8 * (p : Int) = 4 * (p : Int) * 2 := by grind
    rw [h2] at hlt
    have hlt3 : 4 * (p : Int) * t < 4 * (p : Int) * 2 := by omega
    exact Int.lt_of_mul_lt_mul_left hlt3 (by omega : (0 : Int) ≤ 4 * (p : Int))
  have ht : t = 0 ∨ t = 1 := by omega
  rcases ht with ht | ht
  · have hr1 : r = 1 := by rw [hdecomp, ht]; grind
    show n % (8 * (p : Int)) = 1
    exact hr1
  · have hr5 : r % 8 = 5 := by
      rw [hdecomp, ht]
      omega
    omega

/-- If every prime divisor of `v` is `±1 mod 4p`, then `v ≡ ±1 (mod 4p)`. -/
theorem int_mod4p_of_prime_factors {p : Nat} (hp : IsPrime p) {v : Int} (hv : 0 < v)
    (hfac : ∀ q : Nat, IsPrime q → (q : Int) ∣ v → q % (4 * p) = 1 ∨ q % (4 * p) = 4 * p - 1) :
    v % (4 * p) = 1 ∨ v % (4 * p) = 4 * p - 1 := by
  have hvcast : (v.toNat : Int) = v := Int.toNat_of_nonneg (by omega)
  have hfac_nat : ∀ q : Nat, IsPrime q → q ∣ v.toNat →
      q % (4 * p) = 1 ∨ q % (4 * p) = 4 * p - 1 := by
    intro q hq hqv
    apply hfac q hq
    have h1 : (q : Int) ∣ (v.toNat : Int) := Int.ofNat_dvd.mpr hqv
    rwa [hvcast] at h1
  have hm : 2 ≤ 4 * p := by have := hp.1; omega
  have hn : 0 < v.toNat := by omega
  have hres := cube_prime_factors_mod hm hn hfac_nat
  have h4 : ((4 * p : Nat) : Int) = 4 * (p : Int) := by rw [Int.natCast_mul]; rfl
  have h4m : ((4 * p - 1 : Nat) : Int) = 4 * (p : Int) - 1 := by
    have hle : (1 : Nat) ≤ 4 * p := by have := hp.1; omega
    rw [Int.natCast_sub hle, h4]
    rfl
  rcases hres with h | h
  · left
    have hm' : ((v.toNat % (4 * p) : Nat) : Int) = (1 : Int) := by rw [h]; rfl
    rw [Int.natCast_emod, hvcast, h4] at hm'
    exact hm'
  · right
    have hm' : ((v.toNat % (4 * p) : Nat) : Int) = ((4 * p - 1 : Nat) : Int) := by rw [h]
    rw [Int.natCast_emod, hvcast, h4, h4m] at hm'
    exact hm'

/-- Conditional cube kernel, prime-factor form:
if `W_p(y) = u² v³` and every prime divisor `q ≠ p` of `W_p(y)` is `±1 mod 4p`,
then every prime divisor of `v` is `±1 mod 4p`. -/
theorem chebW_cube_kernel_prime_law_of_factor_law {p : Nat} (hp : IsPrime p)
    (hpodd : p % 2 = 1) {y u v : Int} (hv : 0 < v) (hpy : ¬ (p : Int) ∣ y)
    (hprime : ∀ q : Nat, IsPrime q → q ≠ p → (q : Int) ∣ chebW p y →
      q % (4 * p) = 1 ∨ q % (4 * p) = 4 * p - 1)
    (heq : chebW p y = u ^ 2 * v ^ 3) :
    ∀ q : Nat, IsPrime q → (q : Int) ∣ v → q % (4 * p) = 1 ∨ q % (4 * p) = 4 * p - 1 := by
  -- `hv` is part of the public kernel statement; the divisor conclusion does not need it.
  have _ : 0 < v := hv
  intro q hq hqv
  have hqv2 : (q : Int) ∣ v ^ 2 := by
    have h : v ^ 2 = v * v := by rw [Int.pow_succ, Int.pow_one]
    rw [h]
    exact Int.dvd_mul_of_dvd_left hqv
  have hqv3 : (q : Int) ∣ v ^ 3 := by
    have h : v ^ 3 = v ^ 2 * v := by rw [Int.pow_succ]
    rw [h]
    exact Int.dvd_mul_of_dvd_left hqv2
  have hqu2v3 : (q : Int) ∣ u ^ 2 * v ^ 3 := Int.dvd_mul_of_dvd_right hqv3
  have hqW : (q : Int) ∣ chebW p y := by rw [heq]; exact hqu2v3
  have hqp : q ≠ p := by
    intro hqp
    rw [hqp] at hqW
    exact hpy ((chebW_p_dvd_iff hp hpodd y).mp hqW)
  exact hprime q hq hqp hqW

/-- Conditional cube kernel in the `p ≡ ±1 (mod 8)` branch:
`v ≡ 1 (mod 8)`, `v ≡ 1 (mod 8p)`, and `v = 1` or `v ≥ 8p + 1`. -/
theorem chebW_cube_kernel_mod8p_of_mod8_17_of_factor_law {p : Nat} (hp : IsPrime p)
    (hpodd : p % 2 = 1) (hp8 : p % 8 = 1 ∨ p % 8 = 7) {y u v : Int}
    (hv : 0 < v) (hpy : ¬ (p : Int) ∣ y)
    (hprime : ∀ q : Nat, IsPrime q → q ≠ p → (q : Int) ∣ chebW p y →
      q % (4 * p) = 1 ∨ q % (4 * p) = 4 * p - 1)
    (heq : chebW p y = u ^ 2 * v ^ 3) :
    v % 8 = 1 ∧ v % (8 * p) = 1 ∧ (v = 1 ∨ 8 * p + 1 ≤ v) := by
  have hW8 : chebW p y % 8 = 1 := chebW_mod8_of_mod8_17 hp hp8 y
  have hprod : (u ^ 2 * v ^ 3) % 8 = 1 := by rw [← heq]; exact hW8
  have hv8 : v % 8 = 1 := cube_v_mod8_of_prod (Or.inl rfl) hprod
  have hfac := chebW_cube_kernel_prime_law_of_factor_law hp hpodd hv hpy hprime heq
  have h4p_cases := int_mod4p_of_prime_factors hp hv hfac
  have h4p : v % (4 * p) = 1 := by
    rcases h4p_cases with h | h
    · exact h
    · exfalso
      have hv4 : v % 4 = 1 := by
        have hd : (4 : Int) ∣ 8 := ⟨2, by grind⟩
        have hh := Int.emod_emod_of_dvd v hd
        rw [hv8] at hh
        omega
      have hd : (4 : Int) ∣ 4 * (p : Int) := ⟨(p : Int), by grind⟩
      have hh := Int.emod_emod_of_dvd v hd
      rw [h] at hh
      have h3 : (4 * (p : Int) - 1) % 4 = 3 := by omega
      omega
  have hv8p : v % (8 * p) = 1 := mod_8p_int_of_mod8_mod4p_odd hpodd hv8 h4p
  let t := v / (8 * (p : Int))
  have hv_eq : v = 8 * (p : Int) * t + 1 := by
    have hh := Int.emod_add_mul_ediv v (8 * (p : Int))
    rw [hv8p] at hh
    change 1 + 8 * (p : Int) * t = v at hh
    omega
  refine ⟨hv8, hv8p, ?_⟩
  by_cases ht : t = 0
  · left
    rw [hv_eq, ht]
    simp
  · right
    have ht1 : (1 : Int) ≤ t := by
      have ht0 : 0 ≤ t := Int.ediv_nonneg (by omega : (0 : Int) ≤ v)
        (by omega : (0 : Int) ≤ 8 * (p : Int))
      omega
    have hmul : 8 * (p : Int) ≤ 8 * (p : Int) * t := by
      have h1 : 8 * (p : Int) * 1 ≤ 8 * (p : Int) * t :=
        Int.mul_le_mul_of_nonneg_left ht1 (by omega : (0 : Int) ≤ 8 * (p : Int))
      simpa using h1
    omega

/-- Conditional cube kernel in the `p ≡ 3, 5 (mod 8)` even-`y` branch:
`v ≡ 5 (mod 8)` and `v ≥ 4p - 1`. -/
theorem chebW_even_cube_kernel_lower_bound_of_mod8_35_of_factor_law {p : Nat} (hp : IsPrime p)
    (hpodd : p % 2 = 1) (hp8 : p % 8 = 3 ∨ p % 8 = 5) {y u v : Int} (hy : y % 2 = 0)
    (hv : 0 < v) (hpy : ¬ (p : Int) ∣ y)
    (hprime : ∀ q : Nat, IsPrime q → q ≠ p → (q : Int) ∣ chebW p y →
      q % (4 * p) = 1 ∨ q % (4 * p) = 4 * p - 1)
    (heq : chebW p y = u ^ 2 * v ^ 3) :
    v % 8 = 5 ∧ 4 * (p : Int) - 1 ≤ v := by
  have hW8 : chebW p y % 8 = 5 := chebW_even_mod8_of_mod8_35 hp hp8 hy
  have hprod : (u ^ 2 * v ^ 3) % 8 = 5 := by rw [← heq]; exact hW8
  have hv8 : v % 8 = 5 := cube_v_mod8_of_prod (Or.inr rfl) hprod
  have hfac := chebW_cube_kernel_prime_law_of_factor_law hp hpodd hv hpy hprime heq
  have h4p_cases := int_mod4p_of_prime_factors hp hv hfac
  have h4p : v % (4 * p) = 1 := by
    rcases h4p_cases with h | h
    · exact h
    · exfalso
      have hv4 : v % 4 = 1 := by
        have hd : (4 : Int) ∣ 8 := ⟨2, by grind⟩
        have hh := Int.emod_emod_of_dvd v hd
        rw [hv8] at hh
        omega
      have hd : (4 : Int) ∣ 4 * (p : Int) := ⟨(p : Int), by grind⟩
      have hh := Int.emod_emod_of_dvd v hd
      rw [h] at hh
      have h3 : (4 * (p : Int) - 1) % 4 = 3 := by omega
      omega
  let t := v / (4 * (p : Int))
  have hv_eq : v = 4 * (p : Int) * t + 1 := by
    have hh := Int.emod_add_mul_ediv v (4 * (p : Int))
    rw [h4p] at hh
    change 1 + 4 * (p : Int) * t = v at hh
    omega
  have htne : t ≠ 0 := by
    intro ht
    have hv1 : v = 1 := by rw [hv_eq, ht]; simp
    rw [hv1] at hv8
    omega
  have ht1 : (1 : Int) ≤ t := by
    have ht0 : 0 ≤ t := Int.ediv_nonneg (by omega : (0 : Int) ≤ v)
      (by omega : (0 : Int) ≤ 4 * (p : Int))
    omega
  have hmul : 4 * (p : Int) ≤ 4 * (p : Int) * t := by
    have h1 : 4 * (p : Int) * 1 ≤ 4 * (p : Int) * t :=
      Int.mul_le_mul_of_nonneg_left ht1 (by omega : (0 : Int) ≤ 4 * (p : Int))
    simpa using h1
  refine ⟨hv8, ?_⟩
  omega

-- ==== unconditional cube-kernel consequences (using the proved prime-factor law) ====

/-- Cube-kernel prime-factor law: if `chebW p y = u² v³` with `v > 0` and `p ∤ y`,
then every prime divisor of `v` is `±1 (mod 4p)`. -/
theorem chebW_cube_kernel_prime_law {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1)
    {y u v : Int} (hv : 0 < v) (hpy : ¬ (p : Int) ∣ y)
    (heq : chebW p y = u ^ 2 * v ^ 3) :
    ∀ q : Nat, IsPrime q → (q : Int) ∣ v →
      q % (4 * p) = 1 ∨ q % (4 * p) = 4 * p - 1 :=
  chebW_cube_kernel_prime_law_of_factor_law hp hpodd hv hpy
    (fun q hq hqp hqW => chebW_prime_factor_mod4p (q := q) hp hpodd hq hqp hqW) heq

/-- In the `p ≡ 1, 7 (mod 8)` branch, `v ≡ 1 (mod 8p)`, so `v = 1` or `v ≥ 8p + 1`. -/
theorem chebW_cube_kernel_mod8p_of_mod8_17 {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1)
    (hp8 : p % 8 = 1 ∨ p % 8 = 7) {y u v : Int} (hv : 0 < v) (hpy : ¬ (p : Int) ∣ y)
    (heq : chebW p y = u ^ 2 * v ^ 3) :
    v % 8 = 1 ∧ v % (8 * p) = 1 ∧ (v = 1 ∨ 8 * p + 1 ≤ v) :=
  chebW_cube_kernel_mod8p_of_mod8_17_of_factor_law hp hpodd hp8 hv hpy
    (fun q hq hqp hqW => chebW_prime_factor_mod4p (q := q) hp hpodd hq hqp hqW) heq

/-- In the `p ≡ 3, 5 (mod 8)` even-`y` branch, `v ≡ 5 (mod 8)` and `v ≥ 4p - 1`. -/
theorem chebW_even_cube_kernel_lower_bound_of_mod8_35 {p : Nat} (hp : IsPrime p)
    (hpodd : p % 2 = 1) (hp8 : p % 8 = 3 ∨ p % 8 = 5) {y u v : Int} (hy : y % 2 = 0)
    (hv : 0 < v) (hpy : ¬ (p : Int) ∣ y) (heq : chebW p y = u ^ 2 * v ^ 3) :
    v % 8 = 5 ∧ 4 * (p : Int) - 1 ≤ v :=
  chebW_even_cube_kernel_lower_bound_of_mod8_35_of_factor_law hp hpodd hp8 hy hv hpy
    (fun q hq hqp hqW => chebW_prime_factor_mod4p (q := q) hp hpodd hq hqp hqW) heq

-- The 14 main theorems of Entry 061, self-reporting their axiom footprint.
#print axioms chebW_mod8_of_mod8_17
#print axioms chebW_even_mod8_of_mod8_35
#print axioms chebW_even_not_square_of_mod8_35
#print axioms chebW_mod_p
#print axioms chebW_p_dvd_iff
#print axioms chebW_exact_vp_one
#print axioms chebW_gcd_y
#print axioms chebW_not_square_of_p_dvd
#print axioms chebW_not_cube_of_p_dvd
#print axioms chebW_not_powerful_of_p_dvd
#print axioms chebW_prime_factor_mod4p
#print axioms chebW_cube_kernel_prime_law
#print axioms chebW_cube_kernel_mod8p_of_mod8_17
#print axioms chebW_even_cube_kernel_lower_bound_of_mod8_35



-- ===== Entry 068: Chebyshev-Frobenius rigidity and non-Wieferich Pell orbits =====

/-- Second-kind Chebyshev polynomial `U_n`, with `U_0 = 1`, `U_1 = 2 * x`. -/
def chebU (n : Nat) (x : Int) : Int := chebV (n + 1) x

theorem chebU_zero (x : Int) : chebU 0 x = 1 := by rfl

theorem chebU_one (x : Int) : chebU 1 x = 2 * x := by
  simp [chebU, chebV]

theorem chebU_succ (n : Nat) (x : Int) :
    chebU (n + 2) x = 2 * x * chebU (n + 1) x - chebU n x := by
  simp [chebU, chebV]

theorem chebT_succ_eq_U (n : Nat) (x : Int) :
    chebT (n + 1) x = chebU (n + 1) x - x * chebU n x := by
  have hsucc : RPow (x ^ 2 - 1) (x, 1) (n + 2) =
      RMul (x ^ 2 - 1) (RPow (x ^ 2 - 1) (x, 1) (n + 1)) (x, 1) := rfl
  rw [rpow_eq_cheb, rpow_eq_cheb] at hsucc
  have hb := congrArg (fun z : Int × Int => z.2) hsucc
  simp only [RMul] at hb
  have hU2 : chebV (n + 2) x = chebU (n + 1) x := rfl
  have hU1 : chebV (n + 1) x = chebU n x := rfl
  rw [hU2, hU1] at hb
  grind

theorem two_mul_x_chebU (n : Nat) (hn : 1 <= n) (x : Int) :
    2 * x * chebU n x = chebU (n + 1) x + chebU (n - 1) x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  cases k with
  | zero => simp [chebU, chebV]
  | succ k =>
      change 2 * x * chebU (k + 2) x = chebU (k + 3) x + chebU (k + 1) x
      have h := chebU_succ (k + 1) x
      rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at h
      omega

def chebShiftDelta (n : Nat) (x p k : Int) : Int :=
  chebT n (x + p * k) - (chebT n x + p * k * (n : Int) * chebU (n - 1) x)

/-- Two-step recurrence for the first-order Taylor defect, in a subtraction-free
    indexing (`m = r + 2`). -/
theorem chebShiftDelta_step (r : Nat) (x p k : Int) :
    chebShiftDelta (r + 4) x p k =
      2 * (x + p * k) * chebShiftDelta (r + 3) x p k - chebShiftDelta (r + 2) x p k +
        p * p * (2 * k * k * ((r + 3 : Nat) : Int) * chebU (r + 2) x) := by
  have e2 : chebShiftDelta (r + 4) x p k =
      chebT (r + 4) (x + p * k) - (chebT (r + 4) x +
        p * k * ((r + 4 : Nat) : Int) * chebU (r + 3) x) := by
    unfold chebShiftDelta
    rw [show r + 4 - 1 = r + 3 by omega]
  have e1 : chebShiftDelta (r + 3) x p k =
      chebT (r + 3) (x + p * k) - (chebT (r + 3) x +
        p * k * ((r + 3 : Nat) : Int) * chebU (r + 2) x) := by
    unfold chebShiftDelta
    rw [show r + 3 - 1 = r + 2 by omega]
  have e0 : chebShiftDelta (r + 2) x p k =
      chebT (r + 2) (x + p * k) - (chebT (r + 2) x +
        p * k * ((r + 2 : Nat) : Int) * chebU (r + 1) x) := by
    unfold chebShiftDelta
    rw [show r + 2 - 1 = r + 1 by omega]
  have hrec : chebT (r + 4) (x + p * k) =
      2 * (x + p * k) * chebT (r + 3) (x + p * k) - chebT (r + 2) (x + p * k) := rfl
  have hrecx : chebT (r + 4) x = 2 * x * chebT (r + 3) x - chebT (r + 2) x := rfl
  have hT1 : chebT (r + 3) x = chebU (r + 3) x - x * chebU (r + 2) x :=
    chebT_succ_eq_U (r + 2) x
  have hU : 2 * x * chebU (r + 2) x = chebU (r + 3) x + chebU (r + 1) x := by
    have h := two_mul_x_chebU (r + 2) (by omega) x
    rw [show r + 2 - 1 = r + 1 by omega] at h
    exact h
  have hUm : 2 * x * (((r + 2 : Nat) : Int) * chebU (r + 2) x) =
      ((r + 2 : Nat) : Int) * chebU (r + 3) x + ((r + 2 : Nat) : Int) * chebU (r + 1) x := by
    calc
      2 * x * (((r + 2 : Nat) : Int) * chebU (r + 2) x) =
          ((r + 2 : Nat) : Int) * (2 * x * chebU (r + 2) x) := by grind
      _ = ((r + 2 : Nat) : Int) * (chebU (r + 3) x + chebU (r + 1) x) := by rw [hU]
      _ = ((r + 2 : Nat) : Int) * chebU (r + 3) x +
          ((r + 2 : Nat) : Int) * chebU (r + 1) x := by grind
  have c0 : ((r + 2 : Nat) : Int) = (r : Int) + 2 := by push_cast; rfl
  rw [c0] at hUm
  have c1 : ((r + 3 : Nat) : Int) = (r : Int) + 3 := by push_cast; rfl
  have c2 : ((r + 4 : Nat) : Int) = (r : Int) + 4 := by push_cast; rfl
  have hA : chebT (r + 3) (x + p * k) =
      chebShiftDelta (r + 3) x p k +
        (chebT (r + 3) x + p * k * ((r + 3 : Nat) : Int) * chebU (r + 2) x) := by
    rw [e1]; omega
  have hB : chebT (r + 2) (x + p * k) =
      chebShiftDelta (r + 2) x p k +
        (chebT (r + 2) x + p * k * ((r + 2 : Nat) : Int) * chebU (r + 1) x) := by
    rw [e0]; omega
  have hUN : 2 * x * (p * k) * chebU (r + 2) x =
      (p * k) * chebU (r + 3) x + (p * k) * chebU (r + 1) x := by
    calc
      2 * x * (p * k) * chebU (r + 2) x = (p * k) * (2 * x * chebU (r + 2) x) := by grind
      _ = (p * k) * (chebU (r + 3) x + chebU (r + 1) x) := by rw [hU]
      _ = (p * k) * chebU (r + 3) x + (p * k) * chebU (r + 1) x := by rw [Int.mul_add]
  have hUwN : 2 * x * (p * k) * (((r : Int) + 2) * chebU (r + 2) x) =
      (p * k) * (((r : Int) + 2) * chebU (r + 3) x) +
        (p * k) * (((r : Int) + 2) * chebU (r + 1) x) := by
    calc
      2 * x * (p * k) * (((r : Int) + 2) * chebU (r + 2) x) =
          (p * k) * (2 * x * (((r : Int) + 2) * chebU (r + 2) x)) := by grind
      _ = (p * k) * (((r : Int) + 2) * chebU (r + 3) x +
          ((r : Int) + 2) * chebU (r + 1) x) := by rw [hUm]
      _ = (p * k) * (((r : Int) + 2) * chebU (r + 3) x) +
          (p * k) * (((r : Int) + 2) * chebU (r + 1) x) := by rw [Int.mul_add]
  rw [e2, e1, e0, hrec, hrecx, hT1, hA, hB, hT1, c0, c1, c2]
  rw [show (r : Int) + 3 = ((r : Int) + 2) + 1 by omega,
    show (r : Int) + 4 = ((r : Int) + 2) + 2 by omega]
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one] at *
  omega



























/-- `p^2` divides the first-order Taylor defect of `T_n` at `x` in direction `p k`. -/
theorem chebShiftDelta_dvd (n : Nat) (hn : 1 <= n) (x p k : Int) :
    (p * p) ∣ chebShiftDelta n x p k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1
      refine ⟨0, ?_⟩
      simp [chebShiftDelta, chebT, chebU, chebV]
    by_cases h2 : n = 2
    · subst h2
      refine ⟨2 * k * k, ?_⟩
      simp [chebShiftDelta, chebT, chebU, chebV]
      grind
    by_cases h3 : n = 3
    · subst h3
      refine ⟨12 * x * k * k + 4 * p * k ^ 3, ?_⟩
      simp [chebShiftDelta, chebT, chebU, chebV, Int.pow_succ]
      grind
    have hn4 : 4 <= n := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have h3d := ih (m + 3) (by omega) (by omega)
    have h2d := ih (m + 2) (by omega) (by omega)
    rcases h3d with ⟨a, ha⟩
    rcases h2d with ⟨b, hb⟩
    refine ⟨2 * (x + p * k) * a - b +
      2 * k * k * ((m + 3 : Nat) : Int) * chebU (m + 2) x, ?_⟩
    rw [chebShiftDelta_step m x p k, ha, hb]
    grind

/-- Main theorem 1: `T_p(x + p k) = T_p(x)` modulo `p^2`. -/
theorem chebT_shift_mod_sq (p : Nat) (hp : 1 <= p) (x k : Int) :
    (chebT p (x + (p : Int) * k) - chebT p x) % ((p : Int) * (p : Int)) = 0 := by
  have hd := chebShiftDelta_dvd p hp x (p : Int) k
  have hlin : ((p : Int) * (p : Int)) ∣
      (p : Int) * k * (p : Int) * chebU (p - 1) x := by
    refine ⟨k * chebU (p - 1) x, ?_⟩
    grind
  have hsum := Int.dvd_add hd hlin
  have heq : chebShiftDelta p x (p : Int) k +
      (p : Int) * k * (p : Int) * chebU (p - 1) x =
      chebT p (x + (p : Int) * k) - chebT p x := by
    unfold chebShiftDelta
    rw [Int.mul_assoc, Int.mul_assoc]
    grind
  rw [heq] at hsum
  exact Int.emod_eq_zero_of_dvd hsum

/-- Main theorem 2: for an odd prime `p`, `T_p(x) = x` modulo `p`. -/
theorem chebT_mod_prime (p : Nat) (hp : IsPrime p) (hpodd : p % 2 = 1) (x : Int) :
    chebT p x % (p : Int) = x % (p : Int) := by
  have h := chebT_mod_p hp hpodd x
  rw [h]
  exact int_pow_prime_mod hp x

/-- Chebyshev `T_{n+1} = x T_n + (x^2 - 1) V_n`. -/
theorem chebT_succ_eq_mul_add (n : Nat) (x : Int) :
    chebT (n + 1) x = x * chebT n x + (x ^ 2 - 1) * chebV n x := by
  have h := RPow_succ (x ^ 2 - 1) (x, 1) n
  rw [rpow_eq_cheb, rpow_eq_cheb] at h
  have h1 := congrArg (fun z : Int × Int => z.1) h
  simp only [RMul] at h1
  grind

/-- Chebyshev `V_{n+1} = T_n + x V_n`. -/
theorem chebV_succ_eq (n : Nat) (x : Int) :
    chebV (n + 1) x = chebT n x + x * chebV n x := by
  have h := RPow_succ (x ^ 2 - 1) (x, 1) n
  rw [rpow_eq_cheb, rpow_eq_cheb] at h
  have h2 := congrArg (fun z : Int × Int => z.2) h
  simp only [RMul] at h2
  grind

/-- A Pell unit of discriminant `D`, i.e. a solution of `x^2 - D y^2 = 1`. -/
structure PellUnit (D : Int) where
  x : Int
  y : Int
  norm : x * x - D * y * y = 1

namespace PellUnit

def one (D : Int) : PellUnit D := ⟨1, 0, by simp⟩

def mul {D : Int} (U V : PellUnit D) : PellUnit D :=
  ⟨U.x * V.x + D * U.y * V.y, U.x * V.y + U.y * V.x, by
    have hu := U.norm
    have hv := V.norm
    grind⟩

def pow {D : Int} (U : PellUnit D) : Nat → PellUnit D
  | 0 => one D
  | n + 1 => mul (pow U n) U

theorem pow_zero {D : Int} (U : PellUnit D) : pow U 0 = one D := rfl

theorem pow_succ {D : Int} (U : PellUnit D) (n : Nat) :
    pow U (n + 1) = mul (pow U n) U := rfl

theorem pow_coords {D : Int} (U : PellUnit D) : ∀ n : Nat,
    (pow U n).x = (RPow D (U.x, U.y) n).1 ∧
    (pow U n).y = (RPow D (U.x, U.y) n).2
  | 0 => by simp [pow, one, RPow, ROne]
  | n + 1 => by
      have h := pow_coords U n
      have hsucc := pow_succ (D := D) U n
      rw [hsucc, RPow_succ]
      change (mul (pow U n) U).x = (RMul D (RPow D (U.x, U.y) n) (U.x, U.y)).1 ∧
        (mul (pow U n) U).y = (RMul D (RPow D (U.x, U.y) n) (U.x, U.y)).2
      constructor
      · simp only [mul, RMul]
        rw [h.1, h.2]
        grind
      · simp only [mul, RMul]
        rw [h.1, h.2]

theorem pow_x_eq_chebT {D : Int} (U : PellUnit D) : ∀ n : Nat,
    (pow U n).x = chebT n U.x ∧ (pow U n).y = U.y * chebV n U.x
  | 0 => by simp [pow, one, chebT, chebV]
  | 1 => by simp [pow, one, mul, chebT, chebV]
  | n + 2 => by
      have h1 := pow_x_eq_chebT U (n + 1)
      have h0 := pow_x_eq_chebT U n
      have hsucc : pow U (n + 2) = mul (pow U (n + 1)) U := rfl
      rw [hsucc]
      constructor
      · have hnorm := U.norm
        have hT := chebT_succ_eq_mul_add (n + 1) U.x
        have hV := chebV_succ_eq (n + 1) U.x
        have hT2 : chebT (n + 2) U.x = U.x * chebT (n + 1) U.x +
            (U.x ^ 2 - 1) * chebV (n + 1) U.x := by
          simpa [Nat.add_assoc] using hT
        simp only [mul]
        rw [h1.1, h1.2, hT2]
        have : D * (U.y * chebV (n + 1) U.x) * U.y =
            (U.x ^ 2 - 1) * chebV (n + 1) U.x := by
          have h : D * U.y * U.y = U.x ^ 2 - 1 := by grind
          grind
        rw [this]
        grind
      · have hV := chebV_succ_eq (n + 1) U.x
        have hT := chebT_succ_eq_U n U.x
        simp only [mul]
        rw [h1.1, h1.2, hV]
        grind

end PellUnit



/-- If `p^2 ∣ x^2 - 1` for an odd prime `p`, then `p^2 ∣ x - 1` or `p^2 ∣ x + 1`. -/
theorem sq_one_mod_p2 {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) (x : Int)
    (h : ((p : Int) ^ 2) ∣ (x ^ 2 - 1)) :
    ((p : Int) ^ 2) ∣ (x - 1) ∨ ((p : Int) ^ 2) ∣ (x + 1) := by
  have hp2 : 2 <= p := hp.1
  have hp_pos : (0 : Int) < (p : Int) := by omega
  have hp_ne : (p : Int) ≠ 0 := by omega
  have hp_not_dvd2 : ¬ ((p : Int) ∣ (2 : Int)) := by
    intro hd
    have hnat : p ∣ 2 := Int.ofNat_dvd_left.mp hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hnat
    have : p = 2 := by omega
    omega
  have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by grind
  rw [hfac] at h
  have hp_dvd : ((p : Int)) ∣ (x - 1) * (x + 1) := by
    rcases h with ⟨q, hq⟩
    refine ⟨(p : Int) * q, ?_⟩
    rw [hq]
    grind
  rcases prime_dvd_mul_int hp hp_dvd with hd | hd
  · left
    rcases hd with ⟨t, ht⟩
    have hprod : ((p : Int) ^ 2) ∣ (p : Int) * (t * ((p : Int) * t + 2)) := by
      have heq : (x - 1) * (x + 1) = (p : Int) * (t * ((p : Int) * t + 2)) := by
        rw [show x - 1 = (p : Int) * t from ht]
        grind
      rw [heq] at h
      exact h
    have h1 : ((p : Int)) ∣ t * ((p : Int) * t + 2) := by
      rcases hprod with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hq' : (p : Int) * (t * ((p : Int) * t + 2)) =
          (p : Int) * ((p : Int) * q) := by
        rw [hq]
        grind
      exact Int.eq_of_mul_eq_mul_left hp_ne hq'
    have hnot : ¬ ((p : Int)) ∣ ((p : Int) * t + 2) := by
      intro hplus
      have hpt : ((p : Int)) ∣ (p : Int) * t := ⟨t, rfl⟩
      have h2 := Int.dvd_sub hplus hpt
      have heq : ((p : Int) * t + 2) - (p : Int) * t = 2 := by grind
      rw [heq] at h2
      exact hp_not_dvd2 h2
    have hp_dvd_t : ((p : Int)) ∣ t := by
      rcases prime_dvd_mul_int hp h1 with ht' | hplus
      · exact ht'
      · exact absurd hplus hnot
    rcases hp_dvd_t with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    rw [show x - 1 = (p : Int) * t from ht, hs]
    grind
  · right
    rcases hd with ⟨t, ht⟩
    have hprod : ((p : Int) ^ 2) ∣ (p : Int) * (t * ((p : Int) * t - 2)) := by
      have heq : (x - 1) * (x + 1) = (p : Int) * (t * ((p : Int) * t - 2)) := by
        rw [show x + 1 = (p : Int) * t from ht]
        grind
      rw [heq] at h
      exact h
    have h1 : ((p : Int)) ∣ t * ((p : Int) * t - 2) := by
      rcases hprod with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hq' : (p : Int) * (t * ((p : Int) * t - 2)) =
          (p : Int) * ((p : Int) * q) := by
        rw [hq]
        grind
      exact Int.eq_of_mul_eq_mul_left hp_ne hq'
    have hnot : ¬ ((p : Int)) ∣ ((p : Int) * t - 2) := by
      intro hplus
      have hpt : ((p : Int)) ∣ (p : Int) * t := ⟨t, rfl⟩
      have h2 := Int.dvd_sub hpt hplus
      have heq : (p : Int) * t - ((p : Int) * t - 2) = 2 := by grind
      rw [heq] at h2
      exact hp_not_dvd2 h2
    have hp_dvd_t : ((p : Int)) ∣ t := by
      rcases prime_dvd_mul_int hp h1 with ht' | hplus
      · exact ht'
      · exact absurd hplus hnot
    rcases hp_dvd_t with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    rw [show x + 1 = (p : Int) * t from ht, hs]
    grind


theorem odd_prime_not_dvd_two {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) :
    ¬ ((p : Int) ∣ (2 : Int)) := by
  intro hd
  have hnat : p ∣ 2 := Int.ofNat_dvd_left.mp hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hnat
  have hp2 : 2 <= p := hp.1
  have : p = 2 := by omega
  omega

/-- If `p` is an odd prime, `p ∤ x`, and `p^2 ∤ T_p(x) - x`, then neither the
`(p-1)`-th nor the `(p+1)`-th power of a Pell unit `(x, y)` can have `y`-coordinate
divisible by `p^2`. -/
theorem pell_non_wieferich_of_chebT_mod_sq {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1)
    {D : Int} (U : PellUnit D) (hpx : ¬ ((p : Int) ∣ U.x))
    (hnd : ¬ (((p : Int) ^ 2) ∣ (chebT p U.x - U.x))) :
    ¬ (((p : Int) ^ 2) ∣ (PellUnit.pow U (p - 1)).y) ∧
    ¬ (((p : Int) ^ 2) ∣ (PellUnit.pow U (p + 1)).y) := by
  have hp2 : 2 <= p := hp.1
  have htwo := odd_prime_not_dvd_two hp hpodd
  have hneg : ¬ (((p : Int) ^ 2) ∣ (chebT p U.x + U.x)) := by
    intro hplus
    have hTmod := chebT_mod_prime p hp hpodd U.x
    have hsub : ((p : Int)) ∣ (chebT p U.x - U.x) := by
      apply Int.dvd_of_emod_eq_zero
      rw [Int.sub_emod, hTmod, Int.sub_self]
      simp
    have hplusdvd : ((p : Int)) ∣ (chebT p U.x + U.x) := by
      rcases hplus with ⟨q, hq⟩
      refine ⟨(p : Int) * q, ?_⟩
      rw [hq]
      grind
    have h2x := Int.dvd_sub hplusdvd hsub
    have heq : (chebT p U.x + U.x) - (chebT p U.x - U.x) = 2 * U.x := by grind
    rw [heq] at h2x
    rcases prime_dvd_mul_int hp h2x with htwo' | hxu
    · exact htwo htwo'
    · exact hpx hxu
  have hroot : ∀ (V : PellUnit D), (((p : Int) ^ 2) ∣ V.y) →
      (((p : Int) ^ 2) ∣ (V.x - 1)) ∨ (((p : Int) ^ 2) ∣ (V.x + 1)) := by
    intro V hVy
    have hVx2 : (((p : Int) ^ 2) ∣ (V.x ^ 2 - 1)) := by
      rcases hVy with ⟨q, hq⟩
      have hn := V.norm
      rw [hq] at hn
      refine ⟨D * ((p : Int) ^ 2) * q * q, ?_⟩
      grind
    exact sq_one_mod_p2 hp hpodd V.x hVx2
  have hmain : ∀ (V : PellUnit D), (((p : Int) ^ 2) ∣ V.y) →
      (((p : Int) ^ 2) ∣ (chebT p U.x - V.x * U.x)) →
      (((p : Int) ^ 2) ∣ (chebT p U.x - U.x)) ∨
      (((p : Int) ^ 2) ∣ (chebT p U.x + U.x)) := by
    intro V hVy hrel
    rcases hroot V hVy with h1 | h1
    · left
      have hx1 : (((p : Int) ^ 2) ∣ (V.x * U.x - U.x)) := by
        rcases h1 with ⟨s, hs⟩
        refine ⟨s * U.x, ?_⟩
        rw [show V.x * U.x - U.x = (V.x - 1) * U.x by grind, hs]
        grind
      have hsum := Int.dvd_add hrel hx1
      have heq : (chebT p U.x - V.x * U.x) + (V.x * U.x - U.x) =
          chebT p U.x - U.x := by grind
      rw [heq] at hsum
      exact hsum
    · right
      have hx1 : (((p : Int) ^ 2) ∣ (V.x * U.x + U.x)) := by
        rcases h1 with ⟨s, hs⟩
        refine ⟨s * U.x, ?_⟩
        rw [show V.x * U.x + U.x = (V.x + 1) * U.x by grind, hs]
        grind
      have hsum := Int.dvd_add hrel hx1
      have heq : (chebT p U.x - V.x * U.x) + (V.x * U.x + U.x) =
          chebT p U.x + U.x := by grind
      rw [heq] at hsum
      exact hsum
  constructor
  · intro hlow
    let V : PellUnit D := PellUnit.pow U (p - 1)
    have hpow : PellUnit.pow U p = PellUnit.mul V U := by
      have hpdecomp : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 <= p)).symm
      rw [hpdecomp]
      rfl
    have hVx : (PellUnit.pow U p).x = V.x * U.x + D * V.y * U.y := by
      rw [hpow]
      rfl
    have hrel : (((p : Int) ^ 2) ∣ (chebT p U.x - V.x * U.x)) := by
      have hT : chebT p U.x = (PellUnit.pow U p).x :=
        (PellUnit.pow_x_eq_chebT U p).1.symm
      have hTeq : chebT p U.x = V.x * U.x + D * V.y * U.y := by
        rw [hT, hVx]
      rw [hTeq]
      have hVy : (((p : Int) ^ 2) ∣ V.y) := hlow
      rcases hVy with ⟨q, hq⟩
      refine ⟨D * q * U.y, ?_⟩
      rw [hq]
      grind
    rcases hmain V hlow hrel with hcase | hcase
    · exact hnd hcase
    · exact hneg hcase
  · intro hhigh
    let V : PellUnit D := PellUnit.pow U (p + 1)
    let H : PellUnit D := PellUnit.pow U p
    have hVdef : V = PellUnit.mul H U := rfl
    have hVx : V.x = H.x * U.x + D * H.y * U.y := by
      rw [hVdef]
      rfl
    have hVy : V.y = H.x * U.y + H.y * U.x := by
      rw [hVdef]
      rfl
    have hrel : (((p : Int) ^ 2) ∣ (chebT p U.x - V.x * U.x)) := by
      have hT : H.x = chebT p U.x := (PellUnit.pow_x_eq_chebT U p).1
      rw [hT] at hVx hVy
      have heq : chebT p U.x - V.x * U.x = -(D * U.y) * V.y := by
        have hUnorm := U.norm
        rw [hVx, show V.y = chebT p U.x * U.y + H.y * U.x from hVy]
        grind
      rw [heq]
      have hVy' : (((p : Int) ^ 2) ∣ V.y) := hhigh
      rcases hVy' with ⟨q, hq⟩
      refine ⟨-(D * U.y) * q, ?_⟩
      rw [hq]
      grind
    rcases hmain V hhigh hrel with hcase | hcase
    · exact hnd hcase
    · exact hneg hcase

def foldEval (x : Int) : Int → List Int → Int
  | acc, [] => acc
  | acc, c :: cs => foldEval x (acc * x + c) cs

def polyEval (c : List Int) (x : Int) : Int := foldEval x 0 c

theorem foldEval_zero_append (x acc : Int) (c : List Int) :
    foldEval x acc c = acc * x ^ c.length + foldEval x 0 c := by
  induction c generalizing acc with
  | nil => simp [foldEval]
  | cons a cs ih =>
      have h1 := ih (acc * x + a)
      have h2 := ih a
      calc
        foldEval x acc (a :: cs) = foldEval x (acc * x + a) cs := rfl
        _ = (acc * x + a) * x ^ cs.length + foldEval x 0 cs := h1
        _ = acc * x ^ (cs.length + 1) + (a * x ^ cs.length + foldEval x 0 cs) := by
              rw [Int.pow_succ, Int.add_mul]
              grind
        _ = acc * x ^ (cs.length + 1) + foldEval x a cs := by rw [h2]
        _ = acc * x ^ (a :: cs).length + foldEval x 0 (a :: cs) := by
              simp [foldEval]

theorem polyEval_shift_eq (a b c x : Int) (cs : List Int) :
    polyEval (b :: c :: cs) x =
      polyEval ((c + a * b) :: cs) x + b * (x - a) * x ^ cs.length := by
  unfold polyEval
  simp only [foldEval, Int.zero_mul, Int.zero_add]
  rw [foldEval_zero_append x (b * x + c) cs,
      foldEval_zero_append x (c + a * b) cs]
  grind

def pdiv (a : Int) : Int → List Int → List Int × Int
  | b, [] => ([], b)
  | b, c :: cs => (b :: (pdiv a (c + a * b) cs).1, (pdiv a (c + a * b) cs).2)

theorem pdiv_length (a b : Int) (rest : List Int) :
    (pdiv a b rest).1.length = rest.length := by
  induction rest generalizing b with
  | nil => rfl
  | cons c cs ih =>
      simp [pdiv, ih]

theorem pdiv_eval (a b x : Int) (rest : List Int) :
    polyEval (b :: rest) x =
      polyEval (pdiv a b rest).1 x * (x - a) + (pdiv a b rest).2 := by
  induction rest generalizing b with
  | nil =>
      simp [pdiv, polyEval, foldEval]
  | cons c cs ih =>
      have hrec := ih (c + a * b)
      rcases hqr : pdiv a (c + a * b) cs with ⟨q, r⟩
      rw [hqr] at hrec
      have hqlen : q.length = cs.length := by
        have := pdiv_length a (c + a * b) cs
        rw [hqr] at this
        exact this
      have hbq : polyEval (b :: q) x = b * x ^ cs.length + polyEval q x := by
        unfold polyEval
        simp only [foldEval, Int.zero_mul, Int.zero_add]
        rw [foldEval_zero_append x b q, hqlen]
      simp only [pdiv, hqr]
      rw [polyEval_shift_eq a b c x cs, hrec, hbq]
      grind

/-- A nonzero polynomial over `Z / p` with leading coefficient not divisible by the
prime `p` has at most `rest.length` roots among the residues `0, ..., p-1`. -/
theorem poly_roots_bound {p : Nat} (hp : IsPrime p) :
    ∀ (n : Nat) (b : Int) (rest : List Int) (xs : List Int),
      rest.length = n → ¬ ((p : Int) ∣ b) →
      (∀ x ∈ xs, (p : Int) ∣ polyEval (b :: rest) x) →
      xs.Nodup → (∀ x ∈ xs, 0 <= x ∧ x < p) →
      xs.length <= rest.length := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b rest xs hlen hb hroots hdist hrange
    have hp_pos : (0 : Int) < (p : Int) := by
      have h2 : 2 <= p := hp.1
      omega
    cases rest with
    | nil =>
      cases xs with
      | nil => simp
      | cons a as =>
        have hroot := hroots a (by simp)
        have hval : polyEval (b :: []) a = b := by simp [polyEval, foldEval]
        rw [hval] at hroot
        exact absurd hroot hb
    | cons c cs =>
      cases xs with
      | nil => simp
      | cons a as =>
        have hdist' := List.nodup_cons.mp hdist
        have ha_notmem : a ∉ as := hdist'.1
        have hdist_as : as.Nodup := hdist'.2
        have harange := hrange a (by simp)
        have hpeak := pdiv_eval a b a (c :: cs)
        simp only [Int.sub_self, Int.mul_zero, Int.zero_add] at hpeak
        have hpa : ((p : Int) ∣ (pdiv a b (c :: cs)).2) := by
          have ha := hroots a (by simp)
          rw [hpeak] at ha
          exact ha
        have hqtail : (pdiv a b (c :: cs)).1 =
            b :: (pdiv a (c + a * b) cs).1 := by
          simp [pdiv]
        have hqtlen : (pdiv a (c + a * b) cs).1.length = cs.length := by
          exact pdiv_length a (c + a * b) cs
        have hroots_q : ∀ x ∈ as,
            ((p : Int)) ∣ polyEval (b :: (pdiv a (c + a * b) cs).1) x := by
          intro x hx
          have hxroot := hroots x (by simp [hx])
          have hxval := pdiv_eval a b x (c :: cs)
          have hprod : ((p : Int)) ∣
              polyEval (pdiv a b (c :: cs)).1 x * (x - a) := by
            have hsub := Int.dvd_sub hxroot hpa
            have heq : polyEval (b :: c :: cs) x - (pdiv a b (c :: cs)).2 =
                polyEval (pdiv a b (c :: cs)).1 x * (x - a) := by
              rw [hxval]
              grind
            rw [heq] at hsub
            exact hsub
          have hxrange := hrange x (by simp [hx])
          have hx_ne : x ≠ a := by
            intro hxa
            apply ha_notmem
            rw [← hxa]
            exact hx
          have hnotdvd : ¬ (((p : Int)) ∣ (x - a)) := by
            intro hd
            have hmod := emod_eq_of_dvd_sub hp_pos hd
            have hxem : x % (p : Int) = x :=
              Int.emod_eq_of_lt hxrange.1 hxrange.2
            have haem : a % (p : Int) = a :=
              Int.emod_eq_of_lt harange.1 harange.2
            rw [hxem, haem] at hmod
            exact hx_ne hmod
          have hqx : ((p : Int)) ∣ polyEval (pdiv a b (c :: cs)).1 x := by
            rcases prime_dvd_mul_int hp hprod with h | h
            · exact h
            · exact absurd h hnotdvd
          rw [hqtail] at hqx
          exact hqx
        have hlt : cs.length < n := by
          have hn : cs.length + 1 = n := by
            simpa using hlen
          omega
        have hres := ih cs.length hlt b (pdiv a (c + a * b) cs).1 as
          (by exact hqtlen) hb hroots_q hdist_as
          (by
            intro x hx
            exact hrange x (by simp [hx]))
        have hass : as.length ≤ cs.length := by
          rw [← hqtlen]
          exact hres
        simp only [List.length_cons]
        omega


def polyXSubOne (d : Nat) : List Int :=
  1 :: (List.replicate (d - 1) 0 ++ [-1])

theorem polyEval_zero_replicate_append (m : Nat) (U : List Int) (x : Int) :
    polyEval (List.replicate m 0 ++ U) x = polyEval U x := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.replicate_succ, List.cons_append]
      unfold polyEval
      simp only [foldEval, Int.zero_mul, Int.zero_add]
      exact ih

theorem polyEval_one_cons (U : List Int) (x : Int) :
    polyEval (1 :: U) x = x ^ U.length + polyEval U x := by
  unfold polyEval
  simp only [foldEval, Int.zero_mul, Int.zero_add]
  rw [foldEval_zero_append]
  simp

theorem polyEval_X_pow_sub_one (d : Nat) (hd : 1 <= d) (x : Int) :
    polyEval (polyXSubOne d) x = x ^ d - 1 := by
  unfold polyXSubOne
  rw [polyEval_one_cons]
  have hU : polyEval (List.replicate (d - 1) 0 ++ [-1]) x = -1 := by
    rw [polyEval_zero_replicate_append]
    simp [polyEval, foldEval]
  have hlen : (List.replicate (d - 1) 0 ++ [-1]).length = d := by
    simp [List.length_append]
    omega
  rw [hU, hlen]
  grind

/-- `X^d - 1` has at most `d` roots among the residues `0, ..., p-1`. -/
theorem pow_eq_one_roots_length_le {p : Nat} (hp : IsPrime p) (d : Nat) (hd : 1 <= d)
    (xs : List Int)
    (hroots : ∀ x ∈ xs, ((x ^ d - 1) % (p : Int) = 0))
    (hdist : xs.Nodup) (hrange : ∀ x ∈ xs, 0 <= x ∧ x < p) :
    xs.length <= d := by
  have hp_pos : (0 : Int) < (p : Int) := by
    have h2 : 2 <= p := hp.1
    omega
  have hb : ¬ (((p : Int)) ∣ (1 : Int)) := by
    intro h1
    have hnat : p ∣ 1 := Int.ofNat_dvd_left.mp h1
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hnat
    have h2 : 2 <= p := hp.1
    omega
  have hroots' : ∀ x ∈ xs, ((p : Int)) ∣ polyEval (polyXSubOne d) x := by
    intro x hx
    rw [polyEval_X_pow_sub_one d hd x]
    exact Int.dvd_of_emod_eq_zero (hroots x hx)
  have hlen : (List.replicate (d - 1) 0 ++ [-1]).length = d := by
    simp [List.length_append]
    omega
  have h := poly_roots_bound hp d 1
    (List.replicate (d - 1) 0 ++ [-1]) xs hlen hb
    (by
      intro x hx
      simpa [polyXSubOne] using hroots' x hx)
    hdist hrange
  rw [hlen] at h
  exact h


def polyXPlusOne (d : Nat) : List Int :=
  1 :: (List.replicate (d - 1) 0 ++ [1])

theorem polyEval_X_pow_add_one (d : Nat) (hd : 1 <= d) (x : Int) :
    polyEval (polyXPlusOne d) x = x ^ d + 1 := by
  unfold polyXPlusOne
  rw [polyEval_one_cons]
  have hU : polyEval (List.replicate (d - 1) 0 ++ [1]) x = 1 := by
    rw [polyEval_zero_replicate_append]
    simp [polyEval, foldEval]
  have hlen : ((List.replicate (d - 1) (0 : Int) ++ ([1] : List Int)).length = d) := by
    simp [List.length_append]
    omega
  rw [hU, hlen]

/-- `X^d + 1` has at most `d` roots among the residues `0, ..., p-1`. -/
theorem pow_add_one_roots_length_le {p : Nat} (hp : IsPrime p) (d : Nat) (hd : 1 <= d)
    (xs : List Int)
    (hroots : ∀ x ∈ xs, ((x ^ d + 1) % (p : Int) = 0))
    (hdist : xs.Nodup) (hrange : ∀ x ∈ xs, 0 <= x ∧ x < p) :
    xs.length <= d := by
  have hp_pos : (0 : Int) < (p : Int) := by
    have h2 : 2 <= p := hp.1
    omega
  have hb : ¬ (((p : Int)) ∣ (1 : Int)) := by
    intro h1
    have hnat : p ∣ 1 := Int.ofNat_dvd_left.mp h1
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hnat
    have h2 : 2 <= p := hp.1
    omega
  have hroots' : ∀ x ∈ xs, ((p : Int)) ∣ polyEval (polyXPlusOne d) x := by
    intro x hx
    rw [polyEval_X_pow_add_one d hd x]
    exact Int.dvd_of_emod_eq_zero (hroots x hx)
  have hlen : ((List.replicate (d - 1) (0 : Int) ++ ([1] : List Int)).length = d) := by
    simp [List.length_append]
    omega
  have h := poly_roots_bound hp d 1
    (List.replicate (d - 1) 0 ++ [1]) xs hlen hb
    (by
      intro x hx
      simpa [polyXPlusOne] using hroots' x hx)
    hdist hrange
  rw [hlen] at h
  exact h

/-- The list `[1, 2, ..., p-1]` of nonzero residues. -/
def unitList : Nat → List Int
  | 0 => []
  | 1 => []
  | n + 2 => unitList (n + 1) ++ [((n : Int) + 1)]

theorem unitList_mem {p : Nat} {x : Int} :
    x ∈ unitList p ↔ 1 <= x ∧ x < (p : Int) := by
  induction p with
  | zero => simp [unitList]; omega
  | succ p ih =>
      cases p with
      | zero => simp [unitList]
      | succ p =>
          simp only [unitList, List.mem_append, List.mem_singleton, ih]
          constructor
          · intro h
            rcases h with h | h
            · constructor <;> omega
            · constructor <;> omega
          · intro h
            by_cases hx : x = (p : Int) + 1
            · right; exact hx
            · left; constructor <;> omega

theorem unitList_length (p : Nat) : (unitList p).length = p - 1 := by
  induction p with
  | zero => rfl
  | succ p ih =>
      cases p with
      | zero => rfl
      | succ p =>
          simp [unitList, ih]

theorem unitList_nodup : ∀ p : Nat, (unitList p).Nodup := by
  intro p
  induction p with
  | zero => simp [unitList]
  | succ p ih =>
      cases p with
      | zero => simp [unitList]
      | succ p =>
          simp only [unitList, List.nodup_append]
          refine ⟨ih, ?_, ?_⟩
          · simp
          · intro a ha b hb
            have ha' := (unitList_mem.mp ha).2
            have hb' : b = (p : Int) + 1 := by simpa using hb
            omega

theorem length_filter_partition {α : Type} (P : α → Bool) (l : List α) :
    (l.filter P).length + (l.filter (fun x => !(P x))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      by_cases h : P a = true
      · rw [List.filter_cons_of_pos (p := P) h]
        rw [List.filter_cons_of_neg (p := fun x => !(P x)) (by simp [h])]
        simp only [List.length_cons]
        omega
      · have hf : P a = false := by cases hP : P a <;> simp_all
        rw [List.filter_cons_of_neg (p := P) h]
        rw [List.filter_cons_of_pos (p := fun x => !(P x)) (by simp [hf])]
        simp only [List.length_cons]
        omega

/-- There is a nonzero residue whose `d`-th power is not `1`. -/
theorem exists_unit_pow_neq_one {p d : Nat} (hp : IsPrime p) (hd1 : 1 <= d)
    (hdlt : d < p - 1) :
    ∃ x ∈ unitList p, ((x ^ d - 1) % (p : Int) != 0) := by
  let U := unitList p
  let P : Int → Bool := fun x => (((x ^ d - 1) % (p : Int)) == 0)
  let R := U.filter P
  have hRlen : R.length <= d := by
    apply pow_eq_one_roots_length_le hp d hd1 R
    · intro x hx
      have hxP := (List.mem_filter.mp hx).2
      exact beq_iff_eq.mp hxP
    · exact List.Nodup.sublist List.filter_sublist (unitList_nodup p)
    · intro x hx
      have hxU := (List.mem_filter.mp hx).1
      have h := (unitList_mem.mp hxU)
      constructor
      · omega
      · exact h.2
  have hUlen : U.length = p - 1 := unitList_length p
  have hnotall : ¬ (∀ x, x ∈ U → P x = true) := by
    intro hall
    have hfilt' : R = U := List.filter_eq_self.mpr hall
    have hlen : R.length = p - 1 := by rw [hfilt', hUlen]
    omega
  by_cases hex : ∃ x, x ∈ U ∧ P x = false
  · rcases hex with ⟨x, hxU, hxPfalse⟩
    have hne : ((x ^ d - 1) % (p : Int)) ≠ 0 := by
      apply beq_eq_false_iff_ne.mp
      simpa [P] using hxPfalse
    exact ⟨x, hxU, by simp [bne, hne]⟩
  · exfalso
    apply hnotall
    intro x hx
    cases hP : P x with
    | true => rfl
    | false => exact absurd ⟨x, hx, hP⟩ hex

/-- Among the residues with `x^d = -1`, there is one with `x^(2m) = -1` not
    equal to `-1`, under the hypotheses `d = 2*q*m`, `q >= 2`. -/
theorem exists_unit_pow_neg_one_not_sq_neg_one {p q m : Nat} (hp : IsPrime p)
    (hmpos : 0 < m) (hq2 : 2 <= q) (hN : p - 1 = 4 * q * m) :
    ∃ y ∈ unitList p,
      ((y ^ (2 * q * m) - 1) % (p : Int) != 0) ∧
      ((y ^ (2 * m) + 1) % (p : Int) != 0) := by
  have hp2 : 2 <= p := hp.1
  have hqpos : 0 < q := by omega
  have hpos : 0 < 2 * q * m := by
    have h2q : 0 < 2 * q := Nat.mul_pos (by decide) hqpos
    exact Nat.mul_pos h2q hmpos
  have hd1 : 1 <= 2 * q * m := by omega
  have hlt4 : 2 * q * m < 4 * q * m := by
    have h2q : 2 * q < 4 * q := by omega
    have h := Nat.mul_lt_mul_of_pos_right h2q hmpos
    simpa [Nat.mul_assoc] using h
  have hdlt : 2 * q * m < p - 1 := by rw [hN]; exact hlt4
  let U := unitList p
  let P : Int → Bool := fun z => (((z ^ (2 * q * m) - 1) % (p : Int)) == 0)
  let R := U.filter P
  let Y := U.filter (fun z => !(P z))
  have hRlen : R.length <= 2 * q * m := by
    apply pow_eq_one_roots_length_le hp (2 * q * m) hd1 R
    · intro z hz
      have hzP := (List.mem_filter.mp hz).2
      exact beq_iff_eq.mp hzP
    · exact List.Nodup.sublist List.filter_sublist (unitList_nodup p)
    · intro z hz
      have hzU := (List.mem_filter.mp hz).1
      have h := unitList_mem.mp hzU
      constructor <;> omega
  have hYlen_ge : 2 * q * m <= Y.length := by
    have hpart := length_filter_partition P U
    have hUlen : U.length = p - 1 := unitList_length p
    have hi : R.length + Y.length = U.length := hpart
    have hN2 : p - 1 = 2 * (2 * q * m) := by
      rw [hN]
      grind
    omega
  have hYnotall : ∃ y ∈ Y, ((y ^ (2 * m) + 1) % (p : Int) != 0) := by
    let Q : Int → Bool := fun z => (((z ^ (2 * m) + 1) % (p : Int)) == 0)
    by_cases hex : ∃ y, y ∈ Y ∧ Q y = false
    · rcases hex with ⟨y, hy, hQ⟩
      refine ⟨y, hy, ?_⟩
      simp [Q] at hQ
      simp [bne, hQ]
    · exfalso
      have hall : ∀ z, z ∈ Y → Q z = true := by
        intro z hz
        cases hQ : Q z with
        | true => rfl
        | false => exact absurd ⟨z, hz, hQ⟩ hex
      have hYlen_le : Y.length <= 2 * m := by
        apply pow_add_one_roots_length_le hp (2 * m) (by omega) Y
        · intro z hz
          have hzQ := hall z hz
          exact beq_iff_eq.mp hzQ
        · exact List.Nodup.sublist List.filter_sublist (unitList_nodup p)
        · intro z hz
          have hzU := (List.mem_filter.mp hz).1
          have h := unitList_mem.mp hzU
          constructor <;> omega
      have hcomp : 2 * m < 2 * q * m := by
        have h2q : 2 < 2 * q := by omega
        have h := Nat.mul_lt_mul_of_pos_right h2q hmpos
        simpa [Nat.mul_assoc] using h
      omega
  rcases hYnotall with ⟨y, hyY, hyQ⟩
  have hyU : y ∈ U := (List.mem_filter.mp hyY).1
  have hyPfalse : P y = false := by
    have h := (List.mem_filter.mp hyY).2
    simp at h ⊢
    exact h
  have hnotroot : ((y ^ (2 * q * m) - 1) % (p : Int)) != 0 := by
    have hne : ((y ^ (2 * q * m) - 1) % (p : Int)) ≠ 0 := by
      apply beq_eq_false_iff_ne.mp
      simpa [P] using hyPfalse
    simp [bne, hne]
  exact ⟨y, hyU, hnotroot, hyQ⟩


/-- If `u * v = 1` and `u + v = 2r` modulo `p`, then
    `2 T_n(r) = u^n + v^n` modulo `p`. -/
theorem two_chebT_eq_pow_add {p : Nat} (r u v : Int)
    (huv : (u * v) % (p : Int) = (1 : Int) % (p : Int))
    (h2r : (2 * r) % (p : Int) = (u + v) % (p : Int)) :
    ∀ n : Nat, (2 * chebT n r) % (p : Int) = (u ^ n + v ^ n) % (p : Int) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp [chebT]
      | succ n =>
          cases n with
          | zero => rw [Int.pow_one, Int.pow_one]; simpa [chebT] using h2r
          | succ k =>
              have h1 := ih (k + 1) (by omega)
              have h0 := ih k (by omega)
              have hid : 2 * chebT (k + 2) r =
                  (2 * r) * (2 * chebT (k + 1) r) - (2 * chebT k r) := by
                show 2 * (2 * r * chebT (k + 1) r - chebT k r) = _
                grind
              have hA : ((2 * r) * (2 * chebT (k + 1) r)) % (p : Int) =
                  ((u + v) * (u ^ (k + 1) + v ^ (k + 1))) % (p : Int) :=
                int_mul_mod_congr h2r h1
              have hB0 : ((u * v) * (u ^ k + v ^ k)) % (p : Int) =
                  (u ^ k + v ^ k) % (p : Int) := by
                have h := int_mul_mod_congr huv (rfl : ((u ^ k + v ^ k) % (p : Int)) = ((u ^ k + v ^ k) % (p : Int)))
                simpa [Int.one_mul] using h
              have hB : (2 * chebT k r) % (p : Int) =
                  ((u * v) * (u ^ k + v ^ k)) % (p : Int) := by
                rw [h0, ← hB0]
              have hsub : ((2 * r) * (2 * chebT (k + 1) r) - (2 * chebT k r)) % (p : Int) =
                  ((u + v) * (u ^ (k + 1) + v ^ (k + 1)) -
                    (u * v) * (u ^ k + v ^ k)) % (p : Int) := by
                have hl := Int.sub_emod ((2 * r) * (2 * chebT (k + 1) r)) (2 * chebT k r) (p : Int)
                have hr := Int.sub_emod ((u + v) * (u ^ (k + 1) + v ^ (k + 1))) ((u * v) * (u ^ k + v ^ k)) (p : Int)
                rw [hl, hr, hA, hB]
              have hid2 : (u + v) * (u ^ (k + 1) + v ^ (k + 1)) -
                    (u * v) * (u ^ k + v ^ k) = u ^ (k + 2) + v ^ (k + 2) := by
                have hu1 : u ^ (k + 1) = u ^ k * u := Int.pow_succ u k
                have hv1 : v ^ (k + 1) = v ^ k * v := Int.pow_succ v k
                have hu2 : u ^ (k + 2) = u ^ (k + 1) * u := by
                  rw [show k + 2 = (k + 1) + 1 by omega, Int.pow_succ]
                have hv2 : v ^ (k + 2) = v ^ (k + 1) * v := by
                  rw [show k + 2 = (k + 1) + 1 by omega, Int.pow_succ]
                rw [hu2, hv2, hu1, hv1]
                grind
              rw [hid, hsub, hid2]




/-- Existence of a nonzero root `r` of `T_q` modulo `p` when `4q` divides `p - 1`. -/
theorem exists_chebT_root_of_four_q_dvd {p q : Nat} (hp : IsPrime p)
    (hq2 : 2 <= q) (h4 : 4 * q ∣ p - 1) :
    ∃ r : Int, 0 < r ∧ r < (p : Int) ∧ (chebT q r) % (p : Int) = 0 := by
  rcases h4 with ⟨m, hm⟩
  have hp2 : 2 <= p := hp.1
  have hqpos : 0 < q := by omega
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · exfalso
      rw [hm0, Nat.mul_zero] at hm
      omega
    · exact hmpos
  have h4q_le : 4 * q <= p - 1 := by
    have hm1 : 1 <= m := by omega
    have h := Nat.mul_le_mul_left (4 * q) hm1
    have h : 4 * q <= 4 * q * m := by simpa [Nat.mul_one] using h
    rw [hm]
    exact h
  have hpge : 9 <= p := by omega
  have hpodd : p % 2 = 1 := by
    have hlt : p % 2 < 2 := Nat.mod_lt p (by decide : 0 < 2)
    have hcases : p % 2 = 0 ∨ p % 2 = 1 := by omega
    rcases hcases with h0 | h1
    · exfalso
      have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.2 2 h2p with h | h
      · omega
      · omega
    · exact h1
  rcases exists_unit_pow_neg_one_not_sq_neg_one (p := p) (q := q) (m := m) hp
      hmpos hq2 hm with ⟨y, hyU, hy1, hy2⟩
  have hyb := unitList_mem.mp hyU
  have h1p : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  have hy_emod : y % (p : Int) = y := Int.emod_eq_of_lt (by omega) (by omega)
  have hpnoty : ¬ ((p : Int) ∣ y) := by
    intro h
    have hle := Int.le_of_dvd (by omega) h
    omega
  have hyN1 : ((y ^ (2 * q * m) - 1) % (p : Int)) ≠ 0 := by
    simpa using hy1
  have hyN2 : ((y ^ (2 * m) + 1) % (p : Int)) ≠ 0 := by
    simpa using hy2
  have hfermat : (y ^ (p - 1)) % (p : Int) = 1 := by
    have hpow := int_pow_prime_mod hp y
    have hdiff : (y ^ p - y) % (p : Int) = 0 := by
      have hsub := Int.sub_emod (y ^ p) y (p : Int)
      rw [hsub, hpow, hy_emod]
      simp
    have hfac : y ^ p - y = y * (y ^ (p - 1) - 1) := by
      have hp1 : p = (p - 1) + 1 := by omega
      rw [hp1, Int.pow_succ]
      grind
    have hdvd : (p : Int) ∣ y * (y ^ (p - 1) - 1) := by
      apply Int.dvd_of_emod_eq_zero
      rw [← hfac]
      exact hdiff
    rcases prime_dvd_mul_int hp hdvd with h | h
    · exact absurd h hpnoty
    · exact emod_eq_one_of_dvd_sub_one hp2 h
  let a : Int := y ^ (2 * q * m)
  have hpow_eq : y ^ (p - 1) = a ^ 2 := by
    rw [hm]
    dsimp [a]
    rw [show 4 * q * m = (2 * q * m) * 2 by grind, Int.pow_mul]
  have ha2 : (a ^ 2) % (p : Int) = 1 := by
    rw [← hpow_eq]
    exact hfermat
  have hamod : a % (p : Int) = (p : Int) - 1 := by
    have ha2' : (a ^ 2) % (p : Int) = (1 : Int) % (p : Int) := by
      rw [h1p]
      exact ha2
    rcases sq_eq_one_emod hp a ha2' with ha1 | haminus
    · exfalso
      have hzero : (a - 1) % (p : Int) = 0 := by
        have hsub := Int.sub_emod a (1 : Int) (p : Int)
        rw [hsub, ha1, h1p]
        simp
      exact hyN1 hzero
    · exact haminus
  let z : Int := y ^ m
  let zi : Int := - (z ^ (2 * q - 1))
  have hza : a = z ^ (2 * q) := by
    dsimp [a, z]
    rw [← Int.pow_mul]
    rw [Nat.mul_comm m (2 * q)]
  have hz2q_mod : (z ^ (2 * q)) % (p : Int) = (p : Int) - 1 := by
    rw [← hza]
    exact hamod
  have hzq_eq : z ^ (2 * q) = z * z ^ (2 * q - 1) := by
    have h : 2 * q = (2 * q - 1) + 1 := by omega
    calc
      z ^ (2 * q) = z ^ ((2 * q - 1) + 1) := congrArg (fun n : Nat => z ^ n) h
      _ = z ^ (2 * q - 1) * z := Int.pow_succ _ _
      _ = z * z ^ (2 * q - 1) := Int.mul_comm _ _
  have hzi_prod : z * zi = - (z ^ (2 * q)) := by
    dsimp [zi]
    rw [hzq_eq]
    grind
  have hzdvd_add : (p : Int) ∣ z ^ (2 * q) + 1 := by
    apply Int.dvd_of_emod_eq_zero
    have hadd := Int.add_emod (z ^ (2 * q)) (1 : Int) (p : Int)
    rw [hadd, hz2q_mod, h1p]
    have hp1 : (p : Int) - 1 + 1 = (p : Int) := by omega
    rw [hp1, Int.emod_self]
  have hzi1 : (z * zi) % (p : Int) = 1 := by
    apply emod_eq_one_of_dvd_sub_one hp2
    rw [hzi_prod]
    have hneg : - z ^ (2 * q) - 1 = - (z ^ (2 * q) + 1) := by grind
    rw [hneg]
    exact Int.dvd_neg.mpr hzdvd_add
  have huv : (z * zi) % (p : Int) = (1 : Int) % (p : Int) := by
    rw [h1p]
    exact hzi1
  have hp_pos : 0 < p := by omega
  have hdvd2 : 2 ∣ p + 1 := by
    have hmod : (p + 1) % 2 = 0 := by
      have h := Nat.add_mod p 1 2
      rw [hpodd] at h
      have h1 : (1 : Nat) % 2 = 1 := by decide
      rw [h1] at h
      rw [h]
    exact Nat.dvd_of_mod_eq_zero hmod
  let inv2 : Int := (((p + 1) / 2 : Nat) : Int)
  have h2inv : 2 * inv2 = (p : Int) + 1 := by
    have hnat := Nat.mul_div_cancel' hdvd2
    dsimp [inv2]
    exact_mod_cast hnat
  let s : Int := z + zi
  let rInt : Int := (s * inv2) % (p : Int)
  have hr_emod : rInt % (p : Int) = (s * inv2) % (p : Int) := by
    dsimp [rInt]
    exact Int.emod_emod (s * inv2) (p : Int)
  have h2r : (2 * rInt) % (p : Int) = (z + zi) % (p : Int) := by
    have hstep1 : (2 * rInt) % (p : Int) = (2 * (s * inv2)) % (p : Int) :=
      int_mul_mod_congr rfl hr_emod
    have hstep2 : (2 * (s * inv2)) % (p : Int) = ((2 * inv2) * s) % (p : Int) := by
      rw [show 2 * (s * inv2) = (2 * inv2) * s by grind]
    have hstep3 : ((2 * inv2) * s) % (p : Int) = (((p : Int) + 1) * s) % (p : Int) := by
      rw [h2inv]
    have hstep4 : (((p : Int) + 1) * s) % (p : Int) = s % (p : Int) := by
      rw [show ((p : Int) + 1) * s = s + (p : Int) * s by grind]
      exact Int.add_mul_emod_self_left s (p : Int) s
    calc
      (2 * rInt) % (p : Int) = (2 * (s * inv2)) % (p : Int) := hstep1
      _ = ((2 * inv2) * s) % (p : Int) := hstep2
      _ = (((p : Int) + 1) * s) % (p : Int) := hstep3
      _ = s % (p : Int) := hstep4
  have hpnotz : ¬ ((p : Int) ∣ z) := by
    intro hz
    have hz' : (p : Int) ∣ y ^ m := by
      dsimp [z] at hz
      exact hz
    exact hpnoty (prime_dvd_pow_int hp hmpos hz')
  have hpnotzq : ¬ ((p : Int) ∣ z ^ q) := by
    intro h
    exact hpnotz (prime_dvd_pow_int hp hqpos h)
  have hr_ne : rInt ≠ 0 := by
    intro hrz
    have hsmod : s % (p : Int) = 0 := by
      have h := h2r
      rw [hrz] at h
      have h0 : (2 * (0 : Int)) % (p : Int) = 0 := by simp
      rw [h0] at h
      exact h.symm
    have hdvd_s : (p : Int) ∣ s := Int.dvd_of_emod_eq_zero hsmod
    have hdvd_zs : (p : Int) ∣ z * s := Int.dvd_mul_of_dvd_right hdvd_s
    have hzsq_mod : (z * z + 1) % (p : Int) = 0 := by
      have hcong : (z * z + 1) % (p : Int) = (z * z + z * zi) % (p : Int) := by
        have h1eq : (1 : Int) % (p : Int) = (z * zi) % (p : Int) := by
          rw [h1p]
          exact hzi1.symm
        exact int_add_mod_congr rfl h1eq
      rw [hcong]
      have hzs : z * z + z * zi = z * s := by
        dsimp [s]
        grind
      rw [hzs]
      exact Int.emod_eq_zero_of_dvd hdvd_zs
    have hzsq : z * z = y ^ (2 * m) := by
      dsimp [z]
      rw [show 2 * m = m + m by omega, Int.pow_add]
    rw [hzsq] at hzsq_mod
    exact hyN2 hzsq_mod
  have hr_nonneg : 0 <= rInt := Int.emod_nonneg (s * inv2) (by omega)
  have hr_lt : rInt < (p : Int) := Int.emod_lt_of_pos (s * inv2) (by omega)
  have hzq_eq2 : z ^ q * z ^ q = z ^ (2 * q) := by
    rw [← Int.pow_add, show q + q = 2 * q by omega]
  have hziq_eq : zi ^ q * z ^ q = (z * zi) ^ q := by
    rw [Int.mul_comm (zi ^ q) (z ^ q), ← Int.mul_pow]
  have hpow_prod : ((z * zi) ^ q) % (p : Int) = 1 := by
    have h := int_pow_mod_congr (p := p) (a := z * zi) (b := 1) huv q
    rw [Int.one_pow, h1p] at h
    exact h
  have hsum_mul : ((z ^ q + zi ^ q) * z ^ q) % (p : Int) = 0 := by
    have heq : (z ^ q + zi ^ q) * z ^ q = z ^ (2 * q) + (z * zi) ^ q := by
      calc
        (z ^ q + zi ^ q) * z ^ q = z ^ q * z ^ q + zi ^ q * z ^ q := by grind
        _ = z ^ (2 * q) + (z * zi) ^ q := by rw [hzq_eq2, hziq_eq]
    rw [heq]
    have hpm1 : ((p : Int) - 1) % (p : Int) = (p : Int) - 1 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hz2q_mod' : (z ^ (2 * q)) % (p : Int) = ((p : Int) - 1) % (p : Int) := by
      rw [hpm1]
      exact hz2q_mod
    have hpow_prod_mod : ((z * zi) ^ q) % (p : Int) = (1 : Int) % (p : Int) := by
      rw [h1p]
      exact hpow_prod
    have hsum := int_add_mod_congr hz2q_mod' hpow_prod_mod
    rw [hsum]
    have hp1 : (p : Int) - 1 + 1 = (p : Int) := by omega
    rw [hp1, Int.emod_self]
  have hsumd_or : (p : Int) ∣ z ^ q + zi ^ q := by
    have hdvd_prod : (p : Int) ∣ (z ^ q + zi ^ q) * z ^ q :=
      Int.dvd_of_emod_eq_zero hsum_mul
    rcases prime_dvd_mul_int hp hdvd_prod with h | h
    · exact h
    · exact absurd h hpnotzq
  have hRHS : (z ^ q + zi ^ q) % (p : Int) = 0 := Int.emod_eq_zero_of_dvd hsumd_or
  have h2T_mod : (2 * chebT q rInt) % (p : Int) = 0 := by
    rw [two_chebT_eq_pow_add (p := p) rInt z zi huv h2r q]
    exact hRHS
  have hdvd2T : (p : Int) ∣ 2 * chebT q rInt := Int.dvd_of_emod_eq_zero h2T_mod
  rcases prime_dvd_mul_int hp hdvd2T with h2d | hT
  · exfalso
    have hp2dvd : p ∣ 2 := by
      have h := Int.ofNat_dvd_left.mp h2d
      simpa using h
    have := Nat.le_of_dvd (by decide : 0 < 2) hp2dvd
    omega
  · have hTmod : (chebT q rInt) % (p : Int) = 0 := Int.emod_eq_zero_of_dvd hT
    exact ⟨rInt, by omega, hr_lt, hTmod⟩




/-- `b3LiftBad p r k` says that the lift `r + k p` fails the non-Wieferich
    condition modulo `p^2`. -/
def b3LiftBad (p r k : Nat) : Bool :=
  (((chebT p (r : Int) - ((r + k * p : Nat) : Int)) % ((p * p : Nat) : Int)) == 0)

/-- At most one of the `p` lifts of `r` modulo `p^2` can satisfy
    `p^2 | T_p(r) - b`. -/
theorem b3LiftBad_atMostOne {p r : Nat} (hp : IsPrime p) :
    ∀ k k', k < p → k' < p → b3LiftBad p r k = true → b3LiftBad p r k' = true →
      k = k' := by
  intro k k' hk hk' hbk hbk'
  have hp_pos : 0 < p := by have := hp.1; omega
  have hmodk : (chebT p (r : Int) - ((r + k * p : Nat) : Int)) % ((p * p : Nat) : Int) = 0 := by
    simpa [b3LiftBad] using hbk
  have hmodk' : (chebT p (r : Int) - ((r + k' * p : Nat) : Int)) % ((p * p : Nat) : Int) = 0 := by
    simpa [b3LiftBad] using hbk'
  have hdivk : ((p * p : Nat) : Int) ∣
      chebT p (r : Int) - ((r + k * p : Nat) : Int) :=
    Int.dvd_of_emod_eq_zero hmodk
  have hdivk' : ((p * p : Nat) : Int) ∣
      chebT p (r : Int) - ((r + k' * p : Nat) : Int) :=
    Int.dvd_of_emod_eq_zero hmodk'
  have hdiffdvd : ((p * p : Nat) : Int) ∣
      ((r + k * p : Nat) : Int) - ((r + k' * p : Nat) : Int) := by
    have h := Int.dvd_sub hdivk' hdivk
    have heq : (chebT p (r : Int) - ((r + k' * p : Nat) : Int)) -
        (chebT p (r : Int) - ((r + k * p : Nat) : Int)) =
        ((r + k * p : Nat) : Int) - ((r + k' * p : Nat) : Int) := by grind
    rwa [heq] at h
  have hdvd_diff2 : ((p * p : Nat) : Int) ∣ ((k : Int) - (k' : Int)) * (p : Int) := by
    have heq : ((r + k * p : Nat) : Int) - ((r + k' * p : Nat) : Int) =
        ((k : Int) - (k' : Int)) * (p : Int) := by
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_add, Int.natCast_mul]
      grind
    rwa [heq] at hdiffdvd
  have hpneq : (p : Int) ≠ 0 := by omega
  have hdvd_kdiff : (p : Int) ∣ (k : Int) - (k' : Int) := by
    rcases hdvd_diff2 with ⟨q, hq⟩
    have hq' : ((k : Int) - (k' : Int)) * (p : Int) = ((p : Int) * q) * (p : Int) := by
      rw [hq]
      have hcast : ((p * p : Nat) : Int) = (p : Int) * (p : Int) := by rw [Int.natCast_mul]
      rw [hcast]
      grind
    exact ⟨q, Int.eq_of_mul_eq_mul_right hpneq hq'⟩
  by_cases hkk : k = k'
  · exact hkk
  · exfalso
    rcases Nat.lt_or_gt_of_ne hkk with hlt | hgt
    · have hpos : 0 < (k' : Int) - (k : Int) := by omega
      have hdvdpos : (p : Int) ∣ (k' : Int) - (k : Int) := by
        have heq : (k' : Int) - (k : Int) = - ((k : Int) - (k' : Int)) := by grind
        rw [heq]
        exact Int.dvd_neg.mpr hdvd_kdiff
      have hle := Int.le_of_dvd hpos hdvdpos
      have hltp : (k' : Int) - (k : Int) < (p : Int) := by omega
      omega
    · have hpos : 0 < (k : Int) - (k' : Int) := by omega
      have hle := Int.le_of_dvd hpos hdvd_kdiff
      have hltp : (k : Int) - (k' : Int) < (p : Int) := by omega
      omega

theorem nodup_length_le_one_of_forall_eq {α : Type} {l : List α} (hn : l.Nodup)
    (h : ∀ a, a ∈ l → ∀ b, b ∈ l → a = b) : l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons a rest =>
      cases rest with
      | nil => simp
      | cons b rest' =>
          exfalso
          have hab : a = b := h a (by simp) b (by simp)
          have hnotmem : a ∉ b :: rest' := (List.nodup_cons.mp hn).1
          apply hnotmem
          rw [← hab]
          exact List.mem_cons_self

/-- The non-Wieferich lift set of Entry 068. -/
def B_list (p q : Nat) : List Nat :=
  (List.range (p * p)).filter (fun b =>
    let r := b % p
    0 < r && ((chebT q (r : Int)) % (p : Int) == 0) &&
      ((chebT p (r : Int) - (b : Int)) % ((p * p : Nat) : Int) != 0))

theorem b3_lift_mem_B_list {p q : Nat} {r0 : Int} (hp : IsPrime p)
    (hrpos : 0 < r0) (hrlt : r0 < (p : Int))
    (hrroot : (chebT q r0) % (p : Int) = 0)
    {k : Nat} (hk : k < p) (hgood : b3LiftBad p r0.toNat k = false) :
    (r0.toNat + k * p) ∈ B_list p q := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hcast : (r0.toNat : Int) = r0 := Int.toNat_of_nonneg (by omega)
  have hrn_pos : 0 < r0.toNat := by omega
  have hrn_lt : r0.toNat < p := by omega
  have hroot : (chebT q (r0.toNat : Int)) % (p : Int) = 0 := by
    rw [hcast]; exact hrroot
  have hrootBool : ((chebT q (r0.toNat : Int)) % (p : Int) == 0) = true :=
    beq_iff_eq.mpr hroot
  have hne : (((chebT p (r0.toNat : Int) -
      ((r0.toNat + k * p : Nat) : Int)) % ((p * p : Nat) : Int)) != 0) = true := by
    apply bne_iff_ne.mpr
    intro hzero
    have hb : b3LiftBad p r0.toNat k = true := by
      unfold b3LiftBad
      exact beq_iff_eq.mpr hzero
    rw [hb] at hgood
    exact Bool.noConfusion hgood
  have hbmod : (r0.toNat + k * p) % p = r0.toNat := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrn_lt]
  have hb_lt : r0.toNat + k * p < p * p := by
    have hk1 : k + 1 ≤ p := by omega
    have hmul : (k + 1) * p ≤ p * p := Nat.mul_le_mul_right p hk1
    have hstep : r0.toNat + k * p < (k + 1) * p := by
      rw [Nat.succ_mul]
      omega
    exact Nat.lt_of_lt_of_le hstep hmul
  rw [B_list]
  apply List.mem_filter.mpr
  constructor
  · exact List.mem_range.mpr hb_lt
  · simp only [hbmod]
    simp only [hrn_pos, hrootBool, hne, Bool.and_true]
    rfl

theorem split_lift_classes_card_ge {p q : Nat} (hp : IsPrime p)
    (hq2 : 2 ≤ q) (h4 : 4 * q ∣ p - 1) :
    (B_list p q).length ≥ p - 1 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  rcases exists_chebT_root_of_four_q_dvd hp hq2 h4 with ⟨r0, hrpos, hrlt, hrroot⟩
  let rn : Nat := r0.toNat
  have hcast : (rn : Int) = r0 := Int.toNat_of_nonneg (by omega)
  have hrn_pos : 0 < rn := by omega
  have hrn_lt : rn < p := by omega
  have hroot : (chebT q (rn : Int)) % (p : Int) = 0 := by
    simpa [rn, hcast] using hrroot
  let bad : List Nat := (List.range p).filter (fun k => b3LiftBad p rn k)
  let good : List Nat := (List.range p).filter (fun k => ! b3LiftBad p rn k)
  have hbad_nodup : bad.Nodup := by
    exact List.Nodup.sublist List.filter_sublist (List.nodup_range)
  have hbad_len : bad.length ≤ 1 := by
    apply nodup_length_le_one_of_forall_eq hbad_nodup
    intro k hk k' hk'
    have hk_and : k < p ∧ b3LiftBad p rn k = true := by simpa [bad] using hk
    have hk'_and : k' < p ∧ b3LiftBad p rn k' = true := by simpa [bad] using hk'
    exact b3LiftBad_atMostOne hp k k' hk_and.1 hk'_and.1 hk_and.2 hk'_and.2
  have hpart : bad.length + good.length = p := by
    have h := length_filter_partition (fun k => b3LiftBad p rn k) (List.range p)
    simpa [bad, good] using h
  have hgood_len : p - 1 ≤ good.length := by omega
  let lifts : List Nat := good.map (fun k => rn + k * p)
  have hlifts_len : lifts.length = good.length := by
    simp [lifts]
  have hlifts_sub : lifts ⊆ B_list p q := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨k, hk_good, rfl⟩
    have hkg := List.mem_filter.mp hk_good
    have hk_lt : k < p := List.mem_range.mp hkg.1
    have hkbad : b3LiftBad p rn k = false := by
      have hknot : (! b3LiftBad p rn k) = true := hkg.2
      cases hb : b3LiftBad p rn k <;> simp_all
    exact b3_lift_mem_B_list hp (r0 := r0) hrpos hrlt hrroot hk_lt
      (by simpa [rn, hcast] using hkbad)
  have hgood_nodup : good.Nodup := by
    exact List.Nodup.sublist List.filter_sublist (List.nodup_range)
  have hinj : ∀ k k' : Nat, (rn + k * p) = (rn + k' * p) → k = k' := by
    intro k k' h
    have h1 : k * p = k' * p := Nat.add_left_cancel h
    exact Nat.mul_right_cancel hp_pos h1
  have hlifts_nodup : lifts.Nodup := by
    have hmap : List.Pairwise (fun a b : Nat => a ≠ b)
        (List.map (fun k => rn + k * p) good) := by
      apply List.Pairwise.map (R := fun a b : Nat => a ≠ b)
        (S := fun a b : Nat => a ≠ b)
      · intro a b hne heq
        exact hne (hinj a b heq)
      · exact hgood_nodup
    simpa [lifts, List.Nodup] using hmap
  have hle := hlifts_nodup.length_le_of_subset hlifts_sub
  omega

theorem chebT_mod_congr (p : Nat) {x y : Int}
    (h : x % (p : Int) = y % (p : Int)) :
    ∀ n : Nat, (chebT n x) % (p : Int) = (chebT n y) % (p : Int) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      match n with
      | 0 => simp [chebT]
      | 1 => simpa [chebT] using h
      | n + 2 =>
          have h1 := ih (n + 1) (by omega)
          have h0 := ih n (by omega)
          have h2x : (2 * x) % (p : Int) = (2 * y) % (p : Int) :=
            int_mul_mod_congr (p := p) (by rfl) h
          have hmul := int_mul_mod_congr (p := p) h2x h1
          change (2 * x * chebT (n + 1) x - chebT n x) % (p : Int) =
            (2 * y * chebT (n + 1) y - chebT n y) % (p : Int)
          rw [Int.sub_emod, Int.sub_emod, hmul, h0]
          simp only [Int.emod_emod]
          exact (Int.sub_emod (2 * y * chebT (n + 1) y) (chebT n y) (p : Int)).symm

theorem b3_mem_B_list_props {p q : Nat} {b : Nat} (hb : b ∈ B_list p q) :
    b < p * p ∧ 0 < b % p ∧
    (chebT q ((b % p : Nat) : Int)) % (p : Int) = 0 ∧
    b3LiftBad p (b % p) (b / p) = false := by
  rw [B_list] at hb
  have hf := List.mem_filter.mp hb
  have hlt : b < p * p := List.mem_range.mp hf.1
  have hc : (0 < b % p ∧
      ((chebT q ((b % p : Nat) : Int)) % (p : Int) == 0) = true) ∧
      (((chebT p ((b % p : Nat) : Int) - (b : Int)) % ((p * p : Nat) : Int)) != 0) = true := by
    simpa using hf.2
  have hroot : (chebT q ((b % p : Nat) : Int)) % (p : Int) = 0 := beq_iff_eq.mp hc.1.2
  have hne : ((chebT p ((b % p : Nat) : Int) - (b : Int)) % ((p * p : Nat) : Int)) ≠ 0 :=
    bne_iff_ne.mp hc.2
  have hbeq : (b % p) + (b / p) * p = b := by
    have h := Nat.mod_add_div b p
    rw [Nat.mul_comm p (b / p)] at h
    exact h
  have hbcast : (((b % p) + (b / p) * p : Nat) : Int) = (b : Int) := by
    rw [hbeq]
  have hnotbad : ¬ b3LiftBad p (b % p) (b / p) = true := by
    intro hbtrue
    unfold b3LiftBad at hbtrue
    have hzero := beq_iff_eq.mp hbtrue
    rw [hbcast] at hzero
    exact hne hzero
  have hfalse : b3LiftBad p (b % p) (b / p) = false := by
    cases hbad : b3LiftBad p (b % p) (b / p) with
    | false => rfl
    | true => exact absurd hbad hnotbad
  exact ⟨hlt, hc.1.1, hroot, hfalse⟩

theorem b3_mem_B_list_ne_zero {p q : Nat} {b : Nat} (hb : b ∈ B_list p q) :
    ((chebT p ((b % p : Nat) : Int) - (b : Int)) % ((p * p : Nat) : Int)) ≠ 0 := by
  have hprops := b3_mem_B_list_props hb
  have hfalse := hprops.2.2.2
  have hbeq : (b % p) + (b / p) * p = b := by
    have h := Nat.mod_add_div b p
    rw [Nat.mul_comm p (b / p)] at h
    exact h
  have hcast : (((b % p) + (b / p) * p : Nat) : Int) = (b : Int) := by
    rw [hbeq]
  intro hzero
  have htrue : b3LiftBad p (b % p) (b / p) = true := by
    unfold b3LiftBad
    apply beq_iff_eq.mpr
    rwa [hcast]
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

theorem not_wieferich_of_mem_B_list {p q : Nat} (hp : IsPrime p) {b : Nat}
    (hb : b ∈ B_list p q) {D : Int} (U : PellUnit D)
    (hUb : (b : Int) = U.x % ((p * p : Nat) : Int)) :
    ¬ (((p : Int) ^ 2) ∣ (chebT p U.x - U.x)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hp1 : 1 <= p := by omega
  have hprops := b3_mem_B_list_props hb
  have hne := b3_mem_B_list_ne_zero hb
  let r : Nat := b % p
  let k : Nat := b / p
  have hbeq : r + k * p = b := by
    dsimp [r, k]
    have h := Nat.mod_add_div b p
    rw [Nat.mul_comm p (b / p)] at h
    exact h
  have hmul : ((p * p : Nat) : Int) = (p : Int) * (p : Int) := by
    rw [Int.natCast_mul]
  have hUb' : (b : Int) = U.x % ((p : Int) * (p : Int)) := by
    rw [← hmul]; exact hUb
  have hbrep : (b : Int) = (r : Int) + (k : Int) * (p : Int) := by
    have hcast : (((r + k * p : Nat) : Int)) = (b : Int) := by
      rw [hbeq]
    rw [Int.natCast_add, Int.natCast_mul] at hcast
    exact hcast.symm
  let K : Int := (k : Int) + (p : Int) * (U.x / ((p : Int) * (p : Int)))
  have hrep : U.x = (r : Int) + (p : Int) * K := by
    have h1 := Int.mul_ediv_add_emod U.x ((p : Int) * (p : Int))
    rw [← hUb'] at h1
    dsimp [K]
    rw [hbrep] at h1
    grind
  have hshift := chebT_shift_mod_sq p hp1 (r : Int) K
  have hshiftdvd : ((p : Int) * (p : Int)) ∣
      (chebT p U.x - chebT p (r : Int)) := by
    have h := hshift
    rw [← hrep] at h
    exact Int.dvd_of_emod_eq_zero h
  intro hdiv
  have hp2eq : (p : Int) ^ 2 = (p : Int) * (p : Int) := by
    rw [Int.pow_succ, Int.pow_one]
  rw [hp2eq] at hdiv
  have hdvd_Ub : ((p : Int) * (p : Int)) ∣ (U.x - (b : Int)) := by
    refine ⟨U.x / ((p : Int) * (p : Int)), ?_⟩
    have h := Int.mul_ediv_add_emod U.x ((p : Int) * (p : Int))
    rw [← hUb'] at h
    grind
  have hRX : ((p : Int) * (p : Int)) ∣ (chebT p (r : Int) - U.x) := by
    have h := Int.dvd_sub hdiv hshiftdvd
    have heq : (chebT p U.x - U.x) - (chebT p U.x - chebT p (r : Int)) =
        chebT p (r : Int) - U.x := by grind
    rwa [heq] at h
  have hRb : ((p : Int) * (p : Int)) ∣ (chebT p (r : Int) - (b : Int)) := by
    have h := Int.dvd_add hRX hdvd_Ub
    have heq : (chebT p (r : Int) - U.x) + (U.x - (b : Int)) =
        chebT p (r : Int) - (b : Int) := by grind
    rwa [heq] at h
  rw [← hmul] at hRb
  have hzero : ((chebT p ((b % p : Nat) : Int) - (b : Int)) %
      ((p * p : Nat) : Int)) = 0 := by
    apply Int.emod_eq_zero_of_dvd
    simpa [r] using hRb
  exact hne hzero

/-- The unified split-lift package: membership, lower bound `p - 1`, and the
Pell-orbit non-Wieferich consequences for every Pell unit whose residue class
lies in `B_list p q`. -/
theorem p364_split_lift_classes_unified {p q : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1)
    (hq2 : 2 ≤ q) (h4 : 4 * q ∣ p - 1) :
    (∀ b ∈ B_list p q,
        b < p * p ∧ 0 < b % p ∧ b % p < p ∧
        (chebT q ((b % p : Nat) : Int)) % (p : Int) = 0 ∧
        b3LiftBad p (b % p) (b / p) = false) ∧
    (B_list p q).length ≥ p - 1 ∧
    (∀ (D : Int) (U : PellUnit D),
        ((U.x % ((p * p : Nat) : Int)).toNat) ∈ B_list p q →
        ((p : Int) ∣ (PellUnit.pow U q).x) ∧
        ¬ ((p : Int) ∣ U.x) ∧
        (¬ (((p : Int) ^ 2) ∣ (PellUnit.pow U (p - 1)).y) ∧
          ¬ (((p : Int) ^ 2) ∣ (PellUnit.pow U (p + 1)).y)) ∧
        (∀ n : Nat, (n = p - 1 ∨ n = p + 1) →
          ¬ And (((p : Int) ^ 2) ∣ (PellUnit.pow U n).y)
                (((p : Int) ^ 4) ∣ ((PellUnit.pow U n).x - 1)))) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hcard := split_lift_classes_card_ge hp hq2 h4
  refine ⟨?_, hcard, ?_⟩
  · intro b hb
    have h := b3_mem_B_list_props hb
    exact ⟨h.1, h.2.1, Nat.mod_lt b hp_pos, h.2.2.1, h.2.2.2⟩
  · intro D U hbmem
    let b : Nat := (U.x % ((p * p : Nat) : Int)).toNat
    have hb_props := b3_mem_B_list_props hbmem
    have hb_nonneg : 0 ≤ U.x % ((p * p : Nat) : Int) :=
      Int.emod_nonneg U.x (by
        have hpne : (p : Int) ≠ 0 := by omega
        have hcast : ((p * p : Nat) : Int) = (p : Int) * (p : Int) := by rw [Int.natCast_mul]
        rw [hcast]
        exact Int.mul_ne_zero hpne hpne)
    have hbcast : (b : Int) = U.x % ((p * p : Nat) : Int) :=
      Int.toNat_of_nonneg hb_nonneg
    have hbmod_pos : 0 < b % p := hb_props.2.1
    have hroot_b : (chebT q ((b % p : Nat) : Int)) % (p : Int) = 0 := hb_props.2.2.1
    have hp_dvd_p2 : ((p : Int)) ∣ ((p * p : Nat) : Int) := by
      rw [Int.natCast_mul]
      exact ⟨(p : Int), by rw [Int.mul_comm]⟩
    have hpx_not : ¬ ((p : Int) ∣ U.x) := by
      intro hpx
      have hUmod0 : U.x % (p : Int) = 0 := Int.emod_eq_zero_of_dvd hpx
      have hem := Int.emod_emod_of_dvd U.x (m := (p : Int))
        (k := ((p * p : Nat) : Int)) hp_dvd_p2
      have hbmod0 : (b : Int) % (p : Int) = 0 := by
        rw [hbcast, hem, hUmod0]
      have hbnat0 : ((b % p : Nat) : Int) = 0 := by
        rw [Int.natCast_emod]
        exact hbmod0
      have hnat0 : b % p = 0 := by exact_mod_cast hbnat0
      omega
    have hUmod : U.x % (p : Int) = ((b % p : Nat) : Int) := by
      have hem := Int.emod_emod_of_dvd U.x (m := (p : Int))
        (k := ((p * p : Nat) : Int)) hp_dvd_p2
      rw [← hem, ← hbcast, Int.natCast_emod]
    have hTq_mod : (chebT q U.x) % (p : Int) = 0 := by
      have hbmod_lt_nat : b % p < p := Nat.mod_lt b hp_pos
      have hlt : ((b % p : Nat) : Int) < (p : Int) := by exact_mod_cast hbmod_lt_nat
      have hnon : (0 : Int) ≤ ((b % p : Nat) : Int) := by omega
      have hUmod' : U.x % (p : Int) = (((b % p : Nat) : Int)) % (p : Int) := by
        rw [Int.emod_eq_of_lt hnon hlt]
        exact hUmod
      have hcong := chebT_mod_congr p hUmod' q
      rw [hroot_b] at hcong
      exact hcong
    have hp_dvd_Tq : ((p : Int)) ∣ (PellUnit.pow U q).x := by
      rw [(PellUnit.pow_x_eq_chebT U q).1]
      exact Int.dvd_of_emod_eq_zero hTq_mod
    have hnd : ¬ (((p : Int) ^ 2) ∣ (chebT p U.x - U.x)) :=
      not_wieferich_of_mem_B_list hp hbmem (D := D) (U := U) hbcast
    have hpair := pell_non_wieferich_of_chebT_mod_sq hp hpodd (D := D) U hpx_not hnd
    refine ⟨hp_dvd_Tq, hpx_not, hpair, ?_⟩
    intro n hn
    have hyn : ¬ (((p : Int) ^ 2) ∣ (PellUnit.pow U n).y) := by
      rcases hn with rfl | rfl
      · exact hpair.1
      · exact hpair.2
    intro hboth
    exact hyn hboth.1

#print axioms chebT_shift_mod_sq
#print axioms chebT_mod_prime
#print axioms pell_non_wieferich_of_chebT_mod_sq
#print axioms split_lift_classes_card_ge
#print axioms p364_split_lift_classes_unified
