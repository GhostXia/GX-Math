/-!
# 016. Odd Chebyshev-Pell Factorizations, Middle-Term Congruences, and Genus Obstructions

Self-contained pure Lean 4.36.0 proof file (zero external dependencies, zero `sorry`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).

Mechanically verifies three structural results for Erdős Problem #364:
  1. Odd-index Chebyshev-Pell endpoint square factorization:
       pellX d a b (2k+1) - 1 = (a - 1) * S_k(a)^2
       pellX d a b (2k+1) + 1 = (a + 1) * R_k(a)^2
  2. Odd-index Chebyshev middle-term quotient & mod-a^2 congruence:
       chebT a (2k+1) = a * W_k(a)
       a^2 ∣ (W_k(a) - (-1)^k * (2k+1))
     plus the mod-64 non-square obstruction for m = 3 when 4 ∣ a.
  3. Unconditional Genus / Quadratic Residue Obstruction on b*s^2 - a*r^2 = 2
     and on the cubic endpoint equation b^3*t^2 - a^3*s^2 = 2:
       ∀ p ∣ a, ∃ u, p ∣ (u^2 - 2*b)
       ∀ q ∣ b, ∃ v, q ∣ (v^2 + 2*a)
-/

namespace ChebyshevGenus

/-- Standard Pell recurrence (x_n, y_n) for (a + b√d)^n. -/
def pellPair (d a b : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 =>
    let (x, y) := pellPair d a b n
    (a * x + d * b * y, b * x + a * y)

def pellX (d a b : Int) (n : Nat) : Int := (pellPair d a b n).1
def pellY (d a b : Int) (n : Nat) : Int := (pellPair d a b n).2

/-- Chebyshev polynomial T_n(x) via integer recurrence. -/
def chebT (x : Int) : Nat → Int
  | 0 => 1
  | 1 => x
  | n + 2 => 2 * x * chebT x (n + 1) - chebT x n

/-- Auxiliary square-root sequence S_k(x) for T_{2k+1}(x) - 1 = (x - 1) * S_k(x)^2. -/
def chebS (x : Int) : Nat → Int
  | 0 => 1
  | 1 => 2 * x + 1
  | k + 2 => 2 * x * chebS x (k + 1) - chebS x k

/-- Auxiliary square-root sequence R_k(x) for T_{2k+1}(x) + 1 = (x + 1) * R_k(x)^2. -/
def chebR (x : Int) : Nat → Int
  | 0 => 1
  | 1 => 2 * x - 1
  | k + 2 => 2 * x * chebR x (k + 1) - chebR x k

/-- Odd Chebyshev middle quotient W_k(x) = T_{2k+1}(x) / x. -/
def chebW (x : Int) : Nat → Int
  | 0 => 1
  | 1 => 4 * x * x - 3
  | k + 2 => (4 * x * x - 2) * chebW x (k + 1) - chebW x k

/-- Bridge: when a^2 - d*b^2 = 1, pellX satisfies the Chebyshev recurrence. -/
theorem pellX_step2 (d a b : Int) (h : a * a - d * b * b = 1) (n : Nat) :
    pellX d a b (n + 2) = 2 * a * pellX d a b (n + 1) - pellX d a b n := by
  simp only [pellX, pellPair]
  have hdb : d * b * b = a * a - 1 := by omega
  grind

theorem pellX_eq_chebT (d a b : Int) (h : a * a - d * b * b = 1) :
    ∀ n : Nat, pellX d a b n = chebT a n
  | 0 => rfl
  | 1 => by simp [pellX, pellPair, chebT]
  | n + 2 => by
    rw [pellX_step2 d a b h n, chebT, pellX_eq_chebT d a b h (n + 1), pellX_eq_chebT d a b h n]

/-- Two-step odd recurrence for chebT: T_{2k+5} = (4x^2 - 2) T_{2k+3} - T_{2k+1}. -/
theorem chebT_odd_step (x : Int) (n : Nat) :
    chebT x (n + 4) = (4 * x * x - 2) * chebT x (n + 2) - chebT x n := by
  have h1 : chebT x (n + 4) = 2 * x * chebT x (n + 3) - chebT x (n + 2) := rfl
  have h2 : chebT x (n + 3) = 2 * x * chebT x (n + 2) - chebT x (n + 1) := rfl
  have h3 : chebT x (n + 2) = 2 * x * chebT x (n + 1) - chebT x n := rfl
  grind

/-- Cassini-type invariant for chebS: S_{k+1}^2 - 2x S_{k+1} S_k + S_k^2 = 2(x + 1). -/
theorem chebS_cassini (x : Int) : ∀ k : Nat,
    chebS x (k + 1) * chebS x (k + 1) - 2 * x * chebS x (k + 1) * chebS x k + chebS x k * chebS x k
      = 2 * (x + 1)
  | 0 => by simp [chebS]; grind
  | k + 1 => by
    have ih := chebS_cassini x k
    have hstep : chebS x (k + 2) = 2 * x * chebS x (k + 1) - chebS x k := rfl
    grind

/-- Cassini-type invariant for chebR: R_{k+1}^2 - 2x R_{k+1} R_k + R_k^2 = -2(x - 1). -/
theorem chebR_cassini (x : Int) : ∀ k : Nat,
    chebR x (k + 1) * chebR x (k + 1) - 2 * x * chebR x (k + 1) * chebR x k + chebR x k * chebR x k
      = -2 * (x - 1)
  | 0 => by simp [chebR]; grind
  | k + 1 => by
    have ih := chebR_cassini x k
    have hstep : chebR x (k + 2) = 2 * x * chebR x (k + 1) - chebR x k := rfl
    grind

theorem chebS_sq_step (x : Int) (k : Nat) :
    chebS x (k + 2) * chebS x (k + 2) =
      (4 * x * x - 2) * (chebS x (k + 1) * chebS x (k + 1)) -
      chebS x k * chebS x k + 4 * (x + 1) := by
  have hS : chebS x (k + 2) = 2 * x * chebS x (k + 1) - chebS x k := rfl
  have hC := chebS_cassini x k
  grind

theorem chebR_sq_step (x : Int) (k : Nat) :
    chebR x (k + 2) * chebR x (k + 2) =
      (4 * x * x - 2) * (chebR x (k + 1) * chebR x (k + 1)) -
      chebR x k * chebR x k - 4 * (x - 1) := by
  have hR : chebR x (k + 2) = 2 * x * chebR x (k + 1) - chebR x k := rfl
  have hC := chebR_cassini x k
  grind

/-- Odd Chebyshev endpoint square factorization (minus side):
    T_{2k+1}(x) - 1 = (x - 1) * S_k(x)^2. -/
theorem chebT_odd_sub_one (x : Int) : ∀ k : Nat,
    chebT x (2 * k + 1) - 1 = (x - 1) * (chebS x k * chebS x k)
  | 0 => by simp [chebT, chebS]
  | 1 => by
    show chebT x 3 - 1 = (x - 1) * (chebS x 1 * chebS x 1)
    simp [chebT, chebS]; grind
  | k + 2 => by
    have ih0 := chebT_odd_sub_one x k
    have ih1 := chebT_odd_sub_one x (k + 1)
    have hT : chebT x (2 * (k + 2) + 1) =
        (4 * x * x - 2) * chebT x (2 * (k + 1) + 1) - chebT x (2 * k + 1) := by
      have := chebT_odd_step x (2 * k + 1)
      have e1 : 2 * k + 1 + 4 = 2 * (k + 2) + 1 := by omega
      have e2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
      rw [e1, e2] at this
      exact this
    have hSsq := chebS_sq_step x k
    grind

/-- Odd Chebyshev endpoint square factorization (plus side):
    T_{2k+1}(x) + 1 = (x + 1) * R_k(x)^2. -/
theorem chebT_odd_add_one (x : Int) : ∀ k : Nat,
    chebT x (2 * k + 1) + 1 = (x + 1) * (chebR x k * chebR x k)
  | 0 => by simp [chebT, chebR]
  | 1 => by
    show chebT x 3 + 1 = (x + 1) * (chebR x 1 * chebR x 1)
    simp [chebT, chebR]; grind
  | k + 2 => by
    have ih0 := chebT_odd_add_one x k
    have ih1 := chebT_odd_add_one x (k + 1)
    have hT : chebT x (2 * (k + 2) + 1) =
        (4 * x * x - 2) * chebT x (2 * (k + 1) + 1) - chebT x (2 * k + 1) := by
      have := chebT_odd_step x (2 * k + 1)
      have e1 : 2 * k + 1 + 4 = 2 * (k + 2) + 1 := by omega
      have e2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
      rw [e1, e2] at this
      exact this
    have hRsq := chebR_sq_step x k
    grind

/-- Corollary directly for Pell orbits: for any odd m = 2k+1, X - 1 and X + 1
    differ from a0 - 1 and a0 + 1 by exact integer squares. -/
theorem pell_odd_endpoint_squares (d a b : Int) (h : a * a - d * b * b = 1) (k : Nat) :
    pellX d a b (2 * k + 1) - 1 = (a - 1) * (chebS a k * chebS a k) ∧
    pellX d a b (2 * k + 1) + 1 = (a + 1) * (chebR a k * chebR a k) := by
  rw [pellX_eq_chebT d a b h]
  exact ⟨chebT_odd_sub_one a k, chebT_odd_add_one a k⟩

/-- Odd Chebyshev middle-term factorization: T_{2k+1}(x) = x * W_k(x). -/
theorem chebT_odd_eq_mul_W (x : Int) : ∀ k : Nat,
    chebT x (2 * k + 1) = x * chebW x k
  | 0 => by simp [chebT, chebW]
  | 1 => by
    show chebT x 3 = x * chebW x 1
    simp [chebT, chebW]; grind
  | k + 2 => by
    have ih0 := chebT_odd_eq_mul_W x k
    have ih1 := chebT_odd_eq_mul_W x (k + 1)
    have hT : chebT x (2 * (k + 2) + 1) =
        (4 * x * x - 2) * chebT x (2 * (k + 1) + 1) - chebT x (2 * k + 1) := by
      have := chebT_odd_step x (2 * k + 1)
      have e1 : 2 * k + 1 + 4 = 2 * (k + 2) + 1 := by omega
      have e2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
      rw [e1, e2] at this
      exact this
    have hW : chebW x (k + 2) = (4 * x * x - 2) * chebW x (k + 1) - chebW x k := rfl
    grind

/-- Alternating sign (-1)^k as an integer. -/
def altSign : Nat → Int
  | 0 => 1
  | k + 1 => -altSign k

/-- Exact mod-x^2 congruence for the middle-term quotient:
    x^2 ∣ (W_k(x) - (-1)^k * (2k + 1)). -/
theorem chebW_mod_sq (x : Int) : ∀ k : Nat,
    (x * x) ∣ (chebW x k - altSign k * (2 * (k : Int) + 1))
  | 0 => by
    refine ⟨0, ?_⟩
    simp [chebW, altSign]
  | 1 => by
    refine ⟨4, ?_⟩
    simp [chebW, altSign]; grind
  | k + 2 => by
    obtain ⟨q0, hq0⟩ := chebW_mod_sq x k
    obtain ⟨q1, hq1⟩ := chebW_mod_sq x (k + 1)
    have hW : chebW x (k + 2) = (4 * x * x - 2) * chebW x (k + 1) - chebW x k := rfl
    have hA1 : altSign (k + 1) = -altSign k := rfl
    have hA2 : altSign (k + 2) = altSign k := by simp [altSign]
    refine ⟨4 * chebW x (k + 1) - 2 * q1 - q0, ?_⟩
    grind

/-- For m = 3 (k = 1) and 4 ∣ a0, the middle quotient W_1(a0) = 4*a0^2 - 3 satisfies
    W_1(a0) ≡ 61 (mod 64), and in particular is NEVER a perfect square. -/
theorem chebW_three_not_square (a0 : Int) (h4 : (4 : Int) ∣ a0) :
    (64 : Int) ∣ (chebW a0 1 + 3) ∧ ¬ ∃ w : Int, chebW a0 1 = w * w := by
  obtain ⟨m, hm⟩ := h4
  constructor
  · refine ⟨m * m, ?_⟩
    simp only [chebW, hm]; grind
  · rintro ⟨w, hw⟩
    have h64 : chebW a0 1 = 8 * (8 * (m * m) - 1) + 5 := by
      simp only [chebW, hm]; grind
    have hmod : (chebW a0 1) % 8 = 5 := by omega
    have hwmod : (w * w) % 8 = 0 ∨ (w * w) % 8 = 1 ∨ (w * w) % 8 = 4 := by
      have h8 : w % 8 = 0 ∨ w % 8 = 1 ∨ w % 8 = 2 ∨ w % 8 = 3 ∨
                w % 8 = 4 ∨ w % 8 = 5 ∨ w % 8 = 6 ∨ w % 8 = 7 := by omega
      have hmul : (w * w) % 8 = ((w % 8) * (w % 8)) % 8 := by
        rw [Int.mul_emod]
      rcases h8 with h | h | h | h | h | h | h | h <;> rw [hmul, h] <;> omega
    omega

/-- Unconditional Genus / Quadratic Residue Obstruction for the ambiguous equation
    b * s^2 - a * r^2 = 2:
      - 2*b is a quadratic residue modulo every divisor p ∣ a;
      - -2*a is a quadratic residue modulo every divisor q ∣ b. -/
theorem genus_obstruction_ambiguous (a b r s : Int) (heq : b * s * s - a * r * r = 2) :
    (∀ p : Int, p ∣ a → ∃ u : Int, p ∣ (u * u - 2 * b)) ∧
    (∀ q : Int, q ∣ b → ∃ v : Int, q ∣ (v * v + 2 * a)) := by
  constructor
  · intro p ⟨k, hk⟩
    refine ⟨b * s, k * b * r * r, ?_⟩
    grind
  · intro q ⟨k, hk⟩
    refine ⟨a * r, k * a * s * s, ?_⟩
    grind

/-- Direct version for the cubic endpoint equation b^3 * t^2 - a^3 * s^2 = 2:
    every divisor p ∣ a has 2*b as a square mod p,
    every divisor q ∣ b has -2*a as a square mod q. -/
theorem genus_obstruction_cubePair (a b s t : Int)
    (heq : b * b * b * t * t - a * a * a * s * s = 2) :
    (∀ p : Int, p ∣ a → ∃ u : Int, p ∣ (u * u - 2 * b)) ∧
    (∀ q : Int, q ∣ b → ∃ v : Int, q ∣ (v * v + 2 * a)) := by
  have h : b * (b * t) * (b * t) - a * (a * s) * (a * s) = 2 := by grind
  exact genus_obstruction_ambiguous a b (a * s) (b * t) h

#print axioms pellX_eq_chebT
#print axioms chebT_odd_sub_one
#print axioms chebT_odd_add_one
#print axioms pell_odd_endpoint_squares
#print axioms chebT_odd_eq_mul_W
#print axioms chebW_mod_sq
#print axioms chebW_three_not_square
#print axioms genus_obstruction_ambiguous
#print axioms genus_obstruction_cubePair

end ChebyshevGenus
