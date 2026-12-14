/-!
# 018. Exact Prime-Valuation Transfer on the Middle Quotient and Mod-3 Genus Elimination

Self-contained pure Lean 4.36.0 proof file (zero external dependencies, zero `sorry`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).

1. `chebW_exact_div`: If p ∣ a0, p ∣ (2k+1), and ¬(p^2 ∣ (2k+1)), then
   p ∣ W_k(a0) ∧ ¬(p^2 ∣ W_k(a0)).
2. `not_sq_mod3`: No integer satisfies 3 ∣ (u^2 - 2).
3. `genus_kills_mod3_ambiguous` & `genus_kills_mod3_cubePair`:
   Whenever 3 ∣ a and b ≡ 1 (mod 3), neither b*s^2 - a*r^2 = 2 nor
   b^3*t^2 - a^3*s^2 = 2 has any integer solution.
4. `genus_kills_209991`: Both forced mod-8 splits of d = 209991 = 3 * 69997
   are unconditionally killed by the mod-3 genus obstruction across all odd indices m >= 1.
-/

namespace ChebyshevValuation

def chebW (x : Int) : Nat → Int
  | 0 => 1
  | 1 => 4 * x * x - 3
  | k + 2 => (4 * x * x - 2) * chebW x (k + 1) - chebW x k

def altSign : Nat → Int
  | 0 => 1
  | k + 1 => -altSign k

theorem chebW_mod_sq (x : Int) : ∀ k : Nat,
    (x * x) ∣ (chebW x k - altSign k * (2 * (k : Int) + 1))
  | 0 => ⟨0, by simp [chebW, altSign]⟩
  | 1 => ⟨4, by simp [chebW, altSign]; grind⟩
  | k + 2 => by
    obtain ⟨q0, hq0⟩ := chebW_mod_sq x k
    obtain ⟨q1, hq1⟩ := chebW_mod_sq x (k + 1)
    have hW : chebW x (k + 2) = (4 * x * x - 2) * chebW x (k + 1) - chebW x k := rfl
    have hA1 : altSign (k + 1) = -altSign k := rfl
    have hA2 : altSign (k + 2) = altSign k := by simp [altSign]
    refine ⟨4 * chebW x (k + 1) - 2 * q1 - q0, ?_⟩
    grind

private theorem altSign_cases : ∀ k : Nat, altSign k = 1 ∨ altSign k = -1
  | 0 => Or.inl rfl
  | k + 1 => by
    rcases altSign_cases k with h | h
    · exact Or.inr (by simp [altSign, h])
    · exact Or.inl (by simp [altSign, h])

/-- Exact p-adic valuation transfer on the middle-term Chebyshev quotient:
    If p ∣ a0, p ∣ (2k+1), and ¬(p*p ∣ (2k+1)), then p ∣ W_k(a0) and ¬(p*p ∣ W_k(a0)). -/
theorem chebW_exact_div (a0 p : Int) (k : Nat)
    (hpa : p ∣ a0) (hpm : p ∣ (2 * (k : Int) + 1)) (hpm2 : ¬ (p * p) ∣ (2 * (k : Int) + 1)) :
    p ∣ chebW a0 k ∧ ¬ (p * p) ∣ chebW a0 k := by
  obtain ⟨u, hu⟩ := hpa
  obtain ⟨v, hv⟩ := hpm
  obtain ⟨q, hq⟩ := chebW_mod_sq a0 k
  have hrel : chebW a0 k = altSign k * (2 * (k : Int) + 1) + (p * p) * (u * u * q) := by
    rw [hu] at hq
    grind
  constructor
  · refine ⟨altSign k * v + p * (u * u * q), ?_⟩
    rw [hv] at hrel
    grind
  · rintro ⟨w, hw⟩
    apply hpm2
    rcases altSign_cases k with hs | hs
    · refine ⟨w - u * u * q, ?_⟩
      rw [hs] at hrel
      grind
    · refine ⟨u * u * q - w, ?_⟩
      rw [hs] at hrel
      grind

/-- No integer square is congruent to 2 modulo 3. -/
theorem not_sq_mod3 (u : Int) : ¬ (3 : Int) ∣ (u * u - 2) := by
  rintro ⟨k, hk⟩
  have h3 : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  have hmul : (u * u) % 3 = ((u % 3) * (u % 3)) % 3 := by rw [Int.mul_emod]
  have hmod : (u * u) % 3 = 2 := by omega
  rcases h3 with h | h | h <;> rw [hmul, h] at hmod <;> omega

/-- Unconditional genus kill mod 3:
    Whenever 3 ∣ a and b ≡ 1 (mod 3), neither b*s^2 - a*r^2 = 2 nor
    b^3*t^2 - a^3*s^2 = 2 has any integer solution. -/
theorem genus_kills_mod3_ambiguous (a b r s : Int)
    (ha3 : (3 : Int) ∣ a) (hb1 : b % 3 = 1) :
    b * s * s - a * r * r ≠ 2 := by
  intro heq
  obtain ⟨k, hk⟩ := ha3
  have hdiv : (3 : Int) ∣ ((b * s) * (b * s) - 2) := by
    have hb : ∃ q, b = 3 * q + 1 := ⟨b / 3, by omega⟩
    obtain ⟨q, hq⟩ := hb
    refine ⟨k * b * r * r + 2 * q, ?_⟩
    grind
  exact not_sq_mod3 (b * s) hdiv

theorem genus_kills_mod3_cubePair (a b s t : Int)
    (ha3 : (3 : Int) ∣ a) (hb1 : b % 3 = 1) :
    b * b * b * t * t - a * a * a * s * s ≠ 2 := by
  intro heq
  have h : b * (b * t) * (b * t) - a * (a * s) * (a * s) = 2 := by grind
  exact genus_kills_mod3_ambiguous a b (a * s) (b * t) ha3 hb1 h

/-- Concrete instance: d = 209991 = 3 * 69997 has BOTH forced mod-8 splits
    (209991, 1) and (3, 69997) unconditionally killed by genus mod 3. -/
theorem genus_kills_209991 :
    (∀ r s : Int, 1 * s * s - 209991 * r * r ≠ 2) ∧
    (∀ r s : Int, 69997 * s * s - 3 * r * r ≠ 2) :=
  ⟨fun r s => genus_kills_mod3_ambiguous 209991 1 r s ⟨69997, by decide⟩ (by decide),
   fun r s => genus_kills_mod3_ambiguous 3 69997 r s ⟨1, by decide⟩ (by decide)⟩

#print axioms chebW_exact_div
#print axioms genus_kills_mod3_ambiguous
#print axioms genus_kills_mod3_cubePair
#print axioms genus_kills_209991

end ChebyshevValuation
