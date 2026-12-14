/-!
# 017. Universal Middle-Term Mod-8 Non-Square Obstruction and Endpoint-Factor Congruences

Self-contained pure Lean 4.36.0 proof file (zero external dependencies, zero `sorry`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).

Extends entry 016 (`ChebyshevGenus.lean`) with seven kernel-verified theorems:
  1. `chebW_mod_eight_not_square`: for ANY odd index m = 2k+1 with m ≡ 3 or 5 (mod 8)
     and 4 ∣ a0, W_k(a0) ≡ 5 (mod 8), so W_k(a0) is NEVER a perfect square.
  2. `chebS_mod_sub_one` & `chebR_mod_add_one`:
       (a0 - 1) ∣ (S_k(a0) - (2k + 1))
       (a0 + 1) ∣ (R_k(a0) - (-1)^k * (2k + 1))
  3. `dvd_chebS_iff_of_dvd_sub_one` & `dvd_chebR_iff_of_dvd_add_one`:
       ∀ p ∣ (a0 - 1), p ∣ S_k(a0) ↔ p ∣ (2k + 1)
       ∀ q ∣ (a0 + 1), q ∣ R_k(a0) ↔ q ∣ (2k + 1)
  4. `chebS_odd` & `chebR_odd`: S_k(x) and R_k(x) are unconditionally odd.
-/

namespace ChebyshevTier1

def chebS (x : Int) : Nat → Int
  | 0 => 1
  | 1 => 2 * x + 1
  | k + 2 => 2 * x * chebS x (k + 1) - chebS x k

def chebR (x : Int) : Nat → Int
  | 0 => 1
  | 1 => 2 * x - 1
  | k + 2 => 2 * x * chebR x (k + 1) - chebR x k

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

private theorem altSign_even_odd : ∀ k : Nat,
    (k % 2 = 0 → altSign k = 1) ∧ (k % 2 = 1 → altSign k = -1)
  | 0 => ⟨fun _ => rfl, fun h => by omega⟩
  | k + 1 => by
    obtain ⟨he, ho⟩ := altSign_even_odd k
    constructor
    · intro h
      have hk : k % 2 = 1 := by omega
      simp [altSign, ho hk]
    · intro h
      have hk : k % 2 = 0 := by omega
      simp [altSign, he hk]

private theorem sq_mod8 (w : Int) :
    (w * w) % 8 = 0 ∨ (w * w) % 8 = 1 ∨ (w * w) % 8 = 4 := by
  have h8 : w % 8 = 0 ∨ w % 8 = 1 ∨ w % 8 = 2 ∨ w % 8 = 3 ∨
            w % 8 = 4 ∨ w % 8 = 5 ∨ w % 8 = 6 ∨ w % 8 = 7 := by omega
  have hmul : (w * w) % 8 = ((w % 8) * (w % 8)) % 8 := by rw [Int.mul_emod]
  rcases h8 with h | h | h | h | h | h | h | h <;> rw [hmul, h] <;> omega

/-- Universal non-square theorem for middle-term Chebyshev quotients:
    Whenever 4 ∣ a0 and m = 2k + 1 satisfies m ≡ 3 or 5 (mod 8),
    W_k(a0) ≡ 5 (mod 8), hence W_k(a0) is NEVER a perfect square. -/
theorem chebW_mod_eight_not_square (a0 : Int) (h4 : (4 : Int) ∣ a0) (k : Nat)
    (hm : (2 * k + 1) % 8 = 3 ∨ (2 * k + 1) % 8 = 5) :
    (chebW a0 k) % 8 = 5 ∧ ¬ ∃ w : Int, chebW a0 k = w * w := by
  obtain ⟨u, hu⟩ := h4
  obtain ⟨q, hq⟩ := chebW_mod_sq a0 k
  have h16 : chebW a0 k = altSign k * (2 * (k : Int) + 1) + 16 * (u * u * q) := by
    rw [hu] at hq
    grind
  have hmod : (chebW a0 k) % 8 = 5 := by
    rcases hm with h3 | h5
    · have hk : k % 2 = 1 := by omega
      have hs : altSign k = -1 := (altSign_even_odd k).2 hk
      rw [hs] at h16
      omega
    · have hk : k % 2 = 0 := by omega
      have hs : altSign k = 1 := (altSign_even_odd k).1 hk
      rw [hs] at h16
      omega
  refine ⟨hmod, ?_⟩
  rintro ⟨w, hw⟩
  have := sq_mod8 w
  omega

/-- Exact congruence for S_k(x) modulo (x - 1):
    (x - 1) ∣ (S_k(x) - (2k + 1)). -/
theorem chebS_mod_sub_one (x : Int) : ∀ k : Nat,
    (x - 1) ∣ (chebS x k - (2 * (k : Int) + 1))
  | 0 => ⟨0, by simp [chebS]⟩
  | 1 => ⟨2, by simp [chebS]; grind⟩
  | k + 2 => by
    obtain ⟨q0, hq0⟩ := chebS_mod_sub_one x k
    obtain ⟨q1, hq1⟩ := chebS_mod_sub_one x (k + 1)
    have hS : chebS x (k + 2) = 2 * x * chebS x (k + 1) - chebS x k := rfl
    refine ⟨2 * chebS x (k + 1) + 2 * q1 - q0, ?_⟩
    grind

/-- Exact congruence for R_k(x) modulo (x + 1):
    (x + 1) ∣ (R_k(x) - (-1)^k * (2k + 1)). -/
theorem chebR_mod_add_one (x : Int) : ∀ k : Nat,
    (x + 1) ∣ (chebR x k - altSign k * (2 * (k : Int) + 1))
  | 0 => ⟨0, by simp [chebR, altSign]⟩
  | 1 => ⟨2, by simp [chebR, altSign]; grind⟩
  | k + 2 => by
    obtain ⟨q0, hq0⟩ := chebR_mod_add_one x k
    obtain ⟨q1, hq1⟩ := chebR_mod_add_one x (k + 1)
    have hR : chebR x (k + 2) = 2 * x * chebR x (k + 1) - chebR x k := rfl
    have hA1 : altSign (k + 1) = -altSign k := rfl
    have hA2 : altSign (k + 2) = altSign k := by simp [altSign]
    refine ⟨2 * chebR x (k + 1) - 2 * q1 - q0, ?_⟩
    grind

/-- Consequence: for any divisor p ∣ (x - 1), p ∣ S_k(x) ↔ p ∣ (2k + 1). -/
theorem dvd_chebS_iff_of_dvd_sub_one (x p : Int) (k : Nat) (hp : p ∣ (x - 1)) :
    p ∣ chebS x k ↔ p ∣ (2 * (k : Int) + 1) := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨q, hq⟩ := chebS_mod_sub_one x k
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r - c * q, ?_⟩
    grind
  · rintro ⟨r, hr⟩
    refine ⟨r + c * q, ?_⟩
    grind

/-- Consequence: for any divisor q ∣ (x + 1), q ∣ R_k(x) ↔ q ∣ (2k + 1). -/
theorem dvd_chebR_iff_of_dvd_add_one (x q : Int) (k : Nat) (hq : q ∣ (x + 1)) :
    q ∣ chebR x k ↔ q ∣ (2 * (k : Int) + 1) := by
  obtain ⟨c, hc⟩ := hq
  obtain ⟨t, ht⟩ := chebR_mod_add_one x k
  have hsign : altSign k = 1 ∨ altSign k = -1 := by
    by_cases hk : k % 2 = 0
    · exact Or.inl ((altSign_even_odd k).1 hk)
    · exact Or.inr ((altSign_even_odd k).2 (by omega))
  rcases hsign with hs | hs
  · rw [hs] at ht
    constructor
    · rintro ⟨r, hr⟩; refine ⟨r - c * t, ?_⟩; grind
    · rintro ⟨r, hr⟩; refine ⟨r + c * t, ?_⟩; grind
  · rw [hs] at ht
    constructor
    · rintro ⟨r, hr⟩; refine ⟨c * t - r, ?_⟩; grind
    · rintro ⟨r, hr⟩; refine ⟨c * t - r, ?_⟩; grind

/-- S_k(x) and R_k(x) are unconditionally odd for every integer x and k : Nat. -/
theorem chebS_odd (x : Int) : ∀ k : Nat, (chebS x k) % 2 = 1
  | 0 => by simp [chebS]
  | 1 => by simp [chebS]
  | k + 2 => by
    have ih0 := chebS_odd x k
    have hS : chebS x (k + 2) = 2 * (x * chebS x (k + 1)) - chebS x k := by
      show 2 * x * chebS x (k + 1) - chebS x k = _; grind
    omega

theorem chebR_odd (x : Int) : ∀ k : Nat, (chebR x k) % 2 = 1
  | 0 => by simp [chebR]
  | 1 => by simp [chebR]
  | k + 2 => by
    have ih0 := chebR_odd x k
    have hR : chebR x (k + 2) = 2 * (x * chebR x (k + 1)) - chebR x k := by
      show 2 * x * chebR x (k + 1) - chebR x k = _; grind
    omega

#print axioms chebW_mod_eight_not_square
#print axioms chebS_mod_sub_one
#print axioms chebR_mod_add_one
#print axioms dvd_chebS_iff_of_dvd_sub_one
#print axioms dvd_chebR_iff_of_dvd_add_one
#print axioms chebS_odd
#print axioms chebR_odd

end ChebyshevTier1
