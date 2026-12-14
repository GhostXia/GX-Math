/-!
# 021. Complete Unified Mod-8 Dichotomy Law for t + √2 = α^3 * β^2 (All v2 : Int)

Self-contained pure Lean 4.36.0 proof file (zero external dependencies, zero `sorry`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).

Proves unconditionally for EVERY solution of t + √2 = α^3 * β^2
(with u1 = α.re, v1 = α.im, u2 = β.re odd, and v2 = β.im ANY integer):
  1. `v1 % 4 = 1` unconditionally (both even and odd v2).
  2. `v2 % 2 = 0 → (t + u1) % 8 = 0`
  3. `v2 % 2 = 1 → (t - u1) % 8 = 0`
  4. `zsqrt2_unified_dichotomy`:
       (t % 8 = 1 ∨ t % 8 = 7) ↔ (u1 % 8 = 1 ∨ u1 % 8 = 7)
     That is, Case 1 (16 ∣ X) vs Case 2 (8 ∥ X) depends ONLY on α.re (mod 8),
     completely independent of β.
-/

namespace ZSqrt2UnifiedMod8

private theorem odd_sq_mod8 (x : Int) (hx : x % 2 = 1) : (x * x) % 8 = 1 := by
  have h8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  have hm := Int.mul_emod x x 8
  rcases h8 with h | h | h | h <;> rw [hm, h] <;> omega

private theorem aux_A8 (u1 v1 q1 q2 : Int) (hq1 : u1 * u1 = 8 * q1 + 1) (hq2 : v1 * v1 = 8 * q2 + 1) :
    u1 * (u1 * u1 + 6 * v1 * v1) + u1 = 8 * (u1 * (q1 + 6 * q2 + 1)) := by
  have h6 : 6 * v1 * v1 = 6 * (v1 * v1) := by grind
  rw [h6, hq1, hq2]; grind

private theorem aux_B4 (u1 v1 q1 q2 : Int) (hq1 : u1 * u1 = 8 * q1 + 1) (hq2 : v1 * v1 = 8 * q2 + 1) :
    v1 * (3 * u1 * u1 + 2 * v1 * v1) - v1 = 4 * (v1 * (6 * q1 + 4 * q2 + 1)) := by
  have h3 : 3 * u1 * u1 = 3 * (u1 * u1) := by grind
  have h2 : 2 * v1 * v1 = 2 * (v1 * v1) := by grind
  rw [h3, h2, hq1, hq2]; grind

private theorem aux_odd_prod_mod4 (x y : Int) (hx : x % 2 = 1) (hy : y % 2 = 1) :
    (2 * x * y) % 4 = 2 := by
  have h1 : ∃ a, x = 2 * a + 1 := ⟨x / 2, by omega⟩
  have h2 : ∃ b, y = 2 * b + 1 := ⟨y / 2, by omega⟩
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have : 2 * x * y = 4 * (2 * a * b + a + b) + 2 := by rw [ha, hb]; grind
  omega

/-- Odd-v2 case: v1 ≡ 1 (mod 4) AND t ≡ +u1 (mod 8). -/
theorem zsqrt2_t_mod8_of_odd_im (t u1 v1 u2 v2 : Int)
    (hu1 : u1 % 2 = 1) (hv1 : v1 % 2 = 1) (hu2 : u2 % 2 = 1) (hv2 : v2 % 2 = 1)
    (ht : t = (u1 * (u1 * u1 + 6 * v1 * v1)) * (u2 * u2 + 2 * v2 * v2) +
              2 * (v1 * (3 * u1 * u1 + 2 * v1 * v1)) * (2 * u2 * v2))
    (h1 : (u1 * (u1 * u1 + 6 * v1 * v1)) * (2 * u2 * v2) +
          (v1 * (3 * u1 * u1 + 2 * v1 * v1)) * (u2 * u2 + 2 * v2 * v2) = 1) :
    v1 % 4 = 1 ∧ (t - u1) % 8 = 0 := by
  have hu1_sq : (u1 * u1) % 8 = 1 := odd_sq_mod8 u1 hu1
  have hv1_sq : (v1 * v1) % 8 = 1 := odd_sq_mod8 v1 hv1
  have hu2_sq : (u2 * u2) % 8 = 1 := odd_sq_mod8 u2 hu2
  have hv2_sq : (v2 * v2) % 8 = 1 := odd_sq_mod8 v2 hv2
  have hC8 : (u2 * u2 + 2 * v2 * v2) % 8 = 3 := by
    have : 2 * v2 * v2 = 2 * (v2 * v2) := by grind
    omega
  have hD4 : (2 * u2 * v2) % 4 = 2 := aux_odd_prod_mod4 u2 v2 hu2 hv2
  have hA8 : (u1 * (u1 * u1 + 6 * v1 * v1) + u1) % 8 = 0 := by
    have := aux_A8 u1 v1 ((u1 * u1) / 8) ((v1 * v1) / 8) (by omega) (by omega)
    omega
  have hB4 : (v1 * (3 * u1 * u1 + 2 * v1 * v1) - v1) % 4 = 0 := by
    have := aux_B4 u1 v1 ((u1 * u1) / 8) ((v1 * v1) / 8) (by omega) (by omega)
    omega
  obtain ⟨qA, hqA⟩ : ∃ qA, u1 * (u1 * u1 + 6 * v1 * v1) = 8 * qA - u1 :=
    ⟨(u1 * (u1 * u1 + 6 * v1 * v1) + u1) / 8, by omega⟩
  obtain ⟨qB, hqB⟩ : ∃ qB, v1 * (3 * u1 * u1 + 2 * v1 * v1) = v1 + 4 * qB :=
    ⟨(v1 * (3 * u1 * u1 + 2 * v1 * v1) - v1) / 4, by omega⟩
  obtain ⟨qC, hqC⟩ : ∃ qC, u2 * u2 + 2 * v2 * v2 = 8 * qC + 3 :=
    ⟨(u2 * u2 + 2 * v2 * v2) / 8, by omega⟩
  obtain ⟨qD, hqD⟩ : ∃ qD, 2 * u2 * v2 = 4 * qD + 2 :=
    ⟨(2 * u2 * v2) / 4, by omega⟩
  have hv1_4 : v1 % 4 = 1 := by
    rw [hqA, hqB, hqC, hqD] at h1
    obtain ⟨m1, hm1⟩ : ∃ m1, u1 = 2 * m1 + 1 := ⟨u1 / 2, by omega⟩
    rw [hm1] at h1
    have h4 : (8 * qA - (2 * m1 + 1)) * (4 * qD + 2) + (v1 + 4 * qB) * (8 * qC + 3) =
              3 * v1 - 2 + 4 * (8 * qA * qD + 4 * qA - 2 * m1 * qD - qD - m1 +
                                2 * v1 * qC + 8 * qB * qC + 3 * qB) := by grind
    omega
  have ht8 : (t - u1) % 8 = 0 := by
    rw [hqA, hqB, hqC, hqD] at ht
    obtain ⟨m1, hm1⟩ : ∃ m1, u1 = 2 * m1 + 1 := ⟨u1 / 2, by omega⟩
    obtain ⟨n1, hn1⟩ : ∃ n1, v1 = 2 * n1 + 1 := ⟨v1 / 2, by omega⟩
    rw [hm1, hn1] at ht
    have h8 : t - (2 * m1 + 1) =
              8 * (8 * qA * qC + 3 * qA - 2 * m1 * qC - qC - m1 +
                   2 * n1 * qD + qD + n1 + 4 * qB * qD + 2 * qB) := by
      rw [ht]; grind
    rw [hm1]
    omega
  exact ⟨hv1_4, ht8⟩

/-- Even-v2 case (included so the file is self-contained). -/
theorem zsqrt2_t_mod8_of_even_im (t u1 v1 u2 v2 : Int)
    (hu1 : u1 % 2 = 1) (hv1 : v1 % 2 = 1) (hu2 : u2 % 2 = 1) (hv2 : v2 % 2 = 0)
    (ht : t = (u1 * (u1 * u1 + 6 * v1 * v1)) * (u2 * u2 + 2 * v2 * v2) +
              2 * (v1 * (3 * u1 * u1 + 2 * v1 * v1)) * (2 * u2 * v2))
    (h1 : (u1 * (u1 * u1 + 6 * v1 * v1)) * (2 * u2 * v2) +
          (v1 * (3 * u1 * u1 + 2 * v1 * v1)) * (u2 * u2 + 2 * v2 * v2) = 1) :
    v1 % 4 = 1 ∧ (t + u1) % 8 = 0 := by
  have hu1_sq : (u1 * u1) % 8 = 1 := odd_sq_mod8 u1 hu1
  have hv1_sq : (v1 * v1) % 8 = 1 := odd_sq_mod8 v1 hv1
  have hu2_sq : (u2 * u2) % 8 = 1 := odd_sq_mod8 u2 hu2
  obtain ⟨w, hw⟩ : ∃ w, v2 = 2 * w := ⟨v2 / 2, by omega⟩
  have hC8 : (u2 * u2 + 2 * v2 * v2) % 8 = 1 := by
    have : 2 * v2 * v2 = 8 * (w * w) := by rw [hw]; grind
    omega
  have hD4 : 2 * u2 * v2 = 4 * (u2 * w) := by rw [hw]; grind
  have hA8 : (u1 * (u1 * u1 + 6 * v1 * v1) + u1) % 8 = 0 := by
    have := aux_A8 u1 v1 ((u1 * u1) / 8) ((v1 * v1) / 8) (by omega) (by omega)
    omega
  have hB4 : (v1 * (3 * u1 * u1 + 2 * v1 * v1) - v1) % 4 = 0 := by
    have := aux_B4 u1 v1 ((u1 * u1) / 8) ((v1 * v1) / 8) (by omega) (by omega)
    omega
  obtain ⟨qC, hqC⟩ : ∃ qC, u2 * u2 + 2 * v2 * v2 = 8 * qC + 1 :=
    ⟨(u2 * u2 + 2 * v2 * v2) / 8, by omega⟩
  obtain ⟨qB, hqB⟩ : ∃ qB, v1 * (3 * u1 * u1 + 2 * v1 * v1) = v1 + 4 * qB :=
    ⟨(v1 * (3 * u1 * u1 + 2 * v1 * v1) - v1) / 4, by omega⟩
  obtain ⟨qA, hqA⟩ : ∃ qA, u1 * (u1 * u1 + 6 * v1 * v1) = 8 * qA - u1 :=
    ⟨(u1 * (u1 * u1 + 6 * v1 * v1) + u1) / 8, by omega⟩
  have hv1_4 : v1 % 4 = 1 := by
    rw [hD4, hqC, hqB] at h1
    have h4 : (u1 * (u1 * u1 + 6 * v1 * v1)) * (4 * (u2 * w)) +
              (v1 + 4 * qB) * (8 * qC + 1) =
              v1 + 4 * ((u1 * (u1 * u1 + 6 * v1 * v1)) * (u2 * w) +
                        2 * v1 * qC + qB * (8 * qC + 1)) := by grind
    omega
  have ht8 : (t + u1) % 8 = 0 := by
    rw [hD4, hqC, hqA] at ht
    have h8 : t + u1 = 8 * (qA * (8 * qC + 1) - u1 * qC +
              (v1 * (3 * u1 * u1 + 2 * v1 * v1)) * (u2 * w)) := by
      rw [ht]; grind
    omega
  exact ⟨hv1_4, ht8⟩

/-- Complete Unified Mod-8 Dichotomy Law for ALL v2 : Int.
    Unconditionally:
      1. v1 % 4 = 1 (regardless of v2), AND
      2. (t ≡ ±1 mod 8) ↔ (u1 ≡ ±1 mod 8), so 16 ∣ X vs 8 ∥ X depends ONLY on u1 mod 8. -/
theorem zsqrt2_unified_dichotomy (t u1 v1 u2 v2 : Int)
    (hu1 : u1 % 2 = 1) (hv1 : v1 % 2 = 1) (hu2 : u2 % 2 = 1)
    (ht : t = (u1 * (u1 * u1 + 6 * v1 * v1)) * (u2 * u2 + 2 * v2 * v2) +
              2 * (v1 * (3 * u1 * u1 + 2 * v1 * v1)) * (2 * u2 * v2))
    (h1 : (u1 * (u1 * u1 + 6 * v1 * v1)) * (2 * u2 * v2) +
          (v1 * (3 * u1 * u1 + 2 * v1 * v1)) * (u2 * u2 + 2 * v2 * v2) = 1) :
    v1 % 4 = 1 ∧ ((t % 8 = 1 ∨ t % 8 = 7) ↔ (u1 % 8 = 1 ∨ u1 % 8 = 7)) := by
  by_cases hv2 : v2 % 2 = 0
  · obtain ⟨hv, ht8⟩ := zsqrt2_t_mod8_of_even_im t u1 v1 u2 v2 hu1 hv1 hu2 hv2 ht h1
    refine ⟨hv, by omega⟩
  · have hv2' : v2 % 2 = 1 := by omega
    obtain ⟨hv, ht8⟩ := zsqrt2_t_mod8_of_odd_im t u1 v1 u2 v2 hu1 hv1 hu2 hv2' ht h1
    refine ⟨hv, by omega⟩

#print axioms zsqrt2_t_mod8_of_odd_im
#print axioms zsqrt2_unified_dichotomy

end ZSqrt2UnifiedMod8
