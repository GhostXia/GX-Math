/-!
# 020. Z[√2] Coupling with t ± 1, Even-Imaginary Mod-8 Law, and Mod-3/Mod-5 Exclusions

Self-contained pure Lean 4.36.0 proof file (zero external dependencies, zero `sorry`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).

1. `zsqrt2_t_pm_one`: For t = A*C + 2*B*D and A*D + B*C = 1 with
   C = u2^2 + 2*v2^2 and D = 2*u2*v2:
     t + 1 = (A + B) * ((u2 + v2)^2 + v2^2) + B * D
     t - 1 = (A - B) * ((u2 - v2)^2 + v2^2) + B * D
2. `zsqrt2_t_mod8_of_even_im`: If t + √2 = α^3 * β^2 with α.re, α.im, β.re odd
   and β.im even, then:
     α.im % 4 = 1  ∧  (t + α.re) % 8 = 0.
3. `sq_sub_two_not_dvd_3_5`: For EVERY integer t, ¬(3 ∣ (t^2 - 2)) ∧ ¬(5 ∣ (t^2 - 2)).
-/

namespace ZSqrt2Coupling

theorem zsqrt2_t_pm_one (t A B u2 v2 : Int)
    (ht : t = A * (u2 * u2 + 2 * v2 * v2) + 2 * B * (2 * u2 * v2))
    (h1 : A * (2 * u2 * v2) + B * (u2 * u2 + 2 * v2 * v2) = 1) :
    t + 1 = (A + B) * ((u2 + v2) * (u2 + v2) + v2 * v2) + B * (2 * u2 * v2) ∧
    t - 1 = (A - B) * ((u2 - v2) * (u2 - v2) + v2 * v2) + B * (2 * u2 * v2) := by
  constructor <;> grind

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
  have hv2_2 : ∃ w, v2 = 2 * w := ⟨v2 / 2, by omega⟩
  obtain ⟨w, hw⟩ := hv2_2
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
  have hv1_4 : v1 % 4 = 1 := by
    have hC4 : ∃ qC, u2 * u2 + 2 * v2 * v2 = 8 * qC + 1 := ⟨(u2 * u2 + 2 * v2 * v2) / 8, by omega⟩
    obtain ⟨qC, hqC⟩ := hC4
    have hB4' : ∃ qB, v1 * (3 * u1 * u1 + 2 * v1 * v1) = v1 + 4 * qB :=
      ⟨(v1 * (3 * u1 * u1 + 2 * v1 * v1) - v1) / 4, by omega⟩
    obtain ⟨qB, hqB⟩ := hB4'
    rw [hD4, hqC, hqB] at h1
    have h4 : (u1 * (u1 * u1 + 6 * v1 * v1)) * (4 * (u2 * w)) +
              (v1 + 4 * qB) * (8 * qC + 1) =
              v1 + 4 * ((u1 * (u1 * u1 + 6 * v1 * v1)) * (u2 * w) +
                        2 * v1 * qC + qB * (8 * qC + 1)) := by grind
    omega
  have ht8 : (t + u1) % 8 = 0 := by
    have hC8' : ∃ qC, u2 * u2 + 2 * v2 * v2 = 8 * qC + 1 := ⟨(u2 * u2 + 2 * v2 * v2) / 8, by omega⟩
    obtain ⟨qC, hqC⟩ := hC8'
    have hA8' : ∃ qA, u1 * (u1 * u1 + 6 * v1 * v1) = 8 * qA - u1 :=
      ⟨(u1 * (u1 * u1 + 6 * v1 * v1) + u1) / 8, by omega⟩
    obtain ⟨qA, hqA⟩ := hA8'
    rw [hD4, hqC, hqA] at ht
    have h8 : t + u1 = 8 * (qA * (8 * qC + 1) - u1 * qC +
              (v1 * (3 * u1 * u1 + 2 * v1 * v1)) * (u2 * w)) := by
      rw [ht]; grind
    omega
  exact ⟨hv1_4, ht8⟩

/-- In the b = 1 branch, the lower endpoint X - 1 = t^2 - 2 is NEVER divisible by 3 or 5. -/
theorem sq_sub_two_not_dvd_3_5 (t : Int) :
    ¬ ((3 : Int) ∣ (t * t - 2)) ∧ ¬ ((5 : Int) ∣ (t * t - 2)) := by
  constructor
  · rintro ⟨k, hk⟩
    have h3 : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    have hm := Int.mul_emod t t 3
    have hmod : (t * t) % 3 = 2 := by omega
    rcases h3 with h | h | h <;> rw [hm, h] at hmod <;> omega
  · rintro ⟨k, hk⟩
    have h5 : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
    have hm := Int.mul_emod t t 5
    have hmod : (t * t) % 5 = 2 := by omega
    rcases h5 with h | h | h | h | h <;> rw [hm, h] at hmod <;> omega

#print axioms zsqrt2_t_pm_one
#print axioms zsqrt2_t_mod8_of_even_im
#print axioms sq_sub_two_not_dvd_3_5

end ZSqrt2Coupling
