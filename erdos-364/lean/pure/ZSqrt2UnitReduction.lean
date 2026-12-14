/-
  Entry 025: Z[sqrt(2)] Unit Reduction and Norm-2 Pell Orbit Invariants
  Zero-dependency pure Lean 4 (no Mathlib, no sorry, standard axioms only).

  Independently formalizes two structural descent tools for the genus-immune
  `b = 1` branch (`t^2 = a^3 s^2 + 2`, cf. Entries 019–022 and ProofMesh
  `L-erdos-p364` nodes `p364_neg_unit_reduce_norm` and `p364_sq_orbit`):

  Main theorems:
  1. `zsqrt2_unit_reduce_norm`: Given `d > 0`, `y : Int` with `d ∣ y^2 - 2`, and
       `(a, b)` with `a^2 - 2 b^2 = d` and `d ∣ a - y b`, there exists a reduced
       representative `(r, s)` satisfying:
         `0 < r`, `r^2 - 2 s^2 = d`, `2 s^2 ≤ d`, `r^2 ≤ 2 d`, and `d ∣ r - y s`.
  2. `norm2_orbit_eq`: The Norm-2 Pell orbit map
       `step (u v) (x, y) = ((d v^2 + 1) x + d u v y, u v x + (d v^2 + 1) y)`
       preserves `x^2 - d y^2 = 2` for every iterate `n : Nat`.
  3. `norm2_orbit_y_mod`: Along the Norm-2 Pell orbit starting from `(u, v)`,
       the second coordinate `y_n` satisfies `y_n ≡ (2 n + 1) v (mod d v^2)`
       (in particular `d ∣ y_n ↔ d ∣ (2 n + 1) v` whenever `d ∣ d v^2`).
  4. `b1_norm2_unit_reduction`: Direct application of `zsqrt2_unit_reduce_norm`
       to any `b = 1` cube-pair endpoint `t^2 = a^3 s^2 + 2` (yielding a reduced
       `Z[sqrt(2)]` norm representative for any divisor `d ∣ a^3 s^2` represented
       in `Z[sqrt(2)]`).
-/

namespace ZSqrt2UnitReduction

theorem int_sq (z : Int) : z ^ 2 = z * z := by
  simp [Int.pow_succ, Int.pow_zero]

/-! ### 1. Unit Reduction in `Z[sqrt(2)]` (`2 s^2 ≤ d` and `r^2 ≤ 2 d`) -/

/-- Multiplying `(a + b √2)` by `(3 - 2 √2)` or `(3 + 2 √2)` preserves `a^2 - 2 b^2 = d`
    and the congruence `d ∣ a - y b` whenever `d ∣ y^2 - 2`. -/
theorem unit_step_neg_inv {d y a b : Int}
    (hy : d ∣ y ^ 2 - 2) (hnorm : a ^ 2 - 2 * b ^ 2 = d) (hcong : d ∣ a - y * b) :
    (3 * a - 4 * b) ^ 2 - 2 * (3 * b - 2 * a) ^ 2 = d ∧
    d ∣ (3 * a - 4 * b) - y * (3 * b - 2 * a) := by
  constructor
  · rw [int_sq, int_sq] at hnorm ⊢; grind
  · rcases hy with ⟨k1, hk1⟩
    rcases hcong with ⟨k2, hk2⟩
    refine ⟨3 * k2 + 2 * (y * k2 + k1 * b), ?_⟩
    rw [int_sq] at hk1
    grind

theorem unit_step_pos_inv {d y a b : Int}
    (hy : d ∣ y ^ 2 - 2) (hnorm : a ^ 2 - 2 * b ^ 2 = d) (hcong : d ∣ a - y * b) :
    (3 * a + 4 * b) ^ 2 - 2 * (3 * b + 2 * a) ^ 2 = d ∧
    d ∣ (3 * a + 4 * b) - y * (3 * b + 2 * a) := by
  constructor
  · rw [int_sq, int_sq] at hnorm ⊢; grind
  · rcases hy with ⟨k1, hk1⟩
    rcases hcong with ⟨k2, hk2⟩
    refine ⟨3 * k2 - 2 * (y * k2 + k1 * b), ?_⟩
    rw [int_sq] at hk1
    grind

/-- Strictly decreasing `|b|` when `0 < a`, `a^2 - 2 b^2 = d`, and `d < 2 b^2`. -/
theorem unit_step_neg_shrink {d a b : Int} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hnorm : a ^ 2 - 2 * b ^ 2 = d) (hbig : d < 2 * b ^ 2) :
    Int.natAbs (3 * b - 2 * a) < Int.natAbs b := by
  -- From a^2 = d + 2 b^2, we have b^2 < a^2 < 4 b^2, so b < a < 2 b.
  have hba : b < a := by
    by_cases hle : a ≤ b
    · exfalso
      have hsq : a ^ 2 ≤ b ^ 2 := by
        rw [int_sq, int_sq]
        exact Int.mul_le_mul hle hle (by omega) (by omega)
      have hb2 : 0 ≤ b ^ 2 := by rw [int_sq]; exact Int.mul_nonneg (by omega) (by omega)
      omega
    · omega
  have ha2b : a < 2 * b := by
    by_cases hle : 2 * b ≤ a
    · exfalso
      have hsq : (2 * b) ^ 2 ≤ a ^ 2 := by
        rw [int_sq, int_sq]
        exact Int.mul_le_mul hle hle (by omega) (by omega)
      have h4 : (2 * b) ^ 2 = 4 * b ^ 2 := by rw [int_sq, int_sq]; grind
      omega
    · omega
  -- Hence -b < 3b - 2a < b
  omega

theorem unit_step_pos_shrink {d a b : Int} (hd : 0 < d) (ha : 0 < a) (hb : b < 0)
    (hnorm : a ^ 2 - 2 * b ^ 2 = d) (hbig : d < 2 * b ^ 2) :
    Int.natAbs (3 * b + 2 * a) < Int.natAbs b := by
  let b' := -b
  have hb' : 0 < b' := by omega
  have hnorm' : a ^ 2 - 2 * b' ^ 2 = d := by
    have : b' ^ 2 = b ^ 2 := by rw [int_sq, int_sq]; grind
    omega
  have hbig' : d < 2 * b' ^ 2 := by
    have : b' ^ 2 = b ^ 2 := by rw [int_sq, int_sq]; grind
    omega
  have h := unit_step_neg_shrink hd ha hb' hnorm' hbig'
  have h1 : 3 * b + 2 * a = -(3 * b' - 2 * a) := by omega
  rw [h1, Int.natAbs_neg]
  have h2 : Int.natAbs b' = Int.natAbs b := Int.natAbs_neg b
  rwa [h2] at h

/-- **Unit reduction in `Z[sqrt(2)]`**:
    Every solution `(a, b)` to `a^2 - 2 b^2 = d` (`d > 0`) with `d ∣ a - y b`
    (where `d ∣ y^2 - 2`) reduces to a positive representative `(r, s)` satisfying
    `0 < r`, `r^2 - 2 s^2 = d`, `2 s^2 ≤ d`, `r^2 ≤ 2 d`, and `d ∣ r - y s`. -/
theorem zsqrt2_unit_reduce_norm {d y : Int} (hd : 0 < d) (hy : d ∣ y ^ 2 - 2) :
    ∀ (n : Nat) (a b : Int), Int.natAbs b = n →
      a ^ 2 - 2 * b ^ 2 = d → d ∣ a - y * b →
      ∃ r s : Int, 0 < r ∧ r ^ 2 - 2 * s ^ 2 = d ∧ 2 * s ^ 2 ≤ d ∧ r ^ 2 ≤ 2 * d ∧ d ∣ r - y * s := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hnb hnorm hcong
    -- First normalize sign so that a > 0 (since a^2 = d + 2 b^2 > 0, a ≠ 0)
    have ha_ne : a ≠ 0 := by
      intro h0; subst h0
      have hb2 : 0 ≤ b ^ 2 := by
        rw [int_sq]
        by_cases h : 0 ≤ b
        · exact Int.mul_nonneg h h
        · have : 0 ≤ -b := by omega
          have := Int.mul_nonneg this this
          grind
      have : (0 : Int) ^ 2 = 0 := rfl
      omega
    have hnorm_pos : ∃ a1 b1 : Int, 0 < a1 ∧ Int.natAbs b1 = n ∧
        a1 ^ 2 - 2 * b1 ^ 2 = d ∧ d ∣ a1 - y * b1 := by
      by_cases ha_pos : 0 < a
      · exact ⟨a, b, ha_pos, hnb, hnorm, hcong⟩
      · refine ⟨-a, -b, by omega, by rw [Int.natAbs_neg]; exact hnb, ?_, ?_⟩
        · rw [int_sq, int_sq] at hnorm ⊢; grind
        · rcases hcong with ⟨k, hk⟩
          refine ⟨-k, ?_⟩; grind
    rcases hnorm_pos with ⟨a1, b1, ha1, hnb1, hnorm1, hcong1⟩
    by_cases hred : 2 * b1 ^ 2 ≤ d
    · exact ⟨a1, b1, ha1, hnorm1, hred, by omega, hcong1⟩
    · have hbig : d < 2 * b1 ^ 2 := by omega
      have hb1_ne : b1 ≠ 0 := by
        intro h0; subst h0
        have : (0 : Int) ^ 2 = 0 := rfl
        omega
      by_cases hb1_pos : 0 < b1
      · have ⟨hn', hc'⟩ := unit_step_neg_inv hy hnorm1 hcong1
        have hlt := unit_step_neg_shrink hd ha1 hb1_pos hnorm1 hbig
        rw [hnb1] at hlt
        exact ih (Int.natAbs (3 * b1 - 2 * a1)) hlt (3 * a1 - 4 * b1) (3 * b1 - 2 * a1) rfl hn' hc'
      · have hb1_neg : b1 < 0 := by omega
        have ⟨hn', hc'⟩ := unit_step_pos_inv hy hnorm1 hcong1
        have hlt := unit_step_pos_shrink hd ha1 hb1_neg hnorm1 hbig
        rw [hnb1] at hlt
        exact ih (Int.natAbs (3 * b1 + 2 * a1)) hlt (3 * a1 + 4 * b1) (3 * b1 + 2 * a1) rfl hn' hc'

/-- Convenience wrapper without the explicit `Nat` size parameter. -/
theorem zsqrt2_unit_reduce {d y a b : Int} (hd : 0 < d) (hy : d ∣ y ^ 2 - 2)
    (hnorm : a ^ 2 - 2 * b ^ 2 = d) (hcong : d ∣ a - y * b) :
    ∃ r s : Int, 0 < r ∧ r ^ 2 - 2 * s ^ 2 = d ∧ 2 * s ^ 2 ≤ d ∧ r ^ 2 ≤ 2 * d ∧ d ∣ r - y * s :=
  zsqrt2_unit_reduce_norm hd hy (Int.natAbs b) a b rfl hnorm hcong

/-! ### 2. Norm-2 Pell Orbit (`u^2 - d v^2 = 2`) and Index Congruence -/

/-- One Norm-2 Pell orbit step using the associated norm-1 unit
    `(u^2 - 1) + u v √d = (d v^2 + 1) + u v √d`. -/
def norm2Step (d u v : Int) (p : Int × Int) : Int × Int :=
  ((d * v ^ 2 + 1) * p.1 + d * u * v * p.2, u * v * p.1 + (d * v ^ 2 + 1) * p.2)

/-- `n`-th point on the Norm-2 Pell orbit starting from `(u, v)`:
    `(x_0, y_0) = (u, v)`, `(x_{n+1}, y_{n+1}) = norm2Step d u v (x_n, y_n)`. -/
def norm2Orbit (d u v : Int) : Nat → Int × Int
  | 0 => (u, v)
  | n + 1 => norm2Step d u v (norm2Orbit d u v n)

/-- Every point on `norm2Orbit d u v` satisfies `x^2 - d y^2 = 2`. -/
theorem norm2_orbit_eq (d u v : Int) (h0 : u ^ 2 - d * v ^ 2 = 2) :
    ∀ n : Nat, (norm2Orbit d u v n).1 ^ 2 - d * (norm2Orbit d u v n).2 ^ 2 = 2
  | 0 => h0
  | n + 1 => by
    have ih := norm2_orbit_eq d u v h0 n
    simp only [norm2Orbit, norm2Step]
    simp only [int_sq] at h0 ih ⊢
    grind

/-- Exact first-coordinate congruence along the Norm-2 orbit:
    `x_n ≡ u (mod d * v^2)` and `y_n ≡ (2 n + 1) * v (mod d * v^2)`. -/
theorem norm2_orbit_mod (d u v : Int) (h0 : u ^ 2 - d * v ^ 2 = 2) :
    ∀ n : Nat,
      (d * v ^ 2) ∣ ((norm2Orbit d u v n).1 - u) ∧
      (d * v ^ 2) ∣ ((norm2Orbit d u v n).2 - ((2 * n + 1 : Nat) : Int) * v) := by
  intro n
  induction n with
  | zero =>
    simp [norm2Orbit]
  | succ n ih =>
    rcases ih with ⟨⟨kx, hkx⟩, ⟨ky, hky⟩⟩
    simp only [norm2Orbit, norm2Step]
    let xn := (norm2Orbit d u v n).1
    let yn := (norm2Orbit d u v n).2
    have hxn : xn = u + d * v ^ 2 * kx := by omega
    have hyn : yn = ((2 * n + 1 : Nat) : Int) * v + d * v ^ 2 * ky := by omega
    constructor
    · -- x_{n+1} - u = (d v^2 + 1) xn + d u v yn - u
      -- = d v^2 * xn + (xn - u) + d u v * yn
      -- Note d u v * yn = d u v * ((2n+1) v + d v^2 ky) = d v^2 * (u (2n+1) + d u v ky)!
      refine ⟨xn + kx + u * ((2 * n + 1 : Nat) : Int) + d * u * v * ky, ?_⟩
      change (d * v ^ 2 + 1) * xn + d * u * v * yn - u =
             d * v ^ 2 * (xn + kx + u * ((2 * n + 1 : Nat) : Int) + d * u * v * ky)
      rw [hxn, hyn, int_sq]
      grind
    · -- y_{n+1} - (2n+3) v = u v xn + (d v^2 + 1) yn - (2n+3) v
      -- Since u^2 = 2 + d v^2:
      -- u v * (u + d v^2 kx) = (2 + d v^2) v + d v^2 * (u v kx) = 2 v + d v^2 * (v + u v kx)
      -- (d v^2 + 1) * ((2n+1) v + d v^2 ky) = (2n+1) v + d v^2 * (yn + ky)
      -- Total = (2n+3) v + d v^2 * (v + u v kx + yn + ky)!
      refine ⟨v + u * v * kx + yn + ky, ?_⟩
      change u * v * xn + (d * v ^ 2 + 1) * yn - ((2 * (n + 1) + 1 : Nat) : Int) * v =
             d * v ^ 2 * (v + u * v * kx + yn + ky)
      have hcast : ((2 * (n + 1) + 1 : Nat) : Int) = ((2 * n + 1 : Nat) : Int) + 2 := by omega
      rw [hcast, hxn, hyn]
      simp only [int_sq] at h0 ⊢
      grind

/-- Corollary: `d ∣ y_n ↔ d ∣ (2 * n + 1) * v` along the Norm-2 Pell orbit. -/
theorem norm2_orbit_dvd_iff (d u v : Int) (h0 : u ^ 2 - d * v ^ 2 = 2) (n : Nat) :
    d ∣ (norm2Orbit d u v n).2 ↔ d ∣ ((2 * n + 1 : Nat) : Int) * v := by
  have hmod := (norm2_orbit_mod d u v h0 n).2
  rcases hmod with ⟨k, hk⟩
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m - v ^ 2 * k, ?_⟩
    grind
  · rintro ⟨m, hm⟩
    refine ⟨m + v ^ 2 * k, ?_⟩
    grind

/-! ### 3. Direct Bridge to the `b = 1` Branch (`t^2 = a^3 s^2 + 2`) -/

/-- For any `b = 1` cube-pair endpoint `t^2 = a^3 s^2 + 2` and any positive divisor
    `d ∣ a^3 s^2` that admits a `Z[sqrt(2)]` norm representation `p^2 - 2 q^2 = d`
    with `d ∣ p - t q`, unit reduction produces a bounded representative
    `(r, w)` with `0 < r`, `2 w^2 ≤ d`, and `r^2 ≤ 2 d`. -/
theorem b1_norm2_unit_reduction {a s t d p q : Int}
    (ht : t ^ 2 = a ^ 3 * s ^ 2 + 2) (hd : 0 < d) (hd_div : d ∣ a ^ 3 * s ^ 2)
    (hnorm : p ^ 2 - 2 * q ^ 2 = d) (hcong : d ∣ p - t * q) :
    ∃ r w : Int, 0 < r ∧ r ^ 2 - 2 * w ^ 2 = d ∧ 2 * w ^ 2 ≤ d ∧ r ^ 2 ≤ 2 * d ∧ d ∣ r - t * w := by
  have hty : d ∣ t ^ 2 - 2 := by
    have : t ^ 2 - 2 = a ^ 3 * s ^ 2 := by omega
    rwa [this]
  exact zsqrt2_unit_reduce hd hty hnorm hcong

#print axioms zsqrt2_unit_reduce_norm
#print axioms zsqrt2_unit_reduce
#print axioms norm2_orbit_eq
#print axioms norm2_orbit_mod
#print axioms norm2_orbit_dvd_iff
#print axioms b1_norm2_unit_reduction

end ZSqrt2UnitReduction
