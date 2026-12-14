/-
  ChebyshevW7Structure.lean
  -------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Entry 042: Structure of the degree-7 Chebyshev quotient
    `W_7(y) = T_7(y) / y = 64 y^6 - 112 y^4 + 56 y^2 - 7`.

  The file isolates the algebraic and 7-adic structure needed for the degree-7
  analogue of the Entry 033/039 program:

  1. `chebT7_eq_mul_W7`: `T_7(y) = y * W_7(y)`.
  2. `W7_discriminant_identity`: `W_7(y) = (8 y^3)^2 - 7 (4 y^2 - 1)^2` — the
     discriminant-7 analogue of `4 W_5(y) = (8 y^2 - 5)^2 - 5`.
  3. `W7_mod_eight`: `W_7(y) ≡ 1 (mod 8)` for every integer `y` (in particular
     `W_7` is always odd, so the branch `2 ∣ y` is not a parity exception).
  4. `W7_mod_seven` and `W7_seven_dvd_iff`: `W_7(y) ≡ y^6 (mod 7)`, hence
     `7 ∣ W_7(y) ↔ 7 ∣ y`; if `7 ∤ y` then `W_7(y) ≡ 1 (mod 7)`.
  5. `W7_seven_valuation_one`: if `7 ∣ y` then `7 ∣ W_7(y)` and `49 ∤ W_7(y)`;
     hence `W_7(y)` is neither a cube nor a powerful number on the whole `7 ∣ y`
     branch (`W7_not_cube_of_seven_dvd`, `W7_not_powerful_of_seven_dvd`).
  6. `W7_cube_kernel_mod8`: for every `y` and every decomposition
     `W_7(y) = u^2 * v^3` with `u, v : Int`, one has `v ≡ 1 (mod 8)`.
  7. `common_dvd_y_W7_dvd_seven`: any common divisor of `y` and `W_7(y)` divides `7`.
  8. `W7_prime_factor_rep`: if a prime `p ≠ 7` divides `W_7(y)`, then
     `W_7(y)` exhibits a nontrivial representation `p ∣ u^2 - 7 v^2` with `p ∤ v`,
     the exact starting point for the Gauss/quadratic-reciprocity analysis.

  Main theorems (all over standard axioms `[propext, Classical.choice, Quot.sound]`):
  - `W7_discriminant_identity`
  - `W7_mod_eight`
  - `W7_seven_dvd_iff`
  - `W7_seven_valuation_one`
  - `W7_cube_kernel_mod8`
  - `W7_not_cube_of_seven_dvd`
  - `W7_prime_factor_rep`
-/

namespace ChebyshevW7Structure

/-! ### 1. Core definitions and prime helpers -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsPowerfulInt (x : Int) : Prop :=
  ∀ p : Nat, IsPrime p → (p : Int) ∣ x → ((p * p : Nat) : Int) ∣ x

def chebT7 (y : Int) : Int := 64 * y ^ 7 - 112 * y ^ 5 + 56 * y ^ 3 - 7 * y

def chebW7 (y : Int) : Int := 64 * y ^ 6 - 112 * y ^ 4 + 56 * y ^ 2 - 7

theorem dvd_mul_of_coprime_nat {a b c : Nat} (hcop : Nat.gcd a b = 1) (h : a ∣ b * c) :
    a ∣ c := by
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

/-! ### 2. Chebyshev factorization and the discriminant-7 identity -/

theorem chebT7_eq_mul_W7 (y : Int) : chebT7 y = y * chebW7 y := by
  unfold chebT7 chebW7
  simp [Int.pow_succ, Int.pow_zero]
  grind

/-- **Discriminant-7 identity** (Entry 042):
    `W_7(y) = (8 y^3)^2 - 7 (4 y^2 - 1)^2`. -/
theorem W7_discriminant_identity (y : Int) :
    chebW7 y = (8 * y ^ 3) ^ 2 - 7 * (4 * y ^ 2 - 1) ^ 2 := by
  unfold chebW7
  simp [Int.pow_succ, Int.pow_zero]
  grind

/-! ### 3. Mod-8 and mod-7 structure -/

/-- `W_7(y)` is always `1` modulo `8` (in particular it is always odd). -/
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
theorem W7_not_cube_of_seven_dvd {y : Int} (h7 : (7 : Int) ∣ y) :
    ∀ v : Int, chebW7 y ≠ v ^ 3 := by
  intro v heq
  have ⟨hdvd, hnd49⟩ := W7_seven_valuation_one h7
  have hdvd3 : (7 : Int) ∣ v ^ 3 := by
    rw [← heq]
    exact hdvd
  have hv7 : (7 : Int) ∣ v := by
    have h1 : v ^ 3 = v * (v * v) := by
      rw [show (3 : Nat) = 1 + 2 by decide, Int.pow_add, Int.pow_succ, Int.pow_zero]
      grind
    rw [h1] at hdvd3
    rcases prime_dvd_mul_int isPrime7 hdvd3 with h | h
    · exact h
    · rcases prime_dvd_mul_int isPrime7 h with h | h <;> exact h
  rcases hv7 with ⟨w, rfl⟩
  have h49 : (49 : Int) ∣ chebW7 y := by
    refine ⟨7 * w ^ 3, ?_⟩
    rw [heq]
    simp [Int.pow_succ, Int.pow_zero]
    grind
  exact hnd49 h49

/-- If `7 ∣ y` then `W_7(y)` is not powerful. -/
theorem W7_not_powerful_of_seven_dvd {y : Int} (h7 : (7 : Int) ∣ y) :
    ¬ IsPowerfulInt (chebW7 y) := by
  intro hp
  have hdvd : (7 : Int) ∣ chebW7 y := (W7_seven_valuation_one h7).1
  have h49 : ((7 * 7 : Nat) : Int) ∣ chebW7 y := hp 7 isPrime7 hdvd
  have h49' : (49 : Int) ∣ chebW7 y := by simpa using h49
  exact (W7_seven_valuation_one h7).2 h49'

/-! ### 5. Mod-8 cube-kernel lock -/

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

/-! ### 6. Coprimality and the prime-factor quadratic-residue precursor -/

/-- Any common divisor of `y` and `W_7(y)` divides `7`. -/
theorem common_dvd_y_W7_dvd_seven {d y : Int} (h1 : d ∣ y) (h2 : d ∣ chebW7 y) :
    d ∣ 7 := by
  rcases h1 with ⟨ky, rfl⟩
  rcases h2 with ⟨kw, hw⟩
  refine ⟨64 * d ^ 5 * ky ^ 6 - 112 * d ^ 3 * ky ^ 4 + 56 * d * ky ^ 2 - kw, ?_⟩
  unfold chebW7 at hw
  simp [Int.pow_succ, Int.pow_zero] at hw
  grind

/-- **Prime-factor representation (Entry 042)**: if a prime `p ≠ 7` divides `W_7(y)`,
    then `p` admits the nontrivial representation `p ∣ u^2 - 7 v^2` with `p ∤ v`
    (`u = 8 y^3`, `v = 4 y^2 - 1`). -/
theorem W7_prime_factor_rep {p : Nat} (hp : IsPrime p) (hp7 : p ≠ 7) {y : Int}
    (hdvd : (p : Int) ∣ chebW7 y) :
    ∃ u v : Int, (p : Int) ∣ u ^ 2 - 7 * v ^ 2 ∧ ¬ ((p : Int) ∣ v) := by
  refine ⟨8 * y ^ 3, 4 * y ^ 2 - 1, ?_, ?_⟩
  · have hid := W7_discriminant_identity y
    rw [← hid]
    exact hdvd
  · intro hpv
    have hp2 : p ≠ 2 := by
      intro h2; subst h2
      have h0 : chebW7 y % (2 : Int) = 0 := Int.emod_eq_zero_of_dvd hdvd
      have h1 := W7_odd y
      omega
    have hpnd8 : ¬ ((p : Int) ∣ 8) := by
      intro h8
      have hnat : p ∣ 8 := Int.ofNat_dvd.mp h8
      have h28 : p ∣ 2 * 4 := by simpa using hnat
      rcases prime_dvd_mul_nat hp h28 with h | h
      · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h
        have := hp.1; omega
      · have h24 : p ∣ 2 * 2 := by simpa using h
        rcases prime_dvd_mul_nat hp h24 with h | h
        · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h
          have := hp.1; omega
        · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h
          have := hp.1; omega
    have hpA : (p : Int) ∣ 8 * y ^ 3 := by
      have hpA2 : (p : Int) ∣ (8 * y ^ 3) ^ 2 := by
        have h1 := hdvd
        rw [W7_discriminant_identity y] at h1
        have hB2 : (p : Int) ∣ (4 * y ^ 2 - 1) ^ 2 := by
          rw [show (4 * y ^ 2 - 1) ^ 2 = (4 * y ^ 2 - 1) * (4 * y ^ 2 - 1) by
            simp [Int.pow_succ, Int.pow_zero]]
          exact Int.dvd_mul_of_dvd_left (c := 4 * y ^ 2 - 1) hpv
        have h7B2 : (p : Int) ∣ 7 * (4 * y ^ 2 - 1) ^ 2 :=
          Int.dvd_mul_of_dvd_right (b := 7) hB2
        have hsum := Int.dvd_add h1 h7B2
        simpa using hsum
      have hsq : (8 * y ^ 3) ^ 2 = (8 * y ^ 3) * (8 * y ^ 3) := by
        simp [Int.pow_succ, Int.pow_zero]
      rw [hsq] at hpA2
      rcases prime_dvd_mul_int hp hpA2 with h | h <;> exact h
    have hy : (p : Int) ∣ y := by
      rcases prime_dvd_mul_int hp hpA with h8 | hy3
      · exact absurd h8 hpnd8
      · have h3 : (p : Int) ∣ y * (y * y) := by
          have h2 : y ^ 2 = y * y := by simp [Int.pow_succ, Int.pow_zero]
          rw [show (3 : Nat) = 1 + 2 by decide, Int.pow_add, Int.pow_one, h2] at hy3
          exact hy3
        rcases prime_dvd_mul_int hp h3 with hy | hy2
        · exact hy
        · rcases prime_dvd_mul_int hp hy2 with hy | hy <;> exact hy
    have hy2 : (p : Int) ∣ 4 * y ^ 2 := by
      have h2 : (p : Int) ∣ y ^ 2 := by
        rw [show y ^ 2 = y * y by simp [Int.pow_succ, Int.pow_zero]]
        exact Int.dvd_mul_of_dvd_left (c := y) hy
      exact Int.dvd_mul_of_dvd_right (b := 4) h2
    have h1 : (p : Int) ∣ 1 := by
      have hsub := Int.dvd_sub hy2 hpv
      have : 4 * y ^ 2 - (4 * y ^ 2 - 1) = 1 := by grind
      rwa [this] at hsub
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h1)
    have hp2le := hp.1
    omega

#print axioms chebT7_eq_mul_W7
#print axioms W7_discriminant_identity
#print axioms W7_mod_eight
#print axioms W7_mod_seven
#print axioms W7_seven_dvd_iff
#print axioms W7_seven_valuation_one
#print axioms W7_not_cube_of_seven_dvd
#print axioms W7_not_powerful_of_seven_dvd
#print axioms W7_cube_kernel_mod8
#print axioms common_dvd_y_W7_dvd_seven
#print axioms W7_prime_factor_rep

end ChebyshevW7Structure
