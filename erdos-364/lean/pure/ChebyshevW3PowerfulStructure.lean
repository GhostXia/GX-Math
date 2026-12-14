/-
  ChebyshevW3PowerfulStructure.lean
  ----------------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no sorry, no native_decide).

  Structural classification, sharp cube-kernel bounds, quadratic-reciprocity
  prime-factor law, and infinite-family obstruction for powerful values of the
  degree-3 Chebyshev middle quotient `W_3(y) = 4 y^2 - 3` in Erdős Problem 364.

  Main theorems (all verified over standard axioms [propext, Classical.choice, Quot.sound]):
  1. `gcd_y_W3_dvd_three` & `powerful_mul_W3_not_dvd3` & `powerful_mul_W3_dvd3`:
     Exact coprime splitting of `M = y * (4 y^2 - 3)` into the two branches
     `3 ∤ y` (both `y` and `4 y^2 - 3` powerful) and `y = 3z` (both `9z` and
     `12 z^2 - 1` powerful).
  2. `W3_even_cube_kernel_mod24` & `W3_div3_even_cube_kernel_mod24`:
     For even `y`, any powerful representation `4 y^2 - 3 = u^2 v^3` (`3 ∤ y`)
     forces `v % 24 = 13` (so `v ≥ 13`, never a square); for even `z`, any
     representation `12 z^2 - 1 = u^2 v^3` forces `v % 24 = 23` (so `v ≥ 23`,
     never a square).
  3. `three_qr_mod_twelve` & `W3_prime_factor_mod12` & `W3_div3_prime_factor_mod12`:
     From-scratch proof via Gauss's Lemma for `a = 3` that every prime `p > 3`
     dividing `4 y^2 - 3` or `12 z^2 - 1` satisfies `p % 12 = 1 ∨ p % 12 = 11`.
  4. `W3_even_powerful_witness_13` & `W3_even_powerful_infinitely_many`:
     Sharpness of `v ≥ 13` and an infinite Pell-orbit family of nonzero even
     integers `y` (`3 ∤ y`) for which `W_3(y) = 4 y^2 - 3` is powerful, proving
     that `W_3(y)` cannot be ruled out in isolation without coupling to `y`.
  5. `W3_div3_even_powerful_witness_23`:
     Explicit 48-digit even witness `z` with `12 z^2 - 1 = 23^3 u^2` powerful,
     proving sharpness of `v ≥ 23` in the `3 ∣ y` branch as well.
-/

namespace ChebyshevW3PowerfulStructure

/-! ### 1. Core Definitions -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsPowerfulNat (n : Nat) : Prop :=
  ∀ p : Nat, IsPrime p → p ∣ n → p * p ∣ n

def IsPowerfulInt (x : Int) : Prop :=
  ∀ p : Nat, IsPrime p → (p : Int) ∣ x → ((p * p : Nat) : Int) ∣ x

def chebW3 (y : Int) : Int := 4 * y * y - 3

/-! ### 2. Basic Prime & Divisibility Helpers -/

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

theorem prime_sq_dvd_mul_of_not_dvd {p : Nat} (hp : IsPrime p) {x y : Int}
    (h : ((p * p : Nat) : Int) ∣ x * y) (hny : ¬ (p : Int) ∣ y) :
    ((p * p : Nat) : Int) ∣ x := by
  have hnat : p * p ∣ x.natAbs * y.natAbs := by
    have := Int.ofNat_dvd_left.mp h
    rwa [Int.natAbs_mul] at this
  have hny_nat : ¬ p ∣ y.natAbs := fun hd => hny (Int.ofNat_dvd_left.mpr hd)
  have hcop : Nat.gcd p y.natAbs = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p y.natAbs) with h1 | heq
    · exact h1
    · exfalso; exact hny_nat (by rw [← heq]; exact Nat.gcd_dvd_right p y.natAbs)
  have hp_dvd_x : p ∣ x.natAbs := by
    have h1 : p ∣ y.natAbs * x.natAbs := by
      rw [Nat.mul_comm]
      exact Nat.dvd_trans (Nat.dvd_mul_right p p) hnat
    exact dvd_mul_of_coprime_nat hcop h1
  rcases hp_dvd_x with ⟨x', hx'⟩
  rw [hx'] at hnat
  have hp_pos : 0 < p := by have := hp.1; omega
  have hnat2 : p ∣ y.natAbs * x' := by
    rcases hnat with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : p * (y.natAbs * x') = p * (p * k) := by
      have : p * x' * y.natAbs = p * (y.natAbs * x') := by rw [Nat.mul_assoc, Nat.mul_comm x' y.natAbs]
      rw [← this, hk, Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left hp_pos h1
  have hp_dvd_x' : p ∣ x' := dvd_mul_of_coprime_nat hcop hnat2
  rcases hp_dvd_x' with ⟨x'', hx''⟩
  exact Int.ofNat_dvd_left.mpr ⟨x'', by rw [hx', hx'', Nat.mul_assoc]⟩

/-- Any prime square `p^2` divides a cube-times-square `v^3 * u^2` if `p` divides it:
    every integer of the form `v^3 * u^2` is powerful. -/
theorem cube_mul_sq_isPowerfulInt (v u : Int) : IsPowerfulInt (v ^ 3 * u ^ 2) := by
  intro p hp hdvd
  have h1 : v ^ 3 * u ^ 2 = (v * v * v) * (u * u) := by
    simp [Int.pow_succ, Int.pow_zero]
  rw [h1] at hdvd ⊢
  rcases prime_dvd_mul_int hp hdvd with hv3 | hu2
  · have hv : (p : Int) ∣ v := by
      rcases prime_dvd_mul_int hp hv3 with hv2 | hv1
      · rcases prime_dvd_mul_int hp hv2 with hv1' | hv1' <;> exact hv1'
      · exact hv1
    rcases hv with ⟨k, rfl⟩
    refine ⟨((p : Int) * k * k * k) * (u * u), ?_⟩
    simp [Int.natCast_mul]; grind
  · have hu : (p : Int) ∣ u := by
      rcases prime_dvd_mul_int hp hu2 with hu1 | hu1 <;> exact hu1
    rcases hu with ⟨k, rfl⟩
    refine ⟨(v * v * v) * (k * k), ?_⟩
    simp [Int.natCast_mul]; grind

/-! ### 3. Exact Coprime Splitting of `M = y * W_3(y)` -/

/-- Any common divisor of `y` and `4 y^2 - 3` divides `3`. -/
theorem common_dvd_y_W3_dvd_three {d y : Int} (h1 : d ∣ y) (h2 : d ∣ chebW3 y) : d ∣ 3 := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨4 * k1 * y - k2, ?_⟩
  unfold chebW3 at hk2
  rw [hk1] at hk2
  grind

/-- **Branch 1 (`3 ∤ y`)**: if `y * W_3(y)` is powerful and `3 ∤ y`, then BOTH `y` and
    `W_3(y) = 4 y^2 - 3` are powerful. -/
theorem powerful_mul_W3_not_dvd3 {y : Int} (hnd3 : ¬ (3 : Int) ∣ y)
    (hpow : IsPowerfulInt (y * chebW3 y)) :
    IsPowerfulInt y ∧ IsPowerfulInt (chebW3 y) := by
  constructor
  · intro p hp hpy
    have hnot : ¬ (p : Int) ∣ chebW3 y := by
      intro hpw
      have hd3 : (p : Int) ∣ 3 := common_dvd_y_W3_dvd_three hpy hpw
      have hd3_nat : p ∣ 3 := Int.ofNat_dvd.mp hd3
      have hp3 : p = 3 := by
        have hle := Nat.le_of_dvd (by decide) hd3_nat
        have hp2 := hp.1
        rcases (by omega : p = 2 ∨ p = 3) with rfl | rfl
        · exact absurd hd3_nat (by decide)
        · rfl
      rw [hp3] at hpy
      exact hnd3 hpy
    exact prime_sq_dvd_mul_of_not_dvd hp (hpow p hp (Int.dvd_mul_of_dvd_left hpy)) hnot
  · intro p hp hpw
    have hnot : ¬ (p : Int) ∣ y := by
      intro hpy
      have hd3 : (p : Int) ∣ 3 := common_dvd_y_W3_dvd_three hpy hpw
      have hd3_nat : p ∣ 3 := Int.ofNat_dvd.mp hd3
      have hp3 : p = 3 := by
        have hle := Nat.le_of_dvd (by decide) hd3_nat
        have hp2 := hp.1
        rcases (by omega : p = 2 ∨ p = 3) with rfl | rfl
        · exact absurd hd3_nat (by decide)
        · rfl
      rw [hp3] at hpy
      exact hnd3 hpy
    have hmul : ((p * p : Nat) : Int) ∣ chebW3 y * y := by
      rw [Int.mul_comm]
      exact hpow p hp (Int.dvd_mul_of_dvd_right hpw)
    exact prime_sq_dvd_mul_of_not_dvd hp hmul hnot

/-- **Branch 2 (`y = 3 z`)**: `y * W_3(y) = (9 z) * (12 z^2 - 1)` with coprime factors;
    if `y * W_3(y)` is powerful, then BOTH `9 z` and `12 z^2 - 1` are powerful. -/
theorem powerful_mul_W3_dvd3 {z : Int} (hpow : IsPowerfulInt ((3 * z) * chebW3 (3 * z))) :
    IsPowerfulInt (9 * z) ∧ IsPowerfulInt (12 * z * z - 1) := by
  have hsplit : (3 * z) * chebW3 (3 * z) = (9 * z) * (12 * z * z - 1) := by
    unfold chebW3; grind
  rw [hsplit] at hpow
  have hcop : ∀ p : Nat, IsPrime p → (p : Int) ∣ (9 * z) → (p : Int) ∣ (12 * z * z - 1) → False := by
    intro p hp h1 h2
    have h3z : (p : Int) ∣ 3 * z ∨ (p : Int) ∣ 3 := by
      have h9 : 9 * z = 3 * (3 * z) := by grind
      rw [h9] at h1
      rcases prime_dvd_mul_int hp h1 with h3 | h3z'
      · exact Or.inr h3
      · exact Or.inl h3z'
    have hdiv1 : (p : Int) ∣ 1 := by
      rcases h3z with ⟨k, hk⟩ | ⟨k, hk⟩
      · rcases h2 with ⟨m, hm⟩
        refine ⟨4 * k * z - m, ?_⟩
        have : 12 * z * z = 4 * (3 * z) * z := by grind
        rw [this, hk] at hm; grind
      · rcases h2 with ⟨m, hm⟩
        refine ⟨4 * k * z * z - m, ?_⟩
        have : 12 * z * z = 4 * 3 * z * z := by grind
        rw [this, hk] at hm; grind
    have hnat : p ∣ 1 := Int.ofNat_dvd.mp hdiv1
    have := Nat.le_of_dvd (by decide) hnat
    have := hp.1
    omega
  constructor
  · intro p hp h1
    exact prime_sq_dvd_mul_of_not_dvd hp (hpow p hp (Int.dvd_mul_of_dvd_left h1)) (hcop p hp h1)
  · intro p hp h2
    have hmul : ((p * p : Nat) : Int) ∣ (12 * z * z - 1) * (9 * z) := by
      rw [Int.mul_comm]
      exact hpow p hp (Int.dvd_mul_of_dvd_right h2)
    exact prime_sq_dvd_mul_of_not_dvd hp hmul (fun h1 => hcop p hp h1 h2)

/-! ### 4. Mod-24 Cube-Kernel Classification & Non-Squareness -/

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

private theorem sq_mod3_of_not_dvd3 (u : Int) (hu : ¬ (3 : Int) ∣ u) : (u * u) % 3 = 1 := by
  let q := u / 3
  let r := u % 3
  have hq : u = 3 * q + r := by have := Int.emod_add_mul_ediv u 3; omega
  have hr_range : 0 ≤ r ∧ r < 3 := ⟨Int.emod_nonneg u (by decide), Int.emod_lt_of_pos u (by decide)⟩
  have hr_ne0 : r ≠ 0 := by
    intro h0; exact hu ⟨q, by omega⟩
  have hmod : (u * u) % 3 = (r * r) % 3 := by
    have : u * u = 3 * (3 * q * q + 2 * q * r) + r * r := by rw [hq]; grind
    rw [this, Int.mul_add_emod_self_left]
  rw [hmod]
  have : r = 1 ∨ r = 2 := by omega
  rcases this with h | h <;> rw [h] <;> decide

private theorem cube_mod3 (v : Int) : (v ^ 3) % 3 = v % 3 := by
  let q := v / 3
  let r := v % 3
  have hq : v = 3 * q + r := by have := Int.emod_add_mul_ediv v 3; omega
  have hr_range : 0 ≤ r ∧ r < 3 := ⟨Int.emod_nonneg v (by decide), Int.emod_lt_of_pos v (by decide)⟩
  have hv3 : v ^ 3 = 3 * (9 * q * q * q + 9 * q * q * r + 3 * q * r * r) + r * r * r := by
    have : v ^ 3 = v * v * v := by simp [Int.pow_succ, Int.pow_zero]
    rw [this, hq]; grind
  rw [hv3, Int.mul_add_emod_self_left]
  show (r * r * r) % 3 = r
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with h | h | h <;> rw [h] <;> decide

/-- **Mod-24 Cube-Kernel Lock (Branch 1, `3 ∤ y`)**:
    For any even `y` with `3 ∤ y`, if `4 y^2 - 3 = u^2 * v^3`, then `v % 24 = 13`.
    In particular, `v ≠ 1` (so `4 y^2 - 3` is never a square) and `v > 0 → 13 ≤ v`. -/
theorem W3_even_cube_kernel_mod24 {y u v : Int} (hy : 2 ∣ y) (hnd3 : ¬ (3 : Int) ∣ y)
    (heq : 4 * y * y - 3 = u ^ 2 * v ^ 3) : v % 24 = 13 := by
  rcases hy with ⟨w, rfl⟩
  have h16 : 4 * (2 * w) * (2 * w) - 3 = 16 * (w * w) - 3 := by grind
  rw [h16] at heq
  -- Mod 8: 16 w^2 - 3 ≡ 5 (mod 8)
  have hlhs8 : (16 * (w * w) - 3) % 8 = 5 := by
    have : 16 * (w * w) - 3 = 8 * (2 * w * w - 1) + 5 := by grind
    rw [this, Int.mul_add_emod_self_left]; decide
  have hlhs2 : (u ^ 2 * v ^ 3) % 2 = 1 := by
    have h2 : (16 * (w * w) - 3) % 2 = 1 := by
      have : 16 * (w * w) - 3 = 2 * (8 * w * w - 2) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; decide
    rw [← heq]; exact h2
  have hu_odd : u % 2 = 1 := by
    have : u % 2 = 0 ∨ u % 2 = 1 := by omega
    rcases this with h0 | h1
    · exfalso
      have hdiv2 : (2 : Int) ∣ u := Int.dvd_of_emod_eq_zero h0
      rcases hdiv2 with ⟨k, rfl⟩
      have : ((2 * k) ^ 2 * v ^ 3) % 2 = 0 := by
        have : (2 * k) ^ 2 * v ^ 3 = 2 * (2 * k * k * v ^ 3) := by
          simp [Int.pow_succ, Int.pow_zero]; grind
        rw [this]; exact Int.mul_emod_right 2 _
      omega
    · exact h1
  have hv_odd : v % 2 = 1 := by
    have : v % 2 = 0 ∨ v % 2 = 1 := by omega
    rcases this with h0 | h1
    · exfalso
      have hdiv2 : (2 : Int) ∣ v := Int.dvd_of_emod_eq_zero h0
      rcases hdiv2 with ⟨k, rfl⟩
      have : (u ^ 2 * (2 * k) ^ 3) % 2 = 0 := by
        have : u ^ 2 * (2 * k) ^ 3 = 2 * (u ^ 2 * (4 * k * k * k)) := by
          simp [Int.pow_succ, Int.pow_zero]; grind
        rw [this]; exact Int.mul_emod_right 2 _
      omega
    · exact h1
  have hv8 : v % 8 = 5 := by
    have hu8 : (u ^ 2) % 8 = 1 := by
      have : u ^ 2 = u * u := by simp [Int.pow_succ, Int.pow_zero]
      rw [this]; exact odd_sq_mod8 u hu_odd
    have hv38 : (v ^ 3) % 8 = v % 8 := cube_mod8_of_odd v hv_odd
    have hprod8 : (u ^ 2 * v ^ 3) % 8 = v % 8 := by
      rw [Int.mul_emod, hu8, hv38, Int.one_mul, Int.emod_emod]
    rw [← heq, hlhs8] at hprod8
    exact hprod8.symm
  -- Mod 3: 3 ∤ 2w ⇒ 16 w^2 - 3 ≡ 1 (mod 3)
  have hw_nd3 : ¬ (3 : Int) ∣ w := by
    intro ⟨k, hk⟩; exact hnd3 ⟨2 * k, by omega⟩
  have hlhs3 : (16 * (w * w) - 3) % 3 = 1 := by
    have hwsq := sq_mod3_of_not_dvd3 w hw_nd3
    have h1 := Int.emod_add_mul_ediv (w * w) 3
    rw [hwsq] at h1
    let q := (w * w) / 3
    have hww : w * w = 3 * q + 1 := by omega
    have : 16 * (w * w) - 3 = 3 * (16 * q + 4) + 1 := by rw [hww]; grind
    rw [this, Int.mul_add_emod_self_left]; decide
  have hu_nd3 : ¬ (3 : Int) ∣ u := by
    intro ⟨k, hk⟩
    have : (u ^ 2 * v ^ 3) % 3 = 0 := by
      rw [hk]
      have : (3 * k) ^ 2 * v ^ 3 = 3 * (3 * k * k * v ^ 3) := by
        simp [Int.pow_succ, Int.pow_zero]; grind
      rw [this]; exact Int.mul_emod_right 3 _
    rw [← heq, hlhs3] at this; omega
  have hv3 : v % 3 = 1 := by
    have hu3 : (u ^ 2) % 3 = 1 := by
      have : u ^ 2 = u * u := by simp [Int.pow_succ, Int.pow_zero]
      rw [this]; exact sq_mod3_of_not_dvd3 u hu_nd3
    have hv33 : (v ^ 3) % 3 = v % 3 := cube_mod3 v
    have hprod3 : (u ^ 2 * v ^ 3) % 3 = v % 3 := by
      rw [Int.mul_emod, hu3, hv33, Int.one_mul, Int.emod_emod]
    rw [← heq, hlhs3] at hprod3
    exact hprod3.symm
  -- Combine v % 8 = 5 and v % 3 = 1 ⇒ v % 24 = 13
  let r := v % 24
  have hr_range : 0 ≤ r ∧ r < 24 := ⟨Int.emod_nonneg v (by decide), Int.emod_lt_of_pos v (by decide)⟩
  have hq : v = 24 * (v / 24) + r := by have := Int.emod_add_mul_ediv v 24; omega
  have hr8 : r % 8 = 5 := by
    have : v % 8 = r % 8 := by
      rw [hq]; have : 24 * (v / 24) + r = 8 * (3 * (v / 24)) + r := by grind
      rw [this, Int.mul_add_emod_self_left]
    omega
  have hr3 : r % 3 = 1 := by
    have : v % 3 = r % 3 := by
      rw [hq]; have : 24 * (v / 24) + r = 3 * (8 * (v / 24)) + r := by grind
      rw [this, Int.mul_add_emod_self_left]
    omega
  omega

/-- **Mod-24 Cube-Kernel Lock (Branch 2, `y = 3 z`, `z` even)**:
    For any even `z`, if `12 z^2 - 1 = u^2 * v^3`, then `v % 24 = 23`.
    In particular, `v ≠ 1` (so `12 z^2 - 1` is never a square) and `v > 0 → 23 ≤ v`. -/
theorem W3_div3_even_cube_kernel_mod24 {z u v : Int} (hz : 2 ∣ z)
    (heq : 12 * z * z - 1 = u ^ 2 * v ^ 3) : v % 24 = 23 := by
  rcases hz with ⟨w, rfl⟩
  have h48 : 12 * (2 * w) * (2 * w) - 1 = 48 * (w * w) - 1 := by grind
  rw [h48] at heq
  have hlhs8 : (48 * (w * w) - 1) % 8 = 7 := by
    have : 48 * (w * w) - 1 = 8 * (6 * w * w - 1) + 7 := by grind
    rw [this, Int.mul_add_emod_self_left]; decide
  have hlhs2 : (u ^ 2 * v ^ 3) % 2 = 1 := by
    have h2 : (48 * (w * w) - 1) % 2 = 1 := by
      have : 48 * (w * w) - 1 = 2 * (24 * w * w - 1) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; decide
    rw [← heq]; exact h2
  have hu_odd : u % 2 = 1 := by
    have : u % 2 = 0 ∨ u % 2 = 1 := by omega
    rcases this with h0 | h1
    · exfalso
      rcases Int.dvd_of_emod_eq_zero h0 with ⟨k, rfl⟩
      have : ((2 * k) ^ 2 * v ^ 3) % 2 = 0 := by
        have : (2 * k) ^ 2 * v ^ 3 = 2 * (2 * k * k * v ^ 3) := by
          simp [Int.pow_succ, Int.pow_zero]; grind
        rw [this]; exact Int.mul_emod_right 2 _
      omega
    · exact h1
  have hv_odd : v % 2 = 1 := by
    have : v % 2 = 0 ∨ v % 2 = 1 := by omega
    rcases this with h0 | h1
    · exfalso
      rcases Int.dvd_of_emod_eq_zero h0 with ⟨k, rfl⟩
      have : (u ^ 2 * (2 * k) ^ 3) % 2 = 0 := by
        have : u ^ 2 * (2 * k) ^ 3 = 2 * (u ^ 2 * (4 * k * k * k)) := by
          simp [Int.pow_succ, Int.pow_zero]; grind
        rw [this]; exact Int.mul_emod_right 2 _
      omega
    · exact h1
  have hv8 : v % 8 = 7 := by
    have hu8 : (u ^ 2) % 8 = 1 := by
      have : u ^ 2 = u * u := by simp [Int.pow_succ, Int.pow_zero]
      rw [this]; exact odd_sq_mod8 u hu_odd
    have hv38 : (v ^ 3) % 8 = v % 8 := cube_mod8_of_odd v hv_odd
    have hprod8 : (u ^ 2 * v ^ 3) % 8 = v % 8 := by
      rw [Int.mul_emod, hu8, hv38, Int.one_mul, Int.emod_emod]
    rw [← heq, hlhs8] at hprod8
    exact hprod8.symm
  have hlhs3 : (48 * (w * w) - 1) % 3 = 2 := by
    have : 48 * (w * w) - 1 = 3 * (16 * w * w - 1) + 2 := by grind
    rw [this, Int.mul_add_emod_self_left]; decide
  have hu_nd3 : ¬ (3 : Int) ∣ u := by
    intro ⟨k, hk⟩
    have : (u ^ 2 * v ^ 3) % 3 = 0 := by
      rw [hk]
      have : (3 * k) ^ 2 * v ^ 3 = 3 * (3 * k * k * v ^ 3) := by
        simp [Int.pow_succ, Int.pow_zero]; grind
      rw [this]; exact Int.mul_emod_right 3 _
    rw [← heq, hlhs3] at this; omega
  have hv3 : v % 3 = 2 := by
    have hu3 : (u ^ 2) % 3 = 1 := by
      have : u ^ 2 = u * u := by simp [Int.pow_succ, Int.pow_zero]
      rw [this]; exact sq_mod3_of_not_dvd3 u hu_nd3
    have hv33 : (v ^ 3) % 3 = v % 3 := cube_mod3 v
    have hprod3 : (u ^ 2 * v ^ 3) % 3 = v % 3 := by
      rw [Int.mul_emod, hu3, hv33, Int.one_mul, Int.emod_emod]
    rw [← heq, hlhs3] at hprod3
    exact hprod3.symm
  let r := v % 24
  have hr_range : 0 ≤ r ∧ r < 24 := ⟨Int.emod_nonneg v (by decide), Int.emod_lt_of_pos v (by decide)⟩
  have hq : v = 24 * (v / 24) + r := by have := Int.emod_add_mul_ediv v 24; omega
  have hr8 : r % 8 = 7 := by
    have : v % 8 = r % 8 := by
      rw [hq]; have : 24 * (v / 24) + r = 8 * (3 * (v / 24)) + r := by grind
      rw [this, Int.mul_add_emod_self_left]
    omega
  have hr3 : r % 3 = 2 := by
    have : v % 3 = r % 3 := by
      rw [hq]; have : 24 * (v / 24) + r = 3 * (8 * (v / 24)) + r := by grind
      rw [this, Int.mul_add_emod_self_left]
    omega
  omega

theorem W3_even_not_square {y u : Int} (hy : 2 ∣ y) : 4 * y * y - 3 ≠ u * u := by
  intro heq
  rcases hy with ⟨w, rfl⟩
  have h1 : (4 * (2 * w) * (2 * w) - 3) % 4 = 1 := by
    have : 4 * (2 * w) * (2 * w) - 3 = 4 * (4 * w * w - 1) + 1 := by grind
    rw [this, Int.mul_add_emod_self_left]; decide
  have h2 : (4 * (2 * w) * (2 * w) - 3) % 8 = 5 := by
    have : 4 * (2 * w) * (2 * w) - 3 = 8 * (2 * w * w - 1) + 5 := by grind
    rw [this, Int.mul_add_emod_self_left]; decide
  have hu_odd : u % 2 = 1 := by
    have : u % 2 = 0 ∨ u % 2 = 1 := by omega
    rcases this with h0 | h1'
    · exfalso
      rcases Int.dvd_of_emod_eq_zero h0 with ⟨k, rfl⟩
      have : (2 * k * (2 * k)) % 4 = 0 := by
        have : 2 * k * (2 * k) = 4 * (k * k) := by grind
        rw [this]; exact Int.mul_emod_right 4 _
      rw [← heq, h1] at this; omega
    · exact h1'
  have hu8 := odd_sq_mod8 u hu_odd
  rw [← heq, h2] at hu8; omega

theorem W3_div3_not_square (z u : Int) : 12 * z * z - 1 ≠ u * u := by
  intro heq
  have h1 : (12 * z * z - 1) % 4 = 3 := by
    have : 12 * z * z - 1 = 4 * (3 * z * z - 1) + 3 := by grind
    rw [this, Int.mul_add_emod_self_left]; decide
  let q := u / 4
  let r := u % 4
  have hq : u = 4 * q + r := by have := Int.emod_add_mul_ediv u 4; omega
  have hr : 0 ≤ r ∧ r < 4 := ⟨Int.emod_nonneg u (by decide), Int.emod_lt_of_pos u (by decide)⟩
  have hsq : (u * u) % 4 = (r * r) % 4 := by
    have : u * u = 4 * (4 * q * q + 2 * q * r) + r * r := by rw [hq]; grind
    rw [this, Int.mul_add_emod_self_left]
  rw [← heq, h1] at hsq
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with h | h | h | h <;> rw [h] at hsq <;> omega

/-! ### 5. From-Scratch Quadratic Reciprocity for `3` (Gauss's Lemma for `a = 3`) -/

def prod1 (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prod1 f k * f (k + 1)

theorem prod1_mul_const (a : Nat) :
    ∀ k : Nat, prod1 (fun i => a * i) k = a ^ k * prod1 id k
  | 0 => by simp [prod1]
  | k + 1 => by
    simp only [prod1, id, prod1_mul_const a k, Nat.pow_succ]
    ac_rfl

theorem prod1_mod_congr (f g : Nat → Nat) (p : Nat) :
    ∀ k : Nat, (∀ i, 1 ≤ i → i ≤ k → f i % p = g i % p) →
      prod1 f k % p = prod1 g k % p
  | 0, _ => rfl
  | k + 1, h => by
    simp only [prod1]
    rw [Nat.mul_mod, prod1_mod_congr f g p k (fun i h1 h2 => h i h1 (by omega)),
        h (k + 1) (by omega) (Nat.le_refl _), ← Nat.mul_mod]

theorem prod1_id_coprime {p : Nat} (hp : IsPrime p) :
    ∀ k : Nat, k < p → Nat.gcd p (prod1 id k) = 1
  | 0, _ => Nat.gcd_one_right p
  | k + 1, hk => by
    have ih := prod1_id_coprime hp k (by omega)
    simp only [prod1, id]
    rcases hp.2 _ (Nat.gcd_dvd_left p (prod1 id k * (k + 1))) with h1 | heq
    · exact h1
    · exfalso
      have hdvd : p ∣ prod1 id k * (k + 1) := by
        rw [← heq]; exact Nat.gcd_dvd_right _ _
      rcases prime_dvd_mul_nat hp hdvd with hleft | hright
      · have : p ∣ Nat.gcd p (prod1 id k) := Nat.dvd_gcd (Nat.dvd_refl p) hleft
        rw [ih] at this
        have := Nat.le_of_dvd (by decide) this
        have := hp.1; omega
      · have := Nat.le_of_dvd (by omega) hright
        omega

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

theorem listProd_append (l1 l2 : List Nat) :
    listProd (l1 ++ l2) = listProd l1 * listProd l2 := by
  induction l1 with
  | nil => simp [listProd]
  | cons x xs ih => simp [listProd, ih, Nat.mul_assoc]

theorem listProd_erase {x : Nat} : ∀ l : List Nat, x ∈ l →
    listProd l = x * listProd (l.erase x)
  | [], h => by cases h
  | y :: ys, h => by
    by_cases hxy : y = x
    · subst hxy; simp [listProd, List.erase]
    · have hmem : x ∈ ys := by
        cases h with
        | head => exact absurd rfl hxy
        | tail _ hm => exact hm
      have hne : (y == x) = false := beq_false_of_ne hxy
      simp only [List.erase, hne, listProd]
      rw [listProd_erase ys hmem, Nat.mul_left_comm]

theorem length_erase_of_mem {α : Type} [BEq α] [LawfulBEq α] {x : α} :
    ∀ l : List α, x ∈ l → (l.erase x).length + 1 = l.length
  | [], h => by cases h
  | y :: ys, h => by
    by_cases hxy : y = x
    · subst hxy; simp [List.erase]
    · have hmem : x ∈ ys := by
        cases h with
        | head => exact absurd rfl hxy
        | tail _ hm => exact hm
      have hne : (y == x) = false := beq_false_of_ne hxy
      simp only [List.erase, hne, List.length]
      have ih := length_erase_of_mem ys hmem
      omega

theorem mem_of_mem_erase {α : Type} [BEq α] [LawfulBEq α] {x y : α} :
    ∀ l : List α, y ∈ l.erase x → y ∈ l
  | [], h => by simp [List.erase] at h
  | z :: zs, h => by
    by_cases hzx : z = x
    · subst hzx; simp [List.erase] at h; exact List.Mem.tail _ h
    · have hne : (z == x) = false := beq_false_of_ne hzx
      simp only [List.erase, hne] at h
      cases h with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (mem_of_mem_erase zs hm)

theorem mem_erase_of_ne {α : Type} [BEq α] [LawfulBEq α] {x y : α} (hne : y ≠ x) :
    ∀ l : List α, y ∈ l → y ∈ l.erase x
  | [], h => by cases h
  | z :: zs, h => by
    by_cases hzx : z = x
    · subst hzx
      simp only [List.erase, beq_self_eq_true]
      cases h with
      | head => exact absurd rfl hne
      | tail _ hm => exact hm
    · have hzf : (z == x) = false := beq_false_of_ne hzx
      simp only [List.erase, hzf]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (mem_erase_of_ne hne zs hm)

inductive NoDup : List Nat → Prop
  | nil : NoDup []
  | cons {x : Nat} {xs : List Nat} : x ∉ xs → NoDup xs → NoDup (x :: xs)

theorem noDup_erase {x : Nat} : ∀ {l : List Nat}, NoDup l → NoDup (l.erase x)
  | [], .nil => .nil
  | y :: ys, .cons hny hnd => by
    by_cases hyx : y = x
    · subst hyx; simp [List.erase]; exact hnd
    · have hne : (y == x) = false := beq_false_of_ne hyx
      simp only [List.erase, hne]
      exact .cons (fun hm => hny (mem_of_mem_erase ys hm)) (noDup_erase hnd)

theorem listProd_eq_of_perm : ∀ (l1 l2 : List Nat),
    NoDup l1 → NoDup l2 → (∀ x, x ∈ l1 → x ∈ l2) → l1.length = l2.length →
    listProd l1 = listProd l2
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | x :: xs, l2, .cons hnx hnd1, hnd2, hsub, hlen => by
    have hx2 : x ∈ l2 := hsub x (List.Mem.head _)
    rw [listProd_erase l2 hx2]
    simp only [listProd]
    congr 1
    apply listProd_eq_of_perm xs (l2.erase x) hnd1 (noDup_erase hnd2)
    · intro y hy
      have hyne : y ≠ x := fun heq => hnx (heq ▸ hy)
      exact mem_erase_of_ne hyne l2 (hsub y (List.Mem.tail _ hy))
    · have hl := length_erase_of_mem l2 hx2
      simp only [List.length] at hlen
      omega

def range1 : Nat → List Nat
  | 0 => []
  | k + 1 => range1 k ++ [k + 1]

theorem listProd_range1 : ∀ k : Nat, listProd (range1 k) = prod1 id k
  | 0 => rfl
  | k + 1 => by
    simp only [range1, prod1, id, listProd_append, listProd, Nat.mul_one]
    rw [listProd_range1 k]

theorem length_range1 : ∀ k : Nat, (range1 k).length = k
  | 0 => rfl
  | k + 1 => by simp [range1, length_range1 k]

theorem mem_range1_iff {x : Nat} : ∀ k : Nat, x ∈ range1 k ↔ 1 ≤ x ∧ x ≤ k
  | 0 => by simp only [range1, List.not_mem_nil, false_iff]; omega
  | k + 1 => by
    simp only [range1, List.mem_append, List.mem_singleton, mem_range1_iff k]
    constructor
    · rintro (⟨h1, h2⟩ | rfl) <;> omega
    · intro ⟨h1, h2⟩
      by_cases h : x = k + 1
      · exact Or.inr h
      · exact Or.inl ⟨h1, by omega⟩

theorem noDup_append_singleton {x : Nat} {l : List Nat} (hnd : NoDup l) (hx : x ∉ l) :
    NoDup (l ++ [x]) := by
  induction l with
  | nil => exact .cons List.not_mem_nil .nil
  | cons y ys ih =>
    cases hnd with
    | cons hny hnd' =>
      apply NoDup.cons
      · intro hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact hny h1
        · exact hx (List.mem_singleton.mp h2 ▸ List.Mem.head _)
      · exact ih hnd' (fun hm => hx (List.Mem.tail _ hm))

theorem noDup_range1 : ∀ k : Nat, NoDup (range1 k)
  | 0 => .nil
  | k + 1 => noDup_append_singleton (noDup_range1 k) (by rw [mem_range1_iff k]; omega)

theorem listProd_map_range1 (f : Nat → Nat) :
    ∀ k : Nat, listProd ((range1 k).map f) = prod1 f k
  | 0 => rfl
  | k + 1 => by
    simp only [range1, List.map_append, List.map, listProd_append, listProd, Nat.mul_one, prod1]
    rw [listProd_map_range1 f k]

theorem noDup_map_of_inj {f : Nat → Nat} :
    ∀ {l : List Nat}, NoDup l → (∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) → NoDup (l.map f)
  | [], .nil, _ => .nil
  | x :: xs, .cons hnx hnd, hinj => by
    apply NoDup.cons
    · intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨y, hy, hfy⟩
      have heq := hinj y x (List.Mem.tail _ hy) (List.Mem.head _) hfy
      exact hnx (heq ▸ hy)
    · exact noDup_map_of_inj hnd (fun a b ha hb => hinj a b (List.Mem.tail _ ha) (List.Mem.tail _ hb))

theorem cancel_coprime_mod {p c A B : Nat} (hcop : Nat.gcd p c = 1)
    (h : (A * c) % p = (B * c) % p) : A % p = B % p := by
  have hmod : ((A % p) * c) % p = ((B % p) * c) % p := by
    have hA : ((A % p) * c) % p = (A * c) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hB : ((B % p) * c) % p = (B * c) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hA, hB, h]
  by_cases hle : B % p ≤ A % p
  · have hd : p ∣ ((A % p - B % p) * c) := by
      rw [Nat.sub_mul]
      have hle2 : (B % p) * c ≤ (A % p) * c := Nat.mul_le_mul_right c hle
      have : ((A % p) * c - (B % p) * c) % p = 0 := by
        have h1 := Nat.div_add_mod ((A % p) * c) p
        have h2 := Nat.div_add_mod ((B % p) * c) p
        rw [hmod] at h1
        have hdiff : (A % p) * c - (B % p) * c = p * (((A % p) * c) / p - ((B % p) * c) / p) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    have hd2 : p ∣ (A % p - B % p) := by rw [Nat.mul_comm] at hd; exact dvd_mul_of_coprime_nat hcop hd
    by_cases hp0 : p = 0
    · subst hp0; simp at hmod; omega
    · have hlt : A % p - B % p < p := by have := Nat.mod_lt A (Nat.pos_of_ne_zero hp0); omega
      rcases hd2 with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' =>
        have hge : p ≤ p * (k' + 1) := Nat.le_mul_of_pos_right p (by omega)
        omega
  · have hle' : A % p ≤ B % p := by omega
    have hd : p ∣ ((B % p - A % p) * c) := by
      rw [Nat.sub_mul]
      have hle2 : (A % p) * c ≤ (B % p) * c := Nat.mul_le_mul_right c hle'
      have : ((B % p) * c - (A % p) * c) % p = 0 := by
        have h1 := Nat.div_add_mod ((A % p) * c) p
        have h2 := Nat.div_add_mod ((B % p) * c) p
        rw [hmod] at h1
        have hdiff : (B % p) * c - (A % p) * c = p * (((B % p) * c) / p - ((A % p) * c) / p) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    have hd2 : p ∣ (B % p - A % p) := by rw [Nat.mul_comm] at hd; exact dvd_mul_of_coprime_nat hcop hd
    by_cases hp0 : p = 0
    · subst hp0; simp at hmod; omega
    · have hlt : B % p - A % p < p := by have := Nat.mod_lt B (Nat.pos_of_ne_zero hp0); omega
      rcases hd2 with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' =>
        have hge : p ≤ p * (k' + 1) := Nat.le_mul_of_pos_right p (by omega)
        omega

/-- Fermat's Little Theorem from scratch. -/
theorem fermat_little_nat {p a : Nat} (hp : IsPrime p) (hndvd : ¬ p ∣ a) :
    a ^ (p - 1) % p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hcop_a : Nat.gcd p a = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | heq
    · exact h1
    · exfalso; exact hndvd (by rw [← heq]; exact Nat.gcd_dvd_right p a)
  let f : Nat → Nat := fun i => (a * i) % p
  have hperm : listProd ((range1 (p - 1)).map f) = listProd (range1 (p - 1)) := by
    apply listProd_eq_of_perm
    · apply noDup_map_of_inj (noDup_range1 (p - 1))
      intro x y hx hy hfx
      rw [mem_range1_iff] at hx hy
      have hmul : (x * a) % p = (y * a) % p := by
        simp only [f] at hfx; rwa [Nat.mul_comm x a, Nat.mul_comm y a]
      have hxy := cancel_coprime_mod hcop_a hmul
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hxy
      exact hxy
    · exact noDup_range1 (p - 1)
    · intro z hz
      rw [List.mem_map] at hz
      rcases hz with ⟨i, hi, rfl⟩
      rw [mem_range1_iff] at hi ⊢
      have hlt : f i < p := Nat.mod_lt _ (by omega)
      have hpos : 0 < f i := by
        by_cases h0 : (a * i) % p = 0
        · exfalso
          rcases prime_dvd_mul_nat hp (Nat.dvd_of_mod_eq_zero h0) with ha | hi'
          · exact hndvd ha
          · have := Nat.le_of_dvd (by omega) hi'; omega
        · show 0 < (a * i) % p; omega
      omega
    · simp [length_range1]
  rw [listProd_map_range1, listProd_range1] at hperm
  have hcongr : prod1 (fun i => a * i) (p - 1) % p = prod1 f (p - 1) % p := by
    apply prod1_mod_congr; intro i _ _; simp [f]
  rw [hperm, prod1_mul_const] at hcongr
  have h1 : (a ^ (p - 1) * prod1 id (p - 1)) % p = (1 * prod1 id (p - 1)) % p := by
    rw [Nat.one_mul]; exact hcongr
  have hres := cancel_coprime_mod (prod1_id_coprime hp (p - 1) (by omega)) h1
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1mod] at hres
  exact hres

/-- Gauss's map for `a = 3` on `{1, ..., (p - 1) / 2}` for primes `p ≥ 5`. -/
def gauss3Map (p : Nat) (i : Nat) : Nat :=
  if 3 * i ≤ p / 2 then 3 * i
  else if 3 * i < p then p - 3 * i
  else 3 * i - p

theorem gauss3_perm_prod {p : Nat} (hp5 : 5 ≤ p) (hodd : p % 2 = 1) (hnd3 : p % 3 ≠ 0) :
    prod1 (gauss3Map p) ((p - 1) / 2) = prod1 id ((p - 1) / 2) := by
  let h := (p - 1) / 2
  have hh : 2 * h + 1 = p := by omega
  have hperm : listProd ((range1 h).map (gauss3Map p)) = listProd (range1 h) := by
    apply listProd_eq_of_perm
    · apply noDup_map_of_inj (noDup_range1 h)
      intro x y hx hy hxy
      rw [mem_range1_iff] at hx hy
      unfold gauss3Map at hxy
      split at hxy <;> split at hxy <;> try split at hxy
      all_goals try split at hxy
      all_goals omega
    · exact noDup_range1 h
    · intro z hz
      rw [List.mem_map] at hz
      rcases hz with ⟨i, hi, rfl⟩
      rw [mem_range1_iff] at hi ⊢
      unfold gauss3Map
      split
      · omega
      · split <;> omega
    · simp [length_range1]
  rw [listProd_map_range1, listProd_range1] at hperm
  exact hperm

def prod1Int (f : Nat → Int) : Nat → Int
  | 0 => 1
  | k + 1 => prod1Int f k * f (k + 1)

theorem prod1Int_ofNat (f : Nat → Nat) :
    ∀ k : Nat, prod1Int (fun i => (f i : Int)) k = (prod1 f k : Int)
  | 0 => rfl
  | k + 1 => by
    simp only [prod1Int, prod1, Int.natCast_mul]
    rw [prod1Int_ofNat f k]

def gauss3Count (p k : Nat) : Nat :=
  if k ≤ p / 6 then 0
  else if k ≤ p / 3 then k - p / 6
  else p / 3 - p / 6

theorem prod1Int_gauss3_neg_count {p : Nat} (hp5 : 5 ≤ p) (hodd : p % 2 = 1) (hnd3 : p % 3 ≠ 0) :
    ∀ k : Nat, k ≤ (p - 1) / 2 →
      (p : Int) ∣ (prod1Int (fun i => ((3 * i : Nat) : Int)) k -
                   ((-1 : Int) ^ gauss3Count p k) * prod1Int (fun i => (gauss3Map p i : Int)) k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [prod1Int, gauss3Count]
  | succ k ih =>
    intro hk_le
    have ih' := ih (by omega)
    simp only [prod1Int]
    let A := prod1Int (fun i => ((3 * i : Nat) : Int)) k
    let B := prod1Int (fun i => (gauss3Map p i : Int)) k
    let t := ((3 * (k + 1) : Nat) : Int)
    let c0 := gauss3Count p k
    rcases ih' with ⟨m, hm⟩
    have hm' : A - (-1 : Int) ^ c0 * B = (p : Int) * m := hm
    by_cases h1 : k + 1 ≤ p / 6
    · have hg : gauss3Map p (k + 1) = 3 * (k + 1) := by
        unfold gauss3Map; split <;> omega
      have hc : gauss3Count p (k + 1) = c0 := by
        unfold c0 gauss3Count; split <;> split <;> omega
      rw [hc, hg]
      refine ⟨m * t, ?_⟩
      change A * t - (-1 : Int) ^ c0 * (B * t) = (p : Int) * (m * t)
      have : A * t - (-1 : Int) ^ c0 * (B * t) = (A - (-1 : Int) ^ c0 * B) * t := by grind
      rw [this, hm']; grind
    · by_cases h2 : k + 1 ≤ p / 3
      · have hg : gauss3Map p (k + 1) = p - 3 * (k + 1) := by
          unfold gauss3Map
          have h1' : ¬ (3 * (k + 1) ≤ p / 2) := by omega
          have h2' : 3 * (k + 1) < p := by omega
          simp [h1', h2']
        have hc : gauss3Count p (k + 1) = c0 + 1 := by
          unfold c0 gauss3Count
          have hk2 : k ≤ p / 3 := by omega
          by_cases hk1 : k ≤ p / 6 <;> simp [h1, h2, hk1, hk2] <;> omega
        rw [hc, hg]
        have hsub : ((p - 3 * (k + 1) : Nat) : Int) = (p : Int) - t := by
          change ((p - 3 * (k + 1) : Nat) : Int) = (p : Int) - ((3 * (k + 1) : Nat) : Int)
          omega
        rw [hsub]
        have hpow : (-1 : Int) ^ (c0 + 1) = -((-1 : Int) ^ c0) := by rw [Int.pow_succ]; omega
        refine ⟨m * t + (-1 : Int) ^ c0 * B, ?_⟩
        change A * t - (-1 : Int) ^ (c0 + 1) * (B * ((p : Int) - t)) =
               (p : Int) * (m * t + (-1 : Int) ^ c0 * B)
        rw [hpow]
        have : A * t - -((-1 : Int) ^ c0) * (B * ((p : Int) - t)) =
               (A - (-1 : Int) ^ c0 * B) * t + (p : Int) * ((-1 : Int) ^ c0 * B) := by grind
        rw [this, hm']; grind
      · have hg : gauss3Map p (k + 1) = 3 * (k + 1) - p := by
          unfold gauss3Map
          have h1' : ¬ (3 * (k + 1) ≤ p / 2) := by omega
          have h2' : ¬ (3 * (k + 1) < p) := by omega
          simp [h1', h2']
        have hc : gauss3Count p (k + 1) = c0 := by
          unfold c0 gauss3Count
          by_cases hk1 : k ≤ p / 6
          · omega
          · by_cases hk2 : k ≤ p / 3 <;> simp [h1, h2, hk1, hk2] <;> omega
        rw [hc, hg]
        have hsub : ((3 * (k + 1) - p : Nat) : Int) = t - (p : Int) := by
          change ((3 * (k + 1) - p : Nat) : Int) = ((3 * (k + 1) : Nat) : Int) - (p : Int)
          omega
        rw [hsub]
        refine ⟨m * t + (-1 : Int) ^ c0 * B, ?_⟩
        change A * t - (-1 : Int) ^ c0 * (B * (t - (p : Int))) =
               (p : Int) * (m * t + (-1 : Int) ^ c0 * B)
        have : A * t - (-1 : Int) ^ c0 * (B * (t - (p : Int))) =
               (A - (-1 : Int) ^ c0 * B) * t + (p : Int) * ((-1 : Int) ^ c0 * B) := by grind
        rw [this, hm']; grind

/-- **Quadratic Reciprocity for `3` (from scratch via Gauss's Lemma)**:
    if `p ≥ 5` is prime and `3` is a quadratic residue mod `p` (i.e. `p ∣ a^2 - 3`),
    then `p % 12 = 1 ∨ p % 12 = 11`. -/
theorem three_qr_mod_twelve {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    {a : Int} (hqr : (p : Int) ∣ (a * a - 3)) :
    p % 12 = 1 ∨ p % 12 = 11 := by
  have hodd : p % 2 = 1 := by
    rcases (by omega : p % 2 = 0 ∨ p % 2 = 1) with h0 | h1
    · exfalso
      rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    · exact h1
  have hnd3 : p % 3 ≠ 0 := by
    intro h0
    rcases hp.2 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  let h := (p - 1) / 2
  have hh : 2 * h = p - 1 := by omega
  -- Step 1: Euler's criterion gives p ∣ 3^h - 1
  have ha_ndvd : ¬ p ∣ a.natAbs := by
    intro hd
    have hd_int : (p : Int) ∣ a := Int.ofNat_dvd_left.mpr hd
    have h3 : (p : Int) ∣ 3 := by
      rcases hd_int with ⟨k, rfl⟩
      rcases hqr with ⟨m, hm⟩
      refine ⟨(p : Int) * k * k - m, ?_⟩; grind
    have h3_nat : p ∣ 3 := Int.ofNat_dvd.mp h3
    have := Nat.le_of_dvd (by decide) h3_nat; omega
  have hflt : a.natAbs ^ (p - 1) % p = 1 := fermat_little_nat hp ha_ndvd
  have hsq_eq : (p : Int) ∣ ((a.natAbs : Int) ^ 2 - 3) := by
    have : (a.natAbs : Int) ^ 2 = a * a := by
      rw [Int.pow_succ, Int.pow_one, Int.natAbs_mul_self']
    rw [this]; exact hqr
  have hpow_congr : ∀ k : Nat, (p : Int) ∣ ((a.natAbs : Int) ^ (2 * k) - (3 : Int) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨m1, hm1⟩
      rcases hsq_eq with ⟨m2, hm2⟩
      refine ⟨m1 * (a.natAbs : Int) ^ 2 + (3 : Int) ^ k * m2, ?_⟩
      have h1 : (a.natAbs : Int) ^ (2 * (k + 1)) = (a.natAbs : Int) ^ (2 * k) * (a.natAbs : Int) ^ 2 := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, Int.pow_add]
      have h2 : (3 : Int) ^ (k + 1) = (3 : Int) ^ k * 3 := Int.pow_succ 3 k
      rw [h1, h2]
      have : (a.natAbs : Int) ^ (2 * k) * (a.natAbs : Int) ^ 2 - (3 : Int) ^ k * 3 =
             ((a.natAbs : Int) ^ (2 * k) - (3 : Int) ^ k) * (a.natAbs : Int) ^ 2 +
             (3 : Int) ^ k * ((a.natAbs : Int) ^ 2 - 3) := by grind
      rw [this, hm1, hm2]; grind
  have h3h_eq1 : (p : Int) ∣ ((3 : Int) ^ h - 1) := by
    have h1 := hpow_congr h
    rw [hh] at h1
    have h2 : (p : Int) ∣ ((a.natAbs : Int) ^ (p - 1) - 1) := by
      have hcast : ((a.natAbs ^ (p - 1) : Nat) : Int) = (a.natAbs : Int) ^ (p - 1) := by
        clear h1 hflt
        induction (p - 1) with
        | zero => rfl
        | succ n ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
      rw [← hcast]
      have hdiv := Nat.div_add_mod (a.natAbs ^ (p - 1)) p
      rw [hflt] at hdiv
      refine ⟨(a.natAbs ^ (p - 1) / p : Nat), ?_⟩
      omega
    rcases h1 with ⟨m1, hm1⟩
    rcases h2 with ⟨m2, hm2⟩
    refine ⟨m2 - m1, ?_⟩; grind
  -- Step 2: Gauss's lemma for a = 3 gives p ∣ (3^h - (-1)^c) * h!
  have hgauss := prod1Int_gauss3_neg_count hp5 hodd hnd3 h (Nat.le_refl h)
  have hperm := gauss3_perm_prod hp5 hodd hnd3
  have hlhs : prod1Int (fun i => ((3 * i : Nat) : Int)) h = (3 : Int) ^ h * (prod1 id h : Int) := by
    rw [prod1Int_ofNat (fun i => 3 * i) h, prod1_mul_const 3 h, Int.natCast_mul]
    congr 1
  have hrhs : prod1Int (fun i => (gauss3Map p i : Int)) h = (prod1 id h : Int) := by
    rw [prod1Int_ofNat (gauss3Map p) h, hperm]
  rw [hlhs, hrhs] at hgauss
  have hfac : (3 : Int) ^ h * (prod1 id h : Int) -
              (-1 : Int) ^ gauss3Count p h * (prod1 id h : Int) =
              ((3 : Int) ^ h - (-1 : Int) ^ gauss3Count p h) * (prod1 id h : Int) := by grind
  rw [hfac] at hgauss
  have hcop_fact : Nat.gcd p (prod1 id h) = 1 := prod1_id_coprime hp h (by omega)
  have hndvd_fact : ¬ (p : Int) ∣ (prod1 id h : Int) := by
    intro hd
    have hnat : p ∣ prod1 id h := Int.ofNat_dvd.mp hd
    have : p ∣ Nat.gcd p (prod1 id h) := Nat.dvd_gcd (Nat.dvd_refl p) hnat
    rw [hcop_fact] at this
    have := Nat.le_of_dvd (by decide) this; omega
  have h3h_sgn : (p : Int) ∣ ((3 : Int) ^ h - (-1 : Int) ^ gauss3Count p h) := by
    rcases prime_dvd_mul_int hp hgauss with hleft | hright
    · exact hleft
    · exact absurd hright hndvd_fact
  -- Step 3: Combining 3^h ≡ 1 and 3^h ≡ (-1)^c forces c even ⇒ p % 12 ∈ {1, 11}
  have hdiff : (p : Int) ∣ (1 - (-1 : Int) ^ gauss3Count p h) := by
    rcases h3h_eq1 with ⟨m1, hm1⟩
    rcases h3h_sgn with ⟨m2, hm2⟩
    refine ⟨m2 - m1, ?_⟩; grind
  have hc_even : gauss3Count p h % 2 = 0 := by
    by_cases hpar : gauss3Count p h % 2 = 0
    · exact hpar
    · exfalso
      have hodd_c : gauss3Count p h % 2 = 1 := by omega
      have hneg1 : (-1 : Int) ^ gauss3Count p h = -1 := by
        have hq : gauss3Count p h = 2 * (gauss3Count p h / 2) + 1 := by omega
        rw [hq, Int.pow_add, Int.pow_mul]
        have hsq1 : ((-1 : Int) ^ 2) = 1 := by decide
        rw [hsq1, Int.one_pow, Int.one_mul, Int.pow_one]
      rw [hneg1] at hdiff
      have h2 : (p : Int) ∣ 2 := by
        have : (1 : Int) - -1 = 2 := by decide
        rwa [this] at hdiff
      have h2_nat : p ∣ 2 := Int.ofNat_dvd.mp h2
      have := Nat.le_of_dvd (by decide) h2_nat; omega
  have hc_val : gauss3Count p h = p / 3 - p / 6 := by
    unfold gauss3Count
    have : ¬ (h ≤ p / 6) := by omega
    have : ¬ (h ≤ p / 3) := by omega
    simp [*]
  rw [hc_val] at hc_even
  have hp12 : p = 12 * (p / 12) + p % 12 := (Nat.div_add_mod p 12).symm
  have hr : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases hr with hr | hr | hr | hr
  · exact Or.inl hr
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr hr

/-- Every prime `p ≥ 5` dividing `W_3(y) = 4 y^2 - 3` satisfies `p % 12 = 1 ∨ p % 12 = 11`. -/
theorem W3_prime_factor_mod12 {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    {y : Int} (hdvd : (p : Int) ∣ chebW3 y) :
    p % 12 = 1 ∨ p % 12 = 11 := by
  apply three_qr_mod_twelve hp hp5 (a := 2 * y)
  have : (2 * y) * (2 * y) - 3 = chebW3 y := by unfold chebW3; grind
  rw [this]; exact hdvd

/-- Every prime `p ≥ 5` dividing `12 z^2 - 1` satisfies `p % 12 = 1 ∨ p % 12 = 11`. -/
theorem W3_div3_prime_factor_mod12 {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    {z : Int} (hdvd : (p : Int) ∣ (12 * z * z - 1)) :
    p % 12 = 1 ∨ p % 12 = 11 := by
  apply three_qr_mod_twelve hp hp5 (a := 6 * z)
  rcases hdvd with ⟨k, hk⟩
  refine ⟨3 * k, ?_⟩
  grind

/-! ### 6. Sharpness Witnesses & Infinite Family of Powerful `W_3(y)` (Even `y`) -/

/-- **Sharpness Witness for `v = 13` (Branch 1, `3 ∤ y`)**:
    `y = 363331237646648` is nonzero, even, not divisible by `3`, and
    `W_3(y) = 4 y^2 - 3 = 13^3 * 15503069909027^2` is powerful. -/
theorem W3_even_powerful_witness_13 :
    let y : Int := 363331237646648
    let u : Int := 15503069909027
    y ≠ 0 ∧ (2 : Int) ∣ y ∧ ¬ (3 : Int) ∣ y ∧
    chebW3 y = 13 ^ 3 * u ^ 2 ∧ IsPowerfulInt (chebW3 y) := by
  refine ⟨by decide, ⟨181665618823324, by decide⟩, ?_, by unfold chebW3; decide, ?_⟩
  · intro ⟨k, hk⟩; omega
  · have heq : chebW3 363331237646648 = 13 ^ 3 * 15503069909027 ^ 2 := by unfold chebW3; decide
    rw [heq]
    exact cube_mul_sq_isPowerfulInt 13 15503069909027

/-- **Sharpness Witness for `v = 23` (Branch 2, `y = 3 z`, `z` even)**:
    Explicit 48-digit even `z` with `12 z^2 - 1 = 23^3 * u^2` powerful. -/
theorem W3_div3_even_powerful_witness_23 :
    let z : Int := 231354997072007256797389183709603067061840395618
    let u : Int := 7265704875174581536415388635037562650432376069
    z ≠ 0 ∧ (2 : Int) ∣ z ∧
    12 * z * z - 1 = 23 ^ 3 * u ^ 2 ∧ IsPowerfulInt (12 * z * z - 1) := by
  refine ⟨by decide, ⟨115677498536003628398694591854801533530920197809, by decide⟩, by decide, ?_⟩
  have heq : 12 * (231354997072007256797389183709603067061840395618 : Int) *
             231354997072007256797389183709603067061840395618 - 1 =
             23 ^ 3 * 7265704875174581536415388635037562650432376069 ^ 2 := by decide
  rw [heq]
  exact cube_mul_sq_isPowerfulInt 23 7265704875174581536415388635037562650432376069

/-- 13th power of the fundamental unit `649 + 180 √13` of `X^2 - 13 W^2 = 1`. -/
def pellPow13 (A B : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 =>
    let (a, b) := pellPow13 A B n
    (a * A + 13 * b * B, a * B + b * A)

def unit13A : Int := (pellPow13 649 180 13).1
def unit13B : Int := (pellPow13 649 180 13).2

theorem unit13_norm : unit13A * unit13A - 13 * unit13B * unit13B = 1 := by decide
theorem unit13_pos : 2 ≤ unit13A ∧ 1 ≤ unit13B := by decide
theorem unit13_mod4 : unit13A % 4 = 1 ∧ unit13B % 4 = 0 := by decide
theorem unit13_mod3 : unit13A % 3 = 1 ∧ unit13B % 3 = 0 := by decide
theorem unit13_dvd13 : (13 : Int) ∣ unit13B := by
  refine ⟨unit13B / 13, by decide⟩

/-- Orbit on `X^2 - 13 W^2 = 3` starting at the `v = 13` witness and stepping by `(649 + 180√13)^13`. -/
def orbit13 : Nat → Int × Int
  | 0 => (726662475293296, 13 * 15503069909027)
  | k + 1 =>
    let (X, W) := orbit13 k
    (unit13A * X + 13 * unit13B * W, unit13B * X + unit13A * W)

theorem orbit13_invariants : ∀ k : Nat,
    let (X, W) := orbit13 k
    X * X - 13 * W * W = 3 ∧
    (4 : Int) ∣ X ∧
    (13 : Int) ∣ W ∧
    X % 3 = 1 ∧
    (k : Int) < X ∧
    0 < W := by
  intro k
  induction k with
  | zero =>
    refine ⟨by decide, ⟨181665618823324, by decide⟩, ⟨15503069909027, by decide⟩,
            by decide, by decide, by decide⟩
  | succ k ih =>
    rcases ih with ⟨hnorm, h4, h13, hmod3, hgt, hWpos⟩
    let X := (orbit13 k).1
    let W := (orbit13 k).2
    have hA_pos := unit13_pos.1
    have hB_pos := unit13_pos.2
    have hUnorm := unit13_norm
    have hA3 := unit13_mod3.1
    have hB3 := unit13_mod3.2
    have hX_pos : 0 < X := by omega
    dsimp only [orbit13]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- norm preservation
      change (unit13A * X + 13 * unit13B * W) * (unit13A * X + 13 * unit13B * W) -
             13 * (unit13B * X + unit13A * W) * (unit13B * X + unit13A * W) = 3
      have : (unit13A * X + 13 * unit13B * W) * (unit13A * X + 13 * unit13B * W) -
             13 * (unit13B * X + unit13A * W) * (unit13B * X + unit13A * W) =
             (unit13A * unit13A - 13 * unit13B * unit13B) * (X * X - 13 * W * W) := by grind
      rw [this, hUnorm, hnorm]; decide
    · -- 4 ∣ X'
      rcases h4 with ⟨x0, hx0⟩
      have hB4 : (4 : Int) ∣ unit13B := Int.dvd_of_emod_eq_zero unit13_mod4.2
      rcases hB4 with ⟨b0, hb0⟩
      refine ⟨unit13A * x0 + 13 * b0 * W, ?_⟩
      change unit13A * (orbit13 k).1 + 13 * unit13B * W = 4 * (unit13A * x0 + 13 * b0 * W)
      rw [hx0, hb0]; grind
    · -- 13 ∣ W'
      rcases h13 with ⟨w0, hw0⟩
      rcases unit13_dvd13 with ⟨b13, hb13⟩
      refine ⟨b13 * X + unit13A * w0, ?_⟩
      change unit13B * X + unit13A * (orbit13 k).2 = 13 * (b13 * X + unit13A * w0)
      rw [hw0, hb13]; grind
    · -- X' % 3 = 1
      change (unit13A * X + 13 * unit13B * W) % 3 = 1
      have hB3' : (3 : Int) ∣ unit13B := Int.dvd_of_emod_eq_zero hB3
      rcases hB3' with ⟨b3, hb3⟩
      have hA3' : unit13A = 3 * (unit13A / 3) + 1 := by
        have := Int.emod_add_mul_ediv unit13A 3; omega
      have hX3' : X = 3 * (X / 3) + 1 := by
        have := Int.emod_add_mul_ediv X 3; omega
      have : unit13A * X + 13 * unit13B * W =
             3 * (3 * (unit13A / 3) * (X / 3) + (unit13A / 3) + (X / 3) + 13 * b3 * W) + 1 := by
        rw [hA3', hX3', hb3]; grind
      rw [this, Int.mul_add_emod_self_left]; decide
    · -- (k + 1 : Int) < X'
      change ((k + 1 : Nat) : Int) < unit13A * X + 13 * unit13B * W
      have h1 : 2 * X ≤ unit13A * X := Int.mul_le_mul_of_nonneg_right hA_pos (by omega)
      have h2 : 0 ≤ 13 * unit13B * W := by
        have : 0 ≤ unit13B * W := Int.mul_nonneg (by omega) (by omega)
        grind
      omega
    · -- 0 < W'
      change 0 < unit13B * X + unit13A * W
      have h1 : 0 < unit13B * X := Int.mul_pos (by omega) hX_pos
      have h2 : 0 < unit13A * W := Int.mul_pos (by omega) hWpos
      omega

/-- **Infinite-Family Obstruction Theorem**:
    For every natural number `N`, there exists an even integer `y > N` with `3 ∤ y`
    such that `W_3(y) = 4 y^2 - 3` is powerful.
    Consequently, Erdős #364 cannot be settled by trying to show `W_3(y)` is never
    powerful for even `y`; any proof must couple `W_3(y)` with the powerfulness of `y`. -/
theorem W3_even_powerful_infinitely_many (N : Nat) :
    ∃ y : Int, (N : Int) < y ∧ (2 : Int) ∣ y ∧ ¬ (3 : Int) ∣ y ∧ IsPowerfulInt (chebW3 y) := by
  have hinv := orbit13_invariants (2 * N + 2)
  let X := (orbit13 (2 * N + 2)).1
  let W := (orbit13 (2 * N + 2)).2
  dsimp only at hinv
  rcases hinv with ⟨hnorm, h4, h13, hmod3, hgt, _⟩
  rcases h4 with ⟨x0, hx0⟩
  rcases h13 with ⟨u, hu⟩
  refine ⟨2 * x0, ?_, ⟨x0, rfl⟩, ?_, ?_⟩
  · omega
  · intro ⟨k, hk⟩
    have : (orbit13 (2 * N + 2)).1 % 3 = 0 := by
      rw [hx0]
      have : 4 * x0 = 2 * (2 * x0) := by grind
      rw [this, hk]
      have : 2 * (3 * k) = 3 * (2 * k) := by grind
      rw [this]; exact Int.mul_emod_right 3 _
    omega
  · have hW3 : chebW3 (2 * x0) = 13 ^ 3 * u ^ 2 := by
      unfold chebW3
      have hsq : 4 * (2 * x0) * (2 * x0) = (orbit13 (2 * N + 2)).1 * (orbit13 (2 * N + 2)).1 := by
        rw [hx0]; grind
      rw [hsq]
      have : (orbit13 (2 * N + 2)).1 * (orbit13 (2 * N + 2)).1 - 3 =
             13 * (orbit13 (2 * N + 2)).2 * (orbit13 (2 * N + 2)).2 := by omega
      rw [this, hu]
      simp [Int.pow_succ, Int.pow_zero]; grind
    rw [hW3]
    exact cube_mul_sq_isPowerfulInt 13 u

#print axioms powerful_mul_W3_not_dvd3
#print axioms powerful_mul_W3_dvd3
#print axioms W3_even_cube_kernel_mod24
#print axioms W3_div3_even_cube_kernel_mod24
#print axioms three_qr_mod_twelve
#print axioms W3_prime_factor_mod12
#print axioms W3_div3_prime_factor_mod12
#print axioms W3_even_powerful_witness_13
#print axioms W3_div3_even_powerful_witness_23
#print axioms W3_even_powerful_infinitely_many

end ChebyshevW3PowerfulStructure
