/-
  P364StrongPowerGapFromOAI.lean
  ------------------------------
  Zero-dependency pure Lean 4.36.0 conditional formalization of Erdős's 1976
  strong three-point power-gap conjecture (`erdos_364.variants.strong`) and
  fixed-gap finiteness for every gap `g ≥ 2` (including `g = 2` and Erdős's `g = 3`),
  directly interfacing OpenAI's uniform binary quartic polynomial radical bound on
  `F(U, V) = V * U * (U + u * V) * (U + v * V)` (`OAI.NumberTheory.ABC.Effective`,
  December 2026).

  IMPORTANT STATUS NOTICE:
  This file lives in `erdos-364/if/` because every main theorem below is CONDITIONAL
  on an explicit uniform quartic radical bound hypothesis matching
  `OAI.NumberTheory.ABC.Effective` (OpenAI, December 2026; external / unreviewed).
  It does NOT claim an unconditional proof of Erdős Problem #364 or its strong variant.

  What this module proves (zero Mathlib, zero `Real`, zero `sorry`, zero `native_decide`,
  standard axioms `[propext, Classical.choice, Quot.sound]` only):
  1. Pure-`Nat` radical `rad : Nat → Nat` with `rad_pos`, `rad_mul_le`, and
     `rad_sq_le_of_powerful` (`IsPowerful n → (rad n)^2 ≤ n`).
  2. `three_powerful_rad_sq_le` (unconditional):
     For any three powerful numbers `x < x + u < x + v` with `v ≤ x`,
     `rad (x * (x + u) * (x + v)) ^ 2 ≤ 4 * x ^ 3`.
  3. `p364_strong_gap_linear_bound` (Theorem E1):
     Under `OpenAIQuarticRadicalBound C e` (`1 ≤ C`, `1 ≤ e`), for ALL three
     powerful numbers `x < y < z` (with no upper bound assumed on `z - x`),
     `x ≤ 16 * C * (z - x) ^ e`.
  4. `p364_strong_power_gap_explicit_exponent` (Theorem E2):
     Under `OpenAIQuarticRadicalBound C e` (`1 ≤ C`, `1 ≤ e`), for ALL three
     powerful numbers `x < y < z` with `(16 * C) ^ 2 < x`,
     `x < (z - x) ^ (2 * e)` (i.e. `z - x > x ^ (1 / (2 * e))`).
  5. `p364_fixed_gap_finiteness` (Theorem E3):
     For EVERY fixed gap `g ≥ 2` (in particular `g = 2` consecutive triples and
     `g = 3` from Erdős 1976), under `OpenAIQuarticRadicalBound C e`, every
     powerful triple `x < y < z` with `z - x ≤ g` satisfies `x ≤ 16 * C * g ^ e`.
  6. `p364_strong_gap_general_exponent` (Theorem E4):
     Under `OpenAIQuarticRadicalBoundGen p q C e` with `3 * q < 2 * p`, every
     powerful triple `x < y < z` with `z - x ≤ x` satisfies
     `x ^ (2 * p - 3 * q) ≤ C ^ 2 * 4 ^ q * (z - x) ^ (2 * e)`.
-/

namespace P364StrongPowerGapFromOAI

/-! ### 1. Basic Definitions: Primality, Powerfulness, and Pure-`Nat` Radical -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsPowerful (n : Nat) : Prop :=
  0 < n ∧ ∀ p : Nat, IsPrime p → p ∣ n → p * p ∣ n

/-- Smallest divisor `≥ 2` of `n` (returns `0` if `n < 2`). -/
def minFacAux (n k : Nat) : Nat → Nat
  | 0 => n
  | fuel + 1 =>
    if k * k > n then n
    else if k ∣ n then k
    else minFacAux n (k + 1) fuel

def minFac (n : Nat) : Nat :=
  if n < 2 then 0 else minFacAux n 2 n

/-- Strip all factors of `p` from `n` (with `p ≥ 2`). -/
def stripFac (p : Nat) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n =>
    if p ∣ n then stripFac p fuel (n / p) else n

/-- Radical `rad n`: product of distinct prime factors of `n` (`rad 0 = 0`, `rad 1 = 1`). -/
def radAux : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, n =>
    if n ≤ 1 then 1
    else
      let p := minFac n
      p * radAux fuel (stripFac p n n)

def rad (n : Nat) : Nat :=
  if n = 0 then 0 else radAux n n

/-! ### 2. Elementary Prime & Divisibility Helpers -/

private theorem minFacAux_dvd : ∀ (fuel n k : Nat), 2 ≤ k → k ≤ n →
    (∀ d : Nat, 2 ≤ d → d < k → ¬ d ∣ n) →
    minFacAux n k fuel ∣ n := by
  intro fuel; induction fuel with
  | zero => intro n k _ _ _; exact Nat.dvd_refl n
  | succ fuel ih =>
    intro n k hk hkn hno
    unfold minFacAux
    split
    · exact Nat.dvd_refl n
    · split
      · assumption
      · have hk1 : k + 1 ≤ n := by
          by_cases h : k = n
          · subst h; exact absurd (Nat.dvd_refl k) (by assumption)
          · omega
        apply ih n (k + 1) (by omega) hk1
        intro d hd1 hd2
        by_cases hdk : d = k
        · subst hdk; assumption
        · exact hno d hd1 (by omega)

private theorem minFacAux_prime : ∀ (fuel n k : Nat), 2 ≤ k → k ≤ n → n - k ≤ fuel →
    (∀ d : Nat, 2 ≤ d → d < k → ¬ d ∣ n) →
    IsPrime (minFacAux n k fuel) := by
  intro fuel; induction fuel with
  | zero =>
    intro n k hk hkn hfuel hno
    have hkn_eq : k = n := by omega
    subst hkn_eq
    unfold minFacAux
    refine ⟨hk, fun d hd => ?_⟩
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdn : d = k
      · exact Or.inr hdn
      · exfalso
        have hd_pos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; rcases hd with ⟨q, hq⟩; omega)
        have hd_le : d ≤ k := Nat.le_of_dvd (by omega) hd
        exact hno d (by omega) (by omega) hd
  | succ fuel ih =>
    intro n k hk hkn hfuel hno
    unfold minFacAux
    split
    · rename_i hgt
      refine ⟨Nat.le_trans hk hkn, fun d hd => ?_⟩
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdn : d = n
        · exact Or.inr hdn
        · exfalso
          rcases hd with ⟨q, hq⟩
          have hd_pos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
          have hq_pos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; omega)
          have hd_ge2 : 2 ≤ d := by omega
          have hq_ge2 : 2 ≤ q := by
            by_cases hq1 : q = 1
            · subst hq1; omega
            · omega
          by_cases hdk : d < k
          · exact hno d hd_ge2 hdk ⟨q, hq⟩
          · by_cases hqk : q < k
            · exact hno q hq_ge2 hqk ⟨d, by rw [Nat.mul_comm]; exact hq⟩
            · have hmul : k * k ≤ d * q := Nat.mul_le_mul (by omega) (by omega)
              omega
    · split
      · rename_i _ hdvd
        refine ⟨hk, fun d hd => ?_⟩
        by_cases hd1 : d = 1
        · exact Or.inl hd1
        · by_cases hdk : d = k
          · exact Or.inr hdk
          · exfalso
            have hd_pos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; rcases hd with ⟨q, hq⟩; omega)
            have hd_le : d ≤ k := Nat.le_of_dvd (by omega) hd
            exact hno d (by omega) (by omega) (Nat.dvd_trans hd hdvd)
      · rename_i _ hndvd
        have hk1 : k + 1 ≤ n := by
          by_cases h : k = n
          · subst h; exact absurd (Nat.dvd_refl k) hndvd
          · omega
        apply ih n (k + 1) (by omega) hk1 (by omega)
        intro d hd1 hd2
        by_cases hdk : d = k
        · subst hdk; exact hndvd
        · exact hno d hd1 (by omega)

theorem minFac_prime {n : Nat} (hn : 2 ≤ n) : IsPrime (minFac n) := by
  unfold minFac
  rw [ite_eq_right (fun h => by omega)]
  exact minFacAux_prime n n 2 (by omega) hn (by omega) (fun d h1 h2 => by omega)

theorem minFac_dvd {n : Nat} (hn : 2 ≤ n) : minFac n ∣ n := by
  unfold minFac
  rw [ite_eq_right (fun h => by omega)]
  exact minFacAux_dvd n n 2 (by omega) hn (fun d h1 h2 => by omega)

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h2
      · exact h1
      · exfalso; have := Nat.gcd_dvd_right p a; rw [h2] at this; exact ha this
    have h1 : p ∣ p * b := Nat.dvd_mul_right p b
    have h2 : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd h1 hd
    rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h2
    exact h2

private theorem coprime_of_not_dvd {p m : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ m) :
    Nat.gcd p m = 1 := by
  rcases hp.2 (Nat.gcd p m) (Nat.gcd_dvd_left p m) with h1 | h2
  · exact h1
  · exfalso; have := Nat.gcd_dvd_right p m; rw [h2] at this; exact hnd this

private theorem mul_dvd_of_coprime {a b c : Nat} (hcop : Nat.gcd a b = 1)
    (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := by
  rcases ha with ⟨k, hk⟩
  have hbk : b ∣ k := by
    have h1 : b ∣ b * k := Nat.dvd_mul_right b k
    have h2 : b ∣ a * k := by rw [← hk]; exact hb
    have h3 : b ∣ Nat.gcd (a * k) (b * k) := Nat.dvd_gcd h2 h1
    rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h3
    exact h3
  rcases hbk with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [hk, hm, Nat.mul_assoc]

private theorem gcd_mul_eq_one {a b c : Nat} (ha : Nat.gcd a c = 1) (hb : Nat.gcd b c = 1) :
    Nat.gcd (a * b) c = 1 := by
  by_cases h1 : Nat.gcd (a * b) c = 1
  · exact h1
  · exfalso
    have hpos : 0 < Nat.gcd (a * b) c := by
      by_cases hc0 : c = 0
      · subst hc0
        have ha1 : a = 1 := by simpa using ha
        have hb1 : b = 1 := by simpa using hb
        subst ha1; subst hb1; simp at h1
      · exact Nat.gcd_pos_of_pos_right (a * b) (Nat.pos_of_ne_zero hc0)
    have hge2 : 2 ≤ Nat.gcd (a * b) c := by omega
    let p := minFac (Nat.gcd (a * b) c)
    have hp : IsPrime p := minFac_prime hge2
    have hpd : p ∣ Nat.gcd (a * b) c := minFac_dvd hge2
    have hpab : p ∣ a * b := Nat.dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have hpc : p ∣ c := Nat.dvd_trans hpd (Nat.gcd_dvd_right _ _)
    rcases prime_dvd_mul hp hpab with hpa | hpb
    · have : p ∣ Nat.gcd a c := Nat.dvd_gcd hpa hpc
      rw [ha] at this; have := Nat.le_of_dvd (by decide) this; have := hp.1; omega
    · have : p ∣ Nat.gcd b c := Nat.dvd_gcd hpb hpc
      rw [hb] at this; have := Nat.le_of_dvd (by decide) this; have := hp.1; omega

private theorem stripFac_dvd : ∀ (p fuel n : Nat), stripFac p fuel n ∣ n := by
  intro p fuel; induction fuel with
  | zero => intro n; exact Nat.dvd_refl n
  | succ fuel ih =>
    intro n; unfold stripFac
    split
    · rename_i hd
      have h1 := ih (n / p)
      rcases hd with ⟨q, hq⟩
      by_cases hp0 : p = 0
      · subst hp0; simp at hq; subst hq; exact Nat.dvd_zero _
      · have hdiv : n / p = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
        rw [hdiv]
        exact Nat.dvd_trans (by rwa [hdiv] at h1) ⟨p, by rw [Nat.mul_comm]; exact hq⟩
    · exact Nat.dvd_refl n

private theorem stripFac_pos : ∀ (p fuel n : Nat), 2 ≤ p → 0 < n → 0 < stripFac p fuel n := by
  intro p fuel; induction fuel with
  | zero => intro n _ hn; exact hn
  | succ fuel ih =>
    intro n hp hn; unfold stripFac
    split
    · rename_i hd
      rcases hd with ⟨q, hq⟩
      have hq_pos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; omega)
      have hdiv : n / p = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
      rw [hdiv]; exact ih q hp hq_pos
    · exact hn

private theorem stripFac_le : ∀ (p fuel n : Nat), stripFac p fuel n ≤ n := by
  intro p fuel; induction fuel with
  | zero => intro n; exact Nat.le_refl n
  | succ fuel ih =>
    intro n; unfold stripFac
    split
    · exact Nat.le_trans (ih (n / p)) (Nat.div_le_self n p)
    · exact Nat.le_refl n

private theorem stripFac_lt_of_dvd : ∀ (p fuel n : Nat), 2 ≤ p → 1 ≤ fuel → 0 < n → p ∣ n →
    stripFac p fuel n < n := by
  intro p fuel n hp hfuel hn hd
  cases fuel with
  | zero => omega
  | succ fuel' =>
    unfold stripFac
    split
    · have hle := stripFac_le p fuel' (n / p)
      have hlt : n / p < n := Nat.div_lt_self hn (by omega)
      omega
    · contradiction

private theorem stripFac_not_dvd : ∀ (p fuel n : Nat), 2 ≤ p → n ≤ fuel → 0 < n →
    ¬ p ∣ stripFac p fuel n := by
  intro p fuel; induction fuel with
  | zero => intro n _ hle hn; omega
  | succ fuel ih =>
    intro n hp hle hn; unfold stripFac
    split
    · rename_i hd
      rcases hd with ⟨q, hq⟩
      have hq_pos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; omega)
      have hdiv : n / p = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
      rw [hdiv]
      have hq_lt : q < n := by
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp
        omega
      exact ih q hp (by omega) hq_pos
    · assumption

private theorem dvd_stripFac_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    ∀ (fuel n : Nat), q ∣ n → q ∣ stripFac p fuel n := by
  intro fuel; induction fuel with
  | zero => intro n hd; exact hd
  | succ fuel ih =>
    intro n hd; unfold stripFac
    split
    · rename_i hpn
      apply ih
      rcases hpn with ⟨r, hr⟩
      have hdiv : n / p = r := by rw [hr, Nat.mul_div_cancel_left r (by have := hp.1; omega)]
      rw [hdiv]
      rw [hr] at hd
      rcases prime_dvd_mul hq hd with hqp | hqr
      · exfalso
        rcases hp.2 q hqp with h1 | h2
        · have := hq.1; omega
        · exact hne h2.symm
      · exact hqr
    · exact hd

/-! ### 3. Radical Theorems (`rad_pos`, `rad_mul_le`, `rad_sq_le_of_powerful`) -/

private theorem radAux_pos : ∀ (fuel n : Nat), 0 < n → 0 < radAux fuel n := by
  intro fuel; induction fuel with
  | zero => intro n _; unfold radAux; decide
  | succ fuel ih =>
    intro n hn; unfold radAux
    split
    · decide
    · rename_i hgt
      have hn2 : 2 ≤ n := by omega
      have hp := (minFac_prime hn2).1
      have hs := stripFac_pos (minFac n) n n hp hn
      exact Nat.mul_pos (by omega) (ih _ hs)

theorem rad_pos {n : Nat} (hn : 0 < n) : 0 < rad n := by
  unfold rad; rw [ite_eq_right (fun h => by omega)]
  exact radAux_pos n n hn

private theorem radAux_dvd_self : ∀ (fuel n : Nat), 0 < n → n ≤ fuel → radAux fuel n ∣ n := by
  intro fuel; induction fuel with
  | zero => intro n hn hle; omega
  | succ fuel ih =>
    intro n hn hle; unfold radAux
    split
    · exact Nat.one_dvd n
    · rename_i hgt
      have hn2 : 2 ≤ n := by omega
      let p := minFac n
      have hp : IsPrime p := minFac_prime hn2
      have hpd : p ∣ n := minFac_dvd hn2
      let m := stripFac p n n
      have hm_pos : 0 < m := stripFac_pos p n n hp.1 hn
      have hm_lt : m < n := stripFac_lt_of_dvd p n n hp.1 (by omega) hn hpd
      have hrad_m : radAux fuel m ∣ m := ih m hm_pos (by omega)
      have hm_dvd : m ∣ n := stripFac_dvd p n n
      have hnd : ¬ p ∣ m := stripFac_not_dvd p n n hp.1 (Nat.le_refl n) hn
      have hnd_rad : ¬ p ∣ radAux fuel m := fun h => hnd (Nat.dvd_trans h hrad_m)
      have hcop : Nat.gcd p (radAux fuel m) = 1 := coprime_of_not_dvd hp hnd_rad
      exact mul_dvd_of_coprime hcop hpd (Nat.dvd_trans hrad_m hm_dvd)

theorem rad_dvd_self {n : Nat} (hn : 0 < n) : rad n ∣ n := by
  unfold rad; rw [ite_eq_right (fun h => by omega)]
  exact radAux_dvd_self n n hn (Nat.le_refl n)

private theorem prime_dvd_radAux_iff : ∀ (fuel n p : Nat),
    IsPrime p → 0 < n → n ≤ fuel → (p ∣ radAux fuel n ↔ p ∣ n) := by
  intro fuel; induction fuel with
  | zero => intro n p _ hn hle; omega
  | succ fuel ih =>
    intro n p hp hn hle
    constructor
    · intro hd; exact Nat.dvd_trans hd (radAux_dvd_self (fuel + 1) n hn hle)
    · intro hd
      unfold radAux
      split
      · rename_i h1
        have hn1 : n = 1 := by omega
        subst hn1
        have := Nat.le_of_dvd (by decide) hd; have := hp.1; omega
      · rename_i hgt
        have hn2 : 2 ≤ n := by omega
        let q := minFac n
        have hq : IsPrime q := minFac_prime hn2
        have hqd : q ∣ n := minFac_dvd hn2
        let m := stripFac q n n
        have hm_pos : 0 < m := stripFac_pos q n n hq.1 hn
        have hm_lt : m < n := stripFac_lt_of_dvd q n n hq.1 (by omega) hn hqd
        by_cases hpq : p = q
        · subst hpq; exact Nat.dvd_mul_right _ _
        · have hpm : p ∣ m := dvd_stripFac_of_ne hq hp (fun h => hpq h.symm) n n hd
          have hprad : p ∣ radAux fuel m := (ih m p hp hm_pos (by omega)).mpr hpm
          exact Nat.dvd_trans hprad (Nat.dvd_mul_left _ q)

theorem prime_dvd_rad_iff {n p : Nat} (hp : IsPrime p) (hn : 0 < n) :
    p ∣ rad n ↔ p ∣ n := by
  unfold rad; rw [ite_eq_right (fun h => by omega)]
  exact prime_dvd_radAux_iff n n p hp hn (Nat.le_refl n)

private theorem radAux_squarefree : ∀ (fuel n p : Nat),
    IsPrime p → 0 < n → n ≤ fuel → ¬ (p * p ∣ radAux fuel n) := by
  intro fuel; induction fuel with
  | zero => intro n p _ hn hle; omega
  | succ fuel ih =>
    intro n p hp hn hle hpp
    unfold radAux at hpp
    split at hpp
    · have := Nat.le_of_dvd (by decide) hpp
      have := hp.1
      have : 4 ≤ p * p := Nat.mul_le_mul this this
      omega
    · rename_i hgt
      have hn2 : 2 ≤ n := by omega
      let q := minFac n
      have hq : IsPrime q := minFac_prime hn2
      have hqd : q ∣ n := minFac_dvd hn2
      let m := stripFac q n n
      have hm_pos : 0 < m := stripFac_pos q n n hq.1 hn
      have hm_lt : m < n := stripFac_lt_of_dvd q n n hq.1 (by omega) hn hqd
      by_cases hpq : p = q
      · subst hpq
        rcases hpp with ⟨k, hk⟩
        have hdiv : radAux fuel m = q * k := by
          have : q * (q * k) = q * radAux fuel m := by rw [← Nat.mul_assoc]; exact hk.symm
          exact (Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) this).symm
        have hpm : q ∣ m := Nat.dvd_trans ⟨k, hdiv⟩ (radAux_dvd_self fuel m hm_pos (by omega))
        exact stripFac_not_dvd q n n hp.1 (Nat.le_refl n) hn hpm
      · have hcop1 : Nat.gcd p q = 1 := by
          rcases hp.2 (Nat.gcd p q) (Nat.gcd_dvd_left p q) with h1 | h2
          · exact h1
          · exfalso
            have hpq_d : p ∣ q := by have := Nat.gcd_dvd_right p q; rwa [h2] at this
            rcases hq.2 p hpq_d with h1' | h2'
            · have := hp.1; omega
            · exact hpq h2'
        have hcop : Nat.gcd (p * p) q = 1 := gcd_mul_eq_one hcop1 hcop1
        have h1 : p * p ∣ p * p * radAux fuel m := Nat.dvd_mul_right _ _
        have h2 : p * p ∣ Nat.gcd (p * p * radAux fuel m) (q * radAux fuel m) :=
          Nat.dvd_gcd h1 hpp
        rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h2
        exact ih m p hp hm_pos (by omega) h2

theorem rad_squarefree {n p : Nat} (hp : IsPrime p) (hn : 0 < n) : ¬ (p * p ∣ rad n) := by
  unfold rad; rw [ite_eq_right (fun h => by omega)]
  exact radAux_squarefree n n p hp hn (Nat.le_refl n)

private theorem sqfree_dvd_of_prime_dvd : ∀ (r m : Nat),
    0 < r → (∀ p : Nat, IsPrime p → ¬ (p * p ∣ r)) →
    (∀ p : Nat, IsPrime p → p ∣ r → p ∣ m) → r ∣ m := by
  intro r; induction r using Nat.strongRecOn with
  | ind r ih =>
    intro m hr hsq hpm
    by_cases hr1 : r = 1
    · subst hr1; exact Nat.one_dvd m
    · have hr2 : 2 ≤ r := by omega
      let p := minFac r
      have hp : IsPrime p := minFac_prime hr2
      have hpr : p ∣ r := minFac_dvd hr2
      rcases hpr with ⟨r', hr'⟩
      have hr'_pos : 0 < r' := Nat.pos_of_ne_zero (by rintro rfl; omega)
      have hr'_lt : r' < r := by
        have : 2 * r' ≤ p * r' := Nat.mul_le_mul_right r' hp.1
        omega
      have hnd_p : ¬ p ∣ r' := fun h =>
        hsq p hp (by rcases h with ⟨k, hk⟩; exact ⟨k, by rw [hr', hk, Nat.mul_assoc]⟩)
      have hsq' : ∀ q : Nat, IsPrime q → ¬ (q * q ∣ r') := fun q hq hd =>
        hsq q hq (Nat.dvd_trans hd ⟨p, by rw [Nat.mul_comm]; exact hr'⟩)
      have hpm' : ∀ q : Nat, IsPrime q → q ∣ r' → q ∣ m := fun q hq hd =>
        hpm q hq (Nat.dvd_trans hd ⟨p, by rw [Nat.mul_comm]; exact hr'⟩)
      have hr'_dvd : r' ∣ m := ih r' hr'_lt m hr'_pos hsq' hpm'
      have hp_dvd : p ∣ m := hpm p hp ⟨r', hr'⟩
      have hcop : Nat.gcd p r' = 1 := coprime_of_not_dvd hp hnd_p
      rw [hr']
      exact mul_dvd_of_coprime hcop hp_dvd hr'_dvd

theorem rad_mul_dvd {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    rad (a * b) ∣ rad a * rad b := by
  apply sqfree_dvd_of_prime_dvd (rad (a * b)) (rad a * rad b)
    (rad_pos (Nat.mul_pos ha hb)) (fun p hp => rad_squarefree hp (Nat.mul_pos ha hb))
  intro p hp hd
  have hab : p ∣ a * b := (prime_dvd_rad_iff hp (Nat.mul_pos ha hb)).mp hd
  rcases prime_dvd_mul hp hab with hpa | hpb
  · exact Nat.dvd_trans ((prime_dvd_rad_iff hp ha).mpr hpa) (Nat.dvd_mul_right (rad a) (rad b))
  · exact Nat.dvd_trans ((prime_dvd_rad_iff hp hb).mpr hpb) (Nat.dvd_mul_left (rad b) (rad a))

theorem rad_mul_le {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    rad (a * b) ≤ rad a * rad b :=
  Nat.le_of_dvd (Nat.mul_pos (rad_pos ha) (rad_pos hb)) (rad_mul_dvd ha hb)

private theorem sqfree_sq_dvd_of_powerful : ∀ (r n : Nat),
    0 < r → (∀ p : Nat, IsPrime p → ¬ (p * p ∣ r)) →
    (∀ p : Nat, IsPrime p → p ∣ r → p * p ∣ n) → r * r ∣ n := by
  intro r; induction r using Nat.strongRecOn with
  | ind r ih =>
    intro n hr hsq hpp
    by_cases hr1 : r = 1
    · subst hr1; exact Nat.one_dvd n
    · have hr2 : 2 ≤ r := by omega
      let p := minFac r
      have hp : IsPrime p := minFac_prime hr2
      have hpr : p ∣ r := minFac_dvd hr2
      rcases hpr with ⟨r', hr'⟩
      have hr'_pos : 0 < r' := Nat.pos_of_ne_zero (by rintro rfl; omega)
      have hr'_lt : r' < r := by
        have : 2 * r' ≤ p * r' := Nat.mul_le_mul_right r' hp.1
        omega
      have hnd_p : ¬ p ∣ r' := fun h =>
        hsq p hp (by rcases h with ⟨k, hk⟩; exact ⟨k, by rw [hr', hk, Nat.mul_assoc]⟩)
      have hsq' : ∀ q : Nat, IsPrime q → ¬ (q * q ∣ r') := fun q hq hd =>
        hsq q hq (Nat.dvd_trans hd ⟨p, by rw [Nat.mul_comm]; exact hr'⟩)
      have hpp' : ∀ q : Nat, IsPrime q → q ∣ r' → q * q ∣ n := fun q hq hd =>
        hpp q hq (Nat.dvd_trans hd ⟨p, by rw [Nat.mul_comm]; exact hr'⟩)
      have hr'2_dvd : r' * r' ∣ n := ih r' hr'_lt n hr'_pos hsq' hpp'
      have hp2_dvd : p * p ∣ n := hpp p hp ⟨r', hr'⟩
      have hcop1 : Nat.gcd p r' = 1 := coprime_of_not_dvd hp hnd_p
      have hcop2 : Nat.gcd (p * p) r' = 1 := gcd_mul_eq_one hcop1 hcop1
      have hcop3 : Nat.gcd r' (p * p) = 1 := by rw [Nat.gcd_comm]; exact hcop2
      have hcop4 : Nat.gcd (r' * r') (p * p) = 1 := gcd_mul_eq_one hcop3 hcop3
      have hcop5 : Nat.gcd (p * p) (r' * r') = 1 := by rw [Nat.gcd_comm]; exact hcop4
      have hmul : (p * p) * (r' * r') ∣ n := mul_dvd_of_coprime hcop5 hp2_dvd hr'2_dvd
      have heq : (p * r') * (p * r') = (p * p) * (r' * r') := by grind
      rw [hr', heq]; exact hmul

theorem rad_sq_dvd_of_powerful {n : Nat} (hp : IsPowerful n) : rad n * rad n ∣ n := by
  apply sqfree_sq_dvd_of_powerful (rad n) n (rad_pos hp.1) (fun p h => rad_squarefree h hp.1)
  intro p hpr hd
  exact hp.2 p hpr ((prime_dvd_rad_iff hpr hp.1).mp hd)

theorem rad_sq_le_of_powerful {n : Nat} (hp : IsPowerful n) : rad n * rad n ≤ n :=
  Nat.le_of_dvd hp.1 (rad_sq_dvd_of_powerful hp)

/-! ### 4. OpenAI Uniform Binary Quartic Polynomial Radical Bound Interface -/

/-- Pure-`Nat` formulation of OpenAI's uniform binary quartic polynomial radical bound on
    `F(U, V) = V * U * (U + u * V) * (U + v * V)` evaluated at `(U, V) = (x, 1)`:
    `(7/4) * log x ≤ log rad(x * (x + u) * (x + v)) + e * log v + log C`,
    cleared of denominators by raising to the 4th power:
    `x ^ 7 ≤ C * v ^ e * rad (x * (x + u) * (x + v)) ^ 4`. -/
def OpenAIQuarticRadicalBound (C e : Nat) : Prop :=
  ∀ x u v : Nat, 1 ≤ x → 0 < u → u < v → v ≤ x →
    x ^ 7 ≤ C * v ^ e * rad (x * (x + u) * (x + v)) ^ 4

/-- General rational-exponent version of the uniform binary quartic radical bound:
    `x ^ p ≤ C * v ^ e * rad (x * (x + u) * (x + v)) ^ q` (effective for powerful triples
    whenever `3 * q < 2 * p`, e.g. `(p, q) = (7, 4)` gives `3 * 4 = 12 < 14 = 2 * 7`). -/
def OpenAIQuarticRadicalBoundGen (p q C e : Nat) : Prop :=
  ∀ x u v : Nat, 1 ≤ x → 0 < u → u < v → v ≤ x →
    x ^ p ≤ C * v ^ e * rad (x * (x + u) * (x + v)) ^ q

/-! ### 5. Unconditional Powerful-Triple Radical Bound & Direction E Theorems -/

private theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (nat_pow_le_pow_left h k) h

private theorem nat_pow_le_pow_right {a : Nat} (ha : 1 ≤ a) : ∀ {m n : Nat}, m ≤ n → a ^ m ≤ a ^ n := by
  intro m n hmn
  induction hmn with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    calc a ^ m ≤ a ^ k := ih
      _ = a ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ a ^ k * a := Nat.mul_le_mul_left _ ha
      _ = a ^ (k + 1) := rfl

/-- Core unconditional powerful-triple radical bound:
    for ANY three powerful numbers `x < x + u < x + v` with `v ≤ x`,
    `rad (x * (x + u) * (x + v)) ^ 2 ≤ 4 * x ^ 3`. -/
theorem three_powerful_rad_sq_le {x u v : Nat}
    (hx : IsPowerful x) (hy : IsPowerful (x + u)) (hz : IsPowerful (x + v))
    (hu : u < v) (hv : v ≤ x) :
    rad (x * (x + u) * (x + v)) ^ 2 ≤ 4 * x ^ 3 := by
  have hpos_x : 0 < x := hx.1
  have hpos_y : 0 < x + u := hy.1
  have hpos_z : 0 < x + v := hz.1
  have hrad1 : rad (x * (x + u) * (x + v)) ≤ rad (x * (x + u)) * rad (x + v) :=
    rad_mul_le (Nat.mul_pos hpos_x hpos_y) hpos_z
  have hrad2 : rad (x * (x + u)) ≤ rad x * rad (x + u) :=
    rad_mul_le hpos_x hpos_y
  have hrad_le : rad (x * (x + u) * (x + v)) ≤ rad x * rad (x + u) * rad (x + v) :=
    Nat.le_trans hrad1 (Nat.mul_le_mul_right _ hrad2)
  have hsq_le : rad (x * (x + u) * (x + v)) ^ 2 ≤
      (rad x * rad x) * (rad (x + u) * rad (x + u)) * (rad (x + v) * rad (x + v)) := by
    have hmul := Nat.mul_le_mul hrad_le hrad_le
    have hpow : rad (x * (x + u) * (x + v)) ^ 2 =
        rad (x * (x + u) * (x + v)) * rad (x * (x + u) * (x + v)) := by
      simp [Nat.pow_succ]
    have hrearr : (rad x * rad (x + u) * rad (x + v)) * (rad x * rad (x + u) * rad (x + v)) =
        (rad x * rad x) * (rad (x + u) * rad (x + u)) * (rad (x + v) * rad (x + v)) := by
      grind
    rw [hpow, ← hrearr]
    exact hmul
  have hpow_le : (rad x * rad x) * (rad (x + u) * rad (x + u)) * (rad (x + v) * rad (x + v)) ≤
      x * (x + u) * (x + v) :=
    Nat.mul_le_mul
      (Nat.mul_le_mul (rad_sq_le_of_powerful hx) (rad_sq_le_of_powerful hy))
      (rad_sq_le_of_powerful hz)
  have hprod_le : x * (x + u) * (x + v) ≤ 4 * x ^ 3 := by
    have hy_le : x + u ≤ 2 * x := by omega
    have hz_le : x + v ≤ 2 * x := by omega
    have h1 : x * (x + u) * (x + v) ≤ x * (2 * x) * (2 * x) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left x hy_le) hz_le
    have h2 : x * (2 * x) * (2 * x) = 4 * x ^ 3 := by
      simp [Nat.pow_succ]; grind
    rw [← h2]
    exact h1
  exact Nat.le_trans (Nat.le_trans hsq_le hpow_le) hprod_le

/-- **Theorem E1 (Strong Power-Gap Linear Bound — Unconditional on Gap Size)**:
    Assuming `OpenAIQuarticRadicalBound C e` (`1 ≤ C`, `1 ≤ e`), for ALL three
    powerful numbers `x < y < z` (with NO assumption `z - x ≤ x`),
    `x ≤ 16 * C * (z - x) ^ e`. -/
theorem p364_strong_gap_linear_bound {C e x y z : Nat}
    (hC : 1 ≤ C) (he : 1 ≤ e)
    (hoai : OpenAIQuarticRadicalBound C e)
    (hx : IsPowerful x) (hy : IsPowerful y) (hz : IsPowerful z)
    (hxy : x < y) (hyz : y < z) :
    x ≤ 16 * C * (z - x) ^ e := by
  by_cases hv : z - x ≤ x
  · let u := y - x
    let v := z - x
    have hx1 : 1 ≤ x := hx.1
    have hu_pos : 0 < u := by omega
    have huv : u < v := by omega
    have hy_eq : x + u = y := by omega
    have hz_eq : x + v = z := by omega
    have hy' : IsPowerful (x + u) := by rwa [hy_eq]
    have hz' : IsPowerful (x + v) := by rwa [hz_eq]
    have hbound : x ^ 7 ≤ C * v ^ e * rad (x * (x + u) * (x + v)) ^ 4 :=
      hoai x u v hx1 hu_pos huv hv
    have hrad2 : rad (x * (x + u) * (x + v)) ^ 2 ≤ 4 * x ^ 3 :=
      three_powerful_rad_sq_le hx hy' hz' huv hv
    have hrad4 : rad (x * (x + u) * (x + v)) ^ 4 ≤ 16 * x ^ 6 := by
      have hsq := nat_pow_le_pow_left hrad2 2
      have hL : (rad (x * (x + u) * (x + v)) ^ 2) ^ 2 = rad (x * (x + u) * (x + v)) ^ 4 := by
        rw [← Nat.pow_mul]
      have hR : (4 * x ^ 3) ^ 2 = 16 * x ^ 6 := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
      rw [hL, hR] at hsq
      exact hsq
    have hcomb : x ^ 7 ≤ (16 * C * v ^ e) * x ^ 6 := by
      have h1 : C * v ^ e * rad (x * (x + u) * (x + v)) ^ 4 ≤ C * v ^ e * (16 * x ^ 6) :=
        Nat.mul_le_mul_left (C * v ^ e) hrad4
      have h2 : C * v ^ e * (16 * x ^ 6) = (16 * C * v ^ e) * x ^ 6 := by grind
      rw [← h2]
      exact Nat.le_trans hbound h1
    have hx7 : x ^ 7 = x * x ^ 6 := by
      rw [Nat.mul_comm]; rfl
    have hx6_pos : 0 < x ^ 6 := by
      have : 1 ≤ x ^ 6 := Nat.one_le_pow 6 x hx1
      omega
    rw [hx7] at hcomb
    exact Nat.le_of_mul_le_mul_right hcomb hx6_pos
  · have hv1 : 1 ≤ z - x := by omega
    have hve : z - x ≤ (z - x) ^ e := by
      have h1 := nat_pow_le_pow_right hv1 he
      simpa using h1
    have hmul : (z - x) ^ e ≤ 16 * C * (z - x) ^ e := by
      have h16C : 1 ≤ 16 * C := by omega
      calc (z - x) ^ e = 1 * (z - x) ^ e := (Nat.one_mul _).symm
        _ ≤ (16 * C) * (z - x) ^ e := Nat.mul_le_mul_right _ h16C
    omega

/-- **Theorem E2 (Erdős 1976 Strong Three-Point Power-Gap Conjecture with Explicit Exponent)**:
    Assuming `OpenAIQuarticRadicalBound C e` (`1 ≤ C`, `1 ≤ e`), for ALL three
    powerful numbers `x < y < z` with `(16 * C) ^ 2 < x`,
    `x < (z - x) ^ (2 * e)`, i.e. `z - x > x ^ (1 / (2 * e))`. -/
theorem p364_strong_power_gap_explicit_exponent {C e x y z : Nat}
    (hC : 1 ≤ C) (he : 1 ≤ e)
    (hoai : OpenAIQuarticRadicalBound C e)
    (hx : IsPowerful x) (hy : IsPowerful y) (hz : IsPowerful z)
    (hxy : x < y) (hyz : y < z)
    (hbig : (16 * C) ^ 2 < x) :
    x < (z - x) ^ (2 * e) := by
  have hlin : x ≤ 16 * C * (z - x) ^ e :=
    p364_strong_gap_linear_bound hC he hoai hx hy hz hxy hyz
  have hsq : x ^ 2 ≤ (16 * C) ^ 2 * (z - x) ^ (2 * e) := by
    have h1 := nat_pow_le_pow_left hlin 2
    have hR : (16 * C * (z - x) ^ e) ^ 2 = (16 * C) ^ 2 * (z - x) ^ (2 * e) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm e 2]
    rw [hR] at h1
    exact h1
  have hv_pos : 0 < (z - x) ^ (2 * e) := by
    have hv1 : 1 ≤ z - x := by omega
    have : 1 ≤ (z - x) ^ (2 * e) := Nat.one_le_pow (2 * e) (z - x) hv1
    omega
  have hstrict : x ^ 2 < x * (z - x) ^ (2 * e) :=
    Nat.lt_of_le_of_lt hsq (Nat.mul_lt_mul_of_pos_right hbig hv_pos)
  have hx2 : x ^ 2 = x * x := by simp [Nat.pow_succ]
  rw [hx2] at hstrict
  exact Nat.lt_of_mul_lt_mul_left hstrict

/-- **Theorem E3 (Fixed-Gap Finiteness for Every Gap `g ≥ 2`)**:
    Assuming `OpenAIQuarticRadicalBound C e` (`1 ≤ C`, `1 ≤ e`), for EVERY fixed
    gap `g` (including `g = 2` consecutive triples and `g = 3` from Erdős 1976),
    every triple of powerful numbers `x < y < z` with `z - x ≤ g` satisfies
    `x ≤ 16 * C * g ^ e`. -/
theorem p364_fixed_gap_finiteness {C e g x y z : Nat}
    (hC : 1 ≤ C) (he : 1 ≤ e)
    (hoai : OpenAIQuarticRadicalBound C e)
    (hx : IsPowerful x) (hy : IsPowerful y) (hz : IsPowerful z)
    (hxy : x < y) (hyz : y < z) (hgap : z - x ≤ g) :
    x ≤ 16 * C * g ^ e := by
  have hlin : x ≤ 16 * C * (z - x) ^ e :=
    p364_strong_gap_linear_bound hC he hoai hx hy hz hxy hyz
  have hpow : (z - x) ^ e ≤ g ^ e := nat_pow_le_pow_left hgap e
  exact Nat.le_trans hlin (Nat.mul_le_mul_left (16 * C) hpow)

/-- Corollary of Theorem E3 for `g = 2` (three consecutive powerful numbers, Erdős #364). -/
theorem p364_consecutive_finiteness {C e x : Nat}
    (hC : 1 ≤ C) (he : 1 ≤ e)
    (hoai : OpenAIQuarticRadicalBound C e)
    (hx : IsPowerful x) (hx1 : IsPowerful (x + 1)) (hx2 : IsPowerful (x + 2)) :
    x ≤ 16 * C * 2 ^ e :=
  p364_fixed_gap_finiteness hC he hoai hx hx1 hx2 (by omega) (by omega) (by omega)

/-- Corollary of Theorem E3 for `g = 3` (Erdős 1976 gap-3 powerful triples). -/
theorem p364_gap3_finiteness {C e x y z : Nat}
    (hC : 1 ≤ C) (he : 1 ≤ e)
    (hoai : OpenAIQuarticRadicalBound C e)
    (hx : IsPowerful x) (hy : IsPowerful y) (hz : IsPowerful z)
    (hxy : x < y) (hyz : y < z) (hgap : z - x ≤ 3) :
    x ≤ 16 * C * 3 ^ e :=
  p364_fixed_gap_finiteness hC he hoai hx hy hz hxy hyz hgap

/-- **Theorem E4 (General Rational-Exponent Strong Gap Bound)**:
    Under `OpenAIQuarticRadicalBoundGen p q C e` with `3 * q < 2 * p`, for ALL three
    powerful numbers `x < y < z` with `z - x ≤ x`,
    `x ^ (2 * p - 3 * q) ≤ C ^ 2 * 4 ^ q * (z - x) ^ (2 * e)`. -/
theorem p364_strong_gap_general_exponent {p q C e x y z : Nat}
    (hpq : 3 * q < 2 * p)
    (hoai : OpenAIQuarticRadicalBoundGen p q C e)
    (hx : IsPowerful x) (hy : IsPowerful y) (hz : IsPowerful z)
    (hxy : x < y) (hyz : y < z) (hv : z - x ≤ x) :
    x ^ (2 * p - 3 * q) ≤ C ^ 2 * 4 ^ q * (z - x) ^ (2 * e) := by
  let u := y - x
  let v := z - x
  have hx1 : 1 ≤ x := hx.1
  have hu_pos : 0 < u := by omega
  have huv : u < v := by omega
  have hy_eq : x + u = y := by omega
  have hz_eq : x + v = z := by omega
  have hy' : IsPowerful (x + u) := by rwa [hy_eq]
  have hz' : IsPowerful (x + v) := by rwa [hz_eq]
  have hbound : x ^ p ≤ C * v ^ e * rad (x * (x + u) * (x + v)) ^ q :=
    hoai x u v hx1 hu_pos huv hv
  have hsq : x ^ (2 * p) ≤ C ^ 2 * v ^ (2 * e) * (rad (x * (x + u) * (x + v)) ^ 2) ^ q := by
    have h1 := nat_pow_le_pow_left hbound 2
    have hL : (x ^ p) ^ 2 = x ^ (2 * p) := by
      rw [← Nat.pow_mul, Nat.mul_comm p 2]
    have hR : (C * v ^ e * rad (x * (x + u) * (x + v)) ^ q) ^ 2 =
        C ^ 2 * v ^ (2 * e) * (rad (x * (x + u) * (x + v)) ^ 2) ^ q := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
          Nat.mul_comm e 2, Nat.mul_comm q 2]
    rw [hL, hR] at h1
    exact h1
  have hrad2 : rad (x * (x + u) * (x + v)) ^ 2 ≤ 4 * x ^ 3 :=
    three_powerful_rad_sq_le hx hy' hz' huv hv
  have hrad2q : (rad (x * (x + u) * (x + v)) ^ 2) ^ q ≤ 4 ^ q * x ^ (3 * q) := by
    have h1 := nat_pow_le_pow_left hrad2 q
    have hR : (4 * x ^ 3) ^ q = 4 ^ q * x ^ (3 * q) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    rw [hR] at h1
    exact h1
  have hcomb : x ^ (2 * p) ≤ (C ^ 2 * 4 ^ q * v ^ (2 * e)) * x ^ (3 * q) := by
    have h1 : C ^ 2 * v ^ (2 * e) * (rad (x * (x + u) * (x + v)) ^ 2) ^ q ≤
        C ^ 2 * v ^ (2 * e) * (4 ^ q * x ^ (3 * q)) :=
      Nat.mul_le_mul_left (C ^ 2 * v ^ (2 * e)) hrad2q
    have h2 : C ^ 2 * v ^ (2 * e) * (4 ^ q * x ^ (3 * q)) =
        (C ^ 2 * 4 ^ q * v ^ (2 * e)) * x ^ (3 * q) := by grind
    rw [← h2]
    exact Nat.le_trans hsq h1
  have hsplit : x ^ (2 * p) = x ^ (2 * p - 3 * q) * x ^ (3 * q) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hx3q_pos : 0 < x ^ (3 * q) := by
    have : 1 ≤ x ^ (3 * q) := Nat.one_le_pow (3 * q) x hx1
    omega
  rw [hsplit] at hcomb
  exact Nat.le_of_mul_le_mul_right hcomb hx3q_pos

#print axioms three_powerful_rad_sq_le
#print axioms p364_strong_gap_linear_bound
#print axioms p364_strong_power_gap_explicit_exponent
#print axioms p364_fixed_gap_finiteness
#print axioms p364_consecutive_finiteness
#print axioms p364_gap3_finiteness
#print axioms p364_strong_gap_general_exponent

end P364StrongPowerGapFromOAI
