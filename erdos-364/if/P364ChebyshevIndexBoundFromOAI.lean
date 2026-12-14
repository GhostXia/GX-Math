/-
  P364ChebyshevIndexBoundFromOAI.lean
  -----------------------------------
  Zero-dependency pure Lean 4.36.0 conditional formalization of Direction B:
  direct application of OpenAI's `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`
  (Theorem B, n = 2, P = 1, F = ℚ, E = ℚ(√d), b = 2) to the Chebyshev-Pell
  middle-term hierarchy `chebT y k` for Erdős Problem #364.

  IMPORTANT STATUS NOTICE:
  This file lives in `erdos-364/if/` because every main theorem below is CONDITIONAL on
  an explicit sharp-higher-abc hypothesis matching `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`
  (OpenAI, December 2026; unreviewed / external). It does NOT claim an unconditional
  proof of Erdős Problem #364.

  What this module proves (zero Mathlib, zero `Real`, zero `sorry`, zero `native_decide`,
  standard axioms `[propext, Classical.choice, Quot.sound]` only):
  1. Pure-`Nat` radical `rad : Nat → Nat` with `rad_pos`, `rad_dvd_self`, `rad_le_self`,
     `rad_mul_le`, and `rad_sq_le_of_powerful` (`IsPowerful n → (rad n)^2 ≤ n`).
  2. Pure-`Nat` Chebyshev polynomial `chebT y k` (`T_0(y) = 1`, `T_1(y) = y`,
     `T_{k+2}(y) = 2 y T_{k+1}(y) - T_k(y)`) with `chebT_step_ge`, `chebT_strict_mono`,
     `chebT_ge_pow`, and `chebT_pos`.
  3. `OpenAISharpHigherABCPell p q C`: exact pure-`Nat` interface for
     `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc` at `ε = p / q` applied to the
     Pell-unit zero-sum triple `η^k + η^{-k} - 2 * T_k(y) = 0` in `ℚ(√d)`.
  4. `powerful_chebT_general_bound`:
     Under `OpenAISharpHigherABCPell p q C` with `p < q` and `2 * (q + p) < k * (q - p)`,
     every powerful Chebyshev-Pell middle term `chebT y k` (`2 ≤ y`, `1 ≤ d ≤ y^2`)
     satisfies `y ^ (k * (q - p) - 2 * (q + p)) ≤ C ^ 2 * 16 ^ (q + p)` — even WITHOUT
     requiring the endpoints `chebT y k ± 1` to be powerful.
  5. `powerful_chebT_ge3_explicit_bound`:
     Specializing to `ε = 1/7` (`p = 1, q = 7`), for EVERY `k ≥ 3`:
     `y ^ (6 * k - 16) ≤ C ^ 2 * 16 ^ 8`.
  6. `powerful_chebT_ge3_base_and_index_bounds`:
     Simultaneous explicit uniform bounds on the base `y ≤ C * 65536`,
     the discriminant `d ≤ (C * 65536) ^ 2`, and the Chebyshev index
     `2 ^ (6 * k - 16) ≤ C ^ 2 * 16 ^ 8` for all `k ≥ 3`.
  7. `p364_triple_chebT_ge3_bounded`:
     Corollary for any consecutive powerful triple `IsPowerfulTriple x` centered at
     `x + 1 = chebT y k` (`k ≥ 3`), reducing all `k ≥ 3` to a bounded finite region.
-/

namespace P364ChebyshevIndexBoundFromOAI

/-! ### 1. Basic Definitions: Primality, Powerfulness, and Pure-`Nat` Radical -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsPowerful (n : Nat) : Prop :=
  0 < n ∧ ∀ p : Nat, IsPrime p → p ∣ n → p * p ∣ n

def IsPowerfulTriple (x : Nat) : Prop :=
  IsPowerful x ∧ IsPowerful (x + 1) ∧ IsPowerful (x + 2)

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

/-! ### 3. Radical Theorems (`rad_pos`, `rad_le_self`, `rad_mul_le`, `rad_sq_le_of_powerful`) -/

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

theorem rad_le_self {n : Nat} (hn : 0 < n) : rad n ≤ n :=
  Nat.le_of_dvd hn (rad_dvd_self hn)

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

/-! ### 4. Pure-`Nat` Chebyshev-Pell Polynomials `chebT y k` -/

/-- Pure-`Nat` Chebyshev polynomial of the first kind `T_k(y)` evaluated at `y`:
    `T_0(y) = 1`, `T_1(y) = y`, `T_{k+2}(y) = 2 * y * T_{k+1}(y) - T_k(y)`. -/
def chebT (y : Nat) : Nat → Nat
  | 0 => 1
  | 1 => y
  | k + 2 => 2 * y * chebT y (k + 1) - chebT y k

/-- Multiplicative step bound: for `y ≥ 1`, `y * T_k(y) ≤ T_{k+1}(y)`. -/
theorem chebT_step_ge {y : Nat} (hy : 1 ≤ y) : ∀ k : Nat, y * chebT y k ≤ chebT y (k + 1)
  | 0 => by simp [chebT]
  | k + 1 => by
    have ih : y * chebT y k ≤ chebT y (k + 1) := chebT_step_ge hy k
    have h1 : chebT y k ≤ y * chebT y k := by
      simpa using Nat.mul_le_mul_right (chebT y k) hy
    have h2 : chebT y (k + 1) ≤ y * chebT y (k + 1) := by
      simpa using Nat.mul_le_mul_right (chebT y (k + 1)) hy
    have htk_le : chebT y k ≤ y * chebT y (k + 1) :=
      Nat.le_trans (Nat.le_trans h1 ih) h2
    have hsum : y * chebT y (k + 1) + chebT y k ≤ 2 * y * chebT y (k + 1) := by
      have htwo : 2 * y * chebT y (k + 1) = y * chebT y (k + 1) + y * chebT y (k + 1) := by
        grind
      omega
    exact Nat.le_sub_of_add_le hsum

/-- Exponential lower bound: for `y ≥ 1`, `y ^ k ≤ T_k(y)`. -/
theorem chebT_ge_pow {y : Nat} (hy : 1 ≤ y) : ∀ k : Nat, y ^ k ≤ chebT y k
  | 0 => by simp [chebT]
  | k + 1 => by
    have ih := chebT_ge_pow hy k
    have hstep := chebT_step_ge hy k
    have hmul : y ^ (k + 1) ≤ y * chebT y k := by
      calc y ^ (k + 1) = y ^ k * y := rfl
        _ = y * y ^ k := Nat.mul_comm _ _
        _ ≤ y * chebT y k := Nat.mul_le_mul_left y ih
    exact Nat.le_trans hmul hstep

/-- Positivity: for `y ≥ 1`, `0 < T_k(y)`. -/
theorem chebT_pos {y : Nat} (hy : 1 ≤ y) (k : Nat) : 0 < chebT y k := by
  have h1 : 1 ≤ y ^ k := Nat.one_le_pow k y hy
  have h2 : y ^ k ≤ chebT y k := chebT_ge_pow hy k
  omega

/-- Strict monotonicity: for `y ≥ 2`, `T_k(y) < T_{k+1}(y)`. -/
theorem chebT_strict_mono {y : Nat} (hy : 2 ≤ y) (k : Nat) : chebT y k < chebT y (k + 1) := by
  have hpos : 0 < chebT y k := chebT_pos (by omega) k
  have hstep : y * chebT y k ≤ chebT y (k + 1) := chebT_step_ge (by omega) k
  have h2 : 2 * chebT y k ≤ y * chebT y k := Nat.mul_le_mul_right (chebT y k) hy
  omega

/-! ### 5. OpenAI `sharp_higher_abc` Interface (`OAI.NumberTheory.Vojta.Unbounded`) -/

/-- Exact pure-`Nat` interface for `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`
    (Theorem B, `n = 2, P = 1, F = ℚ, E = ℚ(√d), b = 2, ε = p/q`) applied to the
    Pell-unit zero-sum triple `η^k + η^{-k} - 2 * T_k(y) = 0` in `E = ℚ(√d)`
    (where `y^2 - 1 = d * z^2`, hence `1 ≤ d ≤ y^2`).

    In `sharp_higher_abc`:
    - `tupleHeight a = log(2 * T_k(y))`,
    - `radical a ≤ log(rad(2 * T_k(y)))`,
    - `charge ℚ E ≤ log(4 * d) / 2`,
    - `cost u ℚ = 1`.
    Exponentiating and raising to power `2 * q` yields this exact `Nat` inequality. -/
def OpenAISharpHigherABCPell (p q C : Nat) : Prop :=
  ∀ (y d k : Nat), 2 ≤ y → 1 ≤ d → 1 ≤ k → d ≤ y * y →
    (2 * chebT y k) ^ (2 * q) ≤ C ^ 2 * (rad (2 * chebT y k) ^ 2 * (4 * d)) ^ (q + p)

/-! ### 6. Direction B Main Theorems: Simultaneous Base, Discriminant & Index Bounds -/

private theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (nat_pow_le_pow_left h k) h

private theorem nat_pow_lt_pow_left {a b : Nat} (h : a < b) : ∀ k : Nat, 0 < k → a ^ k < b ^ k
  | 0, hk => by omega
  | 1, _ => by simpa using h
  | k + 2, _ => by
    have ih := nat_pow_lt_pow_left h (k + 1) (by omega)
    have hpos : 0 < b ^ (k + 1) := by
      have : 1 ≤ b ^ (k + 1) := Nat.one_le_pow (k + 1) b (by omega)
      omega
    calc a ^ (k + 2) = a ^ (k + 1) * a := rfl
      _ ≤ a ^ (k + 1) * b := Nat.mul_le_mul_left _ (by omega)
      _ < b ^ (k + 1) * b := Nat.mul_lt_mul_of_pos_right ih (by omega)
      _ = b ^ (k + 2) := rfl

/-- Core radical-discriminant bound for a powerful Chebyshev-Pell middle term:
    if `IsPowerful T` and `d ≤ y * y`, then `rad(2 * T)^2 * (4 * d) ≤ 16 * y^2 * T`. -/
theorem powerful_rad_mul_disc_le {T y d : Nat} (hpow : IsPowerful T) (hdy : d ≤ y * y) :
    rad (2 * T) ^ 2 * (4 * d) ≤ 16 * y ^ 2 * T := by
  have hT_pos : 0 < T := hpow.1
  have hrad_mul : rad (2 * T) ≤ rad 2 * rad T := rad_mul_le (by decide) hT_pos
  have hrad2 : rad 2 ≤ 2 := rad_le_self (by decide)
  have hrad_le : rad (2 * T) ≤ 2 * rad T :=
    Nat.le_trans hrad_mul (Nat.mul_le_mul_right (rad T) hrad2)
  have hrad_sq : rad (2 * T) ^ 2 ≤ 4 * T := by
    have h1 : rad (2 * T) ^ 2 ≤ (2 * rad T) ^ 2 := nat_pow_le_pow_left hrad_le 2
    have h2 : (2 * rad T) ^ 2 = 4 * (rad T * rad T) := by simp [Nat.pow_succ]; grind
    have h3 : 4 * (rad T * rad T) ≤ 4 * T := Nat.mul_le_mul_left 4 (rad_sq_le_of_powerful hpow)
    omega
  have hd_le : 4 * d ≤ 4 * y ^ 2 := by
    have hy2 : y * y = y ^ 2 := by simp [Nat.pow_succ]
    omega
  have hprod : rad (2 * T) ^ 2 * (4 * d) ≤ (4 * T) * (4 * y ^ 2) :=
    Nat.mul_le_mul hrad_sq hd_le
  have hrew : (4 * T) * (4 * y ^ 2) = 16 * y ^ 2 * T := by grind
  omega

/-- **Theorem 1 (General Direction B Power Bound from `sharp_higher_abc`)**:
    For any `p < q` and Chebyshev index `k` satisfying `2 * (q + p) < k * (q - p)`,
    assuming `OpenAISharpHigherABCPell p q C`, EVERY powerful Chebyshev-Pell middle term
    `chebT y k` (`2 ≤ y`, `1 ≤ d ≤ y^2`) satisfies
    `y ^ (k * (q - p) - 2 * (q + p)) ≤ C ^ 2 * 16 ^ (q + p)` — WITHOUT requiring
    `chebT y k - 1` or `chebT y k + 1` to be powerful. -/
theorem powerful_chebT_general_bound {p q C y d k : Nat}
    (hpq : p < q) (hk_exp : 2 * (q + p) < k * (q - p))
    (habc : OpenAISharpHigherABCPell p q C)
    (hy : 2 ≤ y) (hd1 : 1 ≤ d) (hdy : d ≤ y * y)
    (hpow : IsPowerful (chebT y k)) :
    y ^ (k * (q - p) - 2 * (q + p)) ≤ C ^ 2 * 16 ^ (q + p) := by
  have hk1 : 1 ≤ k := by
    by_cases hk0 : k = 0
    · subst hk0; simp at hk_exp
    · omega
  let T := chebT y k
  have hT_pos : 0 < T := hpow.1
  have habc_app : (2 * T) ^ (2 * q) ≤ C ^ 2 * (rad (2 * T) ^ 2 * (4 * d)) ^ (q + p) :=
    habc y d k hy hd1 hk1 hdy
  have hT_le_2T : T ^ (2 * q) ≤ (2 * T) ^ (2 * q) :=
    nat_pow_le_pow_left (by omega) (2 * q)
  have hrad_bound : rad (2 * T) ^ 2 * (4 * d) ≤ 16 * y ^ 2 * T :=
    powerful_rad_mul_disc_le hpow hdy
  have hpow_bound : (rad (2 * T) ^ 2 * (4 * d)) ^ (q + p) ≤ (16 * y ^ 2 * T) ^ (q + p) :=
    nat_pow_le_pow_left hrad_bound (q + p)
  have h1 : T ^ (2 * q) ≤ C ^ 2 * (16 * y ^ 2 * T) ^ (q + p) :=
    Nat.le_trans hT_le_2T (Nat.le_trans habc_app (Nat.mul_le_mul_left (C ^ 2) hpow_bound))
  have hR_expand : C ^ 2 * (16 * y ^ 2 * T) ^ (q + p) =
      (C ^ 2 * 16 ^ (q + p) * y ^ (2 * (q + p))) * T ^ (q + p) := by
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
    grind
  have hL_split : T ^ (2 * q) = T ^ (q - p) * T ^ (q + p) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hL_split, hR_expand] at h1
  have hT_pow_pos : 0 < T ^ (q + p) := by
    have : 1 ≤ T ^ (q + p) := Nat.one_le_pow (q + p) T hT_pos
    omega
  have hT_bound : T ^ (q - p) ≤ C ^ 2 * 16 ^ (q + p) * y ^ (2 * (q + p)) :=
    Nat.le_of_mul_le_mul_right h1 hT_pow_pos
  have hyk_le_T : y ^ k ≤ T := chebT_ge_pow (by omega) k
  have hy_pow_le : y ^ (k * (q - p)) ≤ T ^ (q - p) := by
    rw [Nat.pow_mul]
    exact nat_pow_le_pow_left hyk_le_T (q - p)
  have h2 : y ^ (k * (q - p)) ≤ (C ^ 2 * 16 ^ (q + p)) * y ^ (2 * (q + p)) :=
    Nat.le_trans hy_pow_le hT_bound
  have hyL_split : y ^ (k * (q - p)) =
      y ^ (k * (q - p) - 2 * (q + p)) * y ^ (2 * (q + p)) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hyL_split] at h2
  have hy_pow_pos : 0 < y ^ (2 * (q + p)) := by
    have : 1 ≤ y ^ (2 * (q + p)) := Nat.one_le_pow (2 * (q + p)) y (by omega)
    omega
  exact Nat.le_of_mul_le_mul_right h2 hy_pow_pos

/-- **Theorem 2 (Explicit `ε = 1/7` Bound for All `k ≥ 3`)**:
    Specializing `powerful_chebT_general_bound` to `p = 1, q = 7`, for EVERY `k ≥ 3`
    and any powerful Chebyshev-Pell middle term `chebT y k` (`2 ≤ y`, `1 ≤ d ≤ y^2`):
    `y ^ (6 * k - 16) ≤ C ^ 2 * 16 ^ 8`. -/
theorem powerful_chebT_ge3_explicit_bound {C y d k : Nat}
    (habc : OpenAISharpHigherABCPell 1 7 C)
    (hy : 2 ≤ y) (hd1 : 1 ≤ d) (hdy : d ≤ y * y) (hk : 3 ≤ k)
    (hpow : IsPowerful (chebT y k)) :
    y ^ (6 * k - 16) ≤ C ^ 2 * 16 ^ 8 := by
  have hk_exp : 2 * (7 + 1) < k * (7 - 1) := by omega
  have h := powerful_chebT_general_bound (p := 1) (q := 7) (by decide) hk_exp habc hy hd1 hdy hpow
  have hexp : k * (7 - 1) - 2 * (7 + 1) = 6 * k - 16 := by omega
  rw [hexp] at h
  exact h

/-- **Theorem 3 (Simultaneous Uniform Base, Discriminant, and Chebyshev-Index Bounds for `k ≥ 3`)**:
    Under `OpenAISharpHigherABCPell 1 7 C`, EVERY powerful Chebyshev-Pell middle term
    `chebT y k` with `k ≥ 3` (`2 ≤ y`, `1 ≤ d ≤ y^2`) satisfies simultaneously:
    (a) `y ≤ C * 65536` (uniform base bound independent of `k`),
    (b) `d ≤ (C * 65536) ^ 2` (uniform discriminant bound),
    (c) `2 ^ (6 * k - 16) ≤ C ^ 2 * 16 ^ 8` (uniform Chebyshev index bound independent of `y, d`). -/
theorem powerful_chebT_ge3_base_and_index_bounds {C y d k : Nat}
    (habc : OpenAISharpHigherABCPell 1 7 C)
    (hy : 2 ≤ y) (hd1 : 1 ≤ d) (hdy : d ≤ y * y) (hk : 3 ≤ k)
    (hpow : IsPowerful (chebT y k)) :
    y ≤ C * 65536 ∧ d ≤ (C * 65536) ^ 2 ∧ 2 ^ (6 * k - 16) ≤ C ^ 2 * 16 ^ 8 := by
  have hmain : y ^ (6 * k - 16) ≤ C ^ 2 * 16 ^ 8 :=
    powerful_chebT_ge3_explicit_bound habc hy hd1 hdy hk hpow
  have h16_8 : C ^ 2 * 16 ^ 8 = (C * 65536) ^ 2 := by
    have hnum : 16 ^ 8 = 65536 ^ 2 := by decide
    rw [hnum, ← Nat.mul_pow]
  have hy2_le : y ^ 2 ≤ y ^ (6 * k - 16) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hy2_bound : y ^ 2 ≤ (C * 65536) ^ 2 := by
    rw [← h16_8]; exact Nat.le_trans hy2_le hmain
  have hy_bound : y ≤ C * 65536 := by
    by_cases hle : y ≤ C * 65536
    · exact hle
    · exfalso
      have hlt : C * 65536 < y := by omega
      have hsq_lt : (C * 65536) ^ 2 < y ^ 2 := nat_pow_lt_pow_left hlt 2 (by decide)
      omega
  have hd_bound : d ≤ (C * 65536) ^ 2 := by
    have hy2_eq : y * y = y ^ 2 := by simp [Nat.pow_succ]
    omega
  have hk_bound : 2 ^ (6 * k - 16) ≤ C ^ 2 * 16 ^ 8 :=
    Nat.le_trans (nat_pow_le_pow_left hy (6 * k - 16)) hmain
  exact ⟨hy_bound, hd_bound, hk_bound⟩

/-- **Theorem 4 (Erdős #364 Corollary for Chebyshev-Pell Triples with `k ≥ 3`)**:
    Under `OpenAISharpHigherABCPell 1 7 C`, any consecutive powerful triple
    `(x, x+1, x+2)` centered at a Chebyshev-Pell middle term `x + 1 = chebT y k`
    with `k ≥ 3` (`2 ≤ y`, `1 ≤ d ≤ y^2`) lies inside the explicit finite region
    `y ≤ C * 65536`, `d ≤ (C * 65536) ^ 2`, and `2 ^ (6 * k - 16) ≤ C ^ 2 * 16 ^ 8`. -/
theorem p364_triple_chebT_ge3_bounded {C x y d k : Nat}
    (habc : OpenAISharpHigherABCPell 1 7 C)
    (hy : 2 ≤ y) (hd1 : 1 ≤ d) (hdy : d ≤ y * y) (hk : 3 ≤ k)
    (hx : x + 1 = chebT y k) (ht : IsPowerfulTriple x) :
    y ≤ C * 65536 ∧ d ≤ (C * 65536) ^ 2 ∧ 2 ^ (6 * k - 16) ≤ C ^ 2 * 16 ^ 8 := by
  have hpow : IsPowerful (chebT y k) := by rw [← hx]; exact ht.2.1
  exact powerful_chebT_ge3_base_and_index_bounds habc hy hd1 hdy hk hpow

#print axioms powerful_chebT_general_bound
#print axioms powerful_chebT_ge3_explicit_bound
#print axioms powerful_chebT_ge3_base_and_index_bounds
#print axioms p364_triple_chebT_ge3_bounded

end P364ChebyshevIndexBoundFromOAI
