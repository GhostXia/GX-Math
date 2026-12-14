/-
  ConditionalP364FromEffectiveABC.lean
  ------------------------------------
  Zero-dependency pure Lean 4.36.0 conditional proof interface for Erdős Problem #364
  assuming OpenAI's `OAI.NumberTheory.ABC.Effective` (`strict_cutoff` / `explicit_abc_bound`).

  IMPORTANT STATUS NOTICE:
  This file lives in `erdos-364/if/` because every main theorem below is CONDITIONAL on
  an explicit effective-abc hypothesis matching `OAI.NumberTheory.ABC.Effective.Main`
  (OpenAI, December 2026; unreviewed / external). It does NOT claim an unconditional
  proof of Erdős Problem #364.

  What this module proves (zero Mathlib, zero `Real`, zero `sorry`, zero `native_decide`,
  standard axioms `[propext, Classical.choice, Quot.sound]` only):
  1. Pure-`Nat` radical `rad : Nat → Nat` with `rad_pos`, `rad_mul_le`, `rad_sq_eq`,
     and `rad_sq_le_of_powerful` (`IsPowerful n → (rad n)^2 ≤ n`).
  2. `p364_strict_cutoff_bound`:
     Under `OpenAIStrictCutoffThird N` (the exact rational-power form of
     `OAI.NumberTheory.ABC.Effective.strict_cutoff (1/3)`), EVERY consecutive powerful
     triple `(x, x+1, x+2)` satisfies `(x + 1)^2 < N`.
  3. `p364_explicit_abc_bound`:
     Under `OpenAIExplicitABCBound p q C` with `3 * p < q` (the exact rational-power
     form of `OAI.NumberTheory.ABC.Effective.explicit_abc_bound (p/q)`), EVERY
     consecutive powerful triple satisfies `(x + 1) ^ (q - 3 * p) < C ^ 2`.
  4. `p364_finiteness_from_openai_abc`:
     Immediate explicit finiteness of consecutive powerful triples under
     `OpenAIStrictCutoffThird N`.
  5. `p364_complete_nonexistence_from_cutoff_and_search`:
     Exact closing bridge: `OpenAIStrictCutoffThird N` + certified finite exclusion
     below `sqrt N` ⇒ NO three consecutive powerful numbers exist (`False`).
  6. `p364_arith_prog_gap_bound`:
     Under `OpenAIExplicitABCBound 1 5 C` (`δ = 1/5`), any coprime 3-term arithmetic
     progression of powerful numbers `(x, x+d, x+2d)` satisfies `x + d < C * d^6`.
-/

namespace ConditionalP364FromEffectiveABC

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

/-! ### 3. Radical Theorems (`rad_pos`, `rad_mul_le`, `rad_sq_eq`, `rad_sq_le_of_powerful`) -/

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

/-- Any squarefree positive integer `r` whose prime divisors all divide `m` divides `m`. -/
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

theorem rad_dvd_of_prime_dvd {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ p : Nat, IsPrime p → p ∣ a → p ∣ b) : rad a ∣ rad b := by
  apply sqfree_dvd_of_prime_dvd (rad a) (rad b) (rad_pos ha)
    (fun p hp => rad_squarefree hp ha)
  intro p hp hpa
  exact (prime_dvd_rad_iff hp hb).mpr (h p hp ((prime_dvd_rad_iff hp ha).mp hpa))

theorem rad_sq_eq {n : Nat} (hn : 0 < n) : rad (n * n) = rad n := by
  have h1 : rad (n * n) ∣ rad n := by
    apply rad_dvd_of_prime_dvd (Nat.mul_pos hn hn) hn
    intro p hp hd
    rcases prime_dvd_mul hp hd with h | h <;> exact h
  have h2 : rad n ∣ rad (n * n) := by
    apply rad_dvd_of_prime_dvd hn (Nat.mul_pos hn hn)
    intro p _ hd; exact Nat.dvd_trans hd (Nat.dvd_mul_right n n)
  exact Nat.dvd_antisymm h1 h2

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

/-- Key powerful-number bound: if `n` is powerful, then `(rad n)^2 ∣ n`, hence `(rad n)^2 ≤ n`. -/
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

/-! ### 4. OpenAI Effective `abc` Interface (`OAI.NumberTheory.ABC.Effective`) -/

/-- Exact rational-power formulation of `OAI.NumberTheory.ABC.Effective.strict_cutoff (1/3)`:
    every coprime triple `a + b = c` with `c ≥ N` satisfies `c < rad(a * b * c)^(4/3)`,
    equivalently `c^3 < rad(a * b * c)^4`. -/
def OpenAIStrictCutoffThird (N : Nat) : Prop :=
  ∀ a b c : Nat, 0 < a → 0 < b → a + b = c → Nat.gcd a b = 1 → N ≤ c →
    c ^ 3 < rad (a * b * c) ^ 4

/-- Exact rational-power formulation of `OAI.NumberTheory.ABC.Effective.explicit_abc_bound (p/q)`:
    every coprime triple `a + b = c` satisfies `c ≤ C^(1/q) * rad(a * b * c)^(1 + p/q)`,
    equivalently `c^q ≤ C * rad(a * b * c)^(q + p)`. -/
def OpenAIExplicitABCBound (p q C : Nat) : Prop :=
  ∀ a b c : Nat, 0 < a → 0 < b → a + b = c → Nat.gcd a b = 1 →
    c ^ q ≤ C * rad (a * b * c) ^ (q + p)

/-! ### 5. Conditional Theorems for Erdős Problem #364 -/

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

/-- Core radical bound for the triple `1 + x(x+2) = (x+1)^2`:
    if `x, x+1, x+2` are powerful, then `rad(1 * x(x+2) * (x+1)^2)^2 < (x + 1)^3`. -/
theorem powerful_triple_rad_sq_lt {x : Nat} (ht : IsPowerfulTriple x) :
    rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) ^ 2 < (x + 1) ^ 3 := by
  rcases ht with ⟨hx, hx1, hx2⟩
  have hpos_x : 0 < x := hx.1
  have hpos_x1 : 0 < x + 1 := hx1.1
  have hpos_x2 : 0 < x + 2 := hx2.1
  have hrad_le1 : rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) ≤
      rad (x * (x + 2)) * rad ((x + 1) * (x + 1)) := by
    rw [Nat.one_mul]
    exact rad_mul_le (Nat.mul_pos hpos_x hpos_x2) (Nat.mul_pos hpos_x1 hpos_x1)
  rw [rad_sq_eq hpos_x1] at hrad_le1
  have hrad_le2 : rad (x * (x + 2)) ≤ rad x * rad (x + 2) := rad_mul_le hpos_x hpos_x2
  have hrad_le : rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) ≤
      rad x * rad (x + 2) * rad (x + 1) :=
    Nat.le_trans hrad_le1 (Nat.mul_le_mul_right _ hrad_le2)
  have hsq_le : rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) ^ 2 ≤
      (rad x * rad x) * (rad (x + 2) * rad (x + 2)) * (rad (x + 1) * rad (x + 1)) := by
    have h1 := Nat.mul_le_mul hrad_le hrad_le
    have h2 : (rad x * rad (x + 2) * rad (x + 1)) * (rad x * rad (x + 2) * rad (x + 1)) =
              (rad x * rad x) * (rad (x + 2) * rad (x + 2)) * (rad (x + 1) * rad (x + 1)) := by grind
    have hpow : rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) ^ 2 =
                rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) *
                rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) := by simp [Nat.pow_succ]
    rw [hpow, ← h2]; exact h1
  have hpow_le : (rad x * rad x) * (rad (x + 2) * rad (x + 2)) * (rad (x + 1) * rad (x + 1)) ≤
      x * (x + 2) * (x + 1) := by
    have h12 := Nat.mul_le_mul (rad_sq_le_of_powerful hx) (rad_sq_le_of_powerful hx2)
    exact Nat.mul_le_mul h12 (rad_sq_le_of_powerful hx1)
  have hlt : x * (x + 2) * (x + 1) < (x + 1) ^ 3 := by
    have hsq : x * (x + 2) + 1 = (x + 1) * (x + 1) := by grind
    have hlt1 : x * (x + 2) < (x + 1) * (x + 1) := by omega
    have hlt2 : x * (x + 2) * (x + 1) < (x + 1) * (x + 1) * (x + 1) :=
      Nat.mul_lt_mul_of_pos_right hlt1 hpos_x1
    have hcube : (x + 1) ^ 3 = (x + 1) * (x + 1) * (x + 1) := by simp [Nat.pow_succ]
    rw [hcube]; exact hlt2
  exact Nat.lt_of_le_of_lt (Nat.le_trans hsq_le hpow_le) hlt

/-- **Theorem 1 (Strict Cutoff Bridge from `OAI.NumberTheory.ABC.Effective.strict_cutoff (1/3)`)**:
    assuming `OpenAIStrictCutoffThird N`, EVERY consecutive powerful triple `(x, x+1, x+2)`
    satisfies `(x + 1)^2 < N`. -/
theorem p364_strict_cutoff_bound {N x : Nat}
    (habc : OpenAIStrictCutoffThird N) (ht : IsPowerfulTriple x) :
    (x + 1) * (x + 1) < N := by
  by_cases hlt : (x + 1) * (x + 1) < N
  · exact hlt
  · exfalso
    have hge : N ≤ (x + 1) * (x + 1) := by omega
    have hadd : 1 + x * (x + 2) = (x + 1) * (x + 1) := by grind
    have hcop : Nat.gcd 1 (x * (x + 2)) = 1 := by simp
    have hpos_b : 0 < x * (x + 2) := Nat.mul_pos ht.1.1 ht.2.2.1
    have habc_app : ((x + 1) * (x + 1)) ^ 3 <
        rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) ^ 4 :=
      habc 1 (x * (x + 2)) ((x + 1) * (x + 1)) (by decide) hpos_b hadd hcop hge
    have hrad2 := powerful_triple_rad_sq_lt ht
    have hrad4 : rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) ^ 4 < ((x + 1) ^ 3) ^ 2 := by
      have h1 := nat_pow_lt_pow_left hrad2 2 (by decide)
      have h2 : (rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) ^ 2) ^ 2 =
                rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) ^ 4 := by
        rw [← Nat.pow_mul]
      rw [h2] at h1; exact h1
    have heq : ((x + 1) * (x + 1)) ^ 3 = ((x + 1) ^ 3) ^ 2 := by
      have hsq : (x + 1) * (x + 1) = (x + 1) ^ 2 := by simp [Nat.pow_succ]
      rw [hsq, ← Nat.pow_mul, ← Nat.pow_mul]
    omega

/-- **Theorem 2 (Explicit Multiplier Bound from `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`)**:
    assuming `OpenAIExplicitABCBound p q C` with `3 * p < q` (i.e. `δ = p/q < 1/3`),
    EVERY consecutive powerful triple `(x, x+1, x+2)` satisfies `(x + 1) ^ (q - 3 * p) < C ^ 2`. -/
theorem p364_explicit_abc_bound {p q C x : Nat}
    (hpq : 3 * p < q) (habc : OpenAIExplicitABCBound p q C) (ht : IsPowerfulTriple x) :
    (x + 1) ^ (q - 3 * p) < C ^ 2 := by
  have hadd : 1 + x * (x + 2) = (x + 1) * (x + 1) := by grind
  have hcop : Nat.gcd 1 (x * (x + 2)) = 1 := by simp
  have hpos_b : 0 < x * (x + 2) := Nat.mul_pos ht.1.1 ht.2.2.1
  have h1 : ((x + 1) * (x + 1)) ^ q ≤ C * rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) ^ (q + p) :=
    habc 1 (x * (x + 2)) ((x + 1) * (x + 1)) (by decide) hpos_b hadd hcop
  have h2 : (((x + 1) * (x + 1)) ^ q) ^ 2 ≤
      (C * rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) ^ (q + p)) ^ 2 :=
    nat_pow_le_pow_left h1 2
  have hL : (((x + 1) * (x + 1)) ^ q) ^ 2 = (x + 1) ^ (4 * q) := by
    have hsq : (x + 1) * (x + 1) = (x + 1) ^ 2 := by simp [Nat.pow_succ]
    rw [hsq, ← Nat.pow_mul, ← Nat.pow_mul]
    congr 1; omega
  have hR_eq : (C * rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) ^ (q + p)) ^ 2 =
      C ^ 2 * (rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) ^ 2) ^ (q + p) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (q + p) 2]
  have hrad2 := powerful_triple_rad_sq_lt ht
  have hrad_pow : (rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) ^ 2) ^ (q + p) <
      ((x + 1) ^ 3) ^ (q + p) :=
    nat_pow_lt_pow_left hrad2 (q + p) (by omega)
  have hC_pos : 0 < C ^ 2 := by
    by_cases hC0 : C = 0
    · subst hC0
      have h0 : 0 * rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) ^ (q + p) = 0 := Nat.zero_mul _
      rw [h0] at h1
      have : 1 ≤ ((x + 1) * (x + 1)) ^ q := Nat.one_le_pow q _ (by omega)
      omega
    · have hC1 : 1 ≤ C := by omega
      have : 1 ≤ C ^ 2 := Nat.one_le_pow 2 C hC1
      omega
  have hstrict : (x + 1) ^ (4 * q) < C ^ 2 * (x + 1) ^ (3 * (q + p)) := by
    have h3 : C ^ 2 * (rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) ^ 2) ^ (q + p) <
              C ^ 2 * ((x + 1) ^ 3) ^ (q + p) :=
      Nat.mul_lt_mul_of_pos_left hrad_pow hC_pos
    have hpow3 : ((x + 1) ^ 3) ^ (q + p) = (x + 1) ^ (3 * (q + p)) := (Nat.pow_mul _ _ _).symm
    rw [hpow3] at h3
    rw [hL, hR_eq] at h2
    exact Nat.lt_of_le_of_lt h2 h3
  have hsplit : (x + 1) ^ (4 * q) = (x + 1) ^ (q - 3 * p) * (x + 1) ^ (3 * (q + p)) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hsplit] at hstrict
  exact Nat.lt_of_mul_lt_mul_right hstrict

/-- **Theorem 3 (Conditional Finiteness of Erdős #364)**:
    under `OpenAIStrictCutoffThird N`, every consecutive powerful triple satisfies `x < N`. -/
theorem p364_finiteness_from_openai_abc {N : Nat} (habc : OpenAIStrictCutoffThird N) :
    ∀ x : Nat, IsPowerfulTriple x → x < N := by
  intro x ht
  have h := p364_strict_cutoff_bound habc ht
  have hle : x + 1 ≤ (x + 1) * (x + 1) := Nat.le_mul_self (x + 1)
  omega

/-- **Theorem 4 (Complete Closing Bridge: Effective `abc` Cutoff + Certified Finite Search ⇒ Erdős #364)**:
    if `OpenAIStrictCutoffThird N` holds AND no consecutive powerful triple exists with `(x+1)^2 < N`,
    then NO three consecutive powerful numbers exist anywhere in `ℕ`. -/
theorem p364_complete_nonexistence_from_cutoff_and_search {N : Nat}
    (habc : OpenAIStrictCutoffThird N)
    (hsearch : ∀ x : Nat, (x + 1) * (x + 1) < N → ¬ IsPowerfulTriple x) :
    ∀ x : Nat, ¬ IsPowerfulTriple x := by
  intro x ht
  exact hsearch x (p364_strict_cutoff_bound habc ht) ht

/-- **Theorem 5 (Coprime 3-Term Powerful Arithmetic Progression Bound)**:
    under `OpenAIExplicitABCBound 1 5 C` (`δ = 1/5`), any coprime powerful triple
    `(x, x+d, x+2d)` (`gcd(d, x) = 1`, `d ≥ 1`) satisfies `x + d < C * d^6`. -/
theorem p364_arith_prog_gap_bound {C d x : Nat} (hd : 0 < d) (hcop_dx : Nat.gcd d x = 1)
    (habc : OpenAIExplicitABCBound 1 5 C)
    (hx : IsPowerful x) (hx1 : IsPowerful (x + d)) (hx2 : IsPowerful (x + 2 * d)) :
    x + d < C * d ^ 6 := by
  have hadd : d * d + x * (x + 2 * d) = (x + d) * (x + d) := by grind
  have hcop_dx2 : Nat.gcd d (x + 2 * d) = 1 := by
    have hmod : (x + 2 * d) % d = x % d := Nat.add_mul_mod_self_right x 2 d
    have h1 : Nat.gcd d (x + 2 * d) = Nat.gcd ((x + 2 * d) % d) d := Nat.gcd_rec d (x + 2 * d)
    have h2 : Nat.gcd d x = Nat.gcd (x % d) d := Nat.gcd_rec d x
    rw [h1, hmod, ← h2, hcop_dx]
  have hcop_d_prod : Nat.gcd d (x * (x + 2 * d)) = 1 := by
    rw [Nat.gcd_comm]
    exact gcd_mul_eq_one (by rw [Nat.gcd_comm]; exact hcop_dx) (by rw [Nat.gcd_comm]; exact hcop_dx2)
  have hcop : Nat.gcd (d * d) (x * (x + 2 * d)) = 1 :=
    gcd_mul_eq_one hcop_d_prod hcop_d_prod
  have hpos_a : 0 < d * d := Nat.mul_pos hd hd
  have hpos_b : 0 < x * (x + 2 * d) := Nat.mul_pos hx.1 hx2.1
  have hpos_c : 0 < (x + d) * (x + d) := Nat.mul_pos hx1.1 hx1.1
  have h1 : ((x + d) * (x + d)) ^ 5 ≤
      C * rad ((d * d) * (x * (x + 2 * d)) * ((x + d) * (x + d))) ^ 6 :=
    habc (d * d) (x * (x + 2 * d)) ((x + d) * (x + d)) hpos_a hpos_b hadd hcop
  -- Bound rad(d^2 * x(x+2d) * (x+d)^2)^2 < d^2 * (x + d)^3
  have hrad_le1 : rad ((d * d) * (x * (x + 2 * d)) * ((x + d) * (x + d))) ≤
      rad (d * d) * rad (x * (x + 2 * d)) * rad ((x + d) * (x + d)) := by
    have ha := rad_mul_le (Nat.mul_pos hpos_a hpos_b) hpos_c
    have hb := rad_mul_le hpos_a hpos_b
    exact Nat.le_trans ha (Nat.mul_le_mul_right _ hb)
  rw [rad_sq_eq hd, rad_sq_eq hx1.1] at hrad_le1
  have hrad_le2 : rad (x * (x + 2 * d)) ≤ rad x * rad (x + 2 * d) := rad_mul_le hx.1 hx2.1
  have hrad_d : rad d ≤ d := Nat.le_of_dvd hd (rad_dvd_self hd)
  have hrad_le : rad ((d * d) * (x * (x + 2 * d)) * ((x + d) * (x + d))) ≤
      d * (rad x * rad (x + 2 * d) * rad (x + d)) := by
    have h_a : rad d * rad (x * (x + 2 * d)) * rad (x + d) ≤
               d * (rad x * rad (x + 2 * d)) * rad (x + d) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hrad_d hrad_le2)
    have h_b : d * (rad x * rad (x + 2 * d)) * rad (x + d) =
               d * (rad x * rad (x + 2 * d) * rad (x + d)) := by grind
    rw [← h_b]; exact Nat.le_trans hrad_le1 h_a
  have hrad2_lt : rad ((d * d) * (x * (x + 2 * d)) * ((x + d) * (x + d))) ^ 2 <
      d ^ 2 * (x + d) ^ 3 := by
    have hsq1 := Nat.mul_le_mul hrad_le hrad_le
    have hsq_eq : (d * (rad x * rad (x + 2 * d) * rad (x + d))) *
                  (d * (rad x * rad (x + 2 * d) * rad (x + d))) =
                  d ^ 2 * ((rad x * rad x) * (rad (x + 2 * d) * rad (x + 2 * d)) *
                           (rad (x + d) * rad (x + d))) := by
      simp [Nat.pow_succ]; grind
    have hpow_le : (rad x * rad x) * (rad (x + 2 * d) * rad (x + 2 * d)) *
                   (rad (x + d) * rad (x + d)) ≤ x * (x + 2 * d) * (x + d) :=
      Nat.mul_le_mul (Nat.mul_le_mul (rad_sq_le_of_powerful hx) (rad_sq_le_of_powerful hx2))
        (rad_sq_le_of_powerful hx1)
    have hlt_x : x * (x + 2 * d) * (x + d) < (x + d) ^ 3 := by
      have hlt1 : x * (x + 2 * d) < (x + d) * (x + d) := by
        have : 0 < d * d := hpos_a; omega
      have hlt2 := Nat.mul_lt_mul_of_pos_right hlt1 hx1.1
      have hcube : (x + d) ^ 3 = (x + d) * (x + d) * (x + d) := by simp [Nat.pow_succ]
      rw [hcube]; exact hlt2
    have hpow_rad : rad ((d * d) * (x * (x + 2 * d)) * ((x + d) * (x + d))) ^ 2 =
        rad ((d * d) * (x * (x + 2 * d)) * ((x + d) * (x + d))) *
        rad ((d * d) * (x * (x + 2 * d)) * ((x + d) * (x + d))) := by simp [Nat.pow_succ]
    rw [hpow_rad]
    have hd2_pos : 0 < d ^ 2 := by
      have : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d hd
      omega
    have h3 : d ^ 2 * ((rad x * rad x) * (rad (x + 2 * d) * rad (x + 2 * d)) *
                       (rad (x + d) * rad (x + d))) < d ^ 2 * (x + d) ^ 3 :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt hpow_le hlt_x) hd2_pos
    rw [hsq_eq] at hsq1
    exact Nat.lt_of_le_of_lt hsq1 h3
  have hC_pos : 0 < C := by
    by_cases hC0 : C = 0
    · subst hC0; simp at h1
      have : 1 ≤ ((x + d) * (x + d)) ^ 5 := Nat.one_le_pow 5 _ (by omega)
      omega
    · exact Nat.pos_of_ne_zero hC0
  have hrad6 : (rad ((d * d) * (x * (x + 2 * d)) * ((x + d) * (x + d))) ^ 2) ^ 3 <
      (d ^ 2 * (x + d) ^ 3) ^ 3 := nat_pow_lt_pow_left hrad2_lt 3 (by decide)
  have hrad6_eq : rad ((d * d) * (x * (x + 2 * d)) * ((x + d) * (x + d))) ^ 6 =
      (rad ((d * d) * (x * (x + 2 * d)) * ((x + d) * (x + d))) ^ 2) ^ 3 := by
    rw [← Nat.pow_mul]
  rw [hrad6_eq] at h1
  have hL : ((x + d) * (x + d)) ^ 5 = (x + d) ^ 10 := by
    have hsq : (x + d) * (x + d) = (x + d) ^ 2 := by simp [Nat.pow_succ]
    rw [hsq, ← Nat.pow_mul]
  rw [hL] at h1
  have hstrict : (x + d) ^ 10 < C * (d ^ 2 * (x + d) ^ 3) ^ 3 :=
    Nat.lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left hrad6 hC_pos)
  have hR_eq : C * (d ^ 2 * (x + d) ^ 3) ^ 3 = (C * d ^ 6) * (x + d) ^ 9 := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc]
  rw [hR_eq] at hstrict
  have hsplit : (x + d) ^ 10 = (x + d) * (x + d) ^ 9 := by
    rw [Nat.mul_comm]; rfl
  rw [hsplit] at hstrict
  exact Nat.lt_of_mul_lt_mul_right hstrict

#print axioms p364_strict_cutoff_bound
#print axioms p364_explicit_abc_bound
#print axioms p364_finiteness_from_openai_abc
#print axioms p364_complete_nonexistence_from_cutoff_and_search
#print axioms p364_arith_prog_gap_bound

end ConditionalP364FromEffectiveABC
