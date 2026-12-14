/-
  P364BombieriLangCoupledSurface.lean
  -----------------------------------
  Zero-dependency pure Lean 4.36.0 formalization of Direction C:
  the coupled endpoint + middle-term log-general-type curve/surface reduction
  for degree-3 (`T_3(y) = y(4y^2 - 3)`) and degree-5 (`T_5(y) = y(16y^4 - 20y^2 + 5)`)
  Chebyshev-Pell powerful triples, interfaced with OpenAI's
  `OAI.NumberTheory.Vojta.height_bound_on_open` / `strong_bombieri_lang`
  (`TruncatedVojta.lean`) and `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`.

  IMPORTANT STATUS NOTICE:
  This file lives in `erdos-364/if/`:
  - Sections 1–4 are 100% UNCONDITIONAL pure-`Nat` theorems:
    coupling the endpoints `T_3(y) ± 1` (resp. `T_5(y) ± 1`) with the middle term
    `T_3(y) = y * W_3(y)` (resp. `T_5(y) = y * W_5(y)`) forces all four factors
    `y - 1, y, y + 1, W_3(y)` (resp. `W_5(y)`) to be powerful away from `3` (resp. `5`),
    lifting the uncoupled genus-0 Pell locus `W_3(y)` (where infinitely many powerful
    values exist) to the log-general-type divisor `F_3(y) = y(y-1)(y+1)(4y^2-3)` (deg 5)
    and `F_5(y) = y(y-1)(y+1)(16y^4-20y^2+5)` (deg 7) with sharp radical bounds
    `rad(F_3(y))^2 ≤ 3 * F_3(y)` and `rad(F_5(y))^2 ≤ 5 * F_5(y)`.
  - Section 5 is CONDITIONAL on `OpenAIVojtaCurveBound` (the rational-power interface
    of `OAI.NumberTheory.Vojta.height_bound_on_open` on `(ℙ¹, D_F)`) or
    `OpenAIExplicitABCBound 1 5 C`, yielding explicit height bounds and ruling out
    any infinite parametric family of Chebyshev-Pell powerful triples.

  Zero Mathlib, zero `Real`, zero `sorry`, zero `native_decide`,
  standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

namespace P364BombieriLangCoupledSurface

/-! ### 1. Basic Definitions: Primality, Powerfulness, Away-From Powerfulness, Radical -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsPowerful (n : Nat) : Prop :=
  0 < n ∧ ∀ p : Nat, IsPrime p → p ∣ n → p * p ∣ n

def IsPowerfulTriple (x : Nat) : Prop :=
  IsPowerful x ∧ IsPowerful (x + 1) ∧ IsPowerful (x + 2)

/-- `n` is powerful away from `m`: `n > 0` and every prime `p ∣ n` not dividing `m`
    satisfies `p^2 ∣ n`. -/
def IsPowerfulAwayFrom (m n : Nat) : Prop :=
  0 < n ∧ ∀ p : Nat, IsPrime p → ¬ (p ∣ m) → p ∣ n → p * p ∣ n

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

/-! ### 2. Elementary Prime, Divisibility & Radical Helpers -/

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

/-! ### 3. Radical Bound for `IsPowerfulAwayFrom` -/

theorem IsPowerfulAwayFrom.mul {m a b : Nat}
    (ha : IsPowerfulAwayFrom m a) (hb : IsPowerfulAwayFrom m b) :
    IsPowerfulAwayFrom m (a * b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp hnd hd => ?_⟩
  rcases prime_dvd_mul hp hd with hpa | hpb
  · exact Nat.dvd_trans (ha.2 p hp hnd hpa) (Nat.dvd_mul_right a b)
  · exact Nat.dvd_trans (hb.2 p hp hnd hpb) (Nat.dvd_mul_left b a)

/-- If `a * b` is powerful and no prime `p ∤ m` divides both `a` and `b`,
    then `a` is powerful away from `m`. -/
theorem IsPowerfulAwayFrom.of_powerful_mul_left {m a b : Nat}
    (ha_pos : 0 < a) (hp : IsPowerful (a * b))
    (hcop : ∀ p : Nat, IsPrime p → ¬ (p ∣ m) → p ∣ a → ¬ (p ∣ b)) :
    IsPowerfulAwayFrom m a := by
  refine ⟨ha_pos, fun p hpr hnd hpa => ?_⟩
  have hpp_ab : p * p ∣ a * b := hp.2 p hpr (Nat.dvd_trans hpa (Nat.dvd_mul_right a b))
  have hnb : ¬ (p ∣ b) := hcop p hpr hnd hpa
  have hcop1 : Nat.gcd p b = 1 := coprime_of_not_dvd hpr hnb
  have hcop2 : Nat.gcd (p * p) b = 1 := gcd_mul_eq_one hcop1 hcop1
  have h1 : p * p ∣ p * p * a := Nat.dvd_mul_right (p * p) a
  have h2 : p * p ∣ b * a := by rw [Nat.mul_comm b a]; exact hpp_ab
  have h3 : p * p ∣ Nat.gcd (p * p * a) (b * a) := Nat.dvd_gcd h1 h2
  rw [Nat.gcd_mul_right, hcop2, Nat.one_mul] at h3
  exact h3

/-- Sharp radical bound for `IsPowerfulAwayFrom q n` with `q` prime:
    `(rad n)^2 ∣ q * n`, hence `(rad n)^2 ≤ q * n`. -/
theorem rad_sq_dvd_of_powerful_away_prime {q n : Nat} (hq : IsPrime q)
    (hp : IsPowerfulAwayFrom q n) : rad n * rad n ∣ q * n := by
  apply sqfree_sq_dvd_of_powerful (rad n) (q * n) (rad_pos hp.1)
    (fun p h => rad_squarefree h hp.1)
  intro p hpr hd
  have hpn : p ∣ n := (prime_dvd_rad_iff hpr hp.1).mp hd
  by_cases hpq : p = q
  · subst hpq; exact Nat.mul_dvd_mul_left p hpn
  · have hnd : ¬ (p ∣ q) := by
      intro hdiv
      rcases hq.2 p hdiv with h1 | h2
      · have := hpr.1; omega
      · exact hpq h2
    exact Nat.dvd_trans (hp.2 p hpr hnd hpn) (Nat.dvd_mul_left n q)

theorem rad_sq_le_of_powerful_away_prime {q n : Nat} (hq : IsPrime q)
    (hp : IsPowerfulAwayFrom q n) : rad n * rad n ≤ q * n :=
  Nat.le_of_dvd (Nat.mul_pos (by have := hq.1; omega) hp.1)
    (rad_sq_dvd_of_powerful_away_prime hq hp)

theorem prime_3 : IsPrime 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
  rcases hd with ⟨k, hk⟩
  match d with
  | 0 => simp at hk
  | 1 => exact Or.inl rfl
  | 2 => omega
  | 3 => exact Or.inr rfl
  | _ + 4 => omega

theorem prime_5 : IsPrime 5 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 5 := Nat.le_of_dvd (by decide) hd
  rcases hd with ⟨k, hk⟩
  match d with
  | 0 => simp at hk
  | 1 => exact Or.inl rfl
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact Or.inr rfl
  | _ + 6 => omega

private theorem dvd_of_dvd_add_left {p a b : Nat} (ha : p ∣ a) (hab : p ∣ a + b) : p ∣ b := by
  rcases ha with ⟨k, rfl⟩
  rcases hab with ⟨m, hm⟩
  refine ⟨m - k, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem prime_dvd_of_dvd_sq {p a : Nat} (hp : IsPrime p) (hd : p ∣ a ^ 2) : p ∣ a := by
  have hsq : a ^ 2 = a * a := by simp [Nat.pow_succ]
  rw [hsq] at hd
  rcases prime_dvd_mul hp hd with h | h <;> exact h

/-! ### 4. Unconditional Coupled Chebyshev-Pell Factor Theorems (Degree 3 & Degree 5) -/

def W3 (y : Nat) : Nat := 4 * y * y - 3
def T3 (y : Nat) : Nat := y * W3 y
def F3 (y : Nat) : Nat := y * (y - 1) * (y + 1) * W3 y

def W5 (y : Nat) : Nat := 16 * y ^ 4 - 20 * y ^ 2 + 5
def T5 (y : Nat) : Nat := y * W5 y
def F5 (y : Nat) : Nat := y * (y - 1) * (y + 1) * W5 y

private theorem y_sq_ge_four {y : Nat} (hy : 2 ≤ y) : 4 ≤ y * y :=
  Nat.mul_le_mul hy hy

theorem W3_pos {y : Nat} (hy : 2 ≤ y) : 0 < W3 y := by
  unfold W3
  have h := y_sq_ge_four hy
  have h4 : 4 * y * y = 4 * (y * y) := Nat.mul_assoc 4 y y
  omega

theorem T3_pos {y : Nat} (hy : 2 ≤ y) : 1 ≤ T3 y := by
  unfold T3
  have hw := W3_pos hy
  have : 1 * 1 ≤ y * W3 y := Nat.mul_le_mul (by omega) hw
  omega

theorem T3_sub_one {y : Nat} (hy : 2 ≤ y) :
    T3 y - 1 = (y - 1) * (2 * y + 1) ^ 2 := by
  unfold T3 W3
  have hsq : 4 ≤ y * y := y_sq_ge_four hy
  have h4 : 4 * y * y = 4 * (y * y) := Nat.mul_assoc 4 y y
  have hpow : (2 * y + 1) ^ 2 = (2 * y + 1) * (2 * y + 1) := by simp [Nat.pow_succ]
  rw [hpow]
  have h1 : 4 * y * y - 3 + 3 = 4 * y * y := by omega
  have h2 : y * (4 * y * y - 3) + 3 * y = 4 * y * y * y := by grind
  have h3 : (y - 1) * ((2 * y + 1) * (2 * y + 1)) + 3 * y + 1 = 4 * y * y * y := by
    have : (y - 1) + 1 = y := by omega
    grind
  omega

theorem T3_add_one {y : Nat} (hy : 2 ≤ y) :
    T3 y + 1 = (y + 1) * (2 * y - 1) ^ 2 := by
  unfold T3 W3
  have hsq : 4 ≤ y * y := y_sq_ge_four hy
  have h4 : 4 * y * y = 4 * (y * y) := Nat.mul_assoc 4 y y
  have hpow : (2 * y - 1) ^ 2 = (2 * y - 1) * (2 * y - 1) := by simp [Nat.pow_succ]
  rw [hpow]
  have h1 : 4 * y * y - 3 + 3 = 4 * y * y := by omega
  have h2 : y * (4 * y * y - 3) + 3 * y = 4 * y * y * y := by grind
  have h3 : (y + 1) * ((2 * y - 1) * (2 * y - 1)) + 3 * y = 4 * y * y * y + 1 := by
    have : (2 * y - 1) + 1 = 2 * y := by omega
    grind
  omega

private theorem W5_sub_safe {y : Nat} (hy : 2 ≤ y) : 20 * y ^ 2 ≤ 16 * y ^ 4 := by
  have hsq : 4 ≤ y ^ 2 := by
    have h := y_sq_ge_four hy
    have h2 : y ^ 2 = y * y := by simp [Nat.pow_succ]
    omega
  have h4 : y ^ 4 = y ^ 2 * y ^ 2 := by
    rw [← Nat.pow_add]
  rw [h4]
  have hmul : 16 * (4 * y ^ 2) ≤ 16 * (y ^ 2 * y ^ 2) :=
    Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right (y ^ 2) hsq)
  omega

theorem W5_pos (y : Nat) : 0 < W5 y := by
  unfold W5; omega

theorem T5_pos {y : Nat} (hy : 2 ≤ y) : 1 ≤ T5 y := by
  unfold T5
  have hw := W5_pos y
  have : 1 * 1 ≤ y * W5 y := Nat.mul_le_mul (by omega) hw
  omega

theorem T5_sub_one {y : Nat} (hy : 2 ≤ y) :
    T5 y - 1 = (y - 1) * (4 * y ^ 2 + 2 * y - 1) ^ 2 := by
  unfold T5 W5
  have hsafe : 20 * y ^ 2 ≤ 16 * y ^ 4 := W5_sub_safe hy
  have hpow2 : (4 * y ^ 2 + 2 * y - 1) ^ 2 =
      (4 * y ^ 2 + 2 * y - 1) * (4 * y ^ 2 + 2 * y - 1) := by simp [Nat.pow_succ]
  rw [hpow2]
  have hy2 : y ^ 2 = y * y := by simp [Nat.pow_succ]
  have hy4 : y ^ 4 = y * y * y * y := by simp [Nat.pow_succ]
  have h_sub1 : (4 * y ^ 2 + 2 * y - 1) + 1 = 4 * y ^ 2 + 2 * y := by omega
  have h_suby : (y - 1) + 1 = y := by omega
  have hL : y * (16 * y ^ 4 - 20 * y ^ 2 + 5) + 20 * y * y ^ 2 =
      16 * y * y ^ 4 + 5 * y := by
    have : 16 * y ^ 4 - 20 * y ^ 2 + 20 * y ^ 2 = 16 * y ^ 4 := by omega
    grind
  have hR : (y - 1) * ((4 * y ^ 2 + 2 * y - 1) * (4 * y ^ 2 + 2 * y - 1)) +
      20 * y * y ^ 2 + 1 = 16 * y * y ^ 4 + 5 * y := by
    rw [hy4, hy2] at *; grind
  omega

theorem T5_add_one {y : Nat} (hy : 2 ≤ y) :
    T5 y + 1 = (y + 1) * (4 * y ^ 2 - 2 * y - 1) ^ 2 := by
  unfold T5 W5
  have hsafe : 20 * y ^ 2 ≤ 16 * y ^ 4 := W5_sub_safe hy
  have hpow2 : (4 * y ^ 2 - 2 * y - 1) ^ 2 =
      (4 * y ^ 2 - 2 * y - 1) * (4 * y ^ 2 - 2 * y - 1) := by simp [Nat.pow_succ]
  rw [hpow2]
  have hy2 : y ^ 2 = y * y := by simp [Nat.pow_succ]
  have hy4 : y ^ 4 = y * y * y * y := by simp [Nat.pow_succ]
  have hge : 2 * y + 1 ≤ 4 * y ^ 2 := by
    have h4 : 4 ≤ y * y := y_sq_ge_four hy
    have hmul : 2 * y ≤ y * y := Nat.mul_le_mul_right y hy
    rw [hy2]; omega
  have h_sub1 : (4 * y ^ 2 - 2 * y - 1) + (2 * y + 1) = 4 * y ^ 2 := by omega
  have hL : y * (16 * y ^ 4 - 20 * y ^ 2 + 5) + 20 * y * y ^ 2 =
      16 * y * y ^ 4 + 5 * y := by
    have : 16 * y ^ 4 - 20 * y ^ 2 + 20 * y ^ 2 = 16 * y ^ 4 := by omega
    grind
  have hR : (y + 1) * ((4 * y ^ 2 - 2 * y - 1) * (4 * y ^ 2 - 2 * y - 1)) +
      20 * y * y ^ 2 = 16 * y * y ^ 4 + 5 * y + 1 := by
    rw [hy4, hy2] at *; grind
  omega

/-- **Unconditional Coupled Factor Theorem (Degree 3)**:
    if `(T_3(y) - 1, T_3(y), T_3(y) + 1)` is a consecutive powerful triple (`y ≥ 2`),
    then ALL FOUR factors `y - 1`, `y`, `y + 1`, and `W_3(y) = 4y^2 - 3` are
    simultaneously powerful away from `3`. -/
theorem chebT3_triple_coupled_powerful_away3 {y : Nat} (hy : 2 ≤ y)
    (ht : IsPowerfulTriple (T3 y - 1)) :
    IsPowerfulAwayFrom 3 (y - 1) ∧ IsPowerfulAwayFrom 3 y ∧
    IsPowerfulAwayFrom 3 (y + 1) ∧ IsPowerfulAwayFrom 3 (W3 y) := by
  rcases ht with ⟨h1, h2, h3⟩
  have hT_pos : 1 ≤ T3 y := T3_pos hy
  have h2' : IsPowerful (T3 y) := by
    have : T3 y - 1 + 1 = T3 y := by omega
    rwa [this] at h2
  have h3' : IsPowerful (T3 y + 1) := by
    have : T3 y - 1 + 2 = T3 y + 1 := by omega
    rwa [this] at h3
  rw [T3_sub_one hy] at h1
  rw [T3_add_one hy] at h3'
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- y - 1
    apply IsPowerfulAwayFrom.of_powerful_mul_left (by omega) h1
    intro p hp hnd hpa hpb
    have hpb' : p ∣ 2 * y + 1 := prime_dvd_of_dvd_sq hp hpb
    have heq : 2 * y + 1 = 2 * (y - 1) + 3 := by omega
    rw [heq] at hpb'
    exact hnd (dvd_of_dvd_add_left (Nat.dvd_trans hpa (Nat.dvd_mul_left (y - 1) 2)) hpb')
  · -- y
    apply IsPowerfulAwayFrom.of_powerful_mul_left (by omega) h2'
    intro p _ hnd hpa hpb
    have h4 : 4 * y * y = W3 y + 3 := by
      unfold W3
      have := y_sq_ge_four hy
      have : 4 * y * y = 4 * (y * y) := Nat.mul_assoc 4 y y
      omega
    have h4d : p ∣ W3 y + 3 := by
      rw [← h4]
      exact Nat.dvd_trans hpa ⟨4 * y, by grind⟩
    exact hnd (dvd_of_dvd_add_left hpb h4d)
  · -- y + 1
    apply IsPowerfulAwayFrom.of_powerful_mul_left (by omega) h3'
    intro p hp hnd hpa hpb
    have hpb' : p ∣ 2 * y - 1 := prime_dvd_of_dvd_sq hp hpb
    have heq : 2 * (y + 1) = (2 * y - 1) + 3 := by omega
    have h2a : p ∣ (2 * y - 1) + 3 := by
      rw [← heq]
      exact Nat.dvd_trans hpa (Nat.dvd_mul_left (y + 1) 2)
    exact hnd (dvd_of_dvd_add_left hpb' h2a)
  · -- W3 y
    have h2_comm : IsPowerful (W3 y * y) := by
      unfold T3 at h2'; rwa [Nat.mul_comm] at h2'
    apply IsPowerfulAwayFrom.of_powerful_mul_left (W3_pos hy) h2_comm
    intro p _ hnd hpa hpb
    have h4 : 4 * y * y = W3 y + 3 := by
      unfold W3
      have := y_sq_ge_four hy
      have : 4 * y * y = 4 * (y * y) := Nat.mul_assoc 4 y y
      omega
    have h4d : p ∣ W3 y + 3 := by
      rw [← h4]
      exact Nat.dvd_trans hpb ⟨4 * y, by grind⟩
    exact hnd (dvd_of_dvd_add_left hpa h4d)

/-- **Unconditional Coupled Radical Bound (Degree 3)**:
    for any degree-3 Chebyshev powerful triple (`y ≥ 2`),
    `rad(F_3(y))^2 ≤ 3 * F_3(y)`. -/
theorem chebT3_triple_F3_rad_sq_le {y : Nat} (hy : 2 ≤ y)
    (ht : IsPowerfulTriple (T3 y - 1)) :
    rad (F3 y) * rad (F3 y) ≤ 3 * F3 y := by
  rcases chebT3_triple_coupled_powerful_away3 hy ht with ⟨hm, hy0, hp, hw⟩
  have hF : IsPowerfulAwayFrom 3 (F3 y) :=
    ((hy0.mul hm).mul hp).mul hw
  exact rad_sq_le_of_powerful_away_prime prime_3 hF

/-- **Unconditional Coupled Factor Theorem (Degree 5)**:
    if `(T_5(y) - 1, T_5(y), T_5(y) + 1)` is a consecutive powerful triple (`y ≥ 2`),
    then ALL FOUR factors `y - 1`, `y`, `y + 1`, and `W_5(y) = 16y^4 - 20y^2 + 5` are
    simultaneously powerful away from `5`. -/
theorem chebT5_triple_coupled_powerful_away5 {y : Nat} (hy : 2 ≤ y)
    (ht : IsPowerfulTriple (T5 y - 1)) :
    IsPowerfulAwayFrom 5 (y - 1) ∧ IsPowerfulAwayFrom 5 y ∧
    IsPowerfulAwayFrom 5 (y + 1) ∧ IsPowerfulAwayFrom 5 (W5 y) := by
  rcases ht with ⟨h1, h2, h3⟩
  have hT_pos : 1 ≤ T5 y := T5_pos hy
  have h2' : IsPowerful (T5 y) := by
    have : T5 y - 1 + 1 = T5 y := by omega
    rwa [this] at h2
  have h3' : IsPowerful (T5 y + 1) := by
    have : T5 y - 1 + 2 = T5 y + 1 := by omega
    rwa [this] at h3
  rw [T5_sub_one hy] at h1
  rw [T5_add_one hy] at h3'
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- y - 1
    apply IsPowerfulAwayFrom.of_powerful_mul_left (by omega) h1
    intro p hp hnd hpa hpb
    have hpb' : p ∣ 4 * y ^ 2 + 2 * y - 1 := prime_dvd_of_dvd_sq hp hpb
    have heq : 4 * y ^ 2 + 2 * y - 1 = (y - 1) * (4 * y + 6) + 5 := by
      have hy2 : y ^ 2 = y * y := by simp [Nat.pow_succ]
      have h1 : (4 * y ^ 2 + 2 * y - 1) + 1 = 4 * y ^ 2 + 2 * y := by omega
      have h2 : (y - 1) + 1 = y := by omega
      rw [hy2] at h1 ⊢; grind
    rw [heq] at hpb'
    exact hnd (dvd_of_dvd_add_left (Nat.dvd_trans hpa (Nat.dvd_mul_right (y - 1) (4 * y + 6))) hpb')
  · -- y
    apply IsPowerfulAwayFrom.of_powerful_mul_left (by omega) h2'
    intro p _ hnd hpa hpb
    have hsafe : 20 * y ≤ 16 * y ^ 3 := by
      have h4 : 4 ≤ y * y := y_sq_ge_four hy
      have hy3 : y ^ 3 = y * (y * y) := by simp [Nat.pow_succ]; grind
      rw [hy3]
      have : 16 * (y * 4) ≤ 16 * (y * (y * y)) :=
        Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left y h4)
      omega
    have heq : W5 y = y * (16 * y ^ 3 - 20 * y) + 5 := by
      unfold W5
      have hsafe4 := W5_sub_safe hy
      have hy2 : y ^ 2 = y * y := by simp [Nat.pow_succ]
      have hy3 : y ^ 3 = y * y * y := by simp [Nat.pow_succ]
      have hy4 : y ^ 4 = y * y * y * y := by simp [Nat.pow_succ]
      have : 16 * y ^ 4 - 20 * y ^ 2 + 20 * y ^ 2 = 16 * y ^ 4 := by omega
      have : 16 * y ^ 3 - 20 * y + 20 * y = 16 * y ^ 3 := by omega
      rw [hy4, hy3, hy2] at *; grind
    rw [heq] at hpb
    exact hnd (dvd_of_dvd_add_left (Nat.dvd_trans hpa (Nat.dvd_mul_right y _)) hpb)
  · -- y + 1
    apply IsPowerfulAwayFrom.of_powerful_mul_left (by omega) h3'
    intro p hp hnd hpa hpb
    have hpb' : p ∣ 4 * y ^ 2 - 2 * y - 1 := prime_dvd_of_dvd_sq hp hpb
    have heq : 4 * y ^ 2 - 2 * y - 1 = (y + 1) * (4 * y - 6) + 5 := by
      have hy2 : y ^ 2 = y * y := by simp [Nat.pow_succ]
      have h4 : 4 ≤ y * y := y_sq_ge_four hy
      have hge : 2 * y + 1 ≤ 4 * (y * y) := by
        have : 2 * y ≤ y * y := Nat.mul_le_mul_right y hy
        omega
      have h1 : (4 * (y * y) - 2 * y - 1) + (2 * y + 1) = 4 * (y * y) := by omega
      have h2 : 4 * y - 6 + 6 = 4 * y := by omega
      rw [hy2]; grind
    rw [heq] at hpb'
    exact hnd (dvd_of_dvd_add_left (Nat.dvd_trans hpa (Nat.dvd_mul_right (y + 1) (4 * y - 6))) hpb')
  · -- W5 y
    have h2_comm : IsPowerful (W5 y * y) := by
      unfold T5 at h2'; rwa [Nat.mul_comm] at h2'
    apply IsPowerfulAwayFrom.of_powerful_mul_left (W5_pos y) h2_comm
    intro p _ hnd hpa hpb
    have hsafe : 20 * y ≤ 16 * y ^ 3 := by
      have h4 : 4 ≤ y * y := y_sq_ge_four hy
      have hy3 : y ^ 3 = y * (y * y) := by simp [Nat.pow_succ]; grind
      rw [hy3]
      have : 16 * (y * 4) ≤ 16 * (y * (y * y)) :=
        Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left y h4)
      omega
    have heq : W5 y = y * (16 * y ^ 3 - 20 * y) + 5 := by
      unfold W5
      have hsafe4 := W5_sub_safe hy
      have hy2 : y ^ 2 = y * y := by simp [Nat.pow_succ]
      have hy3 : y ^ 3 = y * y * y := by simp [Nat.pow_succ]
      have hy4 : y ^ 4 = y * y * y * y := by simp [Nat.pow_succ]
      have : 16 * y ^ 4 - 20 * y ^ 2 + 20 * y ^ 2 = 16 * y ^ 4 := by omega
      have : 16 * y ^ 3 - 20 * y + 20 * y = 16 * y ^ 3 := by omega
      rw [hy4, hy3, hy2] at *; grind
    rw [heq] at hpa
    exact hnd (dvd_of_dvd_add_left (Nat.dvd_trans hpb (Nat.dvd_mul_right y _)) hpa)

/-- **Unconditional Coupled Radical Bound (Degree 5)**:
    for any degree-5 Chebyshev powerful triple (`y ≥ 2`),
    `rad(F_5(y))^2 ≤ 5 * F_5(y)`. -/
theorem chebT5_triple_F5_rad_sq_le {y : Nat} (hy : 2 ≤ y)
    (ht : IsPowerfulTriple (T5 y - 1)) :
    rad (F5 y) * rad (F5 y) ≤ 5 * F5 y := by
  rcases chebT5_triple_coupled_powerful_away5 hy ht with ⟨hm, hy0, hp, hw⟩
  have hF : IsPowerfulAwayFrom 5 (F5 y) :=
    ((hy0.mul hm).mul hp).mul hw
  exact rad_sq_le_of_powerful_away_prime prime_5 hF

/-! ### 4b. Explicit Degree Bounds for `F3` (deg 5) and `F5` (deg 7) -/

theorem base_triple_prod_lt {y : Nat} (hy : 2 ≤ y) :
    y * (y - 1) * (y + 1) < y ^ 3 := by
  have h1 : (y - 1) * (y + 1) < y * y := by
    have : (y - 1) * (y + 1) + 1 = y * y := by
      have : (y - 1) + 1 = y := by omega
      grind
    omega
  have h2 : y * ((y - 1) * (y + 1)) < y * (y * y) :=
    Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have hL : y * (y - 1) * (y + 1) = y * ((y - 1) * (y + 1)) := Nat.mul_assoc _ _ _
  have hR : y ^ 3 = y * (y * y) := by simp [Nat.pow_succ]; grind
  omega

theorem F3_lt {y : Nat} (hy : 2 ≤ y) : F3 y < 4 * y ^ 5 := by
  unfold F3
  have hbase : y * (y - 1) * (y + 1) < y ^ 3 := base_triple_prod_lt hy
  have hw : W3 y < 4 * y ^ 2 := by
    unfold W3
    have hy2 : y ^ 2 = y * y := by simp [Nat.pow_succ]
    have h4 := y_sq_ge_four hy
    have h4y : 4 * y * y = 4 * (y * y) := Nat.mul_assoc 4 y y
    omega
  have hw_pos : 0 < W3 y := W3_pos hy
  have h1 : y * (y - 1) * (y + 1) * W3 y < y ^ 3 * W3 y :=
    Nat.mul_lt_mul_of_pos_right hbase hw_pos
  have h2 : y ^ 3 * W3 y ≤ y ^ 3 * (4 * y ^ 2) :=
    Nat.mul_le_mul_left (y ^ 3) (by omega)
  have h3 : y ^ 3 * (4 * y ^ 2) = 4 * y ^ 5 := by
    have : y ^ 3 * y ^ 2 = y ^ 5 := (Nat.pow_add y 3 2).symm
    grind
  omega

theorem F5_lt {y : Nat} (hy : 2 ≤ y) : F5 y < 16 * y ^ 7 := by
  unfold F5
  have hbase : y * (y - 1) * (y + 1) < y ^ 3 := base_triple_prod_lt hy
  have hw : W5 y < 16 * y ^ 4 := by
    unfold W5
    have hsafe := W5_sub_safe hy
    have hsq : 4 ≤ y ^ 2 := by
      have := y_sq_ge_four hy
      have : y ^ 2 = y * y := by simp [Nat.pow_succ]
      omega
    omega
  have hw_pos : 0 < W5 y := W5_pos y
  have h1 : y * (y - 1) * (y + 1) * W5 y < y ^ 3 * W5 y :=
    Nat.mul_lt_mul_of_pos_right hbase hw_pos
  have h2 : y ^ 3 * W5 y ≤ y ^ 3 * (16 * y ^ 4) :=
    Nat.mul_le_mul_left (y ^ 3) (by omega)
  have h3 : y ^ 3 * (16 * y ^ 4) = 16 * y ^ 7 := by
    have : y ^ 3 * y ^ 4 = y ^ 7 := (Nat.pow_add y 3 4).symm
    grind
  omega

/-! ### 5. OAI `height_bound_on_open` / `strong_bombieri_lang` & `abc` Interfaces and Direction C Theorems -/

/-- Exact rational-power interface of `OAI.NumberTheory.Vojta.height_bound_on_open`
    (and `strong_bombieri_lang`) on the smooth log-general-type pair `(ℙ¹, D_F)`:
    `(a / b) * h(y) ≤ count(D_F, y) + log C`, written in pure `Nat` as
    `y ^ a ≤ C * rad(F y) ^ b` for all `y ≥ 2`. -/
def OpenAIVojtaCurveBound (F : Nat → Nat) (a b C : Nat) : Prop :=
  ∀ y : Nat, 2 ≤ y → y ^ a ≤ C * rad (F y) ^ b

/-- Exact rational-power interface of `OAI.NumberTheory.ABC.Effective.explicit_abc_bound (p/q)`:
    every coprime triple `a + b = c` satisfies `c^q ≤ C * rad(a * b * c)^(q + p)`. -/
def OpenAIExplicitABCBound (p q C : Nat) : Prop :=
  ∀ a b c : Nat, 0 < a → 0 < b → a + b = c → Nat.gcd a b = 1 →
    c ^ q ≤ C * rad (a * b * c) ^ (q + p)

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

/-- **Theorem C1 (`p364_coupled_F3_vojta_height_bound`)**:
    For the degree-5 coupled divisor `F_3(y) = y(y-1)(y+1)(4y^2 - 3)` (`slopeThreshold = 3`),
    under `OpenAIVojtaCurveBound F3 11 4 C` (rational slope `11/4 < 3`),
    EVERY `y ≥ 2` with `IsPowerfulTriple (T3 y - 1)` satisfies `y < 144 * C`. -/
theorem p364_coupled_F3_vojta_height_bound {C y : Nat}
    (hv : OpenAIVojtaCurveBound F3 11 4 C) (hy : 2 ≤ y)
    (ht : IsPowerfulTriple (T3 y - 1)) :
    y < 144 * C := by
  have h1 : y ^ 11 ≤ C * rad (F3 y) ^ 4 := hv y hy
  have hC_pos : 0 < C := by
    by_cases hC0 : C = 0
    · subst hC0; simp at h1
      have : 1 ≤ y ^ 11 := Nat.one_le_pow 11 y (by omega)
      omega
    · exact Nat.pos_of_ne_zero hC0
  have hrad2_le : rad (F3 y) ^ 2 ≤ 3 * F3 y := by
    have hsq : rad (F3 y) ^ 2 = rad (F3 y) * rad (F3 y) := by simp [Nat.pow_succ]
    rw [hsq]
    exact chebT3_triple_F3_rad_sq_le hy ht
  have hrad2_lt : rad (F3 y) ^ 2 < 12 * y ^ 5 := by
    have hF := F3_lt hy
    omega
  have hrad4_lt : rad (F3 y) ^ 4 < 144 * y ^ 10 := by
    have hpow := nat_pow_lt_pow_left hrad2_lt 2 (by decide)
    have hL : (rad (F3 y) ^ 2) ^ 2 = rad (F3 y) ^ 4 := (Nat.pow_mul _ 2 2).symm
    have hR : (12 * y ^ 5) ^ 2 = 144 * y ^ 10 := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    rw [hL, hR] at hpow
    exact hpow
  have hstrict : y ^ 11 < (144 * C) * y ^ 10 := by
    have hmul : C * rad (F3 y) ^ 4 < C * (144 * y ^ 10) :=
      Nat.mul_lt_mul_of_pos_left hrad4_lt hC_pos
    have hR : C * (144 * y ^ 10) = (144 * C) * y ^ 10 := by grind
    rw [hR] at hmul
    exact Nat.lt_of_le_of_lt h1 hmul
  have hsplit : y ^ 11 = y * y ^ 10 := by
    rw [Nat.mul_comm]; rfl
  rw [hsplit] at hstrict
  exact Nat.lt_of_mul_lt_mul_right hstrict

/-- **Theorem C2 (`p364_coupled_F5_vojta_height_bound`)**:
    For the degree-7 coupled divisor `F_5(y) = y(y-1)(y+1)(16y^4 - 20y^2 + 5)` (`slopeThreshold = 5`),
    under `OpenAIVojtaCurveBound F5 4 1 C` (rational slope `4/1 < 5`),
    EVERY `y ≥ 2` with `IsPowerfulTriple (T5 y - 1)` satisfies `y < 80 * C ^ 2`. -/
theorem p364_coupled_F5_vojta_height_bound {C y : Nat}
    (hv : OpenAIVojtaCurveBound F5 4 1 C) (hy : 2 ≤ y)
    (ht : IsPowerfulTriple (T5 y - 1)) :
    y < 80 * C ^ 2 := by
  have h1 : y ^ 4 ≤ C * rad (F5 y) ^ 1 := hv y hy
  simp only [Nat.pow_one] at h1
  have hC_pos : 0 < C := by
    by_cases hC0 : C = 0
    · subst hC0; simp at h1
      have : 1 ≤ y ^ 4 := Nat.one_le_pow 4 y (by omega)
      omega
    · exact Nat.pos_of_ne_zero hC0
  have hC2_pos : 0 < C ^ 2 := by
    have : 1 ≤ C ^ 2 := Nat.one_le_pow 2 C hC_pos
    omega
  have hsq : (y ^ 4) ^ 2 ≤ (C * rad (F5 y)) ^ 2 := nat_pow_le_pow_left h1 2
  have hL : (y ^ 4) ^ 2 = y ^ 8 := (Nat.pow_mul y 4 2).symm
  have hR_eq : (C * rad (F5 y)) ^ 2 = C ^ 2 * rad (F5 y) ^ 2 := Nat.mul_pow C (rad (F5 y)) 2
  rw [hL, hR_eq] at hsq
  have hrad2_le : rad (F5 y) ^ 2 ≤ 5 * F5 y := by
    have hpow : rad (F5 y) ^ 2 = rad (F5 y) * rad (F5 y) := by simp [Nat.pow_succ]
    rw [hpow]
    exact chebT5_triple_F5_rad_sq_le hy ht
  have hrad2_lt : rad (F5 y) ^ 2 < 80 * y ^ 7 := by
    have hF := F5_lt hy
    omega
  have hstrict : y ^ 8 < (80 * C ^ 2) * y ^ 7 := by
    have hmul : C ^ 2 * rad (F5 y) ^ 2 < C ^ 2 * (80 * y ^ 7) :=
      Nat.mul_lt_mul_of_pos_left hrad2_lt hC2_pos
    have hR : C ^ 2 * (80 * y ^ 7) = (80 * C ^ 2) * y ^ 7 := by grind
    rw [hR] at hmul
    exact Nat.lt_of_le_of_lt hsq hmul
  have hsplit : y ^ 8 = y * y ^ 7 := by
    rw [Nat.mul_comm]; rfl
  rw [hsplit] at hstrict
  exact Nat.lt_of_mul_lt_mul_right hstrict

private theorem strictMono_ge {f : Nat → Nat} (hf : ∀ n, f n < f (n + 1)) :
    ∀ n, n ≤ f n
  | 0 => Nat.zero_le _
  | n + 1 => by
    have ih := strictMono_ge hf n
    have hstep := hf n
    omega

/-- **Theorem C3a (`p364_coupled_F3_no_infinite_family`)**:
    Under `OpenAIVojtaCurveBound F3 11 4 C`, NO strictly increasing sequence
    `f : Nat → Nat` can satisfy `∀ n, 2 ≤ f n ∧ IsPowerfulTriple (T3 (f n) - 1)`
    (contrasting with Entry 032's uncoupled Pell family for `W_3(y)` alone). -/
theorem p364_coupled_F3_no_infinite_family {C : Nat}
    (hv : OpenAIVojtaCurveBound F3 11 4 C)
    (f : Nat → Nat) (hf_inc : ∀ n, f n < f (n + 1))
    (hf_triple : ∀ n, 2 ≤ f n ∧ IsPowerfulTriple (T3 (f n) - 1)) :
    False := by
  let N := 144 * C
  have hge : N ≤ f N := strictMono_ge hf_inc N
  have hlt : f N < N :=
    p364_coupled_F3_vojta_height_bound hv (hf_triple N).1 (hf_triple N).2
  omega

/-- **Theorem C3b (`p364_coupled_F5_no_infinite_family`)**:
    Under `OpenAIVojtaCurveBound F5 4 1 C`, NO strictly increasing sequence
    `f : Nat → Nat` can satisfy `∀ n, 2 ≤ f n ∧ IsPowerfulTriple (T5 (f n) - 1)`. -/
theorem p364_coupled_F5_no_infinite_family {C : Nat}
    (hv : OpenAIVojtaCurveBound F5 4 1 C)
    (f : Nat → Nat) (hf_inc : ∀ n, f n < f (n + 1))
    (hf_triple : ∀ n, 2 ≤ f n ∧ IsPowerfulTriple (T5 (f n) - 1)) :
    False := by
  let N := 80 * C ^ 2
  have hge : N ≤ f N := strictMono_ge hf_inc N
  have hlt : f N < N :=
    p364_coupled_F5_vojta_height_bound hv (hf_triple N).1 (hf_triple N).2
  omega

/-- **Theorem C4 (`p364_coupled_base_triple_abc_bound`)**:
    Even using ONLY the coupled base factors `(y - 1, y, y + 1)` being powerful away from `3`
    on the identity `1 + (y - 1)(y + 1) = y^2`, under `OpenAIExplicitABCBound 1 5 C` (`δ = 1/5`),
    EVERY `y ≥ 2` with `IsPowerfulTriple (T3 y - 1)` satisfies `y < 27 * C`. -/
theorem p364_coupled_base_triple_abc_bound {C y : Nat}
    (habc : OpenAIExplicitABCBound 1 5 C) (hy : 2 ≤ y)
    (ht : IsPowerfulTriple (T3 y - 1)) :
    y < 27 * C := by
  rcases chebT3_triple_coupled_powerful_away3 hy ht with ⟨hm, hy0, hp, _⟩
  have hadd : 1 + (y - 1) * (y + 1) = y * y := by
    have : (y - 1) + 1 = y := by omega
    grind
  have hcop : Nat.gcd 1 ((y - 1) * (y + 1)) = 1 := by simp
  have hpos_b : 0 < (y - 1) * (y + 1) := Nat.mul_pos (by omega) (by omega)
  have hpos_c : 0 < y * y := Nat.mul_pos (by omega) (by omega)
  have h1 : (y * y) ^ 5 ≤ C * rad (1 * ((y - 1) * (y + 1)) * (y * y)) ^ 6 :=
    habc 1 ((y - 1) * (y + 1)) (y * y) (by decide) hpos_b hadd hcop
  have hC_pos : 0 < C := by
    by_cases hC0 : C = 0
    · subst hC0; simp at h1
      have : 1 ≤ (y * y) ^ 5 := Nat.one_le_pow 5 (y * y) hpos_c
      omega
    · exact Nat.pos_of_ne_zero hC0
  have hbase_pos : 0 < y * (y - 1) * (y + 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hrad_dvd : rad (1 * ((y - 1) * (y + 1)) * (y * y)) ∣ rad (y * (y - 1) * (y + 1)) := by
    apply rad_dvd_of_prime_dvd (Nat.mul_pos (Nat.mul_pos (by decide) hpos_b) hpos_c) hbase_pos
    intro p hpr hd
    rw [Nat.one_mul] at hd
    rcases prime_dvd_mul hpr hd with hpb | hpc
    · exact Nat.dvd_trans hpb ⟨y, by grind⟩
    · rcases prime_dvd_mul hpr hpc with hpy | hpy
      · exact Nat.dvd_trans hpy ⟨(y - 1) * (y + 1), by grind⟩
      · exact Nat.dvd_trans hpy ⟨(y - 1) * (y + 1), by grind⟩
  have hrad_le : rad (1 * ((y - 1) * (y + 1)) * (y * y)) ≤ rad (y * (y - 1) * (y + 1)) :=
    Nat.le_of_dvd (rad_pos hbase_pos) hrad_dvd
  have hbase_pow : IsPowerfulAwayFrom 3 (y * (y - 1) * (y + 1)) :=
    (hy0.mul hm).mul hp
  have hrad2_lt : rad (1 * ((y - 1) * (y + 1)) * (y * y)) ^ 2 < 3 * y ^ 3 := by
    have hsq1 : rad (1 * ((y - 1) * (y + 1)) * (y * y)) ^ 2 ≤
        rad (y * (y - 1) * (y + 1)) * rad (y * (y - 1) * (y + 1)) := by
      have hpow : rad (1 * ((y - 1) * (y + 1)) * (y * y)) ^ 2 =
          rad (1 * ((y - 1) * (y + 1)) * (y * y)) *
          rad (1 * ((y - 1) * (y + 1)) * (y * y)) := by simp [Nat.pow_succ]
      rw [hpow]
      exact Nat.mul_le_mul hrad_le hrad_le
    have hsq2 : rad (y * (y - 1) * (y + 1)) * rad (y * (y - 1) * (y + 1)) ≤
        3 * (y * (y - 1) * (y + 1)) :=
      rad_sq_le_of_powerful_away_prime prime_3 hbase_pow
    have hlt3 : y * (y - 1) * (y + 1) < y ^ 3 := base_triple_prod_lt hy
    omega
  have hrad6_lt : rad (1 * ((y - 1) * (y + 1)) * (y * y)) ^ 6 < 27 * y ^ 9 := by
    have hpow := nat_pow_lt_pow_left hrad2_lt 3 (by decide)
    have hL : (rad (1 * ((y - 1) * (y + 1)) * (y * y)) ^ 2) ^ 3 =
        rad (1 * ((y - 1) * (y + 1)) * (y * y)) ^ 6 := (Nat.pow_mul _ 2 3).symm
    have hR : (3 * y ^ 3) ^ 3 = 27 * y ^ 9 := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    rw [hL, hR] at hpow
    exact hpow
  have hL10 : (y * y) ^ 5 = y ^ 10 := by
    have hsq : y * y = y ^ 2 := by simp [Nat.pow_succ]
    rw [hsq, ← Nat.pow_mul]
  rw [hL10] at h1
  have hstrict : y ^ 10 < (27 * C) * y ^ 9 := by
    have hmul := Nat.mul_lt_mul_of_pos_left hrad6_lt hC_pos
    have hR : C * (27 * y ^ 9) = (27 * C) * y ^ 9 := by grind
    rw [hR] at hmul
    exact Nat.lt_of_le_of_lt h1 hmul
  have hsplit : y ^ 10 = y * y ^ 9 := by
    rw [Nat.mul_comm]; rfl
  rw [hsplit] at hstrict
  exact Nat.lt_of_mul_lt_mul_right hstrict

#print axioms chebT3_triple_coupled_powerful_away3
#print axioms chebT3_triple_F3_rad_sq_le
#print axioms chebT5_triple_coupled_powerful_away5
#print axioms chebT5_triple_F5_rad_sq_le
#print axioms p364_coupled_F3_vojta_height_bound
#print axioms p364_coupled_F5_vojta_height_bound
#print axioms p364_coupled_F3_no_infinite_family
#print axioms p364_coupled_F5_no_infinite_family
#print axioms p364_coupled_base_triple_abc_bound

/-! ### 6. Direction F: General Odd-Prime Chebyshev Coupled Surface -/

def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, a => a
  | n + 2, a => 2 * a * chebT (n + 1) a - chebT n a


def chebW : Nat → Int → Int
  | 0, _ => 1
  | 1, a => 4 * a * a - 3
  | k + 2, a => (4 * a * a - 2) * chebW (k + 1) a - chebW k a


def chebS : Nat → Int → Int
  | 0, _ => 1
  | 1, a => 2 * a + 1
  | k + 2, a => 2 * a * chebS (k + 1) a - chebS k a


def chebR : Nat → Int → Int
  | 0, _ => 1
  | 1, a => 2 * a - 1
  | k + 2, a => 2 * a * chebR (k + 1) a - chebR k a


private theorem neg_one_pow_sq (k : Nat) : (-1 : Int) ^ k * (-1 : Int) ^ k = 1 := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [Int.pow_succ]
    have : (-1 : Int) ^ n * -1 * ((-1 : Int) ^ n * -1) = (-1 : Int) ^ n * (-1 : Int) ^ n := by grind
    rw [this, ih]

/-! ### 3. Chebyshev Composition, Middle Quotient, and Endpoint Square Factorizations -/

theorem chebT_step_two (a : Int) (n : Nat) :
    chebT (n + 4) a = (4 * a * a - 2) * chebT (n + 2) a - chebT n a := by
  have h1 : chebT (n + 4) a = 2 * a * chebT (n + 3) a - chebT (n + 2) a := rfl
  have h2 : chebT (n + 3) a = 2 * a * chebT (n + 2) a - chebT (n + 1) a := rfl
  have h3 : chebT (n + 2) a = 2 * a * chebT (n + 1) a - chebT n a := rfl
  grind

theorem chebT_odd_eq_mul_W (a : Int) :
    ∀ k : Nat, chebT (2 * k + 1) a = a * chebW k a
  | 0 => by simp [chebT, chebW]
  | 1 => by
    show chebT 3 a = a * chebW 1 a
    simp only [chebT, chebW]; grind
  | k + 2 => by
    have ih1 := chebT_odd_eq_mul_W a (k + 1)
    have ih0 := chebT_odd_eq_mul_W a k
    have hstep := chebT_step_two a (2 * k + 1)
    have heq4 : 2 * (k + 2) + 1 = (2 * k + 1) + 4 := by omega
    have heq2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [heq4, hstep, ← heq2, ih1, ih0]
    simp only [chebW]; grind

theorem chebW_mod_sq (a : Int) :
    ∀ k : Nat, (a * a) ∣ (chebW k a - (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int))
  | 0 => ⟨0, by simp [chebW]⟩
  | 1 => ⟨4, by simp only [chebW, Int.pow_one]; grind⟩
  | k + 2 => by
    rcases chebW_mod_sq a (k + 1) with ⟨q1, hq1⟩
    rcases chebW_mod_sq a k with ⟨q0, hq0⟩
    have hw1 : chebW (k + 1) a = a * a * q1 + (-1 : Int) ^ (k + 1) * ((2 * (k + 1) + 1 : Nat) : Int) := by omega
    have hw0 : chebW k a = a * a * q0 + (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int) := by omega
    have hs1 : (-1 : Int) ^ (k + 1) = -((-1 : Int) ^ k) := by rw [Int.pow_succ]; omega
    have hs2 : (-1 : Int) ^ (k + 2) = (-1 : Int) ^ k := by rw [Int.pow_succ, hs1]; omega
    refine ⟨4 * chebW (k + 1) a - 2 * q1 - q0, ?_⟩
    simp only [chebW]
    rw [hs2]
    have hsub : (4 * a * a - 2) * chebW (k + 1) a - chebW k a =
                4 * a * a * chebW (k + 1) a - 2 * chebW (k + 1) a - chebW k a := by grind
    rw [hsub]
    have hlin : 2 * chebW (k + 1) a + chebW k a =
                a * a * (2 * q1 + q0) - (-1 : Int) ^ k * ((2 * (k + 2) + 1 : Nat) : Int) := by
      rw [hw1, hw0, hs1]; grind
    grind

/-- Cassini invariant for `S_k(y)`: `S_{k+1}^2 - 2 y S_{k+1} S_k + S_k^2 = 2 (y + 1)`. -/
theorem chebS_cassini (y : Int) :
    ∀ k : Nat, chebS (k + 1) y ^ 2 - 2 * y * chebS (k + 1) y * chebS k y + chebS k y ^ 2 = 2 * (y + 1)
  | 0 => by simp [chebS, Int.pow_succ, Int.pow_zero]; grind
  | k + 1 => by
    have ih := chebS_cassini y k
    have hrec : chebS (k + 2) y = 2 * y * chebS (k + 1) y - chebS k y := rfl
    rw [hrec]
    simp only [Int.pow_succ, Int.pow_zero] at ih ⊢
    grind

/-- Cassini invariant for `R_k(y)`: `R_{k+1}^2 - 2 y R_{k+1} R_k + R_k^2 = -2 (y - 1)`. -/
theorem chebR_cassini (y : Int) :
    ∀ k : Nat, chebR (k + 1) y ^ 2 - 2 * y * chebR (k + 1) y * chebR k y + chebR k y ^ 2 = -2 * (y - 1)
  | 0 => by simp [chebR, Int.pow_succ, Int.pow_zero]; grind
  | k + 1 => by
    have ih := chebR_cassini y k
    have hrec : chebR (k + 2) y = 2 * y * chebR (k + 1) y - chebR k y := rfl
    rw [hrec]
    simp only [Int.pow_succ, Int.pow_zero] at ih ⊢
    grind

private theorem poly_sub_one (y s1 s0 : Int)
    (hcas : s1 * s1 - 2 * y * s1 * s0 + s0 * s0 = 2 * (y + 1)) :
    (4 * y * y - 2) * ((y - 1) * (s1 * s1) + 1) - ((y - 1) * (s0 * s0) + 1) - 1 =
    (y - 1) * ((2 * y * s1 - s0) * (2 * y * s1 - s0)) := by
  have h : (4 * y * y - 2) * ((y - 1) * (s1 * s1) + 1) - ((y - 1) * (s0 * s0) + 1) - 1 -
           (y - 1) * ((2 * y * s1 - s0) * (2 * y * s1 - s0)) =
           2 * (y - 1) * (2 * (y + 1) - (s1 * s1 - 2 * y * s1 * s0 + s0 * s0)) := by grind
  rw [hcas] at h; omega

private theorem poly_add_one (y r1 r0 : Int)
    (hcas : r1 * r1 - 2 * y * r1 * r0 + r0 * r0 = -2 * (y - 1)) :
    (4 * y * y - 2) * ((y + 1) * (r1 * r1) - 1) - ((y + 1) * (r0 * r0) - 1) + 1 =
    (y + 1) * ((2 * y * r1 - r0) * (2 * y * r1 - r0)) := by
  have h : (4 * y * y - 2) * ((y + 1) * (r1 * r1) - 1) - ((y + 1) * (r0 * r0) - 1) + 1 -
           (y + 1) * ((2 * y * r1 - r0) * (2 * y * r1 - r0)) =
           2 * (y + 1) * (-2 * (y - 1) - (r1 * r1 - 2 * y * r1 * r0 + r0 * r0)) := by grind
  rw [hcas] at h; omega

/-- Lower endpoint square factorization: `T_{2k+1}(y) - 1 = (y - 1) * S_k(y)^2`. -/
theorem chebT_odd_sub_one_eq_mul_sq (y : Int) :
    ∀ k : Nat, chebT (2 * k + 1) y - 1 = (y - 1) * chebS k y ^ 2
  | 0 => by simp [chebT, chebS]
  | 1 => by
    show chebT 3 y - 1 = (y - 1) * chebS 1 y ^ 2
    simp only [chebT, chebS, Int.pow_succ, Int.pow_zero]; grind
  | k + 2 => by
    have ih1 := chebT_odd_sub_one_eq_mul_sq y (k + 1)
    have ih0 := chebT_odd_sub_one_eq_mul_sq y k
    have hcas := chebS_cassini y k
    have hstep := chebT_step_two y (2 * k + 1)
    have heq4 : 2 * (k + 2) + 1 = (2 * k + 1) + 4 := by omega
    have heq2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    have hrec : chebS (k + 2) y = 2 * y * chebS (k + 1) y - chebS k y := rfl
    rw [heq4, hstep, ← heq2, hrec]
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at ih1 ih0 hcas ⊢
    have ht1 : chebT (2 * (k + 1) + 1) y = (y - 1) * (chebS (k + 1) y * chebS (k + 1) y) + 1 := by omega
    have ht0 : chebT (2 * k + 1) y = (y - 1) * (chebS k y * chebS k y) + 1 := by omega
    rw [ht1, ht0]
    exact poly_sub_one y (chebS (k + 1) y) (chebS k y) hcas

/-- Upper endpoint square factorization: `T_{2k+1}(y) + 1 = (y + 1) * R_k(y)^2`. -/
theorem chebT_odd_add_one_eq_mul_sq (y : Int) :
    ∀ k : Nat, chebT (2 * k + 1) y + 1 = (y + 1) * chebR k y ^ 2
  | 0 => by simp [chebT, chebR]
  | 1 => by
    show chebT 3 y + 1 = (y + 1) * chebR 1 y ^ 2
    simp only [chebT, chebR, Int.pow_succ, Int.pow_zero]; grind
  | k + 2 => by
    have ih1 := chebT_odd_add_one_eq_mul_sq y (k + 1)
    have ih0 := chebT_odd_add_one_eq_mul_sq y k
    have hcas := chebR_cassini y k
    have hstep := chebT_step_two y (2 * k + 1)
    have heq4 : 2 * (k + 2) + 1 = (2 * k + 1) + 4 := by omega
    have heq2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    have hrec : chebR (k + 2) y = 2 * y * chebR (k + 1) y - chebR k y := rfl
    rw [heq4, hstep, ← heq2, hrec]
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at ih1 ih0 hcas ⊢
    have ht1 : chebT (2 * (k + 1) + 1) y = (y + 1) * (chebR (k + 1) y * chebR (k + 1) y) - 1 := by omega
    have ht0 : chebT (2 * k + 1) y = (y + 1) * (chebR k y * chebR k y) - 1 := by omega
    rw [ht1, ht0]
    exact poly_add_one y (chebR (k + 1) y) (chebR k y) hcas

/-! ### 4. Exact Endpoint Congruences & Common-Divisor Laws -/

/-- Exact lower endpoint congruence: `(y - 1) ∣ (S_k(y) - (2k + 1))`. -/
theorem chebS_mod_sub_one (y : Int) :
    ∀ k : Nat, (y - 1) ∣ (chebS k y - ((2 * k + 1 : Nat) : Int))
  | 0 => ⟨0, by simp [chebS]⟩
  | 1 => ⟨2, by simp [chebS]; grind⟩
  | k + 2 => by
    rcases chebS_mod_sub_one y (k + 1) with ⟨q1, hq1⟩
    rcases chebS_mod_sub_one y k with ⟨q0, hq0⟩
    refine ⟨2 * chebS (k + 1) y + 2 * q1 - q0, ?_⟩
    have hrec : chebS (k + 2) y = 2 * y * chebS (k + 1) y - chebS k y := rfl
    rw [hrec]; grind

/-- Exact upper endpoint congruence: `(y + 1) ∣ (R_k(y) - (-1)^k * (2k + 1))`. -/
theorem chebR_mod_add_one (y : Int) :
    ∀ k : Nat, (y + 1) ∣ (chebR k y - (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int))
  | 0 => ⟨0, by simp [chebR]⟩
  | 1 => ⟨2, by simp [chebR]; grind⟩
  | k + 2 => by
    rcases chebR_mod_add_one y (k + 1) with ⟨q1, hq1⟩
    rcases chebR_mod_add_one y k with ⟨q0, hq0⟩
    have hs1 : (-1 : Int) ^ (k + 1) = -((-1 : Int) ^ k) := by rw [Int.pow_succ]; omega
    have hs2 : (-1 : Int) ^ (k + 2) = (-1 : Int) ^ k := by rw [Int.pow_succ, hs1]; omega
    refine ⟨2 * chebR (k + 1) y - 2 * q1 - q0, ?_⟩
    have hrec : chebR (k + 2) y = 2 * y * chebR (k + 1) y - chebR k y := rfl
    rw [hrec, hs2]
    have h1 : chebR (k + 1) y = (y + 1) * q1 - (-1 : Int) ^ k * ((2 * (k + 1) + 1 : Nat) : Int) := by
      rw [hs1] at hq1; grind
    have h0 : chebR k y = (y + 1) * q0 + (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int) := by omega
    have hsplit : 2 * y * chebR (k + 1) y - chebR k y =
                  2 * (y + 1) * chebR (k + 1) y - 2 * chebR (k + 1) y - chebR k y := by grind
    rw [hsplit]
    have hlin : 2 * chebR (k + 1) y + chebR k y =
                (y + 1) * (2 * q1 + q0) - (-1 : Int) ^ k * ((2 * (k + 2) + 1 : Nat) : Int) := by
      rw [h1, h0]; grind
    grind

theorem common_dvd_sub_one_chebS_dvd_odd {d y : Int} {k : Nat}
    (h1 : d ∣ (y - 1)) (h2 : d ∣ chebS k y) : d ∣ ((2 * k + 1 : Nat) : Int) := by
  rcases h1 with ⟨c1, hc1⟩
  rcases h2 with ⟨c2, hc2⟩
  rcases chebS_mod_sub_one y k with ⟨q, hq⟩
  refine ⟨c2 - c1 * q, ?_⟩
  have : ((2 * k + 1 : Nat) : Int) = chebS k y - (y - 1) * q := by omega
  rw [this, hc2, hc1]; grind

theorem common_dvd_add_one_chebR_dvd_odd {d y : Int} {k : Nat}
    (h1 : d ∣ (y + 1)) (h2 : d ∣ chebR k y) : d ∣ ((2 * k + 1 : Nat) : Int) := by
  rcases h1 with ⟨c1, hc1⟩
  rcases h2 with ⟨c2, hc2⟩
  rcases chebR_mod_add_one y k with ⟨q, hq⟩
  have hval : (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int) = chebR k y - (y + 1) * q := by omega
  have hdiv_sgn : d ∣ ((-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := by
    refine ⟨c2 - c1 * q, ?_⟩
    rw [hval, hc2, hc1]; grind
  rcases hdiv_sgn with ⟨m, hm⟩
  refine ⟨(-1 : Int) ^ k * m, ?_⟩
  have hsign := neg_one_pow_sq k
  calc ((2 * k + 1 : Nat) : Int)
      = ((-1 : Int) ^ k * (-1 : Int) ^ k) * ((2 * k + 1 : Nat) : Int) := by rw [hsign, Int.one_mul]
    _ = (-1 : Int) ^ k * ((-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := Int.mul_assoc _ _ _
    _ = (-1 : Int) ^ k * (d * m) := by rw [hm]
    _ = d * ((-1 : Int) ^ k * m) := Int.mul_left_comm _ _ _

theorem common_dvd_y_chebW_dvd_odd {d y : Int} {k : Nat}
    (h1 : d ∣ y) (h2 : d ∣ chebW k y) : d ∣ ((2 * k + 1 : Nat) : Int) := by
  rcases h1 with ⟨c1, hc1⟩
  rcases h2 with ⟨c2, hc2⟩
  rcases chebW_mod_sq y k with ⟨q, hq⟩
  have hval : (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int) = chebW k y - y * y * q := by omega
  have hdiv_sgn : d ∣ ((-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := by
    refine ⟨c2 - c1 * y * q, ?_⟩
    rw [hval, hc2, hc1]; grind
  rcases hdiv_sgn with ⟨m, hm⟩
  refine ⟨(-1 : Int) ^ k * m, ?_⟩
  have hsign := neg_one_pow_sq k
  calc ((2 * k + 1 : Nat) : Int)
      = ((-1 : Int) ^ k * (-1 : Int) ^ k) * ((2 * k + 1 : Nat) : Int) := by rw [hsign, Int.one_mul]
    _ = (-1 : Int) ^ k * ((-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := Int.mul_assoc _ _ _
    _ = (-1 : Int) ^ k * (d * m) := by rw [hm]
    _ = d * ((-1 : Int) ^ k * m) := Int.mul_left_comm _ _ _

/-- Positivity and monotonicity of the lower endpoint polynomial factors `S_k`. -/
private theorem chebS_pos_and_mono (y : Int) (hy : 2 ≤ y) :
    ∀ k : Nat, 0 < chebS k y ∧ chebS k y ≤ chebS (k + 1) y
  | 0 => by
      unfold chebS
      constructor
      · decide
      · omega
  | k + 1 => by
      have ih := chebS_pos_and_mono y hy k
      have hpos1 : 0 < chebS (k + 1) y := by
        have := ih.1; have := ih.2; omega
      have hmul : 2 * chebS (k + 1) y ≤ 2 * y * chebS (k + 1) y := by
        have h2y : (2 : Int) ≤ 2 * y := by omega
        have h := Int.mul_le_mul_of_nonneg_right h2y (Int.le_of_lt hpos1)
        simpa [Int.mul_assoc] using h
      have hrec : chebS (k + 2) y = 2 * y * chebS (k + 1) y - chebS k y := rfl
      rw [hrec]
      constructor <;> omega

/-- Positivity and monotonicity of the upper endpoint polynomial factors `R_k`. -/
private theorem chebR_pos_and_mono (y : Int) (hy : 2 ≤ y) :
    ∀ k : Nat, 0 < chebR k y ∧ chebR k y ≤ chebR (k + 1) y
  | 0 => by
      unfold chebR
      constructor
      · decide
      · omega
  | k + 1 => by
      have ih := chebR_pos_and_mono y hy k
      have hpos1 : 0 < chebR (k + 1) y := by
        have := ih.1; have := ih.2; omega
      have hmul : 2 * chebR (k + 1) y ≤ 2 * y * chebR (k + 1) y := by
        have h2y : (2 : Int) ≤ 2 * y := by omega
        have h := Int.mul_le_mul_of_nonneg_right h2y (Int.le_of_lt hpos1)
        simpa [Int.mul_assoc] using h
      have hrec : chebR (k + 2) y = 2 * y * chebR (k + 1) y - chebR k y := rfl
      rw [hrec]
      constructor <;> omega

/-- Positivity and monotonicity of the odd Chebyshev quotients `W_k`. -/
private theorem chebW_pos_and_mono (y : Int) (hy : 2 ≤ y) :
    ∀ k : Nat, 0 < chebW k y ∧ chebW k y ≤ chebW (k + 1) y
  | 0 => by
      unfold chebW
      have hy2 : (4 : Int) ≤ y * y := by
        have h1 : (2 : Int) ≤ y := by omega
        have h2 : (0 : Int) ≤ y := by omega
        have h := Int.mul_le_mul_of_nonneg_right h1 h2
        have h3 : (2 : Int) * y ≤ y * y := h
        omega
      constructor
      · decide
      · have h4 : (4 : Int) * y * y = 4 * (y * y) := by grind
        rw [h4]
        omega
  | k + 1 => by
      have ih := chebW_pos_and_mono y hy k
      have hpos1 : 0 < chebW (k + 1) y := by
        have := ih.1; have := ih.2; omega
      have hcoef : (2 : Int) ≤ 4 * y * y - 2 := by
        have h1 : (2 : Int) ≤ y := by omega
        have h2 : (0 : Int) ≤ y := by omega
        have h := Int.mul_le_mul_of_nonneg_right h1 h2
        have h3 : (2 : Int) * y ≤ y * y := h
        have : (4 : Int) * y * y = 4 * (y * y) := by grind
        omega
      have hrec : chebW (k + 2) y = (4 * y * y - 2) * chebW (k + 1) y - chebW k y := rfl
      rw [hrec]
      constructor
      · have hmul : 2 * chebW (k + 1) y ≤ (4 * y * y - 2) * chebW (k + 1) y :=
          Int.mul_le_mul_of_nonneg_right hcoef (Int.le_of_lt hpos1)
        omega
      · have hcoef2 : (4 * y * y - 2) ≤ 4 * y * y := by omega
        have hsub : chebW k y ≤ chebW (k + 1) y := ih.2
        have h1 : 2 * chebW (k + 1) y ≤ (4 * y * y - 2) * chebW (k + 1) y :=
          Int.mul_le_mul_of_nonneg_right hcoef (Int.le_of_lt hpos1)
        omega


/-! ### 6b. Nat-valued general Chebyshev quantities and endpoint factorizations -/

/-- `W_k(y)`, the odd Chebyshev quotient, as a natural number. -/
def chebWk (k y : Nat) : Nat := (chebW k (y : Int)).toNat
/-- `S_k(y)`, the lower-endpoint square factor, as a natural number. -/
def chebSk (k y : Nat) : Nat := (chebS k (y : Int)).toNat
/-- `R_k(y)`, the upper-endpoint square factor, as a natural number. -/
def chebRk (k y : Nat) : Nat := (chebR k (y : Int)).toNat

/-- `T_p(y)`, the degree-`p` Chebyshev value, as a natural number. -/
def chebTp (p y : Nat) : Nat := (chebT p (y : Int)).toNat
/-- `W_p(y) = W_{(p-1)/2}(y)`, the odd Chebyshev quotient for index `p`. -/
def chebWp (p y : Nat) : Nat := chebWk ((p - 1) / 2) y
/-- `F_p(y) = y (y - 1) (y + 1) W_p(y)`, the coupled divisor. -/
def chebFp (p y : Nat) : Nat := y * (y - 1) * (y + 1) * chebWp p y

private theorem chebWk_cast {k y : Nat} (hy : 2 ≤ y) :
    (chebWk k y : Int) = chebW k (y : Int) := by
  unfold chebWk
  exact Int.toNat_of_nonneg (Int.le_of_lt (chebW_pos_and_mono (y : Int) (by omega) k).1)

private theorem chebSk_cast {k y : Nat} (hy : 2 ≤ y) :
    (chebSk k y : Int) = chebS k (y : Int) := by
  unfold chebSk
  exact Int.toNat_of_nonneg (Int.le_of_lt (chebS_pos_and_mono (y : Int) (by omega) k).1)

private theorem chebRk_cast {k y : Nat} (hy : 2 ≤ y) :
    (chebRk k y : Int) = chebR k (y : Int) := by
  unfold chebRk
  exact Int.toNat_of_nonneg (Int.le_of_lt (chebR_pos_and_mono (y : Int) (by omega) k).1)

private theorem chebT_odd_pos_int {k y : Nat} (hy : 2 ≤ y) :
    0 < chebT (2 * k + 1) (y : Int) := by
  rw [chebT_odd_eq_mul_W (y : Int) k]
  exact Int.mul_pos (by omega) ((chebW_pos_and_mono (y : Int) (by omega) k).1)

theorem chebWk_pos {k y : Nat} (hy : 2 ≤ y) : 0 < chebWk k y := by
  unfold chebWk
  exact Int.pos_iff_toNat_pos.mp ((chebW_pos_and_mono (y : Int) (by omega) k).1)

theorem chebSk_pos {k y : Nat} (hy : 2 ≤ y) : 0 < chebSk k y := by
  unfold chebSk
  exact Int.pos_iff_toNat_pos.mp ((chebS_pos_and_mono (y : Int) (by omega) k).1)

theorem chebRk_pos {k y : Nat} (hy : 2 ≤ y) : 0 < chebRk k y := by
  unfold chebRk
  exact Int.pos_iff_toNat_pos.mp ((chebR_pos_and_mono (y : Int) (by omega) k).1)

theorem chebTp_odd_pos {k y : Nat} (hy : 2 ≤ y) : 0 < chebTp (2 * k + 1) y := by
  unfold chebTp
  exact Int.pos_iff_toNat_pos.mp (chebT_odd_pos_int hy)

private theorem chebTp_odd_cast {k y : Nat} (hy : 2 ≤ y) :
    (chebTp (2 * k + 1) y : Int) = chebT (2 * k + 1) (y : Int) := by
  unfold chebTp
  exact Int.toNat_of_nonneg (Int.le_of_lt (chebT_odd_pos_int hy))

theorem chebWp_odd (k y : Nat) : chebWp (2 * k + 1) y = chebWk k y := by
  unfold chebWp
  rw [show (2 * k + 1 - 1) / 2 = k by omega]

/-- **General odd-index quotient identity**: `T_p(y) = y * W_p(y)` for `p = 2k + 1`. -/
theorem chebTp_odd_eq_mul_chebWp {k y : Nat} (hy : 2 ≤ y) :
    chebTp (2 * k + 1) y = y * chebWp (2 * k + 1) y := by
  apply Int.ofNat_inj.mp
  have hT := chebTp_odd_cast (k := k) hy
  have hW : (chebWp (2 * k + 1) y : Int) = chebW k (y : Int) := by
    rw [chebWp_odd]
    exact chebWk_cast hy
  rw [hT, Int.natCast_mul, hW]
  exact chebT_odd_eq_mul_W (y : Int) k

/-- **General lower endpoint factorization**:
    `T_{2k+1}(y) - 1 = (y - 1) * S_k(y)^2`. -/
theorem chebTp_odd_sub_one {k y : Nat} (hy : 2 ≤ y) :
    chebTp (2 * k + 1) y - 1 = (y - 1) * chebSk k y ^ 2 := by
  apply Int.ofNat_inj.mp
  have hTpos : 1 ≤ chebTp (2 * k + 1) y := by
    have := chebTp_odd_pos (k := k) hy; omega
  have hScast := chebSk_cast (k := k) hy
  have hL : ((chebTp (2 * k + 1) y - 1 : Nat) : Int) =
      chebT (2 * k + 1) (y : Int) - 1 := by
    rw [Int.natCast_sub (by omega : 1 ≤ chebTp (2 * k + 1) y)]
    rw [chebTp_odd_cast (k := k) hy]
    simp only [Int.natCast_one]
  have hR : (((y - 1) * chebSk k y ^ 2 : Nat) : Int) =
      ((y : Int) - 1) * (chebS k (y : Int)) ^ 2 := by
    rw [Int.natCast_mul, Int.natCast_pow, hScast, Int.natCast_sub (by omega : 1 ≤ y)]
    simp only [Int.natCast_one]
  rw [hL, hR]
  exact chebT_odd_sub_one_eq_mul_sq (y : Int) k

/-- **General upper endpoint factorization**:
    `T_{2k+1}(y) + 1 = (y + 1) * R_k(y)^2`. -/
theorem chebTp_odd_add_one {k y : Nat} (hy : 2 ≤ y) :
    chebTp (2 * k + 1) y + 1 = (y + 1) * chebRk k y ^ 2 := by
  apply Int.ofNat_inj.mp
  have hRcast := chebRk_cast (k := k) hy
  have hL : ((chebTp (2 * k + 1) y + 1 : Nat) : Int) =
      chebT (2 * k + 1) (y : Int) + 1 := by
    rw [Int.natCast_add, chebTp_odd_cast (k := k) hy]
    simp only [Int.natCast_one]
  have hR : (((y + 1) * chebRk k y ^ 2 : Nat) : Int) =
      ((y : Int) + 1) * (chebR k (y : Int)) ^ 2 := by
    rw [Int.natCast_mul, Int.natCast_pow, hRcast, Int.natCast_add]
    simp only [Int.natCast_one]
  rw [hL, hR]
  exact chebT_odd_add_one_eq_mul_sq (y : Int) k


/-! ### 6c. General odd-prime coupled factor theorem and radical bound -/

private theorem dvd_odd_of_dvd_sub_one_chebSk {q k y : Nat} (hy : 2 ≤ y)
    (h1 : q ∣ y - 1) (h2 : q ∣ chebSk k y) : q ∣ (2 * k + 1) := by
  have h1' : (q : Int) ∣ ((y : Int) - 1) := by
    have h := Int.ofNat_dvd.mpr h1
    rw [Int.natCast_sub (by omega : 1 ≤ y)] at h
    simpa only [Int.natCast_one] using h
  have h2' : (q : Int) ∣ chebS k (y : Int) := by
    have h := Int.ofNat_dvd.mpr h2
    rw [chebSk_cast (k := k) hy] at h
    exact h
  exact Int.ofNat_dvd.mp (common_dvd_sub_one_chebS_dvd_odd h1' h2')

private theorem dvd_odd_of_dvd_add_one_chebRk {q k y : Nat} (hy : 2 ≤ y)
    (h1 : q ∣ y + 1) (h2 : q ∣ chebRk k y) : q ∣ (2 * k + 1) := by
  have h1' : (q : Int) ∣ ((y : Int) + 1) := by
    have h := Int.ofNat_dvd.mpr h1
    rw [Int.natCast_add] at h
    simpa only [Int.natCast_one] using h
  have h2' : (q : Int) ∣ chebR k (y : Int) := by
    have h := Int.ofNat_dvd.mpr h2
    rw [chebRk_cast (k := k) hy] at h
    exact h
  exact Int.ofNat_dvd.mp (common_dvd_add_one_chebR_dvd_odd h1' h2')

private theorem dvd_odd_of_dvd_y_chebWk {q k y : Nat} (hy : 2 ≤ y)
    (h1 : q ∣ y) (h2 : q ∣ chebWk k y) : q ∣ (2 * k + 1) := by
  have h1' : (q : Int) ∣ (y : Int) := Int.ofNat_dvd.mpr h1
  have h2' : (q : Int) ∣ chebW k (y : Int) := by
    have h := Int.ofNat_dvd.mpr h2
    rw [chebWk_cast (k := k) hy] at h
    exact h
  exact Int.ofNat_dvd.mp (common_dvd_y_chebW_dvd_odd h1' h2')

/-- **General odd-prime coupled factor theorem**:
    for every odd prime `p = 2k + 1`, if `(T_p(y) - 1, T_p(y), T_p(y) + 1)` is a
    consecutive powerful triple (`y ≥ 2`), then all four factors
    `y - 1, y, y + 1, W_p(y)` are simultaneously powerful away from `p`. -/
theorem chebTp_triple_coupled_powerful_away_k {k y : Nat} (_hq : IsPrime (2 * k + 1))
    (hy : 2 ≤ y) (ht : IsPowerfulTriple (chebTp (2 * k + 1) y - 1)) :
    IsPowerfulAwayFrom (2 * k + 1) (y - 1) ∧
    IsPowerfulAwayFrom (2 * k + 1) y ∧
    IsPowerfulAwayFrom (2 * k + 1) (y + 1) ∧
    IsPowerfulAwayFrom (2 * k + 1) (chebWp (2 * k + 1) y) := by
  rcases ht with ⟨h1, h2, h3⟩
  have hTpos : 1 ≤ chebTp (2 * k + 1) y := by
    have := chebTp_odd_pos (k := k) hy; omega
  have h2' : IsPowerful (chebTp (2 * k + 1) y) := by
    have : chebTp (2 * k + 1) y - 1 + 1 = chebTp (2 * k + 1) y := by omega
    rwa [this] at h2
  have h3' : IsPowerful (chebTp (2 * k + 1) y + 1) := by
    have : chebTp (2 * k + 1) y - 1 + 2 = chebTp (2 * k + 1) y + 1 := by omega
    rwa [this] at h3
  rw [chebTp_odd_sub_one (k := k) hy] at h1
  rw [chebTp_odd_add_one (k := k) hy] at h3'
  have h2prod : IsPowerful (y * chebWp (2 * k + 1) y) := by
    rw [← chebTp_odd_eq_mul_chebWp (k := k) hy]
    exact h2'
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- y - 1
    apply IsPowerfulAwayFrom.of_powerful_mul_left (by omega) h1
    intro q hqp hnd hqsub hqS2
    have hqS : q ∣ chebSk k y := prime_dvd_of_dvd_sq hqp hqS2
    exact hnd (dvd_odd_of_dvd_sub_one_chebSk hy hqsub hqS)
  · -- y
    apply IsPowerfulAwayFrom.of_powerful_mul_left (by omega) h2prod
    intro q hqp hnd hqy hqWp
    have hqWk : q ∣ chebWk k y := by
      rwa [chebWp_odd k y] at hqWp
    exact hnd (dvd_odd_of_dvd_y_chebWk hy hqy hqWk)
  · -- y + 1
    apply IsPowerfulAwayFrom.of_powerful_mul_left (by omega) h3'
    intro q hqp hnd hqadd hqR2
    have hqR : q ∣ chebRk k y := prime_dvd_of_dvd_sq hqp hqR2
    exact hnd (dvd_odd_of_dvd_add_one_chebRk hy hqadd hqR)
  · -- W_p(y)
    have hWpos : 0 < chebWp (2 * k + 1) y := by
      rw [chebWp_odd k y]
      exact chebWk_pos hy
    have h2comm : IsPowerful (chebWp (2 * k + 1) y * y) := by
      rw [Nat.mul_comm]
      exact h2prod
    apply IsPowerfulAwayFrom.of_powerful_mul_left hWpos h2comm
    intro q hqp hnd hqW hqy
    have hqWk : q ∣ chebWk k y := by
      rwa [chebWp_odd k y] at hqW
    exact hnd (dvd_odd_of_dvd_y_chebWk hy hqy hqWk)

private theorem exists_odd_eq_of_prime_ne_two {p : Nat} (hq : IsPrime p) (hp2 : p ≠ 2) :
    ∃ k : Nat, p = 2 * k + 1 := by
  have hmodlt : p % 2 < 2 := Nat.mod_lt p (by decide)
  have hmodne : p % 2 ≠ 0 := by
    intro h0
    have h2dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hq.2 2 h2dvd with h | h
    · omega
    · exact hp2 h.symm
  have hmod : p % 2 = 1 := by omega
  have hdm := Nat.div_add_mod p 2
  refine ⟨(p - 1) / 2, ?_⟩
  omega

/-- **General odd-prime coupled factor theorem** (prime-indexed form). -/
theorem chebTp_triple_coupled_powerful_away {p : Nat} (hq : IsPrime p) (hp2 : p ≠ 2)
    {y : Nat} (hy : 2 ≤ y) (ht : IsPowerfulTriple (chebTp p y - 1)) :
    IsPowerfulAwayFrom p (y - 1) ∧ IsPowerfulAwayFrom p y ∧
    IsPowerfulAwayFrom p (y + 1) ∧ IsPowerfulAwayFrom p (chebWp p y) := by
  rcases exists_odd_eq_of_prime_ne_two hq hp2 with ⟨k, rfl⟩
  exact chebTp_triple_coupled_powerful_away_k hq hy ht

/-- **General odd-prime coupled radical bound**:
    `rad(F_p(y))^2 ≤ p * F_p(y)` for every odd prime `p` (`p ≠ 2`) and every degree-`p`
    Chebyshev powerful triple, in the `p = 2k + 1` indexing. -/
theorem chebTp_triple_Fp_rad_sq_le_k {k y : Nat} (hq : IsPrime (2 * k + 1))
    (hy : 2 ≤ y) (ht : IsPowerfulTriple (chebTp (2 * k + 1) y - 1)) :
    rad (chebFp (2 * k + 1) y) * rad (chebFp (2 * k + 1) y) ≤
      (2 * k + 1) * chebFp (2 * k + 1) y := by
  rcases chebTp_triple_coupled_powerful_away_k hq hy ht with ⟨hm, hy0, hp, hw⟩
  have hF : IsPowerfulAwayFrom (2 * k + 1) (chebFp (2 * k + 1) y) :=
    ((hy0.mul hm).mul hp).mul hw
  exact rad_sq_le_of_powerful_away_prime hq hF

/-- **General odd-prime coupled radical bound** (prime-indexed form). -/
theorem chebTp_triple_Fp_rad_sq_le {p : Nat} (hq : IsPrime p) (hp2 : p ≠ 2)
    {y : Nat} (hy : 2 ≤ y) (ht : IsPowerfulTriple (chebTp p y - 1)) :
    rad (chebFp p y) * rad (chebFp p y) ≤ p * chebFp p y := by
  rcases exists_odd_eq_of_prime_ne_two hq hp2 with ⟨k, rfl⟩
  exact chebTp_triple_Fp_rad_sq_le_k hq hy ht

/-- The squared form `rad(F_p(y))^2 ≤ p * F_p(y)`. -/
theorem chebTp_triple_Fp_rad_pow_sq_le {p : Nat} (hq : IsPrime p) (hp2 : p ≠ 2)
    {y : Nat} (hy : 2 ≤ y) (ht : IsPowerfulTriple (chebTp p y - 1)) :
    rad (chebFp p y) ^ 2 ≤ p * chebFp p y := by
  have hsq : rad (chebFp p y) ^ 2 = rad (chebFp p y) * rad (chebFp p y) := by
    simp [Nat.pow_succ]
  rw [hsq]
  exact chebTp_triple_Fp_rad_sq_le hq hp2 hy ht


/-! ### 6d. Explicit degree bounds for the general coupled divisor `F_p` -/

private theorem int_four_y_sq_pos {y : Int} (hy : 2 ≤ y) : 0 < 4 * y * y := by
  have hy0 : 0 < y := by omega
  have h4 : 0 < 4 * y := Int.mul_pos (by decide) hy0
  exact Int.mul_pos h4 hy0

private theorem chebW_lt_pow (y : Int) (hy : 2 ≤ y) :
    ∀ k : Nat, 1 ≤ k → chebW k y < (4 * y * y) ^ k
  | 0, hk => by omega
  | 1, _ => by
      have hpos := int_four_y_sq_pos hy
      simp only [chebW, Int.pow_one]
      omega
  | k + 2, _ => by
      have ih := chebW_lt_pow y hy (k + 1) (by omega)
      have hWpos : 0 < chebW (k + 1) y := (chebW_pos_and_mono y hy (k + 1)).1
      have hW0pos : 0 < chebW k y := (chebW_pos_and_mono y hy k).1
      have hrec : chebW (k + 2) y = (4 * y * y - 2) * chebW (k + 1) y - chebW k y := rfl
      have h1 : chebW (k + 2) y < (4 * y * y - 2) * chebW (k + 1) y := by
        rw [hrec]
        exact Int.sub_lt_self _ hW0pos
      have hcoeflt : 4 * y * y - 2 < 4 * y * y := by omega
      have h2 : (4 * y * y - 2) * chebW (k + 1) y <
          (4 * y * y) * chebW (k + 1) y :=
        Int.mul_lt_mul_of_pos_right hcoeflt hWpos
      have h3 : (4 * y * y) * chebW (k + 1) y <
          (4 * y * y) * (4 * y * y) ^ (k + 1) :=
        Int.mul_lt_mul_of_pos_left ih (int_four_y_sq_pos hy)
      have hpow : (4 * y * y) * (4 * y * y) ^ (k + 1) = (4 * y * y) ^ (k + 2) := by
        rw [Int.pow_succ]
        grind
      rw [hpow] at h3
      exact Int.lt_trans h1 (Int.lt_trans h2 h3)

private theorem chebWk_lt_pow {k y : Nat} (hy : 2 ≤ y) (hk : 1 ≤ k) :
    chebWk k y < (4 * y * y) ^ k := by
  have hint := chebW_lt_pow (y : Int) (by omega) k hk
  have hWcast := chebWk_cast (k := k) hy
  have hBcast : (((4 * y * y) ^ k : Nat) : Int) = (4 * (y : Int) * (y : Int)) ^ k := by
    rw [Int.natCast_pow]
    congr 1
  rw [← hWcast, ← hBcast] at hint
  exact Int.ofNat_lt.mp hint

private theorem chebWk_le_pow {k y : Nat} (hy : 2 ≤ y) :
    chebWk k y ≤ (4 * y * y) ^ k := by
  by_cases hk : k = 0
  · subst hk
    have h1 : chebWk 0 y = 1 := rfl
    rw [h1]
    simp
  · exact Nat.le_of_lt (chebWk_lt_pow hy (by omega))

/-- **Explicit odd-prime divisor bound**:
    `F_p(y) < 4^k * y^(2k+3)` for `p = 2k + 1`, i.e. `F_p(y) < 2^(p-1) * y^(p+2)`. -/
theorem chebFp_odd_lt {k y : Nat} (hy : 2 ≤ y) :
    chebFp (2 * k + 1) y < 4 ^ k * y ^ (2 * k + 3) := by
  unfold chebFp
  rw [chebWp_odd]
  have hbase := base_triple_prod_lt hy
  have hpow : (4 * y * y) ^ k = 4 ^ k * y ^ (2 * k) := by
    rw [Nat.mul_assoc, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_add,
      show k + k = 2 * k by omega]
  have hWle : chebWk k y ≤ 4 ^ k * y ^ (2 * k) := by
    rw [← hpow]
    exact chebWk_le_pow hy
  have h1 : y * (y - 1) * (y + 1) * chebWk k y < y ^ 3 * chebWk k y :=
    Nat.mul_lt_mul_of_pos_right hbase (chebWk_pos hy)
  have h2 : y ^ 3 * chebWk k y ≤ y ^ 3 * (4 ^ k * y ^ (2 * k)) :=
    Nat.mul_le_mul_left _ hWle
  have h3 : y ^ 3 * (4 ^ k * y ^ (2 * k)) = 4 ^ k * y ^ (2 * k + 3) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (y ^ 3), Nat.mul_assoc, ← Nat.pow_add,
      show 3 + 2 * k = 2 * k + 3 by omega]
  calc
    y * (y - 1) * (y + 1) * chebWk k y < y ^ 3 * chebWk k y := h1
    _ ≤ y ^ 3 * (4 ^ k * y ^ (2 * k)) := h2
    _ = 4 ^ k * y ^ (2 * k + 3) := h3

/-- **Prime-indexed explicit divisor bound**:
    `F_p(y) < 2^(p-1) * y^(p+2)` for every odd prime `p`. -/
theorem chebFp_lt {p y : Nat} (hq : IsPrime p) (hp2 : p ≠ 2) (hy : 2 ≤ y) :
    chebFp p y < 2 ^ (p - 1) * y ^ (p + 2) := by
  rcases exists_odd_eq_of_prime_ne_two hq hp2 with ⟨k, rfl⟩
  have h := chebFp_odd_lt (k := k) hy
  have he1 : (2 * k + 1) - 1 = 2 * k := by omega
  have he2 : (2 * k + 1) + 2 = 2 * k + 3 := by omega
  rw [he1, he2]
  have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [Nat.pow_mul]
  rw [← h4]
  exact h

/-! ### 6e. Conditional height bounds and infinite-family exclusion for general odd primes -/

/-- **General height bound, slope `(2p + 5)/4`** (in the `p = 2k + 1` indexing):
    under `OpenAIVojtaCurveBound F_p (4k + 7) 4 C`, every degree-`p` Chebyshev
    powerful triple with `y ≥ 2` satisfies `y < C * p^2 * 4^(p - 1)`. -/
theorem p364_coupled_Fp_vojta_height_bound_k {k C y : Nat}
    (hq : IsPrime (2 * k + 1))
    (hv : OpenAIVojtaCurveBound (chebFp (2 * k + 1)) (4 * k + 7) 4 C)
    (hy : 2 ≤ y) (ht : IsPowerfulTriple (chebTp (2 * k + 1) y - 1)) :
    y < C * (2 * k + 1) ^ 2 * 4 ^ (2 * k) := by
  have h1 : y ^ (4 * k + 7) ≤ C * rad (chebFp (2 * k + 1) y) ^ 4 := hv y hy
  have hCpos : 0 < C := by
    by_cases hC0 : C = 0
    · subst hC0
      simp at h1
      have : 1 ≤ y ^ (4 * k + 7) := Nat.one_le_pow (4 * k + 7) y (by omega)
      omega
    · exact Nat.pos_of_ne_zero hC0
  have hrad2_le : rad (chebFp (2 * k + 1) y) ^ 2 ≤
      (2 * k + 1) * chebFp (2 * k + 1) y := by
    have hsq : rad (chebFp (2 * k + 1) y) ^ 2 =
        rad (chebFp (2 * k + 1) y) * rad (chebFp (2 * k + 1) y) := by
      simp [Nat.pow_succ]
    rw [hsq]
    exact chebTp_triple_Fp_rad_sq_le_k hq hy ht
  have hFlt : chebFp (2 * k + 1) y < 4 ^ k * y ^ (2 * k + 3) := chebFp_odd_lt hy
  have hp_pos : 0 < 2 * k + 1 := by omega
  have hrad2_lt : rad (chebFp (2 * k + 1) y) ^ 2 <
      (2 * k + 1) * (4 ^ k * y ^ (2 * k + 3)) := by
    have hmul : (2 * k + 1) * chebFp (2 * k + 1) y <
        (2 * k + 1) * (4 ^ k * y ^ (2 * k + 3)) :=
      Nat.mul_lt_mul_of_pos_left hFlt hp_pos
    exact Nat.lt_of_le_of_lt hrad2_le hmul
  have h4sq : (4 ^ k) ^ 2 = 4 ^ (2 * k) := by
    rw [← Nat.pow_mul]
    congr 1
    omega
  have hysq : (y ^ (2 * k + 3)) ^ 2 = y ^ (4 * k + 6) := by
    rw [← Nat.pow_mul]
    congr 1
    omega
  have hR : ((2 * k + 1) * (4 ^ k * y ^ (2 * k + 3))) ^ 2 =
      (2 * k + 1) ^ 2 * 4 ^ (2 * k) * y ^ (4 * k + 6) := by
    rw [Nat.mul_pow, Nat.mul_pow, h4sq, hysq]
    grind
  have hrad4_lt : rad (chebFp (2 * k + 1) y) ^ 4 <
      (2 * k + 1) ^ 2 * 4 ^ (2 * k) * y ^ (4 * k + 6) := by
    have hpow := nat_pow_lt_pow_left hrad2_lt 2 (by decide)
    have hL : (rad (chebFp (2 * k + 1) y) ^ 2) ^ 2 =
        rad (chebFp (2 * k + 1) y) ^ 4 := by
      rw [← Nat.pow_mul]
    rw [hL, hR] at hpow
    exact hpow
  have hstrict : y ^ (4 * k + 7) <
      (C * (2 * k + 1) ^ 2 * 4 ^ (2 * k)) * y ^ (4 * k + 6) := by
    have hmul : C * rad (chebFp (2 * k + 1) y) ^ 4 <
        C * ((2 * k + 1) ^ 2 * 4 ^ (2 * k) * y ^ (4 * k + 6)) :=
      Nat.mul_lt_mul_of_pos_left hrad4_lt hCpos
    have hR2 : C * ((2 * k + 1) ^ 2 * 4 ^ (2 * k) * y ^ (4 * k + 6)) =
        (C * (2 * k + 1) ^ 2 * 4 ^ (2 * k)) * y ^ (4 * k + 6) := by grind
    rw [hR2] at hmul
    exact Nat.lt_of_le_of_lt h1 hmul
  have hsplit : y ^ (4 * k + 7) = y * y ^ (4 * k + 6) := by
    rw [show 4 * k + 7 = 1 + (4 * k + 6) by omega, Nat.pow_add]
    simp
  rw [hsplit] at hstrict
  exact Nat.lt_of_mul_lt_mul_right hstrict

/-- **General height bound, slope `(p + 3)/2`** (in the `p = 2k + 1`, `k ≥ 2` indexing):
    under `OpenAIVojtaCurveBound F_p (k + 2) 1 C`, every degree-`p` Chebyshev powerful
    triple with `y ≥ 2` satisfies `y < C^2 * p * 4^k = C^2 * p * 2^(p - 1)`. -/
theorem p364_coupled_Fp_vojta_height_bound_one_k {k C y : Nat}
    (hq : IsPrime (2 * k + 1)) (hk : 2 ≤ k)
    (hv : OpenAIVojtaCurveBound (chebFp (2 * k + 1)) (k + 2) 1 C)
    (hy : 2 ≤ y) (ht : IsPowerfulTriple (chebTp (2 * k + 1) y - 1)) :
    y < C ^ 2 * (2 * k + 1) * 4 ^ k := by
  have h1 : y ^ (k + 2) ≤ C * rad (chebFp (2 * k + 1) y) := by
    simpa only [Nat.pow_one] using hv y hy
  have hCpos : 0 < C := by
    by_cases hC0 : C = 0
    · subst hC0
      simp at h1
      have : 1 ≤ y ^ (k + 2) := Nat.one_le_pow (k + 2) y (by omega)
      omega
    · exact Nat.pos_of_ne_zero hC0
  have hC2pos : 0 < C ^ 2 := by
    have : 1 ≤ C ^ 2 := Nat.one_le_pow 2 C hCpos
    omega
  have hsq := nat_pow_le_pow_left h1 2
  have hL : (y ^ (k + 2)) ^ 2 = y ^ (2 * k + 4) := by
    rw [← Nat.pow_mul]
    congr 1
    omega
  have hR : (C * rad (chebFp (2 * k + 1) y)) ^ 2 =
      C ^ 2 * rad (chebFp (2 * k + 1) y) ^ 2 := Nat.mul_pow C (rad (chebFp (2 * k + 1) y)) 2
  rw [hL, hR] at hsq
  have hrad2_le : rad (chebFp (2 * k + 1) y) ^ 2 ≤
      (2 * k + 1) * chebFp (2 * k + 1) y := by
    have hsq2 : rad (chebFp (2 * k + 1) y) ^ 2 =
        rad (chebFp (2 * k + 1) y) * rad (chebFp (2 * k + 1) y) := by
      simp [Nat.pow_succ]
    rw [hsq2]
    exact chebTp_triple_Fp_rad_sq_le_k hq hy ht
  have hFlt : chebFp (2 * k + 1) y < 4 ^ k * y ^ (2 * k + 3) := chebFp_odd_lt hy
  have hp_pos : 0 < 2 * k + 1 := by omega
  have hrad2_lt : rad (chebFp (2 * k + 1) y) ^ 2 <
      (2 * k + 1) * (4 ^ k * y ^ (2 * k + 3)) := by
    have hmul : (2 * k + 1) * chebFp (2 * k + 1) y <
        (2 * k + 1) * (4 ^ k * y ^ (2 * k + 3)) :=
      Nat.mul_lt_mul_of_pos_left hFlt hp_pos
    exact Nat.lt_of_le_of_lt hrad2_le hmul
  have hstrict : y ^ (2 * k + 4) <
      (C ^ 2 * (2 * k + 1) * 4 ^ k) * y ^ (2 * k + 3) := by
    have hmul : C ^ 2 * rad (chebFp (2 * k + 1) y) ^ 2 <
        C ^ 2 * ((2 * k + 1) * (4 ^ k * y ^ (2 * k + 3))) :=
      Nat.mul_lt_mul_of_pos_left hrad2_lt hC2pos
    have hR2 : C ^ 2 * ((2 * k + 1) * (4 ^ k * y ^ (2 * k + 3))) =
        (C ^ 2 * (2 * k + 1) * 4 ^ k) * y ^ (2 * k + 3) := by grind
    rw [hR2] at hmul
    exact Nat.lt_of_le_of_lt hsq hmul
  have hsplit : y ^ (2 * k + 4) = y * y ^ (2 * k + 3) := by
    rw [show 2 * k + 4 = 1 + (2 * k + 3) by omega, Nat.pow_add]
    simp
  rw [hsplit] at hstrict
  exact Nat.lt_of_mul_lt_mul_right hstrict

/-- **Prime-indexed height bound, slope `(2p + 5)/4`**: for every odd prime `p`
    (including `p = 3`, where `(2p + 5)/4 = 11/4` and the bound is `144 C`),
    `OpenAIVojtaCurveBound F_p (2p + 5) 4 C` implies `y < C * p^2 * 4^(p - 1)`. -/
theorem p364_coupled_Fp_vojta_height_bound {p C y : Nat} (hq : IsPrime p) (hp2 : p ≠ 2)
    (hv : OpenAIVojtaCurveBound (chebFp p) (2 * p + 5) 4 C)
    (hy : 2 ≤ y) (ht : IsPowerfulTriple (chebTp p y - 1)) :
    y < C * p ^ 2 * 4 ^ (p - 1) := by
  rcases exists_odd_eq_of_prime_ne_two hq hp2 with ⟨k, rfl⟩
  have he : 2 * (2 * k + 1) + 5 = 4 * k + 7 := by omega
  rw [he] at hv
  have hk := p364_coupled_Fp_vojta_height_bound_k hq hv hy ht
  have he2 : (2 * k + 1) - 1 = 2 * k := by omega
  rwa [he2]

/-- **Prime-indexed height bound, slope `(p + 3)/2`** (`5 ≤ p`): under
    `OpenAIVojtaCurveBound F_p ((p + 3)/2) 1 C`, `y < C^2 * p * 4^((p - 1)/2)`
    (`= C^2 * p * 2^(p - 1)`); for `p = 5` this recovers `80 C^2`. -/
theorem p364_coupled_Fp_vojta_height_bound_of_one {p C y : Nat} (hq : IsPrime p) (hp5 : 5 ≤ p)
    (hv : OpenAIVojtaCurveBound (chebFp p) ((p + 3) / 2) 1 C)
    (hy : 2 ≤ y) (ht : IsPowerfulTriple (chebTp p y - 1)) :
    y < C ^ 2 * p * 4 ^ ((p - 1) / 2) := by
  have hp2 : p ≠ 2 := by omega
  rcases exists_odd_eq_of_prime_ne_two hq hp2 with ⟨k, rfl⟩
  have hk2 : 2 ≤ k := by omega
  have he : ((2 * k + 1) + 3) / 2 = k + 2 := by omega
  rw [he] at hv
  have hk := p364_coupled_Fp_vojta_height_bound_one_k hq hk2 hv hy ht
  have he2 : (2 * k + 1 - 1) / 2 = k := by omega
  rwa [he2]

/-- **Infinite-family exclusion, slope `(2p + 5)/4`** (in the `p = 2k + 1` indexing). -/
theorem p364_coupled_Fp_no_infinite_family_k {k C : Nat} (hq : IsPrime (2 * k + 1))
    (hv : OpenAIVojtaCurveBound (chebFp (2 * k + 1)) (4 * k + 7) 4 C)
    (f : Nat → Nat) (hf_inc : ∀ n, f n < f (n + 1))
    (hf_triple : ∀ n, 2 ≤ f n ∧ IsPowerfulTriple (chebTp (2 * k + 1) (f n) - 1)) : False := by
  let N := C * (2 * k + 1) ^ 2 * 4 ^ (2 * k)
  have hge : N ≤ f N := strictMono_ge hf_inc N
  have hlt : f N < N :=
    p364_coupled_Fp_vojta_height_bound_k hq hv (hf_triple N).1 (hf_triple N).2
  omega

/-- **Infinite-family exclusion, slope `(p + 3)/2`** (in the `p = 2k + 1`, `k ≥ 2` indexing). -/
theorem p364_coupled_Fp_no_infinite_family_one_k {k C : Nat} (hq : IsPrime (2 * k + 1))
    (hk : 2 ≤ k)
    (hv : OpenAIVojtaCurveBound (chebFp (2 * k + 1)) (k + 2) 1 C)
    (f : Nat → Nat) (hf_inc : ∀ n, f n < f (n + 1))
    (hf_triple : ∀ n, 2 ≤ f n ∧ IsPowerfulTriple (chebTp (2 * k + 1) (f n) - 1)) : False := by
  let N := C ^ 2 * (2 * k + 1) * 4 ^ k
  have hge : N ≤ f N := strictMono_ge hf_inc N
  have hlt : f N < N :=
    p364_coupled_Fp_vojta_height_bound_one_k hq hk hv (hf_triple N).1 (hf_triple N).2
  omega

/-- **Infinite-family exclusion, slope `(2p + 5)/4`**: no strictly increasing sequence
    of `y ≥ 2` with powerful `(T_p(y) - 1, T_p(y), T_p(y) + 1)` exists for any odd prime `p`. -/
theorem p364_coupled_Fp_no_infinite_family {p C : Nat} (hq : IsPrime p) (hp2 : p ≠ 2)
    (hv : OpenAIVojtaCurveBound (chebFp p) (2 * p + 5) 4 C)
    (f : Nat → Nat) (hf_inc : ∀ n, f n < f (n + 1))
    (hf_triple : ∀ n, 2 ≤ f n ∧ IsPowerfulTriple (chebTp p (f n) - 1)) : False := by
  rcases exists_odd_eq_of_prime_ne_two hq hp2 with ⟨k, rfl⟩
  have he : 2 * (2 * k + 1) + 5 = 4 * k + 7 := by omega
  rw [he] at hv
  exact p364_coupled_Fp_no_infinite_family_k hq hv f hf_inc hf_triple

/-- **Infinite-family exclusion, slope `(p + 3)/2`** (`5 ≤ p`). -/
theorem p364_coupled_Fp_no_infinite_family_of_one {p C : Nat} (hq : IsPrime p) (hp5 : 5 ≤ p)
    (hv : OpenAIVojtaCurveBound (chebFp p) ((p + 3) / 2) 1 C)
    (f : Nat → Nat) (hf_inc : ∀ n, f n < f (n + 1))
    (hf_triple : ∀ n, 2 ≤ f n ∧ IsPowerfulTriple (chebTp p (f n) - 1)) : False := by
  have hp2 : p ≠ 2 := by omega
  rcases exists_odd_eq_of_prime_ne_two hq hp2 with ⟨k, rfl⟩
  have hk2 : 2 ≤ k := by omega
  have he : ((2 * k + 1) + 3) / 2 = k + 2 := by omega
  rw [he] at hv
  exact p364_coupled_Fp_no_infinite_family_one_k hq hk2 hv f hf_inc hf_triple


/-! ### 6f. Slope windows and axiom audit -/

/-- The slope `(2p + 5)/4` lies strictly below the log-general-type threshold `p`
    for every `p ≥ 3` (and `2p + 5 > 2p + 4`, i.e. above the radical critical slope). -/
theorem slope_two_p_add_five_div_four_lt_p {p : Nat} (hp : 3 ≤ p) : 2 * p + 5 < 4 * p := by
  omega

/-- The slope `(p + 3)/2` lies strictly below the threshold `p` for `p ≥ 5`. -/
theorem slope_p_add_three_div_two_lt_p {p : Nat} (hp : 5 ≤ p) : p + 3 < 2 * p := by
  omega

#print axioms chebTp_triple_coupled_powerful_away
#print axioms chebTp_triple_coupled_powerful_away_k
#print axioms chebTp_triple_Fp_rad_sq_le
#print axioms chebTp_triple_Fp_rad_pow_sq_le
#print axioms chebFp_odd_lt
#print axioms chebFp_lt
#print axioms p364_coupled_Fp_vojta_height_bound
#print axioms p364_coupled_Fp_vojta_height_bound_k
#print axioms p364_coupled_Fp_vojta_height_bound_of_one
#print axioms p364_coupled_Fp_vojta_height_bound_one_k
#print axioms p364_coupled_Fp_no_infinite_family
#print axioms p364_coupled_Fp_no_infinite_family_of_one



end P364BombieriLangCoupledSurface
