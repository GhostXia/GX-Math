/-
  P364DecidabilityFromOAI.lean
  ----------------------------
  Zero-dependency pure Lean 4.36.0 conditional decidability, complete enumeration,
  and Diophantine cube-pair bounding for Erdős Problem #364 assuming OpenAI's
  `OAI.NumberTheory.ABC.Effective` (`strict_cutoff (1/3)` & `threshold 1 3`).

  IMPORTANT STATUS NOTICE:
  This file lives in `erdos-364/if/` because every main theorem below is CONDITIONAL
  on an explicit effective-abc hypothesis matching `OAI.NumberTheory.ABC.Effective`
  (OpenAI, December 2026; unreviewed / external). It does NOT claim an unconditional
  proof of Erdős Problem #364.

  What this module proves (zero Mathlib, zero `Real`, zero `sorry`, zero `native_decide`,
  standard axioms `[propext, Classical.choice, Quot.sound]` only):
  1. Exact computable mirror `oaiThreshold p q` of `OAI.NumberTheory.ABC.Effective.threshold`.
  2. Pure-`Nat` computable checkers `isPowerfulBool`, `isPowerfulTripleBool`,
     `existsTripleBelow`, and `allTriplesBelow`, with exact soundness/completeness proofs.
  3. Pure-`Nat` radical `rad` and `p364_strict_cutoff_bound`:
     `OpenAIStrictCutoffThird N → IsPowerfulTriple x → (x + 1) * (x + 1) < N`.
  4. Main Direction A theorems:
     - `p364_decidable_from_openai_cutoff` & `p364_decidable_prop_from_openai_cutoff`:
       exact decidability of Erdős #364 from `OpenAIStrictCutoffThird N`.
     - `p364_complete_solution_list_from_openai_cutoff`:
       `allTriplesBelow N` enumerates EVERY consecutive powerful triple in `ℕ`.
     - `p364_cubePair_disc_and_coords_bounded`:
       for any solution to `b^3 t^2 = a^3 s^2 + 2` with `a^3 s^2 + 1` powerful,
       all 6 bounds `(a^3 s^2 + 1)^2 < N`, `a^3 < N`, `b^3 < N`, `(a*b)^3 < N^2`,
       `s^2 < N`, `t^2 < N` hold automatically.
     - `p364_oai_threshold_instantiation`:
       explicit instantiation at `N = oaiThreshold 1 3`.
-/

namespace P364DecidabilityFromOAI

/-! ### 1. Exact Computable Mirror of OpenAI's `threshold` -/

/-- Exact mirror of `OAI.NumberTheory.ABC.Effective.threshold p q`
    (kept symbolic during elaboration; never evaluated by `decide`). -/
def oaiThreshold (p q : Nat) : Nat :=
  let e := (64000 * (q + 2 * p) + p - 1) / p
  let s0 := 2 ^ e
  let k0 := 2 ^ (s0 ^ 50)
  let h0 := 2 ^ (k0 ^ 3)
  3 ^ h0

/-! ### 2. Basic Definitions: Primality, Powerfulness, and Pure-`Nat` Radical -/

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

/-! ### 3. Elementary Prime, Divisibility, and Radical Lemmas -/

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

private theorem dvd_stripFac_of_coprime {p d : Nat} (hp : 2 ≤ p) (hcop : Nat.gcd d p = 1) :
    ∀ (fuel n : Nat), d ∣ n → d ∣ stripFac p fuel n := by
  intro fuel; induction fuel with
  | zero => intro n hd; exact hd
  | succ fuel ih =>
    intro n hd; unfold stripFac
    split
    · rename_i hpn
      apply ih
      rcases hpn with ⟨r, hr⟩
      have hdiv : n / p = r := by rw [hr, Nat.mul_div_cancel_left r (by omega)]
      rw [hdiv]
      have h1 : d ∣ d * r := Nat.dvd_mul_right d r
      have h2 : d ∣ p * r := by rw [← hr]; exact hd
      have h3 : d ∣ Nat.gcd (d * r) (p * r) := Nat.dvd_gcd h1 h2
      rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h3
      exact h3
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

/-! ### 4. Pure-`Nat` Computable Powerfulness & Triple Checkers -/

/-- Recursive prime-factor checker for powerfulness via `minFac` and `stripFac`. -/
def isPowerfulAux : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, n =>
    if n ≤ 1 then true
    else
      let p := minFac n
      if n % (p * p) == 0 then isPowerfulAux fuel (stripFac p n n)
      else false

/-- Computable decision procedure for `IsPowerful n`. -/
def isPowerfulBool (n : Nat) : Bool :=
  if n = 0 then false else isPowerfulAux n n

/-- Computable decision procedure for `IsPowerfulTriple x`. -/
def isPowerfulTripleBool (x : Nat) : Bool :=
  isPowerfulBool x && isPowerfulBool (x + 1) && isPowerfulBool (x + 2)

/-- Computable bounded search for a consecutive powerful triple `< B`. -/
def existsTripleBelow : Nat → Bool
  | 0 => false
  | B + 1 => existsTripleBelow B || isPowerfulTripleBool B

/-- Computable list of all `x < B` such that `(x, x+1, x+2)` are all powerful. -/
def allTriplesBelow : Nat → List Nat
  | 0 => []
  | B + 1 =>
    if isPowerfulTripleBool B then B :: allTriplesBelow B
    else allTriplesBelow B

private theorem isPowerfulAux_eq_true_iff : ∀ (fuel n : Nat), 0 < n → n ≤ fuel →
    (isPowerfulAux fuel n = true ↔ ∀ p : Nat, IsPrime p → p ∣ n → p * p ∣ n) := by
  intro fuel; induction fuel with
  | zero => intro n hn hle; omega
  | succ fuel ih =>
    intro n hn hle
    unfold isPowerfulAux
    split
    · rename_i h1
      have hn1 : n = 1 := by omega
      subst hn1
      constructor
      · intro _ p hp hd
        have := Nat.le_of_dvd (by decide) hd
        have := hp.1
        omega
      · intro _; rfl
    · rename_i hgt
      have hn2 : 2 ≤ n := by omega
      let q := minFac n
      have hq : IsPrime q := minFac_prime hn2
      have hqd : q ∣ n := minFac_dvd hn2
      let m := stripFac q n n
      have hm_pos : 0 < m := stripFac_pos q n n hq.1 hn
      have hm_lt : m < n := stripFac_lt_of_dvd q n n hq.1 (by omega) hn hqd
      have hm_dvd : m ∣ n := stripFac_dvd q n n
      have hnd_q : ¬ q ∣ m := stripFac_not_dvd q n n hq.1 (Nat.le_refl n) hn
      have hmod_iff : (n % (q * q) == 0) = true ↔ q * q ∣ n := by
        rw [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
      constructor
      · intro htrue
        dsimp only at htrue
        split at htrue
        · rename_i hqmod
          have hqq : q * q ∣ n := hmod_iff.mp hqmod
          have hm_pow := (ih m hm_pos (by omega)).mp htrue
          intro p hp hpn
          by_cases hpq : p = q
          · subst hpq; exact hqq
          · have hpm : p ∣ m := dvd_stripFac_of_ne hq hp (fun h => hpq h.symm) n n hpn
            exact Nat.dvd_trans (hm_pow p hp hpm) hm_dvd
        · cases htrue
      · intro hpow
        have hqq : q * q ∣ n := hpow q hq hqd
        have hqmod : (n % (q * q) == 0) = true := hmod_iff.mpr hqq
        dsimp only
        rw [hqmod]; simp only [ite_true]
        apply (ih m hm_pos (by omega)).mpr
        intro p hp hpm
        have hpn : p ∣ n := Nat.dvd_trans hpm hm_dvd
        have hppn : p * p ∣ n := hpow p hp hpn
        have hpq : p ≠ q := fun h => hnd_q (h ▸ hpm)
        have hcop1 : Nat.gcd p q = 1 := by
          rcases hp.2 (Nat.gcd p q) (Nat.gcd_dvd_left p q) with h1 | h2
          · exact h1
          · exfalso
            have hpqd : p ∣ q := by have := Nat.gcd_dvd_right p q; rwa [h2] at this
            rcases hq.2 p hpqd with h1' | h2'
            · have := hp.1; omega
            · exact hpq h2'
        have hcop : Nat.gcd (p * p) q = 1 := gcd_mul_eq_one hcop1 hcop1
        exact dvd_stripFac_of_coprime hq.1 hcop n n hppn

theorem isPowerfulBool_eq_true_iff (n : Nat) :
    isPowerfulBool n = true ↔ IsPowerful n := by
  unfold isPowerfulBool IsPowerful
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · rw [ite_eq_right (fun h => absurd h hn0)]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    rw [isPowerfulAux_eq_true_iff n n hn_pos (Nat.le_refl n)]
    exact ⟨fun h => ⟨hn_pos, h⟩, fun h => h.2⟩

theorem isPowerfulTripleBool_eq_true_iff (x : Nat) :
    isPowerfulTripleBool x = true ↔ IsPowerfulTriple x := by
  unfold isPowerfulTripleBool IsPowerfulTriple
  rw [Bool.and_eq_true, Bool.and_eq_true,
      isPowerfulBool_eq_true_iff, isPowerfulBool_eq_true_iff, isPowerfulBool_eq_true_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

theorem existsTripleBelow_eq_true_iff (B : Nat) :
    existsTripleBelow B = true ↔ ∃ x, x < B ∧ IsPowerfulTriple x := by
  induction B with
  | zero =>
    unfold existsTripleBelow
    constructor
    · intro h; cases h
    · rintro ⟨x, hx, _⟩; omega
  | succ B ih =>
    unfold existsTripleBelow
    rw [Bool.or_eq_true, ih, isPowerfulTripleBool_eq_true_iff]
    constructor
    · rintro (⟨x, hx, ht⟩ | ht)
      · exact ⟨x, by omega, ht⟩
      · exact ⟨B, by omega, ht⟩
    · rintro ⟨x, hx, ht⟩
      by_cases hxb : x < B
      · exact Or.inl ⟨x, hxb, ht⟩
      · have heq : x = B := by omega
        subst heq
        exact Or.inr ht

theorem mem_allTriplesBelow_iff (B x : Nat) :
    x ∈ allTriplesBelow B ↔ x < B ∧ IsPowerfulTriple x := by
  induction B with
  | zero =>
    unfold allTriplesBelow
    constructor
    · intro h; cases h
    · rintro ⟨hx, _⟩; omega
  | succ B ih =>
    unfold allTriplesBelow
    split
    · rename_i hB
      have htB : IsPowerfulTriple B := (isPowerfulTripleBool_eq_true_iff B).mp hB
      constructor
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact ⟨by omega, htB⟩
        · have ⟨hx, ht⟩ := ih.mp htail
          exact ⟨by omega, ht⟩
      · rintro ⟨hx, ht⟩
        by_cases hxb : x < B
        · exact List.mem_cons_of_mem B (ih.mpr ⟨hxb, ht⟩)
        · have heq : x = B := by omega
          subst heq
          exact List.mem_cons_self
    · rename_i hB
      have hntB : ¬ IsPowerfulTriple B := fun ht =>
        hB ((isPowerfulTripleBool_eq_true_iff B).mpr ht)
      rw [ih]
      constructor
      · rintro ⟨hx, ht⟩; exact ⟨by omega, ht⟩
      · rintro ⟨hx, ht⟩
        by_cases hxb : x < B
        · exact ⟨hxb, ht⟩
        · have heq : x = B := by omega
          subst heq
          exact absurd ht hntB

/-! ### 5. OpenAI Effective `abc` Cutoff Bridge (`strict_cutoff (1/3)`) -/

/-- Exact rational-power formulation of `OAI.NumberTheory.ABC.Effective.strict_cutoff (1/3)`:
    every coprime triple `a + b = c` with `c ≥ N` satisfies `c < rad(a * b * c)^(4/3)`,
    equivalently `c^3 < rad(a * b * c)^4`. -/
def OpenAIStrictCutoffThird (N : Nat) : Prop :=
  ∀ a b c : Nat, 0 < a → 0 < b → a + b = c → Nat.gcd a b = 1 → N ≤ c →
    c ^ 3 < rad (a * b * c) ^ 4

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

/-- Core radical bound for `1 + x(x+2) = (x+1)^2`:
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

/-- Strict cutoff bridge: under `OpenAIStrictCutoffThird N`, EVERY consecutive powerful
    triple `(x, x+1, x+2)` satisfies `(x + 1)^2 < N`. -/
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

/-! ### 6. Main Direction A Theorems -/

/-- **Main Theorem A1 (Decidability Equivalence)**:
    under `OpenAIStrictCutoffThird N`, the computable boolean search `existsTripleBelow N`
    decides the existence of three consecutive powerful numbers across all of `ℕ`. -/
theorem p364_decidable_from_openai_cutoff {N : Nat} (habc : OpenAIStrictCutoffThird N) :
    (existsTripleBelow N = true ↔ ∃ x : Nat, IsPowerfulTriple x) := by
  rw [existsTripleBelow_eq_true_iff]
  constructor
  · rintro ⟨x, _, ht⟩; exact ⟨x, ht⟩
  · rintro ⟨x, ht⟩
    have h := p364_strict_cutoff_bound habc ht
    have hle : x + 1 ≤ (x + 1) * (x + 1) := Nat.le_mul_self (x + 1)
    exact ⟨x, by omega, ht⟩

/-- **Main Theorem A2 (Computable `Decidable` Instance)**:
    under `OpenAIStrictCutoffThird N`, `∃ x : Nat, IsPowerfulTriple x` is `Decidable`
    via the computable procedure `existsTripleBelow N`. -/
def p364_decidable_prop_from_openai_cutoff {N : Nat} (habc : OpenAIStrictCutoffThird N) :
    Decidable (∃ x : Nat, IsPowerfulTriple x) :=
  if h : existsTripleBelow N = true then
    isTrue ((p364_decidable_from_openai_cutoff habc).mp h)
  else
    isFalse (fun hex => h ((p364_decidable_from_openai_cutoff habc).mpr hex))

/-- **Main Theorem A3 (Complete Solution List)**:
    under `OpenAIStrictCutoffThird N`, the computable list `allTriplesBelow N`
    contains EVERY consecutive powerful triple in `ℕ` (and nothing else). -/
theorem p364_complete_solution_list_from_openai_cutoff {N : Nat}
    (habc : OpenAIStrictCutoffThird N) :
    ∀ x : Nat, x ∈ allTriplesBelow N ↔ IsPowerfulTriple x := by
  intro x
  rw [mem_allTriplesBelow_iff]
  constructor
  · exact fun h => h.2
  · intro ht
    have h := p364_strict_cutoff_bound habc ht
    have hle : x + 1 ≤ (x + 1) * (x + 1) := Nat.le_mul_self (x + 1)
    exact ⟨by omega, ht⟩

/-- Helper: every number of the form `a^3 * s^2` with `a > 0, s > 0` is powerful. -/
theorem isPowerful_cube_mul_sq {a s : Nat} (ha : 0 < a) (hs : 0 < s) :
    IsPowerful (a ^ 3 * s ^ 2) := by
  have ha3 : 0 < a ^ 3 := by
    have : 1 ≤ a ^ 3 := Nat.one_le_pow 3 a ha
    omega
  have hs2 : 0 < s ^ 2 := by
    have : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hs
    omega
  refine ⟨Nat.mul_pos ha3 hs2, fun p hp hd => ?_⟩
  rcases prime_dvd_mul hp hd with hpa3 | hps2
  · have hpa : p ∣ a := by
      have ha3_eq : a ^ 3 = a * a * a := by simp [Nat.pow_succ]
      rw [ha3_eq] at hpa3
      rcases prime_dvd_mul hp hpa3 with h1 | h2
      · rcases prime_dvd_mul hp h1 with h3 | h4 <;> assumption
      · exact h2
    have hpp_a2 : p * p ∣ a * a := Nat.mul_dvd_mul hpa hpa
    have ha2_a3 : a * a ∣ a ^ 3 := ⟨a, by simp [Nat.pow_succ]⟩
    exact Nat.dvd_trans (Nat.dvd_trans hpp_a2 ha2_a3) (Nat.dvd_mul_right (a ^ 3) (s ^ 2))
  · have hps : p ∣ s := by
      have hs2_eq : s ^ 2 = s * s := by simp [Nat.pow_succ]
      rw [hs2_eq] at hps2
      rcases prime_dvd_mul hp hps2 with h1 | h2 <;> assumption
    have hpp_s2 : p * p ∣ s ^ 2 := by
      have hs2_eq : s ^ 2 = s * s := by simp [Nat.pow_succ]
      rw [hs2_eq]
      exact Nat.mul_dvd_mul hps hps
    exact Nat.dvd_trans hpp_s2 (Nat.dvd_mul_left (s ^ 2) (a ^ 3))

/-- **Main Theorem A4 (Cube-Pair Discriminant & Coordinate Bounds)**:
    for any positive solution to `b^3 * t^2 = a^3 * s^2 + 2` whose midpoint `a^3 * s^2 + 1`
    is powerful, `(a^3 * s^2, a^3 * s^2 + 1, b^3 * t^2)` is automatically a consecutive
    powerful triple, and `OpenAIStrictCutoffThird N` immediately bounds all 6 quantities. -/
theorem p364_cubePair_disc_and_coords_bounded {N a b s t : Nat}
    (habc : OpenAIStrictCutoffThird N)
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht_pos : 0 < t)
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2)
    (hmid : IsPowerful (a ^ 3 * s ^ 2 + 1)) :
    (a ^ 3 * s ^ 2 + 1) ^ 2 < N ∧ a ^ 3 < N ∧ b ^ 3 < N ∧
      (a * b) ^ 3 < N ^ 2 ∧ s ^ 2 < N ∧ t ^ 2 < N := by
  have hx : IsPowerful (a ^ 3 * s ^ 2) := isPowerful_cube_mul_sq ha hs
  have hx2 : IsPowerful (a ^ 3 * s ^ 2 + 2) := by
    rw [← heq]
    exact isPowerful_cube_mul_sq hb ht_pos
  have htriple : IsPowerfulTriple (a ^ 3 * s ^ 2) := ⟨hx, hmid, hx2⟩
  have hbound : (a ^ 3 * s ^ 2 + 1) * (a ^ 3 * s ^ 2 + 1) < N :=
    p364_strict_cutoff_bound habc htriple
  have hsq_eq : (a ^ 3 * s ^ 2 + 1) ^ 2 = (a ^ 3 * s ^ 2 + 1) * (a ^ 3 * s ^ 2 + 1) := by
    simp [Nat.pow_succ]
  have h1 : (a ^ 3 * s ^ 2 + 1) ^ 2 < N := by rw [hsq_eq]; exact hbound
  have ha3_ge1 : 1 ≤ a ^ 3 := Nat.one_le_pow 3 a ha
  have hb3_ge1 : 1 ≤ b ^ 3 := Nat.one_le_pow 3 b hb
  have hs2_ge1 : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hs
  have ht2_ge1 : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t ht_pos
  have hm_ge2 : 2 ≤ a ^ 3 * s ^ 2 + 1 := by
    have : 1 ≤ a ^ 3 * s ^ 2 := Nat.mul_pos ha3_ge1 hs2_ge1
    omega
  have hm_add1_le_sq : a ^ 3 * s ^ 2 + 2 ≤ (a ^ 3 * s ^ 2 + 1) * (a ^ 3 * s ^ 2 + 1) := by
    have h2m : 2 * (a ^ 3 * s ^ 2 + 1) ≤ (a ^ 3 * s ^ 2 + 1) * (a ^ 3 * s ^ 2 + 1) :=
      Nat.mul_le_mul_right (a ^ 3 * s ^ 2 + 1) hm_ge2
    omega
  have ha3_lt : a ^ 3 < N := by
    have hle1 : a ^ 3 ≤ a ^ 3 * s ^ 2 := Nat.le_mul_of_pos_right (a ^ 3) hs2_ge1
    omega
  have hb3_lt : b ^ 3 < N := by
    have hle1 : b ^ 3 ≤ b ^ 3 * t ^ 2 := Nat.le_mul_of_pos_right (b ^ 3) ht2_ge1
    omega
  have hs2_lt : s ^ 2 < N := by
    have hle1 : s ^ 2 ≤ a ^ 3 * s ^ 2 := Nat.le_mul_of_pos_left (s ^ 2) ha3_ge1
    omega
  have ht2_lt : t ^ 2 < N := by
    have hle1 : t ^ 2 ≤ b ^ 3 * t ^ 2 := Nat.le_mul_of_pos_left (t ^ 2) hb3_ge1
    omega
  have hab3_lt : (a * b) ^ 3 < N ^ 2 := by
    have hmul_pow : (a * b) ^ 3 = a ^ 3 * b ^ 3 := Nat.mul_pow a b 3
    have hN2 : N ^ 2 = N * N := by simp [Nat.pow_succ]
    rw [hmul_pow, hN2]
    have hlt1 : a ^ 3 * b ^ 3 < N * b ^ 3 := Nat.mul_lt_mul_of_pos_right ha3_lt hb3_ge1
    have hlt2 : N * b ^ 3 < N * N := Nat.mul_lt_mul_of_pos_left hb3_lt (by omega)
    exact Nat.lt_trans hlt1 hlt2
  exact ⟨h1, ha3_lt, hb3_lt, hab3_lt, hs2_lt, ht2_lt⟩

/-- **Main Theorem A5 (Explicit Instantiation at `oaiThreshold 1 3`)**:
    instantiates decidability, complete enumeration, and cube-pair coordinate bounds
    specifically at `N = oaiThreshold 1 3` (matching `OAI.NumberTheory.ABC.Effective.threshold 1 3`). -/
theorem p364_oai_threshold_instantiation
    (habc : OpenAIStrictCutoffThird (oaiThreshold 1 3)) :
    (existsTripleBelow (oaiThreshold 1 3) = true ↔ ∃ x : Nat, IsPowerfulTriple x) ∧
    (∀ x : Nat, x ∈ allTriplesBelow (oaiThreshold 1 3) ↔ IsPowerfulTriple x) ∧
    (∀ a b s t : Nat, 0 < a → 0 < b → 0 < s → 0 < t →
      b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2 →
      IsPowerful (a ^ 3 * s ^ 2 + 1) →
      (a ^ 3 * s ^ 2 + 1) ^ 2 < oaiThreshold 1 3 ∧
      a ^ 3 < oaiThreshold 1 3 ∧
      b ^ 3 < oaiThreshold 1 3 ∧
      (a * b) ^ 3 < (oaiThreshold 1 3) ^ 2 ∧
      s ^ 2 < oaiThreshold 1 3 ∧
      t ^ 2 < oaiThreshold 1 3) :=
  ⟨p364_decidable_from_openai_cutoff habc,
   p364_complete_solution_list_from_openai_cutoff habc,
   fun _ _ _ _ ha hb hs ht heq hmid =>
     p364_cubePair_disc_and_coords_bounded habc ha hb hs ht heq hmid⟩

/-- Computable `Decidable` instance at `N = oaiThreshold 1 3`. -/
def p364_decidable_prop_at_oai_threshold
    (habc : OpenAIStrictCutoffThird (oaiThreshold 1 3)) :
    Decidable (∃ x : Nat, IsPowerfulTriple x) :=
  p364_decidable_prop_from_openai_cutoff habc

/-! ### 7. Axiom Verification -/

#print axioms isPowerfulBool_eq_true_iff
#print axioms isPowerfulTripleBool_eq_true_iff
#print axioms existsTripleBelow_eq_true_iff
#print axioms mem_allTriplesBelow_iff
#print axioms p364_strict_cutoff_bound
#print axioms p364_decidable_from_openai_cutoff
#print axioms p364_decidable_prop_from_openai_cutoff
#print axioms p364_complete_solution_list_from_openai_cutoff
#print axioms p364_cubePair_disc_and_coords_bounded
#print axioms p364_oai_threshold_instantiation
#print axioms p364_decidable_prop_at_oai_threshold

end P364DecidabilityFromOAI
