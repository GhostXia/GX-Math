/-
  P364EndpointCubePairFromOAI.lean
  --------------------------------
  Zero-dependency pure Lean 4.36.0 conditional proof module for Erdős Problem #364
  (Direction D: Sharpened `CubePairSolution` bounds under OpenAI's
  `OAI.NumberTheory.ABC.Effective` / `OpenAIExplicitABCBound`), exploiting the extra
  cube-kernel discriminant savings factor `1 / (a * b)` that generic powerful triples
  do not possess.

  IMPORTANT STATUS NOTICE:
  This file lives in `erdos-364/if/` because every main theorem below is CONDITIONAL on
  an explicit effective-abc hypothesis matching `OAI.NumberTheory.ABC.Effective.Main`
  (OpenAI, December 2026; unreviewed / external). It does NOT claim an unconditional
  proof of Erdős Problem #364.

  What this module proves (zero Mathlib, zero `Real`, zero `sorry`, zero `native_decide`,
  standard axioms `[propext, Classical.choice, Quot.sound]` only):
  1. Pure-`Nat` radical `rad : Nat → Nat` with `rad_pos`, `rad_dvd_self`,
     `prime_dvd_rad_iff`, `rad_squarefree`, `rad_mul_le`, `rad_sq_eq`, `rad_cube_eq`,
     `rad_cube_mul_sq_le`, and `rad_sq_le_of_powerful`.
  2. `cubePair_rad_sq_mul_disc_lt`:
     Core cube-kernel radical savings lemma for `b^3 * t^2 = a^3 * s^2 + 2` with
     `X := a^3 * s^2 + 1` powerful:
     `(a * b) * rad(1 * (a^3 * s^2 * (b^3 * t^2)) * (X * X))^2 < X^3`.
  3. `p364_cubePair_critical_exponent_disc_bound` (Theorem D1):
     At the critical exponent `δ = 1/3` (`OpenAIExplicitABCBound 1 3 C`), where generic
     powerful triples cancel out completely, `CubePairSolution` still yields an
     unconditional discriminant bound `(a * b)^2 < C`.
  4. `p364_cubePair_sharpened_delta_1_5_bound` (Theorem D2):
     At `δ = 1/5` (`OpenAIExplicitABCBound 1 5 C`), `CubePairSolution` achieves a cubic
     discriminant speedup: `(a * b)^3 * (a^3 * s^2 + 1) < C`.
  5. `p364_cubePair_general_exponent_bound` (Theorem D3):
     For any `1 ≤ q` with `3 * p ≤ q` and `OpenAIExplicitABCBound p q C`:
     `(a * b)^(q + p) * (a^3 * s^2 + 1)^(q - 3 * p) < C^2`.
  6. `endpoint_only_fixed_st_bound` (Theorem D4):
     Endpoint-only bound WITHOUT middle-term powerfulness: for any odd `a, s` with
     `2 + a^3 * s^2 = b^3 * t^2`, under `OpenAIExplicitABCBound 1 4 C` (`δ = 1/4`):
     `(b^3 * t^2)^2 < 32768 * C^3 * (s * t)^5`.
-/

namespace P364EndpointCubePairFromOAI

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

private theorem prime_two : IsPrime 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; rcases hd with ⟨q, hq⟩; omega)
  omega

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

/-! ### 3. Radical Theorems (`rad_pos`, `rad_mul_le`, `rad_sq_eq`, `rad_cube_eq`, `rad_cube_mul_sq_le`, `rad_sq_le_of_powerful`) -/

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

theorem rad_cube_eq {a : Nat} (ha : 0 < a) : rad (a ^ 3) = rad a := by
  have hpos3 : 0 < a ^ 3 := by
    have : 1 ≤ a ^ 3 := Nat.one_le_pow 3 a ha
    omega
  have h1 : rad (a ^ 3) ∣ rad a := by
    apply rad_dvd_of_prime_dvd hpos3 ha
    intro p hp hd
    have hcube : a ^ 3 = a * (a * a) := by simp [Nat.pow_succ]; grind
    rw [hcube] at hd
    rcases prime_dvd_mul hp hd with h | h
    · exact h
    · rcases prime_dvd_mul hp h with h' | h' <;> exact h'
  have h2 : rad a ∣ rad (a ^ 3) := by
    apply rad_dvd_of_prime_dvd ha hpos3
    intro p _ hd
    have hcube : a ^ 3 = a * (a * a) := by simp [Nat.pow_succ]; grind
    rw [hcube]
    exact Nat.dvd_trans hd (Nat.dvd_mul_right a (a * a))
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

/-- Key cube-kernel radical helper: `rad (a^3 * s^2) ≤ a * s`. -/
theorem rad_cube_mul_sq_le {a s : Nat} (ha : 0 < a) (hs : 0 < s) :
    rad (a ^ 3 * s ^ 2) ≤ a * s := by
  have ha3 : 0 < a ^ 3 := by
    have : 1 ≤ a ^ 3 := Nat.one_le_pow 3 a ha
    omega
  have hs2 : 0 < s ^ 2 := by
    have : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hs
    omega
  have h1 : rad (a ^ 3 * s ^ 2) ≤ rad (a ^ 3) * rad (s ^ 2) := rad_mul_le ha3 hs2
  have hrad_s2 : rad (s ^ 2) = rad s := by
    have hs_sq : s ^ 2 = s * s := by simp [Nat.pow_succ]
    rw [hs_sq]
    exact rad_sq_eq hs
  rw [rad_cube_eq ha, hrad_s2] at h1
  have hra : rad a ≤ a := Nat.le_of_dvd ha (rad_dvd_self ha)
  have hrs : rad s ≤ s := Nat.le_of_dvd hs (rad_dvd_self hs)
  exact Nat.le_trans h1 (Nat.mul_le_mul hra hrs)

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

/-- Exact rational-power formulation of `OAI.NumberTheory.ABC.Effective.explicit_abc_bound (p/q)`:
    every coprime triple `a + b = c` satisfies `c ≤ C^(1/q) * rad(a * b * c)^(1 + p/q)`,
    equivalently `c^q ≤ C * rad(a * b * c)^(q + p)`. -/
def OpenAIExplicitABCBound (p q C : Nat) : Prop :=
  ∀ a b c : Nat, 0 < a → 0 < b → a + b = c → Nat.gcd a b = 1 →
    c ^ q ≤ C * rad (a * b * c) ^ (q + p)

/-! ### 5. Power Monotonicity & Cube-Kernel Radical Savings -/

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

/-- Core Cube-Kernel Radical Savings Lemma:
    for `b^3 * t^2 = a^3 * s^2 + 2` with `X := a^3 * s^2 + 1` powerful, the extra
    cube-kernel discriminant factor `a * b` enters directly on the left:
    `(a * b) * rad(1 * ((a^3 * s^2) * (b^3 * t^2)) * (X * X))^2 < X^3`. -/
theorem cubePair_rad_sq_mul_disc_lt {a b s t : Nat}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : 0 < t)
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2)
    (hmid : IsPowerful (a ^ 3 * s ^ 2 + 1)) :
    (a * b) *
      rad (1 * ((a ^ 3 * s ^ 2) * (b ^ 3 * t ^ 2)) *
        ((a ^ 3 * s ^ 2 + 1) * (a ^ 3 * s ^ 2 + 1))) ^ 2 <
      (a ^ 3 * s ^ 2 + 1) ^ 3 := by
  let A := a ^ 3 * s ^ 2
  let B := b ^ 3 * t ^ 2
  let X := A + 1
  have hA_pos : 0 < A := Nat.mul_pos (by have := Nat.one_le_pow 3 a ha; omega)
    (by have := Nat.one_le_pow 2 s hs; omega)
  have hB_pos : 0 < B := Nat.mul_pos (by have := Nat.one_le_pow 3 b hb; omega)
    (by have := Nat.one_le_pow 2 t ht; omega)
  have hX_pos : 0 < X := hmid.1
  have hrad_le1 : rad (1 * (A * B) * (X * X)) ≤ rad (A * B) * rad (X * X) := by
    rw [Nat.one_mul]
    exact rad_mul_le (Nat.mul_pos hA_pos hB_pos) (Nat.mul_pos hX_pos hX_pos)
  rw [rad_sq_eq hX_pos] at hrad_le1
  have hrad_le2 : rad (A * B) ≤ rad A * rad B := rad_mul_le hA_pos hB_pos
  have hrad_AB : rad A * rad B ≤ (a * s) * (b * t) :=
    Nat.mul_le_mul (rad_cube_mul_sq_le ha hs) (rad_cube_mul_sq_le hb ht)
  have hrad_le : rad (1 * (A * B) * (X * X)) ≤ ((a * s) * (b * t)) * rad X :=
    Nat.le_trans hrad_le1 (Nat.mul_le_mul_right _ (Nat.le_trans hrad_le2 hrad_AB))
  have hsq_le : (a * b) * rad (1 * (A * B) * (X * X)) ^ 2 ≤
      A * B * (rad X * rad X) := by
    have hmul_sq : rad (1 * (A * B) * (X * X)) ^ 2 ≤
        (((a * s) * (b * t)) * rad X) * (((a * s) * (b * t)) * rad X) := by
      have hpow : rad (1 * (A * B) * (X * X)) ^ 2 =
          rad (1 * (A * B) * (X * X)) * rad (1 * (A * B) * (X * X)) := by
        simp [Nat.pow_succ]
      rw [hpow]
      exact Nat.mul_le_mul hrad_le hrad_le
    have h1 := Nat.mul_le_mul_left (a * b) hmul_sq
    have hident : (a * b) * ((((a * s) * (b * t)) * rad X) * (((a * s) * (b * t)) * rad X)) =
        A * B * (rad X * rad X) := by
      dsimp only [A, B]
      simp [Nat.pow_succ]
      grind
    rw [← hident]
    exact h1
  have hpow_le : A * B * (rad X * rad X) ≤ A * B * X :=
    Nat.mul_le_mul_left (A * B) (rad_sq_le_of_powerful hmid)
  have hAB_lt : A * B < X * X := by
    have hident : A * B + 1 = X * X := by
      dsimp only [X]
      have hB : B = A + 2 := heq
      rw [hB]
      grind
    omega
  have hlt : A * B * X < X ^ 3 := by
    have h1 : A * B * X < (X * X) * X := Nat.mul_lt_mul_of_pos_right hAB_lt hX_pos
    have hcube : X ^ 3 = (X * X) * X := by simp [Nat.pow_succ]
    rw [hcube]
    exact h1
  exact Nat.lt_of_le_of_lt (Nat.le_trans hsq_le hpow_le) hlt

/-! ### 6. Main Direction D Theorems -/

/-- **Theorem D1 (Critical Exponent `δ = 1/3` Discriminant Bound)**:
    at `δ = 1/3` (`OpenAIExplicitABCBound 1 3 C`, i.e. `c^3 ≤ C * rad(abc)^4`), generic
    powerful triples cancel out completely (`X^6 ≤ C * X^6`), but `CubePairSolution`
    still bounds the discriminant `a * b` unconditionally above the interface:
    `(a * b)^2 < C`. -/
theorem p364_cubePair_critical_exponent_disc_bound {C a b s t : Nat}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : 0 < t)
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2)
    (hmid : IsPowerful (a ^ 3 * s ^ 2 + 1))
    (habc : OpenAIExplicitABCBound 1 3 C) :
    (a * b) ^ 2 < C := by
  let A := a ^ 3 * s ^ 2
  let B := b ^ 3 * t ^ 2
  let X := A + 1
  let R := rad (1 * (A * B) * (X * X))
  have hA_pos : 0 < A := Nat.mul_pos (by have := Nat.one_le_pow 3 a ha; omega)
    (by have := Nat.one_le_pow 2 s hs; omega)
  have hB_pos : 0 < B := Nat.mul_pos (by have := Nat.one_le_pow 3 b hb; omega)
    (by have := Nat.one_le_pow 2 t ht; omega)
  have hadd : 1 + A * B = X * X := by
    dsimp only [X]
    have hB : B = A + 2 := heq
    rw [hB]
    grind
  have hcop : Nat.gcd 1 (A * B) = 1 := by simp
  have h1 : (X * X) ^ 3 ≤ C * R ^ 4 :=
    habc 1 (A * B) (X * X) (by decide) (Nat.mul_pos hA_pos hB_pos) hadd hcop
  have hC_pos : 0 < C := by
    by_cases hC0 : C = 0
    · subst hC0
      simp [X] at h1
    · exact Nat.pos_of_ne_zero hC0
  have hL : (X * X) ^ 3 = X ^ 6 := by
    have hsq : X * X = X ^ 2 := by simp [Nat.pow_succ]
    rw [hsq, ← Nat.pow_mul]
  have hR4 : R ^ 4 = (R ^ 2) ^ 2 := by rw [← Nat.pow_mul]
  rw [hL, hR4] at h1
  have hmul : (a * b) ^ 2 * X ^ 6 ≤ C * ((a * b) * R ^ 2) ^ 2 := by
    have h2 := Nat.mul_le_mul_left ((a * b) ^ 2) h1
    have hident : (a * b) ^ 2 * (C * (R ^ 2) ^ 2) = C * ((a * b) * R ^ 2) ^ 2 := by
      rw [Nat.mul_pow]
      grind
    rw [← hident]
    exact h2
  have hsave : (a * b) * R ^ 2 < X ^ 3 :=
    cubePair_rad_sq_mul_disc_lt ha hb hs ht heq hmid
  have hsave2 : ((a * b) * R ^ 2) ^ 2 < X ^ 6 := by
    have hlt := nat_pow_lt_pow_left hsave 2 (by decide)
    have hpow : (X ^ 3) ^ 2 = X ^ 6 := by rw [← Nat.pow_mul]
    rw [hpow] at hlt
    exact hlt
  have hstrict : (a * b) ^ 2 * X ^ 6 < C * X ^ 6 :=
    Nat.lt_of_le_of_lt hmul (Nat.mul_lt_mul_of_pos_left hsave2 hC_pos)
  exact Nat.lt_of_mul_lt_mul_right hstrict

/-- **Theorem D2 (Sharpened `δ = 1/5` Bound with Cubic Discriminant Speedup)**:
    under `OpenAIExplicitABCBound 1 5 C` (`c^5 ≤ C * rad(abc)^6`), generic powerful
    triples only give `X < C`, whereas `CubePairSolution` gives
    `(a * b)^3 * (a^3 * s^2 + 1) < C`. -/
theorem p364_cubePair_sharpened_delta_1_5_bound {C a b s t : Nat}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : 0 < t)
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2)
    (hmid : IsPowerful (a ^ 3 * s ^ 2 + 1))
    (habc : OpenAIExplicitABCBound 1 5 C) :
    (a * b) ^ 3 * (a ^ 3 * s ^ 2 + 1) < C := by
  let A := a ^ 3 * s ^ 2
  let B := b ^ 3 * t ^ 2
  let X := A + 1
  let R := rad (1 * (A * B) * (X * X))
  have hA_pos : 0 < A := Nat.mul_pos (by have := Nat.one_le_pow 3 a ha; omega)
    (by have := Nat.one_le_pow 2 s hs; omega)
  have hB_pos : 0 < B := Nat.mul_pos (by have := Nat.one_le_pow 3 b hb; omega)
    (by have := Nat.one_le_pow 2 t ht; omega)
  have hadd : 1 + A * B = X * X := by
    dsimp only [X]
    have hB : B = A + 2 := heq
    rw [hB]
    grind
  have hcop : Nat.gcd 1 (A * B) = 1 := by simp
  have h1 : (X * X) ^ 5 ≤ C * R ^ 6 :=
    habc 1 (A * B) (X * X) (by decide) (Nat.mul_pos hA_pos hB_pos) hadd hcop
  have hC_pos : 0 < C := by
    by_cases hC0 : C = 0
    · subst hC0
      simp [X] at h1
    · exact Nat.pos_of_ne_zero hC0
  have hL : (X * X) ^ 5 = X ^ 10 := by
    have hsq : X * X = X ^ 2 := by simp [Nat.pow_succ]
    rw [hsq, ← Nat.pow_mul]
  have hR6 : R ^ 6 = (R ^ 2) ^ 3 := by rw [← Nat.pow_mul]
  rw [hL, hR6] at h1
  have hmul : (a * b) ^ 3 * X ^ 10 ≤ C * ((a * b) * R ^ 2) ^ 3 := by
    have h2 := Nat.mul_le_mul_left ((a * b) ^ 3) h1
    have hident : (a * b) ^ 3 * (C * (R ^ 2) ^ 3) = C * ((a * b) * R ^ 2) ^ 3 := by
      rw [Nat.mul_pow]
      grind
    rw [← hident]
    exact h2
  have hsave : (a * b) * R ^ 2 < X ^ 3 :=
    cubePair_rad_sq_mul_disc_lt ha hb hs ht heq hmid
  have hsave3 : ((a * b) * R ^ 2) ^ 3 < X ^ 9 := by
    have hlt := nat_pow_lt_pow_left hsave 3 (by decide)
    have hpow : (X ^ 3) ^ 3 = X ^ 9 := by rw [← Nat.pow_mul]
    rw [hpow] at hlt
    exact hlt
  have hstrict : (a * b) ^ 3 * X ^ 10 < C * X ^ 9 :=
    Nat.lt_of_le_of_lt hmul (Nat.mul_lt_mul_of_pos_left hsave3 hC_pos)
  have hsplit : (a * b) ^ 3 * X ^ 10 = ((a * b) ^ 3 * X) * X ^ 9 := by
    have hX10 : X ^ 10 = X * X ^ 9 := by rw [Nat.mul_comm]; rfl
    rw [hX10, Nat.mul_assoc]
  rw [hsplit] at hstrict
  exact Nat.lt_of_mul_lt_mul_right hstrict

/-- **Theorem D3 (General Exponent Cube-Pair Bound)**:
    for any `p, q, C` with `1 ≤ q`, `3 * p ≤ q`, and `OpenAIExplicitABCBound p q C`:
    `(a * b)^(q + p) * (a^3 * s^2 + 1)^(q - 3 * p) < C^2`. -/
theorem p364_cubePair_general_exponent_bound {p q C a b s t : Nat}
    (hq : 1 ≤ q) (hpq : 3 * p ≤ q)
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : 0 < t)
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2)
    (hmid : IsPowerful (a ^ 3 * s ^ 2 + 1))
    (habc : OpenAIExplicitABCBound p q C) :
    (a * b) ^ (q + p) * (a ^ 3 * s ^ 2 + 1) ^ (q - 3 * p) < C ^ 2 := by
  let A := a ^ 3 * s ^ 2
  let B := b ^ 3 * t ^ 2
  let X := A + 1
  let R := rad (1 * (A * B) * (X * X))
  have hA_pos : 0 < A := Nat.mul_pos (by have := Nat.one_le_pow 3 a ha; omega)
    (by have := Nat.one_le_pow 2 s hs; omega)
  have hB_pos : 0 < B := Nat.mul_pos (by have := Nat.one_le_pow 3 b hb; omega)
    (by have := Nat.one_le_pow 2 t ht; omega)
  have hadd : 1 + A * B = X * X := by
    dsimp only [X]
    have hB : B = A + 2 := heq
    rw [hB]
    grind
  have hcop : Nat.gcd 1 (A * B) = 1 := by simp
  have h1 : (X * X) ^ q ≤ C * R ^ (q + p) :=
    habc 1 (A * B) (X * X) (by decide) (Nat.mul_pos hA_pos hB_pos) hadd hcop
  have hC2_pos : 0 < C ^ 2 := by
    by_cases hC0 : C = 0
    · subst hC0
      have h0 : 0 * R ^ (q + p) = 0 := Nat.zero_mul _
      rw [h0] at h1
      have : 1 ≤ (X * X) ^ q := Nat.one_le_pow q _ (Nat.mul_pos hmid.1 hmid.1)
      omega
    · have hC1 : 1 ≤ C := by omega
      have : 1 ≤ C ^ 2 := Nat.one_le_pow 2 C hC1
      omega
  have h2 : ((X * X) ^ q) ^ 2 ≤ (C * R ^ (q + p)) ^ 2 := nat_pow_le_pow_left h1 2
  have hL : ((X * X) ^ q) ^ 2 = X ^ (4 * q) := by
    have hsq : X * X = X ^ 2 := by simp [Nat.pow_succ]
    rw [hsq, ← Nat.pow_mul, ← Nat.pow_mul]
    congr 1; omega
  have hR_eq : (C * R ^ (q + p)) ^ 2 = C ^ 2 * (R ^ 2) ^ (q + p) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (q + p) 2]
  rw [hL, hR_eq] at h2
  have hmul : (a * b) ^ (q + p) * X ^ (4 * q) ≤ C ^ 2 * ((a * b) * R ^ 2) ^ (q + p) := by
    have h3 := Nat.mul_le_mul_left ((a * b) ^ (q + p)) h2
    have hident : (a * b) ^ (q + p) * (C ^ 2 * (R ^ 2) ^ (q + p)) =
        C ^ 2 * ((a * b) * R ^ 2) ^ (q + p) := by
      rw [Nat.mul_left_comm, ← Nat.mul_pow]
    rw [← hident]
    exact h3
  have hsave : (a * b) * R ^ 2 < X ^ 3 :=
    cubePair_rad_sq_mul_disc_lt ha hb hs ht heq hmid
  have hsave_pow : ((a * b) * R ^ 2) ^ (q + p) < X ^ (3 * (q + p)) := by
    have hlt := nat_pow_lt_pow_left hsave (q + p) (by omega)
    have hpow : (X ^ 3) ^ (q + p) = X ^ (3 * (q + p)) := (Nat.pow_mul _ _ _).symm
    rw [hpow] at hlt
    exact hlt
  have hstrict : (a * b) ^ (q + p) * X ^ (4 * q) < C ^ 2 * X ^ (3 * (q + p)) :=
    Nat.lt_of_le_of_lt hmul (Nat.mul_lt_mul_of_pos_left hsave_pow hC2_pos)
  have hsplit : (a * b) ^ (q + p) * X ^ (4 * q) =
      ((a * b) ^ (q + p) * X ^ (q - 3 * p)) * X ^ (3 * (q + p)) := by
    have hexp : X ^ (4 * q) = X ^ (q - 3 * p) * X ^ (3 * (q + p)) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hexp, Nat.mul_assoc]
  rw [hsplit] at hstrict
  exact Nat.lt_of_mul_lt_mul_right hstrict

/-- **Theorem D4 (Endpoint-Only Bound without Middle-Term Powerfulness)**:
    for ANY odd `a, s` (`¬ (2 ∣ a)`, `¬ (2 ∣ s)`) and `b, t` satisfying
    `2 + a^3 * s^2 = b^3 * t^2` (even WITHOUT `a^3 * s^2 + 1` being powerful),
    under `OpenAIExplicitABCBound 1 4 C` (`δ = 1/4`, `c^4 ≤ C * rad(abc)^5`):
    `(b^3 * t^2)^2 < 32768 * C^3 * (s * t)^5`. -/
theorem endpoint_only_fixed_st_bound {C a b s t : Nat}
    (hodd_a : ¬ (2 ∣ a)) (hodd_s : ¬ (2 ∣ s))
    (heq : 2 + a ^ 3 * s ^ 2 = b ^ 3 * t ^ 2)
    (habc : OpenAIExplicitABCBound 1 4 C) :
    (b ^ 3 * t ^ 2) ^ 2 < 32768 * C ^ 3 * (s * t) ^ 5 := by
  have ha : 0 < a := Nat.pos_of_ne_zero (fun h => by subst h; exact hodd_a (Nat.dvd_zero 2))
  have hs : 0 < s := Nat.pos_of_ne_zero (fun h => by subst h; exact hodd_s (Nat.dvd_zero 2))
  have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by subst h; simp at heq)
  have ht : 0 < t := Nat.pos_of_ne_zero (fun h => by subst h; simp at heq)
  let A := a ^ 3 * s ^ 2
  let B := b ^ 3 * t ^ 2
  let R := rad (2 * A * B)
  have hA_pos : 0 < A := Nat.mul_pos (by have := Nat.one_le_pow 3 a ha; omega)
    (by have := Nat.one_le_pow 2 s hs; omega)
  have hB_pos : 0 < B := Nat.mul_pos (by have := Nat.one_le_pow 3 b hb; omega)
    (by have := Nat.one_le_pow 2 t ht; omega)
  -- Coprimality: gcd(2, a^3 * s^2) = 1 since 2 ∤ a and 2 ∤ s
  have hcop_2a : Nat.gcd a 2 = 1 := by
    rw [Nat.gcd_comm]; exact coprime_of_not_dvd prime_two hodd_a
  have hcop_2s : Nat.gcd s 2 = 1 := by
    rw [Nat.gcd_comm]; exact coprime_of_not_dvd prime_two hodd_s
  have hcop_a3 : Nat.gcd (a ^ 3) 2 = 1 := by
    have hcube : a ^ 3 = a * (a * a) := by simp [Nat.pow_succ]; grind
    rw [hcube]
    exact gcd_mul_eq_one hcop_2a (gcd_mul_eq_one hcop_2a hcop_2a)
  have hcop_s2 : Nat.gcd (s ^ 2) 2 = 1 := by
    have hsq : s ^ 2 = s * s := by simp [Nat.pow_succ]
    rw [hsq]
    exact gcd_mul_eq_one hcop_2s hcop_2s
  have hcop : Nat.gcd 2 A = 1 := by
    rw [Nat.gcd_comm]
    exact gcd_mul_eq_one hcop_a3 hcop_s2
  -- Apply OpenAIExplicitABCBound 1 4 C to 2 + A = B
  have h1 : B ^ 4 ≤ C * R ^ 5 :=
    habc 2 A B (by decide) hA_pos heq hcop
  have hC3_pos : 0 < C ^ 3 := by
    by_cases hC0 : C = 0
    · subst hC0
      simp at h1
      have : 1 ≤ B ^ 4 := Nat.one_le_pow 4 B hB_pos
      omega
    · have hC1 : 1 ≤ C := by omega
      have : 1 ≤ C ^ 3 := Nat.one_le_pow 3 C hC1
      omega
  -- Bound R = rad (2 * A * B) ≤ 2 * (a * s) * (b * t)
  have hrad_le1 : R ≤ rad (2 * A) * rad B :=
    rad_mul_le (Nat.mul_pos (by decide) hA_pos) hB_pos
  have hrad_le2 : rad (2 * A) ≤ rad 2 * rad A := rad_mul_le (by decide) hA_pos
  have hrad_2 : rad 2 ≤ 2 := Nat.le_of_dvd (by decide) (rad_dvd_self (by decide))
  have hrad_le : R ≤ 2 * (a * s) * (b * t) := by
    have h2A : rad (2 * A) ≤ 2 * (a * s) :=
      Nat.le_trans hrad_le2 (Nat.mul_le_mul hrad_2 (rad_cube_mul_sq_le ha hs))
    exact Nat.le_trans hrad_le1 (Nat.mul_le_mul h2A (rad_cube_mul_sq_le hb ht))
  -- Cube the radical bound: R^3 < 8 * B^2 * (s * t)
  have hrad3_lt : R ^ 3 < 8 * B ^ 2 * (s * t) := by
    have hcube_le : R ^ 3 ≤ (2 * (a * s) * (b * t)) ^ 3 := nat_pow_le_pow_left hrad_le 3
    have hident : (2 * (a * s) * (b * t)) ^ 3 = A * (8 * B * (s * t)) := by
      dsimp only [A, B]
      simp [Nat.pow_succ]
      grind
    rw [hident] at hcube_le
    have hAB : A < B := by
      have : 2 + A = B := heq
      omega
    have hfac_pos : 0 < 8 * B * (s * t) :=
      Nat.mul_pos (Nat.mul_pos (by decide) hB_pos) (Nat.mul_pos hs ht)
    have hlt : A * (8 * B * (s * t)) < B * (8 * B * (s * t)) :=
      Nat.mul_lt_mul_of_pos_right hAB hfac_pos
    have hR_ident : B * (8 * B * (s * t)) = 8 * B ^ 2 * (s * t) := by
      simp [Nat.pow_succ]; grind
    rw [hR_ident] at hlt
    exact Nat.lt_of_le_of_lt hcube_le hlt
  -- Cube B^4 ≤ C * R^5 to get B^12 ≤ C^3 * (R^3)^5
  have h2 : (B ^ 4) ^ 3 ≤ (C * R ^ 5) ^ 3 := nat_pow_le_pow_left h1 3
  have hL : (B ^ 4) ^ 3 = B ^ 12 := by rw [← Nat.pow_mul]
  have hR_eq : (C * R ^ 5) ^ 3 = C ^ 3 * (R ^ 3) ^ 5 := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  rw [hL, hR_eq] at h2
  have hrad15 : (R ^ 3) ^ 5 < (8 * B ^ 2 * (s * t)) ^ 5 :=
    nat_pow_lt_pow_left hrad3_lt 5 (by decide)
  have hstrict : B ^ 12 < C ^ 3 * (8 * B ^ 2 * (s * t)) ^ 5 :=
    Nat.lt_of_le_of_lt h2 (Nat.mul_lt_mul_of_pos_left hrad15 hC3_pos)
  have hRHS : C ^ 3 * (8 * B ^ 2 * (s * t)) ^ 5 = (32768 * C ^ 3 * (s * t) ^ 5) * B ^ 10 := by
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
    have h8 : (8 : Nat) ^ 5 = 32768 := by decide
    rw [h8]
    grind
  rw [hRHS] at hstrict
  have hsplit : B ^ 12 = B ^ 2 * B ^ 10 := by rw [← Nat.pow_add]
  rw [hsplit] at hstrict
  exact Nat.lt_of_mul_lt_mul_right hstrict

#print axioms rad_cube_mul_sq_le
#print axioms cubePair_rad_sq_mul_disc_lt
#print axioms p364_cubePair_critical_exponent_disc_bound
#print axioms p364_cubePair_sharpened_delta_1_5_bound
#print axioms p364_cubePair_general_exponent_bound
#print axioms endpoint_only_fixed_st_bound

end P364EndpointCubePairFromOAI
