/-
  P364SieveClosureBridge.lean
  ---------------------------
  Zero-dependency pure Lean 4.36.0 conditional proof module for Erdos Problem #364
  (Direction H: `OAI` critical discriminant bound + unconditional sieve coverage =>
  closed-loop exclusion template).

  STATUS NOTICE:
  This file lives in `erdos-364/if/`. Its top-level theorems are CONDITIONAL on:
    * `OpenAIExplicitABCBound 1 3 C` (external effective-abc hypothesis matching
      `OAI.NumberTheory.ABC.Effective.Main`, OpenAI, December 2026; unreviewed);
    * `SieveCoverage C`, the arithmetic coverage hypothesis that every powerful-middle
      CubePair data below the direction-D discriminant bound `(a * b)^2 < C` is killed
      by one of the three unconditional Entry 030 / 041 / 040 sieves;
    * `Entry040NoMordell`, the unconditional Mordell no-solution theorem of Entry 040,
      restated here as a hypothesis because this zero-dependency module cannot load
      `lean/pure/MordellB1S1Complete.lean`;
    * and, for the triple-level corollary only, `h013`, the forward reduction of Entry 013
      (`triple_iff_cubePairMiddle`, which lives in the upstream Lake project
      `lean/pell-descent/PellDescent.lean`).
  It does NOT claim an unconditional proof of Erdos Problem #364.

  What this module actually checks inside its own kernel:
  1. The FULL body of `erdos-364/if/P364EndpointCubePairFromOAI.lean` (Direction D),
     minus `#print` commands, re-scoped under `P364SieveClosureBridge`: definitions
     `IsPrime`, `IsPowerful`, `rad`, `OpenAIExplicitABCBound`, and the proven theorem
     `p364_cubePair_critical_exponent_disc_bound` (`(a * b)^2 < C` at delta = 1/3).
  2. The FULL body of `erdos-364/lean/pure/UnifiedGenusSieve.lean` (Entry 030), minus
     `#print` commands, re-scoped: the certified 93-pair list `killedPairsLe1000`, its
     `rfl` check, and `certified_93_genus_eliminations`.
  3. The FULL body of `erdos-364/lean/pure/SmallKernelLocalSieve.lean` (Entry 041), minus
     `#print` commands, re-scoped: the certified 338-pair list `killedKernelsLe30`, its
     `rfl` check, and `small_kernel_batch_338`.
  Thus the finite certificate data and the soundness proofs of Entries 030 and 041,
  and the direction-D critical bound, are all genuinely proved in this file.

  What is only an explicit interface hypothesis:
  - `OpenAIExplicitABCBound 1 3 C`: the external OAI hypothesis (never proved here).
  - `SieveCoverage C`: the still-open arithmetic statement that the three unconditional
    sieves cover all powerful-middle CubePair data with `(a * b)^2 < C`.
  - `Entry040NoMordell`: already proved unconditionally in Entry 040, but not re-proved
    in this file.
  - `h013` (triple corollary only): already proved in the upstream Lake project of Entry 013.

  Main theorems (all over standard axioms [propext, Classical.choice, Quot.sound]):
  - `no_powerfulMiddle_cubePair_below_coverage` (unconditional below `C`, no OAI hypothesis)
  - `no_powerfulMiddle_cubePair_of_coverage`
  - `no_powerfulMiddle_cubePairSolution_of_coverage`
  - `no_powerful_triple_of_coverage`
-/

set_option maxRecDepth 200000

namespace P364SieveClosureBridge

/-! ============================================================================
    SECTION A. Direction D (copied verbatim from `if/P364EndpointCubePairFromOAI.lean`)
    ============================================================================ -/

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


end P364EndpointCubePairFromOAI

/-! ============================================================================
    SECTION B. Entry 030 certificate (copied verbatim from `lean/pure/UnifiedGenusSieve.lean`)
    ============================================================================ -/

namespace UnifiedGenusSieve

/-! ### 1. Mod-8 Endpoint Obstruction (`a, b` odd and `b ≡ a + 2 mod 8`) -/

theorem cubePair_mod8_obstruction {a b s t : Nat}
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2) :
    a % 2 = 1 ∧ b % 2 = 1 ∧ b % 8 = (a + 2) % 8 := by
  -- Helper: x^2 % 8 ∈ {0, 1, 4} and x^3 % 8
  have hsq8 : ∀ x : Nat, (x % 2 = 0 → x ^ 2 % 4 = 0) ∧ (x % 2 = 1 → x ^ 2 % 8 = 1) := by
    intro x
    constructor
    · intro h0
      have hx : x = 2 * (x / 2) := by omega
      have : x ^ 2 = 4 * ((x / 2) * (x / 2)) := by
        rw [hx]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
      rw [this, Nat.mul_mod_right]
    · intro h1
      have hmod : x ^ 2 % 8 = ((x % 8) ^ 2) % 8 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; rw [Nat.mul_mod]
      rw [hmod]
      have hc : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
      rcases hc with h | h | h | h <;> rw [h] <;> decide
  have hcube_even : ∀ x : Nat, x % 2 = 0 → x ^ 3 % 8 = 0 := by
    intro x h0
    have hx : x = 2 * (x / 2) := by omega
    have : x ^ 3 = 8 * ((x / 2) * (x / 2) * (x / 2)) := by
      rw [hx]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
    rw [this, Nat.mul_mod_right]
  have hcube_odd : ∀ x : Nat, x % 2 = 1 → x ^ 3 % 8 = x % 8 := by
    intro x h1
    have hmod : x ^ 3 % 8 = ((x % 8) ^ 3) % 8 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [Nat.mul_mod, Nat.mul_mod x x, Nat.mul_mod ((x % 8 * (x % 8)) % 8), Nat.mod_mod, ← Nat.mul_mod]
    rw [hmod]
    have hc : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    rcases hc with h | h | h | h <;> rw [h] <;> decide
  -- Rule out any of a, b, s, t being even via mod 4
  have h4_eq : (b ^ 3 * t ^ 2) % 4 = (a ^ 3 * s ^ 2 + 2) % 4 := congrArg (· % 4) heq
  have ha_odd : a % 2 = 1 := by
    by_cases h0 : a % 2 = 0
    · exfalso
      have ha4_0 : a ^ 3 % 4 = 0 := by have := hcube_even a h0; omega
      have ha4 : (a ^ 3 * s ^ 2) % 4 = 0 := by rw [Nat.mul_mod, ha4_0]; simp
      have hrhs : (a ^ 3 * s ^ 2 + 2) % 4 = 2 := by rw [Nat.add_mod, ha4]
      rw [hrhs] at h4_eq
      by_cases hb0 : b % 2 = 0
      · have hb4_0 : b ^ 3 % 4 = 0 := by have := hcube_even b hb0; omega
        rw [Nat.mul_mod, hb4_0] at h4_eq; simp at h4_eq
      · by_cases ht0 : t % 2 = 0
        · have ht4_0 : t ^ 2 % 4 = 0 := (hsq8 t).1 ht0
          rw [Nat.mul_mod, ht4_0] at h4_eq; simp at h4_eq
        · have hbc := hcube_odd b (by omega); have hts := (hsq8 t).2 (by omega)
          have h8 : (b ^ 3 * t ^ 2) % 8 = b % 8 := by rw [Nat.mul_mod, hbc, hts, Nat.mul_one, Nat.mod_mod]
          omega
    · omega
  have hb_odd : b % 2 = 1 := by
    by_cases h0 : b % 2 = 0
    · exfalso
      have hb4_0 : b ^ 3 % 4 = 0 := by have := hcube_even b h0; omega
      have hlhs : (b ^ 3 * t ^ 2) % 4 = 0 := by rw [Nat.mul_mod, hb4_0]; simp
      rw [hlhs] at h4_eq
      by_cases hs0 : s % 2 = 0
      · have := (hsq8 s).1 hs0
        have : (a ^ 3 * s ^ 2) % 4 = 0 := by rw [Nat.mul_mod, this]; simp
        rw [Nat.add_mod, this] at h4_eq; omega
      · have hs1 : s % 2 = 1 := by omega
        have hac := hcube_odd a ha_odd
        have hss := (hsq8 s).2 hs1
        have hmod4 : (a ^ 3 * s ^ 2) % 4 = a % 4 := by
          have : (a ^ 3 * s ^ 2) % 8 = a % 8 := by rw [Nat.mul_mod, hac, hss, Nat.mul_one, Nat.mod_mod]
          omega
        rw [Nat.add_mod, hmod4] at h4_eq; omega
    · omega
  have hs_odd : s % 2 = 1 := by
    by_cases h0 : s % 2 = 0
    · exfalso
      have hss := (hsq8 s).1 h0
      have hrhs : (a ^ 3 * s ^ 2 + 2) % 4 = 2 := by rw [Nat.add_mod, Nat.mul_mod, hss]; simp
      rw [hrhs] at h4_eq
      by_cases ht0 : t % 2 = 0
      · have := (hsq8 t).1 ht0; rw [Nat.mul_mod, this] at h4_eq; simp at h4_eq
      · have hbc := hcube_odd b hb_odd; have hts := (hsq8 t).2 (by omega)
        have : (b ^ 3 * t ^ 2) % 8 = b % 8 := by rw [Nat.mul_mod, hbc, hts, Nat.mul_one, Nat.mod_mod]
        omega
    · omega
  have ht_odd : t % 2 = 1 := by
    by_cases h0 : t % 2 = 0
    · exfalso
      have hts := (hsq8 t).1 h0
      have hlhs : (b ^ 3 * t ^ 2) % 4 = 0 := by rw [Nat.mul_mod, hts]; simp
      rw [hlhs] at h4_eq
      have hac := hcube_odd a ha_odd; have hss := (hsq8 s).2 hs_odd
      have : (a ^ 3 * s ^ 2) % 8 = a % 8 := by rw [Nat.mul_mod, hac, hss, Nat.mul_one, Nat.mod_mod]
      have hmod4 : (a ^ 3 * s ^ 2) % 4 = a % 4 := by omega
      rw [Nat.add_mod, hmod4] at h4_eq; omega
    · omega
  refine ⟨ha_odd, hb_odd, ?_⟩
  have h8 := congrArg (· % 8) heq
  have hlhs8 : (b ^ 3 * t ^ 2) % 8 = b % 8 := by
    rw [Nat.mul_mod, hcube_odd b hb_odd, (hsq8 t).2 ht_odd, Nat.mul_one, Nat.mod_mod]
  have hrhs8 : (a ^ 3 * s ^ 2 + 2) % 8 = (a + 2) % 8 := by
    have : (a ^ 3 * s ^ 2) % 8 = a % 8 := by
      rw [Nat.mul_mod, hcube_odd a ha_odd, (hsq8 s).2 hs_odd, Nat.mul_one, Nat.mod_mod]
    rw [Nat.add_mod, this, ← Nat.add_mod]
  rw [hlhs8, hrhs8] at h8
  exact h8

/-! ### 2. Self-Contained Primality, Fermat's Little Theorem, and Euler-Legendre Obstructions -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem dvd_mul_of_coprime_aux {a b c : Nat} (hcop : Nat.gcd a b = 1) (h : a ∣ b * c) : a ∣ c := by
  have hg : Nat.gcd (a * c) (b * c) = Nat.gcd a b * c := Nat.gcd_mul_right a c b
  rw [hcop, Nat.one_mul] at hg
  have h1 : a ∣ a * c := Nat.dvd_mul_right a c
  have h2 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd h1 h
  rwa [hg] at h2

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | hp_eq
    · exact dvd_mul_of_coprime_aux h1 h
    · exfalso; exact ha (by rw [← hp_eq]; exact Nat.gcd_dvd_right p a)

theorem prime_coprime_of_lt {p a : Nat} (hp : IsPrime p) (ha0 : 0 < a) (hap : a < p) :
    Nat.gcd p a = 1 := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | hp_eq
  · exact h1
  · exfalso; have hpa : p ∣ a := by rw [← hp_eq]; exact Nat.gcd_dvd_right p a
    have := Nat.le_of_dvd ha0 hpa; omega

def prod1 (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prod1 f k * f (k + 1)

theorem prod1_mod_congr (p : Nat) (f g : Nat → Nat) :
    ∀ k : Nat, (∀ i, 1 ≤ i → i ≤ k → f i % p = g i % p) →
      prod1 f k % p = prod1 g k % p
  | 0, _ => rfl
  | k + 1, h => by
    simp only [prod1]
    rw [Nat.mul_mod, prod1_mod_congr p f g k (fun i hi1 hik => h i hi1 (by omega)),
        h (k + 1) (by omega) (Nat.le_refl _), ← Nat.mul_mod]

theorem prod1_mul_const (a : Nat) :
    ∀ k : Nat, prod1 (fun i => a * i) k = a ^ k * prod1 id k
  | 0 => by simp [prod1]
  | k + 1 => by
    simp only [prod1, id]
    rw [prod1_mul_const a k, Nat.pow_succ]
    rw [Nat.mul_assoc (a ^ k) (prod1 id k) (a * (k + 1)),
        Nat.mul_left_comm (prod1 id k) a (k + 1), ← Nat.mul_assoc (a ^ k) a]

theorem prod1_id_coprime {p : Nat} (hp : IsPrime p) :
    ∀ k : Nat, k < p → Nat.gcd p (prod1 id k) = 1
  | 0, _ => by simp [prod1]
  | k + 1, hk => by
    simp only [prod1, id]
    have ih := prod1_id_coprime hp k (by omega)
    have hcop_k1 := prime_coprime_of_lt hp (Nat.succ_pos k) hk
    rcases hp.2 _ (Nat.gcd_dvd_left p (prod1 id k * (k + 1))) with h1 | hp_eq
    · exact h1
    · exfalso
      rcases prime_dvd_mul hp (by rw [← hp_eq]; exact Nat.gcd_dvd_right _ _) with hA | hB
      · have : p ∣ Nat.gcd p (prod1 id k) := Nat.dvd_gcd (Nat.dvd_refl p) hA
        rw [ih] at this; have := Nat.le_of_dvd (by omega) this; have := hp.1; omega
      · have : p ∣ Nat.gcd p (k + 1) := Nat.dvd_gcd (Nat.dvd_refl p) hB
        rw [hcop_k1] at this; have := Nat.le_of_dvd (by omega) this; have := hp.1; omega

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
    · have hmem : x ∈ ys := by cases h with | head => exact absurd rfl hxy | tail _ hm => exact hm
      have hne : (y == x) = false := beq_false_of_ne hxy
      simp only [List.erase, hne, listProd]; rw [listProd_erase ys hmem, Nat.mul_left_comm]

theorem length_erase_of_mem {α : Type} [BEq α] [LawfulBEq α] {x : α} :
    ∀ l : List α, x ∈ l → (l.erase x).length + 1 = l.length
  | [], h => by cases h
  | y :: ys, h => by
    by_cases hxy : y = x
    · subst hxy; simp [List.erase]
    · have hmem : x ∈ ys := by cases h with | head => exact absurd rfl hxy | tail _ hm => exact hm
      have hne : (y == x) = false := beq_false_of_ne hxy
      simp only [List.erase, hne, List.length]; have := length_erase_of_mem ys hmem; omega

theorem mem_of_mem_erase {α : Type} [BEq α] [LawfulBEq α] {x y : α} :
    ∀ l : List α, y ∈ l.erase x → y ∈ l
  | [], h => by simp [List.erase] at h
  | z :: zs, h => by
    by_cases hzx : z = x
    · subst hzx; simp [List.erase] at h; exact List.Mem.tail _ h
    · have hne : (z == x) = false := beq_false_of_ne hzx
      simp only [List.erase, hne] at h
      cases h with | head => exact List.Mem.head _ | tail _ hm => exact List.Mem.tail _ (mem_of_mem_erase zs hm)

theorem mem_erase_of_ne {α : Type} [BEq α] [LawfulBEq α] {x y : α} (hne : y ≠ x) :
    ∀ l : List α, y ∈ l → y ∈ l.erase x
  | [], h => by cases h
  | z :: zs, h => by
    by_cases hzx : z = x
    · subst hzx; simp only [List.erase, beq_self_eq_true]
      cases h with | head => exact absurd rfl hne | tail _ hm => exact hm
    · have hzf : (z == x) = false := beq_false_of_ne hzx
      simp only [List.erase, hzf]
      cases h with | head => exact List.Mem.head _ | tail _ hm => exact List.Mem.tail _ (mem_erase_of_ne hne zs hm)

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
    rw [listProd_erase l2 hx2]; simp only [listProd]; congr 1
    apply listProd_eq_of_perm xs (l2.erase x) hnd1 (noDup_erase hnd2)
    · intro y hy
      have hyne : y ≠ x := fun heq => hnx (heq ▸ hy)
      exact mem_erase_of_ne hyne l2 (hsub y (List.Mem.tail _ hy))
    · have hl := length_erase_of_mem l2 hx2; simp only [List.length] at hlen; omega

def range1 : Nat → List Nat
  | 0 => []
  | k + 1 => range1 k ++ [k + 1]

theorem listProd_range1 : ∀ k : Nat, listProd (range1 k) = prod1 id k
  | 0 => rfl
  | k + 1 => by simp only [range1, prod1, id, listProd_append, listProd, Nat.mul_one]; rw [listProd_range1 k]

theorem length_range1 : ∀ k : Nat, (range1 k).length = k
  | 0 => rfl
  | k + 1 => by simp [range1, length_range1 k]

theorem mem_range1_iff {x : Nat} : ∀ k : Nat, x ∈ range1 k ↔ 1 ≤ x ∧ x ≤ k
  | 0 => by simp only [range1, List.not_mem_nil, false_iff]; omega
  | k + 1 => by
    simp only [range1, List.mem_append, List.mem_singleton, mem_range1_iff k]
    constructor
    · rintro (⟨h1, h2⟩ | rfl) <;> omega
    · intro ⟨h1, h2⟩; by_cases h : x = k + 1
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
      · intro hm; rcases List.mem_append.mp hm with h1 | h2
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
    · intro hm; rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hfy⟩
      exact hnx (hinj y x (List.Mem.tail _ hy) (List.Mem.head _) hfy ▸ hy)
    · exact noDup_map_of_inj hnd (fun a b ha hb => hinj a b (List.Mem.tail _ ha) (List.Mem.tail _ hb))

theorem cancel_coprime_mod {p c A B : Nat} (hcop : Nat.gcd p c = 1)
    (h : (A * c) % p = (B * c) % p) : A % p = B % p := by
  have hmod : ((A % p) * c) % p = ((B % p) * c) % p := by
    have hA : ((A % p) * c) % p = (A * c) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hB : ((B % p) * c) % p = (B * c) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hA, hB, h]
  by_cases hle : B % p ≤ A % p
  · have hd : p ∣ ((A % p - B % p) * c) := by
      rw [Nat.sub_mul]
      have hle2 : (B % p) * c ≤ (A % p) * c := Nat.mul_le_mul_right c hle
      have : ((A % p) * c - (B % p) * c) % p = 0 := by
        have h1 := Nat.div_add_mod ((A % p) * c) p; have h2 := Nat.div_add_mod ((B % p) * c) p
        rw [hmod] at h1
        have hdiff : (A % p) * c - (B % p) * c = p * (((A % p) * c) / p - ((B % p) * c) / p) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    have hd2 : p ∣ (A % p - B % p) := by rw [Nat.mul_comm] at hd; exact dvd_mul_of_coprime_aux hcop hd
    by_cases hp0 : p = 0
    · subst hp0; simp at hmod; omega
    · have hlt : A % p - B % p < p := by have := Nat.mod_lt A (Nat.pos_of_ne_zero hp0); omega
      rcases hd2 with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' => have : p * (k' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos k'); omega
  · have hle' : A % p ≤ B % p := by omega
    have hd : p ∣ ((B % p - A % p) * c) := by
      rw [Nat.sub_mul]
      have hle2 : (A % p) * c ≤ (B % p) * c := Nat.mul_le_mul_right c hle'
      have : ((B % p) * c - (A % p) * c) % p = 0 := by
        have h1 := Nat.div_add_mod ((A % p) * c) p; have h2 := Nat.div_add_mod ((B % p) * c) p
        rw [hmod] at h1
        have hdiff : (B % p) * c - (A % p) * c = p * (((B % p) * c) / p - ((A % p) * c) / p) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    have hd2 : p ∣ (B % p - A % p) := by rw [Nat.mul_comm] at hd; exact dvd_mul_of_coprime_aux hcop hd
    by_cases hp0 : p = 0
    · subst hp0; simp at hmod; omega
    · have hlt : B % p - A % p < p := by have := Nat.mod_lt B (Nat.pos_of_ne_zero hp0); omega
      rcases hd2 with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' => have : p * (k' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos k'); omega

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
      intro x y hx hy hfx; rw [mem_range1_iff] at hx hy
      have hmul : (x * a) % p = (y * a) % p := by simp only [f] at hfx; rwa [Nat.mul_comm x a, Nat.mul_comm y a]
      have hxy := cancel_coprime_mod hcop_a hmul
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hxy; exact hxy
    · exact noDup_range1 (p - 1)
    · intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨i, hi, rfl⟩; rw [mem_range1_iff] at hi ⊢
      have hlt : f i < p := Nat.mod_lt _ (by omega)
      have hpos : 0 < f i := by
        by_cases h0 : (a * i) % p = 0
        · exfalso; rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with ha | hi'
          · exact hndvd ha
          · have := Nat.le_of_dvd (by omega) hi'; omega
        · show 0 < (a * i) % p; omega
      omega
    · simp [length_range1]
  rw [listProd_map_range1, listProd_range1] at hperm
  have hcongr : prod1 (fun i => a * i) (p - 1) % p = prod1 f (p - 1) % p :=
    prod1_mod_congr p _ _ (p - 1) (fun i _ _ => by simp [f])
  rw [hperm, prod1_mul_const] at hcongr
  have h1 : (a ^ (p - 1) * prod1 id (p - 1)) % p = (1 * prod1 id (p - 1)) % p := by
    rw [Nat.one_mul]; exact hcongr
  have hres := cancel_coprime_mod (prod1_id_coprime hp (p - 1) (by omega)) h1
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1mod] at hres; exact hres

def gauss2Map (p : Nat) (i : Nat) : Nat :=
  if 2 * i ≤ p / 2 then 2 * i else p - 2 * i

theorem gauss2_perm_prod {p : Nat} (hp2 : 3 ≤ p) (hodd : p % 2 = 1) :
    prod1 (gauss2Map p) ((p - 1) / 2) = prod1 id ((p - 1) / 2) := by
  let h := (p - 1) / 2
  have hh : 2 * h + 1 = p := by omega
  have hperm : listProd ((range1 h).map (gauss2Map p)) = listProd (range1 h) := by
    apply listProd_eq_of_perm
    · apply noDup_map_of_inj (noDup_range1 h)
      intro x y hx hy hxy; rw [mem_range1_iff] at hx hy; unfold gauss2Map at hxy
      split at hxy <;> split at hxy <;> omega
    · exact noDup_range1 h
    · intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨i, hi, rfl⟩
      rw [mem_range1_iff] at hi ⊢; unfold gauss2Map; split <;> omega
    · simp [length_range1]
  rw [listProd_map_range1, listProd_range1] at hperm; exact hperm

def prod1Int (f : Nat → Int) : Nat → Int
  | 0 => 1
  | k + 1 => prod1Int f k * f (k + 1)

theorem prod1Int_ofNat (f : Nat → Nat) :
    ∀ k : Nat, prod1Int (fun i => (f i : Int)) k = (prod1 f k : Int)
  | 0 => rfl
  | k + 1 => by simp only [prod1Int, prod1, Int.natCast_mul]; rw [prod1Int_ofNat f k]

theorem prod1Int_neg_count (p : Nat) :
    ∀ k : Nat, 2 * k ≤ p →
      let c := if k ≤ p / 4 then 0 else k - p / 4
      (p : Int) ∣ (prod1Int (fun i => ((2 * i : Nat) : Int)) k -
                   ((-1 : Int) ^ c) * prod1Int (fun i => (gauss2Map p i : Int)) k) := by
  intro k; induction k with
  | zero => intro _; simp [prod1Int]
  | succ k ih =>
    intro h2k_le; have ih' := ih (by omega); dsimp only at ih' ⊢; simp only [prod1Int]
    by_cases hle : k + 1 ≤ p / 4
    · have hle_k : k ≤ p / 4 := by omega
      simp only [hle, hle_k, ite_true] at ih' ⊢
      have hg : gauss2Map p (k + 1) = 2 * (k + 1) := by unfold gauss2Map; split <;> omega
      rw [hg]; simp only [Int.pow_zero, Int.one_mul] at ih' ⊢
      rcases ih' with ⟨m, hm⟩
      refine ⟨m * ((2 * (k + 1) : Nat) : Int), ?_⟩
      rw [← Int.sub_mul, hm, Int.mul_assoc]
    · have h2k_gt : ¬ (2 * (k + 1) ≤ p / 2) := by omega
      have hg : gauss2Map p (k + 1) = p - 2 * (k + 1) := by unfold gauss2Map; simp [h2k_gt]
      have hc_eq : (if k + 1 ≤ p / 4 then 0 else k + 1 - p / 4) =
                   (if k ≤ p / 4 then 0 else k - p / 4) + 1 := by
        by_cases hk : k ≤ p / 4 <;> simp [hle, hk] <;> omega
      rw [hc_eq, hg]
      have hsub_cast : ((p - 2 * (k + 1) : Nat) : Int) = (p : Int) - ((2 * (k + 1) : Nat) : Int) := by omega
      rw [hsub_cast]; rcases ih' with ⟨m, hm⟩
      let c0 := if k ≤ p / 4 then 0 else k - p / 4
      let A := prod1Int (fun i => ((2 * i : Nat) : Int)) k
      let B := prod1Int (fun i => (gauss2Map p i : Int)) k
      let t := ((2 * (k + 1) : Nat) : Int)
      have hpow : (-1 : Int) ^ (c0 + 1) = -((-1 : Int) ^ c0) := by rw [Int.pow_succ]; omega
      refine ⟨m * t + (-1 : Int) ^ c0 * B, ?_⟩
      change A * t - (-1 : Int) ^ (c0 + 1) * (B * ((p : Int) - t)) = (p : Int) * (m * t + (-1 : Int) ^ c0 * B)
      have hm' : A - (-1 : Int) ^ c0 * B = (p : Int) * m := hm
      have hA : A = (p : Int) * m + (-1 : Int) ^ c0 * B := by omega
      rw [hpow, hA]; grind

theorem two_euler_mod_eight {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    ((p % 8 = 1 ∨ p % 8 = 7) → 2 ^ ((p - 1) / 2) % p = 1) ∧
    ((p % 8 = 3 ∨ p % 8 = 5) → 2 ^ ((p - 1) / 2) % p = p - 1) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  let h := (p - 1) / 2
  have hgauss := prod1Int_neg_count p h (by omega)
  dsimp only at hgauss
  rw [prod1Int_ofNat (fun i => 2 * i) h, prod1Int_ofNat (gauss2Map p) h] at hgauss
  rw [prod1_mul_const 2 h, gauss2_perm_prod hp3 hodd] at hgauss
  let c := if h ≤ p / 4 then 0 else h - p / 4
  have hc_val : c = h - p / 4 := by
    show (if h ≤ p / 4 then 0 else h - p / 4) = h - p / 4
    by_cases hle : h ≤ p / 4 <;> simp [hle] <;> omega
  have hcop_fact : Nat.gcd p (prod1 id h) = 1 := prod1_id_coprime hp h (by omega)
  constructor
  · intro hp17
    have hc_even : c % 2 = 0 := by omega
    have hpos1 : (-1 : Int) ^ c = 1 := by
      have hc2 : c = 2 * (c / 2) := by omega
      rw [hc2, Int.pow_mul]; have : (-1 : Int) ^ 2 = 1 := rfl; rw [this, Int.one_pow]
    change (p : Int) ∣ (((2 ^ h * prod1 id h : Nat) : Int) - (-1 : Int) ^ c * (prod1 id h : Int)) at hgauss
    rw [hpos1, Int.one_mul] at hgauss
    have hmod_eq : (2 ^ h * prod1 id h) % p = (1 * prod1 id h) % p := by
      rcases hgauss with ⟨m, hm⟩
      have hge : 1 * prod1 id h ≤ 2 ^ h * prod1 id h := Nat.mul_le_mul_right _ (Nat.one_le_pow h 2 (by omega))
      have hdiff_cast : ((2 ^ h * prod1 id h - 1 * prod1 id h : Nat) : Int) = (p : Int) * m := by
        rw [Nat.one_mul]; omega
      have hm_nn : 0 ≤ m := by
        by_cases hlt : m < 0
        · exfalso
          have hle : m ≤ -1 := by omega
          have := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) ≤ (p : Int))
          have : (p : Int) * (-1) = -(p : Int) := by omega
          omega
        · omega
      have hnat_dvd : p ∣ (2 ^ h * prod1 id h - 1 * prod1 id h) := by
        refine ⟨Int.toNat m, ?_⟩
        have hmn : (Int.toNat m : Int) = m := Int.toNat_of_nonneg hm_nn
        have : ((2 ^ h * prod1 id h - 1 * prod1 id h : Nat) : Int) = ((p * Int.toNat m : Nat) : Int) := by
          rw [Int.natCast_mul p (Int.toNat m), hmn]; exact hdiff_cast
        exact Int.ofNat.inj this
      rcases hnat_dvd with ⟨q, hq⟩
      have heq : 2 ^ h * prod1 id h = p * q + 1 * prod1 id h := by omega
      rw [heq, Nat.mul_add_mod]
    have hres := cancel_coprime_mod hcop_fact hmod_eq
    have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1p] at hres; exact hres
  · intro hp35
    have hc_odd : c % 2 = 1 := by omega
    have hneg1 : (-1 : Int) ^ c = -1 := by
      have hc2 : c = 2 * (c / 2) + 1 := by omega
      rw [hc2, Int.pow_succ, Int.pow_mul]; have : (-1 : Int) ^ 2 = 1 := rfl; rw [this, Int.one_pow]; rfl
    change (p : Int) ∣ (((2 ^ h * prod1 id h : Nat) : Int) - (-1 : Int) ^ c * (prod1 id h : Int)) at hgauss
    rw [hneg1] at hgauss
    rcases hgauss with ⟨m, hm⟩
    have hcast2 : (((2 ^ h + 1) * prod1 id h : Nat) : Int) = (p : Int) * m := by
      rw [Nat.add_mul, Nat.one_mul, Int.natCast_add]; omega
    have hm_nn : 0 ≤ m := by
      by_cases hlt : m < 0
      · exfalso
        have hle : m ≤ -1 := by omega
        have := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) ≤ (p : Int))
        have : (p : Int) * (-1) = -(p : Int) := by omega
        omega
      · omega
    have hnat_dvd : p ∣ (2 ^ h + 1) * prod1 id h := by
      refine ⟨Int.toNat m, ?_⟩
      have hmn : (Int.toNat m : Int) = m := Int.toNat_of_nonneg hm_nn
      have : (((2 ^ h + 1) * prod1 id h : Nat) : Int) = ((p * Int.toNat m : Nat) : Int) := by
        rw [Int.natCast_mul p (Int.toNat m), hmn]; exact hcast2
      exact Int.ofNat.inj this
    rw [Nat.mul_comm] at hnat_dvd
    have hmod0 : (2 ^ h + 1) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_coprime_aux hcop_fact hnat_dvd)
    have hlt : 2 ^ h % p < p := Nat.mod_lt _ (by omega)
    rw [Nat.add_mod] at hmod0
    have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1p] at hmod0
    change 2 ^ h % p = p - 1
    by_cases hlt' : 2 ^ h % p + 1 < p
    · rw [Nat.mod_eq_of_lt hlt'] at hmod0; omega
    · omega

theorem pow_mod_congr {a b m : Nat} (h : a % m = b % m) : ∀ n : Nat, a ^ n % m = b ^ n % m
  | 0 => rfl
  | n + 1 => by rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, pow_mod_congr h n, h, ← Nat.mul_mod]

theorem cubePair_euler_lower_prime {a b s t q : Nat}
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2)
    (hq : IsPrime q) (hq_odd : q % 2 = 1) (hqa : q ∣ a) :
    ((q % 8 = 1 ∨ q % 8 = 7) → b ^ ((q - 1) / 2) % q = 1) ∧
    ((q % 8 = 3 ∨ q % 8 = 5) → b ^ ((q - 1) / 2) % q = q - 1) := by
  have hq3 : 3 ≤ q := by have := hq.1; omega
  let h := (q - 1) / 2
  have h2h : 2 * h = q - 1 := by omega
  have hmod2 : (b * (b * t) ^ 2) % q = 2 % q := by
    have hbt : b * (b * t) ^ 2 = b ^ 3 * t ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
    rw [hbt, heq]; rcases hqa with ⟨k, rfl⟩
    have hdiv : q ∣ (q * k) ^ 3 * s ^ 2 := ⟨q ^ 2 * k ^ 3 * s ^ 2, by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind⟩
    rcases hdiv with ⟨m, hm⟩; rw [hm, Nat.mul_add_mod]
  have hndvd_bt : ¬ q ∣ (b * t) := by
    intro hd; rcases hd with ⟨m, hm⟩
    have h0 : (b * (b * t) ^ 2) % q = 0 := by
      have : b * (b * t) ^ 2 = q * (b * q * m ^ 2) := by rw [hm]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
      rw [this, Nat.mul_mod_right]
    have h2q : 2 % q = 2 := Nat.mod_eq_of_lt (by omega)
    omega
  have hpow_eq : (b * (b * t) ^ 2) ^ h % q = 2 ^ h % q := pow_mod_congr hmod2 h
  rw [Nat.mul_pow, ← Nat.pow_mul, h2h] at hpow_eq
  have hbh : b ^ h % q = 2 ^ h % q := by
    rw [Nat.mul_mod, fermat_little_nat hq hndvd_bt, Nat.mul_one, Nat.mod_mod] at hpow_eq; exact hpow_eq
  have h2e := two_euler_mod_eight hq hq_odd
  exact ⟨fun h17 => by rw [hbh]; exact h2e.1 h17, fun h35 => by rw [hbh]; exact h2e.2 h35⟩

theorem cubePair_euler_upper_prime {a b s t p : Nat}
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2)
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hpb : p ∣ b) :
    ((p % 8 = 1 ∨ p % 8 = 3) → a ^ ((p - 1) / 2) % p = 1) ∧
    ((p % 8 = 5 ∨ p % 8 = 7) → a ^ ((p - 1) / 2) % p = p - 1) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  let h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by omega
  have hdiv_sum : p ∣ (a * (a * s) ^ 2 + 2) := by
    have has : a * (a * s) ^ 2 = a ^ 3 * s ^ 2 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
    rw [has, ← heq]; rcases hpb with ⟨k, rfl⟩
    exact ⟨p ^ 2 * k ^ 3 * t ^ 2, by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind⟩
  have hmod_neg2 : (a * (a * s) ^ 2) % p = ((p - 1) * 2) % p := by
    rcases hdiv_sum with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by cases m with | zero => omega | succ _ => omega
    have h1 : a * (a * s) ^ 2 = p * (m - 1) + (p - 2) := by
      have hp_le : p ≤ p * m := Nat.le_mul_of_pos_right p hm1
      have : p * (m - 1) + p = p * m := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
      omega
    have h2 : (p - 1) * 2 = p * 1 + (p - 2) := by omega
    rw [h1, h2, Nat.mul_add_mod, Nat.mul_add_mod]
  have hndvd_as : ¬ p ∣ (a * s) := by
    intro hd; rcases hd with ⟨m, hm⟩
    have h0 : p ∣ a * (a * s) ^ 2 := ⟨a * p * m ^ 2, by rw [hm]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind⟩
    rcases hdiv_sum with ⟨m1, hm1⟩; rcases h0 with ⟨m2, hm2⟩
    have h2 : p ∣ 2 := ⟨m1 - m2, by rw [Nat.mul_sub_left_distrib]; omega⟩
    have := Nat.le_of_dvd (by omega) h2; omega
  have hpow_eq : (a * (a * s) ^ 2) ^ h % p = ((p - 1) * 2) ^ h % p := pow_mod_congr hmod_neg2 h
  rw [Nat.mul_pow, ← Nat.pow_mul, h2h] at hpow_eq
  have hah : a ^ h % p = ((p - 1) ^ h * 2 ^ h) % p := by
    rw [Nat.mul_mod, fermat_little_nat hp hndvd_as, Nat.mul_one, Nat.mod_mod] at hpow_eq
    rw [Nat.mul_pow] at hpow_eq; exact hpow_eq
  have hm1_sq : (p - 1) ^ 2 % p = 1 := by
    have : (p - 1) ^ 2 = p * (p - 2) + 1 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      have h1 : (p - 1) * (p - 1) = (p - 1) * p - (p - 1) := by simpa [Nat.mul_one] using Nat.mul_sub_left_distrib (p - 1) p 1
      have h2 : (p - 1) * p = p * p - p := by simpa [Nat.one_mul] using Nat.sub_mul p 1 p
      have h3 : p * (p - 2) = p * p - 2 * p := by simpa [Nat.mul_comm p 2] using Nat.mul_sub_left_distrib p p 2
      have h4 : 2 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
      omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hm1_even : ∀ k : Nat, (p - 1) ^ (2 * k) % p = 1 := by
    intro k; induction k with
    | zero => rw [Nat.mul_zero, Nat.pow_zero]; exact Nat.mod_eq_of_lt (by omega)
    | succ k ih =>
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, Nat.pow_add, Nat.mul_mod, ih, hm1_sq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have hm1_odd : ∀ k : Nat, (p - 1) ^ (2 * k + 1) % p = p - 1 := by
    intro k; rw [Nat.pow_succ, Nat.mul_mod, hm1_even k, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have h2e := two_euler_mod_eight hp hp_odd
  constructor
  · rintro (hp1 | hp3)
    · have hh_even : h = 2 * (h / 2) := by omega
      rw [hah, Nat.mul_mod, hh_even, hm1_even, ← hh_even, h2e.1 (Or.inl hp1)]; exact Nat.mod_eq_of_lt (by omega)
    · have hh_odd : h = 2 * (h / 2) + 1 := by omega
      rw [hah, Nat.mul_mod, hh_odd, hm1_odd, ← hh_odd, h2e.2 (Or.inl hp3)]
      have : (p - 1) * (p - 1) = (p - 1) ^ 2 := by simp [Nat.pow_succ, Nat.pow_zero]
      rw [this]; exact hm1_sq
  · rintro (hp5 | hp7)
    · have hh_even : h = 2 * (h / 2) := by omega
      rw [hah, Nat.mul_mod, hh_even, hm1_even, ← hh_even, h2e.2 (Or.inr hp5)]
      rw [Nat.one_mul]; exact Nat.mod_eq_of_lt (by omega)
    · have hh_odd : h = 2 * (h / 2) + 1 := by omega
      rw [hah, Nat.mul_mod, hh_odd, hm1_odd, ← hh_odd, h2e.1 (Or.inr hp7)]
      rw [Nat.mul_one]; exact Nat.mod_eq_of_lt (by omega)

/-- **Whole-family `b = 1` killer**:
    if `a` has ANY prime factor `q ≡ 3 or 5 (mod 8)`, then `t^2 = a^3 * s^2 + 2` has NO solutions. -/
theorem b1_killed_by_prime_3_or_5_mod8 {a q : Nat}
    (hq : IsPrime q) (hq35 : q % 8 = 3 ∨ q % 8 = 5) (hqa : q ∣ a) :
    ∀ s t : Nat, t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  intro s t heq
  have heq1 : 1 ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2 := by simpa using heq
  have h1 := (cubePair_euler_lower_prime heq1 hq (by omega) hqa).2 hq35
  rw [Nat.one_pow, Nat.mod_eq_of_lt (by have := hq.1; omega)] at h1
  have := hq.1; omega

/-! ### 3. Fast Kernel-Reducible `modPow`, Primality Checker, and Unified Genus Sieve -/

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false
  else
    let rec loop (d fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | fuel' + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else loop (d + 1) fuel'
    loop 2 n

theorem isPrimeBool_loop_sound (n : Nat) :
    ∀ (fuel d : Nat), 2 ≤ d → n < d + fuel →
      isPrimeBool.loop n d fuel = true →
      ∀ k : Nat, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  intro fuel; induction fuel with
  | zero => intro d hd hlt _ k hdk hk2; have := Nat.le_mul_of_pos_right k (by omega : 0 < k); omega
  | succ fuel ih =>
    intro d hd hlt hloop k hdk hk2; unfold isPrimeBool.loop at hloop
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk; omega
    · simp only [hgt, ite_false] at hloop
      by_cases hmod : (n % d == 0) = true
      · simp [hmod] at hloop
      · simp only [hmod] at hloop
        by_cases hkeq : k = d
        · subst hkeq; intro hdn; exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdn))
        · exact ih (d + 1) (by omega) (by omega) hloop k (by omega) hk2

theorem isPrime_of_bool {p : Nat} (h : isPrimeBool p = true) : IsPrime p := by
  unfold isPrimeBool at h
  by_cases hlt : p < 2
  · simp [hlt] at h
  · simp only [hlt, ite_false] at h
    refine ⟨by omega, ?_⟩
    intro d hd
    have hloop := isPrimeBool_loop_sound p p 2 (by omega) (by omega) h
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdp : d = p
      · exact Or.inr hdp
      · exfalso
        have hd0 : 0 < d := by cases d with | zero => rcases hd with ⟨q, hq⟩; omega | succ _ => exact Nat.succ_pos _
        have hdle : d ≤ p := Nat.le_of_dvd (by omega) hd
        rcases hd with ⟨q, hq⟩
        have hq2 : 2 ≤ q := by cases q with | zero => omega | succ q' => cases q' with | zero => omega | succ _ => omega
        by_cases hdq : d ≤ q
        · exact hloop d (by omega) (by have := Nat.mul_le_mul_left d hdq; omega) ⟨q, hq⟩
        · exact hloop q hq2 (by have := Nat.mul_le_mul_left q (by omega : q ≤ d); rw [Nat.mul_comm] at hq; omega)
            ⟨d, by rw [Nat.mul_comm]; exact hq⟩

/-- Fuel-based binary modular exponentiation (structurally recursive for fast kernel `rfl`). -/
def modPowAux (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % m
  | fuel + 1, base, exp =>
    if exp == 0 then 1 % m
    else
      let half := modPowAux m fuel ((base * base) % m) (exp / 2)
      if exp % 2 == 1 then (base * half) % m else half

theorem modPowAux_sound (m : Nat) :
    ∀ (fuel base exp : Nat), exp < 2 ^ fuel →
      modPowAux m fuel base exp = base ^ exp % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro base exp hexp
    have he0 : exp = 0 := by omega
    subst he0; simp [modPowAux, Nat.pow_zero]
  | succ fuel ih =>
    intro base exp hexp
    unfold modPowAux
    by_cases he0 : exp = 0
    · subst he0; simp [Nat.pow_zero]
    · have hne : (exp == 0) = false := beq_false_of_ne he0
      simp only [hne, Bool.false_eq_true, ite_false]
      have hhalf_lt : exp / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hexp; omega
      have ih' := ih ((base * base) % m) (exp / 2) hhalf_lt
      have hsq_pow : ((base * base) % m) ^ (exp / 2) % m = base ^ (2 * (exp / 2)) % m := by
        have h1 : ((base * base) % m) ^ (exp / 2) % m = (base * base) ^ (exp / 2) % m :=
          pow_mod_congr (Nat.mod_mod _ _) (exp / 2)
        rw [h1]
        have h2 : base * base = base ^ 2 := by simp [Nat.pow_succ, Nat.pow_zero]
        rw [h2, ← Nat.pow_mul]
      rw [hsq_pow] at ih'
      by_cases hodd : exp % 2 = 1
      · have hbt : (exp % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hbt, ite_true, ih']
        let q := exp / 2
        have hexp_eq : exp = 2 * q + 1 := by omega
        have hpow_rhs : base ^ exp = base * base ^ (2 * q) := by
          rw [hexp_eq, Nat.pow_succ, Nat.mul_comm]
        rw [hpow_rhs, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      · have hbf : (exp % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbf, Bool.false_eq_true, ite_false, ih']
        have hexp_eq : exp = 2 * (exp / 2) := by omega
        rw [← hexp_eq]

def modPow (base exp m : Nat) : Nat :=
  modPowAux m 20 (base % m) exp

theorem modPow_sound {base exp m : Nat} (hexp : exp < 2 ^ 20) :
    modPow base exp m = base ^ exp % m := by
  unfold modPow
  rw [modPowAux_sound m 20 (base % m) exp hexp]
  exact pow_mod_congr (Nat.mod_mod _ _) exp

/-- Unified computable genus sieve for `b^3 * t^2 = a^3 * s^2 + 2` using witness prime `w`. -/
def genusKilled (a b w : Nat) : Bool :=
  if (a % 2 == 0) || (b % 2 == 0) || (b % 8 != (a + 2) % 8) then true
  else if w < 3 || w % 2 == 0 || w ≥ 2 ^ 20 || !isPrimeBool w then false
  else
    let e := (w - 1) / 2
    let lowerKill :=
      (a % w == 0) &&
      (if w % 8 == 1 || w % 8 == 7 then modPow b e w != 1
       else modPow b e w != w - 1)
    let upperKill :=
      (b % w == 0) &&
      (if w % 8 == 1 || w % 8 == 3 then modPow a e w != 1
       else modPow a e w != w - 1)
    lowerKill || upperKill

/-- **Soundness of the Unified Genus Sieve**:
    if `genusKilled a b w = true`, then `b^3 * t^2 = a^3 * s^2 + 2` has NO natural number solutions. -/
theorem no_cubePair_of_genusKilled {a b w : Nat} (hk : genusKilled a b w = true) :
    ∀ s t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  intro s t heq
  have ⟨ha_odd, hb_odd, hmod8⟩ := cubePair_mod8_obstruction heq
  unfold genusKilled at hk
  have h1 : ((a % 2 == 0) || (b % 2 == 0) || (b % 8 != (a + 2) % 8)) = false := by
    have c1 : (a % 2 == 0) = false := beq_false_of_ne (by omega)
    have c2 : (b % 2 == 0) = false := beq_false_of_ne (by omega)
    have c3 : (b % 8 != (a + 2) % 8) = false := by simp [bne, hmod8]
    simp [c1, c2, c3]
  simp only [h1, Bool.false_eq_true, ite_false] at hk
  by_cases hbad : (w < 3 || w % 2 == 0 || w ≥ 2 ^ 20 || !isPrimeBool w) = true
  · simp [hbad] at hk
  · have hw_ge3 : 3 ≤ w := by
      by_cases h : w < 3
      · exfalso; apply hbad; simp [h]
      · omega
    have hw_odd : w % 2 = 1 := by
      by_cases h : w % 2 = 0
      · exfalso; apply hbad; simp [h]
      · omega
    have hw_lt : w < 2 ^ 20 := by
      by_cases h : w ≥ 2 ^ 20
      · exfalso; apply hbad; simp [h]
      · omega
    have hw_prime_b : isPrimeBool w = true := by
      cases hp : isPrimeBool w
      · exfalso; apply hbad; simp [hp]
      · rfl
    have hw_prime : IsPrime w := isPrime_of_bool hw_prime_b
    have hbad_f : (w < 3 || w % 2 == 0 || w ≥ 2 ^ 20 || !isPrimeBool w) = false :=
      Bool.eq_false_iff.mpr hbad
    simp only [hbad_f, Bool.false_eq_true, ite_false] at hk
    rcases Bool.or_eq_true_iff.mp hk with hlow | hup
    · -- Lower witness w ∣ a
      rcases Bool.and_eq_true_iff.mp hlow with ⟨hdiv_b, hres_b⟩
      have hwa : w ∣ a := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv_b)
      have heul := cubePair_euler_lower_prime heq hw_prime hw_odd hwa
      have hmp : modPow b ((w - 1) / 2) w = b ^ ((w - 1) / 2) % w :=
        modPow_sound (by omega)
      rw [hmp] at hres_b
      by_cases h17 : w % 8 = 1 ∨ w % 8 = 7
      · have hcond : (w % 8 == 1 || w % 8 == 7) = true := by
          rcases h17 with h | h <;> simp [h]
        simp only [hcond, ite_true] at hres_b
        have hneq : b ^ ((w - 1) / 2) % w ≠ 1 := by simpa [bne] using hres_b
        exact hneq (heul.1 h17)
      · have h35 : w % 8 = 3 ∨ w % 8 = 5 := by omega
        have hcond : (w % 8 == 1 || w % 8 == 7) = false := by
          rcases h35 with h | h <;> simp [h]
        simp only [hcond, Bool.false_eq_true, ite_false] at hres_b
        have hneq : b ^ ((w - 1) / 2) % w ≠ w - 1 := by simpa [bne] using hres_b
        exact hneq (heul.2 h35)
    · -- Upper witness w ∣ b
      rcases Bool.and_eq_true_iff.mp hup with ⟨hdiv_b, hres_b⟩
      have hwb : w ∣ b := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv_b)
      have heul := cubePair_euler_upper_prime heq hw_prime hw_odd hwb
      have hmp : modPow a ((w - 1) / 2) w = a ^ ((w - 1) / 2) % w :=
        modPow_sound (by omega)
      rw [hmp] at hres_b
      by_cases h13 : w % 8 = 1 ∨ w % 8 = 3
      · have hcond : (w % 8 == 1 || w % 8 == 3) = true := by
          rcases h13 with h | h <;> simp [h]
        simp only [hcond, ite_true] at hres_b
        have hneq : a ^ ((w - 1) / 2) % w ≠ 1 := by simpa [bne] using hres_b
        exact hneq (heul.1 h13)
      · have h57 : w % 8 = 5 ∨ w % 8 = 7 := by omega
        have hcond : (w % 8 == 1 || w % 8 == 3) = false := by
          rcases h57 with h | h <;> simp [h]
        simp only [hcond, Bool.false_eq_true, ite_false] at hres_b
        have hneq : a ^ ((w - 1) / 2) % w ≠ w - 1 := by simpa [bne] using hres_b
        exact hneq (heul.2 h57)

/-! ### 4. Batch Kernel Certification of All 93 Genus-Obstructed Pairs (`d = a b ≤ 1000`) -/

def checkSieveList : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (a, b, w) :: rest => genusKilled a b w && checkSieveList rest

theorem no_cubePair_of_sieveList :
    ∀ L : List (Nat × Nat × Nat), checkSieveList L = true →
      ∀ a b w : Nat, (a, b, w) ∈ L → ∀ s t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2
  | [], _, _, _, _, hmem => by cases hmem
  | (a0, b0, w0) :: rest, hchk, a, b, w, hmem => by
    unfold checkSieveList at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    cases hmem with
    | head => exact no_cubePair_of_genusKilled hhead
    | tail _ hm => exact no_cubePair_of_sieveList rest htail a b w hm

/-- All 93 genus-obstructed admissible coprime squarefree pairs `(a, b)` with `a * b ≤ 1000`,
    each paired with its single prime witness `w`. -/
def killedPairsLe1000 : List (Nat × Nat × Nat) := [
  (15, 1, 3), (3, 13, 3), (39, 1, 3), (11, 5, 11), (55, 1, 5), (87, 1, 3), (19, 5, 19), (95, 1, 5),
  (3, 37, 3), (111, 1, 3), (7, 17, 7), (143, 1, 11), (159, 1, 3), (3, 61, 3), (183, 1, 3), (215, 1, 5),
  (7, 33, 7), (11, 21, 3), (231, 1, 3), (247, 1, 13), (3, 85, 3), (51, 5, 17), (255, 1, 3), (7, 41, 7),
  (59, 5, 59), (295, 1, 5), (303, 1, 3), (319, 1, 11), (3, 109, 3), (327, 1, 3), (335, 1, 5), (23, 17, 23),
  (3, 133, 3), (399, 1, 3), (11, 37, 11), (407, 1, 11), (415, 1, 5), (447, 1, 3), (35, 13, 7), (91, 5, 7),
  (455, 1, 5), (3, 157, 3), (471, 1, 3), (7, 73, 7), (519, 1, 3), (31, 17, 31), (535, 1, 5), (3, 181, 3),
  (543, 1, 3), (551, 1, 19), (43, 13, 43), (559, 1, 13), (11, 53, 11), (583, 1, 11), (591, 1, 3), (3, 205, 3),
  (15, 41, 5), (615, 1, 3), (7, 89, 7), (131, 5, 131), (655, 1, 5), (3, 221, 13), (39, 17, 13), (51, 13, 3),
  (663, 1, 3), (671, 1, 11), (7, 97, 7), (3, 229, 3), (687, 1, 3), (139, 5, 139), (695, 1, 5), (703, 1, 19),
  (3, 253, 3), (11, 69, 11), (23, 33, 23), (759, 1, 3), (767, 1, 13), (807, 1, 3), (815, 1, 5), (3, 277, 3),
  (831, 1, 3), (871, 1, 13), (879, 1, 3), (179, 5, 179), (895, 1, 5), (3, 301, 3), (7, 129, 7), (43, 21, 43),
  (903, 1, 3), (11, 85, 5), (187, 5, 11), (935, 1, 5), (951, 1, 3)
]

theorem killedPairsLe1000_check : checkSieveList killedPairsLe1000 = true := rfl

/-- **Unbounded Kernel-Certified Elimination**:
    every `(a, b, w) ∈ killedPairsLe1000` (all 93 genus-obstructed admissible pairs with `d = ab ≤ 1000`)
    has NO natural number solutions `(s, t)` to `b^3 * t^2 = a^3 * s^2 + 2` (for ANY `X ∈ ℕ`). -/
theorem certified_93_genus_eliminations :
    ∀ a b w : Nat, (a, b, w) ∈ killedPairsLe1000 →
      ∀ s t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 :=
  no_cubePair_of_sieveList killedPairsLe1000 killedPairsLe1000_check


end UnifiedGenusSieve

/-! ============================================================================
    SECTION C. Entry 041 certificate (copied verbatim from `lean/pure/SmallKernelLocalSieve.lean`)
    ============================================================================ -/

namespace SmallKernelLocalSieve

/-! ### 1. Congruence helpers -/

theorem mod_congr_mul {a b c d m : Nat} (h1 : a % m = c % m) (h2 : b % m = d % m) :
    (a * b) % m = (c * d) % m := by
  rw [Nat.mul_mod, Nat.mul_mod, h1, h2, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem mod_congr_add {a b c d m : Nat} (h1 : a % m = c % m) (h2 : b % m = d % m) :
    (a + b) % m = (c + d) % m := by
  rw [Nat.add_mod, Nat.add_mod, h1, h2, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

/-! ### 2. The bounded residue sieve -/

/-- For fixed `a`, does some `t ∈ {0, …, m - 1}` satisfy the endpoint congruence? -/
def solvableForA (b s m a : Nat) : Bool :=
  (List.range m).any fun t =>
    ((b ^ 3 * t ^ 2) % m == (a ^ 3 * s ^ 2 + 2) % m)

/-- Is the endpoint congruence `b^3 t^2 ≡ a^3 s^2 + 2 (mod m)` solvable in residues? -/
def residueSolvable (b s m : Nat) : Bool :=
  (List.range m).any (solvableForA b s m)

/-- If no residue pair `(a, t)` solves the congruence mod `m > 0`, then there is no
    natural-number solution of the endpoint equation. -/
theorem not_solvable_of_residueSolvable_false {b s m : Nat} (hm : 0 < m)
    (h : residueSolvable b s m = false) :
    ∀ a t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  intro a t heq
  have hany := List.any_eq_false.mp h
  have hat : a % m ∈ List.range m := List.mem_range.mpr (Nat.mod_lt a hm)
  have hnoT : solvableForA b s m (a % m) = false := by
    have h' := hany (a % m) hat
    cases h : solvableForA b s m (a % m) <;> simp [h] at h' ⊢
  have hnoT' := List.any_eq_false.mp hnoT
  have htt : t % m ∈ List.range m := List.mem_range.mpr (Nat.mod_lt t hm)
  have hbeq := hnoT' (t % m) htt
  have hA : (b ^ 3 * (t % m) ^ 2) % m = (b ^ 3 * t ^ 2) % m := by
    apply mod_congr_mul rfl
    exact (Nat.pow_mod t 2 m).symm
  have hB : ((a % m) ^ 3 * s ^ 2 + 2) % m = (a ^ 3 * s ^ 2 + 2) % m := by
    apply mod_congr_add
    · apply mod_congr_mul
      · exact (Nat.pow_mod a 3 m).symm
      · rfl
    · rfl
  have hEq : (b ^ 3 * (t % m) ^ 2) % m = ((a % m) ^ 3 * s ^ 2 + 2) % m := by
    rw [hA, heq]
    exact hB.symm
  exact hbeq (beq_iff_eq.mpr hEq)

/-! ### 3. Certified batch soundness -/

/-- Check a list of `(b, s, m)` obstruction certificates: `m ≥ 2` and no residue solution. -/
def checkBatch : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (b, s, m) :: rest =>
      decide (2 ≤ m) && (!residueSolvable b s m) && checkBatch rest

/-- Soundness of a certified batch: every listed triple excludes all endpoint solutions. -/
theorem no_solution_of_checkBatch :
    ∀ (L : List (Nat × Nat × Nat)), checkBatch L = true →
      ∀ (b s m : Nat), (b, s, m) ∈ L →
        ∀ (a t : Nat), b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2
  | [], _, _, _, _, hmem, _, _, _ => by cases hmem
  | (b0, s0, m0) :: rest, hchk, b, s, m, hmem, a, t, heq => by
      unfold checkBatch at hchk
      rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
      rcases Bool.and_eq_true_iff.mp hhead with ⟨hm2, hnot⟩
      have hm0 : 0 < m0 := by
        have h2 : 2 ≤ m0 := of_decide_eq_true hm2
        omega
      have hfalse : residueSolvable b0 s0 m0 = false := by
        cases h : residueSolvable b0 s0 m0 <;> simp [h] at hnot ⊢
      cases hmem with
      | head => exact not_solvable_of_residueSolvable_false hm0 hfalse a t heq
      | tail _ hm => exact no_solution_of_checkBatch rest htail b s m hm a t heq

/-! ### 4. Elementary general families -/

/-- Squares modulo 3 are `0` or `1`. -/
theorem sq_mod3 (x : Nat) : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hpow : x ^ 2 % 3 = (x % 3) ^ 2 % 3 := Nat.pow_mod x 2 3
  rcases h with h | h | h <;> rw [hpow, h] <;> decide

/-- Cubes modulo 9 are `0`, `1` or `8`. -/
theorem cube_mod9 (x : Nat) : x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have h : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨
      x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  have hpow : x ^ 3 % 9 = (x % 9) ^ 3 % 9 := Nat.pow_mod x 3 9
  rcases h with h | h | h | h | h | h | h | h | h <;> rw [hpow, h] <;> decide

/-- **`b = 1`, `3 ∣ s`**: impossible modulo 3. -/
theorem b1_no_sol_of_three_dvd_s {s : Nat} (h3 : 3 ∣ s) :
    ∀ a t : Nat, t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  intro a t heq
  rcases h3 with ⟨k, rfl⟩
  have hsq : (a ^ 3 * (3 * k) ^ 2 + 2) % 3 = 2 := by
    have : a ^ 3 * (3 * k) ^ 2 + 2 = 3 * (a ^ 3 * (3 * k * k)) + 2 := by
      simp [Nat.pow_succ, Nat.pow_zero]; grind
    rw [this, Nat.mul_add_mod]
  have hmod : t ^ 2 % 3 = 2 := by rw [heq]; exact hsq
  rcases sq_mod3 t with h | h <;> omega

/-- **`b = 1`, `5 ∣ s`**: impossible modulo 5. -/
theorem b1_no_sol_of_five_dvd_s {s : Nat} (h5 : 5 ∣ s) :
    ∀ a t : Nat, t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  intro a t heq
  rcases h5 with ⟨k, rfl⟩
  have hsqmod : ∀ x : Nat, x ^ 2 % 5 = 0 ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4 := by
    intro x
    have h : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
    have hpow : x ^ 2 % 5 = (x % 5) ^ 2 % 5 := Nat.pow_mod x 2 5
    rcases h with h | h | h | h | h <;> rw [hpow, h] <;> decide
  have hre : (a ^ 3 * (5 * k) ^ 2 + 2) % 5 = 2 := by
    have : a ^ 3 * (5 * k) ^ 2 + 2 = 5 * (a ^ 3 * (5 * k * k)) + 2 := by
      simp [Nat.pow_succ, Nat.pow_zero]; grind
    rw [this, Nat.mul_add_mod]
  have hmod : t ^ 2 % 5 = 2 := by rw [heq]; exact hre
  rcases hsqmod t with h | h | h <;> omega

/-- **`s = 1`, `3 ∣ b`**: impossible modulo 9. -/
theorem s1_no_sol_of_three_dvd_b {b : Nat} (h3 : 3 ∣ b) :
    ∀ a t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 + 2 := by
  intro a t heq
  rcases h3 with ⟨k, rfl⟩
  have hdiv : 27 ∣ a ^ 3 + 2 := by
    refine ⟨k ^ 3 * t ^ 2, ?_⟩
    rw [← heq]
    simp [Nat.pow_succ, Nat.pow_zero]
    grind
  have h9 : (a ^ 3 + 2) % 9 = 0 := by
    rcases hdiv with ⟨m, hm⟩
    rw [hm, show 27 * m = 9 * (3 * m) by grind]
    exact Nat.mul_mod_right 9 (3 * m)
  have hadd := Nat.add_mod (a ^ 3) 2 9
  rcases cube_mod9 a with h | h | h <;> omega

/-- **Odd `b`, even `s`**: impossible modulo 4. -/
theorem odd_b_even_s_no_sol {b s : Nat} (hb : b % 2 = 1) (hs : s % 2 = 0) :
    ∀ a t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  intro a t heq
  have hs2 : s ^ 2 % 4 = 0 := by
    rcases Nat.dvd_of_mod_eq_zero hs with ⟨k, rfl⟩
    have : (2 * k) ^ 2 = 4 * (k * k) := by simp [Nat.pow_succ, Nat.pow_zero]; grind
    rw [this, Nat.mul_mod_right]
  have hb3 : b ^ 3 % 4 = b % 4 := by
    have hpow : b ^ 3 % 4 = (b % 4) ^ 3 % 4 := Nat.pow_mod b 3 4
    have hb4' : b % 4 = 1 ∨ b % 4 = 3 := by omega
    rcases hb4' with h | h <;> rw [hpow, h] <;> decide
  have hR : (a ^ 3 * s ^ 2 + 2) % 4 = 2 := by
    rw [Nat.add_mod, Nat.mul_mod, hs2]
    simp
  have ht : t ^ 2 % 4 = 0 ∨ t ^ 2 % 4 = 1 := by
    have h : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    have hpow : t ^ 2 % 4 = (t % 4) ^ 2 % 4 := Nat.pow_mod t 2 4
    rcases h with h | h | h | h <;> rw [hpow, h] <;> decide
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by omega
  have hprod : ((b % 4) * (t ^ 2 % 4)) % 4 = 2 := by
    have hL : (b ^ 3 * t ^ 2) % 4 = ((b % 4) * (t ^ 2 % 4)) % 4 := by
      rw [Nat.mul_mod, hb3]
    rw [← hL, heq, hR]
  rcases hb4 with hb' | hb' <;> rcases ht with ht' | ht' <;> rw [hb', ht'] at hprod <;> omega

/-! ### 5. Certified batch: locally obstructed kernels in the box `b, s ≤ 30` -/

/-! The list below enumerates the 338 coprime pairs `(b, s)` with `b` squarefree,
    `1 ≤ b ≤ 30`, `1 ≤ s ≤ 30` for which some modulus `m ≤ 29` kills the endpoint
    congruence. For every `(b, s)` the least such modulus `m` is recorded. -/


def killedKernelsLe30 : List (Nat × Nat × Nat) := [
  (1, 2, 4),
  (1, 3, 3),
  (1, 4, 4),
  (1, 5, 5),
  (1, 6, 3),
  (1, 8, 4),
  (1, 9, 3),
  (1, 10, 4),
  (1, 11, 11),
  (1, 12, 3),
  (1, 13, 13),
  (1, 14, 4),
  (1, 15, 3),
  (1, 16, 4),
  (1, 18, 3),
  (1, 19, 19),
  (1, 20, 4),
  (1, 21, 3),
  (1, 22, 4),
  (1, 24, 3),
  (1, 25, 5),
  (1, 26, 4),
  (1, 27, 3),
  (1, 28, 4),
  (1, 29, 29),
  (1, 30, 3),
  (2, 1, 4),
  (2, 3, 4),
  (2, 5, 4),
  (2, 7, 4),
  (2, 9, 4),
  (2, 11, 4),
  (2, 13, 4),
  (2, 15, 4),
  (2, 17, 4),
  (2, 19, 4),
  (2, 21, 4),
  (2, 23, 4),
  (2, 25, 4),
  (2, 27, 4),
  (2, 29, 4),
  (3, 1, 9),
  (3, 2, 4),
  (3, 4, 4),
  (3, 7, 7),
  (3, 8, 4),
  (3, 10, 4),
  (3, 11, 9),
  (3, 13, 13),
  (3, 14, 4),
  (3, 16, 4),
  (3, 17, 9),
  (3, 19, 9),
  (3, 20, 4),
  (3, 22, 4),
  (3, 25, 9),
  (3, 26, 4),
  (3, 28, 4),
  (3, 29, 9),
  (5, 2, 4),
  (5, 4, 4),
  (5, 6, 4),
  (5, 7, 7),
  (5, 8, 4),
  (5, 11, 11),
  (5, 12, 4),
  (5, 14, 4),
  (5, 16, 4),
  (5, 17, 17),
  (5, 18, 4),
  (5, 19, 19),
  (5, 21, 7),
  (5, 22, 4),
  (5, 23, 23),
  (5, 24, 4),
  (5, 26, 4),
  (5, 28, 4),
  (5, 29, 29),
  (6, 1, 4),
  (6, 5, 4),
  (6, 7, 4),
  (6, 11, 4),
  (6, 13, 4),
  (6, 17, 4),
  (6, 19, 4),
  (6, 23, 4),
  (6, 25, 4),
  (6, 29, 4),
  (7, 1, 7),
  (7, 2, 4),
  (7, 3, 3),
  (7, 4, 4),
  (7, 5, 7),
  (7, 6, 3),
  (7, 8, 4),
  (7, 9, 3),
  (7, 10, 4),
  (7, 12, 3),
  (7, 13, 7),
  (7, 15, 3),
  (7, 16, 4),
  (7, 17, 17),
  (7, 18, 3),
  (7, 19, 7),
  (7, 20, 4),
  (7, 22, 4),
  (7, 23, 7),
  (7, 24, 3),
  (7, 26, 4),
  (7, 27, 3),
  (7, 29, 7),
  (7, 30, 3),
  (10, 1, 4),
  (10, 3, 3),
  (10, 7, 4),
  (10, 9, 3),
  (10, 11, 4),
  (10, 13, 4),
  (10, 17, 4),
  (10, 19, 4),
  (10, 21, 3),
  (10, 23, 4),
  (10, 27, 3),
  (10, 29, 4),
  (11, 2, 4),
  (11, 4, 4),
  (11, 5, 5),
  (11, 6, 4),
  (11, 8, 4),
  (11, 10, 4),
  (11, 12, 4),
  (11, 14, 4),
  (11, 15, 5),
  (11, 16, 4),
  (11, 17, 17),
  (11, 18, 4),
  (11, 19, 19),
  (11, 20, 4),
  (11, 23, 23),
  (11, 24, 4),
  (11, 25, 5),
  (11, 26, 4),
  (11, 28, 4),
  (11, 30, 4),
  (13, 1, 13),
  (13, 2, 4),
  (13, 3, 3),
  (13, 4, 4),
  (13, 5, 13),
  (13, 6, 3),
  (13, 7, 7),
  (13, 8, 4),
  (13, 9, 3),
  (13, 10, 4),
  (13, 11, 13),
  (13, 12, 3),
  (13, 14, 4),
  (13, 15, 3),
  (13, 16, 4),
  (13, 18, 3),
  (13, 20, 4),
  (13, 21, 3),
  (13, 22, 4),
  (13, 23, 13),
  (13, 24, 3),
  (13, 25, 13),
  (13, 27, 3),
  (13, 28, 4),
  (13, 29, 13),
  (13, 30, 3),
  (14, 1, 4),
  (14, 3, 4),
  (14, 5, 4),
  (14, 9, 4),
  (14, 11, 4),
  (14, 13, 4),
  (14, 15, 4),
  (14, 17, 4),
  (14, 19, 4),
  (14, 23, 4),
  (14, 25, 4),
  (14, 27, 4),
  (14, 29, 4),
  (15, 1, 9),
  (15, 2, 4),
  (15, 4, 4),
  (15, 7, 9),
  (15, 8, 4),
  (15, 11, 9),
  (15, 14, 4),
  (15, 16, 4),
  (15, 17, 9),
  (15, 19, 9),
  (15, 22, 4),
  (15, 23, 23),
  (15, 26, 4),
  (15, 28, 4),
  (15, 29, 9),
  (17, 2, 4),
  (17, 4, 4),
  (17, 6, 4),
  (17, 7, 7),
  (17, 8, 4),
  (17, 10, 4),
  (17, 12, 4),
  (17, 13, 13),
  (17, 14, 4),
  (17, 16, 4),
  (17, 18, 4),
  (17, 19, 19),
  (17, 20, 4),
  (17, 21, 7),
  (17, 22, 4),
  (17, 23, 23),
  (17, 24, 4),
  (17, 26, 4),
  (17, 28, 4),
  (17, 30, 4),
  (19, 1, 19),
  (19, 2, 4),
  (19, 3, 3),
  (19, 4, 4),
  (19, 5, 5),
  (19, 6, 3),
  (19, 7, 7),
  (19, 8, 4),
  (19, 9, 3),
  (19, 10, 4),
  (19, 11, 19),
  (19, 12, 3),
  (19, 14, 4),
  (19, 15, 3),
  (19, 16, 4),
  (19, 17, 19),
  (19, 18, 3),
  (19, 20, 4),
  (19, 21, 3),
  (19, 22, 4),
  (19, 23, 23),
  (19, 24, 3),
  (19, 25, 5),
  (19, 26, 4),
  (19, 27, 3),
  (19, 28, 4),
  (19, 30, 3),
  (21, 1, 7),
  (21, 2, 4),
  (21, 4, 4),
  (21, 5, 5),
  (21, 8, 4),
  (21, 10, 4),
  (21, 11, 9),
  (21, 13, 7),
  (21, 16, 4),
  (21, 17, 9),
  (21, 19, 7),
  (21, 20, 4),
  (21, 22, 4),
  (21, 23, 7),
  (21, 25, 5),
  (21, 26, 4),
  (21, 29, 7),
  (22, 1, 4),
  (22, 3, 3),
  (22, 5, 4),
  (22, 7, 4),
  (22, 9, 3),
  (22, 13, 4),
  (22, 15, 3),
  (22, 17, 4),
  (22, 19, 4),
  (22, 21, 3),
  (22, 23, 4),
  (22, 25, 4),
  (22, 27, 3),
  (22, 29, 4),
  (23, 2, 4),
  (23, 4, 4),
  (23, 6, 4),
  (23, 8, 4),
  (23, 10, 4),
  (23, 11, 11),
  (23, 12, 4),
  (23, 13, 13),
  (23, 14, 4),
  (23, 16, 4),
  (23, 17, 17),
  (23, 18, 4),
  (23, 19, 19),
  (23, 20, 4),
  (23, 22, 4),
  (23, 24, 4),
  (23, 26, 4),
  (23, 28, 4),
  (23, 29, 29),
  (23, 30, 4),
  (26, 1, 4),
  (26, 3, 4),
  (26, 5, 4),
  (26, 7, 4),
  (26, 9, 4),
  (26, 11, 4),
  (26, 15, 4),
  (26, 17, 4),
  (26, 19, 4),
  (26, 21, 4),
  (26, 23, 4),
  (26, 25, 4),
  (26, 27, 4),
  (26, 29, 4),
  (29, 2, 4),
  (29, 4, 4),
  (29, 5, 5),
  (29, 6, 4),
  (29, 8, 4),
  (29, 10, 4),
  (29, 12, 4),
  (29, 13, 13),
  (29, 14, 4),
  (29, 15, 5),
  (29, 16, 4),
  (29, 17, 17),
  (29, 18, 4),
  (29, 20, 4),
  (29, 22, 4),
  (29, 24, 4),
  (29, 25, 5),
  (29, 26, 4),
  (29, 28, 4),
  (29, 30, 4),
  (30, 1, 4),
  (30, 7, 4),
  (30, 11, 4),
  (30, 13, 4),
  (30, 17, 4),
  (30, 19, 4),
  (30, 23, 4),
  (30, 29, 4)
]

def remainingKernelsLe30 : List (Nat × Nat) := [
  (1, 1),
  (1, 7),
  (1, 17),
  (1, 23),
  (3, 5),
  (3, 23),
  (5, 1),
  (5, 3),
  (5, 9),
  (5, 13),
  (5, 27),
  (7, 11),
  (7, 25),
  (11, 1),
  (11, 3),
  (11, 7),
  (11, 9),
  (11, 13),
  (11, 21),
  (11, 27),
  (11, 29),
  (13, 17),
  (13, 19),
  (15, 13),
  (17, 1),
  (17, 3),
  (17, 5),
  (17, 9),
  (17, 11),
  (17, 15),
  (17, 25),
  (17, 27),
  (17, 29),
  (19, 13),
  (19, 29),
  (23, 1),
  (23, 3),
  (23, 5),
  (23, 7),
  (23, 9),
  (23, 15),
  (23, 21),
  (23, 25),
  (23, 27),
  (29, 1),
  (29, 3),
  (29, 7),
  (29, 9),
  (29, 11),
  (29, 19),
  (29, 21),
  (29, 23),
  (29, 27)
]

/-- The 338-entry list is certified by kernel reduction. -/
theorem killedKernelsLe30_check : checkBatch killedKernelsLe30 = true := rfl

/-- **Main batch theorem (Entry 041)**: every one of the 338 listed `(b, s)` pairs admits
    no natural-number solution `(a, t)` of the endpoint equation
    `b^3 * t^2 = a^3 * s^2 + 2` — with no height bound on `a, t`. -/
theorem small_kernel_batch_338 :
    ∀ (b s m : Nat), (b, s, m) ∈ killedKernelsLe30 →
      ∀ (a t : Nat), b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 :=
  no_solution_of_checkBatch killedKernelsLe30 killedKernelsLe30_check

theorem killedKernelsLe30_length : killedKernelsLe30.length = 338 := rfl
theorem remainingKernelsLe30_length : remainingKernelsLe30.length = 53 := rfl

/-- The named next targets of the Entry 040 handoff are all certified members:
    `b = 1, s = 3` (killed mod 3), `b = 3, s = 1` (killed mod 9), and
    `b = 1, s = 5` (killed mod 5). -/
theorem mem_b1_s3 : (1, 3, 3) ∈ killedKernelsLe30 := by decide
theorem mem_b3_s1 : (3, 1, 9) ∈ killedKernelsLe30 := by decide
theorem mem_b1_s5 : (1, 5, 5) ∈ killedKernelsLe30 := by decide

/-- **Named special cases in the simplified shape used in the notes**:
    - `b = 1, s = 3`: `t^2 = 9 a^3 + 2` has no natural-number solution;
    - `b = 3, s = 1`: `27 t^2 = a^3 + 2` has no natural-number solution;
    - `b = 1, s = 5`: `t^2 = 25 a^3 + 2` has no natural-number solution. -/
theorem no_sol_b1_s3 : ∀ a t : Nat, t ^ 2 ≠ a ^ 3 * 9 + 2 :=
  b1_no_sol_of_three_dvd_s (s := 3) (by decide)

theorem no_sol_b3_s1 : ∀ a t : Nat, 27 * t ^ 2 ≠ a ^ 3 + 2 :=
  s1_no_sol_of_three_dvd_b (b := 3) (by decide)

theorem no_sol_b1_s5 : ∀ a t : Nat, t ^ 2 ≠ a ^ 3 * 25 + 2 :=
  b1_no_sol_of_five_dvd_s (s := 5) (by decide)


end SmallKernelLocalSieve

/-! ============================================================================
    SECTION D. Entry H bridge: CubePair data, kill relations, coverage, closed loop
    ============================================================================ -/

/-! ### D.1 Entry 040 interface: the Mordell branch `(b, s) = (1, 1)` -/

/-- Entry 040's kill predicate: the kernel pair `(b, s) = (1, 1)` is eliminated by
    Mordell's equation. Its mathematical content is supplied by the hypothesis
    `Entry040NoMordell` below. -/
def Entry040Kills (b s : Nat) : Prop := b = 1 ∧ s = 1

/-- The unconditional Mordell no-solution theorem of Entry 040, restated as an
    explicit interface hypothesis: there is no positive integer `a` and natural `t`
    with `t^2 = a^3 + 2`. This is exactly the `Nat` form of
    `MordellB1S1Complete.b1_s1_no_pos_solution` from `lean/pure/MordellB1S1Complete.lean`,
    which is proved unconditionally there but not re-proved in this module. -/
def Entry040NoMordell : Prop :=
  ∀ a t : Nat, 0 < a → t ^ 2 ≠ a ^ 3 + 2

/-! ### D.2 CubePair data, Entry 013's CubePairSolution, and triples -/

/-- Positive natural-number data satisfying the endpoint equation
    `b^3 * t^2 = a^3 * s^2 + 2` (weaker than Entry 013's `CubePairSolution`). -/
def CubePairData (a b s t : Nat) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < s ∧ 0 < t ∧ b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2

/-- The middle term `a^3 * s^2 + 1` is powerful (direction D's `IsPowerful`). -/
def PowerfulMiddle (a s : Nat) : Prop :=
  P364EndpointCubePairFromOAI.IsPowerful (a ^ 3 * s ^ 2 + 1)

/-- Pure-`Nat` squarefree predicate in the style of Entry 013. -/
def Squarefree (n : Nat) : Prop :=
  ∀ p : Nat, P364EndpointCubePairFromOAI.IsPrime p → ¬ (p * p ∣ n)

/-- Entry 013's `CubePairSolution`, restated in this file. -/
def CubePairSolution (a b s t : Nat) : Prop :=
  0 < a ∧ 0 < s ∧ 0 < b ∧ 0 < t ∧
  Squarefree a ∧ Squarefree b ∧ Nat.gcd a b = 1 ∧
  ((a % 8 = 3 ∧ b % 8 = 5) ∨ (a % 8 = 7 ∧ b % 8 = 1)) ∧
  b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2

theorem cubePairSolution_to_data {a b s t : Nat} (h : CubePairSolution a b s t) :
    CubePairData a b s t := by
  rcases h with ⟨ha, hs, hb, ht, _hsa, _hsb, _hcop, _hres, heq⟩
  exact ⟨ha, hb, hs, ht, heq⟩

/-- Powerfulness of a single natural number (Entry 013 style). -/
def Powerful (n : Nat) : Prop := P364EndpointCubePairFromOAI.IsPowerful n

/-- Three consecutive powerful numbers, in the normal form of Entry 013. -/
def Triple (X : Nat) : Prop :=
  Powerful (X - 1) ∧ Powerful X ∧ Powerful (X + 1)

/-! ### D.3 The three unconditional kill relations -/

/-- Entry 030's 93-pair genus sieve: `(a, b)` matches a certified triple of
    `UnifiedGenusSieve.killedPairsLe1000` (the third component `w` is the certified
    prime witness checked by the in-file `genusKilled` boolean). -/
def Entry030Kills (a b : Nat) : Prop :=
  ∃ w : Nat, (a, b, w) ∈ UnifiedGenusSieve.killedPairsLe1000

/-- Entry 041's 338-pair local-obstruction sieve on the squarefree kernels `(b, s)`. -/
def Entry041Kills (b s : Nat) : Prop :=
  ∃ m : Nat, (b, s, m) ∈ SmallKernelLocalSieve.killedKernelsLe30

/-- Entry 030 soundness, derived in this file from the in-file kernel certificate
    `UnifiedGenusSieve.certified_93_genus_eliminations`. -/
theorem entry030Kills_sound {a b : Nat} (h : Entry030Kills a b) :
    ∀ s t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  rcases h with ⟨w, hw⟩
  exact UnifiedGenusSieve.certified_93_genus_eliminations a b w hw

/-- Entry 041 soundness, derived in this file from the in-file kernel certificate
    `SmallKernelLocalSieve.small_kernel_batch_338`. -/
theorem entry041Kills_sound {b s : Nat} (h : Entry041Kills b s) :
    ∀ a t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  rcases h with ⟨m, hm⟩
  exact SmallKernelLocalSieve.small_kernel_batch_338 b s m hm

/-- Entry 040 soundness: if `(b, s) = (1, 1)` and the `Nat` Mordell theorem
    `Entry040NoMordell` is available, then no endpoint solution exists. -/
theorem entry040Kills_sound {a b s t : Nat} (hk : Entry040Kills b s)
    (h040 : Entry040NoMordell) (ha : 0 < a)
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2) : False := by
  rcases hk with ⟨rfl, rfl⟩
  have h' : t ^ 2 = a ^ 3 + 2 := by simpa using heq
  exact h040 a t ha h'

/-! ### D.4 The coverage hypothesis and the closed-loop template -/

/-- **The arithmetic gap** (coverage to `sqrt C`): every positive CubePair data
    with a powerful middle term and `(a * b)^2 < C` is killed by at least one of the
    three unconditional sieves (Entry 030 on `(a, b)`, Entry 041 on `(b, s)`, or
    Entry 040 on `(b, s) = (1, 1)`). This is the explicit hypothesis that a finite
    computation / further unconditional sieve must discharge; it is NOT proved here. -/
def SieveCoverage (C : Nat) : Prop :=
  ∀ a b s t : Nat,
    CubePairData a b s t →
    PowerfulMiddle a s →
    (a * b) ^ 2 < C →
    Entry030Kills a b ∨ Entry041Kills b s ∨ Entry040Kills b s

/-- **Unconditional sieve closure below `C`** (no OAI hypothesis): if the three
    unconditional kill relations cover all powerful-middle CubePair data with
    `(a * b)^2 < C`, then no such data exists. This isolates the finite-certificate
    part of the closed loop; direction D is only needed to force every counterexample
    below `C`. -/
theorem no_powerfulMiddle_cubePair_below_coverage {C : Nat}
    (hcov : SieveCoverage C)
    (h040 : Entry040NoMordell) :
    ∀ a b s t : Nat, CubePairData a b s t → PowerfulMiddle a s →
      (a * b) ^ 2 < C → False := by
  intro a b s t hcp hmid hdisc
  rcases hcp with ⟨ha, hb, hs, ht, heq⟩
  rcases hcov a b s t ⟨ha, hb, hs, ht, heq⟩ hmid hdisc with h30 | h41 | h40k
  · exact entry030Kills_sound h30 s t heq
  · exact entry041Kills_sound h41 a t heq
  · exact entry040Kills_sound h40k h040 ha heq

/-- **Main theorem (Direction H closed-loop template, CubePair data form)**:
    assume
      * direction D's critical bound `OpenAIExplicitABCBound 1 3 C`,
      * sieve coverage `SieveCoverage C`,
      * Entry 040's Mordell theorem `Entry040NoMordell`;
    then no positive endpoint-equation data with a powerful middle term exists.
    Proof: direction D forces `(a * b)^2 < C`; the in-file unconditional closure theorem
    `no_powerfulMiddle_cubePair_below_coverage` then kills the data using the in-file
    soundness of Entries 030 and 041 and the Entry 040 hypothesis. -/
theorem no_powerfulMiddle_cubePair_of_coverage {C : Nat}
    (habc : P364EndpointCubePairFromOAI.OpenAIExplicitABCBound 1 3 C)
    (hcov : SieveCoverage C)
    (h040 : Entry040NoMordell) :
    ∀ a b s t : Nat, CubePairData a b s t → ¬ PowerfulMiddle a s := by
  intro a b s t hcp hmid
  rcases hcp with ⟨ha, hb, hs, ht, heq⟩
  have hdisc : (a * b) ^ 2 < C :=
    P364EndpointCubePairFromOAI.p364_cubePair_critical_exponent_disc_bound
      ha hb hs ht heq hmid habc
  exact no_powerfulMiddle_cubePair_below_coverage hcov h040 a b s t
    ⟨ha, hb, hs, ht, heq⟩ hmid hdisc

/-- **CubePairSolution corollary**: the same closed-loop conclusion for Entry 013's
    stronger `CubePairSolution` (squarefree, coprime, residue-class-restricted data). -/
theorem no_powerfulMiddle_cubePairSolution_of_coverage {C : Nat}
    (habc : P364EndpointCubePairFromOAI.OpenAIExplicitABCBound 1 3 C)
    (hcov : SieveCoverage C)
    (h040 : Entry040NoMordell) :
    ∀ a b s t : Nat, CubePairSolution a b s t → ¬ PowerfulMiddle a s := by
  intro a b s t hsol hmid
  exact no_powerfulMiddle_cubePair_of_coverage habc hcov h040 a b s t
    (cubePairSolution_to_data hsol) hmid

/-- **Triple-level closed-loop template**: under the Entry 013 forward reduction
    `h013` (proved in `lean/pell-descent/PellDescent.lean`, taken here as an explicit
    hypothesis), there is no triple of consecutive powerful numbers with `X > 1`. -/
theorem no_powerful_triple_of_coverage {C : Nat}
    (habc : P364EndpointCubePairFromOAI.OpenAIExplicitABCBound 1 3 C)
    (hcov : SieveCoverage C)
    (h040 : Entry040NoMordell)
    (h013 : ∀ X : Nat, 1 < X → Triple X →
      ∃ a b s t : Nat, CubePairSolution a b s t ∧ PowerfulMiddle a s) :
    ∀ X : Nat, ¬ (1 < X ∧ Triple X) := by
  intro X hX
  rcases h013 X hX.1 hX.2 with ⟨a, b, s, t, hsol, hmid⟩
  exact no_powerfulMiddle_cubePairSolution_of_coverage habc hcov h040 a b s t hsol hmid

/-! ### D.5 Consistency checks: all three kill predicates are inhabited -/

example : Entry041Kills 1 3 := ⟨3, SmallKernelLocalSieve.mem_b1_s3⟩

example : Entry041Kills 1 5 := ⟨5, SmallKernelLocalSieve.mem_b1_s5⟩

example : Entry041Kills 3 1 := ⟨9, SmallKernelLocalSieve.mem_b3_s1⟩

example : Entry040Kills 1 1 := ⟨rfl, rfl⟩

example : Entry030Kills 15 1 := ⟨3, by decide⟩

/-- Entry 030 soundness applied to the first certified pair `(a, b) = (15, 1)`. -/
example : ∀ s t : Nat, 1 ^ 3 * t ^ 2 ≠ 15 ^ 3 * s ^ 2 + 2 :=
  entry030Kills_sound (a := 15) (b := 1) ⟨3, by decide⟩

/-- Entry 041 soundness applied to the certified pair `(b, s) = (3, 1)`. -/
example : ∀ a t : Nat, 3 ^ 3 * t ^ 2 ≠ a ^ 3 * 1 ^ 2 + 2 :=
  entry041Kills_sound (b := 3) (s := 1) ⟨9, SmallKernelLocalSieve.mem_b3_s1⟩

end P364SieveClosureBridge

#print axioms P364SieveClosureBridge.entry030Kills_sound
#print axioms P364SieveClosureBridge.entry041Kills_sound
#print axioms P364SieveClosureBridge.entry040Kills_sound
#print axioms P364SieveClosureBridge.no_powerfulMiddle_cubePair_below_coverage
#print axioms P364SieveClosureBridge.no_powerfulMiddle_cubePair_of_coverage
#print axioms P364SieveClosureBridge.no_powerfulMiddle_cubePairSolution_of_coverage
#print axioms P364SieveClosureBridge.no_powerful_triple_of_coverage
