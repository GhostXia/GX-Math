/-
  P364SieveClosureBridge.lean
  ---------------------------
  Zero-dependency pure Lean 4.36.0 conditional proof module for Erdos Problem #364
  (Direction H: critical discriminant bound and an explicit coverage hypothesis.
  Coverage 6 is equivalent to the bounded exclusion goal, as proved at the end.)

  STATUS NOTICE:
  This file lives in `erdos-364/if/`. Its top-level template theorems are CONDITIONAL on:
    * `OpenAIExplicitABCBound 1 3 C` (external effective-abc hypothesis matching
      `OAI.NumberTheory.ABC.Effective.Main`, OpenAI, December 2026; unreviewed);
    * `SieveCoverage C` ... `SieveCoverage6 C`, the arithmetic coverage hypotheses that
      every powerful-middle CubePair datum below the direction-D discriminant bound
      `(a * b)^2 < C` is killed by one of the unconditional sieves.
  It does NOT claim an unconditional proof of Erdos Problem #364.

  Upgraded coverage (Section G; Section H adds Entry 059, coverage-3 and Entry 013):
  - `SieveCoverage2 C` adds the fourth kill relation Entry 043 (`(b, s) = (1, 7)`);
  - `Entry043Kills` and `entry043Kills_sound` prove the Entry 043 exclusion here;
  - the full body of `lean/pure/MordellB1S1Complete.lean` (Entry 040) is included, and
    `entry040NoMordell_proved : Entry040NoMordell` proves the former interface hypothesis;
  - the former `..._of_coverage` theorems taking `h040` are kept for compatibility.

  What this module checks inside its own kernel:
  1. FULL `erdos-364/if/P364EndpointCubePairFromOAI.lean` (Direction D):
     `p364_cubePair_critical_exponent_disc_bound` (`(a * b)^2 < C` at delta = 1/3).
  2. FULL `erdos-364/lean/pure/UnifiedGenusSieve.lean` (Entry 030): 93-pair list, `rfl`
     check, `certified_93_genus_eliminations`.
  3. FULL `erdos-364/lean/pure/SmallKernelLocalSieve.lean` (Entry 041): 338-pair list,
     `rfl` check, `small_kernel_batch_338`.
  4. FULL `erdos-364/lean/pure/B1S7Complete.lean` (Entry 043): `b1_s7_no_solution`.
  5. FULL `erdos-364/lean/pure/MordellB1S1Complete.lean` (Entry 040):
     `b1_s1_no_pos_solution`.
  6. FULL `erdos-364/lean/pure/B5S1Unconditional.lean` (Entry 059): `b5_s1_no_solution`.
  7. FULL `erdos-364/lean/pure/B29DescentBranches.lean` (Entry 060): the four
     `b29_s*_no_solution` theorems.
  8. FULL `erdos-364/lean/pure/B1InfiniteFamily.lean` (Entry 062): `b17_s1_no_solution`.
  All embedded copies are inside this file, so their certificates and main theorems are
  kernel-checked here with no imports.

  What remains an explicit interface hypothesis:
  - `OpenAIExplicitABCBound 1 3 C` (external OAI hypothesis, never proved here);
  - `SieveCoverage C` / `SieveCoverage2 C` / `SieveCoverage3 C` / `SieveCoverage4 C` /
    `SieveCoverage5 C` (coverage up to `sqrt C`);
  - `h013` only in old coverage/coverage2 templates; coverage3 proves Entry 013 in-file (no `h013`).

  Section I adds Entry 060, `Entry060Kills`, `SieveCoverage4` and its closed-loop
  theorems.  Section I.5 embeds Entry 062, adds `Entry062Kills` and
  `entry062Kills_sound`, and upgrades the closed-loop template to `SieveCoverage5`
  (with coverage-4 compatibility preserved).

  Main theorems (over standard axioms [propext, Classical.choice, Quot.sound]):
  - `no_powerfulMiddle_cubePair_below_coverage` / `..._coverage2`
  - `no_powerfulMiddle_cubePair_of_coverage` / `..._of_coverage2`
  - `no_powerfulMiddle_cubePairSolution_of_coverage` / `..._of_coverage2`
  - `no_powerful_triple_of_coverage` / `..._of_coverage2`
  - `entry043Kills_sound`, `entry040NoMordell_proved`

  Compatibility: the original interfaces of Sections A-D and the `h040`-taking
  templates are unchanged. -/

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


/-! ============================================================================
    SECTION E. Entry 043 (copied from `lean/pure/B1S7Complete.lean`):
    the `(b, s) = (1, 7)` branch has no integer solution.
    ============================================================================ -/

/-
  B1S7Complete.lean
  ----------------
  Entry 043: Complete solution of the `(b, s) = (1, 7)` branch of the
  Erdős 364 endpoint equation:
    `t^2 - 2 = 49 * a^3`.

  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  The file reuses the norm-Euclidean UFD structure of `Z[√2]` (Entry 026),
  unit reduction modulo cubes, and coprime perfect-power splitting. It proves:
  1. `t` is odd and `t^2 - 2 = 49 a^3` has `a ≠ 0`, `t % 7 = 3 ∨ t % 7 = 4`.
  2. Exactly one of the primes `3 + √2`, `3 - √2` over `7` divides `t + √2`,
     and in fact its square divides `t + √2`:
       `t + √2 = (3 + δ√2)^2 * γ`,  δ ∈ {1, -1}.
  3. `γ = ε * η^3` for a unit coset `ε ∈ {1, 1 + √2, -1 + √2}` and `η ∈ Z[√2]`.
  4. Writing `η = x + y√2` yields one of six explicit cubic Thue equations.
     Every one of them has no integer solution by a congruence modulo 9 or 7.
  5. Consequently the `(b, s) = (1, 7)` branch has no integer solution at all.

  Main theorems:
  - `b1_s7_no_solution`, `b1_s7_no_pos_solution`
  - `ZSqrt2.P_one_sq_dvd_of_mod_three`, `P_neg_one_sq_dvd_of_mod_four`
  - `ZSqrt2.gamma_cube_of_mod_three`, `gamma_cube_of_mod_four`
-/

namespace B1S7Complete

@[ext]
structure ZSqrt2 where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace ZSqrt2

def zero : ZSqrt2 := ⟨0, 0⟩
def one : ZSqrt2 := ⟨1, 0⟩
def eps : ZSqrt2 := ⟨1, 1⟩
def epsInv : ZSqrt2 := ⟨-1, 1⟩
def ofInt (n : Int) : ZSqrt2 := ⟨n, 0⟩
def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : ZSqrt2) : ZSqrt2 := ⟨-x.re, -x.im⟩
def sub (x y : ZSqrt2) : ZSqrt2 := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : ZSqrt2) : ZSqrt2 :=
  ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : ZSqrt2) : ZSqrt2 := ⟨x.re, -x.im⟩
def norm (x : ZSqrt2) : Int := x.re * x.re - 2 * x.im * x.im
def natNorm (x : ZSqrt2) : Nat := Int.natAbs (norm x)

def pow (x : ZSqrt2) : Nat → ZSqrt2
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero ZSqrt2 := ⟨zero⟩
instance : One ZSqrt2 := ⟨one⟩
instance : Add ZSqrt2 := ⟨add⟩
instance : Neg ZSqrt2 := ⟨neg⟩
instance : Sub ZSqrt2 := ⟨sub⟩
instance : Mul ZSqrt2 := ⟨mul⟩
instance : HPow ZSqrt2 Nat ZSqrt2 := ⟨pow⟩

local macro "zs2_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    Neg.neg, OfNat.ofNat, Zero.zero, One.one, mul, add, sub, neg, zero, one, conj, ofInt,
    eps, epsInv, norm] <;> grind))

theorem mul_comm (x y : ZSqrt2) : x * y = y * x := by zs2_ring
theorem mul_assoc (x y z : ZSqrt2) : (x * y) * z = x * (y * z) := by zs2_ring
theorem one_mul (x : ZSqrt2) : (1 : ZSqrt2) * x = x := by zs2_ring
theorem mul_one (x : ZSqrt2) : x * (1 : ZSqrt2) = x := by rw [mul_comm, one_mul]
theorem zero_mul (x : ZSqrt2) : (0 : ZSqrt2) * x = 0 := by zs2_ring
theorem mul_zero (x : ZSqrt2) : x * (0 : ZSqrt2) = 0 := by rw [mul_comm, zero_mul]
theorem mul_add (x y z : ZSqrt2) : x * (y + z) = x * y + x * z := by zs2_ring
theorem add_mul (x y z : ZSqrt2) : (x + y) * z = x * z + y * z := by zs2_ring
theorem mul_sub (x y z : ZSqrt2) : x * (y - z) = x * y - x * z := by zs2_ring
theorem sub_mul (x y z : ZSqrt2) : (x - y) * z = x * z - y * z := by zs2_ring
theorem add_comm (x y : ZSqrt2) : x + y = y + x := by zs2_ring
theorem sub_add_cancel (x y : ZSqrt2) : (x - y) + y = x := by zs2_ring
theorem ofInt_mul (a b : Int) : ofInt a * ofInt b = ofInt (a * b) := by zs2_ring

theorem ofInt_pow (a : Int) : ∀ n : Nat, (ofInt a) ^ n = ofInt (a ^ n)
  | 0 => by rw [Int.pow_zero]; rfl
  | n + 1 => by
    show pow (ofInt a) n * ofInt a = ofInt (a ^ (n + 1))
    have ih : pow (ofInt a) n = ofInt (a ^ n) := ofInt_pow a n
    rw [ih, ofInt_mul, Int.pow_succ]

theorem pow_zero (x : ZSqrt2) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZSqrt2) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZSqrt2) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]
theorem pow_two (x : ZSqrt2) : x ^ 2 = x * x := by rw [pow_succ, pow_one]
theorem pow_three (x : ZSqrt2) : x ^ 3 = x * x * x := by rw [pow_succ, pow_two]

theorem mul_pow (x y : ZSqrt2) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by rw [pow_zero, pow_zero, pow_zero, one_mul]
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow x y n]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc (y ^ n) x y, mul_comm (y ^ n) x, mul_assoc]

theorem norm_mul (x y : ZSqrt2) : norm (x * y) = norm x * norm y := by
  simp only [norm, HMul.hMul, Mul.mul, mul]
  grind

theorem natNorm_mul (x y : ZSqrt2) : natNorm (x * y) = natNorm x * natNorm y := by
  simp only [natNorm, norm_mul, Int.natAbs_mul]

theorem natNorm_one : natNorm 1 = 1 := rfl
theorem natNorm_zero : natNorm 0 = 0 := rfl

theorem mul_conj (x : ZSqrt2) : x * conj x = ofInt (norm x) := by zs2_ring

/-- Irrationality of `√2`: `a^2 = 2 b^2 → a = 0 ∧ b = 0`. -/
theorem sq_eq_two_sq_zero : ∀ (n : Nat) (a b : Int), Int.natAbs a = n →
    a * a = 2 * b * b → a = 0 ∧ b = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hna h
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by
        by_cases hb : b = 0
        · exact hb
        · exfalso
          have hpos : 0 < Int.natAbs b := Int.natAbs_pos.mpr hb
          have hbb : b * b = ((Int.natAbs b * Int.natAbs b : Nat) : Int) :=
            (Int.natAbs_mul_self (a := b)).symm
          have hgt : 0 < Int.natAbs b * Int.natAbs b := Nat.mul_pos hpos hpos
          have h2bb : 2 * b * b = 2 * (b * b) := by grind
          omega
      exact ⟨rfl, hb0⟩
    · have ha_even : a % 2 = 0 := by
        have hmod : (a * a) % 2 = 0 := by
          rw [h]; have : 2 * b * b = 2 * (b * b) := by grind
          rw [this, Int.mul_emod_right]
        rw [Int.mul_emod] at hmod
        have hr : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rcases hr with h0 | h1
        · exact h0
        · rw [h1] at hmod; simp at hmod
      let a' := a / 2
      have ha_eq : a = 2 * a' := by omega
      have hb_eq : b * b = 2 * a' * a' := by rw [ha_eq] at h; grind
      have hb_even : b % 2 = 0 := by
        have hmod : (b * b) % 2 = 0 := by
          rw [hb_eq]; have : 2 * a' * a' = 2 * (a' * a') := by grind
          rw [this, Int.mul_emod_right]
        rw [Int.mul_emod] at hmod
        have hr : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases hr with h0 | h1
        · exact h0
        · rw [h1] at hmod; simp at hmod
      let b' := b / 2
      have hb_eq2 : b = 2 * b' := by omega
      have hnew : a' * a' = 2 * b' * b' := by rw [hb_eq2] at hb_eq; grind
      have hlt : Int.natAbs a' < n := by
        have hpos : 0 < Int.natAbs a := Int.natAbs_pos.mpr ha0
        omega
      have ⟨ha'0, hb'0⟩ := ih (Int.natAbs a') hlt a' b' rfl hnew
      omega

theorem natNorm_eq_zero_iff (x : ZSqrt2) : natNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : norm x = 0 := Int.natAbs_eq_zero.mp h
    unfold norm at h0
    have ⟨hre, him⟩ := sq_eq_two_sq_zero (Int.natAbs x.re) x.re x.im rfl (by omega)
    ext <;> assumption
  · rintro rfl; rfl

theorem mul_eq_zero_iff (x y : ZSqrt2) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have hn : natNorm (x * y) = 0 := by rw [h]; rfl
    rw [natNorm_mul] at hn
    rcases Nat.mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((natNorm_eq_zero_iff x).mp hx)
    · exact Or.inr ((natNorm_eq_zero_iff y).mp hy)
  · rintro (rfl | rfl)
    · exact zero_mul y
    · exact mul_zero x

theorem mul_left_cancel {a b c : ZSqrt2} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h0 : a * (b - c) = 0 := by
    rw [mul_sub, h]
    ext <;> show _ - _ = 0 <;> omega
  rcases (mul_eq_zero_iff a (b - c)).mp h0 with ha0 | hbc
  · exact absurd ha0 ha
  · have h1 := sub_add_cancel b c
    rw [hbc] at h1
    ext
    · have := congrArg ZSqrt2.re h1; show b.re = c.re; exact this.symm.trans (Int.zero_add c.re)
    · have := congrArg ZSqrt2.im h1; show b.im = c.im; exact this.symm.trans (Int.zero_add c.im)

/-! ### 1.2 Divisibility, Units, and Norm-Euclidean Division -/

def Dvd (a b : ZSqrt2) : Prop := ∃ c : ZSqrt2, b = a * c
def IsUnit (u : ZSqrt2) : Prop := ∃ v : ZSqrt2, u * v = 1
def Coprime (a b : ZSqrt2) : Prop := ∀ d : ZSqrt2, Dvd d a → Dvd d b → IsUnit d
def Irred (p : ZSqrt2) : Prop :=
  1 < natNorm p ∧ ∀ a b : ZSqrt2, p = a * b → IsUnit a ∨ IsUnit b

theorem isUnit_iff_natNorm_eq_one (u : ZSqrt2) : IsUnit u ↔ natNorm u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have h : natNorm u * natNorm v = 1 := by rw [← natNorm_mul, hv]; rfl
    exact Nat.eq_one_of_mul_eq_one_right h
  · intro h
    have hnorm : norm u = 1 ∨ norm u = -1 := by unfold natNorm at h; omega
    rcases hnorm with h1 | hm1
    · refine ⟨conj u, ?_⟩; rw [mul_conj, h1]; rfl
    · refine ⟨neg (conj u), ?_⟩
      have hmul : u * neg (conj u) = neg (u * conj u) := by zs2_ring
      rw [hmul, mul_conj, hm1]; ext <;> decide

theorem isUnit_mul {u v : ZSqrt2} (hu : IsUnit u) (hv : IsUnit v) : IsUnit (u * v) := by
  rw [isUnit_iff_natNorm_eq_one] at hu hv ⊢
  rw [natNorm_mul, hu, hv]

theorem dvd_refl (a : ZSqrt2) : Dvd a a := ⟨1, (mul_one a).symm⟩
theorem dvd_trans {a b c : ZSqrt2} (h1 : Dvd a b) (h2 : Dvd b c) : Dvd a c := by
  rcases h1 with ⟨x, rfl⟩; rcases h2 with ⟨y, rfl⟩; exact ⟨x * y, mul_assoc a x y⟩
theorem dvd_mul_right (a b : ZSqrt2) : Dvd a (a * b) := ⟨b, rfl⟩
theorem dvd_mul_left (a b : ZSqrt2) : Dvd b (a * b) := ⟨a, mul_comm a b⟩
theorem dvd_add {d a b : ZSqrt2} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a + b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x + y, (mul_add d x y).symm⟩
theorem dvd_sub {d a b : ZSqrt2} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a - b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x - y, (mul_sub d x y).symm⟩
theorem natNorm_dvd_of_dvd {a b : ZSqrt2} (h : Dvd a b) : natNorm a ∣ natNorm b := by
  rcases h with ⟨c, rfl⟩; exact ⟨natNorm c, natNorm_mul a c⟩

def nearestDiv (n d : Int) : Int :=
  if 0 < d then (2 * n + d) / (2 * d)
  else (2 * (-n) + (-d)) / (2 * (-d))

theorem nearestDiv_spec (n d : Int) (hd : d ≠ 0) :
    Int.natAbs (2 * (n - nearestDiv n d * d)) ≤ Int.natAbs d := by
  unfold nearestDiv
  by_cases hpos : 0 < d
  · simp only [hpos, ite_true]
    have hrem_nn : 0 ≤ (2 * n + d) % (2 * d) := Int.emod_nonneg _ (by omega)
    have hrem_lt : (2 * n + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ (by omega)
    have hdiv : (2 * n + d) % (2 * d) + (2 * d) * ((2 * n + d) / (2 * d)) = 2 * n + d :=
      Int.emod_add_mul_ediv (2 * n + d) (2 * d)
    have hdiff : 2 * (n - (2 * n + d) / (2 * d) * d) = (2 * n + d) % (2 * d) - d := by grind
    omega
  · simp only [hpos, ite_false]
    have hrem_nn : 0 ≤ (2 * (-n) + (-d)) % (2 * (-d)) := Int.emod_nonneg _ (by omega)
    have hrem_lt : (2 * (-n) + (-d)) % (2 * (-d)) < 2 * (-d) := Int.emod_lt_of_pos _ (by omega)
    have hdiv : (2 * (-n) + (-d)) % (2 * (-d)) + (2 * (-d)) * ((2 * (-n) + (-d)) / (2 * (-d))) =
                2 * (-n) + (-d) :=
      Int.emod_add_mul_ediv (2 * (-n) + (-d)) (2 * (-d))
    have hdiff : 2 * (n - (2 * (-n) + (-d)) / (2 * (-d)) * d) =
                 (-d) - (2 * (-n) + (-d)) % (2 * (-d)) := by grind
    omega

/-- Norm-Euclidean division in `Z[√2]`. -/
theorem zsqrt2_euclid_div (α β : ZSqrt2) (hβ : β ≠ 0) :
    ∃ q r : ZSqrt2, α = β * q + r ∧ natNorm r < natNorm β := by
  let d := norm β
  have hd_ne : d ≠ 0 := by
    intro h0
    have : natNorm β = 0 := by unfold natNorm; change Int.natAbs d = 0; rw [h0]; rfl
    exact hβ ((natNorm_eq_zero_iff β).mp this)
  let prod := α * conj β
  let q1 := nearestDiv prod.re d
  let q2 := nearestDiv prod.im d
  let q : ZSqrt2 := ⟨q1, q2⟩
  let r : ZSqrt2 := α - β * q
  refine ⟨q, r, ?_, ?_⟩
  · rw [add_comm, sub_add_cancel]
  · have hr_conj : r * conj β = ⟨prod.re - q1 * d, prod.im - q2 * d⟩ := by
      have h1 : r * conj β = α * conj β - (β * q) * conj β := sub_mul α (β * q) (conj β)
      rw [h1]
      have h2 : (β * q) * conj β = q * ofInt d := by
        rw [mul_assoc, mul_comm q (conj β), ← mul_assoc, mul_conj, mul_comm]
      rw [h2]
      ext <;> simp only [HSub.hSub, Sub.sub, sub, HMul.hMul, Mul.mul, mul, ofInt, prod, q, d] <;> grind
    have h1 := nearestDiv_spec prod.re d hd_ne
    have h2 := nearestDiv_spec prod.im d hd_ne
    let u := 2 * (prod.re - q1 * d)
    let v := 2 * (prod.im - q2 * d)
    have h4norm : 4 * norm (r * conj β) = u * u - 2 * v * v := by
      rw [hr_conj]; simp only [norm, u, v]; grind
    have hu_sq : u * u ≤ d * d := by
      have hu_le : Int.natAbs u ≤ Int.natAbs d := h1
      have hnat := Nat.mul_le_mul hu_le hu_le
      have e1 : u * u = ((Int.natAbs u * Int.natAbs u : Nat) : Int) := (Int.natAbs_mul_self (a := u)).symm
      have e2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
      omega
    have hv_sq : v * v ≤ d * d := by
      have hv_le : Int.natAbs v ≤ Int.natAbs d := h2
      have hnat := Nat.mul_le_mul hv_le hv_le
      have e1 : v * v = ((Int.natAbs v * Int.natAbs v : Nat) : Int) := (Int.natAbs_mul_self (a := v)).symm
      have e2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
      omega
    have hu_nn : 0 ≤ u * u := by have := (Int.natAbs_mul_self (a := u)).symm; omega
    have hv_nn : 0 ≤ v * v := by have := (Int.natAbs_mul_self (a := v)).symm; omega
    have hbound : Int.natAbs (4 * norm (r * conj β)) ≤ 2 * (Int.natAbs d * Int.natAbs d) := by
      have ed2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
      have hv2 : 2 * v * v = 2 * (v * v) := by grind
      omega
    have h4eq : Int.natAbs (4 * norm (r * conj β)) = 4 * (natNorm r * Int.natAbs d) := by
      rw [Int.natAbs_mul]
      have hrc : Int.natAbs (norm (r * conj β)) = natNorm r * Int.natAbs d := by
        show natNorm (r * conj β) = natNorm r * Int.natAbs d
        rw [natNorm_mul]
        have hconj : natNorm (conj β) = Int.natAbs d := by
          unfold natNorm norm conj d
          have h1 : β.re * β.re - 2 * (-β.im) * (-β.im) = β.re * β.re - 2 * β.im * β.im := by grind
          rw [h1]; rfl
        rw [hconj]
      rw [hrc]; rfl
    have hd_pos : 0 < Int.natAbs d := Int.natAbs_pos.mpr hd_ne
    have hmul_lt : 4 * (natNorm r * Int.natAbs d) < 4 * (Int.natAbs d * Int.natAbs d) := by
      have : 0 < Int.natAbs d * Int.natAbs d := Nat.mul_pos hd_pos hd_pos
      omega
    have hlt1 : natNorm r * Int.natAbs d < Int.natAbs d * Int.natAbs d := by omega
    exact Nat.lt_of_mul_lt_mul_right hlt1

/-! ### 1.3 Bézout, Irreducible = Prime, and Coprime Cubic Splitting -/

theorem zsqrt2_bezout : ∀ (n : Nat) (a b : ZSqrt2), natNorm b = n →
    ∃ g u v : ZSqrt2, g = u * a + v * b ∧ Dvd g a ∧ Dvd g b := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hnb
    by_cases hb0 : b = 0
    · subst hb0
      refine ⟨a, 1, 0, ?_, dvd_refl a, ⟨0, (mul_zero a).symm⟩⟩
      rw [one_mul, zero_mul]; zs2_ring
    · rcases zsqrt2_euclid_div a b hb0 with ⟨q, r, heq, hlt⟩
      rw [hnb] at hlt
      rcases ih (natNorm r) hlt b r rfl with ⟨g, u, v, hguv, hgb, hgr⟩
      refine ⟨g, v, u - v * q, ?_, ?_, hgb⟩
      · have hr_eq : r = a - b * q := by rw [heq, add_comm]; zs2_ring
        rw [hguv, hr_eq, mul_sub, sub_mul]; zs2_ring
      · rw [heq]; exact dvd_add (dvd_trans hgb (dvd_mul_right b q)) hgr

theorem zsqrt2_coprime_bezout {a b : ZSqrt2} (hcop : Coprime a b) :
    ∃ u v : ZSqrt2, u * a + v * b = 1 := by
  rcases zsqrt2_bezout (natNorm b) a b rfl with ⟨g, u, v, hguv, hga, hgb⟩
  rcases hcop g hga hgb with ⟨w, hw⟩
  refine ⟨w * u, w * v, ?_⟩
  calc (w * u) * a + (w * v) * b
      = w * (u * a + v * b) := by rw [mul_add, mul_assoc, mul_assoc]
    _ = w * g := by rw [← hguv]
    _ = 1 := by rw [mul_comm, hw]

theorem zsqrt2_euclid_lemma {a b c : ZSqrt2} (hcop : Coprime a b) (h : Dvd a (b * c)) :
    Dvd a c := by
  rcases zsqrt2_coprime_bezout hcop with ⟨u, v, huv⟩
  rcases h with ⟨k, hk⟩
  refine ⟨u * c + v * k, ?_⟩
  calc c = 1 * c := (one_mul c).symm
    _ = (u * a + v * b) * c := by rw [huv]
    _ = u * a * c + v * (b * c) := by rw [add_mul]; congr 1; rw [mul_assoc]
    _ = u * a * c + v * (a * k) := by rw [hk]
    _ = a * (u * c + v * k) := by zs2_ring

theorem zsqrt2_coprime_of_irred_not_dvd {p a : ZSqrt2} (hp : Irred p) (hndvd : ¬ Dvd p a) :
    Coprime p a := by
  intro d hdp hda
  rcases hdp with ⟨c, hc⟩
  rcases hp.2 d c hc with hdu | hcu
  · exact hdu
  · exfalso
    rcases hcu with ⟨cInv, hcInv⟩
    have hpd : Dvd p d := ⟨cInv, by rw [hc, mul_assoc, hcInv, mul_one]⟩
    exact hndvd (dvd_trans hpd hda)

theorem zsqrt2_irred_dvd_mul {p a b : ZSqrt2} (hp : Irred p) (h : Dvd p (a * b)) :
    Dvd p a ∨ Dvd p b := by
  by_cases ha : Dvd p a
  · exact Or.inl ha
  · exact Or.inr (zsqrt2_euclid_lemma (zsqrt2_coprime_of_irred_not_dvd hp ha) h)

theorem zsqrt2_coprime_mul_left {a b c : ZSqrt2} (hab : Coprime a c) (hbc : Coprime b c) :
    Coprime (a * b) c := by
  intro d hdab hdc
  rcases zsqrt2_coprime_bezout hab with ⟨s1, t1, h1⟩
  rcases zsqrt2_coprime_bezout hbc with ⟨s2, t2, h2⟩
  have hprod : (s1 * s2) * (a * b) + (s1 * a * t2 + t1 * s2 * b + t1 * t2 * c) * c = 1 := by
    have : (s1 * a + t1 * c) * (s2 * b + t2 * c) = 1 := by rw [h1, h2, one_mul]
    rw [← this]; zs2_ring
  have hd1 : Dvd d 1 := by
    rw [← hprod]
    exact dvd_add (dvd_trans hdab (dvd_mul_left _ _)) (dvd_trans hdc (dvd_mul_left _ _))
  rcases hd1 with ⟨inv, hinv⟩
  exact ⟨inv, hinv.symm⟩

theorem zsqrt2_coprime_cube_left {a c : ZSqrt2} (hac : Coprime a c) : Coprime (a ^ 3) c := by
  rw [pow_three]
  exact zsqrt2_coprime_mul_left (zsqrt2_coprime_mul_left hac hac) hac

theorem zsqrt2_exists_irred_factor : ∀ (n : Nat) (z : ZSqrt2), natNorm z = n → 1 < n →
    ∃ p : ZSqrt2, Irred p ∧ Dvd p z := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hzn h1
    by_cases hirr : Irred z
    · exact ⟨z, hirr, dvd_refl z⟩
    · have hdecomp : ∃ a b : ZSqrt2, z = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
        apply Classical.byContradiction
        intro hno
        apply hirr
        refine ⟨by rw [hzn]; exact h1, fun a b hab => ?_⟩
        apply Classical.byContradiction
        intro hneither
        apply hno
        exact ⟨a, b, hab, fun ha => hneither (Or.inl ha), fun hb => hneither (Or.inr hb)⟩
      rcases hdecomp with ⟨a, b, hab, hna, hnb⟩
      have hna1 : natNorm a ≠ 1 := fun h => hna ((isUnit_iff_natNorm_eq_one a).mpr h)
      have hnb1 : natNorm b ≠ 1 := fun h => hnb ((isUnit_iff_natNorm_eq_one b).mpr h)
      have hmul : natNorm a * natNorm b = n := by rw [← natNorm_mul, ← hab, hzn]
      have hna0 : natNorm a ≠ 0 := by intro h0; rw [h0, Nat.zero_mul] at hmul; omega
      have hnb0 : natNorm b ≠ 0 := by intro h0; rw [h0, Nat.mul_zero] at hmul; omega
      have ha_gt1 : 1 < natNorm a := by omega
      have ha_lt : natNorm a < n := by
        have hb_ge2 : 2 ≤ natNorm b := by omega
        have := Nat.mul_le_mul_left (natNorm a) hb_ge2
        omega
      rcases ih (natNorm a) ha_lt a rfl ha_gt1 with ⟨p, hp, hpa⟩
      exact ⟨p, hp, dvd_trans hpa ⟨b, hab⟩⟩

theorem zsqrt2_coprime_of_dvd_left {a a' b : ZSqrt2} (hd : Dvd a' a) (hcop : Coprime a b) :
    Coprime a' b :=
  fun d hda' hdb => hcop d (dvd_trans hda' hd) hdb

/-- UFD coprime cubic splitting in `Z[√2]`. -/
theorem zsqrt2_coprime_mul_eq_cube :
    ∀ (n : Nat) (a b c : ZSqrt2), natNorm a = n → c ≠ 0 → Coprime a b → a * b = c ^ 3 →
      ∃ u α : ZSqrt2, IsUnit u ∧ a = u * α ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b c han hc0 hcop heq
    have ha0 : a ≠ 0 := by
      intro h; subst h; rw [zero_mul] at heq
      have : natNorm (c ^ 3) = 0 := by rw [← heq, natNorm_zero]
      rw [pow_three, natNorm_mul, natNorm_mul] at this
      have hc_n0 : natNorm c ≠ 0 := fun h0 => hc0 ((natNorm_eq_zero_iff c).mp h0)
      rcases Nat.mul_eq_zero.mp this with h1 | h2
      · rcases Nat.mul_eq_zero.mp h1 with h3 | h4 <;> exact hc_n0 (by assumption)
      · exact hc_n0 h2
    have han_pos : 0 < natNorm a := Nat.pos_of_ne_zero (fun h0 => ha0 ((natNorm_eq_zero_iff a).mp h0))
    by_cases ha1 : n = 1
    · refine ⟨a, 1, (isUnit_iff_natNorm_eq_one a).mpr (by omega), ?_⟩
      rw [pow_three, one_mul, one_mul, mul_one]
    · have hgt1 : 1 < n := by omega
      rcases zsqrt2_exists_irred_factor n a han hgt1 with ⟨p, hp, hpa⟩
      have hp0 : p ≠ 0 := by
        intro h; subst h; have := hp.1; rw [natNorm_zero] at this; omega
      have hpc3 : Dvd p (c ^ 3) := dvd_trans hpa ⟨b, heq.symm⟩
      have hpc : Dvd p c := by
        rw [pow_three] at hpc3
        rcases zsqrt2_irred_dvd_mul hp hpc3 with h2 | h1
        · rcases zsqrt2_irred_dvd_mul hp h2 with h1' | h1' <;> exact h1'
        · exact h1
      rcases hpc with ⟨c', hc'⟩
      have hp3_ab : Dvd (p ^ 3) (a * b) := ⟨c' ^ 3, by rw [heq, hc', mul_pow]⟩
      have hp_ndvd_b : ¬ Dvd p b := by
        intro hpb
        have hpu : IsUnit p := hcop p hpa hpb
        have h1 := (isUnit_iff_natNorm_eq_one p).mp hpu
        have := hp.1; omega
      have hp3_cop_b : Coprime (p ^ 3) b :=
        zsqrt2_coprime_cube_left (zsqrt2_coprime_of_irred_not_dvd hp hp_ndvd_b)
      have hp3_a : Dvd (p ^ 3) a := by
        rw [mul_comm] at hp3_ab
        exact zsqrt2_euclid_lemma hp3_cop_b hp3_ab
      rcases hp3_a with ⟨a', ha'⟩
      have hc'0 : c' ≠ 0 := by
        intro h0; subst h0; rw [mul_zero] at hc'; exact hc0 hc'
      have heq' : a' * b = c' ^ 3 := by
        have hp3_ne0 : p ^ 3 ≠ 0 := by
          rw [pow_three]
          intro h0
          rcases (mul_eq_zero_iff _ _).mp h0 with h2 | h1
          · rcases (mul_eq_zero_iff _ _).mp h2 with h | h <;> exact hp0 h
          · exact hp0 h1
        apply mul_left_cancel hp3_ne0
        calc p ^ 3 * (a' * b) = (p ^ 3 * a') * b := (mul_assoc _ _ _).symm
          _ = a * b := by rw [← ha']
          _ = c ^ 3 := heq
          _ = (p * c') ^ 3 := by rw [hc']
          _ = p ^ 3 * c' ^ 3 := mul_pow p c' 3
      have ha'_cop : Coprime a' b := zsqrt2_coprime_of_dvd_left ⟨p ^ 3, by rw [ha', mul_comm]⟩ hcop
      have ha'_lt : natNorm a' < n := by
        have hnm : natNorm a = natNorm (p ^ 3) * natNorm a' := by rw [ha', natNorm_mul]
        have hp3_gt1 : 1 < natNorm (p ^ 3) := by
          rw [pow_three, natNorm_mul, natNorm_mul]
          have := hp.1
          have h2 : 2 * 2 ≤ natNorm p * natNorm p := Nat.mul_le_mul (by omega) (by omega)
          have h3 : 4 * 2 ≤ (natNorm p * natNorm p) * natNorm p := Nat.mul_le_mul h2 (by omega)
          omega
        have ha'_pos : 0 < natNorm a' := by
          by_cases h0 : natNorm a' = 0
          · rw [h0, Nat.mul_zero] at hnm; omega
          · omega
        have := Nat.mul_le_mul_right (natNorm a') (by omega : 2 ≤ natNorm (p ^ 3))
        omega
      rcases ih (natNorm a') ha'_lt a' b c' rfl hc'0 ha'_cop heq' with ⟨u, α, hu, ha'_eq⟩
      refine ⟨u, p * α, hu, ?_⟩
      rw [ha', ha'_eq, mul_pow]
      rw [← mul_assoc, mul_comm (p ^ 3) u, mul_assoc]

/-! ### 1.4 Complete Unit Descent Modulo Cubes in `Z[√2]` -/

theorem eps_mul_inv : eps * epsInv = 1 := by ext <;> decide
theorem epsInv_mul : epsInv * eps = 1 := by ext <;> decide

theorem unit_step_eps_mod_cubes {ε0 c : ZSqrt2} (hε : ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) :
    ∃ ε1 c1 : ZSqrt2, (ε1 = 1 ∨ ε1 = eps ∨ ε1 = epsInv) ∧ (ε0 * c ^ 3) * eps = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * eps = (ε0 * eps) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) eps, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨eps, c, Or.inr (Or.inl rfl), by rw [one_mul]⟩
  · refine ⟨epsInv, eps * c, Or.inr (Or.inr rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1
  · exact ⟨1, c, Or.inl rfl, by rw [epsInv_mul]⟩

theorem unit_step_epsInv_mod_cubes {ε0 c : ZSqrt2} (hε : ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) :
    ∃ ε1 c1 : ZSqrt2, (ε1 = 1 ∨ ε1 = eps ∨ ε1 = epsInv) ∧ (ε0 * c ^ 3) * epsInv = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * epsInv = (ε0 * epsInv) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) epsInv, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨epsInv, c, Or.inr (Or.inr rfl), by rw [one_mul]⟩
  · exact ⟨1, c, Or.inl rfl, by rw [eps_mul_inv]⟩
  · refine ⟨eps, epsInv * c, Or.inr (Or.inl rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Helper: if `x > 0`, `y > 0`, `x^2 - 2 y^2 = ±1`, then either `(x, y) = (1, 1)` or `y < x < 2 y`. -/
private theorem pell2_pos_bounds {x y : Int} (hx : 0 < x) (hy : 0 < y)
    (hn : x * x - 2 * y * y = 1 ∨ x * x - 2 * y * y = -1) :
    (x = 1 ∧ y = 1) ∨ (y < x ∧ x < 2 * y) := by
  by_cases h1 : x = 1 ∧ y = 1
  · exact Or.inl h1
  · right
    have hgt : y < x := by
      by_cases hle : x ≤ y
      · exfalso
        have hsq : x * x ≤ y * y := Int.mul_le_mul hle hle (by omega) (by omega)
        have hyy : 1 ≤ y * y := Int.mul_le_mul (by omega : (1 : Int) ≤ y) (by omega : (1 : Int) ≤ y) (by decide) (by omega)
        have h2yy : 2 * y * y = 2 * (y * y) := by grind
        have hyy1 : y * y = 1 := by omega
        have hy1 : y = 1 := by
          have h1' : (y * y).natAbs = y.natAbs * y.natAbs := Int.natAbs_mul y y
          rw [hyy1] at h1'
          have := Nat.eq_one_of_mul_eq_one_right h1'.symm
          omega
        have hx1 : x = 1 := by omega
        exact h1 ⟨hx1, hy1⟩
      · omega
    have hlt : x < 2 * y := by
      by_cases hge : 2 * y ≤ x
      · exfalso
        have hsq : (2 * y) * (2 * y) ≤ x * x := Int.mul_le_mul hge hge (by omega) (by omega)
        have h4 : (2 * y) * (2 * y) = 4 * (y * y) := by grind
        have hyy : 1 ≤ y * y := Int.mul_le_mul (by omega : (1 : Int) ≤ y) (by omega : (1 : Int) ≤ y) (by decide) (by omega)
        have h2yy : 2 * y * y = 2 * (y * y) := by grind
        omega
      · omega
    exact ⟨hgt, hlt⟩

/-- Complete unit descent modulo cubes in `Z[√2]`:
    every unit `u` of `Z[√2]` has the form `u = ε_0 * c^3` with `ε_0 ∈ {1, 1 + √2, -1 + √2}`. -/
theorem zsqrt2_unit_mod_cubes_aux : ∀ (n : Nat) (u : ZSqrt2),
    Int.natAbs u.re + Int.natAbs u.im = n → IsUnit u →
    ∃ ε0 c : ZSqrt2, (ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) ∧ u = ε0 * c ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hsz hu
    have hn1 : u.re * u.re - 2 * u.im * u.im = 1 ∨ u.re * u.re - 2 * u.im * u.im = -1 := by
      have : Int.natAbs (norm u) = 1 := (isUnit_iff_natNorm_eq_one u).mp hu
      unfold norm at this; omega
    by_cases him0 : u.im = 0
    · have hre1 : u.re = 1 ∨ u.re = -1 := by
        rw [him0] at hn1
        have hsq : u.re * u.re = 1 := by have := int_sq_nonneg u.re; omega
        have h1 : (u.re * u.re).natAbs = u.re.natAbs * u.re.natAbs := Int.natAbs_mul u.re u.re
        rw [hsq] at h1
        have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
      rcases hre1 with hre | hre
      · exact ⟨1, 1, Or.inl rfl, by ext; exact hre; exact him0⟩
      · refine ⟨1, neg 1, Or.inl rfl, ?_⟩
        ext
        · rw [hre]; decide
        · rw [him0]; decide
    · by_cases hre0 : u.re = 0
      · exfalso
        rw [hre0] at hn1
        have hsq := int_sq_nonneg u.im
        have h2 : 2 * u.im * u.im = 2 * (u.im * u.im) := by grind
        omega
      · -- Both u.re ≠ 0 and u.im ≠ 0; handle the 4 sign quadrants cleanly
        by_cases hre_pos : 0 < u.re
        · by_cases him_pos : 0 < u.im
          · -- Quadrant (+, +): base (1, 1) = eps, else multiply by epsInv
            rcases pell2_pos_bounds hre_pos him_pos hn1 with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · exact ⟨eps, 1, Or.inr (Or.inl rfl), by ext; exact h1; exact h2⟩
            · let u' := u * epsInv
              have hu'_re : u'.re = 2 * u.im - u.re := by show u.re * (-1) + 2 * u.im * 1 = 2 * u.im - u.re; grind
              have hu'_im : u'.im = u.re - u.im := by show u.re * 1 + u.im * (-1) = u.re - u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨eps, epsInv_mul⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_eps_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (epsInv * eps) := by rw [epsInv_mul]
                _ = u' * eps := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * eps := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
          · -- Quadrant (+, -): base (1, -1) = epsInv * (-1)^3, else multiply by eps
            have him_neg : 0 < -u.im := by omega
            have hn' : u.re * u.re - 2 * (-u.im) * (-u.im) = 1 ∨ u.re * u.re - 2 * (-u.im) * (-u.im) = -1 := by
              have : 2 * (-u.im) * (-u.im) = 2 * u.im * u.im := by grind
              rw [this]; exact hn1
            rcases pell2_pos_bounds hre_pos him_neg hn' with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · refine ⟨epsInv, neg 1, Or.inr (Or.inr rfl), ?_⟩
              ext
              · rw [h1]; decide
              · have : u.im = -1 := by omega
                rw [this]; decide
            · let u' := u * eps
              have hu'_re : u'.re = u.re + 2 * u.im := by show u.re * 1 + 2 * u.im * 1 = u.re + 2 * u.im; grind
              have hu'_im : u'.im = u.re + u.im := by show u.re * 1 + u.im * 1 = u.re + u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨epsInv, eps_mul_inv⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_epsInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (eps * epsInv) := by rw [eps_mul_inv]
                _ = u' * epsInv := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * epsInv := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
        · have hre_neg : 0 < -u.re := by omega
          by_cases him_pos : 0 < u.im
          · -- Quadrant (-, +): base (-1, 1) = epsInv, else multiply by eps
            have hn' : (-u.re) * (-u.re) - 2 * u.im * u.im = 1 ∨ (-u.re) * (-u.re) - 2 * u.im * u.im = -1 := by
              have : (-u.re) * (-u.re) = u.re * u.re := by grind
              rw [this]; exact hn1
            rcases pell2_pos_bounds hre_neg him_pos hn' with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · exact ⟨epsInv, 1, Or.inr (Or.inr rfl), by ext; (show u.re = -1; omega); exact h2⟩
            · let u' := u * eps
              have hu'_re : u'.re = u.re + 2 * u.im := by show u.re * 1 + 2 * u.im * 1 = u.re + 2 * u.im; grind
              have hu'_im : u'.im = u.re + u.im := by show u.re * 1 + u.im * 1 = u.re + u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨epsInv, eps_mul_inv⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_epsInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (eps * epsInv) := by rw [eps_mul_inv]
                _ = u' * epsInv := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * epsInv := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
          · -- Quadrant (-, -): base (-1, -1) = eps * (-1)^3, else multiply by epsInv
            have him_neg : 0 < -u.im := by omega
            have hn' : (-u.re) * (-u.re) - 2 * (-u.im) * (-u.im) = 1 ∨
                       (-u.re) * (-u.re) - 2 * (-u.im) * (-u.im) = -1 := by
              have h1 : (-u.re) * (-u.re) = u.re * u.re := by grind
              have h2 : 2 * (-u.im) * (-u.im) = 2 * u.im * u.im := by grind
              rw [h1, h2]; exact hn1
            rcases pell2_pos_bounds hre_neg him_neg hn' with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · refine ⟨eps, neg 1, Or.inr (Or.inl rfl), ?_⟩
              ext
              · have : u.re = -1 := by omega
                rw [this]; decide
              · have : u.im = -1 := by omega
                rw [this]; decide
            · let u' := u * epsInv
              have hu'_re : u'.re = 2 * u.im - u.re := by show u.re * (-1) + 2 * u.im * 1 = 2 * u.im - u.re; grind
              have hu'_im : u'.im = u.re - u.im := by show u.re * 1 + u.im * (-1) = u.re - u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨eps, epsInv_mul⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_eps_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (epsInv * eps) := by rw [epsInv_mul]
                _ = u' * eps := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * eps := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep

theorem zsqrt2_unit_mod_cubes (u : ZSqrt2) (hu : IsUnit u) :
    ∃ ε0 c : ZSqrt2, (ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) ∧ u = ε0 * c ^ 3 :=
  zsqrt2_unit_mod_cubes_aux (Int.natAbs u.re + Int.natAbs u.im) u rfl hu

theorem zsqrt2_coprime_pow_left {a c : ZSqrt2} (hac : Coprime a c) :
    ∀ k : Nat, Coprime (a ^ k) c
  | 0 => by
    intro d hd _
    rcases hd with ⟨x, hx⟩
    exact ⟨x, hx.symm⟩
  | k + 1 => by
    rw [pow_succ]
    exact zsqrt2_coprime_mul_left (zsqrt2_coprime_pow_left hac k) hac

theorem zsqrt2_coprime_comm {a b : ZSqrt2} (h : Coprime a b) : Coprime b a :=
  fun d hdb hda => h d hda hdb

theorem zsqrt2_coprime_mul_eq_pow (k : Nat) :
    ∀ (n : Nat) (x y u z : ZSqrt2), natNorm z = n → 0 < n →
      IsUnit u → Coprime x y → x * y = u * z ^ (k + 1) →
      ∃ u1 w : ZSqrt2, IsUnit u1 ∧ x = u1 * w ^ (k + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y u z hnz hn0 hu hcop hxy
    by_cases hn1 : n = 1
    · have hzu : IsUnit z := (isUnit_iff_natNorm_eq_one z).mpr (by omega)
      have hzk : IsUnit (z ^ (k + 1)) := by
        have hall : ∀ m : Nat, IsUnit (z ^ m) := by
          intro m; induction m with
          | zero => exact ⟨1, one_mul 1⟩
          | succ m' ihm => rw [pow_succ]; exact isUnit_mul ihm hzu
        exact hall (k + 1)
      have hxyu : IsUnit (x * y) := by rw [hxy]; exact isUnit_mul hu hzk
      rcases hxyu with ⟨w, hw⟩
      have hxu : IsUnit x := ⟨y * w, by rw [← mul_assoc, hw]⟩
      refine ⟨x, 1, hxu, ?_⟩
      have h1k : ∀ m : Nat, (1 : ZSqrt2) ^ m = 1 := by
        intro m; induction m with
        | zero => rfl
        | succ m' ihm => rw [pow_succ, ihm, one_mul]
      rw [h1k (k + 1), mul_one]
    · have hgt1 : 1 < n := by omega
      rcases zsqrt2_exists_irred_factor n z hnz hgt1 with ⟨p, hp, ⟨z', hz'⟩⟩
      have hpk_ne0 : p ^ (k + 1) ≠ 0 := by
        intro h0
        have hnp : natNorm (p ^ (k + 1)) = 0 := by rw [h0]; rfl
        have hpos : ∀ m : Nat, 0 < natNorm (p ^ m) := by
          intro m; induction m with
          | zero => simp [pow_zero, natNorm_one]
          | succ m' ihm => rw [pow_succ, natNorm_mul]; exact Nat.mul_pos ihm (by have := hp.1; omega)
        have := hpos (k + 1); omega
      have hprod : natNorm p * natNorm z' = n := by rw [← natNorm_mul, ← hz', hnz]
      have hz'_pos : 0 < natNorm z' := by
        by_cases h0 : natNorm z' = 0
        · rw [h0, Nat.mul_zero] at hprod; omega
        · omega
      have hz'_lt : natNorm z' < n := by
        have : 2 * natNorm z' ≤ natNorm p * natNorm z' := Nat.mul_le_mul_right _ hp.1
        omega
      have hpk_dvd : Dvd (p ^ (k + 1)) (x * y) := by
        refine ⟨u * z' ^ (k + 1), ?_⟩
        rw [hxy, hz', mul_pow]
        rw [← mul_assoc u (p ^ (k + 1)) (z' ^ (k + 1)), mul_comm u (p ^ (k + 1)),
            mul_assoc (p ^ (k + 1)) u (z' ^ (k + 1))]
      have hp_dvd_xy : Dvd p (x * y) := dvd_trans (dvd_mul_left (p ^ k) p) hpk_dvd
      rcases zsqrt2_irred_dvd_mul hp hp_dvd_xy with hpx | hpy
      · -- p ∣ x, so ¬ p ∣ y (since Coprime x y), hence Coprime (p^(k+1)) y, hence p^(k+1) ∣ x
        have hnp_y : ¬ Dvd p y := by
          intro hpy'
          have hpu : IsUnit p := hcop p hpx hpy'
          have : natNorm p = 1 := (isUnit_iff_natNorm_eq_one p).mp hpu
          have := hp.1; omega
        have hcop_pk_y : Coprime (p ^ (k + 1)) y :=
          zsqrt2_coprime_pow_left (zsqrt2_coprime_of_irred_not_dvd hp hnp_y) (k + 1)
        have hpk_dvd_x : Dvd (p ^ (k + 1)) x := by
          rw [mul_comm] at hpk_dvd
          exact zsqrt2_euclid_lemma hcop_pk_y hpk_dvd
        rcases hpk_dvd_x with ⟨x', hx'⟩
        have hxy' : x' * y = u * z' ^ (k + 1) := by
          apply mul_left_cancel hpk_ne0
          calc p ^ (k + 1) * (x' * y) = (p ^ (k + 1) * x') * y := (mul_assoc _ _ _).symm
            _ = x * y := by rw [← hx']
            _ = u * (p * z') ^ (k + 1) := by rw [hxy, hz']
            _ = u * (p ^ (k + 1) * z' ^ (k + 1)) := by rw [mul_pow]
            _ = p ^ (k + 1) * (u * z' ^ (k + 1)) := by
                rw [← mul_assoc, mul_comm u (p ^ (k + 1)), mul_assoc]
        have hcop' : Coprime x' y :=
          zsqrt2_coprime_of_dvd_left ⟨p ^ (k + 1), by rw [hx', mul_comm]⟩ hcop
        rcases ih (natNorm z') hz'_lt x' y u z' rfl hz'_pos hu hcop' hxy' with ⟨u1, w, hu1, hw⟩
        refine ⟨u1, p * w, hu1, ?_⟩
        rw [hx', hw, mul_pow]
        rw [← mul_assoc (p ^ (k + 1)) u1 (w ^ (k + 1)), mul_comm (p ^ (k + 1)) u1,
            mul_assoc u1 (p ^ (k + 1)) (w ^ (k + 1))]
      · -- p ∣ y, so ¬ p ∣ x, hence Coprime (p^(k+1)) x, hence p^(k+1) ∣ y
        have hnp_x : ¬ Dvd p x := by
          intro hpx'
          have hpu : IsUnit p := hcop p hpx' hpy
          have : natNorm p = 1 := (isUnit_iff_natNorm_eq_one p).mp hpu
          have := hp.1; omega
        have hcop_pk_x : Coprime (p ^ (k + 1)) x :=
          zsqrt2_coprime_pow_left (zsqrt2_coprime_of_irred_not_dvd hp hnp_x) (k + 1)
        have hpk_dvd_y : Dvd (p ^ (k + 1)) y := zsqrt2_euclid_lemma hcop_pk_x hpk_dvd
        rcases hpk_dvd_y with ⟨y', hy'⟩
        have hxy' : x * y' = u * z' ^ (k + 1) := by
          apply mul_left_cancel hpk_ne0
          calc p ^ (k + 1) * (x * y') = x * (p ^ (k + 1) * y') := by
                rw [← mul_assoc, mul_comm (p ^ (k + 1)) x, mul_assoc]
            _ = x * y := by rw [← hy']
            _ = u * (p * z') ^ (k + 1) := by rw [hxy, hz']
            _ = u * (p ^ (k + 1) * z' ^ (k + 1)) := by rw [mul_pow]
            _ = p ^ (k + 1) * (u * z' ^ (k + 1)) := by
                rw [← mul_assoc, mul_comm u (p ^ (k + 1)), mul_assoc]
        have hcop' : Coprime x y' :=
          zsqrt2_coprime_comm (zsqrt2_coprime_of_dvd_left ⟨p ^ (k + 1), by rw [hy', mul_comm]⟩
            (zsqrt2_coprime_comm hcop))
        exact ih (natNorm z') hz'_lt x y' u z' rfl hz'_pos hu hcop' hxy'

/-- For odd `t`, `⟨t, 1⟩` and `⟨t, -1⟩` are coprime in `Z[√2]`. -/
theorem coprime_t_sqrt2 {t : Int} (ht : t % 2 = 1) :
    Coprime ⟨t, 1⟩ (conj ⟨t, 1⟩) := by
  let α : ZSqrt2 := ⟨t, 1⟩
  intro d hd1 hd2
  have hd_diff : Dvd d ⟨0, 2⟩ := by
    have heq : α - conj α = ⟨0, 2⟩ := by zs2_ring
    rw [← heq]
    exact dvd_sub hd1 hd2
  have hdvd8 : natNorm d ∣ 8 := by
    have h := natNorm_dvd_of_dvd hd_diff
    have hn8 : natNorm ⟨0, 2⟩ = 8 := by decide
    rwa [hn8] at h
  have hdvd_α : natNorm d ∣ natNorm α := natNorm_dvd_of_dvd hd1
  have hα_odd : natNorm α % 2 = 1 := by
    have h1 : norm α % 2 = 1 := by
      unfold norm α
      let q := t / 2
      have htq : t = 2 * q + 1 := by omega
      have : t * t - 2 * 1 * 1 = 2 * (2 * q * q + 2 * q - 1) + 1 := by rw [htq]; grind
      rw [this, Int.mul_add_emod_self_left]; decide
    unfold natNorm
    have h2 : ((norm α).natAbs : Int) = norm α ∨ ((norm α).natAbs : Int) = -norm α := by omega
    rcases h2 with heq | heq <;> omega
  have hd_eq1 : natNorm d = 1 := by
    have hle := Nat.le_of_dvd (by decide) hdvd8
    have hpos : 0 < natNorm d := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0] at hdvd8; rcases hdvd8 with ⟨k, hk⟩; simp at hk)
    have hcases : natNorm d = 1 ∨ natNorm d = 2 ∨ natNorm d = 3 ∨ natNorm d = 4 ∨
                  natNorm d = 5 ∨ natNorm d = 6 ∨ natNorm d = 7 ∨ natNorm d = 8 := by omega
    rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact h1
    · rw [h2] at hdvd_α; rcases hdvd_α with ⟨k, hk⟩; omega
    · rw [h3] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h4] at hdvd_α; rcases hdvd_α with ⟨k, hk⟩; omega
    · rw [h5] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h6] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h7] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h8] at hdvd_α; rcases hdvd_α with ⟨k, hk⟩; omega
  exact (isUnit_iff_natNorm_eq_one d).mpr hd_eq1


/-! ### 2. Prime 7 arithmetic and the two primes over 7 -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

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

/-- The two prime elements `3 + δ√2` over `7`. -/
def P (δ : Int) : ZSqrt2 := ⟨3, δ⟩

@[simp] theorem norm_P_one : norm (P 1) = 7 := by decide
@[simp] theorem natNorm_P_one : natNorm (P 1) = 7 := by decide
@[simp] theorem norm_P_neg_one : norm (P (-1)) = 7 := by decide
@[simp] theorem natNorm_P_neg_one : natNorm (P (-1)) = 7 := by decide

theorem P_one_mul_P_neg_one : P 1 * P (-1) = ofInt 7 := by decide
theorem P_neg_one_mul_P_one : P (-1) * P 1 = ofInt 7 := by decide

theorem P_sub_P_neg_one : P 1 - P (-1) = (⟨0, 2⟩ : ZSqrt2) := by decide

/-- The two prime elements over `7` are coprime. -/
theorem coprime_P_one_P_neg_one : Coprime (P 1) (P (-1)) := by
  intro d hd1 hd2
  have hdiff : Dvd d (⟨0, 2⟩ : ZSqrt2) := by
    rw [← P_sub_P_neg_one]
    exact dvd_sub hd1 hd2
  have h8 : natNorm d ∣ 8 := by
    have := natNorm_dvd_of_dvd hdiff
    have hnd : natNorm (⟨0, 2⟩ : ZSqrt2) = 8 := by decide
    rwa [hnd] at this
  have h7 : natNorm d ∣ 7 := by
    have := natNorm_dvd_of_dvd hd1
    rwa [natNorm_P_one] at this
  have hg : natNorm d ∣ Nat.gcd 7 8 := Nat.dvd_gcd h7 h8
  have hg1 : Nat.gcd 7 8 = 1 := by decide
  rw [hg1] at hg
  exact (isUnit_iff_natNorm_eq_one d).mpr (Nat.dvd_one.mp hg)

/-- `7` is prime in `Int`. -/
theorem seven_dvd_mul_int {x y : Int} (h : (7 : Int) ∣ x * y) : (7 : Int) ∣ x ∨ (7 : Int) ∣ y :=
  prime_dvd_mul_int isPrime7 h

/-- If `7` divides the norm of `q ∈ Z[√2]`, then one of the two primes over `7`
    divides `q`. This is an explicit mod-7 computation. -/
theorem P_dvd_or_P_neg_dvd_of_norm_dvd_seven (q : ZSqrt2)
    (h7 : (7 : Int) ∣ norm q) : Dvd (P 1) q ∨ Dvd (P (-1)) q := by
  rcases q with ⟨u, v⟩
  unfold norm at h7
  have hprod : (7 : Int) ∣ (u - 3 * v) * (u + 3 * v) := by
    have he : (u - 3 * v) * (u + 3 * v) = (u * u - 2 * v * v) - 7 * (v * v) := by grind
    rw [he]
    exact Int.dvd_sub h7 (Int.dvd_mul_right 7 (v * v))
  rcases seven_dvd_mul_int hprod with h | h
  · rcases h with ⟨k, hk⟩
    refine Or.inl ⟨⟨v + 3 * k, -k⟩, ?_⟩
    unfold P
    zs2_ring
  · rcases h with ⟨k, hk⟩
    refine Or.inr ⟨⟨3 * k - v, k⟩, ?_⟩
    unfold P
    zs2_ring

/-- No integer `t` makes `7` divide `t + √2` (coefficient `1` obstructs it). -/
theorem not_seven_dvd_t_sqrt2 (t : Int) : ¬ Dvd (ofInt 7) (⟨t, 1⟩ : ZSqrt2) := by
  intro h
  rcases h with ⟨w, hw⟩
  have h := congrArg im hw
  have him2 : (1 : Int) = (mul (ofInt 7) w).im := h
  simp only [ofInt, mul] at him2
  have him3 : (1 : Int) = 7 * w.im + 0 * w.re := him2
  rw [Int.zero_mul, Int.add_zero] at him3
  omega

/-- If both primes over `7` divide `x`, then `7` itself divides `x`. -/
theorem dvd_ofInt_seven_of_dvd_P_both {x : ZSqrt2}
    (h1 : Dvd (P 1) x) (h2 : Dvd (P (-1)) x) : Dvd (ofInt 7) x := by
  rcases h2 with ⟨w, hw⟩
  have h1w : Dvd (P 1) w := by
    have h1' : Dvd (P 1) (P (-1) * w) := by
      rw [← hw]
      exact h1
    exact zsqrt2_euclid_lemma coprime_P_one_P_neg_one h1'
  rcases h1w with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  rw [hw, hv]
  rw [← mul_assoc, P_neg_one_mul_P_one]


/-! ### 3. Parity, nonzero `a`, and `t` modulo `7` -/

theorem pow_emod_int (x : Int) (n : Nat) (m : Int) : x ^ n % m = (x % m) ^ n % m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, Int.mul_emod, ih, Int.emod_emod, ← Int.mul_emod]

theorem sq_ne_two (t : Int) : t ^ 2 ≠ 2 := by
  intro h
  have h4 : t ^ 2 % 4 = 2 := by rw [h]; decide
  rw [pow_emod_int t 2 4] at h4
  have ht : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases ht with h0 | h1 | h2 | h3
  · rw [h0] at h4; exact absurd h4 (by decide)
  · rw [h1] at h4; exact absurd h4 (by decide)
  · rw [h2] at h4; exact absurd h4 (by decide)
  · rw [h3] at h4; exact absurd h4 (by decide)

/-- Any solution of `t^2 - 2 = 49 a^3` has `t` odd. -/
theorem b1s7_t_odd {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3) : t % 2 = 1 := by
  rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with ht | ht
  · exfalso
    let q := t / 2
    have htq : t = 2 * q := by
      have := Int.emod_add_mul_ediv t 2
      rw [ht] at this
      omega
    have hL : (t ^ 2 - 2) % 4 = 2 := by
      have h : t ^ 2 - 2 = 4 * (q * q - 1) + 2 := by
        rw [htq]; simp [Int.pow_succ, Int.pow_zero]; grind
      rw [h, Int.mul_add_emod_self_left]
      decide
    have hR : (49 * a ^ 3) % 4 = 2 := by rw [← heq]; exact hL
    have hRred : (49 * a ^ 3) % 4 = (a % 4) ^ 3 % 4 := by
      rw [Int.mul_emod, pow_emod_int a 3 4, show (49 : Int) % 4 = 1 by decide,
        Int.one_mul, Int.emod_emod]
    rw [hRred] at hR
    have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases ha with h0 | h1 | h2 | h3
    · rw [h0] at hR; exact absurd hR (by decide)
    · rw [h1] at hR; exact absurd hR (by decide)
    · rw [h2] at hR; exact absurd hR (by decide)
    · rw [h3] at hR; exact absurd hR (by decide)
  · exact ht

/-- Any solution of `t^2 - 2 = 49 a^3` has `a ≠ 0`. -/
theorem b1s7_a_ne_zero {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3) : a ≠ 0 := by
  intro ha
  have ht2 : t ^ 2 = 2 := by
    rw [ha] at heq
    simp at heq
    omega
  exact sq_ne_two t ht2

/-- Any solution of `t^2 - 2 = 49 a^3` has `t ≡ 3` or `4` modulo `7`. -/
theorem b1s7_t_mod7 {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3) :
    t % 7 = 3 ∨ t % 7 = 4 := by
  have h7 : (7 : Int) ∣ t ^ 2 - 2 := by
    rw [heq]
    refine ⟨7 * a ^ 3, ?_⟩
    grind
  have h0 : (t ^ 2 - 2) % 7 = 0 := Int.emod_eq_zero_of_dvd h7
  have hred : (t ^ 2 - 2) % 7 = ((t % 7) ^ 2 - 2) % 7 := by
    rw [Int.sub_emod, Int.sub_emod, pow_emod_int t 2 7, Int.emod_emod, Int.emod_emod, ← Int.sub_emod]
  rw [hred] at h0
  have ht : t % 7 = 0 ∨ t % 7 = 1 ∨ t % 7 = 2 ∨ t % 7 = 3 ∨ t % 7 = 4 ∨
      t % 7 = 5 ∨ t % 7 = 6 := by omega
  rcases ht with h | h | h | h | h | h | h
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · left; exact h
  · right; exact h
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)

/-! ### 4. Which prime over `7` divides `t ± √2` -/

theorem P_one_dvd_add_of_mod_three {t : Int} (ht : t % 7 = 3) :
    Dvd (P 1) (⟨t, 1⟩ : ZSqrt2) := by
  let k := t / 7
  have htk : t = 7 * k + 3 := by
    have := Int.emod_add_mul_ediv t 7
    rw [ht] at this
    omega
  refine ⟨⟨3 * k + 1, -k⟩, ?_⟩
  unfold P
  zs2_ring

theorem P_neg_one_dvd_sub_of_mod_three {t : Int} (ht : t % 7 = 3) :
    Dvd (P (-1)) (⟨t, -1⟩ : ZSqrt2) := by
  let k := t / 7
  have htk : t = 7 * k + 3 := by
    have := Int.emod_add_mul_ediv t 7
    rw [ht] at this
    omega
  refine ⟨⟨3 * k + 1, k⟩, ?_⟩
  unfold P
  zs2_ring

theorem P_neg_one_dvd_add_of_mod_four {t : Int} (ht : t % 7 = 4) :
    Dvd (P (-1)) (⟨t, 1⟩ : ZSqrt2) := by
  let k := t / 7
  have htk : t = 7 * k + 4 := by
    have := Int.emod_add_mul_ediv t 7
    rw [ht] at this
    omega
  refine ⟨⟨3 * k + 2, k + 1⟩, ?_⟩
  unfold P
  zs2_ring

theorem P_one_dvd_sub_of_mod_four {t : Int} (ht : t % 7 = 4) :
    Dvd (P 1) (⟨t, -1⟩ : ZSqrt2) := by
  let k := t / 7
  have htk : t = 7 * k + 4 := by
    have := Int.emod_add_mul_ediv t 7
    rw [ht] at this
    omega
  refine ⟨⟨3 * k + 2, -(k + 1)⟩, ?_⟩
  unfold P
  zs2_ring

/-! ### 5. The square of the prime over `7` divides `t + √2` -/

/-- For `t ≡ 3 (mod 7)`, `(3 + √2)^2` divides `t + √2`. -/
theorem P_one_sq_dvd_of_mod_three {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3)
    (ht7 : t % 7 = 3) :
    ∃ γ : ZSqrt2, (⟨t, 1⟩ : ZSqrt2) = (P 1) ^ 2 * γ := by
  obtain ⟨q, hq⟩ := P_one_dvd_add_of_mod_three ht7
  have hnorm : norm q = 7 * a ^ 3 := by
    have hn := congrArg norm hq
    have hL : norm (⟨t, 1⟩ : ZSqrt2) = t ^ 2 - 2 := by
      simp [norm, Int.pow_succ, Int.pow_zero]
    have hR : norm (P 1 * q) = 7 * norm q := by rw [norm_mul, norm_P_one]
    rw [hL, heq, hR] at hn
    omega
  have h7dvd : (7 : Int) ∣ norm q := ⟨a ^ 3, hnorm⟩
  rcases P_dvd_or_P_neg_dvd_of_norm_dvd_seven q h7dvd with hq1 | hq2
  · rcases hq1 with ⟨γ, hγ⟩
    refine ⟨γ, ?_⟩
    rw [hq, hγ, ← mul_assoc, ← pow_two]
  · exfalso
    rcases hq2 with ⟨w, hw⟩
    have h7x : Dvd (ofInt 7) (⟨t, 1⟩ : ZSqrt2) := by
      refine ⟨w, ?_⟩
      rw [hq, hw, ← mul_assoc, P_one_mul_P_neg_one]
    exact not_seven_dvd_t_sqrt2 t h7x

/-- For `t ≡ 4 (mod 7)`, `(3 - √2)^2` divides `t + √2`. -/
theorem P_neg_one_sq_dvd_of_mod_four {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3)
    (ht7 : t % 7 = 4) :
    ∃ γ : ZSqrt2, (⟨t, 1⟩ : ZSqrt2) = (P (-1)) ^ 2 * γ := by
  obtain ⟨q, hq⟩ := P_neg_one_dvd_add_of_mod_four ht7
  have hnorm : norm q = 7 * a ^ 3 := by
    have hn := congrArg norm hq
    have hL : norm (⟨t, 1⟩ : ZSqrt2) = t ^ 2 - 2 := by
      simp [norm, Int.pow_succ, Int.pow_zero]
    have hR : norm (P (-1) * q) = 7 * norm q := by rw [norm_mul, norm_P_neg_one]
    rw [hL, heq, hR] at hn
    omega
  have h7dvd : (7 : Int) ∣ norm q := ⟨a ^ 3, hnorm⟩
  rcases P_dvd_or_P_neg_dvd_of_norm_dvd_seven q h7dvd with hq1 | hq2
  · exfalso
    rcases hq1 with ⟨w, hw⟩
    have h7x : Dvd (ofInt 7) (⟨t, 1⟩ : ZSqrt2) := by
      refine ⟨w, ?_⟩
      rw [hq, hw, ← mul_assoc, P_neg_one_mul_P_one]
    exact not_seven_dvd_t_sqrt2 t h7x
  · rcases hq2 with ⟨γ, hγ⟩
    refine ⟨γ, ?_⟩
    rw [hq, hγ, ← mul_assoc, ← pow_two]


/-! ### 6. Removing the square of the prime over `7`: the residual is a cube -/

theorem P_one_sq_mul_P_neg_one_sq : (P 1) ^ 2 * (P (-1)) ^ 2 = ofInt 49 := by decide

theorem P_one_sq_ne_zero : (P 1) ^ 2 ≠ 0 := by
  intro h
  have hn : natNorm ((P 1) ^ 2) = 49 := by
    rw [pow_two, natNorm_mul, natNorm_P_one]
  have h0 : natNorm ((P 1) ^ 2) = 0 := by rw [h]; rfl
  omega

theorem P_neg_one_sq_ne_zero : (P (-1)) ^ 2 ≠ 0 := by
  intro h
  have hn : natNorm ((P (-1)) ^ 2) = 49 := by
    rw [pow_two, natNorm_mul, natNorm_P_neg_one]
  have h0 : natNorm ((P (-1)) ^ 2) = 0 := by rw [h]; rfl
  omega

/-- For `t ≡ 3 (mod 7)` and `t + √2 = (3 + √2)^2 γ`, the residual `γ` is a unit
    times a cube. -/
theorem gamma_cube_of_mod_three {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3)
    (ht7 : t % 7 = 3) (γ : ZSqrt2)
    (hγ : (⟨t, 1⟩ : ZSqrt2) = (P 1) ^ 2 * γ) :
    ∃ ε η : ZSqrt2, (ε = 1 ∨ ε = eps ∨ ε = epsInv) ∧ γ = ε * η ^ 3 := by
  have ht_odd : t % 2 = 1 := b1s7_t_odd heq
  have ha_ne : a ≠ 0 := b1s7_a_ne_zero heq
  let y0 : ZSqrt2 := ⟨t, -1⟩
  have hP2_dvd : Dvd (P (-1)) y0 := P_neg_one_dvd_sub_of_mod_three ht7
  have hcop_t : Coprime (⟨t, 1⟩ : ZSqrt2) y0 := coprime_t_sqrt2 ht_odd
  have hcop_γ_y0 : Coprime γ y0 := by
    intro d hdγ hdy0
    apply hcop_t d
    · rcases hdγ with ⟨c, hc⟩
      refine ⟨(P 1) ^ 2 * c, ?_⟩
      rw [hγ, hc]
      zs2_ring
    · exact hdy0
  have hcop_γ_P2 : Coprime γ (P (-1)) := by
    intro d hdγ hdP2
    exact hcop_γ_y0 d hdγ (dvd_trans hdP2 hP2_dvd)
  have hcop_γ_y0_comm : Coprime y0 γ := zsqrt2_coprime_comm hcop_γ_y0
  have hcop_γ_P2_comm : Coprime (P (-1)) γ := zsqrt2_coprime_comm hcop_γ_P2
  have hcop_prod0 : Coprime (P (-1) * y0) γ :=
    zsqrt2_coprime_mul_left hcop_γ_P2_comm hcop_γ_y0_comm
  have hcop_prod : Coprime γ (P (-1) * y0) := zsqrt2_coprime_comm hcop_prod0
  have hconj : (⟨t, 1⟩ : ZSqrt2) * y0 = ofInt (49 * a ^ 3) := by
    have hm := mul_conj (⟨t, 1⟩ : ZSqrt2)
    have hnorm : norm (⟨t, 1⟩ : ZSqrt2) = 49 * a ^ 3 := by
      rw [show norm (⟨t, 1⟩ : ZSqrt2) = t ^ 2 - 2 by simp [norm, Int.pow_succ, Int.pow_zero]]
      exact heq
    rw [hnorm] at hm
    simpa [conj, y0] using hm
  have hprod : (P 1) ^ 2 * (γ * y0) = (P 1) ^ 2 * ((P (-1)) ^ 2 * ofInt (a ^ 3)) := by
    rw [← mul_assoc, ← hγ, hconj, ← ofInt_mul, ← mul_assoc, P_one_sq_mul_P_neg_one_sq]
  have hγy : γ * y0 = (P (-1)) ^ 2 * ofInt (a ^ 3) :=
    mul_left_cancel P_one_sq_ne_zero hprod
  let z : ZSqrt2 := P (-1) * ofInt a
  have hz_ne : z ≠ 0 := by
    intro hz
    have hzero := (mul_eq_zero_iff (P (-1)) (ofInt a)).mp hz
    rcases hzero with hP | ha0
    · exact absurd hP (by decide)
    · have : a = 0 := by
        have hre := congrArg re ha0
        have h0 : (0 : ZSqrt2).re = 0 := by decide
        rw [h0] at hre
        exact hre
      exact ha_ne this
  have hz_pos : 0 < natNorm z := by
    by_cases h0 : natNorm z = 0
    · exact absurd ((natNorm_eq_zero_iff z).mp h0) hz_ne
    · omega
  have hcube : γ * (P (-1) * y0) = (1 : ZSqrt2) * z ^ 3 := by
    have hmain : γ * (P (-1) * y0) = (P (-1) * ofInt a) ^ 3 := by
      calc γ * (P (-1) * y0) = (γ * y0) * P (-1) := by zs2_ring
        _ = ((P (-1)) ^ 2 * ofInt (a ^ 3)) * P (-1) := by rw [hγy]
        _ = ((P (-1)) ^ 2 * (ofInt a) ^ 3) * P (-1) := by rw [ofInt_pow]
        _ = (P (-1)) ^ 3 * (ofInt a) ^ 3 := by
          rw [show (P (-1)) ^ 2 = P (-1) * P (-1) from pow_two _,
            show (P (-1)) ^ 3 = P (-1) * P (-1) * P (-1) from pow_three _]
          calc ((P (-1) * P (-1)) * (ofInt a) ^ 3) * P (-1)
              = (P (-1) * P (-1)) * ((ofInt a) ^ 3 * P (-1)) := mul_assoc _ _ _
            _ = (P (-1) * P (-1)) * (P (-1) * (ofInt a) ^ 3) := by
                rw [mul_comm ((ofInt a) ^ 3) (P (-1))]
            _ = ((P (-1) * P (-1)) * P (-1)) * (ofInt a) ^ 3 := by rw [← mul_assoc]
        _ = (P (-1) * ofInt a) ^ 3 := by rw [mul_pow]
    rw [one_mul]
    exact hmain
  have h1u : IsUnit (1 : ZSqrt2) := ⟨1, one_mul 1⟩
  rcases zsqrt2_coprime_mul_eq_pow 2 (natNorm z) γ (P (-1) * y0) 1 z
      rfl hz_pos h1u hcop_prod hcube with ⟨u1, w, hu1, hγu⟩
  rcases zsqrt2_unit_mod_cubes u1 hu1 with ⟨ε, c, hε, hu1eq⟩
  refine ⟨ε, c * w, hε, ?_⟩
  rw [hγu, hu1eq, mul_pow]
  zs2_ring

/-- For `t ≡ 4 (mod 7)` and `t + √2 = (3 - √2)^2 γ`, the residual `γ` is a unit
    times a cube. -/
theorem gamma_cube_of_mod_four {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3)
    (ht7 : t % 7 = 4) (γ : ZSqrt2)
    (hγ : (⟨t, 1⟩ : ZSqrt2) = (P (-1)) ^ 2 * γ) :
    ∃ ε η : ZSqrt2, (ε = 1 ∨ ε = eps ∨ ε = epsInv) ∧ γ = ε * η ^ 3 := by
  have ht_odd : t % 2 = 1 := b1s7_t_odd heq
  have ha_ne : a ≠ 0 := b1s7_a_ne_zero heq
  let y0 : ZSqrt2 := ⟨t, -1⟩
  have hP1_dvd : Dvd (P 1) y0 := P_one_dvd_sub_of_mod_four ht7
  have hcop_t : Coprime (⟨t, 1⟩ : ZSqrt2) y0 := coprime_t_sqrt2 ht_odd
  have hcop_γ_y0 : Coprime γ y0 := by
    intro d hdγ hdy0
    apply hcop_t d
    · rcases hdγ with ⟨c, hc⟩
      refine ⟨(P (-1)) ^ 2 * c, ?_⟩
      rw [hγ, hc]
      zs2_ring
    · exact hdy0
  have hcop_γ_P1 : Coprime γ (P 1) := by
    intro d hdγ hdP1
    exact hcop_γ_y0 d hdγ (dvd_trans hdP1 hP1_dvd)
  have hcop_γ_y0_comm : Coprime y0 γ := zsqrt2_coprime_comm hcop_γ_y0
  have hcop_γ_P1_comm : Coprime (P 1) γ := zsqrt2_coprime_comm hcop_γ_P1
  have hcop_prod0 : Coprime (P 1 * y0) γ :=
    zsqrt2_coprime_mul_left hcop_γ_P1_comm hcop_γ_y0_comm
  have hcop_prod : Coprime γ (P 1 * y0) := zsqrt2_coprime_comm hcop_prod0
  have hconj : (⟨t, 1⟩ : ZSqrt2) * y0 = ofInt (49 * a ^ 3) := by
    have hm := mul_conj (⟨t, 1⟩ : ZSqrt2)
    have hnorm : norm (⟨t, 1⟩ : ZSqrt2) = 49 * a ^ 3 := by
      rw [show norm (⟨t, 1⟩ : ZSqrt2) = t ^ 2 - 2 by simp [norm, Int.pow_succ, Int.pow_zero]]
      exact heq
    rw [hnorm] at hm
    simpa [conj, y0] using hm
  have hprod : (P (-1)) ^ 2 * (γ * y0) =
      (P (-1)) ^ 2 * ((P 1) ^ 2 * ofInt (a ^ 3)) := by
    rw [← mul_assoc, ← hγ, hconj, ← ofInt_mul, ← mul_assoc]
    rw [show (P (-1)) ^ 2 * (P 1) ^ 2 = ofInt 49 by decide]
  have hγy : γ * y0 = (P 1) ^ 2 * ofInt (a ^ 3) :=
    mul_left_cancel P_neg_one_sq_ne_zero hprod
  let z : ZSqrt2 := P 1 * ofInt a
  have hz_ne : z ≠ 0 := by
    intro hz
    have hzero := (mul_eq_zero_iff (P 1) (ofInt a)).mp hz
    rcases hzero with hP | ha0
    · exact absurd hP (by decide)
    · have : a = 0 := by
        have hre := congrArg re ha0
        have h0 : (0 : ZSqrt2).re = 0 := by decide
        rw [h0] at hre
        exact hre
      exact ha_ne this
  have hz_pos : 0 < natNorm z := by
    by_cases h0 : natNorm z = 0
    · exact absurd ((natNorm_eq_zero_iff z).mp h0) hz_ne
    · omega
  have hcube : γ * (P 1 * y0) = (1 : ZSqrt2) * z ^ 3 := by
    have hmain : γ * (P 1 * y0) = (P 1 * ofInt a) ^ 3 := by
      calc γ * (P 1 * y0) = (γ * y0) * P 1 := by zs2_ring
        _ = ((P 1) ^ 2 * ofInt (a ^ 3)) * P 1 := by rw [hγy]
        _ = ((P 1) ^ 2 * (ofInt a) ^ 3) * P 1 := by rw [ofInt_pow]
        _ = (P 1) ^ 3 * (ofInt a) ^ 3 := by
          rw [show (P 1) ^ 2 = P 1 * P 1 from pow_two _,
            show (P 1) ^ 3 = P 1 * P 1 * P 1 from pow_three _]
          calc ((P 1 * P 1) * (ofInt a) ^ 3) * P 1
              = (P 1 * P 1) * ((ofInt a) ^ 3 * P 1) := mul_assoc _ _ _
            _ = (P 1 * P 1) * (P 1 * (ofInt a) ^ 3) := by
                rw [mul_comm ((ofInt a) ^ 3) (P 1)]
            _ = ((P 1 * P 1) * P 1) * (ofInt a) ^ 3 := by rw [← mul_assoc]
        _ = (P 1 * ofInt a) ^ 3 := by rw [mul_pow]
    rw [one_mul]
    exact hmain
  have h1u : IsUnit (1 : ZSqrt2) := ⟨1, one_mul 1⟩
  rcases zsqrt2_coprime_mul_eq_pow 2 (natNorm z) γ (P 1 * y0) 1 z
      rfl hz_pos h1u hcop_prod hcube with ⟨u1, w, hu1, hγu⟩
  rcases zsqrt2_unit_mod_cubes u1 hu1 with ⟨ε, c, hε, hu1eq⟩
  refine ⟨ε, c * w, hε, ?_⟩
  rw [hγu, hu1eq, mul_pow]
  zs2_ring



/-! ### 7. Expanding the cube: six cubic Thue forms -/

def formA (x y : Int) : Int := 6 * x ^ 3 + 33 * x ^ 2 * y + 36 * x * y ^ 2 + 22 * y ^ 3
def formB (x y : Int) : Int := 17 * x ^ 3 + 69 * x ^ 2 * y + 102 * x * y ^ 2 + 46 * y ^ 3
def formC (x y : Int) : Int := 5 * x ^ 3 + 3 * x ^ 2 * y + 30 * x * y ^ 2 + 2 * y ^ 3

theorem cube_coords (x y : Int) :
    (⟨x, y⟩ : ZSqrt2) ^ 3 = ⟨x ^ 3 + 6 * x * y ^ 2, 3 * x ^ 2 * y + 2 * y ^ 3⟩ := by
  rw [pow_three]
  ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul] <;> grind

theorem P_one_sq : (P 1) ^ 2 = (⟨11, 6⟩ : ZSqrt2) := by decide
theorem P_neg_one_sq : (P (-1)) ^ 2 = (⟨11, -6⟩ : ZSqrt2) := by decide

theorem im_P1_sq_eps1 (x y : Int) :
    ((P 1) ^ 2 * (1 : ZSqrt2) * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formA x y := by
  rw [P_one_sq, cube_coords, mul_one]
  unfold formA
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_P1_sq_eps (x y : Int) :
    ((P 1) ^ 2 * eps * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formB x y := by
  rw [P_one_sq, cube_coords]
  unfold eps formB
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_P1_sq_epsInv (x y : Int) :
    ((P 1) ^ 2 * epsInv * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formC x y := by
  rw [P_one_sq, cube_coords]
  unfold epsInv formC
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_Pm1_sq_eps1 (x y : Int) :
    ((P (-1)) ^ 2 * (1 : ZSqrt2) * (⟨x, y⟩ : ZSqrt2) ^ 3).im = -(formA x (-y)) := by
  rw [P_neg_one_sq, cube_coords, mul_one]
  unfold formA
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_Pm1_sq_eps (x y : Int) :
    ((P (-1)) ^ 2 * eps * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formC x (-y) := by
  rw [P_neg_one_sq, cube_coords]
  unfold eps formC
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_Pm1_sq_epsInv (x y : Int) :
    ((P (-1)) ^ 2 * epsInv * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formB x (-y) := by
  rw [P_neg_one_sq, cube_coords]
  unfold epsInv formB
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind


/-! ### 8. Local obstructions on the six cubic Thue forms -/

/-- `formA x y` is never `1` or `-1` modulo `9`. -/
theorem formA_mod9_ne (x y : Int) : formA x y % 9 ≠ 1 ∧ formA x y % 9 ≠ 8 := by
  have hred : formA x y % 9 = formA (x % 9) (y % 9) % 9 := by
    unfold formA
    simp only [Int.pow_succ, Int.pow_zero, Int.mul_emod, Int.add_emod, Int.emod_emod]
  rw [hred]
  have hxr : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨
      x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  have hyr : y % 9 = 0 ∨ y % 9 = 1 ∨ y % 9 = 2 ∨ y % 9 = 3 ∨ y % 9 = 4 ∨
      y % 9 = 5 ∨ y % 9 = 6 ∨ y % 9 = 7 ∨ y % 9 = 8 := by omega
  rcases hxr with hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
    rw [hx] <;>
    rcases hyr with hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
    rw [hy] <;> decide

/-- `formB x y` is never `1` modulo `7`. -/
theorem formB_mod7_ne (x y : Int) : formB x y % 7 ≠ 1 := by
  have hred : formB x y % 7 = formB (x % 7) (y % 7) % 7 := by
    unfold formB
    simp only [Int.pow_succ, Int.pow_zero, Int.mul_emod, Int.add_emod, Int.emod_emod]
  rw [hred]
  have hxr : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨
      x % 7 = 5 ∨ x % 7 = 6 := by omega
  have hyr : y % 7 = 0 ∨ y % 7 = 1 ∨ y % 7 = 2 ∨ y % 7 = 3 ∨ y % 7 = 4 ∨
      y % 7 = 5 ∨ y % 7 = 6 := by omega
  rcases hxr with hx | hx | hx | hx | hx | hx | hx <;>
    rw [hx] <;>
    rcases hyr with hy | hy | hy | hy | hy | hy | hy <;>
    rw [hy] <;> decide

/-- `formC x y` is never `1` modulo `7`. -/
theorem formC_mod7_ne (x y : Int) : formC x y % 7 ≠ 1 := by
  have hred : formC x y % 7 = formC (x % 7) (y % 7) % 7 := by
    unfold formC
    simp only [Int.pow_succ, Int.pow_zero, Int.mul_emod, Int.add_emod, Int.emod_emod]
  rw [hred]
  have hxr : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨
      x % 7 = 5 ∨ x % 7 = 6 := by omega
  have hyr : y % 7 = 0 ∨ y % 7 = 1 ∨ y % 7 = 2 ∨ y % 7 = 3 ∨ y % 7 = 4 ∨
      y % 7 = 5 ∨ y % 7 = 6 := by omega
  rcases hxr with hx | hx | hx | hx | hx | hx | hx <;>
    rw [hx] <;>
    rcases hyr with hy | hy | hy | hy | hy | hy | hy <;>
    rw [hy] <;> decide

/-! ### 9. Complete solution of the `(b, s) = (1, 7)` branch -/

/-- **Main Theorem (Entry 043)**: the equation `t^2 - 2 = 49 a^3` has no integer solution
    `(a, t)` whatsoever. In particular the `(b, s) = (1, 7)` branch of the Erdős 364
    endpoint equation is empty. -/
theorem b1_s7_no_solution (a t : Int) : t ^ 2 - 2 ≠ 49 * a ^ 3 := by
  intro heq
  have ht7 := b1s7_t_mod7 heq
  rcases ht7 with ht7 | ht7
  · obtain ⟨γ, hγ⟩ := P_one_sq_dvd_of_mod_three heq ht7
    obtain ⟨ε, η, hε, hγε⟩ := gamma_cube_of_mod_three heq ht7 γ hγ
    rcases η with ⟨x, y⟩
    have hEq : (⟨t, 1⟩ : ZSqrt2) = (P 1) ^ 2 * ε * (⟨x, y⟩ : ZSqrt2) ^ 3 := by
      rw [hγ, hγε, ← mul_assoc]
    have him : ((P 1) ^ 2 * ε * (⟨x, y⟩ : ZSqrt2) ^ 3).im = 1 := by
      rw [← hEq]
    rcases hε with hε | hε | hε
    · rw [hε] at him
      have hA : formA x y = 1 := by
        rw [← im_P1_sq_eps1 x y]
        exact him
      have hmod : formA x y % 9 = 1 := by rw [hA]; decide
      exact (formA_mod9_ne x y).1 hmod
    · rw [hε] at him
      have hB : formB x y = 1 := by
        rw [← im_P1_sq_eps x y]
        exact him
      have hmod : formB x y % 7 = 1 := by rw [hB]; decide
      exact formB_mod7_ne x y hmod
    · rw [hε] at him
      have hC : formC x y = 1 := by
        rw [← im_P1_sq_epsInv x y]
        exact him
      have hmod : formC x y % 7 = 1 := by rw [hC]; decide
      exact formC_mod7_ne x y hmod
  · obtain ⟨γ, hγ⟩ := P_neg_one_sq_dvd_of_mod_four heq ht7
    obtain ⟨ε, η, hε, hγε⟩ := gamma_cube_of_mod_four heq ht7 γ hγ
    rcases η with ⟨x, y⟩
    have hEq : (⟨t, 1⟩ : ZSqrt2) = (P (-1)) ^ 2 * ε * (⟨x, y⟩ : ZSqrt2) ^ 3 := by
      rw [hγ, hγε, ← mul_assoc]
    have him : ((P (-1)) ^ 2 * ε * (⟨x, y⟩ : ZSqrt2) ^ 3).im = 1 := by
      rw [← hEq]
    rcases hε with hε | hε | hε
    · rw [hε] at him
      have hA : -(formA x (-y)) = 1 := by
        rw [← im_Pm1_sq_eps1 x y]
        exact him
      have hA' : formA x (-y) = -1 := by omega
      have hmod : formA x (-y) % 9 = 8 := by rw [hA']; decide
      exact (formA_mod9_ne x (-y)).2 hmod
    · rw [hε] at him
      have hC : formC x (-y) = 1 := by
        rw [← im_Pm1_sq_eps x y]
        exact him
      have hmod : formC x (-y) % 7 = 1 := by rw [hC]; decide
      exact formC_mod7_ne x (-y) hmod
    · rw [hε] at him
      have hB : formB x (-y) = 1 := by
        rw [← im_Pm1_sq_epsInv x y]
        exact him
      have hmod : formB x (-y) % 7 = 1 := by rw [hB]; decide
      exact formB_mod7_ne x (-y) hmod

end ZSqrt2

/-- Root-level alias of the main theorem: `t^2 - 2 = 49 a^3` has no integer solution. -/
theorem b1_s7_no_solution (a t : Int) : t ^ 2 - 2 ≠ 49 * a ^ 3 :=
  ZSqrt2.b1_s7_no_solution a t

/-- No positive `a` and integer `t` satisfy `t^2 = 49 a^3 + 2`. -/
theorem b1_s7_no_pos_solution {a t : Int} (_ha : 0 < a) : t ^ 2 ≠ 49 * a ^ 3 + 2 := by
  intro h
  exact ZSqrt2.b1_s7_no_solution a t (by omega)

#print axioms B1S7Complete.b1_s7_no_solution
#print axioms B1S7Complete.ZSqrt2.b1_s7_no_solution
#print axioms B1S7Complete.b1_s7_no_pos_solution
#print axioms B1S7Complete.ZSqrt2.b1s7_t_odd
#print axioms B1S7Complete.ZSqrt2.b1s7_a_ne_zero
#print axioms B1S7Complete.ZSqrt2.b1s7_t_mod7
#print axioms B1S7Complete.ZSqrt2.P_one_sq_dvd_of_mod_three
#print axioms B1S7Complete.ZSqrt2.P_neg_one_sq_dvd_of_mod_four
#print axioms B1S7Complete.ZSqrt2.gamma_cube_of_mod_three
#print axioms B1S7Complete.ZSqrt2.gamma_cube_of_mod_four
#print axioms B1S7Complete.ZSqrt2.formA_mod9_ne
#print axioms B1S7Complete.ZSqrt2.formB_mod7_ne
#print axioms B1S7Complete.ZSqrt2.formC_mod7_ne

end B1S7Complete


/-! ============================================================================
    SECTION F. Entry 040 (copied from `lean/pure/MordellB1S1Complete.lean`):
    complete solution of Mordell's equation `t^2 - 2 = a^3`.
    ============================================================================ -/

/-
  Entry 040: Complete Unconditional Solution of Mordell's Equation `t^2 - 2 = a^3`
  (The `b = 1, s = 1` Branch of the Erdős 364 Endpoint Equation `b^3 t^2 = a^3 s^2 + 2`)

  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Mathematical architecture:
  1. Part 1 (`ZSqrt2`): Norm-Euclidean UFD + coprime cubic splitting + unit descent modulo cubes
     (`ε_0 ∈ {1, 1 + √2, -1 + √2}`). Parity mod 4 forces `t` odd, making `t + √2` and `t - √2`
     coprime in `Z[√2]`. Eliminating `ε_0 = 1` and unifying `ε_0 = ±1 + √2` reduces
     `t^2 - 2 = a^3` to the single cubic Thue equation `x^3 + 3 x v^2 - 2 v^3 = 1`.
  2. Part 2 (`ZAlpha`, `α^3 + 3α - 2 = 0`, discriminant `-216`, unit rank 1):
     Pure-integer Cholesky sum-of-squares fundamental unit theorem (`zalpha_unit_is_pow`)
     at `t_0 = 31/52` (`S = 5408`, `D = 35331`), proving every norm-1 unit is `u^n` or
     `(u⁻¹)^(n+1)` for `u = 1 - α - α^2`, `u⁻¹ = 17 + 3α + 5α^2`.
  3. Part 3 (Negative powers & Skolem 3-adic):
     All negative powers `(u⁻¹)^(n+1)` have strictly positive coordinates (`c > 0`), and
     for positive powers `u^3 = 1 + 3 γ` (`γ = 8 - 11α - 5α^2`), Skolem's 3-adic method
     proves `(u^n).c = 0 ↔ n = 0`, yielding `x = 1, v = 0`, hence `a = -1, t = ±1`.

  Main theorems (all verified over standard axioms `[propext, Classical.choice, Quot.sound]`):
  - `mordell_t2_sub_2_eq_a3_iff (a t : Int) : t ^ 2 - 2 = a ^ 3 ↔ a = -1 ∧ (t = 1 ∨ t = -1)`
  - `b1_s1_no_pos_solution {a t : Int} (ha : 0 < a) : t ^ 2 ≠ a ^ 3 + 2`
-/

namespace MordellB1S1Complete

/-! ============================================================================
    PART 1: Norm-Euclidean UFD & Cubic Reduction in `Z[√2]`
    ============================================================================ -/

@[ext]
structure ZSqrt2 where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace ZSqrt2

def zero : ZSqrt2 := ⟨0, 0⟩
def one : ZSqrt2 := ⟨1, 0⟩
def eps : ZSqrt2 := ⟨1, 1⟩
def epsInv : ZSqrt2 := ⟨-1, 1⟩
def ofInt (n : Int) : ZSqrt2 := ⟨n, 0⟩
def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : ZSqrt2) : ZSqrt2 := ⟨-x.re, -x.im⟩
def sub (x y : ZSqrt2) : ZSqrt2 := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : ZSqrt2) : ZSqrt2 :=
  ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : ZSqrt2) : ZSqrt2 := ⟨x.re, -x.im⟩
def norm (x : ZSqrt2) : Int := x.re * x.re - 2 * x.im * x.im
def natNorm (x : ZSqrt2) : Nat := Int.natAbs (norm x)

def pow (x : ZSqrt2) : Nat → ZSqrt2
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero ZSqrt2 := ⟨zero⟩
instance : One ZSqrt2 := ⟨one⟩
instance : Add ZSqrt2 := ⟨add⟩
instance : Neg ZSqrt2 := ⟨neg⟩
instance : Sub ZSqrt2 := ⟨sub⟩
instance : Mul ZSqrt2 := ⟨mul⟩
instance : HPow ZSqrt2 Nat ZSqrt2 := ⟨pow⟩

local macro "zs2_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    Neg.neg, OfNat.ofNat, Zero.zero, One.one, mul, add, sub, neg, zero, one, conj, ofInt,
    eps, epsInv, norm] <;> grind))

theorem mul_comm (x y : ZSqrt2) : x * y = y * x := by zs2_ring
theorem mul_assoc (x y z : ZSqrt2) : (x * y) * z = x * (y * z) := by zs2_ring
theorem one_mul (x : ZSqrt2) : (1 : ZSqrt2) * x = x := by zs2_ring
theorem mul_one (x : ZSqrt2) : x * (1 : ZSqrt2) = x := by rw [mul_comm, one_mul]
theorem zero_mul (x : ZSqrt2) : (0 : ZSqrt2) * x = 0 := by zs2_ring
theorem mul_zero (x : ZSqrt2) : x * (0 : ZSqrt2) = 0 := by rw [mul_comm, zero_mul]
theorem mul_add (x y z : ZSqrt2) : x * (y + z) = x * y + x * z := by zs2_ring
theorem add_mul (x y z : ZSqrt2) : (x + y) * z = x * z + y * z := by zs2_ring
theorem mul_sub (x y z : ZSqrt2) : x * (y - z) = x * y - x * z := by zs2_ring
theorem sub_mul (x y z : ZSqrt2) : (x - y) * z = x * z - y * z := by zs2_ring
theorem add_comm (x y : ZSqrt2) : x + y = y + x := by zs2_ring
theorem sub_add_cancel (x y : ZSqrt2) : (x - y) + y = x := by zs2_ring
theorem ofInt_mul (a b : Int) : ofInt a * ofInt b = ofInt (a * b) := by zs2_ring

theorem ofInt_pow (a : Int) : ∀ n : Nat, (ofInt a) ^ n = ofInt (a ^ n)
  | 0 => by rw [Int.pow_zero]; rfl
  | n + 1 => by
    show pow (ofInt a) n * ofInt a = ofInt (a ^ (n + 1))
    have ih : pow (ofInt a) n = ofInt (a ^ n) := ofInt_pow a n
    rw [ih, ofInt_mul, Int.pow_succ]

theorem pow_zero (x : ZSqrt2) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZSqrt2) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZSqrt2) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]
theorem pow_two (x : ZSqrt2) : x ^ 2 = x * x := by rw [pow_succ, pow_one]
theorem pow_three (x : ZSqrt2) : x ^ 3 = x * x * x := by rw [pow_succ, pow_two]

theorem mul_pow (x y : ZSqrt2) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by rw [pow_zero, pow_zero, pow_zero, one_mul]
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow x y n]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc (y ^ n) x y, mul_comm (y ^ n) x, mul_assoc]

theorem norm_mul (x y : ZSqrt2) : norm (x * y) = norm x * norm y := by
  simp only [norm, HMul.hMul, Mul.mul, mul]
  grind

theorem natNorm_mul (x y : ZSqrt2) : natNorm (x * y) = natNorm x * natNorm y := by
  simp only [natNorm, norm_mul, Int.natAbs_mul]

theorem natNorm_one : natNorm 1 = 1 := rfl
theorem natNorm_zero : natNorm 0 = 0 := rfl

theorem mul_conj (x : ZSqrt2) : x * conj x = ofInt (norm x) := by zs2_ring

/-- Irrationality of `√2`: `a^2 = 2 b^2 → a = 0 ∧ b = 0`. -/
theorem sq_eq_two_sq_zero : ∀ (n : Nat) (a b : Int), Int.natAbs a = n →
    a * a = 2 * b * b → a = 0 ∧ b = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hna h
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by
        by_cases hb : b = 0
        · exact hb
        · exfalso
          have hpos : 0 < Int.natAbs b := Int.natAbs_pos.mpr hb
          have hbb : b * b = ((Int.natAbs b * Int.natAbs b : Nat) : Int) :=
            (Int.natAbs_mul_self (a := b)).symm
          have hgt : 0 < Int.natAbs b * Int.natAbs b := Nat.mul_pos hpos hpos
          have h2bb : 2 * b * b = 2 * (b * b) := by grind
          omega
      exact ⟨rfl, hb0⟩
    · have ha_even : a % 2 = 0 := by
        have hmod : (a * a) % 2 = 0 := by
          rw [h]; have : 2 * b * b = 2 * (b * b) := by grind
          rw [this, Int.mul_emod_right]
        rw [Int.mul_emod] at hmod
        have hr : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rcases hr with h0 | h1
        · exact h0
        · rw [h1] at hmod; simp at hmod
      let a' := a / 2
      have ha_eq : a = 2 * a' := by omega
      have hb_eq : b * b = 2 * a' * a' := by rw [ha_eq] at h; grind
      have hb_even : b % 2 = 0 := by
        have hmod : (b * b) % 2 = 0 := by
          rw [hb_eq]; have : 2 * a' * a' = 2 * (a' * a') := by grind
          rw [this, Int.mul_emod_right]
        rw [Int.mul_emod] at hmod
        have hr : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases hr with h0 | h1
        · exact h0
        · rw [h1] at hmod; simp at hmod
      let b' := b / 2
      have hb_eq2 : b = 2 * b' := by omega
      have hnew : a' * a' = 2 * b' * b' := by rw [hb_eq2] at hb_eq; grind
      have hlt : Int.natAbs a' < n := by
        have hpos : 0 < Int.natAbs a := Int.natAbs_pos.mpr ha0
        omega
      have ⟨ha'0, hb'0⟩ := ih (Int.natAbs a') hlt a' b' rfl hnew
      omega

theorem natNorm_eq_zero_iff (x : ZSqrt2) : natNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : norm x = 0 := Int.natAbs_eq_zero.mp h
    unfold norm at h0
    have ⟨hre, him⟩ := sq_eq_two_sq_zero (Int.natAbs x.re) x.re x.im rfl (by omega)
    ext <;> assumption
  · rintro rfl; rfl

theorem mul_eq_zero_iff (x y : ZSqrt2) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have hn : natNorm (x * y) = 0 := by rw [h]; rfl
    rw [natNorm_mul] at hn
    rcases Nat.mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((natNorm_eq_zero_iff x).mp hx)
    · exact Or.inr ((natNorm_eq_zero_iff y).mp hy)
  · rintro (rfl | rfl)
    · exact zero_mul y
    · exact mul_zero x

theorem mul_left_cancel {a b c : ZSqrt2} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h0 : a * (b - c) = 0 := by
    rw [mul_sub, h]
    ext <;> show _ - _ = 0 <;> omega
  rcases (mul_eq_zero_iff a (b - c)).mp h0 with ha0 | hbc
  · exact absurd ha0 ha
  · have h1 := sub_add_cancel b c
    rw [hbc] at h1
    ext
    · have := congrArg ZSqrt2.re h1; show b.re = c.re; exact this.symm.trans (Int.zero_add c.re)
    · have := congrArg ZSqrt2.im h1; show b.im = c.im; exact this.symm.trans (Int.zero_add c.im)

/-! ### 1.2 Divisibility, Units, and Norm-Euclidean Division -/

def Dvd (a b : ZSqrt2) : Prop := ∃ c : ZSqrt2, b = a * c
def IsUnit (u : ZSqrt2) : Prop := ∃ v : ZSqrt2, u * v = 1
def Coprime (a b : ZSqrt2) : Prop := ∀ d : ZSqrt2, Dvd d a → Dvd d b → IsUnit d
def Irred (p : ZSqrt2) : Prop :=
  1 < natNorm p ∧ ∀ a b : ZSqrt2, p = a * b → IsUnit a ∨ IsUnit b

theorem isUnit_iff_natNorm_eq_one (u : ZSqrt2) : IsUnit u ↔ natNorm u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have h : natNorm u * natNorm v = 1 := by rw [← natNorm_mul, hv]; rfl
    exact Nat.eq_one_of_mul_eq_one_right h
  · intro h
    have hnorm : norm u = 1 ∨ norm u = -1 := by unfold natNorm at h; omega
    rcases hnorm with h1 | hm1
    · refine ⟨conj u, ?_⟩; rw [mul_conj, h1]; rfl
    · refine ⟨neg (conj u), ?_⟩
      have hmul : u * neg (conj u) = neg (u * conj u) := by zs2_ring
      rw [hmul, mul_conj, hm1]; ext <;> decide

theorem isUnit_mul {u v : ZSqrt2} (hu : IsUnit u) (hv : IsUnit v) : IsUnit (u * v) := by
  rw [isUnit_iff_natNorm_eq_one] at hu hv ⊢
  rw [natNorm_mul, hu, hv]

theorem dvd_refl (a : ZSqrt2) : Dvd a a := ⟨1, (mul_one a).symm⟩
theorem dvd_trans {a b c : ZSqrt2} (h1 : Dvd a b) (h2 : Dvd b c) : Dvd a c := by
  rcases h1 with ⟨x, rfl⟩; rcases h2 with ⟨y, rfl⟩; exact ⟨x * y, mul_assoc a x y⟩
theorem dvd_mul_right (a b : ZSqrt2) : Dvd a (a * b) := ⟨b, rfl⟩
theorem dvd_mul_left (a b : ZSqrt2) : Dvd b (a * b) := ⟨a, mul_comm a b⟩
theorem dvd_add {d a b : ZSqrt2} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a + b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x + y, (mul_add d x y).symm⟩
theorem dvd_sub {d a b : ZSqrt2} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a - b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x - y, (mul_sub d x y).symm⟩
theorem natNorm_dvd_of_dvd {a b : ZSqrt2} (h : Dvd a b) : natNorm a ∣ natNorm b := by
  rcases h with ⟨c, rfl⟩; exact ⟨natNorm c, natNorm_mul a c⟩

def nearestDiv (n d : Int) : Int :=
  if 0 < d then (2 * n + d) / (2 * d)
  else (2 * (-n) + (-d)) / (2 * (-d))

theorem nearestDiv_spec (n d : Int) (hd : d ≠ 0) :
    Int.natAbs (2 * (n - nearestDiv n d * d)) ≤ Int.natAbs d := by
  unfold nearestDiv
  by_cases hpos : 0 < d
  · simp only [hpos, ite_true]
    have hrem_nn : 0 ≤ (2 * n + d) % (2 * d) := Int.emod_nonneg _ (by omega)
    have hrem_lt : (2 * n + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ (by omega)
    have hdiv : (2 * n + d) % (2 * d) + (2 * d) * ((2 * n + d) / (2 * d)) = 2 * n + d :=
      Int.emod_add_mul_ediv (2 * n + d) (2 * d)
    have hdiff : 2 * (n - (2 * n + d) / (2 * d) * d) = (2 * n + d) % (2 * d) - d := by grind
    omega
  · simp only [hpos, ite_false]
    have hrem_nn : 0 ≤ (2 * (-n) + (-d)) % (2 * (-d)) := Int.emod_nonneg _ (by omega)
    have hrem_lt : (2 * (-n) + (-d)) % (2 * (-d)) < 2 * (-d) := Int.emod_lt_of_pos _ (by omega)
    have hdiv : (2 * (-n) + (-d)) % (2 * (-d)) + (2 * (-d)) * ((2 * (-n) + (-d)) / (2 * (-d))) =
                2 * (-n) + (-d) :=
      Int.emod_add_mul_ediv (2 * (-n) + (-d)) (2 * (-d))
    have hdiff : 2 * (n - (2 * (-n) + (-d)) / (2 * (-d)) * d) =
                 (-d) - (2 * (-n) + (-d)) % (2 * (-d)) := by grind
    omega

/-- Norm-Euclidean division in `Z[√2]`. -/
theorem zsqrt2_euclid_div (α β : ZSqrt2) (hβ : β ≠ 0) :
    ∃ q r : ZSqrt2, α = β * q + r ∧ natNorm r < natNorm β := by
  let d := norm β
  have hd_ne : d ≠ 0 := by
    intro h0
    have : natNorm β = 0 := by unfold natNorm; change Int.natAbs d = 0; rw [h0]; rfl
    exact hβ ((natNorm_eq_zero_iff β).mp this)
  let prod := α * conj β
  let q1 := nearestDiv prod.re d
  let q2 := nearestDiv prod.im d
  let q : ZSqrt2 := ⟨q1, q2⟩
  let r : ZSqrt2 := α - β * q
  refine ⟨q, r, ?_, ?_⟩
  · rw [add_comm, sub_add_cancel]
  · have hr_conj : r * conj β = ⟨prod.re - q1 * d, prod.im - q2 * d⟩ := by
      have h1 : r * conj β = α * conj β - (β * q) * conj β := sub_mul α (β * q) (conj β)
      rw [h1]
      have h2 : (β * q) * conj β = q * ofInt d := by
        rw [mul_assoc, mul_comm q (conj β), ← mul_assoc, mul_conj, mul_comm]
      rw [h2]
      ext <;> simp only [HSub.hSub, Sub.sub, sub, HMul.hMul, Mul.mul, mul, ofInt, prod, q, d] <;> grind
    have h1 := nearestDiv_spec prod.re d hd_ne
    have h2 := nearestDiv_spec prod.im d hd_ne
    let u := 2 * (prod.re - q1 * d)
    let v := 2 * (prod.im - q2 * d)
    have h4norm : 4 * norm (r * conj β) = u * u - 2 * v * v := by
      rw [hr_conj]; simp only [norm, u, v]; grind
    have hu_sq : u * u ≤ d * d := by
      have hu_le : Int.natAbs u ≤ Int.natAbs d := h1
      have hnat := Nat.mul_le_mul hu_le hu_le
      have e1 : u * u = ((Int.natAbs u * Int.natAbs u : Nat) : Int) := (Int.natAbs_mul_self (a := u)).symm
      have e2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
      omega
    have hv_sq : v * v ≤ d * d := by
      have hv_le : Int.natAbs v ≤ Int.natAbs d := h2
      have hnat := Nat.mul_le_mul hv_le hv_le
      have e1 : v * v = ((Int.natAbs v * Int.natAbs v : Nat) : Int) := (Int.natAbs_mul_self (a := v)).symm
      have e2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
      omega
    have hu_nn : 0 ≤ u * u := by have := (Int.natAbs_mul_self (a := u)).symm; omega
    have hv_nn : 0 ≤ v * v := by have := (Int.natAbs_mul_self (a := v)).symm; omega
    have hbound : Int.natAbs (4 * norm (r * conj β)) ≤ 2 * (Int.natAbs d * Int.natAbs d) := by
      have ed2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
      have hv2 : 2 * v * v = 2 * (v * v) := by grind
      omega
    have h4eq : Int.natAbs (4 * norm (r * conj β)) = 4 * (natNorm r * Int.natAbs d) := by
      rw [Int.natAbs_mul]
      have hrc : Int.natAbs (norm (r * conj β)) = natNorm r * Int.natAbs d := by
        show natNorm (r * conj β) = natNorm r * Int.natAbs d
        rw [natNorm_mul]
        have hconj : natNorm (conj β) = Int.natAbs d := by
          unfold natNorm norm conj d
          have h1 : β.re * β.re - 2 * (-β.im) * (-β.im) = β.re * β.re - 2 * β.im * β.im := by grind
          rw [h1]; rfl
        rw [hconj]
      rw [hrc]; rfl
    have hd_pos : 0 < Int.natAbs d := Int.natAbs_pos.mpr hd_ne
    have hmul_lt : 4 * (natNorm r * Int.natAbs d) < 4 * (Int.natAbs d * Int.natAbs d) := by
      have : 0 < Int.natAbs d * Int.natAbs d := Nat.mul_pos hd_pos hd_pos
      omega
    have hlt1 : natNorm r * Int.natAbs d < Int.natAbs d * Int.natAbs d := by omega
    exact Nat.lt_of_mul_lt_mul_right hlt1

/-! ### 1.3 Bézout, Irreducible = Prime, and Coprime Cubic Splitting -/

theorem zsqrt2_bezout : ∀ (n : Nat) (a b : ZSqrt2), natNorm b = n →
    ∃ g u v : ZSqrt2, g = u * a + v * b ∧ Dvd g a ∧ Dvd g b := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hnb
    by_cases hb0 : b = 0
    · subst hb0
      refine ⟨a, 1, 0, ?_, dvd_refl a, ⟨0, (mul_zero a).symm⟩⟩
      rw [one_mul, zero_mul]; zs2_ring
    · rcases zsqrt2_euclid_div a b hb0 with ⟨q, r, heq, hlt⟩
      rw [hnb] at hlt
      rcases ih (natNorm r) hlt b r rfl with ⟨g, u, v, hguv, hgb, hgr⟩
      refine ⟨g, v, u - v * q, ?_, ?_, hgb⟩
      · have hr_eq : r = a - b * q := by rw [heq, add_comm]; zs2_ring
        rw [hguv, hr_eq, mul_sub, sub_mul]; zs2_ring
      · rw [heq]; exact dvd_add (dvd_trans hgb (dvd_mul_right b q)) hgr

theorem zsqrt2_coprime_bezout {a b : ZSqrt2} (hcop : Coprime a b) :
    ∃ u v : ZSqrt2, u * a + v * b = 1 := by
  rcases zsqrt2_bezout (natNorm b) a b rfl with ⟨g, u, v, hguv, hga, hgb⟩
  rcases hcop g hga hgb with ⟨w, hw⟩
  refine ⟨w * u, w * v, ?_⟩
  calc (w * u) * a + (w * v) * b
      = w * (u * a + v * b) := by rw [mul_add, mul_assoc, mul_assoc]
    _ = w * g := by rw [← hguv]
    _ = 1 := by rw [mul_comm, hw]

theorem zsqrt2_euclid_lemma {a b c : ZSqrt2} (hcop : Coprime a b) (h : Dvd a (b * c)) :
    Dvd a c := by
  rcases zsqrt2_coprime_bezout hcop with ⟨u, v, huv⟩
  rcases h with ⟨k, hk⟩
  refine ⟨u * c + v * k, ?_⟩
  calc c = 1 * c := (one_mul c).symm
    _ = (u * a + v * b) * c := by rw [huv]
    _ = u * a * c + v * (b * c) := by rw [add_mul]; congr 1; rw [mul_assoc]
    _ = u * a * c + v * (a * k) := by rw [hk]
    _ = a * (u * c + v * k) := by zs2_ring

theorem zsqrt2_coprime_of_irred_not_dvd {p a : ZSqrt2} (hp : Irred p) (hndvd : ¬ Dvd p a) :
    Coprime p a := by
  intro d hdp hda
  rcases hdp with ⟨c, hc⟩
  rcases hp.2 d c hc with hdu | hcu
  · exact hdu
  · exfalso
    rcases hcu with ⟨cInv, hcInv⟩
    have hpd : Dvd p d := ⟨cInv, by rw [hc, mul_assoc, hcInv, mul_one]⟩
    exact hndvd (dvd_trans hpd hda)

theorem zsqrt2_irred_dvd_mul {p a b : ZSqrt2} (hp : Irred p) (h : Dvd p (a * b)) :
    Dvd p a ∨ Dvd p b := by
  by_cases ha : Dvd p a
  · exact Or.inl ha
  · exact Or.inr (zsqrt2_euclid_lemma (zsqrt2_coprime_of_irred_not_dvd hp ha) h)

theorem zsqrt2_coprime_mul_left {a b c : ZSqrt2} (hab : Coprime a c) (hbc : Coprime b c) :
    Coprime (a * b) c := by
  intro d hdab hdc
  rcases zsqrt2_coprime_bezout hab with ⟨s1, t1, h1⟩
  rcases zsqrt2_coprime_bezout hbc with ⟨s2, t2, h2⟩
  have hprod : (s1 * s2) * (a * b) + (s1 * a * t2 + t1 * s2 * b + t1 * t2 * c) * c = 1 := by
    have : (s1 * a + t1 * c) * (s2 * b + t2 * c) = 1 := by rw [h1, h2, one_mul]
    rw [← this]; zs2_ring
  have hd1 : Dvd d 1 := by
    rw [← hprod]
    exact dvd_add (dvd_trans hdab (dvd_mul_left _ _)) (dvd_trans hdc (dvd_mul_left _ _))
  rcases hd1 with ⟨inv, hinv⟩
  exact ⟨inv, hinv.symm⟩

theorem zsqrt2_coprime_cube_left {a c : ZSqrt2} (hac : Coprime a c) : Coprime (a ^ 3) c := by
  rw [pow_three]
  exact zsqrt2_coprime_mul_left (zsqrt2_coprime_mul_left hac hac) hac

theorem zsqrt2_exists_irred_factor : ∀ (n : Nat) (z : ZSqrt2), natNorm z = n → 1 < n →
    ∃ p : ZSqrt2, Irred p ∧ Dvd p z := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hzn h1
    by_cases hirr : Irred z
    · exact ⟨z, hirr, dvd_refl z⟩
    · have hdecomp : ∃ a b : ZSqrt2, z = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
        apply Classical.byContradiction
        intro hno
        apply hirr
        refine ⟨by rw [hzn]; exact h1, fun a b hab => ?_⟩
        apply Classical.byContradiction
        intro hneither
        apply hno
        exact ⟨a, b, hab, fun ha => hneither (Or.inl ha), fun hb => hneither (Or.inr hb)⟩
      rcases hdecomp with ⟨a, b, hab, hna, hnb⟩
      have hna1 : natNorm a ≠ 1 := fun h => hna ((isUnit_iff_natNorm_eq_one a).mpr h)
      have hnb1 : natNorm b ≠ 1 := fun h => hnb ((isUnit_iff_natNorm_eq_one b).mpr h)
      have hmul : natNorm a * natNorm b = n := by rw [← natNorm_mul, ← hab, hzn]
      have hna0 : natNorm a ≠ 0 := by intro h0; rw [h0, Nat.zero_mul] at hmul; omega
      have hnb0 : natNorm b ≠ 0 := by intro h0; rw [h0, Nat.mul_zero] at hmul; omega
      have ha_gt1 : 1 < natNorm a := by omega
      have ha_lt : natNorm a < n := by
        have hb_ge2 : 2 ≤ natNorm b := by omega
        have := Nat.mul_le_mul_left (natNorm a) hb_ge2
        omega
      rcases ih (natNorm a) ha_lt a rfl ha_gt1 with ⟨p, hp, hpa⟩
      exact ⟨p, hp, dvd_trans hpa ⟨b, hab⟩⟩

theorem zsqrt2_coprime_of_dvd_left {a a' b : ZSqrt2} (hd : Dvd a' a) (hcop : Coprime a b) :
    Coprime a' b :=
  fun d hda' hdb => hcop d (dvd_trans hda' hd) hdb

/-- UFD coprime cubic splitting in `Z[√2]`. -/
theorem zsqrt2_coprime_mul_eq_cube :
    ∀ (n : Nat) (a b c : ZSqrt2), natNorm a = n → c ≠ 0 → Coprime a b → a * b = c ^ 3 →
      ∃ u α : ZSqrt2, IsUnit u ∧ a = u * α ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b c han hc0 hcop heq
    have ha0 : a ≠ 0 := by
      intro h; subst h; rw [zero_mul] at heq
      have : natNorm (c ^ 3) = 0 := by rw [← heq, natNorm_zero]
      rw [pow_three, natNorm_mul, natNorm_mul] at this
      have hc_n0 : natNorm c ≠ 0 := fun h0 => hc0 ((natNorm_eq_zero_iff c).mp h0)
      rcases Nat.mul_eq_zero.mp this with h1 | h2
      · rcases Nat.mul_eq_zero.mp h1 with h3 | h4 <;> exact hc_n0 (by assumption)
      · exact hc_n0 h2
    have han_pos : 0 < natNorm a := Nat.pos_of_ne_zero (fun h0 => ha0 ((natNorm_eq_zero_iff a).mp h0))
    by_cases ha1 : n = 1
    · refine ⟨a, 1, (isUnit_iff_natNorm_eq_one a).mpr (by omega), ?_⟩
      rw [pow_three, one_mul, one_mul, mul_one]
    · have hgt1 : 1 < n := by omega
      rcases zsqrt2_exists_irred_factor n a han hgt1 with ⟨p, hp, hpa⟩
      have hp0 : p ≠ 0 := by
        intro h; subst h; have := hp.1; rw [natNorm_zero] at this; omega
      have hpc3 : Dvd p (c ^ 3) := dvd_trans hpa ⟨b, heq.symm⟩
      have hpc : Dvd p c := by
        rw [pow_three] at hpc3
        rcases zsqrt2_irred_dvd_mul hp hpc3 with h2 | h1
        · rcases zsqrt2_irred_dvd_mul hp h2 with h1' | h1' <;> exact h1'
        · exact h1
      rcases hpc with ⟨c', hc'⟩
      have hp3_ab : Dvd (p ^ 3) (a * b) := ⟨c' ^ 3, by rw [heq, hc', mul_pow]⟩
      have hp_ndvd_b : ¬ Dvd p b := by
        intro hpb
        have hpu : IsUnit p := hcop p hpa hpb
        have h1 := (isUnit_iff_natNorm_eq_one p).mp hpu
        have := hp.1; omega
      have hp3_cop_b : Coprime (p ^ 3) b :=
        zsqrt2_coprime_cube_left (zsqrt2_coprime_of_irred_not_dvd hp hp_ndvd_b)
      have hp3_a : Dvd (p ^ 3) a := by
        rw [mul_comm] at hp3_ab
        exact zsqrt2_euclid_lemma hp3_cop_b hp3_ab
      rcases hp3_a with ⟨a', ha'⟩
      have hc'0 : c' ≠ 0 := by
        intro h0; subst h0; rw [mul_zero] at hc'; exact hc0 hc'
      have heq' : a' * b = c' ^ 3 := by
        have hp3_ne0 : p ^ 3 ≠ 0 := by
          rw [pow_three]
          intro h0
          rcases (mul_eq_zero_iff _ _).mp h0 with h2 | h1
          · rcases (mul_eq_zero_iff _ _).mp h2 with h | h <;> exact hp0 h
          · exact hp0 h1
        apply mul_left_cancel hp3_ne0
        calc p ^ 3 * (a' * b) = (p ^ 3 * a') * b := (mul_assoc _ _ _).symm
          _ = a * b := by rw [← ha']
          _ = c ^ 3 := heq
          _ = (p * c') ^ 3 := by rw [hc']
          _ = p ^ 3 * c' ^ 3 := mul_pow p c' 3
      have ha'_cop : Coprime a' b := zsqrt2_coprime_of_dvd_left ⟨p ^ 3, by rw [ha', mul_comm]⟩ hcop
      have ha'_lt : natNorm a' < n := by
        have hnm : natNorm a = natNorm (p ^ 3) * natNorm a' := by rw [ha', natNorm_mul]
        have hp3_gt1 : 1 < natNorm (p ^ 3) := by
          rw [pow_three, natNorm_mul, natNorm_mul]
          have := hp.1
          have h2 : 2 * 2 ≤ natNorm p * natNorm p := Nat.mul_le_mul (by omega) (by omega)
          have h3 : 4 * 2 ≤ (natNorm p * natNorm p) * natNorm p := Nat.mul_le_mul h2 (by omega)
          omega
        have ha'_pos : 0 < natNorm a' := by
          by_cases h0 : natNorm a' = 0
          · rw [h0, Nat.mul_zero] at hnm; omega
          · omega
        have := Nat.mul_le_mul_right (natNorm a') (by omega : 2 ≤ natNorm (p ^ 3))
        omega
      rcases ih (natNorm a') ha'_lt a' b c' rfl hc'0 ha'_cop heq' with ⟨u, α, hu, ha'_eq⟩
      refine ⟨u, p * α, hu, ?_⟩
      rw [ha', ha'_eq, mul_pow]
      rw [← mul_assoc, mul_comm (p ^ 3) u, mul_assoc]

/-! ### 1.4 Complete Unit Descent Modulo Cubes in `Z[√2]` -/

theorem eps_mul_inv : eps * epsInv = 1 := by ext <;> decide
theorem epsInv_mul : epsInv * eps = 1 := by ext <;> decide

theorem unit_step_eps_mod_cubes {ε0 c : ZSqrt2} (hε : ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) :
    ∃ ε1 c1 : ZSqrt2, (ε1 = 1 ∨ ε1 = eps ∨ ε1 = epsInv) ∧ (ε0 * c ^ 3) * eps = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * eps = (ε0 * eps) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) eps, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨eps, c, Or.inr (Or.inl rfl), by rw [one_mul]⟩
  · refine ⟨epsInv, eps * c, Or.inr (Or.inr rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1
  · exact ⟨1, c, Or.inl rfl, by rw [epsInv_mul]⟩

theorem unit_step_epsInv_mod_cubes {ε0 c : ZSqrt2} (hε : ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) :
    ∃ ε1 c1 : ZSqrt2, (ε1 = 1 ∨ ε1 = eps ∨ ε1 = epsInv) ∧ (ε0 * c ^ 3) * epsInv = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * epsInv = (ε0 * epsInv) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) epsInv, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨epsInv, c, Or.inr (Or.inr rfl), by rw [one_mul]⟩
  · exact ⟨1, c, Or.inl rfl, by rw [eps_mul_inv]⟩
  · refine ⟨eps, epsInv * c, Or.inr (Or.inl rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Helper: if `x > 0`, `y > 0`, `x^2 - 2 y^2 = ±1`, then either `(x, y) = (1, 1)` or `y < x < 2 y`. -/
private theorem pell2_pos_bounds {x y : Int} (hx : 0 < x) (hy : 0 < y)
    (hn : x * x - 2 * y * y = 1 ∨ x * x - 2 * y * y = -1) :
    (x = 1 ∧ y = 1) ∨ (y < x ∧ x < 2 * y) := by
  by_cases h1 : x = 1 ∧ y = 1
  · exact Or.inl h1
  · right
    have hgt : y < x := by
      by_cases hle : x ≤ y
      · exfalso
        have hsq : x * x ≤ y * y := Int.mul_le_mul hle hle (by omega) (by omega)
        have hyy : 1 ≤ y * y := Int.mul_le_mul (by omega : (1 : Int) ≤ y) (by omega : (1 : Int) ≤ y) (by decide) (by omega)
        have h2yy : 2 * y * y = 2 * (y * y) := by grind
        have hyy1 : y * y = 1 := by omega
        have hy1 : y = 1 := by
          have h1' : (y * y).natAbs = y.natAbs * y.natAbs := Int.natAbs_mul y y
          rw [hyy1] at h1'
          have := Nat.eq_one_of_mul_eq_one_right h1'.symm
          omega
        have hx1 : x = 1 := by omega
        exact h1 ⟨hx1, hy1⟩
      · omega
    have hlt : x < 2 * y := by
      by_cases hge : 2 * y ≤ x
      · exfalso
        have hsq : (2 * y) * (2 * y) ≤ x * x := Int.mul_le_mul hge hge (by omega) (by omega)
        have h4 : (2 * y) * (2 * y) = 4 * (y * y) := by grind
        have hyy : 1 ≤ y * y := Int.mul_le_mul (by omega : (1 : Int) ≤ y) (by omega : (1 : Int) ≤ y) (by decide) (by omega)
        have h2yy : 2 * y * y = 2 * (y * y) := by grind
        omega
      · omega
    exact ⟨hgt, hlt⟩

/-- Complete unit descent modulo cubes in `Z[√2]`:
    every unit `u` of `Z[√2]` has the form `u = ε_0 * c^3` with `ε_0 ∈ {1, 1 + √2, -1 + √2}`. -/
theorem zsqrt2_unit_mod_cubes_aux : ∀ (n : Nat) (u : ZSqrt2),
    Int.natAbs u.re + Int.natAbs u.im = n → IsUnit u →
    ∃ ε0 c : ZSqrt2, (ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) ∧ u = ε0 * c ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hsz hu
    have hn1 : u.re * u.re - 2 * u.im * u.im = 1 ∨ u.re * u.re - 2 * u.im * u.im = -1 := by
      have : Int.natAbs (norm u) = 1 := (isUnit_iff_natNorm_eq_one u).mp hu
      unfold norm at this; omega
    by_cases him0 : u.im = 0
    · have hre1 : u.re = 1 ∨ u.re = -1 := by
        rw [him0] at hn1
        have hsq : u.re * u.re = 1 := by have := int_sq_nonneg u.re; omega
        have h1 : (u.re * u.re).natAbs = u.re.natAbs * u.re.natAbs := Int.natAbs_mul u.re u.re
        rw [hsq] at h1
        have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
      rcases hre1 with hre | hre
      · exact ⟨1, 1, Or.inl rfl, by ext; exact hre; exact him0⟩
      · refine ⟨1, neg 1, Or.inl rfl, ?_⟩
        ext
        · rw [hre]; decide
        · rw [him0]; decide
    · by_cases hre0 : u.re = 0
      · exfalso
        rw [hre0] at hn1
        have hsq := int_sq_nonneg u.im
        have h2 : 2 * u.im * u.im = 2 * (u.im * u.im) := by grind
        omega
      · -- Both u.re ≠ 0 and u.im ≠ 0; handle the 4 sign quadrants cleanly
        by_cases hre_pos : 0 < u.re
        · by_cases him_pos : 0 < u.im
          · -- Quadrant (+, +): base (1, 1) = eps, else multiply by epsInv
            rcases pell2_pos_bounds hre_pos him_pos hn1 with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · exact ⟨eps, 1, Or.inr (Or.inl rfl), by ext; exact h1; exact h2⟩
            · let u' := u * epsInv
              have hu'_re : u'.re = 2 * u.im - u.re := by show u.re * (-1) + 2 * u.im * 1 = 2 * u.im - u.re; grind
              have hu'_im : u'.im = u.re - u.im := by show u.re * 1 + u.im * (-1) = u.re - u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨eps, epsInv_mul⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_eps_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (epsInv * eps) := by rw [epsInv_mul]
                _ = u' * eps := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * eps := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
          · -- Quadrant (+, -): base (1, -1) = epsInv * (-1)^3, else multiply by eps
            have him_neg : 0 < -u.im := by omega
            have hn' : u.re * u.re - 2 * (-u.im) * (-u.im) = 1 ∨ u.re * u.re - 2 * (-u.im) * (-u.im) = -1 := by
              have : 2 * (-u.im) * (-u.im) = 2 * u.im * u.im := by grind
              rw [this]; exact hn1
            rcases pell2_pos_bounds hre_pos him_neg hn' with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · refine ⟨epsInv, neg 1, Or.inr (Or.inr rfl), ?_⟩
              ext
              · rw [h1]; decide
              · have : u.im = -1 := by omega
                rw [this]; decide
            · let u' := u * eps
              have hu'_re : u'.re = u.re + 2 * u.im := by show u.re * 1 + 2 * u.im * 1 = u.re + 2 * u.im; grind
              have hu'_im : u'.im = u.re + u.im := by show u.re * 1 + u.im * 1 = u.re + u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨epsInv, eps_mul_inv⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_epsInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (eps * epsInv) := by rw [eps_mul_inv]
                _ = u' * epsInv := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * epsInv := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
        · have hre_neg : 0 < -u.re := by omega
          by_cases him_pos : 0 < u.im
          · -- Quadrant (-, +): base (-1, 1) = epsInv, else multiply by eps
            have hn' : (-u.re) * (-u.re) - 2 * u.im * u.im = 1 ∨ (-u.re) * (-u.re) - 2 * u.im * u.im = -1 := by
              have : (-u.re) * (-u.re) = u.re * u.re := by grind
              rw [this]; exact hn1
            rcases pell2_pos_bounds hre_neg him_pos hn' with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · exact ⟨epsInv, 1, Or.inr (Or.inr rfl), by ext; (show u.re = -1; omega); exact h2⟩
            · let u' := u * eps
              have hu'_re : u'.re = u.re + 2 * u.im := by show u.re * 1 + 2 * u.im * 1 = u.re + 2 * u.im; grind
              have hu'_im : u'.im = u.re + u.im := by show u.re * 1 + u.im * 1 = u.re + u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨epsInv, eps_mul_inv⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_epsInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (eps * epsInv) := by rw [eps_mul_inv]
                _ = u' * epsInv := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * epsInv := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
          · -- Quadrant (-, -): base (-1, -1) = eps * (-1)^3, else multiply by epsInv
            have him_neg : 0 < -u.im := by omega
            have hn' : (-u.re) * (-u.re) - 2 * (-u.im) * (-u.im) = 1 ∨
                       (-u.re) * (-u.re) - 2 * (-u.im) * (-u.im) = -1 := by
              have h1 : (-u.re) * (-u.re) = u.re * u.re := by grind
              have h2 : 2 * (-u.im) * (-u.im) = 2 * u.im * u.im := by grind
              rw [h1, h2]; exact hn1
            rcases pell2_pos_bounds hre_neg him_neg hn' with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · refine ⟨eps, neg 1, Or.inr (Or.inl rfl), ?_⟩
              ext
              · have : u.re = -1 := by omega
                rw [this]; decide
              · have : u.im = -1 := by omega
                rw [this]; decide
            · let u' := u * epsInv
              have hu'_re : u'.re = 2 * u.im - u.re := by show u.re * (-1) + 2 * u.im * 1 = 2 * u.im - u.re; grind
              have hu'_im : u'.im = u.re - u.im := by show u.re * 1 + u.im * (-1) = u.re - u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨eps, epsInv_mul⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_eps_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (epsInv * eps) := by rw [epsInv_mul]
                _ = u' * eps := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * eps := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep

theorem zsqrt2_unit_mod_cubes (u : ZSqrt2) (hu : IsUnit u) :
    ∃ ε0 c : ZSqrt2, (ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) ∧ u = ε0 * c ^ 3 :=
  zsqrt2_unit_mod_cubes_aux (Int.natAbs u.re + Int.natAbs u.im) u rfl hu

/-! ### 1.5 Exact Reduction of `t^2 - 2 = a^3` to `x^3 + 3 x v^2 - 2 v^3 = 1` -/

/-- If `t^2 - 2 = a^3`, then `t` must be odd (since cubes mod 4 are `0, 1, 3`, never `2`). -/
theorem mordell_t_odd {a t : Int} (h : t ^ 2 - 2 = a ^ 3) : t % 2 = 1 := by
  by_cases he : t % 2 = 0
  · exfalso
    let qt := t / 2
    have ht : t = 2 * qt := by omega
    have hlhs : (t ^ 2 - 2) % 4 = 2 := by
      have : t ^ 2 - 2 = 4 * (qt * qt - 1) + 2 := by
        rw [ht]; simp [Int.pow_succ, Int.pow_zero]; grind
      rw [this, Int.mul_add_emod_self_left]; decide
    let qa := a / 4; let ra := a % 4
    have ha : a = 4 * qa + ra := by have := Int.emod_add_mul_ediv a 4; omega
    have hra : 0 ≤ ra ∧ ra < 4 := ⟨Int.emod_nonneg a (by decide), Int.emod_lt_of_pos a (by decide)⟩
    have hrhs : (a ^ 3) % 4 = (ra * ra * ra) % 4 := by
      have : a ^ 3 = 4 * (16 * qa * qa * qa + 12 * qa * qa * ra + 3 * qa * ra * ra) + ra * ra * ra := by
        rw [ha]; simp [Int.pow_succ, Int.pow_zero]; grind
      rw [this, Int.mul_add_emod_self_left]
    rw [h] at hlhs
    rw [hrhs] at hlhs
    have hcases : ra = 0 ∨ ra = 1 ∨ ra = 2 ∨ ra = 3 := by omega
    rcases hcases with r | r | r | r <;> rw [r] at hlhs <;> omega
  · omega

/-- For odd `t`, `⟨t, 1⟩` and `⟨t, -1⟩` are coprime in `Z[√2]`. -/
theorem coprime_t_sqrt2 {t : Int} (ht : t % 2 = 1) :
    Coprime ⟨t, 1⟩ (conj ⟨t, 1⟩) := by
  let α : ZSqrt2 := ⟨t, 1⟩
  intro d hd1 hd2
  have hd_diff : Dvd d ⟨0, 2⟩ := by
    have heq : α - conj α = ⟨0, 2⟩ := by zs2_ring
    rw [← heq]
    exact dvd_sub hd1 hd2
  have hdvd8 : natNorm d ∣ 8 := by
    have h := natNorm_dvd_of_dvd hd_diff
    have hn8 : natNorm ⟨0, 2⟩ = 8 := by decide
    rwa [hn8] at h
  have hdvd_α : natNorm d ∣ natNorm α := natNorm_dvd_of_dvd hd1
  have hα_odd : natNorm α % 2 = 1 := by
    have h1 : norm α % 2 = 1 := by
      unfold norm α
      let q := t / 2
      have htq : t = 2 * q + 1 := by omega
      have : t * t - 2 * 1 * 1 = 2 * (2 * q * q + 2 * q - 1) + 1 := by rw [htq]; grind
      rw [this, Int.mul_add_emod_self_left]; decide
    unfold natNorm
    have h2 : ((norm α).natAbs : Int) = norm α ∨ ((norm α).natAbs : Int) = -norm α := by omega
    rcases h2 with heq | heq <;> omega
  have hd_eq1 : natNorm d = 1 := by
    have hle := Nat.le_of_dvd (by decide) hdvd8
    have hpos : 0 < natNorm d := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0] at hdvd8; rcases hdvd8 with ⟨k, hk⟩; simp at hk)
    have hcases : natNorm d = 1 ∨ natNorm d = 2 ∨ natNorm d = 3 ∨ natNorm d = 4 ∨
                  natNorm d = 5 ∨ natNorm d = 6 ∨ natNorm d = 7 ∨ natNorm d = 8 := by omega
    rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact h1
    · rw [h2] at hdvd_α; rcases hdvd_α with ⟨k, hk⟩; omega
    · rw [h3] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h4] at hdvd_α; rcases hdvd_α with ⟨k, hk⟩; omega
    · rw [h5] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h6] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h7] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h8] at hdvd_α; rcases hdvd_α with ⟨k, hk⟩; omega
  exact (isUnit_iff_natNorm_eq_one d).mpr hd_eq1

/-- Exact reduction of `t^2 - 2 = a^3` to the cubic Thue equation `x^3 + 3 x v^2 - 2 v^3 = 1`
    with explicit reconstruction of `t` (up to sign). -/
theorem mordell_implies_cubic_thue {a t : Int} (heq : t ^ 2 - 2 = a ^ 3) :
    ∃ x v : Int, x ^ 3 + 3 * x * v ^ 2 - 2 * v ^ 3 = 1 ∧
      (t = (x - v) ^ 3 + 6 * (x - v) ^ 2 * v + 6 * (x - v) * v ^ 2 + 4 * v ^ 3 ∨
       t = -((x - v) ^ 3 + 6 * (x - v) ^ 2 * v + 6 * (x - v) * v ^ 2 + 4 * v ^ 3)) := by
  have ht_odd : t % 2 = 1 := mordell_t_odd heq
  let α : ZSqrt2 := ⟨t, 1⟩
  have hprod : α * conj α = (ofInt a) ^ 3 := by
    rw [mul_conj, ofInt_pow]
    congr 1
    have hn : norm α = t ^ 2 - 2 := by
      unfold α norm; simp [Int.pow_succ, Int.pow_zero]
    rw [hn, heq]
  have ha_ne0 : ofInt a ≠ 0 := by
    intro h0
    have ha0 : a = 0 := congrArg ZSqrt2.re h0
    rw [ha0] at heq
    let q := t / 2
    have htq : t = 2 * q + 1 := by omega
    have hodd : (t ^ 2 - 2) % 2 = 1 := by
      have : t ^ 2 - 2 = 2 * (2 * q * q + 2 * q - 1) + 1 := by
        rw [htq]; simp [Int.pow_succ, Int.pow_zero]; grind
      rw [this, Int.mul_add_emod_self_left]; decide
    rw [heq] at hodd; simp at hodd
  have hcop : Coprime α (conj α) := coprime_t_sqrt2 ht_odd
  rcases zsqrt2_coprime_mul_eq_cube (natNorm α) α (conj α) (ofInt a) rfl ha_ne0 hcop hprod with
    ⟨u, γ, hu, hα_eq⟩
  rcases zsqrt2_unit_mod_cubes u hu with ⟨ε0, c, hε0, hu_eq⟩
  let δ : ZSqrt2 := c * γ
  have hmain : α = ε0 * δ ^ 3 := by rw [hα_eq, hu_eq, mul_assoc, ← mul_pow]
  let U : Int := δ.re
  let V : Int := δ.im
  have hcube_re : (δ ^ 3).re = U * U * U + 6 * U * V * V := by
    rw [pow_three]; dsimp only [U, V, HMul.hMul, Mul.mul, mul]; grind
  have hcube_im : (δ ^ 3).im = 3 * U * U * V + 2 * V * V * V := by
    rw [pow_three]; dsimp only [U, V, HMul.hMul, Mul.mul, mul]; grind
  rcases hε0 with rfl | rfl | rfl
  · -- Case ε0 = 1: Im part gives V * (3 U^2 + 2 V^2) = 1, impossible!
    exfalso
    rw [one_mul] at hmain
    have him : (1 : Int) = 3 * U * U * V + 2 * V * V * V := by
      have h0 : (1 : Int) = (δ ^ 3).im := congrArg ZSqrt2.im hmain
      exact h0.trans hcube_im
    have hU2 : 0 ≤ U * U := int_sq_nonneg U
    have hV2 : 0 ≤ V * V := int_sq_nonneg V
    have hfac : V * (3 * (U * U) + 2 * (V * V)) = 1 := by grind
    have hpos : 0 < V := by
      by_cases hv : V ≤ 0
      · have hle : V * (3 * (U * U) + 2 * (V * V)) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg hv (by omega)
        omega
      · omega
    have hV1 : V = 1 := by
      have h1 : (V * (3 * (U * U) + 2 * (V * V))).natAbs =
                V.natAbs * (3 * (U * U) + 2 * (V * V)).natAbs := Int.natAbs_mul _ _
      rw [hfac] at h1
      have := Nat.eq_one_of_mul_eq_one_right h1.symm
      omega
    rw [hV1] at hfac; omega
  · -- Case ε0 = 1 + √2: substitute x = U + V, v = V
    have hre : t = (δ ^ 3).re + 2 * (δ ^ 3).im := by
      have h0 : t = (eps * δ ^ 3).re := congrArg ZSqrt2.re hmain
      have h1 : (eps * δ ^ 3).re = (δ ^ 3).re + 2 * (δ ^ 3).im := by
        show 1 * (δ ^ 3).re + 2 * 1 * (δ ^ 3).im = _; grind
      exact h0.trans h1
    have him : (1 : Int) = (δ ^ 3).re + (δ ^ 3).im := by
      have h0 : (1 : Int) = (eps * δ ^ 3).im := congrArg ZSqrt2.im hmain
      have h1 : (eps * δ ^ 3).im = (δ ^ 3).re + (δ ^ 3).im := by
        show 1 * (δ ^ 3).im + 1 * (δ ^ 3).re = _; grind
      exact h0.trans h1
    rw [hcube_re, hcube_im] at hre him
    refine ⟨U + V, V, ?_, Or.inl ?_⟩
    · simp [Int.pow_succ, Int.pow_zero]; grind
    · simp [Int.pow_succ, Int.pow_zero]; grind
  · -- Case ε0 = -1 + √2: substitute x = U - V, v = -V
    have hre : t = -(δ ^ 3).re + 2 * (δ ^ 3).im := by
      have h0 : t = (epsInv * δ ^ 3).re := congrArg ZSqrt2.re hmain
      have h1 : (epsInv * δ ^ 3).re = -(δ ^ 3).re + 2 * (δ ^ 3).im := by
        show (-1) * (δ ^ 3).re + 2 * 1 * (δ ^ 3).im = _; grind
      exact h0.trans h1
    have him : (1 : Int) = (δ ^ 3).re - (δ ^ 3).im := by
      have h0 : (1 : Int) = (epsInv * δ ^ 3).im := congrArg ZSqrt2.im hmain
      have h1 : (epsInv * δ ^ 3).im = (δ ^ 3).re - (δ ^ 3).im := by
        show (-1) * (δ ^ 3).im + 1 * (δ ^ 3).re = _; grind
      exact h0.trans h1
    rw [hcube_re, hcube_im] at hre him
    refine ⟨U - V, -V, ?_, Or.inr ?_⟩
    · simp [Int.pow_succ, Int.pow_zero]; grind
    · simp [Int.pow_succ, Int.pow_zero]; grind

end ZSqrt2

/-! ============================================================================
    PART 2: Cubic Ring `Z[α]` (`α^3 = 2 - 3α`, Discriminant `-216`)
            & Pure-Integer Fundamental Unit Theorem
    ============================================================================ -/

@[ext]
structure ZAlpha where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr

namespace ZAlpha

def zero : ZAlpha := ⟨0, 0, 0⟩
def one  : ZAlpha := ⟨1, 0, 0⟩
def fundU : ZAlpha := ⟨1, -1, -1⟩
def fundUInv : ZAlpha := ⟨17, 3, 5⟩
def gamma : ZAlpha := ⟨8, -11, -5⟩
def add (x y : ZAlpha) : ZAlpha := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def sub (x y : ZAlpha) : ZAlpha := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
def scale (k : Int) (x : ZAlpha) : ZAlpha := ⟨k * x.a, k * x.b, k * x.c⟩

/-- Multiplication in `Z[α]` using `α^3 = 2 - 3α` and `α^4 = 2α - 3α^2`. -/
def mul (x y : ZAlpha) : ZAlpha :=
  ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a - 3 * (x.b * y.c + x.c * y.b) + 2 * x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - 3 * x.c * y.c⟩

def pow (x : ZAlpha) : Nat → ZAlpha
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- Norm in `Z[α]`: determinant of multiplication by `a + bα + cα^2`. -/
def norm (x : ZAlpha) : Int :=
  let a := x.a; let b := x.b; let c := x.c
  a * ((a - 3 * c) * (a - 3 * c) - (2 * c - 3 * b) * b) -
  (2 * c) * (b * (a - 3 * c) - (2 * c - 3 * b) * c) +
  (2 * b) * (b * b - (a - 3 * c) * c)

instance : Zero ZAlpha := ⟨zero⟩
instance : One ZAlpha := ⟨one⟩
instance : Add ZAlpha := ⟨add⟩
instance : Sub ZAlpha := ⟨sub⟩
instance : Mul ZAlpha := ⟨mul⟩
instance : HPow ZAlpha Nat ZAlpha := ⟨pow⟩

local macro "za_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    OfNat.ofNat, Zero.zero, One.one, mul, add, sub, zero, one, scale, fundU, fundUInv, gamma] <;> grind))

theorem mul_comm (x y : ZAlpha) : x * y = y * x := by za_ring
theorem mul_assoc (x y z : ZAlpha) : (x * y) * z = x * (y * z) := by za_ring
theorem one_mul (x : ZAlpha) : (1 : ZAlpha) * x = x := by za_ring
theorem mul_one (x : ZAlpha) : x * (1 : ZAlpha) = x := by rw [mul_comm, one_mul]
theorem add_zero (x : ZAlpha) : x + 0 = x := by za_ring
theorem zero_add (x : ZAlpha) : 0 + x = x := by za_ring
theorem add_comm (x y : ZAlpha) : x + y = y + x := by za_ring
theorem add_assoc (x y z : ZAlpha) : (x + y) + z = x + (y + z) := by za_ring
theorem mul_add (x y z : ZAlpha) : x * (y + z) = x * y + x * z := by za_ring
theorem add_mul (x y z : ZAlpha) : (x + y) * z = x * z + y * z := by za_ring
theorem scale_mul_left (k : Int) (x y : ZAlpha) : scale k x * y = scale k (x * y) := by za_ring
theorem scale_mul_right (k : Int) (x y : ZAlpha) : x * scale k y = scale k (x * y) := by za_ring
theorem scale_add (k : Int) (x y : ZAlpha) : scale k (x + y) = scale k x + scale k y := by za_ring
theorem scale_scale (j k : Int) (x : ZAlpha) : scale j (scale k x) = scale (j * k) x := by za_ring
theorem add_scale (j k : Int) (x : ZAlpha) : scale j x + scale k x = scale (j + k) x := by za_ring

theorem fundU_mul_inv : fundU * fundUInv = 1 := by ext <;> decide
theorem fundUInv_mul : fundUInv * fundU = 1 := by ext <;> decide
theorem fundU_sq : fundU ^ 2 = ⟨5, -6, -4⟩ := by ext <;> decide
theorem fundU_cube : fundU ^ 3 = ⟨25, -33, -15⟩ := by ext <;> decide
theorem fundU_cube_eq : fundU ^ 3 = 1 + scale 3 gamma := by ext <;> decide

theorem pow_zero (x : ZAlpha) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZAlpha) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZAlpha) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]

theorem pow_add (x : ZAlpha) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by rw [Nat.add_zero, pow_zero, mul_one]
  | n + 1 => by rw [Nat.add_succ, pow_succ, pow_add x m n, pow_succ, mul_assoc]

theorem mul_fundU_coords (v : ZAlpha) :
    v * fundU = ⟨v.a - 2 * v.b - 2 * v.c, -v.a + 4 * v.b + v.c, -v.a - v.b + 4 * v.c⟩ := by
  za_ring

theorem mul_fundUInv_coords (v : ZAlpha) :
    v * fundUInv = ⟨17 * v.a + 10 * v.b + 6 * v.c, 3 * v.a + 2 * v.b + v.c, 5 * v.a + 3 * v.b + 2 * v.c⟩ := by
  za_ring

theorem norm_mul_fundU (v : ZAlpha) : norm (v * fundU) = norm v := by
  rw [mul_fundU_coords]; unfold norm; grind

theorem norm_mul_fundUInv (v : ZAlpha) : norm (v * fundUInv) = norm v := by
  rw [mul_fundUInv_coords]; unfold norm; grind

/-! ### 2.1 Pure-Integer Cholesky SOS Fundamental Unit Descent (`t_0 = 31/52`, `S = 5408`, `D = 35331`) -/

def Lz (a b c : Int) : Int := 5408 * a + 3224 * b + 1922 * c
def Mz (a b c : Int) : Int := (5408 * a - 1612 * b - 17185 * c) ^ 2 + 35331 * (52 * b - 31 * c) ^ 2
def Qz (a b c : Int) : Int := Lz a b c ^ 2 + 2 * Mz a b c
def QzV (v : ZAlpha) : Int := Qz v.a v.b v.c

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem int_pow2_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  have : x ^ 2 = x * x := by simp [Int.pow_succ, Int.pow_zero]
  rw [this]; exact int_sq_nonneg x

theorem Mz_nonneg (a b c : Int) : 0 ≤ Mz a b c := by
  unfold Mz
  have h1 := int_pow2_nonneg (5408 * a - 1612 * b - 17185 * c)
  have h2 := int_pow2_nonneg (52 * b - 31 * c)
  omega

theorem Qz_nonneg (a b c : Int) : 0 ≤ Qz a b c := by
  unfold Qz
  have h1 := int_pow2_nonneg (Lz a b c)
  have h2 := Mz_nonneg a b c
  omega

private theorem nonneg_of_pos_mul {K X : Int} (hK : 0 < K) (h : 0 ≤ K * X) : 0 ≤ X := by
  by_cases hX : 0 ≤ X
  · exact hX
  · exfalso
    have hpos : 0 < K * (-X) := Int.mul_pos hK (by omega)
    have hneg : K * (-X) = -(K * X) := by grind
    omega

private theorem quad_expand_sq (p q r a b c : Int) :
    (p * a + q * b + r * c) ^ 2 =
    (p * p) * a ^ 2 + (q * q) * b ^ 2 + (r * r) * c ^ 2 +
    (2 * p * q) * (a * b) + (2 * p * r) * (a * c) + (2 * q * r) * (b * c) := by
  simp [Int.pow_succ, Int.pow_zero]; grind

private theorem quad_sos_nonneg
    {A B C D E F K c1 c2 c3 p1 q1 r1 p2 q2 r2 : Int}
    (hK : 0 < K) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hA : K * A = c1 * (p1 * p1) + c2 * (p2 * p2))
    (hB : K * B = c1 * (q1 * q1) + c2 * (q2 * q2))
    (hC : K * C = c1 * (r1 * r1) + c2 * (r2 * r2) + c3)
    (hD : K * D = c1 * (2 * p1 * q1) + c2 * (2 * p2 * q2))
    (hE : K * E = c1 * (2 * p1 * r1) + c2 * (2 * p2 * r2))
    (hF : K * F = c1 * (2 * q1 * r1) + c2 * (2 * q2 * r2))
    (a b c : Int) :
    0 ≤ A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * (a * b) + E * (a * c) + F * (b * c) := by
  apply nonneg_of_pos_mul hK
  have h1 : 0 ≤ c1 * (p1 * a + q1 * b + r1 * c) ^ 2 := Int.mul_nonneg hc1 (int_pow2_nonneg _)
  have h2 : 0 ≤ c2 * (p2 * a + q2 * b + r2 * c) ^ 2 := Int.mul_nonneg hc2 (int_pow2_nonneg _)
  have h3 : 0 ≤ c3 * c ^ 2 := Int.mul_nonneg hc3 (int_pow2_nonneg _)
  have hid :
      K * (A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * (a * b) + E * (a * c) + F * (b * c)) =
      c1 * (p1 * a + q1 * b + r1 * c) ^ 2 + c2 * (p2 * a + q2 * b + r2 * c) ^ 2 + c3 * c ^ 2 := by
    rw [quad_expand_sq p1 q1 r1 a b c, quad_expand_sq p2 q2 r2 a b c]
    calc
      K * (A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * (a * b) + E * (a * c) + F * (b * c))
          = (K * A) * a ^ 2 + (K * B) * b ^ 2 + (K * C) * c ^ 2 +
            (K * D) * (a * b) + (K * E) * (a * c) + (K * F) * (b * c) := by grind
      _ = (c1 * (p1 * p1) + c2 * (p2 * p2)) * a ^ 2 +
          (c1 * (q1 * q1) + c2 * (q2 * q2)) * b ^ 2 +
          (c1 * (r1 * r1) + c2 * (r2 * r2) + c3) * c ^ 2 +
          (c1 * (2 * p1 * q1) + c2 * (2 * p2 * q2)) * (a * b) +
          (c1 * (2 * p1 * r1) + c2 * (2 * p2 * r2)) * (a * c) +
          (c1 * (2 * q1 * r1) + c2 * (2 * q2 * r2)) * (b * c) := by
        rw [hA, hB, hC, hD, hE, hF]
      _ = c1 * ((p1 * p1) * a ^ 2 + (q1 * q1) * b ^ 2 + (r1 * r1) * c ^ 2 +
                (2 * p1 * q1) * (a * b) + (2 * p1 * r1) * (a * c) + (2 * q1 * r1) * (b * c)) +
          c2 * ((p2 * p2) * a ^ 2 + (q2 * q2) * b ^ 2 + (r2 * r2) * c ^ 2 +
                (2 * p2 * q2) * (a * b) + (2 * p2 * r2) * (a * c) + (2 * q2 * r2) * (b * c)) +
          c3 * c ^ 2 := by grind
  rw [hid]; omega

/-- Exact integer Cholesky SOS certificate 1:
    `Qz(v * u) ≥ Qz(v) → Lz^2 ≤ 44 * Mz`. -/
theorem F1_sos (a b c : Int) :
    0 ≤ 10 * (44 * Mz a b c - Lz a b c ^ 2) -
        11 * (Qz (a - 2 * b - 2 * c) (-a + 4 * b + c) (-a - b + 4 * c) - Qz a b c) := by
  have hL :
      10 * (44 * Mz a b c - Lz a b c ^ 2) -
      11 * (Qz (a - 2 * b - 2 * c) (-a + 4 * b + c) (-a - b + 4 * c) - Qz a b c) =
      308171836 * a ^ 2 + 948565564 * b ^ 2 + 3158909884 * c ^ 2 +
      (-134697736) * (a * b) + (-1758029920) * (a * c) + (-547392544) * (b * c) := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  rw [hL]
  exact quad_sos_nonneg
    (K := 55069594060614455) (c1 := 2859162980) (c2 := 4136) (c3 := 23091230451580673440134076)
    (p1 := 77042959) (q1 := -16837217) (r1 := -219753740)
    (p2 := 0) (q2 := 111507356220) (r2 := -55619414723)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a b c

/-- Exact integer Cholesky SOS certificate 2:
    `Qz(v * u⁻¹) ≥ Qz(v) → Mz ≤ 260 * Lz^2`. -/
theorem F2_sos (a b c : Int) :
    0 ≤ 10 * (260 * Lz a b c ^ 2 - Mz a b c) -
        6 * (Qz (17 * a + 10 * b + 6 * c) (3 * a + 2 * b + c) (5 * a + 3 * b + 2 * c) - Qz a b c) := by
  have hL :
      10 * (260 * Lz a b c ^ 2 - Mz a b c) -
      6 * (Qz (17 * a + 10 * b + 6 * c) (3 * a + 2 * b + c) (5 * a + 3 * b + 2 * c) - Qz a b c) =
      2041125496 * a ^ 2 + 856959352 * b ^ 2 + 723984928 * c ^ 2 +
      2371743632 * (a * b) + 1172151776 * (a * c) + 777201536 * (b * c) := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  rw [hL]
  exact quad_sos_nonneg
    (K := 168500350551325004849) (c1 := 5283370599416) (c2 := 6) (c3 := 91315635933495941780789002986)
    (p1 := 255140687) (q1 := 148233977) (r1 := 73259486)
    (p2 := 0) (q2 := 68683817792408) (r2 := 19665876945835)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a b c

/-- Exact integer Cholesky SOS certificate 3 (Box lower bound):
    `5408^2 * (2*(a - 2c)^2 + 5*b^2 + 6*c^2) ≤ Qz(a, b, c)`. -/
theorem Qbox_sos (a b c : Int) :
    29246464 * (2 * (a - 2 * c) ^ 2 + 5 * b ^ 2 + 6 * c ^ 2) ≤ Qz a b c := by
  have hid :
      5587 * (Qz a b c - 29246464 * (2 * (a - 2 * c) ^ 2 + 5 * b ^ 2 + 6 * c ^ 2)) =
      163399994368 * (a - 2 * c) ^ 2 + 10816 * (5587 * b - 4836 * c) ^ 2 + 505831010532 * c ^ 2 := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  have h1 := int_pow2_nonneg (a - 2 * c)
  have h2 := int_pow2_nonneg (5587 * b - 4836 * c)
  have h3 := int_pow2_nonneg c
  omega

/-- Exact algebraic remainder bound:
    `5000000 * (5408^3 * norm ⟨a, b, c⟩ - Lz * Mz)^2 ≤ Qz^3`. -/
theorem norm_remainder_bound (a b c : Int) :
    5000000 * (158164877312 * norm ⟨a, b, c⟩ - Lz a b c * Mz a b c) ^ 2 ≤ Qz a b c ^ 3 := by
  let x := a - 2 * c
  let R := 2 * x ^ 2 + 5 * b ^ 2 + 6 * c ^ 2
  have hx2 : 0 ≤ x ^ 2 := int_pow2_nonneg x
  have hb2 : 0 ≤ b ^ 2 := int_pow2_nonneg b
  have hc2 : 0 ≤ c ^ 2 := int_pow2_nonneg c
  have hR_nonneg : 0 ≤ R := by dsimp only [R]; omega
  have hbox : 29246464 * R ≤ Qz a b c := Qbox_sos a b c
  have hQ3 : (29246464 * R) ^ 3 ≤ Qz a b c ^ 3 := by
    have hsq : (29246464 * R) * (29246464 * R) ≤ Qz a b c * Qz a b c :=
      Int.mul_le_mul hbox hbox (by omega) (Qz_nonneg a b c)
    have hcu : (29246464 * R) * (29246464 * R) * (29246464 * R) ≤ Qz a b c * Qz a b c * Qz a b c :=
      Int.mul_le_mul hsq hbox (by omega) (Int.mul_nonneg (Qz_nonneg a b c) (Qz_nonneg a b c))
    simpa [Int.pow_succ, Int.pow_zero] using hcu
  have herr_eq :
      158164877312 * norm ⟨a, b, c⟩ - Lz a b c * Mz a b c =
      158605824 * x * b * c - 52868608 * b ^ 3 + 158605824 * b * c ^ 2 - 211492104 * c ^ 3 := by
    dsimp only [x]; unfold norm Lz Mz; simp [Int.pow_succ, Int.pow_zero]; grind
  let u1 := 158605824 * x * b * c
  let u2 := -52868608 * b ^ 3
  let u3 := 158605824 * b * c ^ 2
  let u4 := -211492104 * c ^ 3
  have hcs : (u1 + u2 + u3 + u4) ^ 2 ≤ 4 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) := by
    have hdiff :
        4 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) - (u1 + u2 + u3 + u4) ^ 2 =
        (u1 - u2) ^ 2 + (u1 - u3) ^ 2 + (u1 - u4) ^ 2 +
        (u2 - u3) ^ 2 + (u2 - u4) ^ 2 + (u3 - u4) ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    have h1 := int_pow2_nonneg (u1 - u2); have h2 := int_pow2_nonneg (u1 - u3)
    have h3 := int_pow2_nonneg (u1 - u4); have h4 := int_pow2_nonneg (u2 - u3)
    have h5 := int_pow2_nonneg (u2 - u4); have h6 := int_pow2_nonneg (u3 - u4)
    omega
  have hR_x : 2 * x ^ 2 ≤ R := by dsimp only [R]; omega
  have hR_b : 5 * b ^ 2 ≤ R := by dsimp only [R]; omega
  have hR_c : 6 * c ^ 2 ≤ R := by dsimp only [R]; omega
  have hxb_c : 60 * (x ^ 2 * b ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (2 * x ^ 2) * (5 * b ^ 2) ≤ R * R := Int.mul_le_mul hR_x hR_b (by omega) hR_nonneg
    have h2 : ((2 * x ^ 2) * (5 * b ^ 2)) * (6 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((2 * x ^ 2) * (5 * b ^ 2)) * (6 * c ^ 2) = 60 * (x ^ 2 * b ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hb6 : 125 * (b ^ 2 * b ^ 2 * b ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * b ^ 2) * (5 * b ^ 2) ≤ R * R := Int.mul_le_mul hR_b hR_b (by omega) hR_nonneg
    have h2 : ((5 * b ^ 2) * (5 * b ^ 2)) * (5 * b ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_b (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * b ^ 2) * (5 * b ^ 2)) * (5 * b ^ 2) = 125 * (b ^ 2 * b ^ 2 * b ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hb2c4 : 180 * (b ^ 2 * c ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * b ^ 2) * (6 * c ^ 2) ≤ R * R := Int.mul_le_mul hR_b hR_c (by omega) hR_nonneg
    have h2 : ((5 * b ^ 2) * (6 * c ^ 2)) * (6 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * b ^ 2) * (6 * c ^ 2)) * (6 * c ^ 2) = 180 * (b ^ 2 * c ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hc6 : 216 * (c ^ 2 * c ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (6 * c ^ 2) * (6 * c ^ 2) ≤ R * R := Int.mul_le_mul hR_c hR_c (by omega) hR_nonneg
    have h2 : ((6 * c ^ 2) * (6 * c ^ 2)) * (6 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((6 * c ^ 2) * (6 * c ^ 2)) * (6 * c ^ 2) = 216 * (c ^ 2 * c ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hu1 : u1 ^ 2 = 25155807406718976 * (x ^ 2 * b ^ 2 * c ^ 2) := by
    dsimp only [u1]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu2 : u2 ^ 2 = 2795089711857664 * (b ^ 2 * b ^ 2 * b ^ 2) := by
    dsimp only [u2]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu3 : u3 ^ 2 = 25155807406718976 * (b ^ 2 * c ^ 2 * c ^ 2) := by
    dsimp only [u3]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu4 : u4 ^ 2 = 44728910054346816 * (c ^ 2 * c ^ 2 * c ^ 2) := by
    dsimp only [u4]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hcomb : 5000000 * (u1 + u2 + u3 + u4) ^ 2 ≤ (29246464 * R) ^ 3 := by
    have hpow : (29246464 * R) ^ 3 = 25016128415120012345344 * R ^ 3 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    rw [hpow]
    have h1 : 27000 * u1 ^ 2 ≤ 450 * 25155807406718976 * R ^ 3 := by rw [hu1]; omega
    have h2 : 27000 * u2 ^ 2 ≤ 216 * 2795089711857664 * R ^ 3 := by rw [hu2]; omega
    have h3 : 27000 * u3 ^ 2 ≤ 150 * 25155807406718976 * R ^ 3 := by rw [hu3]; omega
    have h4 : 27000 * u4 ^ 2 ≤ 125 * 44728910054346816 * R ^ 3 := by rw [hu4]; omega
    have hR3_nn : 0 ≤ R ^ 3 := by
      have : R ^ 3 = (R * R) * R := by simp [Int.pow_succ, Int.pow_zero]
      rw [this]; exact Int.mul_nonneg (Int.mul_nonneg hR_nonneg hR_nonneg) hR_nonneg
    omega
  rw [herr_eq]
  have hcomb' : 5000000 * (158605824 * x * b * c - 52868608 * b ^ 3 + 158605824 * b * c ^ 2 - 211492104 * c ^ 3) ^ 2 ≤
      (29246464 * R) ^ 3 := by
    have hequ : u1 + u2 + u3 + u4 =
        158605824 * x * b * c - 52868608 * b ^ 3 + 158605824 * b * c ^ 2 - 211492104 * c ^ 3 := by
      dsimp only [u1, u2, u3, u4]; grind
    rwa [hequ] at hcomb
  exact Int.le_trans hcomb' hQ3

/-- If `v` is a local minimum of `QzV` under multiplication by `u` and `u⁻¹` and `norm v = 1`,
    then `QzV v ≤ 17 * 5408^2` (forcing `|v.c| ≤ 1`, `|v.b| ≤ 1`, `|v.a - 2*v.c| ≤ 2`). -/
theorem local_min_unit_bounded {v : ZAlpha} (hn : norm v = 1)
    (h1 : QzV v ≤ QzV (v * fundU)) (h2 : QzV v ≤ QzV (v * fundUInv)) :
    QzV v ≤ 17 * 29246464 := by
  let a := v.a; let b := v.b; let c := v.c
  have h1' : Qz a b c ≤ Qz (a - 2 * b - 2 * c) (-a + 4 * b + c) (-a - b + 4 * c) := by
    unfold QzV at h1; rw [mul_fundU_coords] at h1; exact h1
  have h2' : Qz a b c ≤ Qz (17 * a + 10 * b + 6 * c) (3 * a + 2 * b + c) (5 * a + 3 * b + 2 * c) := by
    unfold QzV at h2; rw [mul_fundUInv_coords] at h2; exact h2
  have hF1 := F1_sos a b c
  have hF2 := F2_sos a b c
  have hL2_le : Lz a b c ^ 2 ≤ 44 * Mz a b c := by omega
  have hM_le : Mz a b c ≤ 260 * Lz a b c ^ 2 := by omega
  let S := Lz a b c ^ 2
  let W := Mz a b c
  have hS_nn : 0 ≤ S := int_pow2_nonneg (Lz a b c)
  have hW_nn : 0 ≤ W := Mz_nonneg a b c
  -- (S + 2W)^3 ≤ 4292 * S * W^2
  have hQ3_le : Qz a b c ^ 3 ≤ 4292 * (Lz a b c * Mz a b c) ^ 2 := by
    have hSW2 : (Lz a b c * Mz a b c) ^ 2 = S * W ^ 2 := by
      dsimp only [S, W]; simp [Int.pow_succ, Int.pow_zero]; grind
    have hQ_eq : Qz a b c ^ 3 = S ^ 3 + 6 * (S ^ 2 * W) + 12 * (S * W ^ 2) + 8 * W ^ 3 := by
      dsimp only [S, W]; unfold Qz; simp [Int.pow_succ, Int.pow_zero]; grind
    have hS3 : S ^ 3 ≤ 1936 * (S * W ^ 2) := by
      have hsq : S * S ≤ (44 * W) * (44 * W) := Int.mul_le_mul hL2_le hL2_le hS_nn (by omega)
      have hcu : S * (S * S) ≤ S * ((44 * W) * (44 * W)) := Int.mul_le_mul_of_nonneg_left hsq hS_nn
      have hL : S * (S * S) = S ^ 3 := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : S * ((44 * W) * (44 * W)) = 1936 * (S * W ^ 2) := by simp [Int.pow_succ, Int.pow_zero]; grind
      rw [hL, hR] at hcu; exact hcu
    have hS2W : S ^ 2 * W ≤ 44 * (S * W ^ 2) := by
      have h1 : S * (S * W) ≤ (44 * W) * (S * W) :=
        Int.mul_le_mul_of_nonneg_right hL2_le (Int.mul_nonneg hS_nn hW_nn)
      have hL : S * (S * W) = S ^ 2 * W := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : (44 * W) * (S * W) = 44 * (S * W ^ 2) := by simp [Int.pow_succ, Int.pow_zero]; grind
      rw [hL, hR] at h1; exact h1
    have hW3 : W ^ 3 ≤ 260 * (S * W ^ 2) := by
      have h1 : W * W ^ 2 ≤ (260 * S) * W ^ 2 :=
        Int.mul_le_mul_of_nonneg_right hM_le (int_pow2_nonneg W)
      have hL : W * W ^ 2 = W ^ 3 := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : (260 * S) * W ^ 2 = 260 * (S * W ^ 2) := by grind
      rw [hL, hR] at h1; exact h1
    rw [hSW2, hQ_eq]; omega
  have hrem := norm_remainder_bound a b c
  have hn_eq : norm ⟨a, b, c⟩ = 1 := hn
  rw [hn_eq, Int.mul_one] at hrem
  -- 10 * (LM)^2 ≤ 11 * (5408^3)^2 + 110 * (5408^3 - LM)^2
  have hLM_sq : 10 * (Lz a b c * Mz a b c) ^ 2 ≤
      11 * (158164877312 : Int) ^ 2 + 110 * (158164877312 - Lz a b c * Mz a b c) ^ 2 := by
    have hsq : 0 ≤ (11 * (158164877312 : Int) - 10 * (Lz a b c * Mz a b c)) ^ 2 := int_pow2_nonneg _
    have h2 : 11 * (158164877312 : Int) ^ 2 + 110 * (158164877312 - Lz a b c * Mz a b c) ^ 2 -
              10 * (Lz a b c * Mz a b c) ^ 2 =
              (11 * 158164877312 - 10 * (Lz a b c * Mz a b c)) ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    omega
  have hQ3_num : Qz a b c ^ 3 ≤ (17 * 29246464 : Int) ^ 3 := by omega
  by_cases hle : Qz a b c ≤ 17 * 29246464
  · exact hle
  · exfalso
    have hgt : 17 * 29246464 + 1 ≤ Qz a b c := by omega
    have hsq : (17 * 29246464 + 1 : Int) * (17 * 29246464 + 1) ≤ Qz a b c * Qz a b c :=
      Int.mul_le_mul hgt hgt (by decide) (Qz_nonneg a b c)
    have hcu : (17 * 29246464 + 1 : Int) * (17 * 29246464 + 1) * (17 * 29246464 + 1) ≤
               Qz a b c * Qz a b c * Qz a b c :=
      Int.mul_le_mul hsq hgt (by decide) (Int.mul_nonneg (Qz_nonneg a b c) (Qz_nonneg a b c))
    have hQ_pow : Qz a b c ^ 3 = Qz a b c * Qz a b c * Qz a b c := by simp [Int.pow_succ, Int.pow_zero]
    rw [hQ_pow] at hQ3_num
    omega

/-- Finite 45-point box classification: the ONLY unit `v ∈ Z[α]` with `QzV v ≤ 17 * 5408^2` is `1`. -/
theorem small_unit_classification {v : ZAlpha} (hn : norm v = 1) (hQ : QzV v ≤ 17 * 29246464) :
    v = 1 := by
  have hbox := Qbox_sos v.a v.b v.c
  have hR : 2 * (v.a - 2 * v.c) ^ 2 + 5 * v.b ^ 2 + 6 * v.c ^ 2 ≤ 17 := by
    unfold QzV at hQ; omega
  have hx2 : (v.a - 2 * v.c) ^ 2 ≤ 8 := by
    have := int_pow2_nonneg v.b; have := int_pow2_nonneg v.c; omega
  have hb2 : v.b ^ 2 ≤ 3 := by
    have := int_pow2_nonneg (v.a - 2 * v.c); have := int_pow2_nonneg v.c; omega
  have hc2 : v.c ^ 2 ≤ 2 := by
    have := int_pow2_nonneg (v.a - 2 * v.c); have := int_pow2_nonneg v.b; omega
  have hbound1 : ∀ z : Int, z ^ 2 ≤ 3 → z = -1 ∨ z = 0 ∨ z = 1 := by
    intro z hz
    by_cases hle : -1 ≤ z ∧ z ≤ 1
    · omega
    · exfalso
      have h2 : 2 ≤ z.natAbs := by omega
      have hsq : 4 ≤ z.natAbs * z.natAbs := Nat.mul_le_mul h2 h2
      have hcast : ((z.natAbs * z.natAbs : Nat) : Int) = z ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
  have hbound2 : ∀ z : Int, z ^ 2 ≤ 8 → z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by
    intro z hz
    by_cases hle : -2 ≤ z ∧ z ≤ 2
    · omega
    · exfalso
      have h3 : 3 ≤ z.natAbs := by omega
      have hsq : 9 ≤ z.natAbs * z.natAbs := Nat.mul_le_mul h3 h3
      have hcast : ((z.natAbs * z.natAbs : Nat) : Int) = z ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
  rcases hbound1 v.c (by omega) with hc | hc | hc <;>
  rcases hbound1 v.b hb2 with hb | hb | hb <;>
  rcases hbound2 (v.a - 2 * v.c) hx2 with hx | hx | hx | hx | hx
  all_goals
    have ha : v.a = 2 * v.c + (v.a - 2 * v.c) := by omega
    rw [hx, hc] at ha
    have hv_eq : v = ⟨v.a, v.b, v.c⟩ := rfl
    rw [ha, hb, hc] at hv_eq
    rw [hv_eq] at hn ⊢
    first
    | rfl
    | exact absurd hn (by decide)

/-- **Fundamental Unit Theorem in `Z[α]` (100% Pure `Int`, Zero `Real`!)**:
    every `v ∈ Z[α]` with `norm v = 1` is either `u^n` (`n : Nat`) or `(u⁻¹)^(n + 1)` (`n : Nat`). -/
theorem zalpha_unit_is_pow_aux : ∀ (M : Nat) (v : ZAlpha), (QzV v).natAbs = M → norm v = 1 →
    (∃ n : Nat, v = fundU ^ n) ∨ (∃ n : Nat, v = fundUInv ^ (n + 1)) := by
  intro M; induction M using Nat.strongRecOn with
  | ind M ih =>
    intro v hM hn
    have hQ_nn : 0 ≤ QzV v := Qz_nonneg v.a v.b v.c
    by_cases h1 : QzV (v * fundU) < QzV v
    · have hQ1_nn : 0 ≤ QzV (v * fundU) := Qz_nonneg _ _ _
      have hlt : (QzV (v * fundU)).natAbs < M := by omega
      rcases ih (QzV (v * fundU)).natAbs hlt (v * fundU) rfl (by rw [norm_mul_fundU]; exact hn) with
        ⟨n, hvn⟩ | ⟨n, hvn⟩
      · cases n with
        | zero =>
          right; refine ⟨0, ?_⟩
          rw [pow_zero] at hvn
          calc v = v * 1 := (mul_one v).symm
            _ = v * (fundU * fundUInv) := by rw [fundU_mul_inv]
            _ = (v * fundU) * fundUInv := (mul_assoc _ _ _).symm
            _ = 1 * fundUInv := by rw [hvn]
            _ = fundUInv ^ 1 := by rw [one_mul, pow_one]
        | succ n' =>
          left; refine ⟨n', ?_⟩
          calc v = v * 1 := (mul_one v).symm
            _ = v * (fundU * fundUInv) := by rw [fundU_mul_inv]
            _ = (v * fundU) * fundUInv := (mul_assoc _ _ _).symm
            _ = (fundU ^ n' * fundU) * fundUInv := by rw [hvn, pow_succ]
            _ = fundU ^ n' * (fundU * fundUInv) := mul_assoc _ _ _
            _ = fundU ^ n' := by rw [fundU_mul_inv, mul_one]
      · right; refine ⟨n + 1, ?_⟩
        calc v = v * 1 := (mul_one v).symm
          _ = v * (fundU * fundUInv) := by rw [fundU_mul_inv]
          _ = (v * fundU) * fundUInv := (mul_assoc _ _ _).symm
          _ = fundUInv ^ (n + 1) * fundUInv := by rw [hvn]
          _ = fundUInv ^ (n + 2) := rfl
    · by_cases h2 : QzV (v * fundUInv) < QzV v
      · have hQ2_nn : 0 ≤ QzV (v * fundUInv) := Qz_nonneg _ _ _
        have hlt : (QzV (v * fundUInv)).natAbs < M := by omega
        rcases ih (QzV (v * fundUInv)).natAbs hlt (v * fundUInv) rfl
          (by rw [norm_mul_fundUInv]; exact hn) with ⟨n, hvn⟩ | ⟨n, hvn⟩
        · left; refine ⟨n + 1, ?_⟩
          calc v = v * 1 := (mul_one v).symm
            _ = v * (fundUInv * fundU) := by rw [fundUInv_mul]
            _ = (v * fundUInv) * fundU := (mul_assoc _ _ _).symm
            _ = fundU ^ n * fundU := by rw [hvn]
            _ = fundU ^ (n + 1) := rfl
        · cases n with
          | zero =>
            left; refine ⟨0, ?_⟩
            calc v = v * 1 := (mul_one v).symm
              _ = v * (fundUInv * fundU) := by rw [fundUInv_mul]
              _ = (v * fundUInv) * fundU := (mul_assoc _ _ _).symm
              _ = fundUInv * fundU := by rw [hvn, pow_one]
              _ = fundU ^ 0 := fundUInv_mul
          | succ n' =>
            right; refine ⟨n', ?_⟩
            calc v = v * 1 := (mul_one v).symm
              _ = v * (fundUInv * fundU) := by rw [fundUInv_mul]
              _ = (v * fundUInv) * fundU := (mul_assoc _ _ _).symm
              _ = (fundUInv ^ (n' + 1) * fundUInv) * fundU := by rw [hvn, pow_succ]
              _ = fundUInv ^ (n' + 1) * (fundUInv * fundU) := mul_assoc _ _ _
              _ = fundUInv ^ (n' + 1) := by rw [fundUInv_mul, mul_one]
      · have hle : QzV v ≤ 17 * 29246464 :=
          local_min_unit_bounded hn (by omega) (by omega)
        have hv1 : v = 1 := small_unit_classification hn hle
        exact Or.inl ⟨0, hv1⟩

theorem zalpha_unit_is_pow (v : ZAlpha) (hn : norm v = 1) :
    (∃ n : Nat, v = fundU ^ n) ∨ (∃ n : Nat, v = fundUInv ^ (n + 1)) :=
  zalpha_unit_is_pow_aux (QzV v).natAbs v rfl hn

/-! ============================================================================
    PART 3: Negative Powers Positivity & Skolem's 3-Adic Method
    ============================================================================ -/

/-- Every negative power `(u⁻¹)^(n + 1)` has strictly positive coordinates. -/
theorem fundUInv_pow_pos : ∀ n : Nat,
    0 < (fundUInv ^ (n + 1)).a ∧ 0 < (fundUInv ^ (n + 1)).b ∧ 0 < (fundUInv ^ (n + 1)).c
  | 0 => by refine ⟨by decide, by decide, by decide⟩
  | n + 1 => by
    rcases fundUInv_pow_pos n with ⟨ha, hb, hc⟩
    rw [pow_succ, mul_fundUInv_coords]
    dsimp only
    exact ⟨by omega, by omega, by omega⟩

theorem fundUInv_pow_c_ne_zero (n : Nat) : (fundUInv ^ (n + 1)).c ≠ 0 := by
  have := (fundUInv_pow_pos n).2.2; omega

/-! ### 3.1 Skolem's 3-Adic Method on `u^n` (`(u^n).c = 0 ↔ n = 0`) -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_gt : ∀ a b : Nat, a < b → choose a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    simp only [choose, choose_gt a b (by omega), choose_gt a (b + 1) (by omega)]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by simp only [choose, choose_self n, choose_gt n (n + 1) (by omega)]

theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by simp only [choose, choose_one n]; omega

theorem mul_choose_succ : ∀ n j : Nat, (j + 1) * choose (n + 1) (j + 1) = (n + 1) * choose n j
  | 0, 0 => rfl
  | 0, j + 1 => by simp [choose]
  | n + 1, 0 => by simp [choose, choose_one]; omega
  | n + 1, j + 1 => by
    have ih1 := mul_choose_succ n j
    have ih2 := mul_choose_succ n (j + 1)
    have hdef : choose (n + 2) (j + 2) = choose (n + 1) (j + 1) + choose (n + 1) (j + 2) := rfl
    rw [hdef, Nat.mul_add]
    have h1 : (j + 2) * choose (n + 1) (j + 1) =
              choose (n + 1) (j + 1) + (j + 1) * choose (n + 1) (j + 1) := by grind
    have h2 : (j + 2) * choose (n + 1) (j + 2) = (n + 1) * choose n (j + 1) := ih2
    have h3 : (n + 2) * choose (n + 1) (j + 1) =
              choose (n + 1) (j + 1) + (n + 1) * choose (n + 1) (j + 1) := by grind
    have h4 : choose (n + 1) (j + 1) = choose n j + choose n (j + 1) := rfl
    rw [h1, ih1, h2, h3, h4, Nat.mul_add]; grind

def sum_range (f : Nat → ZAlpha) : Nat → ZAlpha
  | 0 => 0
  | n + 1 => sum_range f n + f n

theorem mul_sum_range (x : ZAlpha) (f : Nat → ZAlpha) :
    ∀ n : Nat, x * sum_range f n = sum_range (fun j => x * f j) n
  | 0 => by simp only [sum_range]; za_ring
  | n + 1 => by simp only [sum_range, mul_add, mul_sum_range x f n]

/-- Exact binomial expansion of `u^(3k) = (1 + 3 γ)^k` in `Z[α]`. -/
def binomTerm (k j : Nat) : ZAlpha :=
  scale ((choose k j : Int) * (3 : Int) ^ j) (gamma ^ j)

theorem fundU_three_mul_pow (k : Nat) :
    fundU ^ (3 * k) = sum_range (binomTerm k) (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : fundU ^ (3 * (k + 1)) = (1 + scale 3 gamma) * fundU ^ (3 * k) := by
      rw [Nat.mul_succ, pow_add, mul_comm, fundU_cube_eq]
    rw [hstep, ih, add_mul, one_mul, mul_sum_range]
    have hshift : ∀ m : Nat,
        sum_range (binomTerm k) (m + 1) + sum_range (fun j => scale 3 gamma * binomTerm k j) m =
        sum_range (binomTerm (k + 1)) (m + 1) := by
      intro m; induction m with
      | zero => simp only [sum_range, zero_add, add_zero, binomTerm, choose]
      | succ m ihm =>
        have hstep_m :
            sum_range (binomTerm k) (m + 2) +
            sum_range (fun j => scale 3 gamma * binomTerm k j) (m + 1) =
            (sum_range (binomTerm k) (m + 1) +
             sum_range (fun j => scale 3 gamma * binomTerm k j) m) +
            (binomTerm k (m + 1) + scale 3 gamma * binomTerm k m) := by
          simp only [sum_range]; za_ring
        rw [hstep_m, ihm]
        simp only [sum_range]
        congr 1
        unfold binomTerm
        rw [scale_mul_left, scale_mul_right, scale_scale, mul_comm gamma (gamma ^ m), ← pow_succ]
        have hpow_m : (3 : Int) * ((choose k m : Int) * (3 : Int) ^ m) =
                      (choose k m : Int) * (3 : Int) ^ (m + 1) := by
          rw [Int.pow_succ]; grind
        rw [hpow_m, add_scale]
        congr 1
        have hch : (choose (k + 1) (m + 1) : Int) = (choose k m : Int) + (choose k (m + 1) : Int) := by
          simp [choose, Int.natCast_add]
        rw [hch]; grind
    have hfinal := hshift k
    have hlast : scale 3 gamma * binomTerm k k = binomTerm (k + 1) (k + 1) := by
      unfold binomTerm
      rw [scale_mul_left, scale_mul_right, scale_scale, mul_comm gamma (gamma ^ k), ← pow_succ]
      congr 1
      rw [choose_self k, choose_self (k + 1), Int.pow_succ]; grind
    have hsplit2 : sum_range (fun j => scale 3 gamma * binomTerm k j) (k + 1) =
                   sum_range (fun j => scale 3 gamma * binomTerm k j) k +
                   scale 3 gamma * binomTerm k k := rfl
    rw [hsplit2, ← add_assoc, hfinal, hlast]
    rfl

theorem exists_three_val : ∀ n : Nat, 0 < n → ∃ e m : Nat, n = 3 ^ e * m ∧ m % 3 ≠ 0 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos
    by_cases h3 : n % 3 = 0
    · have hlt : n / 3 < n := by omega
      have hpos' : 0 < n / 3 := by omega
      rcases ih (n / 3) hlt hpos' with ⟨e, m, heq, hm⟩
      refine ⟨e + 1, m, ?_, hm⟩
      have : n = 3 * (n / 3) := by omega
      rw [this, heq, Nat.pow_succ, Nat.mul_comm (3 ^ e) 3, Nat.mul_assoc]
    · exact ⟨0, n, by simp, h3⟩

theorem three_pow_le_imp_add2_le (v : Nat) : ∀ n : Nat, 3 ≤ n → 3 ^ v ≤ n → v + 2 ≤ n := by
  induction v with
  | zero => intro n hn _; omega
  | succ v ih =>
    intro n hn hle
    have hv_le : 3 ^ v ≤ n / 3 := by rw [Nat.pow_succ] at hle; omega
    by_cases h3 : 3 ≤ n / 3
    · have := ih (n / 3) h3 hv_le; omega
    · have h1 : 3 ^ v ≤ 2 := by omega
      have hv0 : v = 0 := by
        cases v with
        | zero => rfl
        | succ v' => rw [Nat.pow_succ] at h1; have := Nat.one_le_pow v' 3 (by decide); omega
      subst hv0; rw [Nat.pow_one] at hle; omega

/-- Key 3-adic divisibility: for all `k ≥ 1`, `j ≥ 2`, if `3^e ∣ k` then `3^(e+2) ∣ choose k j * 3^j`. -/
theorem three_val_choose_ge2 {k e j : Nat} (hk : 3 ^ e ∣ k) (hj : 2 ≤ j) :
    3 ^ (e + 2) ∣ choose k j * 3 ^ j := by
  cases k with
  | zero => simp [choose_gt 0 j (by omega)]
  | succ k' =>
    cases j with
    | zero => omega
    | succ j' =>
      have hmul := mul_choose_succ k' j'
      rcases exists_three_val (j' + 1) (by omega) with ⟨v, m, hjm, hm3⟩
      have h3v_le : 3 ^ v ≤ j' + 1 := by
        have hm1 : 1 ≤ m := by omega
        have := Nat.mul_le_mul_left (3 ^ v) hm1
        rw [Nat.mul_one, ← hjm] at this; exact this
      have hdiv_rhs : 3 ^ (e + (j' + 1)) ∣ (k' + 1) * choose k' j' * 3 ^ (j' + 1) := by
        rcases hk with ⟨q, hq⟩
        refine ⟨q * choose k' j', ?_⟩
        rw [hq, Nat.pow_add]; grind
      have hdiv_lhs : 3 ^ (e + (j' + 1)) ∣ (3 ^ v * m) * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) := by
        rw [← hjm, ← Nat.mul_assoc, hmul]; exact hdiv_rhs
      have hge : e + 2 ≤ e + (j' + 1) - v := by
        by_cases h2 : j' + 1 = 2
        · have hv0 : v = 0 := by
            rw [h2] at h3v_le
            cases v with
            | zero => rfl
            | succ v' => rw [Nat.pow_succ] at h3v_le; have := Nat.one_le_pow v' 3 (by decide); omega
          omega
        · have := three_pow_le_imp_add2_le v (j' + 1) (by omega) h3v_le; omega
      have hv_le_j : v ≤ j' + 1 := by omega
      have hcancel_v : 3 ^ (e + (j' + 1) - v) ∣ m * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) := by
        rcases hdiv_lhs with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hpow : 3 ^ (e + (j' + 1)) = 3 ^ v * 3 ^ (e + (j' + 1) - v) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, Nat.mul_assoc, Nat.mul_assoc] at hq
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by have := Nat.one_le_pow v 3 (by decide); omega)) hq
      have hcop : ∀ d : Nat, Nat.gcd (3 ^ d) m = 1 := by
        have h3_dvd_g : ∀ n g : Nat, g ∣ 3 ^ n → 1 < g → 3 ∣ g := by
          intro n; induction n with
          | zero => intro g hd hgt; have := Nat.le_of_dvd (by decide) hd; omega
          | succ n ihn =>
            intro g hd hgt
            by_cases h3g : 3 ∣ g
            · exact h3g
            · exfalso
              have hcop_g : Nat.gcd 3 g = 1 := by
                have hle : Nat.gcd 3 g ≤ 3 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 3 g)
                have hpos : 0 < Nat.gcd 3 g := Nat.gcd_pos_of_pos_left g (by decide)
                have : Nat.gcd 3 g = 1 ∨ Nat.gcd 3 g = 2 ∨ Nat.gcd 3 g = 3 := by omega
                rcases this with h1 | h2 | h3
                · exact h1
                · have := Nat.gcd_dvd_left 3 g; rw [h2] at this; exact absurd this (by decide)
                · have := Nat.gcd_dvd_right 3 g; rw [h3] at this; exact absurd this h3g
              have hd' : g ∣ 3 ^ n := by
                rw [Nat.pow_succ] at hd
                have h1 : g ∣ g * 3 ^ n := Nat.dvd_mul_right g _
                have h2 : g ∣ Nat.gcd (g * 3 ^ n) (3 * 3 ^ n) := Nat.dvd_gcd h1 (by rwa [Nat.mul_comm])
                rw [Nat.gcd_mul_right, Nat.gcd_comm g 3, hcop_g, Nat.one_mul] at h2; exact h2
              exact h3g (ihn g hd' hgt)
        intro d
        by_cases hg : Nat.gcd (3 ^ d) m = 1
        · exact hg
        · exfalso
          have hg_pos : 0 < Nat.gcd (3 ^ d) m :=
            Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero (by have := Nat.one_le_pow d 3 (by decide); omega))
          have h3m := Nat.dvd_trans (h3_dvd_g d (Nat.gcd (3 ^ d) m) (Nat.gcd_dvd_left _ _) (by omega)) (Nat.gcd_dvd_right _ _)
          rcases h3m with ⟨c, hc⟩; omega
      have hdiv_fin : 3 ^ (e + (j' + 1) - v) ∣ choose (k' + 1) (j' + 1) * 3 ^ (j' + 1) := by
        have h1 : 3 ^ (e + (j' + 1) - v) ∣ 3 ^ (e + (j' + 1) - v) * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) :=
          Nat.dvd_mul_right _ _
        have h2 := Nat.dvd_gcd h1 hcancel_v
        rw [Nat.gcd_mul_right, hcop _, Nat.one_mul] at h2; exact h2
      exact Nat.dvd_trans (Nat.pow_dvd_pow 3 hge) hdiv_fin

theorem dvd_sum_range_c_tail {d : Int} {f : Nat → ZAlpha} {s : Nat}
    (h : ∀ j : Nat, s ≤ j → d ∣ (f j).c) :
    ∀ n : Nat, s ≤ n → d ∣ ((sum_range f n).c - (sum_range f s).c) := by
  intro n; induction n with
  | zero =>
    intro hle; have hs0 : s = 0 := by omega
    subst hs0; exact ⟨0, by omega⟩
  | succ n ih =>
    intro hle
    by_cases hsn : s ≤ n
    · rcases ih hsn with ⟨q1, hq1⟩
      rcases h n hsn with ⟨q2, hq2⟩
      refine ⟨q1 + q2, ?_⟩
      show (sum_range f n).c + (f n).c - (sum_range f s).c = d * (q1 + q2)
      grind
    · have hseq : s = n + 1 := by omega
      subst hseq; exact ⟨0, by omega⟩

theorem dvd_scale_c {d k : Int} {x : ZAlpha} (h : d ∣ k) : d ∣ (scale k x).c := by
  rcases h with ⟨q, hq⟩
  refine ⟨q * x.c, ?_⟩
  show k * x.c = d * (q * x.c); rw [hq]; grind

theorem three_pow_nat_dvd_int {d a b : Nat} (h : 3 ^ d ∣ a * 3 ^ b) :
    ((3 ^ d : Nat) : Int) ∣ ((a : Int) * (3 : Int) ^ b) := by
  have heq : ((a * 3 ^ b : Nat) : Int) = (a : Int) * (3 : Int) ^ b := by
    rw [Int.natCast_mul]
    congr 1
  rw [← heq]
  exact Int.ofNat_dvd.mpr h

/-- **Skolem's 3-Adic Theorem for `u^n`**: for all `n : Nat`, `(u^n).c = 0 ↔ n = 0`. -/
theorem fundU_pow_c_eq_zero_iff (n : Nat) : (fundU ^ n).c = 0 ↔ n = 0 := by
  constructor
  · intro hc0
    let k := n / 3
    let r := n % 3
    have hn : n = 3 * k + r := by omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with hr0 | hr1 | hr2
    · -- Case r = 0: n = 3k
      rw [hn, hr0, Nat.add_zero, fundU_three_mul_pow k] at hc0
      by_cases hk1 : 1 ≤ k
      · exfalso
        rcases exists_three_val k hk1 with ⟨e, m, hkm, hm3⟩
        have htail : ((3 ^ (e + 2) : Nat) : Int) ∣
            ((sum_range (binomTerm k) (k + 1)).c - (sum_range (binomTerm k) 2).c) := by
          apply dvd_sum_range_c_tail _ (k + 1) (by omega)
          intro j hj
          apply dvd_scale_c
          exact three_pow_nat_dvd_int (three_val_choose_ge2 ⟨m, hkm⟩ hj)
        have hhead : (sum_range (binomTerm k) 2).c = -15 * (k : Int) := by
          have hadd_c : ∀ x y : ZAlpha, (x + y).c = x.c + y.c := fun _ _ => rfl
          have hscale_c : ∀ s : Int, ∀ x : ZAlpha, (scale s x).c = s * x.c := fun _ _ => rfl
          simp only [sum_range, binomTerm, hadd_c, hscale_c, choose_one]
          have h0 : (gamma ^ 0).c = 0 := rfl
          have h1 : (gamma ^ 1).c = -5 := rfl
          have hz : (0 : ZAlpha).c = 0 := rfl
          rw [hz, h0, h1, Int.pow_one]; grind
        rw [hc0, hhead] at htail
        have hdiv : ((3 ^ (e + 2) : Nat) : Int) ∣ (15 * (k : Int)) := by
          rcases htail with ⟨q, hq⟩; exact ⟨q, by omega⟩
        have hdiv_nat : 3 ^ (e + 2) ∣ 15 * k := Int.ofNat_dvd.mp hdiv
        rw [hkm] at hdiv_nat
        have h15 : 15 * (3 ^ e * m) = 3 ^ (e + 1) * (5 * m) := by rw [Nat.pow_succ]; grind
        rw [h15] at hdiv_nat
        rcases hdiv_nat with ⟨q, hq⟩
        have hpow_split : 3 ^ (e + 2) = 3 ^ (e + 1) * 3 := Nat.pow_succ 3 (e + 1)
        rw [hpow_split, Nat.mul_assoc] at hq
        have h3m : 5 * m = 3 * q :=
          Nat.eq_of_mul_eq_mul_left
            (Nat.pos_of_ne_zero (by have := Nat.one_le_pow (e + 1) 3 (by decide); omega)) hq
        omega
      · omega
    · -- Case r = 1: n = 3k + 1 → c ≡ -1 (mod 3), impossible!
      exfalso
      rw [hn, hr1, pow_add, pow_one, mul_comm, fundU_three_mul_pow k, mul_sum_range] at hc0
      have htail : (3 : Int) ∣
          ((sum_range (fun j => fundU * binomTerm k j) (k + 1)).c -
           (sum_range (fun j => fundU * binomTerm k j) 1).c) := by
        apply dvd_sum_range_c_tail _ (k + 1) (by omega)
        intro j hj
        have hscale : fundU * binomTerm k j =
            scale ((choose k j : Int) * (3 : Int) ^ j) (fundU * gamma ^ j) := by
          unfold binomTerm; exact scale_mul_right _ _ _
        rw [hscale]
        apply dvd_scale_c
        cases j with
        | zero => omega
        | succ j' =>
          refine ⟨(choose k (j' + 1) : Int) * (3 : Int) ^ j', ?_⟩
          rw [Int.pow_succ]; grind
      have hhead : (sum_range (fun j => fundU * binomTerm k j) 1).c = -1 := by
        simp only [sum_range, binomTerm, zero_add]
        rw [scale_mul_right]
        show ((choose k 0 : Int) * (3 : Int) ^ 0) * (fundU * gamma ^ 0).c = -1
        have h1 : (fundU * gamma ^ 0).c = -1 := by decide
        rw [h1]; simp [choose]
      rw [hc0, hhead] at htail
      rcases htail with ⟨q, hq⟩; omega
    · -- Case r = 2: n = 3k + 2 → c ≡ -4 ≡ 2 (mod 3), impossible!
      exfalso
      rw [hn, hr2, pow_add, mul_comm, fundU_three_mul_pow k, mul_sum_range] at hc0
      have htail : (3 : Int) ∣
          ((sum_range (fun j => fundU ^ 2 * binomTerm k j) (k + 1)).c -
           (sum_range (fun j => fundU ^ 2 * binomTerm k j) 1).c) := by
        apply dvd_sum_range_c_tail _ (k + 1) (by omega)
        intro j hj
        have hscale : fundU ^ 2 * binomTerm k j =
            scale ((choose k j : Int) * (3 : Int) ^ j) (fundU ^ 2 * gamma ^ j) := by
          unfold binomTerm; exact scale_mul_right _ _ _
        rw [hscale]
        apply dvd_scale_c
        cases j with
        | zero => omega
        | succ j' =>
          refine ⟨(choose k (j' + 1) : Int) * (3 : Int) ^ j', ?_⟩
          rw [Int.pow_succ]; grind
      have hhead : (sum_range (fun j => fundU ^ 2 * binomTerm k j) 1).c = -4 := by
        simp only [sum_range, binomTerm, zero_add]
        rw [scale_mul_right]
        show ((choose k 0 : Int) * (3 : Int) ^ 0) * (fundU ^ 2 * gamma ^ 0).c = -4
        have h1 : (fundU ^ 2 * gamma ^ 0).c = -4 := by decide
        rw [h1]; simp [choose]
      rw [hc0, hhead] at htail
      rcases htail with ⟨q, hq⟩; omega
  · rintro rfl; decide

/-! ============================================================================
    PART 4: Complete Solution of the Cubic Thue Equation & Mordell `t^2 - 2 = a^3`
    ============================================================================ -/

/-- **Complete Solution of the Cubic Thue Equation `x^3 + 3 x v^2 - 2 v^3 = 1`**:
    the ONLY integer solution is `(x, v) = (1, 0)`. -/
theorem thue_mordell_all_solutions (x v : Int) :
    x ^ 3 + 3 * x * v ^ 2 - 2 * v ^ 3 = 1 ↔ x = 1 ∧ v = 0 := by
  constructor
  · intro heq
    let w : ZAlpha := ⟨x, -v, 0⟩
    have hn : norm w = 1 := by
      dsimp only [w]; unfold norm
      simp only [Int.pow_succ, Int.pow_zero] at heq
      grind
    rcases zalpha_unit_is_pow w hn with ⟨n, hwn⟩ | ⟨n, hwn⟩
    · have hc0 : (fundU ^ n).c = 0 := by rw [← hwn]
      have hn0 : n = 0 := (fundU_pow_c_eq_zero_iff n).mp hc0
      rw [hn0, pow_zero] at hwn
      have ha : x = 1 := congrArg ZAlpha.a hwn
      have hb : -v = 0 := congrArg ZAlpha.b hwn
      exact ⟨ha, by omega⟩
    · exfalso
      have hc0 : (fundUInv ^ (n + 1)).c = 0 := by rw [← hwn]
      exact fundUInv_pow_c_ne_zero n hc0
  · rintro ⟨rfl, rfl⟩; decide

end ZAlpha

/-- Helper: `a^3 = -1 → a = -1`. -/
private theorem int_cube_eq_neg_one {a : Int} (h : a ^ 3 = -1) : a = -1 := by
  have hpow : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
  rw [hpow] at h
  by_cases hge : 0 ≤ a
  · have h2 : 0 ≤ a * a := Int.mul_nonneg hge hge
    have h3 : 0 ≤ a * a * a := Int.mul_nonneg h2 hge
    omega
  · by_cases hle : a ≤ -2
    · have h2 : 4 ≤ a * a := by
        have := Int.mul_le_mul (by omega : (2 : Int) ≤ -a) (by omega : (2 : Int) ≤ -a) (by decide) (by omega)
        have heq : (-a) * (-a) = a * a := by grind
        omega
      have h3 : 8 ≤ (-a) * (a * a) := by
        have := Int.mul_le_mul (by omega : (2 : Int) ≤ -a) h2 (by decide) (by omega)
        omega
      have heq : (-a) * (a * a) = -(a * a * a) := by grind
      omega
    · omega

/-- **Main Theorem 1 (Entry 040)**:
    Complete unconditional solution of Mordell's equation `t^2 - 2 = a^3` in `Int`:
    `t^2 - 2 = a^3 ↔ a = -1 ∧ (t = 1 ∨ t = -1)`. -/
theorem mordell_t2_sub_2_eq_a3_iff (a t : Int) :
    t ^ 2 - 2 = a ^ 3 ↔ a = -1 ∧ (t = 1 ∨ t = -1) := by
  constructor
  · intro heq
    rcases ZSqrt2.mordell_implies_cubic_thue heq with ⟨x, v, hthue, ht_cases⟩
    have ⟨hx, hv⟩ := (ZAlpha.thue_mordell_all_solutions x v).mp hthue
    subst hx; subst hv
    have ht : t = 1 ∨ t = -1 := by
      rcases ht_cases with ht1 | ht2
      · left; simpa [Int.pow_succ, Int.pow_zero] using ht1
      · right; simpa [Int.pow_succ, Int.pow_zero] using ht2
    have ha3 : a ^ 3 = -1 := by
      rcases ht with rfl | rfl
      · have h1 : (1 : Int) ^ 2 - 2 = -1 := by decide
        omega
      · have h1 : (-1 : Int) ^ 2 - 2 = -1 := by decide
        omega
    exact ⟨int_cube_eq_neg_one ha3, ht⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> decide

/-- **Main Theorem 2 (Erdős 364, `b = 1, s = 1` Branch)**:
    There is NO positive integer `a > 0` and integer `t` with `t^2 = a^3 + 2`. -/
theorem b1_s1_no_pos_solution {a t : Int} (ha : 0 < a) : t ^ 2 ≠ a ^ 3 + 2 := by
  intro heq
  have hsub : t ^ 2 - 2 = a ^ 3 := by omega
  have ⟨ha1, _⟩ := (mordell_t2_sub_2_eq_a3_iff a t).mp hsub
  omega

#print axioms ZSqrt2.zsqrt2_euclid_div
#print axioms ZSqrt2.zsqrt2_coprime_mul_eq_cube
#print axioms ZSqrt2.zsqrt2_unit_mod_cubes
#print axioms ZSqrt2.mordell_implies_cubic_thue
#print axioms ZAlpha.zalpha_unit_is_pow
#print axioms ZAlpha.fundUInv_pow_c_ne_zero
#print axioms ZAlpha.fundU_pow_c_eq_zero_iff
#print axioms ZAlpha.thue_mordell_all_solutions
#print axioms mordell_t2_sub_2_eq_a3_iff
#print axioms b1_s1_no_pos_solution

end MordellB1S1Complete


/-! ============================================================================
    SECTION G. Upgraded sieve closure:
    Entry 040 is proved in this file; Entry 043 joins the sieve coverage.
    ============================================================================ -/

namespace P364SieveClosureBridge

/-- Entry 043's kernel kill predicate: the branch `(b, s) = (1, 7)`. -/
def Entry043Kills (b s : Nat) : Prop := b = 1 ∧ s = 7

/-- **Entry 043 soundness**: every natural-number solution of the endpoint equation
    with `(b, s) = (1, 7)` is impossible.  Derived from the Int theorem
    `B1S7Complete.b1_s7_no_solution` (no integer solutions to `t^2 - 2 = 49 a^3`). -/
theorem entry043Kills_sound {b s : Nat} (h : Entry043Kills b s) :
    ∀ a t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  intro a t heq
  rcases h with ⟨rfl, rfl⟩
  have h' : t ^ 2 = a ^ 3 * 49 + 2 := by
    simpa [Nat.pow_succ, Nat.pow_zero] using heq
  have hInt : (t : Int) ^ 2 = 49 * (a : Int) ^ 3 + 2 := by
    have hcast : ((t ^ 2 : Nat) : Int) = ((a ^ 3 * 49 + 2 : Nat) : Int) := by rw [h']
    simp only [Int.natCast_pow, Int.natCast_add, Int.natCast_mul] at hcast
    simp at hcast
    omega
  exact B1S7Complete.b1_s7_no_solution (a : Int) (t : Int) (by omega)

/-- **Entry 040 proved in this file**: the Nat form of Mordell's no-solution theorem,
    derived from `MordellB1S1Complete.b1_s1_no_pos_solution`.  This upgrades
    `Entry040NoMordell` from an external interface hypothesis to a theorem. -/
theorem entry040NoMordell_proved : Entry040NoMordell := by
  intro a t ha heq
  have heqInt : (t : Int) ^ 2 = (a : Int) ^ 3 + 2 := by
    have hcast : ((t ^ 2 : Nat) : Int) = ((a ^ 3 + 2 : Nat) : Int) := by rw [heq]
    simp only [Int.natCast_pow, Int.natCast_add] at hcast
    exact hcast
  have haInt : (0 : Int) < (a : Int) := Int.natCast_pos.mpr ha
  exact MordellB1S1Complete.b1_s1_no_pos_solution (a := (a : Int)) (t := (t : Int)) haInt heqInt

/-- Backward-compatible Entry 040 soundness with the in-file proof. -/
theorem entry040Kills_sound_proved {a b s t : Nat} (hk : Entry040Kills b s)
    (ha : 0 < a) (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2) : False :=
  entry040Kills_sound hk entry040NoMordell_proved ha heq

/-- **Extended sieve coverage**: the four unconditional sieve disjuncts
    (Entry 030 on `(a, b)`, Entry 041 on `(b, s)`, Entry 040 on `(1, 1)`, Entry 043 on
    `(1, 7)`).  Entry 040 and Entry 043 are proved inside this file. -/
def SieveCoverage2 (C : Nat) : Prop :=
  ∀ a b s t : Nat,
    CubePairData a b s t →
    PowerfulMiddle a s →
    (a * b) ^ 2 < C →
    Entry030Kills a b ∨ Entry041Kills b s ∨ Entry040Kills b s ∨ Entry043Kills b s

/-- Unconditional sieve closure below `C` with the extended coverage (no OAI hypothesis,
    no `Entry040NoMordell` hypothesis). -/
theorem no_powerfulMiddle_cubePair_below_coverage2 {C : Nat}
    (hcov : SieveCoverage2 C) :
    ∀ a b s t : Nat, CubePairData a b s t → PowerfulMiddle a s →
      (a * b) ^ 2 < C → False := by
  intro a b s t hcp hmid hdisc
  rcases hcp with ⟨ha, hb, hs, ht, heq⟩
  rcases hcov a b s t ⟨ha, hb, hs, ht, heq⟩ hmid hdisc with h30 | h41 | h40k | h43
  · exact entry030Kills_sound h30 s t heq
  · exact entry041Kills_sound h41 a t heq
  · exact entry040Kills_sound_proved h40k ha heq
  · exact entry043Kills_sound h43 a t heq

/-- **Main upgraded closed-loop template**: only the OAI critical bound and
    `SieveCoverage2 C` are assumed. -/
theorem no_powerfulMiddle_cubePair_of_coverage2 {C : Nat}
    (habc : P364EndpointCubePairFromOAI.OpenAIExplicitABCBound 1 3 C)
    (hcov : SieveCoverage2 C) :
    ∀ a b s t : Nat, CubePairData a b s t → ¬ PowerfulMiddle a s := by
  intro a b s t hcp hmid
  rcases hcp with ⟨ha, hb, hs, ht, heq⟩
  have hdisc : (a * b) ^ 2 < C :=
    P364EndpointCubePairFromOAI.p364_cubePair_critical_exponent_disc_bound
      ha hb hs ht heq hmid habc
  exact no_powerfulMiddle_cubePair_below_coverage2 hcov a b s t
    ⟨ha, hb, hs, ht, heq⟩ hmid hdisc

/-- Upgraded `CubePairSolution` corollary. -/
theorem no_powerfulMiddle_cubePairSolution_of_coverage2 {C : Nat}
    (habc : P364EndpointCubePairFromOAI.OpenAIExplicitABCBound 1 3 C)
    (hcov : SieveCoverage2 C) :
    ∀ a b s t : Nat, CubePairSolution a b s t → ¬ PowerfulMiddle a s := by
  intro a b s t hsol hmid
  exact no_powerfulMiddle_cubePair_of_coverage2 habc hcov a b s t
    (cubePairSolution_to_data hsol) hmid

/-- Upgraded triple-level template; uses the explicit Entry 013 reduction `h013`. -/
theorem no_powerful_triple_of_coverage2 {C : Nat}
    (habc : P364EndpointCubePairFromOAI.OpenAIExplicitABCBound 1 3 C)
    (hcov : SieveCoverage2 C)
    (h013 : ∀ X : Nat, 1 < X → Triple X →
      ∃ a b s t : Nat, CubePairSolution a b s t ∧ PowerfulMiddle a s) :
    ∀ X : Nat, ¬ (1 < X ∧ Triple X) := by
  intro X hX
  rcases h013 X hX.1 hX.2 with ⟨a, b, s, t, hsol, hmid⟩
  exact no_powerfulMiddle_cubePairSolution_of_coverage2 habc hcov a b s t hsol hmid

#print axioms entry040NoMordell_proved
#print axioms entry043Kills_sound
#print axioms entry040Kills_sound_proved
#print axioms no_powerfulMiddle_cubePair_below_coverage2
#print axioms no_powerfulMiddle_cubePair_of_coverage2
#print axioms no_powerfulMiddle_cubePairSolution_of_coverage2
#print axioms no_powerful_triple_of_coverage2

end P364SieveClosureBridge


/-! ============================================================================
    SECTION H. Entry 059: full pure-Int proof of the `(b, s) = (5, 1)` branch,
    the embedded pure-Nat Entry 013 forward reduction, and the upgraded
    five-disjunct closure (Entries 030, 041, 040, 043 and 059).
    ============================================================================ -/

/-! ### H.1 Full Entry 059 body (copied from `lean/pure/B5S1Unconditional.lean`) -/
namespace B5S1Unconditional

/-! ### 1. Ring `Z[√10]` -/

structure Z10 where
  a : Int
  b : Int
  deriving DecidableEq

namespace Z10

@[ext]
theorem ext {x y : Z10} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

def zero : Z10 := ⟨0, 0⟩
def one : Z10 := ⟨1, 0⟩
def sqrt10 : Z10 := ⟨0, 1⟩
def eps : Z10 := ⟨3, 1⟩
def epsInv : Z10 := ⟨-3, 1⟩
def ofInt (k : Int) : Z10 := ⟨k, 0⟩

def add (x y : Z10) : Z10 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Z10) : Z10 := ⟨-x.a, -x.b⟩
def sub (x y : Z10) : Z10 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : Z10) : Z10 := ⟨x.a * y.a + 10 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def conj (x : Z10) : Z10 := ⟨x.a, -x.b⟩
def norm (x : Z10) : Int := x.a * x.a - 10 * (x.b * x.b)
def scale (k : Int) (x : Z10) : Z10 := ⟨k * x.a, k * x.b⟩
def pow (x : Z10) : Nat → Z10
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero Z10 := ⟨zero⟩
instance : One Z10 := ⟨one⟩
instance : OfNat Z10 0 := ⟨zero⟩
instance : OfNat Z10 1 := ⟨one⟩
instance : Add Z10 := ⟨add⟩
instance : Neg Z10 := ⟨neg⟩
instance : Sub Z10 := ⟨sub⟩
instance : Mul Z10 := ⟨mul⟩
instance : HPow Z10 Nat Z10 := ⟨pow⟩

local macro "z10_ring" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, add, sub, neg, mul, conj, scale, ofInt,
    zero, one, sqrt10, eps, epsInv] <;> grind))

theorem mul_comm (x y : Z10) : x * y = y * x := by z10_ring
theorem mul_assoc (x y z : Z10) : (x * y) * z = x * (y * z) := by z10_ring
theorem one_mul (x : Z10) : (1 : Z10) * x = x := by z10_ring
theorem mul_one (x : Z10) : x * (1 : Z10) = x := by z10_ring
theorem scale_mul_left (k : Int) (x y : Z10) : scale k x * y = scale k (x * y) := by z10_ring
theorem scale_mul_right (k : Int) (x y : Z10) : x * scale k y = scale k (x * y) := by z10_ring
theorem scale_scale (j k : Int) (x : Z10) : scale j (scale k x) = scale (j * k) x := by z10_ring
theorem scale_one (x : Z10) : scale 1 x = x := by z10_ring
theorem scale_neg_one (x : Z10) : scale (-1) x = -x := by z10_ring
theorem conj_mul (x y : Z10) : conj (x * y) = conj x * conj y := by z10_ring
theorem conj_conj (x : Z10) : conj (conj x) = x := by z10_ring
theorem mul_conj (x : Z10) : x * conj x = scale (norm x) 1 := by
  ext <;> simp only [HMul.hMul, Mul.mul, OfNat.ofNat, mul, conj, scale, norm, one] <;> grind
theorem conj_mul_self (x : Z10) : conj x * x = scale (norm x) 1 := by
  rw [mul_comm, mul_conj]

theorem norm_mul (x y : Z10) : norm (x * y) = norm x * norm y := by
  unfold norm; simp only [HMul.hMul, Mul.mul, mul]; grind

theorem norm_conj (x : Z10) : norm (conj x) = norm x := by
  unfold norm conj; grind

theorem norm_scale (k : Int) (x : Z10) : norm (scale k x) = k * k * norm x := by
  unfold norm scale; grind

theorem norm_neg (x : Z10) : norm (-x) = norm x := by
  unfold norm; simp only [Neg.neg, neg]; grind

theorem eps_mul_inv : eps * epsInv = 1 := by decide
theorem epsInv_mul : epsInv * eps = 1 := by decide
theorem norm_eps : norm eps = -1 := by decide
theorem norm_epsInv : norm epsInv = -1 := by decide

theorem pow_zero (x : Z10) : x ^ 0 = 1 := rfl
theorem pow_succ (x : Z10) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : Z10) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]

theorem cube_eq (x : Z10) : x ^ 3 = x * x * x := by
  rw [pow_succ, pow_succ, pow_succ, pow_zero, one_mul]

theorem norm_cube (x : Z10) : norm (x ^ 3) = norm x * norm x * norm x := by
  rw [cube_eq, norm_mul, norm_mul]

theorem scale_cube (k : Int) (x : Z10) : (scale k x) ^ 3 = scale (k * k * k) (x ^ 3) := by
  rw [cube_eq, cube_eq]; z10_ring

theorem neg_cube (x : Z10) : ((-x) ^ 3 : Z10) = -(x ^ 3 : Z10) := by
  rw [cube_eq, cube_eq]; z10_ring

theorem mul_cube (x y : Z10) : (x * y) ^ 3 = x ^ 3 * y ^ 3 := by
  rw [cube_eq, cube_eq, cube_eq]; z10_ring

/-- Cancellation of a nonzero integer scalar in `Z[√10]`. -/
theorem scale_cancel {k : Int} (hk : k ≠ 0) {x y : Z10} (h : scale k x = scale k y) : x = y := by
  ext
  · have ha : k * x.a = k * y.a := congrArg Z10.a h
    exact Int.eq_of_mul_eq_mul_left hk ha
  · have hb : k * x.b = k * y.b := congrArg Z10.b h
    exact Int.eq_of_mul_eq_mul_left hk hb

/-- Cancellation of a nonzero-norm element in `Z[√10]`. -/
theorem mul_left_cancel_of_norm_ne_zero {x y z : Z10} (hx : norm x ≠ 0) (h : x * y = x * z) :
    y = z := by
  have h1 : conj x * (x * y) = conj x * (x * z) := congrArg (conj x * ·) h
  rw [← mul_assoc, ← mul_assoc, conj_mul_self, scale_mul_left, scale_mul_left, one_mul, one_mul] at h1
  exact scale_cancel hx h1

/-- Divisibility by a nonzero-norm element: `π ∣ z ↔ norm π ∣ (z * conj π)` (componentwise). -/
def Dvd (x y : Z10) : Prop := ∃ q : Z10, y = x * q

theorem dvd_iff_scale_dvd {x y : Z10} (hx : norm x ≠ 0) :
    Dvd x y ↔ ∃ q : Z10, y * conj x = scale (norm x) q := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    calc (x * q) * conj x = q * (x * conj x) := by z10_ring
      _ = q * scale (norm x) 1 := by rw [mul_conj]
      _ = scale (norm x) q := by rw [scale_mul_right, mul_one]
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h1 : (y * conj x) * x = scale (norm x) q * x := congrArg (· * x) hq
    rw [mul_assoc, conj_mul_self, scale_mul_right, mul_one, scale_mul_left] at h1
    rw [mul_comm q x] at h1
    exact scale_cancel hx h1

/-! ### 2. Pure-`Int` Even-Norm Parity & Norm-10 / Norm-5 Lemmas -/

theorem two_dvd_norm_iff (x : Z10) : (2 : Int) ∣ norm x ↔ (2 : Int) ∣ x.a := by
  unfold norm
  constructor
  · intro ⟨k, hk⟩
    have hmod : (x.a * x.a) % 2 = 0 := by omega
    have hr : x.a % 2 = 0 ∨ x.a % 2 = 1 := by omega
    rcases hr with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · exfalso
      have : (x.a * x.a) % 2 = 1 := by rw [Int.mul_emod, h1]; decide
      omega
  · intro ⟨k, hk⟩
    refine ⟨2 * k * k - 5 * x.b * x.b, ?_⟩
    rw [hk]; grind

theorem two_dvd_mul_of_even_norm {x y : Z10} (hx : (2 : Int) ∣ norm x) (hy : (2 : Int) ∣ norm y) :
    ∃ z : Z10, x * y = scale 2 z := by
  rcases (two_dvd_norm_iff x).mp hx with ⟨xa, hxa⟩
  rcases (two_dvd_norm_iff y).mp hy with ⟨ya, hya⟩
  refine ⟨⟨2 * xa * ya + 5 * x.b * y.b, xa * y.b + x.b * ya⟩, ?_⟩
  ext <;> simp only [HMul.hMul, Mul.mul, mul, scale] <;> rw [hxa, hya] <;> grind

theorem norm_ne_pm_five (x : Z10) : norm x ≠ 5 ∧ norm x ≠ -5 := by
  unfold norm
  have hsq : ∀ n : Int, (n * n) % 5 = 0 ∨ (n * n) % 5 = 1 ∨ (n * n) % 5 = 4 := by
    intro n
    have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hr with h | h | h | h | h <;> (rw [Int.mul_emod, h]; decide)
  constructor <;> intro heq
  · have h5a : (5 : Int) ∣ x.a := by
      have h0 : (x.a * x.a) % 5 = 0 := by omega
      have hr : x.a % 5 = 0 ∨ x.a % 5 = 1 ∨ x.a % 5 = 2 ∨ x.a % 5 = 3 ∨ x.a % 5 = 4 := by omega
      rcases hr with h | h | h | h | h
      · exact Int.dvd_of_emod_eq_zero h
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
    rcases h5a with ⟨k, hk⟩
    rw [hk] at heq
    have h2 : (2 * (x.b * x.b)) % 5 = 4 := by
      have : 5 * (5 * (k * k) - 2 * (x.b * x.b)) = 5 := by grind
      have : 5 * (k * k) - 2 * (x.b * x.b) = 1 := by omega
      omega
    rcases hsq x.b with h | h | h <;>
      (rw [Int.mul_emod 2 (x.b * x.b), h] at h2; exact absurd h2 (by decide))
  · have h5a : (5 : Int) ∣ x.a := by
      have h0 : (x.a * x.a) % 5 = 0 := by omega
      have hr : x.a % 5 = 0 ∨ x.a % 5 = 1 ∨ x.a % 5 = 2 ∨ x.a % 5 = 3 ∨ x.a % 5 = 4 := by omega
      rcases hr with h | h | h | h | h
      · exact Int.dvd_of_emod_eq_zero h
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
    rcases h5a with ⟨k, hk⟩
    rw [hk] at heq
    have h2 : (2 * (x.b * x.b)) % 5 = 1 := by
      have : 5 * (5 * (k * k) - 2 * (x.b * x.b)) = -5 := by grind
      have : 5 * (k * k) - 2 * (x.b * x.b) = -1 := by omega
      omega
    rcases hsq x.b with h | h | h <;>
      (rw [Int.mul_emod 2 (x.b * x.b), h] at h2; exact absurd h2 (by decide))

theorem two_dvd_of_norm_pm_forty {x : Z10} (h : norm x = 40 ∨ norm x = -40) :
    ∃ y : Z10, x = scale 2 y ∧ (norm y = 10 ∨ norm y = -10) := by
  have h2a : (2 : Int) ∣ x.a := (two_dvd_norm_iff x).mp (by
    rcases h with h | h
    · exact ⟨20, by omega⟩
    · exact ⟨-20, by omega⟩)
  rcases h2a with ⟨xa, hxa⟩
  have h2b : (2 : Int) ∣ x.b := by
    unfold norm at h; rw [hxa] at h
    have hmod : (x.b * x.b) % 2 = 0 := by
      have h4 : 4 * (xa * xa) - 10 * (x.b * x.b) = 40 ∨ 4 * (xa * xa) - 10 * (x.b * x.b) = -40 := by
        rcases h with h | h
        · left; grind
        · right; grind
      rcases h4 with h4 | h4 <;> omega
    have hr : x.b % 2 = 0 ∨ x.b % 2 = 1 := by omega
    rcases hr with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · exfalso; rw [Int.mul_emod, h1] at hmod; exact absurd hmod (by decide)
  rcases h2b with ⟨xb, hxb⟩
  refine ⟨⟨xa, xb⟩, ?_, ?_⟩
  · ext <;> simp only [scale] <;> grind
  · unfold norm at h ⊢; rw [hxa, hxb] at h
    rcases h with h | h
    · left; grind
    · right; grind

theorem eq_sqrt10_mul_unit_of_norm_pm_ten {x : Z10} (h : norm x = 10 ∨ norm x = -10) :
    ∃ u : Z10, x = sqrt10 * u ∧ (norm u = 1 ∨ norm u = -1) := by
  have h2a : (2 : Int) ∣ x.a := (two_dvd_norm_iff x).mp (by
    rcases h with h | h
    · exact ⟨5, by omega⟩
    · exact ⟨-5, by omega⟩)
  have h5a : (5 : Int) ∣ x.a := by
    unfold norm at h
    have h0 : (x.a * x.a) % 5 = 0 := by rcases h with h | h <;> omega
    have hr : x.a % 5 = 0 ∨ x.a % 5 = 1 ∨ x.a % 5 = 2 ∨ x.a % 5 = 3 ∨ x.a % 5 = 4 := by omega
    rcases hr with h1 | h1 | h1 | h1 | h1
    · exact Int.dvd_of_emod_eq_zero h1
    · exfalso; rw [Int.mul_emod, h1] at h0; exact absurd h0 (by decide)
    · exfalso; rw [Int.mul_emod, h1] at h0; exact absurd h0 (by decide)
    · exfalso; rw [Int.mul_emod, h1] at h0; exact absurd h0 (by decide)
    · exfalso; rw [Int.mul_emod, h1] at h0; exact absurd h0 (by decide)
  rcases h2a with ⟨k2, hk2⟩
  rcases h5a with ⟨k5, hk5⟩
  have h10a : (10 : Int) ∣ x.a := ⟨k2 - 2 * k5, by omega⟩
  rcases h10a with ⟨c, hc⟩
  refine ⟨⟨x.b, c⟩, ?_, ?_⟩
  · ext <;> simp only [HMul.hMul, Mul.mul, mul, sqrt10] <;> grind
  · unfold norm at h ⊢; rw [hc] at h
    rcases h with h | h
    · right; grind
    · left; grind

/-! ### 3. Pure-`Int` Ideal Norm Reduction (`Cl(Z[√10]) = C_2`) -/

/-- Membership in the primitive 2-generator ideal `(a, b + √10)` of `Z[√10]`. -/
def InIdeal (a : Nat) (b : Int) (z : Z10) : Prop :=
  (a : Int) ∣ (z.a - b * z.b)

/-- No integer has square equal to `10`. -/
private theorem sq_ne_ten (r : Int) : r * r ≠ 10 := by
  intro h
  have hle : r.natAbs * r.natAbs = 10 := by
    have : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
    omega
  by_cases h4 : 4 ≤ r.natAbs
  · have := Nat.mul_le_mul h4 h4; omega
  · have : r.natAbs = 0 ∨ r.natAbs = 1 ∨ r.natAbs = 2 ∨ r.natAbs = 3 := by omega
    rcases this with h0 | h0 | h0 | h0 <;> rw [h0] at hle <;> omega

/-- Centered residue `r ≡ b (mod a)` with `|r| ≤ a / 2` (for `a ≥ 1`). -/
private theorem exists_centered_mod (a : Nat) (ha : 0 < a) (b : Int) :
    ∃ r : Int, (a : Int) ∣ (b - r) ∧ 2 * r.natAbs ≤ a := by
  let m := b % (a : Int)
  have hm0 : 0 ≤ m := Int.emod_nonneg b (by omega)
  have hma : m < (a : Int) := Int.emod_lt_of_pos b (by omega)
  by_cases hhalf : 2 * m ≤ (a : Int)
  · refine ⟨m, ?_, by omega⟩
    refine ⟨b / (a : Int), ?_⟩
    have := Int.emod_add_mul_ediv b (a : Int)
    grind
  · refine ⟨m - (a : Int), ?_, by omega⟩
    refine ⟨b / (a : Int) + 1, ?_⟩
    have := Int.emod_add_mul_ediv b (a : Int)
    grind

/-- **Core Elementary Class-Number-2 Theorem in `Z[√10]` (Zero Ideal Multiplication!)**:
    for every `a ≥ 1` and `b : Int` with `a ∣ b^2 - 10`, there exists `π ∈ Z[√10]` such that
    EITHER `(norm π).natAbs = a` and `π` divides every `z ∈ InIdeal a b`,
    OR `(norm π).natAbs = 2 * a` and `π` divides `2 * z` for every `z ∈ InIdeal a b`. -/
theorem inIdeal_gen : ∀ (a : Nat), 0 < a → ∀ (b : Int), (a : Int) ∣ (b * b - 10) →
    ∃ π : Z10,
      ((norm π).natAbs = a ∧ ∀ z : Z10, InIdeal a b z → Dvd π z) ∨
      ((norm π).natAbs = 2 * a ∧ ∀ z : Z10, InIdeal a b z → Dvd π (scale 2 z)) := by
  intro a; induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha b hb
    by_cases ha1 : a = 1
    · subst ha1
      refine ⟨1, Or.inl ⟨by decide, fun z _ => ⟨z, (one_mul z).symm⟩⟩⟩
    · by_cases ha2 : a = 2
      · subst ha2
        refine ⟨ofInt 2, Or.inr ⟨by decide, fun z _ => ⟨z, by z10_ring⟩⟩⟩
      · by_cases ha3 : a = 3
        · subst ha3
          have hb3 : b % 3 = 1 ∨ b % 3 = 2 := by
            rcases hb with ⟨k, hk⟩
            have hmod : (b * b - 10) % 3 = 0 := by rw [hk]; exact Int.mul_emod_right 3 k
            have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
            rcases hr with h0 | h1 | h2
            · exfalso
              have : (b * b) % 3 = 0 := by rw [Int.mul_emod, h0]; decide
              omega
            · exact Or.inl h1
            · exact Or.inr h2
          rcases hb3 with hb1 | hb2
          · -- b ≡ 1 (mod 3): π = 2 - √10, norm π = -6, |norm π| = 6 = 2 * 3
            refine ⟨⟨2, -1⟩, Or.inr ⟨by decide, fun z hz => ?_⟩⟩
            rw [dvd_iff_scale_dvd (by decide)]
            rcases hz with ⟨k, hk⟩
            have h3 : (3 : Int) ∣ (z.a - z.b) := by
              have hdiv : (3 : Int) ∣ (b - 1) := by rw [Int.dvd_iff_emod_eq_zero]; omega
              rcases hdiv with ⟨m, hm⟩
              refine ⟨k + m * z.b, ?_⟩; grind
            rcases h3 with ⟨q, hq⟩
            refine ⟨⟨-(2 * q + 4 * z.b), -(q + z.b)⟩, ?_⟩
            ext <;> simp only [HMul.hMul, Mul.mul, mul, conj, scale, norm] <;> grind
          · -- b ≡ 2 (mod 3): π = 2 + √10, norm π = -6, |norm π| = 6 = 2 * 3
            refine ⟨⟨2, 1⟩, Or.inr ⟨by decide, fun z hz => ?_⟩⟩
            rw [dvd_iff_scale_dvd (by decide)]
            rcases hz with ⟨k, hk⟩
            have h3 : (3 : Int) ∣ (z.a + z.b) := by
              have hdiv : (3 : Int) ∣ (b + 1) := by rw [Int.dvd_iff_emod_eq_zero]; omega
              rcases hdiv with ⟨m, hm⟩
              refine ⟨k + m * z.b, ?_⟩; grind
            rcases h3 with ⟨q, hq⟩
            refine ⟨⟨-(2 * q - 4 * z.b), q - z.b⟩, ?_⟩
            ext <;> simp only [HMul.hMul, Mul.mul, mul, conj, scale, norm] <;> grind
        · -- Inductive step: a ≥ 4
          have ha4 : 4 ≤ a := by omega
          rcases exists_centered_mod a ha b with ⟨r, hbr, hr_le⟩
          have hr_dvd : (a : Int) ∣ (r * r - 10) := by
            rcases hb with ⟨k, hk⟩
            rcases hbr with ⟨m, hm⟩
            refine ⟨k - m * (b + r), ?_⟩
            have : r = b - (a : Int) * m := by omega
            rw [this]; grind
          rcases hr_dvd with ⟨q, hq⟩
          let a' : Nat := q.natAbs
          have hq_ne0 : q ≠ 0 := by
            intro hq0; rw [hq0, Int.mul_zero] at hq
            exact sq_ne_ten r (by omega)
          have ha'_pos : 0 < a' := Nat.pos_of_ne_zero (by intro h; exact hq_ne0 (Int.natAbs_eq_zero.mp h))
          have ha'_lt : a' < a := by
            have habs : a * a' = (r * r - 10).natAbs := by
              have h1 := congrArg Int.natAbs hq
              rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
              exact h1.symm
            have hr2_le : 4 * (r.natAbs * r.natAbs) ≤ a * a := by
              have h1 := Nat.mul_le_mul hr_le hr_le
              grind
            have hr_sq : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
            by_cases ha7 : 7 ≤ a
            · by_cases h10 : r.natAbs * r.natAbs ≤ 10
              · have hdiff : (r * r - 10).natAbs ≤ 10 := by rw [← hr_sq]; omega
                have h49 : 49 ≤ a * a := Nat.mul_le_mul ha7 ha7
                have hmul : a * a' < a * a := by omega
                exact Nat.lt_of_mul_lt_mul_left hmul
              · have hdiff : (r * r - 10).natAbs ≤ r.natAbs * r.natAbs := by rw [← hr_sq]; omega
                have hmul : a * a' < a * a := by omega
                exact Nat.lt_of_mul_lt_mul_left hmul
            · -- a ∈ {4, 5, 6}: r.natAbs ≤ 3, so |r^2 - 10| ≤ 10 < 16 ≤ a^2!
              have hr3 : r.natAbs ≤ 3 := by omega
              have hr9 : r.natAbs * r.natAbs ≤ 9 := Nat.mul_le_mul hr3 hr3
              have h10 : (r * r - 10).natAbs ≤ 10 := by rw [← hr_sq]; omega
              have h16 : 16 ≤ a * a := Nat.mul_le_mul ha4 ha4
              have hmul : a * a' < a * a := by omega
              exact Nat.lt_of_mul_lt_mul_left hmul
          have ha'_dvd : (a' : Int) ∣ ((-r) * (-r) - 10) := by
            have hsign : (a' : Int) ∣ q := by
              rcases Int.natAbs_eq q with hpos | hneg
              · exact ⟨1, by omega⟩
              · exact ⟨-1, by omega⟩
            rcases hsign with ⟨s, hs⟩
            refine ⟨(a : Int) * s, ?_⟩
            have : (-r) * (-r) - 10 = r * r - 10 := by grind
            rw [this, hq, hs]; grind
          -- Helper: for any z ∈ InIdeal a b, z * (r - √10) = a * w with w ∈ InIdeal a' (-r)!
          let μ : Z10 := ⟨r, 1⟩
          have hnorm_μ : norm μ = (a : Int) * q := by unfold norm μ; exact hq
          have hpull : ∀ z : Z10, InIdeal a b z →
              ∃ w : Z10, z * conj μ = scale (a : Int) w ∧ InIdeal a' (-r) w := by
            intro z hz
            have hzr : (a : Int) ∣ (z.a - r * z.b) := by
              rcases hz with ⟨k, hk⟩; rcases hbr with ⟨m, hm⟩
              refine ⟨k + m * z.b, ?_⟩; grind
            rcases hzr with ⟨k, hk⟩
            let w : Z10 := ⟨r * k + q * z.b, -k⟩
            refine ⟨w, ?_, ?_⟩
            · ext <;> simp only [HMul.hMul, Mul.mul, mul, conj, scale, μ, w]
              · grind
              · grind
            · unfold InIdeal
              have hsign : (a' : Int) ∣ q := by
                rcases Int.natAbs_eq q with hpos | hneg
                · exact ⟨1, by omega⟩
                · exact ⟨-1, by omega⟩
              rcases hsign with ⟨s, hs⟩
              refine ⟨s * z.b, ?_⟩
              dsimp only [w]; rw [hs]; grind
          -- Apply IH to (a', -r):
          rcases ih a' ha'_lt ha'_pos (-r) ha'_dvd with ⟨π', ⟨hnp', hdiv'⟩ | ⟨hnp', hdiv'⟩⟩
          · -- Subcase 1: |norm π'| = a' and π' ∣ w for all w ∈ InIdeal a' (-r)
            have hμ_in : InIdeal a' (-r) (conj μ) := by
              rcases hpull (ofInt a) ⟨1, by simp [ofInt]⟩ with ⟨w, hw, hwin⟩
              have heq : conj μ = w := by
                apply scale_cancel (by omega : (a : Int) ≠ 0)
                have h1 : ofInt a * conj μ = scale (a : Int) (conj μ) := by z10_ring
                rw [← h1, hw]
              rwa [heq]
            rcases hdiv' (conj μ) hμ_in with ⟨τ, hτ⟩
            have hnp'_ne0 : norm π' ≠ 0 := by intro h0; rw [h0] at hnp'; omega
            have hnτ : (norm τ).natAbs = a := by
              have h1 := congrArg (fun x => (norm x).natAbs) hτ
              rw [norm_conj, hnorm_μ, norm_mul, Int.natAbs_mul, Int.natAbs_mul,
                  Int.natAbs_natCast, hnp'] at h1
              exact Nat.eq_of_mul_eq_mul_left ha'_pos (by rw [Nat.mul_comm] at h1; exact h1.symm)
            have hnτ_ne0 : norm τ ≠ 0 := by intro h0; rw [h0] at hnτ; omega
            refine ⟨conj τ, Or.inl ⟨by rw [norm_conj]; exact hnτ, fun z hz => ?_⟩⟩
            rcases hpull z hz with ⟨w, hw, hwin⟩
            rcases hdiv' w hwin with ⟨w', hw'⟩
            have hzt : z * τ = scale (a : Int) w' := by
              apply mul_left_cancel_of_norm_ne_zero hnp'_ne0
              calc π' * (z * τ) = z * (π' * τ) := by z10_ring
                _ = z * conj μ := by rw [← hτ]
                _ = scale (a : Int) (π' * w') := by rw [hw, hw']
                _ = π' * scale (a : Int) w' := by rw [scale_mul_right]
            have hsign_τ : norm τ = (a : Int) ∨ norm τ = -(a : Int) := by
              rcases Int.natAbs_eq (norm τ) with hpos | hneg
              · left; omega
              · right; omega
            rcases hsign_τ with hpos | hneg
            · refine ⟨w', ?_⟩
              apply scale_cancel (by omega : (a : Int) ≠ 0)
              calc scale (a : Int) z = z * scale (norm τ) 1 := by rw [hpos, scale_mul_right, mul_one]
                _ = (z * τ) * conj τ := by rw [← mul_conj, mul_assoc]
                _ = scale (a : Int) w' * conj τ := by rw [hzt]
                _ = scale (a : Int) (conj τ * w') := by rw [scale_mul_left, mul_comm]
            · refine ⟨-w', ?_⟩
              apply scale_cancel (by omega : (a : Int) ≠ 0)
              calc scale (a : Int) z = scale (-1) (z * scale (norm τ) 1) := by
                    rw [hneg, scale_mul_right, mul_one, scale_scale]; congr 1; omega
                _ = scale (-1) ((z * τ) * conj τ) := by rw [← mul_conj, mul_assoc]
                _ = scale (-1) (scale (a : Int) w' * conj τ) := by rw [hzt]
                _ = scale (a : Int) (conj τ * (-w')) := by z10_ring
          · -- Subcase 2: |norm π'| = 2 * a' and π' ∣ 2 * w for all w ∈ InIdeal a' (-r)
            have hμ_in : InIdeal a' (-r) (conj μ) := by
              rcases hpull (ofInt a) ⟨1, by simp [ofInt]⟩ with ⟨w, hw, hwin⟩
              have heq : conj μ = w := by
                apply scale_cancel (by omega : (a : Int) ≠ 0)
                have h1 : ofInt a * conj μ = scale (a : Int) (conj μ) := by z10_ring
                rw [← h1, hw]
              rwa [heq]
            rcases hdiv' (conj μ) hμ_in with ⟨τ, hτ⟩
            have hnp'_ne0 : norm π' ≠ 0 := by intro h0; rw [h0] at hnp'; omega
            have hnτ : (norm τ).natAbs = 2 * a := by
              have h1 := congrArg (fun x => (norm x).natAbs) hτ
              rw [norm_scale, norm_conj, hnorm_μ, norm_mul,
                  Int.natAbs_mul (2 * 2), Int.natAbs_mul (a : Int),
                  Int.natAbs_mul (norm π'), Int.natAbs_natCast, hnp'] at h1
              have h4 : ((2 * 2 : Int).natAbs) = 4 := by decide
              rw [h4] at h1
              have hmul : (2 * a') * (2 * a) = (2 * a') * (norm τ).natAbs := by
                have : 4 * (a * a') = (2 * a') * (2 * a) := by grind
                rw [← this]; exact h1
              exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * a') hmul).symm
            refine ⟨conj τ, Or.inr ⟨by rw [norm_conj]; exact hnτ, fun z hz => ?_⟩⟩
            rcases hpull z hz with ⟨w, hw, hwin⟩
            rcases hdiv' w hwin with ⟨w', hw'⟩
            have hzt : z * τ = scale (a : Int) w' := by
              apply mul_left_cancel_of_norm_ne_zero hnp'_ne0
              calc π' * (z * τ) = z * (π' * τ) := by z10_ring
                _ = z * scale 2 (conj μ) := by rw [← hτ]
                _ = scale 2 (z * conj μ) := by rw [scale_mul_right]
                _ = scale (a : Int) (scale 2 w) := by rw [hw, scale_scale, scale_scale]; congr 1; omega
                _ = scale (a : Int) (π' * w') := by rw [hw']
                _ = π' * scale (a : Int) w' := by rw [scale_mul_right]
            have hsign_τ : norm τ = 2 * (a : Int) ∨ norm τ = -(2 * (a : Int)) := by
              rcases Int.natAbs_eq (norm τ) with hpos | hneg
              · left; omega
              · right; omega
            rcases hsign_τ with hpos | hneg
            · refine ⟨w', ?_⟩
              apply scale_cancel (by omega : (a : Int) ≠ 0)
              calc scale (a : Int) (scale 2 z) = z * scale (norm τ) 1 := by
                    rw [hpos, scale_scale, scale_mul_right, mul_one]; congr 1; omega
                _ = (z * τ) * conj τ := by rw [← mul_conj, mul_assoc]
                _ = scale (a : Int) w' * conj τ := by rw [hzt]
                _ = scale (a : Int) (conj τ * w') := by rw [scale_mul_left, mul_comm]
            · refine ⟨-w', ?_⟩
              apply scale_cancel (by omega : (a : Int) ≠ 0)
              calc scale (a : Int) (scale 2 z) = scale (-1) (z * scale (norm τ) 1) := by
                    rw [hneg, scale_scale, scale_mul_right, mul_one, scale_scale]; congr 1; omega
                _ = scale (-1) ((z * τ) * conj τ) := by rw [← mul_conj, mul_assoc]
                _ = scale (-1) (scale (a : Int) w' * conj τ) := by rw [hzt]
                _ = scale (a : Int) (conj τ * (-w')) := by z10_ring

/-! ### 4. Pure-`Int` Unit Descent Mod Cubes in `Z[√10]` -/

inductive UnitCoset where
  | one
  | eps
  | eps2
  deriving DecidableEq

def UnitCoset.toZ10 : UnitCoset → Z10
  | .one => 1
  | .eps => Z10.eps
  | .eps2 => Z10.eps * Z10.eps

private theorem unit_abs_eq {u : Z10} (hu : norm u = 1 ∨ norm u = -1) :
    u.a * u.a = 10 * (u.b * u.b) + 1 ∨ u.a * u.a = 10 * (u.b * u.b) - 1 := by
  unfold norm at hu
  rcases hu with h | h
  · left; omega
  · right; omega

private theorem unit_b_zero {u : Z10} (hu : norm u = 1 ∨ norm u = -1) (hb : u.b = 0) :
    u = 1 ∨ u = -1 := by
  unfold norm at hu; rw [hb] at hu
  have hsq : u.a * u.a = 1 := by
    rcases hu with h | h
    · omega
    · have : 0 ≤ u.a * u.a := by
        have := Int.natAbs_mul_self (a := u.a); omega
      omega
  have ha1 : u.a.natAbs * u.a.natAbs = 1 := by
    have : ((u.a.natAbs * u.a.natAbs : Nat) : Int) = u.a * u.a := Int.natAbs_mul_self
    omega
  have ha : u.a.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right ha1
  have hcases : u.a = 1 ∨ u.a = -1 := by omega
  rcases hcases with h1 | h1
  · left; ext <;> simp only [OfNat.ofNat, one, h1, hb]
  · right; ext <;> simp only [Neg.neg, neg, OfNat.ofNat, one, h1, hb]; rfl

private theorem unit_pos_descent {u : Z10} (hu : norm u = 1 ∨ norm u = -1)
    (ha : 0 < u.a) (hb : 0 < u.b) :
    (u * epsInv).b.natAbs < u.b.natAbs := by
  -- (u * (-3 + √10)).b = u.a - 3 * u.b.
  -- Since u.a^2 = 10 * u.b^2 ± 1 and u.b ≥ 1, we have 3 * u.b ≤ u.a < 4 * u.b!
  have hsq := unit_abs_eq hu
  have hlow : 3 * u.b ≤ u.a := by
    by_cases h : 3 * u.b ≤ u.a
    · exact h
    · exfalso
      have hlt : u.a ≤ 3 * u.b - 1 := by omega
      have hmul : u.a * u.a ≤ (3 * u.b - 1) * (3 * u.b - 1) :=
        Int.mul_le_mul hlt hlt (by omega) (by omega)
      have hdiff : (3 * u.b - 1) * (3 * u.b - 1) = 9 * (u.b * u.b) - 6 * u.b + 1 := by grind
      have hb2 : 1 ≤ u.b * u.b := Int.mul_le_mul hb hb (by decide) (by omega)
      rcases hsq with hs | hs <;> omega
  have hhigh : u.a < 4 * u.b := by
    by_cases h : u.a < 4 * u.b
    · exact h
    · exfalso
      have hge : 4 * u.b ≤ u.a := by omega
      have hmul : (4 * u.b) * (4 * u.b) ≤ u.a * u.a :=
        Int.mul_le_mul hge hge (by omega) (by omega)
      have h16 : (4 * u.b) * (4 * u.b) = 16 * (u.b * u.b) := by grind
      have hb2 : 1 ≤ u.b * u.b := Int.mul_le_mul hb hb (by decide) (by omega)
      rcases hsq with hs | hs <;> omega
  have hb_eq : (u * epsInv).b = u.a - 3 * u.b := by
    simp only [HMul.hMul, Mul.mul, mul, epsInv]; grind
  rw [hb_eq]; omega

private theorem unit_mod_cubes_aux : ∀ (B : Nat) (u : Z10), u.b.natAbs = B →
    (norm u = 1 ∨ norm u = -1) →
    ∃ (c : UnitCoset) (w : Z10), u = c.toZ10 * w ^ 3 := by
  intro B; induction B using Nat.strongRecOn with
  | ind B ih =>
    intro u hB hu
    by_cases hb0 : u.b = 0
    · rcases unit_b_zero hu hb0 with rfl | rfl
      · exact ⟨.one, 1, by decide⟩
      · exact ⟨.one, -1, by decide⟩
    · by_cases ha_neg : u.a < 0
      · have hneg_u : norm (-u) = 1 ∨ norm (-u) = -1 := by rwa [norm_neg]
        have hneg_b : (-u).b.natAbs = B := by
          have : (-u).b = -u.b := rfl
          rw [this, Int.natAbs_neg, hB]
        -- Recurse on -u (which has (-u).a > 0) — wait, same B! So handle sign directly:
        by_cases hb_pos : 0 < (-u).b
        · have hlt : ((-u) * epsInv).b.natAbs < B := by
            rw [← hneg_b]; exact unit_pos_descent hneg_u (by show 0 < -u.a; omega) hb_pos
          have hn' : norm ((-u) * epsInv) = 1 ∨ norm ((-u) * epsInv) = -1 := by
            rw [norm_mul, norm_epsInv]
            rcases hneg_u with h | h
            · right; omega
            · left; omega
          rcases ih _ hlt ((-u) * epsInv) rfl hn' with ⟨c, w, hw⟩
          have hu_eq : u = -(eps * ((-u) * epsInv)) := by
            calc u = -(-u) := by z10_ring
              _ = -((-u) * (epsInv * eps)) := by rw [epsInv_mul, mul_one]
              _ = -(eps * ((-u) * epsInv)) := by z10_ring
          rw [hu_eq, hw]
          cases c with
          | one => exact ⟨.eps, -w, by simp [UnitCoset.toZ10, neg_cube]; z10_ring⟩
          | eps => exact ⟨.eps2, -w, by simp [UnitCoset.toZ10, neg_cube]; z10_ring⟩
          | eps2 =>
            refine ⟨.one, -(eps * w), ?_⟩
            simp only [UnitCoset.toZ10, cube_eq]; z10_ring
        · have hb_neg : 0 < u.b := by show 0 < u.b; have : (-u).b = -u.b := rfl; omega
          have hconj_u : norm (conj (-u)) = 1 ∨ norm (conj (-u)) = -1 := by rwa [norm_conj]
          have hcb_eq : (conj (-u)).b = u.b := by
            change -(-u.b) = u.b; omega
          have hlt : (conj (-u) * epsInv).b.natAbs < B := by
            have hcb : (conj (-u)).b.natAbs = B := by rw [hcb_eq, hB]
            rw [← hcb]
            exact unit_pos_descent hconj_u (by show 0 < -u.a; omega) (by rw [hcb_eq]; exact hb_neg)
          have hn' : norm (conj (-u) * epsInv) = 1 ∨ norm (conj (-u) * epsInv) = -1 := by
            rw [norm_mul, norm_epsInv]
            rcases hconj_u with h | h
            · right; omega
            · left; omega
          rcases ih _ hlt (conj (-u) * epsInv) rfl hn' with ⟨c, w, hw⟩
          -- conj(-u) = c * w^3 * eps ⇒ -u = conj(c) * conj(w)^3 * conj(eps)
          -- Note conj(eps) = -epsInv, so u = -conj(c) * conj(w)^3 * (-epsInv) = conj(c) * epsInv * conj(w)^3
          have hcu : conj (-u) = eps * (c.toZ10 * w ^ 3) := by
            calc conj (-u) = conj (-u) * (epsInv * eps) := by rw [epsInv_mul, mul_one]
              _ = eps * (conj (-u) * epsInv) := by z10_ring
              _ = eps * (c.toZ10 * w ^ 3) := by rw [hw]
          have hu_eq : u = -(conj (eps * (c.toZ10 * w ^ 3))) := by
            have h1 := congrArg conj hcu
            rw [conj_conj] at h1
            calc u = -(-u) := by z10_ring
              _ = -(conj (eps * (c.toZ10 * w ^ 3))) := by rw [h1]
          rw [hu_eq]
          cases c with
          | one =>
            refine ⟨.eps2, epsInv * conj w, ?_⟩
            simp only [UnitCoset.toZ10, cube_eq, conj_mul]
            z10_ring
          | eps =>
            refine ⟨.eps, -(epsInv * conj w), ?_⟩
            simp only [UnitCoset.toZ10, cube_eq, conj_mul]
            z10_ring
          | eps2 =>
            refine ⟨.one, epsInv * conj w, ?_⟩
            simp only [UnitCoset.toZ10, cube_eq, conj_mul]
            z10_ring
      · -- u.a ≥ 0; since u.b ≠ 0, u.a^2 = 10*u.b^2 ± 1 ≥ 9, so u.a > 0
        have ha_pos : 0 < u.a := by
          have hsq := unit_abs_eq hu
          have hb1 : 1 ≤ u.b * u.b := by
            have : 1 ≤ u.b.natAbs := by omega
            have h1 := Nat.mul_le_mul this this
            have h2 : ((u.b.natAbs * u.b.natAbs : Nat) : Int) = u.b * u.b := Int.natAbs_mul_self
            omega
          by_cases h0 : u.a = 0
          · rw [h0] at hsq; rcases hsq with hs | hs <;> omega
          · omega
        by_cases hb_pos : 0 < u.b
        · have hlt : (u * epsInv).b.natAbs < B := by
            rw [← hB]; exact unit_pos_descent hu ha_pos hb_pos
          have hn' : norm (u * epsInv) = 1 ∨ norm (u * epsInv) = -1 := by
            rw [norm_mul, norm_epsInv]
            rcases hu with h | h
            · right; omega
            · left; omega
          rcases ih _ hlt (u * epsInv) rfl hn' with ⟨c, w, hw⟩
          have hu_eq : u = eps * (u * epsInv) := by
            calc u = u * (epsInv * eps) := by rw [epsInv_mul, mul_one]
              _ = eps * (u * epsInv) := by z10_ring
          rw [hu_eq, hw]
          cases c with
          | one => exact ⟨.eps, w, by simp [UnitCoset.toZ10]; z10_ring⟩
          | eps => exact ⟨.eps2, w, by simp [UnitCoset.toZ10]; z10_ring⟩
          | eps2 =>
            refine ⟨.one, eps * w, ?_⟩
            simp only [UnitCoset.toZ10, cube_eq]; z10_ring
        · have hb_neg : 0 < (conj u).b := by show 0 < -u.b; omega
          have hconj_u : norm (conj u) = 1 ∨ norm (conj u) = -1 := by rwa [norm_conj]
          have hcb : (conj u).b.natAbs = B := by
            show (-u.b).natAbs = B; rw [Int.natAbs_neg, hB]
          have hlt : (conj u * epsInv).b.natAbs < B := by
            rw [← hcb]; exact unit_pos_descent hconj_u ha_pos hb_neg
          have hn' : norm (conj u * epsInv) = 1 ∨ norm (conj u * epsInv) = -1 := by
            rw [norm_mul, norm_epsInv]
            rcases hconj_u with h | h
            · right; omega
            · left; omega
          rcases ih _ hlt (conj u * epsInv) rfl hn' with ⟨c, w, hw⟩
          have hcu : conj u = eps * (c.toZ10 * w ^ 3) := by
            calc conj u = conj u * (epsInv * eps) := by rw [epsInv_mul, mul_one]
              _ = eps * (conj u * epsInv) := by z10_ring
              _ = eps * (c.toZ10 * w ^ 3) := by rw [hw]
          have hu_eq : u = conj (eps * (c.toZ10 * w ^ 3)) := by
            have h1 := congrArg conj hcu; rw [conj_conj] at h1; exact h1
          rw [hu_eq]
          cases c with
          | one =>
            refine ⟨.eps2, -(epsInv * conj w), ?_⟩
            simp only [UnitCoset.toZ10, cube_eq, conj_mul]
            z10_ring
          | eps =>
            refine ⟨.eps, epsInv * conj w, ?_⟩
            simp only [UnitCoset.toZ10, cube_eq, conj_mul]
            z10_ring
          | eps2 =>
            refine ⟨.one, -(epsInv * conj w), ?_⟩
            simp only [UnitCoset.toZ10, cube_eq, conj_mul]
            z10_ring

theorem unit_mod_cubes (u : Z10) (hu : norm u = 1 ∨ norm u = -1) :
    ∃ (c : UnitCoset) (w : Z10), u = c.toZ10 * w ^ 3 :=
  unit_mod_cubes_aux u.b.natAbs u rfl hu

/-! ### 5. Unconditional Proof of `Z10CubeDescent` -/

/-- **Unconditional `Z10CubeDescent` (closes Entry 058's sole remaining gap!)**:
    for every integer solution of `X^2 - 10 = 5 a^3` with `a` odd and `5 ∤ a`,
    there exist `c ∈ {1, ε, ε^2}` and `m, n : Int` such that
    `5 * (X + √10) = c * (m + n √10)^3`. -/
theorem z10_cube_descent {a X : Int} (ha_odd : a % 2 = 1) (_ha5 : ¬ (5 : Int) ∣ a)
    (heq : X ^ 2 - 10 = 5 * a ^ 3) :
    ∃ (c : UnitCoset) (m n : Int),
      scale 5 ⟨X, 1⟩ = c.toZ10 * (⟨m, n⟩ : Z10) ^ 3 := by
  have ha_ne0 : a ≠ 0 := by intro h0; rw [h0] at ha_odd; exact absurd ha_odd (by decide)
  let N : Nat := a.natAbs
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (by intro h; exact ha_ne0 (Int.natAbs_eq_zero.mp h))
  have hN_dvd_a : (N : Int) ∣ a := by
    rcases Int.natAbs_eq a with hpos | hneg
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
  have ha_sign : a = (N : Int) ∨ a = -(N : Int) := by
    rcases Int.natAbs_eq a with hpos | hneg
    · left; omega
    · right; omega
  have hN_dvd_X2 : (N : Int) ∣ (X * X - 10) := by
    rcases hN_dvd_a with ⟨s, hs⟩
    refine ⟨5 * s * a * a, ?_⟩
    have hpow : X ^ 2 = X * X := by simp [Int.pow_succ, Int.pow_zero]
    have hpow3 : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
    rw [hpow, hpow3] at heq
    rw [heq, hs]; grind
  let β : Z10 := ⟨X, 1⟩
  have hnorm_β : norm β = 5 * a * a * a := by
    unfold norm β
    have hpow : X ^ 2 = X * X := by simp [Int.pow_succ, Int.pow_zero]
    have hpow3 : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
    rw [hpow, hpow3] at heq; grind
  have hβ_in : InIdeal N X β := ⟨0, by simp [β]⟩
  -- Helper: if (k : Int) * (z * conj β) is divisible by N in its b-coord, then InIdeal N X z!
  have hconj_β_b : ∀ z : Z10, (z * conj β).b = -(z.a - X * z.b) := by
    intro z; simp only [HMul.hMul, Mul.mul, mul, conj, β]; grind
  rcases inIdeal_gen N hN_pos X hN_dvd_X2 with ⟨π, ⟨hnπ, hdiv⟩ | ⟨hnπ, hdiv⟩⟩
  · -- Case 1: |norm π| = N → β = π^3 * β_3 with |norm β_3| = 5, IMPOSSIBLE!
    exfalso
    have hnπ_sign : norm π = a ∨ norm π = -a := by
      rcases Int.natAbs_eq (norm π) with hp | hn <;> rcases ha_sign with ha | ha
      · left; omega
      · right; omega
      · right; omega
      · left; omega
    rcases hdiv β hβ_in with ⟨β1, hβ1⟩
    have hβ1_in : InIdeal N X β1 := by
      have hmul : norm π * (β1 * conj β).b = (5 * a * a * a) * (conj π).b := by
        have h1 : conj π * (β * conj β) = conj π * ((π * β1) * conj β) := by rw [← hβ1]
        rw [mul_conj, scale_mul_right, mul_one, hnorm_β] at h1
        have h2 : conj π * ((π * β1) * conj β) = scale (norm π) (β1 * conj β) := by
          calc conj π * ((π * β1) * conj β) = (conj π * π) * (β1 * conj β) := by z10_ring
            _ = scale (norm π) 1 * (β1 * conj β) := by rw [conj_mul_self]
            _ = scale (norm π) (β1 * conj β) := by rw [scale_mul_left, one_mul]
        rw [h2] at h1
        exact (congrArg Z10.b h1).symm
      rw [hconj_β_b] at hmul
      rcases hN_dvd_a with ⟨s, hs⟩
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at hmul
        have hEq : -(β1.a - X * β1.b) = 5 * a * a * (conj π).b :=
          Int.eq_of_mul_eq_mul_left ha_ne0 (by grind)
        exact ⟨-5 * s * a * (conj π).b, by rw [hs] at hEq; grind⟩
      · rw [hneg] at hmul
        have hEq : -(β1.a - X * β1.b) = -(5 * a * a * (conj π).b) :=
          Int.eq_of_mul_eq_mul_left ha_ne0 (by grind)
        exact ⟨5 * s * a * (conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β1 hβ1_in with ⟨β2, hβ2⟩
    have hβ2_in : InIdeal N X β2 := by
      have hmul : (norm π * norm π) * (β2 * conj β).b = (5 * a * a * a) * (conj π * conj π).b := by
        have h1 : (conj π * conj π) * (β * conj β) = (conj π * conj π) * ((π * (π * β2)) * conj β) := by
          rw [← hβ2, ← hβ1]
        rw [mul_conj, scale_mul_right, mul_one, hnorm_β] at h1
        have h2 : (conj π * conj π) * ((π * (π * β2)) * conj β) =
            scale (norm π * norm π) (β2 * conj β) := by
          calc (conj π * conj π) * ((π * (π * β2)) * conj β)
              = (conj π * π) * ((conj π * π) * (β2 * conj β)) := by z10_ring
            _ = scale (norm π) 1 * (scale (norm π) 1 * (β2 * conj β)) := by rw [conj_mul_self]
            _ = scale (norm π * norm π) (β2 * conj β) := by
                rw [scale_mul_left, one_mul, scale_mul_left, one_mul, scale_scale]
        rw [h2] at h1
        exact (congrArg Z10.b h1).symm
      rw [hconj_β_b] at hmul
      have hsq : norm π * norm π = a * a := by rcases hnπ_sign with h | h <;> rw [h] <;> grind
      rw [hsq] at hmul
      have ha2_ne0 : a * a ≠ 0 := Int.mul_ne_zero ha_ne0 ha_ne0
      have hEq : -(β2.a - X * β2.b) = 5 * a * (conj π * conj π).b :=
        Int.eq_of_mul_eq_mul_left ha2_ne0 (by grind)
      rcases hN_dvd_a with ⟨s, hs⟩
      exact ⟨-5 * s * (conj π * conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β2 hβ2_in with ⟨β3, hβ3⟩
    have hβ_eq : β = π * (π * (π * β3)) := by rw [hβ1, hβ2, hβ3]
    have hnorm3 : norm β3 = 5 ∨ norm β3 = -5 := by
      have h1 := congrArg norm hβ_eq
      rw [hnorm_β, norm_mul, norm_mul, norm_mul] at h1
      have ha3_ne0 : a * a * a ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero ha_ne0 ha_ne0) ha_ne0
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at h1
        left; exact (Int.eq_of_mul_eq_mul_left ha3_ne0 (by grind)).symm
      · rw [hneg] at h1
        right; exact (Int.eq_of_mul_eq_mul_left ha3_ne0 (by grind)).symm
    rcases hnorm3 with h5 | hm5
    · exact (norm_ne_pm_five β3).1 h5
    · exact (norm_ne_pm_five β3).2 hm5
  · -- Case 2: |norm π| = 2 * N → 4 * β = π^3 * β_4 with |norm β_4| = 10 → 5 * β = u * γ^3!
    have hnπ_sign : norm π = 2 * a ∨ norm π = -(2 * a) := by
      rcases Int.natAbs_eq (norm π) with hp | hn <;> rcases ha_sign with ha | ha
      · left; omega
      · right; omega
      · right; omega
      · left; omega
    rcases hdiv β hβ_in with ⟨β1, hβ1⟩
    have hβ1_in : InIdeal N X β1 := by
      have hmul : norm π * (β1 * conj β).b = 2 * (5 * a * a * a) * (conj π).b := by
        have h1 : conj π * (scale 2 β * conj β) = conj π * ((π * β1) * conj β) := by rw [← hβ1]
        rw [scale_mul_left, mul_conj, scale_scale, scale_mul_right, mul_one, hnorm_β] at h1
        have h2 : conj π * ((π * β1) * conj β) = scale (norm π) (β1 * conj β) := by
          calc conj π * ((π * β1) * conj β) = (conj π * π) * (β1 * conj β) := by z10_ring
            _ = scale (norm π) 1 * (β1 * conj β) := by rw [conj_mul_self]
            _ = scale (norm π) (β1 * conj β) := by rw [scale_mul_left, one_mul]
        rw [h2] at h1
        exact (congrArg Z10.b h1).symm
      rw [hconj_β_b] at hmul
      have h2a_ne0 : 2 * a ≠ 0 := by omega
      rcases hN_dvd_a with ⟨s, hs⟩
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at hmul
        have hEq : -(β1.a - X * β1.b) = 5 * a * a * (conj π).b :=
          Int.eq_of_mul_eq_mul_left h2a_ne0 (by grind)
        exact ⟨-5 * s * a * (conj π).b, by rw [hs] at hEq; grind⟩
      · rw [hneg] at hmul
        have hEq : -(β1.a - X * β1.b) = -(5 * a * a * (conj π).b) :=
          Int.eq_of_mul_eq_mul_left h2a_ne0 (by grind)
        exact ⟨5 * s * a * (conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β1 hβ1_in with ⟨β2, hβ2⟩
    have hβ2_in : InIdeal N X β2 := by
      have hmul : (norm π * norm π) * (β2 * conj β).b = 4 * (5 * a * a * a) * (conj π * conj π).b := by
        have h1 : (conj π * conj π) * (scale 4 β * conj β) =
            (conj π * conj π) * ((π * (π * β2)) * conj β) := by
          have h4β : scale 4 β = π * (π * β2) := by
            calc scale 4 β = scale 2 (scale 2 β) := by rw [scale_scale]; rfl
              _ = scale 2 (π * β1) := by rw [hβ1]
              _ = π * scale 2 β1 := by rw [scale_mul_right]
              _ = π * (π * β2) := by rw [hβ2]
          rw [h4β]
        rw [scale_mul_left, mul_conj, scale_scale, scale_mul_right, mul_one, hnorm_β] at h1
        have h2 : (conj π * conj π) * ((π * (π * β2)) * conj β) =
            scale (norm π * norm π) (β2 * conj β) := by
          calc (conj π * conj π) * ((π * (π * β2)) * conj β)
              = (conj π * π) * ((conj π * π) * (β2 * conj β)) := by z10_ring
            _ = scale (norm π) 1 * (scale (norm π) 1 * (β2 * conj β)) := by rw [conj_mul_self]
            _ = scale (norm π * norm π) (β2 * conj β) := by
                rw [scale_mul_left, one_mul, scale_mul_left, one_mul, scale_scale]
        rw [h2] at h1
        exact (congrArg Z10.b h1).symm
      rw [hconj_β_b] at hmul
      have hsq : norm π * norm π = 4 * a * a := by rcases hnπ_sign with h | h <;> rw [h] <;> grind
      rw [hsq] at hmul
      have h4a2_ne0 : 4 * a * a ≠ 0 :=
        Int.mul_ne_zero (Int.mul_ne_zero (by decide) ha_ne0) ha_ne0
      have hEq : -(β2.a - X * β2.b) = 5 * a * (conj π * conj π).b :=
        Int.eq_of_mul_eq_mul_left h4a2_ne0 (by grind)
      rcases hN_dvd_a with ⟨s, hs⟩
      exact ⟨-5 * s * (conj π * conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β2 hβ2_in with ⟨β3, hβ3⟩
    have h8β : scale 8 β = π ^ 3 * β3 := by
      calc scale 8 β = scale 2 (scale 2 (scale 2 β)) := by rw [scale_scale, scale_scale]; rfl
        _ = scale 2 (scale 2 (π * β1)) := by rw [hβ1]
        _ = scale 2 (π * scale 2 β1) := by rw [scale_mul_right]
        _ = scale 2 (π * (π * β2)) := by rw [hβ2]
        _ = π * (π * scale 2 β2) := by rw [scale_mul_right, scale_mul_right]
        _ = π * (π * (π * β3)) := by rw [hβ3]
        _ = π ^ 3 * β3 := by rw [cube_eq]; z10_ring
    have hnorm3 : norm β3 = 40 ∨ norm β3 = -40 := by
      have h1 := congrArg norm h8β
      rw [norm_scale, hnorm_β, norm_mul, norm_cube] at h1
      have h8a3_ne0 : 8 * (a * a * a) ≠ 0 := by
        have := Int.mul_ne_zero (Int.mul_ne_zero ha_ne0 ha_ne0) ha_ne0; omega
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at h1
        left; exact (Int.eq_of_mul_eq_mul_left h8a3_ne0 (by grind)).symm
      · rw [hneg] at h1
        right; exact (Int.eq_of_mul_eq_mul_left h8a3_ne0 (by grind)).symm
    rcases two_dvd_of_norm_pm_forty hnorm3 with ⟨β4, hβ3_eq, hnorm4⟩
    rcases eq_sqrt10_mul_unit_of_norm_pm_ten hnorm4 with ⟨u, hβ4_eq, hnorm_u⟩
    -- 4 * β = π^3 * √10 * u ⇒ 40 * β = (π * √10)^3 * u!
    have h4β : scale 4 β = π ^ 3 * (sqrt10 * u) := by
      apply scale_cancel (by decide : (2 : Int) ≠ 0)
      calc scale 2 (scale 4 β) = scale 8 β := by rw [scale_scale]; rfl
        _ = π ^ 3 * scale 2 β4 := by rw [h8β, hβ3_eq]
        _ = scale 2 (π ^ 3 * (sqrt10 * u)) := by rw [hβ4_eq, scale_mul_right]
    have h2_π : (2 : Int) ∣ norm π := by
      rcases hnπ_sign with h | h
      · exact ⟨a, h⟩
      · exact ⟨-a, by omega⟩
    have h2_s10 : (2 : Int) ∣ norm sqrt10 := ⟨-5, by decide⟩
    rcases two_dvd_mul_of_even_norm h2_π h2_s10 with ⟨γ, hγ⟩
    have h5β : scale 5 β = u * γ ^ 3 := by
      apply scale_cancel (by decide : (8 : Int) ≠ 0)
      have hs10_cube : sqrt10 ^ 3 = scale 10 sqrt10 := by decide
      calc scale 8 (scale 5 β) = scale 10 (scale 4 β) := by rw [scale_scale, scale_scale]; rfl
        _ = scale 10 (π ^ 3 * (sqrt10 * u)) := by rw [h4β]
        _ = π ^ 3 * (scale 10 sqrt10 * u) := by rw [← scale_mul_right, ← scale_mul_left]
        _ = π ^ 3 * (sqrt10 ^ 3 * u) := by rw [← hs10_cube]
        _ = (π * sqrt10) ^ 3 * u := by rw [mul_cube]; z10_ring
        _ = (scale 2 γ) ^ 3 * u := by rw [hγ]
        _ = scale 8 (u * γ ^ 3) := by rw [scale_cube, scale_mul_left, mul_comm]; rfl
    rcases unit_mod_cubes u hnorm_u with ⟨c, w, hu_eq⟩
    refine ⟨c, (w * γ).a, (w * γ).b, ?_⟩
    rw [h5β, hu_eq, mul_assoc, ← mul_cube]

/-! ### 6. Mod-9 Obstructions & Unconditional Theorem `125 t^2 ≠ a^3 + 2` -/

private theorem cube_mod3 (x : Int) : x * x * x % 3 = x % 3 := by
  have hr : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hr with h | h | h <;> (rw [Int.mul_emod (x * x) x, Int.mul_emod x x, h]; decide)

private theorem cube_mod9 (x : Int) : x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have hpow : x ^ 3 = x * x * x := by simp [Int.pow_succ, Int.pow_zero]
  rw [hpow]
  have hr : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨
      x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  rcases hr with h | h | h | h | h | h | h | h | h <;>
    (rw [Int.mul_emod (x * x) x, Int.mul_emod x x, h]; decide)

theorem u1_branch_impossible (m n : Int) (h : 3 * m ^ 2 * n + 10 * n ^ 3 = 5) : False := by
  have h5 : (3 * m ^ 2 * n + 10 * n ^ 3) % 3 = 5 % 3 := congrArg (· % 3) h
  have hmod : (n ^ 3) % 3 = 2 := by
    have : 3 * m ^ 2 * n + 10 * n ^ 3 = 3 * (m ^ 2 * n + 3 * n ^ 3) + n ^ 3 := by grind
    rw [this, Int.mul_add_emod_self_left] at h5
    exact h5
  have hpow : n ^ 3 = n * n * n := by simp [Int.pow_succ, Int.pow_zero]
  rw [hpow, cube_mod3] at hmod
  have hn5 : (5 : Int) ∣ n := by
    have : n ∣ (3 * m ^ 2 * n + 10 * n ^ 3) := ⟨3 * m ^ 2 + 10 * n ^ 2, by simp [Int.pow_succ, Int.pow_zero]; grind⟩
    rw [h] at this
    have hnat : n.natAbs ∣ 5 := Int.natAbs_dvd_natAbs.mpr this
    have hle : n.natAbs ≤ 5 := Nat.le_of_dvd (by decide) hnat
    have hcases : n = -5 ∨ n = -1 ∨ n = 1 ∨ n = 5 := by
      have : n.natAbs = 1 ∨ n.natAbs = 5 := by
        have : n.natAbs = 0 ∨ n.natAbs = 1 ∨ n.natAbs = 2 ∨ n.natAbs = 3 ∨ n.natAbs = 4 ∨ n.natAbs = 5 := by omega
        rcases this with h0 | h1 | h2 | h3 | h4 | h5'
        · rw [h0] at hnat; exact absurd hnat (by decide)
        · exact Or.inl h1
        · rw [h2] at hnat; exact absurd hnat (by decide)
        · rw [h3] at hnat; exact absurd hnat (by decide)
        · rw [h4] at hnat; exact absurd hnat (by decide)
        · exact Or.inr h5'
      omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨-1, by decide⟩
    · exfalso
      have hm2 : 0 ≤ m ^ 2 := by
        have : m ^ 2 = m * m := by simp [Int.pow_succ, Int.pow_zero]
        rw [this]; have := Int.natAbs_mul_self (a := m); omega
      omega
    · exfalso
      have hm2 : 0 ≤ m ^ 2 := by
        have : m ^ 2 = m * m := by simp [Int.pow_succ, Int.pow_zero]
        rw [this]; have := Int.natAbs_mul_self (a := m); omega
      omega
    · exact ⟨1, by decide⟩
  rcases hn5 with ⟨k, rfl⟩
  have h5k : k ∣ 1 := by
    refine ⟨3 * m ^ 2 + 250 * k ^ 2, ?_⟩
    have : 5 * 1 = 5 * (k * (3 * m ^ 2 + 250 * k ^ 2)) := by
      simp [Int.pow_succ, Int.pow_zero] at h ⊢; grind
    exact Int.eq_of_mul_eq_mul_left (by decide : (5 : Int) ≠ 0) this
  have hk : k = 1 ∨ k = -1 := by
    have hnat : k.natAbs ∣ 1 := Int.natAbs_dvd_natAbs.mpr h5k
    have := Nat.eq_one_of_dvd_one hnat
    omega
  have hm2 : 0 ≤ m ^ 2 := by
    have : m ^ 2 = m * m := by simp [Int.pow_succ, Int.pow_zero]
    rw [this]; have := Int.natAbs_mul_self (a := m); omega
  rcases hk with rfl | rfl
  · have : (5 * 1 : Int) ^ 3 = 125 := by decide
    omega
  · have : (5 * (-1) : Int) ^ 3 = -125 := by decide
    omega

theorem eps_branch_impossible (m n : Int) (h : m ^ 3 + 9 * m ^ 2 * n + 30 * m * n ^ 2 + 30 * n ^ 3 = 5) :
    False := by
  have h9 : (m ^ 3 + 9 * m ^ 2 * n + 30 * m * n ^ 2 + 30 * n ^ 3) % 9 = 5 := by rw [h]; decide
  have hmod9 : (m ^ 3 + 3 * m * n ^ 2 + 3 * n ^ 3) % 9 = 5 := by
    have : m ^ 3 + 9 * m ^ 2 * n + 30 * m * n ^ 2 + 30 * n ^ 3 =
        9 * (m ^ 2 * n + 3 * m * n ^ 2 + 3 * n ^ 3) + (m ^ 3 + 3 * m * n ^ 2 + 3 * n ^ 3) := by grind
    rw [this, Int.mul_add_emod_self_left] at h9
    exact h9
  have h3 : (m ^ 3) % 3 = 2 := by
    have : m ^ 3 + 3 * m * n ^ 2 + 3 * n ^ 3 = 3 * (m * n ^ 2 + n ^ 3) + m ^ 3 := by grind
    have hmod3 : (m ^ 3 + 3 * m * n ^ 2 + 3 * n ^ 3) % 3 = 2 := by omega
    rw [this, Int.mul_add_emod_self_left] at hmod3; exact hmod3
  have hm3 : m % 3 = 2 := by
    have hpow : m ^ 3 = m * m * m := by simp [Int.pow_succ, Int.pow_zero]
    rw [hpow, cube_mod3] at h3; exact h3
  have hm9 : m ^ 3 % 9 = 8 := by
    rcases cube_mod9 m with h0 | h1 | h8 <;> omega
  have hn3 : (n * n * (m + n)) % 3 = 2 := by
    have hfact : m ^ 3 + 3 * m * n ^ 2 + 3 * n ^ 3 = m ^ 3 + 3 * (n * n * (m + n)) := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    rw [hfact] at hmod9
    have : (m ^ 3 + 3 * (n * n * (m + n))) % 9 = (m ^ 3 % 9 + (3 * (n * n * (m + n))) % 9) % 9 :=
      Int.add_emod _ _ 9
    rw [this, hm9] at hmod9
    have h3m : (3 * (n * n * (m + n))) % 9 = 3 * ((n * n * (m + n)) % 3) := by
      have := Int.mul_emod_mul_of_pos (a := 3) (b := n * n * (m + n)) (c := 3) (by decide)
      simpa using this
    rw [h3m] at hmod9; omega
  have hrn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hrn with h0 | h1 | h2
  · have : (n * n * (m + n)) % 3 = 0 := by rw [Int.mul_emod (n * n) (m + n), Int.mul_emod n n, h0]; simp
    omega
  · have : (n * n * (m + n)) % 3 = 0 := by
      rw [Int.mul_emod (n * n) (m + n), Int.mul_emod n n, Int.add_emod m n, hm3, h1]; decide
    omega
  · have : (n * n * (m + n)) % 3 = 1 := by
      rw [Int.mul_emod (n * n) (m + n), Int.mul_emod n n, Int.add_emod m n, hm3, h2]; decide
    omega

theorem eps2_branch_impossible (m n : Int)
    (h : 6 * m ^ 3 + 57 * m ^ 2 * n + 180 * m * n ^ 2 + 190 * n ^ 3 = 5) : False := by
  have h9 : (6 * m ^ 3 + 57 * m ^ 2 * n + 180 * m * n ^ 2 + 190 * n ^ 3) % 9 = 5 := by rw [h]; decide
  have hmod9 : (6 * m ^ 3 + 3 * m ^ 2 * n + n ^ 3) % 9 = 5 := by
    have : 6 * m ^ 3 + 57 * m ^ 2 * n + 180 * m * n ^ 2 + 190 * n ^ 3 =
        9 * (6 * m ^ 2 * n + 20 * m * n ^ 2 + 21 * n ^ 3) + (6 * m ^ 3 + 3 * m ^ 2 * n + n ^ 3) := by grind
    rw [this, Int.mul_add_emod_self_left] at h9
    exact h9
  have h3 : (n ^ 3) % 3 = 2 := by
    have : 6 * m ^ 3 + 3 * m ^ 2 * n + n ^ 3 = 3 * (2 * m ^ 3 + m ^ 2 * n) + n ^ 3 := by grind
    have hmod3 : (6 * m ^ 3 + 3 * m ^ 2 * n + n ^ 3) % 3 = 2 := by omega
    rw [this, Int.mul_add_emod_self_left] at hmod3; exact hmod3
  have hn3 : n % 3 = 2 := by
    have hpow : n ^ 3 = n * n * n := by simp [Int.pow_succ, Int.pow_zero]
    rw [hpow, cube_mod3] at h3; exact h3
  have hn9 : n ^ 3 % 9 = 8 := by
    rcases cube_mod9 n with h0 | h1 | h8 <;> omega
  have hm3 : (m * m * (2 * m + n)) % 3 = 2 := by
    have hfact : 6 * m ^ 3 + 3 * m ^ 2 * n + n ^ 3 = n ^ 3 + 3 * (m * m * (2 * m + n)) := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    rw [hfact] at hmod9
    have : (n ^ 3 + 3 * (m * m * (2 * m + n))) % 9 = (n ^ 3 % 9 + (3 * (m * m * (2 * m + n))) % 9) % 9 :=
      Int.add_emod _ _ 9
    rw [this, hn9] at hmod9
    have h3m : (3 * (m * m * (2 * m + n))) % 9 = 3 * ((m * m * (2 * m + n)) % 3) := by
      have := Int.mul_emod_mul_of_pos (a := 3) (b := m * m * (2 * m + n)) (c := 3) (by decide)
      simpa using this
    rw [h3m] at hmod9; omega
  have hrm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hrm with h0 | h1 | h2
  · have : (m * m * (2 * m + n)) % 3 = 0 := by
      rw [Int.mul_emod (m * m) (2 * m + n), Int.mul_emod m m, h0]; simp
    omega
  · have : (m * m * (2 * m + n)) % 3 = 1 := by
      rw [Int.mul_emod (m * m) (2 * m + n), Int.mul_emod m m, Int.add_emod (2 * m) n, Int.mul_emod 2 m, h1, hn3]; decide
    omega
  · have : (m * m * (2 * m + n)) % 3 = 0 := by
      rw [Int.mul_emod (m * m) (2 * m + n), Int.mul_emod m m, Int.add_emod (2 * m) n, Int.mul_emod 2 m, h2, hn3]; decide
    omega

end Z10

/-- **Unconditional Theorem 1 (Entry 059)**:
    `X^2 - 10 = 5 * a^3` has NO integer solutions `(a, X)`. -/
theorem X2_sub_10_ne_five_cube (a X : Int) : X ^ 2 - 10 ≠ 5 * a ^ 3 := by
  intro heq
  have ha_odd : a % 2 = 1 := by
    have hpow2 : X ^ 2 = X * X := by simp [Int.pow_succ, Int.pow_zero]
    have hpow3 : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
    have hsq : (X * X) % 4 = 0 ∨ (X * X) % 4 = 1 := by
      have hr : X % 4 = 0 ∨ X % 4 = 1 ∨ X % 4 = 2 ∨ X % 4 = 3 := by omega
      rcases hr with h | h | h | h <;> (rw [Int.mul_emod, h]; decide)
    by_cases h0 : a % 2 = 0
    · exfalso
      have ha4 : (a * a * a) % 4 = 0 := by
        rcases Int.dvd_of_emod_eq_zero h0 with ⟨k, rfl⟩
        have : (2 * k) * (2 * k) * (2 * k) = 4 * (2 * k * k * k) := by grind
        rw [this]; exact Int.mul_emod_right 4 _
      rw [hpow2, hpow3] at heq
      have : (5 * (a * a * a)) % 4 = 0 := by rw [Int.mul_emod, ha4]; decide
      omega
    · omega
  have ha5 : ¬ (5 : Int) ∣ a := by
    intro ⟨k, hk⟩
    have h5X : (5 : Int) ∣ X := by
      have h0 : (X * X) % 5 = 0 := by
        have hpow2 : X ^ 2 = X * X := by simp [Int.pow_succ, Int.pow_zero]
        rw [hpow2] at heq; omega
      have hr : X % 5 = 0 ∨ X % 5 = 1 ∨ X % 5 = 2 ∨ X % 5 = 3 ∨ X % 5 = 4 := by omega
      rcases hr with h | h | h | h | h
      · exact Int.dvd_of_emod_eq_zero h
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
    rcases h5X with ⟨m, hm⟩
    have h25 : (X ^ 2 - 10) % 25 = 15 := by
      have : X ^ 2 - 10 = 25 * (m * m - 1) + 15 := by
        rw [hm]; simp [Int.pow_succ, Int.pow_zero]; grind
      rw [this, Int.mul_add_emod_self_left]; decide
    have h25r : (5 * a ^ 3) % 25 = 0 := by
      have : 5 * a ^ 3 = 25 * (25 * k ^ 3) := by
        rw [hk]; simp [Int.pow_succ, Int.pow_zero]; grind
      rw [this]; exact Int.mul_emod_right 25 _
    omega
  rcases Z10.z10_cube_descent ha_odd ha5 heq with ⟨c, m, n, hfac⟩
  have hb := congrArg Z10.b hfac
  cases c with
  | one =>
    have h1 : 3 * m ^ 2 * n + 10 * n ^ 3 = 5 := by
      simp only [Z10.UnitCoset.toZ10, Z10.cube_eq, Z10.scale, OfNat.ofNat, Z10.one,
        HMul.hMul, Mul.mul, Z10.mul] at hb
      simp [Int.pow_succ, Int.pow_zero]; grind
    exact Z10.u1_branch_impossible m n h1
  | eps =>
    have h1 : m ^ 3 + 9 * m ^ 2 * n + 30 * m * n ^ 2 + 30 * n ^ 3 = 5 := by
      simp only [Z10.UnitCoset.toZ10, Z10.cube_eq, Z10.scale, Z10.eps,
        HMul.hMul, Mul.mul, Z10.mul] at hb
      simp [Int.pow_succ, Int.pow_zero]; grind
    exact Z10.eps_branch_impossible m n h1
  | eps2 =>
    have h1 : 6 * m ^ 3 + 57 * m ^ 2 * n + 180 * m * n ^ 2 + 190 * n ^ 3 = 5 := by
      simp only [Z10.UnitCoset.toZ10, Z10.cube_eq, Z10.scale, Z10.eps,
        HMul.hMul, Mul.mul, Z10.mul] at hb
      simp [Int.pow_succ, Int.pow_zero]; grind
    exact Z10.eps2_branch_impossible m n h1

/-- **Unconditional Main Theorem (Entry 059)**:
    the `(b, s) = (5, 1)` endpoint branch `125 * t^2 = a^3 + 2` has NO integer solutions! -/
theorem b5_s1_no_solution (a t : Int) : 125 * t ^ 2 ≠ a ^ 3 + 2 := by
  intro h
  have hX : (25 * t) ^ 2 - 10 = 5 * a ^ 3 := by
    simp [Int.pow_succ, Int.pow_zero] at h ⊢; grind
  exact X2_sub_10_ne_five_cube a (25 * t) hX

#print axioms Z10.inIdeal_gen
#print axioms Z10.unit_mod_cubes
#print axioms Z10.z10_cube_descent
#print axioms X2_sub_10_ne_five_cube
#print axioms b5_s1_no_solution

end B5S1Unconditional

namespace P364SieveClosureBridge

/-! ### H.2 Entry 059 kill predicate and soundness -/

/-- Entry 059's kill predicate: the kernel pair `(b, s) = (5, 1)`, eliminated by
    the unconditional pure-`Int` proof of `125 * t^2 != a^3 + 2`. -/
def Entry059Kills (b s : Nat) : Prop := b = 5 ∧ s = 1

/-- **Entry 059 soundness**, derived in this file from the in-file proof
    `B5S1Unconditional.b5_s1_no_solution`. -/
theorem entry059Kills_sound {b s : Nat} (h : Entry059Kills b s) :
    ∀ a t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  intro a t heq
  rcases h with ⟨rfl, rfl⟩
  have h' : 125 * t ^ 2 = a ^ 3 + 2 := by
    simpa [Nat.pow_succ, Nat.pow_zero] using heq
  have hInt : (125 : Int) * (t : Int) ^ 2 = (a : Int) ^ 3 + 2 := by
    have hcast : ((125 * t ^ 2 : Nat) : Int) = ((a ^ 3 + 2 : Nat) : Int) := by rw [h']
    simp only [Int.natCast_mul, Int.natCast_pow, Int.natCast_add] at hcast
    simp at hcast
    exact hcast
  exact B5S1Unconditional.b5_s1_no_solution (a : Int) (t : Int) hInt

/-! ### H.3 Extended sieve coverage 3: Entry 059 joins the disjunction -/

/-- **Extended sieve coverage 3**: the five unconditional sieve disjuncts
    (Entry 030 on `(a, b)`, Entry 041 on `(b, s)`, Entry 040 on `(1, 1)`, Entry 043 on
    `(1, 7)`, and Entry 059 on `(5, 1)`).  Entry 040, Entry 043 and Entry 059 are proved
    inside this file. -/
def SieveCoverage3 (C : Nat) : Prop :=
  ∀ a b s t : Nat,
    CubePairData a b s t →
    PowerfulMiddle a s →
    (a * b) ^ 2 < C →
    Entry030Kills a b ∨ Entry041Kills b s ∨ Entry040Kills b s ∨ Entry043Kills b s ∨
      Entry059Kills b s

/-- Unconditional sieve closure below `C` with the extended coverage 3 (no OAI
    hypothesis, no `Entry040NoMordell` hypothesis). -/
theorem no_powerfulMiddle_cubePair_below_coverage3 {C : Nat}
    (hcov : SieveCoverage3 C) :
    ∀ a b s t : Nat, CubePairData a b s t → PowerfulMiddle a s →
      (a * b) ^ 2 < C → False := by
  intro a b s t hcp hmid hdisc
  rcases hcp with ⟨ha, hb, hs, ht, heq⟩
  rcases hcov a b s t ⟨ha, hb, hs, ht, heq⟩ hmid hdisc with h30 | h41 | h40k | h43 | h59
  · exact entry030Kills_sound h30 s t heq
  · exact entry041Kills_sound h41 a t heq
  · exact entry040Kills_sound_proved h40k ha heq
  · exact entry043Kills_sound h43 a t heq
  · exact entry059Kills_sound h59 a t heq

/-- **Main closed-loop template with coverage 3**: only the OAI critical bound and
    `SieveCoverage3 C` are assumed. -/
theorem no_powerfulMiddle_cubePair_of_coverage3 {C : Nat}
    (habc : P364EndpointCubePairFromOAI.OpenAIExplicitABCBound 1 3 C)
    (hcov : SieveCoverage3 C) :
    ∀ a b s t : Nat, CubePairData a b s t → ¬ PowerfulMiddle a s := by
  intro a b s t hcp hmid
  rcases hcp with ⟨ha, hb, hs, ht, heq⟩
  have hdisc : (a * b) ^ 2 < C :=
    P364EndpointCubePairFromOAI.p364_cubePair_critical_exponent_disc_bound
      ha hb hs ht heq hmid habc
  exact no_powerfulMiddle_cubePair_below_coverage3 hcov a b s t
    ⟨ha, hb, hs, ht, heq⟩ hmid hdisc

/-- `CubePairSolution` corollary of coverage 3. -/
theorem no_powerfulMiddle_cubePairSolution_of_coverage3 {C : Nat}
    (habc : P364EndpointCubePairFromOAI.OpenAIExplicitABCBound 1 3 C)
    (hcov : SieveCoverage3 C) :
    ∀ a b s t : Nat, CubePairSolution a b s t → ¬ PowerfulMiddle a s := by
  intro a b s t hsol hmid
  exact no_powerfulMiddle_cubePair_of_coverage3 habc hcov a b s t
    (cubePairSolution_to_data hsol) hmid

/-! ### H.4 Pure-Nat Entry 013 forward reduction (embedded)

    For `Triple X := Powerful (X-1) ∧ Powerful X ∧ Powerful (X+1)` (with
    `Powerful n = P364EndpointCubePairFromOAI.IsPowerful n`), every triple with
    `1 < X` produces natural numbers `a b s t` with `CubePairSolution a b s t` and
    `PowerfulMiddle a s`.  This is the pure-`Nat` form of Entry 013's forward
    reduction, embedded here with no imports. -/

namespace Entry013Pure

open P364EndpointCubePairFromOAI

/-- Consecutive powerful triple in the `x, x+1, x+2` convention (Entry 013's
    original indexing); the bridge convention `Triple X` is the centered form with
    `x = X - 1`. -/
def IsPowerfulTriple (x : Nat) : Prop :=
  IsPowerful x ∧ IsPowerful (x + 1) ∧ IsPowerful (x + 2)

/-- `2` is prime, proved directly from the elementary definition. -/
theorem entry013_prime_two : IsPrime 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; rcases hd with ⟨q, hq⟩; omega)
  omega

theorem squarefree_one : Squarefree 1 := by
  intro p hp hpp
  have hle : p * p ≤ 1 := Nat.le_of_dvd (by decide) hpp
  have hp2 : 2 ≤ p := hp.1
  have h4 : 4 ≤ p * p := by
    have h := Nat.mul_le_mul hp2 hp2
    omega
  omega

/-- Every natural number is a square times a squarefree number, with the
    convention `0 = 0^2 * 1`. -/
theorem exists_sq_mul_squarefree (n : Nat) :
    ∃ u d : Nat, Squarefree d ∧ n = u * u * d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨0, 1, squarefree_one, by decide⟩
    · by_cases hsq : ∃ p : Nat, IsPrime p ∧ p * p ∣ n
      · obtain ⟨p, hp, hpp⟩ := hsq
        rcases hpp with ⟨m, hm⟩
        have hm_pos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with hm0 | hmpos
          · subst hm0
            rw [Nat.mul_zero] at hm
            omega
          · exact hmpos
        have hpp_gt1 : 1 < p * p := by
          have h := Nat.mul_le_mul hp.1 hp.1
          omega
        have hm_lt : m < n := by
          rw [hm]
          calc m = m * 1 := (Nat.mul_one m).symm
            _ < m * (p * p) := Nat.mul_lt_mul_of_pos_left hpp_gt1 hm_pos
            _ = p * p * m := by rw [Nat.mul_comm]
        obtain ⟨u, d, hd, hdecomp⟩ := ih m hm_lt
        refine ⟨p * u, d, hd, ?_⟩
        rw [hm, hdecomp]
        grind
      · refine ⟨1, n, ?_, ?_⟩
        · intro p hp hpp
          exact hsq ⟨p, hp, hpp⟩
        · simp

/-- A squarefree divisor of `n` divides `rad n`. -/
theorem squarefree_dvd_rad {d n : Nat} (hs : Squarefree d) (hd : 0 < d) (h : d ∣ n) :
    d ∣ rad n := by
  by_cases hn0 : n = 0
  · subst hn0
    have hrad0 : rad 0 = 0 := by simp [rad]
    rw [hrad0]
    exact Nat.dvd_zero d
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    exact sqfree_dvd_of_prime_dvd d (rad n) hd hs (fun p hp hpd =>
      (prime_dvd_rad_iff hp hn).mpr (Nat.dvd_trans hpd h))

/-- Entry 009's square-cube decomposition with the cube coefficient squarefree:
    every powerful positive integer has the form `a^3 * s^2` with `a` squarefree. -/
theorem powerful_eq_cube_mul_sq {n : Nat} (hn : IsPowerful n) :
    ∃ a s : Nat, Squarefree a ∧ 0 < a ∧ 0 < s ∧ n = a ^ 3 * s ^ 2 := by
  have hpos : 0 < n := hn.1
  obtain ⟨k, hk⟩ := rad_sq_dvd_of_powerful hn
  obtain ⟨u, d, hd_sq, hkdecomp⟩ := exists_sq_mul_squarefree k
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      rw [Nat.mul_zero] at hk
      omega
    · exact hkpos
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · subst hd0
      rw [Nat.mul_zero] at hkdecomp
      rw [hkdecomp, Nat.mul_zero] at hk
      omega
    · exact hdpos
  have hu_pos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with hu0 | hupos
    · subst hu0
      simp at hkdecomp
      omega
    · exact hupos
  have hdvd_n : d ∣ n := by
    rw [hk, hkdecomp]
    exact ⟨rad n * rad n * (u * u), by grind⟩
  have hrad_dvd : d ∣ rad n := squarefree_dvd_rad hd_sq hd_pos hdvd_n
  obtain ⟨t, ht⟩ := hrad_dvd
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · subst ht0
      rw [Nat.mul_zero] at ht
      have hradpos : 0 < rad n := rad_pos hpos
      omega
    · exact htpos
  refine ⟨d, t * u, hd_sq, hd_pos, Nat.mul_pos ht_pos hu_pos, ?_⟩
  rw [hk, ht, hkdecomp]
  grind

/-- If a powerful number is even then it is divisible by `4`. -/
theorem powerful_two_dvd_imp_four_dvd {m : Nat} (hm : IsPowerful m) (h2 : 2 ∣ m) : 4 ∣ m := by
  have h4 : 2 * 2 ∣ m := hm.2 2 entry013_prime_two h2
  have he : 2 * 2 = 4 := by decide
  rwa [he] at h4

/-- For a powerful triple `(x, x+1, x+2)`, both endpoints are odd and `4 ∣ x + 1`. -/
theorem triple_odd_and_middle_four {x : Nat} (ht : IsPowerfulTriple x) :
    x % 2 = 1 ∧ (x + 2) % 2 = 1 ∧ 4 ∣ x + 1 := by
  rcases ht with ⟨hx, hx1, hx2⟩
  have hx_odd : x % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
    · exfalso
      have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero h0
      have h4x : 4 ∣ x := powerful_two_dvd_imp_four_dvd hx h2x
      have h2x2 : 2 ∣ x + 2 := by
        rcases h2x with ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        omega
      have h4x2 : 4 ∣ x + 2 := powerful_two_dvd_imp_four_dvd hx2 h2x2
      rcases h4x with ⟨k, hk⟩
      rcases h4x2 with ⟨l, hl⟩
      omega
    · exact h1
  have hx2_odd : (x + 2) % 2 = 1 := by omega
  have h2x1 : 2 ∣ x + 1 := by
    have h : (x + 1) % 2 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero h
  have h4 : 4 ∣ x + 1 := powerful_two_dvd_imp_four_dvd hx1 h2x1
  exact ⟨hx_odd, hx2_odd, h4⟩

/-- The residue dichotomy for a triple center: `4 ∣ x + 1` forces `x ≡ 3, 7 (mod 8)`. -/
theorem triple_residue_dichotomy {x : Nat} (h4 : 4 ∣ x + 1) :
    (x % 8 = 3 ∧ (x + 2) % 8 = 5) ∨ (x % 8 = 7 ∧ (x + 2) % 8 = 1) := by
  rcases h4 with ⟨k, hk⟩
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · right
    have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero h0
    rcases h2k with ⟨m, hm⟩
    constructor <;> omega
  · left
    have hkform : k = 2 * (k / 2) + 1 := by omega
    constructor <;> omega

/-- For odd `m = a^3 * s^2`, the cube coefficient `a` determines `m` modulo `8`. -/
theorem odd_cube_mul_sq_mod8 {m a s : Nat} (he : m = a ^ 3 * s ^ 2) (ho : m % 2 = 1) :
    m % 8 = a % 8 := by
  have h : ∀ a c : Fin 8, (a.val ^ 2 * c.val) % 8 % 2 = 1 → (a.val ^ 2 * c.val) % 8 = c.val := by
    decide
  have hh := h ⟨(a * s) % 8, Nat.mod_lt _ (by decide)⟩ ⟨a % 8, Nat.mod_lt _ (by decide)⟩
  have he' : m = (a * s) ^ 2 * a := by rw [he]; grind
  have heq : m % 8 = (((a * s) % 8) ^ 2 * (a % 8)) % 8 := by
    rw [he', Nat.mul_mod, Nat.pow_mod]
    simp
  rw [heq]
  apply hh
  change (((a * s) % 8) ^ 2 * (a % 8)) % 8 % 2 = 1
  rw [← heq]
  omega

/-- The two endpoints of an odd triple are coprime. -/
theorem triple_endpoint_coprime {x : Nat} (hx_odd : x % 2 = 1) :
    Nat.gcd x (x + 2) = 1 := by
  rw [Nat.gcd_eq_one_iff]
  intro c hcx hcx2
  have hc2 : c ∣ 2 := by
    have h := Nat.dvd_sub hcx2 hcx
    have he : x + 2 - x = 2 := by omega
    rwa [he] at h
  have hcle : c ≤ 2 := Nat.le_of_dvd (by decide) hc2
  by_cases hc0 : c = 0
  · subst hc0
    rcases hcx with ⟨k, hk⟩
    rw [Nat.zero_mul] at hk
    omega
  have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
  by_cases hc2' : c = 2
  · subst hc2'
    have hmod : x % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hcx
    omega
  · omega

/-- **Entry 013 forward reduction (unconditional)**: every consecutive powerful
    triple `(x, x+1, x+2)` produces a `CubePairSolution a b s t` splitting the
    endpoints as `x = a^3 * s^2`, `x+2 = b^3 * t^2`, with powerful middle term
    `a^3 * s^2 + 1 = x + 1`. -/
theorem entry013_powerfulTriple_to_cubePair {x : Nat} (ht : IsPowerfulTriple x) :
    ∃ a b s t : Nat, CubePairSolution a b s t ∧
      x = a ^ 3 * s ^ 2 ∧ x + 2 = b ^ 3 * t ^ 2 ∧
      IsPowerful (a ^ 3 * s ^ 2 + 1) := by
  obtain ⟨hx_odd, hx2_odd, h4⟩ := triple_odd_and_middle_four ht
  rcases ht with ⟨hx, hx1, hx2⟩
  obtain ⟨a, s, ha_sq, ha_pos, hs_pos, hx_eq⟩ := powerful_eq_cube_mul_sq hx
  obtain ⟨b, t, hb_sq, hb_pos, ht_pos, hx2_eq⟩ := powerful_eq_cube_mul_sq hx2
  have hadvd : a ∣ x := ⟨a ^ 2 * s ^ 2, by rw [hx_eq]; grind⟩
  have hbdvd : b ∣ x + 2 := ⟨b ^ 2 * t ^ 2, by rw [hx2_eq]; grind⟩
  have hcop_x : Nat.gcd x (x + 2) = 1 := triple_endpoint_coprime hx_odd
  have hab : Nat.gcd a b = 1 := by
    rw [Nat.gcd_eq_one_iff]
    intro c hca hcb
    exact (Nat.gcd_eq_one_iff.mp hcop_x) c (Nat.dvd_trans hca hadvd) (Nat.dvd_trans hcb hbdvd)
  have heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2 := by
    rw [← hx2_eq, ← hx_eq]
  have hres_a : x % 8 = a % 8 := odd_cube_mul_sq_mod8 hx_eq hx_odd
  have hres_b : (x + 2) % 8 = b % 8 := odd_cube_mul_sq_mod8 hx2_eq hx2_odd
  have hdich : (a % 8 = 3 ∧ b % 8 = 5) ∨ (a % 8 = 7 ∧ b % 8 = 1) := by
    rcases triple_residue_dichotomy h4 with ⟨h3, h5⟩ | ⟨h7, h1⟩
    · left
      constructor <;> omega
    · right
      constructor <;> omega
  refine ⟨a, b, s, t, ?_, hx_eq, hx2_eq, ?_⟩
  · exact ⟨ha_pos, hs_pos, hb_pos, ht_pos, ha_sq, hb_sq, hab, hdich, heq⟩
  · rw [← hx_eq]
    exact hx1

/-- **Entry 013 forward reduction in the bridge's centered `Triple` convention**:
    from `Triple X` (`Powerful (X-1) ∧ Powerful X ∧ Powerful (X+1)`) with `1 < X`,
    produce `CubePairSolution a b s t` and `PowerfulMiddle a s`. -/
theorem entry013_triple_to_cubePair {X : Nat} (hX : 1 < X) (hT : Triple X) :
    ∃ a b s t : Nat, CubePairSolution a b s t ∧ PowerfulMiddle a s := by
  have hsub : 1 ≤ X := by omega
  have htriple : IsPowerfulTriple (X - 1) := by
    refine ⟨hT.1, ?_, ?_⟩
    · rw [Nat.sub_add_cancel hsub]
      exact hT.2.1
    · rw [show X - 1 + 2 = X + 1 by omega]
      exact hT.2.2
  obtain ⟨a, b, s, t, hsol, _hx, _hx2, hmid⟩ := entry013_powerfulTriple_to_cubePair htriple
  exact ⟨a, b, s, t, hsol, hmid⟩

end Entry013Pure

/-! ### H.5 Triple-level closed loop with coverage 3 and no `h013` hypothesis -/

/-- **Triple-level closed-loop theorem with coverage 3**: under the OAI critical
    bound `OpenAIExplicitABCBound 1 3 C` and `SieveCoverage3 C` alone (no `h013`
    hypothesis and no `Entry040NoMordell` hypothesis), there is no triple of
    consecutive powerful numbers above `1`.  The Entry 013 forward reduction is
    proved inside this file (`Entry013Pure.entry013_triple_to_cubePair`). -/
theorem no_powerful_triple_of_coverage3 {C : Nat}
    (habc : P364EndpointCubePairFromOAI.OpenAIExplicitABCBound 1 3 C)
    (hcov : SieveCoverage3 C) :
    ∀ X : Nat, ¬ (1 < X ∧ Triple X) := by
  intro X hX
  rcases Entry013Pure.entry013_triple_to_cubePair hX.1 hX.2 with ⟨a, b, s, t, hsol, hmid⟩
  exact no_powerfulMiddle_cubePairSolution_of_coverage3 habc hcov a b s t hsol hmid

/-! ### H.6 Axiom audit for the new Section H main theorems -/

#print axioms entry059Kills_sound
#print axioms no_powerfulMiddle_cubePair_below_coverage3
#print axioms no_powerfulMiddle_cubePair_of_coverage3
#print axioms no_powerfulMiddle_cubePairSolution_of_coverage3
#print axioms Entry013Pure.entry013_prime_two
#print axioms Entry013Pure.squarefree_one
#print axioms Entry013Pure.exists_sq_mul_squarefree
#print axioms Entry013Pure.squarefree_dvd_rad
#print axioms Entry013Pure.powerful_eq_cube_mul_sq
#print axioms Entry013Pure.powerful_two_dvd_imp_four_dvd
#print axioms Entry013Pure.triple_odd_and_middle_four
#print axioms Entry013Pure.triple_residue_dichotomy
#print axioms Entry013Pure.odd_cube_mul_sq_mod8
#print axioms Entry013Pure.triple_endpoint_coprime
#print axioms Entry013Pure.entry013_powerfulTriple_to_cubePair
#print axioms Entry013Pure.entry013_triple_to_cubePair
#print axioms no_powerful_triple_of_coverage3

end P364SieveClosureBridge

/-! ============================================================================
    SECTION I. Entry 060: the `b = 29`, `s ∈ {3, 9, 19, 21}` branches
    (Z[√58] class-number-2 descent), and the six-disjunct sieve closure
    (Entries 030, 041, 040, 043, 059 and 060).
    ============================================================================ -/

/-! ### I.1 Full Entry 060 body (copied from `lean/pure/B29DescentBranches.lean`) -/

/-
  B29DescentBranches.lean
  -----------------------
  Zero-dependency pure Lean 4.36.0 module (no imports, no Mathlib, no Real,
  no sorry, no admit, no axiom, no native_decide).

  Entry 060: **Unconditional closure of the four endpoint branches with `b = 29`**:
      (b, s) = (29, 3), (29, 9), (29, 19), (29, 21),
  i.e. for each `s ∈ {3, 9, 19, 21}` and all integers `a, t`:
      `29 ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2`.

  Equivalently `X ^ 2 - 58 ≠ 29 * s ^ 2 * a ^ 3` for `X = 29 ^ 2 * t`.

  Proof route (pure integer arithmetic, no ideal multiplication):
  1. Generic `Z[√D]` ring `QR.Zs D`, norm, conjugation, and the generic
     class-number-2 ideal reduction `QR.inIdeal_gen` (strong induction on the
     norm with centered residues; bases `a < 8`).
  2. Instantiation `D = 58`, `A0 = 8`: bases `a = 1, 2, 3, 6, 7`; `a = 4, 5`
     are impossible since `58 ≡ 2 (mod 4)` and `58 ≡ 3 (mod 5)` is a
     non-residue. Smallness for `a ≥ 8`: centered `|r| ≤ a/2` gives
     `|r² - 58| < a²`.
  3. Peeling of the split prime factors `s`: for each branch and each
     `δ ∈ D_s` with `N(δ) = ±s²`, a residue computation shows that one
     `δ` divides `β = X + √58`; the quotient `β' = β/δ` has
     `N(β') = ±29 a³`, lies in `I(a, X)`, and has coprime coordinates.
  4. Extraction (`extract29`): applying `inIdeal_gen` to `(a, X)` and `β'`:
     - `|Nπ| = a` would give `β' = π³ β₃` with `N(β₃) = ±29`, impossible
       since `x² - 58 y² = ±29` has no integer solution (mod 29: `2` is a
       non-residue);
     - `|Nπ| = 2a` gives `4 β' = π³ √58 u` with `|N(u)| = 1`.
     Hence `4 β = π³ √58 u δ`; unit descent mod cubes `u = c w³`
     (`c ∈ {1, ε, ε²}`, `ε = 99 + 13√58`) yields
     `4 β = (√58 c δ) (π w)³`.
  5. Comparing `√58`-coefficients gives `V_{√58 c δ}(x, y) = 4`. For every
     branch, every `δ ∈ D_s` and every `c ∈ {1, ε, ε²}`, the value
     `V_{√58 c δ}(x, y) mod 9` never equals `4` (a finite check over the
     ten residue classes of the coefficient pair and `x, y mod 9`).
  6. `Entry060Kills`, `entry060Kills_sound` and the aggregate theorem.

  All main theorems are proved unconditionally; `#print axioms` at the end
  shows only standard axioms (`propext`, `Classical.choice` if any, or none).
-/

set_option maxHeartbeats 1600000

namespace B29DescentBranches

/-! ## Part 1: Generic quadratic ring `Z[√D]` and `inIdeal_gen` -/


/- Generic pure-Int quadratic ring Z[sqrt D] engine: part 1 (ring, ideals, inIdeal_gen). -/
namespace QR

structure Zs (D : Int) where
  a : Int
  b : Int
  deriving DecidableEq

namespace Zs

@[ext]
theorem ext {D : Int} {x y : Zs D} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

def zero (D : Int) : Zs D := ⟨0, 0⟩
def one (D : Int) : Zs D := ⟨1, 0⟩
def ofInt (D : Int) (k : Int) : Zs D := ⟨k, 0⟩

def add {D : Int} (x y : Zs D) : Zs D := ⟨x.a + y.a, x.b + y.b⟩
def neg {D : Int} (x : Zs D) : Zs D := ⟨-x.a, -x.b⟩
def sub {D : Int} (x y : Zs D) : Zs D := ⟨x.a - y.a, x.b - y.b⟩
def mul {D : Int} (x y : Zs D) : Zs D := ⟨x.a * y.a + D * x.b * y.b, x.a * y.b + x.b * y.a⟩
def conj {D : Int} (x : Zs D) : Zs D := ⟨x.a, -x.b⟩
def norm {D : Int} (x : Zs D) : Int := x.a * x.a - D * (x.b * x.b)
def scale {D : Int} (k : Int) (x : Zs D) : Zs D := ⟨k * x.a, k * x.b⟩
def pow {D : Int} (x : Zs D) : Nat → Zs D
  | 0 => one D
  | n + 1 => mul (pow x n) x

instance (D : Int) : Zero (Zs D) := ⟨zero D⟩
instance (D : Int) : One (Zs D) := ⟨one D⟩
instance (D : Int) : OfNat (Zs D) 0 := ⟨zero D⟩
instance (D : Int) : OfNat (Zs D) 1 := ⟨one D⟩
instance (D : Int) : Add (Zs D) := ⟨add⟩
instance (D : Int) : Neg (Zs D) := ⟨neg⟩
instance (D : Int) : Sub (Zs D) := ⟨sub⟩
instance (D : Int) : Mul (Zs D) := ⟨mul⟩
instance (D : Int) : HPow (Zs D) Nat (Zs D) := ⟨pow⟩

local macro "z_ring" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, add, sub, neg, mul, conj, scale, ofInt,
    zero, one, pow] <;> grind))

theorem mul_comm {D : Int} (x y : Zs D) : x * y = y * x := by z_ring
theorem mul_assoc {D : Int} (x y z : Zs D) : (x * y) * z = x * (y * z) := by z_ring
theorem one_mul {D : Int} (x : Zs D) : (1 : Zs D) * x = x := by z_ring
theorem mul_one {D : Int} (x : Zs D) : x * (1 : Zs D) = x := by z_ring
theorem scale_mul_left {D : Int} (k : Int) (x y : Zs D) : scale k x * y = scale k (x * y) := by z_ring
theorem scale_mul_right {D : Int} (k : Int) (x y : Zs D) : x * scale k y = scale k (x * y) := by z_ring
theorem scale_scale {D : Int} (j k : Int) (x : Zs D) : scale j (scale k x) = scale (j * k) x := by z_ring
theorem scale_one {D : Int} (x : Zs D) : scale 1 x = x := by z_ring
theorem scale_neg_one {D : Int} (x : Zs D) : scale (-1) x = -x := by z_ring
theorem conj_mul {D : Int} (x y : Zs D) : conj (x * y) = conj x * conj y := by z_ring
theorem conj_conj {D : Int} (x : Zs D) : conj (conj x) = x := by z_ring
theorem mul_conj {D : Int} (x : Zs D) : x * conj x = scale (norm x) 1 := by
  ext <;> simp only [HMul.hMul, Mul.mul, OfNat.ofNat, mul, conj, scale, norm, one] <;> grind
theorem conj_mul_self {D : Int} (x : Zs D) : conj x * x = scale (norm x) 1 := by
  rw [mul_comm, mul_conj]

theorem norm_mul {D : Int} (x y : Zs D) : norm (x * y) = norm x * norm y := by
  unfold norm; simp only [HMul.hMul, Mul.mul, mul]; grind

theorem norm_conj {D : Int} (x : Zs D) : norm (conj x) = norm x := by
  unfold norm conj; grind

theorem norm_scale {D : Int} (k : Int) (x : Zs D) : norm (scale k x) = k * k * norm x := by
  unfold norm scale; grind

theorem norm_neg {D : Int} (x : Zs D) : norm (-x) = norm x := by
  unfold norm; simp only [Neg.neg, neg]; grind

theorem pow_zero {D : Int} (x : Zs D) : x ^ 0 = 1 := rfl
theorem pow_succ {D : Int} (x : Zs D) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one {D : Int} (x : Zs D) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]

theorem cube_eq {D : Int} (x : Zs D) : x ^ 3 = x * x * x := by
  rw [pow_succ, pow_succ, pow_succ, pow_zero, one_mul]

theorem norm_cube {D : Int} (x : Zs D) : norm (x ^ 3) = norm x * norm x * norm x := by
  rw [cube_eq, norm_mul, norm_mul]

theorem scale_cube {D : Int} (k : Int) (x : Zs D) : (scale k x) ^ 3 = scale (k * k * k) (x ^ 3) := by
  rw [cube_eq, cube_eq]; z_ring

theorem neg_cube {D : Int} (x : Zs D) : ((-x) ^ 3 : Zs D) = -(x ^ 3 : Zs D) := by
  rw [cube_eq, cube_eq]; z_ring

theorem mul_cube {D : Int} (x y : Zs D) : (x * y) ^ 3 = x ^ 3 * y ^ 3 := by
  rw [cube_eq, cube_eq, cube_eq]; z_ring

theorem scale_cancel {D : Int} {k : Int} (hk : k ≠ 0) {x y : Zs D} (h : scale k x = scale k y) : x = y := by
  ext
  · have ha : k * x.a = k * y.a := congrArg Zs.a h
    exact Int.eq_of_mul_eq_mul_left hk ha
  · have hb : k * x.b = k * y.b := congrArg Zs.b h
    exact Int.eq_of_mul_eq_mul_left hk hb

theorem mul_left_cancel_of_norm_ne_zero {D : Int} {x y z : Zs D} (hx : norm x ≠ 0) (h : x * y = x * z) :
    y = z := by
  have h1 : conj x * (x * y) = conj x * (x * z) := congrArg (conj x * ·) h
  rw [← mul_assoc, ← mul_assoc, conj_mul_self, scale_mul_left, scale_mul_left, one_mul, one_mul] at h1
  exact scale_cancel hx h1

def Dvd {D : Int} (x y : Zs D) : Prop := ∃ q : Zs D, y = x * q

theorem dvd_iff_scale_dvd {D : Int} {x y : Zs D} (hx : norm x ≠ 0) :
    Dvd x y ↔ ∃ q : Zs D, y * conj x = scale (norm x) q := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    calc (x * q) * conj x = q * (x * conj x) := by z_ring
      _ = q * scale (norm x) 1 := by rw [mul_conj]
      _ = scale (norm x) q := by rw [scale_mul_right, mul_one]
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h1 : (y * conj x) * x = scale (norm x) q * x := congrArg (· * x) hq
    rw [mul_assoc, conj_mul_self, scale_mul_right, mul_one, scale_mul_left] at h1
    rw [mul_comm q x] at h1
    exact scale_cancel hx h1

end Zs

/-! ### Ideals and even-norm parity -/

/-- Membership in the primitive 2-generator ideal `(a, b + sqrt D)` of `Z[sqrt D]`. -/
def InIdeal (D : Int) (a : Nat) (b : Int) (z : Zs D) : Prop :=
  (a : Int) ∣ (z.a - b * z.b)

theorem inIdeal_add {D : Int} {a : Nat} {b : Int} {z w : Zs D}
    (hz : InIdeal D a b z) (hw : InIdeal D a b w) : InIdeal D a b (z + w) := by
  rcases hz with ⟨k, hk⟩; rcases hw with ⟨m, hm⟩
  refine ⟨k + m, ?_⟩
  simp only [HAdd.hAdd, Add.add, Zs.add] at *
  grind

theorem inIdeal_neg {D : Int} {a : Nat} {b : Int} {z : Zs D}
    (hz : InIdeal D a b z) : InIdeal D a b (-z) := by
  rcases hz with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  simp only [Neg.neg, Zs.neg] at *
  grind

theorem inIdeal_scale {D : Int} {a : Nat} {b : Int} (k : Int) {z : Zs D}
    (hz : InIdeal D a b z) : InIdeal D a b (Zs.scale k z) := by
  rcases hz with ⟨m, hm⟩
  refine ⟨k * m, ?_⟩
  simp only [Zs.scale] at *
  grind

theorem inIdeal_mul {D : Int} {a : Nat} {b : Int} (hD : (a : Int) ∣ (b * b - D))
    {z w : Zs D} (hz : InIdeal D a b z) : InIdeal D a b (z * w) := by
  rcases hz with ⟨k, hk⟩
  rcases hD with ⟨m, hm⟩
  refine ⟨(w.a - b * w.b) * k - w.b * z.b * m, ?_⟩
  simp only [HMul.hMul, Mul.mul, Zs.mul] at *
  grind

theorem two_dvd_norm_iff {D : Int} (hD : (2 : Int) ∣ D) (x : Zs D) :
    (2 : Int) ∣ Zs.norm x ↔ (2 : Int) ∣ x.a := by
  rcases hD with ⟨d, rfl⟩
  constructor
  · rintro ⟨k, hk⟩
    have hsq : (2 : Int) ∣ x.a * x.a := by
      refine ⟨k + d * (x.b * x.b), ?_⟩
      unfold Zs.norm at hk
      grind
    rcases hsq with ⟨m, hm⟩
    have hmod : (x.a * x.a) % 2 = 0 := by
      rw [hm, Int.mul_emod]
      have h2 : (2 : Int) % 2 = 0 := by decide
      rw [h2]; simp
    have hr : x.a % 2 = 0 ∨ x.a % 2 = 1 := by omega
    rcases hr with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · exfalso; rw [Int.mul_emod, h1] at hmod; exact absurd hmod (by decide)
  · rintro ⟨k, hk⟩
    refine ⟨2 * k * k - d * (x.b * x.b), ?_⟩
    unfold Zs.norm
    grind

theorem two_dvd_mul_of_even_norm {D : Int} (hD : (2 : Int) ∣ D) {x y : Zs D}
    (hx : (2 : Int) ∣ Zs.norm x) (hy : (2 : Int) ∣ Zs.norm y) :
    ∃ z : Zs D, x * y = Zs.scale 2 z := by
  rcases hD with ⟨d, rfl⟩
  rcases (two_dvd_norm_iff ⟨d, rfl⟩ x).mp hx with ⟨xa, hxa⟩
  rcases (two_dvd_norm_iff ⟨d, rfl⟩ y).mp hy with ⟨ya, hya⟩
  refine ⟨⟨2 * xa * ya + d * x.b * y.b, xa * y.b + x.b * ya⟩, ?_⟩
  ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.scale] <;> rw [hxa, hya] <;> grind

end QR



namespace QR

local macro "z_ring" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, Zs.add, Zs.sub, Zs.neg, Zs.mul, Zs.conj, Zs.scale, Zs.ofInt,
    Zs.zero, Zs.one] <;> grind))

/-! ### Generic class-number-2 ideal reduction (Entry 059 pattern) -/

/-- Centered residue `r ≡ b (mod a)` with `|r| ≤ a / 2` (for `a ≥ 1`). -/
private theorem exists_centered_mod (a : Nat) (ha : 0 < a) (b : Int) :
    ∃ r : Int, (a : Int) ∣ (b - r) ∧ 2 * r.natAbs ≤ a := by
  let m := b % (a : Int)
  have hm0 : 0 ≤ m := Int.emod_nonneg b (by omega)
  have hma : m < (a : Int) := Int.emod_lt_of_pos b (by omega)
  by_cases hhalf : 2 * m ≤ (a : Int)
  · refine ⟨m, ?_, by omega⟩
    refine ⟨b / (a : Int), ?_⟩
    have := Int.emod_add_mul_ediv b (a : Int)
    grind
  · refine ⟨m - (a : Int), ?_, by omega⟩
    refine ⟨b / (a : Int) + 1, ?_⟩
    have := Int.emod_add_mul_ediv b (a : Int)
    grind

/-- **Core Elementary Class-Number-2 Theorem** in a generalized `Z[sqrt D]`:
    if the induction has base instances for `a < A0` and the centered-residue
    descent strictly decreases for `a ≥ A0`, then every primitive ideal
    `(a, b + sqrt D)` with `a ∣ b^2 - D` is generated up to a factor `2` by an
    element `π` with `|N π| = a` or `|N π| = 2a`. -/
theorem inIdeal_gen (D : Int) (A0 : Nat)
    (hbase : ∀ a : Nat, 0 < a → a < A0 → ∀ b : Int, (a : Int) ∣ (b * b - D) →
      (∃ π : Zs D, (Zs.norm π).natAbs = a ∧ ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π z) ∨
      (∃ π : Zs D, (Zs.norm π).natAbs = 2 * a ∧ ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π (Zs.scale 2 z)))
    (hsmall : ∀ a : Nat, A0 ≤ a → ∀ b : Int, (a : Int) ∣ (b * b - D) → ∀ r : Int,
      (a : Int) ∣ (b - r) → 2 * r.natAbs ≤ a →
      ∀ q : Int, r * r - D = (a : Int) * q → 0 < q.natAbs ∧ q.natAbs < a) :
    ∀ (a : Nat), 0 < a → ∀ b : Int, (a : Int) ∣ (b * b - D) →
      (∃ π : Zs D, (Zs.norm π).natAbs = a ∧ ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π z) ∨
      (∃ π : Zs D, (Zs.norm π).natAbs = 2 * a ∧ ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π (Zs.scale 2 z)) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha b hb
    by_cases ha_lt : a < A0
    · exact hbase a ha ha_lt b hb
    · have haA : A0 ≤ a := by omega
      rcases exists_centered_mod a ha b with ⟨r, hbr, hr_le⟩
      have hr_dvd : (a : Int) ∣ (r * r - D) := by
        rcases hb with ⟨k, hk⟩
        rcases hbr with ⟨m, hm⟩
        refine ⟨k - m * (b + r), ?_⟩
        have : r = b - (a : Int) * m := by omega
        rw [this]; grind
      rcases hr_dvd with ⟨q, hq⟩
      let a' : Nat := q.natAbs
      have hsmall' := hsmall a haA b hb r hbr hr_le q hq
      have ha'_pos : 0 < a' := hsmall'.1
      have ha'_lt : a' < a := hsmall'.2
      have ha'_dvd : (a' : Int) ∣ ((-r) * (-r) - D) := by
        have hsign : (a' : Int) ∣ q := by
          rcases Int.natAbs_eq q with hpos | hneg
          · exact ⟨1, by omega⟩
          · exact ⟨-1, by omega⟩
        rcases hsign with ⟨s, hs⟩
        refine ⟨(a : Int) * s, ?_⟩
        have : (-r) * (-r) - D = r * r - D := by grind
        rw [this, hq, hs]; grind
      let μ : Zs D := ⟨r, 1⟩
      have hnorm_μ : Zs.norm μ = (a : Int) * q := by
        simp only [Zs.norm, μ]
        simpa using hq
      have hpull : ∀ z : Zs D, InIdeal D a b z →
          ∃ w : Zs D, z * Zs.conj μ = Zs.scale (a : Int) w ∧ InIdeal D a' (-r) w := by
        intro z hz
        have hzr : (a : Int) ∣ (z.a - r * z.b) := by
          rcases hz with ⟨k, hk⟩; rcases hbr with ⟨m, hm⟩
          refine ⟨k + m * z.b, ?_⟩; grind
        rcases hzr with ⟨k, hk⟩
        let w : Zs D := ⟨r * k + q * z.b, -k⟩
        refine ⟨w, ?_, ?_⟩
        · ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj, Zs.scale, μ, w]
          · grind
          · grind
        · unfold InIdeal
          have hsign : (a' : Int) ∣ q := by
            rcases Int.natAbs_eq q with hpos | hneg
            · exact ⟨1, by omega⟩
            · exact ⟨-1, by omega⟩
          rcases hsign with ⟨s, hs⟩
          refine ⟨s * z.b, ?_⟩
          dsimp only [w]; rw [hs]; grind
      have hμ_in : InIdeal D a' (-r) (Zs.conj μ) := by
        unfold InIdeal
        refine ⟨0, ?_⟩
        simp only [Zs.conj, μ]
        grind
      -- Apply IH to (a', -r):
      rcases ih a' ha'_lt ha'_pos (-r) ha'_dvd with hres
      rcases hres with h1 | h2
      · rcases h1 with ⟨π', hnp', hdiv'⟩
        -- Subcase 1: |N π'| = a'
        rcases hdiv' (Zs.conj μ) hμ_in with ⟨τ, hτ⟩
        have hnp'_ne0 : Zs.norm π' ≠ 0 := by intro h0; rw [h0] at hnp'; omega
        have hnτ : (Zs.norm τ).natAbs = a := by
          have h1 := congrArg (fun x => (Zs.norm x).natAbs) hτ
          rw [Zs.norm_conj, hnorm_μ, Zs.norm_mul, Int.natAbs_mul, Int.natAbs_mul,
              Int.natAbs_natCast, hnp'] at h1
          exact Nat.eq_of_mul_eq_mul_left ha'_pos (by rw [Nat.mul_comm] at h1; exact h1.symm)
        have hnτ_ne0 : Zs.norm τ ≠ 0 := by intro h0; rw [h0] at hnτ; omega
        refine Or.inl ⟨Zs.conj τ, by rw [Zs.norm_conj]; exact hnτ, fun z hz => ?_⟩
        rcases hpull z hz with ⟨w, hw, hwin⟩
        rcases hdiv' w hwin with ⟨w', hw'⟩
        have hzt : z * τ = Zs.scale (a : Int) w' := by
          apply Zs.mul_left_cancel_of_norm_ne_zero hnp'_ne0
          calc π' * (z * τ) = z * (π' * τ) := by z_ring
            _ = z * Zs.conj μ := by rw [← hτ]
            _ = Zs.scale (a : Int) (π' * w') := by rw [hw, hw']
            _ = π' * Zs.scale (a : Int) w' := by rw [Zs.scale_mul_right]
        have hsign_τ : Zs.norm τ = (a : Int) ∨ Zs.norm τ = -(a : Int) := by
          rcases Int.natAbs_eq (Zs.norm τ) with hpos | hneg
          · left; omega
          · right; omega
        rcases hsign_τ with hpos | hneg
        · refine ⟨w', ?_⟩
          apply Zs.scale_cancel (by omega : (a : Int) ≠ 0)
          calc Zs.scale (a : Int) z = z * Zs.scale (Zs.norm τ) 1 := by rw [hpos, Zs.scale_mul_right, Zs.mul_one]
            _ = (z * τ) * Zs.conj τ := by rw [← Zs.mul_conj, Zs.mul_assoc]
            _ = Zs.scale (a : Int) w' * Zs.conj τ := by rw [hzt]
            _ = Zs.scale (a : Int) (Zs.conj τ * w') := by rw [Zs.scale_mul_left, Zs.mul_comm]
        · refine ⟨-w', ?_⟩
          apply Zs.scale_cancel (by omega : (a : Int) ≠ 0)
          calc Zs.scale (a : Int) z = Zs.scale (-1) (z * Zs.scale (Zs.norm τ) 1) := by
                rw [hneg, Zs.scale_mul_right, Zs.mul_one, Zs.scale_scale]; congr 1; omega
            _ = Zs.scale (-1) ((z * τ) * Zs.conj τ) := by rw [← Zs.mul_conj, Zs.mul_assoc]
            _ = Zs.scale (-1) (Zs.scale (a : Int) w' * Zs.conj τ) := by rw [hzt]
            _ = Zs.scale (a : Int) (Zs.conj τ * (-w')) := by z_ring
      · rcases h2 with ⟨π', hnp', hdiv'⟩
        -- Subcase 2: |N π'| = 2 a'
        rcases hdiv' (Zs.conj μ) hμ_in with ⟨τ, hτ⟩
        have hnp'_ne0 : Zs.norm π' ≠ 0 := by intro h0; rw [h0] at hnp'; omega
        have hnτ : (Zs.norm τ).natAbs = 2 * a := by
          have h1 := congrArg (fun x => (Zs.norm x).natAbs) hτ
          rw [Zs.norm_scale, Zs.norm_conj, hnorm_μ, Zs.norm_mul,
              Int.natAbs_mul (2 * 2), Int.natAbs_mul (a : Int),
              Int.natAbs_mul (Zs.norm π'), Int.natAbs_natCast, hnp'] at h1
          have h4 : ((2 * 2 : Int).natAbs) = 4 := by decide
          rw [h4] at h1
          have hmul : (2 * a') * (2 * a) = (2 * a') * (Zs.norm τ).natAbs := by
            have : 4 * (a * a') = (2 * a') * (2 * a) := by grind
            rw [← this]; exact h1
          exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * a') hmul).symm
        refine Or.inr ⟨Zs.conj τ, by rw [Zs.norm_conj]; exact hnτ, fun z hz => ?_⟩
        rcases hpull z hz with ⟨w, hw, hwin⟩
        rcases hdiv' w hwin with ⟨w', hw'⟩
        have hzt : z * τ = Zs.scale (a : Int) w' := by
          apply Zs.mul_left_cancel_of_norm_ne_zero hnp'_ne0
          calc π' * (z * τ) = z * (π' * τ) := by z_ring
            _ = z * Zs.scale 2 (Zs.conj μ) := by rw [← hτ]
            _ = Zs.scale 2 (z * Zs.conj μ) := by rw [Zs.scale_mul_right]
            _ = Zs.scale (a : Int) (Zs.scale 2 w) := by rw [hw, Zs.scale_scale, Zs.scale_scale]; congr 1; omega
            _ = Zs.scale (a : Int) (π' * w') := by rw [hw']
            _ = π' * Zs.scale (a : Int) w' := by rw [Zs.scale_mul_right]
        have hsign_τ : Zs.norm τ = 2 * (a : Int) ∨ Zs.norm τ = -(2 * (a : Int)) := by
          rcases Int.natAbs_eq (Zs.norm τ) with hpos | hneg
          · left; omega
          · right; omega
        rcases hsign_τ with hpos | hneg
        · refine ⟨w', ?_⟩
          apply Zs.scale_cancel (by omega : (a : Int) ≠ 0)
          calc Zs.scale (a : Int) (Zs.scale 2 z) = z * Zs.scale (Zs.norm τ) 1 := by
                rw [hpos, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one]; congr 1; omega
            _ = (z * τ) * Zs.conj τ := by rw [← Zs.mul_conj, Zs.mul_assoc]
            _ = Zs.scale (a : Int) w' * Zs.conj τ := by rw [hzt]
            _ = Zs.scale (a : Int) (Zs.conj τ * w') := by rw [Zs.scale_mul_left, Zs.mul_comm]
        · refine ⟨-w', ?_⟩
          apply Zs.scale_cancel (by omega : (a : Int) ≠ 0)
          calc Zs.scale (a : Int) (Zs.scale 2 z) = Zs.scale (-1) (z * Zs.scale (Zs.norm τ) 1) := by
                rw [hneg, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one, Zs.scale_scale]; congr 1; omega
            _ = Zs.scale (-1) ((z * τ) * Zs.conj τ) := by rw [← Zs.mul_conj, Zs.mul_assoc]
            _ = Zs.scale (-1) (Zs.scale (a : Int) w' * Zs.conj τ) := by rw [hzt]
            _ = Zs.scale (a : Int) (Zs.conj τ * (-w')) := by z_ring








end QR


open QR

/-! ## Part 2: The ring `Z[√58]`, base cases and norm lemmas -/

abbrev Z58 := QR.Zs 58

/-- `√58` as an element of `Z[√58]`. -/
def sqrt58 : Z58 := ⟨0, 1⟩

/-- Fundamental unit `ε = 99 + 13√58` of norm `-1`. -/
def eps58 : Z58 := ⟨99, 13⟩

/-- `ε⁻¹ = -99 + 13√58`. -/
def epsInv58 : Z58 := ⟨-99, 13⟩

local macro "zring" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, QR.Zs.add, QR.Zs.sub, QR.Zs.neg, QR.Zs.mul, QR.Zs.conj, QR.Zs.scale, QR.Zs.zero, QR.Zs.one] <;> grind))

local macro "z58" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, QR.Zs.add, QR.Zs.sub, QR.Zs.neg, QR.Zs.mul, QR.Zs.conj, QR.Zs.scale, QR.Zs.zero, QR.Zs.one, sqrt58, eps58, epsInv58] <;> grind))

theorem eps58_mul_inv : eps58 * epsInv58 = 1 := by decide
theorem epsInv58_mul : epsInv58 * eps58 = 1 := by decide
theorem norm_eps58 : Zs.norm eps58 = -1 := by decide
theorem norm_epsInv58 : Zs.norm epsInv58 = -1 := by decide
theorem conj_eps58 : Zs.conj eps58 = -epsInv58 := by decide

/-! ### Finite residue checks -/

private theorem roots29_check : ∀ r : Fin 29, (((r.val : Int) * r.val) % 29 = 0) →
    r.val = 0 := by decide

private theorem two_sq_fin : ∀ u : Fin 29,
    (2 * ((u.val : Int) * u.val)) % 29 ≠ 1 ∧ (2 * ((u.val : Int) * u.val)) % 29 ≠ 28 := by decide

/-! ### Elementary residue facts -/

/-- From `n ∣ x - y` one gets `x % n = y % n`. -/
theorem emod_eq_of_dvd_sub {n x y : Int} (h : n ∣ x - y) : x % n = y % n := by
  rcases h with ⟨k, hk⟩
  have hx : x = y + n * k := by omega
  rw [hx, Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]

/-- `58` is not an integer square. -/
theorem sq_ne_58 (r : Int) : r * r ≠ 58 := by
  intro h
  have hle : r.natAbs * r.natAbs = 58 := by
    have : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
    omega
  by_cases h8 : 8 ≤ r.natAbs
  · have := Nat.mul_le_mul h8 h8
    omega
  · have hc : r.natAbs = 0 ∨ r.natAbs = 1 ∨ r.natAbs = 2 ∨ r.natAbs = 3 ∨
        r.natAbs = 4 ∨ r.natAbs = 5 ∨ r.natAbs = 6 ∨ r.natAbs = 7 := by omega
    rcases hc with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] at hle <;> omega

theorem sq_mod4 (b : Int) : (b * b) % 4 = 0 ∨ (b * b) % 4 = 1 := by
  have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> (rw [Int.mul_emod, h]; decide)

theorem sq_mod5 (b : Int) : (b * b) % 5 = 0 ∨ (b * b) % 5 = 1 ∨ (b * b) % 5 = 4 := by
  have hr : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  rcases hr with h | h | h | h | h <;> (rw [Int.mul_emod, h]; decide)

/-! ### Base cases `a = 1, 2, 3, 6, 7` for the ideal reduction at `D = 58` -/

/-- `29` is prime for the purpose of squares: `29 ∣ x² → 29 ∣ x`. -/
theorem dvd29_of_sq {x : Int} (h : (29 : Int) ∣ x * x) : (29 : Int) ∣ x := by
  have hmod : (x * x) % 29 = 0 := by
    rcases h with ⟨k, hk⟩
    rw [hk, Int.mul_emod_right]
  have hred : (x * x) % 29 = ((x % 29) * (x % 29)) % 29 := by
    simp only [Int.mul_emod, Int.emod_emod]
  rw [hred] at hmod
  have hx0 : 0 ≤ x % 29 := Int.emod_nonneg x (by decide)
  have hx1 : x % 29 < 29 := Int.emod_lt_of_pos x (by decide)
  let u : Fin 29 := ⟨(x % 29).toNat, by omega⟩
  have hu : (u.val : Int) = x % 29 := by simp [u]; omega
  have hzero : (u.val : Int) * (u.val : Int) % 29 = 0 := by rw [hu]; exact hmod
  have hthis := roots29_check u hzero
  have hval : (u.val : Int) = 0 := by rw [hthis]; rfl
  rw [hu] at hval
  exact Int.dvd_of_emod_eq_zero hval

/-- `2` is a non-residue modulo `29`: `2 r² ≢ 1, -1 (mod 29)`. -/
theorem two_sq_mod29 (r : Int) : (2 * (r * r)) % 29 ≠ 1 ∧ (2 * (r * r)) % 29 ≠ 28 := by
  have hred : (2 * (r * r)) % 29 = (2 * ((r % 29) * (r % 29))) % 29 := by
    simp only [Int.mul_emod, Int.emod_emod]
  rw [hred]
  have hr0 : 0 ≤ r % 29 := Int.emod_nonneg r (by decide)
  have hr1 : r % 29 < 29 := Int.emod_lt_of_pos r (by decide)
  let u : Fin 29 := ⟨(r % 29).toNat, by omega⟩
  have hu : (u.val : Int) = r % 29 := by simp [u]; omega
  have h := two_sq_fin u
  rw [hu] at h
  exact h

/-! ### `x² - 58 y² = ±29` is impossible -/

theorem norm_ne_pm_29 (x : Z58) : Zs.norm x ≠ 29 ∧ Zs.norm x ≠ -29 := by
  constructor
  · intro h
    have h29 : (29 : Int) ∣ x.a * x.a := by
      refine ⟨2 * (x.b * x.b) + 1, ?_⟩
      unfold Zs.norm at h
      grind
    rcases dvd29_of_sq h29 with ⟨k, hk⟩
    have hb : (2 * (x.b * x.b)) % 29 = 28 := by
      have h1 : x.a * x.a - 58 * (x.b * x.b) = 29 := h
      rw [hk] at h1
      have h2 : 29 * (29 * (k * k) - 2 * (x.b * x.b)) = 29 := by grind
      have h3 : 29 * (k * k) - 2 * (x.b * x.b) = 1 := by omega
      have h4 : 2 * (x.b * x.b) = 29 * (k * k) - 1 := by omega
      rw [h4, Int.sub_emod, Int.mul_emod_right]
      decide
    exact (two_sq_mod29 x.b).2 hb
  · intro h
    have h29 : (29 : Int) ∣ x.a * x.a := by
      refine ⟨2 * (x.b * x.b) - 1, ?_⟩
      unfold Zs.norm at h
      grind
    rcases dvd29_of_sq h29 with ⟨k, hk⟩
    have hb : (2 * (x.b * x.b)) % 29 = 1 := by
      have h1 : x.a * x.a - 58 * (x.b * x.b) = -29 := h
      rw [hk] at h1
      have h2 : 29 * (29 * (k * k) - 2 * (x.b * x.b)) = -29 := by grind
      have h3 : 29 * (k * k) - 2 * (x.b * x.b) = -1 := by omega
      have h4 : 2 * (x.b * x.b) = 29 * (k * k) + 1 := by omega
      rw [h4, Int.add_emod, Int.mul_emod_right]
      decide
    exact (two_sq_mod29 x.b).1 hb

/-! ### Splitting lemmas for norms `±232` and `±58` -/

/-- `N(x) = ±232` forces `x = 2y` with `N(y) = ±58`. -/
theorem split_232 (x : Z58) (h : Zs.norm x = 232 ∨ Zs.norm x = -232) :
    ∃ y : Z58, x = Zs.scale 2 y ∧ (Zs.norm y = 58 ∨ Zs.norm y = -58) := by
  have h2x : (2 : Int) ∣ x.a := by
    apply (two_dvd_norm_iff (D := 58) (by decide : (2 : Int) ∣ 58) x).mp
    rcases h with h | h
    · rw [h]; exact ⟨116, by decide⟩
    · rw [h]; exact ⟨-116, by decide⟩
  rcases h2x with ⟨xa, hxa⟩
  have h2b : (2 : Int) ∣ x.b := by
    have hmod : (x.b * x.b) % 2 = 0 := by
      have h1 : 29 * (x.b * x.b) = 2 * (xa * xa) - 116 ∨ 29 * (x.b * x.b) = 2 * (xa * xa) + 116 := by
        rcases h with h | h <;> unfold Zs.norm at h <;> rw [hxa] at h
        · left; grind
        · right; grind
      rcases h1 with h1 | h1
      · have : x.b * x.b = 2 * (xa * xa - 58 - 14 * (x.b * x.b)) := by omega
        rw [this]; exact Int.mul_emod_right 2 _
      · have : x.b * x.b = 2 * (xa * xa + 58 - 14 * (x.b * x.b)) := by omega
        rw [this]; exact Int.mul_emod_right 2 _
    have hr : x.b % 2 = 0 ∨ x.b % 2 = 1 := by omega
    rcases hr with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · exfalso
      have : (x.b * x.b) % 2 = 1 := by rw [Int.mul_emod, h1]; decide
      omega
  rcases h2b with ⟨xb, hxb⟩
  refine ⟨(⟨xa, xb⟩ : Z58), ?_, ?_⟩
  · ext
    · simp only [QR.Zs.scale]; exact hxa
    · simp only [QR.Zs.scale]; exact hxb
  · have h4 : 4 * Zs.norm (⟨xa, xb⟩ : Z58) = 232 ∨ 4 * Zs.norm (⟨xa, xb⟩ : Z58) = -232 := by
      rcases h with h | h <;> unfold Zs.norm at h ⊢ <;> rw [hxa, hxb] at h
      · left; grind
      · right; grind
    rcases h4 with h4 | h4
    · left; omega
    · right; omega

/-- `N(x) = ±58` forces `x = √58 · u` with `|N(u)| = 1`. -/
theorem split_58 (x : Z58) (h : Zs.norm x = 58 ∨ Zs.norm x = -58) :
    ∃ u : Z58, x = sqrt58 * u ∧ (Zs.norm u = 1 ∨ Zs.norm u = -1) := by
  have h2x : (2 : Int) ∣ x.a := by
    apply (two_dvd_norm_iff (D := 58) (by decide : (2 : Int) ∣ 58) x).mp
    rcases h with h | h
    · rw [h]; exact ⟨29, by decide⟩
    · rw [h]; exact ⟨-29, by decide⟩
  have h29x : (29 : Int) ∣ x.a := by
    apply dvd29_of_sq
    rcases h with h | h
    · refine ⟨2 * (1 + x.b * x.b), ?_⟩
      unfold Zs.norm at h; grind
    · refine ⟨2 * (x.b * x.b - 1), ?_⟩
      unfold Zs.norm at h; grind
  rcases h2x with ⟨k2, hk2⟩
  rcases h29x with ⟨k29, hk29⟩
  have h2k : (2 : Int) ∣ k29 := by
    refine ⟨k2 - 14 * k29, ?_⟩
    omega
  rcases h2k with ⟨c, hc⟩
  have hxa : x.a = 58 * c := by omega
  refine ⟨(⟨x.b, c⟩ : Z58), ?_, ?_⟩
  · ext
    · simp only [sqrt58, HMul.hMul, Mul.mul, QR.Zs.mul]; grind
    · simp only [sqrt58, HMul.hMul, Mul.mul, QR.Zs.mul]; grind
  · rcases h with h | h <;> unfold Zs.norm at h ⊢ <;> rw [hxa] at h
    · right; grind
    · left; grind


/-! ## Part 3: Divisibility helpers, base cases and `inIdeal_gen` at `D = 58` -/

/-- If `π, z ∈ I(a,b)` and `a ∣ b² - D`, then `a` divides both coordinates of
    `z * conj π`. -/
theorem mem_conj_mul_scale {D : Int} {A : Nat} {b : Int} (hD : (A : Int) ∣ (b * b - D))
    {π z : QR.Zs D} (hπ : InIdeal D A b π) (hz : InIdeal D A b z) :
    ∃ q : QR.Zs D, z * Zs.conj π = Zs.scale (A : Int) q := by
  rcases hD with ⟨t, ht⟩
  rcases hπ with ⟨k, hk⟩
  rcases hz with ⟨m, hm⟩
  have hpa : π.a = b * π.b + (A : Int) * k := by omega
  have hza : z.a = b * z.b + (A : Int) * m := by omega
  have hb2 : b * b = D + (A : Int) * t := by omega
  refine ⟨⟨t * z.b * π.b + b * z.b * k + b * π.b * m + (A : Int) * m * k,
    z.b * k - m * π.b⟩, ?_⟩
  ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj, Zs.scale] <;> rw [hza, hpa] <;> grind

/-- If `π, z ∈ I(a,b)`, `a ∣ b² - D` and `N(π) = ±a`, then `π ∣ z`. -/
theorem dvd_of_inIdeal_norm {D : Int} {A : Nat} {b : Int} (hD : (A : Int) ∣ (b * b - D))
    (hA : 0 < A) {π z : QR.Zs D} (hπ : InIdeal D A b π) (hz : InIdeal D A b z)
    (hn : Zs.norm π = (A : Int) ∨ Zs.norm π = -(A : Int)) : Zs.Dvd π z := by
  rcases mem_conj_mul_scale hD hπ hz with ⟨q, hq⟩
  have hn0 : Zs.norm π ≠ 0 := by rcases hn with h | h <;> omega
  rw [Zs.dvd_iff_scale_dvd hn0]
  rcases hn with h | h
  · exact ⟨q, by rw [h]; exact hq⟩
  · refine ⟨-q, ?_⟩
    have hsc : Zs.scale (-(A : Int)) (-q) = Zs.scale (A : Int) q := by zring
    rw [h, hsc]
    exact hq

/-- If `π, z ∈ I(a,b)`, `a ∣ b² - D` and `N(π) = ±2a`, then `π ∣ 2z`. -/
theorem dvd_scale_two_of_inIdeal_norm {D : Int} {A : Nat} {b : Int} (hD : (A : Int) ∣ (b * b - D))
    (hA : 0 < A) {π z : QR.Zs D} (hπ : InIdeal D A b π) (hz : InIdeal D A b z)
    (hn : Zs.norm π = 2 * (A : Int) ∨ Zs.norm π = -(2 * (A : Int))) :
    Zs.Dvd π (Zs.scale 2 z) := by
  rcases mem_conj_mul_scale hD hπ hz with ⟨q, hq⟩
  have hn0 : Zs.norm π ≠ 0 := by rcases hn with h | h <;> omega
  rw [Zs.dvd_iff_scale_dvd hn0]
  have h2 : Zs.scale 2 z * Zs.conj π = Zs.scale (2 * (A : Int)) q := by
    rw [Zs.scale_mul_left, hq, Zs.scale_scale]
  rcases hn with h | h
  · exact ⟨q, by rw [h]; exact h2⟩
  · refine ⟨-q, ?_⟩
    have hsc : Zs.scale (-(2 * (A : Int))) (-q) = Zs.scale (2 * (A : Int)) q := by zring
    rw [h, hsc]
    exact h2

/-! ### Base cases `a = 1, 2, 3, 6, 7`; `a = 4, 5` are impossible -/

theorem inIdeal_base58 : ∀ a : Nat, 0 < a → a < 8 → ∀ b : Int, (a : Int) ∣ (b * b - 58) →
    (∃ π : Z58, (Zs.norm π).natAbs = a ∧ ∀ z : Z58, InIdeal 58 a b z → Zs.Dvd π z) ∨
    (∃ π : Z58, (Zs.norm π).natAbs = 2 * a ∧
      ∀ z : Z58, InIdeal 58 a b z → Zs.Dvd π (Zs.scale 2 z)) := by
  intro a ha ha8 b hb
  have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- a = 1
    refine Or.inl ⟨(1 : Z58), ?_, ?_⟩
    · decide
    · intro z _
      exact ⟨z, (Zs.one_mul z).symm⟩
  · -- a = 2
    have hπin : InIdeal 58 2 b (⟨2, 0⟩ : Z58) := by
      apply Int.dvd_of_emod_eq_zero
      show (2 - b * 0) % 2 = 0
      rw [show 2 - b * 0 = 2 by omega]; decide
    refine Or.inr ⟨(⟨2, 0⟩ : Z58), ?_, ?_⟩
    · decide
    · intro z hz
      exact dvd_scale_two_of_inIdeal_norm hb (by omega) hπin hz (Or.inl (by decide))
  · -- a = 3
    have hsq0 : (b * b) % 3 = 58 % 3 := emod_eq_of_dvd_sub hb
    have hsq : (b * b) % 3 = 1 := by rw [hsq0]; decide
    have hb3 : b % 3 = 1 ∨ b % 3 = 2 := by
      have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hr with h | h | h
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exact Or.inl h
      · exact Or.inr h
    rcases hb3 with hb1 | hb2
    · refine Or.inr ⟨(⟨8, -1⟩ : Z58), ?_, ?_⟩
      · decide
      · intro z hz
        refine dvd_scale_two_of_inIdeal_norm hb (by omega) ?_ hz (Or.inl (by decide))
        apply Int.dvd_of_emod_eq_zero
        show (8 - b * (-1)) % 3 = 0
        rw [show 8 - b * (-1) = 8 + b by grind, Int.add_emod, hb1]; decide
    · refine Or.inr ⟨(⟨8, 1⟩ : Z58), ?_, ?_⟩
      · decide
      · intro z hz
        refine dvd_scale_two_of_inIdeal_norm hb (by omega) ?_ hz (Or.inl (by decide))
        apply Int.dvd_of_emod_eq_zero
        show (8 - b * 1) % 3 = 0
        rw [show 8 - b * 1 = 8 - b by omega, Int.sub_emod, hb2]; decide
  · -- a = 4 : 4 ∣ b² - 58, but b² ≡ 0,1 (mod 4) and 58 ≡ 2 (mod 4)
    exfalso
    have hsq0 : (b * b) % 4 = 58 % 4 := emod_eq_of_dvd_sub hb
    have hsq : (b * b) % 4 = 2 := by rw [hsq0]; decide
    have h4 := sq_mod4 b
    omega
  · -- a = 5 : 5 ∣ b² - 58, but b² ≡ 0,1,4 (mod 5) and 58 ≡ 3 (mod 5)
    exfalso
    have hsq0 : (b * b) % 5 = 58 % 5 := emod_eq_of_dvd_sub hb
    have hsq : (b * b) % 5 = 3 := by rw [hsq0]; decide
    have h5 := sq_mod5 b
    omega
  · -- a = 6
    have hsq0 : (b * b) % 6 = 58 % 6 := emod_eq_of_dvd_sub hb
    have hsq : (b * b) % 6 = 4 := by rw [hsq0]; decide
    have hb6 : b % 6 = 2 ∨ b % 6 = 4 := by
      have hr : b % 6 = 0 ∨ b % 6 = 1 ∨ b % 6 = 2 ∨ b % 6 = 3 ∨ b % 6 = 4 ∨ b % 6 = 5 := by omega
      rcases hr with h | h | h | h | h | h
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exact Or.inl h
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exact Or.inr h
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
    rcases hb6 with hb2 | hb4
    · refine Or.inl ⟨(⟨8, 1⟩ : Z58), ?_, ?_⟩
      · decide
      · intro z hz
        refine dvd_of_inIdeal_norm hb (by omega) ?_ hz (Or.inl (by decide))
        apply Int.dvd_of_emod_eq_zero
        show (8 - b * 1) % 6 = 0
        rw [show 8 - b * 1 = 8 - b by omega, Int.sub_emod, hb2]; decide
    · refine Or.inl ⟨(⟨8, -1⟩ : Z58), ?_, ?_⟩
      · decide
      · intro z hz
        refine dvd_of_inIdeal_norm hb (by omega) ?_ hz (Or.inl (by decide))
        apply Int.dvd_of_emod_eq_zero
        show (8 - b * (-1)) % 6 = 0
        rw [show 8 - b * (-1) = 8 + b by grind, Int.add_emod, hb4]; decide
  · -- a = 7
    have hsq0 : (b * b) % 7 = 58 % 7 := emod_eq_of_dvd_sub hb
    have hsq : (b * b) % 7 = 2 := by rw [hsq0]; decide
    have hb7 : b % 7 = 3 ∨ b % 7 = 4 := by
      have hr : b % 7 = 0 ∨ b % 7 = 1 ∨ b % 7 = 2 ∨ b % 7 = 3 ∨ b % 7 = 4 ∨ b % 7 = 5 ∨ b % 7 = 6 := by omega
      rcases hr with h | h | h | h | h | h | h
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
    rcases hb7 with hb3 | hb4
    · refine Or.inl ⟨(⟨15, -2⟩ : Z58), ?_, ?_⟩
      · decide
      · intro z hz
        refine dvd_of_inIdeal_norm hb (by omega) ?_ hz (Or.inr (by decide))
        apply Int.dvd_of_emod_eq_zero
        show (15 - b * (-2)) % 7 = 0
        rw [show 15 - b * (-2) = 15 + 2 * b by grind, Int.add_emod, Int.mul_emod, hb3]; decide
    · refine Or.inl ⟨(⟨15, 2⟩ : Z58), ?_, ?_⟩
      · decide
      · intro z hz
        refine dvd_of_inIdeal_norm hb (by omega) ?_ hz (Or.inr (by decide))
        apply Int.dvd_of_emod_eq_zero
        show (15 - b * 2) % 7 = 0
        rw [show 15 - b * 2 = 15 - 2 * b by omega, Int.sub_emod, Int.mul_emod, hb4]; decide

/-! ### Smallness for `a ≥ 8` -/

theorem inIdeal_small58 : ∀ a : Nat, 8 ≤ a → ∀ b : Int, (a : Int) ∣ (b * b - 58) → ∀ r : Int,
    (a : Int) ∣ (b - r) → 2 * r.natAbs ≤ a → ∀ q : Int, r * r - 58 = (a : Int) * q →
      0 < q.natAbs ∧ q.natAbs < a := by
  intro a ha b _hb r _hbr hrle q hq
  have hr_lt : r.natAbs < a := by omega
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, Int.mul_zero] at hq; exact sq_ne_58 r (by omega)
  have hqpos : 0 < q.natAbs := Nat.pos_of_ne_zero (by intro h; exact hq_ne (Int.natAbs_eq_zero.mp h))
  refine ⟨hqpos, ?_⟩
  have h1 : a * q.natAbs = (r * r - 58).natAbs := by
    have h := congrArg Int.natAbs hq
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    exact h.symm
  have h64 : 64 ≤ a * a := by
    have h := Nat.mul_le_mul ha ha
    omega
  have hlt : a * q.natAbs < a * a := by
    rw [h1]
    by_cases hcase : r * r ≤ 58
    · have hna : ((r * r - 58).natAbs : Int) = 58 - r * r := by
        rw [Int.ofNat_natAbs_of_nonpos (by omega : r * r - 58 ≤ 0)]; omega
      have hr2 : 0 ≤ r * r := by
        have h := Int.natAbs_mul_self (a := r); omega
      have h : ((r * r - 58).natAbs : Int) < ((a * a : Nat) : Int) := by omega
      exact Int.ofNat_lt.mp h
    · have hna : ((r * r - 58).natAbs : Int) = r * r - 58 := by
        rw [Int.natAbs_of_nonneg (by omega : 0 ≤ r * r - 58)]
      have hr2lt : r * r < ((a * a : Nat) : Int) := by
        have h := Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt hr_lt) hr_lt (by omega : 0 < a)
        have h2 : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
        have h3 : ((a * a : Nat) : Int) = (a : Int) * (a : Int) := by simp
        omega
      have h : ((r * r - 58).natAbs : Int) < ((a * a : Nat) : Int) := by omega
      exact Int.ofNat_lt.mp h
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- **Class-number-2 ideal reduction at `D = 58`**: for every `a ≥ 1` and
    `X` with `a ∣ X² - 58`, there is `π ∈ Z[√58]` with `|N π| = a` dividing
    every `z ∈ I(a, X)`, or `|N π| = 2a` dividing `2z` for every `z ∈ I(a, X)`. -/
theorem inIdeal_gen58 : ∀ (a : Nat), 0 < a → ∀ b : Int, (a : Int) ∣ (b * b - 58) →
    (∃ π : Z58, (Zs.norm π).natAbs = a ∧ ∀ z : Z58, InIdeal 58 a b z → Zs.Dvd π z) ∨
    (∃ π : Z58, (Zs.norm π).natAbs = 2 * a ∧
      ∀ z : Z58, InIdeal 58 a b z → Zs.Dvd π (Zs.scale 2 z)) :=
  inIdeal_gen 58 8 inIdeal_base58 inIdeal_small58


/-! ## Part 4: Extraction of the descent relation for norm `±29 a³` -/

/-- `(A·d) ∣ g` gives `A ∣ e` from `n q = d e` and `(A·d) ∣ n`. -/
private theorem dvd_of_scaled {A d e n q : Int} (hd : 0 < d)
    (h : n * q = d * e) (hn : (A * d) ∣ n) : (A : Int) ∣ e := by
  rcases hn with ⟨t, ht⟩
  have h1 : d * (A * t * q) = d * e := by rw [← h, ht]; grind
  have h2 : A * t * q = e := Int.eq_of_mul_eq_mul_left (by omega : d ≠ 0) h1
  refine ⟨t * q, ?_⟩
  rw [← h2]; grind

/-- Norm bookkeeping for the factorization `scale m β = ρ γ`:
    `m · N(β) · (conj ρ).b = N(ρ) · (γ conj β).b`. -/
private theorem factor_scale_b {m : Int} {ρ γ β : Z58} (h : Zs.scale m β = ρ * γ) :
    m * Zs.norm β * (Zs.conj ρ).b = Zs.norm ρ * (γ * Zs.conj β).b := by
  have h1 : Zs.conj ρ * (Zs.scale m β * Zs.conj β) = Zs.conj ρ * ((ρ * γ) * Zs.conj β) := by
    rw [h]
  have h2 : Zs.conj ρ * (Zs.scale m β * Zs.conj β) = Zs.scale (m * Zs.norm β) (Zs.conj ρ) := by
    rw [Zs.scale_mul_left, Zs.mul_conj, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one]
  have h3 : Zs.conj ρ * ((ρ * γ) * Zs.conj β) = Zs.scale (Zs.norm ρ) (γ * Zs.conj β) := by
    calc Zs.conj ρ * ((ρ * γ) * Zs.conj β)
        = (Zs.conj ρ * ρ) * (γ * Zs.conj β) := by zring
      _ = Zs.scale (Zs.norm ρ) 1 * (γ * Zs.conj β) := by rw [Zs.conj_mul_self]
      _ = Zs.scale (Zs.norm ρ) (γ * Zs.conj β) := by rw [Zs.scale_mul_left, Zs.one_mul]
  have hb := congrArg Zs.b h1
  rw [h2, h3] at hb
  simpa only [Zs.scale] using hb

/-- One extraction step: if `scale m β = ρ γ` with `N(ρ) = ±m d` and `(A d) ∣ N(β)`,
    then `γ ∈ I(A, X)` (using `A | β.b k → A | k`). -/
private theorem inIdeal_of_scaled_factor {A : Nat} {X : Int} {m d : Int} {ρ γ β : Z58}
    (hd : 0 < d) (hm : m ≠ 0)
    (hβin : InIdeal 58 A X β)
    (hρ : Zs.scale m β = ρ * γ)
    (hρnorm : Zs.norm ρ = m * d ∨ Zs.norm ρ = -(m * d))
    (hAd : (A : Int) * d ∣ Zs.norm β)
    (hcancel : ∀ k : Int, (A : Int) ∣ β.b * k → (A : Int) ∣ k) :
    InIdeal 58 A X γ := by
  have hAe := factor_scale_b hρ
  have he : Zs.norm β * (Zs.conj ρ).b = d * (γ * Zs.conj β).b ∨
      Zs.norm β * (Zs.conj ρ).b = d * (-(γ * Zs.conj β).b) := by
    rcases hρnorm with hr | hr
    · left
      have h' : m * (Zs.norm β * (Zs.conj ρ).b) = m * (d * (γ * Zs.conj β).b) := by
        calc m * (Zs.norm β * (Zs.conj ρ).b) = m * Zs.norm β * (Zs.conj ρ).b := by grind
          _ = Zs.norm ρ * (γ * Zs.conj β).b := hAe
          _ = m * d * (γ * Zs.conj β).b := by rw [hr]
          _ = m * (d * (γ * Zs.conj β).b) := by grind
      exact Int.eq_of_mul_eq_mul_left hm h'
    · right
      have h' : m * (Zs.norm β * (Zs.conj ρ).b) = m * (d * (-(γ * Zs.conj β).b)) := by
        calc m * (Zs.norm β * (Zs.conj ρ).b) = m * Zs.norm β * (Zs.conj ρ).b := by grind
          _ = Zs.norm ρ * (γ * Zs.conj β).b := hAe
          _ = -(m * d) * (γ * Zs.conj β).b := by rw [hr]
          _ = m * (d * (-(γ * Zs.conj β).b)) := by grind
      exact Int.eq_of_mul_eq_mul_left hm h'
  have hdiv_e : (A : Int) ∣ (γ * Zs.conj β).b := by
    rcases he with he | he
    · exact dvd_of_scaled hd he hAd
    · rcases dvd_of_scaled hd he hAd with ⟨w, hw⟩
      exact ⟨-w, by grind⟩
  rcases hβin with ⟨m0, hm0⟩
  have hbe : β.a = X * β.b + (A : Int) * m0 := by omega
  have hee : (γ * Zs.conj β).b = -(β.b * (γ.a - X * γ.b)) + (A : Int) * m0 * γ.b := by
    simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj]; rw [hbe]; grind
  have hprod : (A : Int) ∣ β.b * (γ.a - X * γ.b) := by
    rcases hdiv_e with ⟨w, hw⟩
    refine ⟨-w + m0 * γ.b, ?_⟩
    rw [hw] at hee; grind
  rcases hcancel (γ.a - X * γ.b) hprod with ⟨w, hw⟩
  exact ⟨w, hw⟩

/-- `A²` and `A³` both divide `N(β) = ±29 A³`. -/
private theorem normβ_div (A : Nat) (β : Z58)
    (hβnorm : Zs.norm β = 29 * (A : Int) ^ 3 ∨ Zs.norm β = -(29 * (A : Int) ^ 3)) :
    ((A : Int) * (A : Int)) ∣ Zs.norm β ∧
      ((A : Int) * ((A : Int) * (A : Int))) ∣ Zs.norm β := by
  constructor
  · rcases hβnorm with h | h
    · refine ⟨29 * (A : Int), ?_⟩; rw [h]; grind
    · refine ⟨-29 * (A : Int), ?_⟩; rw [h]; grind
  · rcases hβnorm with h | h
    · refine ⟨29, ?_⟩; rw [h]; grind
    · refine ⟨-29, ?_⟩; rw [h]; grind

/-- **Extraction lemma**: if `β ∈ I(A, X)`, `N(β) = ±29 A³` and the coordinates of
    `β` are coprime, then `4 β = π³ √58 u` for some `π ∈ Z[√58]` and unit
    `u` (`N(u) = ±1`). -/
theorem extract29 (A : Nat) (hA : 0 < A) (X : Int) (hI : (A : Int) ∣ (X * X - 58))
    (β : Z58) (hβin : InIdeal 58 A X β)
    (hβnorm : Zs.norm β = 29 * (A : Int) ^ 3 ∨ Zs.norm β = -(29 * (A : Int) ^ 3))
    (hcop : ∃ u v : Int, u * β.b + v * β.a = 1) :
    ∃ (u π : Z58), (Zs.norm u = 1 ∨ Zs.norm u = -1) ∧
      Zs.scale 4 β = π ^ 3 * sqrt58 * u := by
  have hA_ne0 : (A : Int) ≠ 0 := by omega
  have hdvd_cancel : ∀ k : Int, (A : Int) ∣ β.b * k → (A : Int) ∣ k := by
    intro k hk
    rcases hcop with ⟨u0, v0, huv⟩
    rcases hβin with ⟨m, hm⟩
    have hpa : β.a = X * β.b + (A : Int) * m := by omega
    rcases hk with ⟨t, ht⟩
    refine ⟨(u0 + v0 * X) * t + v0 * m * k, ?_⟩
    grind
  rcases inIdeal_gen58 A hA X hI with ⟨π, hπabs, hdiv⟩ | ⟨π, hπabs, hdiv⟩
  · -- Case 1: `|N π| = A`
    exfalso
    have hπsign : Zs.norm π = (A : Int) ∨ Zs.norm π = -(A : Int) := by
      rcases Int.natAbs_eq (Zs.norm π) with h | h
      · left; rw [h, hπabs]
      · right; rw [h, hπabs]
    rcases hdiv β hβin with ⟨β1, hβ1⟩
    have hβ1in : InIdeal 58 A X β1 :=
      inIdeal_of_scaled_factor (A := A) (X := X) (m := 1) (d := (A : Int)) (ρ := π) (γ := β1)
        (β := β) (by omega) (by decide) hβin
        (by rw [Zs.scale_one]; exact hβ1)
        (by rcases hπsign with h | h
            · left; simpa using h
            · right; simpa using h)
        (normβ_div A β hβnorm).1 hdvd_cancel
    rcases hdiv β1 hβ1in with ⟨β2, hβ2⟩
    have hπsqnorm : Zs.norm (π * π) = (A : Int) * (A : Int) := by
      rw [Zs.norm_mul]
      rcases hπsign with h | h <;> rw [h] <;> grind
    have hβ2in : InIdeal 58 A X β2 :=
      inIdeal_of_scaled_factor (A := A) (X := X) (m := 1) (d := (A : Int) * (A : Int))
        (ρ := π * π) (γ := β2) (β := β) (by
          have h := Nat.mul_pos hA hA
          have h' : ((A * A : Nat) : Int) = (A : Int) * (A : Int) := by push_cast; rfl
          rw [← h']; exact_mod_cast h)
        (by decide) hβin
        (by rw [Zs.scale_one, hβ1, hβ2]; zring)
        (by left; rw [hπsqnorm, Int.one_mul])
        (normβ_div A β hβnorm).2 hdvd_cancel
    rcases hdiv β2 hβ2in with ⟨β3, hβ3⟩
    have hβeq : β = π * (π * (π * β3)) := by rw [hβ1, hβ2, hβ3]
    have hnorm3 : Zs.norm β3 = 29 ∨ Zs.norm β3 = -29 := by
      have h1 := congrArg Zs.norm hβeq
      rw [Zs.norm_mul, Zs.norm_mul, Zs.norm_mul] at h1
      have hA3ne0 : (A : Int) * (A : Int) * (A : Int) ≠ 0 := by
        exact Int.mul_ne_zero (Int.mul_ne_zero hA_ne0 hA_ne0) hA_ne0
      rcases hβnorm with hbn | hbn <;> rw [hbn] at h1
      · rcases hπsign with hp | hn
        · rw [hp] at h1
          left
          refine Int.eq_of_mul_eq_mul_left hA3ne0 ?_
          grind
        · rw [hn] at h1
          right
          refine Int.eq_of_mul_eq_mul_left hA3ne0 ?_
          grind
      · rcases hπsign with hp | hn
        · rw [hp] at h1
          right
          refine Int.eq_of_mul_eq_mul_left hA3ne0 ?_
          grind
        · rw [hn] at h1
          left
          refine Int.eq_of_mul_eq_mul_left hA3ne0 ?_
          grind
    rcases hnorm3 with h3 | h3
    · exact (norm_ne_pm_29 β3).1 h3
    · exact (norm_ne_pm_29 β3).2 h3
  · -- Case 2: `|N π| = 2A`
    have hπsign : Zs.norm π = 2 * (A : Int) ∨ Zs.norm π = -(2 * (A : Int)) := by
      rcases Int.natAbs_eq (Zs.norm π) with h | h
      · left; rw [h, hπabs]; omega
      · right; rw [h, hπabs]; omega
    rcases hdiv β hβin with ⟨β1, hβ1⟩
    have hβ1in : InIdeal 58 A X β1 :=
      inIdeal_of_scaled_factor (A := A) (X := X) (m := 2) (d := (A : Int)) (ρ := π) (γ := β1)
        (β := β) (by omega) (by decide) hβin hβ1
        (by rcases hπsign with h | h
            · left; simpa using h
            · right; simpa using h)
        (normβ_div A β hβnorm).1 hdvd_cancel
    rcases hdiv β1 hβ1in with ⟨β2, hβ2⟩
    have hπsqnorm : Zs.norm (π * π) = 4 * ((A : Int) * (A : Int)) := by
      rw [Zs.norm_mul]
      rcases hπsign with h | h <;> rw [h] <;> grind
    have h4β : Zs.scale 4 β = (π * π) * β2 := by
      calc Zs.scale 4 β = Zs.scale 2 (Zs.scale 2 β) := by rw [Zs.scale_scale]; congr 1
        _ = Zs.scale 2 (π * β1) := by rw [hβ1]
        _ = π * Zs.scale 2 β1 := by rw [Zs.scale_mul_right]
        _ = π * (π * β2) := by rw [hβ2]
        _ = (π * π) * β2 := by zring
    have hβ2in : InIdeal 58 A X β2 :=
      inIdeal_of_scaled_factor (A := A) (X := X) (m := 4) (d := (A : Int) * (A : Int))
        (ρ := π * π) (γ := β2) (β := β) (by
          have h := Nat.mul_pos hA hA
          have h' : ((A * A : Nat) : Int) = (A : Int) * (A : Int) := by push_cast; rfl
          rw [← h']; exact_mod_cast h)
        (by decide) hβin h4β
        (by left; exact hπsqnorm)
        (normβ_div A β hβnorm).2 hdvd_cancel
    rcases hdiv β2 hβ2in with ⟨β3, hβ3⟩
    have h8β : Zs.scale 8 β = π ^ 3 * β3 := by
      calc Zs.scale 8 β = Zs.scale 2 (Zs.scale 4 β) := by rw [Zs.scale_scale]; congr 1
        _ = Zs.scale 2 ((π * π) * β2) := by rw [h4β]
        _ = (π * π) * Zs.scale 2 β2 := by rw [Zs.scale_mul_right]
        _ = (π * π) * (π * β3) := by rw [hβ3]
        _ = π ^ 3 * β3 := by rw [Zs.cube_eq]; zring
    have hfac8 : (8 : Int) * (A : Int) * (A : Int) * (A : Int) ≠ 0 := by
      exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (by decide) hA_ne0) hA_ne0) hA_ne0
    have hnorm3 : Zs.norm β3 = 232 ∨ Zs.norm β3 = -232 := by
      have h1 := congrArg Zs.norm h8β
      rw [Zs.norm_scale, Zs.norm_mul, Zs.norm_cube] at h1
      rcases hβnorm with hbn | hbn <;> rw [hbn] at h1
      · rcases hπsign with hp | hn
        · rw [hp] at h1
          left
          refine Int.eq_of_mul_eq_mul_left hfac8 ?_
          grind
        · rw [hn] at h1
          right
          refine Int.eq_of_mul_eq_mul_left hfac8 ?_
          grind
      · rcases hπsign with hp | hn
        · rw [hp] at h1
          right
          refine Int.eq_of_mul_eq_mul_left hfac8 ?_
          grind
        · rw [hn] at h1
          left
          refine Int.eq_of_mul_eq_mul_left hfac8 ?_
          grind
    rcases split_232 β3 hnorm3 with ⟨β4, hβ3eq, hnorm4⟩
    rcases split_58 β4 hnorm4 with ⟨u, hβ4eq, hnormu⟩
    have h4β' : Zs.scale 4 β = π ^ 3 * β4 := by
      apply Zs.scale_cancel (by decide : (2 : Int) ≠ 0)
      calc Zs.scale 2 (Zs.scale 4 β) = Zs.scale 8 β := by rw [Zs.scale_scale]; congr 1
        _ = π ^ 3 * β3 := h8β
        _ = π ^ 3 * Zs.scale 2 β4 := by rw [hβ3eq]
        _ = Zs.scale 2 (π ^ 3 * β4) := by rw [Zs.scale_mul_right]
    refine ⟨u, π, hnormu, ?_⟩
    rw [h4β', hβ4eq]
    zring


/-! ## Part 5: Unit descent modulo cubes in `Z[√58]` -/

open QR.Zs

inductive UnitCoset where
  | one
  | eps
  | eps2
  deriving DecidableEq

/-- The three coset representatives `1, ε, ε²`. -/
def UnitCoset.toZ58 : UnitCoset → Z58
  | .one => 1
  | .eps => eps58
  | .eps2 => eps58 * eps58

private theorem unit_abs_eq {u : Z58} (hu : norm u = 1 ∨ norm u = -1) :
    u.a * u.a = 58 * (u.b * u.b) + 1 ∨ u.a * u.a = 58 * (u.b * u.b) - 1 := by
  unfold norm at hu
  rcases hu with h | h
  · left; omega
  · right; omega

private theorem unit_b_zero {u : Z58} (hu : norm u = 1 ∨ norm u = -1) (hb : u.b = 0) :
    u = 1 ∨ u = -1 := by
  have h := unit_abs_eq hu
  rw [hb] at h
  have hsq : u.a * u.a = 1 := by
    rcases h with h | h
    · simpa using h
    · have : 0 ≤ u.a * u.a := by
        have := Int.natAbs_mul_self (a := u.a); omega
      omega
  have ha1 : u.a.natAbs * u.a.natAbs = 1 := by
    have : ((u.a.natAbs * u.a.natAbs : Nat) : Int) = u.a * u.a := Int.natAbs_mul_self
    omega
  have ha : u.a.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right ha1
  have hcases : u.a = 1 ∨ u.a = -1 := by omega
  rcases hcases with h1 | h1
  · left; ext <;> simp only [OfNat.ofNat, Zs.one, h1, hb]
  · right; ext <;> simp only [Neg.neg, Zs.neg, OfNat.ofNat, Zs.one, h1, hb]; rfl

/-- Descent inequality for the fundamental unit `ε = 99 + 13√58`:
    `|13 u.a - 99 u.b| < u.b` for `u.a, u.b > 0` and `N(u) = ±1`. -/
private theorem unit_pos_descent {u : Z58} (hu : norm u = 1 ∨ norm u = -1)
    (ha : 0 < u.a) (hb : 0 < u.b) :
    ((u * epsInv58).b).natAbs < u.b.natAbs := by
  have hsq := unit_abs_eq hu
  have hb1 : 1 ≤ u.b * u.b := by
    have h : (1 : Int) ≤ u.b := by omega
    have hm := Int.mul_le_mul h h (by omega : (0 : Int) ≤ 1) (by omega : (0 : Int) ≤ u.b)
    omega
  have hsq' : 169 * (u.a * u.a) = 9802 * (u.b * u.b) + 169 ∨
      169 * (u.a * u.a) = 9802 * (u.b * u.b) - 169 := by
    rcases hsq with h | h
    · left; rw [h]; grind
    · right; rw [h]; grind
  have hlow : 98 * u.b < 13 * u.a := by
    by_cases hle : 98 * u.b < 13 * u.a
    · exact hle
    · exfalso
      have hle' : 13 * u.a ≤ 98 * u.b := by omega
      have hmul := Int.mul_le_mul hle' hle' (by omega : (0 : Int) ≤ 13 * u.a)
        (by omega : (0 : Int) ≤ 98 * u.b)
      have h1 : (13 * u.a) * (13 * u.a) = 169 * (u.a * u.a) := by grind
      have h2 : (98 * u.b) * (98 * u.b) = 9604 * (u.b * u.b) := by grind
      rw [h1, h2] at hmul
      rcases hsq' with hs | hs <;> omega
  have hhigh : 13 * u.a < 100 * u.b := by
    by_cases hle : 13 * u.a < 100 * u.b
    · exact hle
    · exfalso
      have hle' : 100 * u.b ≤ 13 * u.a := by omega
      have hmul := Int.mul_le_mul hle' hle' (by omega : (0 : Int) ≤ 100 * u.b)
        (by omega : (0 : Int) ≤ 13 * u.a)
      have h1 : (100 * u.b) * (100 * u.b) = 10000 * (u.b * u.b) := by grind
      have h2 : (13 * u.a) * (13 * u.a) = 169 * (u.a * u.a) := by grind
      rw [h1, h2] at hmul
      rcases hsq' with hs | hs <;> omega
  have hdb : (u * epsInv58).b = 13 * u.a - 99 * u.b := by
    simp only [HMul.hMul, Mul.mul, Zs.mul, epsInv58]; grind
  have hub : ((u.b.natAbs : Nat) : Int) = u.b := Int.natAbs_of_nonneg (by omega)
  rw [hdb]
  have hlt : (((13 * u.a - 99 * u.b).natAbs : Nat) : Int) < ((u.b.natAbs : Nat) : Int) := by
    rw [hub]
    rcases Int.natAbs_eq (13 * u.a - 99 * u.b) with hd | hd
    · rw [hd]; omega
    · rw [hd]; omega
  exact Int.ofNat_lt.mp hlt

private theorem unit_mod_cubes_aux : ∀ (B : Nat) (u : Z58), u.b.natAbs = B →
    (norm u = 1 ∨ norm u = -1) →
    ∃ (c : UnitCoset) (w : Z58), u = c.toZ58 * w ^ 3 := by
  intro B; induction B using Nat.strongRecOn with
  | ind B ih =>
    intro u hB hu
    by_cases hb0 : u.b = 0
    · rcases unit_b_zero hu hb0 with rfl | rfl
      · exact ⟨.one, 1, by simp only [UnitCoset.toZ58, cube_eq]; z58⟩
      · exact ⟨.one, -1, by simp only [UnitCoset.toZ58, cube_eq]; z58⟩
    · by_cases ha_neg : u.a < 0
      · have hneg_u : norm (-u) = 1 ∨ norm (-u) = -1 := by rwa [norm_neg]
        have hneg_b : (-u).b.natAbs = B := by
          have : (-u).b = -u.b := rfl
          rw [this, Int.natAbs_neg, hB]
        by_cases hb_pos : 0 < (-u).b
        · have hlt : ((-u) * epsInv58).b.natAbs < B := by
            rw [← hneg_b]; exact unit_pos_descent hneg_u (by show 0 < -u.a; omega) hb_pos
          have hn' : norm ((-u) * epsInv58) = 1 ∨ norm ((-u) * epsInv58) = -1 := by
            rw [norm_mul, norm_epsInv58]
            rcases hneg_u with h | h <;> rw [h] <;> decide
          rcases ih _ hlt ((-u) * epsInv58) rfl hn' with ⟨c, w, hw⟩
          have hu_eq : u = -(eps58 * ((-u) * epsInv58)) := by
            calc u = -(-u) := by z58
              _ = -((-u) * (epsInv58 * eps58)) := by rw [epsInv58_mul, mul_one]
              _ = -(eps58 * ((-u) * epsInv58)) := by z58
          rw [hu_eq, hw]
          cases c with
          | one => exact ⟨.eps, -w, by simp [UnitCoset.toZ58, neg_cube]; z58⟩
          | eps => exact ⟨.eps2, -w, by simp [UnitCoset.toZ58, neg_cube]; z58⟩
          | eps2 =>
            refine ⟨.one, -(eps58 * w), ?_⟩
            simp only [UnitCoset.toZ58, cube_eq]; z58
        · have hb_neg : 0 < u.b := by show 0 < u.b; have : (-u).b = -u.b := rfl; omega
          have hconj_u : norm (conj (-u)) = 1 ∨ norm (conj (-u)) = -1 := by rwa [norm_conj]
          have hcb_eq : (conj (-u)).b = u.b := by
            change -(-u.b) = u.b; omega
          have hlt : (conj (-u) * epsInv58).b.natAbs < B := by
            have hcb : (conj (-u)).b.natAbs = B := by rw [hcb_eq, hB]
            rw [← hcb]
            exact unit_pos_descent hconj_u (by show 0 < -u.a; omega) (by rw [hcb_eq]; exact hb_neg)
          have hn' : norm (conj (-u) * epsInv58) = 1 ∨ norm (conj (-u) * epsInv58) = -1 := by
            rw [norm_mul, norm_epsInv58]
            rcases hconj_u with h | h <;> rw [h] <;> decide
          rcases ih _ hlt (conj (-u) * epsInv58) rfl hn' with ⟨c, w, hw⟩
          have hcu : conj (-u) = eps58 * (c.toZ58 * w ^ 3) := by
            calc conj (-u) = conj (-u) * (epsInv58 * eps58) := by rw [epsInv58_mul, mul_one]
              _ = eps58 * (conj (-u) * epsInv58) := by z58
              _ = eps58 * (c.toZ58 * w ^ 3) := by rw [hw]
          have hu_eq : u = -(conj (eps58 * (c.toZ58 * w ^ 3))) := by
            have h1 := congrArg conj hcu
            rw [conj_conj] at h1
            calc u = -(-u) := by z58
              _ = -(conj (eps58 * (c.toZ58 * w ^ 3))) := by rw [h1]
          rw [hu_eq]
          cases c with
          | one =>
            refine ⟨.eps2, epsInv58 * conj w, ?_⟩
            simp only [UnitCoset.toZ58, cube_eq, conj_mul, conj_eps58]
            z58
          | eps =>
            refine ⟨.eps, -(epsInv58 * conj w), ?_⟩
            simp only [UnitCoset.toZ58, cube_eq, conj_mul, conj_eps58]
            z58
          | eps2 =>
            refine ⟨.one, epsInv58 * conj w, ?_⟩
            simp only [UnitCoset.toZ58, cube_eq, conj_mul, conj_eps58]
            z58
      · have ha_pos : 0 < u.a := by
          have hsq := unit_abs_eq hu
          have hb1 : 1 ≤ u.b * u.b := by
            have : 1 ≤ u.b.natAbs := by omega
            have h1 := Nat.mul_le_mul this this
            have h2 : ((u.b.natAbs * u.b.natAbs : Nat) : Int) = u.b * u.b := Int.natAbs_mul_self
            omega
          by_cases h0 : u.a = 0
          · rw [h0] at hsq; rcases hsq with hs | hs <;> omega
          · omega
        by_cases hb_pos : 0 < u.b
        · have hlt : (u * epsInv58).b.natAbs < B := by
            rw [← hB]; exact unit_pos_descent hu ha_pos hb_pos
          have hn' : norm (u * epsInv58) = 1 ∨ norm (u * epsInv58) = -1 := by
            rw [norm_mul, norm_epsInv58]
            rcases hu with h | h <;> rw [h] <;> decide
          rcases ih _ hlt (u * epsInv58) rfl hn' with ⟨c, w, hw⟩
          have hu_eq : u = eps58 * (u * epsInv58) := by
            calc u = u * (epsInv58 * eps58) := by rw [epsInv58_mul, mul_one]
              _ = eps58 * (u * epsInv58) := by z58
          rw [hu_eq, hw]
          cases c with
          | one => exact ⟨.eps, w, by simp [UnitCoset.toZ58]; z58⟩
          | eps => exact ⟨.eps2, w, by simp [UnitCoset.toZ58]; z58⟩
          | eps2 =>
            refine ⟨.one, eps58 * w, ?_⟩
            simp only [UnitCoset.toZ58, cube_eq]; z58
        · have hb_neg : 0 < (conj u).b := by show 0 < -u.b; omega
          have hconj_u : norm (conj u) = 1 ∨ norm (conj u) = -1 := by rwa [norm_conj]
          have hcb : (conj u).b.natAbs = B := by
            show (-u.b).natAbs = B; rw [Int.natAbs_neg, hB]
          have hlt : (conj u * epsInv58).b.natAbs < B := by
            rw [← hcb]; exact unit_pos_descent hconj_u ha_pos hb_neg
          have hn' : norm (conj u * epsInv58) = 1 ∨ norm (conj u * epsInv58) = -1 := by
            rw [norm_mul, norm_epsInv58]
            rcases hconj_u with h | h <;> rw [h] <;> decide
          rcases ih _ hlt (conj u * epsInv58) rfl hn' with ⟨c, w, hw⟩
          have hcu : conj u = eps58 * (c.toZ58 * w ^ 3) := by
            calc conj u = conj u * (epsInv58 * eps58) := by rw [epsInv58_mul, mul_one]
              _ = eps58 * (conj u * epsInv58) := by z58
              _ = eps58 * (c.toZ58 * w ^ 3) := by rw [hw]
          have hu_eq : u = conj (eps58 * (c.toZ58 * w ^ 3)) := by
            have h1 := congrArg conj hcu; rw [conj_conj] at h1; exact h1
          rw [hu_eq]
          cases c with
          | one =>
            refine ⟨.eps2, -(epsInv58 * conj w), ?_⟩
            simp only [UnitCoset.toZ58, cube_eq, conj_mul, conj_eps58]
            z58
          | eps =>
            refine ⟨.eps, epsInv58 * conj w, ?_⟩
            simp only [UnitCoset.toZ58, cube_eq, conj_mul, conj_eps58]
            z58
          | eps2 =>
            refine ⟨.one, -(epsInv58 * conj w), ?_⟩
            simp only [UnitCoset.toZ58, cube_eq, conj_mul, conj_eps58]
            z58

/-- Every unit of `Z[√58]` is a cube times one of `1, ε, ε²`. -/
theorem unit_mod_cubes58 (u : Z58) (hu : norm u = 1 ∨ norm u = -1) :
    ∃ (c : UnitCoset) (w : Z58), u = c.toZ58 * w ^ 3 :=
  unit_mod_cubes_aux u.b.natAbs u rfl hu


/-! ## Part 6: The mod-9 obstruction, peeling and the branch-killing lemma -/

/-! ### The direct-form coefficient `V` modulo 9 -/

/-- The `√58`-coefficient of `K · (x + y√58)³` for `K = C + E√58`. -/
private def V58 (C E x y : Int) : Int :=
  E * (x * x * x + 174 * (x * (y * y))) + C * (3 * ((x * x) * y) + 58 * (y * y * y))

private theorem v58_dep (C E x y : Int) :
    V58 C E x y % 9 = V58 (C % 9) (E % 9) (x % 9) (y % 9) % 9 := by
  unfold V58
  simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]

/-- The ten residue classes `(C mod 9, E mod 9)` arising from `√58 · c · δ_s`. -/
private def Good58 (C E : Int) : Prop :=
  (C % 9 = 4 ∧ E % 9 = 2) ∨ (C % 9 = 4 ∧ E % 9 = 7) ∨ (C % 9 = 5 ∧ E % 9 = 7) ∨
  (C % 9 = 2 ∧ E % 9 = 1) ∨ (C % 9 = 2 ∧ E % 9 = 8) ∨ (C % 9 = 7 ∧ E % 9 = 8) ∨
  (C % 9 = 2 ∧ E % 9 = 6) ∨ (C % 9 = 6 ∧ E % 9 = 1) ∨ (C % 9 = 6 ∧ E % 9 = 8) ∨
  (C % 9 = 7 ∧ E % 9 = 6)

private theorem v58_class_ok (c e : Int)
    (h : (c = 4 ∧ e = 2) ∨ (c = 4 ∧ e = 7) ∨ (c = 5 ∧ e = 7) ∨
      (c = 2 ∧ e = 1) ∨ (c = 2 ∧ e = 8) ∨ (c = 7 ∧ e = 8) ∨
      (c = 2 ∧ e = 6) ∨ (c = 6 ∧ e = 1) ∨ (c = 6 ∧ e = 8) ∨ (c = 7 ∧ e = 6)) :
    ∀ u v : Fin 9, V58 c e (u.val : Int) (v.val : Int) % 9 ≠ 4 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Every direct-form coefficient in the ten classes avoids `4` modulo `9`. -/
private theorem v58_not_four (C E x y : Int) (h : Good58 C E) :
    V58 C E x y % 9 ≠ 4 := by
  unfold Good58 at h
  rw [v58_dep]
  have hx0 : 0 ≤ x % 9 := Int.emod_nonneg x (by decide)
  have hx1 : x % 9 < 9 := Int.emod_lt_of_pos x (by decide)
  have hy0 : 0 ≤ y % 9 := Int.emod_nonneg y (by decide)
  have hy1 : y % 9 < 9 := Int.emod_lt_of_pos y (by decide)
  let u : Fin 9 := ⟨(x % 9).toNat, by omega⟩
  let v : Fin 9 := ⟨(y % 9).toNat, by omega⟩
  have hu : (u.val : Int) = x % 9 := by simp [u]; omega
  have hv : (v.val : Int) = y % 9 := by simp [v]; omega
  have h' := v58_class_ok (C % 9) (E % 9) h u v
  rw [hu, hv] at h'
  exact h'

/-- The `b`-coordinate of `K · γ³` is `V58 K.a K.b γ.a γ.b`. -/
private theorem b_coord_mul_cube (K γ : Z58) :
    (K * γ ^ 3).b = V58 K.a K.b γ.a γ.b := by
  rw [Zs.cube_eq]
  simp only [HMul.hMul, Mul.mul, Zs.mul, V58]
  grind

/-! ### Roots of `X² ≡ 58 (mod s²)` -/

private theorem root_sq_mod {n x : Int} (h : (x * x - 58) % n = 0) :
    ((x % n) * (x % n) - 58) % n = 0 := by
  have hx2 : (x * x) % n = (x % n * (x % n)) % n := Int.mul_emod x x n
  have h1 : (x * x - 58) % n = ((x % n) * (x % n) - 58) % n := by
    calc (x * x - 58) % n = ((x * x) % n - 58 % n) % n := Int.sub_emod (x * x) 58 n
      _ = (((x % n) * (x % n)) % n - 58 % n) % n := by rw [hx2]
      _ = ((x % n) * (x % n) - 58) % n := (Int.sub_emod ((x % n) * (x % n)) 58 n).symm
  rwa [h1] at h

private theorem roots9_check : ∀ r : Fin 9, (((r.val : Int) * r.val - 58) % 9 = 0) →
    r.val = 2 ∨ r.val = 7 := by decide

set_option maxRecDepth 10000 in
private theorem roots81_check : ∀ r : Fin 81, (((r.val : Int) * r.val - 58) % 81 = 0) →
    r.val = 25 ∨ r.val = 56 := by decide

set_option maxRecDepth 10000 in
private theorem roots361_check : ∀ r : Fin 361, (((r.val : Int) * r.val - 58) % 361 = 0) →
    r.val = 151 ∨ r.val = 210 := by decide

set_option maxRecDepth 10000 in
private theorem roots441_check : ∀ r : Fin 441, (((r.val : Int) * r.val - 58) % 441 = 0) →
    r.val = 52 ∨ r.val = 340 ∨ r.val = 101 ∨ r.val = 389 := by decide

private theorem root_mod9 {x : Int} (h : (x * x - 58) % 9 = 0) :
    x % 9 = 2 ∨ x % 9 = 7 := by
  have hrs := root_sq_mod (n := 9) h
  have hx0 : 0 ≤ x % 9 := Int.emod_nonneg x (by decide)
  have hx1 : x % 9 < 9 := Int.emod_lt_of_pos x (by decide)
  let u : Fin 9 := ⟨(x % 9).toNat, by omega⟩
  have hu : (u.val : Int) = x % 9 := by simp [u]; omega
  have hc := roots9_check u (by rw [hu]; exact hrs)
  have hc' : (u.val : Int) = 2 ∨ (u.val : Int) = 7 := by
    rcases hc with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  rw [hu] at hc'
  exact hc'

private theorem root_mod81 {x : Int} (h : (x * x - 58) % 81 = 0) :
    x % 81 = 25 ∨ x % 81 = 56 := by
  have hrs := root_sq_mod (n := 81) h
  have hx0 : 0 ≤ x % 81 := Int.emod_nonneg x (by decide)
  have hx1 : x % 81 < 81 := Int.emod_lt_of_pos x (by decide)
  let u : Fin 81 := ⟨(x % 81).toNat, by omega⟩
  have hu : (u.val : Int) = x % 81 := by simp [u]; omega
  have hc := roots81_check u (by rw [hu]; exact hrs)
  have hc' : (u.val : Int) = 25 ∨ (u.val : Int) = 56 := by
    rcases hc with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  rw [hu] at hc'
  exact hc'

private theorem root_mod361 {x : Int} (h : (x * x - 58) % 361 = 0) :
    x % 361 = 151 ∨ x % 361 = 210 := by
  have hrs := root_sq_mod (n := 361) h
  have hx0 : 0 ≤ x % 361 := Int.emod_nonneg x (by decide)
  have hx1 : x % 361 < 361 := Int.emod_lt_of_pos x (by decide)
  let u : Fin 361 := ⟨(x % 361).toNat, by omega⟩
  have hu : (u.val : Int) = x % 361 := by simp [u]; omega
  have hc := roots361_check u (by rw [hu]; exact hrs)
  have hc' : (u.val : Int) = 151 ∨ (u.val : Int) = 210 := by
    rcases hc with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  rw [hu] at hc'
  exact hc'

private theorem root_mod441 {x : Int} (h : (x * x - 58) % 441 = 0) :
    x % 441 = 52 ∨ x % 441 = 340 ∨ x % 441 = 101 ∨ x % 441 = 389 := by
  have hrs := root_sq_mod (n := 441) h
  have hx0 : 0 ≤ x % 441 := Int.emod_nonneg x (by decide)
  have hx1 : x % 441 < 441 := Int.emod_lt_of_pos x (by decide)
  let u : Fin 441 := ⟨(x % 441).toNat, by omega⟩
  have hu : (u.val : Int) = x % 441 := by simp [u]; omega
  have hc := roots441_check u (by rw [hu]; exact hrs)
  have hc' : (u.val : Int) = 52 ∨ (u.val : Int) = 340 ∨ (u.val : Int) = 101 ∨
      (u.val : Int) = 389 := by
    rcases hc with h | h | h | h
    · left; rw [h]; rfl
    · right; left; rw [h]; rfl
    · right; right; left; rw [h]; rfl
    · right; right; right; rw [h]; rfl
  rw [hu] at hc'
  exact hc'

/-! ### Positivity of `a` -/

private theorem a_pos_of_eq {a c t : Int} (hc : 3 ≤ c)
    (h : 29 ^ 3 * t ^ 2 = a ^ 3 * c + 2) : 0 < a := by
  have ht2 : 0 ≤ t * t := by have := Int.natAbs_mul_self (a := t); omega
  have htp : t ^ 2 = t * t := by simp [Int.pow_succ, Int.pow_zero]
  have h29 : (29 : Int) ^ 3 = 24389 := by decide
  have hnn : 0 ≤ 24389 * (t * t) := Int.mul_nonneg (by decide) ht2
  rw [htp, h29] at h
  by_cases ha0 : a = 0
  · exfalso
    have h0 : a ^ 3 = 0 := by rw [ha0]; decide
    rw [h0] at h
    have htt : t * t = 0 ∨ 1 ≤ t * t := by omega
    rcases htt with hz | hz <;> omega
  · by_cases ha_neg : a < 0
    · exfalso
      have ha3 : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
      have hsq : 0 < a * a := by
        have h1 : (1 : Int) ≤ -a := by omega
        have hm := Int.mul_le_mul h1 h1 (by omega : (0 : Int) ≤ 1) (by omega : (0 : Int) ≤ -a)
        have h2 : a * a = (-a) * (-a) := by grind
        omega
      have h3 : a * a * a < 0 := by
        have h4 : a * a * a = (a * a) * a := by grind
        rw [h4]; exact Int.mul_neg_of_pos_of_neg hsq (by omega)
      have hneg : a ^ 3 ≤ -1 := by rw [ha3]; omega
      have hc0 : 0 ≤ c := by omega
      have hm := Int.mul_le_mul_of_nonneg_right hneg hc0
      -- a³ * c ≤ (-1) * c
      have hle : a ^ 3 * c + 2 ≤ 0 := by
        have h5 : a ^ 3 * c ≤ -1 * c := hm
        have h6 : -1 * c = -c := by grind
        omega
      omega
    · omega

/-! ### Peeling one split-prime factor `δ` from `β = X + √58` -/

private theorem peel_generic (a : Nat) (X : Int) (s2 : Int) (hs2 : 0 < s2)
    (hXeq : X * X - 58 = 29 * s2 * (a : Int) ^ 3)
    (δ : Z58) (hδnorm : Zs.norm δ = s2 ∨ Zs.norm δ = -s2)
    (hq1 : s2 ∣ (δ.a * X - 58 * δ.b))
    (hq2 : s2 ∣ (δ.a - δ.b * X)) :
    ∃ β' : Z58, (⟨X, 1⟩ : Z58) = δ * β' ∧ InIdeal 58 a X β' ∧
      (Zs.norm β' = 29 * (a : Int) ^ 3 ∨ Zs.norm β' = -(29 * (a : Int) ^ 3)) ∧
      (∃ u v : Int, u * β'.b + v * β'.a = 1) := by
  have hNne : Zs.norm δ ≠ 0 := by rcases hδnorm with h | h <;> rw [h] <;> omega
  have hNdef : Zs.norm δ = δ.a * δ.a - 58 * (δ.b * δ.b) := rfl
  rcases hq1 with ⟨q1, hq1eq⟩
  rcases hq2 with ⟨q2, hq2eq⟩
  have hmain : ∃ p1 p2 : Int, Zs.norm δ * p1 = δ.a * X - 58 * δ.b ∧
      Zs.norm δ * p2 = δ.a - δ.b * X := by
    rcases hδnorm with hN | hN
    · exact ⟨q1, q2, by rw [hN, hq1eq], by rw [hN, hq2eq]⟩
    · refine ⟨-q1, -q2, ?_, ?_⟩
      · rw [hN]; rw [hq1eq]; grind
      · rw [hN]; rw [hq2eq]; grind
  rcases hmain with ⟨p1, p2, hp1, hp2⟩
  have hβeq : (⟨X, 1⟩ : Z58) = δ * (⟨p1, p2⟩ : Z58) := by
    ext
    · apply Int.eq_of_mul_eq_mul_left hNne
      simp only [QR.Zs.mul, HMul.hMul, Mul.mul]
      have h1 : Zs.norm δ * X = Zs.norm δ * (δ.a * p1 + 58 * δ.b * p2) := by
        have h2 : Zs.norm δ * (δ.a * p1 + 58 * δ.b * p2)
            = δ.a * (Zs.norm δ * p1) + 58 * δ.b * (Zs.norm δ * p2) := by grind
        rw [h2, hp1, hp2, hNdef]; grind
      exact h1
    · apply Int.eq_of_mul_eq_mul_left hNne
      simp only [QR.Zs.mul, HMul.hMul, Mul.mul]
      have h1 : Zs.norm δ * 1 = Zs.norm δ * (δ.a * p2 + δ.b * p1) := by
        have h2 : Zs.norm δ * (δ.a * p2 + δ.b * p1)
            = δ.a * (Zs.norm δ * p2) + δ.b * (Zs.norm δ * p1) := by grind
        rw [h2, hp1, hp2, hNdef]; grind
      exact h1
  have hqdiff : Zs.norm δ * (p1 - X * p2) = δ.b * (X * X - 58) := by
    have h1 : Zs.norm δ * (p1 - X * p2) = Zs.norm δ * p1 - X * (Zs.norm δ * p2) := by grind
    rw [h1, hp1, hp2]; grind
  have hI : InIdeal 58 a X (⟨p1, p2⟩ : Z58) := by
    change (a : Int) ∣ (p1 - X * p2)
    rcases hδnorm with hN | hN
    · have hq' : s2 * (p1 - X * p2) = δ.b * (X * X - 58) := by
        have h := hqdiff; rw [hN] at h; exact h
      have hd : p1 - X * p2 = 29 * δ.b * (a : Int) ^ 3 := by
        have h2 : s2 * (p1 - X * p2) = s2 * (29 * δ.b * (a : Int) ^ 3) := by
          rw [hq', hXeq]; grind
        exact Int.eq_of_mul_eq_mul_left (by omega : s2 ≠ 0) h2
      refine ⟨29 * δ.b * (a : Int) * (a : Int), ?_⟩
      rw [hd]; grind
    · have hq' : s2 * (p1 - X * p2) = -(δ.b * (X * X - 58)) := by
        have h := hqdiff; rw [hN] at h; grind
      have hd : p1 - X * p2 = -(29 * δ.b * (a : Int) ^ 3) := by
        have h2 : s2 * (p1 - X * p2) = s2 * (-(29 * δ.b * (a : Int) ^ 3)) := by
          rw [hq', hXeq]; grind
        exact Int.eq_of_mul_eq_mul_left (by omega : s2 ≠ 0) h2
      refine ⟨-(29 * δ.b * (a : Int) * (a : Int)), ?_⟩
      rw [hd]; grind
  have hβnorm : Zs.norm (⟨p1, p2⟩ : Z58) = 29 * (a : Int) ^ 3 ∨
      Zs.norm (⟨p1, p2⟩ : Z58) = -(29 * (a : Int) ^ 3) := by
    have hβnorm0 : Zs.norm (⟨X, 1⟩ : Z58) = X * X - 58 := by unfold Zs.norm; grind
    have hn := congrArg Zs.norm hβeq
    rw [hβnorm0, hXeq, Zs.norm_mul] at hn
    rcases hδnorm with hN | hN
    · left
      rw [hN] at hn
      have h2 : s2 * (29 * (a : Int) ^ 3) = s2 * Zs.norm (⟨p1, p2⟩ : Z58) := by grind
      exact (Int.eq_of_mul_eq_mul_left (by omega : s2 ≠ 0) h2).symm
    · right
      rw [hN] at hn
      have h2 : s2 * (29 * (a : Int) ^ 3) = s2 * (-(Zs.norm (⟨p1, p2⟩ : Z58))) := by grind
      have h3 := Int.eq_of_mul_eq_mul_left (by omega : s2 ≠ 0) h2
      omega
  have hcop : ∃ u v : Int, u * (⟨p1, p2⟩ : Z58).b + v * (⟨p1, p2⟩ : Z58).a = 1 := by
    refine ⟨δ.a, δ.b, ?_⟩
    have hb := congrArg Zs.b hβeq
    simp only [QR.Zs.mul, HMul.hMul, Mul.mul] at hb
    change δ.a * p2 + δ.b * p1 = 1
    exact hb.symm
  exact ⟨(⟨p1, p2⟩ : Z58), hβeq, hI, hβnorm, hcop⟩

/-! ### One branch killed: from one peeled root to the mod-9 contradiction -/

private theorem kill_branch (a : Nat) (ha : 0 < a) (X : Int) (δ β' : Z58)
    (hI : (a : Int) ∣ (X * X - 58))
    (hβeq : (⟨X, 1⟩ : Z58) = δ * β')
    (hβ'in : InIdeal 58 a X β')
    (hβ'norm : Zs.norm β' = 29 * (a : Int) ^ 3 ∨ Zs.norm β' = -(29 * (a : Int) ^ 3))
    (hcop : ∃ u v : Int, u * β'.b + v * β'.a = 1)
    (hgood : ∀ c : UnitCoset,
      Good58 (sqrt58 * c.toZ58 * δ).a (sqrt58 * c.toZ58 * δ).b) : False := by
  rcases extract29 a ha X hI β' hβ'in hβ'norm hcop with ⟨u, π, hnormu, h4⟩
  rcases unit_mod_cubes58 u hnormu with ⟨c, w, hu⟩
  have hK : Zs.scale 4 (⟨X, 1⟩ : Z58) = (sqrt58 * c.toZ58 * δ) * (π * w) ^ 3 := by
    calc Zs.scale 4 (⟨X, 1⟩ : Z58) = Zs.scale 4 (δ * β') := by rw [hβeq]
      _ = δ * Zs.scale 4 β' := by rw [Zs.scale_mul_right]
      _ = δ * (π ^ 3 * sqrt58 * u) := by rw [h4]
      _ = (sqrt58 * c.toZ58 * δ) * (π * w) ^ 3 := by rw [hu, Zs.mul_cube]; z58
  have hb := congrArg Zs.b hK
  have hb4 : (Zs.scale 4 (⟨X, 1⟩ : Z58)).b = 4 := by
    simp only [QR.Zs.scale]; decide
  rw [hb4, b_coord_mul_cube] at hb
  exact (v58_not_four _ _ _ _ (hgood c)) (by rw [← hb]; decide)


/-! ## Part 7: The four endpoint branches and Entry 060 -/

/-- Common setup for a branch `29³ t² = a³ c + 2` with `c = s²`:
    `a > 0`, `X = 841 t` satisfies `X² - 58 = 29 c a³`, `a ∣ X² - 58`, and
    `c ∣ X² - 58`. -/
private theorem branch_setup {a t c : Int} (hc : 3 ≤ c)
    (h : 29 ^ 3 * t ^ 2 = a ^ 3 * c + 2) :
    0 < a ∧ (841 * t) * (841 * t) - 58 = 29 * c * a ^ 3 ∧
      (a : Int) ∣ ((841 * t) * (841 * t) - 58) ∧
      ((841 * t) * (841 * t) - 58) % c = 0 := by
  have ha := a_pos_of_eq hc h
  have htp : t ^ 2 = t * t := by simp [Int.pow_succ, Int.pow_zero]
  have h1 : 24389 * (t * t) = a ^ 3 * c + 2 := by
    have h29 : (29 : Int) ^ 3 = 24389 := by decide
    rw [htp, h29] at h; exact h
  have hXeq : (841 * t) * (841 * t) - 58 = 29 * c * a ^ 3 := by
    have h2 : (841 * t) * (841 * t) = 841 * 841 * (t * t) := by grind
    have h841 : (841 : Int) * 841 = 707281 := by decide
    have h3 : 707281 * (t * t) = 29 * (a ^ 3 * c + 2) := by
      have h4 : (29 : Int) * 24389 = 707281 := by decide
      rw [← h4, ← h1]; grind
    rw [h2, h841, h3]; grind
  refine ⟨ha, hXeq, ?_, ?_⟩
  · refine ⟨29 * c * (a * a), ?_⟩
    rw [hXeq]; grind
  · have : (841 * t) * (841 * t) - 58 = c * (29 * a ^ 3) := by rw [hXeq]; grind
    rw [this]; exact Int.mul_emod_right c _

/-- **Entry 060, branch `(b, s) = (29, 3)`**: `29³ t² = a³ · 3² + 2` has no integer solutions. -/
theorem b29_s3_no_solution (a t : Int) : 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 3 ^ 2 + 2 := by
  intro h
  have h' : 29 ^ 3 * t ^ 2 = a ^ 3 * 9 + 2 := by
    rw [h, show (3 : Int) ^ 2 = 9 by decide]
  rcases branch_setup (c := 9) (by decide) h' with ⟨ha, hXeq, hI, hmod⟩
  let A : Nat := a.natAbs
  have hAint : (A : Int) = a := by dsimp [A]; exact Int.natAbs_of_nonneg (by omega)
  have haA : 0 < A := by dsimp [A]; exact Int.natAbs_pos.mpr (by omega)
  have hXeqA : (841 * t) * (841 * t) - 58 = 29 * 9 * (A : Int) ^ 3 := by rw [hAint]; exact hXeq
  have hIA : (A : Int) ∣ ((841 * t) * (841 * t) - 58) := by rw [hAint]; exact hI
  rcases root_mod9 hmod with hX2 | hX7
  · -- X ≡ 2 (mod 9): δ = 7 - √58
    have hq1 : (9 : Int) ∣ ((⟨7, -1⟩ : Z58).a * (841 * t) - 58 * (⟨7, -1⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (7 * (841 * t) - 58 * (-1)) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX2]; decide
    have hq2 : (9 : Int) ∣ ((⟨7, -1⟩ : Z58).a - (⟨7, -1⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (7 - (-1) * (841 * t)) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX2]; decide
    have hδnorm : Zs.norm (⟨7, -1⟩ : Z58) = 9 ∨ Zs.norm (⟨7, -1⟩ : Z58) = -9 := by decide
    rcases peel_generic A (841 * t) 9 (by decide) hXeqA (⟨7, -1⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨7, -1⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)
  · -- X ≡ 7 (mod 9): δ = 7 + √58
    have hq1 : (9 : Int) ∣ ((⟨7, 1⟩ : Z58).a * (841 * t) - 58 * (⟨7, 1⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (7 * (841 * t) - 58 * 1) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX7]; decide
    have hq2 : (9 : Int) ∣ ((⟨7, 1⟩ : Z58).a - (⟨7, 1⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (7 - 1 * (841 * t)) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX7]; decide
    have hδnorm : Zs.norm (⟨7, 1⟩ : Z58) = 9 ∨ Zs.norm (⟨7, 1⟩ : Z58) = -9 := by decide
    rcases peel_generic A (841 * t) 9 (by decide) hXeqA (⟨7, 1⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨7, 1⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)

/-- **Entry 060, branch `(b, s) = (29, 9)`**: `29³ t² = a³ · 9² + 2` has no integer solutions. -/
theorem b29_s9_no_solution (a t : Int) : 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 9 ^ 2 + 2 := by
  intro h
  have h' : 29 ^ 3 * t ^ 2 = a ^ 3 * 81 + 2 := by
    rw [h, show (9 : Int) ^ 2 = 81 by decide]
  rcases branch_setup (c := 81) (by decide) h' with ⟨ha, hXeq, hI, hmod⟩
  let A : Nat := a.natAbs
  have hAint : (A : Int) = a := by dsimp [A]; exact Int.natAbs_of_nonneg (by omega)
  have haA : 0 < A := by dsimp [A]; exact Int.natAbs_pos.mpr (by omega)
  have hXeqA : (841 * t) * (841 * t) - 58 = 29 * 81 * (A : Int) ^ 3 := by rw [hAint]; exact hXeq
  have hIA : (A : Int) ∣ ((841 * t) * (841 * t) - 58) := by rw [hAint]; exact hI
  rcases root_mod81 hmod with hX25 | hX56
  · -- X ≡ 25 (mod 81): δ = 107 + 14√58
    have hq1 : (81 : Int) ∣ ((⟨107, 14⟩ : Z58).a * (841 * t) - 58 * (⟨107, 14⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (107 * (841 * t) - 58 * 14) % 81 = 0
      rw [Int.sub_emod, Int.mul_emod, hX25]; decide
    have hq2 : (81 : Int) ∣ ((⟨107, 14⟩ : Z58).a - (⟨107, 14⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (107 - 14 * (841 * t)) % 81 = 0
      rw [Int.sub_emod, Int.mul_emod, hX25]; decide
    have hδnorm : Zs.norm (⟨107, 14⟩ : Z58) = 81 ∨ Zs.norm (⟨107, 14⟩ : Z58) = -81 := by decide
    rcases peel_generic A (841 * t) 81 (by decide) hXeqA (⟨107, 14⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨107, 14⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)
  · -- X ≡ 56 (mod 81): δ = 107 - 14√58
    have hq1 : (81 : Int) ∣ ((⟨107, -14⟩ : Z58).a * (841 * t) - 58 * (⟨107, -14⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (107 * (841 * t) - 58 * (-14)) % 81 = 0
      rw [Int.sub_emod, Int.mul_emod, hX56]; decide
    have hq2 : (81 : Int) ∣ ((⟨107, -14⟩ : Z58).a - (⟨107, -14⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (107 - (-14) * (841 * t)) % 81 = 0
      rw [Int.sub_emod, Int.mul_emod, hX56]; decide
    have hδnorm : Zs.norm (⟨107, -14⟩ : Z58) = 81 ∨ Zs.norm (⟨107, -14⟩ : Z58) = -81 := by decide
    rcases peel_generic A (841 * t) 81 (by decide) hXeqA (⟨107, -14⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨107, -14⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)

/-- **Entry 060, branch `(b, s) = (29, 19)`**: `29³ t² = a³ · 19² + 2` has no integer solutions. -/
theorem b29_s19_no_solution (a t : Int) : 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 19 ^ 2 + 2 := by
  intro h
  have h' : 29 ^ 3 * t ^ 2 = a ^ 3 * 361 + 2 := by
    rw [h, show (19 : Int) ^ 2 = 361 by decide]
  rcases branch_setup (c := 361) (by decide) h' with ⟨ha, hXeq, hI, hmod⟩
  let A : Nat := a.natAbs
  have hAint : (A : Int) = a := by dsimp [A]; exact Int.natAbs_of_nonneg (by omega)
  have haA : 0 < A := by dsimp [A]; exact Int.natAbs_pos.mpr (by omega)
  have hXeqA : (841 * t) * (841 * t) - 58 = 29 * 361 * (A : Int) ^ 3 := by rw [hAint]; exact hXeq
  have hIA : (A : Int) ∣ ((841 * t) * (841 * t) - 58) := by rw [hAint]; exact hI
  rcases root_mod361 hmod with hX151 | hX210
  · -- X ≡ 151 (mod 361): δ = 33 + 5√58
    have hq1 : (361 : Int) ∣ ((⟨33, 5⟩ : Z58).a * (841 * t) - 58 * (⟨33, 5⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (33 * (841 * t) - 58 * 5) % 361 = 0
      rw [Int.sub_emod, Int.mul_emod, hX151]; decide
    have hq2 : (361 : Int) ∣ ((⟨33, 5⟩ : Z58).a - (⟨33, 5⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (33 - 5 * (841 * t)) % 361 = 0
      rw [Int.sub_emod, Int.mul_emod, hX151]; decide
    have hδnorm : Zs.norm (⟨33, 5⟩ : Z58) = 361 ∨ Zs.norm (⟨33, 5⟩ : Z58) = -361 := by decide
    rcases peel_generic A (841 * t) 361 (by decide) hXeqA (⟨33, 5⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨33, 5⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)
  · -- X ≡ 210 (mod 361): δ = 33 - 5√58
    have hq1 : (361 : Int) ∣ ((⟨33, -5⟩ : Z58).a * (841 * t) - 58 * (⟨33, -5⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (33 * (841 * t) - 58 * (-5)) % 361 = 0
      rw [Int.sub_emod, Int.mul_emod, hX210]; decide
    have hq2 : (361 : Int) ∣ ((⟨33, -5⟩ : Z58).a - (⟨33, -5⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (33 - (-5) * (841 * t)) % 361 = 0
      rw [Int.sub_emod, Int.mul_emod, hX210]; decide
    have hδnorm : Zs.norm (⟨33, -5⟩ : Z58) = 361 ∨ Zs.norm (⟨33, -5⟩ : Z58) = -361 := by decide
    rcases peel_generic A (841 * t) 361 (by decide) hXeqA (⟨33, -5⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨33, -5⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)

/-- **Entry 060, branch `(b, s) = (29, 21)`**: `29³ t² = a³ · 21² + 2` has no integer solutions. -/
theorem b29_s21_no_solution (a t : Int) : 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 21 ^ 2 + 2 := by
  intro h
  have h' : 29 ^ 3 * t ^ 2 = a ^ 3 * 441 + 2 := by
    rw [h, show (21 : Int) ^ 2 = 441 by decide]
  rcases branch_setup (c := 441) (by decide) h' with ⟨ha, hXeq, hI, hmod⟩
  let A : Nat := a.natAbs
  have hAint : (A : Int) = a := by dsimp [A]; exact Int.natAbs_of_nonneg (by omega)
  have haA : 0 < A := by dsimp [A]; exact Int.natAbs_pos.mpr (by omega)
  have hXeqA : (841 * t) * (841 * t) - 58 = 29 * 441 * (A : Int) ^ 3 := by rw [hAint]; exact hXeq
  have hIA : (A : Int) ∣ ((841 * t) * (841 * t) - 58) := by rw [hAint]; exact hI
  rcases root_mod441 hmod with hX52 | hX340 | hX101 | hX389
  · -- X ≡ 52 (mod 441): δ = 79 + 10√58
    have hq1 : (441 : Int) ∣ ((⟨79, 10⟩ : Z58).a * (841 * t) - 58 * (⟨79, 10⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (79 * (841 * t) - 58 * 10) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX52]; decide
    have hq2 : (441 : Int) ∣ ((⟨79, 10⟩ : Z58).a - (⟨79, 10⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (79 - 10 * (841 * t)) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX52]; decide
    have hδnorm : Zs.norm (⟨79, 10⟩ : Z58) = 441 ∨ Zs.norm (⟨79, 10⟩ : Z58) = -441 := by decide
    rcases peel_generic A (841 * t) 441 (by decide) hXeqA (⟨79, 10⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨79, 10⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)
  · -- X ≡ 340 (mod 441): δ = -37 - 4√58
    have hq1 : (441 : Int) ∣ ((⟨-37, -4⟩ : Z58).a * (841 * t) - 58 * (⟨-37, -4⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (-37 * (841 * t) - 58 * (-4)) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX340]; decide
    have hq2 : (441 : Int) ∣ ((⟨-37, -4⟩ : Z58).a - (⟨-37, -4⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (-37 - (-4) * (841 * t)) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX340]; decide
    have hδnorm : Zs.norm (⟨-37, -4⟩ : Z58) = 441 ∨ Zs.norm (⟨-37, -4⟩ : Z58) = -441 := by decide
    rcases peel_generic A (841 * t) 441 (by decide) hXeqA (⟨-37, -4⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨-37, -4⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)
  · -- X ≡ 101 (mod 441): δ = -37 + 4√58
    have hq1 : (441 : Int) ∣ ((⟨-37, 4⟩ : Z58).a * (841 * t) - 58 * (⟨-37, 4⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (-37 * (841 * t) - 58 * 4) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX101]; decide
    have hq2 : (441 : Int) ∣ ((⟨-37, 4⟩ : Z58).a - (⟨-37, 4⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (-37 - 4 * (841 * t)) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX101]; decide
    have hδnorm : Zs.norm (⟨-37, 4⟩ : Z58) = 441 ∨ Zs.norm (⟨-37, 4⟩ : Z58) = -441 := by decide
    rcases peel_generic A (841 * t) 441 (by decide) hXeqA (⟨-37, 4⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨-37, 4⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)
  · -- X ≡ 389 (mod 441): δ = 79 - 10√58
    have hq1 : (441 : Int) ∣ ((⟨79, -10⟩ : Z58).a * (841 * t) - 58 * (⟨79, -10⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (79 * (841 * t) - 58 * (-10)) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX389]; decide
    have hq2 : (441 : Int) ∣ ((⟨79, -10⟩ : Z58).a - (⟨79, -10⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (79 - (-10) * (841 * t)) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX389]; decide
    have hδnorm : Zs.norm (⟨79, -10⟩ : Z58) = 441 ∨ Zs.norm (⟨79, -10⟩ : Z58) = -441 := by decide
    rcases peel_generic A (841 * t) 441 (by decide) hXeqA (⟨79, -10⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨79, -10⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)

/-! ### Combined theorem and Entry 060 interface -/

/-- The four branches combined: for `s ∈ {3, 9, 19, 21}` there are no integer solutions. -/
theorem b29_small_branches_no_solution (a t : Int) (s : Int)
    (hs : s = 3 ∨ s = 9 ∨ s = 19 ∨ s = 21) :
    29 ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  rcases hs with rfl | rfl | rfl | rfl
  · exact b29_s3_no_solution a t
  · exact b29_s9_no_solution a t
  · exact b29_s19_no_solution a t
  · exact b29_s21_no_solution a t

/-- The set of `(b, s)` pairs killed by Entry 060. -/
def Entry060Kills (b s : Nat) : Prop := b = 29 ∧ (s = 3 ∨ s = 9 ∨ s = 19 ∨ s = 21)

/-- Soundness of `Entry060Kills`: every killed pair has no integer solution of
    `b³ t² = a³ s² + 2`. -/
theorem entry060Kills_sound {b s : Nat} (h : Entry060Kills b s) :
    ∀ a t : Int, (b : Int) ^ 3 * t ^ 2 ≠ a ^ 3 * (s : Int) ^ 2 + 2 := by
  rcases h with ⟨rfl, hs⟩
  intro a t
  rcases hs with rfl | rfl | rfl | rfl
  · simpa using b29_s3_no_solution a t
  · simpa using b29_s9_no_solution a t
  · simpa using b29_s19_no_solution a t
  · simpa using b29_s21_no_solution a t

/-- **Entry 060 aggregate theorem**: all four `b = 29` endpoint branches are empty. -/
theorem entry060_aggregate :
    (∀ a t : Int, 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 3 ^ 2 + 2) ∧
    (∀ a t : Int, 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 9 ^ 2 + 2) ∧
    (∀ a t : Int, 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 19 ^ 2 + 2) ∧
    (∀ a t : Int, 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 21 ^ 2 + 2) :=
  ⟨b29_s3_no_solution, b29_s9_no_solution, b29_s19_no_solution, b29_s21_no_solution⟩

/-- Entry 060 aggregate in the `Entry060Kills` form. -/
theorem entry060_no_solution {b s : Nat} (h : Entry060Kills b s) :
    ∀ a t : Int, (b : Int) ^ 3 * t ^ 2 ≠ a ^ 3 * (s : Int) ^ 2 + 2 :=
  entry060Kills_sound h

#print axioms b29_s3_no_solution
#print axioms b29_s9_no_solution
#print axioms b29_s19_no_solution
#print axioms b29_s21_no_solution
#print axioms b29_small_branches_no_solution
#print axioms entry060Kills_sound
#print axioms entry060_aggregate


end B29DescentBranches

/-
  B1InfiniteFamily.lean
  ---------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Entry 062: Unified infinite-family closure criterion for the Erdős #364 endpoint equation
      b^3 * t^2 = a^3 + 2   (i.e. (b, s) = (b, 1))
  via elementary pure-`Int` quadratic-ring descent in `Z[sqrt (2b)]` (covering BOTH
  `b ≡ 5 (mod 8)` with `N(ε) = -1` AND `b ≡ 1 (mod 8)` with `N(ε) = +1`, and arbitrary
  non-principal ideal norm parameter `L` such as `L = 2` or `L = 3`), together with
  100% unconditional concrete closures:
    * `b17_s1_no_solution` : ∀ a t : Int, 17^3 * t^2 ≠ a^3 + 2
        (FIRST unconditional `b ≡ 1 (mod 8)`, `b > 1` endpoint closure; closes `(17, 1)`
         in `PAIRS29`, previously thought locally blocked because its `j = 1` coset
         `207 x^3 + 3621 x^2 y + 21114 x y^2 + 41038 y^3 = 1` collapses to `3 U^2 V + 34 V^3 = 17`!)
    * `b37_s1_no_solution` : ∀ a t : Int, 37^3 * t^2 ≠ a^3 + 2
    * `b61_s1_no_solution` : ∀ a t : Int, 61^3 * t^2 ≠ a^3 + 2
    * `b5_s1_no_solution`  : ∀ a t : Int,  5^3 * t^2 ≠ a^3 + 2  (recovers Entry 059)

  Key Mathematical Insights
  -------------------------
  1. Multiplying `(X + sqrt(2b)) = P_b * I^3` by `(b) = P_b^2` yields the UNIFORM equation
         b * (X + sqrt(2b)) = ε^j * (m + n * sqrt(2b))^3,   j ∈ {0, 1, 2},
     regardless of whether `P_b` is principal (`b = 17`) or non-principal (`b = 5, 37, 61`),
     and regardless of whether `N(ε) = +1` or `N(ε) = -1`.
  2. The `j = 0` coset `3 m^2 n + 2 b n^3 = b` is unconditionally impossible for EVERY integer
     `b ≥ 1` by pure sign/positivity (`n ≤ 0 ⇒ LHS ≤ 0 < b`; `n ≥ 1 ⇒ LHS ≥ 2 b > b`).
  3. The `j = 1, 2` cosets are simultaneously eliminated modulo 9 on 48 / 108 (44.4%) of all
     valid `(b, p, q) mod 9` triples:
       * When `N(ε) = -1`: exact 1-line criterion `p % 9 ∈ {2, 3, 6, 7}` (24 / 54 triples).
       * When `N(ε) = +1`: exact 24 / 54 mod-9 criterion (in particular, for `b % 3 = 2`,
         `q % 9 ∈ {3, 6}`, which immediately covers `b = 17` with `ε = 35 + 6√34`).
-/


namespace B1Inf

/-! ### 1. Generic pure-`Int` quadratic ring `Z[sqrt D]` -/

structure Zs (D : Int) where
  a : Int
  b : Int
  deriving DecidableEq

namespace Zs

@[ext]
theorem ext {D : Int} {x y : Zs D} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

def zero (D : Int) : Zs D := ⟨0, 0⟩
def one (D : Int) : Zs D := ⟨1, 0⟩
def add {D : Int} (x y : Zs D) : Zs D := ⟨x.a + y.a, x.b + y.b⟩
def neg {D : Int} (x : Zs D) : Zs D := ⟨-x.a, -x.b⟩
def sub {D : Int} (x y : Zs D) : Zs D := ⟨x.a - y.a, x.b - y.b⟩
def mul {D : Int} (x y : Zs D) : Zs D := ⟨x.a * y.a + D * x.b * y.b, x.a * y.b + x.b * y.a⟩
def conj {D : Int} (x : Zs D) : Zs D := ⟨x.a, -x.b⟩
def norm {D : Int} (x : Zs D) : Int := x.a * x.a - D * (x.b * x.b)
def scale {D : Int} (k : Int) (x : Zs D) : Zs D := ⟨k * x.a, k * x.b⟩
def pow {D : Int} (x : Zs D) : Nat → Zs D
  | 0 => one D
  | n + 1 => mul (pow x n) x

instance (D : Int) : Zero (Zs D) := ⟨zero D⟩
instance (D : Int) : One (Zs D) := ⟨one D⟩
instance (D : Int) : OfNat (Zs D) 0 := ⟨zero D⟩
instance (D : Int) : OfNat (Zs D) 1 := ⟨one D⟩
instance (D : Int) : Add (Zs D) := ⟨add⟩
instance (D : Int) : Neg (Zs D) := ⟨neg⟩
instance (D : Int) : Sub (Zs D) := ⟨sub⟩
instance (D : Int) : Mul (Zs D) := ⟨mul⟩
instance (D : Int) : HPow (Zs D) Nat (Zs D) := ⟨pow⟩

local macro "z_ring" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, add, sub, neg, mul, conj, scale,
    zero, one, pow] <;> grind))

theorem mul_comm {D : Int} (x y : Zs D) : x * y = y * x := by z_ring
theorem mul_assoc {D : Int} (x y z : Zs D) : (x * y) * z = x * (y * z) := by z_ring
theorem one_mul {D : Int} (x : Zs D) : (1 : Zs D) * x = x := by z_ring
theorem mul_one {D : Int} (x : Zs D) : x * (1 : Zs D) = x := by z_ring
theorem scale_mul_left {D : Int} (k : Int) (x y : Zs D) : scale k x * y = scale k (x * y) := by z_ring
theorem scale_mul_right {D : Int} (k : Int) (x y : Zs D) : x * scale k y = scale k (x * y) := by z_ring
theorem scale_scale {D : Int} (j k : Int) (x : Zs D) : scale j (scale k x) = scale (j * k) x := by z_ring
theorem conj_mul {D : Int} (x y : Zs D) : conj (x * y) = conj x * conj y := by z_ring
theorem conj_conj {D : Int} (x : Zs D) : conj (conj x) = x := by z_ring
theorem mul_conj {D : Int} (x : Zs D) : x * conj x = scale (norm x) 1 := by
  ext <;> simp only [HMul.hMul, Mul.mul, OfNat.ofNat, mul, conj, scale, norm, one] <;> grind
theorem conj_mul_self {D : Int} (x : Zs D) : conj x * x = scale (norm x) 1 := by
  rw [mul_comm, mul_conj]
theorem norm_mul {D : Int} (x y : Zs D) : norm (x * y) = norm x * norm y := by
  unfold norm; simp only [HMul.hMul, Mul.mul, mul]; grind
theorem norm_conj {D : Int} (x : Zs D) : norm (conj x) = norm x := by
  unfold norm conj; grind
theorem norm_scale {D : Int} (k : Int) (x : Zs D) : norm (scale k x) = k * k * norm x := by
  unfold norm scale; grind
theorem norm_neg {D : Int} (x : Zs D) : norm (-x) = norm x := by
  unfold norm; simp only [Neg.neg, neg]; grind

theorem pow_zero {D : Int} (x : Zs D) : x ^ 0 = 1 := rfl
theorem pow_succ {D : Int} (x : Zs D) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem cube_eq {D : Int} (x : Zs D) : x ^ 3 = x * x * x := by
  rw [pow_succ, pow_succ, pow_succ, pow_zero, one_mul]
theorem norm_cube {D : Int} (x : Zs D) : norm (x ^ 3) = norm x * norm x * norm x := by
  rw [cube_eq, norm_mul, norm_mul]
theorem scale_cube {D : Int} (k : Int) (x : Zs D) : (scale k x) ^ 3 = scale (k * k * k) (x ^ 3) := by
  rw [cube_eq, cube_eq]; z_ring
theorem neg_cube {D : Int} (x : Zs D) : ((-x) ^ 3 : Zs D) = -(x ^ 3 : Zs D) := by
  rw [cube_eq, cube_eq]; z_ring
theorem mul_cube {D : Int} (x y : Zs D) : (x * y) ^ 3 = x ^ 3 * y ^ 3 := by
  rw [cube_eq, cube_eq, cube_eq]; z_ring

theorem scale_cancel {D : Int} {k : Int} (hk : k ≠ 0) {x y : Zs D}
    (h : scale k x = scale k y) : x = y := by
  ext
  · exact Int.eq_of_mul_eq_mul_left hk (congrArg Zs.a h)
  · exact Int.eq_of_mul_eq_mul_left hk (congrArg Zs.b h)

theorem mul_left_cancel_of_norm_ne_zero {D : Int} {x y z : Zs D}
    (hx : norm x ≠ 0) (h : x * y = x * z) : y = z := by
  have h1 : conj x * (x * y) = conj x * (x * z) := congrArg (conj x * ·) h
  rw [← mul_assoc, ← mul_assoc, conj_mul_self, scale_mul_left, scale_mul_left, one_mul, one_mul] at h1
  exact scale_cancel hx h1

def Dvd {D : Int} (x y : Zs D) : Prop := ∃ q : Zs D, y = x * q

theorem dvd_iff_scale_dvd {D : Int} {x y : Zs D} (hx : norm x ≠ 0) :
    Dvd x y ↔ ∃ q : Zs D, y * conj x = scale (norm x) q := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    calc (x * q) * conj x = q * (x * conj x) := by z_ring
      _ = q * scale (norm x) 1 := by rw [mul_conj]
      _ = scale (norm x) q := by rw [scale_mul_right, mul_one]
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h1 : (y * conj x) * x = scale (norm x) q * x := congrArg (· * x) hq
    rw [mul_assoc, conj_mul_self, scale_mul_right, mul_one, scale_mul_left, mul_comm q x] at h1
    exact scale_cancel hx h1

end Zs

local macro "z_ring" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, Zs.add, Zs.sub, Zs.neg, Zs.mul,
    Zs.conj, Zs.scale, Zs.cube_eq, Zs.zero, Zs.one] <;> grind))

/-! ### 2. Generalized class-number-2 ideal reduction `inIdeal_gen_L` (arbitrary `L ≥ 1`) -/

def InIdeal (D : Int) (a : Nat) (b : Int) (z : Zs D) : Prop :=
  (a : Int) ∣ (z.a - b * z.b)

/-- Helper for base cases: if `π` lies in `(a, b + sqrt D)` and `|N(π)| = a`, then `π ∣ z`
    for every `z ∈ (a, b + sqrt D)`. -/
theorem dvd_of_inIdeal_direct {D : Int} {a : Nat} (ha : 0 < a) {b : Int}
    (hD : (a : Int) ∣ (b * b - D)) {π : Zs D}
    (hπ_in : InIdeal D a b π) (hnπ : (Zs.norm π).natAbs = a) :
    ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π z := by
  intro z hz
  have hn_ne0 : Zs.norm π ≠ 0 := by intro h0; rw [h0] at hnπ; omega
  rw [Zs.dvd_iff_scale_dvd hn_ne0]
  rcases hπ_in with ⟨kπ, hkπ⟩
  rcases hz with ⟨kz, hkz⟩
  rcases hD with ⟨m, hm⟩
  have hdiv_a : (a : Int) ∣ (z * Zs.conj π).a ∧ (a : Int) ∣ (z * Zs.conj π).b := by
    constructor
    · refine ⟨kz * π.a + b * z.b * kπ + z.b * π.b * m, ?_⟩
      simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj]
      grind
    · refine ⟨z.b * kπ - kz * π.b, ?_⟩
      simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj]
      grind
  rcases hdiv_a with ⟨⟨qa, hqa⟩, ⟨qb, hqb⟩⟩
  rcases Int.natAbs_eq (Zs.norm π) with hpos | hneg
  · have hnp : Zs.norm π = (a : Int) := by omega
    refine ⟨⟨qa, qb⟩, ?_⟩
    ext <;> simp only [Zs.scale]
    · rw [hqa, hnp]
    · rw [hqb, hnp]
  · have hnp : Zs.norm π = -(a : Int) := by omega
    refine ⟨⟨-qa, -qb⟩, ?_⟩
    ext <;> simp only [Zs.scale]
    · rw [hqa, hnp]; grind
    · rw [hqb, hnp]; grind

/-- Helper for scaled base cases: if `π` lies in `(a, b + sqrt D)` and `|N(π)| = L * a`,
    then `π ∣ L * z` for every `z ∈ (a, b + sqrt D)`. -/
theorem dvd_of_inIdeal_scaled {D : Int} {L a : Nat} (hL : 0 < L) (ha : 0 < a) {b : Int}
    (hD : (a : Int) ∣ (b * b - D)) {π : Zs D}
    (hπ_in : InIdeal D a b π) (hnπ : (Zs.norm π).natAbs = L * a) :
    ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π (Zs.scale (L : Int) z) := by
  intro z hz
  have hn_ne0 : Zs.norm π ≠ 0 := by intro h0; rw [h0] at hnπ; have := Nat.mul_pos hL ha; omega
  rw [Zs.dvd_iff_scale_dvd hn_ne0]
  rcases hπ_in with ⟨kπ, hkπ⟩
  rcases hz with ⟨kz, hkz⟩
  rcases hD with ⟨m, hm⟩
  have hdiv_a : (a : Int) ∣ (z * Zs.conj π).a ∧ (a : Int) ∣ (z * Zs.conj π).b := by
    constructor
    · refine ⟨kz * π.a + b * z.b * kπ + z.b * π.b * m, ?_⟩
      simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj]
      grind
    · refine ⟨z.b * kπ - kz * π.b, ?_⟩
      simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj]
      grind
  rcases hdiv_a with ⟨⟨qa, hqa⟩, ⟨qb, hqb⟩⟩
  have hsc : Zs.scale (L : Int) z * Zs.conj π = Zs.scale (L : Int) (z * Zs.conj π) :=
    Zs.scale_mul_left (L : Int) z (Zs.conj π)
  rw [hsc]
  rcases Int.natAbs_eq (Zs.norm π) with hpos | hneg
  · have hnp : Zs.norm π = (L : Int) * (a : Int) := by
      have hcast : ((L * a : Nat) : Int) = (L : Int) * (a : Int) := Int.natCast_mul L a
      omega
    refine ⟨⟨qa, qb⟩, ?_⟩
    ext <;> simp only [Zs.scale]
    · rw [hqa, hnp]; grind
    · rw [hqb, hnp]; grind
  · have hnp : Zs.norm π = -((L : Int) * (a : Int)) := by
      have hcast : ((L * a : Nat) : Int) = (L : Int) * (a : Int) := Int.natCast_mul L a
      omega
    refine ⟨⟨-qa, -qb⟩, ?_⟩
    ext <;> simp only [Zs.scale]
    · rw [hqa, hnp]; grind
    · rw [hqb, hnp]; grind

private theorem exists_centered_mod (a : Nat) (ha : 0 < a) (b : Int) :
    ∃ r : Int, (a : Int) ∣ (b - r) ∧ 2 * r.natAbs ≤ a := by
  let m := b % (a : Int)
  have hm0 : 0 ≤ m := Int.emod_nonneg b (by omega)
  have hma : m < (a : Int) := Int.emod_lt_of_pos b (by omega)
  by_cases hhalf : 2 * m ≤ (a : Int)
  · refine ⟨m, ?_, by omega⟩
    refine ⟨b / (a : Int), ?_⟩
    have := Int.emod_add_mul_ediv b (a : Int)
    grind
  · refine ⟨m - (a : Int), ?_, by omega⟩
    refine ⟨b / (a : Int) + 1, ?_⟩
    have := Int.emod_add_mul_ediv b (a : Int)
    grind

/-- **Generalized Elementary Class-Number-2 Ideal Reduction (`L ≥ 1`)**:
    Works for BOTH `L = 2` (e.g. `D = 10, 74, 122`) and `L = 3` (e.g. `D = 34`). -/
theorem inIdeal_gen_L (D : Int) (L A0 : Nat) (hL : 0 < L)
    (hbase : ∀ a : Nat, 0 < a → a < A0 → ∀ b : Int, (a : Int) ∣ (b * b - D) →
      (∃ π : Zs D, (Zs.norm π).natAbs = a ∧ ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π z) ∨
      (∃ π : Zs D, (Zs.norm π).natAbs = L * a ∧
        ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π (Zs.scale (L : Int) z)))
    (hsmall : ∀ a : Nat, A0 ≤ a → ∀ b : Int, (a : Int) ∣ (b * b - D) → ∀ r : Int,
      (a : Int) ∣ (b - r) → 2 * r.natAbs ≤ a →
      ∀ q : Int, r * r - D = (a : Int) * q → 0 < q.natAbs ∧ q.natAbs < a) :
    ∀ (a : Nat), 0 < a → ∀ b : Int, (a : Int) ∣ (b * b - D) →
      (∃ π : Zs D, (Zs.norm π).natAbs = a ∧ ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π z) ∨
      (∃ π : Zs D, (Zs.norm π).natAbs = L * a ∧
        ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π (Zs.scale (L : Int) z)) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha b hb
    by_cases ha_lt : a < A0
    · exact hbase a ha ha_lt b hb
    · have haA : A0 ≤ a := by omega
      rcases exists_centered_mod a ha b with ⟨r, hbr, hr_le⟩
      have hr_dvd : (a : Int) ∣ (r * r - D) := by
        rcases hb with ⟨k, hk⟩
        rcases hbr with ⟨m, hm⟩
        refine ⟨k - m * (b + r), ?_⟩
        have : r = b - (a : Int) * m := by omega
        rw [this]; grind
      rcases hr_dvd with ⟨q, hq⟩
      let a' : Nat := q.natAbs
      have hsmall' := hsmall a haA b hb r hbr hr_le q hq
      have ha'_pos : 0 < a' := hsmall'.1
      have ha'_lt : a' < a := hsmall'.2
      have ha'_dvd : (a' : Int) ∣ ((-r) * (-r) - D) := by
        have hsign : (a' : Int) ∣ q := by
          rcases Int.natAbs_eq q with hpos | hneg
          · exact ⟨1, by omega⟩
          · exact ⟨-1, by omega⟩
        rcases hsign with ⟨s, hs⟩
        refine ⟨(a : Int) * s, ?_⟩
        have : (-r) * (-r) - D = r * r - D := by grind
        rw [this, hq, hs]; grind
      let μ : Zs D := ⟨r, 1⟩
      have hnorm_μ : Zs.norm μ = (a : Int) * q := by
        simp only [Zs.norm, μ]; simpa using hq
      have hpull : ∀ z : Zs D, InIdeal D a b z →
          ∃ w : Zs D, z * Zs.conj μ = Zs.scale (a : Int) w ∧ InIdeal D a' (-r) w := by
        intro z hz
        have hzr : (a : Int) ∣ (z.a - r * z.b) := by
          rcases hz with ⟨k, hk⟩; rcases hbr with ⟨m, hm⟩
          refine ⟨k + m * z.b, ?_⟩; grind
        rcases hzr with ⟨k, hk⟩
        let w : Zs D := ⟨r * k + q * z.b, -k⟩
        refine ⟨w, ?_, ?_⟩
        · ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj, Zs.scale, μ, w] <;> grind
        · unfold InIdeal
          have hsign : (a' : Int) ∣ q := by
            rcases Int.natAbs_eq q with hpos | hneg
            · exact ⟨1, by omega⟩
            · exact ⟨-1, by omega⟩
          rcases hsign with ⟨s, hs⟩
          refine ⟨s * z.b, ?_⟩
          dsimp only [w]; rw [hs]; grind
      have hμ_in : InIdeal D a' (-r) (Zs.conj μ) := by
        unfold InIdeal; refine ⟨0, ?_⟩; simp only [Zs.conj, μ]; grind
      rcases ih a' ha'_lt ha'_pos (-r) ha'_dvd with h1 | h2
      · rcases h1 with ⟨π', hnp', hdiv'⟩
        rcases hdiv' (Zs.conj μ) hμ_in with ⟨τ, hτ⟩
        have hnp'_ne0 : Zs.norm π' ≠ 0 := by intro h0; rw [h0] at hnp'; omega
        have hnτ : (Zs.norm τ).natAbs = a := by
          have h1 := congrArg (fun x => (Zs.norm x).natAbs) hτ
          rw [Zs.norm_conj, hnorm_μ, Zs.norm_mul, Int.natAbs_mul, Int.natAbs_mul,
              Int.natAbs_natCast, hnp'] at h1
          exact Nat.eq_of_mul_eq_mul_left ha'_pos (by rw [Nat.mul_comm] at h1; exact h1.symm)
        refine Or.inl ⟨Zs.conj τ, by rw [Zs.norm_conj]; exact hnτ, fun z hz => ?_⟩
        rcases hpull z hz with ⟨w, hw, hwin⟩
        rcases hdiv' w hwin with ⟨w', hw'⟩
        have hzt : z * τ = Zs.scale (a : Int) w' := by
          apply Zs.mul_left_cancel_of_norm_ne_zero hnp'_ne0
          calc π' * (z * τ) = z * (π' * τ) := by z_ring
            _ = z * Zs.conj μ := by rw [← hτ]
            _ = Zs.scale (a : Int) (π' * w') := by rw [hw, hw']
            _ = π' * Zs.scale (a : Int) w' := by rw [Zs.scale_mul_right]
        have hsign_τ : Zs.norm τ = (a : Int) ∨ Zs.norm τ = -(a : Int) := by
          rcases Int.natAbs_eq (Zs.norm τ) with hpos | hneg
          · left; omega
          · right; omega
        rcases hsign_τ with hpos | hneg
        · refine ⟨w', ?_⟩
          apply Zs.scale_cancel (by omega : (a : Int) ≠ 0)
          calc Zs.scale (a : Int) z = z * Zs.scale (Zs.norm τ) 1 := by rw [hpos, Zs.scale_mul_right, Zs.mul_one]
            _ = (z * τ) * Zs.conj τ := by rw [← Zs.mul_conj, Zs.mul_assoc]
            _ = Zs.scale (a : Int) w' * Zs.conj τ := by rw [hzt]
            _ = Zs.scale (a : Int) (Zs.conj τ * w') := by rw [Zs.scale_mul_left, Zs.mul_comm]
        · refine ⟨-w', ?_⟩
          apply Zs.scale_cancel (by omega : (a : Int) ≠ 0)
          calc Zs.scale (a : Int) z = Zs.scale (-1) (z * Zs.scale (Zs.norm τ) 1) := by
                rw [hneg, Zs.scale_mul_right, Zs.mul_one, Zs.scale_scale]; congr 1; omega
            _ = Zs.scale (-1) ((z * τ) * Zs.conj τ) := by rw [← Zs.mul_conj, Zs.mul_assoc]
            _ = Zs.scale (-1) (Zs.scale (a : Int) w' * Zs.conj τ) := by rw [hzt]
            _ = Zs.scale (a : Int) (Zs.conj τ * (-w')) := by z_ring
      · rcases h2 with ⟨π', hnp', hdiv'⟩
        rcases hdiv' (Zs.conj μ) hμ_in with ⟨τ, hτ⟩
        have hnp'_ne0 : Zs.norm π' ≠ 0 := by
          intro h0; rw [h0] at hnp'; have := Nat.mul_pos hL ha'_pos; omega
        have hnτ : (Zs.norm τ).natAbs = L * a := by
          have h1 := congrArg (fun x => (Zs.norm x).natAbs) hτ
          rw [Zs.norm_scale, Zs.norm_conj, hnorm_μ, Zs.norm_mul,
              Int.natAbs_mul ((L : Int) * (L : Int)), Int.natAbs_mul (a : Int),
              Int.natAbs_mul (Zs.norm π'), Int.natAbs_natCast, hnp'] at h1
          have hLL : (((L : Int) * (L : Int)).natAbs) = L * L := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
          rw [hLL] at h1
          have hmul : (L * a') * (L * a) = (L * a') * (Zs.norm τ).natAbs := by
            have : L * L * (a * a') = (L * a') * (L * a) := by grind
            rw [← this]; exact h1
          exact (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hL ha'_pos) hmul).symm
        refine Or.inr ⟨Zs.conj τ, by rw [Zs.norm_conj]; exact hnτ, fun z hz => ?_⟩
        rcases hpull z hz with ⟨w, hw, hwin⟩
        rcases hdiv' w hwin with ⟨w', hw'⟩
        have hzt : z * τ = Zs.scale (a : Int) w' := by
          apply Zs.mul_left_cancel_of_norm_ne_zero hnp'_ne0
          calc π' * (z * τ) = z * (π' * τ) := by z_ring
            _ = z * Zs.scale (L : Int) (Zs.conj μ) := by rw [← hτ]
            _ = Zs.scale (L : Int) (z * Zs.conj μ) := by rw [Zs.scale_mul_right]
            _ = Zs.scale (a : Int) (Zs.scale (L : Int) w) := by
                  rw [hw, Zs.scale_scale, Zs.scale_scale]; congr 1; grind
            _ = Zs.scale (a : Int) (π' * w') := by rw [hw']
            _ = π' * Zs.scale (a : Int) w' := by rw [Zs.scale_mul_right]
        have hcast : ((L * a : Nat) : Int) = (L : Int) * (a : Int) := Int.natCast_mul L a
        have hsign_τ : Zs.norm τ = (L : Int) * (a : Int) ∨ Zs.norm τ = -((L : Int) * (a : Int)) := by
          rcases Int.natAbs_eq (Zs.norm τ) with hpos | hneg
          · left; omega
          · right; omega
        rcases hsign_τ with hpos | hneg
        · refine ⟨w', ?_⟩
          apply Zs.scale_cancel (by omega : (a : Int) ≠ 0)
          calc Zs.scale (a : Int) (Zs.scale (L : Int) z) = z * Zs.scale (Zs.norm τ) 1 := by
                rw [hpos, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one]; congr 1; grind
            _ = (z * τ) * Zs.conj τ := by rw [← Zs.mul_conj, Zs.mul_assoc]
            _ = Zs.scale (a : Int) w' * Zs.conj τ := by rw [hzt]
            _ = Zs.scale (a : Int) (Zs.conj τ * w') := by rw [Zs.scale_mul_left, Zs.mul_comm]
        · refine ⟨-w', ?_⟩
          apply Zs.scale_cancel (by omega : (a : Int) ≠ 0)
          calc Zs.scale (a : Int) (Zs.scale (L : Int) z) = Zs.scale (-1) (z * Zs.scale (Zs.norm τ) 1) := by
                rw [hneg, Zs.scale_mul_right, Zs.mul_one, Zs.scale_scale, Zs.scale_scale]; congr 1; grind
            _ = Zs.scale (-1) ((z * τ) * Zs.conj τ) := by rw [← Zs.mul_conj, Zs.mul_assoc]
            _ = Zs.scale (-1) (Zs.scale (a : Int) w' * Zs.conj τ) := by rw [hzt]
            _ = Zs.scale (a : Int) (Zs.conj τ * (-w')) := by z_ring

/-- Standard centered-residue strict-decrease helper when `D` is non-square and `D < A0^2`. -/
theorem centered_descent_of_lt_sq {D : Int} {A0 : Nat}
    (hD_pos : 0 < D) (hD_lt : D < (A0 : Int) * (A0 : Int))
    (hD_nsq : ∀ r : Int, r * r ≠ D) :
    ∀ a : Nat, A0 ≤ a → ∀ b : Int, (a : Int) ∣ (b * b - D) → ∀ r : Int,
      (a : Int) ∣ (b - r) → 2 * r.natAbs ≤ a →
      ∀ q : Int, r * r - D = (a : Int) * q → 0 < q.natAbs ∧ q.natAbs < a := by
  intro a haA _ _ r _ hr_le q hq
  have ha_pos : (0 : Int) < (a : Int) := by
    have hA0_pos : 0 < A0 := by
      cases A0 with
      | zero => simp at hD_lt; omega
      | succ _ => exact Nat.succ_pos _
    omega
  have hD_lt_a2 : D < (a : Int) * (a : Int) := by
    have h1 : (A0 : Int) ≤ (a : Int) := by omega
    have h2 : (A0 : Int) * (A0 : Int) ≤ (a : Int) * (a : Int) :=
      Int.mul_le_mul h1 h1 (by omega) (by omega)
    omega
  have hr2_le : 4 * (r * r) ≤ (a : Int) * (a : Int) := by
    have h1 : (2 * r.natAbs : Int) ≤ (a : Int) := by omega
    have h2 : (2 * r.natAbs : Int) * (2 * r.natAbs : Int) ≤ (a : Int) * (a : Int) :=
      Int.mul_le_mul h1 h1 (by omega) (by omega)
    have h3 : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
    have h4 : (2 * (r.natAbs : Int)) * (2 * (r.natAbs : Int)) = 4 * (r * r) := by
      have : ((r.natAbs : Int) * (r.natAbs : Int)) = r * r := by
        rw [← Int.natCast_mul]; exact h3
      grind
    omega
  have hq_ne0 : q ≠ 0 := by
    intro h0; rw [h0] at hq
    have : r * r = D := by omega
    exact hD_nsq r this
  have hq_pos : 0 < q.natAbs := Nat.pos_of_ne_zero (fun h => hq_ne0 (Int.natAbs_eq_zero.mp h))
  have hlt : q.natAbs < a := by
    have habs : (a : Int) * (q.natAbs : Int) < (a : Int) * (a : Int) := by
      rcases Int.natAbs_eq q with hp | hn
      · rw [← hp, ← hq]; omega
      · have : (a : Int) * (q.natAbs : Int) = -(r * r - D) := by rw [hq]; grind
        have hr2_nonneg : 0 ≤ r * r := by
          have : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
          omega
        omega
    by_cases hlt' : q.natAbs < a
    · exact hlt'
    · exfalso
      have hge' : (a : Int) ≤ (q.natAbs : Int) := by omega
      have hle := Int.mul_le_mul_of_nonneg_left hge' (by omega : (0 : Int) ≤ (a : Int))
      omega
  exact ⟨hq_pos, hlt⟩

/-! ### 3. Generic Unit Reduction Modulo Cubes (`N(ε) = ±1`) -/

inductive UnitCoset
  | one
  | eps
  | eps2
  deriving DecidableEq

def UnitCoset.toZ {D : Int} (eps : Zs D) : UnitCoset → Zs D
  | .one => 1
  | .eps => eps
  | .eps2 => eps * eps

private theorem unit_b_zero {D : Int} {u : Zs D} (hu : Zs.norm u = 1 ∨ Zs.norm u = -1)
    (hb : u.b = 0) : u = 1 ∨ u = -1 := by
  have hsq : u.a * u.a = 1 ∨ u.a * u.a = -1 := by
    unfold Zs.norm at hu; rw [hb] at hu; simpa using hu
  rcases hsq with h1 | hm1
  · have hpos : u.a = 1 ∨ u.a = -1 := by
      have : (u.a - 1) * (u.a + 1) = 0 := by grind
      rcases Int.mul_eq_zero.mp this with h | h
      · left; omega
      · right; omega
    rcases hpos with h | h
    · left; ext <;> simp only [h, hb, OfNat.ofNat, Zs.one]
    · right; ext <;> simp only [h, hb, Neg.neg, Zs.neg, OfNat.ofNat, Zs.one] <;> decide
  · exfalso
    have : 0 ≤ u.a * u.a := by
      have h := Int.natAbs_mul_self (a := u.a); omega
    omega

/-- Generic unit reduction modulo cubes, supporting both `N(ε) = -1` and `N(ε) = +1`. -/
theorem unit_mod_cubes {D : Int} (hD : 2 ≤ D) (eps epsInv : Zs D)
    (hmul : eps * epsInv = 1)
    (hnorm_epsInv : Zs.norm epsInv = 1 ∨ Zs.norm epsInv = -1)
    (hdesc : ∀ u : Zs D, (Zs.norm u = 1 ∨ Zs.norm u = -1) → 0 < u.a → 0 < u.b →
      (u * epsInv).b.natAbs < u.b.natAbs)
    (hconj_eps : ∃ (c : UnitCoset) (v : Zs D), Zs.conj eps = c.toZ eps * v ^ 3) :
    ∀ u : Zs D, (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs D), u = c.toZ eps * w ^ 3 := by
  have hmul' : epsInv * eps = 1 := by rw [Zs.mul_comm, hmul]
  have hcoset_mul : ∀ c1 c2 : UnitCoset,
      ∃ (c3 : UnitCoset) (v : Zs D), c1.toZ eps * c2.toZ eps = c3.toZ eps * v ^ 3 := by
    intro c1 c2
    cases c1 <;> cases c2
    · exact ⟨.one, 1, by simp [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.eps, 1, by simp [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.eps2, 1, by simp [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.eps, 1, by simp [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.eps2, 1, by simp [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.one, eps, by simp [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.eps2, 1, by simp [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.one, eps, by simp [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.eps, eps, by simp [UnitCoset.toZ]; z_ring⟩
  have hcoset_conj : ∀ c : UnitCoset,
      ∃ (c' : UnitCoset) (v : Zs D), Zs.conj (c.toZ eps) = c'.toZ eps * v ^ 3 := by
    intro c
    cases c with
    | one => exact ⟨.one, 1, by simp [UnitCoset.toZ]; z_ring⟩
    | eps => exact hconj_eps
    | eps2 =>
      rcases hconj_eps with ⟨c1, v1, hv1⟩
      rcases hcoset_mul c1 c1 with ⟨c2, v2, hv2⟩
      refine ⟨c2, v2 * v1 * v1, ?_⟩
      simp only [UnitCoset.toZ] at hv1 ⊢
      rw [Zs.conj_mul, hv1]
      calc (c1.toZ eps * v1 ^ 3) * (c1.toZ eps * v1 ^ 3)
          = (c1.toZ eps * c1.toZ eps) * (v1 * v1) ^ 3 := by z_ring
        _ = (c2.toZ eps * v2 ^ 3) * (v1 * v1) ^ 3 := by rw [hv2]
        _ = c2.toZ eps * (v2 * v1 * v1) ^ 3 := by z_ring
  have hnorm_step : ∀ u : Zs D, (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      Zs.norm (u * epsInv) = 1 ∨ Zs.norm (u * epsInv) = -1 := by
    intro u hu
    rw [Zs.norm_mul]
    rcases hu with h1 | h1 <;> rcases hnorm_epsInv with h2 | h2
    · left; rw [h1, h2]; rfl
    · right; rw [h1, h2]; rfl
    · right; rw [h1, h2]; rfl
    · left; rw [h1, h2]; rfl
  have hconj_cube : ∀ w : Zs D, Zs.conj (w ^ 3) = (Zs.conj w) ^ 3 := by
    intro w; rw [Zs.cube_eq, Zs.cube_eq, Zs.conj_mul, Zs.conj_mul]
  have hneg3 : ∀ (a b : Zs D), -(a * b ^ 3) = a * (-b) ^ 3 := by
    intro a b; rw [Zs.neg_cube]; z_ring
  have hpos_step : ∀ (B : Nat) (ih : ∀ m < B, ∀ u : Zs D, u.b.natAbs = m →
      (Zs.norm u = 1 ∨ Zs.norm u = -1) → ∃ (c : UnitCoset) (w : Zs D), u = c.toZ eps * w ^ 3)
      (u : Zs D), u.b.natAbs = B → (Zs.norm u = 1 ∨ Zs.norm u = -1) → 0 < u.a → u.b ≠ 0 →
      ∃ (c : UnitCoset) (w : Zs D), u = c.toZ eps * w ^ 3 := by
    intro B ih u hB hu ha_pos hb0
    by_cases hb_pos : 0 < u.b
    · have hlt : (u * epsInv).b.natAbs < B := by rw [← hB]; exact hdesc u hu ha_pos hb_pos
      rcases ih _ hlt (u * epsInv) rfl (hnorm_step u hu) with ⟨c, w, hw⟩
      have hu_eq : u = eps * (u * epsInv) := by
        calc u = u * (epsInv * eps) := by rw [hmul', Zs.mul_one]
          _ = eps * (u * epsInv) := by z_ring
      rw [hu_eq, hw]
      rcases hcoset_mul .eps c with ⟨c3, v, hv⟩
      have hv' : eps * c.toZ eps = c3.toZ eps * v ^ 3 := by simpa [UnitCoset.toZ] using hv
      refine ⟨c3, v * w, ?_⟩
      calc eps * (c.toZ eps * w ^ 3) = (eps * c.toZ eps) * w ^ 3 := by z_ring
        _ = (c3.toZ eps * v ^ 3) * w ^ 3 := by rw [hv']
        _ = c3.toZ eps * (v * w) ^ 3 := by z_ring
    · have hb_neg : 0 < (Zs.conj u).b := by show 0 < -u.b; omega
      have hconj_u : Zs.norm (Zs.conj u) = 1 ∨ Zs.norm (Zs.conj u) = -1 := by rwa [Zs.norm_conj]
      have hcb : (Zs.conj u).b.natAbs = B := by show (-u.b).natAbs = B; rw [Int.natAbs_neg, hB]
      have hlt : (Zs.conj u * epsInv).b.natAbs < B := by
        rw [← hcb]; exact hdesc (Zs.conj u) hconj_u ha_pos hb_neg
      rcases ih _ hlt (Zs.conj u * epsInv) rfl (hnorm_step _ hconj_u) with ⟨c, w, hw⟩
      have hcu : Zs.conj u = eps * (c.toZ eps * w ^ 3) := by
        calc Zs.conj u = Zs.conj u * (epsInv * eps) := by rw [hmul', Zs.mul_one]
          _ = eps * (Zs.conj u * epsInv) := by z_ring
          _ = eps * (c.toZ eps * w ^ 3) := by rw [hw]
      have hu_eq : u = Zs.conj (eps * (c.toZ eps * w ^ 3)) := by
        have h1 := congrArg Zs.conj hcu; rw [Zs.conj_conj] at h1; exact h1
      rw [hu_eq]
      rcases hcoset_conj .eps with ⟨c1, v1, hv1⟩
      have hv1' : Zs.conj eps = c1.toZ eps * v1 ^ 3 := by simpa [UnitCoset.toZ] using hv1
      rcases hcoset_conj c with ⟨c2, v2, hv2⟩
      rcases hcoset_mul c1 c2 with ⟨c3, v3, hv3⟩
      refine ⟨c3, v3 * v1 * v2 * Zs.conj w, ?_⟩
      calc Zs.conj (eps * (c.toZ eps * w ^ 3))
          = Zs.conj eps * (Zs.conj (c.toZ eps) * (Zs.conj w) ^ 3) := by
              rw [Zs.conj_mul, Zs.conj_mul, hconj_cube]
        _ = (c1.toZ eps * v1 ^ 3) * ((c2.toZ eps * v2 ^ 3) * (Zs.conj w) ^ 3) := by rw [hv1', hv2]
        _ = (c1.toZ eps * c2.toZ eps) * (v1 * v2 * Zs.conj w) ^ 3 := by z_ring
        _ = (c3.toZ eps * v3 ^ 3) * (v1 * v2 * Zs.conj w) ^ 3 := by rw [hv3]
        _ = c3.toZ eps * (v3 * v1 * v2 * Zs.conj w) ^ 3 := by z_ring
  have hmain : ∀ (B : Nat) (u : Zs D), u.b.natAbs = B →
      (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs D), u = c.toZ eps * w ^ 3 := by
    intro B
    induction B using Nat.strongRecOn with
    | ind B ih =>
      intro u hB hu
      by_cases hb0 : u.b = 0
      · rcases unit_b_zero hu hb0 with rfl | rfl
        · exact ⟨.one, 1, by simp [UnitCoset.toZ]; z_ring⟩
        · exact ⟨.one, -1, by simp [UnitCoset.toZ]; z_ring⟩
      · by_cases ha_neg : u.a < 0
        · have hneg_u : Zs.norm (-u) = 1 ∨ Zs.norm (-u) = -1 := by rwa [Zs.norm_neg]
          have hneg_b : (-u).b.natAbs = B := by show (-u.b).natAbs = B; rw [Int.natAbs_neg, hB]
          have hneg_b0 : (-u).b ≠ 0 := by show -u.b ≠ 0; omega
          rcases hpos_step B ih (-u) hneg_b hneg_u (by show 0 < -u.a; omega) hneg_b0 with ⟨c, w, hw⟩
          refine ⟨c, -w, ?_⟩
          calc u = -(-u) := by z_ring
            _ = -(c.toZ eps * w ^ 3) := by rw [hw]
            _ = c.toZ eps * (-w) ^ 3 := hneg3 _ _
        · have ha_pos : 0 < u.a := by
            have hb1 : 1 ≤ u.b * u.b := by
              have : 1 ≤ u.b.natAbs := by omega
              have h1b := Nat.mul_le_mul this this
              have h2b : ((u.b.natAbs * u.b.natAbs : Nat) : Int) = u.b * u.b := Int.natAbs_mul_self
              omega
            have hDbb : 2 ≤ D * (u.b * u.b) := by
              have hle := Int.mul_le_mul_of_nonneg_right hD (by omega : 0 ≤ u.b * u.b)
              omega
            by_cases h0 : u.a = 0
            · unfold Zs.norm at hu; rw [h0] at hu; rcases hu with hs | hs <;> omega
            · omega
          exact hpos_step B ih u hB hu ha_pos hb0
  intro u hu
  exact hmain u.b.natAbs u rfl hu

/-! ### 4. Universal Infinite-Family Elimination Theorems (ALL `b ≥ 1`, `N(ε) = ±1`) -/

/-- **Universal `j = 0` Coset Elimination**: for EVERY integer `b ≥ 1`, the `j = 0`
    descended equation `3 m^2 n + 2 b n^3 = b` has NO integer solutions. -/
theorem coset_zero_impossible {b m n : Int} (hb : 1 ≤ b)
    (h : 3 * m ^ 2 * n + 2 * b * n ^ 3 = b) : False := by
  have hm2 : 0 ≤ m ^ 2 := by
    have : m ^ 2 = m * m := by simp [Int.pow_succ, Int.pow_zero]
    rw [this]; have := Int.natAbs_mul_self (a := m); omega
  have hn3 : n ^ 3 = n * (n * n) := by simp [Int.pow_succ, Int.pow_zero]; grind
  have hnn : 0 ≤ n * n := by have := Int.natAbs_mul_self (a := n); omega
  by_cases hn_pos : 1 ≤ n
  · have h1 : 0 ≤ 3 * m ^ 2 * n := Int.mul_nonneg (by omega) (by omega)
    have h2 : 1 ≤ n * n := by
      have := Int.mul_le_mul hn_pos hn_pos (by decide) (by omega); omega
    have h3 : 1 ≤ n ^ 3 := by
      rw [hn3]; have := Int.mul_le_mul hn_pos h2 (by decide) (by omega); omega
    have h4 : 2 * b ≤ 2 * b * n ^ 3 := by
      have := Int.mul_le_mul_of_nonneg_left h3 (by omega : 0 ≤ 2 * b); omega
    omega
  · have hn_le : n ≤ 0 := by omega
    have h1 : 3 * m ^ 2 * n ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hn_le
    have h2 : n ^ 3 ≤ 0 := by
      rw [hn3]; exact Int.mul_nonpos_of_nonpos_of_nonneg hn_le hnn
    have h3 : 2 * b * n ^ 3 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) h2
    omega

/-- Decidable mod-9 check: for given residues `(b9, p9, q9)` modulo 9, verifies that NEITHER
    `j = 1` (`(u, v) = (p9, q9)`) NOR `j = 2` (`(u, v) = (p9^2 + 2 b9 q9^2, 2 p9 q9)`)
    can achieve `v * (m^3 + 6 b9 m n^2) + u * (3 m^2 n + 2 b9 n^3) ≡ b9 (mod 9)`. -/
def cosetMod9Blocked (b9 u v : Nat) : Bool :=
  (List.range 9).all fun m =>
    (List.range 9).all fun n =>
      let A := (m * m * m + 6 * b9 * m * n * n) % 9
      let B := (3 * m * m * n + 2 * b9 * n * n * n) % 9
      (v * A + u * B) % 9 != b9 % 9

def mod9KilledJ12 (b9 p9 q9 : Nat) : Bool :=
  let u2 := (p9 * p9 + 2 * b9 * q9 * q9) % 9
  let v2 := (2 * p9 * q9) % 9
  cosetMod9Blocked b9 p9 q9 && cosetMod9Blocked b9 u2 v2

private theorem all_range9_elim {f : Nat → Bool} (h : (List.range 9).all f = true)
    {k : Nat} (hk : k < 9) : f k = true := by
  have hmem : k ∈ List.range 9 := List.mem_range.mpr hk
  exact List.all_eq_true.mp h k hmem

private def M9 (x y : Int) : Prop := x % 9 = y % 9

private theorem m9_add {a b c d : Int} (h1 : M9 a b) (h2 : M9 c d) : M9 (a + c) (b + d) := by
  unfold M9 at *
  calc (a + c) % 9 = (a % 9 + c % 9) % 9 := Int.add_emod a c 9
    _ = (b % 9 + d % 9) % 9 := by rw [h1, h2]
    _ = (b + d) % 9 := (Int.add_emod b d 9).symm

private theorem m9_mul {a b c d : Int} (h1 : M9 a b) (h2 : M9 c d) : M9 (a * c) (b * d) := by
  unfold M9 at *
  calc (a * c) % 9 = (a % 9 * (c % 9)) % 9 := Int.mul_emod a c 9
    _ = (b % 9 * (d % 9)) % 9 := by rw [h1, h2]
    _ = (b * d) % 9 := (Int.mul_emod b d 9).symm

private theorem m9_refl (a : Int) : M9 a a := rfl

private theorem cosetMod9Blocked_sound {b u v m n : Int}
    (hchk : cosetMod9Blocked (b % 9).toNat (u % 9).toNat (v % 9).toNat = true) :
    (v * (m ^ 3 + 6 * b * m * n ^ 2) + u * (3 * m ^ 2 * n + 2 * b * n ^ 3)) % 9 ≠ b % 9 := by
  have hb0 : 0 ≤ b % 9 := Int.emod_nonneg b (by decide)
  have hu0 : 0 ≤ u % 9 := Int.emod_nonneg u (by decide)
  have hv0 : 0 ≤ v % 9 := Int.emod_nonneg v (by decide)
  have hm0 : 0 ≤ m % 9 := Int.emod_nonneg m (by decide)
  have hn0 : 0 ≤ n % 9 := Int.emod_nonneg n (by decide)
  have hm9 : (m % 9).toNat < 9 := by have := Int.emod_lt_of_pos m (by decide : (0 : Int) < 9); omega
  have hn9 : (n % 9).toNat < 9 := by have := Int.emod_lt_of_pos n (by decide : (0 : Int) < 9); omega
  have h1 := all_range9_elim (all_range9_elim hchk hm9) hn9
  simp only [bne_iff_ne, ne_eq] at h1
  let bN : Nat := (b % 9).toNat
  let uN : Nat := (u % 9).toNat
  let vN : Nat := (v % 9).toNat
  let mN : Nat := (m % 9).toNat
  let nN : Nat := (n % 9).toNat
  have hb9 : M9 b (bN : Int) := by unfold M9; omega
  have hu9 : M9 u (uN : Int) := by unfold M9; omega
  have hv9 : M9 v (vN : Int) := by unfold M9; omega
  have hm9' : M9 m (mN : Int) := by unfold M9; omega
  have hn9' : M9 n (nN : Int) := by unfold M9; omega
  have hpow2 : ∀ x : Int, x ^ 2 = x * x := fun x => by simp [Int.pow_succ, Int.pow_zero]
  have hpow3 : ∀ x : Int, x ^ 3 = x * x * x := fun x => by simp [Int.pow_succ, Int.pow_zero]
  have hM : M9 (v * (m ^ 3 + 6 * b * m * n ^ 2) + u * (3 * m ^ 2 * n + 2 * b * n ^ 3))
      ((vN : Int) * ((mN : Int) * mN * mN + 6 * bN * mN * (nN * nN)) +
       (uN : Int) * (3 * (mN * mN) * nN + 2 * bN * (nN * nN * nN))) := by
    rw [hpow3 m, hpow2 n, hpow2 m, hpow3 n]
    have hA1 := m9_mul (m9_mul hm9' hm9') hm9'
    have hA2 := m9_mul (m9_mul (m9_mul (m9_refl 6) hb9) hm9') (m9_mul hn9' hn9')
    have hB1 := m9_mul (m9_mul (m9_refl 3) (m9_mul hm9' hm9')) hn9'
    have hB2 := m9_mul (m9_mul (m9_refl 2) hb9) (m9_mul (m9_mul hn9' hn9') hn9')
    exact m9_add (m9_mul hv9 (m9_add hA1 hA2)) (m9_mul hu9 (m9_add hB1 hB2))
  unfold M9 at hM
  intro heq
  rw [heq] at hM
  have hcast : ((vN * ((mN * mN * mN + 6 * bN * mN * nN * nN) % 9) +
      uN * ((3 * mN * mN * nN + 2 * bN * nN * nN * nN) % 9)) % 9 : Nat) = bN % 9 := by
    have hLHS : (((vN : Int) * ((mN : Int) * mN * mN + 6 * bN * mN * (nN * nN)) +
        (uN : Int) * (3 * (mN * mN) * nN + 2 * bN * (nN * nN * nN))) % 9) = (bN : Int) % 9 := by
      have : b % 9 = (bN : Int) % 9 := by omega
      omega
    have hNatEq : ((vN * (mN * mN * mN + 6 * bN * mN * nN * nN) +
        uN * (3 * mN * mN * nN + 2 * bN * nN * nN * nN)) % 9 : Nat) = bN % 9 := by
      have h1' : (((vN * (mN * mN * mN + 6 * bN * mN * nN * nN) +
          uN * (3 * mN * mN * nN + 2 * bN * nN * nN * nN)) % 9 : Nat) : Int) =
          (((bN % 9 : Nat) : Int)) := by
        push_cast
        have hring : (vN : Int) * ((mN : Int) * mN * mN + 6 * bN * mN * nN * nN) +
            (uN : Int) * (3 * mN * mN * nN + 2 * bN * nN * nN * nN) =
            (vN : Int) * ((mN : Int) * mN * mN + 6 * bN * mN * (nN * nN)) +
            (uN : Int) * (3 * (mN * mN) * nN + 2 * bN * (nN * nN * nN)) := by grind
        rw [hring]; exact hLHS
      exact Int.ofNat.inj h1'
    have hmod_nat : (vN * ((mN * mN * mN + 6 * bN * mN * nN * nN) % 9) +
        uN * ((3 * mN * mN * nN + 2 * bN * nN * nN * nN) % 9)) % 9 =
        (vN * (mN * mN * mN + 6 * bN * mN * nN * nN) +
         uN * (3 * mN * mN * nN + 2 * bN * nN * nN * nN)) % 9 := by
      rw [Nat.add_mod, Nat.mul_mod vN, Nat.mod_mod, ← Nat.mul_mod vN,
          Nat.mul_mod uN, Nat.mod_mod, ← Nat.mul_mod uN, ← Nat.add_mod]
    rw [hmod_nat, hNatEq]
  exact h1 hcast

/-- **Universal Infinite-Family Criterion (`N(ε) = -1`)**:
    For ANY `(b, p, q)` modulo 9 with `3 ∤ b`, `p^2 - 2 b q^2 ≡ -1 (mod 9)`, and
    `p % 9 ∈ {2, 3, 6, 7}`, BOTH `j = 1` and `j = 2` cosets are blocked modulo 9! -/
theorem mod9KilledJ12_of_norm_neg_one :
    ∀ b9 p9 q9 : Nat, b9 < 9 → p9 < 9 → q9 < 9 →
      b9 % 3 ≠ 0 →
      (p9 * p9 + 1) % 9 = (2 * b9 * q9 * q9) % 9 →
      (p9 = 2 ∨ p9 = 3 ∨ p9 = 6 ∨ p9 = 7) →
      mod9KilledJ12 b9 p9 q9 = true := by
  have hcheck : (List.range 9).all (fun b9 =>
      (List.range 9).all (fun p9 =>
        (List.range 9).all (fun q9 =>
          if b9 % 3 != 0 && (p9 * p9 + 1) % 9 == (2 * b9 * q9 * q9) % 9 &&
             (p9 == 2 || p9 == 3 || p9 == 6 || p9 == 7) then
            mod9KilledJ12 b9 p9 q9
          else true))) = true := by decide
  intro b9 p9 q9 hb hp hq hb3 hnorm hp_set
  have h1 := all_range9_elim (all_range9_elim (all_range9_elim hcheck hb) hp) hq
  have hcond : (b9 % 3 != 0 && (p9 * p9 + 1) % 9 == (2 * b9 * q9 * q9) % 9 &&
      (p9 == 2 || p9 == 3 || p9 == 6 || p9 == 7)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨⟨hb3, hnorm⟩, by rcases hp_set with rfl | rfl | rfl | rfl <;> simp⟩
  simp [hcond] at h1
  exact h1

/-- **Universal Infinite-Family Criterion (`N(ε) = +1`, `b ≡ 2 (mod 3)`)**:
    For ANY `(b, p, q)` modulo 9 with `b ≡ 2 (mod 3)`, `p^2 - 2 b q^2 ≡ 1 (mod 9)`, and
    `q % 9 ∈ {3, 6}`, BOTH `j = 1` and `j = 2` cosets are blocked modulo 9!
    (Covers `b = 17` with `ε = 35 + 6√34`, `b = 89`, `b = 233`, `b = 281`, etc.) -/
theorem mod9KilledJ12_of_norm_pos_one_b2mod3 :
    ∀ b9 p9 q9 : Nat, b9 < 9 → p9 < 9 → q9 < 9 →
      b9 % 3 = 2 →
      (p9 * p9) % 9 = (2 * b9 * q9 * q9 + 1) % 9 →
      (q9 = 3 ∨ q9 = 6) →
      mod9KilledJ12 b9 p9 q9 = true := by
  have hcheck : (List.range 9).all (fun b9 =>
      (List.range 9).all (fun p9 =>
        (List.range 9).all (fun q9 =>
          if b9 % 3 == 2 && (p9 * p9) % 9 == (2 * b9 * q9 * q9 + 1) % 9 &&
             (q9 == 3 || q9 == 6) then
            mod9KilledJ12 b9 p9 q9
          else true))) = true := by decide
  intro b9 p9 q9 hb hp hq hb3 hnorm hq_set
  have h1 := all_range9_elim (all_range9_elim (all_range9_elim hcheck hb) hp) hq
  have hcond : (b9 % 3 == 2 && (p9 * p9) % 9 == (2 * b9 * q9 * q9 + 1) % 9 &&
      (q9 == 3 || q9 == 6)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨⟨hb3, hnorm⟩, by rcases hq_set with rfl | rfl <;> simp⟩
  simp [hcond] at h1
  exact h1

/-- **Main Parametric Infinite-Family Theorem**:
    Given ANY integer `b ≥ 1`, unit `ε = p + q √(2b)`, mod-9 certificate `mod9KilledJ12`,
    and a cube-descent witness `b * (X + √(2b)) = c * (m + n √(2b))^3` (`c ∈ {1, ε, ε^2}`),
    the endpoint equation `b^3 * t^2 = a^3 + 2` has NO integer solutions! -/
theorem b1_infinite_family_no_solution {b p q : Int} (hb : 1 ≤ b)
    (hmod9 : mod9KilledJ12 (b % 9).toNat (p % 9).toNat (q % 9).toNat = true)
    (hdescent : ∀ a t : Int, b ^ 3 * t ^ 2 = a ^ 3 + 2 →
      ∃ (c : UnitCoset) (m n : Int),
        Zs.scale b (⟨b ^ 2 * t, 1⟩ : Zs (2 * b)) = c.toZ ⟨p, q⟩ * (⟨m, n⟩ : Zs (2 * b)) ^ 3) :
    ∀ a t : Int, b ^ 3 * t ^ 2 ≠ a ^ 3 + 2 := by
  intro a t heq
  rcases hdescent a t heq with ⟨c, m, n, hscale⟩
  have hb_coord : b = (c.toZ (⟨p, q⟩ : Zs (2 * b)) * (⟨m, n⟩ : Zs (2 * b)) ^ 3).b := by
    have := congrArg Zs.b hscale
    simp only [Zs.scale] at this
    omega
  unfold mod9KilledJ12 at hmod9
  simp only [Bool.and_eq_true] at hmod9
  rcases hmod9 with ⟨hchk1, hchk2⟩
  cases c with
  | one =>
    have h0 : 3 * m ^ 2 * n + 2 * b * n ^ 3 = b := by
      simp only [UnitCoset.toZ, Zs.cube_eq, HMul.hMul, Mul.mul, Zs.mul, OfNat.ofNat, Zs.one] at hb_coord
      have h2 : m ^ 2 = m * m := by simp [Int.pow_succ, Int.pow_zero]
      have h3 : n ^ 3 = n * n * n := by simp [Int.pow_succ, Int.pow_zero]
      rw [h2, h3]; grind
    exact coset_zero_impossible hb h0
  | eps =>
    have h1 : q * (m ^ 3 + 6 * b * m * n ^ 2) + p * (3 * m ^ 2 * n + 2 * b * n ^ 3) = b := by
      simp only [UnitCoset.toZ, Zs.cube_eq, HMul.hMul, Mul.mul, Zs.mul] at hb_coord
      have hm2 : m ^ 2 = m * m := by simp [Int.pow_succ, Int.pow_zero]
      have hm3 : m ^ 3 = m * m * m := by simp [Int.pow_succ, Int.pow_zero]
      have hn2 : n ^ 2 = n * n := by simp [Int.pow_succ, Int.pow_zero]
      have hn3 : n ^ 3 = n * n * n := by simp [Int.pow_succ, Int.pow_zero]
      rw [hm2, hm3, hn2, hn3]; grind
    have hne := cosetMod9Blocked_sound (b := b) (u := p) (v := q) (m := m) (n := n) hchk1
    exact hne (congrArg (· % 9) h1)
  | eps2 =>
    let u2 : Int := p * p + 2 * b * q * q
    let v2 : Int := 2 * p * q
    have h2 : v2 * (m ^ 3 + 6 * b * m * n ^ 2) + u2 * (3 * m ^ 2 * n + 2 * b * n ^ 3) = b := by
      simp only [UnitCoset.toZ, Zs.cube_eq, HMul.hMul, Mul.mul, Zs.mul] at hb_coord
      have hm2 : m ^ 2 = m * m := by simp [Int.pow_succ, Int.pow_zero]
      have hm3 : m ^ 3 = m * m * m := by simp [Int.pow_succ, Int.pow_zero]
      have hn2 : n ^ 2 = n * n := by simp [Int.pow_succ, Int.pow_zero]
      have hn3 : n ^ 3 = n * n * n := by simp [Int.pow_succ, Int.pow_zero]
      rw [hm2, hm3, hn2, hn3]; grind
    have hu2_mod : (u2 % 9).toNat = ((p % 9).toNat * (p % 9).toNat +
        2 * (b % 9).toNat * (q % 9).toNat * (q % 9).toNat) % 9 := by
      have hb0 := Int.emod_nonneg b (by decide : (9 : Int) ≠ 0)
      have hp0 := Int.emod_nonneg p (by decide : (9 : Int) ≠ 0)
      have hq0 := Int.emod_nonneg q (by decide : (9 : Int) ≠ 0)
      have hu0 := Int.emod_nonneg u2 (by decide : (9 : Int) ≠ 0)
      have hM : M9 u2 (((p % 9).toNat : Int) * (p % 9).toNat +
          2 * ((b % 9).toNat : Int) * (q % 9).toNat * (q % 9).toNat) := by
        have hb9 : M9 b ((b % 9).toNat : Int) := by unfold M9; omega
        have hp9 : M9 p ((p % 9).toNat : Int) := by unfold M9; omega
        have hq9 : M9 q ((q % 9).toNat : Int) := by unfold M9; omega
        exact m9_add (m9_mul hp9 hp9) (m9_mul (m9_mul (m9_mul (m9_refl 2) hb9) hq9) hq9)
      unfold M9 at hM
      have hnat : ((u2 % 9).toNat : Int) = ((((p % 9).toNat * (p % 9).toNat +
          2 * (b % 9).toNat * (q % 9).toNat * (q % 9).toNat) % 9 : Nat) : Int) := by
        push_cast; omega
      exact Int.ofNat.inj hnat
    have hv2_mod : (v2 % 9).toNat = (2 * (p % 9).toNat * (q % 9).toNat) % 9 := by
      have hp0 := Int.emod_nonneg p (by decide : (9 : Int) ≠ 0)
      have hq0 := Int.emod_nonneg q (by decide : (9 : Int) ≠ 0)
      have hv0 := Int.emod_nonneg v2 (by decide : (9 : Int) ≠ 0)
      have hM : M9 v2 (2 * ((p % 9).toNat : Int) * (q % 9).toNat) := by
        have hp9 : M9 p ((p % 9).toNat : Int) := by unfold M9; omega
        have hq9 : M9 q ((q % 9).toNat : Int) := by unfold M9; omega
        exact m9_mul (m9_mul (m9_refl 2) hp9) hq9
      unfold M9 at hM
      have hnat : ((v2 % 9).toNat : Int) = (((2 * (p % 9).toNat * (q % 9).toNat) % 9 : Nat) : Int) := by
        push_cast; omega
      exact Int.ofNat.inj hnat
    rw [← hu2_mod, ← hv2_mod] at hchk2
    have hne := cosetMod9Blocked_sound (b := b) (u := u2) (v := v2) (m := m) (n := n) hchk2
    exact hne (congrArg (· % 9) h2)

/-! ### 5. Generic Pure-`Int` Cube Descent Engines (`L = 2` and `L = 3` Principal) -/

/-- Parity helper: if `b` is odd and `b^3 * t^2 = a^3 + 2`, then `a` is odd (hence `a ≠ 0`). -/
theorem a_odd_of_b1_eq {b a t : Int} (hb_odd : b % 2 = 1) (heq : b ^ 3 * t ^ 2 = a ^ 3 + 2) :
    a % 2 = 1 := by
  have hb3 : b ^ 3 = b * b * b := by simp [Int.pow_succ, Int.pow_zero]
  have ht2 : t ^ 2 = t * t := by simp [Int.pow_succ, Int.pow_zero]
  have ha3 : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
  rw [hb3, ht2, ha3] at heq
  have ha_mod : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha_mod with ha0 | ha1
  · exfalso
    have h8a : (a * a * a) % 8 = 0 := by
      have : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
      rcases this with ⟨k, rfl⟩
      have : (2 * k) * (2 * k) * (2 * k) = 8 * (k * k * k) := by grind
      rw [this]; omega
    have hmod8 : (b * b * b * (t * t)) % 8 = 2 := by omega
    have h1 : (b * b * b * (t * t)) % 8 = ((b % 8) * (b % 8) * (b % 8) * ((t % 8) * (t % 8))) % 8 := by
      have hm : ∀ x y : Int, (x * y) % 8 = ((x % 8) * (y % 8)) % 8 := fun x y => Int.mul_emod x y 8
      have h1' : (b * b) % 8 = ((b % 8) * (b % 8)) % 8 := hm b b
      have h2' : (b * b * b) % 8 = ((b % 8) * (b % 8) * (b % 8)) % 8 := by
        calc (b * b * b) % 8 = ((b * b) % 8 * (b % 8)) % 8 := hm (b * b) b
          _ = (((b % 8) * (b % 8)) % 8 * (b % 8)) % 8 := by rw [h1']
          _ = (((b % 8) * (b % 8)) % 8 * ((b % 8) % 8)) % 8 := by rw [Int.emod_emod]
          _ = ((b % 8) * (b % 8) * (b % 8)) % 8 := (hm ((b % 8) * (b % 8)) (b % 8)).symm
      have h3' : (t * t) % 8 = ((t % 8) * (t % 8)) % 8 := hm t t
      calc (b * b * b * (t * t)) % 8 = ((b * b * b) % 8 * ((t * t) % 8)) % 8 := hm (b * b * b) (t * t)
        _ = (((b % 8) * (b % 8) * (b % 8)) % 8 * (((t % 8) * (t % 8)) % 8)) % 8 := by rw [h2', h3']
        _ = ((b % 8) * (b % 8) * (b % 8) * ((t % 8) * (t % 8))) % 8 := (hm _ _).symm
    rw [h1] at hmod8
    have hrb : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
    have hrt : t % 8 = 0 ∨ t % 8 = 1 ∨ t % 8 = 2 ∨ t % 8 = 3 ∨
               t % 8 = 4 ∨ t % 8 = 5 ∨ t % 8 = 6 ∨ t % 8 = 7 := by omega
    rcases hrb with hb' | hb' | hb' | hb' <;>
    rcases hrt with ht' | ht' | ht' | ht' | ht' | ht' | ht' | ht' <;>
      simp [hb', ht'] at hmod8
  · exact ha1

/-- Generic `L = 2` cube-descent engine for `b^3 * t^2 = a^3 + 2` in `Z[sqrt(2b)]`
    (covers all primes `b ≡ 5 (mod 8)` with `h = 2`, such as `b = 5, 37, 61`). -/
theorem b1_descent_L2 {b : Int} (hb_pos : 2 ≤ b) (hb_odd : b % 2 = 1)
    (hb_sqfree : ∀ x : Int, b ∣ x * x → b ∣ x)
    (hno_norm_b : ∀ z : Zs (2 * b), Zs.norm z ≠ b ∧ Zs.norm z ≠ -b)
    (hgen : ∀ (N : Nat), 0 < N → ∀ X : Int, (N : Int) ∣ (X * X - 2 * b) →
      (∃ π : Zs (2 * b), (Zs.norm π).natAbs = N ∧ ∀ z : Zs (2 * b), InIdeal (2 * b) N X z → Zs.Dvd π z) ∨
      (∃ π : Zs (2 * b), (Zs.norm π).natAbs = 2 * N ∧
        ∀ z : Zs (2 * b), InIdeal (2 * b) N X z → Zs.Dvd π (Zs.scale 2 z)))
    (eps : Zs (2 * b))
    (hunit : ∀ u : Zs (2 * b), (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs (2 * b)), u = c.toZ eps * w ^ 3) :
    ∀ a t : Int, b ^ 3 * t ^ 2 = a ^ 3 + 2 →
      ∃ (c : UnitCoset) (m n : Int),
        Zs.scale b (⟨b ^ 2 * t, 1⟩ : Zs (2 * b)) = c.toZ eps * (⟨m, n⟩ : Zs (2 * b)) ^ 3 := by
  intro a t heq
  have ha_odd := a_odd_of_b1_eq hb_odd heq
  have ha_ne0 : a ≠ 0 := by intro h0; rw [h0] at ha_odd; exact absurd ha_odd (by decide)
  let X : Int := b ^ 2 * t
  have hXeq : X * X - 2 * b = b * (a * a * a) := by
    have hb2 : b ^ 2 = b * b := by simp [Int.pow_succ, Int.pow_zero]
    have hb3 : b ^ 3 = b * b * b := by simp [Int.pow_succ, Int.pow_zero]
    have ht2 : t ^ 2 = t * t := by simp [Int.pow_succ, Int.pow_zero]
    have ha3 : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
    rw [hb3, ht2, ha3] at heq
    dsimp only [X]; rw [hb2]; grind
  let N : Nat := a.natAbs
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (fun h => ha_ne0 (Int.natAbs_eq_zero.mp h))
  have hN_dvd_a : (N : Int) ∣ a := by
    rcases Int.natAbs_eq a with hpos | hneg
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
  have ha_sign : a = (N : Int) ∨ a = -(N : Int) := by
    rcases Int.natAbs_eq a with hpos | hneg
    · left; omega
    · right; omega
  have hN_dvd_X2 : (N : Int) ∣ (X * X - 2 * b) := by
    rcases hN_dvd_a with ⟨s, hs⟩
    refine ⟨b * s * a * a, ?_⟩
    rw [hXeq, hs]; grind
  let β : Zs (2 * b) := ⟨X, 1⟩
  have hnorm_β : Zs.norm β = b * a * a * a := by
    unfold Zs.norm β; grind
  have hβ_in : InIdeal (2 * b) N X β := ⟨0, by simp [β]⟩
  have hconj_β_b : ∀ z : Zs (2 * b), (z * Zs.conj β).b = -(z.a - X * z.b) := by
    intro z; simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj, β]; grind
  rcases hgen N hN_pos X hN_dvd_X2 with ⟨π, hnπ, hdiv⟩ | ⟨π, hnπ, hdiv⟩
  · -- Case 1: |norm π| = N ⇒ β = π^3 * β3 with |norm β3| = b, impossible by hno_norm_b!
    exfalso
    have hnπ_sign : Zs.norm π = a ∨ Zs.norm π = -a := by
      rcases Int.natAbs_eq (Zs.norm π) with hp | hn <;> rcases ha_sign with ha | ha <;> omega
    rcases hdiv β hβ_in with ⟨β1, hβ1⟩
    have hβ1_in : InIdeal (2 * b) N X β1 := by
      have hmul : Zs.norm π * (β1 * Zs.conj β).b = (b * a * a * a) * (Zs.conj π).b := by
        have h1 : Zs.conj π * (β * Zs.conj β) = Zs.conj π * ((π * β1) * Zs.conj β) := by rw [← hβ1]
        rw [Zs.mul_conj, Zs.scale_mul_right, Zs.mul_one, hnorm_β] at h1
        have h2 : Zs.conj π * ((π * β1) * Zs.conj β) = Zs.scale (Zs.norm π) (β1 * Zs.conj β) := by
          calc Zs.conj π * ((π * β1) * Zs.conj β) = (Zs.conj π * π) * (β1 * Zs.conj β) := by z_ring
            _ = Zs.scale (Zs.norm π) 1 * (β1 * Zs.conj β) := by rw [Zs.conj_mul_self]
            _ = Zs.scale (Zs.norm π) (β1 * Zs.conj β) := by rw [Zs.scale_mul_left, Zs.one_mul]
        rw [h2] at h1; exact (congrArg Zs.b h1).symm
      rw [hconj_β_b] at hmul
      rcases hN_dvd_a with ⟨s, hs⟩
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at hmul
        have hEq : -(β1.a - X * β1.b) = b * a * a * (Zs.conj π).b :=
          Int.eq_of_mul_eq_mul_left ha_ne0 (by grind)
        exact ⟨-b * s * a * (Zs.conj π).b, by rw [hs] at hEq; grind⟩
      · rw [hneg] at hmul
        have hEq : -(β1.a - X * β1.b) = -(b * a * a * (Zs.conj π).b) :=
          Int.eq_of_mul_eq_mul_left ha_ne0 (by grind)
        exact ⟨b * s * a * (Zs.conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β1 hβ1_in with ⟨β2, hβ2⟩
    have hβ2_in : InIdeal (2 * b) N X β2 := by
      have hmul : (Zs.norm π * Zs.norm π) * (β2 * Zs.conj β).b =
          (b * a * a * a) * (Zs.conj π * Zs.conj π).b := by
        have h1 : (Zs.conj π * Zs.conj π) * (β * Zs.conj β) =
            (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β) := by rw [← hβ2, ← hβ1]
        rw [Zs.mul_conj, Zs.scale_mul_right, Zs.mul_one, hnorm_β] at h1
        have h2 : (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β) =
            Zs.scale (Zs.norm π * Zs.norm π) (β2 * Zs.conj β) := by
          calc (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β)
              = (Zs.conj π * π) * ((Zs.conj π * π) * (β2 * Zs.conj β)) := by z_ring
            _ = Zs.scale (Zs.norm π) 1 * (Zs.scale (Zs.norm π) 1 * (β2 * Zs.conj β)) := by
                  rw [Zs.conj_mul_self]
            _ = Zs.scale (Zs.norm π * Zs.norm π) (β2 * Zs.conj β) := by
                  rw [Zs.scale_mul_left, Zs.one_mul, Zs.scale_mul_left, Zs.one_mul, Zs.scale_scale]
        rw [h2] at h1; exact (congrArg Zs.b h1).symm
      rw [hconj_β_b] at hmul
      have hsq : Zs.norm π * Zs.norm π = a * a := by rcases hnπ_sign with h | h <;> rw [h] <;> grind
      rw [hsq] at hmul
      have hEq : -(β2.a - X * β2.b) = b * a * (Zs.conj π * Zs.conj π).b :=
        Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero ha_ne0 ha_ne0) (by grind)
      rcases hN_dvd_a with ⟨s, hs⟩
      exact ⟨-b * s * (Zs.conj π * Zs.conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β2 hβ2_in with ⟨β3, hβ3⟩
    have hβ_eq : β = π * (π * (π * β3)) := by rw [hβ1, hβ2, hβ3]
    have hnorm3 : Zs.norm β3 = b ∨ Zs.norm β3 = -b := by
      have h1 := congrArg Zs.norm hβ_eq
      rw [hnorm_β, Zs.norm_mul, Zs.norm_mul, Zs.norm_mul] at h1
      have ha3_ne0 : a * a * a ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero ha_ne0 ha_ne0) ha_ne0
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at h1; left; exact (Int.eq_of_mul_eq_mul_left ha3_ne0 (by grind)).symm
      · rw [hneg] at h1; right; exact (Int.eq_of_mul_eq_mul_left ha3_ne0 (by grind)).symm
    rcases hnorm3 with h1 | h2
    · exact (hno_norm_b β3).1 h1
    · exact (hno_norm_b β3).2 h2
  · -- Case 2: |norm π| = 2 N ⇒ 8 β = π^3 * β3 with |norm β3| = 8 b ⇒ b * β = u * γ^3!
    have hnπ_sign : Zs.norm π = 2 * a ∨ Zs.norm π = -(2 * a) := by
      rcases Int.natAbs_eq (Zs.norm π) with hp | hn <;> rcases ha_sign with ha | ha <;> omega
    rcases hdiv β hβ_in with ⟨β1, hβ1⟩
    have hβ1_in : InIdeal (2 * b) N X β1 := by
      have hmul : Zs.norm π * (β1 * Zs.conj β).b = 2 * (b * a * a * a) * (Zs.conj π).b := by
        have h1 : Zs.conj π * (Zs.scale 2 β * Zs.conj β) = Zs.conj π * ((π * β1) * Zs.conj β) := by
          rw [← hβ1]
        rw [Zs.scale_mul_left, Zs.mul_conj, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one, hnorm_β] at h1
        have h2 : Zs.conj π * ((π * β1) * Zs.conj β) = Zs.scale (Zs.norm π) (β1 * Zs.conj β) := by
          calc Zs.conj π * ((π * β1) * Zs.conj β) = (Zs.conj π * π) * (β1 * Zs.conj β) := by z_ring
            _ = Zs.scale (Zs.norm π) 1 * (β1 * Zs.conj β) := by rw [Zs.conj_mul_self]
            _ = Zs.scale (Zs.norm π) (β1 * Zs.conj β) := by rw [Zs.scale_mul_left, Zs.one_mul]
        rw [h2] at h1; exact (congrArg Zs.b h1).symm
      rw [hconj_β_b] at hmul
      have h2a_ne0 : 2 * a ≠ 0 := by omega
      rcases hN_dvd_a with ⟨s, hs⟩
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at hmul
        have hEq : -(β1.a - X * β1.b) = b * a * a * (Zs.conj π).b :=
          Int.eq_of_mul_eq_mul_left h2a_ne0 (by grind)
        exact ⟨-b * s * a * (Zs.conj π).b, by rw [hs] at hEq; grind⟩
      · rw [hneg] at hmul
        have hEq : -(β1.a - X * β1.b) = -(b * a * a * (Zs.conj π).b) :=
          Int.eq_of_mul_eq_mul_left h2a_ne0 (by grind)
        exact ⟨b * s * a * (Zs.conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β1 hβ1_in with ⟨β2, hβ2⟩
    have hβ2_in : InIdeal (2 * b) N X β2 := by
      have hmul : (Zs.norm π * Zs.norm π) * (β2 * Zs.conj β).b =
          4 * (b * a * a * a) * (Zs.conj π * Zs.conj π).b := by
        have h4β : Zs.scale 4 β = π * (π * β2) := by
          calc Zs.scale 4 β = Zs.scale 2 (Zs.scale 2 β) := by rw [Zs.scale_scale]; rfl
            _ = Zs.scale 2 (π * β1) := by rw [hβ1]
            _ = π * Zs.scale 2 β1 := by rw [Zs.scale_mul_right]
            _ = π * (π * β2) := by rw [hβ2]
        have h1 : (Zs.conj π * Zs.conj π) * (Zs.scale 4 β * Zs.conj β) =
            (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β) := by rw [← h4β]
        rw [Zs.scale_mul_left, Zs.mul_conj, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one, hnorm_β] at h1
        have h2 : (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β) =
            Zs.scale (Zs.norm π * Zs.norm π) (β2 * Zs.conj β) := by
          calc (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β)
              = (Zs.conj π * π) * ((Zs.conj π * π) * (β2 * Zs.conj β)) := by z_ring
            _ = Zs.scale (Zs.norm π) 1 * (Zs.scale (Zs.norm π) 1 * (β2 * Zs.conj β)) := by
                  rw [Zs.conj_mul_self]
            _ = Zs.scale (Zs.norm π * Zs.norm π) (β2 * Zs.conj β) := by
                  rw [Zs.scale_mul_left, Zs.one_mul, Zs.scale_mul_left, Zs.one_mul, Zs.scale_scale]
        rw [h2] at h1; exact (congrArg Zs.b h1).symm
      rw [hconj_β_b] at hmul
      have hsq : Zs.norm π * Zs.norm π = 4 * a * a := by rcases hnπ_sign with h | h <;> rw [h] <;> grind
      rw [hsq] at hmul
      have h4a2_ne0 : 4 * a * a ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero (by decide) ha_ne0) ha_ne0
      have hEq : -(β2.a - X * β2.b) = b * a * (Zs.conj π * Zs.conj π).b :=
        Int.eq_of_mul_eq_mul_left h4a2_ne0 (by grind)
      rcases hN_dvd_a with ⟨s, hs⟩
      exact ⟨-b * s * (Zs.conj π * Zs.conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β2 hβ2_in with ⟨β3, hβ3⟩
    have h8β : Zs.scale 8 β = π ^ 3 * β3 := by
      calc Zs.scale 8 β = Zs.scale 2 (Zs.scale 2 (Zs.scale 2 β)) := by rw [Zs.scale_scale, Zs.scale_scale]; rfl
        _ = Zs.scale 2 (Zs.scale 2 (π * β1)) := by rw [hβ1]
        _ = Zs.scale 2 (π * Zs.scale 2 β1) := by rw [Zs.scale_mul_right]
        _ = Zs.scale 2 (π * (π * β2)) := by rw [hβ2]
        _ = π * (π * Zs.scale 2 β2) := by rw [Zs.scale_mul_right, Zs.scale_mul_right]
        _ = π * (π * (π * β3)) := by rw [hβ3]
        _ = π ^ 3 * β3 := by rw [Zs.cube_eq]; z_ring
    have hnorm3 : Zs.norm β3 = 8 * b ∨ Zs.norm β3 = -(8 * b) := by
      have h1 := congrArg Zs.norm h8β
      rw [Zs.norm_scale, hnorm_β, Zs.norm_mul, Zs.norm_cube] at h1
      have h8a3_ne0 : 8 * (a * a * a) ≠ 0 := by
        have := Int.mul_ne_zero (Int.mul_ne_zero ha_ne0 ha_ne0) ha_ne0; omega
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at h1; left; exact (Int.eq_of_mul_eq_mul_left h8a3_ne0 (by grind)).symm
      · rw [hneg] at h1; right; exact (Int.eq_of_mul_eq_mul_left h8a3_ne0 (by grind)).symm
    -- From |norm β3| = 8 b (b odd), 2 ∣ β3.a and 2 ∣ β3.b, so β3 = scale 2 β4 with |norm β4| = 2 b
    have hβ3_even : ∃ β4 : Zs (2 * b), β3 = Zs.scale 2 β4 ∧
        (Zs.norm β4 = 2 * b ∨ Zs.norm β4 = -(2 * b)) := by
      have h2a : β3.a % 2 = 0 := by
        unfold Zs.norm at hnorm3
        have h2d : (2 : Int) ∣ β3.a * β3.a := by
          rcases hnorm3 with h | h
          · exact ⟨b * (β3.b * β3.b) + 4 * b, by grind⟩
          · exact ⟨b * (β3.b * β3.b) - 4 * b, by grind⟩
        rcases h2d with ⟨m, hm⟩
        have hmod : (β3.a * β3.a) % 2 = 0 := by omega
        have hr : β3.a % 2 = 0 ∨ β3.a % 2 = 1 := by omega
        rcases hr with h0 | h1
        · exact h0
        · exfalso; rw [Int.mul_emod, h1] at hmod; exact absurd hmod (by decide)
      let xa := β3.a / 2
      have hxa : β3.a = 2 * xa := by omega
      have h2b : β3.b % 2 = 0 := by
        unfold Zs.norm at hnorm3; rw [hxa] at hnorm3
        have h2d : (2 : Int) ∣ b * (β3.b * β3.b) := by
          rcases hnorm3 with h | h
          · exact ⟨xa * xa - 2 * b, by grind⟩
          · exact ⟨xa * xa + 2 * b, by grind⟩
        rcases h2d with ⟨m, hm⟩
        have hmod : (b * (β3.b * β3.b)) % 2 = 0 := by omega
        have hr : β3.b % 2 = 0 ∨ β3.b % 2 = 1 := by omega
        rcases hr with h0 | h1
        · exact h0
        · exfalso
          have hbb : (β3.b * β3.b) % 2 = 1 := by rw [Int.mul_emod, h1]; decide
          rw [Int.mul_emod, hb_odd, hbb] at hmod
          exact absurd hmod (by decide)
      let yb := β3.b / 2
      have hyb : β3.b = 2 * yb := by omega
      refine ⟨⟨xa, yb⟩, by ext <;> simp only [Zs.scale, hxa, hyb], ?_⟩
      unfold Zs.norm at hnorm3 ⊢; rw [hxa, hyb] at hnorm3
      rcases hnorm3 with h | h
      · left; dsimp only; grind
      · right; dsimp only; grind
    rcases hβ3_even with ⟨β4, hβ3_eq, hnorm4⟩
    -- From |norm β4| = 2 b (b odd, sqfree), 2 b ∣ β4.a ⇒ β4 = ⟨0, 1⟩ * u with |norm u| = 1
    let sqrt2b : Zs (2 * b) := ⟨0, 1⟩
    have hβ4_unit : ∃ u : Zs (2 * b), β4 = sqrt2b * u ∧ (Zs.norm u = 1 ∨ Zs.norm u = -1) := by
      have h2_a : (2 : Int) ∣ β4.a := by
        unfold Zs.norm at hnorm4
        have h2d : (2 : Int) ∣ β4.a * β4.a := by
          rcases hnorm4 with h | h
          · exact ⟨b * (β4.b * β4.b) + b, by grind⟩
          · exact ⟨b * (β4.b * β4.b) - b, by grind⟩
        rcases h2d with ⟨m, hm⟩
        have hmod : (β4.a * β4.a) % 2 = 0 := by omega
        have hr : β4.a % 2 = 0 ∨ β4.a % 2 = 1 := by omega
        rcases hr with h0 | h1
        · exact Int.dvd_of_emod_eq_zero h0
        · exfalso; rw [Int.mul_emod, h1] at hmod; exact absurd hmod (by decide)
      have hb_a : b ∣ β4.a := by
        apply hb_sqfree
        unfold Zs.norm at hnorm4
        rcases hnorm4 with h | h
        · exact ⟨2 * (β4.b * β4.b) + 2, by grind⟩
        · exact ⟨2 * (β4.b * β4.b) - 2, by grind⟩
      rcases h2_a with ⟨k2, hk2⟩
      rcases hb_a with ⟨kb, hkb⟩
      have hkb_even : kb % 2 = 0 := by
        have hmod : (b * kb) % 2 = 0 := by
          have : b * kb = 2 * k2 := by omega
          omega
        rw [Int.mul_emod, hb_odd] at hmod; omega
      let k := kb / 2
      have hkb2 : kb = 2 * k := by omega
      have h2bk : β4.a = 2 * b * k := by rw [hkb, hkb2]; grind
      refine ⟨⟨β4.b, k⟩, ?_, ?_⟩
      · ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, sqrt2b] <;> grind
      · unfold Zs.norm at hnorm4 ⊢; rw [h2bk] at hnorm4
        have hb_ne0 : 2 * b ≠ 0 := by omega
        rcases hnorm4 with h | h
        · right; exact Int.eq_of_mul_eq_mul_left hb_ne0 (by grind)
        · left; exact Int.eq_of_mul_eq_mul_left hb_ne0 (by grind)
    rcases hβ4_unit with ⟨u, hβ4_eq, hnorm_u⟩
    have h4β : Zs.scale 4 β = π ^ 3 * (sqrt2b * u) := by
      apply Zs.scale_cancel (by decide : (2 : Int) ≠ 0)
      calc Zs.scale 2 (Zs.scale 4 β) = Zs.scale 8 β := by rw [Zs.scale_scale]; rfl
        _ = π ^ 3 * Zs.scale 2 β4 := by rw [h8β, hβ3_eq, Zs.scale_mul_right]
        _ = Zs.scale 2 (π ^ 3 * (sqrt2b * u)) := by rw [hβ4_eq, Zs.scale_mul_right]
    -- 2 ∣ π.a since 2 ∣ norm π, so π * sqrt2b = scale 2 γ
    have h2_πa : π.a % 2 = 0 := by
      have h2n : (2 : Int) ∣ Zs.norm π := by
        rcases hnπ_sign with h | h
        · exact ⟨a, h⟩
        · exact ⟨-a, by omega⟩
      rcases h2n with ⟨m, hm⟩
      unfold Zs.norm at hm
      have h2d : (2 : Int) ∣ π.a * π.a := ⟨b * (π.b * π.b) + m, by grind⟩
      rcases h2d with ⟨m', hm'⟩
      have hmod : (π.a * π.a) % 2 = 0 := by omega
      have hr : π.a % 2 = 0 ∨ π.a % 2 = 1 := by omega
      rcases hr with h0 | h1
      · exact h0
      · exfalso; rw [Int.mul_emod, h1] at hmod; exact absurd hmod (by decide)
    let γ : Zs (2 * b) := ⟨b * π.b, π.a / 2⟩
    have hγ : π * sqrt2b = Zs.scale 2 γ := by
      have hπa2 : π.a = 2 * (π.a / 2) := by omega
      ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.scale, sqrt2b, γ] <;> grind
    have hbβ : Zs.scale b β = u * γ ^ 3 := by
      apply Zs.scale_cancel (by decide : (8 : Int) ≠ 0)
      have hs_cube : sqrt2b ^ 3 = Zs.scale (2 * b) sqrt2b := by
        rw [Zs.cube_eq]; ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.scale, sqrt2b] <;> grind
      calc Zs.scale 8 (Zs.scale b β) = Zs.scale (2 * b) (Zs.scale 4 β) := by
            rw [Zs.scale_scale, Zs.scale_scale]; congr 1; grind
        _ = Zs.scale (2 * b) (π ^ 3 * (sqrt2b * u)) := by rw [h4β]
        _ = π ^ 3 * (Zs.scale (2 * b) sqrt2b * u) := by
              rw [← Zs.scale_mul_right, ← Zs.scale_mul_left]
        _ = π ^ 3 * (sqrt2b ^ 3 * u) := by rw [← hs_cube]
        _ = (π * sqrt2b) ^ 3 * u := by rw [Zs.mul_cube]; z_ring
        _ = (Zs.scale 2 γ) ^ 3 * u := by rw [hγ]
        _ = Zs.scale 8 (u * γ ^ 3) := by rw [Zs.scale_cube, Zs.scale_mul_left, Zs.mul_comm]; rfl
    rcases hunit u hnorm_u with ⟨c, w, hu_eq⟩
    refine ⟨c, (w * γ).a, (w * γ).b, ?_⟩
    rw [hbβ, hu_eq, Zs.mul_assoc, ← Zs.mul_cube]

/-- Generic `L = 3` principal-`P_b` cube-descent engine for `b^3 * t^2 = a^3 + 2` in `Z[sqrt(2b)]`
    (covers `b = 17`, `D = 34`, `π_17 = 17 + 3√34`, `ε = 35 + 6√34`, `L = 3`). -/
theorem b1_descent_L3_principal {b : Int} (hb_pos : 2 ≤ b) (hb_odd : b % 2 = 1)
    (hb_sqfree : ∀ x : Int, b ∣ x * x → b ∣ x)
    (piB eps : Zs (2 * b))
    (hpiB_a : b ∣ piB.a)
    (hpiB_norm : Zs.norm piB = -b)
    (hpiB_sq : piB * piB = Zs.scale b eps)
    (hno_norm_27b : ∀ z : Zs (2 * b), Zs.norm z ≠ 27 * b ∧ Zs.norm z ≠ -(27 * b))
    (hgen : ∀ (N : Nat), 0 < N → ∀ X : Int, (N : Int) ∣ (X * X - 2 * b) →
      (∃ π : Zs (2 * b), (Zs.norm π).natAbs = N ∧ ∀ z : Zs (2 * b), InIdeal (2 * b) N X z → Zs.Dvd π z) ∨
      (∃ π : Zs (2 * b), (Zs.norm π).natAbs = 3 * N ∧
        ∀ z : Zs (2 * b), InIdeal (2 * b) N X z → Zs.Dvd π (Zs.scale 3 z)))
    (hunit : ∀ u : Zs (2 * b), (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs (2 * b)), u = c.toZ eps * w ^ 3) :
    ∀ a t : Int, b ^ 3 * t ^ 2 = a ^ 3 + 2 →
      ∃ (c : UnitCoset) (m n : Int),
        Zs.scale b (⟨b ^ 2 * t, 1⟩ : Zs (2 * b)) = c.toZ eps * (⟨m, n⟩ : Zs (2 * b)) ^ 3 := by
  intro a t heq
  have ha_odd := a_odd_of_b1_eq hb_odd heq
  have ha_ne0 : a ≠ 0 := by intro h0; rw [h0] at ha_odd; exact absurd ha_odd (by decide)
  let X : Int := b ^ 2 * t
  have hXeq : X * X - 2 * b = b * (a * a * a) := by
    have hb2 : b ^ 2 = b * b := by simp [Int.pow_succ, Int.pow_zero]
    have hb3 : b ^ 3 = b * b * b := by simp [Int.pow_succ, Int.pow_zero]
    have ht2 : t ^ 2 = t * t := by simp [Int.pow_succ, Int.pow_zero]
    have ha3 : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
    rw [hb3, ht2, ha3] at heq; dsimp only [X]; rw [hb2]; grind
  let N : Nat := a.natAbs
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (fun h => ha_ne0 (Int.natAbs_eq_zero.mp h))
  have hN_dvd_a : (N : Int) ∣ a := by
    rcases Int.natAbs_eq a with hpos | hneg
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
  have ha_sign : a = (N : Int) ∨ a = -(N : Int) := by
    rcases Int.natAbs_eq a with hpos | hneg
    · left; omega
    · right; omega
  have hN_dvd_X2 : (N : Int) ∣ (X * X - 2 * b) := by
    rcases hN_dvd_a with ⟨s, hs⟩
    refine ⟨b * s * a * a, ?_⟩; rw [hXeq, hs]; grind
  let β : Zs (2 * b) := ⟨X, 1⟩
  have hnorm_β : Zs.norm β = b * a * a * a := by unfold Zs.norm β; grind
  have hβ_in : InIdeal (2 * b) N X β := ⟨0, by simp [β]⟩
  have hconj_β_b : ∀ z : Zs (2 * b), (z * Zs.conj β).b = -(z.a - X * z.b) := by
    intro z; simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj, β]; grind
  rcases hgen N hN_pos X hN_dvd_X2 with ⟨π, hnπ, hdiv⟩ | ⟨π, hnπ, hdiv⟩
  · -- Case 1: |norm π| = N ⇒ β = π^3 * β3 with |norm β3| = b ⇒ scale b β = (eps * u) * γ^3!
    have hnπ_sign : Zs.norm π = a ∨ Zs.norm π = -a := by
      rcases Int.natAbs_eq (Zs.norm π) with hp | hn <;> rcases ha_sign with ha | ha <;> omega
    rcases hdiv β hβ_in with ⟨β1, hβ1⟩
    have hβ1_in : InIdeal (2 * b) N X β1 := by
      have hmul : Zs.norm π * (β1 * Zs.conj β).b = (b * a * a * a) * (Zs.conj π).b := by
        have h1 : Zs.conj π * (β * Zs.conj β) = Zs.conj π * ((π * β1) * Zs.conj β) := by rw [← hβ1]
        rw [Zs.mul_conj, Zs.scale_mul_right, Zs.mul_one, hnorm_β] at h1
        have h2 : Zs.conj π * ((π * β1) * Zs.conj β) = Zs.scale (Zs.norm π) (β1 * Zs.conj β) := by
          calc Zs.conj π * ((π * β1) * Zs.conj β) = (Zs.conj π * π) * (β1 * Zs.conj β) := by z_ring
            _ = Zs.scale (Zs.norm π) 1 * (β1 * Zs.conj β) := by rw [Zs.conj_mul_self]
            _ = Zs.scale (Zs.norm π) (β1 * Zs.conj β) := by rw [Zs.scale_mul_left, Zs.one_mul]
        rw [h2] at h1; exact (congrArg Zs.b h1).symm
      rw [hconj_β_b] at hmul
      rcases hN_dvd_a with ⟨s, hs⟩
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at hmul
        have hEq : -(β1.a - X * β1.b) = b * a * a * (Zs.conj π).b :=
          Int.eq_of_mul_eq_mul_left ha_ne0 (by grind)
        exact ⟨-b * s * a * (Zs.conj π).b, by rw [hs] at hEq; grind⟩
      · rw [hneg] at hmul
        have hEq : -(β1.a - X * β1.b) = -(b * a * a * (Zs.conj π).b) :=
          Int.eq_of_mul_eq_mul_left ha_ne0 (by grind)
        exact ⟨b * s * a * (Zs.conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β1 hβ1_in with ⟨β2, hβ2⟩
    have hβ2_in : InIdeal (2 * b) N X β2 := by
      have hmul : (Zs.norm π * Zs.norm π) * (β2 * Zs.conj β).b =
          (b * a * a * a) * (Zs.conj π * Zs.conj π).b := by
        have h1 : (Zs.conj π * Zs.conj π) * (β * Zs.conj β) =
            (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β) := by rw [← hβ2, ← hβ1]
        rw [Zs.mul_conj, Zs.scale_mul_right, Zs.mul_one, hnorm_β] at h1
        have h2 : (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β) =
            Zs.scale (Zs.norm π * Zs.norm π) (β2 * Zs.conj β) := by
          calc (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β)
              = (Zs.conj π * π) * ((Zs.conj π * π) * (β2 * Zs.conj β)) := by z_ring
            _ = Zs.scale (Zs.norm π) 1 * (Zs.scale (Zs.norm π) 1 * (β2 * Zs.conj β)) := by
                  rw [Zs.conj_mul_self]
            _ = Zs.scale (Zs.norm π * Zs.norm π) (β2 * Zs.conj β) := by
                  rw [Zs.scale_mul_left, Zs.one_mul, Zs.scale_mul_left, Zs.one_mul, Zs.scale_scale]
        rw [h2] at h1; exact (congrArg Zs.b h1).symm
      rw [hconj_β_b] at hmul
      have hsq : Zs.norm π * Zs.norm π = a * a := by rcases hnπ_sign with h | h <;> rw [h] <;> grind
      rw [hsq] at hmul
      have hEq : -(β2.a - X * β2.b) = b * a * (Zs.conj π * Zs.conj π).b :=
        Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero ha_ne0 ha_ne0) (by grind)
      rcases hN_dvd_a with ⟨s, hs⟩
      exact ⟨-b * s * (Zs.conj π * Zs.conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β2 hβ2_in with ⟨β3, hβ3⟩
    have hβ_eq : β = π ^ 3 * β3 := by rw [hβ1, hβ2, hβ3, Zs.cube_eq]; z_ring
    have hnorm3 : Zs.norm β3 = b ∨ Zs.norm β3 = -b := by
      have h1 := congrArg Zs.norm hβ_eq
      rw [hnorm_β, Zs.norm_mul, Zs.norm_cube] at h1
      have ha3_ne0 : a * a * a ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero ha_ne0 ha_ne0) ha_ne0
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at h1; left; exact (Int.eq_of_mul_eq_mul_left ha3_ne0 (by grind)).symm
      · rw [hneg] at h1; right; exact (Int.eq_of_mul_eq_mul_left ha3_ne0 (by grind)).symm
    -- From |norm β3| = b, b ∣ β3.a; since b ∣ piB.a, β3 * Zs.conj piB = scale b u with |norm u| = 1
    have hb_β3a : b ∣ β3.a := by
      apply hb_sqfree
      unfold Zs.norm at hnorm3
      rcases hnorm3 with h | h
      · exact ⟨2 * (β3.b * β3.b) + 1, by grind⟩
      · exact ⟨2 * (β3.b * β3.b) - 1, by grind⟩
    rcases hb_β3a with ⟨k3, hk3⟩
    rcases hpiB_a with ⟨kp, hkp⟩
    let u : Zs (2 * b) := ⟨b * k3 * kp - 2 * β3.b * piB.b, β3.b * kp - k3 * piB.b⟩
    have hβ3_prod : β3 * Zs.conj piB = Zs.scale b u := by
      ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj, Zs.scale, u] <;> rw [hk3, hkp] <;> grind
    have hnorm_u : Zs.norm u = 1 ∨ Zs.norm u = -1 := by
      have h1 := congrArg Zs.norm hβ3_prod
      rw [Zs.norm_mul, Zs.norm_conj, hpiB_norm, Zs.norm_scale] at h1
      have hb2_ne0 : b * b ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
      rcases hnorm3 with h | h
      · rw [h] at h1; right; exact (Int.eq_of_mul_eq_mul_left hb2_ne0 (by grind)).symm
      · rw [h] at h1; left; exact (Int.eq_of_mul_eq_mul_left hb2_ne0 (by grind)).symm
    -- β3 * conj(piB) = b * u ⇒ -b * β3 = b * (piB * u) ⇒ β3 = -piB * u
    have hβ3_eq : β3 = -(piB * u) := by
      apply Zs.scale_cancel (by omega : b ≠ 0)
      calc Zs.scale b β3 = -(Zs.scale (-b) β3) := by z_ring
        _ = -(β3 * Zs.scale (Zs.norm piB) 1) := by
              rw [hpiB_norm, Zs.scale_mul_right, Zs.mul_one]
        _ = -((β3 * Zs.conj piB) * piB) := by rw [← Zs.conj_mul_self, Zs.mul_assoc]
        _ = -(Zs.scale b u * piB) := by rw [hβ3_prod]
        _ = Zs.scale b (-(piB * u)) := by z_ring
    -- Now multiply by b: b * β3 = -b * piB * u = ... wait: piB^2 = b * eps!
    -- So eps * (b * β3) = -(piB * piB) * piB * u = -piB^3 * u!
    -- Even better: piB^2 = b * eps ⇒ conj(piB)^2 = b * conj(eps) ⇒ b * piB = piB^3 * epsInv!
    have heps_norm : Zs.norm eps = 1 := by
      have h1 := congrArg Zs.norm hpiB_sq
      rw [Zs.norm_mul, hpiB_norm, Zs.norm_scale] at h1
      have hb2_ne0 : b * b ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
      exact (Int.eq_of_mul_eq_mul_left hb2_ne0 (by grind)).symm
    have hpiB_cube : Zs.scale b piB = piB ^ 3 * Zs.conj eps := by
      have h1 : eps * Zs.conj eps = 1 := by rw [Zs.mul_conj, heps_norm]; z_ring
      calc Zs.scale b piB = Zs.scale b (piB * (eps * Zs.conj eps)) := by rw [h1, Zs.mul_one]
        _ = (Zs.scale b eps * piB) * Zs.conj eps := by z_ring
        _ = ((piB * piB) * piB) * Zs.conj eps := by rw [← hpiB_sq]
        _ = piB ^ 3 * Zs.conj eps := by rw [Zs.cube_eq]
    have hbβ : Zs.scale b β = (-(Zs.conj eps * u)) * (π * piB) ^ 3 := by
      calc Zs.scale b β = Zs.scale b (π ^ 3 * (-(piB * u))) := by rw [hβ_eq, hβ3_eq]
        _ = π ^ 3 * (-(Zs.scale b piB * u)) := by z_ring
        _ = π ^ 3 * (-((piB ^ 3 * Zs.conj eps) * u)) := by rw [hpiB_cube]
        _ = (-(Zs.conj eps * u)) * (π ^ 3 * piB ^ 3) := by z_ring
        _ = (-(Zs.conj eps * u)) * (π * piB) ^ 3 := by rw [Zs.mul_cube]
    have hnorm_u' : Zs.norm (-(Zs.conj eps * u)) = 1 ∨ Zs.norm (-(Zs.conj eps * u)) = -1 := by
      rw [Zs.norm_neg, Zs.norm_mul, Zs.norm_conj, heps_norm]
      rcases hnorm_u with h | h <;> simp [h]
    rcases hunit (-(Zs.conj eps * u)) hnorm_u' with ⟨c, w, hu_eq⟩
    refine ⟨c, (w * (π * piB)).a, (w * (π * piB)).b, ?_⟩
    rw [hbβ, hu_eq, Zs.mul_assoc, ← Zs.mul_cube]
  · -- Case 2: |norm π| = 3 N ⇒ 27 β = π^3 * β3 with |norm β3| = 27 b, impossible by hno_norm_27b!
    exfalso
    have hnπ_sign : Zs.norm π = 3 * a ∨ Zs.norm π = -(3 * a) := by
      rcases Int.natAbs_eq (Zs.norm π) with hp | hn <;> rcases ha_sign with ha | ha <;> omega
    rcases hdiv β hβ_in with ⟨β1, hβ1⟩
    have hβ1_in : InIdeal (2 * b) N X β1 := by
      have hmul : Zs.norm π * (β1 * Zs.conj β).b = 3 * (b * a * a * a) * (Zs.conj π).b := by
        have h1 : Zs.conj π * (Zs.scale 3 β * Zs.conj β) = Zs.conj π * ((π * β1) * Zs.conj β) := by
          rw [← hβ1]
        rw [Zs.scale_mul_left, Zs.mul_conj, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one, hnorm_β] at h1
        have h2 : Zs.conj π * ((π * β1) * Zs.conj β) = Zs.scale (Zs.norm π) (β1 * Zs.conj β) := by
          calc Zs.conj π * ((π * β1) * Zs.conj β) = (Zs.conj π * π) * (β1 * Zs.conj β) := by z_ring
            _ = Zs.scale (Zs.norm π) 1 * (β1 * Zs.conj β) := by rw [Zs.conj_mul_self]
            _ = Zs.scale (Zs.norm π) (β1 * Zs.conj β) := by rw [Zs.scale_mul_left, Zs.one_mul]
        rw [h2] at h1; exact (congrArg Zs.b h1).symm
      rw [hconj_β_b] at hmul
      have h3a_ne0 : 3 * a ≠ 0 := by omega
      rcases hN_dvd_a with ⟨s, hs⟩
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at hmul
        have hEq : -(β1.a - X * β1.b) = b * a * a * (Zs.conj π).b :=
          Int.eq_of_mul_eq_mul_left h3a_ne0 (by grind)
        exact ⟨-b * s * a * (Zs.conj π).b, by rw [hs] at hEq; grind⟩
      · rw [hneg] at hmul
        have hEq : -(β1.a - X * β1.b) = -(b * a * a * (Zs.conj π).b) :=
          Int.eq_of_mul_eq_mul_left h3a_ne0 (by grind)
        exact ⟨b * s * a * (Zs.conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β1 hβ1_in with ⟨β2, hβ2⟩
    have hβ2_in : InIdeal (2 * b) N X β2 := by
      have hmul : (Zs.norm π * Zs.norm π) * (β2 * Zs.conj β).b =
          9 * (b * a * a * a) * (Zs.conj π * Zs.conj π).b := by
        have h9β : Zs.scale 9 β = π * (π * β2) := by
          calc Zs.scale 9 β = Zs.scale 3 (Zs.scale 3 β) := by rw [Zs.scale_scale]; rfl
            _ = Zs.scale 3 (π * β1) := by rw [hβ1]
            _ = π * Zs.scale 3 β1 := by rw [Zs.scale_mul_right]
            _ = π * (π * β2) := by rw [hβ2]
        have h1 : (Zs.conj π * Zs.conj π) * (Zs.scale 9 β * Zs.conj β) =
            (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β) := by rw [← h9β]
        rw [Zs.scale_mul_left, Zs.mul_conj, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one, hnorm_β] at h1
        have h2 : (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β) =
            Zs.scale (Zs.norm π * Zs.norm π) (β2 * Zs.conj β) := by
          calc (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β)
              = (Zs.conj π * π) * ((Zs.conj π * π) * (β2 * Zs.conj β)) := by z_ring
            _ = Zs.scale (Zs.norm π) 1 * (Zs.scale (Zs.norm π) 1 * (β2 * Zs.conj β)) := by
                  rw [Zs.conj_mul_self]
            _ = Zs.scale (Zs.norm π * Zs.norm π) (β2 * Zs.conj β) := by
                  rw [Zs.scale_mul_left, Zs.one_mul, Zs.scale_mul_left, Zs.one_mul, Zs.scale_scale]
        rw [h2] at h1; exact (congrArg Zs.b h1).symm
      rw [hconj_β_b] at hmul
      have hsq : Zs.norm π * Zs.norm π = 9 * a * a := by rcases hnπ_sign with h | h <;> rw [h] <;> grind
      rw [hsq] at hmul
      have h9a2_ne0 : 9 * a * a ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero (by decide) ha_ne0) ha_ne0
      have hEq : -(β2.a - X * β2.b) = b * a * (Zs.conj π * Zs.conj π).b :=
        Int.eq_of_mul_eq_mul_left h9a2_ne0 (by grind)
      rcases hN_dvd_a with ⟨s, hs⟩
      exact ⟨-b * s * (Zs.conj π * Zs.conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β2 hβ2_in with ⟨β3, hβ3⟩
    have h27β : Zs.scale 27 β = π ^ 3 * β3 := by
      calc Zs.scale 27 β = Zs.scale 3 (Zs.scale 3 (Zs.scale 3 β)) := by
              rw [Zs.scale_scale, Zs.scale_scale]; rfl
        _ = Zs.scale 3 (Zs.scale 3 (π * β1)) := by rw [hβ1]
        _ = Zs.scale 3 (π * Zs.scale 3 β1) := by rw [Zs.scale_mul_right]
        _ = Zs.scale 3 (π * (π * β2)) := by rw [hβ2]
        _ = π * (π * Zs.scale 3 β2) := by rw [Zs.scale_mul_right, Zs.scale_mul_right]
        _ = π * (π * (π * β3)) := by rw [hβ3]
        _ = π ^ 3 * β3 := by rw [Zs.cube_eq]; z_ring
    have hnorm3 : Zs.norm β3 = 27 * b ∨ Zs.norm β3 = -(27 * b) := by
      have h1 := congrArg Zs.norm h27β
      rw [Zs.norm_scale, hnorm_β, Zs.norm_mul, Zs.norm_cube] at h1
      have h27a3_ne0 : 27 * (a * a * a) ≠ 0 := by
        have := Int.mul_ne_zero (Int.mul_ne_zero ha_ne0 ha_ne0) ha_ne0; omega
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at h1; left; exact (Int.eq_of_mul_eq_mul_left h27a3_ne0 (by grind)).symm
      · rw [hneg] at h1; right; exact (Int.eq_of_mul_eq_mul_left h27a3_ne0 (by grind)).symm
    rcases hnorm3 with h1 | h2
    · exact (hno_norm_27b β3).1 h1
    · exact (hno_norm_27b β3).2 h2


/-! ### 6. Generic Unit Descent Helpers & Concrete Unconditional Closures (`b = 17, 37, 61, 5`) -/

/-- Generic unit descent helper when `N(ε) = -1` (`p^2 - D q^2 = -1`, `q^2 < 2 p`). -/
private theorem unit_pos_descent_neg {D p q : Int} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hnorm : p * p - D * (q * q) = -1) (hq_lt : q * q < 2 * p) :
    ∀ u : Zs D, (Zs.norm u = 1 ∨ Zs.norm u = -1) → 0 < u.a → 0 < u.b →
      (u * (⟨-p, q⟩ : Zs D)).b.natAbs < u.b.natAbs := by
  intro u hu ha hb
  have hsq : u.a * u.a = D * (u.b * u.b) + 1 ∨ u.a * u.a = D * (u.b * u.b) - 1 := by
    unfold Zs.norm at hu
    rcases hu with h | h
    · left; omega
    · right; omega
  have hb2 : 1 ≤ u.b * u.b := Int.mul_le_mul hb hb (by decide) (by omega)
  have hq2_pos : 0 < q * q := Int.mul_pos hq hq
  have h2pb2 : q * q < 2 * p * (u.b * u.b) := by
    have h1 : 2 * p ≤ 2 * p * (u.b * u.b) := by
      have := Int.mul_le_mul_of_nonneg_left hb2 (by omega : 0 ≤ 2 * p); omega
    omega
  have hlow : (p - 1) * u.b < q * u.a := by
    by_cases h : q * u.a ≤ (p - 1) * u.b
    · exfalso
      have hsq_le := Int.mul_le_mul h h (by have := Int.mul_pos hq ha; omega) (by
        have := Int.mul_nonneg (by omega : 0 ≤ p - 1) (by omega : 0 ≤ u.b); omega)
      have hqa2 : (q * u.a) * (q * u.a) = (p * p + 1) * (u.b * u.b) + q * q ∨
                  (q * u.a) * (q * u.a) = (p * p + 1) * (u.b * u.b) - q * q := by
        rcases hsq with hs | hs
        · left; grind
        · right; grind
      have hpm : ((p - 1) * u.b) * ((p - 1) * u.b) = (p * p + 1) * (u.b * u.b) - 2 * p * (u.b * u.b) := by grind
      rcases hqa2 with h1 | h1
      · rw [h1, hpm] at hsq_le; omega
      · rw [h1, hpm] at hsq_le; omega
    · omega
  have hhigh : q * u.a < (p + 1) * u.b := by
    by_cases h : (p + 1) * u.b ≤ q * u.a
    · exfalso
      have hsq_le := Int.mul_le_mul h h (by
        have := Int.mul_nonneg (by omega : 0 ≤ p + 1) (by omega : 0 ≤ u.b); omega)
        (by have := Int.mul_pos hq ha; omega)
      have hqa2 : (q * u.a) * (q * u.a) = (p * p + 1) * (u.b * u.b) + q * q ∨
                  (q * u.a) * (q * u.a) = (p * p + 1) * (u.b * u.b) - q * q := by
        rcases hsq with hs | hs
        · left; grind
        · right; grind
      have hpp : ((p + 1) * u.b) * ((p + 1) * u.b) = (p * p + 1) * (u.b * u.b) + 2 * p * (u.b * u.b) := by grind
      rcases hqa2 with h1 | h1
      · rw [h1, hpp] at hsq_le; omega
      · rw [h1, hpp] at hsq_le; omega
    · omega
  have hb_eq : (u * (⟨-p, q⟩ : Zs D)).b = q * u.a - p * u.b := by
    simp only [HMul.hMul, Mul.mul, Zs.mul]; grind
  have hpm_b : (p - 1) * u.b = p * u.b - u.b := by grind
  have hpp_b : (p + 1) * u.b = p * u.b + u.b := by grind
  rw [hb_eq]; omega

/-- Generic unit descent helper when `N(ε) = +1` (`p^2 - D q^2 = 1`, `q^2 + 2 < 2 p`). -/
private theorem unit_pos_descent_pos {D p q : Int} (hp : 2 ≤ p) (hq : 1 ≤ q)
    (hnorm : p * p - D * (q * q) = 1) (hq_lt : q * q + 2 < 2 * p) :
    ∀ u : Zs D, (Zs.norm u = 1 ∨ Zs.norm u = -1) → 0 < u.a → 0 < u.b →
      (u * (⟨p, -q⟩ : Zs D)).b.natAbs < u.b.natAbs := by
  intro u hu ha hb
  have hsq : u.a * u.a = D * (u.b * u.b) + 1 ∨ u.a * u.a = D * (u.b * u.b) - 1 := by
    unfold Zs.norm at hu
    rcases hu with h | h
    · left; omega
    · right; omega
  have hb2 : 1 ≤ u.b * u.b := Int.mul_le_mul hb hb (by decide) (by omega)
  have hq2_pos : 0 < q * q := Int.mul_pos hq hq
  have h2pb2 : q * q + 2 * (u.b * u.b) < 2 * p * (u.b * u.b) := by
    have h1 : (2 * p - 2) ≤ (2 * p - 2) * (u.b * u.b) := by
      have := Int.mul_le_mul_of_nonneg_left hb2 (by omega : 0 ≤ 2 * p - 2); omega
    have h2 : (2 * p - 2) * (u.b * u.b) = 2 * p * (u.b * u.b) - 2 * (u.b * u.b) := by grind
    omega
  have hlow : (p - 1) * u.b < q * u.a := by
    by_cases h : q * u.a ≤ (p - 1) * u.b
    · exfalso
      have hsq_le := Int.mul_le_mul h h (by have := Int.mul_pos hq ha; omega) (by
        have := Int.mul_nonneg (by omega : 0 ≤ p - 1) (by omega : 0 ≤ u.b); omega)
      have hqa2 : (q * u.a) * (q * u.a) = (p * p - 1) * (u.b * u.b) + q * q ∨
                  (q * u.a) * (q * u.a) = (p * p - 1) * (u.b * u.b) - q * q := by
        rcases hsq with hs | hs
        · left; grind
        · right; grind
      have hpm : ((p - 1) * u.b) * ((p - 1) * u.b) = (p * p - 1) * (u.b * u.b) + 2 * (u.b * u.b) - 2 * p * (u.b * u.b) := by grind
      rcases hqa2 with h1 | h1
      · rw [h1, hpm] at hsq_le; omega
      · rw [h1, hpm] at hsq_le; omega
    · omega
  have hhigh : q * u.a < (p + 1) * u.b := by
    by_cases h : (p + 1) * u.b ≤ q * u.a
    · exfalso
      have hsq_le := Int.mul_le_mul h h (by
        have := Int.mul_nonneg (by omega : 0 ≤ p + 1) (by omega : 0 ≤ u.b); omega)
        (by have := Int.mul_pos hq ha; omega)
      have hqa2 : (q * u.a) * (q * u.a) = (p * p - 1) * (u.b * u.b) + q * q ∨
                  (q * u.a) * (q * u.a) = (p * p - 1) * (u.b * u.b) - q * q := by
        rcases hsq with hs | hs
        · left; grind
        · right; grind
      have hpp : ((p + 1) * u.b) * ((p + 1) * u.b) = (p * p - 1) * (u.b * u.b) + 2 * (u.b * u.b) + 2 * p * (u.b * u.b) := by grind
      rcases hqa2 with h1 | h1
      · rw [h1, hpp] at hsq_le; omega
      · rw [h1, hpp] at hsq_le; omega
    · omega
  have hb_eq : (u * (⟨p, -q⟩ : Zs D)).b = p * u.b - q * u.a := by
    simp only [HMul.hMul, Mul.mul, Zs.mul]; grind
  have hpm_b : (p - 1) * u.b = p * u.b - u.b := by grind
  have hpp_b : (p + 1) * u.b = p * u.b + u.b := by grind
  rw [hb_eq]; omega

/-- Decidable prime-divides-square helper for concrete small primes `p`. -/
private theorem sqfree_of_mod_check (p : Int) (hp : 0 < p)
    (hchk : (List.range p.toNat).all (fun r => (r * r) % p.toNat != 0 || r == 0) = true) :
    ∀ x : Int, p ∣ x * x → p ∣ x := by
  intro x ⟨k, hk⟩
  have hr0 : 0 ≤ x % p := Int.emod_nonneg x (by omega)
  have hr_lt : (x % p).toNat < p.toNat := by
    have := Int.emod_lt_of_pos x hp; omega
  have hmem : (x % p).toNat ∈ List.range p.toNat := List.mem_range.mpr hr_lt
  have h1 := List.all_eq_true.mp hchk (x % p).toNat hmem
  simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
  have hmod0 : ((x % p).toNat * (x % p).toNat) % p.toNat = 0 := by
    have h2 : (x * x) % p = 0 := by rw [hk, Int.mul_emod_right]
    have h3 : ((x % p) * (x % p)) % p = 0 := by
      rw [← Int.mul_emod]; exact h2
    have h4 : ((((x % p).toNat * (x % p).toNat) % p.toNat : Nat) : Int) = 0 := by
      push_cast
      have hxp : ((x % p).toNat : Int) = x % p := by omega
      have hpp : (p.toNat : Int) = p := by omega
      rw [hxp, hpp]; exact h3
    exact Int.ofNat.inj h4
  rcases h1 with hne | h0
  · exact absurd hmod0 hne
  · exact Int.dvd_of_emod_eq_zero (by omega)

/-- Decidable helper: `∀ r : Int, r * r ≠ D` when `m^2 < D < (m+1)^2`. -/
private theorem not_sq_between {D m : Int} (hm : 0 ≤ m)
    (hlo : m * m < D) (hhi : D < (m + 1) * (m + 1)) : ∀ r : Int, r * r ≠ D := by
  intro r hr
  have hna : ((r.natAbs : Int) * (r.natAbs : Int)) = D := by
    have := Int.natAbs_mul_self (a := r)
    rw [Int.natCast_mul] at this; omega
  by_cases hle : (r.natAbs : Int) ≤ m
  · have := Int.mul_le_mul hle hle (by omega) hm; omega
  · have hge : m + 1 ≤ (r.natAbs : Int) := by omega
    have := Int.mul_le_mul hge hge (by omega) (by omega); omega

/-- Decidable helper: `∀ z : Zs (2 * b), Zs.norm z ≠ c ∧ Zs.norm z ≠ -c`
    when `b ∣ c` (`c = b * k`) and `∀ y ∈ [0, b-1], (2 * y^2 ± k) % b ≠ 0`. -/
private theorem no_norm_of_mod_b (b k : Int) (hb : 0 < b)
    (hb_sqfree : ∀ x : Int, b ∣ x * x → b ∣ x)
    (hchk : (List.range b.toNat).all (fun y =>
      (2 * y * y + (k % b).toNat) % b.toNat != 0 &&
      (2 * y * y + ((-k) % b).toNat) % b.toNat != 0) = true) :
    ∀ z : Zs (2 * b), Zs.norm z ≠ b * k ∧ Zs.norm z ≠ -(b * k) := by
  have aux : ∀ (s : Int), (s = k ∨ s = -k) → ∀ z : Zs (2 * b), Zs.norm z ≠ b * s := by
    intro s hs z hz
    have hba : b ∣ z.a := by
      apply hb_sqfree
      unfold Zs.norm at hz
      exact ⟨2 * (z.b * z.b) + s, by grind⟩
    rcases hba with ⟨t, ht⟩
    have hdiv : b ∣ (2 * (z.b * z.b) + s) := by
      unfold Zs.norm at hz; rw [ht] at hz
      refine ⟨t * t, ?_⟩
      exact Int.eq_of_mul_eq_mul_left (by omega : b ≠ 0) (by grind)
    have hy0 : 0 ≤ z.b % b := Int.emod_nonneg z.b (by omega)
    have hy_lt : (z.b % b).toNat < b.toNat := by have := Int.emod_lt_of_pos z.b hb; omega
    have h1 := List.all_eq_true.mp hchk (z.b % b).toNat (List.mem_range.mpr hy_lt)
    simp only [Bool.and_eq_true, bne_iff_ne] at h1
    have hmod0 : (2 * (z.b % b).toNat * (z.b % b).toNat + (s % b).toNat) % b.toNat = 0 := by
      have h0 : (2 * (z.b * z.b) + s) % b = 0 := Int.emod_eq_zero_of_dvd hdiv
      have hs0 : 0 ≤ s % b := Int.emod_nonneg s (by omega)
      have hcast : ((((2 * (z.b % b).toNat * (z.b % b).toNat + (s % b).toNat) % b.toNat : Nat)) : Int) = 0 := by
        push_cast
        have hy_eq : ((z.b % b).toNat : Int) = z.b % b := by omega
        have hs_eq : ((s % b).toNat : Int) = s % b := by omega
        have hb_eq : (b.toNat : Int) = b := by omega
        rw [hy_eq, hs_eq, hb_eq]
        have hcongr : (2 * (z.b % b) * (z.b % b) + s % b) % b = (2 * (z.b * z.b) + s) % b := by
          have hm1 : (2 * (z.b % b) * (z.b % b)) % b = (2 * (z.b * z.b)) % b := by
            have hzz : (z.b * z.b) % b = ((z.b % b) * (z.b % b)) % b := Int.mul_emod z.b z.b b
            calc (2 * (z.b % b) * (z.b % b)) % b = (2 * ((z.b % b) * (z.b % b))) % b := by congr 1; grind
              _ = ((2 % b) * (((z.b % b) * (z.b % b)) % b)) % b := Int.mul_emod 2 _ b
              _ = ((2 % b) * ((z.b * z.b) % b)) % b := by rw [← hzz]
              _ = (2 * (z.b * z.b)) % b := (Int.mul_emod 2 (z.b * z.b) b).symm
          calc (2 * (z.b % b) * (z.b % b) + s % b) % b
              = ((2 * (z.b % b) * (z.b % b)) % b + (s % b) % b) % b := Int.add_emod _ _ b
            _ = ((2 * (z.b * z.b)) % b + s % b) % b := by rw [hm1, Int.emod_emod]
            _ = (2 * (z.b * z.b) + s) % b := (Int.add_emod _ _ b).symm
        rw [hcongr, h0]
      exact Int.ofNat.inj hcast
    rcases hs with rfl | rfl
    · exact h1.1 hmod0
    · exact h1.2 hmod0
  intro z
  exact ⟨aux k (Or.inl rfl) z, by intro h; exact aux (-k) (Or.inr rfl) z (by grind)⟩

/-! #### 6.1 Unconditional Closure of `(b, s) = (17, 1)` (`17^3 * t^2 ≠ a^3 + 2`) -/

private theorem d34_inIdeal_gen :
    ∀ (a : Nat), 0 < a → ∀ b : Int, (a : Int) ∣ (b * b - 34) →
      (∃ π : Zs 34, (Zs.norm π).natAbs = a ∧ ∀ z : Zs 34, InIdeal 34 a b z → Zs.Dvd π z) ∨
      (∃ π : Zs 34, (Zs.norm π).natAbs = 3 * a ∧
        ∀ z : Zs 34, InIdeal 34 a b z → Zs.Dvd π (Zs.scale 3 z)) := by
  apply inIdeal_gen_L 34 3 6 (by decide)
  · intro a ha ha6 b hb
    have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · left; exact ⟨⟨1, 0⟩, rfl, dvd_of_inIdeal_direct (by decide) hb ⟨1, by dsimp only; omega⟩ rfl⟩
    · left
      have hb2 : b % 2 = 0 := by
        rcases hb with ⟨k, hk⟩
        have hm : (b * b) % 2 = 0 := by omega
        have hr : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases hr with h0 | h1
        · exact h0
        · exfalso; rw [Int.mul_emod, h1] at hm; exact absurd hm (by decide)
      exact ⟨⟨6, 1⟩, rfl, dvd_of_inIdeal_direct (by decide) hb ⟨3 - b / 2, by dsimp only; omega⟩ rfl⟩
    · right
      exact ⟨⟨3, 0⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) hb ⟨1, by dsimp only; omega⟩ rfl⟩
    · exfalso
      rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 4 = 2 := by omega
      have h1 : (b * b) % 4 = ((b % 4) * (b % 4)) % 4 := Int.mul_emod b b 4
      rw [h1] at hm
      have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases hr with h | h | h | h <;> simp [h] at hm
    · right
      rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 5 = 4 := by omega
      have h1 : (b * b) % 5 = ((b % 5) * (b % 5)) % 5 := Int.mul_emod b b 5
      rw [h1] at hm
      have hr : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
      rcases hr with h | h | h | h | h
      · simp [h] at hm
      · simp [h] at hm
      · exact ⟨⟨7, 1⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) ⟨k, hk⟩
          ⟨1 - b / 5, by dsimp only; omega⟩ rfl⟩
      · exact ⟨⟨-7, 1⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) ⟨k, hk⟩
          ⟨-2 - b / 5, by dsimp only; omega⟩ rfl⟩
      · simp [h] at hm
  · exact centered_descent_of_lt_sq (by decide) (by decide)
      (not_sq_between (m := 5) (by decide) (by decide) (by decide))

private theorem d34_unit_mod_cubes :
    ∀ u : Zs 34, (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs 34), u = c.toZ ⟨35, 6⟩ * w ^ 3 := by
  apply unit_mod_cubes (D := 34) (by decide) ⟨35, 6⟩ ⟨35, -6⟩ (by decide) (Or.inl rfl)
  · exact unit_pos_descent_pos (D := 34) (p := 35) (q := 6) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨.eps2, ⟨35, -6⟩, by decide⟩

/-- **BREAKTHROUGH (Entry 062)**: Unconditional closure of `(b, s) = (17, 1)` — the first
    unconditional `b ≡ 1 (mod 8)` (`b > 1`) endpoint closure in the repository, closing a
    `PAIRS29` branch previously thought locally blocked! -/
theorem b17_s1_no_solution : ∀ a t : Int, (17 : Int) ^ 3 * t ^ 2 ≠ a ^ 3 + 2 := by
  have h17_sqfree : ∀ x : Int, (17 : Int) ∣ x * x → (17 : Int) ∣ x :=
    sqfree_of_mod_check 17 (by decide) (by decide)
  have hno_459 : ∀ z : Zs (2 * 17), Zs.norm z ≠ 27 * 17 ∧ Zs.norm z ≠ -(27 * 17) := by
    have h := no_norm_of_mod_b 17 27 (by decide) h17_sqfree (by decide)
    intro z; exact ⟨by simpa [Int.mul_comm] using (h z).1, by simpa [Int.mul_comm] using (h z).2⟩
  have hdesc := b1_descent_L3_principal (b := 17) (by decide) (by decide) h17_sqfree
    ⟨17, 3⟩ ⟨35, 6⟩ ⟨1, by decide⟩ (by decide) (by decide) hno_459 d34_inIdeal_gen d34_unit_mod_cubes
  exact b1_infinite_family_no_solution (b := 17) (p := 35) (q := 6) (by decide) (by decide) hdesc

/-! #### 6.2 Unconditional Closure of `(b, s) = (37, 1)` (`37^3 * t^2 ≠ a^3 + 2`) -/

private theorem d74_inIdeal_gen :
    ∀ (a : Nat), 0 < a → ∀ b : Int, (a : Int) ∣ (b * b - 74) →
      (∃ π : Zs 74, (Zs.norm π).natAbs = a ∧ ∀ z : Zs 74, InIdeal 74 a b z → Zs.Dvd π z) ∨
      (∃ π : Zs 74, (Zs.norm π).natAbs = 2 * a ∧
        ∀ z : Zs 74, InIdeal 74 a b z → Zs.Dvd π (Zs.scale 2 z)) := by
  apply inIdeal_gen_L 74 2 9 (by decide)
  · intro a ha ha9 b hb
    have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; exact ⟨⟨1, 0⟩, rfl, dvd_of_inIdeal_direct (by decide) hb ⟨1, by dsimp only; omega⟩ rfl⟩
    · right; exact ⟨⟨2, 0⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) hb ⟨1, by dsimp only; omega⟩ rfl⟩
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 3 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hr with h | h | h <;> simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 4 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases hr with h | h | h | h <;> simp [h] at hm
    · right; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 5 = 4 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
      rcases hr with h | h | h | h | h
      · simp [h] at hm
      · simp [h] at hm
      · exact ⟨⟨-8, 1⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) ⟨k, hk⟩
          ⟨-2 - b / 5, by dsimp only; omega⟩ rfl⟩
      · exact ⟨⟨8, 1⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) ⟨k, hk⟩
          ⟨1 - b / 5, by dsimp only; omega⟩ rfl⟩
      · simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 3 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hr with h | h | h <;> simp [h] at hm
    · left; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 7 = 4 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 7 = 0 ∨ b % 7 = 1 ∨ b % 7 = 2 ∨ b % 7 = 3 ∨
                b % 7 = 4 ∨ b % 7 = 5 ∨ b % 7 = 6 := by omega
      rcases hr with h | h | h | h | h | h | h
      · simp [h] at hm
      · simp [h] at hm
      · exact ⟨⟨9, 1⟩, rfl, dvd_of_inIdeal_direct (by decide) ⟨k, hk⟩ ⟨1 - b / 7, by dsimp only; omega⟩ rfl⟩
      · simp [h] at hm
      · simp [h] at hm
      · exact ⟨⟨-9, 1⟩, rfl, dvd_of_inIdeal_direct (by decide) ⟨k, hk⟩ ⟨-2 - b / 7, by dsimp only; omega⟩ rfl⟩
      · simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 4 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases hr with h | h | h | h <;> simp [h] at hm
  · exact centered_descent_of_lt_sq (by decide) (by decide)
      (not_sq_between (m := 8) (by decide) (by decide) (by decide))

private theorem d74_unit_mod_cubes :
    ∀ u : Zs 74, (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs 74), u = c.toZ ⟨43, 5⟩ * w ^ 3 := by
  apply unit_mod_cubes (D := 74) (by decide) ⟨43, 5⟩ ⟨-43, 5⟩ (by decide) (Or.inr rfl)
  · exact unit_pos_descent_neg (D := 74) (p := 43) (q := 5) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨.eps2, ⟨43, -5⟩, by decide⟩

/-- Unconditional closure of `(b, s) = (37, 1)`: `∀ a t : Int, 37^3 * t^2 ≠ a^3 + 2`. -/
theorem b37_s1_no_solution : ∀ a t : Int, (37 : Int) ^ 3 * t ^ 2 ≠ a ^ 3 + 2 := by
  have h37_sqfree : ∀ x : Int, (37 : Int) ∣ x * x → (37 : Int) ∣ x :=
    sqfree_of_mod_check 37 (by decide) (by decide)
  have hno_37 : ∀ z : Zs (2 * 37), Zs.norm z ≠ 37 ∧ Zs.norm z ≠ -37 := by
    have h := no_norm_of_mod_b 37 1 (by decide) h37_sqfree (by decide)
    intro z; simpa using h z
  have hdesc := b1_descent_L2 (b := 37) (by decide) (by decide) h37_sqfree hno_37
    d74_inIdeal_gen ⟨43, 5⟩ d74_unit_mod_cubes
  exact b1_infinite_family_no_solution (b := 37) (p := 43) (q := 5) (by decide) (by decide) hdesc

/-! #### 6.3 Unconditional Closure of `(b, s) = (61, 1)` (`61^3 * t^2 ≠ a^3 + 2`) -/

private theorem d122_inIdeal_gen :
    ∀ (a : Nat), 0 < a → ∀ b : Int, (a : Int) ∣ (b * b - 122) →
      (∃ π : Zs 122, (Zs.norm π).natAbs = a ∧ ∀ z : Zs 122, InIdeal 122 a b z → Zs.Dvd π z) ∨
      (∃ π : Zs 122, (Zs.norm π).natAbs = 2 * a ∧
        ∀ z : Zs 122, InIdeal 122 a b z → Zs.Dvd π (Zs.scale 2 z)) := by
  apply inIdeal_gen_L 122 2 12 (by decide)
  · intro a ha ha12 b hb
    have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨
                  a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; exact ⟨⟨1, 0⟩, rfl, dvd_of_inIdeal_direct (by decide) hb ⟨1, by dsimp only; omega⟩ rfl⟩
    · right; exact ⟨⟨2, 0⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) hb ⟨1, by dsimp only; omega⟩ rfl⟩
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 3 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hr with h | h | h <;> simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 4 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases hr with h | h | h | h <;> simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 5 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
      rcases hr with h | h | h | h | h <;> simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 3 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hr with h | h | h <;> simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 7 = 3 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 7 = 0 ∨ b % 7 = 1 ∨ b % 7 = 2 ∨ b % 7 = 3 ∨
                b % 7 = 4 ∨ b % 7 = 5 ∨ b % 7 = 6 := by omega
      rcases hr with h | h | h | h | h | h | h <;> simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 4 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases hr with h | h | h | h <;> simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 3 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hr with h | h | h <;> simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 5 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
      rcases hr with h | h | h | h | h <;> simp [h] at hm
    · right; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 11 = 1 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 11 = 0 ∨ b % 11 = 1 ∨ b % 11 = 2 ∨ b % 11 = 3 ∨ b % 11 = 4 ∨
                b % 11 = 5 ∨ b % 11 = 6 ∨ b % 11 = 7 ∨ b % 11 = 8 ∨ b % 11 = 9 ∨ b % 11 = 10 := by omega
      rcases hr with h | h | h | h | h | h | h | h | h | h | h
      · simp [h] at hm
      · exact ⟨⟨12, 1⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) ⟨k, hk⟩
          ⟨1 - b / 11, by dsimp only; omega⟩ rfl⟩
      · simp [h] at hm
      · simp [h] at hm
      · simp [h] at hm
      · simp [h] at hm
      · simp [h] at hm
      · simp [h] at hm
      · simp [h] at hm
      · simp [h] at hm
      · exact ⟨⟨-12, 1⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) ⟨k, hk⟩
          ⟨-2 - b / 11, by dsimp only; omega⟩ rfl⟩
  · exact centered_descent_of_lt_sq (by decide) (by decide)
      (not_sq_between (m := 11) (by decide) (by decide) (by decide))

private theorem d122_unit_mod_cubes :
    ∀ u : Zs 122, (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs 122), u = c.toZ ⟨11, 1⟩ * w ^ 3 := by
  apply unit_mod_cubes (D := 122) (by decide) ⟨11, 1⟩ ⟨-11, 1⟩ (by decide) (Or.inr rfl)
  · exact unit_pos_descent_neg (D := 122) (p := 11) (q := 1) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨.eps2, ⟨11, -1⟩, by decide⟩

/-- Unconditional closure of `(b, s) = (61, 1)`: `∀ a t : Int, 61^3 * t^2 ≠ a^3 + 2`. -/
theorem b61_s1_no_solution : ∀ a t : Int, (61 : Int) ^ 3 * t ^ 2 ≠ a ^ 3 + 2 := by
  have h61_sqfree : ∀ x : Int, (61 : Int) ∣ x * x → (61 : Int) ∣ x :=
    sqfree_of_mod_check 61 (by decide) (by decide)
  have hno_61 : ∀ z : Zs (2 * 61), Zs.norm z ≠ 61 ∧ Zs.norm z ≠ -61 := by
    have h := no_norm_of_mod_b 61 1 (by decide) h61_sqfree (by decide)
    intro z; simpa using h z
  have hdesc := b1_descent_L2 (b := 61) (by decide) (by decide) h61_sqfree hno_61
    d122_inIdeal_gen ⟨11, 1⟩ d122_unit_mod_cubes
  exact b1_infinite_family_no_solution (b := 61) (p := 11) (q := 1) (by decide) (by decide) hdesc

/-! #### 6.4 Unconditional Recovery of `(b, s) = (5, 1)` (`5^3 * t^2 ≠ a^3 + 2`) -/

private theorem d10_inIdeal_gen :
    ∀ (a : Nat), 0 < a → ∀ b : Int, (a : Int) ∣ (b * b - 10) →
      (∃ π : Zs 10, (Zs.norm π).natAbs = a ∧ ∀ z : Zs 10, InIdeal 10 a b z → Zs.Dvd π z) ∨
      (∃ π : Zs 10, (Zs.norm π).natAbs = 2 * a ∧
        ∀ z : Zs 10, InIdeal 10 a b z → Zs.Dvd π (Zs.scale 2 z)) := by
  apply inIdeal_gen_L 10 2 4 (by decide)
  · intro a ha ha4 b hb
    have hcases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · left; exact ⟨⟨1, 0⟩, rfl, dvd_of_inIdeal_direct (by decide) hb ⟨1, by dsimp only; omega⟩ rfl⟩
    · right; exact ⟨⟨2, 0⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) hb ⟨1, by dsimp only; omega⟩ rfl⟩
    · right; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 3 = 1 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hr with h | h | h
      · simp [h] at hm
      · exact ⟨⟨4, 1⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) ⟨k, hk⟩
          ⟨1 - b / 3, by dsimp only; omega⟩ rfl⟩
      · exact ⟨⟨-4, 1⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) ⟨k, hk⟩
          ⟨-2 - b / 3, by dsimp only; omega⟩ rfl⟩
  · exact centered_descent_of_lt_sq (by decide) (by decide)
      (not_sq_between (m := 3) (by decide) (by decide) (by decide))

private theorem d10_unit_mod_cubes :
    ∀ u : Zs 10, (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs 10), u = c.toZ ⟨3, 1⟩ * w ^ 3 := by
  apply unit_mod_cubes (D := 10) (by decide) ⟨3, 1⟩ ⟨-3, 1⟩ (by decide) (Or.inr rfl)
  · exact unit_pos_descent_neg (D := 10) (p := 3) (q := 1) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨.eps2, ⟨3, -1⟩, by decide⟩

/-- Instant recovery of Entry 059 `(b, s) = (5, 1)` via the unified infinite-family engine. -/
theorem b5_s1_no_solution : ∀ a t : Int, (5 : Int) ^ 3 * t ^ 2 ≠ a ^ 3 + 2 := by
  have h5_sqfree : ∀ x : Int, (5 : Int) ∣ x * x → (5 : Int) ∣ x :=
    sqfree_of_mod_check 5 (by decide) (by decide)
  have hno_5 : ∀ z : Zs (2 * 5), Zs.norm z ≠ 5 ∧ Zs.norm z ≠ -5 := by
    have h := no_norm_of_mod_b 5 1 (by decide) h5_sqfree (by decide)
    intro z; simpa using h z
  have hdesc := b1_descent_L2 (b := 5) (by decide) (by decide) h5_sqfree hno_5
    d10_inIdeal_gen ⟨3, 1⟩ d10_unit_mod_cubes
  exact b1_infinite_family_no_solution (b := 5) (p := 3) (q := 1) (by decide) (by decide) hdesc

end B1Inf




namespace P364SieveClosureBridge

/-! ### I.2 Entry 060 kill predicate and soundness -/

/-- Entry 060's kill predicate: the four kernel pairs `(b, s)` with `b = 29` and
    `s ∈ {3, 9, 19, 21}`, eliminated by the unconditional `Z[√58]` descent in
    `B29DescentBranches`. -/
def Entry060Kills (b s : Nat) : Prop :=
  b = 29 ∧ (s = 3 ∨ s = 9 ∨ s = 19 ∨ s = 21)

/-- **Entry 060 soundness**, derived in this file from the embedded
    `B29DescentBranches.b29_s3_no_solution`, `b29_s9_no_solution`,
    `b29_s19_no_solution` and `b29_s21_no_solution`. -/
theorem entry060Kills_sound {b s : Nat} (h : Entry060Kills b s) :
    ∀ a t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  intro a t heq
  rcases h with ⟨rfl, hs⟩
  have hcast : ((29 ^ 3 * t ^ 2 : Nat) : Int) = ((a ^ 3 * s ^ 2 + 2 : Nat) : Int) := by
    rw [heq]
  simp only [Int.natCast_mul, Int.natCast_pow, Int.natCast_add] at hcast
  rcases hs with rfl | rfl | rfl | rfl
  · have hInt : (29 : Int) ^ 3 * (t : Int) ^ 2 = (a : Int) ^ 3 * (3 : Int) ^ 2 + 2 := by
      simpa using hcast
    exact B29DescentBranches.b29_s3_no_solution (a : Int) (t : Int) hInt
  · have hInt : (29 : Int) ^ 3 * (t : Int) ^ 2 = (a : Int) ^ 3 * (9 : Int) ^ 2 + 2 := by
      simpa using hcast
    exact B29DescentBranches.b29_s9_no_solution (a : Int) (t : Int) hInt
  · have hInt : (29 : Int) ^ 3 * (t : Int) ^ 2 = (a : Int) ^ 3 * (19 : Int) ^ 2 + 2 := by
      simpa using hcast
    exact B29DescentBranches.b29_s19_no_solution (a : Int) (t : Int) hInt
  · have hInt : (29 : Int) ^ 3 * (t : Int) ^ 2 = (a : Int) ^ 3 * (21 : Int) ^ 2 + 2 := by
      simpa using hcast
    exact B29DescentBranches.b29_s21_no_solution (a : Int) (t : Int) hInt

/-! ### I.2b Entry 062 kill predicate and soundness -/

/-- Entry 062's kill predicate: the kernel pair `(b, s) = (17, 1)`, eliminated by
    the unconditional `Z[√34]` descent embedded from `B1InfiniteFamily`. -/
def Entry062Kills (b s : Nat) : Prop := b = 17 ∧ s = 1

/-- **Entry 062 soundness**, derived in this file from the embedded
    `B1Inf.b17_s1_no_solution`. -/
theorem entry062Kills_sound {b s : Nat} (h : Entry062Kills b s) :
    ∀ a t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  intro a t heq
  rcases h with ⟨rfl, rfl⟩
  have hNat : 17 ^ 3 * t ^ 2 = a ^ 3 + 2 := by simpa using heq
  have hInt : (17 : Int) ^ 3 * (t : Int) ^ 2 = (a : Int) ^ 3 + 2 := by
    exact_mod_cast hNat
  exact B1Inf.b17_s1_no_solution (a : Int) (t : Int) hInt

/-! ### I.3 Extended sieve coverage 4: Entry 060 joins the disjunction -/

/-- **Extended sieve coverage 4**: the six unconditional sieve disjuncts
    (Entry 030 on `(a, b)`, Entry 041 on `(b, s)`, Entry 040 on `(1, 1)`, Entry 043 on
    `(1, 7)`, Entry 059 on `(5, 1)`, and Entry 060 on `(29, {3, 9, 19, 21})`).
    Entries 040, 043, 059 and 060 are proved inside this file. -/
def SieveCoverage4 (C : Nat) : Prop :=
  ∀ a b s t : Nat,
    CubePairData a b s t →
    PowerfulMiddle a s →
    (a * b) ^ 2 < C →
    Entry030Kills a b ∨ Entry041Kills b s ∨ Entry040Kills b s ∨ Entry043Kills b s ∨
      Entry059Kills b s ∨ Entry060Kills b s

/-- Unconditional sieve closure below `C` with the extended coverage 4 (no OAI
    hypothesis, no `Entry040NoMordell` hypothesis). -/
theorem no_powerfulMiddle_cubePair_below_coverage4 {C : Nat}
    (hcov : SieveCoverage4 C) :
    ∀ a b s t : Nat, CubePairData a b s t → PowerfulMiddle a s →
      (a * b) ^ 2 < C → False := by
  intro a b s t hcp hmid hdisc
  rcases hcp with ⟨ha, hb, hs, ht, heq⟩
  rcases hcov a b s t ⟨ha, hb, hs, ht, heq⟩ hmid hdisc with
    h30 | h41 | h40k | h43 | h59 | h60
  · exact entry030Kills_sound h30 s t heq
  · exact entry041Kills_sound h41 a t heq
  · exact entry040Kills_sound_proved h40k ha heq
  · exact entry043Kills_sound h43 a t heq
  · exact entry059Kills_sound h59 a t heq
  · exact entry060Kills_sound h60 a t heq

/-- **Main closed-loop template with coverage 4**: only the OAI critical bound and
    `SieveCoverage4 C` are assumed. -/
theorem no_powerfulMiddle_cubePair_of_coverage4 {C : Nat}
    (habc : P364EndpointCubePairFromOAI.OpenAIExplicitABCBound 1 3 C)
    (hcov : SieveCoverage4 C) :
    ∀ a b s t : Nat, CubePairData a b s t → ¬ PowerfulMiddle a s := by
  intro a b s t hcp hmid
  rcases hcp with ⟨ha, hb, hs, ht, heq⟩
  have hdisc : (a * b) ^ 2 < C :=
    P364EndpointCubePairFromOAI.p364_cubePair_critical_exponent_disc_bound
      ha hb hs ht heq hmid habc
  exact no_powerfulMiddle_cubePair_below_coverage4 hcov a b s t
    ⟨ha, hb, hs, ht, heq⟩ hmid hdisc

/-- `CubePairSolution` corollary of coverage 4. -/
theorem no_powerfulMiddle_cubePairSolution_of_coverage4 {C : Nat}
    (habc : P364EndpointCubePairFromOAI.OpenAIExplicitABCBound 1 3 C)
    (hcov : SieveCoverage4 C) :
    ∀ a b s t : Nat, CubePairSolution a b s t → ¬ PowerfulMiddle a s := by
  intro a b s t hsol hmid
  exact no_powerfulMiddle_cubePair_of_coverage4 habc hcov a b s t
    (cubePairSolution_to_data hsol) hmid

/-! ### I.4 Triple-level closed loop with coverage 4 and no `h013` hypothesis -/

/-- **Triple-level closed-loop theorem with coverage 4**: under the OAI critical
    bound `OpenAIExplicitABCBound 1 3 C` and `SieveCoverage4 C` alone (no `h013`
    hypothesis and no `Entry040NoMordell` hypothesis), there is no triple of
    consecutive powerful numbers above `1`.  The Entry 013 forward reduction is
    proved inside this file (`Entry013Pure.entry013_triple_to_cubePair`). -/
theorem no_powerful_triple_of_coverage4 {C : Nat}
    (habc : P364EndpointCubePairFromOAI.OpenAIExplicitABCBound 1 3 C)
    (hcov : SieveCoverage4 C) :
    ∀ X : Nat, ¬ (1 < X ∧ Triple X) := by
  intro X hX
  rcases Entry013Pure.entry013_triple_to_cubePair hX.1 hX.2 with
    ⟨a, b, s, t, hsol, hmid⟩
  exact no_powerfulMiddle_cubePairSolution_of_coverage4 habc hcov a b s t hsol hmid

/-! ### I.5 Extended sieve coverage 5: Entry 062 joins the disjunction -/

/-- **Extended sieve coverage 5**: the seven unconditional sieve disjuncts
    (Entry 030 on `(a, b)`, Entry 041 on `(b, s)`, Entry 040 on `(1, 1)`, Entry 043 on
    `(1, 7)`, Entry 059 on `(5, 1)`, Entry 060 on `(29, {3, 9, 19, 21})`, and
    Entry 062 on `(17, 1)`).  Entries 040, 043, 059, 060 and 062 are proved inside
    this file; the Entry 062 proof body is embedded from `B1InfiniteFamily`. -/
def SieveCoverage5 (C : Nat) : Prop :=
  ∀ a b s t : Nat,
    CubePairData a b s t →
    PowerfulMiddle a s →
    (a * b) ^ 2 < C →
    Entry030Kills a b ∨ Entry041Kills b s ∨ Entry040Kills b s ∨ Entry043Kills b s ∨
      Entry059Kills b s ∨ Entry060Kills b s ∨ Entry062Kills b s

/-- Compatibility: the coverage-4 interface is a special case of coverage 5. -/
theorem sieveCoverage5_of_coverage4 {C : Nat} (hcov : SieveCoverage4 C) :
    SieveCoverage5 C := by
  intro a b s t hcp hmid hdisc
  rcases hcov a b s t hcp hmid hdisc with h30 | h41 | h40k | h43 | h59 | h60
  · exact Or.inl h30
  · exact Or.inr (Or.inl h41)
  · exact Or.inr (Or.inr (Or.inl h40k))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h43)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h59))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h60)))))

/-- Unconditional sieve closure below `C` with the extended coverage 5 (no OAI
    hypothesis, no `Entry040NoMordell` hypothesis). -/
theorem no_powerfulMiddle_cubePair_below_coverage5 {C : Nat}
    (hcov : SieveCoverage5 C) :
    ∀ a b s t : Nat, CubePairData a b s t → PowerfulMiddle a s →
      (a * b) ^ 2 < C → False := by
  intro a b s t hcp hmid hdisc
  rcases hcp with ⟨ha, hb, hs, ht, heq⟩
  rcases hcov a b s t ⟨ha, hb, hs, ht, heq⟩ hmid hdisc with
    h30 | h41 | h40k | h43 | h59 | h60 | h62
  · exact entry030Kills_sound h30 s t heq
  · exact entry041Kills_sound h41 a t heq
  · exact entry040Kills_sound_proved h40k ha heq
  · exact entry043Kills_sound h43 a t heq
  · exact entry059Kills_sound h59 a t heq
  · exact entry060Kills_sound h60 a t heq
  · exact entry062Kills_sound h62 a t heq

/-- **Main closed-loop template with coverage 5**: only the OAI critical bound and
    `SieveCoverage5 C` are assumed. -/
theorem no_powerfulMiddle_cubePair_of_coverage5 {C : Nat}
    (habc : P364EndpointCubePairFromOAI.OpenAIExplicitABCBound 1 3 C)
    (hcov : SieveCoverage5 C) :
    ∀ a b s t : Nat, CubePairData a b s t → ¬ PowerfulMiddle a s := by
  intro a b s t hcp hmid
  rcases hcp with ⟨ha, hb, hs, ht, heq⟩
  have hdisc : (a * b) ^ 2 < C :=
    P364EndpointCubePairFromOAI.p364_cubePair_critical_exponent_disc_bound
      ha hb hs ht heq hmid habc
  exact no_powerfulMiddle_cubePair_below_coverage5 hcov a b s t
    ⟨ha, hb, hs, ht, heq⟩ hmid hdisc

/-- `CubePairSolution` corollary of coverage 5. -/
theorem no_powerfulMiddle_cubePairSolution_of_coverage5 {C : Nat}
    (habc : P364EndpointCubePairFromOAI.OpenAIExplicitABCBound 1 3 C)
    (hcov : SieveCoverage5 C) :
    ∀ a b s t : Nat, CubePairSolution a b s t → ¬ PowerfulMiddle a s := by
  intro a b s t hsol hmid
  exact no_powerfulMiddle_cubePair_of_coverage5 habc hcov a b s t
    (cubePairSolution_to_data hsol) hmid

/-- **Triple-level closed-loop theorem with coverage 5**: under the OAI critical
    bound `OpenAIExplicitABCBound 1 3 C` and `SieveCoverage5 C` alone (no `h013`
    hypothesis and no `Entry040NoMordell` hypothesis), there is no triple of
    consecutive powerful numbers above `1`. -/
theorem no_powerful_triple_of_coverage5 {C : Nat}
    (habc : P364EndpointCubePairFromOAI.OpenAIExplicitABCBound 1 3 C)
    (hcov : SieveCoverage5 C) :
    ∀ X : Nat, ¬ (1 < X ∧ Triple X) := by
  intro X hX
  rcases Entry013Pure.entry013_triple_to_cubePair hX.1 hX.2 with
    ⟨a, b, s, t, hsol, hmid⟩
  exact no_powerfulMiddle_cubePairSolution_of_coverage5 habc hcov a b s t hsol hmid

/-! ### I.6 Axiom audit for the new Section I main theorems -/

#print axioms entry060Kills_sound
#print axioms entry062Kills_sound
#print axioms sieveCoverage5_of_coverage4
#print axioms no_powerfulMiddle_cubePair_below_coverage4
#print axioms no_powerfulMiddle_cubePair_of_coverage4
#print axioms no_powerfulMiddle_cubePairSolution_of_coverage4
#print axioms no_powerful_triple_of_coverage4
#print axioms no_powerfulMiddle_cubePair_below_coverage5
#print axioms no_powerfulMiddle_cubePair_of_coverage5
#print axioms no_powerfulMiddle_cubePairSolution_of_coverage5
#print axioms no_powerful_triple_of_coverage5

/-! ### Section J: Extended Sieve Coverage 6 — Entry 071 Infinite Cube-Scaling Families

    By Entry 071 (`endpoint_cube_scaling`), if `(b, s0)` has no positive endpoint
    solutions `b^3 t^2 = s0^2 a^3 + 2`, then for EVERY `k ≥ 1`, `(b, s0 * k^3)` also
    has no positive endpoint solutions (via `a ↦ k^2 * a`).

    In particular, this unconditionally lifts all five embedded closure engines inside
    this file (Entry 040 `(1,1)`, Entry 043 `(1,7)`, Entry 059 `(5,1)`, Entry 060
    `(29, {3,9,19,21})`, and Entry 062 `(17,1)`) to infinite cube-scaling families
    `(b, s0 * k^3)`, immediately closing `(5, 27)` and `(17, 27)` among Entry 065's
    small-endpoint pairs (reducing the open `1 ≤ b, s ≤ 30` pairs from 21 to 19). -/

/-- Entry 071 infinite cube-scaling kill predicate: `s = s0 * k^3` with `k ≥ 1` and
    `(b, s0)` killed by one of the five unconditional endpoint closure engines
    embedded in this file (Entries 040, 043, 059, 060, 062). -/
def Entry071CubeScaleKills (b s : Nat) : Prop :=
  ∃ s0 k : Nat, 0 < k ∧ s = s0 * k ^ 3 ∧
    (Entry040Kills b s0 ∨ Entry043Kills b s0 ∨ Entry059Kills b s0 ∨
     Entry060Kills b s0 ∨ Entry062Kills b s0)

/-- **Soundness of `Entry071CubeScaleKills`** (100% unconditional inside this file). -/
theorem entry071CubeScaleKills_sound {b s : Nat} (hk : Entry071CubeScaleKills b s)
    {a t : Nat} (ha : 0 < a) (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2) : False := by
  rcases hk with ⟨s0, k, hkpos, hs, hbase⟩
  have ha' : 0 < k ^ 2 * a := Nat.mul_pos (Nat.pow_pos hkpos) ha
  have heq' : b ^ 3 * t ^ 2 = (k ^ 2 * a) ^ 3 * s0 ^ 2 + 2 := by
    rw [hs] at heq
    have hident : a ^ 3 * (s0 * k ^ 3) ^ 2 = (k ^ 2 * a) ^ 3 * s0 ^ 2 := by grind
    rw [← hident]
    exact heq
  rcases hbase with h40 | h43 | h59 | h60 | h62
  · exact entry040Kills_sound_proved h40 ha' heq'
  · exact entry043Kills_sound h43 (k ^ 2 * a) t heq'
  · exact entry059Kills_sound h59 (k ^ 2 * a) t heq'
  · exact entry060Kills_sound h60 (k ^ 2 * a) t heq'
  · exact entry062Kills_sound h62 (k ^ 2 * a) t heq'

/-- Explicit small-endpoint witnesses: `(5, 27)` and `(17, 27)` are killed by `Entry071CubeScaleKills`. -/
theorem entry071CubeScaleKills_b5_s27 : Entry071CubeScaleKills 5 27 :=
  ⟨1, 3, by decide, by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

theorem entry071CubeScaleKills_b17_s27 : Entry071CubeScaleKills 17 27 :=
  ⟨1, 3, by decide, by decide, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩

/-- **Extended sieve coverage 6**: the eight unconditional sieve disjuncts
    (Entries 030, 041, 040, 043, 059, 060, 062, plus Entry 071 infinite cube-scaling
    families `(b, s0 * k^3)` covering `(5, 27)`, `(17, 27)`, and all `k^3`-multiples). -/
def SieveCoverage6 (C : Nat) : Prop :=
  ∀ a b s t : Nat,
    CubePairData a b s t →
    PowerfulMiddle a s →
    (a * b) ^ 2 < C →
    Entry030Kills a b ∨ Entry041Kills b s ∨ Entry040Kills b s ∨ Entry043Kills b s ∨
      Entry059Kills b s ∨ Entry060Kills b s ∨ Entry062Kills b s ∨
      Entry071CubeScaleKills b s

/-- Compatibility: coverage 5 implies coverage 6. -/
theorem sieveCoverage6_of_coverage5 {C : Nat} (hcov : SieveCoverage5 C) :
    SieveCoverage6 C := by
  intro a b s t hcp hmid hdisc
  rcases hcov a b s t hcp hmid hdisc with h30 | h41 | h40k | h43 | h59 | h60 | h62
  · exact Or.inl h30
  · exact Or.inr (Or.inl h41)
  · exact Or.inr (Or.inr (Or.inl h40k))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h43)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h59))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h60)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h62))))))

/-- Conditional exclusion below `C`. The converse is proved at the end of this file. -/
theorem no_powerfulMiddle_cubePair_below_coverage6 {C : Nat}
    (hcov : SieveCoverage6 C) :
    ∀ a b s t : Nat, CubePairData a b s t → PowerfulMiddle a s →
      (a * b) ^ 2 < C → False := by
  intro a b s t hcp hmid hdisc
  rcases hcp with ⟨ha, hb, hs, ht, heq⟩
  rcases hcov a b s t ⟨ha, hb, hs, ht, heq⟩ hmid hdisc with
    h30 | h41 | h40k | h43 | h59 | h60 | h62 | h71
  · exact entry030Kills_sound h30 s t heq
  · exact entry041Kills_sound h41 a t heq
  · exact entry040Kills_sound_proved h40k ha heq
  · exact entry043Kills_sound h43 a t heq
  · exact entry059Kills_sound h59 a t heq
  · exact entry060Kills_sound h60 a t heq
  · exact entry062Kills_sound h62 a t heq
  · exact entry071CubeScaleKills_sound h71 ha heq

/-- **Main closed-loop template with coverage 6**: only `OpenAIExplicitABCBound 1 3 C`
    and `SieveCoverage6 C` are assumed. -/
theorem no_powerfulMiddle_cubePair_of_coverage6 {C : Nat}
    (habc : P364EndpointCubePairFromOAI.OpenAIExplicitABCBound 1 3 C)
    (hcov : SieveCoverage6 C) :
    ∀ a b s t : Nat, CubePairData a b s t → ¬ PowerfulMiddle a s := by
  intro a b s t hcp hmid
  rcases hcp with ⟨ha, hb, hs, ht, heq⟩
  have hdisc : (a * b) ^ 2 < C :=
    P364EndpointCubePairFromOAI.p364_cubePair_critical_exponent_disc_bound
      ha hb hs ht heq hmid habc
  exact no_powerfulMiddle_cubePair_below_coverage6 hcov a b s t
    ⟨ha, hb, hs, ht, heq⟩ hmid hdisc

/-- `CubePairSolution` corollary of coverage 6. -/
theorem no_powerfulMiddle_cubePairSolution_of_coverage6 {C : Nat}
    (habc : P364EndpointCubePairFromOAI.OpenAIExplicitABCBound 1 3 C)
    (hcov : SieveCoverage6 C) :
    ∀ a b s t : Nat, CubePairSolution a b s t → ¬ PowerfulMiddle a s := by
  intro a b s t hsol hmid
  exact no_powerfulMiddle_cubePair_of_coverage6 habc hcov a b s t
    (cubePairSolution_to_data hsol) hmid

/-- **Triple-level closed-loop theorem with coverage 6**: under the OAI critical
    bound `OpenAIExplicitABCBound 1 3 C` and `SieveCoverage6 C` alone, there is no
    triple of consecutive powerful numbers above `1`. -/
theorem no_powerful_triple_of_coverage6 {C : Nat}
    (habc : P364EndpointCubePairFromOAI.OpenAIExplicitABCBound 1 3 C)
    (hcov : SieveCoverage6 C) :
    ∀ X : Nat, ¬ (1 < X ∧ Triple X) := by
  intro X hX
  rcases Entry013Pure.entry013_triple_to_cubePair hX.1 hX.2 with
    ⟨a, b, s, t, hsol, hmid⟩
  exact no_powerfulMiddle_cubePairSolution_of_coverage6 habc hcov a b s t hsol hmid

#print axioms entry071CubeScaleKills_sound
#print axioms entry071CubeScaleKills_b5_s27
#print axioms entry071CubeScaleKills_b17_s27
#print axioms sieveCoverage6_of_coverage5
#print axioms no_powerfulMiddle_cubePair_below_coverage6
#print axioms no_powerfulMiddle_cubePair_of_coverage6
#print axioms no_powerfulMiddle_cubePairSolution_of_coverage6
#print axioms no_powerful_triple_of_coverage6

/-- Coverage 6 already assumes a powerful middle term in its antecedent.
    It has exactly the strength of the bounded exclusion goal. -/
theorem sieveCoverage6_iff_bounded_exclusion (C : Nat) :
    SieveCoverage6 C ↔ (∀ a b s t, CubePairData a b s t → PowerfulMiddle a s →
      (a * b) ^ 2 < C → False) := by
  constructor
  · exact no_powerfulMiddle_cubePair_below_coverage6
  · intro h a b s t hdata hmid hlt
    exact False.elim (h a b s t hdata hmid hlt)

#print axioms sieveCoverage6_iff_bounded_exclusion

end P364SieveClosureBridge
