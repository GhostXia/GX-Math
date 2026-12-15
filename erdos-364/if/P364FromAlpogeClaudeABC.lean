/-
  P364FromAlpogeClaudeABC.lean
  ----------------------------
  Zero-dependency pure Lean 4.36.0 conditional proof module for Erdős Problem #364
  (Direction I: Direct alignment with the Alpöge–Anonymous–Claude explicit rational
  `abc` inequality, independently verified by Andrew Sutherland at MIT and bridged
  to Google DeepMind's Formal Conjectures).

  UPSTREAM CITATION & VERIFICATION SOURCES:
  1. Published statements (7 December 2026):
     Levent Alpöge, Anonymous, and Claude, `statements_only.tar.gz`
     (`https://alpo.ge/statements_only.tar.gz`, file `AbcInequalityRationals.lean`,
     sha256 prefix `8320c39d8c43ba74`).
  2. Independent Lean kernel verification (completed 14 December 2026, 16:28 UTC):
     Andrew Sutherland (MIT), "Verification of the Alpöge–Anonymous–Claude Lean proofs"
     (`https://math.mit.edu/~drew/alpoge-anon-claude/index.html`, project-11:
     `AbcInequalityRationalsProved`, 41/41 statements pass Lean kernel with standard
     axioms `[propext, Classical.choice, Quot.sound]` only).
  3. Bridge to Formal Conjectures (14 December 2026, 12:52 UTC):
     Andrew Sutherland (MIT), `bridges/ABCBridge.lean`
     (`https://math.mit.edu/~drew/alpoge-anon-claude/bridges/ABCBridge.lean`),
     proving that `AbcInequalityRationals.Statement` implies Formal Conjectures'
     `abc`, `abc.variants.lt_constant_mul`, and `abc.variants.quality`.

  IMPORTANT HONESTY & ISOLATION NOTICE:
  This standalone zero-dependency module lives in `erdos-364/if/` and does NOT import
  the 14.5M-line Mathlib proof tarball. Instead, it mirrors the exact pure-`Nat`
  denominator-cleared form of `AbcInequalityRationals.AbcStatement.AbcInequality`:
      `∀ n, c ^ (n + 1) ≤ (tower 3 (12 * n + 90)) ^ (n + 1) * rad (a * b * c) ^ (n + 2)`
  (equivalent to `c ≤ tower 3 (12 * n + 90) * rad(abc)^(1 + 1/(n+1))`).
  Every downstream cutoff/decidability theorem below is proved from this single explicit
  hypothesis; Section 9's pure-`Int` Entry 013 forward reduction is unconditional. All use
  zero Mathlib, zero `Real`, zero `sorry`, zero `native_decide`, and standard axioms only.
  Because `tower 3 126 = 2^(2^(2^126))` is a 3-story exponential tower, these theorems
  establish finiteness, explicit cutoffs, and formal decidability — NOT physical
  enumeration or nonexistence of consecutive powerful triples.
-/

namespace P364FromAlpogeClaudeABC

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


/-! ### 4. Exact Alpöge–Anonymous–Claude `AbcInequalityRationals` Interface -/

/-- Exact copy of `AbcInequalityRationals.AbcStatement.tower` from
    `https://math.mit.edu/~drew/alpoge-anon-claude/bridges/ABCBridge.lean`. -/
def tower : Nat → Nat → Nat
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

/-- Exact explicit constant `K_n = tower 3 (12 * n + 90)` at `ε = 1 / (n + 1)`
    in `AbcInequalityRationals.AbcStatement.AbcInequality`. -/
def alpogeK (n : Nat) : Nat :=
  tower 3 (12 * n + 90)

/-- Denominator-cleared pure-`Nat` form of
    `AbcInequalityRationals.AbcStatement.NaturalInequalityAt (1 / (n + 1)) (alpogeK n)`:
    for all coprime positive `a + b = c`,
    `c^(n+1) ≤ (alpogeK n)^(n+1) * rad(a * b * c)^(n+2)`. -/
def AlpogeAbcInequalityAt (n : Nat) : Prop :=
  ∀ a b c : Nat, 0 < a → 0 < b → Nat.gcd a b = 1 → a + b = c →
    c ^ (n + 1) ≤ (alpogeK n) ^ (n + 1) * rad (a * b * c) ^ (n + 2)

/-- Pure-`Nat` counterpart of `AbcInequalityRationals.Statement`. -/
def AlpogeAbcInequality : Prop :=
  ∀ n : Nat, AlpogeAbcInequalityAt n

/-! ### 5. Consecutive Powerful Triples & Unconditional Radical Bound -/

def IsPowerfulTriple (x : Nat) : Prop :=
  IsPowerful x ∧ IsPowerful (x + 1) ∧ IsPowerful (x + 2)

/-- Unconditional core radical bound for `1 + x(x+2) = (x+1)^2`:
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

/-! ### 6. Main Erdős #364 Consequences from Alpöge–Anonymous–Claude `abc` -/

/-- **Theorem 1 (General `n ≥ 3` Explicit Cutoff)**:
    under `AlpogeAbcInequalityAt n` (`ε = 1 / (n + 1)` with `n ≥ 3`), every consecutive
    powerful triple `(x, x+1, x+2)` satisfies `(x + 1)^(n - 2) < (alpogeK n)^(2 * (n + 1))`. -/
theorem p364_alpoge_general_cutoff {n x : Nat} (hn : 3 ≤ n)
    (habc : AlpogeAbcInequalityAt n) (ht : IsPowerfulTriple x) :
    (x + 1) ^ (n - 2) < (alpogeK n) ^ (2 * (n + 1)) := by
  let X := x + 1
  let R := rad (1 * (x * (x + 2)) * (X * X))
  have hpos_b : 0 < x * (x + 2) := Nat.mul_pos ht.1.1 ht.2.2.1
  have hadd : 1 + x * (x + 2) = X * X := by dsimp only [X]; grind
  have hcop : Nat.gcd 1 (x * (x + 2)) = 1 := by simp
  have habc_app : (X * X) ^ (n + 1) ≤ (alpogeK n) ^ (n + 1) * R ^ (n + 2) :=
    habc 1 (x * (x + 2)) (X * X) (by decide) hpos_b hcop hadd
  have hsq_app : ((X * X) ^ (n + 1)) ^ 2 ≤ ((alpogeK n) ^ (n + 1) * R ^ (n + 2)) ^ 2 :=
    nat_pow_le_pow_left habc_app 2
  have hrad2 : R ^ 2 < X ^ 3 := powerful_triple_rad_sq_lt ht
  have hrad_pow : (R ^ 2) ^ (n + 2) < (X ^ 3) ^ (n + 2) :=
    nat_pow_lt_pow_left hrad2 (n + 2) (by omega)
  have hK_pos : 0 < (alpogeK n) ^ (2 * (n + 1)) := by
    have hK0 : 1 ≤ alpogeK n := by
      dsimp only [alpogeK, tower]
      exact Nat.one_le_pow _ 2 (by decide)
    have := Nat.one_le_pow (2 * (n + 1)) (alpogeK n) hK0
    omega
  have hlhs : ((X * X) ^ (n + 1)) ^ 2 = X ^ (n - 2) * X ^ (3 * (n + 2)) := by
    have hXX : X * X = X ^ 2 := by simp [Nat.pow_succ]
    rw [hXX, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1; omega
  have hrhs1 : ((alpogeK n) ^ (n + 1) * R ^ (n + 2)) ^ 2 =
      (alpogeK n) ^ (2 * (n + 1)) * (R ^ 2) ^ (n + 2) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    have h1 : (n + 1) * 2 = 2 * (n + 1) := by omega
    have h2 : (n + 2) * 2 = 2 * (n + 2) := by omega
    rw [h1, h2]
  have hrhs2 : (alpogeK n) ^ (2 * (n + 1)) * (R ^ 2) ^ (n + 2) <
      (alpogeK n) ^ (2 * (n + 1)) * X ^ (3 * (n + 2)) := by
    have hX3 : (X ^ 3) ^ (n + 2) = X ^ (3 * (n + 2)) := by rw [← Nat.pow_mul]
    rw [← hX3]
    exact Nat.mul_lt_mul_of_pos_left hrad_pow hK_pos
  have hcomb : X ^ (n - 2) * X ^ (3 * (n + 2)) <
      (alpogeK n) ^ (2 * (n + 1)) * X ^ (3 * (n + 2)) :=
    Nat.lt_of_le_of_lt (by rw [← hlhs, ← hrhs1]; exact hsq_app) hrhs2
  exact Nat.lt_of_mul_lt_mul_right hcomb

/-- **Theorem 2 (Primary Explicit Cutoff at `n = 3`, `ε = 1/4`)**:
    every consecutive powerful triple `(x, x+1, x+2)` satisfies
    `x + 1 < (alpogeK 3)^8 = (tower 3 126)^8`. -/
theorem p364_alpoge_explicit_cutoff {x : Nat}
    (habc : AlpogeAbcInequalityAt 3) (ht : IsPowerfulTriple x) :
    x + 1 < (alpogeK 3) ^ 8 := by
  have h := p364_alpoge_general_cutoff (n := 3) (by decide) habc ht
  have he1 : 3 - 2 = 1 := rfl
  have he2 : 2 * (3 + 1) = 8 := rfl
  rw [he1, he2, Nat.pow_one] at h
  exact h

/-- **Theorem 3 (Finiteness of Consecutive Powerful Triples)**:
    from `AlpogeAbcInequality` (`AbcInequalityRationals.Statement`), there is an explicit
    uniform upper bound `B = (alpogeK 3)^8` above which no consecutive powerful triple exists. -/
theorem p364_alpoge_finiteness (habc : AlpogeAbcInequality) :
    ∃ B : Nat, ∀ x : Nat, IsPowerfulTriple x → x < B := by
  refine ⟨(alpogeK 3) ^ 8, fun x ht => ?_⟩
  have h := p364_alpoge_explicit_cutoff (habc 3) ht
  omega

/-- **Theorem 4 (Finite-Search Closing Bridge)**:
    if no consecutive powerful triple exists below `(alpogeK 3)^8`, then none exists at all. -/
theorem p364_alpoge_nonexistence_of_search
    (habc : AlpogeAbcInequalityAt 3)
    (hsearch : ∀ x : Nat, x < (alpogeK 3) ^ 8 → ¬ IsPowerfulTriple x) :
    ∀ x : Nat, ¬ IsPowerfulTriple x := by
  intro x ht
  have hlt : x < (alpogeK 3) ^ 8 := by
    have := p364_alpoge_explicit_cutoff habc ht
    omega
  exact hsearch x hlt ht

/-! ### 7. Sharpened `CubePairSolution` Bounds (Critical `n = 2`, `ε = 1/3` & General `n ≥ 2`) -/

/-- **Theorem 5 (General `CubePairSolution` Bound for `n ≥ 2`)**:
    exploiting the extra cube-kernel factor `a * b` in `b^3 t^2 = a^3 s^2 + 2` with
    powerful middle `X := a^3 s^2 + 1`, for every `n ≥ 2`:
    `(a * b)^(n + 2) * (a^3 * s^2 + 1)^(n - 2) < (alpogeK n)^(2 * (n + 1))`. -/
theorem p364_alpoge_cubePair_general_bound {n a b s t : Nat} (hn : 2 ≤ n)
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : 0 < t)
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2)
    (hmid : IsPowerful (a ^ 3 * s ^ 2 + 1))
    (habc : AlpogeAbcInequalityAt n) :
    (a * b) ^ (n + 2) * (a ^ 3 * s ^ 2 + 1) ^ (n - 2) < (alpogeK n) ^ (2 * (n + 1)) := by
  let A := a ^ 3 * s ^ 2
  let B := b ^ 3 * t ^ 2
  let X := A + 1
  let R := rad (1 * (A * B) * (X * X))
  have hA_pos : 0 < A := Nat.mul_pos (by have := Nat.one_le_pow 3 a ha; omega)
    (by have := Nat.one_le_pow 2 s hs; omega)
  have hB_pos : 0 < B := Nat.mul_pos (by have := Nat.one_le_pow 3 b hb; omega)
    (by have := Nat.one_le_pow 2 t ht; omega)
  have hadd : 1 + A * B = X * X := by
    dsimp only [X]; have hB : B = A + 2 := heq; rw [hB]; grind
  have hcop : Nat.gcd 1 (A * B) = 1 := by simp
  have habc_app : (X * X) ^ (n + 1) ≤ (alpogeK n) ^ (n + 1) * R ^ (n + 2) :=
    habc 1 (A * B) (X * X) (by decide) (Nat.mul_pos hA_pos hB_pos) hcop hadd
  have hsq_app : ((X * X) ^ (n + 1)) ^ 2 ≤ ((alpogeK n) ^ (n + 1) * R ^ (n + 2)) ^ 2 :=
    nat_pow_le_pow_left habc_app 2
  have hmul_ab := Nat.mul_le_mul_left ((a * b) ^ (n + 2)) hsq_app
  have hrad2 : (a * b) * R ^ 2 < X ^ 3 := cubePair_rad_sq_mul_disc_lt ha hb hs ht heq hmid
  have hrad_pow : ((a * b) * R ^ 2) ^ (n + 2) < (X ^ 3) ^ (n + 2) :=
    nat_pow_lt_pow_left hrad2 (n + 2) (by omega)
  have hK_pos : 0 < (alpogeK n) ^ (2 * (n + 1)) := by
    have hK0 : 1 ≤ alpogeK n := by
      dsimp only [alpogeK, tower]
      exact Nat.one_le_pow _ 2 (by decide)
    have := Nat.one_le_pow (2 * (n + 1)) (alpogeK n) hK0
    omega
  have hlhs : (a * b) ^ (n + 2) * ((X * X) ^ (n + 1)) ^ 2 =
      ((a * b) ^ (n + 2) * X ^ (n - 2)) * X ^ (3 * (n + 2)) := by
    have hXX : X * X = X ^ 2 := by simp [Nat.pow_succ]
    rw [hXX, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add]
    congr 2; omega
  have hrhs1 : (a * b) ^ (n + 2) * ((alpogeK n) ^ (n + 1) * R ^ (n + 2)) ^ 2 =
      (alpogeK n) ^ (2 * (n + 1)) * ((a * b) * R ^ 2) ^ (n + 2) := by
    rw [Nat.mul_pow ((alpogeK n) ^ (n + 1)), Nat.mul_pow (a * b) (R ^ 2),
        ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    have h1 : (n + 1) * 2 = 2 * (n + 1) := by omega
    have h2 : (n + 2) * 2 = 2 * (n + 2) := by omega
    rw [h1, h2]
    grind
  have hrhs2 : (alpogeK n) ^ (2 * (n + 1)) * ((a * b) * R ^ 2) ^ (n + 2) <
      (alpogeK n) ^ (2 * (n + 1)) * X ^ (3 * (n + 2)) := by
    have hX3 : (X ^ 3) ^ (n + 2) = X ^ (3 * (n + 2)) := by rw [← Nat.pow_mul]
    rw [← hX3]
    exact Nat.mul_lt_mul_of_pos_left hrad_pow hK_pos
  have hcomb : ((a * b) ^ (n + 2) * X ^ (n - 2)) * X ^ (3 * (n + 2)) <
      (alpogeK n) ^ (2 * (n + 1)) * X ^ (3 * (n + 2)) :=
    Nat.lt_of_le_of_lt (by rw [← hlhs, ← hrhs1]; exact hmul_ab) hrhs2
  exact Nat.lt_of_mul_lt_mul_right hcomb

/-- **Theorem 6 (Critical Exponent `n = 2`, `ε = 1/3` Discriminant Bound)**:
    at `n = 2` (smaller tower `alpogeK 2 = tower 3 114`), generic powerful triples cancel
    out completely, yet `CubePairSolution` still bounds the discriminant directly:
    `(a * b)^2 < (alpogeK 2)^3`. -/
theorem p364_alpoge_cubePair_critical_disc_bound {a b s t : Nat}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : 0 < t)
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2)
    (hmid : IsPowerful (a ^ 3 * s ^ 2 + 1))
    (habc : AlpogeAbcInequalityAt 2) :
    (a * b) ^ 2 < (alpogeK 2) ^ 3 := by
  have h := p364_alpoge_cubePair_general_bound (n := 2) (by decide) ha hb hs ht heq hmid habc
  have he1 : 2 + 2 = 4 := rfl
  have he2 : 2 - 2 = 0 := rfl
  have he3 : 2 * (2 + 1) = 6 := rfl
  rw [he1, he2, he3, Nat.pow_zero, Nat.mul_one] at h
  let K := alpogeK 2
  change (a * b) ^ 4 < K ^ 6 at h
  change (a * b) ^ 2 < K ^ 3
  by_cases hlt : (a * b) ^ 2 < K ^ 3
  · exact hlt
  · exfalso
    have hge : K ^ 3 ≤ (a * b) ^ 2 := by omega
    have hsq := Nat.mul_le_mul hge hge
    have hL : K ^ 3 * K ^ 3 = K ^ 6 := by rw [← Nat.pow_add]
    have hR : (a * b) ^ 2 * (a * b) ^ 2 = (a * b) ^ 4 := by rw [← Nat.pow_add]
    omega

/-- **Theorem 7 (Sharpened `n = 3`, `ε = 1/4` Coupled Bound)**:
    `(a * b)^5 * (a^3 * s^2 + 1) < (alpogeK 3)^8`. -/
theorem p364_alpoge_cubePair_sharpened_bound {a b s t : Nat}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : 0 < t)
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2)
    (hmid : IsPowerful (a ^ 3 * s ^ 2 + 1))
    (habc : AlpogeAbcInequalityAt 3) :
    (a * b) ^ 5 * (a ^ 3 * s ^ 2 + 1) < (alpogeK 3) ^ 8 := by
  have h := p364_alpoge_cubePair_general_bound (n := 3) (by decide) ha hb hs ht heq hmid habc
  have he1 : 3 + 2 = 5 := rfl
  have he2 : 3 - 2 = 1 := rfl
  have he3 : 2 * (3 + 1) = 8 := rfl
  rw [he1, he2, he3, Nat.pow_one] at h
  exact h

/-! ### 8. Formal Decidability of Erdős #364 under Alpöge–Anonymous–Claude `abc` -/

private theorem isPowerful_iff_rad_sq_dvd (n : Nat) :
    IsPowerful n ↔ 0 < n ∧ rad n * rad n ∣ n := by
  constructor
  · intro hp
    exact ⟨hp.1, rad_sq_dvd_of_powerful hp⟩
  · rintro ⟨hpos, hdvd⟩
    refine ⟨hpos, fun p hpr hp_dvd => ?_⟩
    have hpr_rad : p ∣ rad n := (prime_dvd_rad_iff hpr hpos).mpr hp_dvd
    exact Nat.dvd_trans (Nat.mul_dvd_mul hpr_rad hpr_rad) hdvd

def isPowerfulDec (n : Nat) : Decidable (IsPowerful n) :=
  decidable_of_iff (0 < n ∧ rad n * rad n ∣ n) (isPowerful_iff_rad_sq_dvd n).symm

def isPowerfulTripleDec (x : Nat) : Decidable (IsPowerfulTriple x) :=
  @instDecidableAnd _ _ (isPowerfulDec x)
    (@instDecidableAnd _ _ (isPowerfulDec (x + 1)) (isPowerfulDec (x + 2)))

private def existsTripleBelow : (B : Nat) → Decidable (∃ x, x < B ∧ IsPowerfulTriple x)
  | 0 => isFalse (by rintro ⟨x, hx, _⟩; omega)
  | B + 1 =>
    match isPowerfulTripleDec B with
    | isTrue hB => isTrue ⟨B, by omega, hB⟩
    | isFalse hB =>
      match existsTripleBelow B with
      | isTrue hprev => isTrue (by rcases hprev with ⟨x, hx, htx⟩; exact ⟨x, by omega, htx⟩)
      | isFalse hno =>
        isFalse (by
          rintro ⟨x, hx, htx⟩
          by_cases hEq : x = B
          · subst hEq; exact hB htx
          · exact hno ⟨x, by omega, htx⟩)

/-- **Theorem 8 (Formal Decidability of Erdős #364)**:
    under `AlpogeAbcInequalityAt 3`, the existence of three consecutive powerful numbers
    is formally `Decidable` (via bounded search up to `(alpogeK 3)^8 = (tower 3 126)^8`). -/
def p364_alpoge_decidable (habc : AlpogeAbcInequalityAt 3) :
    Decidable (∃ x : Nat, IsPowerfulTriple x) :=
  match existsTripleBelow ((alpogeK 3) ^ 8) with
  | isTrue h => isTrue (by rcases h with ⟨x, _, htx⟩; exact ⟨x, htx⟩)
  | isFalse hno =>
    isFalse (by
      rintro ⟨x, htx⟩
      have hlt : x < (alpogeK 3) ^ 8 := by
        have := p364_alpoge_explicit_cutoff habc htx
        omega
      exact hno ⟨x, hlt, htx⟩)

/-! ### 9. Entry 013 Forward Reduction: Powerful Triple to `CubePairSolution` -/

/-- `Squarefree n` means that no prime square divides `n`. -/
def Squarefree (n : Nat) : Prop :=
  ∀ p : Nat, IsPrime p → ¬ (p * p ∣ n)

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

/-- The square-cube form of the same decomposition: every powerful positive
    integer is `u^2 * d^3` with `d` squarefree. -/
theorem powerful_eq_sq_mul_cube {n : Nat} (hn : IsPowerful n) :
    ∃ u d : Nat, Squarefree d ∧ 0 < d ∧ 0 < u ∧ n = u ^ 2 * d ^ 3 := by
  obtain ⟨a, s, ha_sq, ha_pos, hs_pos, heq⟩ := powerful_eq_cube_mul_sq hn
  exact ⟨s, a, ha_sq, ha_pos, hs_pos, by rw [heq]; grind⟩

/-- If a powerful number is even then it is divisible by `4`. -/
theorem powerful_two_dvd_imp_four_dvd {m : Nat} (hm : IsPowerful m) (h2 : 2 ∣ m) : 4 ∣ m := by
  have h4 : 2 * 2 ∣ m := hm.2 2 prime_two h2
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

/-- Entry 013's `CubePairSolution`: positive squarefree coprime `a, b` in the
    forced residue class satisfying `b^3 * t^2 = a^3 * s^2 + 2`. -/
def CubePairSolution (a b s t : Nat) : Prop :=
  0 < a ∧ 0 < s ∧ 0 < b ∧ 0 < t ∧
  Squarefree a ∧ Squarefree b ∧ Nat.gcd a b = 1 ∧
  ((a % 8 = 3 ∧ b % 8 = 5) ∨ (a % 8 = 7 ∧ b % 8 = 1)) ∧
  b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2

/-- **Entry 013 forward reduction (unconditional)**: every consecutive powerful
    triple `(x, x+1, x+2)` produces a `CubePairSolution a b s t` splitting the
    endpoints as `x = a^3 * s^2`, `x+2 = b^3 * t^2`, with powerful middle term
    `a^3 * s^2 + 1 = x + 1`. -/
theorem p364_alpoge_triple_to_cubePair {x : Nat} (ht : IsPowerfulTriple x) :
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

/-- The forward reduction in the alternative center convention
    `Powerful (X-1) ∧ Powerful X ∧ Powerful (X+1)` (`Triple X` in
    `P364SieveClosureBridge.lean`, where the middle term is `X`). -/
theorem p364_alpoge_centerTriple_to_cubePair {X : Nat} (hX : 1 < X)
    (ht : IsPowerful (X - 1) ∧ IsPowerful X ∧ IsPowerful (X + 1)) :
    ∃ a b s t : Nat, CubePairSolution a b s t ∧ IsPowerful (a ^ 3 * s ^ 2 + 1) := by
  have hsub : 1 ≤ X := by omega
  have htriple : IsPowerfulTriple (X - 1) := by
    refine ⟨ht.1, ?_, ?_⟩
    · rw [Nat.sub_add_cancel hsub]
      exact ht.2.1
    · rw [show X - 1 + 2 = X + 1 by omega]
      exact ht.2.2
  obtain ⟨a, b, s, t, hsol, _hx, _hx2, hmid⟩ := p364_alpoge_triple_to_cubePair htriple
  exact ⟨a, b, s, t, hsol, hmid⟩

/-- **Entry 013 triple to critical discriminant bound**: from a consecutive
    powerful triple and `AlpogeAbcInequalityAt 2`, obtain a `CubePairSolution`
    satisfying `(a * b)^2 < (alpogeK 2)^3`. -/
theorem p364_alpoge_triple_to_cubePair_disc_bound {x : Nat}
    (habc : AlpogeAbcInequalityAt 2) (ht : IsPowerfulTriple x) :
    ∃ a b s t : Nat, CubePairSolution a b s t ∧ (a * b) ^ 2 < (alpogeK 2) ^ 3 := by
  obtain ⟨a, b, s, t, hsol, _hx, _hx2, hmid⟩ := p364_alpoge_triple_to_cubePair ht
  rcases hsol with ⟨ha, hs, hb, ht_pos, hsa, hsb, hcop, hres, heq⟩
  refine ⟨a, b, s, t, ⟨ha, hs, hb, ht_pos, hsa, hsb, hcop, hres, heq⟩, ?_⟩
  exact p364_alpoge_cubePair_critical_disc_bound ha hb hs ht_pos heq hmid habc

#print axioms powerful_triple_rad_sq_lt
#print axioms p364_alpoge_general_cutoff
#print axioms p364_alpoge_explicit_cutoff
#print axioms p364_alpoge_finiteness
#print axioms p364_alpoge_nonexistence_of_search
#print axioms p364_alpoge_cubePair_general_bound
#print axioms p364_alpoge_cubePair_critical_disc_bound
#print axioms p364_alpoge_cubePair_sharpened_bound
#print axioms p364_alpoge_decidable
#print axioms squarefree_one
#print axioms exists_sq_mul_squarefree
#print axioms squarefree_dvd_rad
#print axioms powerful_eq_cube_mul_sq
#print axioms powerful_eq_sq_mul_cube
#print axioms powerful_two_dvd_imp_four_dvd
#print axioms triple_odd_and_middle_four
#print axioms triple_residue_dichotomy
#print axioms odd_cube_mul_sq_mod8
#print axioms triple_endpoint_coprime
#print axioms p364_alpoge_triple_to_cubePair
#print axioms p364_alpoge_centerTriple_to_cubePair
#print axioms p364_alpoge_triple_to_cubePair_disc_bound

end P364FromAlpogeClaudeABC
