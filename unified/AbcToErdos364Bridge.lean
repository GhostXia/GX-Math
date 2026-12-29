/-
  AbcToErdos364Bridge.lean
  -----------------------------------------------------------------------------
  Card 55 (Bridging Integer ABC ↔ GX-Math/erdos-364 + Cards 33 & 36):
  COMPUTABLE RADICAL SQUARE-DIVISIBILITY FOR POWERFUL NUMBERS AND
  PURE-`Nat` CONDITIONAL CLOSURE OF ERDŐS PROBLEM #364 (`n + 1 < K⁴`)

  100% standalone pure Lean 4.36.0 — ZERO Mathlib, ZERO external imports, ZERO sorry.

  Mathematical & Structural Overview:
    Connects the integer ABC interface (matching `AbcConjecture` at `ε = 1/6`,
    cleared of fractional powers: `c^6 ≤ K^6 * rad(a * b * c)^7`) directly to
    the first pillar of `GX-Math` (`erdos-364/`: no three consecutive powerful
    numbers `n, n+1, n+2`) and Cards 33 & 36:
      1. Section 1 (Gauss Euclid Lemma & Computable Radical `rad`):
         - `prime_dvd_mul`: constructive zero-Mathlib Euclid's lemma.
         - `rad n := prodL ((List.range (n + 1)).filter (fun p => isPrimeBool p && (n % p == 0)))`.
         - `powerful_rad_sq_dvd` & `powerful_rad_sq_le`: for EVERY powerful
           integer `n` (`IsPowerful n`), `rad n * rad n ∣ n` and `rad n * rad n ≤ n`.
         - `rad_triple_prod_le`: for all `n ≥ 1`,
           `rad (1 * (n * (n + 2)) * ((n + 1) * (n + 1))) ≤ rad n * rad (n + 1) * rad (n + 2)`.
      2. Section 2 (Pure-`Nat` Integer ABC → Erdős #364 Bound):
         - `AbcIntegerSixth K`: `∀ a b c, 0 < a → 0 < b → Nat.Coprime a b → a + b = c → c^6 ≤ K^6 * rad(abc)^7`.
         - `abc_implies_erdos364_triple_bound`: under `AbcIntegerSixth K`, ANY
           three consecutive powerful numbers `(n, n+1, n+2)` MUST satisfy
             `n + 1 < K ^ 4`!
           (Using `a = 1, b = n*(n+2), c = (n+1)^2`, yielding
            `(n+1)^24 ≤ K^12 * (rad(abc)^2)^7 < K^12 * (n+1)^21 ⟹ (n+1)^3 < (K^4)^3`.)
         - `abc_effective_closes_erdos364`: combining `AbcIntegerSixth K` with
           a finite verification below `K^4` unconditionally closes Erdős #364!
      3. Section 3 (`abc_erdos364_bridge_demo`):
         - Computable `decide` verification of `rad` on Pell powerful pairs
           `(8, 9), (288, 289)` and the `rad(abc) ≤ rad n * rad(n+1) * rad(n+2)`
           inequality, plus instantiation of `abc_implies_erdos364_triple_bound`.
-/

namespace AbcToErdos364Bridge

/-! ## Section 0: Primality, Powerfulness, Gauss Euclid Lemma & List Products -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsPowerful (n : Nat) : Prop :=
  1 ≤ n ∧ ∀ p : Nat, IsPrime p → p ∣ n → p * p ∣ n

/-- Constructive Gauss's Euclid lemma (`IsPrime p → p ∣ a * b → p ∣ a ∨ p ∣ b`),
    zero Mathlib (proved by strong induction on `r = a % p`). -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hp_pos : 0 < p := by have := hp.1; omega
    let r := a % p
    have hr_lt : r < p := Nat.mod_lt a hp_pos
    have hr_pos : 0 < r := by
      cases Nat.eq_zero_or_pos r with
      | inl h0 => exact False.elim (hpa (Nat.dvd_of_mod_eq_zero h0))
      | inr hpos => exact hpos
    have ha_eq : a = p * (a / p) + r := (Nat.div_add_mod a p).symm
    have hprb : p ∣ r * b := by
      rcases hdvd with ⟨k, hk⟩
      have h1 : r * b + p * ((a / p) * b) = p * k := by
        have hmul : a * b = p * ((a / p) * b) + r * b :=
          calc a * b = (p * (a / p) + r) * b := congrArg (· * b) ha_eq
            _ = (p * (a / p)) * b + r * b := Nat.add_mul _ _ b
            _ = p * ((a / p) * b) + r * b := by rw [Nat.mul_assoc]
        omega
      have h2 : p ∣ p * k := ⟨k, rfl⟩
      have h3 : p ∣ p * ((a / p) * b) := ⟨(a / p) * b, rfl⟩
      exact (Nat.dvd_add_left h3).mp (h1 ▸ h2)
    have haux : ∀ m : Nat, 0 < m → m < p → p ∣ m * b → p ∣ b := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro hm_pos hm_lt hpmb
        cases Nat.eq_or_lt_of_le hm_pos with
        | inl hm1 => rw [← hm1, Nat.one_mul] at hpmb; exact hpmb
        | inr hm_gt1 =>
          let rem := p % m
          have hrem_lt : rem < m := Nat.mod_lt p hm_pos
          have hrem_pos : 0 < rem := by
            cases Nat.eq_zero_or_pos rem with
            | inl h0 =>
              have hmdvd : m ∣ p := Nat.dvd_of_mod_eq_zero h0
              rcases hp.2 m hmdvd with h1 | hmp <;> omega
            | inr hpos => exact hpos
          have hp_eq : p = m * (p / m) + rem := (Nat.div_add_mod p m).symm
          have hpremb : p ∣ rem * b := by
            have h1 : rem * b + (m * b) * (p / m) = p * b := by
              have hmul : p * b = (m * (p / m)) * b + rem * b :=
                calc p * b = (m * (p / m) + rem) * b := congrArg (· * b) hp_eq
                  _ = (m * (p / m)) * b + rem * b := Nat.add_mul _ _ b
              have hassoc : (m * (p / m)) * b = (m * b) * (p / m) := by ac_rfl
              omega
            have h2 : p ∣ (m * b) * (p / m) := Nat.dvd_mul_right_of_dvd hpmb (p / m)
            have h3 : p ∣ p * b := ⟨b, rfl⟩
            exact (Nat.dvd_add_left h2).mp (h1 ▸ h3)
          exact ihm rem hrem_lt hrem_pos (by omega) hpremb
    exact haux r hr_pos hr_lt hprb

def prodL (L : List Nat) : Nat := L.foldr (· * ·) 1

theorem prodL_nil : prodL [] = 1 := rfl
theorem prodL_cons (x : Nat) (xs : List Nat) : prodL (x :: xs) = x * prodL xs := rfl

theorem prodL_append (A B : List Nat) : prodL (A ++ B) = prodL A * prodL B := by
  induction A with
  | nil => simp [prodL_nil]
  | cons x xs ih => simp only [List.cons_append, prodL_cons, ih, Nat.mul_assoc]

theorem prodL_pos (L : List Nat) (h : ∀ x ∈ L, 1 ≤ x) : 1 ≤ prodL L := by
  induction L with
  | nil => exact Nat.le_refl 1
  | cons x xs ih =>
    simp only [prodL_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    exact Nat.mul_le_mul hx hxs

private theorem prodL_erase_mul {L : List Nat} {x : Nat} (hx : x ∈ L) :
    x * prodL (L.erase x) = prodL L := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    cases hxy : (y == x) with
    | true =>
      have heq := Nat.eq_of_beq_eq_true hxy; subst heq
      rw [List.erase_cons_head, prodL_cons]
    | false =>
      have hne : y ≠ x := fun h => by subst h; simp at hxy
      have hmem : x ∈ ys := by
        cases hx with
        | head => exact False.elim (hne rfl)
        | tail _ h => exact h
      rw [List.erase_cons_tail (by simp [hxy]), prodL_cons, prodL_cons]
      have hih := ih hmem
      calc x * (y * prodL (ys.erase x)) = y * (x * prodL (ys.erase x)) := by ac_rfl
        _ = y * prodL ys := by rw [hih]

/-- If `L₁` has no duplicates, every element of `L₂` is `≥ 1`, and `L₁ ⊆ L₂`,
    then `prodL L₁ ≤ prodL L₂`. -/
theorem prodL_le_of_subset (L₁ L₂ : List Nat) (hnod : L₁.Nodup)
    (hpos : ∀ y ∈ L₂, 1 ≤ y) (hsub : ∀ x ∈ L₁, x ∈ L₂) :
    prodL L₁ ≤ prodL L₂ := by
  induction L₁ generalizing L₂ with
  | nil => exact prodL_pos L₂ hpos
  | cons x xs ih =>
    simp only [prodL_cons]
    have hx_mem : x ∈ L₂ := hsub x (List.mem_cons_self ..)
    have hx_notin : x ∉ xs := (List.nodup_cons.mp hnod).1
    have hxs_nod : xs.Nodup := (List.nodup_cons.mp hnod).2
    have hpos_er : ∀ y ∈ L₂.erase x, 1 ≤ y :=
      fun y hy => hpos y (List.mem_of_mem_erase hy)
    have hsub_er : ∀ y ∈ xs, y ∈ L₂.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hx_notin (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy))
    have hih := ih (L₂.erase x) hxs_nod hpos_er hsub_er
    have hmul := Nat.mul_le_mul_left x hih
    rw [prodL_erase_mul hx_mem] at hmul
    exact hmul

/-! ## Section 1: Computable Radical `rad` & Powerful Square-Divisibility -/

/-- Decidable primality test in pure `Nat`. -/
def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false
  else !(List.range (n - 2)).any (fun i => n % (i + 2) == 0)

theorem isPrimeBool_eq_true_iff (n : Nat) : isPrimeBool n = true ↔ IsPrime n := by
  unfold isPrimeBool IsPrime
  by_cases hlt : n < 2
  · simp [hlt]; omega
  · simp only [hlt, ↓reduceIte, Bool.not_eq_true', List.any_eq_false]
    constructor
    · intro h
      refine ⟨by omega, fun d hd => ?_⟩
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdn : d = n
        · exact Or.inr hdn
        · have hd_pos : 0 < d := by
            cases d with
            | zero => rcases hd with ⟨k, hk⟩; simp at hk; omega
            | succ d' => exact Nat.succ_pos d'
          have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
          have hd_lt : d < n := by omega
          have hd_ge2 : 2 ≤ d := by omega
          have hmem : d - 2 ∈ List.range (n - 2) := List.mem_range.mpr (by omega)
          have hndvd := h (d - 2) hmem
          have heq : d - 2 + 2 = d := by omega
          rw [heq] at hndvd
          have hmod0 : n % d = 0 := Nat.mod_eq_zero_of_dvd hd
          simp [hmod0] at hndvd
    · intro ⟨hn2, hdiv⟩ i hi
      have hilt : i < n - 2 := List.mem_range.mp hi
      cases hmod : (n % (i + 2) == 0) with
      | false => decide
      | true =>
        have hdvd : (i + 2) ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmod)
        rcases hdiv (i + 2) hdvd with h1 | h2 <;> omega

/-- List of all distinct prime divisors of `n`. -/
def primeFactorsList (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun p => (n % p == 0) && isPrimeBool p)

/-- Computable radical `rad(n) = ∏_{p prime, p ∣ n} p`. -/
def rad (n : Nat) : Nat := prodL (primeFactorsList n)

theorem primeFactorsList_nodup (n : Nat) : (primeFactorsList n).Nodup :=
  List.nodup_range.filter _

theorem mem_primeFactorsList_iff {n p : Nat} (hn : 1 ≤ n) :
    p ∈ primeFactorsList n ↔ IsPrime p ∧ p ∣ n := by
  unfold primeFactorsList
  rw [List.mem_filter, List.mem_range, Bool.and_eq_true, isPrimeBool_eq_true_iff]
  constructor
  · intro ⟨_, hmod, hp⟩
    exact ⟨hp, Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmod)⟩
  · intro ⟨hp, hdvd⟩
    have hle : p ≤ n := Nat.le_of_dvd (by omega) hdvd
    exact ⟨by omega, by simp [Nat.mod_eq_zero_of_dvd hdvd], hp⟩

/-- Helper: if `p` is prime, `p² ∣ n`, `m ∣ n`, and `¬ (p ∣ m)`, then `p² * m ∣ n`. -/
private theorem prime_sq_mul_dvd {p m n : Nat} (hp : IsPrime p)
    (hp2 : p * p ∣ n) (hm : m ∣ n) (hndvd : ¬ p ∣ m) :
    (p * p) * m ∣ n := by
  rcases hm with ⟨k, hnk⟩
  have hpk : p ∣ k := by
    have hp1 : p ∣ m * k := by rw [← hnk]; exact Nat.dvd_trans ⟨p, rfl⟩ hp2
    rcases prime_dvd_mul hp hp1 with hpm | hpk'
    · exact False.elim (hndvd hpm)
    · exact hpk'
  rcases hpk with ⟨k', hkk'⟩
  have hp_pos : 0 < p := by have := hp.1; omega
  have hpk' : p ∣ k' := by
    rcases hp2 with ⟨q, hnq⟩
    have heq : p * (m * k') = p * (p * q) := by
      calc p * (m * k') = m * (p * k') := by ac_rfl
        _ = m * k := by rw [hkk']
        _ = n := hnk.symm
        _ = (p * p) * q := hnq
        _ = p * (p * q) := by ac_rfl
    have hcancel : m * k' = p * q := Nat.eq_of_mul_eq_mul_left hp_pos heq
    have hpmk' : p ∣ m * k' := ⟨q, hcancel⟩
    rcases prime_dvd_mul hp hpmk' with hpm | hpk''
    · exact False.elim (hndvd hpm)
    · exact hpk''
  rcases hpk' with ⟨k'', hk'k''⟩
  refine ⟨k'', ?_⟩
  calc n = m * k := hnk
    _ = m * (p * k') := by rw [hkk']
    _ = m * (p * (p * k'')) := by rw [hk'k'']
    _ = (p * p) * m * k'' := by ac_rfl

/-- Helper: a prime `p` not in a list of primes `ps` does not divide `prodL ps`. -/
private theorem prime_not_dvd_prodL {p : Nat} {ps : List Nat} (hp : IsPrime p)
    (hprimes : ∀ q ∈ ps, IsPrime q) (hnotin : p ∉ ps) : ¬ p ∣ prodL ps := by
  induction ps with
  | nil =>
    intro h1; rw [prodL_nil] at h1; have hle := Nat.le_of_dvd (by omega) h1; have := hp.1; omega
  | cons q qs ih =>
    intro hdvd
    rw [prodL_cons] at hdvd
    rcases prime_dvd_mul hp hdvd with hpq | hpqs
    · have hq := hprimes q (List.mem_cons_self ..)
      rcases hq.2 p hpq with h1 | heq
      · have := hp.1; omega
      · exact hnotin (heq ▸ List.mem_cons_self ..)
    · exact ih (fun r hr => hprimes r (List.mem_cons_of_mem q hr))
        (fun hm => hnotin (List.mem_cons_of_mem q hm)) hpqs

/-- **SQUARE-DIVISIBILITY OF RADICAL FOR POWERFUL NUMBERS (`powerful_rad_sq_dvd`)**:
    For EVERY powerful integer `n`, `rad n * rad n ∣ n`. -/
theorem powerful_rad_sq_dvd {n : Nat} (hpow : IsPowerful n) :
    rad n * rad n ∣ n := by
  unfold rad
  have haux : ∀ L : List Nat, L.Nodup → (∀ p ∈ L, IsPrime p ∧ p * p ∣ n) →
      prodL L * prodL L ∣ n := by
    intro L hnod hall
    induction L with
    | nil => simp [prodL_nil]
    | cons p ps ih =>
      have hp_notin : p ∉ ps := (List.nodup_cons.mp hnod).1
      have hps_nod : ps.Nodup := (List.nodup_cons.mp hnod).2
      have hp_info := hall p (List.mem_cons_self ..)
      have hps_info : ∀ q ∈ ps, IsPrime q ∧ q * q ∣ n :=
        fun q hq => hall q (List.mem_cons_of_mem p hq)
      have hih := ih hps_nod hps_info
      have hndvd_ps : ¬ p ∣ prodL ps :=
        prime_not_dvd_prodL hp_info.1 (fun q hq => (hps_info q hq).1) hp_notin
      have hndvd_sq : ¬ p ∣ prodL ps * prodL ps := fun h =>
        match prime_dvd_mul hp_info.1 h with
        | Or.inl h1 => hndvd_ps h1
        | Or.inr h2 => hndvd_ps h2
      have hcomb := prime_sq_mul_dvd hp_info.1 hp_info.2 hih hndvd_sq
      have heq : (p * p) * (prodL ps * prodL ps) = (p * prodL ps) * (p * prodL ps) := by ac_rfl
      rw [prodL_cons, ← heq]; exact hcomb
  apply haux (primeFactorsList n) (primeFactorsList_nodup n)
  intro p hp
  have ⟨hpr, hdvd⟩ := (mem_primeFactorsList_iff hpow.1).mp hp
  exact ⟨hpr, hpow.2 p hpr hdvd⟩

/-- **RADICAL SQUARE BOUND (`powerful_rad_sq_le`)**:
    For EVERY powerful integer `n`, `rad n * rad n ≤ n`. -/
theorem powerful_rad_sq_le {n : Nat} (hpow : IsPowerful n) :
    rad n * rad n ≤ n :=
  Nat.le_of_dvd (by have := hpow.1; omega) (powerful_rad_sq_dvd hpow)

/-- **TRIPLE-PRODUCT RADICAL BOUND (`rad_triple_prod_le`)**:
    For all `n ≥ 1`,
      `rad (1 * (n * (n + 2)) * ((n + 1) * (n + 1))) ≤ rad n * rad (n + 1) * rad (n + 2)`. -/
theorem rad_triple_prod_le {n : Nat} (hn : 1 ≤ n) :
    rad (1 * (n * (n + 2)) * ((n + 1) * (n + 1))) ≤
    rad n * rad (n + 1) * rad (n + 2) := by
  unfold rad
  let L_all := primeFactorsList n ++ primeFactorsList (n + 1) ++ primeFactorsList (n + 2)
  have hprod_all : prodL L_all =
      prodL (primeFactorsList n) * prodL (primeFactorsList (n + 1)) * prodL (primeFactorsList (n + 2)) := by
    dsimp only [L_all]; rw [prodL_append, prodL_append]
  rw [← hprod_all]
  apply prodL_le_of_subset _ L_all (primeFactorsList_nodup _)
  · intro y hy
    dsimp only [L_all] at hy
    rw [List.mem_append, List.mem_append] at hy
    rcases hy with (h1 | h2) | h3
    · have := ((mem_primeFactorsList_iff hn).mp h1).1.1; omega
    · have := ((mem_primeFactorsList_iff (by omega)).mp h2).1.1; omega
    · have := ((mem_primeFactorsList_iff (by omega)).mp h3).1.1; omega
  · intro p hp
    have hpos : 1 ≤ 1 * (n * (n + 2)) * ((n + 1) * (n + 1)) := by
      have h1 : 1 ≤ n * (n + 2) := by simpa using Nat.mul_le_mul hn (by omega : 1 ≤ n + 2)
      have h2 : 1 ≤ (n + 1) * (n + 1) := by simpa using Nat.mul_le_mul (by omega : 1 ≤ n + 1) (by omega : 1 ≤ n + 1)
      rw [Nat.one_mul]; simpa using Nat.mul_le_mul h1 h2
    have ⟨hpr, hdvd⟩ := (mem_primeFactorsList_iff hpos).mp hp
    rw [Nat.one_mul] at hdvd
    dsimp only [L_all]
    rw [List.mem_append, List.mem_append]
    rcases prime_dvd_mul hpr hdvd with hleft | hright
    · rcases prime_dvd_mul hpr hleft with hpn | hpn2
      · exact Or.inl (Or.inl ((mem_primeFactorsList_iff hn).mpr ⟨hpr, hpn⟩))
      · exact Or.inr ((mem_primeFactorsList_iff (by omega)).mpr ⟨hpr, hpn2⟩)
    · rcases prime_dvd_mul hpr hright with hpn1 | hpn1
      · exact Or.inl (Or.inr ((mem_primeFactorsList_iff (by omega)).mpr ⟨hpr, hpn1⟩))
      · exact Or.inl (Or.inr ((mem_primeFactorsList_iff (by omega)).mpr ⟨hpr, hpn1⟩))

/-! ## Section 2: Integer ABC Interface (`ε = 1/6`) → Erdős #364 Finiteness -/

/-- Cleared-power integer ABC hypothesis at `ε = 1/6` (`1 + ε = 7/6`),
    algebraically equivalent to `(c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (7/6)`. -/
def AbcIntegerSixth (K : Nat) : Prop :=
  ∀ a b c : Nat, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
    c ^ 6 ≤ K ^ 6 * (rad (a * b * c)) ^ 7

private theorem pow_le_pow_of_le {x y k : Nat} (h : x ≤ y) : x ^ k ≤ y ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_lt_pow_of_lt {x y k : Nat} (hk : 1 ≤ k) (h : x < y) : x ^ k < y ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using h
    | succ m' =>
      have hih := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have hy_pos : 0 < y := by omega
      have h1 : x ^ (m' + 1) * x ≤ x ^ (m' + 1) * y := Nat.mul_le_mul_left _ (by omega)
      have h2 : x ^ (m' + 1) * y < y ^ (m' + 1) * y := Nat.mul_lt_mul_of_pos_right hih hy_pos
      exact Nat.lt_of_le_of_lt h1 h2

/-- **MAIN BRIDGE THEOREM (`abc_implies_erdos364_triple_bound`)**:
    Assuming `AbcIntegerSixth K` (integer ABC at `ε = 1/6` with constant `K`),
    ANY three consecutive powerful numbers `(n, n + 1, n + 2)` MUST satisfy:
      `n + 1 < K ^ 4`! -/
theorem abc_implies_erdos364_triple_bound {K n : Nat}
    (habc : AbcIntegerSixth K)
    (hp0 : IsPowerful n) (hp1 : IsPowerful (n + 1)) (hp2 : IsPowerful (n + 2)) :
    n + 1 < K ^ 4 := by
  have hn : 1 ≤ n := hp0.1
  let a := 1
  let b := n * (n + 2)
  let c := (n + 1) * (n + 1)
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := Nat.mul_pos (by omega) (by omega)
  have hcop : Nat.Coprime a b := Nat.coprime_one_left b
  have hsum : a + b = c := by
    dsimp only [a, b, c]
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have habc_inst := habc a b c ha_pos hb_pos hcop hsum
  -- Bound rad(a*b*c)² < (n+1)³
  have hrad_le := rad_triple_prod_le hn
  have hsq0 := powerful_rad_sq_le hp0
  have hsq1 := powerful_rad_sq_le hp1
  have hsq2 := powerful_rad_sq_le hp2
  have hrad2_le : rad (a * b * c) ^ 2 ≤ n * (n + 1) * (n + 2) := by
    have h1 : rad (a * b * c) ^ 2 ≤ (rad n * rad (n + 1) * rad (n + 2)) ^ 2 :=
      pow_le_pow_of_le hrad_le
    have h2 : (rad n * rad (n + 1) * rad (n + 2)) ^ 2 =
        (rad n * rad n) * (rad (n + 1) * rad (n + 1)) * (rad (n + 2) * rad (n + 2)) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    have h3 : (rad n * rad n) * (rad (n + 1) * rad (n + 1)) * (rad (n + 2) * rad (n + 2)) ≤
        n * (n + 1) * (n + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul hsq0 hsq1) hsq2
    omega
  have hprod_lt : n * (n + 1) * (n + 2) < (n + 1) ^ 3 := by
    have hrew1 : n * (n + 1) * (n + 2) = (n * (n + 2)) * (n + 1) := by ac_rfl
    have hrew2 : (n + 1) ^ 3 = ((n + 1) * (n + 1)) * (n + 1) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have hlt_base : n * (n + 2) < (n + 1) * (n + 1) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    rw [hrew1, hrew2]
    exact Nat.mul_lt_mul_of_pos_right hlt_base (by omega)
  have hrad2_lt : rad (a * b * c) ^ 2 < (n + 1) ^ 3 := Nat.lt_of_le_of_lt hrad2_le hprod_lt
  have hrad14_lt : (rad (a * b * c) ^ 2) ^ 7 < ((n + 1) ^ 3) ^ 7 :=
    pow_lt_pow_of_lt (by omega) hrad2_lt
  -- Square the ABC inequality: c^12 ≤ K^12 * rad^14
  have hsq_abc : (c ^ 6) ^ 2 ≤ (K ^ 6 * (rad (a * b * c)) ^ 7) ^ 2 :=
    pow_le_pow_of_le habc_inst
  have hc24 : (c ^ 6) ^ 2 = (n + 1) ^ 24 := by
    have hc_eq : c = (n + 1) ^ 2 := by simp [c, Nat.pow_succ, Nat.pow_zero]
    rw [hc_eq, ← Nat.pow_mul, ← Nat.pow_mul]
  have hrhs_eq : (K ^ 6 * (rad (a * b * c)) ^ 7) ^ 2 =
      K ^ 12 * (rad (a * b * c) ^ 2) ^ 7 := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
  have hpow21 : ((n + 1) ^ 3) ^ 7 = (n + 1) ^ 21 := by rw [← Nat.pow_mul]
  rw [hc24, hrhs_eq] at hsq_abc
  rw [hpow21] at hrad14_lt
  -- K must be ≥ 1 (otherwise (n+1)^24 ≤ 0, impossible)
  have hK_pos : 0 < K := by
    cases Nat.eq_zero_or_pos K with
    | inl hK0 =>
      rw [hK0] at hsq_abc
      have h0 : (0 : Nat) ^ 12 = 0 := by decide
      rw [h0, Nat.zero_mul] at hsq_abc
      have hpos24 : 0 < (n + 1) ^ 24 := Nat.pow_pos (by omega)
      omega
    | inr hpos => exact hpos
  have hK12_pos : 0 < K ^ 12 := Nat.pow_pos hK_pos
  have hstrict : (n + 1) ^ 24 < K ^ 12 * (n + 1) ^ 21 :=
    Nat.lt_of_le_of_lt hsq_abc (Nat.mul_lt_mul_of_pos_left hrad14_lt hK12_pos)
  have hsplit24 : (n + 1) ^ 24 = (n + 1) ^ 3 * (n + 1) ^ 21 := by
    rw [← Nat.pow_add]
  rw [hsplit24] at hstrict
  have hcube_lt : (n + 1) ^ 3 < K ^ 12 :=
    Nat.lt_of_mul_lt_mul_right hstrict
  have hK12_eq : K ^ 12 = (K ^ 4) ^ 3 := by rw [← Nat.pow_mul]
  rw [hK12_eq] at hcube_lt
  -- Monotonicity of cube: (n + 1)^3 < (K^4)^3 ⟹ n + 1 < K^4
  cases Nat.lt_or_ge (n + 1) (K ^ 4) with
  | inl hlt => exact hlt
  | inr hge =>
    have hge3 : (K ^ 4) ^ 3 ≤ (n + 1) ^ 3 := pow_le_pow_of_le hge
    omega

/-- **EFFECTIVE CONDITIONAL CLOSURE OF ERDŐS #364 (`abc_effective_closes_erdos364`)**:
    Given `AbcIntegerSixth K` plus a finite verification that no triple of
    consecutive powerful numbers exists with `n + 1 < K ^ 4`, Erdős Problem #364
    holds for ALL natural numbers `n`! -/
theorem abc_effective_closes_erdos364 {K : Nat}
    (habc : AbcIntegerSixth K)
    (hfinite : ∀ n : Nat, n + 1 < K ^ 4 →
      ¬ (IsPowerful n ∧ IsPowerful (n + 1) ∧ IsPowerful (n + 2))) :
    ∀ n : Nat, ¬ (IsPowerful n ∧ IsPowerful (n + 1) ∧ IsPowerful (n + 2)) := by
  intro n ⟨hp0, hp1, hp2⟩
  exact hfinite n (abc_implies_erdos364_triple_bound habc hp0 hp1 hp2) ⟨hp0, hp1, hp2⟩

/-! ## Section 3: Zero-Axiom Computable Radical & Bridge Demo -/

/-- Characterize `rad n` without enumerating `List.range (n + 1)` in the kernel. -/
theorem rad_eq_of_prime_set {n : Nat} {L : List Nat} (hn : 1 ≤ n)
    (hnod : L.Nodup) (hsub : ∀ p ∈ L, IsPrime p ∧ p ∣ n)
    (hsup : ∀ p, IsPrime p → p ∣ n → p ∈ L) : rad n = prodL L := by
  unfold rad
  have h1 : prodL (primeFactorsList n) ≤ prodL L :=
    prodL_le_of_subset _ _ (primeFactorsList_nodup n)
      (fun y hy => by have := (hsub y hy).1.1; omega)
      (fun p hp => let ⟨hpr, hd⟩ := (mem_primeFactorsList_iff hn).mp hp; hsup p hpr hd)
  have h2 : prodL L ≤ prodL (primeFactorsList n) :=
    prodL_le_of_subset _ _ hnod
      (fun y hy => by have := ((mem_primeFactorsList_iff hn).mp hy).1.1; omega)
      (fun p hp => (mem_primeFactorsList_iff hn).mpr (hsub p hp))
  exact Nat.le_antisymm h1 h2

private theorem prime_dvd_pow {p q k : Nat} (hp : IsPrime p) (hq : IsPrime q) (hd : p ∣ q ^ k) :
    p = q := by
  induction k with
  | zero =>
    rw [Nat.pow_zero] at hd
    have hle := Nat.le_of_dvd (by omega) hd
    have := hp.1; omega
  | succ m ih =>
    rw [Nat.pow_succ] at hd
    rcases prime_dvd_mul hp hd with hm | hq'
    · exact ih hm
    · rcases hq.2 p hq' with h1 | heq
      · have := hp.1; omega
      · exact heq

private theorem isPrime_of_bool {n : Nat} (h : isPrimeBool n = true) : IsPrime n :=
  (isPrimeBool_eq_true_iff n).mp h

theorem abc_erdos364_bridge_demo :
    -- 1. Exact computable radical values on Pell powerful pairs (8,9) & (288,289)
    rad 8 = 2 ∧ rad 9 = 3 ∧ rad 288 = 6 ∧ rad 289 = 17 ∧
    -- 2. Radical square bound verified on powerful numbers
    rad 8 * rad 8 ≤ 8 ∧ rad 9 * rad 9 ≤ 9 ∧
    rad 288 * rad 288 ≤ 288 ∧ rad 289 * rad 289 ≤ 289 ∧
    -- 3. Triple-product radical inequality at n = 8: rad(1 * 80 * 81) = 30 ≤ 2 * 3 * 10 = 60
    rad (1 * (8 * 10) * (9 * 9)) = 30 ∧
    rad (1 * (8 * 10) * (9 * 9)) ≤ rad 8 * rad 9 * rad 10 := by
  have hp2 : IsPrime 2 := isPrime_of_bool (by decide)
  have hp3 : IsPrime 3 := isPrime_of_bool (by decide)
  have hp5 : IsPrime 5 := isPrime_of_bool (by decide)
  have hp17 : IsPrime 17 := isPrime_of_bool (by decide)
  have hrad288 : rad 288 = 6 := by
    have h := rad_eq_of_prime_set (n := 288) (L := [2, 3]) (by omega) (by decide)
      (by intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact ⟨hp2, by decide⟩
          · exact ⟨hp3, by decide⟩)
      (by intro p hp hd
          have hfac : (288 : Nat) = 2 ^ 5 * 3 ^ 2 := by decide
          rw [hfac] at hd
          rcases prime_dvd_mul hp hd with h2 | h3
          · have := prime_dvd_pow hp hp2 h2; subst this; simp
          · have := prime_dvd_pow hp hp3 h3; subst this; simp)
    simpa [prodL] using h
  have hrad289 : rad 289 = 17 := by
    have h := rad_eq_of_prime_set (n := 289) (L := [17]) (by omega) (by decide)
      (by intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp; exact ⟨hp17, by decide⟩)
      (by intro p hp hd
          have hfac : (289 : Nat) = 17 ^ 2 := by decide
          rw [hfac] at hd
          have := prime_dvd_pow hp hp17 hd; subst this; simp)
    simpa [prodL] using h
  have hrad6480 : rad (1 * (8 * 10) * (9 * 9)) = 30 := by
    have h := rad_eq_of_prime_set (n := 1 * (8 * 10) * (9 * 9)) (L := [2, 3, 5]) (by omega) (by decide)
      (by intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl
          · exact ⟨hp2, by decide⟩
          · exact ⟨hp3, by decide⟩
          · exact ⟨hp5, by decide⟩)
      (by intro p hp hd
          have hfac : (1 * (8 * 10) * (9 * 9) : Nat) = (2 ^ 4 * 3 ^ 4) * 5 ^ 1 := by decide
          rw [hfac] at hd
          rcases prime_dvd_mul hp hd with h23 | h5
          · rcases prime_dvd_mul hp h23 with h2 | h3
            · have := prime_dvd_pow hp hp2 h2; subst this; simp
            · have := prime_dvd_pow hp hp3 h3; subst this; simp
          · have := prime_dvd_pow hp hp5 h5; subst this; simp)
    simpa [prodL] using h
  have hrad8 : rad 8 = 2 := by decide
  have hrad9 : rad 9 = 3 := by decide
  have hrad10 : rad 10 = 10 := by decide
  rw [hrad8, hrad9, hrad10, hrad288, hrad289, hrad6480]
  decide

#print axioms prime_dvd_mul
#print axioms powerful_rad_sq_dvd
#print axioms powerful_rad_sq_le
#print axioms rad_triple_prod_le
#print axioms abc_implies_erdos364_triple_bound
#print axioms abc_effective_closes_erdos364
#print axioms abc_erdos364_bridge_demo

end AbcToErdos364Bridge
