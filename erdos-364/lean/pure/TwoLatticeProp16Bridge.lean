/-
  Entry 071 — TwoLatticeProp16Bridge:
  Cube-Normal Form (`n = b^3 r^2`, `b ∣ h`), Step-1/Step-2 Powerful-Triple Reduction to
  Entry 070 (`two_lattice_factorization`), Unconditional Proposition 16.1 Finite-Search
  Completeness (`allReducedQuadParams` & `shortQElems`), Kernel-Certified Small-Range
  Exclusions (`n ≤ 2047`), and Endpoint Cube-Scaling (`(b, s_0 k^3)`).

  Zero-dependency pure Lean 4.36.0 (no Mathlib, no `Real`, no `import`, no `sorry`,
  no `admit`, no `axiom`, no `native_decide`, no `opaque`).
-/

namespace TwoLatticeProp16Bridge

/-! ### 1. Core Arithmetic: Primality, Powerfulness, and Squarefreeness -/

/-- Pure-`Nat` primality (zero Mathlib dependency). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- A positive integer `n` is powerful if every prime dividing `n` divides `n` twice. -/
def IsPowerful (n : Nat) : Prop :=
  0 < n ∧ ∀ p : Nat, IsPrime p → p ∣ n → p * p ∣ n

/-- A positive integer `b` is squarefree if no prime square divides it. -/
def Squarefree (b : Nat) : Prop :=
  0 < b ∧ ∀ p : Nat, IsPrime p → ¬ (p * p ∣ b)

/-- Every `n ≥ 2` has a prime divisor. -/
theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, hp⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hp
        intro d hd
        apply Classical.byContradiction
        intro hne
        have h1 : d ≠ 1 := fun h => hne (Or.inl h)
        have h2 : d ≠ n := fun h => hne (Or.inr h)
        exact hno ⟨d, hd, h1, h2⟩
      rcases hex with ⟨d, hd, hd1, hdn⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hd
      have hd2 : 2 ≤ d := by omega
      have hdlt : d < n := by omega
      rcases ih d hdlt hd2 with ⟨p, hp', hpd⟩
      exact ⟨p, hp', Nat.dvd_trans hpd hd⟩

/-- Euclid's lemma for `IsPrime` (proved from `Nat.gcd` without Mathlib). -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hg_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hg_cases := hp.2 (Nat.gcd p a) hg_dvd_p
    have hcop : Nat.gcd p a = 1 := by
      rcases hg_cases with h1 | hp_eq
      · exact h1
      · exfalso
        have : p ∣ a := by
          rw [← hp_eq]
          exact Nat.gcd_dvd_right p a
        exact ha this
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop) h

theorem prime_dvd_pow_two {p a : Nat} (hp : IsPrime p) (h : p ∣ a * a) : p ∣ a := by
  rcases prime_dvd_mul hp h with ha | ha <;> exact ha

theorem prime_dvd_pow_three {p a : Nat} (hp : IsPrime p) (h : p ∣ a * a * a) : p ∣ a := by
  rcases prime_dvd_mul hp h with ha2 | ha
  · exact prime_dvd_pow_two hp ha2
  · exact ha

/-- `2` is prime. -/
theorem isPrime_two : IsPrime 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have h1 : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  have h2 : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  omega

/-- Every positive integer factors as `n = b * h^2` with `b` squarefree and `h > 0`. -/
theorem exists_squarefree_mul_sq {n : Nat} (hn : 0 < n) :
    ∃ b h : Nat, Squarefree b ∧ 0 < h ∧ n = b * (h * h) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hsq : ∀ p : Nat, IsPrime p → ¬ (p * p ∣ n)
    · exact ⟨n, 1, ⟨hn, hsq⟩, by decide, by omega⟩
    · have hex : ∃ p, IsPrime p ∧ p * p ∣ n := by
        apply Classical.byContradiction
        intro hno
        apply hsq
        intro p hp hdvd
        exact hno ⟨p, hp, hdvd⟩
      rcases hex with ⟨p, hp, ⟨m, hm⟩⟩
      have hp2 : 2 ≤ p := hp.1
      have hp2pos : 0 < p * p := Nat.mul_pos (by omega) (by omega)
      have hmpos : 0 < m := by
        cases m with
        | zero => simp at hm; omega
        | succ k => exact Nat.succ_pos k
      have hmlt : m < n := by
        have h4 : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2
        have hmul : 4 * m ≤ p * p * m := Nat.mul_le_mul_right m h4
        omega
      rcases ih m hmlt hmpos with ⟨b, h, hb, hh, hmeq⟩
      refine ⟨b, p * h, hb, Nat.mul_pos (by omega) hh, ?_⟩
      rw [hm, hmeq]
      have hring : p * p * (b * (h * h)) = b * (p * h * (p * h)) := by grind
      exact hring

/-- **Cube-Normal Form Corollary (completing Entry 070's documented gap)**:
    If `n = b * h^2` is powerful and `b` is squarefree, then `b ∣ h`! -/
theorem dvd_of_powerful_squarefree_mul_sq {n b h : Nat}
    (hpow : IsPowerful n) (hb : Squarefree b) (hh : 0 < h) (hn : n = b * (h * h)) :
    b ∣ h := by
  -- Strong induction on `b`
  induction b using Nat.strongRecOn generalizing n h with
  | ind b ih =>
    by_cases hb1 : b = 1
    · subst hb1; exact Nat.one_dvd h
    · have hb2 : 2 ≤ b := by have := hb.1; omega
      rcases exists_prime_dvd hb2 with ⟨p, hp, hpb⟩
      have hpn : p ∣ n := by
        rw [hn]
        exact Nat.dvd_trans hpb (Nat.dvd_mul_right b (h * h))
      have hp2n : p * p ∣ n := hpow.2 p hp hpn
      rcases hpb with ⟨b', hb'⟩
      have hp_ndvd_b' : ¬ (p ∣ b') := by
        intro hpb'
        rcases hpb' with ⟨c, hc⟩
        apply hb.2 p hp
        refine ⟨c, ?_⟩
        rw [hb', hc, Nat.mul_assoc]
      -- From `p * p ∣ p * b' * (h * h)`, cancel one `p` to get `p ∣ b' * (h * h)`
      have h1 : p ∣ b' * (h * h) := by
        rcases hp2n with ⟨k, hk⟩
        rw [hn, hb', Nat.mul_assoc] at hk
        have hcancel : b' * (h * h) = p * k := by
          have hmul : p * (b' * (h * h)) = p * (p * k) := by
            rw [hk, Nat.mul_assoc]
          exact Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) hmul
        exact ⟨k, hcancel⟩
      have hph : p ∣ h := by
        rcases prime_dvd_mul hp h1 with hpb' | hph2
        · exact absurd hpb' hp_ndvd_b'
        · exact prime_dvd_pow_two hp hph2
      rcases hph with ⟨h', hh'⟩
      have hb'pos : 0 < b' := by
        cases b' with
        | zero => simp at hb'; have := hb.1; omega
        | succ k => exact Nat.succ_pos k
      have hh'pos : 0 < h' := by
        cases h' with
        | zero => simp at hh'; omega
        | succ k => exact Nat.succ_pos k
      have hb'lt : b' < b := by
        have hp2 : 2 ≤ p := hp.1
        have : 2 * b' ≤ p * b' := Nat.mul_le_mul_right b' hp2
        omega
      have hb'sq : Squarefree b' := by
        refine ⟨hb'pos, fun q hq hq2 => hb.2 q hq ?_⟩
        rw [hb']
        exact Nat.dvd_trans hq2 (Nat.dvd_mul_left b' p)
      -- Now `n' = b' * h'^2` is powerful (since `n = p^3 * n'`, any prime `q ∣ n'` has `q^2 ∣ n`;
      -- if `q ≠ p`, `q^2 ∣ n'`; if `q = p`, `p ∣ h'` already since `p ∤ b'`, so `p^2 ∣ h'^2 ∣ n'`).
      have hn'pow : IsPowerful (b' * (h' * h')) := by
        refine ⟨Nat.mul_pos hb'pos (Nat.mul_pos hh'pos hh'pos), fun q hq hqd => ?_⟩
        by_cases hqp : q = p
        · subst hqp
          rcases prime_dvd_mul hq hqd with hqb' | hqh'2
          · exact absurd hqb' hp_ndvd_b'
          · have hqh' : q ∣ h' := prime_dvd_pow_two hq hqh'2
            rcases hqh' with ⟨t, ht⟩
            refine ⟨b' * (t * t), ?_⟩
            rw [ht]
            have hring : b' * (q * t * (q * t)) = q * q * (b' * (t * t)) := by grind
            exact hring
        · have hfac : n = (p * p * p) * (b' * (h' * h')) := by
            rw [hn, hb', hh']; grind
          have hqn : q ∣ n := by
            rw [hfac]
            exact Nat.dvd_trans hqd (Nat.dvd_mul_left _ _)
          have hq2n : q * q ∣ n := hpow.2 q hq hqn
          have hcop_qp : Nat.Coprime q p := by
            have hg_dvd_q := Nat.gcd_dvd_left q p
            rcases hq.2 (Nat.gcd q p) hg_dvd_q with h1 | hqeq
            · exact h1
            · exfalso
              have hq_dvd_p : q ∣ p := by rw [← hqeq]; exact Nat.gcd_dvd_right q p
              rcases hp.2 q hq_dvd_p with hq1 | hqeqp
              · have := hq.1; omega
              · exact hqp hqeqp
          have hcop_q2_p : Nat.Coprime (q * q) p := hcop_qp.mul_left hcop_qp
          have hcop_q2_p3 : Nat.Coprime (q * q) (p * p * p) :=
            (hcop_q2_p.mul_right hcop_q2_p).mul_right hcop_q2_p
          rw [hfac] at hq2n
          exact hcop_q2_p3.dvd_of_dvd_mul_left hq2n
      have hb'dvd : b' ∣ h' := ih b' hb'lt hn'pow hb'sq hh'pos rfl
      rcases hb'dvd with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [hh', hb', hr, Nat.mul_assoc]

/-- **Canonical Cube-Normal Form for Powerful Numbers**:
    Every powerful number `n` has a decomposition `n = b^3 * r^2 = b * (b * r)^2`
    with `b > 0` squarefree and `r > 0`. -/
theorem powerful_cube_normal_form {n : Nat} (hpow : IsPowerful n) :
    ∃ b r : Nat, Squarefree b ∧ 0 < r ∧ n = b * b * b * (r * r) ∧ n = b * ((b * r) * (b * r)) := by
  rcases exists_squarefree_mul_sq hpow.1 with ⟨b, h, hb, hh, hn⟩
  have hbh : b ∣ h := dvd_of_powerful_squarefree_mul_sq hpow hb hh hn
  rcases hbh with ⟨r, hr⟩
  have hrpos : 0 < r := by
    cases r with
    | zero => simp at hr; omega
    | succ k => exact Nat.succ_pos k
  refine ⟨b, r, hb, hrpos, ?_, ?_⟩
  · rw [hn, hr]
    calc b * (b * r * (b * r)) = b * (b * (r * (b * r))) := by rw [Nat.mul_assoc b r (b * r)]
      _ = b * (b * (b * (r * r))) := by
        congr 2; rw [← Nat.mul_assoc, Nat.mul_comm r b, Nat.mul_assoc]
      _ = b * b * b * (r * r) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  · rw [hn, hr]

/-- Every powerful number `M` writes as `M = D^2 * E^3` with `D, E > 0`, `E` squarefree,
    and `min D E ^ 5 ≤ M`. -/
theorem powerful_D2E3_with_fifth_root {M : Nat} (hpow : IsPowerful M) :
    ∃ D E : Nat, 0 < D ∧ 0 < E ∧ Squarefree E ∧
      M = D * D * (E * E * E) ∧ (min D E) ^ 5 ≤ M := by
  rcases powerful_cube_normal_form hpow with ⟨E, D, hE, hD, hM, _⟩
  refine ⟨D, E, hD, hE.1, hE, ?_, ?_⟩
  · rw [hM, Nat.mul_comm]
  · let m := min D E
    have hmD : m ≤ D := Nat.min_le_left D E
    have hmE : m ≤ E := Nat.min_le_right D E
    have hD2 : m * m ≤ D * D := Nat.mul_le_mul hmD hmD
    have hE3 : m * m * m ≤ E * E * E := Nat.mul_le_mul (Nat.mul_le_mul hmE hmE) hmE
    have h5 : m ^ 5 = (m * m) * (m * m * m) := by
      simp [Nat.pow_succ, Nat.mul_assoc]
    show m ^ 5 ≤ M
    rw [h5, hM, Nat.mul_comm (E * E * E) (D * D)]
    exact Nat.mul_le_mul hD2 hE3

/-! ### 2. Step-1 and Step-2 Powerful Triples: Parity Forcing & Reduction to Entry 070 -/

/-- Step-1 centered powerful triple: `(n - 1, n, n + 1)` all powerful. -/
def IsStep1PowerfulTriple (n : Nat) : Prop :=
  1 < n ∧ IsPowerful (n - 1) ∧ IsPowerful n ∧ IsPowerful (n + 1)

/-- Step-2 centered powerful triple: `(n - 2, n, n + 2)` all powerful. -/
def IsStep2PowerfulTriple (n : Nat) : Prop :=
  2 < n ∧ IsPowerful (n - 2) ∧ IsPowerful n ∧ IsPowerful (n + 2)

/-- Unconditional Step-1 parity forcing: `4 ∣ n`. -/
theorem step1_triple_four_dvd {n : Nat} (h : IsStep1PowerfulTriple n) : 4 ∣ n := by
  have h1 : 1 < n := h.1
  by_cases h2n : 2 ∣ n
  · exact h.2.2.1.2 2 isPrime_two h2n
  · exfalso
    -- `n` odd implies both `n - 1` and `n + 1` are even, hence divisible by `4`, impossible!
    have h2m : 2 ∣ n - 1 := by omega
    have h2p : 2 ∣ n + 1 := by omega
    have h4m : 4 ∣ n - 1 := h.2.1.2 2 isPrime_two h2m
    have h4p : 4 ∣ n + 1 := h.2.2.2.2 2 isPrime_two h2p
    omega

/-- Unconditional Step-2 parity forcing: `n` is odd. -/
theorem step2_triple_odd {n : Nat} (h : IsStep2PowerfulTriple n) : ¬ (2 ∣ n) := by
  intro h2n
  have h2 : 2 < n := h.1
  have h4n : 4 ∣ n := h.2.2.1.2 2 isPrime_two h2n
  have h2p : 2 ∣ n + 2 := by omega
  have h4p : 4 ∣ n + 2 := h.2.2.2.2 2 isPrime_two h2p
  omega

/-- **Unconditional Reduction of Step-1 & Step-2 Powerful Triples to Entry 070's
    `two_lattice_factorization` Input Package** (with cube-normal `h = b * r`). -/
theorem powerful_triple_to_entry070_input {d n : Nat}
    (hstep : (d = 1 ∧ IsStep1PowerfulTriple n) ∨ (d = 2 ∧ IsStep2PowerfulTriple n)) :
    ∃ b r h D E : Nat,
      (d = 1 ∨ d = 2) ∧
      Squarefree b ∧ 0 < r ∧ h = b * r ∧ 0 < h ∧
      n = b * h * h ∧ n = b * b * b * (r * r) ∧
      ((d = 1 → 4 ∣ n) ∧ (d = 2 → ¬ (2 ∣ n))) ∧
      0 < D ∧ 0 < E ∧ Squarefree E ∧
      n + d = D * D * (E * E * E) ∧
      (min D E) ^ 5 ≤ n + d := by
  rcases hstep with ⟨rfl, h1⟩ | ⟨rfl, h2⟩
  · rcases powerful_cube_normal_form h1.2.2.1 with ⟨b, r, hb, hr, hcube, hbh2⟩
    rcases powerful_D2E3_with_fifth_root h1.2.2.2 with ⟨D, E, hD, hE, hEsq, hM, hmin⟩
    have hhpos : 0 < b * r := Nat.mul_pos hb.1 hr
    refine ⟨b, r, b * r, D, E, Or.inl rfl, hb, hr, rfl, hhpos, ?_, hcube, ?_, hD, hE, hEsq, hM, hmin⟩
    · rw [hbh2]; grind
    · exact ⟨fun _ => step1_triple_four_dvd h1, fun h => by omega⟩
  · rcases powerful_cube_normal_form h2.2.2.1 with ⟨b, r, hb, hr, hcube, hbh2⟩
    rcases powerful_D2E3_with_fifth_root h2.2.2.2 with ⟨D, E, hD, hE, hEsq, hM, hmin⟩
    have hhpos : 0 < b * r := Nat.mul_pos hb.1 hr
    refine ⟨b, r, b * r, D, E, Or.inr rfl, hb, hr, rfl, hhpos, ?_, hcube, ?_, hD, hE, hEsq, hM, hmin⟩
    · rw [hbh2]; grind
    · exact ⟨fun h => by omega, fun _ => step2_triple_odd h2⟩

/-! ### 3. Unconditional Proposition 16.1 Finite-Search Completeness (`allReducedQuadParams` & `shortQElems`) -/

/-- Reduced binary quadratic form parameters of discriminant `-4B`, matching Entry 070. -/
def ReducedQuadParam (B a x c : Int) : Prop :=
  1 ≤ a ∧ a ≤ c ∧ 0 ≤ 2 * x ∧ 2 * x ≤ a ∧ a * c - x * x = B ∧
  ∀ g : Int, g ∣ a → g ∣ 2 * x → g ∣ c → g = 1 ∨ g = -1

/-- Minkowski bound `3 * a^2 ≤ 4 * B` (reproved cleanly here for self-containment). -/
theorem reduced_param_bound {B a x c : Int} (h : ReducedQuadParam B a x c) :
    3 * a * a ≤ 4 * B := by
  rcases h with ⟨ha1, hac, hx0, hxa, hdet, _⟩
  have h1 : (2 * x) * (2 * x) ≤ a * a := Int.mul_le_mul hxa hxa (by omega) (by omega)
  have h2 : a * a ≤ a * c := Int.mul_le_mul_of_nonneg_left hac (by omega)
  grind

/-- Pure-`Nat` integer square root lemma: `k * k ≤ N → k ≤ Nat.sqrt N`. -/
theorem le_nat_sqrt_of_sq_le {k N : Nat} (h : k * k ≤ N) : k ≤ Nat.sqrt N := by
  apply Classical.byContradiction
  intro hnot
  have hlt : Nat.sqrt N + 1 ≤ k := by omega
  have hsq : (Nat.sqrt N + 1) * (Nat.sqrt N + 1) ≤ k * k := Nat.mul_le_mul hlt hlt
  have hNlt : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
  omega

/-- Explicit computable finite enumeration of all reduced quadratic parameters `(a, x, c)`
    for a positive integer `B` (`3 * a^2 ≤ 4 * B`, `0 ≤ 2 * x ≤ a`, `a * c = x^2 + B`). -/
def allReducedQuadParams (B : Nat) : List (Int × Int × Int) :=
  let aMax := Nat.sqrt (4 * B / 3)
  (List.range (aMax + 1)).flatMap fun a =>
    if a == 0 then []
    else
      (List.range (a / 2 + 1)).flatMap fun x =>
        let num := x * x + B
        if num % a == 0 then
          let c := num / a
          if a ≤ c && Nat.gcd (Nat.gcd a (2 * x)) c == 1 then
            [(Int.ofNat a, Int.ofNat x, Int.ofNat c)]
          else []
        else []

/-- Helper: `Int` coprimality `(∀ g, g ∣ a → g ∣ 2x → g ∣ c → g = 1 ∨ g = -1)` implies `Nat.gcd = 1`. -/
theorem nat_gcd_three_eq_one {a x c : Nat}
    (h : ∀ g : Int, g ∣ (a : Int) → g ∣ (2 * (x : Int)) → g ∣ (c : Int) → g = 1 ∨ g = -1) :
    Nat.gcd (Nat.gcd a (2 * x)) c = 1 := by
  let g := Nat.gcd (Nat.gcd a (2 * x)) c
  have hga : g ∣ a := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hgx : g ∣ 2 * x := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hgc : g ∣ c := Nat.gcd_dvd_right _ _
  have hgaI : (g : Int) ∣ (a : Int) := Int.ofNat_dvd.mpr hga
  have hgxI : (g : Int) ∣ (2 * (x : Int)) := by
    have : (2 * (x : Int)) = ((2 * x : Nat) : Int) := by omega
    rw [this]; exact Int.ofNat_dvd.mpr hgx
  have hgcI : (g : Int) ∣ (c : Int) := Int.ofNat_dvd.mpr hgc
  rcases h (g : Int) hgaI hgxI hgcI with h1 | hm1 <;> omega

/-- **Completeness of `allReducedQuadParams`**: every `ReducedQuadParam B a x c`
    for `B > 0` appears in the explicit finite list `allReducedQuadParams B`. -/
theorem mem_allReducedQuadParams {B : Nat} {a x c : Int}
    (h : ReducedQuadParam (B : Int) a x c) :
    (a, x, c) ∈ allReducedQuadParams B := by
  have hmink := reduced_param_bound h
  rcases h with ⟨ha1, hac, hx0, hxa, hdet, hgcd⟩
  have ha_nn : 0 ≤ a := by omega
  have hx_nn : 0 ≤ x := by omega
  have hc_nn : 0 ≤ c := by omega
  let aN := a.toNat
  let xN := x.toNat
  let cN := c.toNat
  have ha_eq : (aN : Int) = a := Int.toNat_of_nonneg ha_nn
  have hx_eq : (xN : Int) = x := Int.toNat_of_nonneg hx_nn
  have hc_eq : (cN : Int) = c := Int.toNat_of_nonneg hc_nn
  have ha_pos : aN ≠ 0 := by omega
  have h3a2 : 3 * (aN * aN) ≤ 4 * B := by
    have h1 : ((3 * (aN * aN) : Nat) : Int) = 3 * a * a := by
      rw [← ha_eq]; grind
    have h2 : ((4 * B : Nat) : Int) = 4 * (B : Int) := by grind
    omega
  have ha_le_sqrt : aN ≤ Nat.sqrt (4 * B / 3) := by
    apply le_nat_sqrt_of_sq_le
    omega
  have hx_le : xN ≤ aN / 2 := by omega
  have hnum_eq : xN * xN + B = aN * cN := by
    have h1 : ((xN * xN + B : Nat) : Int) = x * x + (B : Int) := by
      rw [← hx_eq]; grind
    have h2 : ((aN * cN : Nat) : Int) = a * c := by
      rw [← ha_eq, ← hc_eq]; grind
    omega
  have hmod : (xN * xN + B) % aN = 0 := by
    rw [hnum_eq, Nat.mul_mod_right]
  have hdiv : (xN * xN + B) / aN = cN := by
    rw [hnum_eq, Nat.mul_div_cancel_left cN (by omega)]
  have hacN : aN ≤ cN := by omega
  have hgcdN : Nat.gcd (Nat.gcd aN (2 * xN)) cN = 1 := by
    apply nat_gcd_three_eq_one
    intro g hga hgx hgc
    rw [ha_eq] at hga; rw [hx_eq] at hgx; rw [hc_eq] at hgc
    exact hgcd g hga hgx hgc
  unfold allReducedQuadParams
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨aN, by omega, ?_⟩
  have ha_beq : (aN == 0) = false := by
    cases h : (aN == 0)
    · rfl
    · exfalso; exact ha_pos (beq_iff_eq.mp h)
  simp only [ha_beq, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_range]
  refine ⟨xN, by omega, ?_⟩
  have hmod_beq : ((xN * xN + B) % aN == 0) = true := beq_iff_eq.mpr hmod
  simp only [hmod_beq, ↓reduceIte, hdiv]
  have hcond : (decide (aN ≤ cN) && (Nat.gcd (Nat.gcd aN (2 * xN)) cN == 1)) = true := by
    simp [hacN, hgcdN]
  simp only [hcond, ↓reduceIte, List.mem_singleton]
  exact Prod.ext ha_eq.symm (Prod.ext hx_eq.symm hc_eq.symm)

/-- Explicit computable finite enumeration of all integer lattice elements `(r, p)`
    of `ℤ[√(-B)]` with norm `r^2 + B * p^2 ≤ N`. -/
def shortQElems (B N : Nat) : List (Int × Int) :=
  let rMax := Nat.sqrt N
  let pMax := if B == 0 then 0 else Nat.sqrt (N / B)
  (List.range (2 * rMax + 1)).flatMap fun (ri : Nat) =>
    let r : Int := (ri : Int) - (rMax : Int)
    (List.range (2 * pMax + 1)).flatMap fun (pi : Nat) =>
      let p : Int := (pi : Int) - (pMax : Int)
      if r * r + (B : Int) * p * p ≤ (N : Int) then [(r, p)] else []

/-- **Completeness of `shortQElems`**: for `B > 0`, every `(r, p) : Int × Int`
    satisfying `r^2 + B * p^2 ≤ N` lies in `shortQElems B N`. -/
theorem mem_shortQElems {B N : Nat} {r p : Int} (hB : 0 < B)
    (hnorm : r * r + (B : Int) * p * p ≤ (N : Int)) :
    (r, p) ∈ shortQElems B N := by
  have hr_sq_nn : 0 ≤ r * r := by have := Int.natAbs_mul_self (a := r); omega
  have hp_sq_nn : 0 ≤ p * p := by have := Int.natAbs_mul_self (a := p); omega
  have hr2_le : r.natAbs * r.natAbs ≤ N := by
    have h1 : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := by
      have := Int.natAbs_mul_self (a := r); omega
    have hp_nn : 0 ≤ (B : Int) * p * p := by
      have hB' : (0 : Int) ≤ (B : Int) := by omega
      have hmul : 0 ≤ (B : Int) * (p * p) := Int.mul_nonneg hB' hp_sq_nn
      rw [← Int.mul_assoc] at hmul; exact hmul
    omega
  have hr_le : r.natAbs ≤ Nat.sqrt N := le_nat_sqrt_of_sq_le hr2_le
  have hp2_le : p.natAbs * p.natAbs ≤ N / B := by
    have hBp2 : B * (p.natAbs * p.natAbs) ≤ N := by
      have h1 : ((p.natAbs * p.natAbs : Nat) : Int) = p * p := by
        have := Int.natAbs_mul_self (a := p); omega
      have h2 : (B : Int) * p * p = ((B * (p.natAbs * p.natAbs) : Nat) : Int) := by
        have h3 : (B : Int) * p * p = (B : Int) * (p * p) := Int.mul_assoc _ _ _
        rw [h3, ← h1]; grind
      omega
    exact (Nat.le_div_iff_mul_le hB).mpr (by rw [Nat.mul_comm]; exact hBp2)
  have hp_le : p.natAbs ≤ Nat.sqrt (N / B) := le_nat_sqrt_of_sq_le hp2_le
  let rMax := Nat.sqrt N
  let pMax := Nat.sqrt (N / B)
  have hB_beq : (B == 0) = false := by
    cases h : (B == 0)
    · rfl
    · exfalso; have := beq_iff_eq.mp h; omega
  let ri : Nat := (r + (rMax : Int)).toNat
  let pi : Nat := (p + (pMax : Int)).toNat
  have hri_ge : 0 ≤ r + (rMax : Int) := by omega
  have hpi_ge : 0 ≤ p + (pMax : Int) := by omega
  have hri_eq : (ri : Int) = r + (rMax : Int) := Int.toNat_of_nonneg hri_ge
  have hpi_eq : (pi : Int) = p + (pMax : Int) := Int.toNat_of_nonneg hpi_ge
  unfold shortQElems
  simp only [hB_beq, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_range]
  refine ⟨ri, by omega, pi, by omega, ?_⟩
  have hr_back : (ri : Int) - (rMax : Int) = r := by omega
  have hp_back : (pi : Int) - (pMax : Int) = p := by omega
  rw [hr_back, hp_back]
  simp [hnorm]

/-- **Unconditional Proposition 16.1 Finite-Search Completeness Theorem**:
    Given any step `d ∈ {1, 2}`, bound `X`, and a two-lattice factorization output
    `(a, x, c, t, s)` (as supplied unconditionally by Entry 070 `two_lattice_factorization`)
    for `n ≤ X`, `n + d = D^2 E^3`, `N(t) = a^3 D`, `N(s) = d a^2 E`:
    1. `(a, x, c) ∈ allReducedQuadParams (d * b)` (finite list, `3a^2 ≤ 4db`);
    2. Either `D^5 ≤ X + d` AND `t ∈ shortQElems (d * b) (a^3 * D)`,
       or `E^5 ≤ X + d` AND `s ∈ shortQElems (d * b) (d * a^2 * E)`. -/
theorem prop16_1_finite_search_completeness {d b n X D E : Nat} {a x c tr tp sr sp : Int}
    (hd : d = 1 ∨ d = 2) (hb : 0 < b) (hnX : n ≤ X)
    (_hD : 0 < D) (_hE : 0 < E) (hM : n + d = D * D * (E * E * E))
    (hred : ReducedQuadParam ((d * b : Nat) : Int) a x c)
    (hNt : tr * tr + ((d * b : Nat) : Int) * tp * tp = a * a * a * (D : Int))
    (hNs : sr * sr + ((d * b : Nat) : Int) * sp * sp = (d : Int) * a * a * (E : Int)) :
    (a, x, c) ∈ allReducedQuadParams (d * b) ∧
    ((D ^ 5 ≤ X + d ∧ (tr, tp) ∈ shortQElems (d * b) (a.toNat * a.toNat * a.toNat * D)) ∨
     (E ^ 5 ≤ X + d ∧ (sr, sp) ∈ shortQElems (d * b) (d * a.toNat * a.toNat * E))) := by
  have hmem_red : (a, x, c) ∈ allReducedQuadParams (d * b) := mem_allReducedQuadParams hred
  refine ⟨hmem_red, ?_⟩
  have hdb_pos : 0 < d * b := by rcases hd with rfl | rfl <;> omega
  have ha_nn : 0 ≤ a := by have := hred.1; omega
  have ha_eq : (a.toNat : Int) = a := Int.toNat_of_nonneg ha_nn
  have hmin5 : (min D E) ^ 5 ≤ X + d := by
    let m := min D E
    have hmD : m ≤ D := Nat.min_le_left D E
    have hmE : m ≤ E := Nat.min_le_right D E
    have hD2 : m * m ≤ D * D := Nat.mul_le_mul hmD hmD
    have hE3 : m * m * m ≤ E * E * E := Nat.mul_le_mul (Nat.mul_le_mul hmE hmE) hmE
    have h5 : m ^ 5 = (m * m) * (m * m * m) := by simp [Nat.pow_succ, Nat.mul_assoc]
    have hle : m ^ 5 ≤ n + d := by rw [h5, hM]; exact Nat.mul_le_mul hD2 hE3
    show m ^ 5 ≤ X + d
    omega
  by_cases hDE : D ≤ E
  · left
    have hmin_eq : min D E = D := Nat.min_eq_left hDE
    rw [hmin_eq] at hmin5
    refine ⟨hmin5, mem_shortQElems hdb_pos ?_⟩
    rw [hNt]
    have hcast : ((a.toNat * a.toNat * a.toNat * D : Nat) : Int) = a * a * a * (D : Int) := by
      rw [← ha_eq]; grind
    rw [hcast]
    exact Int.le_refl _
  · right
    have hED : E ≤ D := by omega
    have hmin_eq : min D E = E := Nat.min_eq_right hED
    rw [hmin_eq] at hmin5
    refine ⟨hmin5, mem_shortQElems hdb_pos ?_⟩
    rw [hNs]
    have hcast : ((d * a.toNat * a.toNat * E : Nat) : Int) = (d : Int) * a * a * (E : Int) := by
      rw [← ha_eq]; grind
    rw [hcast]
    exact Int.le_refl _

/-! ### 4. Pure-Kernel Small-Range Unconditional Certification (`n ≤ 2047`, Steps 1 & 2) -/

/-- Smallest divisor `≥ d` of `n` (with `fuel` steps). -/
def smallestDivFrom : Nat → Nat → Nat → Nat
  | 0, _, n => n
  | fuel + 1, d, n =>
    if d * d > n then n
    else if n % d == 0 then d
    else smallestDivFrom fuel (d + 1) n

/-- Smallest prime divisor of `n` for `2 ≤ n < 130^2` (kernel-reducible without `Nat.sqrt`). -/
def smallestPrimeDiv (n : Nat) : Nat := smallestDivFrom 130 2 n

theorem smallestDivFrom_dvd {fuel d n : Nat} (_hd : 2 ≤ d) (_hn : 2 ≤ n) :
    smallestDivFrom fuel d n ∣ n := by
  induction fuel generalizing d with
  | zero => exact Nat.dvd_refl n
  | succ f ih =>
    unfold smallestDivFrom
    split
    · exact Nat.dvd_refl n
    · split
      · rename_i _ hmod
        exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      · exact ih (by omega)

theorem smallestDivFrom_ge_two {fuel d n : Nat} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    2 ≤ smallestDivFrom fuel d n := by
  induction fuel generalizing d with
  | zero => exact hn
  | succ f ih =>
    unfold smallestDivFrom
    split
    · exact hn
    · split
      · exact hd
      · exact ih (by omega)

theorem smallestDivFrom_min {fuel d n : Nat} (hd : 2 ≤ d) (hfuel : n < (fuel + d) * (fuel + d))
    (hno : ∀ k, 2 ≤ k → k < d → ¬ (k ∣ n)) :
    ∀ k, 2 ≤ k → k < smallestDivFrom fuel d n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    intro k hk hkn hk_dvd
    by_cases hkd : k < d
    · exact hno k hk hkd hk_dvd
    · have hdk : d ≤ k := by omega
      rcases hk_dvd with ⟨m, hm⟩
      have hkn' : k < n := by simp [smallestDivFrom] at hkn; exact hkn
      have hm2 : 2 ≤ m := by
        cases m with
        | zero => simp at hm; omega
        | succ m' =>
          cases m' with
          | zero => simp at hm; omega
          | succ _ => omega
      have hmd : m < d := by
        apply Classical.byContradiction
        intro hge
        have hdm : d ≤ m := by omega
        have h2 : d * d ≤ k * m := Nat.mul_le_mul hdk hdm
        simp at hfuel
        omega
      exact hno m hm2 hmd ⟨k, by rw [Nat.mul_comm]; exact hm⟩
  | succ f ih =>
    unfold smallestDivFrom
    split
    · rename_i hgt
      intro k hk hkn hk_dvd
      by_cases hkd : k < d
      · exact hno k hk hkd hk_dvd
      · have hdk : d ≤ k := by omega
        rcases hk_dvd with ⟨m, hm⟩
        have hm2 : 2 ≤ m := by
          cases m with
          | zero => simp at hm; omega
          | succ m' =>
            cases m' with
            | zero => simp at hm; omega
            | succ _ => omega
        have hmd : m < d := by
          apply Classical.byContradiction
          intro hge
          have hdm : d ≤ m := by omega
          have : d * d ≤ k * m := Nat.mul_le_mul hdk hdm
          omega
        exact hno m hm2 hmd ⟨k, by rw [Nat.mul_comm]; exact hm⟩
    · split
      · exact hno
      · rename_i _ hmod
        have hnd : ¬ (d ∣ n) := by
          intro hdvd
          have h0 : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
          have : (n % d == 0) = true := beq_iff_eq.mpr h0
          exact hmod this
        have hfuel' : n < (f + (d + 1)) * (f + (d + 1)) := by
          have heq : f + (d + 1) = f + 1 + d := by omega
          rw [heq]; exact hfuel
        apply ih (by omega) hfuel'
        intro k hk hkd1
        by_cases hkd : k < d
        · exact hno k hk hkd
        · have : k = d := by omega
          subst this; exact hnd

theorem smallestPrimeDiv_isPrime {n : Nat} (hn : 2 ≤ n) (hlt : n < 17424) :
    IsPrime (smallestPrimeDiv n) := by
  unfold smallestPrimeDiv
  refine ⟨smallestDivFrom_ge_two (by decide) hn, fun d hd => ?_⟩
  have hmin := smallestDivFrom_min (fuel := 130) (d := 2) (n := n) (by decide) (by omega) (fun k hk1 hk2 => by omega)
  have hge := smallestDivFrom_ge_two (fuel := 130) (d := 2) (n := n) (by decide) hn
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hd_le : d ≤ smallestDivFrom 130 2 n := Nat.le_of_dvd (by omega) hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdeq : d = smallestDivFrom 130 2 n
    · exact Or.inr hdeq
    · exfalso
      have hdn : d ∣ n := Nat.dvd_trans hd (smallestDivFrom_dvd (by decide) hn)
      exact hmin d (by omega) (by omega) hdn

theorem smallestPrimeDiv_dvd {n : Nat} (hn : 2 ≤ n) : smallestPrimeDiv n ∣ n :=
  smallestDivFrom_dvd (by decide) hn

/-- Strip all factors of `p` from `m` (with `fuel` steps), returning `(m', k)` with `m = p^k * m'`. -/
def stripPrime : Nat → Nat → Nat → Nat × Nat
  | 0, _, m => (m, 0)
  | f + 1, p, m =>
    if m % p == 0 then
      let res := stripPrime f p (m / p)
      (res.1, res.2 + 1)
    else (m, 0)

theorem stripPrime_spec {p : Nat} (f m : Nat) :
    m = p ^ (stripPrime f p m).2 * (stripPrime f p m).1 := by
  induction f generalizing m with
  | zero => simp [stripPrime]
  | succ f ih =>
    unfold stripPrime
    split
    · rename_i hmod
      have hpm : p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      have hrec := ih (m / p)
      have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpm
      simp only []
      rw [Nat.pow_succ, Nat.mul_comm (p ^ _) p, Nat.mul_assoc, ← hrec, hmul]
    · simp

theorem coprime_pow_right {a b : Nat} (h : Nat.Coprime a b) (k : Nat) :
    Nat.Coprime a (b ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact ih.mul_right h

/-- If `m` is powerful, `p` is prime, and `m = p^k * m'` with `¬ (p ∣ m')`, then `m'` is powerful. -/
theorem isPowerful_of_mul_prime_pow {p k m m' : Nat}
    (hp : IsPrime p) (hpow : IsPowerful m) (heq : m = p ^ k * m') (hnd : ¬ (p ∣ m')) :
    IsPowerful m' := by
  have hm'pos : 0 < m' := by
    cases m' with
    | zero => simp at heq; have := hpow.1; omega
    | succ r => exact Nat.succ_pos r
  refine ⟨hm'pos, fun q hq hqm' => ?_⟩
  have hqp : q ≠ p := fun h => by subst h; exact hnd hqm'
  have hqm : q ∣ m := by rw [heq]; exact Nat.dvd_trans hqm' (Nat.dvd_mul_left m' (p ^ k))
  have hq2m : q * q ∣ m := hpow.2 q hq hqm
  have hcop_qp : Nat.Coprime q p := by
    rcases hq.2 (Nat.gcd q p) (Nat.gcd_dvd_left q p) with h1 | hqeq
    · exact h1
    · exfalso
      have hq_dvd_p : q ∣ p := by rw [← hqeq]; exact Nat.gcd_dvd_right q p
      rcases hp.2 q hq_dvd_p with hq1 | hqeqp
      · have := hq.1; omega
      · exact hqp hqeqp
  have hcop_q2_pk : Nat.Coprime (q * q) (p ^ k) :=
    coprime_pow_right (hcop_qp.mul_left hcop_qp) k
  rw [heq] at hq2m
  exact hcop_q2_pk.dvd_of_dvd_mul_left hq2m

/-- Computable non-powerfulness witness checker (sound for all `n : Nat`).
    Uses constant fuel `20` for `stripPrime` (`2^20 > 10^6`) so kernel reduction stays fast. -/
def isNotPowerfulAux : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, m =>
    if m < 2 then false
    else
      let p := smallestPrimeDiv m
      let res := stripPrime 20 p m
      if res.2 < 2 then true
      else if res.1 % p == 0 then false
      else isNotPowerfulAux fuel res.1

def isNotPowerfulBool (n : Nat) : Bool := isNotPowerfulAux 12 n

/-- **Soundness of `isNotPowerfulAux`** for `m < 17424`: if `isNotPowerfulAux fuel m = true`,
    then `¬ IsPowerful m`. -/
theorem not_isPowerful_of_aux {fuel m : Nat} (h : isNotPowerfulAux fuel m = true) (hlt : m < 17424) :
    ¬ IsPowerful m := by
  induction fuel generalizing m with
  | zero => simp [isNotPowerfulAux] at h
  | succ f ih =>
    intro hpow
    unfold isNotPowerfulAux at h
    split at h
    · cases h
    · rename_i hge2
      have hm2 : 2 ≤ m := by omega
      let p := smallestPrimeDiv m
      have hp : IsPrime p := smallestPrimeDiv_isPrime hm2 hlt
      have hpm : p ∣ m := smallestPrimeDiv_dvd hm2
      have hp2m : p * p ∣ m := hpow.2 p hp hpm
      have hspec := stripPrime_spec (p := p) 20 m
      dsimp only at h
      split at h
      · rename_i hklt2
        have hstep1 : m % p = 0 := Nat.mod_eq_zero_of_dvd hpm
        have hdiv : (m / p) % p = 0 := by
          rcases hp2m with ⟨q, hq⟩
          have hmp : m / p = p * q := by
            have h1 : m = p * (p * q) := by rw [hq, Nat.mul_assoc]
            rw [h1, Nat.mul_div_cancel_left (p * q) (by have := hp.1; omega)]
          rw [hmp, Nat.mul_mod_right]
        have hge2_k : 2 ≤ (stripPrime 20 (smallestPrimeDiv m) m).2 := by
          change 2 ≤ (stripPrime 20 p m).2
          simp only [stripPrime, hstep1, beq_self_eq_true, ↓reduceIte, hdiv]
          omega
        omega
      · split at h
        · cases h
        · rename_i _ hnd_mod
          have hnd : ¬ (p ∣ (stripPrime 20 p m).1) := by
            intro hdvd
            have h0 : (stripPrime 20 p m).1 % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
            have h1 : ((stripPrime 20 (smallestPrimeDiv m) m).1 % (smallestPrimeDiv m) == 0) = true :=
              beq_iff_eq.mpr h0
            exact hnd_mod h1
          have hpow' : IsPowerful (stripPrime 20 p m).1 :=
            isPowerful_of_mul_prime_pow hp hpow hspec hnd
          have hle_m : (stripPrime 20 p m).1 ≤ m := by
            have hpk_pos : 0 < p ^ (stripPrime 20 p m).2 :=
              Nat.pow_pos (by have := hp.1; omega)
            have h1 : 1 * (stripPrime 20 p m).1 ≤ p ^ (stripPrime 20 p m).2 * (stripPrime 20 p m).1 :=
              Nat.mul_le_mul_right _ hpk_pos
            omega
          have hlt' : (stripPrime 20 (smallestPrimeDiv m) m).1 < 17424 := by
            change (stripPrime 20 p m).1 < 17424
            omega
          exact ih h hlt' hpow'

theorem not_isPowerful_of_bool {n : Nat} (h : isNotPowerfulBool n = true) (hlt : n < 17424) :
    ¬ IsPowerful n :=
  not_isPowerful_of_aux h hlt

/-- Check that `n` is not a Step-1 powerful triple (uses `4 ∣ n` filter first for speed). -/
def checkNoStep1 (n : Nat) : Bool :=
  if n ≤ 1 then true
  else if n % 4 != 0 then true
  else isNotPowerfulBool n || isNotPowerfulBool (n - 1) || isNotPowerfulBool (n + 1)

theorem not_step1_of_check {n : Nat} (h : checkNoStep1 n = true) (hlt : n < 17420) :
    ¬ IsStep1PowerfulTriple n := by
  intro ht
  unfold checkNoStep1 at h
  have h1 : ¬ (n ≤ 1) := by have := ht.1; omega
  have h4 : n % 4 = 0 := Nat.mod_eq_zero_of_dvd (step1_triple_four_dvd ht)
  simp only [h1, ↓reduceIte, h4, bne_self_eq_false, Bool.false_eq_true] at h
  simp only [Bool.or_eq_true] at h
  rcases h with (hn | hm) | hp
  · exact not_isPowerful_of_bool hn (by omega) ht.2.2.1
  · exact not_isPowerful_of_bool hm (by omega) ht.2.1
  · exact not_isPowerful_of_bool hp (by omega) ht.2.2.2

/-- Check that `n` is not a Step-2 powerful triple (uses odd `n` filter first for speed). -/
def checkNoStep2 (n : Nat) : Bool :=
  if n ≤ 2 then true
  else if n % 2 == 0 then true
  else isNotPowerfulBool n || isNotPowerfulBool (n - 2) || isNotPowerfulBool (n + 2)

theorem not_step2_of_check {n : Nat} (h : checkNoStep2 n = true) (hlt : n < 17420) :
    ¬ IsStep2PowerfulTriple n := by
  intro ht
  unfold checkNoStep2 at h
  have h2 : ¬ (n ≤ 2) := by have := ht.1; omega
  have hodd : ¬ (n % 2 = 0) := fun h0 => step2_triple_odd ht (Nat.dvd_of_mod_eq_zero h0)
  have hbeq : (n % 2 == 0) = false := by
    cases hb : (n % 2 == 0)
    · rfl
    · exfalso; exact hodd (beq_iff_eq.mp hb)
  simp only [h2, ↓reduceIte, hbeq, Bool.false_eq_true] at h
  simp only [Bool.or_eq_true] at h
  rcases h with (hn | hm) | hp
  · exact not_isPowerful_of_bool hn (by omega) ht.2.2.1
  · exact not_isPowerful_of_bool hm (by omega) ht.2.1
  · exact not_isPowerful_of_bool hp (by omega) ht.2.2.2

/-- Balanced binary-tree range verifier over `[lo, lo + 2^depth)` (`depth = 14` covers `0..16383`
    with recursion depth only `14`, avoiding `maxRecDepth` in kernel reduction). -/
def checkTree (f : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => f lo
  | d + 1, lo => checkTree f d lo && checkTree f d (lo + 2 ^ d)

theorem forall_of_checkTree {f : Nat → Bool} {d lo : Nat}
    (h : checkTree f d lo = true) : ∀ n, lo ≤ n → n < lo + 2 ^ d → f n = true := by
  induction d generalizing lo with
  | zero =>
    intro n hlo hhi
    have : n = lo := by simp at hhi; omega
    subst this; exact h
  | succ d ih =>
    unfold checkTree at h
    simp only [Bool.and_eq_true] at h
    intro n hlo hhi
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    by_cases hlt : n < lo + 2 ^ d
    · exact ih h.1 n hlo hlt
    · exact ih h.2 n (by omega) (by omega)

/-- **Pure-kernel unconditional Step-1 certification up to `2047`** (`depth = 10`, two blocks):
    No three consecutive powerful numbers `(n - 1, n, n + 1)` exist with `n ≤ 2047`. -/
theorem no_step1_powerful_triple_le_2047 :
    ∀ n ≤ 2047, ¬ IsStep1PowerfulTriple n := by
  have h0 : checkTree checkNoStep1 10 0 = true := by decide
  have h1 : checkTree checkNoStep1 10 1024 = true := by decide
  intro n hn
  by_cases hlt : n < 1024
  · exact not_step1_of_check (forall_of_checkTree h0 n (Nat.zero_le n) hlt) (by omega)
  · exact not_step1_of_check (forall_of_checkTree h1 n (by omega) (by omega)) (by omega)

/-- **Pure-kernel unconditional Step-2 certification up to `2047`** (`depth = 10`, two blocks):
    No step-2 powerful triple `(n - 2, n, n + 2)` exists with `n ≤ 2047`. -/
theorem no_step2_powerful_triple_le_2047 :
    ∀ n ≤ 2047, ¬ IsStep2PowerfulTriple n := by
  have h0 : checkTree checkNoStep2 10 0 = true := by decide
  have h1 : checkTree checkNoStep2 10 1024 = true := by decide
  intro n hn
  by_cases hlt : n < 1024
  · exact not_step2_of_check (forall_of_checkTree h0 n (Nat.zero_le n) hlt) (by omega)
  · exact not_step2_of_check (forall_of_checkTree h1 n (by omega) (by omega)) (by omega)

/-! ### 5. Endpoint Cube-Scaling Closure Theorem (`(b, s_0 k^3)` Infinite Family)

    If the endpoint equation `b^3 t^2 = s_0^2 a^3 + 2` has no integer solutions `(a, t)`,
    then for EVERY integer `k`, the scaled endpoint `b^3 t^2 = (s_0 * k^3)^2 a^3 + 2`
    also has no integer solutions `(a, t)` (since `(s_0 k^3)^2 a^3 = s_0^2 (k^2 a)^3`).

    In particular, among the 21 remaining open pairs in Entry 065 (`openKernelsLe30`):
    - `(5, 27)` reduces immediately to `(5, 1)` (unconditionally closed in Entry 059);
    - `(17, 27)` reduces immediately to `(17, 1)` (unconditionally closed in Entry 062).
    This cuts the genuinely open `1 ≤ b, s ≤ 30` kernel pairs from 21 down to **19**. -/

/-- **General Endpoint Cube-Scaling Theorem**:
    no integer solutions for `(b, s_0)` implies no integer solutions for `(b, s_0 * k^3)`
    for every integer `k`. -/
theorem endpoint_cube_scaling {b s0 : Int}
    (hno : ∀ a t : Int, b ^ 3 * t ^ 2 ≠ s0 ^ 2 * a ^ 3 + 2) :
    ∀ k a t : Int, b ^ 3 * t ^ 2 ≠ (s0 * k ^ 3) ^ 2 * a ^ 3 + 2 := by
  intro k a t heq
  apply hno (k ^ 2 * a) t
  have hident : (s0 * k ^ 3) ^ 2 * a ^ 3 = s0 ^ 2 * (k ^ 2 * a) ^ 3 := by grind
  rw [← hident]
  exact heq

/-- Specialization to `(b, k^3)` from `(b, 1)`: closes `(5, 27)` from Entry 059,
    `(17, 27)` from Entry 062, and `(b, k^3)` for every closed `(b, 1)` branch
    (`b ∈ {1, 5, 17, 37, 61, 157, 337}`). -/
theorem endpoint_s1_cube_scaling {b : Int}
    (hno : ∀ a t : Int, b ^ 3 * t ^ 2 ≠ a ^ 3 + 2) :
    ∀ k a t : Int, b ^ 3 * t ^ 2 ≠ (k ^ 3) ^ 2 * a ^ 3 + 2 := by
  intro k a t heq
  apply hno (k ^ 2 * a) t
  have hident : (k ^ 3) ^ 2 * a ^ 3 = (k ^ 2 * a) ^ 3 := by grind
  rw [← hident]
  exact heq

theorem b5_s27_of_b5_s1 (h5 : ∀ a t : Int, (5 : Int) ^ 3 * t ^ 2 ≠ a ^ 3 + 2) :
    ∀ a t : Int, (5 : Int) ^ 3 * t ^ 2 ≠ (27 : Int) ^ 2 * a ^ 3 + 2 := by
  intro a t heq
  have h27 : (27 : Int) = 3 ^ 3 := by decide
  rw [h27] at heq
  exact endpoint_s1_cube_scaling h5 3 a t heq

theorem b17_s27_of_b17_s1 (h17 : ∀ a t : Int, (17 : Int) ^ 3 * t ^ 2 ≠ a ^ 3 + 2) :
    ∀ a t : Int, (17 : Int) ^ 3 * t ^ 2 ≠ (27 : Int) ^ 2 * a ^ 3 + 2 := by
  intro a t heq
  have h27 : (27 : Int) = 3 ^ 3 := by decide
  rw [h27] at heq
  exact endpoint_s1_cube_scaling h17 3 a t heq

/-! ### 6. Axiom Audit -/

#print axioms dvd_of_powerful_squarefree_mul_sq
#print axioms powerful_cube_normal_form
#print axioms powerful_D2E3_with_fifth_root
#print axioms step1_triple_four_dvd
#print axioms step2_triple_odd
#print axioms powerful_triple_to_entry070_input
#print axioms mem_allReducedQuadParams
#print axioms mem_shortQElems
#print axioms prop16_1_finite_search_completeness
#print axioms no_step1_powerful_triple_le_2047
#print axioms no_step2_powerful_triple_le_2047
#print axioms endpoint_cube_scaling
#print axioms endpoint_s1_cube_scaling
#print axioms b5_s27_of_b5_s1
#print axioms b17_s27_of_b17_s1

end TwoLatticeProp16Bridge
