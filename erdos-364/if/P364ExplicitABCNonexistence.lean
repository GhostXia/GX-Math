/-
  P364ExplicitABCNonexistence.lean
  ---------------------------------
  Zero-dependency pure Lean 4.36.0 module for Erdős Problem #364
  (Direction K: small-constant explicit `abc`, exact epsilon calibration, and
  finite-search / discriminant-sieve nonexistence templates).

  This file gives conditional reductions for Erdős #364. The final section proves
  that Nitaj's triple REFUTES the small global abc premises used below.
  For q = 3, 4, 5 it excludes K ≤ 131, 1134, 4129 respectively. The numerical
  cutoffs remain arithmetic calibrations only. Larger K require separate proofs.

  ============================================================================
  1. THE INTERFACE: EXACT EXPONENT MATCHING FOR ε = p / q
  ============================================================================

  `ExplicitAbcAt p q K` is the pure-`Nat`, denominator-cleared statement

      ∀ a b c, 0 < a → 0 < b → gcd a b = 1 → a + b = c →
          c ^ q ≤ K ^ q * rad (a * b * c) ^ (q + p).

  Dividing by `K^q` and taking `q`-th roots, this is exactly

      c ≤ K * rad(a * b * c) ^ (1 + p / q),

  i.e. explicit `abc` with exponent `1 + ε`, `ε = p / q`, and constant `K`
  (the constant is `K`, NOT `K^(q+p)`). This is the same normalization as the
  MIT-verified Alpöge–Anonymous–Claude bridge: with `q = n + 1`, `p = 1`,
  `K = tower 3 (12 * n + 90)`, it is *verbatim* `AlpogeAbcInequalityAt n` of
  `erdos-364/if/P364FromAlpogeClaudeABC.lean`, namely

      c ^ (n + 1) ≤ K ^ (n + 1) * rad(a * b * c) ^ (n + 2).

  (`alpoge_interface_agrees` records this equivalence; `alpoge_general_cutoff`,
  `alpoge_explicit_cutoff`, `alpoge_critical_disc_bound` and
  `alpoge_cubePair_sharpened_bound` recover Track 1's cutoffs.)
  With this normalization the two cutoffs are:

    * General triple cutoff, ε = p/q < 1/3 (`3*p < q`):
          (x + 1) ^ (q - 3*p) < K ^ (2*q).
      (NOT `K ^ (2*(q+p))`; that exponent belongs to the different
      normalization `c^q ≤ K^(q+p) * rad^(q+p)`, which puts `K^(q+p)` rather
      than `K^q` on the right. The requested numeric thresholds `K ≤ 56` at
      ε = 1/4 (`56^8 < 10^14 < 57^8`) and `K ≤ 630` at ε = 1/5 are the ones for
      `K^(2*q)`.)
    * General CubePair/triple bound, `3*p ≤ q` (`q = 4` at ε=1/4, `q = 5` at
      ε=1/5, `q = 3*p` at ε=1/3):
          (a * b) ^ (q + p) * (x + 1) ^ (q - 3*p) < K ^ (2*q),
      where `x = a^3 * s^2` and `x + 2 = b^3 * t^2` are the canonical squarefree
      cube-kernel splittings of the two endpoints of a powerful triple.
      At `q = 3*p` (`ε = 1/3`, `p = 1`) this is `(a*b)^4 < K^6`, i.e.
          (a * b) ^ 2 < K ^ 3.

  ============================================================================
  2. WHAT IS PROVED HERE (all zero-dependency, pure `Nat`, standard axioms)
  ============================================================================

  (A) Pure-`Nat` radical and powerful-number toolkit (`rad`, `IsPowerful`,
      `Squarefree`), including `rad_sq_le_of_powerful`, the cube-kernel
      saving `cubePair_rad_sq_mul_disc_lt`, and the unconditional radical
      bound `powerful_triple_rad_sq_lt`.

  (B) Canonical squarefree cube-kernel normal form (Entry 009's cube parts,
      re-proved from scratch):
          `triple_kernel_exists`:
          every consecutive powerful triple `x, x+1, x+2` admits
          `a, b, s, t` with `a, b` squarefree, `gcd a b = 1`,
          `(a,b) ≡ (3,5)` or `(7,1) (mod 8)`, `x = a^3 * s^2`,
          `x + 2 = b^3 * t^2`, packaged as `TripleKernelData`.
          In particular `triple_X_ge_28` : `x + 1 ≥ 28`.

  (C) Exact cutoffs derived from `ExplicitAbcAt`:
        `general_triple_cutoff`     : `(x+1)^(q-3p) < K^(2q)` for `3p < q`;
        `cubePair_triple_bound`     : `(a*b)^(q+p) * (x+1)^(q-3p) < K^(2q)`
                                      for `3p ≤ q`;
        `critical_triple_disc_bound`: `(a*b)^2 < K^3` at `ε = 1/3`.

  (D) Concrete numeric constants (all kernel-checked by `decide`/`omega`):
        ε = 1/4: `x+1 < K^8`;  `K ≤ 56  →  x+1 < 10^14` (`56^8 = 96717311574016`);
                                  `K ≤ 42  →  x+1 < 10^13` (`42^8 = 9682651996416`);
                                  sharp: `57^8 > 10^14+1`, `43^8 > 10^13+1`.
        ε = 1/5: `(x+1)^2 < K^10`, i.e. `x+1 < K^5`;
                                  `K ≤ 630 →  x+1 < 10^14` (`630^5 = 99243654300000`);
                                  `K ≤ 398 →  x+1 < 10^13` (`398^5 = 9986547231968`);
                                  sharp: `631^5 > 10^14+1`, `399^5 > 10^13+1`.
        ε = 1/3: `(a*b)^2 < K^3`; `K ≤ 9 → (a*b)^2 < 729`;
                                  `K ≤ 10 → (a*b)^2 < 1000` (so `a*b ≤ 31`).
      Discriminant `(a*b)^2 ≤ 900` thresholds:
        ε = 1/3: `K ≤ 9` (`disc_le_900_of_K_le_9_at_eps_one_third`);
        ε = 1/4: `K ≤ 14` (`disc_le_900_of_K_le_14_at_eps_one_quarter`), sharp
                 `14^8 ≤ 39^5*28 < 15^8` (the simple `(a*b)^5 < K^8` bound
                 alone gives `K ≤ 8`);
        ε = 1/5: `K ≤ 17` (`disc_le_900_of_K_le_17_at_eps_one_fifth`), sharp
                 `17^10 ≤ 39^6*28^2 < 18^10` (the simple `(a*b)^6 < K^10` bound
                 alone gives `K ≤ 7`).
      These reproduce the Task 4A calibration (`work/abc/report.md`) exactly.

  (E) Two implications with refuted premises (single explicit `abc` instance, NO
      finite check, NO Entry 022, NO sieve coverage):
        * `global_nonexistence_of_explicitABC_K7_eps_one_fifth`:
              `ExplicitAbcAt 1 5 7` alone ⇒ `∀ x, ¬ IsPowerfulTriple x`.
          Proof: `(a*b)^6 (x+1)^2 < 7^10` with `x+1 ≥ 28` gives `a*b ≤ 8`;
          forced residues leave `(a,b) = (7,1)`; then `X = 343 s^2 + 1 ≥ 344`
          while `7^6 X^2 < 7^10` gives `X < 49`, contradiction.
        * `global_nonexistence_of_explicitABC_K8_eps_one_quarter`:
              `ExplicitAbcAt 1 4 8` alone ⇒ `∀ x, ¬ IsPowerfulTriple x`.
          Proof: `(a*b)^5 (x+1) < 8^8` with `x+1 ≥ 28` gives `a*b ≤ 14`;
          forced residues leave `(a,b) = (7,1)`; then `x+1 ≤ 998` forces `s = 1`,
          so `x + 2 = 345 = t^2`, impossible by `not_square_345`.
      Both implications are vacuous. See `not_explicitAbcAt_one_fifth` and
      `not_explicitAbcAt_one_quarter` below. Their local bounds can be reused
      if established separately on a restricted family.

  (F) Global nonexistence templates:
        * `global_nonexistence_of_explicitABC_and_finiteCheck`:
              `ExplicitAbcAt p q K` + `K^(2q) ≤ N^(q-3p)` + `FiniteCheck N`
              ⇒ `∀ x, ¬ IsPowerfulTriple x`;
          concrete `..._1e14` forms:
              `global_nonexistence_of_explicitABC_and_finiteCheck_1e14`
                  (`K ≤ 56` at ε = 1/4),
              `global_nonexistence_of_explicitABC_and_finiteCheck_1e14_eps_one_fifth`
                  (`K ≤ 630` at ε = 1/5).
        * `global_nonexistence_of_explicitABC_and_disc_sieve`:
              `ExplicitAbcAt 1 3 K` + `K^3 ≤ C` + `DiscSieveCoverage C`
              ⇒ `∀ x, ¬ IsPowerfulTriple x`;
          instantiations `..._900` (`K ≤ 9`), `..._1000` (`K ≤ 10`),
          `..._225` (`K ≤ 6`), ALL explicitly conditional on the coverage
          hypothesis (see the caveat below).

  (G) Entry 022 instantiation (counterfactual for these K): `Entry022CertifiedB1` is exactly the
      statement of `CertifiedB1.no_b1_triple_up_to_1e13` in
      `erdos-364/lean/pure/CertifiedB1.lean` (no triple with square upper
      endpoint `x+2 = t^2` and `x+1 ≤ 10^13`). Under the `K ≤ 56` cutoff
      (`x+1 < 10^14`) together with Entry 022, any counterexample with square
      upper endpoint must lie in the upper window `10^13 < x+1 < 10^14`;
      `entry022_residual_under_K_le_56` states this precisely, and
      `global_nonexistence_of_explicitABC_1e14_of_entry022_and_residual_checks`
      reduces `FiniteCheck (10^14)` to that window plus the non-square branch.
      `discSieveCoverage_225_of_entry022` proves `DiscSieveCoverage 225` from
      Entry 022 + the bound `x+1 ≤ 10^13`; combined with `K ≤ 42` at ε = 1/4,
      `global_nonexistence_of_explicitABC_K6_K42_and_entry022` gives a rigorous
      `(a*b)^2 < 225` closure with no coverage hypothesis.

  (H) Quantitative comparison with Track 1's tower constants:
        `56^8 < 10^14 < tower 3 126` and `900 < (tower 3 114)^3`
        (also `729 < (tower 3 114)^3`, `56^8 < tower 3 126`), proved by explicit
        small-exponent rewriting, never by evaluating the huge tower.
        The concrete thresholds `K = 56`, `42`, `14`, `9`, `8`, `7`, `630`, `398`,
        `17` are therefore enormously smaller than the MIT/Alpöge tower constants,
        and all the displayed small global premises are false.

  ============================================================================
  3. HONEST BOUNDARY (READ BEFORE CITING ANY RESULT)
  ============================================================================

  * The last section disproves `ExplicitAbcAt 1 q K` for each small K used
    in its respective example. This includes the K=6 and K=42 assumptions
    combined with Entry 022. No conclusion about the tower bounds follows.
  * The MIT-verified Alpöge–Anonymous–Claude `abc` gives the huge towers
        K = tower 3 126 at ε = 1/4,   K = tower 3 114 at ε = 1/3,
    not the small constants calibrated here. In our normalization, Alpöge's
    hypothesis at `n = 3` is `ExplicitAbcAt 1 4 (tower 3 126)` and at `n = 2`
    is `ExplicitAbcAt 1 3 (tower 3 114)`. The comparison theorems prove only
    that the *numbers* `56^8`, `10^14`, `900` are far below the tower values;
    they do not derive a small `K`.
  * Baker 2004 (effective linear-forms-in-logarithms / explicit `abc` bounds)
    does NOT yield these thresholds. Per the Task 4A calibration
    (`work/abc/report.md`), Baker's `c < (6/5) N (ln N)^ω / ω!` gives the direct
    triple bounds `X < 6.976·10^6` (ω=3), `3.477·10^9` (ω=4), `1.872·10^12`
    (ω=5) but `1.060·10^15` (ω=6) and worse thereafter; it reaches `10^14` only
    for `ω ∈ {3,4,5}`. Effective `K_eff(1/3)` at `N=10^42, ω=18` is about
    `1.026·10^6`, versus the required `9` (disc) or `56`/`630` (triple), and
    Baker alone gives no uniform `ab ≤ 30` bound. Nothing here derives any
    small `K` from Baker 2004 or from any other effective theorem.
  * Finite search / sieve coverage remains conditional / assumed:
      - `FiniteCheck (10^14)` is NOT proved in this repository. The external
        literature claim of a kernel-certified verification below `10^14`
        (arXiv:2609.25011, cited in Entry 012 and the root README) is not
        reproduced or imported here. The only in-repository finite certificate
        used below is Entry 022's `b = 1` branch bound up to `X ≤ 10^13`
        (`Entry022CertifiedB1`, an interface hypothesis here because this file
        has zero imports).
      - `DiscSieveCoverage 900`, `DiscSieveCoverage 1000` and
        `DiscSieveCoverage 225` are NOT proved from the listed unconditional
        sieves, and in fact are NOT consequences of Entries 030, 040, 041, 043,
        059 alone:
          · `(7,1,617,11427)` is a genuine `CubePairData` solution with
            `(a*b)^2 = 49`, `X = 130576328 = 2^3 * 29 * 197 * 2857` (middle
            non-powerful, witness 29), and is killed by none of Entry 030
            (no `(7,1)`), Entry 041 (`s = 617 > 30`), Entry 040 (only
            `(b,s) = (1,1)`) or Entry 043 (`(1,7)`);
          · `(3,5,715893,332717)` is a genuine `CubePairData` solution with
            `(a*b)^2 = 225`, `X = 13837575261124 = 2^2 * 19 * 61 * 199 * 1381 * 10861`
            (middle non-powerful, witness 19), and is killed by none of Entry
            030 (no `(3,5)`), Entry 041 (`s = 715893 > 30`), Entry 043 or Entry
            059 (only `(5,1)`).
        Both are kernel-checked below (`explicit_endpoint_solution_3_5`,
        `explicit_endpoint_solution_7_1`, `admissible_3_5`), and show that
        endpoint-level coverage by those sieves is vacuous for `C ≤ 49` and
        fails for every `C > 49`. `DiscSieveCoverage C` (which also requires a
        powerful middle term) is not refuted by these non-powerful middles, but
        it cannot be proved for `C > 49` from the kill disjunction alone.
        `..._900`, `..._1000` and `..._225` are therefore stated ONLY under the
        explicit coverage hypothesis.
      - The clean threshold that IS available from in-repository arithmetic:
        `(a*b)^2 < 225` means `ab ≤ 14`; the only admissible `(a,b)` is `(7,1)`,
        so `b = 1`, and Entry 022 closes the entire `b = 1` branch for
        `X ≤ 10^13`. With `K ≤ 42` at ε = 1/4 forcing `X < 10^13`,
        `global_nonexistence_of_explicitABC_K6_K42_and_entry022` is rigorous
        from its three explicit hypotheses. (Entry 040 alone only kills
        `s = 1`; Entry 041 kills `s ≤ 30` except `s ∈ {1,7,17,23}`; Entries
        040/043 kill `s = 1, 7`; `(1,17)` and `(1,23)` are the open branches of
        Entries 041/047. It is Entry 022, not Entry 040 alone, that closes
        `(7,1)` for `X ≤ 10^13`.)
      - The K=7 and K=8 implications use the refuted global hypotheses
        `ExplicitAbcAt 1 5 7` and `ExplicitAbcAt 1 4 8`. Neither can yield
        an unconditional proof of nonexistence.
  * `ExplicitAbcAt` is an effective `abc` statement in pure `Nat`; it does not
    assert the `abc` conjecture itself beyond the stated finite constant.

  ============================================================================
  4. VERIFICATION
  ============================================================================

      & "E:\GDBH\lean-4.36.0-windows\bin\lean.exe" erdos-364\if\P364ExplicitABCNonexistence.lean

  Zero imports (only Lean 4.36.0 `Init`), no Mathlib, no `Real`, no `sorry`,
  no `admit`, no `axiom`, no `native_decide`; standard axioms
  `[propext, Classical.choice, Quot.sound]` only; 0 warnings.

  Credit: the radical/powerful toolkit and `cubePair_rad_sq_mul_disc_lt` are
  adapted from `erdos-364/if/P364FromAlpogeClaudeABC.lean` (Direction I);
  the `powerful_eq_sq_mul_cube`-style induction and Entry 022 interface follow
  `erdos-364/lean/pure/CertifiedB1.lean`. The cube-kernel splittings,
  `ExplicitAbcAt` interface, exact ε-cutoffs, numeric calibration, sharp
  small-`K` closures, finite-check and discriminant-sieve templates, Entry 022
  residual analysis, and tower comparisons are new to this module. Numeric
  calibration cross-checked against Task 4A (`work/abc/report.md`).
-/

namespace P364ExplicitABCNonexistence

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

/-! ### 4. Squarefree Kernels, Triple Data, and the Canonical Cube-Kernel Splitting -/

/-- Squarefree natural number (with `Squarefree 1` holding vacuously). -/
def Squarefree (n : Nat) : Prop :=
  ∀ p : Nat, IsPrime p → ¬ (p * p ∣ n)

/-- Three consecutive powerful numbers. -/
def IsPowerfulTriple (x : Nat) : Prop :=
  IsPowerful x ∧ IsPowerful (x + 1) ∧ IsPowerful (x + 2)

/-! #### 4.1 Elementary prime and divisor helpers -/

private theorem exists_prime_dvd (n : Nat) (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hpr : ∀ d, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, hpr⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        by_cases h : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
        · exact h
        · exfalso; apply hpr; intro d hd
          by_cases h1 : d = 1
          · exact Or.inl h1
          by_cases h2 : d = n
          · exact Or.inr h2
          exact absurd ⟨d, hd, h1, h2⟩ h
      obtain ⟨d, hd, hd1, hdn⟩ := hex
      have hd_pos : 0 < d := by
        by_cases h0 : d = 0
        · subst h0; obtain ⟨k, hk⟩ := hd; omega
        omega
      have hd_lt : d < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hdn
      obtain ⟨p, hp, hpd⟩ := ih d hd_lt (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

/-- If `p` is prime and `p^2 ∣ n`, then `n / p^2` is powerful, unless `p^3 ∤ n`
    (in which case `p` is removed completely) or `p^4 ∣ n` (in which case `p^2`
    can be pulled off again). -/
private theorem powerful_div_pow2 {n p : Nat} (hn : IsPowerful n) (hp : IsPrime p)
    (hd2 : p * p ∣ n) (hcase : p * p * p * p ∣ n ∨ ¬ (p * p * p ∣ n)) :
    IsPowerful (n / (p * p)) := by
  obtain ⟨k, hk⟩ := hd2
  have hp_pos : 0 < p * p := Nat.mul_pos (by have := hp.1; omega) (by have := hp.1; omega)
  have hk_eq : n / (p * p) = k := by
    rw [hk, Nat.mul_div_cancel_left k hp_pos]
  rw [hk_eq]
  have hk_pos : 0 < k := by
    by_cases hk0 : k = 0
    · subst hk0; have := hn.1; omega
    omega
  refine ⟨hk_pos, fun q hq hqk => ?_⟩
  by_cases hqp : q = p
  · subst hqp
    rcases hcase with h4 | h3
    · obtain ⟨m, hm⟩ := h4
      have : q * q * k = q * q * (q * q * m) := by grind
      have : k = q * q * m := Nat.eq_of_mul_eq_mul_left hp_pos this
      exact ⟨m, this⟩
    · exfalso
      obtain ⟨r, hr⟩ := hqk
      apply h3
      exact ⟨r, by rw [hk, hr]; grind⟩
  · have hqn : q ∣ n := Nat.dvd_trans hqk ⟨p * p, by rw [Nat.mul_comm]; exact hk⟩
    have hq2n : q * q ∣ n := hn.2 q hq hqn
    have hcop_qp : Nat.Coprime q p := by
      rcases hq.2 (Nat.gcd q p) (Nat.gcd_dvd_left q p) with h1 | h2
      · exact h1
      · exfalso
        rcases hp.2 q (h2 ▸ Nat.gcd_dvd_right q p) with hq1 | hqp'
        · have := hq.1; omega
        · exact hqp hqp'
    have hcop2 : Nat.Coprime (q * q) (p * p) :=
      (hcop_qp.mul_right hcop_qp).mul_left (hcop_qp.mul_right hcop_qp)
    rw [hk] at hq2n
    exact hcop2.dvd_of_dvd_mul_left hq2n

/-- Exact power `p^3` (i.e. `p^3 ∣ n` and `p^4 ∤ n`) can be removed from a
    powerful number while preserving powerfulness. -/
private theorem powerful_div_pow3 {n p : Nat} (hn : IsPowerful n) (hp : IsPrime p)
    (hd3 : p * p * p ∣ n) (h4 : ¬ (p * p * p * p ∣ n)) :
    IsPowerful (n / (p * p * p)) := by
  obtain ⟨k, hk⟩ := hd3
  have hp_pos : 0 < p * p * p := by
    have := hp.1
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hk_eq : n / (p * p * p) = k := by
    rw [hk, Nat.mul_div_cancel_left k hp_pos]
  rw [hk_eq]
  have hk_pos : 0 < k := by
    by_cases hk0 : k = 0
    · subst hk0; have := hn.1; omega
    omega
  refine ⟨hk_pos, fun q hq hqk => ?_⟩
  by_cases hqp : q = p
  · subst hqp
    exfalso
    obtain ⟨r, hr⟩ := hqk
    apply h4
    exact ⟨r, by rw [hk, hr]; grind⟩
  · have hqn : q ∣ n := Nat.dvd_trans hqk ⟨p * p * p, by rw [Nat.mul_comm]; exact hk⟩
    have hq2n : q * q ∣ n := hn.2 q hq hqn
    have hcop_qp : Nat.Coprime q p := by
      rcases hq.2 (Nat.gcd q p) (Nat.gcd_dvd_left q p) with h1 | h2
      · exact h1
      · exfalso
        rcases hp.2 q (h2 ▸ Nat.gcd_dvd_right q p) with hq1 | hqp'
        · have := hq.1; omega
        · exact hqp hqp'
    have hcop3 : Nat.Coprime (q * q) (p * p * p) :=
      ((hcop_qp.mul_right hcop_qp).mul_right hcop_qp).mul_left
        ((hcop_qp.mul_right hcop_qp).mul_right hcop_qp)
    rw [hk] at hq2n
    exact hcop3.dvd_of_dvd_mul_left hq2n

/-- Adjunction of a fresh prime preserves squarefreeness. -/
private theorem squarefree_mul_prime {a p : Nat} (ha : Squarefree a) (hp : IsPrime p)
    (hpa : ¬ p ∣ a) : Squarefree (p * a) := by
  intro q hq hqq
  have hqpa : q ∣ p * a := Nat.dvd_trans (Nat.dvd_mul_right q q) hqq
  rcases prime_dvd_mul hq hqpa with hqp | hqa
  · have hqp_eq : q = p := by
      rcases hp.2 q hqp with h1 | h2
      · have := hq.1; omega
      · exact h2
    have hqq' : p * p ∣ p * a := by rwa [hqp_eq] at hqq
    rcases hqq' with ⟨k, hk⟩
    have hmul : p * a = p * (p * k) := by rw [hk, Nat.mul_assoc]
    have ha' : a = p * k := Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) hmul
    exact hpa ⟨k, ha'⟩
  · have hqp_ne : q ≠ p := by
      intro heq; rw [heq] at hqa; exact hpa hqa
    have hq2a : q * q ∣ a := by
      have hqp_ndvd : ¬ q ∣ p := by
        intro hd
        rcases hp.2 q hd with h1 | h2
        · have := hq.1; omega
        · exact hqp_ne h2
      have hcop_qp : Nat.gcd q p = 1 := coprime_of_not_dvd hq hqp_ndvd
      have hcop : Nat.gcd (q * q) p = 1 := gcd_mul_eq_one hcop_qp hcop_qp
      exact (Nat.coprime_iff_gcd_eq_one.mpr hcop).dvd_of_dvd_mul_left hqq
    exact ha q hq hq2a

/-! #### 4.2 Every powerful number is a square times a squarefree cube -/

/-- Every powerful positive integer has the form `a^3 * s^2` with `a` squarefree
    (the canonical cube part `a` is the product of the primes with odd
    exponent in `n`). -/
theorem square_cube_squarefree {n : Nat} (hn : IsPowerful n) :
    ∃ a s : Nat, Squarefree a ∧ 0 < a ∧ 0 < s ∧ n = a ^ 3 * s ^ 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨1, 1, ?_, by decide, by decide, by decide⟩
      intro p hp hd
      have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
      have := hp.1
      have : 4 ≤ p * p := Nat.mul_le_mul hp.1 hp.1
      omega
    · have hn2 : 2 ≤ n := by have := hn.1; omega
      obtain ⟨p, hp, hpn⟩ := exists_prime_dvd n hn2
      have hd2 : p * p ∣ n := hn.2 p hp hpn
      have hp2 : 2 ≤ p := hp.1
      have hp2_gt1 : 1 < p * p := by
        have : 2 * 2 ≤ p * p := Nat.mul_le_mul hp2 hp2
        omega
      have hp3_gt1 : 1 < p * p * p := by
        have h4 : 2 * 2 * 2 ≤ p * p * p :=
          Nat.mul_le_mul (Nat.mul_le_mul hp2 hp2) hp2
        omega
      by_cases h3 : p * p * p ∣ n
      · by_cases h4 : p * p * p * p ∣ n
        · have hm : IsPowerful (n / (p * p)) := powerful_div_pow2 hn hp hd2 (Or.inl h4)
          have hlt : n / (p * p) < n := Nat.div_lt_self hn.1 hp2_gt1
          obtain ⟨a, s, hsa, ha0, hs0, heq⟩ := ih (n / (p * p)) hlt hm
          refine ⟨a, p * s, hsa, ha0, Nat.mul_pos (by omega) hs0, ?_⟩
          have hmul : n = p * p * (n / (p * p)) := (Nat.mul_div_cancel' hd2).symm
          rw [hmul, heq]
          simp [Nat.pow_succ]; grind
        · have hm : IsPowerful (n / (p * p * p)) := powerful_div_pow3 hn hp h3 h4
          have hlt : n / (p * p * p) < n := Nat.div_lt_self hn.1 hp3_gt1
          obtain ⟨a, s, hsa, ha0, hs0, heq⟩ := ih (n / (p * p * p)) hlt hm
          have hndvd : ¬ p ∣ n / (p * p * p) := by
            intro hd
            apply h4
            rcases hd with ⟨k, hk⟩
            refine ⟨k, ?_⟩
            have hmul : n = p * p * p * (n / (p * p * p)) :=
              (Nat.mul_div_cancel' h3).symm
            rw [hmul, hk]; grind
          have hpa : ¬ p ∣ a := by
            intro hd
            apply hndvd
            rw [heq]
            exact Nat.dvd_trans hd (by
              refine ⟨a * a * (s * s), ?_⟩
              simp [Nat.pow_succ]; grind)
          have hsa' : Squarefree (p * a) := squarefree_mul_prime hsa hp hpa
          refine ⟨p * a, s, hsa', Nat.mul_pos (by omega) ha0, hs0, ?_⟩
          have hmul : n = p * p * p * (n / (p * p * p)) :=
            (Nat.mul_div_cancel' h3).symm
          rw [hmul, heq]
          simp [Nat.pow_succ]; grind
      · have hm : IsPowerful (n / (p * p)) := powerful_div_pow2 hn hp hd2 (Or.inr h3)
        have hlt : n / (p * p) < n := Nat.div_lt_self hn.1 hp2_gt1
        obtain ⟨a, s, hsa, ha0, hs0, heq⟩ := ih (n / (p * p)) hlt hm
        refine ⟨a, p * s, hsa, ha0, Nat.mul_pos (by omega) hs0, ?_⟩
        have hmul : n = p * p * (n / (p * p)) := (Nat.mul_div_cancel' hd2).symm
        rw [hmul, heq]
        simp [Nat.pow_succ]; grind

/-! #### 4.3 Parity and residues of a powerful triple -/

/-- An even powerful number is divisible by `4`. -/
theorem powerful_even_four_dvd {n : Nat} (hn : IsPowerful n) (h2 : 2 ∣ n) : 4 ∣ n := by
  have h := hn.2 2 prime_two h2
  simpa using h

/-- In a consecutive powerful triple, the two endpoints are odd and the middle
    term is divisible by `4`. -/
theorem triple_endpoints_odd {x : Nat} (ht : IsPowerfulTriple x) :
    x % 2 = 1 ∧ (x + 2) % 2 = 1 ∧ (x + 1) % 4 = 0 := by
  have hx := ht.1
  have hx1 := ht.2.1
  have hx2 := ht.2.2
  have h2x : ¬ 2 ∣ x := by
    intro h2
    have h2' : 2 ∣ x + 2 := Nat.dvd_add h2 (by decide : 2 ∣ 2)
    have h4x := powerful_even_four_dvd hx h2
    have h4x2 := powerful_even_four_dvd hx2 h2'
    have h4sub : 4 ∣ (x + 2) - x := Nat.dvd_sub h4x2 h4x
    have hsub : (x + 2) - x = 2 := by omega
    rw [hsub] at h4sub
    have := Nat.le_of_dvd (by decide : 0 < 2) h4sub
    omega
  have h2x2 : ¬ 2 ∣ x + 2 := by
    intro h2
    apply h2x
    have h : 2 ∣ (x + 2) - 2 := Nat.dvd_sub h2 (by decide : 2 ∣ 2)
    have hsub : (x + 2) - 2 = x := by omega
    rwa [hsub] at h
  have hoddx : x % 2 = 1 := by
    have h := Nat.mod_two_eq_zero_or_one x
    omega
  have hoddx2 : (x + 2) % 2 = 1 := by
    have h := Nat.mod_two_eq_zero_or_one (x + 2)
    omega
  have h4 : 4 ∣ x + 1 := by
    have h2 : 2 ∣ x + 1 := by
      have h := Nat.mod_two_eq_zero_or_one (x + 1)
      omega
    exact powerful_even_four_dvd hx1 h2
  exact ⟨hoddx, hoddx2, Nat.mod_eq_zero_of_dvd h4⟩

/-- For odd `n`, `n^2 ≡ 1 (mod 8)`. -/
private theorem odd_sq_mod_eight {n : Nat} (h : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases h8 with h | h | h | h <;> rw [h] <;> decide

/-- For odd `n`, `n^3 ≡ n (mod 8)`. -/
private theorem odd_cube_mod_eight {n : Nat} (h : n % 2 = 1) : n ^ 3 % 8 = n % 8 := by
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases h8 with h | h | h | h <;> rw [h] <;> decide

/-- `a` divides `a^3`. -/
private theorem dvd_cube (a : Nat) : a ∣ a ^ 3 := by
  have h : a ^ 3 = a * (a * a) := by simp [Nat.pow_succ]; grind
  rw [h]; exact Nat.dvd_mul_right a (a * a)

/-- `s` divides `s^2`. -/
private theorem dvd_sq (s : Nat) : s ∣ s ^ 2 := by
  have h : s ^ 2 = s * s := by simp [Nat.pow_succ]
  rw [h]; exact Nat.dvd_mul_right s s

/-- If `n` is odd and `n = a^3 * s^2`, then `n ≡ a (mod 8)`; in particular `a` and
    `s` are odd and `a` is determined modulo `8` by `n`. -/
private theorem odd_eq_cube_sq_mod_eight {n a s : Nat} (hn : n % 2 = 1)
    (heq : n = a ^ 3 * s ^ 2) : a % 2 = 1 ∧ s % 2 = 1 ∧ n % 8 = a % 8 := by
  have h2n : ¬ (2 ∣ n) := by
    intro hd
    have h0 : n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    omega
  have ha_odd : a % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · exfalso
      have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero h0
      have h2a3 : 2 ∣ a ^ 3 := Nat.dvd_trans h2a (dvd_cube a)
      have h2n' : 2 ∣ n := by
        rw [heq]
        exact Nat.dvd_trans h2a3 (Nat.dvd_mul_right (a ^ 3) (s ^ 2))
      exact h2n h2n'
    · exact h1
  have hs_odd : s % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
    · exfalso
      have h2s : 2 ∣ s := Nat.dvd_of_mod_eq_zero h0
      have h2s2 : 2 ∣ s ^ 2 := Nat.dvd_trans h2s (dvd_sq s)
      have h2n' : 2 ∣ n := by
        rw [heq]
        exact Nat.dvd_trans h2s2 (Nat.dvd_mul_left (s ^ 2) (a ^ 3))
      exact h2n h2n'
    · exact h1
  refine ⟨ha_odd, hs_odd, ?_⟩
  rw [heq, Nat.mul_mod, odd_cube_mod_eight ha_odd, odd_sq_mod_eight hs_odd, Nat.mul_one]
  exact Nat.mod_eq_of_lt (Nat.mod_lt a (by decide))

/-! #### 4.4 Canonical triple kernel data -/

/-- The canonical cube-kernel data of a consecutive powerful triple
    `(x, x+1, x+2)`: the squarefree cube parts `a, b` of the endpoints, the
    square parts `s, t`, the coprimality and the forced `2`-adic residue classes.
    This is the pure-`Nat` normal form of Entry 009's cube splitting. -/
structure TripleKernelData (x a b s t : Nat) : Prop where
  triple : IsPowerfulTriple x
  squarefree_a : Squarefree a
  squarefree_b : Squarefree b
  coprime : Nat.gcd a b = 1
  residue : (a % 8 = 3 ∧ b % 8 = 5) ∨ (a % 8 = 7 ∧ b % 8 = 1)
  pos_a : 0 < a
  pos_b : 0 < b
  pos_s : 0 < s
  pos_t : 0 < t
  eq_a : x = a ^ 3 * s ^ 2
  eq_b : x + 2 = b ^ 3 * t ^ 2

/-- **Canonical cube-kernel existence**: every consecutive powerful triple admits
    `TripleKernelData`. The two endpoints are odd, hence coprime (their
    difference is `2`), so the squarefree cube parts are coprime; the middle
    term is `0 mod 4`, forcing `(a,b) ≡ (3,5)` or `(7,1) (mod 8)`. -/
theorem triple_kernel_exists {x : Nat} (ht : IsPowerfulTriple x) :
    ∃ a b s t : Nat, TripleKernelData x a b s t := by
  obtain ⟨a, s, hsa, ha0, hs0, hxa⟩ := square_cube_squarefree ht.1
  obtain ⟨b, t, hsb, hb0, ht0, hxb⟩ := square_cube_squarefree ht.2.2
  have hodd := triple_endpoints_odd ht
  have hxodd : x % 2 = 1 := hodd.1
  have hx2odd : (x + 2) % 2 = 1 := hodd.2.1
  have h4 : (x + 1) % 4 = 0 := hodd.2.2
  -- Parities and residues of the endpoints.
  have ha := odd_eq_cube_sq_mod_eight hxodd hxa
  have hb := odd_eq_cube_sq_mod_eight hx2odd hxb
  -- Coprimality of a and b.
  have hxodd' : ¬ 2 ∣ x := by
    intro h2
    have h0 : x % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2
    omega
  have ha_dvd_x : a ∣ x := by
    rw [hxa]
    exact Nat.dvd_trans (dvd_cube a) (Nat.dvd_mul_right (a ^ 3) (s ^ 2))
  have hb_dvd_x2 : b ∣ x + 2 := by
    rw [hxb]
    exact Nat.dvd_trans (dvd_cube b) (Nat.dvd_mul_right (b ^ 3) (t ^ 2))
  have hcop : Nat.gcd a b = 1 := by
    have hdvd : Nat.gcd a b ∣ Nat.gcd x (x + 2) :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left a b) ha_dvd_x)
        (Nat.dvd_trans (Nat.gcd_dvd_right a b) hb_dvd_x2)
    have hgcd2 : Nat.gcd x (x + 2) ∣ 2 := by
      have h1 : Nat.gcd x (x + 2) ∣ x + 2 := Nat.gcd_dvd_right x (x + 2)
      have h2 : Nat.gcd x (x + 2) ∣ x := Nat.gcd_dvd_left x (x + 2)
      have hsub : Nat.gcd x (x + 2) ∣ (x + 2) - x := Nat.dvd_sub h1 h2
      have hsub' : (x + 2) - x = 2 := by omega
      rwa [hsub'] at hsub
    have hg : Nat.gcd x (x + 2) = 1 := by
      have hle : Nat.gcd x (x + 2) ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hgcd2
      have hne2 : Nat.gcd x (x + 2) ≠ 2 := by
        intro h2
        have h2x : Nat.gcd x (x + 2) ∣ x := Nat.gcd_dvd_left x (x + 2)
        rw [h2] at h2x
        exact hxodd' h2x
      have hpos : 0 < Nat.gcd x (x + 2) := by
        rcases hgcd2 with ⟨k, hk⟩
        by_cases hk0 : k = 0
        · rw [hk0, Nat.mul_zero] at hk
          omega
        · have hkpos : 0 < k := by omega
          by_cases hg0 : Nat.gcd x (x + 2) = 0
          · rw [hg0, Nat.zero_mul] at hk
            omega
          · omega
      omega
    have hdvd1 : Nat.gcd a b ∣ 1 := by
      rw [hg] at hdvd
      exact hdvd
    exact Nat.dvd_one.mp hdvd1
  -- Residue classes mod 8.
  have hx8 : x % 8 = a % 8 := ha.2.2
  have hx28 : (x + 2) % 8 = b % 8 := hb.2.2
  have hxmod8 : x % 8 = 3 ∨ x % 8 = 7 := by omega
  have hres : (a % 8 = 3 ∧ b % 8 = 5) ∨ (a % 8 = 7 ∧ b % 8 = 1) := by
    rw [← hx8, ← hx28]
    rcases hxmod8 with h | h
    · left; constructor <;> omega
    · right; constructor <;> omega
  refine ⟨a, b, s, t, ?_⟩
  exact ⟨ht, hsa, hsb, hcop, hres, ha0, hb0, hs0, ht0, hxa, hxb⟩

/-! ### 5. Explicit `abc` Interface and Exact Cutoff Derivations -/

/-- The unconditional radical bound for a powerful triple (from Direction I):
    if `x, x+1, x+2` are powerful, then `rad(1 * x(x+2) * (x+1)^2)^2 < (x+1)^3`. -/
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

/-- The cube-kernel saving for a powerful triple: with squarefree kernels
    `x = a^3 * s^2`, `x + 2 = b^3 * t^2`, the extra factor `a * b` enters the
    radical bound:
    `(a * b) * rad(1 * x(x+2) * (x+1)^2)^2 < (x+1)^3`. -/
theorem triple_disc_rad_lt {x a b s t : Nat} (h : TripleKernelData x a b s t) :
    (a * b) * rad (1 * (x * (x + 2)) * ((x + 1) * (x + 1))) ^ 2 < (x + 1) ^ 3 := by
  have heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2 := by
    rw [← h.eq_b, h.eq_a]
  have hx1 : x + 1 = a ^ 3 * s ^ 2 + 1 := by
    rw [h.eq_a]
  have hmid : IsPowerful (a ^ 3 * s ^ 2 + 1) := by
    rw [← hx1]
    exact h.triple.2.1
  have hmain := cubePair_rad_sq_mul_disc_lt h.pos_a h.pos_b h.pos_s h.pos_t heq hmid
  rw [← h.eq_a, ← h.eq_b] at hmain
  exact hmain

/-- **The explicit `abc` interface (standard `K`-normalization)** with exponent
    `ε = p / q`:

        ∀ a b c, 0 < a → 0 < b → gcd a b = 1 → a + b = c →
            c ^ q ≤ K ^ q * rad (a * b * c) ^ (q + p).

    Equivalently `c ≤ K * rad(a*b*c)^(1 + p/q)`. The constant `K` is exactly the
    `K` in `c ≤ K * rad(abc)^(1+ε)`; `p` and `q` encode `ε = p/q`. With
    `p = 1`, `q = n+1`, `K = tower 3 (12*n+90)` this is verbatim
    `AlpogeAbcInequalityAt n` of Direction I. -/
def ExplicitAbcAt (p q K : Nat) : Prop :=
  ∀ a b c : Nat, 0 < a → 0 < b → Nat.gcd a b = 1 → a + b = c →
    c ^ q ≤ K ^ q * rad (a * b * c) ^ (q + p)

/-- From `a^n < b^n`, conclude `a < b` (no positivity hypothesis on `n` is
    needed: for `n = 0` the hypothesis is already impossible). -/
private theorem lt_of_pow_lt_pow_left {a b n : Nat} (h : a ^ n < b ^ n) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · exfalso
    have hba : b ≤ a := by omega
    have := nat_pow_le_pow_left hba n
    omega

/-- **General triple cutoff for `ε = p/q < 1/3`** (`3*p < q`):
    under `ExplicitAbcAt p q K`,
        (x + 1) ^ (q - 3*p) < K ^ (2*q)
    for every consecutive powerful triple `(x, x+1, x+2)`.

    Proof sketch (`X := x+1`, `R := rad(1 * x(x+2) * X^2)`):
    apply `abc` to `1 + x(x+2) = X^2` (giving `X^(2q) ≤ K^q * R^(q+p)`), square it,
    and use the unconditional `R^2 < X^3`: `X^(4q) < K^(2q) * X^(3(q+p))`.
    Since `4q = (q-3p) + 3(q+p)`, cancel `X^(3(q+p)) > 0`. -/
theorem general_triple_cutoff {p q K x : Nat} (hq : 1 ≤ q) (h3p : 3 * p < q)
    (habc : ExplicitAbcAt p q K) (ht : IsPowerfulTriple x) :
    (x + 1) ^ (q - 3 * p) < K ^ (2 * q) := by
  let X := x + 1
  let R := rad (1 * (x * (x + 2)) * (X * X))
  have hpos_b : 0 < x * (x + 2) := Nat.mul_pos ht.1.1 ht.2.2.1
  have hadd : 1 + x * (x + 2) = X * X := by dsimp only [X]; grind
  have hcop : Nat.gcd 1 (x * (x + 2)) = 1 := by simp
  have habc_app : (X * X) ^ q ≤ K ^ q * R ^ (q + p) :=
    habc 1 (x * (x + 2)) (X * X) (by decide) hpos_b hcop hadd
  have hsq_app : ((X * X) ^ q) ^ 2 ≤ (K ^ q * R ^ (q + p)) ^ 2 :=
    nat_pow_le_pow_left habc_app 2
  have hrad2 : R ^ 2 < X ^ 3 := powerful_triple_rad_sq_lt ht
  have hrad_pow : (R ^ 2) ^ (q + p) < (X ^ 3) ^ (q + p) :=
    nat_pow_lt_pow_left hrad2 (q + p) (by omega)
  have hX_pos : 0 < X := by dsimp only [X]; omega
  have hXXq_pos : 0 < (X * X) ^ q := by
    have hXX : 0 < X * X := Nat.mul_pos hX_pos hX_pos
    exact Nat.pow_pos hXX
  have hKq_pos : 0 < K ^ q := by
    by_cases hKq0 : K ^ q = 0
    · rw [hKq0, Nat.zero_mul] at habc_app
      omega
    · omega
  have hK_pos : 0 < K := by
    by_cases hK0 : K = 0
    · rw [hK0, Nat.zero_pow (by omega : 0 < q)] at hKq_pos
      omega
    · omega
  have hK2q_pos : 0 < K ^ (2 * q) := Nat.pow_pos hK_pos
  have hL : ((X * X) ^ q) ^ 2 = X ^ (4 * q) := by
    have hXX : X * X = X ^ 2 := by simp [Nat.pow_succ]
    rw [hXX, ← Nat.pow_mul, ← Nat.pow_mul]
    congr 1; omega
  have hR : (K ^ q * R ^ (q + p)) ^ 2 = K ^ (2 * q) * (R ^ 2) ^ (q + p) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm q 2, Nat.mul_comm (q + p) 2]
  have hstep : X ^ (4 * q) < K ^ (2 * q) * X ^ (3 * (q + p)) := by
    calc X ^ (4 * q) = ((X * X) ^ q) ^ 2 := hL.symm
      _ ≤ (K ^ q * R ^ (q + p)) ^ 2 := hsq_app
      _ = K ^ (2 * q) * (R ^ 2) ^ (q + p) := hR
      _ < K ^ (2 * q) * (X ^ 3) ^ (q + p) := Nat.mul_lt_mul_of_pos_left hrad_pow hK2q_pos
      _ = K ^ (2 * q) * X ^ (3 * (q + p)) := by rw [← Nat.pow_mul]
  have hsplit : X ^ (4 * q) = X ^ (q - 3 * p) * X ^ (3 * (q + p)) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hsplit] at hstep
  exact Nat.lt_of_mul_lt_mul_right hstep

/-- **Critical `ε = 1/3` CubePair/triple discriminant bound**:
    under `ExplicitAbcAt 1 3 K`, every powerful triple with canonical kernels
    `x = a^3 * s^2`, `x + 2 = b^3 * t^2` satisfies `(a * b)^2 < K^3`.

    Proof sketch: `X := x+1`, `A := a^3 s^2`, `B := b^3 t^2`, so `A + B = 2A + 2`
    and `1 + A*B = X^2`. Apply `abc` to `1 + A*B = X^2`:
    `X^6 ≤ K^3 * R^4`; the unconditional cube-kernel saving
    `(a*b) * R^2 < X^3` squares to `(a*b)^2 * R^4 < X^6`. Hence
    `(a*b)^2 * X^6 < K^3 * X^6`, and cancelling `X^6 > 0` gives `(a*b)^2 < K^3`. -/
theorem critical_triple_disc_bound {K x a b s t : Nat}
    (habc : ExplicitAbcAt 1 3 K) (h : TripleKernelData x a b s t) :
    (a * b) ^ 2 < K ^ 3 := by
  let A := a ^ 3 * s ^ 2
  let B := b ^ 3 * t ^ 2
  let X := x + 1
  let R := rad (1 * (x * (x + 2)) * (X * X))
  have hA : A = x := h.eq_a.symm
  have hB : B = x + 2 := h.eq_b.symm
  have hx1 : X = a ^ 3 * s ^ 2 + 1 := by
    dsimp only [X]
    rw [h.eq_a]
  have hadd : 1 + A * B = X * X := by
    rw [hA, hB]
    dsimp only [X]
    grind
  have hApos : 0 < A := by
    dsimp only [A]
    exact Nat.mul_pos (Nat.pow_pos h.pos_a) (Nat.pow_pos h.pos_s)
  have hBpos : 0 < B := by
    dsimp only [B]
    exact Nat.mul_pos (Nat.pow_pos h.pos_b) (Nat.pow_pos h.pos_t)
  have hcop : Nat.gcd 1 (A * B) = 1 := by simp
  have habc_app := habc 1 (A * B) (X * X) (by decide) (Nat.mul_pos hApos hBpos) hcop hadd
  have h1 : (X * X) ^ 3 ≤ K ^ 3 * R ^ 4 := by
    have hR : A * B = x * (x + 2) := by rw [hA, hB]
    dsimp only [R]
    rwa [hR] at habc_app
  have hX_pos : 0 < X := by dsimp only [X]; omega
  have hX6_pos : 0 < X ^ 6 := Nat.pow_pos hX_pos
  have hX6 : (X * X) ^ 3 = X ^ 6 := by
    have hXX : X * X = X ^ 2 := by simp [Nat.pow_succ]
    rw [hXX, ← Nat.pow_mul]
  have hK3_pos : 0 < K ^ 3 := by
    by_cases hK0 : K = 0
    · exfalso
      rw [hK0, Nat.zero_pow (by decide : 0 < 3), Nat.zero_mul] at h1
      rw [hX6] at h1
      omega
    · exact Nat.pow_pos (Nat.pos_of_ne_zero hK0)
  have hsave : (a * b) * R ^ 2 < X ^ 3 := by
    have heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2 := by
      rw [← h.eq_b, h.eq_a]
    have hmid : IsPowerful (a ^ 3 * s ^ 2 + 1) := by
      rw [← hx1]
      exact h.triple.2.1
    have hmain := cubePair_rad_sq_mul_disc_lt h.pos_a h.pos_b h.pos_s h.pos_t heq hmid
    have hR : R = rad (1 * ((a ^ 3 * s ^ 2) * (b ^ 3 * t ^ 2)) * (X * X)) := by
      dsimp only [R]
      rw [h.eq_b, h.eq_a]
    rw [← hx1] at hmain
    rw [hR]
    exact hmain
  have hR4 : R ^ 4 = (R ^ 2) ^ 2 := by rw [← Nat.pow_mul]
  rw [hX6, hR4] at h1
  have hsave2 : ((a * b) * R ^ 2) ^ 2 < (X ^ 3) ^ 2 :=
    nat_pow_lt_pow_left hsave 2 (by decide)
  have hsq : ((a * b) * R ^ 2) ^ 2 = (a * b) ^ 2 * (R ^ 2) ^ 2 :=
    Nat.mul_pow (a * b) (R ^ 2) 2
  have hX32 : (X ^ 3) ^ 2 = X ^ 6 := by rw [← Nat.pow_mul]
  rw [hsq, hX32] at hsave2
  have h2 : (a * b) ^ 2 * X ^ 6 ≤ K ^ 3 * ((a * b) ^ 2 * (R ^ 2) ^ 2) := by
    have hm := Nat.mul_le_mul_left ((a * b) ^ 2) h1
    calc (a * b) ^ 2 * X ^ 6 ≤ (a * b) ^ 2 * (K ^ 3 * (R ^ 2) ^ 2) := hm
      _ = K ^ 3 * ((a * b) ^ 2 * (R ^ 2) ^ 2) := Nat.mul_left_comm _ _ _
  have h3 : K ^ 3 * ((a * b) ^ 2 * (R ^ 2) ^ 2) < K ^ 3 * X ^ 6 :=
    Nat.mul_lt_mul_of_pos_left hsave2 hK3_pos
  have h4 : (a * b) ^ 2 * X ^ 6 < K ^ 3 * X ^ 6 := Nat.lt_of_le_of_lt h2 h3
  exact Nat.lt_of_mul_lt_mul_right h4

/-! ### 6. Concrete Numeric Cutoffs at `ε = 1/4`, `1/5`, `1/3` -/

/-- At `ε = 1/4` (`p = 1, q = 4`), `ExplicitAbcAt 1 4 K` yields `x + 1 < K^8`. -/
theorem cutoff_K8_at_eps_one_quarter {K x : Nat} (habc : ExplicitAbcAt 1 4 K)
    (ht : IsPowerfulTriple x) : x + 1 < K ^ 8 := by
  have h := general_triple_cutoff (p := 1) (q := 4) (K := K) (x := x)
    (by decide) (by decide) habc ht
  simpa using h

/-- At `ε = 1/5` (`p = 1, q = 5`), `ExplicitAbcAt 1 5 K` yields
    `(x + 1)^2 < K^10`, equivalently `x + 1 < K^5`. -/
theorem cutoff_K5_at_eps_one_fifth {K x : Nat} (habc : ExplicitAbcAt 1 5 K)
    (ht : IsPowerfulTriple x) : x + 1 < K ^ 5 := by
  have h := general_triple_cutoff (p := 1) (q := 5) (K := K) (x := x)
    (by decide) (by decide) habc ht
  have hℓ : (x + 1) ^ 2 < K ^ 10 := by simpa using h
  have h' : (x + 1) ^ 2 < (K ^ 5) ^ 2 := by
    have hpow : K ^ 10 = (K ^ 5) ^ 2 := by rw [← Nat.pow_mul]
    rwa [hpow] at hℓ
  exact lt_of_pow_lt_pow_left h'

/-- Exact `ε = 1/4` cutoff with `K ≤ 56`: `x + 1 < 56^8 = 96717311574016`. -/
theorem cutoff_56pow8_at_eps_one_quarter {K x : Nat} (hK : K ≤ 56)
    (habc : ExplicitAbcAt 1 4 K) (ht : IsPowerfulTriple x) : x + 1 < 56 ^ 8 := by
  have h := cutoff_K8_at_eps_one_quarter habc ht
  exact Nat.lt_of_lt_of_le h (nat_pow_le_pow_left hK 8)

/-- **`ε = 1/4`, `K ≤ 56` ⇒ `x + 1 < 10^14`** (the calibrated `10^14` cutoff). -/
theorem cutoff_1e14_of_K_le_56_at_eps_one_quarter {K x : Nat} (hK : K ≤ 56)
    (habc : ExplicitAbcAt 1 4 K) (ht : IsPowerfulTriple x) : x + 1 < 10 ^ 14 := by
  have h := cutoff_56pow8_at_eps_one_quarter hK habc ht
  have h56 : 56 ^ 8 < 10 ^ 14 := by decide
  exact Nat.lt_trans h h56

/-- **`ε = 1/4`, `K ≤ 42` ⇒ `x + 1 < 10^13`**, the range of Entry 022's certificate. -/
theorem cutoff_1e13_of_K_le_42_at_eps_one_quarter {K x : Nat} (hK : K ≤ 42)
    (habc : ExplicitAbcAt 1 4 K) (ht : IsPowerfulTriple x) : x + 1 < 10 ^ 13 := by
  have h := cutoff_K8_at_eps_one_quarter habc ht
  have h42 : K ^ 8 ≤ 42 ^ 8 := nat_pow_le_pow_left hK 8
  have h42' : 42 ^ 8 < 10 ^ 13 := by decide
  exact Nat.lt_trans (Nat.lt_of_lt_of_le h h42) h42'

/-- Exact `ε = 1/5` cutoff with `K ≤ 630`: `x + 1 < 630^5 = 99243654300000`. -/
theorem cutoff_630pow5_at_eps_one_fifth {K x : Nat} (hK : K ≤ 630)
    (habc : ExplicitAbcAt 1 5 K) (ht : IsPowerfulTriple x) : x + 1 < 630 ^ 5 := by
  have h := cutoff_K5_at_eps_one_fifth habc ht
  exact Nat.lt_of_lt_of_le h (nat_pow_le_pow_left hK 5)

/-- **`ε = 1/5`, `K ≤ 630` ⇒ `x + 1 < 10^14`**. -/
theorem cutoff_1e14_of_K_le_630_at_eps_one_fifth {K x : Nat} (hK : K ≤ 630)
    (habc : ExplicitAbcAt 1 5 K) (ht : IsPowerfulTriple x) : x + 1 < 10 ^ 14 := by
  have h := cutoff_630pow5_at_eps_one_fifth hK habc ht
  have h630 : 630 ^ 5 < 10 ^ 14 := by decide
  exact Nat.lt_trans h h630

/-- **`ε = 1/5`, `K ≤ 398` ⇒ `x + 1 < 10^13`**. -/
theorem cutoff_1e13_of_K_le_398_at_eps_one_fifth {K x : Nat} (hK : K ≤ 398)
    (habc : ExplicitAbcAt 1 5 K) (ht : IsPowerfulTriple x) : x + 1 < 10 ^ 13 := by
  have h := cutoff_K5_at_eps_one_fifth habc ht
  have h398 : K ^ 5 ≤ 398 ^ 5 := nat_pow_le_pow_left hK 5
  have h398' : 398 ^ 5 < 10 ^ 13 := by decide
  exact Nat.lt_trans (Nat.lt_of_lt_of_le h h398) h398'

/-! #### 6.1 Exact threshold arithmetic and sharpness -/

/-- `ε = 1/4`, `10^14` threshold: `56` is the largest `K` with `K^8 < 10^14`;
    `K = 57` is not enough for this cutoff (`10^14 + 1 < 57^8`). -/
theorem threshold_1e14_at_eps_one_quarter_sharp :
    56 ^ 8 < 10 ^ 14 ∧ 10 ^ 14 + 1 < 57 ^ 8 := by decide

/-- `ε = 1/4`, `10^13` threshold: `42^8 < 10^13 < 43^8`. -/
theorem threshold_1e13_at_eps_one_quarter_sharp :
    42 ^ 8 < 10 ^ 13 ∧ 10 ^ 13 + 1 < 43 ^ 8 := by decide

/-- `ε = 1/5`, `10^14` threshold: `630^5 < 10^14 < 631^5`. -/
theorem threshold_1e14_at_eps_one_fifth_sharp :
    630 ^ 5 < 10 ^ 14 ∧ 10 ^ 14 + 1 < 631 ^ 5 := by decide

/-- `ε = 1/5`, `10^13` threshold: `398^5 < 10^13 < 399^5`. -/
theorem threshold_1e13_at_eps_one_fifth_sharp :
    398 ^ 5 < 10 ^ 13 ∧ 10 ^ 13 + 1 < 399 ^ 5 := by decide

/-- `ε = 1/3`, `(a*b)^2 < K^3` thresholds: `9^3 = 729 < 900 < 10^3 = 1000`. -/
theorem threshold_900_at_eps_one_third_sharp :
    9 ^ 3 = 729 ∧ 9 ^ 3 < 900 ∧ 900 < 10 ^ 3 := by decide

/-- `ε = 1/3`, `225` threshold: `6^3 = 216 < 225 = 15^2 < 7^3 = 343`. -/
theorem threshold_225_at_eps_one_third_sharp :
    6 ^ 3 = 216 ∧ 6 ^ 3 < 225 ∧ 225 = 15 ^ 2 ∧ 225 < 7 ^ 3 := by decide

/-- Exact small-exponent values used in the calibration. -/
theorem numeric_values :
    56 ^ 8 = 96717311574016 ∧ 57 ^ 8 = 111429157112001 ∧
    42 ^ 8 = 9682651996416 ∧ 43 ^ 8 = 11688200277601 ∧
    630 ^ 5 = 99243654300000 ∧ 631 ^ 5 = 100033806792151 ∧
    398 ^ 5 = 9986547231968 ∧ 399 ^ 5 = 10112638401999 ∧
    9 ^ 3 = 729 ∧ 10 ^ 3 = 1000 ∧ 6 ^ 3 = 216 := by decide

/-! #### 6.2 Discriminant radius lemmas -/

/-- `(a*b)^2 < 1000` forces `a*b ≤ 31` (so at `K ≤ 10`, `ε = 1/3`, the
    discriminant `a*b` takes at most the values `1,...,31`). -/
theorem ab_le_31_of_disc_lt_1000 {a b : Nat} (h : (a * b) ^ 2 < 1000) : a * b ≤ 31 := by
  by_cases hle : a * b ≤ 31
  · exact hle
  · exfalso
    have h32 : 32 ≤ a * b := by omega
    have hsq : (a * b) ^ 2 = (a * b) * (a * b) := by simp [Nat.pow_succ]
    rw [hsq] at h
    have h1024 : 32 * 32 ≤ (a * b) * (a * b) := Nat.mul_le_mul h32 h32
    omega

/-- `(a*b)^2 < 900` forces `a*b ≤ 29`. -/
theorem ab_le_29_of_disc_lt_900 {a b : Nat} (h : (a * b) ^ 2 < 900) : a * b ≤ 29 := by
  by_cases hle : a * b ≤ 29
  · exact hle
  · exfalso
    have h30 : 30 ≤ a * b := by omega
    have hsq : (a * b) ^ 2 = (a * b) * (a * b) := by simp [Nat.pow_succ]
    rw [hsq] at h
    have h900 : 30 * 30 ≤ (a * b) * (a * b) := Nat.mul_le_mul h30 h30
    omega

/-- `(a*b)^2 < 729` forces `a*b ≤ 26` (so at `K ≤ 9`, `ε = 1/3`, `a*b ≤ 26`). -/
theorem ab_le_26_of_disc_lt_729 {a b : Nat} (h : (a * b) ^ 2 < 729) : a * b ≤ 26 := by
  by_cases hle : a * b ≤ 26
  · exact hle
  · exfalso
    have h27 : 27 ≤ a * b := by omega
    have hsq : (a * b) ^ 2 = (a * b) * (a * b) := by simp [Nat.pow_succ]
    rw [hsq] at h
    have h729 : 27 * 27 ≤ (a * b) * (a * b) := Nat.mul_le_mul h27 h27
    omega

/-- `(a*b)^2 < 225` forces `a*b ≤ 14`. -/
theorem ab_le_14_of_disc_lt_225 {a b : Nat} (h : (a * b) ^ 2 < 225) : a * b ≤ 14 := by
  by_cases hle : a * b ≤ 14
  · exact hle
  · exfalso
    have h15 : 15 ≤ a * b := by omega
    have hsq : (a * b) ^ 2 = (a * b) * (a * b) := by simp [Nat.pow_succ]
    rw [hsq] at h
    have h225 : 15 * 15 ≤ (a * b) * (a * b) := Nat.mul_le_mul h15 h15
    omega

/-- Forced-residue classification at the `225` threshold: if `a, b > 0` satisfy
    the forced residue dichotomy `(a,b) ≡ (3,5)` or `(7,1) (mod 8)` and
    `a * b ≤ 14`, then `b = 1` (indeed `(a,b) = (7,1)`). -/
theorem b_eq_one_of_residue_and_ab_le_14 {a b : Nat}
    (ha : 0 < a) (hb : 0 < b)
    (hres : (a % 8 = 3 ∧ b % 8 = 5) ∨ (a % 8 = 7 ∧ b % 8 = 1))
    (hab : a * b ≤ 14) : b = 1 := by
  rcases hres with ⟨ha3, hb5⟩ | ⟨ha7, hb1⟩
  · exfalso
    have h3 : 3 ≤ a := by omega
    have h5 : 5 ≤ b := by omega
    have h15 : 3 * 5 ≤ a * b := Nat.mul_le_mul h3 h5
    omega
  · by_cases hb1' : b = 1
    · exact hb1'
    · exfalso
      have h9 : 9 ≤ b := by omega
      have h7 : 7 ≤ a := by omega
      have h63 : 7 * 9 ≤ a * b := Nat.mul_le_mul h7 h9
      omega

/-! ### 7. Finite-Search and Discriminant-Sieve Nonexistence Templates -/

/-- A finite check up to `N`: no consecutive powerful triple starts below `N`. -/
def FiniteCheck (N : Nat) : Prop :=
  ∀ x : Nat, x < N → ¬ IsPowerfulTriple x

/-- **Template: explicit `abc` + finite check ⇒ global nonexistence.**
    If `ExplicitAbcAt p q K` with `3p < q`, and `N` satisfies
    `K^(2q) ≤ N^(q-3p)`, then the general cutoff forces `x < N` for every
    powerful triple, so a finite check below `N` closes the problem globally.
    `N` is supplied by the caller; `K^(2q)` must dominate the cutoff. -/
theorem global_nonexistence_of_explicitABC_and_finiteCheck
    {p q K N : Nat} (hq : 1 ≤ q) (h3p : 3 * p < q)
    (habc : ExplicitAbcAt p q K)
    (hN : K ^ (2 * q) ≤ N ^ (q - 3 * p))
    (hcheck : FiniteCheck N) :
    ∀ x : Nat, ¬ IsPowerfulTriple x := by
  intro x ht
  have hcut := general_triple_cutoff hq h3p habc ht
  have hlt : (x + 1) ^ (q - 3 * p) < N ^ (q - 3 * p) := Nat.lt_of_lt_of_le hcut hN
  have hxN : x + 1 < N := lt_of_pow_lt_pow_left hlt
  exact hcheck x (by omega) ht

/-- **Concrete `10^14` template at `ε = 1/4`**: `ExplicitAbcAt 1 4 K` with
    `K ≤ 56` plus a finite check below `10^14` implies global nonexistence. -/
theorem global_nonexistence_of_explicitABC_and_finiteCheck_1e14
    {K : Nat} (hK : K ≤ 56) (habc : ExplicitAbcAt 1 4 K)
    (hcheck : FiniteCheck (10 ^ 14)) :
    ∀ x : Nat, ¬ IsPowerfulTriple x := by
  apply global_nonexistence_of_explicitABC_and_finiteCheck (p := 1) (q := 4)
    (K := K) (N := 10 ^ 14) (by decide) (by decide) habc ?_ hcheck
  have hK8 : K ^ 8 ≤ 56 ^ 8 := nat_pow_le_pow_left hK 8
  have h56 : 56 ^ 8 < 10 ^ 14 := by decide
  have h1 : 2 * 4 = 8 := rfl
  have h2 : 4 - 3 * 1 = 1 := rfl
  rw [h1, h2, Nat.pow_one]
  exact Nat.le_of_lt (Nat.lt_of_le_of_lt hK8 h56)

/-- **Concrete `10^14` template at `ε = 1/5`**: `ExplicitAbcAt 1 5 K` with
    `K ≤ 630` plus a finite check below `10^14` implies global nonexistence. -/
theorem global_nonexistence_of_explicitABC_and_finiteCheck_1e14_eps_one_fifth
    {K : Nat} (hK : K ≤ 630) (habc : ExplicitAbcAt 1 5 K)
    (hcheck : FiniteCheck (10 ^ 14)) :
    ∀ x : Nat, ¬ IsPowerfulTriple x := by
  apply global_nonexistence_of_explicitABC_and_finiteCheck (p := 1) (q := 5)
    (K := K) (N := 10 ^ 14) (by decide) (by decide) habc ?_ hcheck
  have hK10 : K ^ 10 ≤ 630 ^ 10 := nat_pow_le_pow_left hK 10
  have h630 : 630 ^ 10 < (10 ^ 14) ^ 2 := by decide
  have h1 : 2 * 5 = 10 := rfl
  have h2 : 5 - 3 * 1 = 2 := rfl
  rw [h1, h2]
  exact Nat.le_of_lt (Nat.lt_of_le_of_lt hK10 h630)

/-- **Discriminant-sieve coverage below `C`**: every consecutive powerful triple
    whose canonical cube kernels have `(a*b)^2 < C` is already eliminated by the
    listed unconditional sieves / a finite search.

    This is an EXPLICIT HYPOTHESIS, not a sieve disjunction: it asserts outright no such
    triple exists below `C`. It is NOT proved here; the listed sieves do not derive it at
    `C = 900` (see the `(3,5)` witness; the non-powerful middle does not refute it). -/
def DiscSieveCoverage (C : Nat) : Prop :=
  ∀ x a b s t : Nat, TripleKernelData x a b s t → (a * b) ^ 2 < C → False

/-- **Template: explicit `abc` at `ε = 1/3` + discriminant-sieve coverage ⇒
    global nonexistence.**  `ExplicitAbcAt 1 3 K` forces `(a*b)^2 < K^3` for
    every powerful triple's canonical kernels; if `K^3 ≤ C` and all such data
    below `C` are covered, no powerful triple exists. -/
theorem global_nonexistence_of_explicitABC_and_disc_sieve
    {K C : Nat} (habc : ExplicitAbcAt 1 3 K) (hKC : K ^ 3 ≤ C)
    (hcov : DiscSieveCoverage C) :
    ∀ x : Nat, ¬ IsPowerfulTriple x := by
  intro x ht
  obtain ⟨a, b, s, t, hdata⟩ := triple_kernel_exists ht
  have hdisc : (a * b) ^ 2 < K ^ 3 := critical_triple_disc_bound habc hdata
  exact hcov x a b s t hdata (Nat.lt_of_lt_of_le hdisc hKC)

/-- **`ε = 1/3` template with `K ≤ 9` and coverage below `900`**.
    Explicitly conditional on `DiscSieveCoverage 900`; not supplied by the
    listed sieves (the `(3,5)` slice is a counterexample to coverage at 900). -/
theorem global_nonexistence_of_explicitABC_and_disc_sieve_900
    {K : Nat} (hK : K ≤ 9) (habc : ExplicitAbcAt 1 3 K)
    (hcov : DiscSieveCoverage 900) :
    ∀ x : Nat, ¬ IsPowerfulTriple x := by
  apply global_nonexistence_of_explicitABC_and_disc_sieve (K := K) (C := 900) habc ?_ hcov
  calc K ^ 3 ≤ 9 ^ 3 := nat_pow_le_pow_left hK 3
    _ ≤ 900 := by decide

/-- **`ε = 1/3` template with `K ≤ 10` and coverage below `1000`**.
    Explicitly conditional on `DiscSieveCoverage 1000`; not supplied by the
    listed sieves. -/
theorem global_nonexistence_of_explicitABC_and_disc_sieve_1000
    {K : Nat} (hK : K ≤ 10) (habc : ExplicitAbcAt 1 3 K)
    (hcov : DiscSieveCoverage 1000) :
    ∀ x : Nat, ¬ IsPowerfulTriple x := by
  apply global_nonexistence_of_explicitABC_and_disc_sieve (K := K) (C := 1000) habc ?_ hcov
  calc K ^ 3 ≤ 10 ^ 3 := nat_pow_le_pow_left hK 3
    _ ≤ 1000 := by decide

/-- **`ε = 1/3` template with `K ≤ 6` and coverage below `225`**.
    Explicitly conditional on `DiscSieveCoverage 225`.  Unlike `900`/`1000`,
    `225` is a clean threshold: `ab ≤ 14` forces `b = 1`; see
    `global_nonexistence_of_explicitABC_K6_K42_and_entry022` for a rigorous
    discharge of `DiscSieveCoverage 225` (from Entry 022 + the `K ≤ 42` cutoff). -/
theorem global_nonexistence_of_explicitABC_and_disc_sieve_225
    {K : Nat} (hK : K ≤ 6) (habc : ExplicitAbcAt 1 3 K)
    (hcov : DiscSieveCoverage 225) :
    ∀ x : Nat, ¬ IsPowerfulTriple x := by
  apply global_nonexistence_of_explicitABC_and_disc_sieve (K := K) (C := 225) habc ?_ hcov
  calc K ^ 3 ≤ 6 ^ 3 := nat_pow_le_pow_left hK 3
    _ ≤ 225 := by decide

/-! #### 7.1 Kernel-checked caveat: `(3,5)` is a live endpoint slice

    The listed unconditional sieves (Entries 030, 040, 041, 043, 059) do NOT
    cover `(a*b)^2 ≤ 900`: the admissible forced-residue pair `(a,b) = (3,5)`
    with discriminant `(3*5)^2 = 225` has the genuine endpoint solution
    `s = 715893`, `t = 332717`, and none of Entry 030 (no `(3,5)`),
    Entry 041 (`s = 715893 > 30`), Entry 043 (`(1,7)`) or Entry 059 (`(5,1)`)
    kills it. Hence `DiscSieveCoverage 900`, `DiscSieveCoverage 1000`, and even
    `DiscSieveCoverage 225` (for arbitrary `X`) are NOT consequences of the
    listed sieves alone and are kept as explicit hypotheses below.
    `DiscSieveCoverage 225` becomes provable once Entry 022 (`b = 1`,
    `X ≤ 10^13`) and the `K ≤ 42` cutoff are added: see
    `discSieveCoverage_225_of_entry022`. -/

/-- `(a,b) = (3,5)` satisfies the forced residue class and squarefree/coprime
    side conditions of Entry 013. -/
theorem admissible_3_5 :
    Squarefree 3 ∧ Squarefree 5 ∧ Nat.gcd 3 5 = 1 ∧
      ((3 % 8 = 3 ∧ 5 % 8 = 5) ∨ (3 % 8 = 7 ∧ 5 % 8 = 1)) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro p hp hd
    have hle : p * p ≤ 3 := Nat.le_of_dvd (by decide : 0 < 3) hd
    have h4 : 4 ≤ p * p := Nat.mul_le_mul hp.1 hp.1
    omega
  · intro p hp hd
    have hle : p * p ≤ 5 := Nat.le_of_dvd (by decide : 0 < 5) hd
    have h4 : 4 ≤ p * p := Nat.mul_le_mul hp.1 hp.1
    by_cases hp2 : p = 2
    · subst hp2
      rcases hd with ⟨k, hk⟩
      omega
    · have h3 : 3 ≤ p := by have := hp.1; omega
      have h9 : 9 ≤ p * p := Nat.mul_le_mul h3 h3
      omega

/-- **Explicit `(3,5)` endpoint solution** (kernel-checked):
    `5^3 * 332717^2 = 3^3 * 715893^2 + 2`.  Its middle term is
    `X = 3^3 * 715893^2 + 1 = 13837575261124`, and `(3*5)^2 = 225 ≤ 900`.
    This is the concrete witness that the listed sieves do not cover the
    `(ab)^2 ≤ 900` region. -/
theorem explicit_endpoint_solution_3_5 :
    5 ^ 3 * 332717 ^ 2 = 3 ^ 3 * 715893 ^ 2 + 2 := by decide

/-- The explicit `(3,5)` solution has `(a*b)^2 = 225 ≤ 900`. -/
theorem explicit_3_5_disc_le_900 : (3 * 5) ^ 2 ≤ 900 ∧
    5 ^ 3 * 332717 ^ 2 = 3 ^ 3 * 715893 ^ 2 + 2 :=
  ⟨by decide, explicit_endpoint_solution_3_5⟩

/-- The known `(7,1)` endpoint solution of Entry 013 (not a triple):
    `1^3 * 11427^2 = 7^3 * 617^2 + 2`, with middle term `130576328`
    (certified non-powerful in Entry 013, and covered by Entry 022 since
    `X = 130576328 ≤ 10^13`). -/
theorem explicit_endpoint_solution_7_1 :
    1 ^ 3 * 11427 ^ 2 = 7 ^ 3 * 617 ^ 2 + 2 := by decide

/-! ### 8. Entry 022 (`b = 1`, `X ≤ 10^13`) and the Rigorous `225` Closure -/

/-- Entry 022's kernel-certified `b = 1` bound, exactly
    `CertifiedB1.no_b1_triple_up_to_1e13` in
    `erdos-364/lean/pure/CertifiedB1.lean`: no triple of consecutive powerful
    numbers with square upper endpoint `x + 2 = t^2` and `x + 1 ≤ 10^13`.
    It is taken as an interface hypothesis here because this module is
    zero-dependency. -/
def Entry022CertifiedB1 : Prop :=
  ∀ t : Nat, 1 < t → t * t - 1 ≤ 10 ^ 13 →
    ¬ (IsPowerful (t * t - 2) ∧ IsPowerful (t * t - 1) ∧ IsPowerful (t * t))

/-- Entry 022 soundness in triple form: a powerful triple with square upper
    endpoint `x + 2 = t^2` cannot have `x + 1 ≤ 10^13`. -/
theorem entry022_no_triple_of_square_upper {x t : Nat}
    (h022 : Entry022CertifiedB1) (ht : IsPowerfulTriple x)
    (hsq : x + 2 = t ^ 2) (hx : x + 1 ≤ 10 ^ 13) : False := by
  have ht2eq : t * t = x + 2 := by
    have h : t ^ 2 = t * t := by simp [Nat.pow_succ]
    rw [← h, hsq]
  have ht_gt1 : 1 < t := by
    by_cases hle : t ≤ 1
    · exfalso
      have h2 : t ^ 2 ≤ 1 := by
        have h := nat_pow_le_pow_left hle 2
        simpa using h
      have hxpos : 0 < x := ht.1.1
      omega
    · omega
  have ht2 : t * t - 1 ≤ 10 ^ 13 := by omega
  have hbad := h022 t ht_gt1 ht2
  apply hbad
  have h1 : t * t - 2 = x := by omega
  have h2 : t * t - 1 = x + 1 := by omega
  rw [h1, h2, ht2eq]
  exact ht

/-- **Residual left open by Entry 022 under the `ε = 1/4`, `K ≤ 56` cutoff**:
    every powerful triple satisfies `x + 1 < 10^14`, and if its upper endpoint
    `x + 2` is a square then `x + 1 > 10^13`.  Thus the square-upper-endpoint
    (`b = 1`) branch is certified by Entry 022 only up to `10^13`; the window
    `10^13 < x + 1 < 10^14` and the non-square upper-endpoint branch remain. -/
theorem entry022_residual_under_K_le_56 {K x : Nat}
    (hK : K ≤ 56) (habc : ExplicitAbcAt 1 4 K) (h022 : Entry022CertifiedB1)
    (ht : IsPowerfulTriple x) :
    x + 1 < 10 ^ 14 ∧ ((∃ t : Nat, x + 2 = t ^ 2) → 10 ^ 13 < x + 1) := by
  have hlt : x + 1 < 10 ^ 14 := cutoff_1e14_of_K_le_56_at_eps_one_quarter hK habc ht
  refine ⟨hlt, ?_⟩
  rintro ⟨t, hsq⟩
  by_cases hle : x + 1 ≤ 10 ^ 13
  · exfalso
    exact entry022_no_triple_of_square_upper h022 ht hsq hle
  · omega

/-- **Rigorous `225` coverage from Entry 022 + `X ≤ 10^13`**: if every powerful
    triple satisfies `x + 1 ≤ 10^13`, then `DiscSieveCoverage 225` holds.
    Indeed `(a*b)^2 < 225` gives `a*b ≤ 14`, which forces `b = 1`, hence
    `x + 2 = t^2`; Entry 022 then kills the triple. -/
theorem discSieveCoverage_225_of_entry022
    (h022 : Entry022CertifiedB1)
    (hX : ∀ x : Nat, IsPowerfulTriple x → x + 1 ≤ 10 ^ 13) :
    DiscSieveCoverage 225 := by
  intro x a b s t hdata hdisc
  have hab : a * b ≤ 14 := ab_le_14_of_disc_lt_225 hdisc
  have hb1 : b = 1 :=
    b_eq_one_of_residue_and_ab_le_14 hdata.pos_a hdata.pos_b hdata.residue hab
  have hsq : x + 2 = t ^ 2 := by
    have h := hdata.eq_b
    rw [hb1] at h
    simpa using h
  exact entry022_no_triple_of_square_upper h022 hdata.triple hsq (hX x hdata.triple)

/-- **Conditional implication at 225 with two refuted global abc premises.**
    The three explicit hypotheses
      * `ExplicitAbcAt 1 3 6`  (`(a*b)^2 < 216`, so `ab ≤ 14`),
      * `ExplicitAbcAt 1 4 42` (`x + 1 < 42^8 < 10^13`),
      * `Entry022CertifiedB1`  (Entry 022's certified `b = 1` bound),
    imply global nonexistence of consecutive powerful triples.
    No `DiscSieveCoverage` hypothesis is assumed: coverage at `225` is proved
    inside this file from Entry 022 and the `K ≤ 42` cutoff. -/
theorem global_nonexistence_of_explicitABC_K6_K42_and_entry022
    (h3 : ExplicitAbcAt 1 3 6) (h4 : ExplicitAbcAt 1 4 42)
    (h022 : Entry022CertifiedB1) :
    ∀ x : Nat, ¬ IsPowerfulTriple x := by
  have hX : ∀ x : Nat, IsPowerfulTriple x → x + 1 ≤ 10 ^ 13 := by
    intro x ht
    have h := cutoff_1e13_of_K_le_42_at_eps_one_quarter (K := 42) (by decide) h4 ht
    omega
  have hcov : DiscSieveCoverage 225 := discSieveCoverage_225_of_entry022 h022 hX
  exact global_nonexistence_of_explicitABC_and_disc_sieve_225 (K := 6) (by decide) h3 hcov

/-- **Entry 022 conditional closure with residual finite checks at `10^14`**:
    under `ExplicitAbcAt 1 4 K` with `K ≤ 56` and Entry 022, one only needs
    (i) a check of all non-square-upper-endpoint triples below `10^14`, and
    (ii) a check of the upper window `10^13 < x + 1 < 10^14`.
    This is strictly weaker than `FiniteCheck (10^14)`. -/
theorem global_nonexistence_of_explicitABC_1e14_of_entry022_and_residual_checks
    {K : Nat} (hK : K ≤ 56) (habc : ExplicitAbcAt 1 4 K) (h022 : Entry022CertifiedB1)
    (hnonsq : ∀ x : Nat, x < 10 ^ 14 → (¬ ∃ t : Nat, x + 2 = t ^ 2) →
      ¬ IsPowerfulTriple x)
    (hwin : ∀ x : Nat, 10 ^ 13 < x + 1 → x + 1 < 10 ^ 14 → ¬ IsPowerfulTriple x) :
    ∀ x : Nat, ¬ IsPowerfulTriple x := by
  intro x ht
  have hcut : x + 1 < 10 ^ 14 := cutoff_1e14_of_K_le_56_at_eps_one_quarter hK habc ht
  by_cases hsq : ∃ t : Nat, x + 2 = t ^ 2
  · rcases hsq with ⟨t, ht2⟩
    by_cases hle : x + 1 ≤ 10 ^ 13
    · exact entry022_no_triple_of_square_upper h022 ht ht2 hle
    · exact hwin x (by omega) hcut ht
  · exact hnonsq x (by omega) hsq ht

/-! ### 9. Quantitative Comparison with Track 1's Tower Constants -/

/-- Height-`h` power tower of `2`s, identical to `tower` of Direction I:
    `tower 0 x = x`, `tower (h+1) x = 2 ^ tower h x`. Thus
    `tower 3 126 = 2^(2^(2^126))` and `tower 3 114 = 2^(2^(2^114))`. -/
def tower : Nat → Nat → Nat
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

/-- Track 1's Alpöge constant at `ε = 1/(n+1)`: `alpogeK n = tower 3 (12*n + 90)`
    (so `alpogeK 3 = tower 3 126` at `ε = 1/4`, `alpogeK 2 = tower 3 114` at
    `ε = 1/3`). -/
def alpogeK (n : Nat) : Nat := tower 3 (12 * n + 90)

theorem alpogeK_three : alpogeK 3 = tower 3 126 := rfl

theorem alpogeK_two : alpogeK 2 = tower 3 114 := rfl

/-- **Alpöge general cutoff recovered from `ExplicitAbcAt`**:
    `ExplicitAbcAt 1 (n+1) (alpogeK n)` for `n ≥ 3` gives precisely Track 1's
    `p364_alpoge_general_cutoff`: `(x+1)^(n-2) < (alpogeK n)^(2*(n+1))`. -/
theorem alpoge_general_cutoff {n x : Nat} (hn : 3 ≤ n)
    (habc : ExplicitAbcAt 1 (n + 1) (alpogeK n)) (ht : IsPowerfulTriple x) :
    (x + 1) ^ (n - 2) < (alpogeK n) ^ (2 * (n + 1)) := by
  have h := general_triple_cutoff (p := 1) (q := n + 1) (K := alpogeK n) (x := x)
    (by omega) (by omega) habc ht
  have h1 : n + 1 - 3 * 1 = n - 2 := by omega
  rw [h1] at h
  exact h

/-- Track 1's `p364_alpoge_explicit_cutoff` (`n = 3`, `ε = 1/4`):
    `x + 1 < (alpogeK 3)^8 = (tower 3 126)^8`. -/
theorem alpoge_explicit_cutoff {x : Nat}
    (habc : ExplicitAbcAt 1 4 (alpogeK 3)) (ht : IsPowerfulTriple x) :
    x + 1 < (alpogeK 3) ^ 8 := by
  have h := alpoge_general_cutoff (n := 3) (by decide) habc ht
  have h1 : 3 - 2 = 1 := rfl
  have h2 : 2 * (3 + 1) = 8 := rfl
  rw [h1, h2, Nat.pow_one] at h
  exact h

/-- Track 1's critical `ε = 1/3` discriminant bound (`n = 2`):
    `(a*b)^2 < (alpogeK 2)^3 = (tower 3 114)^3` for a powerful triple's
    canonical cube kernels. -/
theorem alpoge_critical_disc_bound {x a b s t : Nat}
    (habc : ExplicitAbcAt 1 3 (alpogeK 2)) (h : TripleKernelData x a b s t) :
    (a * b) ^ 2 < (alpogeK 2) ^ 3 :=
  critical_triple_disc_bound habc h

/-- Definitional unfolding of `tower` at a successor height, stated with
    variable height/argument so that the kernel never evaluates a concrete
    tower. -/
private theorem tower_succ (h x : Nat) : tower (h + 1) x = 2 ^ tower h x := rfl

/-- Auxiliary (variable `x`, so no concrete tower is evaluated):
    if `6 ≤ x`, then `64 ≤ tower 2 x`. -/
private theorem tower_two_ge_sixtyfour {x : Nat} (hx : 6 ≤ x) : 64 ≤ tower 2 x := by
  have h1 : 6 ≤ tower 1 x := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hx
    have h6 : 6 ≤ 2 ^ 6 := by decide
    have h' : 6 ≤ 2 ^ x := Nat.le_trans h6 h
    have ht1 : tower 1 x = 2 ^ x := by
      rw [tower_succ 0 x]
      rfl
    rw [ht1]
    exact h'
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) h1
  have ht2 : tower 2 x = 2 ^ tower 1 x := tower_succ 1 x
  rw [ht2]
  rw [show (2 : Nat) ^ 6 = 64 from by decide] at h
  exact h

/-- Auxiliary (variable `x`, so no concrete tower is evaluated):
    if `1 ≤ x`, then `16 ≤ tower 3 x`. -/
private theorem tower_three_ge_sixteen {x : Nat} (hx : 1 ≤ x) : 16 ≤ tower 3 x := by
  have h2 : 2 ≤ tower 1 x := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hx
    rw [Nat.pow_one] at h
    have ht1 : tower 1 x = 2 ^ x := by
      rw [tower_succ 0 x]
      rfl
    rw [ht1]
    exact h
  have h4 : 4 ≤ tower 2 x := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) h2
    have ht2 : tower 2 x = 2 ^ tower 1 x := tower_succ 1 x
    rw [ht2]
    rw [show (2 : Nat) ^ 2 = 4 from by decide] at h
    exact h
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) h4
  have ht3 : tower 3 x = 2 ^ tower 2 x := tower_succ 2 x
  rw [ht3]
  rw [show (2 : Nat) ^ 4 = 16 from by decide] at h
  exact h

/-- Auxiliary: `2^64 ≤ tower 3 126`, proved without evaluating the tower.
    `tower 1 126 = 2^126 ≥ 6`, so `tower 2 126 = 2^(tower 1 126) ≥ 2^6 = 64`,
    and `tower 3 126 = 2^(tower 2 126) ≥ 2^64`. -/
private theorem two_pow_64_le_tower_three_126 : 2 ^ 64 ≤ tower 3 126 := by
  have h64 : 64 ≤ tower 2 126 := tower_two_ge_sixtyfour (by decide : 6 ≤ 126)
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) h64
  have ht3 : tower 3 126 = 2 ^ tower 2 126 := tower_succ 2 126
  rw [ht3]
  exact h

/-- `10^14` is still far below the first Track 1 tower: `10^14 < tower 3 126`.
    Proved by `10^14 < 2^47 < 2^64 ≤ tower 3 126`; the tower is never evaluated. -/
theorem tower_three_126_gt_1e14 : 10 ^ 14 < tower 3 126 := by
  have hlt1 : 10 ^ 14 < 2 ^ 47 := by decide
  have hlt2 : 2 ^ 47 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 47 < 64)
  exact Nat.lt_of_lt_of_le (Nat.lt_trans hlt1 hlt2) two_pow_64_le_tower_three_126

/-- `56^8` (the concrete `ε = 1/4` cutoff power at `K ≤ 56`) is far below
    Track 1's `K = tower 3 126`: `56^8 < tower 3 126`. -/
theorem cutoff_56pow8_lt_tower_three_126 : 56 ^ 8 < tower 3 126 := by
  have h48 : 56 ^ 8 < 2 ^ 48 := by decide
  have h2_48 : 2 ^ 48 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 48 < 64)
  exact Nat.lt_of_lt_of_le (Nat.lt_trans h48 h2_48) two_pow_64_le_tower_three_126

/-- Track 1's critical discriminant cube at `ε = 1/3` is enormous:
    `900 < (tower 3 114)^3` (indeed `tower 3 114 ≥ 16`, so its cube is ≥ 4096). -/
theorem tower_three_114_cube_gt_900 : 900 < (tower 3 114) ^ 3 := by
  have h16 : 16 ≤ tower 3 114 := tower_three_ge_sixteen (by decide : 1 ≤ 114)
  have h10 : 10 ≤ tower 3 114 := Nat.le_trans (by decide : 10 ≤ 16) h16
  have hcube : 10 ^ 3 ≤ (tower 3 114) ^ 3 := nat_pow_le_pow_left h10 3
  have h900 : 900 < 10 ^ 3 := by decide
  exact Nat.lt_of_lt_of_le h900 hcube

/-- **Tower comparison summary**:
    the concrete `ε = 1/4` cutoff power `56^8` and the concrete `10^14` height are
    both below the *first* Track 1 Alpöge tower `tower 3 126`, while Track 1's
    critical `ε = 1/3` discriminant cube `(tower 3 114)^3` dwarfs `900`. -/
theorem concrete_cutoffs_below_alpoge_towers :
    56 ^ 8 < 10 ^ 14 ∧ 10 ^ 14 < tower 3 126 ∧ 900 < (tower 3 114) ^ 3 :=
  ⟨by decide, tower_three_126_gt_1e14, tower_three_114_cube_gt_900⟩

/-- The `ε = 1/3` concrete discriminant bound `(a*b)^2 < 9^3 = 729` is far below
    Track 1's `(tower 3 114)^3`: `729 < 900 < (tower 3 114)^3`. -/
theorem disc_729_below_tower_three_114_cube : 729 < (tower 3 114) ^ 3 := by
  have h := tower_three_114_cube_gt_900
  exact Nat.lt_trans (by decide : 729 < 900) h

/-- Monotonicity of `tower` in its second argument. -/
theorem tower_mono : ∀ (h : Nat) {x y : Nat}, x ≤ y → tower h x ≤ tower h y
  | 0, x, y, hxy => hxy
  | h + 1, x, y, hxy =>
    Nat.pow_le_pow_right (by decide : 0 < 2) (tower_mono h hxy)

/-- `AlpogeAbcInequalityAt n` of Direction I is exactly `ExplicitAbcAt 1 (n+1) (alpogeK n)`. -/
theorem alpoge_interface_agrees (n : Nat) :
    ExplicitAbcAt 1 (n + 1) (alpogeK n) ↔
      (∀ a b c : Nat, 0 < a → 0 < b → Nat.gcd a b = 1 → a + b = c →
        c ^ (n + 1) ≤ (alpogeK n) ^ (n + 1) * rad (a * b * c) ^ (n + 2)) := by
  have hq : n + 1 + 1 = n + 2 := by omega
  constructor <;> intro h a b c ha hb hc hsum
  · have := h a b c ha hb hc hsum
    rwa [hq] at this
  · have := h a b c ha hb hc hsum
    rwa [hq]

/-! ### 10. Axiom Audit -/

#print axioms triple_kernel_exists
#print axioms square_cube_squarefree
#print axioms powerful_triple_rad_sq_lt
#print axioms triple_disc_rad_lt
#print axioms general_triple_cutoff
#print axioms critical_triple_disc_bound
#print axioms cutoff_1e14_of_K_le_56_at_eps_one_quarter
#print axioms cutoff_1e13_of_K_le_42_at_eps_one_quarter
#print axioms cutoff_1e14_of_K_le_630_at_eps_one_fifth
#print axioms cutoff_1e13_of_K_le_398_at_eps_one_fifth
#print axioms global_nonexistence_of_explicitABC_and_finiteCheck
#print axioms global_nonexistence_of_explicitABC_and_finiteCheck_1e14
#print axioms global_nonexistence_of_explicitABC_and_finiteCheck_1e14_eps_one_fifth
#print axioms global_nonexistence_of_explicitABC_and_disc_sieve
#print axioms global_nonexistence_of_explicitABC_and_disc_sieve_900
#print axioms global_nonexistence_of_explicitABC_and_disc_sieve_1000
#print axioms global_nonexistence_of_explicitABC_and_disc_sieve_225
#print axioms entry022_no_triple_of_square_upper
#print axioms entry022_residual_under_K_le_56
#print axioms discSieveCoverage_225_of_entry022
#print axioms global_nonexistence_of_explicitABC_K6_K42_and_entry022
#print axioms global_nonexistence_of_explicitABC_1e14_of_entry022_and_residual_checks
#print axioms alpoge_general_cutoff
#print axioms alpoge_explicit_cutoff
#print axioms alpoge_critical_disc_bound
#print axioms tower_three_126_gt_1e14
#print axioms cutoff_56pow8_lt_tower_three_126
#print axioms tower_three_114_cube_gt_900
#print axioms concrete_cutoffs_below_alpoge_towers

/-! ### 11. General CubePair Bound and Implications with Refuted Small Constants -/

/-- Every powerful triple has `x + 1 ≥ 28`: the squarefree cube part `a` of the
    lower endpoint satisfies `a ≡ 3` or `7 (mod 8)`, hence `a ≥ 3`, so
    `x = a^3 s^2 ≥ 27`. -/
theorem triple_X_ge_28 {x a b s t : Nat} (h : TripleKernelData x a b s t) :
    28 ≤ x + 1 := by
  have ha3 : 3 ≤ a := by
    rcases h.residue with ⟨h3, _⟩ | ⟨h7, _⟩ <;> omega
  have h27 : (3 : Nat) ^ 3 = 27 := by decide
  have hcube : 27 ≤ a ^ 3 := by
    have h := Nat.pow_le_pow_left ha3 3
    rw [h27] at h
    exact h
  have hs1 : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s h.pos_s
  have hx : 27 ≤ x := by
    rw [h.eq_a]
    calc 27 ≤ a ^ 3 := hcube
      _ = a ^ 3 * 1 := (Nat.mul_one _).symm
      _ ≤ a ^ 3 * s ^ 2 := Nat.mul_le_mul_left (a ^ 3) hs1
  omega

/-- **General CubePair/triple bound** for `3*p ≤ q`:
    under `ExplicitAbcAt p q K`, every powerful triple with canonical kernels
    satisfies
        (a * b) ^ (q + p) * (x + 1) ^ (q - 3*p) < K ^ (2*q).
    At `q = 3*p` (`ε = 1/3`, `p = 1`) this yields `(a*b)^4 < K^6`, hence
    `(a*b)^2 < K^3`; at `ε = 1/4` it is `(a*b)^5 * (x+1) < K^8`; at
    `ε = 1/5` it is `(a*b)^6 * (x+1)^2 < K^10`. -/
theorem cubePair_triple_bound {p q K x a b s t : Nat} (hq : 1 ≤ q) (h3p : 3 * p ≤ q)
    (habc : ExplicitAbcAt p q K) (h : TripleKernelData x a b s t) :
    (a * b) ^ (q + p) * (x + 1) ^ (q - 3 * p) < K ^ (2 * q) := by
  let A := a ^ 3 * s ^ 2
  let B := b ^ 3 * t ^ 2
  let X := x + 1
  let R := rad (1 * (x * (x + 2)) * (X * X))
  have hA : A = x := h.eq_a.symm
  have hB : B = x + 2 := h.eq_b.symm
  have hx1 : X = a ^ 3 * s ^ 2 + 1 := by
    dsimp only [X]
    rw [h.eq_a]
  have hadd : 1 + A * B = X * X := by
    rw [hA, hB]
    dsimp only [X]
    grind
  have hApos : 0 < A := by
    dsimp only [A]
    exact Nat.mul_pos (Nat.pow_pos h.pos_a) (Nat.pow_pos h.pos_s)
  have hBpos : 0 < B := by
    dsimp only [B]
    exact Nat.mul_pos (Nat.pow_pos h.pos_b) (Nat.pow_pos h.pos_t)
  have hcop : Nat.gcd 1 (A * B) = 1 := by simp
  have habc_app := habc 1 (A * B) (X * X) (by decide) (Nat.mul_pos hApos hBpos) hcop hadd
  have h1 : (X * X) ^ q ≤ K ^ q * R ^ (q + p) := by
    have hR : A * B = x * (x + 2) := by rw [hA, hB]
    dsimp only [R]
    rwa [hR] at habc_app
  have hX_pos : 0 < X := by dsimp only [X]; omega
  have hXXq_pos : 0 < (X * X) ^ q := Nat.pow_pos (Nat.mul_pos hX_pos hX_pos)
  have hKq_pos : 0 < K ^ q := by
    by_cases hKq0 : K ^ q = 0
    · rw [hKq0, Nat.zero_mul] at h1
      omega
    · omega
  have hK_pos : 0 < K := by
    by_cases hK0 : K = 0
    · rw [hK0, Nat.zero_pow (by omega : 0 < q)] at hKq_pos
      omega
    · omega
  have hK2q_pos : 0 < K ^ (2 * q) := Nat.pow_pos hK_pos
  have hsq_app : ((X * X) ^ q) ^ 2 ≤ (K ^ q * R ^ (q + p)) ^ 2 :=
    nat_pow_le_pow_left h1 2
  have hL : ((X * X) ^ q) ^ 2 = X ^ (4 * q) := by
    have hXX : X * X = X ^ 2 := by simp [Nat.pow_succ]
    rw [hXX, ← Nat.pow_mul, ← Nat.pow_mul]
    congr 1; omega
  have hR : (K ^ q * R ^ (q + p)) ^ 2 = K ^ (2 * q) * (R ^ 2) ^ (q + p) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm q 2, Nat.mul_comm (q + p) 2]
  have hX4q : X ^ (4 * q) ≤ K ^ (2 * q) * (R ^ 2) ^ (q + p) := by
    rw [← hL, ← hR]
    exact hsq_app
  have hsave : (a * b) * R ^ 2 < X ^ 3 := by
    have heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2 := by
      rw [← h.eq_b, h.eq_a]
    have hmid : IsPowerful (a ^ 3 * s ^ 2 + 1) := by
      rw [← hx1]
      exact h.triple.2.1
    have hmain := cubePair_rad_sq_mul_disc_lt h.pos_a h.pos_b h.pos_s h.pos_t heq hmid
    have hR : R = rad (1 * ((a ^ 3 * s ^ 2) * (b ^ 3 * t ^ 2)) * (X * X)) := by
      dsimp only [R]
      rw [h.eq_b, h.eq_a]
    rw [← hx1] at hmain
    rw [hR]
    exact hmain
  have hsave_pow : ((a * b) * R ^ 2) ^ (q + p) < (X ^ 3) ^ (q + p) :=
    nat_pow_lt_pow_left hsave (q + p) (by omega)
  have hsave_pow' : (a * b) ^ (q + p) * (R ^ 2) ^ (q + p) < X ^ (3 * (q + p)) := by
    have h' := hsave_pow
    have hmul : ((a * b) * R ^ 2) ^ (q + p) = (a * b) ^ (q + p) * (R ^ 2) ^ (q + p) :=
      Nat.mul_pow (a * b) (R ^ 2) (q + p)
    have hpow : (X ^ 3) ^ (q + p) = X ^ (3 * (q + p)) := (Nat.pow_mul X 3 (q + p)).symm
    rw [hmul, hpow] at h'
    exact h'
  have h2 : (a * b) ^ (q + p) * X ^ (4 * q) ≤
      K ^ (2 * q) * ((a * b) ^ (q + p) * (R ^ 2) ^ (q + p)) := by
    have hm := Nat.mul_le_mul_left ((a * b) ^ (q + p)) hX4q
    calc (a * b) ^ (q + p) * X ^ (4 * q)
        ≤ (a * b) ^ (q + p) * (K ^ (2 * q) * (R ^ 2) ^ (q + p)) := hm
      _ = K ^ (2 * q) * ((a * b) ^ (q + p) * (R ^ 2) ^ (q + p)) :=
          Nat.mul_left_comm _ _ _
  have h3 : K ^ (2 * q) * ((a * b) ^ (q + p) * (R ^ 2) ^ (q + p)) <
      K ^ (2 * q) * X ^ (3 * (q + p)) :=
    Nat.mul_lt_mul_of_pos_left hsave_pow' hK2q_pos
  have h4 : (a * b) ^ (q + p) * X ^ (4 * q) < K ^ (2 * q) * X ^ (3 * (q + p)) :=
    Nat.lt_of_le_of_lt h2 h3
  have hsplit : X ^ (4 * q) = X ^ (q - 3 * p) * X ^ (3 * (q + p)) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have h4' : ((a * b) ^ (q + p) * X ^ (q - 3 * p)) * X ^ (3 * (q + p)) <
      K ^ (2 * q) * X ^ (3 * (q + p)) := by
    rw [Nat.mul_assoc, ← hsplit]
    exact h4
  exact Nat.lt_of_mul_lt_mul_right h4'

/-- Track 1's `p364_alpoge_cubePair_sharpened_bound` (`n = 3`, `ε = 1/4`) recovered
    for powerful triples: `(a*b)^5 * (x+1) < (alpogeK 3)^8 = (tower 3 126)^8`. -/
theorem alpoge_cubePair_sharpened_bound {x a b s t : Nat}
    (habc : ExplicitAbcAt 1 4 (alpogeK 3)) (h : TripleKernelData x a b s t) :
    (a * b) ^ 5 * (x + 1) < (alpogeK 3) ^ 8 := by
  have h' := cubePair_triple_bound (p := 1) (q := 4) (K := alpogeK 3)
    (by decide) (by decide) habc h
  have h1 : 4 - 3 * 1 = 1 := rfl
  have h2 : 2 * 4 = 8 := rfl
  rw [h1, h2, Nat.pow_one] at h'
  exact h'

/-- `t^2 ≡ 0 (mod 3)` forces `t ≡ 0 (mod 3)`. -/
private theorem mod_three_eq_zero_of_sq {t : Nat} (h : t ^ 2 % 3 = 0) : t % 3 = 0 := by
  rw [Nat.pow_mod] at h
  have ht : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases ht with h0 | h1 | h2
  · exact h0
  · rw [h1] at h
    have hc : (1 : Nat) ^ 2 % 3 = 1 := by decide
    omega
  · rw [h2] at h
    have hc : (2 : Nat) ^ 2 % 3 = 1 := by decide
    omega

/-- `345` is not a square.  Proved by `3`-adic valuation: `3 ∣ t^2` forces
    `3 ∣ t`, hence `9 ∣ t^2`, but `345 ≡ 3 (mod 9)`. -/
theorem not_square_345 : ∀ t : Nat, t ^ 2 ≠ 345 := by
  intro t h
  have h3 : t % 3 = 0 := mod_three_eq_zero_of_sq (by rw [h])
  have h9 : t ^ 2 % 9 = 0 := by
    rcases Nat.dvd_of_mod_eq_zero h3 with ⟨k, hk⟩
    have hdvd : 9 ∣ t ^ 2 := by
      refine ⟨k * k, ?_⟩
      rw [hk, Nat.mul_pow, show (3 : Nat) ^ 2 = 9 from by decide]
      rw [show k ^ 2 = k * k from by simp [Nat.pow_succ]]
    exact Nat.mod_eq_zero_of_dvd hdvd
  have h345 : (345 : Nat) % 9 = 0 := by rw [← h]; exact h9
  have h345' : (345 : Nat) % 9 = 3 := by decide
  omega

/-- At `ε = 1/5` with `K ≤ 7`: `(a*b)^6 * (x+1)^2 < 7^10` and `x+1 ≥ 28` force
    `a*b ≤ 8`. -/
theorem ab_le_8_of_cubePair_bound_K7 {a b X : Nat} (hX : 28 ≤ X)
    (h : (a * b) ^ 6 * X ^ 2 < 7 ^ 10) : a * b ≤ 8 := by
  by_cases hle : a * b ≤ 8
  · exact hle
  · exfalso
    have h9 : 9 ≤ a * b := by omega
    have h9pow : 9 ^ 6 ≤ (a * b) ^ 6 := nat_pow_le_pow_left h9 6
    have hX2 : 28 ^ 2 ≤ X ^ 2 := nat_pow_le_pow_left hX 2
    have h9X : 9 ^ 6 * 28 ^ 2 ≤ (a * b) ^ 6 * X ^ 2 := Nat.mul_le_mul h9pow hX2
    have hbig : 7 ^ 10 < 9 ^ 6 * 28 ^ 2 := by decide
    omega

/-- At `ε = 1/4` with `K ≤ 8`: `(a*b)^5 * (x+1) < 8^8` and `x+1 ≥ 28` force
    `a*b ≤ 14`. -/
theorem ab_le_14_of_cubePair_bound_K8 {a b X : Nat} (hX : 28 ≤ X)
    (h : (a * b) ^ 5 * X < 8 ^ 8) : a * b ≤ 14 := by
  by_cases hle : a * b ≤ 14
  · exact hle
  · exfalso
    have h15 : 15 ≤ a * b := by omega
    have h15pow : 15 ^ 5 ≤ (a * b) ^ 5 := nat_pow_le_pow_left h15 5
    have h15X : 15 ^ 5 * 28 ≤ (a * b) ^ 5 * X := Nat.mul_le_mul h15pow hX
    have hbig : 8 ^ 8 < 15 ^ 5 * 28 := by decide
    omega

/-- **Vacuous implication at `ε = 1/5`, `K ≤ 7`**: `ExplicitAbcAt 1 5 7` implies
    that no three consecutive powerful numbers exist — no finite check, no
    Entry 022, no sieve-coverage hypothesis.

    Proof: the coupled bound gives `(a*b)^6 (x+1)^2 < 7^10` with `x+1 ≥ 28`, so
    `a*b ≤ 8`; the forced residue classes leave only `(a,b) = (7,1)`; then
    `X := x+1 = 343 s^2 + 1 ≥ 344` while `7^6 X^2 < 7^10` gives `X < 49`,
    contradiction. -/
theorem global_nonexistence_of_explicitABC_K7_eps_one_fifth {K : Nat} (hK : K ≤ 7)
    (habc : ExplicitAbcAt 1 5 K) :
    ∀ x : Nat, ¬ IsPowerfulTriple x := by
  intro x ht
  obtain ⟨a, b, s, t, hdata⟩ := triple_kernel_exists ht
  have hX : 28 ≤ x + 1 := triple_X_ge_28 hdata
  have hb := cubePair_triple_bound (p := 1) (q := 5) (K := K)
    (by decide) (by decide) habc hdata
  have hb7 : (a * b) ^ 6 * (x + 1) ^ 2 < 7 ^ 10 := by
    have hK10 : K ^ 10 ≤ 7 ^ 10 := nat_pow_le_pow_left hK 10
    have h1 : 5 + 1 = 6 := rfl
    have h2 : 5 - 3 * 1 = 2 := rfl
    have h3 : 2 * 5 = 10 := rfl
    rw [h1, h2, h3] at hb
    exact Nat.lt_of_lt_of_le hb hK10
  have hab8 : a * b ≤ 8 := ab_le_8_of_cubePair_bound_K7 hX hb7
  rcases hdata.residue with ⟨ha3, hb5⟩ | ⟨ha7, hb1⟩
  · exfalso
    have h3 : 3 ≤ a := by omega
    have h5 : 5 ≤ b := by omega
    have h15 : 3 * 5 ≤ a * b := Nat.mul_le_mul h3 h5
    omega
  · have ha7' : 7 ≤ a := by omega
    by_cases hb1' : b = 1
    · have ha_eq : a = 7 := by
        have hle : a ≤ 8 := by
          have h' := hab8
          rw [hb1', Nat.mul_one] at h'
          exact h'
        omega
      have hse : 7 ^ 6 * (x + 1) ^ 2 < 7 ^ 10 := by
        have he : a * b = 7 := by rw [ha_eq, hb1']
        have h' := hb7
        rw [he] at h'
        exact h'
      have hX2 : (x + 1) ^ 2 < 7 ^ 4 := by
        have he : (7 : Nat) ^ 10 = 7 ^ 6 * 7 ^ 4 := by rw [← Nat.pow_add]
        have h' := hse
        rw [he] at h'
        exact Nat.lt_of_mul_lt_mul_left h'
      have hx : x = 343 * s ^ 2 := by
        have h := hdata.eq_a
        rw [ha_eq] at h
        have h343 : (7 : Nat) ^ 3 = 343 := by decide
        rw [h343] at h
        exact h
      have hXge : 344 ≤ x + 1 := by
        have hs : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hdata.pos_s
        have h1 : 343 * 1 ≤ 343 * s ^ 2 := Nat.mul_le_mul_left 343 hs
        rw [hx]
        omega
      have hX2ge : 344 ^ 2 ≤ (x + 1) ^ 2 := nat_pow_le_pow_left hXge 2
      have hbig : (7 : Nat) ^ 4 = 2401 := by decide
      rw [hbig] at hX2
      have h344 : 344 ^ 2 = 118336 := by decide
      rw [h344] at hX2ge
      omega
    · exfalso
      have h9 : 9 ≤ b := by omega
      have h63 : 7 * 9 ≤ a * b := Nat.mul_le_mul ha7' h9
      omega

/-- **Vacuous implication at `ε = 1/4`, `K ≤ 8`**: `ExplicitAbcAt 1 4 8` implies
    that no three consecutive powerful numbers exist.  The only residual case is
    the explicit arithmetic check that `345 = 7^3 + 2` is not a square.

    Proof: the coupled bound gives `(a*b)^5 (x+1) < 8^8` with `x+1 ≥ 28`, so
    `a*b ≤ 14`; the forced residues leave only `(a,b) = (7,1)`; then
    `x+1 = 343 s^2 + 1 ≤ 998`, forcing `s = 1`, hence `x+2 = 345 = t^2`,
    impossible by `not_square_345`. -/
theorem global_nonexistence_of_explicitABC_K8_eps_one_quarter {K : Nat} (hK : K ≤ 8)
    (habc : ExplicitAbcAt 1 4 K) :
    ∀ x : Nat, ¬ IsPowerfulTriple x := by
  intro x ht
  obtain ⟨a, b, s, t, hdata⟩ := triple_kernel_exists ht
  have hX : 28 ≤ x + 1 := triple_X_ge_28 hdata
  have hb := cubePair_triple_bound (p := 1) (q := 4) (K := K)
    (by decide) (by decide) habc hdata
  have hb8 : (a * b) ^ 5 * (x + 1) < 8 ^ 8 := by
    have hK8 : K ^ 8 ≤ 8 ^ 8 := nat_pow_le_pow_left hK 8
    have h1 : 4 + 1 = 5 := rfl
    have h2 : 4 - 3 * 1 = 1 := rfl
    have h3 : 2 * 4 = 8 := rfl
    rw [h1, h2, h3, Nat.pow_one] at hb
    exact Nat.lt_of_lt_of_le hb hK8
  have hab14 : a * b ≤ 14 := ab_le_14_of_cubePair_bound_K8 hX hb8
  rcases hdata.residue with ⟨ha3, hb5⟩ | ⟨ha7, hb1⟩
  · exfalso
    have h3 : 3 ≤ a := by omega
    have h5 : 5 ≤ b := by omega
    have h15 : 3 * 5 ≤ a * b := Nat.mul_le_mul h3 h5
    omega
  · have ha7' : 7 ≤ a := by omega
    by_cases hb1' : b = 1
    · have ha_eq : a = 7 := by
        have hle : a ≤ 14 := by
          have h' := hab14
          rw [hb1', Nat.mul_one] at h'
          exact h'
        omega
      have hse : 7 ^ 5 * (x + 1) < 8 ^ 8 := by
        have he : a * b = 7 := by rw [ha_eq, hb1']
        have h' := hb8
        rw [he] at h'
        exact h'
      have hXle : x + 1 ≤ 998 := by
        by_cases hle : x + 1 ≤ 998
        · exact hle
        · exfalso
          have h999 : 999 ≤ x + 1 := by omega
          have h1 : 7 ^ 5 * 999 ≤ 7 ^ 5 * (x + 1) := Nat.mul_le_mul_left (7 ^ 5) h999
          have h2 : 7 ^ 5 * 999 = 16790193 := by decide
          have h3 : (8 : Nat) ^ 8 = 16777216 := by decide
          rw [h2] at h1
          rw [h3] at hse
          omega
      have hx : x = 343 * s ^ 2 := by
        have h := hdata.eq_a
        rw [ha_eq] at h
        have h343 : (7 : Nat) ^ 3 = 343 := by decide
        rw [h343] at h
        exact h
      have hs_le : s ^ 2 ≤ 2 := by
        have h1 : 343 * s ^ 2 + 1 ≤ 998 := by rw [← hx]; exact hXle
        have h2 : 343 * s ^ 2 ≤ 997 := by omega
        by_cases hle : 3 ≤ s ^ 2
        · exfalso
          have h3 : 343 * 3 ≤ 343 * s ^ 2 := Nat.mul_le_mul_left 343 hle
          omega
        · omega
      have hs : s = 1 := by
        have h1 : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hdata.pos_s
        have hs0 : 0 < s := hdata.pos_s
        by_cases hle : 2 ≤ s
        · exfalso
          have h4 : 4 ≤ s ^ 2 := by
            have h := nat_pow_le_pow_left hle 2
            have h44 : (2 : Nat) ^ 2 = 4 := by decide
            rw [h44] at h
            exact h
          omega
        · omega
      have heq : t ^ 2 = 345 := by
        have h := hdata.eq_b
        rw [hb1'] at h
        rw [hx, hs] at h
        have h345 : (7 : Nat) ^ 3 * 1 ^ 2 + 2 = 345 := by decide
        rw [h345] at h
        simpa using h.symm
      exact not_square_345 t heq
    · exfalso
      have h9 : 9 ≤ b := by omega
      have h63 : 7 * 9 ≤ a * b := Nat.mul_le_mul ha7' h9
      omega

#print axioms cubePair_triple_bound
#print axioms alpoge_cubePair_sharpened_bound
#print axioms not_square_345
#print axioms triple_X_ge_28
#print axioms global_nonexistence_of_explicitABC_K7_eps_one_fifth
#print axioms global_nonexistence_of_explicitABC_K8_eps_one_quarter

/-! ### 12. Sharp `(a*b)^2 ≤ 900` Discriminant Thresholds at `ε = 1/3, 1/4, 1/5` -/

/-- Coupled lower bound used for the sharp `ε = 1/4` discriminant threshold:
    if `(a,b)` satisfies the forced residues and `a*b ≥ 31`, then
    `(a*b)^5 * (a^3 + 1) ≥ 14^8`.  The minimum is attained at `(a,b) = (3,13)`:
    `39^5 * 28 = 2,526,277,572 > 1,475,789,056 = 14^8`. -/
private theorem coupled_lower_14 {a b : Nat}
    (hres : (a % 8 = 3 ∧ b % 8 = 5) ∨ (a % 8 = 7 ∧ b % 8 = 1))
    (hab : 31 ≤ a * b) : 14 ^ 8 ≤ (a * b) ^ 5 * (a ^ 3 + 1) := by
  rcases hres with ⟨ha3, hb5⟩ | ⟨ha7, hb1⟩
  · have ha3' : 3 ≤ a := by omega
    have hb5' : 5 ≤ b := by omega
    by_cases haeq : a = 3
    · have h3b : 31 ≤ 3 * b := by
        have h' := hab
        rw [haeq] at h'
        exact h'
      have hb13 : 13 ≤ b := by omega
      have hab39 : 39 ≤ a * b := by
        rw [haeq]
        have h : 3 * 13 ≤ 3 * b := Nat.mul_le_mul_left 3 hb13
        omega
      have h1 : 39 ^ 5 ≤ (a * b) ^ 5 := nat_pow_le_pow_left hab39 5
      have h2 : (28 : Nat) ≤ a ^ 3 + 1 := by rw [haeq]; decide
      have h3 : 39 ^ 5 * 28 ≤ (a * b) ^ 5 * (a ^ 3 + 1) := Nat.mul_le_mul h1 h2
      have h4 : 14 ^ 8 ≤ 39 ^ 5 * 28 := by decide
      exact Nat.le_trans h4 h3
    · have ha11 : 11 ≤ a := by omega
      have hab55 : 55 ≤ a * b := by
        have h : 11 * 5 ≤ a * b := Nat.mul_le_mul ha11 hb5'
        omega
      have h1 : 55 ^ 5 ≤ (a * b) ^ 5 := nat_pow_le_pow_left hab55 5
      have ha3ge : 11 ^ 3 ≤ a ^ 3 := nat_pow_le_pow_left ha11 3
      have h2 : (1332 : Nat) ≤ a ^ 3 + 1 := by
        have h11 : (11 : Nat) ^ 3 = 1331 := by decide
        omega
      have h3 : 55 ^ 5 * 1332 ≤ (a * b) ^ 5 * (a ^ 3 + 1) := Nat.mul_le_mul h1 h2
      have h4 : 14 ^ 8 ≤ 55 ^ 5 * 1332 := by decide
      exact Nat.le_trans h4 h3
  · have ha7' : 7 ≤ a := by omega
    by_cases hb1' : b = 1
    · have ha31 : 31 ≤ a := by
        have h' := hab
        rw [hb1', Nat.mul_one] at h'
        exact h'
      have h1 : 31 ^ 5 ≤ (a * b) ^ 5 := nat_pow_le_pow_left hab 5
      have ha3ge : 31 ^ 3 ≤ a ^ 3 := nat_pow_le_pow_left ha31 3
      have h2 : (29792 : Nat) ≤ a ^ 3 + 1 := by
        have h31 : (31 : Nat) ^ 3 = 29791 := by decide
        omega
      have h3 : 31 ^ 5 * 29792 ≤ (a * b) ^ 5 * (a ^ 3 + 1) := Nat.mul_le_mul h1 h2
      have h4 : 14 ^ 8 ≤ 31 ^ 5 * 29792 := by decide
      exact Nat.le_trans h4 h3
    · have hb9 : 9 ≤ b := by omega
      have hab63 : 63 ≤ a * b := by
        have h : 7 * 9 ≤ a * b := Nat.mul_le_mul ha7' hb9
        omega
      have h1 : 63 ^ 5 ≤ (a * b) ^ 5 := nat_pow_le_pow_left hab63 5
      have h2 : (344 : Nat) ≤ a ^ 3 + 1 := by
        have h7 : 7 ^ 3 ≤ a ^ 3 := nat_pow_le_pow_left ha7' 3
        have h343 : (7 : Nat) ^ 3 = 343 := by decide
        omega
      have h3 : 63 ^ 5 * 344 ≤ (a * b) ^ 5 * (a ^ 3 + 1) := Nat.mul_le_mul h1 h2
      have h4 : 14 ^ 8 ≤ 63 ^ 5 * 344 := by decide
      exact Nat.le_trans h4 h3

/-- Coupled lower bound used for the sharp `ε = 1/5` discriminant threshold:
    if `(a,b)` satisfies the forced residues and `a*b ≥ 31`, then
    `(a*b)^6 * (a^3 + 1)^2 ≥ 17^10`.  The minimum is attained at `(a,b) = (3,13)`:
    `39^6 * 28^2 = 2,758,695,108,624 > 2,015,993,900,449 = 17^10`. -/
private theorem coupled_lower_17 {a b : Nat}
    (hres : (a % 8 = 3 ∧ b % 8 = 5) ∨ (a % 8 = 7 ∧ b % 8 = 1))
    (hab : 31 ≤ a * b) : 17 ^ 10 ≤ (a * b) ^ 6 * (a ^ 3 + 1) ^ 2 := by
  rcases hres with ⟨ha3, hb5⟩ | ⟨ha7, hb1⟩
  · have ha3' : 3 ≤ a := by omega
    have hb5' : 5 ≤ b := by omega
    by_cases haeq : a = 3
    · have h3b : 31 ≤ 3 * b := by
        have h' := hab
        rw [haeq] at h'
        exact h'
      have hb13 : 13 ≤ b := by omega
      have hab39 : 39 ≤ a * b := by
        rw [haeq]
        have h : 3 * 13 ≤ 3 * b := Nat.mul_le_mul_left 3 hb13
        omega
      have h1 : 39 ^ 6 ≤ (a * b) ^ 6 := nat_pow_le_pow_left hab39 6
      have h2 : (28 : Nat) ^ 2 ≤ (a ^ 3 + 1) ^ 2 := by
        have h28 : (28 : Nat) ≤ a ^ 3 + 1 := by rw [haeq]; decide
        exact nat_pow_le_pow_left h28 2
      have h3 : 39 ^ 6 * 28 ^ 2 ≤ (a * b) ^ 6 * (a ^ 3 + 1) ^ 2 := Nat.mul_le_mul h1 h2
      have h4 : 17 ^ 10 ≤ 39 ^ 6 * 28 ^ 2 := by decide
      exact Nat.le_trans h4 h3
    · have ha11 : 11 ≤ a := by omega
      have hab55 : 55 ≤ a * b := by
        have h : 11 * 5 ≤ a * b := Nat.mul_le_mul ha11 hb5'
        omega
      have h1 : 55 ^ 6 ≤ (a * b) ^ 6 := nat_pow_le_pow_left hab55 6
      have h2 : (1332 : Nat) ^ 2 ≤ (a ^ 3 + 1) ^ 2 := by
        have h1332 : (1332 : Nat) ≤ a ^ 3 + 1 := by
          have h11 : 11 ^ 3 ≤ a ^ 3 := nat_pow_le_pow_left ha11 3
          have h1331 : (11 : Nat) ^ 3 = 1331 := by decide
          omega
        exact nat_pow_le_pow_left h1332 2
      have h3 : 55 ^ 6 * 1332 ^ 2 ≤ (a * b) ^ 6 * (a ^ 3 + 1) ^ 2 := Nat.mul_le_mul h1 h2
      have h4 : 17 ^ 10 ≤ 55 ^ 6 * 1332 ^ 2 := by decide
      exact Nat.le_trans h4 h3
  · have ha7' : 7 ≤ a := by omega
    by_cases hb1' : b = 1
    · have ha31 : 31 ≤ a := by
        have h' := hab
        rw [hb1', Nat.mul_one] at h'
        exact h'
      have h1 : 31 ^ 6 ≤ (a * b) ^ 6 := nat_pow_le_pow_left hab 6
      have h2 : (29792 : Nat) ^ 2 ≤ (a ^ 3 + 1) ^ 2 := by
        have h29792 : (29792 : Nat) ≤ a ^ 3 + 1 := by
          have h31 : 31 ^ 3 ≤ a ^ 3 := nat_pow_le_pow_left ha31 3
          have h29791 : (31 : Nat) ^ 3 = 29791 := by decide
          omega
        exact nat_pow_le_pow_left h29792 2
      have h3 : 31 ^ 6 * 29792 ^ 2 ≤ (a * b) ^ 6 * (a ^ 3 + 1) ^ 2 := Nat.mul_le_mul h1 h2
      have h4 : 17 ^ 10 ≤ 31 ^ 6 * 29792 ^ 2 := by decide
      exact Nat.le_trans h4 h3
    · have hb9 : 9 ≤ b := by omega
      have hab63 : 63 ≤ a * b := by
        have h : 7 * 9 ≤ a * b := Nat.mul_le_mul ha7' hb9
        omega
      have h1 : 63 ^ 6 ≤ (a * b) ^ 6 := nat_pow_le_pow_left hab63 6
      have h2 : (344 : Nat) ^ 2 ≤ (a ^ 3 + 1) ^ 2 := by
        have h344 : (344 : Nat) ≤ a ^ 3 + 1 := by
          have h7 : 7 ^ 3 ≤ a ^ 3 := nat_pow_le_pow_left ha7' 3
          have h343 : (7 : Nat) ^ 3 = 343 := by decide
          omega
        exact nat_pow_le_pow_left h344 2
      have h3 : 63 ^ 6 * 344 ^ 2 ≤ (a * b) ^ 6 * (a ^ 3 + 1) ^ 2 := Nat.mul_le_mul h1 h2
      have h4 : 17 ^ 10 ≤ 63 ^ 6 * 344 ^ 2 := by decide
      exact Nat.le_trans h4 h3

/-- **Sharp `ε = 1/3` discriminant threshold**: `ExplicitAbcAt 1 3 K` with `K ≤ 9`
    forces `(a*b)^2 < 729` (hence `(a*b)^2 ≤ 900`) for a powerful triple's
    canonical kernels. -/
theorem disc_le_900_of_K_le_9_at_eps_one_third {K x a b s t : Nat} (hK : K ≤ 9)
    (habc : ExplicitAbcAt 1 3 K) (h : TripleKernelData x a b s t) :
    (a * b) ^ 2 ≤ 900 := by
  have hdisc : (a * b) ^ 2 < K ^ 3 := critical_triple_disc_bound habc h
  have hK3 : K ^ 3 ≤ 9 ^ 3 := nat_pow_le_pow_left hK 3
  have h729 : (9 : Nat) ^ 3 = 729 := by decide
  rw [h729] at hK3
  omega

/-- **Sharp `ε = 1/4` discriminant threshold**: `ExplicitAbcAt 1 4 K` with
    `K ≤ 14` forces `a*b ≤ 30`, hence `(a*b)^2 ≤ 900`, for a powerful triple's
    canonical kernels.  (`K = 15` no longer suffices for the bare inequality:
    `14^8 ≤ 39^5 * 28 < 15^8`.) -/
theorem disc_le_900_of_K_le_14_at_eps_one_quarter {K x a b s t : Nat} (hK : K ≤ 14)
    (habc : ExplicitAbcAt 1 4 K) (h : TripleKernelData x a b s t) :
    (a * b) ^ 2 ≤ 900 := by
  have hb := cubePair_triple_bound (p := 1) (q := 4) (K := K)
    (by decide) (by decide) habc h
  have hb14 : (a * b) ^ 5 * (x + 1) < 14 ^ 8 := by
    have hK8 : K ^ 8 ≤ 14 ^ 8 := nat_pow_le_pow_left hK 8
    have h1 : 4 + 1 = 5 := rfl
    have h2 : 4 - 3 * 1 = 1 := rfl
    have h3 : 2 * 4 = 8 := rfl
    rw [h1, h2, h3, Nat.pow_one] at hb
    exact Nat.lt_of_lt_of_le hb hK8
  have hab30 : a * b ≤ 30 := by
    by_cases hle : a * b ≤ 30
    · exact hle
    · exfalso
      have hab : 31 ≤ a * b := by omega
      have hlow : 14 ^ 8 ≤ (a * b) ^ 5 * (a ^ 3 + 1) :=
        coupled_lower_14 h.residue hab
      have hXge : a ^ 3 + 1 ≤ x + 1 := by
        rw [h.eq_a]
        have hs : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s h.pos_s
        have h1 : a ^ 3 * 1 ≤ a ^ 3 * s ^ 2 := Nat.mul_le_mul_left (a ^ 3) hs
        omega
      have hPle : (a * b) ^ 5 * (a ^ 3 + 1) ≤ (a * b) ^ 5 * (x + 1) :=
        Nat.mul_le_mul_left ((a * b) ^ 5) hXge
      omega
  have hsq : (a * b) ^ 2 ≤ 30 ^ 2 := nat_pow_le_pow_left hab30 2
  have h900 : (30 : Nat) ^ 2 = 900 := by decide
  rw [h900] at hsq
  exact hsq

/-- **Sharp `ε = 1/5` discriminant threshold**: `ExplicitAbcAt 1 5 K` with
    `K ≤ 17` forces `a*b ≤ 30`, hence `(a*b)^2 ≤ 900`, for a powerful triple's
    canonical kernels.  (`K = 18` no longer suffices for the bare inequality:
    `17^10 ≤ 39^6 * 28^2 < 18^10`.) -/
theorem disc_le_900_of_K_le_17_at_eps_one_fifth {K x a b s t : Nat} (hK : K ≤ 17)
    (habc : ExplicitAbcAt 1 5 K) (h : TripleKernelData x a b s t) :
    (a * b) ^ 2 ≤ 900 := by
  have hb := cubePair_triple_bound (p := 1) (q := 5) (K := K)
    (by decide) (by decide) habc h
  have hb17 : (a * b) ^ 6 * (x + 1) ^ 2 < 17 ^ 10 := by
    have hK10 : K ^ 10 ≤ 17 ^ 10 := nat_pow_le_pow_left hK 10
    have h1 : 5 + 1 = 6 := rfl
    have h2 : 5 - 3 * 1 = 2 := rfl
    have h3 : 2 * 5 = 10 := rfl
    rw [h1, h2, h3] at hb
    exact Nat.lt_of_lt_of_le hb hK10
  have hab30 : a * b ≤ 30 := by
    by_cases hle : a * b ≤ 30
    · exact hle
    · exfalso
      have hab : 31 ≤ a * b := by omega
      have hlow : 17 ^ 10 ≤ (a * b) ^ 6 * (a ^ 3 + 1) ^ 2 :=
        coupled_lower_17 h.residue hab
      have hXge : a ^ 3 + 1 ≤ x + 1 := by
        rw [h.eq_a]
        have hs : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s h.pos_s
        have h1 : a ^ 3 * 1 ≤ a ^ 3 * s ^ 2 := Nat.mul_le_mul_left (a ^ 3) hs
        omega
      have hX2ge : (a ^ 3 + 1) ^ 2 ≤ (x + 1) ^ 2 := nat_pow_le_pow_left hXge 2
      have hPle : (a * b) ^ 6 * (a ^ 3 + 1) ^ 2 ≤ (a * b) ^ 6 * (x + 1) ^ 2 :=
        Nat.mul_le_mul_left ((a * b) ^ 6) hX2ge
      omega
  have hsq : (a * b) ^ 2 ≤ 30 ^ 2 := nat_pow_le_pow_left hab30 2
  have h900 : (30 : Nat) ^ 2 = 900 := by decide
  rw [h900] at hsq
  exact hsq

/-- Exact numerical sharpness of the coupled `ε = 1/4` threshold:
    `14^8 = 1,475,789,056 ≤ 39^5 * 28 = 2,526,277,572 < 15^8 = 2,562,890,625`. -/
theorem threshold_900_at_eps_one_quarter_sharp :
    14 ^ 8 ≤ 39 ^ 5 * 28 ∧ 39 ^ 5 * 28 < 15 ^ 8 := by decide

/-- Exact numerical sharpness of the coupled `ε = 1/5` threshold:
    `17^10 = 2,015,993,900,449 ≤ 39^6 * 28^2 = 2,758,695,108,624
      < 18^10 = 3,570,467,226,624`. -/
theorem threshold_900_at_eps_one_fifth_sharp :
    17 ^ 10 ≤ 39 ^ 6 * 28 ^ 2 ∧ 39 ^ 6 * 28 ^ 2 < 18 ^ 10 := by decide

#print axioms coupled_lower_14
#print axioms coupled_lower_17
#print axioms disc_le_900_of_K_le_9_at_eps_one_third
#print axioms disc_le_900_of_K_le_14_at_eps_one_quarter
#print axioms disc_le_900_of_K_le_17_at_eps_one_fifth
#print axioms threshold_900_at_eps_one_quarter_sharp
#print axioms threshold_900_at_eps_one_fifth_sharp
#print axioms explicit_endpoint_solution_3_5
#print axioms explicit_endpoint_solution_7_1
#print axioms admissible_3_5
#print axioms cutoff_K8_at_eps_one_quarter
#print axioms cutoff_K5_at_eps_one_fifth
#print axioms cutoff_56pow8_at_eps_one_quarter
#print axioms cutoff_630pow5_at_eps_one_fifth
#print axioms cutoff_1e13_of_K_le_42_at_eps_one_quarter
#print axioms cutoff_1e13_of_K_le_398_at_eps_one_fifth
#print axioms cutoff_1e14_of_K_le_630_at_eps_one_fifth
#print axioms alpoge_interface_agrees

/-! ### Nitaj's counterexample to the small global constants

3^18 · 23 · 2269 + 17^3 · 29 · 31^8 = 2^10 · 5^2 · 7^15.
Source: https://pub.math.leidenuniv.nl/~smitbde/abc/index.php?set=2 (entry 10).
Divisibility by a power gives the needed radical bound without trial division. -/
private theorem nitaj_rad_bound :
    rad (20218313059443 * 121517356341481357 * 121537574654540800) ≤ 167490523410 := by
  let r : Nat := 167490523410
  let x : Nat := 20218313059443 * 121517356341481357 * 121537574654540800
  have hdiv : x ∣ r ^ 32 := by decide
  have hr : 0 < r := by decide
  have h : rad x ∣ rad (r ^ 32) := by
    apply rad_dvd_of_prime_dvd (by decide) (by decide)
    exact fun _ _ hd => Nat.dvd_trans hd hdiv
  have heq (n : Nat) : rad (r ^ (n + n)) = rad (r ^ n) := by
    rw [Nat.pow_add, rad_sq_eq (Nat.pow_pos hr)]
  rw [show 32 = 16 + 16 from rfl, heq 16, heq 8, heq 4, heq 2, heq 1, Nat.pow_one] at h
  exact Nat.le_of_dvd hr (Nat.dvd_trans h (rad_dvd_self hr))

private theorem not_explicitAbcAt_of_nitaj {q K k : Nat} (hk : K ≤ k)
    (hlt : k ^ q * 167490523410 ^ (q + 1) < 121537574654540800 ^ q) :
    ¬ ExplicitAbcAt 1 q K := by
  intro h
  have h0 := h 20218313059443 121517356341481357 121537574654540800
    (by decide) (by decide) (by decide) (by decide)
  exact Nat.not_le_of_lt hlt (Nat.le_trans h0
    (Nat.mul_le_mul (Nat.pow_le_pow_left hk q) (Nat.pow_le_pow_left nitaj_rad_bound (q + 1))))

theorem not_explicitAbcAt_one_third {K : Nat} (hk : K ≤ 131) : ¬ ExplicitAbcAt 1 3 K :=
  not_explicitAbcAt_of_nitaj hk (by decide)

theorem not_explicitAbcAt_one_quarter {K : Nat} (hk : K ≤ 1134) : ¬ ExplicitAbcAt 1 4 K :=
  not_explicitAbcAt_of_nitaj hk (by decide)

theorem not_explicitAbcAt_one_fifth {K : Nat} (hk : K ≤ 4129) : ¬ ExplicitAbcAt 1 5 K :=
  not_explicitAbcAt_of_nitaj hk (by decide)
#print axioms not_explicitAbcAt_one_third
#print axioms not_explicitAbcAt_one_quarter
#print axioms not_explicitAbcAt_one_fifth
end P364ExplicitABCNonexistence
