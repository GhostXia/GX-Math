/-
  P364FromAlpogeMordellAndFields.lean
  -----------------------------------
  Zero-dependency pure Lean 4.36.0 conditional module for Erdős Problem #364
  (Direction J: the MIT-verified number-field `abc` statement
  `AbcInequalityFields.Statement` and the MIT-verified plane-curve Mordell height
  theorem `MordellPlaneCurves.Statement`).

  ============================================================================
  UPSTREAM STATEMENTS AND INDEPENDENT VERIFICATION (read this first)
  ============================================================================

  Published statements (7 December 2026):
    Levent Alpöge, Anonymous, and Claude, `statements_only.tar.gz`
    <https://alpo.ge/statements_only.tar.gz>, sha256
    `8320c39d8c43ba74...` (41 statements; no proofs).

  Proof tarballs received 12 December 2026; verified by Andrew Sutherland (MIT)
  and Claude Code.  Project pages were last updated 13–14 December 2026:
  project-13 2026-12-13 00:49 UTC, project-11 2026-12-13 01:39 UTC, project-10
  2026-12-13 00:28 UTC, project-03 2026-12-13 01:59 UTC, project-08 2026-12-13
  01:47 UTC, project-01 2026-12-13 04:59 UTC, and project-06 2026-12-14 16:28 UTC.
  The verification summary, "Verification of the Alpöge–Anonymous–Claude Lean
  proofs" <https://math.mit.edu/~drew/alpoge-anon-claude/index.html>, was last
  updated 2026-12-14 16:28 UTC and reports 41/41 published statements passing
  every finished check with standard axioms only.  All five targets used or
  cited below are MIT-verified in the listed projects.

  Project pages and exact verified targets used or cited here:
    * project-13, target `AbcInequalityFieldsProved`:
      <https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html>
      `w490576.w765667 : AbcInequalityFields.Statement` (89-line statement file;
      every check passes).  This is upstream statement #1 of 41.  Exact
      statement-file URL:
      <https://math.mit.edu/~drew/alpoge-anon-claude/project-13/logs/AbcInequalityFields.lean>.
    * project-11, target `MordellPlaneCurvesProved`:
      <https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html>
      `w363960.w765667 : MordellPlaneCurves.Statement` (72-line statement file;
      every check passes).  This is upstream statement #26 of 41.  Exact
      statement-file URL:
      <https://math.mit.edu/~drew/alpoge-anon-claude/project-11/logs/MordellPlaneCurves.lean>.
    * project-11, target `AbcInequalityRationalsProved` (for the FC-bridge status):
      `w072955.w765667 : AbcInequalityRationals.Statement` (#2 of 41).
    * project-10, target `SzpiroConjectureSharpProvedQ`:
      <https://math.mit.edu/~drew/alpoge-anon-claude/project-10/index.html>
      `w345333.w765667 : SzpiroConjectureSharp.OverRationals` ; and project-01
      <https://math.mit.edu/~drew/alpoge-anon-claude/project-01/index.html>,
      `SzpiroConjectureSharpProvedF`, `w791800.w765667 :
      SzpiroConjectureSharp.OverField` (#34 of 41).  Cited for context only.
    * project-03, target `EffectiveMordellSharpProvedA`:
      <https://math.mit.edu/~drew/alpoge-anon-claude/project-03/index.html>
      `w281325.w765667 : EffectiveMordellSharp.Special` (#14 of 41); the
      `AllDegrees` conjunct is verified in project-06
      <https://math.mit.edu/~drew/alpoge-anon-claude/project-06/index.html>
      as `EffectiveMordellSharpProvedB`, `w638209.w765667 :
      EffectiveMordellSharp.AllDegrees`.  Cited for the scope boundary in
      Section 9.  Note: its constants are `2 * 10^8` and `4 * 10^15` (NOT the
      `2 * 10^9` / `4 * 10^16` of `MordellPlaneCurves`).
    * project-03, target `UniformMordellCountSharpProvedC`:
      `w767795.w765667 : UniformMordellCountSharp.Count`; project-08,
      `UniformMordellCountSharpProvedM`:
      <https://math.mit.edu/~drew/alpoge-anon-claude/project-08/index.html>
      `w138221.w765667 : UniformMordellCountSharp.Model` (#38 of 41).  Cited for
      context only (it uses Ackermann bounds, not the constants here).

  Formal Conjectures bridge status (bridges page last updated 2026-12-14 12:52 UTC,
  <https://math.mit.edu/~drew/alpoge-anon-claude/bridges/index.html>):
    * `bridges/ABCBridge.lean`
      <https://math.mit.edu/~drew/alpoge-anon-claude/bridges/ABCBridge.lean>
      proves ONLY `AbcInequalityRationals.Statement -> FC abc`,
      `FC abc.variants.lt_constant_mul`, and `FC abc.variants.quality`.
      Among the 41 published statements this covers only #2
      (`AbcInequalityRationals`).
    * `bridges/ERHBridge.lean`
      <https://math.mit.edu/~drew/alpoge-anon-claude/bridges/ERHBridge.lean>
      bridges only #20 among the 41 published statements
      (`ExtendedRiemannHypothesis.Statement -> FC ERH` for `K : Type`); the file
      ALSO contains bridges from other formalizations (the OpenAI ERH
      challenge statement, the CM/totally-real forms, and `FC.Green93`), as the
      MIT bridges page notes, but those are not among the 41 published
      statements.
    * Hence among the 41 published statements, exactly #2
      (`AbcInequalityRationals`) and #20 (`ExtendedRiemannHypothesis`) are
      bridged to Formal Conjectures.  The five targets used/cited here —
      `AbcInequalityFields` (#1), `EffectiveMordellSharp` (#14),
      `MordellPlaneCurves` (#26), `SzpiroConjectureSharp` (#34), and
      `UniformMordellCountSharp` (#38) — have NO Formal Conjectures bridge.
      In particular, neither `AbcInequalityFields.Statement` nor
      `MordellPlaneCurves.Statement` is FC-bridged; this module does not claim
      such a bridge.

  ============================================================================
  EXACT STATEMENT BOUNDARIES MIRRORED HERE
  ============================================================================

  `AbcInequalityFields.Statement` is the conjunction
      `SharpInequalityAllDegrees ∧ SharpInequalityFixedDegree ∧
       Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree`,
  where:
    * `SharpInequalityAt d ε C` says: for every number field `F` of degree
      `finrank ℚ F = d` and every `x ∈ F`, `x ≠ 0`, `x ≠ 1`,
        `absoluteLogHeight x ≤ (1 + ε) * (logarithmicRadical x +
          log |disc F| / d) + C`.
    * `SharpInequalityAllDegrees := ∀ d n, SharpInequalityAt d (1/(n+1))
        (2 ^ 2 ^ 2 ^ ((d+3).factorial ^ (80*(d+1)) * (n+2)^(d+1)) : ℕ)`.
    * `SharpInequalityFixedDegree := ∀ d n, SharpInequalityAt d (1/(n+1))
        (2 ^ 2 ^ ((d+3).factorial ^ 160 * (n+2)^2) : ℕ)`.
    * `BoundedDegree.InequalityFixedDegree` has `ε = 1/(t+1)`, multiplier
      `tower 2 (2^16 * (t+2))`, and the term
      `(1 + log (finrank ℚ F)) ^ (2 ^ (2^13 * (t+2)))`.
  This module mirrors all these constants exactly in Section 5.  Its positive
  theorems use ONLY the `SharpInequalityAllDegrees` conjunct, at `d = 2` and
  `ε = 1/(n+1)`; the FixedDegree and BoundedDegree constants are mirrored for
  citation and comparison and are NOT used to derive any theorem here.
  `SharpInequalityAllDegrees` at `d = 2` gives
  `C_{2,n} = 2 ^ 2 ^ 2 ^ (120^240 * (n+2)^3)` (since `(2+3)! = 120` and
  `80*(2+1) = 240`).  It is not the sharpest `d = 2` Fields constant
  (`SharpInequalityFixedDegree` gives a smaller one); we do not claim it is
  sharpest.

  Degree-2 Pell specialization (documented mathematics, not kernel-checked):
  take `E = ℚ(√d)` with `d` nonsquare, `η = y + z√d` a unit because
  `y² = d z² + 1`, and `T = T_k(y)`.  With `x = 2T / η^k = 1 + η^{-2k}` one has
  `absoluteLogHeight x = log(2T)`, `logarithmicRadical x ≤ log rad(2T)`, and
  `|disc E| ≤ 4d`.  `SharpInequalityAt 2 (1/(n+1)) C_{2,n}` therefore gives
      `log(2T) ≤ ((n+2)/(n+1)) * (log rad(2T) + (1/2) log(4d)) + C_{2,n}`.
  Multiplying by `2(n+1)` and exponentiating:
      `(2T)^(2(n+1)) ≤ e^(2(n+1) C_{2,n}) * (rad(2T)^2 * (4d))^(n+2)`.
  Since `e < 4`, `e^(2(n+1)C_{2,n}) < (2^(2(n+1)C_{2,n}))²`, so
  `C = mitFieldsPellConstant n = 2^(2(n+1)C_{2,n})` yields
  `MITFieldsSharpHigherABCPell n C`.  The same argument applies with `x = η^k/(2T)`.

  `MordellPlaneCurves.Statement` is exactly
      `ExplicitBounds.CurveHeights.mordell_height_max_le`,
  which for a number field `K` of degree `d = finrank ℚ K`, a polynomial
  `G ∈ K[X,Y]` of total degree `≤ δ` with `HasLargeHeight (map i G)` (i.e. over
  `AlgebraicClosure ℚ` it is irreducible and has a smooth projective model of
  genus `≥ 2`), coefficients of absolute logarithmic height `≤ η`, and a root
  `(x,y) ∈ K²`, states
      `max (absoluteLogHeight x) (absoluteLogHeight y) ≤
         (15 * δ * d)^(2 * 10^9 * d) * (1 + η + log |disc K|)
         + (15 * δ * d)^(4 * 10^16 * d)`.
  The constants `2 * 10^9` and `4 * 10^16` are exact for this statement (do not
  confuse them with `EffectiveMordellSharp`'s `2 * 10^8` and `4 * 10^15`).
  Our pure-arithmetic interface specializes to `K = ℚ` (`d = 1`, `disc = 1`,
  `absoluteLogHeight = log H` for the multiplicative height `H`, and
  `η ≤ log B` for integer coefficient bound `B ≥ 1`), obtaining
      `H ≤ (9 * B)^((15 * δ)^(4 * 10^16))`
  (Section 6; the elementary `e < 3` absorption is documented there and is not
  formalized in this zero-import file).

  ============================================================================
  WHAT THIS MODULE PROVES (ALL CONDITIONAL ON THE STATED INTERFACES)
  ============================================================================

  1. `MITFieldsSharpHigherABCPell n C` is a pure-`Nat` interface for the
     degree-2 specialization of `SharpInequalityAllDegrees` with `ε = 1/(n+1)`
     and the Pell witness `y^2 = d * z^2 + 1`.  It includes the exact derived
     constant `mitFieldsPellConstant n = 2^(2*(n+1)*mitFieldsSharpConstant 2 n)`.
     From it, with NO OpenAI/math hypothesis, we prove the Direction B-style
     Chebyshev-Pell bounds:
       `mitFields_chebT_general_bound` : `y^(k*n - 2*(n+2)) ≤ C^2 * 16^(n+2)`;
       `mitFields_chebT_ge3_explicit_bound` (n = 6, ε = 1/7):
         `y^(6*k - 16) ≤ C^2 * 16^8`;
       simultaneous base/discriminant/Chebyshev-index bounds, and the
       Erdős #364 corollary for triples centered at `chebT y k`.
  2. `MITMordellRationalHeight` is the pure-arithmetic `K = ℚ` height interface
     calibrated to `mordell_height_max_le`.  From it we prove explicit
     rational/integral height bounds and explicit *finite-list* finiteness
     statements.  We instantiate to:
       (a) `W_n(y) = u^2` for odd `n ≥ 7` (degree `n - 1`, `B = 4^n`; genus
           `(n-3)/2 ≥ 2`);
       (b) `W_n(y) = v^3` for odd `n ≥ 5` (degree `n - 1`, `B = 4^n`; genus
           `≥ 3`);
     where `W_n = T_n(y)/y` is the odd Chebyshev quotient.  The coefficient bound
     `|coeff| ≤ 4^n` is proved from the recurrence as `wcoef_bound`.
  3. A numerical comparison shows `mordellHeightBound δ B < tower 3 126` for
     `δ ≤ 6`, `B ≤ 4^7` (in particular for `W_7(y)=u^2` and `W_5(y)=v^3`).
     This compares a *coordinate height* bound with the *triple-center* cutoff of
     Direction I; they bound different objects.
  4. The open `(1,17)` and `(1,23)` residual cubic Thue curves
     `A_17/B_17/A_23/B_23 = 1` and endpoint cubics
     `t^2 - 2 = 17^2 a^3`, `t^2 - 2 = 23^2 a^3` are identified exactly; for the
     four Thue cubics their nonzero binary-cubic discriminants are proved, and
     the endpoint equations are identified with the Weierstrass cubics
     `Y^2 = X^3 + 2*17^4`, `Y^2 = X^3 + 2*23^4`.  They are smooth plane
     cubics / genus-1 elliptic curves; `HasLargeHeight` requires `2 ≤ g`, so
     `mordell_height_max_le` DOES NOT APPLY to them.  No height bound, finiteness
     or closure is claimed for these branches; Section 9 records the scope
     boundary.  (`EffectiveMordellSharp.Special` also does not cover them:
     `SuperellipticCondition 2 3` fails and `SmoothPlane` requires degree ≥ 4.)

  ============================================================================
  HONESTY, ZERO-DEPENDENCY AND ISOLATION NOTICE
  ============================================================================

  * This file lives in `erdos-364/if/` and is CONDITIONAL on the MIT-verified
    upstream statements.  It does not prove those statements, does not import
    Mathlib or the 14.5M-line proof tarballs, and does not claim an unconditional
    proof of Erdős Problem #364.
  * Zero imports; no Mathlib, no `Real`, no `sorry`, no `admit`, no `axiom`,
    no `native_decide`.  The theorems use only Lean's standard axioms
    `[propext, Classical.choice, Quot.sound]` (see `#print axioms` at the end).
  * `MITMordellRationalHeight` is a `structure` whose fields are explicit
    parameters: `IsPlanePoly : MordellCurve → Prop` (the plane-polynomial,
    degree and coefficient data), `HasLargeHeight : (Rat → Rat → Rat) → Prop` (the MIT
    irreducibility + genus `≥ 2` hypothesis), and `height_bound` (the
    `K = ℚ` height bound).  There are no `opaque`, `axiom` or global
    uninterpreted predicate constants.  The concrete `W_2`/`W_3` height theorems
    are NOT standalone bounds: they assume an interface instance `hM` and
    `hC : HasMordellPlaneData hM (W2Curve n)`/`(W3Curve n)`, i.e. both a chosen
    `hM.IsPlanePoly` (polynomial/degree/coefficient hypothesis) and a chosen
    `hM.HasLargeHeight` (genus/irreducibility hypothesis).  For `W_n`, the
    coefficient inequality is proved separately as
    `WcoeffBound_spec`/`wcoef_bound`; the degree and polynomial identification,
    and the genus/irreducibility computations, are recorded mathematically in
    comments and are not kernel-checked here.
  * `MITFieldsSharpHigherABCPell` includes the Pell witness `y^2 = d z^2 + 1`
    and the nonsquare condition on `d`; without the witness the inequality would
    be false (e.g. `k = 1`, `y = 2^m`, `d = 2`).  The interface is the arithmetic
    specialization, not a formal derivation from `SharpInequalityAllDegrees`; the
    analytic-to-`Nat` step and the `e < 4` absorption into
    `mitFieldsPellConstant` are documented in the header comments, not formalized.
  * The `(1,17)` and `(1,23)` branches remain OPEN.  See Section 9.

  Compile (Lean 4.36.0, zero imports; expected exit code 0, zero warnings):
    & "E:\GDBH\lean-4.36.0-windows\bin\lean.exe" `
        erdos-364\if\P364FromAlpogeMordellAndFields.lean

  The `#print axioms` audit at the end reports only
  `[propext, Classical.choice, Quot.sound]` (or no axioms for the pure `decide`
  discriminant facts).  The MIT hypotheses enter only as explicit fields /
  hypotheses of `MITMordellRationalHeight` and `HasMordellPlaneData`; they are
  not proved geometric facts and are not axioms on which the theorems depend.
-/

namespace P364FromAlpogeMordellAndFields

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

/-! ### 3. Radical Theorems (`rad_pos`, `rad_le_self`, `rad_mul_le`, `rad_sq_le_of_powerful`) -/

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

theorem rad_le_self {n : Nat} (hn : 0 < n) : rad n ≤ n :=
  Nat.le_of_dvd hn (rad_dvd_self hn)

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

/-! ### 4. Pure-`Nat` Chebyshev-Pell Polynomials `chebT y k` -/

/-- Pure-`Nat` Chebyshev polynomial of the first kind `T_k(y)` evaluated at `y`:
    `T_0(y) = 1`, `T_1(y) = y`, `T_{k+2}(y) = 2 * y * T_{k+1}(y) - T_k(y)`. -/
def chebT (y : Nat) : Nat → Nat
  | 0 => 1
  | 1 => y
  | k + 2 => 2 * y * chebT y (k + 1) - chebT y k

/-- Multiplicative step bound: for `y ≥ 1`, `y * T_k(y) ≤ T_{k+1}(y)`. -/
theorem chebT_step_ge {y : Nat} (hy : 1 ≤ y) : ∀ k : Nat, y * chebT y k ≤ chebT y (k + 1)
  | 0 => by simp [chebT]
  | k + 1 => by
    have ih : y * chebT y k ≤ chebT y (k + 1) := chebT_step_ge hy k
    have h1 : chebT y k ≤ y * chebT y k := by
      simpa using Nat.mul_le_mul_right (chebT y k) hy
    have h2 : chebT y (k + 1) ≤ y * chebT y (k + 1) := by
      simpa using Nat.mul_le_mul_right (chebT y (k + 1)) hy
    have htk_le : chebT y k ≤ y * chebT y (k + 1) :=
      Nat.le_trans (Nat.le_trans h1 ih) h2
    have hsum : y * chebT y (k + 1) + chebT y k ≤ 2 * y * chebT y (k + 1) := by
      have htwo : 2 * y * chebT y (k + 1) = y * chebT y (k + 1) + y * chebT y (k + 1) := by
        grind
      omega
    exact Nat.le_sub_of_add_le hsum

/-- Exponential lower bound: for `y ≥ 1`, `y ^ k ≤ T_k(y)`. -/
theorem chebT_ge_pow {y : Nat} (hy : 1 ≤ y) : ∀ k : Nat, y ^ k ≤ chebT y k
  | 0 => by simp [chebT]
  | k + 1 => by
    have ih := chebT_ge_pow hy k
    have hstep := chebT_step_ge hy k
    have hmul : y ^ (k + 1) ≤ y * chebT y k := by
      calc y ^ (k + 1) = y ^ k * y := rfl
        _ = y * y ^ k := Nat.mul_comm _ _
        _ ≤ y * chebT y k := Nat.mul_le_mul_left y ih
    exact Nat.le_trans hmul hstep

/-- Positivity: for `y ≥ 1`, `0 < T_k(y)`. -/
theorem chebT_pos {y : Nat} (hy : 1 ≤ y) (k : Nat) : 0 < chebT y k := by
  have h1 : 1 ≤ y ^ k := Nat.one_le_pow k y hy
  have h2 : y ^ k ≤ chebT y k := chebT_ge_pow hy k
  omega

/-- Strict monotonicity: for `y ≥ 2`, `T_k(y) < T_{k+1}(y)`. -/
theorem chebT_strict_mono {y : Nat} (hy : 2 ≤ y) (k : Nat) : chebT y k < chebT y (k + 1) := by
  have hpos : 0 < chebT y k := chebT_pos (by omega) k
  have hstep : y * chebT y k ≤ chebT y (k + 1) := chebT_step_ge (by omega) k
  have h2 : 2 * chebT y k ≤ y * chebT y k := Nat.mul_le_mul_right (chebT y k) hy
  omega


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

/-- Core radical-discriminant bound for a powerful Chebyshev-Pell middle term:
    if `IsPowerful T` and `d ≤ y * y`, then `rad(2 * T)^2 * (4 * d) ≤ 16 * y^2 * T`. -/
theorem powerful_rad_mul_disc_le {T y d : Nat} (hpow : IsPowerful T) (hdy : d ≤ y * y) :
    rad (2 * T) ^ 2 * (4 * d) ≤ 16 * y ^ 2 * T := by
  have hT_pos : 0 < T := hpow.1
  have hrad_mul : rad (2 * T) ≤ rad 2 * rad T := rad_mul_le (by decide) hT_pos
  have hrad2 : rad 2 ≤ 2 := rad_le_self (by decide)
  have hrad_le : rad (2 * T) ≤ 2 * rad T :=
    Nat.le_trans hrad_mul (Nat.mul_le_mul_right (rad T) hrad2)
  have hrad_sq : rad (2 * T) ^ 2 ≤ 4 * T := by
    have h1 : rad (2 * T) ^ 2 ≤ (2 * rad T) ^ 2 := nat_pow_le_pow_left hrad_le 2
    have h2 : (2 * rad T) ^ 2 = 4 * (rad T * rad T) := by simp [Nat.pow_succ]; grind
    have h3 : 4 * (rad T * rad T) ≤ 4 * T := Nat.mul_le_mul_left 4 (rad_sq_le_of_powerful hpow)
    omega
  have hd_le : 4 * d ≤ 4 * y ^ 2 := by
    have hy2 : y * y = y ^ 2 := by simp [Nat.pow_succ]
    omega
  have hprod : rad (2 * T) ^ 2 * (4 * d) ≤ (4 * T) * (4 * y ^ 2) :=
    Nat.mul_le_mul hrad_sq hd_le
  have hrew : (4 * T) * (4 * y ^ 2) = 16 * y ^ 2 * T := by grind
  omega

/-! ### 5. Exact MIT `AbcInequalityFields` Constants (d = 2 specialization) -/

/-- Exact copy of `AbcInequalityFields.AbcStatement.tower`. -/
def tower : Nat → Nat → Nat
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

/-- `factorial n = n!`; Lean core has no `Nat.factorial`, so we supply it. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- Exact constant of `AbcInequalityFields.AbcStatement.SharpInequalityAllDegrees`:
    `2 ^ 2 ^ 2 ^ ((d + 3)! ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))`. -/
def mitFieldsSharpConstant (d n : Nat) : Nat :=
  2 ^ (2 ^ (2 ^ (factorial (d + 3) ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))))

/-- Exact constant of `AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree`:
    `2 ^ 2 ^ ((d + 3)! ^ 160 * (n + 2) ^ 2)`. Mirrored for citation only;
    the results below use the `SharpInequalityAllDegrees` conjunct. -/
def mitFieldsFixedDegreeConstant (d n : Nat) : Nat :=
  2 ^ (2 ^ (factorial (d + 3) ^ 160 * (n + 2) ^ 2))

/-- Exact multiplier `tower 2 (2 ^ 16 * (t + 2))` in
    `AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree`.
    Mirrored for citation only; not used by the theorems below. -/
def mitFieldsBoundedDegreeConstant (t : Nat) : Nat :=
  tower 2 (2 ^ 16 * (t + 2))

/-- Exact discriminant exponent `2 ^ (2 ^ 13 * (t + 2))` in
    `InequalityFixedDegree`'s term `(1 + log (finrank ℚ F)) ^ (2 ^ (2 ^ 13 * (t + 2)))`.
    Mirrored for citation only; not used below. -/
def mitFieldsBoundedDegreeDiscExponent (t : Nat) : Nat :=
  2 ^ (2 ^ 13 * (t + 2))

theorem factorial_five : factorial 5 = 120 := by decide

/-- Exact derived constant for the degree-2 Pell specialization:
    `C = 2 ^ (2 * (n + 1) * mitFieldsSharpConstant 2 n)`.
    The factor `2` in the exponent is the elementary conversion from `e < 4`
    (see the header derivation); it is not part of the MIT statement. -/
def mitFieldsPellConstant (n : Nat) : Nat :=
  2 ^ (2 * (n + 1) * mitFieldsSharpConstant 2 n)

/-- `d` is not a perfect square (`d = 1` is excluded as well). -/
def IsNonsquare (d : Nat) : Prop := ∀ z : Nat, z * z ≠ d

/-- Pure-`Nat` interface for the `SharpInequalityAllDegrees` conjunct of
    `AbcInequalityFields.Statement` at degree `d = 2` and `ε = 1 / (n + 1)`.

    `q = n + 1`, `p = 1`; `d` is the nonsquare radicand of the quadratic field
    `ℚ(√d)` and `y^2 = d * z^2 + 1` is the Pell witness making `η = y + z√d`
    a unit.  The constant `C` is the pure-`Nat` exponential constant, not the
    MIT additive constant `C_{2,n}`; with `C = mitFieldsPellConstant n` the
    interface is the arithmetic specialization derived in the header. -/
def MITFieldsSharpHigherABCPell (n C : Nat) : Prop :=
  ∀ (y d k z : Nat), 2 ≤ y → 1 ≤ d → IsNonsquare d → 1 ≤ k →
    y * y = d * (z * z) + 1 →
      (2 * chebT y k) ^ (2 * (n + 1)) ≤
        C ^ 2 * (rad (2 * chebT y k) ^ 2 * (4 * d)) ^ (n + 2)

/-- The interface instantiated at the exact derived constant. -/
def MITFieldsSharpHigherABCPellExact (n : Nat) : Prop :=
  MITFieldsSharpHigherABCPell n (mitFieldsPellConstant n)

/-- `d ≤ y^2` from the Pell witness `y^2 = d * z^2 + 1` (`y ≥ 2`, `d ≥ 1`). -/
theorem d_le_y_sq_of_pell {y d z : Nat} (hy : 2 ≤ y)
    (hz : y * y = d * (z * z) + 1) : d ≤ y * y := by
  have hzpos : 1 ≤ z := by
    by_cases h : z = 0
    · subst h
      have : 2 * 2 ≤ y * y := Nat.mul_le_mul hy hy
      omega
    · omega
  have hzsq : 1 ≤ z * z := Nat.mul_le_mul hzpos hzpos
  have hdle : d ≤ d * (z * z) := by
    simpa using Nat.mul_le_mul_left d hzsq
  have hle : d * (z * z) ≤ y * y := by
    have h : d * (z * z) ≤ d * (z * z) + 1 := Nat.le_add_right _ 1
    rwa [← hz] at h
  exact Nat.le_trans hdle hle

/-- **MIT Fields bridge, general form**:
    under `MITFieldsSharpHigherABCPell n C` and the Pell witness, every powerful
    Chebyshev-Pell middle term `chebT y k` with `2 * (n + 2) < k * n` satisfies
    `y ^ (k * n - 2 * (n + 2)) ≤ C ^ 2 * 16 ^ (n + 2)`.
    This is the exact analogue of `powerful_chebT_general_bound` in Direction B,
    with the exponent `q = n + 1`, `p = 1` and no OpenAI hypothesis. -/
theorem mitFields_chebT_general_bound {n C y d k z : Nat}
    (hk_exp : 2 * (n + 2) < k * n)
    (habc : MITFieldsSharpHigherABCPell n C)
    (hy : 2 ≤ y) (hd1 : 1 ≤ d) (hns : IsNonsquare d)
    (hz : y * y = d * (z * z) + 1)
    (hpow : IsPowerful (chebT y k)) :
    y ^ (k * n - 2 * (n + 2)) ≤ C ^ 2 * 16 ^ (n + 2) := by
  have hk1 : 1 ≤ k := by
    by_cases hk0 : k = 0
    · subst hk0
      simp at hk_exp
    · omega
  have hdy : d ≤ y * y := d_le_y_sq_of_pell hy hz
  let T := chebT y k
  have hT_pos : 0 < T := hpow.1
  have habc_app : (2 * T) ^ (2 * (n + 1)) ≤
      C ^ 2 * (rad (2 * T) ^ 2 * (4 * d)) ^ (n + 2) :=
    habc y d k z hy hd1 hns hk1 hz
  have hT_le_2T : T ^ (2 * (n + 1)) ≤ (2 * T) ^ (2 * (n + 1)) :=
    nat_pow_le_pow_left (by omega) (2 * (n + 1))
  have hrad_bound : rad (2 * T) ^ 2 * (4 * d) ≤ 16 * y ^ 2 * T :=
    powerful_rad_mul_disc_le hpow hdy
  have hpow_bound : (rad (2 * T) ^ 2 * (4 * d)) ^ (n + 2) ≤
      (16 * y ^ 2 * T) ^ (n + 2) :=
    nat_pow_le_pow_left hrad_bound (n + 2)
  have h1 : T ^ (2 * (n + 1)) ≤ C ^ 2 * (16 * y ^ 2 * T) ^ (n + 2) :=
    Nat.le_trans hT_le_2T (Nat.le_trans habc_app
      (Nat.mul_le_mul_left (C ^ 2) hpow_bound))
  have hR_expand : C ^ 2 * (16 * y ^ 2 * T) ^ (n + 2) =
      (C ^ 2 * 16 ^ (n + 2) * y ^ (2 * (n + 2))) * T ^ (n + 2) := by
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
    grind
  have hL_split : T ^ (2 * (n + 1)) = T ^ n * T ^ (n + 2) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hL_split, hR_expand] at h1
  have hT_pow_pos : 0 < T ^ (n + 2) := by
    have h1' : 1 ≤ T ^ (n + 2) := Nat.one_le_pow (n + 2) T hT_pos
    omega
  have hT_bound : T ^ n ≤ C ^ 2 * 16 ^ (n + 2) * y ^ (2 * (n + 2)) :=
    Nat.le_of_mul_le_mul_right h1 hT_pow_pos
  have hyk_le_T : y ^ k ≤ T := chebT_ge_pow (by omega) k
  have hy_pow_le : y ^ (k * n) ≤ T ^ n := by
    rw [Nat.pow_mul]
    exact nat_pow_le_pow_left hyk_le_T n
  have h2 : y ^ (k * n) ≤ (C ^ 2 * 16 ^ (n + 2)) * y ^ (2 * (n + 2)) :=
    Nat.le_trans hy_pow_le hT_bound
  have hyL_split : y ^ (k * n) =
      y ^ (k * n - 2 * (n + 2)) * y ^ (2 * (n + 2)) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hyL_split] at h2
  have hy_pow_pos : 0 < y ^ (2 * (n + 2)) := by
    have h1' : 1 ≤ y ^ (2 * (n + 2)) := Nat.one_le_pow (2 * (n + 2)) y (by omega)
    omega
  exact Nat.le_of_mul_le_mul_right h2 hy_pow_pos

/-- **MIT Fields bridge, explicit `n = 6` (`ε = 1/7`) bound**:
    under `MITFieldsSharpHigherABCPell 6 C`, every powerful Chebyshev-Pell middle
    term `chebT y k` with `k ≥ 3` satisfies
    `y ^ (6 * k - 16) ≤ C ^ 2 * 16 ^ 8`. -/
theorem mitFields_chebT_ge3_explicit_bound {C y d k z : Nat}
    (habc : MITFieldsSharpHigherABCPell 6 C)
    (hy : 2 ≤ y) (hd1 : 1 ≤ d) (hns : IsNonsquare d) (hk : 3 ≤ k)
    (hz : y * y = d * (z * z) + 1)
    (hpow : IsPowerful (chebT y k)) :
    y ^ (6 * k - 16) ≤ C ^ 2 * 16 ^ 8 := by
  have hk_exp : 2 * (6 + 2) < k * 6 := by omega
  have h := mitFields_chebT_general_bound (n := 6) (C := C) hk_exp
    habc hy hd1 hns hz hpow
  have hexp : k * 6 - 2 * (6 + 2) = 6 * k - 16 := by omega
  rw [hexp] at h
  exact h

/-- **MIT Fields bridge, base/discriminant/index bounds for `n = 6`**:
    under `MITFieldsSharpHigherABCPell 6 C`, every powerful Chebyshev-Pell middle
    term `chebT y k` with `k ≥ 3` satisfies simultaneously
    `y ≤ C * 65536`, `d ≤ (C * 65536)^2`, and `2 ^ (6 * k - 16) ≤ C ^ 2 * 16 ^ 8`. -/
theorem mitFields_chebT_ge3_base_and_index_bounds {C y d k z : Nat}
    (habc : MITFieldsSharpHigherABCPell 6 C)
    (hy : 2 ≤ y) (hd1 : 1 ≤ d) (hns : IsNonsquare d) (hk : 3 ≤ k)
    (hz : y * y = d * (z * z) + 1)
    (hpow : IsPowerful (chebT y k)) :
    y ≤ C * 65536 ∧ d ≤ (C * 65536) ^ 2 ∧ 2 ^ (6 * k - 16) ≤ C ^ 2 * 16 ^ 8 := by
  have hmain : y ^ (6 * k - 16) ≤ C ^ 2 * 16 ^ 8 :=
    mitFields_chebT_ge3_explicit_bound habc hy hd1 hns hk hz hpow
  have h16_8 : C ^ 2 * 16 ^ 8 = (C * 65536) ^ 2 := by
    have hnum : 16 ^ 8 = 65536 ^ 2 := by decide
    rw [hnum, ← Nat.mul_pow]
  have hy2_le : y ^ 2 ≤ y ^ (6 * k - 16) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hy2_bound : y ^ 2 ≤ (C * 65536) ^ 2 := by
    rw [← h16_8]
    exact Nat.le_trans hy2_le hmain
  have hy_bound : y ≤ C * 65536 := by
    by_cases hle : y ≤ C * 65536
    · exact hle
    · exfalso
      have hlt : C * 65536 < y := by omega
      have hsq_lt : (C * 65536) ^ 2 < y ^ 2 := nat_pow_lt_pow_left hlt 2 (by decide)
      omega
  have hdy : d ≤ y * y := d_le_y_sq_of_pell hy hz
  have hd_bound : d ≤ (C * 65536) ^ 2 := by
    have hy2_eq : y * y = y ^ 2 := by simp [Nat.pow_succ]
    omega
  have hk_bound : 2 ^ (6 * k - 16) ≤ C ^ 2 * 16 ^ 8 :=
    Nat.le_trans (nat_pow_le_pow_left hy (6 * k - 16)) hmain
  exact ⟨hy_bound, hd_bound, hk_bound⟩

/-- Exact-constant specialization: the explicit `n = 6` bound with
    `C = mitFieldsPellConstant 6`, the constant derived from the MIT
    `SharpInequalityAllDegrees` conjunct at degree 2. -/
theorem mitFields_chebT_ge3_exact_constant_bound {y d k z : Nat}
    (habc : MITFieldsSharpHigherABCPellExact 6)
    (hy : 2 ≤ y) (hd1 : 1 ≤ d) (hns : IsNonsquare d) (hk : 3 ≤ k)
    (hz : y * y = d * (z * z) + 1)
    (hpow : IsPowerful (chebT y k)) :
    y ^ (6 * k - 16) ≤ (mitFieldsPellConstant 6) ^ 2 * 16 ^ 8 :=
  mitFields_chebT_ge3_explicit_bound habc hy hd1 hns hk hz hpow

/-- **Erdős #364 corollary for Chebyshev-Pell triples**: under the MIT Fields
    interface `MITFieldsSharpHigherABCPell 6 C`, any consecutive powerful triple
    `(x, x+1, x+2)` whose middle term is a Chebyshev-Pell value `x + 1 = chebT y k`
    with `k ≥ 3` lies in the finite region `y ≤ C * 65536`,
    `d ≤ (C * 65536)^2`, and `2 ^ (6 * k - 16) ≤ C ^ 2 * 16 ^ 8`. -/
theorem p364_triple_chebT_ge3_bounded {C x y d k z : Nat}
    (habc : MITFieldsSharpHigherABCPell 6 C)
    (hy : 2 ≤ y) (hd1 : 1 ≤ d) (hns : IsNonsquare d) (hk : 3 ≤ k)
    (hz : y * y = d * (z * z) + 1)
    (hx : x + 1 = chebT y k) (ht : IsPowerfulTriple x) :
    y ≤ C * 65536 ∧ d ≤ (C * 65536) ^ 2 ∧ 2 ^ (6 * k - 16) ≤ C ^ 2 * 16 ^ 8 := by
  have hpow : IsPowerful (chebT y k) := by
    rw [← hx]
    exact ht.2.1
  exact mitFields_chebT_ge3_base_and_index_bounds habc hy hd1 hns hk hz hpow
/-! ### 6. `MordellPlaneCurves` Constants and Pure-Arithmetic Height Interface -/

/-- The exponent `4 * 10^16` from
    `MordellPlaneCurves.ExplicitBounds.CurveHeights.mordell_height_max_le`. -/
def mordellExponent : Nat := 4 * 10 ^ 16

/-- Parameterized version used to keep the large exponent symbolic in the
    numerical comparison with `tower 3 126`. -/
def mordellHeightBoundE (E δ B : Nat) : Nat :=
  (9 * B) ^ ((15 * δ) ^ E)

/-- Pure-`Nat` form of the exponential of the `K = ℚ` specialization of
    `mordell_height_max_le` for a degree-`δ` plane curve with integer coefficients
    bounded in absolute value by `B`:
    `(9 * B) ^ ((15 * δ) ^ (4 * 10^16))`.

    Derivation (documented, not formalized here): with `K = ℚ`, `finrank = 1`,
    `disc = 1`, `η ≤ log B`, and `δ ≥ 1`, the MIT bound reads
    `max h ≤ A * (1 + log B) + A'` with `A = (15δ)^(2*10^9)`, `A' = (15δ)^(4*10^16)`.
    Since `A ≤ A'` and `e < 3`, exponentiating gives
    `e^(A(1+log B)+A') ≤ (e² B)^(A') < (9 B)^(A')`. -/
def mordellHeightBound (δ B : Nat) : Nat :=
  mordellHeightBoundE mordellExponent δ B

/-- Absolute-multiplicative height of a rational number `r`, as a natural number:
    `max |r.num| r.den`. This is `exp(absoluteLogHeight r)` at `K = ℚ`. -/
def ratHeight (r : Rat) : Nat := max r.num.natAbs r.den

/-- `ratHeight` dominates the numerator absolute value of an integer cast to `ℚ`. -/
theorem int_natAbs_le_ratHeight (u : Int) : u.natAbs ≤ ratHeight (u : Rat) := by
  unfold ratHeight
  rw [Rat.num_intCast, Rat.den_intCast]
  exact Nat.le_max_left _ _

/-- A plane curve over `ℚ`, represented by its rational-point evaluation function
    and the two arithmetic parameters relevant to `mordell_height_max_le`:
    a total-degree bound `degree` and an integer-coefficient bound `coeffBound`. -/
structure MordellCurve where
  G : Rat → Rat → Rat
  degree : Nat
  coeffBound : Nat

/-- **Pure arithmetic Mordell height interface** (the `K = ℚ` specialization of
    `mordell_height_max_le`).  This is a structure whose fields are the two
    MIT hypotheses as *explicit parameters* (no global axiom or opaque predicate):
    * `IsPlanePoly C`: `C.G` is the evaluation of a polynomial in two variables
      over `ℤ`, of total degree `≤ C.degree`, with integer coefficients of
      absolute value `≤ C.coeffBound`;
    * `HasLargeHeight G`: irreducibility over `ℚ` together with a smooth
      projective model of genus `≥ 2` (the MIT `HasLargeHeight` hypothesis);
    * `height_bound`: the `K = ℚ` height bound
      `(9 * B)^((15 * δ)^(4 * 10^16))` for every rational zero of such a curve.

    This structure is a *hypothesis* of every theorem below; it is not proved in
    this module.  Callers choose the two predicates and supply the corresponding
    data hypotheses explicitly.  For `W_n(y)=u^2` (`n ≥ 7` odd) and
    `W_n(y)=v^3` (`n ≥ 5` odd), the intended predicates are the degree/coefficient
    data and the genus `≥ 2` fact documented in Section 8; for the cubic curves
    of Section 9, `HasLargeHeight` fails and no such data is supplied. -/
structure MITMordellRationalHeight where
  IsPlanePoly : MordellCurve → Prop
  HasLargeHeight : (Rat → Rat → Rat) → Prop
  height_bound : ∀ (C : MordellCurve) (x y : Rat), 1 ≤ C.degree → 1 ≤ C.coeffBound →
    IsPlanePoly C → HasLargeHeight C.G → C.G x y = 0 →
      ratHeight x ≤ mordellHeightBound C.degree C.coeffBound ∧
      ratHeight y ≤ mordellHeightBound C.degree C.coeffBound

/-- The full MIT Mordell hypothesis package for a concrete curve, relative to an
    interface instance `hM`: both the plane-polynomial data and `HasLargeHeight`. -/
def HasMordellPlaneData (hM : MITMordellRationalHeight) (C : MordellCurve) : Prop :=
  hM.IsPlanePoly C ∧ hM.HasLargeHeight C.G

/-- General height-bound consequence of the MIT Mordell interface. -/
theorem mordell_rational_height_bound {hM : MITMordellRationalHeight} {C : MordellCurve}
    (hdeg : 1 ≤ C.degree) (hB : 1 ≤ C.coeffBound)
    (hC : HasMordellPlaneData hM C)
    {x y : Rat} (hzero : C.G x y = 0) :
    ratHeight x ≤ mordellHeightBound C.degree C.coeffBound ∧
    ratHeight y ≤ mordellHeightBound C.degree C.coeffBound :=
  hM.height_bound C x y hdeg hB hC.1 hC.2 hzero

/-! ### 7. Explicit Finiteness From Bounded Height (Pure `List` Enumerations) -/

/-- Explicit enumeration of all reduced rational-data pairs `(num, den)` with
    `|num| ≤ N` and `1 ≤ den ≤ N`.  Every rational of height `≤ N` occurs. -/
def ratDataUpTo (N : Nat) : List (Int × Nat) :=
  List.flatMap (fun i : Nat =>
    List.map (fun j : Nat => (((i : Int) - (N : Int)), j + 1)) (List.range N))
    (List.range (2 * N + 1))

theorem rat_data_mem {N : Nat} {r : Rat} (h : ratHeight r ≤ N) :
    (r.num, r.den) ∈ ratDataUpTo N := by
  unfold ratHeight at h
  have hnum : r.num.natAbs ≤ N := by omega
  have hden : r.den ≤ N := by omega
  have hdenpos : 0 < r.den := Rat.den_pos r
  let i : Nat := (r.num + (N : Int)).toNat
  let j : Nat := r.den - 1
  have hi_ge : (0 : Int) ≤ r.num + (N : Int) := by omega
  have hi_le : r.num + (N : Int) ≤ 2 * (N : Int) := by omega
  have hi_mem : i ∈ List.range (2 * N + 1) := by
    simp only [List.mem_range]
    have h1 : (i : Int) = r.num + (N : Int) := by
      dsimp only [i]
      exact Int.toNat_of_nonneg hi_ge
    omega
  have hj_lt : j < N := by omega
  have hj_mem : j ∈ List.range N := by simp [List.mem_range, hj_lt]
  have hnum_eq : ((i : Int) - (N : Int)) = r.num := by
    have h1 : (i : Int) = r.num + (N : Int) := by
      dsimp only [i]
      exact Int.toNat_of_nonneg hi_ge
    omega
  have hden_eq : j + 1 = r.den := by omega
  simp only [ratDataUpTo, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨i, ?_, j, ?_, ?_⟩
  · omega
  · omega
  · simp only [Prod.mk.injEq]
    exact ⟨hnum_eq, hden_eq⟩

/-- Explicit enumeration of rational point data `(x.num, x.den, y.num, y.den)`
    for points of height at most `N`. -/
def ratPointDataUpTo (N : Nat) : List (Int × Nat × Int × Nat) :=
  List.flatMap (fun a : Int × Nat =>
    List.map (fun b : Int × Nat => (a.1, a.2, b.1, b.2)) (ratDataUpTo N))
    (ratDataUpTo N)

theorem rat_point_data_mem {N : Nat} {x y : Rat}
    (hx : ratHeight x ≤ N) (hy : ratHeight y ≤ N) :
    (x.num, x.den, y.num, y.den) ∈ ratPointDataUpTo N := by
  have hx' : (x.num, x.den) ∈ ratDataUpTo N := rat_data_mem hx
  have hy' : (y.num, y.den) ∈ ratDataUpTo N := rat_data_mem hy
  simp only [ratPointDataUpTo, List.mem_flatMap, List.mem_map]
  refine ⟨(x.num, x.den), hx', (y.num, y.den), hy', ?_⟩
  rfl

/-- Explicit enumeration of integer pairs `(u, v)` with `|u|, |v| ≤ N`. -/
def intPairsUpTo (N : Nat) : List (Int × Int) :=
  List.flatMap (fun i : Nat =>
    List.map (fun j : Nat => (((i : Int) - (N : Int)), ((j : Int) - (N : Int))))
      (List.range (2 * N + 1)))
    (List.range (2 * N + 1))

theorem int_pair_mem {N : Nat} {u v : Int} (hu : u.natAbs ≤ N) (hv : v.natAbs ≤ N) :
    (u, v) ∈ intPairsUpTo N := by
  let i : Nat := (u + (N : Int)).toNat
  let j : Nat := (v + (N : Int)).toNat
  have hi_ge : (0 : Int) ≤ u + (N : Int) := by omega
  have hi_le : u + (N : Int) ≤ 2 * (N : Int) := by omega
  have hj_ge : (0 : Int) ≤ v + (N : Int) := by omega
  have hj_le : v + (N : Int) ≤ 2 * (N : Int) := by omega
  have hi_mem : i ∈ List.range (2 * N + 1) := by
    simp only [List.mem_range]
    have h1 : (i : Int) = u + (N : Int) := by
      dsimp only [i]
      exact Int.toNat_of_nonneg hi_ge
    omega
  have hj_mem : j ∈ List.range (2 * N + 1) := by
    simp only [List.mem_range]
    have h1 : (j : Int) = v + (N : Int) := by
      dsimp only [j]
      exact Int.toNat_of_nonneg hj_ge
    omega
  have hnum_eq : ((i : Int) - (N : Int)) = u := by
    have h1 : (i : Int) = u + (N : Int) := by
      dsimp only [i]
      exact Int.toNat_of_nonneg hi_ge
    omega
  have hnum_eq2 : ((j : Int) - (N : Int)) = v := by
    have h1 : (j : Int) = v + (N : Int) := by
      dsimp only [j]
      exact Int.toNat_of_nonneg hj_ge
    omega
  simp only [intPairsUpTo, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨i, ?_, j, ?_, ?_⟩
  · omega
  · omega
  · simp only [Prod.mk.injEq]
    exact ⟨hnum_eq, hnum_eq2⟩

/-- **Finiteness of rational points** implied by the MIT Mordell interface:
    all rational points on a curve satisfying `HasMordellPlaneData hM C` have their
    reduced numerator/denominator data in one explicit finite list. -/
theorem mordell_rational_points_in_finite_list {hM : MITMordellRationalHeight}
    {C : MordellCurve}
    (hdeg : 1 ≤ C.degree) (hB : 1 ≤ C.coeffBound)
    (hC : HasMordellPlaneData hM C) :
    ∃ L : List (Int × Nat × Int × Nat),
      ∀ x y : Rat, C.G x y = 0 → (x.num, x.den, y.num, y.den) ∈ L := by
  refine ⟨ratPointDataUpTo (mordellHeightBound C.degree C.coeffBound), ?_⟩
  intro x y hzero
  have h := mordell_rational_height_bound (hM := hM) hdeg hB hC hzero
  exact rat_point_data_mem h.1 h.2

/-- **Finiteness of integral points** implied by the MIT Mordell interface:
    all integer points `(u, v)` satisfying `C.G (u:ℚ) (v:ℚ) = 0` lie in one
    explicit finite list of integer pairs. -/
theorem mordell_integral_points_in_finite_list {hM : MITMordellRationalHeight}
    {C : MordellCurve}
    (hdeg : 1 ≤ C.degree) (hB : 1 ≤ C.coeffBound)
    (hC : HasMordellPlaneData hM C) :
    ∃ L : List (Int × Int),
      ∀ u v : Int, C.G (u : Rat) (v : Rat) = 0 → (u, v) ∈ L := by
  refine ⟨intPairsUpTo (mordellHeightBound C.degree C.coeffBound), ?_⟩
  intro u v hzero
  have h := mordell_rational_height_bound (hM := hM) hdeg hB hC hzero
  exact int_pair_mem
    (Nat.le_trans (int_natAbs_le_ratHeight u) h.1)
    (Nat.le_trans (int_natAbs_le_ratHeight v) h.2)
/-! ### 8. Chebyshev Quotients `W_n` and the In-Scope Curves `W_n(y) = u^2`, `W_n(y) = v^3` -/

/-- Coefficients of the odd Chebyshev quotient `W_{2k+1}(y) = T_{2k+1}(y) / y`:
    `W_1 = 1`, `W_3 = 4y^2 - 3`, and
    `W_{2(k+2)+1}(y) = (4y^2 - 2) W_{2(k+1)+1}(y) - W_{2k+1}(y)`.
    The coefficient of `y^(2j)` in `W_{2k+1}` is `wcoef k j`; all other
    coefficients (in particular odd powers) are zero. -/
def wcoef : Nat → Nat → Int
  | 0, j => if j = 0 then 1 else 0
  | 1, j => if j = 0 then -3 else if j = 1 then 4 else 0
  | k + 2, j =>
      (if j = 0 then 0 else 4 * wcoef (k + 1) (j - 1)) - 2 * wcoef (k + 1) j - wcoef k j

private theorem natAbs_three_sub_le (a b c : Int) :
    (a - b - c).natAbs ≤ a.natAbs + b.natAbs + c.natAbs := by
  have h1 := Int.natAbs_sub_le (a - b) c
  have h2 := Int.natAbs_sub_le a b
  omega

private theorem wcoef_step_three {P : Nat} {a b c : Int}
    (ha : a.natAbs ≤ 16 * P) (hb : b.natAbs ≤ 16 * P) (hc : c.natAbs ≤ P) :
    (4 * a - 2 * b - c).natAbs ≤ 256 * P := by
  have h4a : (4 * a).natAbs = 4 * a.natAbs := by
    rw [Int.natAbs_mul]
    have h : ((4 : Int)).natAbs = 4 := by decide
    rw [h]
  have h2b : (2 * b).natAbs = 2 * b.natAbs := by
    rw [Int.natAbs_mul]
    have h : ((2 : Int)).natAbs = 2 := by decide
    rw [h]
  have htri : (4 * a - 2 * b - c).natAbs ≤ (4 * a).natAbs + (2 * b).natAbs + c.natAbs := by
    have h1 := Int.natAbs_sub_le (4 * a - 2 * b) c
    have h2 := Int.natAbs_sub_le (4 * a) (2 * b)
    omega
  rw [h4a, h2b] at htri
  omega

/-- **Coefficient bound proved from the recurrence**: every coefficient of the
    odd Chebyshev quotient `W_{2k+1}` has absolute value at most `4^(2k+1)`.
    Thus `WcoeffBound (2k+1) = 4^(2k+1)` is a genuine bound for `W_n`, not an
    unproved assertion. -/
theorem wcoef_bound : ∀ k j : Nat, (wcoef k j).natAbs ≤ 4 ^ (2 * k + 1) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j
    match k with
    | 0 =>
      unfold wcoef
      split <;> simp
    | 1 =>
      unfold wcoef
      split
      · simp
      · split <;> simp
    | k + 2 =>
      let P : Nat := 4 ^ (2 * k + 1)
      have hP1 : 4 ^ (2 * (k + 1) + 1) = 16 * P := by
        dsimp only [P]
        have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [h, Nat.pow_add]
        have h42 : (4 : Nat) ^ 2 = 16 := by decide
        rw [h42, Nat.mul_comm]
      have hPgoal : 4 ^ (2 * (k + 2) + 1) = 256 * P := by
        dsimp only [P]
        have h : 2 * (k + 2) + 1 = (2 * k + 1) + 4 := by omega
        rw [h, Nat.pow_add]
        have h44 : (4 : Nat) ^ 4 = 256 := by decide
        rw [h44, Nat.mul_comm]
      have h1j : (wcoef (k + 1) j).natAbs ≤ 16 * P := by
        have h := ih (k + 1) (by omega) j
        rwa [hP1] at h
      have h0j : (wcoef k j).natAbs ≤ P := by
        have h := ih k (by omega) j
        simpa only [P] using h
      have h1m : (wcoef (k + 1) (j - 1)).natAbs ≤ 16 * P := by
        have h := ih (k + 1) (by omega) (j - 1)
        rwa [hP1] at h
      rw [hPgoal]
      by_cases hj : j = 0
      · subst hj
        have hw : wcoef (k + 2) 0 = 4 * (0 : Int) - 2 * wcoef (k + 1) 0 - wcoef k 0 := by
          simp only [wcoef, ite_true]
          grind
        rw [hw]
        apply wcoef_step_three (P := P)
        · simp
        · exact h1j
        · exact h0j
      · have hw : wcoef (k + 2) j =
            4 * wcoef (k + 1) (j - 1) - 2 * wcoef (k + 1) j - wcoef k j := by
          simp only [wcoef, hj, ite_false]
        rw [hw]
        apply wcoef_step_three (P := P)
        · exact h1m
        · exact h1j
        · exact h0j

/-- Evaluation of the polynomial `W_{2k+1}` at a rational number. -/
def evalW (k : Nat) (y : Rat) : Rat :=
  ((List.range (k + 1)).map (fun j => (wcoef k j : Rat) * y ^ (2 * j))).sum

/-- For odd `n = 2k + 1`, `Wn n` is the odd Chebyshev quotient `W_n = T_n(y)/y`. -/
def Wn (n : Nat) (y : Rat) : Rat := evalW ((n - 1) / 2) y

/-- Equation of the curve `W_n(y) = u^2`. -/
def W2G (n : Nat) : Rat → Rat → Rat := fun u y => u ^ 2 - Wn n y

/-- Equation of the curve `W_n(y) = v^3`. -/
def W3G (n : Nat) : Rat → Rat → Rat := fun v y => v ^ 3 - Wn n y

theorem W2G_eq_zero_iff (n : Nat) (u y : Rat) : W2G n u y = 0 ↔ u ^ 2 = Wn n y := by
  unfold W2G
  constructor <;> intro h <;> grind

theorem W3G_eq_zero_iff (n : Nat) (v y : Rat) : W3G n v y = 0 ↔ v ^ 3 = Wn n y := by
  unfold W3G
  constructor <;> intro h <;> grind

/-- Coefficient bound used for `W_n`: for odd `n = 2k + 1`, every coefficient of
    `W_{2k+1}` has absolute value at most `4 ^ (2k + 1) = 4 ^ n`; this is proved
    from the recurrence as `wcoef_bound`.  For `W2Curve n`/`W3Curve n`, this
    justifies the coefficient part of the supplied `hM.IsPlanePoly` hypothesis;
    the polynomial/degree identification and `hM.HasLargeHeight` remain explicit
    hypotheses documented in the section comments. -/
def WcoeffBound (n : Nat) : Nat := 4 ^ n

theorem WcoeffBound_odd (k : Nat) : WcoeffBound (2 * k + 1) = 4 ^ (2 * k + 1) := rfl

/-- The kernel-checked coefficient bound for the odd Chebyshev quotient, stated
    in terms of `WcoeffBound`: `|coeff| ≤ WcoeffBound (2k+1)` for all `k, j`. -/
theorem WcoeffBound_spec (k j : Nat) :
    (wcoef k j).natAbs ≤ WcoeffBound (2 * k + 1) := by
  rw [WcoeffBound_odd]
  exact wcoef_bound k j

/-- Curve data for `W_n(y) = u^2`: total degree `n - 1`, coefficient bound `4^n`. -/
def W2Curve (n : Nat) : MordellCurve :=
  ⟨W2G n, n - 1, WcoeffBound n⟩

/-- Curve data for `W_n(y) = v^3`: total degree `n - 1`, coefficient bound `4^n`. -/
def W3Curve (n : Nat) : MordellCurve :=
  ⟨W3G n, n - 1, WcoeffBound n⟩

/-- **Rational height bound for `W_n(y) = u^2`, odd `n ≥ 7`**:
    conditional on an interface instance `hM : MITMordellRationalHeight` AND on
    `hC : HasMordellPlaneData hM (W2Curve n)` (i.e. `hM.IsPlanePoly` and
    `hM.HasLargeHeight` for this curve), every rational point `(u, y)` of
    `u^2 = W_n(y)` has
    `ratHeight u, ratHeight y ≤ (9 * 4^n)^((15 * (n - 1))^(4 * 10^16))`.

    This is NOT a standalone bound: `hM.IsPlanePoly` is the supplied
    plane-polynomial/degree/coefficient hypothesis (total degree `≤ n - 1`,
    integer coefficient bounds `≤ 4^n`; the coefficient bound itself is proved as
    `WcoeffBound_spec`/`wcoef_bound`, while the polynomial/degree presentation is
    part of the interface), and `hM.HasLargeHeight` is the supplied MIT
    `HasLargeHeight` hypothesis.  Mathematically, for odd `n ≥ 7`, `W_n` has
    degree `n - 1 ≥ 6`, and the smooth projective model of `u^2 = W_n(y)` has
    genus `(n - 3)/2 ≥ 2`; these genus/irreducibility facts are recorded in
    comments, not kernel-checked. -/
theorem W2_rational_height_bound {n : Nat} (hn : 7 ≤ n) (_hodd : n % 2 = 1)
    (hM : MITMordellRationalHeight) (hC : HasMordellPlaneData hM (W2Curve n))
    {u y : Rat} (hzero : W2G n u y = 0) :
    ratHeight u ≤ mordellHeightBound (n - 1) (WcoeffBound n) ∧
    ratHeight y ≤ mordellHeightBound (n - 1) (WcoeffBound n) := by
  have hdeg : 1 ≤ n - 1 := by omega
  have hB : 1 ≤ WcoeffBound n := by
    unfold WcoeffBound
    exact Nat.one_le_pow n 4 (by decide)
  exact mordell_rational_height_bound (hM := hM) (C := W2Curve n) hdeg hB hC hzero

/-- **Integral height bound for `W_n(y) = u^2`, odd `n ≥ 7`**: all integer points
    `(u, y)` satisfy `|u|, |y| ≤ (9 * 4^n)^((15 * (n - 1))^(4 * 10^16))`. -/
theorem W2_integral_height_bound {n : Nat} (hn : 7 ≤ n) (hodd : n % 2 = 1)
    (hM : MITMordellRationalHeight) (hC : HasMordellPlaneData hM (W2Curve n))
    {u y : Int} (hzero : W2G n (u : Rat) (y : Rat) = 0) :
    u.natAbs ≤ mordellHeightBound (n - 1) (WcoeffBound n) ∧
    y.natAbs ≤ mordellHeightBound (n - 1) (WcoeffBound n) := by
  have h := W2_rational_height_bound hn hodd hM hC hzero
  exact ⟨Nat.le_trans (int_natAbs_le_ratHeight u) h.1,
    Nat.le_trans (int_natAbs_le_ratHeight y) h.2⟩

/-- **Rational finiteness for `W_n(y) = u^2`, odd `n ≥ 7`**: all rational points
    have their reduced data in one explicit finite list. -/
theorem W2_rational_points_in_finite_list {n : Nat} (hn : 7 ≤ n) (hodd : n % 2 = 1)
    (hM : MITMordellRationalHeight) (hC : HasMordellPlaneData hM (W2Curve n)) :
    ∃ L : List (Int × Nat × Int × Nat),
      ∀ u y : Rat, W2G n u y = 0 → (u.num, u.den, y.num, y.den) ∈ L := by
  have hdeg : 1 ≤ n - 1 := by omega
  have hB : 1 ≤ WcoeffBound n := by
    unfold WcoeffBound
    exact Nat.one_le_pow n 4 (by decide)
  exact mordell_rational_points_in_finite_list (hM := hM) (C := W2Curve n) hdeg hB hC

/-- **Integral finiteness for `W_n(y) = u^2`, odd `n ≥ 7`**: all integer points
    lie in one explicit finite list of integer pairs. -/
theorem W2_integral_points_in_finite_list {n : Nat} (hn : 7 ≤ n) (hodd : n % 2 = 1)
    (hM : MITMordellRationalHeight) (hC : HasMordellPlaneData hM (W2Curve n)) :
    ∃ L : List (Int × Int),
      ∀ u y : Int, W2G n (u : Rat) (y : Rat) = 0 → (u, y) ∈ L := by
  have hdeg : 1 ≤ n - 1 := by omega
  have hB : 1 ≤ WcoeffBound n := by
    unfold WcoeffBound
    exact Nat.one_le_pow n 4 (by decide)
  exact mordell_integral_points_in_finite_list (hM := hM) (C := W2Curve n) hdeg hB hC

/-- **Rational height bound for `W_n(y) = v^3`, odd `n ≥ 5`**:
    conditional on an interface instance `hM : MITMordellRationalHeight` AND on
    `hC : HasMordellPlaneData hM (W3Curve n)`, every rational point `(v, y)` of
    `v^3 = W_n(y)` has
    `ratHeight v, ratHeight y ≤ (9 * 4^n)^((15 * (n - 1))^(4 * 10^16))`.

    This is NOT a standalone bound: see the scope note on
    `W2_rational_height_bound`.  For odd `n ≥ 5`, `W_n` has degree `n - 1 ≥ 4`.
    The smooth projective model of `v^3 = W_n(y)` has genus `n - 2` if
    `3 ∤ (n - 1)`, and `n - 3` if `3 ∣ (n - 1)` (e.g. `n = 5` gives a smooth
    plane quartic of genus `3`; `n = 7` gives genus `4`); in all cases the genus
    is `≥ 3`. These genus computations are mathematical comments, not
    kernel-checked. -/
theorem W3_rational_height_bound {n : Nat} (hn : 5 ≤ n) (_hodd : n % 2 = 1)
    (hM : MITMordellRationalHeight) (hC : HasMordellPlaneData hM (W3Curve n))
    {v y : Rat} (hzero : W3G n v y = 0) :
    ratHeight v ≤ mordellHeightBound (n - 1) (WcoeffBound n) ∧
    ratHeight y ≤ mordellHeightBound (n - 1) (WcoeffBound n) := by
  have hdeg : 1 ≤ n - 1 := by omega
  have hB : 1 ≤ WcoeffBound n := by
    unfold WcoeffBound
    exact Nat.one_le_pow n 4 (by decide)
  exact mordell_rational_height_bound (hM := hM) (C := W3Curve n) hdeg hB hC hzero

/-- **Integral height bound for `W_n(y) = v^3`, odd `n ≥ 5`**: all integer points
    `(v, y)` satisfy `|v|, |y| ≤ (9 * 4^n)^((15 * (n - 1))^(4 * 10^16))`. -/
theorem W3_integral_height_bound {n : Nat} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    (hM : MITMordellRationalHeight) (hC : HasMordellPlaneData hM (W3Curve n))
    {v y : Int} (hzero : W3G n (v : Rat) (y : Rat) = 0) :
    v.natAbs ≤ mordellHeightBound (n - 1) (WcoeffBound n) ∧
    y.natAbs ≤ mordellHeightBound (n - 1) (WcoeffBound n) := by
  have h := W3_rational_height_bound hn hodd hM hC hzero
  exact ⟨Nat.le_trans (int_natAbs_le_ratHeight v) h.1,
    Nat.le_trans (int_natAbs_le_ratHeight y) h.2⟩

/-- **Rational finiteness for `W_n(y) = v^3`, odd `n ≥ 5`**: all rational points
    have their reduced data in one explicit finite list. -/
theorem W3_rational_points_in_finite_list {n : Nat} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    (hM : MITMordellRationalHeight) (hC : HasMordellPlaneData hM (W3Curve n)) :
    ∃ L : List (Int × Nat × Int × Nat),
      ∀ v y : Rat, W3G n v y = 0 → (v.num, v.den, y.num, y.den) ∈ L := by
  have hdeg : 1 ≤ n - 1 := by omega
  have hB : 1 ≤ WcoeffBound n := by
    unfold WcoeffBound
    exact Nat.one_le_pow n 4 (by decide)
  exact mordell_rational_points_in_finite_list (hM := hM) (C := W3Curve n) hdeg hB hC

/-- **Integral finiteness for `W_n(y) = v^3`, odd `n ≥ 5`**: all integer points
    lie in one explicit finite list of integer pairs. -/
theorem W3_integral_points_in_finite_list {n : Nat} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    (hM : MITMordellRationalHeight) (hC : HasMordellPlaneData hM (W3Curve n)) :
    ∃ L : List (Int × Int),
      ∀ v y : Int, W3G n (v : Rat) (y : Rat) = 0 → (v, y) ∈ L := by
  have hdeg : 1 ≤ n - 1 := by omega
  have hB : 1 ≤ WcoeffBound n := by
    unfold WcoeffBound
    exact Nat.one_le_pow n 4 (by decide)
  exact mordell_integral_points_in_finite_list (hM := hM) (C := W3Curve n) hdeg hB hC
/-! ### 9. The Open `(1,17)` and `(1,23)` Cubic Thue / Endpoint Curves: Exact Data and Scope Boundary -/

/-- Residual binary cubic form `A_17` from Entry 053 (`B1S17Complete.lean`). -/
def formA17 (x y : Int) : Int := 20 * x ^ 3 + 99 * x ^ 2 * y + 120 * x * y ^ 2 + 66 * y ^ 3

/-- Residual binary cubic form `B_17` from Entry 053 (`B1S17Complete.lean`). -/
def formB17 (x y : Int) : Int := 53 * x ^ 3 + 219 * x ^ 2 * y + 318 * x * y ^ 2 + 146 * y ^ 3

/-- Residual binary cubic form `A_23` from Entry 054 (`B1S23Complete.lean`). -/
def formA23 (x y : Int) : Int := 10 * x ^ 3 + 81 * x ^ 2 * y + 60 * x * y ^ 2 + 54 * y ^ 3

/-- Residual binary cubic form `B_23` from Entry 054 (`B1S23Complete.lean`). -/
def formB23 (x y : Int) : Int := 37 * x ^ 3 + 141 * x ^ 2 * y + 222 * x * y ^ 2 + 94 * y ^ 3

/-- Discriminant of a binary cubic `a x^3 + b x^2 y + c x y^2 + d y^3`:
    `b^2 c^2 - 4 a c^3 - 4 b^3 d - 27 a^2 d^2 + 18 a b c d`. -/
def binaryCubicDisc (a b c d : Int) : Int :=
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d

theorem formA17_disc : binaryCubicDisc 20 99 120 66 = -18040536 := by decide
theorem formB17_disc : binaryCubicDisc 53 219 318 146 = -18040536 := by decide
theorem formA23_disc : binaryCubicDisc 10 81 60 54 = -60445656 := by decide
theorem formB23_disc : binaryCubicDisc 37 141 222 94 = -60445656 := by decide

theorem formA17_disc_eq : binaryCubicDisc 20 99 120 66 = -216 * 17 ^ 4 := by decide
theorem formB17_disc_eq : binaryCubicDisc 53 219 318 146 = -216 * 17 ^ 4 := by decide
theorem formA23_disc_eq : binaryCubicDisc 10 81 60 54 = -216 * 23 ^ 4 := by decide
theorem formB23_disc_eq : binaryCubicDisc 37 141 222 94 = -216 * 23 ^ 4 := by decide

/-- Endpoint curve `t^2 - 2 = 289 a^3` for `(b, s) = (1, 17)` (Entry 053). -/
def endpoint17 (a t : Int) : Int := t ^ 2 - 289 * a ^ 3 - 2

/-- Endpoint curve `t^2 - 2 = 529 a^3` for `(b, s) = (1, 23)` (Entry 054). -/
def endpoint23 (a t : Int) : Int := t ^ 2 - 529 * a ^ 3 - 2

/-- `(1,17)` endpoint equation in the Weierstrass form `Y^2 = X^3 + 2 * 17^4`
    with `X = 289 a`, `Y = 289 t` (here `2 * 17^4 = 167042`). -/
theorem endpoint17_weierstrass_iff (a t : Int) :
    (289 * t) ^ 2 = (289 * a) ^ 3 + 2 * 17 ^ 4 ↔ t ^ 2 - 2 = 289 * a ^ 3 := by
  constructor <;> intro h <;> grind

/-- `(1,23)` endpoint equation in the Weierstrass form `Y^2 = X^3 + 2 * 23^4`
    with `X = 529 a`, `Y = 529 t` (here `2 * 23^4 = 559682`). -/
theorem endpoint23_weierstrass_iff (a t : Int) :
    (529 * t) ^ 2 = (529 * a) ^ 3 + 2 * 23 ^ 4 ↔ t ^ 2 - 2 = 529 * a ^ 3 := by
  constructor <;> intro h <;> grind

/-- Curve data for the four cubic Thue curves `A_17 = 1`, `B_17 = 1`,
    `A_23 = 1`, `B_23 = 1` (as affine plane curves of total degree `3`).
    These are recorded for exact identification only: no `hM.HasLargeHeight`
    hypothesis is supplied for them, and no height bound is claimed. -/
def cubicThue17ACurve : MordellCurve :=
  ⟨fun x y => (20 : Rat) * x ^ 3 + 99 * x ^ 2 * y + 120 * x * y ^ 2 + 66 * y ^ 3 - 1, 3, 120⟩

def cubicThue17BCurve : MordellCurve :=
  ⟨fun x y => (53 : Rat) * x ^ 3 + 219 * x ^ 2 * y + 318 * x * y ^ 2 + 146 * y ^ 3 - 1, 3, 318⟩

def cubicThue23ACurve : MordellCurve :=
  ⟨fun x y => (10 : Rat) * x ^ 3 + 81 * x ^ 2 * y + 60 * x * y ^ 2 + 54 * y ^ 3 - 1, 3, 81⟩

def cubicThue23BCurve : MordellCurve :=
  ⟨fun x y => (37 : Rat) * x ^ 3 + 141 * x ^ 2 * y + 222 * x * y ^ 2 + 94 * y ^ 3 - 1, 3, 222⟩

/-- Curve data for the `(1,17)` and `(1,23)` endpoint cubics, again recorded for
    identification only, not for a Mordell height claim. -/
def endpoint17Curve : MordellCurve :=
  ⟨fun a t => t ^ 2 - 289 * a ^ 3 - 2, 3, 289⟩

def endpoint23Curve : MordellCurve :=
  ⟨fun a t => t ^ 2 - 529 * a ^ 3 - 2, 3, 529⟩

/-!
#### Scope boundary for the cubic curves (important)

The four Thue equations `A_17 = 1`, `B_17 = 1`, `A_23 = 1`, `B_23 = 1` are affine
plane cubics. Their homogeneous closures have nonzero binary-cubic discriminant
(`-216 * 17^4` resp. `-216 * 23^4`, proved above), so they are smooth plane cubics
and have geometric genus `1`. The endpoint equations `t^2 - 2 = 289 a^3` and
`t^2 - 2 = 529 a^3` are, after `X = 17^2 a`, `Y = 17^2 t` (resp. `23^2`), the
elliptic curves `Y^2 = X^3 + 2 * 17^4` and `Y^2 = X^3 + 2 * 23^4`, also of genus `1`.

`MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight` requires a smooth
projective model of genus `≥ 2` (`2 ≤ g`). Therefore `mordell_height_max_le`
does **not** apply to any of these six genus-1 curves, and we do **not** provide
`hM.HasLargeHeight` for them or claim any height bound or finiteness from MIT
`MordellPlaneCurves`. This is an honest out-of-scope boundary, not a closure.

For completeness: `EffectiveMordellSharp.Arithmetic.CurveHeights.Superelliptic`
also excludes the endpoint cubes, because `SuperellipticCondition 2 3` requires
`3 ≤ a * (2 - 1)` with `3 = a * 2` or `4 = a * 2`, i.e. `a = 2` with `3 ≤ 2`
false; and `SmoothPlane` requires a plane curve of degree `N ≥ 4`, while these
curves have degree `3`. Thus neither MIT special-family theorem closes the
`(1,17)` or `(1,23)` branches. They remain open, as recorded in Entries 053/054.
-/

/-! ### 10. Numerical Comparison With the Direction I `tower 3 126` Cutoff -/

/-- `2 ^ n < tower 2 n`. -/
theorem tower2_gt (n : Nat) : 2 ^ n < tower 2 n := by
  simp only [tower]
  exact Nat.pow_lt_pow_right (by decide) Nat.lt_two_pow_self

/-- `2 ^ (2 ^ n) < tower 3 n`. -/
theorem tower3_gt (n : Nat) : 2 ^ (2 ^ n) < tower 3 n := by
  simp only [tower]
  exact Nat.pow_lt_pow_right (by decide) (tower2_gt n)

/-- If `E < 2 ^ (2 ^ n)`, then `2 ^ E < tower 3 n`. -/
theorem pow_lt_tower3 {n E : Nat} (hE : E < 2 ^ (2 ^ n)) : 2 ^ E < tower 3 n := by
  have ht : tower 3 n = 2 ^ (2 ^ (2 ^ n)) := by simp only [tower]
  rw [ht]
  exact Nat.pow_lt_pow_right (by decide) hE

/-- Quantitative comparison for the height bound in the range `δ ≤ 6`, `B ≤ 4^7`:
    `(9B)^((15δ)^(4*10^16)) < tower 3 126`.  This bounds the *height* (numerator/
    denominator size) of coordinates, not the triple center `x + 1` bounded by
    Direction I; the two objects are different. -/
theorem mordellHeightBoundE_lt_tower3 {n E δ B : Nat}
    (hE : 1 ≤ E) (hEsmall : 5 + 7 * E < 2 ^ n)
    (hδ1 : 1 ≤ δ) (hδ6 : δ ≤ 6) (hB7 : B ≤ 4 ^ 7) :
    mordellHeightBoundE E δ B < tower 3 n := by
  unfold mordellHeightBoundE
  have hB7' : B ≤ 2 ^ 14 := by
    have h : (4 : Nat) ^ 7 = 2 ^ 14 := by decide
    omega
  have hbase : 9 * B ≤ 2 ^ 18 := by
    have h9 : 9 ≤ 2 ^ 4 := by decide
    have hmul : 9 * B ≤ 2 ^ 4 * 2 ^ 14 := Nat.mul_le_mul h9 hB7'
    have hsum : (2 : Nat) ^ 4 * 2 ^ 14 = 2 ^ 18 := by rw [← Nat.pow_add]
    rw [hsum] at hmul
    exact hmul
  have h15δ : 15 * δ ≤ 90 := by omega
  have h1 : (9 * B) ^ ((15 * δ) ^ E) ≤ (2 ^ 18) ^ ((15 * δ) ^ E) :=
    Nat.pow_le_pow_left hbase _
  have h2 : (2 ^ 18) ^ ((15 * δ) ^ E) = 2 ^ (18 * (15 * δ) ^ E) := by
    rw [← Nat.pow_mul]
  rw [h2] at h1
  have hpow90 : (15 * δ) ^ E ≤ 90 ^ E := Nat.pow_le_pow_left h15δ _
  have h90 : 90 < 2 ^ 7 := by decide
  have hpow90' : 90 ^ E < (2 ^ 7) ^ E := Nat.pow_lt_pow_left h90 (by omega)
  have hpow90'' : (2 ^ 7) ^ E = 2 ^ (7 * E) := by rw [← Nat.pow_mul]
  rw [hpow90''] at hpow90'
  have hexp_lt : 18 * (15 * δ) ^ E < 2 ^ (5 + 7 * E) := by
    have h18 : 18 < 2 ^ 5 := by decide
    have hle2 : (15 * δ) ^ E < 2 ^ (7 * E) := Nat.lt_of_le_of_lt hpow90 hpow90'
    have hmul1 : 18 * (15 * δ) ^ E < 18 * 2 ^ (7 * E) :=
      Nat.mul_lt_mul_of_pos_left hle2 (by decide)
    have hmul2 : 18 * 2 ^ (7 * E) ≤ 2 ^ 5 * 2 ^ (7 * E) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt h18)
    have hsum : 2 ^ 5 * 2 ^ (7 * E) = 2 ^ (5 + 7 * E) := by rw [← Nat.pow_add]
    rw [hsum] at hmul2
    exact Nat.lt_of_lt_of_le hmul1 hmul2
  have hpowlt : 2 ^ (5 + 7 * E) < 2 ^ (2 ^ n) :=
    Nat.pow_lt_pow_right (by decide) hEsmall
  have hEbound : 18 * (15 * δ) ^ E < 2 ^ (2 ^ n) := Nat.lt_trans hexp_lt hpowlt
  have h3 : 2 ^ (18 * (15 * δ) ^ E) < tower 3 n := pow_lt_tower3 hEbound
  exact Nat.lt_of_le_of_lt h1 h3

/-- Explicit comparison for `δ ≤ 6`, `B ≤ 4^7`:
    `mordellHeightBound δ B < tower 3 126`. -/
theorem mordellHeightBound_lt_tower3_126 {δ B : Nat} (hδ1 : 1 ≤ δ) (hδ6 : δ ≤ 6)
    (hB7 : B ≤ 4 ^ 7) :
    mordellHeightBound δ B < tower 3 126 := by
  have h : mordellHeightBoundE (4 * 10 ^ 16) δ B < tower 3 126 :=
    mordellHeightBoundE_lt_tower3 (n := 126) (E := 4 * 10 ^ 16)
      (by decide) (by decide) hδ1 hδ6 hB7
  simpa only [mordellHeightBound, mordellExponent] using h

/-- Example `n = 7` for `W_n(y) = u^2`: `δ = 6`, `B = 4^7`, and the Mordell
    height bound is far below the `tower 3 126` cutoff. -/
theorem W2_n7_height_bound_lt_tower3_126 :
    mordellHeightBound (7 - 1) (WcoeffBound 7) < tower 3 126 := by
  have h := mordellHeightBound_lt_tower3_126 (δ := 6) (B := 4 ^ 7)
    (by decide) (by decide) (by decide)
  simpa [WcoeffBound] using h

/-- Example `n = 5` for `W_n(y) = v^3`: `δ = 4`, `B = 4^5`, and the Mordell
    height bound is far below the `tower 3 126` cutoff. -/
theorem W3_n5_height_bound_lt_tower3_126 :
    mordellHeightBound (5 - 1) (WcoeffBound 5) < tower 3 126 := by
  have h := mordellHeightBound_lt_tower3_126 (δ := 4) (B := 4 ^ 5)
    (by decide) (by decide) (by decide)
  simpa [WcoeffBound] using h

/-! ### 11. `EffectiveMordellSharp` Interfaces (`Siegel` for Genus-1 Endpoints & `Superelliptic` for `W_n`)

    **Upstream source**: `statements_only/EffectiveMordellSharp.lean` (#14 of 41;
    verified 41/41 at MIT on 14 Dec 2026 in `project-03` and `project-06`; **no**
    Formal Conjectures bridge).

    **Why this section is added (and honest compute boundary)**:
    Section 9 noted that the open `(1,17)` and `(1,23)` endpoint/Thue curves have
    geometric genus `g = 1` and therefore lie outside `MordellPlaneCurves` (`2 ≤ g`).
    However, `EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel`
    applies to **integral points** whenever `2 < 2 * g + n` (where `n` is the number
    of places at infinity):
    * For `endpoint17Curve` (`t^2 - 289 a^3 - 2 = 0`) and `endpoint23Curve`
      (`t^2 - 529 a^3 - 2 = 0`), `g = 1` and `n = 1`, so `2 * g + n = 3 > 2`.
    * For the four cubic Thue curves `A_17 = 1`, `B_17 = 1`, `A_23 = 1`, `B_23 = 1`,
      `g = 1` and `n = 3`, so `2 * g + n = 5 > 2`.

    Over `K = ℚ` with `S = ∅`, `fieldTerm ℚ = 1`, so the MIT `Siegel` log-height bound
    is `h(P_j) ≤ δ^(2^420) * (H + 1)`. Using `e < 3` and `H ≤ log B`, every integer
    point satisfies `|P_j| ≤ (3 * B)^(δ^(2^420))` (`siegelHeightBound δ B`).
    Likewise, `EffectiveMordellSharp.Arithmetic.CurveHeights.Superelliptic` gives an
    exponent `4 * 10^15` (10× smaller than `MordellPlaneCurves`'s `4 * 10^16`) for
    `W_n(y) = u^2` (odd `n ≥ 7`) and `W_n(y) = v^3` (odd `n ≥ 5`).

    **COMPUTE LIMITATION (HONEST BOUNDARY)**:
    Because `siegelExponent δ = δ^(2^420)` is already doubly exponential, taking
    exponentials gives a **triple-exponential** coordinate bound
    `siegelHeightBound 3 529 < tower 3 422` (larger than Direction I's `tower 3 126`,
    though `superellipticHeightBound` for `W_n` stays strictly below `tower 3 126`).
    Both bounds are far beyond physical enumeration with finite computing resources.
    This section therefore does **NOT** prove `(1,17)` or `(1,23)` empty and does
    **NOT** close Erdős #364; it formally wires the `EffectiveMordellSharp`
    interfaces into `if/` as a documented proof-architecture route. -/

/-- Exact MIT `EffectiveMordellSharp.AllDegrees.Siegel` log-height multiplier `δ^(2^420)`. -/
def siegelExponent (δ : Nat) : Nat := δ ^ (2 ^ 420)

/-- Integer-coordinate height bound `(3 * B)^(δ^(2^420))` over `ℚ` (`S = ∅`,
    `fieldTerm ℚ = 1`, `e < 3`) implied by `EffectiveMordellSharp.AllDegrees.Siegel`.
    Bounded by `tower 3 422` (for `δ ≤ 3`, `B ≤ 529`), far beyond physical enumeration. -/
def siegelHeightBound (δ B : Nat) : Nat := (3 * B) ^ (siegelExponent δ)

/-- **Pure-Lean interface to MIT `EffectiveMordellSharp.AllDegrees.Siegel` over `ℚ`
    (`S = ∅`)**:
    * `IsPlanePoly C`: `C.G` is a bivariate integer polynomial of total degree
      `≤ C.degree` and coefficient bound `≤ C.coeffBound`;
    * `HasType G g n`: `Type' (map i G) g n` (irreducible, genus `g`, `n` places
      at infinity);
    * `integral_height_bound`: for every curve with `2 < 2 * g + n`, every integer
      solution `(x, y)` satisfies `|x|, |y| ≤ siegelHeightBound C.degree C.coeffBound`.

    This structure is an explicit conditional hypothesis (no FC bridge; not proved here). -/
structure MITEffectiveMordellSharpSiegel where
  IsPlanePoly : MordellCurve → Prop
  HasType : (Rat → Rat → Rat) → Nat → Nat → Prop
  integral_height_bound : ∀ (C : MordellCurve) (g n : Nat) (x y : Int),
    1 ≤ C.degree → 1 ≤ C.coeffBound → 2 < 2 * g + n →
    IsPlanePoly C → HasType C.G g n → C.G (x : Rat) (y : Rat) = 0 →
      x.natAbs ≤ siegelHeightBound C.degree C.coeffBound ∧
      y.natAbs ≤ siegelHeightBound C.degree C.coeffBound

/-- Curve hypothesis package for `MITEffectiveMordellSharpSiegel`. -/
def HasSiegelIntegralData (hS : MITEffectiveMordellSharpSiegel)
    (C : MordellCurve) (g n : Nat) : Prop :=
  hS.IsPlanePoly C ∧ hS.HasType C.G g n

/-- General integral height bound from `MITEffectiveMordellSharpSiegel`. -/
theorem siegel_integral_height_bound {hS : MITEffectiveMordellSharpSiegel}
    {C : MordellCurve} {g n : Nat}
    (hdeg : 1 ≤ C.degree) (hB : 1 ≤ C.coeffBound) (htype : 2 < 2 * g + n)
    (hC : HasSiegelIntegralData hS C g n)
    {x y : Int} (hzero : C.G (x : Rat) (y : Rat) = 0) :
    x.natAbs ≤ siegelHeightBound C.degree C.coeffBound ∧
    y.natAbs ≤ siegelHeightBound C.degree C.coeffBound :=
  hS.integral_height_bound C g n x y hdeg hB htype hC.1 hC.2 hzero

/-- General integral finiteness (explicit finite list) from `MITEffectiveMordellSharpSiegel`.
    Because `siegelHeightBound` is still doubly exponential in `420`, the list cannot
    be enumerated with finite physical compute; this is an architectural bridge only. -/
theorem siegel_integral_points_in_finite_list {hS : MITEffectiveMordellSharpSiegel}
    {C : MordellCurve} {g n : Nat}
    (hdeg : 1 ≤ C.degree) (hB : 1 ≤ C.coeffBound) (htype : 2 < 2 * g + n)
    (hC : HasSiegelIntegralData hS C g n) :
    ∃ L : List (Int × Int),
      ∀ x y : Int, C.G (x : Rat) (y : Rat) = 0 → (x, y) ∈ L := by
  refine ⟨intPairsUpTo (siegelHeightBound C.degree C.coeffBound), ?_⟩
  intro x y hzero
  have h := siegel_integral_height_bound (hS := hS) hdeg hB htype hC hzero
  exact int_pair_mem h.1 h.2

/-- **Conditional Siegel integral height bound for `(b, s) = (1, 17)` (`g = 1, n = 1`)**:
    `2 * 1 + 1 = 3 > 2`. Conditional on `hS` and `HasSiegelIntegralData`; unenumerable
    with finite compute, wired here as a proof-architecture route. -/
theorem endpoint17_siegel_integral_height_bound
    (hS : MITEffectiveMordellSharpSiegel)
    (hC : HasSiegelIntegralData hS endpoint17Curve 1 1)
    {a t : Int} (hzero : endpoint17Curve.G (a : Rat) (t : Rat) = 0) :
    a.natAbs ≤ siegelHeightBound 3 289 ∧ t.natAbs ≤ siegelHeightBound 3 289 :=
  siegel_integral_height_bound (hS := hS) (C := endpoint17Curve) (g := 1) (n := 1)
    (by decide) (by decide) (by decide) hC hzero

/-- **Conditional Siegel integral finiteness for `(b, s) = (1, 17)`**. -/
theorem endpoint17_siegel_integral_points_in_finite_list
    (hS : MITEffectiveMordellSharpSiegel)
    (hC : HasSiegelIntegralData hS endpoint17Curve 1 1) :
    ∃ L : List (Int × Int),
      ∀ a t : Int, endpoint17Curve.G (a : Rat) (t : Rat) = 0 → (a, t) ∈ L :=
  siegel_integral_points_in_finite_list (hS := hS) (C := endpoint17Curve) (g := 1) (n := 1)
    (by decide) (by decide) (by decide) hC

/-- **Conditional Siegel integral height bound for `(b, s) = (1, 23)` (`g = 1, n = 1`)**:
    `2 * 1 + 1 = 3 > 2`. Conditional on `hS` and `HasSiegelIntegralData`; unenumerable
    with finite compute, wired here as a proof-architecture route. -/
theorem endpoint23_siegel_integral_height_bound
    (hS : MITEffectiveMordellSharpSiegel)
    (hC : HasSiegelIntegralData hS endpoint23Curve 1 1)
    {a t : Int} (hzero : endpoint23Curve.G (a : Rat) (t : Rat) = 0) :
    a.natAbs ≤ siegelHeightBound 3 529 ∧ t.natAbs ≤ siegelHeightBound 3 529 :=
  siegel_integral_height_bound (hS := hS) (C := endpoint23Curve) (g := 1) (n := 1)
    (by decide) (by decide) (by decide) hC hzero

/-- **Conditional Siegel integral finiteness for `(b, s) = (1, 23)`**. -/
theorem endpoint23_siegel_integral_points_in_finite_list
    (hS : MITEffectiveMordellSharpSiegel)
    (hC : HasSiegelIntegralData hS endpoint23Curve 1 1) :
    ∃ L : List (Int × Int),
      ∀ a t : Int, endpoint23Curve.G (a : Rat) (t : Rat) = 0 → (a, t) ∈ L :=
  siegel_integral_points_in_finite_list (hS := hS) (C := endpoint23Curve) (g := 1) (n := 1)
    (by decide) (by decide) (by decide) hC

/-- **Conditional Siegel integral finiteness for the four cubic Thue curves
    `A_17 = 1`, `B_17 = 1`, `A_23 = 1`, `B_23 = 1` (`g = 1, n = 3`, `2*g + n = 5 > 2`)**. -/
theorem cubicThue17A_siegel_finite_list
    (hS : MITEffectiveMordellSharpSiegel)
    (hC : HasSiegelIntegralData hS cubicThue17ACurve 1 3) :
    ∃ L : List (Int × Int),
      ∀ x y : Int, cubicThue17ACurve.G (x : Rat) (y : Rat) = 0 → (x, y) ∈ L :=
  siegel_integral_points_in_finite_list (hS := hS) (C := cubicThue17ACurve) (g := 1) (n := 3)
    (by decide) (by decide) (by decide) hC

theorem cubicThue17B_siegel_finite_list
    (hS : MITEffectiveMordellSharpSiegel)
    (hC : HasSiegelIntegralData hS cubicThue17BCurve 1 3) :
    ∃ L : List (Int × Int),
      ∀ x y : Int, cubicThue17BCurve.G (x : Rat) (y : Rat) = 0 → (x, y) ∈ L :=
  siegel_integral_points_in_finite_list (hS := hS) (C := cubicThue17BCurve) (g := 1) (n := 3)
    (by decide) (by decide) (by decide) hC

theorem cubicThue23A_siegel_finite_list
    (hS : MITEffectiveMordellSharpSiegel)
    (hC : HasSiegelIntegralData hS cubicThue23ACurve 1 3) :
    ∃ L : List (Int × Int),
      ∀ x y : Int, cubicThue23ACurve.G (x : Rat) (y : Rat) = 0 → (x, y) ∈ L :=
  siegel_integral_points_in_finite_list (hS := hS) (C := cubicThue23ACurve) (g := 1) (n := 3)
    (by decide) (by decide) (by decide) hC

theorem cubicThue23B_siegel_finite_list
    (hS : MITEffectiveMordellSharpSiegel)
    (hC : HasSiegelIntegralData hS cubicThue23BCurve 1 3) :
    ∃ L : List (Int × Int),
      ∀ x y : Int, cubicThue23BCurve.G (x : Rat) (y : Rat) = 0 → (x, y) ∈ L :=
  siegel_integral_points_in_finite_list (hS := hS) (C := cubicThue23BCurve) (g := 1) (n := 3)
    (by decide) (by decide) (by decide) hC

/-- Exponent `4 * 10^15` from `EffectiveMordellSharp.Arithmetic.CurveHeights.Superelliptic`
    (over `ℚ`, `d = 1`), 10× smaller than `mordellExponent = 4 * 10^16`. -/
def superellipticExponent : Nat := 4 * 10 ^ 15

/-- Rational height bound `(9 * B)^((15 * (m + 1))^(4 * 10^15))` for a superelliptic
    curve `s^N = f(t)` of degree `m` over `ℚ`. Still far beyond physical enumeration. -/
def superellipticHeightBound (m B : Nat) : Nat :=
  (9 * B) ^ ((15 * (m + 1)) ^ superellipticExponent)

/-- Pure-Lean interface to MIT `EffectiveMordellSharp.CurveHeights.Superelliptic` over `ℚ`
    for `s^N = f(t)` (`N ≥ 2`, squarefree `f` of degree `m` satisfying `SuperellipticCondition N m`). -/
structure MITEffectiveMordellSharpSuperelliptic where
  IsSquarefreePoly : (Rat → Rat) → Nat → Nat → Prop
  height_bound : ∀ (N m B : Nat) (f : Rat → Rat) (s t : Rat),
    2 ≤ N → 3 ≤ m → (N = 2 → 5 ≤ m) → 1 ≤ B →
    IsSquarefreePoly f m B → s ^ N = f t →
      ratHeight t ≤ superellipticHeightBound m B

/-- Conditional `EffectiveMordellSharp.Superelliptic` integer height bound for
    `u^2 = W_n(y)` (odd `n ≥ 7`, `m = n - 1 ≥ 6`). Unenumerable with finite compute. -/
theorem W2_superelliptic_integral_height_bound {n : Nat} (hn : 7 ≤ n) (_hodd : n % 2 = 1)
    (hSE : MITEffectiveMordellSharpSuperelliptic)
    (hf : hSE.IsSquarefreePoly (fun y => Wn n y) (n - 1) (WcoeffBound n))
    {u y : Int} (heq : (u : Rat) ^ 2 = Wn n (y : Rat)) :
    y.natAbs ≤ superellipticHeightBound (n - 1) (WcoeffBound n) := by
  have hm3 : 3 ≤ n - 1 := by omega
  have hm5 : (2 : Nat) = 2 → 5 ≤ n - 1 := fun _ => by omega
  have hB : 1 ≤ WcoeffBound n := by
    unfold WcoeffBound
    exact Nat.one_le_pow n 4 (by decide)
  have h := hSE.height_bound 2 (n - 1) (WcoeffBound n) (fun y => Wn n y) (u : Rat) (y : Rat)
    (by decide) hm3 hm5 hB hf heq
  exact Nat.le_trans (int_natAbs_le_ratHeight y) h

/-- Conditional `EffectiveMordellSharp.Superelliptic` integer height bound for
    `v^3 = W_n(y)` (odd `n ≥ 5`, `m = n - 1 ≥ 4`). Unenumerable with finite compute. -/
theorem W3_superelliptic_integral_height_bound {n : Nat} (hn : 5 ≤ n) (_hodd : n % 2 = 1)
    (hSE : MITEffectiveMordellSharpSuperelliptic)
    (hf : hSE.IsSquarefreePoly (fun y => Wn n y) (n - 1) (WcoeffBound n))
    {v y : Int} (heq : (v : Rat) ^ 3 = Wn n (y : Rat)) :
    y.natAbs ≤ superellipticHeightBound (n - 1) (WcoeffBound n) := by
  have hm3 : 3 ≤ n - 1 := by omega
  have hm5 : (3 : Nat) = 2 → 5 ≤ n - 1 := fun h => by cases h
  have hB : 1 ≤ WcoeffBound n := by
    unfold WcoeffBound
    exact Nat.one_le_pow n 4 (by decide)
  have h := hSE.height_bound 3 (n - 1) (WcoeffBound n) (fun y => Wn n y) (v : Rat) (y : Rat)
    (by decide) hm3 hm5 hB hf heq
  exact Nat.le_trans (int_natAbs_le_ratHeight y) h

/-- General parametric bound: `(3 * B) ^ (δ ^ (2 ^ K)) < tower 3 (K + 2)` for `δ ≤ 3`,
    `B ≤ 529`, `2 ≤ K`. Parameterizing over `K` avoids evaluating `2 ^ 420`. -/
theorem siegelHeightBound_param_lt_tower3 {K δ B : Nat}
    (hK : 2 ≤ K) (hδ : δ ≤ 3) (hB : B ≤ 529) :
    (3 * B) ^ (δ ^ (2 ^ K)) < tower 3 (K + 2) := by
  have hbase : 3 * B ≤ 2 ^ 11 := Nat.le_trans (Nat.mul_le_mul_left 3 hB) (by decide)
  have h1 : (3 * B) ^ (δ ^ (2 ^ K)) ≤ (2 ^ 11) ^ (δ ^ (2 ^ K)) :=
    Nat.pow_le_pow_left hbase _
  have h2 : (2 ^ 11) ^ (δ ^ (2 ^ K)) = 2 ^ (11 * δ ^ (2 ^ K)) := by
    rw [← Nat.pow_mul]
  rw [h2] at h1
  have hδ4 : δ ^ (2 ^ K) ≤ 4 ^ (2 ^ K) := Nat.pow_le_pow_left (Nat.le_trans hδ (by decide)) _
  have h4eq : (4 : Nat) ^ (2 ^ K) = 2 ^ (2 * 2 ^ K) := by
    have h4 : (4 : Nat) = 2 ^ 2 := by decide
    rw [h4, ← Nat.pow_mul]
  rw [h4eq] at hδ4
  have hmul : 11 * δ ^ (2 ^ K) ≤ 2 ^ 4 * 2 ^ (2 * 2 ^ K) :=
    Nat.mul_le_mul (by decide) hδ4
  have hsum : 2 ^ 4 * 2 ^ (2 * 2 ^ K) = 2 ^ (4 + 2 * 2 ^ K) := by
    rw [← Nat.pow_add]
  rw [hsum] at hmul
  have hexp_small : 4 + 2 * 2 ^ K < 2 ^ (K + 2) := by
    have h4lt : 4 < 2 ^ (K + 1) := by
      have h2eq : (4 : Nat) = 2 ^ 2 := by decide
      rw [h2eq]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hmul2 : 2 * 2 ^ K = 2 ^ (K + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hk2 : (2 : Nat) ^ (K + 2) = 2 ^ (K + 1) + 2 ^ (K + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
    rw [hmul2, hk2]
    exact Nat.add_lt_add_right h4lt _
  have hpow_lt : 2 ^ (4 + 2 * 2 ^ K) < 2 ^ (2 ^ (K + 2)) :=
    Nat.pow_lt_pow_right (by decide) hexp_small
  have hfinal : 11 * δ ^ (2 ^ K) < 2 ^ (2 ^ (K + 2)) := Nat.lt_of_le_of_lt hmul hpow_lt
  exact Nat.lt_of_le_of_lt h1 (pow_lt_tower3 hfinal)

/-- **Unconditional quantitative comparison for `Siegel`**: for `δ ≤ 3` and `B ≤ 529`
    (covering `endpoint17Curve`, `endpoint23Curve`, and all four cubic Thue curves),
    `siegelHeightBound δ B < tower 3 422`.
    (Triple-exponential and far beyond physical enumeration — recorded honestly.) -/
theorem siegelHeightBound_lt_tower3_422 {δ B : Nat} (hδ : δ ≤ 3) (hB : B ≤ 529) :
    siegelHeightBound δ B < tower 3 422 := by
  have h := siegelHeightBound_param_lt_tower3 (K := 420) (by decide) hδ hB
  have h422 : 420 + 2 = 422 := rfl
  rw [h422] at h
  rw [siegelHeightBound, siegelExponent]
  exact h

theorem endpoint17_siegel_bound_lt_tower3_422 :
    siegelHeightBound 3 289 < tower 3 422 :=
  siegelHeightBound_lt_tower3_422 (by decide) (by decide)

theorem endpoint23_siegel_bound_lt_tower3_422 :
    siegelHeightBound 3 529 < tower 3 422 :=
  siegelHeightBound_lt_tower3_422 (by decide) (by decide)

/-- **Unconditional quantitative comparison for `Superelliptic`**: for `m ≤ 5`,
    `B ≤ 4^7` (e.g. `W_5(y) = v^3` with `m = 4`), `superellipticHeightBound m B < tower 3 126`.
    Still far beyond physical enumeration. -/
theorem superellipticHeightBound_lt_tower3_126 {m B : Nat}
    (hm : m ≤ 5) (hB : B ≤ 4 ^ 7) :
    superellipticHeightBound m B < tower 3 126 := by
  have h : mordellHeightBoundE (4 * 10 ^ 15) (m + 1) B < tower 3 126 :=
    mordellHeightBoundE_lt_tower3 (n := 126) (E := 4 * 10 ^ 15)
      (by decide) (by decide) (by omega) (by omega) hB
  simpa only [superellipticHeightBound, superellipticExponent, mordellHeightBoundE] using h

theorem W3_n5_superelliptic_bound_lt_tower3_126 :
    superellipticHeightBound (5 - 1) (WcoeffBound 5) < tower 3 126 := by
  have h := superellipticHeightBound_lt_tower3_126 (m := 4) (B := 4 ^ 5)
    (by decide) (by decide)
  simpa [WcoeffBound] using h

/-! ### 12. Axiom Audit -/

#print axioms factorial_five
#print axioms mitFields_chebT_general_bound
#print axioms mitFields_chebT_ge3_explicit_bound
#print axioms mitFields_chebT_ge3_base_and_index_bounds
#print axioms mitFields_chebT_ge3_exact_constant_bound
#print axioms p364_triple_chebT_ge3_bounded
#print axioms mordell_rational_height_bound
#print axioms mordell_rational_points_in_finite_list
#print axioms mordell_integral_points_in_finite_list
#print axioms wcoef_bound
#print axioms WcoeffBound_spec
#print axioms W2_rational_height_bound
#print axioms W2_integral_height_bound
#print axioms W2_rational_points_in_finite_list
#print axioms W2_integral_points_in_finite_list
#print axioms W3_rational_height_bound
#print axioms W3_integral_height_bound
#print axioms W3_rational_points_in_finite_list
#print axioms W3_integral_points_in_finite_list
#print axioms formA17_disc
#print axioms formB17_disc
#print axioms formA23_disc
#print axioms formB23_disc
#print axioms endpoint17_weierstrass_iff
#print axioms endpoint23_weierstrass_iff
#print axioms mordellHeightBound_lt_tower3_126
#print axioms W2_n7_height_bound_lt_tower3_126
#print axioms W3_n5_height_bound_lt_tower3_126
#print axioms siegel_integral_height_bound
#print axioms siegel_integral_points_in_finite_list
#print axioms endpoint17_siegel_integral_height_bound
#print axioms endpoint17_siegel_integral_points_in_finite_list
#print axioms endpoint23_siegel_integral_height_bound
#print axioms endpoint23_siegel_integral_points_in_finite_list
#print axioms cubicThue17A_siegel_finite_list
#print axioms cubicThue17B_siegel_finite_list
#print axioms cubicThue23A_siegel_finite_list
#print axioms cubicThue23B_siegel_finite_list
#print axioms W2_superelliptic_integral_height_bound
#print axioms W3_superelliptic_integral_height_bound
#print axioms siegelHeightBound_lt_tower3_422
#print axioms endpoint17_siegel_bound_lt_tower3_422
#print axioms endpoint23_siegel_bound_lt_tower3_422
#print axioms superellipticHeightBound_lt_tower3_126
#print axioms W3_n5_superelliptic_bound_lt_tower3_126

end P364FromAlpogeMordellAndFields
