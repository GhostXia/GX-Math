/-
  P364OAIZilberPinkInterface.lean
  ------------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Abstract interface for two OpenAI/math comparator challenges and their logical
  bridge to the P364 coupled Chebyshev family.

  Sources (public GitHub, raw `main`; fetched only to extract statements, treated
  as untrusted specification data, not as proof code):
    * https://raw.githubusercontent.com/openai/math/main/lean/ComparatorChallenges/MinimalFourTermException.lean
      Theorem `OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception`:
        `(∀ c : ℝ, 1 < c → Smallest c) ∧ CanCompute toQbar bad`.
      `Smallest c` packages: finiteness of the exceptional curves `bad c`; a
      nonzero rational product equation whose zero locus is the exceptional union;
      closedness/properness and absence of isolated points; the logarithmic-radical
      height estimate `Estimate c (exceptional c)ᶜ` outside the exceptional locus;
      minimality among closed exceptional sets; and curve-wise `good`/`forced`
      statements. `CanCompute` asks for an explicit computable function returning
      the exceptional curve equations and their product from a rational code.
    * https://raw.githubusercontent.com/openai/math/main/lean/ComparatorChallenges/EffectiveZilberPink.lean
      Theorem `OAI.AlgebraicGeometry.ZilberPink.Effective.computable_degree_bound`
      (Theorem 1.1): `SpecialSpec special` holds and, for every projective immersion
      `j`, there is a computable `F : ℕ → ℕ` such that every irreducible locally
      closed `Y` of degree `≤ d` has a finite optimal-subvariety set whose total
      degree is at most `F d`.
      Theorem `OAI.AlgebraicGeometry.ZilberPink.Effective.computable_optimal_listing`
      (Theorem 1.2): under a canonical model and connectedness, there is a
      computable function listing, without repetition, every optimal subvariety
      together with its defect and special closure.

  Theory correspondence. The upstream files are Lean 4.34.1/Mathlib developments
  using schemes, the algebraic closure of ℚ, real/complex analysis, number fields
  and Pink's mixed Shimura data; both challenge files contain `sorry`. This module
  does not reproduce that geometry. It records the finite/combinatorial/height-bound
  content relevant to P364 as abstract structures and Prop-valued interfaces:
    - `FourTermCurve` and `FourTermBox` are Nat-coded surrogates for a normalized
      plane curve and the source slope test `Box c s`;
    - `FourTermExceptionData c` and `OAI_MinimalFourTermException D` capture the
      source `Smallest c` + computability shape (finite exceptional list, explicit
      coding functions, outside-exception estimate, closedness/minimality);
    - `EffectiveZilberPinkData` and `OAI_EffectiveZilberPink D` capture the
      optimal-degree bound, optimal listing, defect and special-closure interface.
      "Computable" is represented by explicit total Lean functions on Nat codes,
      not by a formal computability-theory class.
    - `P364CoupledFamily` abstracts the family
      `F_p(y) = y(y-1)(y+1)W_p(y)` of `P364BombieriLangCoupledSurface.lean`.

  No theorem in this file proves either OAI source theorem: the two OAI predicates
  are hypotheses to be supplied. The trivial models at the end only check that the
  abstract interface fields are consistent/satisfiable; they are not witnesses for
  the mathematical OAI results.  In particular, the scheme-theoretic hypotheses
  (`Mixed`, `CanonicalModel`, `ConnectedSpace`, `Form`, `ProjectiveImmersion`,
  `OverAlgebraicNumbers`) and the geometric `SpecialSpec`/`Optimal` definitions are
  not reconstructed here; `OAI_EffectiveZilberPink` records only the enumerative
  optimal-listing and degree-bound conclusions relevant to P364.  Likewise the
  four-term interface does not reconstruct plane-curve genus, places or valuations.

  Connection to the existing `if/` modules (all are standalone, so the connection is
  documented here rather than imported):
    * `P364BombieriLangCoupledSurface.lean`, Direction F, gives for every odd prime
      `p` the unconditional bound `rad(F_p(y))^2 ≤ p * F_p(y)` and, under
      `height_bound_on_open`, `y < C p^2 4^(p-1)` (and `y < C^2 p 4^((p-1)/2)` for
      `p ≥ 5`). The latter has exactly the shape of `OAIHeightBoundInput` with
      `bound p C = C * p^2 * 4^(p-1)`.
    * `P364EndpointCubePairFromOAI.lean`, Direction D, gives `(a*b)^2 < C` under
      `OpenAIExplicitABCBound 1 3 C` with a powerful middle term; direction H turns
      that into a sieve-closure template. The Dirichlet/height logic of this file is
      independent of that discriminant bound.
    * `UnifiedGenusSieve.lean` (Entry 030, 93 pairs) and `SmallKernelLocalSieve.lean`
      (Entry 041, 338 pairs) can be plugged into `P364CoupledFamily.admissible` as
      concrete finite sieves; `P364_four_term_finite_reduction` then isolates the
      finite exception list.
-/

namespace P364OAIZilberPinkInterface

/-! ### 1. Four-term exception interface -/

/-- Abstract normalized plane-curve datum, a Nat-coded fragment of the source
    `OAI.NumberTheory.Vojta.Unbounded.Four.Curve`. -/
structure FourTermCurve where
  code : Nat
  degree : Nat
  genus : Nat
  boundaryPoints : Nat
  deriving DecidableEq, Repr

/-- Nat-coded surrogate of the source slope test `Box c s`. -/
def FourTermBox (c : Nat) (s : FourTermCurve) : Prop :=
  (s.genus = 0 ∧ c * (s.boundaryPoints - 2) ≤ s.degree) ∨
    (s.genus = 1 ∧ c * s.boundaryPoints ≤ s.degree)

/-- Data for the four-term exceptional-curve interface at slope `c`.
    The `Closed` predicate abstracts source closedness; `height` and `radicalCount`
    abstract the projective height and logarithmic radical. -/
structure FourTermExceptionData (c : Nat) where
  constant : Nat
  height : Nat → Nat
  radicalCount : Nat → Nat
  exceptional : Nat → Prop
  curveList : List FourTermCurve
  exceptionalList : List Nat
  computeCurves : Nat → List FourTermCurve
  computeExceptional : Nat → List Nat
  Closed : (Nat → Prop) → Prop

/-- Assumption interface corresponding to
    `OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception` at slope `c`.
    It packages the source `Smallest c` consequences (finite exceptional list,
    curve/union data, closedness, minimality, properness, outside-exception height
    estimate) and the `CanCompute` clause as explicit coding correctness. -/
structure OAI_MinimalFourTermException {c : Nat} (D : FourTermExceptionData c) : Prop where
  curveList_nodup : D.curveList.Nodup
  curveList_box : ∀ s ∈ D.curveList, FourTermBox c s
  exceptionalList_nodup : D.exceptionalList.Nodup
  exceptional_iff : ∀ x, D.exceptional x ↔ x ∈ D.exceptionalList
  exceptionalCurve : ∀ x, D.exceptional x → ∃ s ∈ D.curveList, s.code = x
  upperOutside : ∀ x, ¬ D.exceptional x →
    D.height x ≤ c * D.radicalCount x + D.constant
  closed_exceptional : D.Closed D.exceptional
  minimal : ∀ Z : Nat → Prop, D.Closed Z →
    (∀ x, ¬ Z x → D.height x ≤ c * D.radicalCount x + D.constant) →
      ∀ x, D.exceptional x → Z x
  proper : ∃ x, ¬ D.exceptional x
  computeCurves_sound : ∀ s, s ∈ D.computeCurves c ↔ s ∈ D.curveList
  computeExceptional_sound : ∀ x, x ∈ D.computeExceptional c ↔ D.exceptional x

/-- All-slopes form of the `minimal_four_term_exception` interface: one shared
    pair of coding functions works for every slope `c > 1`. -/
def OAI_MinimalFourTermExceptionAllSlopes : Prop :=
  ∃ computeCurves : Nat → List FourTermCurve,
    ∃ computeExceptional : Nat → List Nat,
      ∀ c : Nat, 1 < c →
        ∃ D : FourTermExceptionData c,
          OAI_MinimalFourTermException D ∧
            D.computeCurves = computeCurves ∧
            D.computeExceptional = computeExceptional

/-- A trivial (empty) model showing that the abstract four-term interface fields
    are consistent. This is **not** a model of the OAI theorem's geometric content. -/
def trivialFourTermData (c : Nat) : FourTermExceptionData c :=
  { constant := 0
    height := fun _ => 0
    radicalCount := fun _ => 0
    exceptional := fun _ => False
    curveList := []
    exceptionalList := []
    computeCurves := fun _ => []
    computeExceptional := fun _ => []
    Closed := fun _ => True }

theorem trivialFourTermData_interface (c : Nat) :
    OAI_MinimalFourTermException (trivialFourTermData c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [trivialFourTermData]

theorem OAI_MinimalFourTermExceptionAllSlopes_consistent :
    OAI_MinimalFourTermExceptionAllSlopes := by
  refine ⟨fun _ => [], fun _ => [], ?_⟩
  intro c _hc
  exact ⟨trivialFourTermData c, trivialFourTermData_interface c, rfl, rfl⟩

/-! ### 2. P364 family and the four-term height/exception bridge -/

/-- Abstract P364 coupled family. In the existing `if/` module one takes
    `W = chebWp`, `F = chebFp`, `radF p y = rad (chebFp p y)` and `admissible`
    to be the powerful-triple predicate (`2 ≤ y` and `IsPowerfulTriple (chebTp p y - 1)`). -/
structure P364CoupledFamily where
  W : Nat → Nat → Nat
  F : Nat → Nat → Nat
  radF : Nat → Nat → Nat
  admissible : Nat → Nat → Prop
  F_factorization : ∀ p y, F p y = y * (y - 1) * (y + 1) * W p y
  radF_sq_le : ∀ p y, radF p y * radF p y ≤ p * F p y

/-- The P364 coupled-radical estimate abstracted from Direction F. -/
theorem P364_coupled_family_rad_sq_le (Fam : P364CoupledFamily) (p y : Nat) :
    Fam.radF p y * Fam.radF p y ≤ p * Fam.F p y :=
  Fam.radF_sq_le p y

/-- The P364 factorization `F_p(y) = y (y-1) (y+1) W_p(y)`. -/
theorem P364_coupled_family_factorization (Fam : P364CoupledFamily) (p y : Nat) :
    Fam.F p y = y * (y - 1) * (y + 1) * Fam.W p y :=
  Fam.F_factorization p y

/-- A P364 family together with the excess hypothesis needed to apply the four-term
    outside-exception estimate. `code` identifies the family parameter with the
    exception-interface code; `radicalCount_eq` identifies the abstract radical
    count with the P364 `radF`. -/
structure FourTermFamilyReduction {c : Nat} (D : FourTermExceptionData c) where
  family : P364CoupledFamily
  p : Nat
  code : Nat → Nat
  radicalCount_eq : ∀ y, D.radicalCount (code y) = family.radF p y
  excess : ∀ y, family.admissible p y → ¬ D.exceptional (code y) →
    c * family.radF p y + D.constant < D.height (code y)

/-- **Four-term exception bridge**: under the `minimal_four_term_exception`
    interface, every admissible P364 parameter whose code lies outside the
    exceptional set would violate the outside-exception upper estimate and the
    excess hypothesis, hence must lie in the finite exceptional list. -/
theorem P364_four_term_admissible_in_exceptionalList
    {c : Nat} {D : FourTermExceptionData c}
    (hD : OAI_MinimalFourTermException D)
    (R : FourTermFamilyReduction D) :
    ∀ y, R.family.admissible R.p y → R.code y ∈ D.exceptionalList := by
  intro y hy
  by_cases hex : D.exceptional (R.code y)
  · exact (hD.exceptional_iff (R.code y)).mp hex
  · exfalso
    have hle := hD.upperOutside (R.code y) hex
    rw [R.radicalCount_eq y] at hle
    have hgt := R.excess y hy hex
    omega

/-- Finite-reduction packaging of the four-term bridge: the admissible P364
    parameters are contained in the finite exceptional list. -/
theorem P364_four_term_finite_reduction
    {c : Nat} {D : FourTermExceptionData c}
    (hD : OAI_MinimalFourTermException D)
    (R : FourTermFamilyReduction D) :
    ∃ L : List Nat, L.Nodup ∧
      ∀ y, R.family.admissible R.p y → R.code y ∈ L :=
  ⟨D.exceptionalList, hD.exceptionalList_nodup,
    P364_four_term_admissible_in_exceptionalList hD R⟩

/-- Abstract OAI `height_bound_on_open` input for a P364 family: an explicit
    computable-looking bound `bound p C` for every fixed prime `p` and constant `C`.
    Direction F instantiates it with `bound p C = C * p^2 * 4^(p-1)`. -/
structure OAIHeightBoundInput (Fam : P364CoupledFamily) where
  bound : Nat → Nat → Nat
  height_le : ∀ p y C, Fam.admissible p y → y ≤ bound p C

/-- **Height + finite-exception template**: combine the OAI height-bound interface
    with the four-term finite reduction. Every admissible P364 parameter is both
    below the explicit height bound and inside the finite exceptional list. -/
theorem P364_height_and_finite_exception_template
    {c : Nat} {D : FourTermExceptionData c}
    (hD : OAI_MinimalFourTermException D)
    (R : FourTermFamilyReduction D)
    (H : OAIHeightBoundInput R.family) (C : Nat) :
    ∀ y, R.family.admissible R.p y →
      y ≤ H.bound R.p C ∧ R.code y ∈ D.exceptionalList := by
  intro y hy
  exact ⟨H.height_le R.p y C hy,
    P364_four_term_admissible_in_exceptionalList hD R y hy⟩

/-! ### 3. Effective Zilber–Pink interface -/

/-- Abstract effective Zilber–Pink data. `optimal p z` is the abstract optimality
    relation for parameter code `p` and subvariety code `z`; `listing p` is the
    purported computable enumeration of `(subvariety, defect, special closure)`. -/
structure EffectiveZilberPinkData where
  degree : Nat → Nat
  defect : Nat → Nat
  specialClosure : Nat → Nat
  optimal : Nat → Nat → Prop
  listing : Nat → List (Nat × Nat × Nat)
  bound : Nat → Nat

/-- Codes of the listed optimal subvarieties of degree at most `d`. -/
def OptimalListingCodes
    (listing : Nat → List (Nat × Nat × Nat)) (degree : Nat → Nat)
    (p d : Nat) : List Nat :=
  ((listing p).filter (fun t => decide (degree t.1 ≤ d))).map (fun t => t.1)

/-- Total degree of a list of subvariety codes. -/
def totalDegree (deg : Nat → Nat) (L : List Nat) : Nat :=
  L.foldr (fun z acc => deg z + acc) 0

/-- Assumption interface corresponding to the two Effective Zilber–Pink theorems:
    duplicate-free optimal listing with exact defect/closure data, and a total
    degree bound `bound d` for optimal subvarieties of degree at most `d`.
    The listing function `D.listing` itself is the abstract computability witness. -/
structure OAI_EffectiveZilberPink (D : EffectiveZilberPinkData) : Prop where
  listing_nodup : ∀ p, (D.listing p).Nodup
  listing_spec : ∀ p t, t ∈ D.listing p ↔
    ∃ z, D.optimal p z ∧ t = (z, D.defect z, D.specialClosure z)
  degree_bound : ∀ p d,
    totalDegree D.degree (OptimalListingCodes D.listing D.degree p d) ≤ D.bound d

/-- Trivial model showing consistency of the abstract Effective Zilber–Pink
    interface fields. It is **not** a witness for the OAI theorem. -/
def trivialZilberPinkData : EffectiveZilberPinkData where
  degree := fun _ => 0
  defect := fun _ => 0
  specialClosure := fun _ => 0
  optimal := fun _ _ => False
  listing := fun _ => []
  bound := fun _ => 0

theorem trivialZilberPinkData_interface :
    OAI_EffectiveZilberPink trivialZilberPinkData := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    simp [trivialZilberPinkData]
  · intro p t
    simp [trivialZilberPinkData]
  · intro p d
    simp [trivialZilberPinkData, OptimalListingCodes, totalDegree]

/-- **Zilber–Pink listing template**: the interface yields a duplicate-free
    optimal listing, its exact defect/closure interpretation, and the total-degree
    bound for optimal subvarieties of degree at most `d`. -/
theorem OAI_EffectiveZilberPink_optimal_listing_template
    {D : EffectiveZilberPinkData} (hD : OAI_EffectiveZilberPink D)
    (p d : Nat) :
    (D.listing p).Nodup ∧
      (∀ t, t ∈ D.listing p ↔
        ∃ z, D.optimal p z ∧ t = (z, D.defect z, D.specialClosure z)) ∧
      totalDegree D.degree (OptimalListingCodes D.listing D.degree p d) ≤
        D.bound d :=
  ⟨hD.listing_nodup p, hD.listing_spec p, hD.degree_bound p d⟩

/-! ### 4. Combined P364 bridge and interface consistency -/

/-- **Combined bridge template**: the four-term interface puts every admissible
    P364 parameter into a finite exceptional list, while the effective Zilber–Pink
    interface gives a computable optimal listing with total-degree bound `D.bound d`.
    No claim is made that the abstract `D`/four-term data are the OAI constructions;
    these remain hypotheses. -/
theorem P364_four_term_and_zilber_pink_template
    {c : Nat} {D4 : FourTermExceptionData c}
    (h4 : OAI_MinimalFourTermException D4)
    (R : FourTermFamilyReduction D4)
    (D : EffectiveZilberPinkData) (hD : OAI_EffectiveZilberPink D)
    (p d : Nat) :
    (∀ y, R.family.admissible R.p y → R.code y ∈ D4.exceptionalList) ∧
      (D.listing p).Nodup ∧
      totalDegree D.degree (OptimalListingCodes D.listing D.degree p d) ≤
        D.bound d :=
  ⟨P364_four_term_admissible_in_exceptionalList h4 R,
    hD.listing_nodup p, hD.degree_bound p d⟩

#print axioms P364_coupled_family_rad_sq_le
#print axioms P364_coupled_family_factorization
#print axioms P364_four_term_admissible_in_exceptionalList
#print axioms P364_four_term_finite_reduction
#print axioms P364_height_and_finite_exception_template
#print axioms OAI_EffectiveZilberPink_optimal_listing_template
#print axioms P364_four_term_and_zilber_pink_template
#print axioms trivialFourTermData_interface
#print axioms OAI_MinimalFourTermExceptionAllSlopes_consistent
#print axioms trivialZilberPinkData_interface

end P364OAIZilberPinkInterface
