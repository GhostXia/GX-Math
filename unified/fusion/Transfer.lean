import fusion.Choice
import fusion.Reachability
import fusion.SignedEnergy

/- Project G: Cross-system structural transfer between concrete and abstract systems.
   Separates success lifting (abstract → concrete), obstruction pullback
   (concrete → abstract simulation), executable policy lifting (A/C), rank-descent
   transfer (F), and signed-energy local-witness transfer (D/E). -/
namespace Unified.Transfer

open Unified.Reachability (Reach Closed Blocked BReach BClosed DynRoute
  ranked_descent_bound breach_iff_bclosed)
open GXMath.Unified.Robust (sumL innerD)

section BudgetedTransfer

variable {Sc Sa : Type}

/-- Backward/lifting morphism for transferring budgeted reachability from an
    abstract system `(Sa, step_a, cost_a, goal_a)` to a concrete system
    `(Sc, step_c, cost_c, goal_c)` with uniform cost multiplier `cScale`. -/
structure LiftMorphism
    (stepC : Sc → Sc → Prop) (costC : Sc → Sc → Nat) (goalC : Sc → Prop)
    (stepA : Sa → Sa → Prop) (costA : Sa → Sa → Nat) (goalA : Sa → Prop) where
  φ : Sc → Sa
  cScale : Nat
  goal_reflect : ∀ s, goalA (φ s) → goalC s
  step_lift : ∀ s a', stepA (φ s) a' →
    ∃ s', φ s' = a' ∧ stepC s s' ∧ costC s s' ≤ cScale * costA (φ s) a'

/-- Lift an abstract budgeted route to a concrete budgeted route with cost at most
    `m.cScale * B` and the exact same step count `n`. -/
theorem lift_breach
    {stepC : Sc → Sc → Prop} {costC : Sc → Sc → Nat} {goalC : Sc → Prop}
    {stepA : Sa → Sa → Prop} {costA : Sa → Sa → Nat} {goalA : Sa → Prop}
    (m : LiftMorphism stepC costC goalC stepA costA goalA)
    {s₀ : Sc} {k n B : Nat} (hle : k ≤ B)
    (r : BReach stepA costA goalA (m.φ s₀) k n) :
    ∃ k', k' ≤ m.cScale * B ∧ BReach stepC costC goalC s₀ k' n := by
  have go : ∀ {a j t} {s : Sc}, m.φ s = a → BReach stepA costA goalA a j t →
      ∃ j', j' ≤ m.cScale * j ∧ BReach stepC costC goalC s j' t := by
    intro a j t s hs hr
    induction hr generalizing s with
    | stop hg => exact ⟨0, Nat.zero_le _, .stop (m.goal_reflect s (hs ▸ hg))⟩
    | @step x y j' t' hxy _ ih =>
      subst hs
      obtain ⟨s', hs', hstep, hcost⟩ := m.step_lift s y hxy
      obtain ⟨k', hk', tail⟩ := ih hs'
      refine ⟨k' + costC s s', ?_, .step hstep tail⟩
      have hmul : m.cScale * (j' + costA (m.φ s) y) =
          m.cScale * j' + m.cScale * costA (m.φ s) y := Nat.mul_add _ _ _
      rw [hmul]
      exact Nat.add_le_add hk' (hs' ▸ hcost)
  obtain ⟨k', hk', cr⟩ := go rfl r
  exact ⟨k', Nat.le_trans hk' (Nat.mul_le_mul_left m.cScale hle), cr⟩

/-- Unbudgeted corollary: lift abstract reachability to concrete reachability. -/
theorem lift_reach
    {stepC : Sc → Sc → Prop} {goalC : Sc → Prop}
    {stepA : Sa → Sa → Prop} {goalA : Sa → Prop}
    (φ : Sc → Sa)
    (goal_reflect : ∀ s, goalA (φ s) → goalC s)
    (step_lift : ∀ s a', stepA (φ s) a' → ∃ s', φ s' = a' ∧ stepC s s')
    {s₀ : Sc} {n : Nat} (r : Reach stepA goalA (φ s₀) n) :
    Reach stepC goalC s₀ n := by
  have go : ∀ {a t} {s : Sc}, φ s = a → Reach stepA goalA a t → Reach stepC goalC s t := by
    intro a t s hs hr
    induction hr generalizing s with
    | stop hg => exact .stop (goal_reflect s (hs ▸ hg))
    | @step x y t' hxy _ ih =>
      subst hs
      obtain ⟨s', hs', hstep⟩ := step_lift s y hxy
      exact .step hstep (ih hs')
  exact go rfl r

/-- Forward simulation morphism (concrete → abstract) used to pull back
    obstructions and impossibility results from abstract to concrete systems. -/
structure SimMorphism
    (stepC : Sc → Sc → Prop) (costC : Sc → Sc → Nat) (goalC : Sc → Prop)
    (stepA : Sa → Sa → Prop) (costA : Sa → Sa → Nat) (goalA : Sa → Prop) where
  φ : Sc → Sa
  goal_preserve : ∀ s, goalC s → goalA (φ s)
  step_sim : ∀ s s', stepC s s' →
    stepA (φ s) (φ s') ∧ costA (φ s) (φ s') ≤ costC s s'

/-- Simulate a concrete budgeted route in the abstract system without increasing cost. -/
theorem sim_breach
    {stepC : Sc → Sc → Prop} {costC : Sc → Sc → Nat} {goalC : Sc → Prop}
    {stepA : Sa → Sa → Prop} {costA : Sa → Sa → Nat} {goalA : Sa → Prop}
    (m : SimMorphism stepC costC goalC stepA costA goalA)
    {s₀ : Sc} {k n : Nat} (r : BReach stepC costC goalC s₀ k n) :
    ∃ k', k' ≤ k ∧ BReach stepA costA goalA (m.φ s₀) k' n := by
  induction r with
  | stop hg => exact ⟨0, Nat.zero_le _, .stop (m.goal_preserve _ hg)⟩
  | @step x y j t hxy _ ih =>
    obtain ⟨hstep, hcost⟩ := m.step_sim x y hxy
    obtain ⟨k', hk', tail⟩ := ih
    exact ⟨k' + costA (m.φ x) (m.φ y), Nat.add_le_add hk' hcost, .step hstep tail⟩

/-- Pull back unbudgeted closed-set blocking from an abstract system to a concrete one. -/
theorem pullback_closed
    {stepC : Sc → Sc → Prop} {goalC : Sc → Prop}
    {stepA : Sa → Sa → Prop} {goalA : Sa → Prop}
    (φ : Sc → Sa)
    (goal_preserve : ∀ s, goalC s → goalA (φ s))
    (step_sim : ∀ s s', stepC s s' → stepA (φ s) (φ s'))
    {initC : Sc → Prop} {CA : Sa → Prop}
    (hinit : ∀ s, initC s → CA (φ s))
    (hclosed : Closed stepA CA)
    (hmiss : ∀ a, CA a → ¬ goalA a) :
    Blocked stepC initC goalC :=
  ⟨fun s => CA (φ s), hinit,
    fun s s' hs hst => hclosed (φ s) (φ s') hs (step_sim s s' hst),
    fun s hs hg => hmiss (φ s) hs (goal_preserve s hg)⟩

/-- Impossibility transfer for budgeted reachability: if the abstract system cannot
    reach `goalA` within budget `B` from `m.φ s₀`, neither can the concrete system
    reach `goalC` within budget `B` from `s₀`. -/
theorem transfer_breach_impossibility
    {stepC : Sc → Sc → Prop} {costC : Sc → Sc → Nat} {goalC : Sc → Prop}
    {stepA : Sa → Sa → Prop} {costA : Sa → Sa → Nat} {goalA : Sa → Prop}
    (m : SimMorphism stepC costC goalC stepA costA goalA)
    {s₀ : Sc} {B : Nat}
    (himp : ¬ ∃ k n, k ≤ B ∧ BReach stepA costA goalA (m.φ s₀) k n) :
    ¬ ∃ k n, k ≤ B ∧ BReach stepC costC goalC s₀ k n := by
  rintro ⟨k, n, hk, cr⟩
  obtain ⟨k', hk', ar⟩ := sim_breach m cr
  exact himp ⟨k', n, Nat.le_trans hk' hk, ar⟩

/-- Pull back a downward-monotone abstract `BClosed` invariant to a concrete `BClosed` invariant. -/
theorem pullback_bclosed
    {stepC : Sc → Sc → Prop} {costC : Sc → Sc → Nat} {goalC : Sc → Prop}
    {stepA : Sa → Sa → Prop} {costA : Sa → Sa → Nat} {goalA : Sa → Prop}
    (m : SimMorphism stepC costC goalC stepA costA goalA)
    {CA : Sa → Nat → Prop}
    (hmono : ∀ a r₁ r₂, r₁ ≤ r₂ → CA a r₂ → CA a r₁)
    (hclosed : BClosed stepA costA CA)
    (hmiss : ∀ a rem, CA a rem → ¬ goalA a) :
    BClosed stepC costC (fun s rem => CA (m.φ s) rem) ∧
    (∀ s rem, CA (m.φ s) rem → ¬ goalC s) := by
  refine ⟨fun s s' rem hs hst hcost => ?_, fun s rem hs hg => hmiss _ _ hs (m.goal_preserve s hg)⟩
  obtain ⟨ha, hca⟩ := m.step_sim s s' hst
  have hstep := hclosed (m.φ s) (m.φ s') rem hs ha (Nat.le_trans hca hcost)
  exact hmono (m.φ s') (rem - costC s s') (rem - costA (m.φ s) (m.φ s'))
    (Nat.sub_le_sub_left hca rem) hstep

end BudgetedTransfer

section DynamicsTransfer

variable {Sc Sa : Type}

/-- Lifting morphism for non-ergodic dynamics (Part F), preserving default steps and
    lifting controlled interventions exactly. -/
structure DynLiftMorphism
    (dfltC : Sc → Sc) (intC : Sc → Sc → Prop) (goalC : Sc → Prop)
    (dfltA : Sa → Sa) (intA : Sa → Sa → Prop) (goalA : Sa → Prop) where
  φ : Sc → Sa
  dflt_comm : ∀ s, φ (dfltC s) = dfltA (φ s)
  act_lift : ∀ s b, intA (φ s) b → ∃ s', φ s' = b ∧ intC s s'
  goal_reflect : ∀ s, goalA (φ s) → goalC s

/-- Transfer an abstract dynamic route to a concrete one with identical intervention
    count `k` and total step count `steps`. -/
theorem transfer_dynRoute
    {dfltC : Sc → Sc} {intC : Sc → Sc → Prop} {goalC : Sc → Prop}
    {dfltA : Sa → Sa} {intA : Sa → Sa → Prop} {goalA : Sa → Prop}
    (m : DynLiftMorphism dfltC intC goalC dfltA intA goalA)
    {s₀ : Sc} {k steps : Nat}
    (r : DynRoute dfltA intA goalA (m.φ s₀) k steps) :
    DynRoute dfltC intC goalC s₀ k steps := by
  have go : ∀ {a j t} {s : Sc}, m.φ s = a →
      DynRoute dfltA intA goalA a j t → DynRoute dfltC intC goalC s j t := by
    intro a j t s hs hr
    induction hr generalizing s with
    | stop hg => exact .stop (m.goal_reflect s (hs ▸ hg))
    | drift _ ih => exact .drift (ih (by rw [m.dflt_comm, hs]))
    | @act x y j' t' hxy _ ih =>
      subst hs
      obtain ⟨s', hs', hact⟩ := m.act_lift s y hxy
      exact .act hact (ih hs')
  exact go rfl r

/-- Transfer a rank-descent rule from an abstract system to a concrete system,
    preserving both the intervention cap and the `(rank + 1) * L + rank` step bound. -/
theorem transfer_ranked_descent
    {dfltC : Sc → Sc} {intC : Sc → Sc → Prop} {goalC : Sc → Prop}
    {dfltA : Sa → Sa} {intA : Sa → Sa → Prop} {goalA : Sa → Prop}
    (m : DynLiftMorphism dfltC intC goalC dfltA intA goalA)
    (AA : Sa → Prop) (rankA : Sa → Nat) (L : Nat) {s₀ : Sc} (init : AA (m.φ s₀))
    (rule : ∀ a, AA a →
      (∃ u ≤ L, goalA (Unified.Reachability.iter dfltA u a)) ∨
      (∃ u ≤ L, ∃ b, intA (Unified.Reachability.iter dfltA u a) b ∧ AA b ∧ rankA b < rankA a)) :
    ∃ k steps, k ≤ rankA (m.φ s₀) ∧ steps ≤ (rankA (m.φ s₀) + 1) * L + rankA (m.φ s₀) ∧
      DynRoute dfltC intC goalC s₀ k steps := by
  obtain ⟨k, steps, hk, hs, ar⟩ :=
    ranked_descent_bound dfltA intA goalA AA rankA L init rule
  exact ⟨k, steps, hk, hs, transfer_dynRoute m ar⟩

end DynamicsTransfer

section ChoiceTransfer

variable {Wc Wa Ac Aa Yc Ya : Type}

/-- Transfer morphism for partial-observation common choice and executable policies (A/C). -/
structure ChoiceMorphism
    (actsC : List Ac) (SC : Wc → Ac → Prop) (RC : Yc → Wc → Prop)
    (actsA : List Aa) (SA : Wa → Aa → Prop) (RA : Ya → Wa → Prop) where
  φ : Wc → Wa
  ψ : Yc → Ya
  lift : Aa → Ac
  read_compat : ∀ yc wc, RC yc wc → RA (ψ yc) (φ wc)
  act_mem : ∀ aa ∈ actsA, lift aa ∈ actsC
  success_reflect : ∀ wc aa, SA (φ wc) aa → SC wc (lift aa)

/-- Transfer existence of a common action across every fiber from abstract to concrete. -/
theorem transfer_common_choice
    {actsC : List Ac} {SC : Wc → Ac → Prop} {RC : Yc → Wc → Prop}
    {actsA : List Aa} {SA : Wa → Aa → Prop} {RA : Ya → Wa → Prop}
    (m : ChoiceMorphism actsC SC RC actsA SA RA)
    (hall : ∀ ya, Choice.Common actsA SA (RA ya)) :
    ∀ yc, Choice.Common actsC SC (RC yc) := by
  intro yc
  obtain ⟨aa, haa, ok⟩ := hall (m.ψ yc)
  exact ⟨m.lift aa, m.act_mem aa haa,
    fun wc hwc => m.success_reflect wc aa (ok (m.φ wc) (m.read_compat yc wc hwc))⟩

/-- Transfer an executable policy `gA : Ya → Aa` directly to `gC yc := m.lift (gA (m.ψ yc))`:
    the same reading always produces the same lifted action, succeeding on all compatible worlds. -/
theorem transfer_executable_policy
    {actsC : List Ac} {SC : Wc → Ac → Prop} {RC : Yc → Wc → Prop}
    {actsA : List Aa} {SA : Wa → Aa → Prop} {RA : Ya → Wa → Prop}
    (m : ChoiceMorphism actsC SC RC actsA SA RA)
    (gA : Ya → Aa)
    (hgA : ∀ ya, gA ya ∈ actsA ∧ ∀ wa, RA ya wa → SA wa (gA ya)) :
    let gC : Yc → Ac := fun yc => m.lift (gA (m.ψ yc))
    ∀ yc, gC yc ∈ actsC ∧ ∀ wc, RC yc wc → SC wc (gC yc) := by
  intro gC yc
  obtain ⟨hmem, hok⟩ := hgA (m.ψ yc)
  exact ⟨m.act_mem _ hmem,
    fun wc hwc => m.success_reflect wc _ (hok (m.φ wc) (m.read_compat yc wc hwc))⟩

/-- Reverse direction for transferring conflicts / impossibility:
    if a concrete action projection lands in an abstract conflict on `FC`,
    then no common concrete action exists on `FC`. -/
theorem transfer_choice_impossibility
    {actsC : List Ac} {SC : Wc → Ac → Prop} {FC : Wc → Prop}
    {actsA : List Aa} {SA : Wa → Aa → Prop}
    (φ : Wc → Wa) (proj : Ac → Aa)
    (hact : ∀ ac ∈ actsC, proj ac ∈ actsA)
    (hpres : ∀ wc ac, SC wc ac → SA (φ wc) (proj ac))
    {UC : List Wc} (hsub : ∀ wc ∈ UC, FC wc)
    (hconf : Choice.Conflict actsA SA (UC.map φ)) :
    ¬ Choice.Common actsC SC FC := by
  rintro ⟨ac, hac, ok⟩
  obtain ⟨wa, hwa, hfail⟩ := hconf (proj ac) (hact ac hac)
  obtain ⟨wc, hwc, rfl⟩ := List.mem_map.mp hwa
  exact hfail (hpres wc ac (ok wc (hsub wc hwc)))

end ChoiceTransfer

section EnergyTransfer

variable {ι α : Type}

/-- Transfer a robust signed-energy lower bound from an abstract system (D) to a
    concrete local-witness extraction problem (E), preserving the existential quantifier. -/
theorem transfer_signed_local_witness
    (DA : List ι) (YA ZA GA LA vA : ι → Int) (EA m : Int)
    (PC : List α) (fC : α → Int) (WitnessC : α → Prop) (ToutC : Int)
    (hdecomp : ∀ x ∈ DA, YA x = ZA x + GA x + LA x)
    (hker : innerD DA vA GA = 0)
    (hL2 : GXMath.Unified.Robust.normSqD DA LA ≤ EA)
    (hM : m < innerD DA vA YA)
    (hmargin : GXMath.Unified.Robust.normSqD DA vA * EA <
      (innerD DA vA YA - m) * (innerD DA vA YA - m))
    (hmono : innerD DA vA ZA ≤ sumL PC fC + ToutC)
    (hleak : ToutC ≤ m)
    (hwit : ∀ x ∈ PC, 0 < fC x → WitnessC x) :
    ∃ x ∈ PC, 0 < fC x ∧ WitnessC x := by
  have hsep := SignedEnergy.signed_separation_from_robust DA YA ZA GA LA vA EA m
    hdecomp hker hL2 hM hmargin
  have hpos := (SignedEnergy.local_pos_of_leakage_bound rfl
    (by omega : m + 1 ≤ sumL PC fC + ToutC) hleak (by omega : m < m + 1)).2
  exact SignedEnergy.exists_local_witness_of_sum_pos PC fC WitnessC hwit hpos

end EnergyTransfer

end Unified.Transfer
