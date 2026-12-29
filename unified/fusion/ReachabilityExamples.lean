import fusion.Reachability
import fusion.Choice
import fusion.Unified
import fusion.FiniteSwitching
import fusion.Reseeding

/- Instantiations of `Unified.Reachability`:
   1. Arithmetic corollaries recovering `FiniteSwitching` and the graph core of `Unified.closure_duality`.
   2. Part B boundary witnesses (empty init, zero-cost cycle, default cycle with exit, closed failing set).
   3. Part F arithmetic regressions (`94`, `128`, `6142`) and a bridge to Round 1 `Choice`.
   4. A non-arithmetic locked-cycle path-switching system inspired by ProofMesh `L-erdos-p583`. -/
namespace Unified.Reachability.Examples

open MultiOrbitSiphonDynamics (InOddPrimes crnEdge crnEdge_preserves_oddPrimes)
open ReflectionDescentDynamics (psiN iterPsi gpf_isPrime gpf_dvd)
open NonErgodicParityDynamics (isPrimeB isPrimeB_eq_true_iff)
open CycleReflection (Reflects)
open FiniteSwitching (Route cost closed6142)

section ArithmeticCorollaries

theorem iterPsi_eq_iter (N u a : Nat) : iterPsi N u a = iter (psiN N) u a := by
  induction u generalizing a with
  | zero => rfl
  | succ u ih => exact ih (psiN N a)

theorem route_iff_reach (N : Nat) (goal : Nat → Prop) (p : Nat) :
    (∃ k, Route N goal p k) ↔ (∃ n, Reach (crnEdge N) goal p n) := by
  constructor
  · rintro ⟨k, r⟩
    induction r with
    | stop hg => exact ⟨0, .stop hg⟩
    | step e _ ih =>
      obtain ⟨n, rn⟩ := ih
      exact ⟨n + 1, .step e rn⟩
  · rintro ⟨n, r⟩
    induction r with
    | stop hg => exact ⟨0, .stop hg⟩
    | step e _ ih =>
      obtain ⟨k, rk⟩ := ih
      exact ⟨k + cost N _ _, .step e rk⟩

/-- Derive `FiniteSwitching.reachable_iff` as a corollary of `reach_from_iff_closed`. -/
theorem finiteSwitching_reachable_iff_corollary (N : Nat) (goal : Nat → Prop) (p : Nat) :
    (∃ k, Route N goal p k) ↔ ¬ FiniteSwitching.Blocked N goal p := by
  rw [route_iff_reach, reach_from_iff_closed]
  constructor
  · intro hall ⟨S, hs, hmiss, hclosed⟩
    obtain ⟨a, ha, hg⟩ := hall S hs hclosed
    exact hmiss a ha hg
  · intro hnb S hs hclosed
    apply Classical.byContradiction
    intro hnone
    exact hnb ⟨S, hs, fun a ha hg => hnone ⟨a, ha, hg⟩, hclosed⟩

/-- Derive the graph-theoretic core of `Unified.closure_duality` from `reach_iff_closed`
    (leaving reflection resultant and the `N/3` threshold in the arithmetic layer). -/
theorem unified_closure_duality_graph_core (X : Unified.Problem) :
    Unified.Wins X ↔
      ∀ C : Nat → Prop, (∀ p, X.seed p → C p) → Closed (crnEdge X.N) C →
        ∃ p, C p ∧ Reflects X.N p := by
  rw [Unified.wins_iff]
  have h := reach_iff_closed (crnEdge X.N) X.seed (Reflects X.N)
  have hseed : (∃ p, X.seed p ∧ ¬ FiniteSwitching.Blocked X.N (Reflects X.N) p) ↔
      (∃ p n, X.seed p ∧ Reach (crnEdge X.N) (Reflects X.N) p n) := by
    constructor
    · rintro ⟨p, hp, hfree⟩
      obtain ⟨n, rn⟩ := (route_iff_reach X.N (Reflects X.N) p).mp
        ((finiteSwitching_reachable_iff_corollary X.N (Reflects X.N) p).mpr hfree)
      exact ⟨p, n, hp, rn⟩
    · rintro ⟨p, n, hp, rn⟩
      refine ⟨p, hp, (finiteSwitching_reachable_iff_corollary X.N (Reflects X.N) p).mp ?_⟩
      exact (route_iff_reach X.N (Reflects X.N) p).mpr ⟨n, rn⟩
  rw [hseed, h]

/-- Genuine switch edges (`crnEdge` edges distinct from `psiN`). -/
def crnSwitch (N a b : Nat) : Prop := crnEdge N a b ∧ b ≠ psiN N a

theorem dynRoute_of_route {N : Nat} {goal : Nat → Prop} {p k : Nat}
    (r : Route N goal p k) :
    ∃ steps, DynRoute (psiN N) (crnSwitch N) goal p k steps := by
  induction r with
  | stop hg => exact ⟨0, .stop hg⟩
  | @step a b j e _ ih =>
    obtain ⟨s, ds⟩ := ih
    by_cases hdef : b = psiN N a
    · subst b
      refine ⟨s + 1, ?_⟩
      have hd : DynRoute (psiN N) (crnSwitch N) goal a j (s + 1) := .drift ds
      simpa only [cost, ite_true, Nat.add_zero] using hd
    · refine ⟨s + 1, ?_⟩
      have ha : DynRoute (psiN N) (crnSwitch N) goal a (j + 1) (s + 1) :=
        .act ⟨e, hdef⟩ ds
      simpa only [cost, ite_eq_right hdef] using ha

theorem route_of_dynRoute {N : Nat} (even : N % 2 = 0) {goal : Nat → Prop}
    {p k steps : Nat} (hp : InOddPrimes N p)
    (r : DynRoute (psiN N) (crnSwitch N) goal p k steps) :
    Route N goal p k := by
  induction r with
  | stop hg => exact .stop hg
  | @drift a j s _ ih =>
    have hr : 2 ≤ N - a := by have := hp.2.2; omega
    have e : crnEdge N a (psiN N a) := ⟨gpf_isPrime hr, gpf_dvd hr⟩
    have tail := ih (crnEdge_preserves_oddPrimes even hp e)
    simpa only [cost, ite_true, Nat.add_zero] using Route.step e tail
  | @act a b j s hsw _ ih =>
    have tail := ih (crnEdge_preserves_oddPrimes even hp hsw.1)
    have rt := Route.step hsw.1 tail
    simpa only [cost, ite_eq_right hsw.2] using rt

/-- Derive `FiniteSwitching.cost_floor` as a corollary of `intervention_floor` on
    odd-prime trajectories (keeping the explicit `InOddPrimes` side condition needed for
    `psiN` to be a `crnEdge`). -/
theorem finiteSwitching_cost_floor_odd (N : Nat) (even : N % 2 = 0) (goal : Nat → Prop)
    (height : Nat → Nat)
    (zero : ∀ a, goal a → height a = 0)
    (drop : ∀ a b, 0 < height a → crnEdge N a b → height a ≤ height b + cost N a b)
    {p k : Nat} (hp : InOddPrimes N p) (r : Route N goal p k) : height p ≤ k := by
  obtain ⟨steps, dr⟩ := dynRoute_of_route r
  have go : ∀ {a j s}, InOddPrimes N a →
      DynRoute (psiN N) (crnSwitch N) goal a j s → height a ≤ j := by
    intro a j s ha d
    induction d with
    | stop hg => exact Nat.le_of_eq (zero _ hg)
    | @drift x j' s' _ ih =>
      have hr : 2 ≤ N - x := by have := ha.2.2; omega
      have e : crnEdge N x (psiN N x) := ⟨gpf_isPrime hr, gpf_dvd hr⟩
      have hnext := ih (crnEdge_preserves_oddPrimes even ha e)
      by_cases pos : 0 < height x
      · have hd := drop x (psiN N x) pos e
        simp only [cost, ite_true, Nat.add_zero] at hd
        exact Nat.le_trans hd hnext
      · omega
    | @act x y j' s' hsw _ ih =>
      have hnext := ih (crnEdge_preserves_oddPrimes even ha hsw.1)
      by_cases pos : 0 < height x
      · have hd := drop x y pos hsw.1
        simp only [cost, ite_eq_right hsw.2] at hd
        exact Nat.le_trans hd (Nat.add_le_add_right hnext 1)
      · omega
  exact go hp dr

/-- Strengthen `FiniteSwitching.ranked_switching` with explicit step bound `(rank p + 1) * L + rank p`,
    derived directly from `Unified.Reachability.ranked_descent_bound`. -/
theorem finiteSwitching_ranked_switching_with_steps (N : Nat) (even : N % 2 = 0)
    (goal : Nat → Prop) (A : Nat → Prop) (rank : Nat → Nat) (L p : Nat)
    (hp : InOddPrimes N p) (init : A p)
    (rule : ∀ a, A a → InOddPrimes N a →
      (∃ u ≤ L, goal (iterPsi N u a)) ∨
      (∃ u ≤ L, ∃ b, crnEdge N (iterPsi N u a) b ∧ A b ∧ rank b < rank a)) :
    ∃ k steps, k ≤ rank p ∧ steps ≤ (rank p + 1) * L + rank p ∧
      Route N goal p k ∧ DynRoute (psiN N) (crnSwitch N) goal p k steps := by
  have valid_iter : ∀ u a, InOddPrimes N a → InOddPrimes N (iter (psiN N) u a) := by
    intro u
    induction u with
    | zero => intro a ha; exact ha
    | succ u ih =>
      intro a ha
      have hr : 2 ≤ N - a := by have := ha.2.2; omega
      exact ih _ (ReflectionDescentDynamics.psiN_odd_prime even ha.2.1 ha.2.2.1 hr)
  let A' : Nat → Prop := fun a => A a ∧ InOddPrimes N a
  have dRule : ∀ a, A' a →
      (∃ u ≤ L, goal (iter (psiN N) u a)) ∨
      (∃ u ≤ L, ∃ b, crnEdge N (iter (psiN N) u a) b ∧ A' b ∧ rank b < rank a) := by
    intro a ⟨ha, ho⟩
    rcases rule a ha ho with ⟨u, hu, hg⟩ | ⟨u, hu, b, e, hb, hlt⟩
    · exact .inl ⟨u, hu, by rw [← iterPsi_eq_iter]; exact hg⟩
    · rw [iterPsi_eq_iter] at e
      exact .inr ⟨u, hu, b, e, ⟨hb, crnEdge_preserves_oddPrimes even (valid_iter u a ho) e⟩, hlt⟩
  obtain ⟨k, steps, hk, hs, dr⟩ :=
    ranked_descent_bound (psiN N) (crnEdge N) goal A' rank L ⟨init, hp⟩ dRule
  -- Convert `DynRoute (psiN N) (crnEdge N)` to `Route` and `DynRoute (psiN N) (crnSwitch N)`.
  have conv : ∀ {a j s}, InOddPrimes N a →
      DynRoute (psiN N) (crnEdge N) goal a j s →
      ∃ j', j' ≤ j ∧ Route N goal a j' ∧
        DynRoute (psiN N) (crnSwitch N) goal a j' s := by
    intro a j s ha d
    induction d with
    | stop hg => exact ⟨0, Nat.zero_le _, .stop hg, .stop hg⟩
    | @drift x j' s' _ ih =>
      have hr : 2 ≤ N - x := by have := ha.2.2; omega
      have e : crnEdge N x (psiN N x) := ⟨gpf_isPrime hr, gpf_dvd hr⟩
      obtain ⟨j'', hj'', rt, dt⟩ := ih (crnEdge_preserves_oddPrimes even ha e)
      refine ⟨j'', hj'', ?_, .drift dt⟩
      simpa only [cost, ite_true, Nat.add_zero] using Route.step e rt
    | @act x y j' s' e _ ih =>
      obtain ⟨j'', hj'', rt, dt⟩ := ih (crnEdge_preserves_oddPrimes even ha e)
      by_cases hdef : y = psiN N x
      · subst y
        refine ⟨j'', by omega, ?_, .drift dt⟩
        simpa only [cost, ite_true, Nat.add_zero] using Route.step e rt
      · refine ⟨j'' + 1, by omega, ?_, .act ⟨e, hdef⟩ dt⟩
        simpa only [cost, ite_eq_right hdef] using Route.step e rt
  obtain ⟨k', hk', rt, dt⟩ := conv hp dr
  exact ⟨k', steps, Nat.le_trans hk' hk, hs, rt, dt⟩

end ArithmeticCorollaries

section BoundaryWitnesses

/-- Boundary 1: Empty initial set is never reachable, while every closed set containing it
    vacuously exists (e.g., `∅` itself is closed and misses `goal`). -/
theorem empty_init_unreached {S : Type} (step : S → S → Prop) (goal : S → Prop) :
    (¬ ∃ a n, (False : Prop) ∧ Reach step goal a n) ∧
    (Blocked step (fun _ => False) goal) := by
  refine ⟨by rintro ⟨_, _, h, _⟩; exact h,
    ⟨fun _ => False, fun _ h => h, fun _ _ h _ => h, fun _ h => False.elim h⟩⟩

/-- Boundary 2: Zero-cost cycle `0 ↔ 1` with no goal inside is unreachable for every budget `B`. -/
def zeroCycleStep : Nat → Nat → Prop
  | 0, 1 => True
  | 1, 0 => True
  | _, _ => False

theorem zero_cost_cycle_not_forced (B : Nat) :
    ¬ ∃ k n, k ≤ B ∧ BReach zeroCycleStep (fun _ _ => 0) (fun s => s = 2) 0 k n := by
  intro hr
  have hall := (breach_iff_bclosed zeroCycleStep (fun _ _ => 0)
    (fun s => s = 0) (fun s => s = 2) B).mp (by
      obtain ⟨k, n, hk, br⟩ := hr
      exact ⟨0, k, n, rfl, hk, br⟩)
  obtain ⟨a, _, ha, hgoal⟩ := hall (fun s _ => s = 0 ∨ s = 1)
    (fun a h => Or.inl h)
    (fun a b rem ha hst _ => by
      rcases ha with rfl | rfl <;> (
        cases b with
        | zero => exact Or.inl rfl
        | succ b' => cases b' with
          | zero => exact Or.inr rfl
          | succ _ => cases hst))
  omega

/-- Boundary 3: Default cycle `0 ↔ 1` (cost 0) with a cost-1 exit `1 → 2` (`goal 2`).
    Unreachable at `B = 0`, reachable at `B = 1` in 2 steps — proves budgeted reachability
    is strictly stronger than unbudgeted reachability. -/
def cycleExitStep : Nat → Nat → Prop
  | 0, 1 => True
  | 1, 0 => True
  | 1, 2 => True
  | _, _ => False

def cycleExitCost : Nat → Nat → Nat
  | 1, 2 => 1
  | _, _ => 0

theorem default_cycle_with_exit_escapes :
    (¬ ∃ k n, k ≤ 0 ∧ BReach cycleExitStep cycleExitCost (fun s => s = 2) 0 k n) ∧
    (∃ k n, k ≤ 1 ∧ BReach cycleExitStep cycleExitCost (fun s => s = 2) 0 k n ∧ k = 1 ∧ n = 2) ∧
    (∃ n, Reach cycleExitStep (fun s => s = 2) 0 n) := by
  have unb : ∃ n, Reach cycleExitStep (fun s => s = 2) 0 n :=
    ⟨2, .step (by trivial : cycleExitStep 0 1) (.step (by trivial : cycleExitStep 1 2) (.stop rfl))⟩
  have b1 : BReach cycleExitStep cycleExitCost (fun s => s = 2) 0 1 2 := by
    have h := BReach.step (step := cycleExitStep) (cost := cycleExitCost) (goal := fun s => s = 2)
      (a := 0) (b := 1) trivial
      (BReach.step (a := 1) (b := 2) trivial (BReach.stop rfl))
    simpa [cycleExitCost] using h
  refine ⟨?_, ⟨1, 2, Nat.le_refl _, b1, rfl, rfl⟩, unb⟩
  intro hr
  have hall := (breach_iff_bclosed cycleExitStep cycleExitCost
    (fun s => s = 0) (fun s => s = 2) 0).mp (by
      obtain ⟨k, n, hk, br⟩ := hr
      exact ⟨0, k, n, rfl, hk, br⟩)
  obtain ⟨a, _, ⟨ha, _⟩, hg⟩ := hall (fun s rem => (s = 0 ∨ s = 1) ∧ rem = 0)
    (fun a h => ⟨Or.inl h, rfl⟩)
    (fun a b rem ⟨ha, hrem⟩ hst hcost => by
      subst hrem
      rcases ha with rfl | rfl
      · cases b with
        | zero => cases hst
        | succ b' => cases b' with
          | zero => exact ⟨Or.inr rfl, rfl⟩
          | succ _ => cases hst
      · cases b with
        | zero => exact ⟨Or.inl rfl, rfl⟩
        | succ b' => cases b' with
          | zero => cases hst
          | succ b'' => cases b'' with
            | zero => simp [cycleExitCost] at hcost
            | succ _ => cases hst)
  omega

/-- Boundary 4: A genuinely closed failing set blocks both unbudgeted and budgeted reachability. -/
theorem closed_fail_blocks (B : Nat) :
    Blocked zeroCycleStep (fun s => s = 0) (fun s => s = 2) ∧
    (¬ ∃ k n, k ≤ B ∧ BReach zeroCycleStep (fun _ _ => 0) (fun s => s = 2) 0 k n) := by
  refine ⟨⟨fun s => s = 0 ∨ s = 1, fun _ h => Or.inl h, ?_, fun _ h hg => by omega⟩,
    zero_cost_cycle_not_forced B⟩
  intro a b ha hst
  rcases ha with rfl | rfl <;> (
    cases b with
    | zero => exact Or.inl rfl
    | succ b' => cases b' with
      | zero => exact Or.inr rfl
      | succ _ => cases hst)

end BoundaryWitnesses

section ArithmeticRegressions

private def height94 (a : Nat) : Nat :=
  if a = 3 ∨ a = 13 then 2 else if a = 7 ∨ a = 29 then 1 else 0

private theorem no_hit94 {p : Nat} (h : isPrimeB (94 - p) = false) : ¬ Reflects 94 p := by
  rintro ⟨a, _, ha, eq, _⟩
  rw [show 94 - p = a by omega, isPrimeB_eq_true_iff.mpr ha] at h
  contradiction

/-- Recover `exact_two_at_94` via `finiteSwitching_cost_floor_odd` + explicit `DynRoute`
    (`k = 2` interventions, `steps = 3` total steps, matching `L = 1, h = 2`). -/
theorem exact_two_at_94_via_reachability :
    DynRoute (psiN 94) (crnSwitch 94) (Reflects 94) 3 2 3 ∧
    (∀ k steps, DynRoute (psiN 94) (crnSwitch 94) (Reflects 94) 3 k steps → 2 ≤ k) := by
  have hit : Reflects 94 5 :=
    ⟨89, isPrimeB_eq_true_iff.mp (by decide), isPrimeB_eq_true_iff.mp (by decide),
      by decide, by decide, by decide⟩
  have e3_7 : crnSwitch 94 3 7 :=
    ⟨⟨isPrimeB_eq_true_iff.mp (by decide), by decide⟩, by decide⟩
  have e29_5 : crnSwitch 94 29 5 :=
    ⟨⟨isPrimeB_eq_true_iff.mp (by decide), by decide⟩, by decide⟩
  have d7_29 : psiN 94 7 = 29 := by decide
  refine ⟨.act e3_7 (.drift (by rw [d7_29]; exact .act e29_5 (.stop hit))), ?_⟩
  intro k steps dr
  have hp3 : InOddPrimes 94 3 :=
    ⟨isPrimeB_eq_true_iff.mp (by decide), by decide, by decide, by decide⟩
  have rt := route_of_dynRoute (by decide) hp3 dr
  have supp (a : Nat) (h : 0 < height94 a) : a = 3 ∨ a = 13 ∨ a = 7 ∨ a = 29 := by
    unfold height94 at h
    split at h
    · omega
    · split at h <;> omega
  refine finiteSwitching_cost_floor_odd 94 (by decide) (Reflects 94) height94 ?_ ?_ hp3 rt
  · intro a hhit
    by_cases pos : 0 < height94 a
    · exact False.elim (no_hit94 (by rcases supp a pos with rfl | rfl | rfl | rfl <;> decide) hhit)
    · omega
  · intro a b pos edge
    rcases supp a pos with rfl | rfl | rfl | rfl
    · have := FiniteSwitching.covered (L := [7, 13]) (by decide) (by decide) edge
      simp at this; rcases this with rfl | rfl <;> decide
    · have := FiniteSwitching.covered (L := [3]) (by decide) (by decide) edge
      simp at this; subst b; decide
    · have := FiniteSwitching.covered (L := [3, 29]) (by decide) (by decide) edge
      simp at this; rcases this with rfl | rfl <;> decide
    · have := FiniteSwitching.covered (L := [5, 13]) (by decide) (by decide) edge
      simp at this; rcases this with rfl | rfl <;> decide

/-- Formally prove via `closed_refutes_descent` that NO `(A, rank, L)` rank-descent rule
    can escape `closed6142` from any `p ∈ closed6142`. -/
theorem descent_fails_on_6142 (p : Nat) (hp : p ∈ closed6142)
    (A : Nat → Prop) (rank : Nat → Nat) (L : Nat) (init : A p) :
    ¬ (∀ a, A a →
        (∃ u ≤ L, Reflects 6142 (iter (psiN 6142) u a)) ∨
        (∃ u ≤ L, ∃ b, crnSwitch 6142 (iter (psiN 6142) u a) b ∧ A b ∧ rank b < rank a)) := by
  have data : ∀ a ∈ closed6142, isPrimeB a = true ∧ isPrimeB (6142 - a) = false ∧
      6142 - a ∣ closed6142.prod ^ 4 := by decide
  have closed_edge (a b : Nat) (ha : a ∈ closed6142) (e : crnEdge 6142 a b) : b ∈ closed6142 :=
    FiniteSwitching.covered (fun c hc => (data c hc).1) (data a ha).2.2 e
  have closed_dflt (a : Nat) (ha : a ∈ closed6142) : psiN 6142 a ∈ closed6142 := by
    have lo : 2 ≤ 6142 - a := by
      have : ∀ c ∈ closed6142, 2 ≤ 6142 - c := by decide
      exact this a ha
    exact closed_edge a (psiN 6142 a) ha ⟨gpf_isPrime lo, gpf_dvd lo⟩
  have miss (a : Nat) (ha : a ∈ closed6142) : ¬ Reflects 6142 a := by
    rintro ⟨b, _, pr, eq, _⟩
    have h := (data a ha).2.1
    rw [show 6142 - a = b by omega, isPrimeB_eq_true_iff.mpr pr] at h
    contradiction
  exact closed_refutes_descent (psiN 6142) (crnSwitch 6142) (Reflects 6142)
    (· ∈ closed6142) hp closed_dflt (fun a b ha hsw => closed_edge a b ha hsw.1) miss
    A rank L init

/-- Every Liouville double-negative row at `N = 128` yields primes blocked from `Reflects 128`.
    (Note: `Reseeding.example_at_128` uses non-squarefree auxiliary rows, so this does not
    refute the squarefree `H² < N` strengthened version.) -/
theorem all_rebuilds_blocked_at_128 :
    ∀ x y : Nat, x + y = 128 → 2 ≤ x → 2 ≤ y →
      ParityHorizonObstructionMaster.IsRough 2 x →
      ParityHorizonObstructionMaster.IsRough 2 y →
      NonErgodicParityDynamics.liouville x = -1 →
      NonErgodicParityDynamics.liouville y = -1 →
      ¬ NonErgodicParityDynamics.IsPrime y →
      ∀ p, NonErgodicParityDynamics.IsPrime p → p ∣ x ∨ p ∣ y →
        ¬ ∃ n, Reach (crnEdge 128) (Reflects 128) p n := by
  obtain ⟨S, hclosed, hmiss, hseed⟩ := Reseeding.all_rebuilds_at_128
  intro x y sum hx hy rx ry nx ny cy p hp hd ⟨n, rn⟩
  exact (reach_iff_not_blocked (crnEdge 128) (fun a => a = p) (Reflects 128)).mp
    ⟨p, n, rfl, rn⟩ ⟨S, fun a ha => ha ▸ hseed x y sum hx hy rx ry nx ny cy p hp hd,
      hclosed, hmiss⟩

/-- Bridge from Round 2 (`B → F`) to Round 1 (`Unified.Choice`):
    Keeping observations fixed (identical across worlds `w = 0, 1`), increasing the action
    budget from `B = 0` to `B = 1` changes `S_B` and flips whether a common action exists. -/
def actionGoal (w : Fin 2) (a : Fin 2) (s : Nat) : Prop :=
  if w = a then s = 2 else s = 0

def budgetSuccess (B : Nat) (w : Fin 2) (a : Fin 2) : Prop :=
  ∃ k n, k ≤ B ∧ BReach cycleExitStep cycleExitCost (actionGoal w a) 0 k n

theorem budget_flips_common_choice :
    (¬ ∃ a ∈ ([0, 1] : List (Fin 2)), ∀ w : Fin 2, budgetSuccess 0 w a) ∧
    (∃ a ∈ ([0, 1] : List (Fin 2)), ∀ w : Fin 2, budgetSuccess 1 w a) := by
  have no_zero : ∀ w : Fin 2, ¬ budgetSuccess 0 w w := by
    intro w ⟨k, n, hk, br⟩
    have hgoal : actionGoal w w = (fun s => s = 2) := by
      funext s; simp [actionGoal]
    rw [hgoal] at br
    exact default_cycle_with_exit_escapes.1 ⟨k, n, hk, br⟩
  have ok_one : ∀ w a : Fin 2, budgetSuccess 1 w a := by
    intro w a
    by_cases h : w = a
    · subst h
      obtain ⟨k, n, hk, br, _, _⟩ := default_cycle_with_exit_escapes.2.1
      have hgoal : actionGoal w w = (fun s => s = 2) := by
        funext s; simp [actionGoal]
      unfold budgetSuccess
      rw [hgoal]
      exact ⟨k, n, hk, br⟩
    · refine ⟨0, 0, Nat.zero_le _, .stop ?_⟩
      simp [actionGoal, h]
  refine ⟨?_, ⟨0, by decide, fun w => ok_one w 0⟩⟩
  rintro ⟨a, _, hall⟩
  exact no_zero a (hall a)

end ArithmeticRegressions

section NonArithmeticP583

/-- Non-arithmetic transition system inspired by ProofMesh `L-erdos-p583 :: pm583DeletedEdgeEscape`:
    default transitions cycle across locked-cycle configurations (period `L = 2`);
    a legal path-switch intervention crosses a locked cycle and strictly lowers the
    residual cycle-excess rank (`2 → 1 → 0`), followed by a final `L = 2` default drift
    to `done` — attaining the exact `(h + 1) * L + h = (2 + 1) * 2 + 2 = 8` step bound. -/
inductive LockedState where
  | l2a | l2b | l2c
  | l1a | l1b | l1c
  | pre0 | pre1 | done
  | trapped
  deriving DecidableEq

def lockedDefault : LockedState → LockedState
  | .l2a => .l2b
  | .l2b => .l2c
  | .l2c => .l2a
  | .l1a => .l1b
  | .l1b => .l1c
  | .l1c => .l1a
  | .pre0 => .pre1
  | .pre1 => .done
  | .done => .done
  | .trapped => .trapped

def lockedSwitch : LockedState → LockedState → Prop
  | .l2c, .l1a => True
  | .l1c, .pre0 => True
  | _, _ => False

def lockedGoal (s : LockedState) : Prop := s = .done

def lockedActive : LockedState → Prop
  | .l2a | .l1a | .pre0 => True
  | _ => False

def lockedRank : LockedState → Nat
  | .l2a | .l2b | .l2c => 2
  | .l1a | .l1b | .l1c => 1
  | .pre0 | .pre1 | .done => 0
  | .trapped => 3

/-- Upper bound from `ranked_descent_bound`: at most 2 switches and at most 8 total steps. -/
theorem p583_ranked_bound :
    ∃ k steps, k ≤ 2 ∧ steps ≤ 8 ∧
      DynRoute lockedDefault lockedSwitch lockedGoal .l2a k steps := by
  have h := ranked_descent_bound lockedDefault lockedSwitch lockedGoal
    lockedActive lockedRank 2 (s₀ := .l2a) trivial (by
      intro a ha
      cases a with
      | l2a => exact .inr ⟨2, Nat.le_refl _, .l1a, trivial, trivial, by decide⟩
      | l1a => exact .inr ⟨2, Nat.le_refl _, .pre0, trivial, trivial, by decide⟩
      | pre0 => exact .inl ⟨2, Nat.le_refl _, rfl⟩
      | _ => cases ha)
  simpa [lockedRank] using h

/-- Lower bound from `intervention_floor`: every route from `l2a` to `done` uses at least 2 switches. -/
theorem p583_floor {k steps : Nat}
    (r : DynRoute lockedDefault lockedSwitch lockedGoal .l2a k steps) :
    2 ≤ k := by
  refine intervention_floor lockedDefault lockedSwitch lockedGoal lockedRank
    (fun a ha => by cases ha; rfl)
    (fun a _ => by cases a <;> decide)
    (fun a b _ hsw => by cases a <;> cases b <;> cases hsw <;> decide)
    r

/-- Sharpness witness: `(h + 1) * L + h = (2 + 1) * 2 + 2 = 8` steps and `k = 2` switches
    are attained exactly on `l2a → l2b → l2c ⟶ l1a → l1b → l1c ⟶ pre0 → pre1 → done`. -/
theorem p583_bound_sharp :
    DynRoute lockedDefault lockedSwitch lockedGoal .l2a 2 8 :=
  .drift (.drift (DynRoute.act (a := LockedState.l2c) (b := LockedState.l1a) trivial
    (.drift (.drift (DynRoute.act (a := LockedState.l1c) (b := LockedState.pre0) trivial
      (.drift (.drift (DynRoute.stop (a := LockedState.done) rfl))))))))

/-- Budget `B = 1` fails on `l2a` (certified by a `BClosed` invariant), even though `B = 2` succeeds. -/
theorem p583_budget_one_blocked :
    (¬ ∃ k n, k ≤ 1 ∧ BReach
      (fun x y => y = lockedDefault x ∨ lockedSwitch x y)
      (fun x y => if y = lockedDefault x then 0 else 1)
      lockedGoal .l2a k n) ∧
    (∃ k n, k ≤ 2 ∧ BReach
      (fun x y => y = lockedDefault x ∨ lockedSwitch x y)
      (fun x y => if y = lockedDefault x then 0 else 1)
      lockedGoal .l2a k n) := by
  let st := fun x y : LockedState => y = lockedDefault x ∨ lockedSwitch x y
  let cs := fun x y : LockedState => if y = lockedDefault x then 0 else 1
  constructor
  · intro ⟨k, n, hk, br⟩
    have hall := (breach_iff_bclosed st cs (fun x => x = .l2a) lockedGoal 1).mp
      ⟨.l2a, k, n, rfl, hk, br⟩
    let C : LockedState → Nat → Prop := fun s rem =>
      (lockedRank s = 2 ∧ rem ≤ 1) ∨ (lockedRank s = 1 ∧ rem = 0)
    obtain ⟨a, _, ha, hg⟩ := hall C
      (fun a ha => by cases ha; exact .inl ⟨rfl, Nat.le_refl _⟩)
      (fun a b rem ha hst hcost => by
        rcases hst with rfl | hsw
        · cases a <;> simp only [cs, lockedDefault, ite_true, Nat.sub_zero] at ha hcost ⊢ <;> exact ha
        · cases a <;> cases b <;> cases hsw
          · simp only [cs, lockedDefault, reduceCtorEq, ite_false] at hcost ⊢
            rcases ha with ⟨_, hrem⟩ | ⟨hr, _⟩
            · exact Or.inr ⟨rfl, by omega⟩
            · simp [lockedRank] at hr
          · simp only [cs, lockedDefault, reduceCtorEq, ite_false] at hcost ⊢
            rcases ha with ⟨hr, _⟩ | ⟨_, hrem⟩
            · simp [lockedRank] at hr
            · omega)
    cases hg
    simp [C, lockedRank] at ha
  · obtain ⟨k', hk', br⟩ := dynRoute_to_breach p583_bound_sharp
    exact ⟨k', 8, hk', br⟩

/-- A genuinely locked sub-configuration (`trapped`) refutes every `(A, rank, L)` descent rule. -/
theorem p583_trapped_refutes_descent (A : LockedState → Prop)
    (rank : LockedState → Nat) (L : Nat) (init : A .trapped) :
    ¬ (∀ a, A a →
        (∃ u ≤ L, lockedGoal (iter lockedDefault u a)) ∨
        (∃ u ≤ L, ∃ b, lockedSwitch (iter lockedDefault u a) b ∧ A b ∧ rank b < rank a)) :=
  closed_refutes_descent lockedDefault lockedSwitch lockedGoal (fun s => s = .trapped)
    rfl
    (fun a ha => by cases ha; rfl)
    (fun a b ha hsw => by cases ha; cases hsw)
    (fun a ha hg => by cases ha; cases hg)
    A rank L init

end NonArithmeticP583

end Unified.Reachability.Examples
