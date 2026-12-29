/- General transition systems, budgeted reachability duality, and non-ergodic
   rank descent. Zero local imports: no primes, moduli, or arithmetic thresholds
   appear in this module. -/
namespace Unified.Reachability

section Unbudgeted

variable {S : Type}

/-- Reachability from a state to `goal` with exact step count `n`. -/
inductive Reach (step : S → S → Prop) (goal : S → Prop) : S → Nat → Prop where
  | stop {a} : goal a → Reach step goal a 0
  | step {a b n} : step a b → Reach step goal b n → Reach step goal a (n + 1)

/-- Forward-closed subset under all outgoing edges of `step`. -/
def Closed (step : S → S → Prop) (C : S → Prop) : Prop :=
  ∀ a b, C a → step a b → C b

/-- A closed set containing all initial states and missing `goal`. -/
def Blocked (step : S → S → Prop) (init goal : S → Prop) : Prop :=
  ∃ C : S → Prop, (∀ a, init a → C a) ∧ Closed step C ∧ (∀ a, C a → ¬ goal a)

/-- Reachable closure from `init` (forward multi-step closure). -/
inductive ReachableFrom (step : S → S → Prop) (init : S → Prop) : S → Prop where
  | base {a} : init a → ReachableFrom step init a
  | next {a b} : ReachableFrom step init a → step a b → ReachableFrom step init b

theorem reachableClosure_closed (step : S → S → Prop) (init : S → Prop) :
    Closed step (ReachableFrom step init) :=
  fun _ _ ha hab => .next ha hab

theorem reachableFrom_min (step : S → S → Prop) (init C : S → Prop)
    (hinit : ∀ a, init a → C a) (hclosed : Closed step C) :
    ∀ a, ReachableFrom step init a → C a := by
  intro a ha
  induction ha with
  | base hi => exact hinit _ hi
  | next _ hab ih => exact hclosed _ _ ih hab

theorem reach_from_iff_reachableFrom (step : S → S → Prop) (init goal : S → Prop) :
    (∃ a n, init a ∧ Reach step goal a n) ↔ ∃ a, ReachableFrom step init a ∧ goal a := by
  constructor
  · rintro ⟨a, _, hi, r⟩
    have go : ∀ {x n}, ReachableFrom step init x → Reach step goal x n →
        ∃ y, ReachableFrom step init y ∧ goal y := by
      intro x n hx hr
      induction hr with
      | stop hg => exact ⟨_, hx, hg⟩
      | step hab _ ih => exact ih (.next hx hab)
    exact go (.base hi) r
  · rintro ⟨a, hr, hg⟩
    have go : ∀ {x}, ReachableFrom step init x →
        (∃ n, Reach step goal x n) → ∃ y n, init y ∧ Reach step goal y n := by
      intro x hx hreach
      induction hx with
      | base hi =>
        obtain ⟨n, rn⟩ := hreach
        exact ⟨_, n, hi, rn⟩
      | next _ hab ih =>
        obtain ⟨n, rn⟩ := hreach
        exact ih ⟨n + 1, .step hab rn⟩
    exact go hr ⟨0, .stop hg⟩

/-- Reachability fails iff there is a closed set containing `init` and missing `goal`. -/
theorem reach_iff_not_blocked (step : S → S → Prop) (init goal : S → Prop) :
    (∃ a n, init a ∧ Reach step goal a n) ↔ ¬ Blocked step init goal := by
  constructor
  · rintro ⟨a, _, hi, r⟩ ⟨C, hinit, hclosed, hmiss⟩
    have go : ∀ {x n}, C x → Reach step goal x n → False := by
      intro x n hx hr
      induction hr with
      | stop hg => exact hmiss _ hx hg
      | step hab _ ih => exact ih (hclosed _ _ hx hab)
    exact go (hinit _ hi) r
  · intro hnb
    apply Classical.byContradiction
    intro none
    refine hnb ⟨fun a => ¬ ∃ n, Reach step goal a n, ?_, ?_, ?_⟩
    · intro a hi ⟨n, r⟩
      exact none ⟨a, n, hi, r⟩
    · intro a b ha hab ⟨n, r⟩
      exact ha ⟨n + 1, .step hab r⟩
    · intro a ha hg
      exact ha ⟨0, .stop hg⟩

/-- Part B Mother Theorem (unbudgeted): reachability from `init` to `goal` iff
    every closed set containing `init` intersects `goal`. -/
theorem reach_iff_closed (step : S → S → Prop) (init goal : S → Prop) :
    (∃ a n, init a ∧ Reach step goal a n) ↔
      ∀ C : S → Prop, (∀ a, init a → C a) → Closed step C → ∃ a, C a ∧ goal a := by
  constructor
  · intro hreach C hinit hclosed
    apply Classical.byContradiction
    intro hnone
    exact (reach_iff_not_blocked step init goal).mp hreach
      ⟨C, hinit, hclosed, fun a ha hg => hnone ⟨a, ha, hg⟩⟩
  · intro hall
    apply (reach_iff_not_blocked step init goal).mpr
    rintro ⟨C, hinit, hclosed, hmiss⟩
    obtain ⟨a, ha, hg⟩ := hall C hinit hclosed
    exact hmiss a ha hg

/-- Single-start specialization of `reach_iff_closed`. -/
theorem reach_from_iff_closed (step : S → S → Prop) (goal : S → Prop) (s₀ : S) :
    (∃ n, Reach step goal s₀ n) ↔
      ∀ C : S → Prop, C s₀ → Closed step C → ∃ a, C a ∧ goal a := by
  have h := reach_iff_closed step (fun a => a = s₀) goal
  constructor
  · rintro ⟨n, r⟩ C hs₀ hc
    exact h.mp ⟨s₀, n, rfl, r⟩ C (fun _ e => e ▸ hs₀) hc
  · intro hall
    obtain ⟨a, n, rfl, r⟩ := h.mpr (fun C hi hc => hall C (hi s₀ rfl) hc)
    exact ⟨n, r⟩

end Unbudgeted

section Budgeted

variable {S : Type}

/-- Budget-augmented transition relation on `(state, remaining_budget)`.
    Only affordable edges (`cost a b ≤ rem`) are enabled. -/
def budgetStep (step : S → S → Prop) (cost : S → S → Nat) :
    (S × Nat) → (S × Nat) → Prop :=
  fun p q => step p.1 q.1 ∧ cost p.1 q.1 ≤ p.2 ∧ q.2 = p.2 - cost p.1 q.1

/-- Reachability tracking both accumulated cost `k` and step count `n`. -/
inductive BReach (step : S → S → Prop) (cost : S → S → Nat) (goal : S → Prop) :
    S → Nat → Nat → Prop where
  | stop {a} : goal a → BReach step cost goal a 0 0
  | step {a b k n} : step a b → BReach step cost goal b k n →
      BReach step cost goal a (k + cost a b) (n + 1)

/-- Closed subset of the augmented state space `(state, remaining_budget)`. -/
def BClosed (step : S → S → Prop) (cost : S → S → Nat) (C : S → Nat → Prop) : Prop :=
  ∀ a b rem, C a rem → step a b → cost a b ≤ rem → C b (rem - cost a b)

/-- A budgeted route within budget `B` is exact unbudgeted reachability in the
    augmented graph `(S × Nat, budgetStep)`. -/
theorem breach_iff_aug_reach (step : S → S → Prop) (cost : S → S → Nat)
    (goal : S → Prop) (s : S) (B : Nat) :
    (∃ k n, k ≤ B ∧ BReach step cost goal s k n) ↔
      (∃ n, Reach (budgetStep step cost) (fun p => goal p.1) (s, B) n) := by
  constructor
  · rintro ⟨k, n, hk, br⟩
    have go : ∀ {a k' n' rem}, k' ≤ rem → BReach step cost goal a k' n' →
        Reach (budgetStep step cost) (fun p => goal p.1) (a, rem) n' := by
      intro a k' n' rem hle hr
      induction hr generalizing rem with
      | stop hg => exact .stop hg
      | @step x y j m hxy _ ih =>
        have hcost : cost x y ≤ rem := by omega
        have hrem : j ≤ rem - cost x y := by omega
        exact .step ⟨hxy, hcost, rfl⟩ (ih hrem)
    exact ⟨n, go hk br⟩
  · rintro ⟨n, ar⟩
    have go : ∀ {p m}, Reach (budgetStep step cost) (fun q => goal q.1) p m →
        ∃ k, k ≤ p.2 ∧ BReach step cost goal p.1 k m := by
      intro p m hr
      induction hr with
      | stop hg => exact ⟨0, Nat.zero_le _, .stop hg⟩
      | @step p' q' m' hstep _ ih =>
        obtain ⟨hxy, hcost, hrem⟩ := hstep
        obtain ⟨k, hkle, br⟩ := ih
        exact ⟨k + cost p'.1 q'.1, by omega, .step hxy br⟩
    obtain ⟨k, hkle, br⟩ := go ar
    exact ⟨k, n, hkle, br⟩

/-- Part B Mother Theorem (budgeted): reachability from `init` within budget `B`
    iff every augmented-state closed set containing `(init, B)` intersects `goal`. -/
theorem breach_iff_bclosed (step : S → S → Prop) (cost : S → S → Nat)
    (init goal : S → Prop) (B : Nat) :
    (∃ a k n, init a ∧ k ≤ B ∧ BReach step cost goal a k n) ↔
      ∀ C : S → Nat → Prop, (∀ a, init a → C a B) → BClosed step cost C →
        ∃ a rem, C a rem ∧ goal a := by
  have h := reach_iff_closed (budgetStep step cost)
    (fun p => init p.1 ∧ p.2 = B) (fun p => goal p.1)
  constructor
  · rintro ⟨a, k, n, hi, hk, br⟩ C hinit hclosed
    obtain ⟨m, ar⟩ := (breach_iff_aug_reach step cost goal a B).mp ⟨k, n, hk, br⟩
    obtain ⟨p, hp, hg⟩ := h.mp ⟨(a, B), m, ⟨hi, rfl⟩, ar⟩ (fun q => C q.1 q.2)
      (fun q hq => by cases q; cases hq.2; exact hinit _ hq.1)
      (fun p q hp hst => by
        obtain ⟨hxy, hcost, hrem⟩ := hst
        have h' := hclosed p.1 q.1 p.2 hp hxy hcost
        rw [hrem]
        exact h')
    exact ⟨p.1, p.2, hp, hg⟩
  · intro hall
    obtain ⟨p, m, ⟨hi, hb⟩, ar⟩ := h.mpr (fun C' hinit' hclosed' => by
      obtain ⟨a, rem, ha, hg⟩ := hall (fun x r => C' (x, r))
        (fun a ha => hinit' (a, B) ⟨ha, rfl⟩)
        (fun a b rem ha hxy hcost => hclosed' (a, rem) (b, rem - cost a b) ha ⟨hxy, hcost, rfl⟩)
      exact ⟨(a, rem), ha, hg⟩)
    cases p
    cases hb
    obtain ⟨k, n, hk, br⟩ := (breach_iff_aug_reach step cost goal _ _).mpr ⟨m, ar⟩
    exact ⟨_, k, n, hi, hk, br⟩

/-- Budget monotonicity: larger budget preserves reachability. -/
theorem breach_mono {step : S → S → Prop} {cost : S → S → Nat} {goal : S → Prop}
    {s : S} {B₁ B₂ : Nat} (hle : B₁ ≤ B₂)
    (h : ∃ k n, k ≤ B₁ ∧ BReach step cost goal s k n) :
    ∃ k n, k ≤ B₂ ∧ BReach step cost goal s k n := by
  obtain ⟨k, n, hk, br⟩ := h
  exact ⟨k, n, Nat.le_trans hk hle, br⟩

/-- Budgeted reachability implies unbudgeted reachability (converse is false in general). -/
theorem breach_implies_reach {step : S → S → Prop} {cost : S → S → Nat} {goal : S → Prop}
    {s : S} {k n : Nat} (br : BReach step cost goal s k n) :
    Reach step goal s n := by
  induction br with
  | stop hg => exact .stop hg
  | step hxy _ ih => exact .step hxy ih

end Budgeted

section Dynamics

variable {S : Type}

/-- Iterate a deterministic default map `t` times (`iter f 0 a = a`, `iter f (t+1) a = iter f t (f a)`). -/
def iter (f : S → S) : Nat → S → S
  | 0, a => a
  | t + 1, a => iter f t (f a)

/-- Non-ergodic route tracking interventions (`k`, 1 per `intervene` edge, 0 per `default` step)
    and total step count (`steps`, 1 per transition of either kind) separately. -/
inductive DynRoute (dflt : S → S) (intervene : S → S → Prop) (goal : S → Prop) :
    S → Nat → Nat → Prop where
  | stop {a} : goal a → DynRoute dflt intervene goal a 0 0
  | drift {a k s} : DynRoute dflt intervene goal (dflt a) k s →
      DynRoute dflt intervene goal a k (s + 1)
  | act {a b k s} : intervene a b → DynRoute dflt intervene goal b k s →
      DynRoute dflt intervene goal a (k + 1) (s + 1)

/-- Prepend `t` free default steps (adds `0` interventions and `t` total steps). -/
theorem dynRoute_drift_iter {dflt : S → S} {intervene : S → S → Prop} {goal : S → Prop}
    {a : S} {k s : Nat} (t : Nat)
    (tail : DynRoute dflt intervene goal (iter dflt t a) k s) :
    DynRoute dflt intervene goal a k (s + t) := by
  induction t generalizing a with
  | zero => exact tail
  | succ t ih =>
    have r := DynRoute.drift (ih (a := dflt a) tail)
    simpa only [Nat.add_assoc] using r

/-- Embed a dynamic route into the budgeted transition graph `(step, cost)` from Part B.
    If an `intervene` edge coincides with `dflt`, the budgeted graph charges cost `0 ≤ 1`,
    so the realized cost `k'` satisfies `k' ≤ k`. -/
theorem dynRoute_to_breach [DecidableEq S] {dflt : S → S} {intervene : S → S → Prop}
    {goal : S → Prop} {a : S} {k s : Nat}
    (r : DynRoute dflt intervene goal a k s) :
    ∃ k', k' ≤ k ∧ BReach (fun x y => y = dflt x ∨ intervene x y)
      (fun x y => if y = dflt x then 0 else 1) goal a k' s := by
  induction r with
  | stop hg => exact ⟨0, Nat.zero_le _, .stop hg⟩
  | @drift x k' s' _ ih =>
    obtain ⟨j, hj, br⟩ := ih
    refine ⟨j, hj, ?_⟩
    have br' := BReach.step (a := x) (b := dflt x)
      (cost := fun u v => if v = dflt u then 0 else 1) (Or.inl rfl) br
    simpa only [ite_true, Nat.add_zero] using br'
  | @act x y k' s' hxy _ ih =>
    obtain ⟨j, hj, br⟩ := ih
    refine ⟨j + (if y = dflt x then 0 else 1), ?_,
      BReach.step (a := x) (b := y)
        (cost := fun u v => if v = dflt u then 0 else 1) (Or.inr hxy) br⟩
    by_cases hdef : y = dflt x
    · simp only [hdef, ite_true]; omega
    · simp only [hdef, ite_false]; omega

/-- Part F Mother Theorem: if from every `a ∈ A`, within at most `L` default steps we
    either reach `goal` or can take one `intervene` edge to `b ∈ A` with `rank b < rank a`,
    then from `s₀ ∈ A` there is a route with at most `rank s₀` interventions and
    at most `(rank s₀ + 1) * L + rank s₀` total steps. -/
theorem ranked_descent_bound (dflt : S → S) (intervene : S → S → Prop) (goal : S → Prop)
    (A : S → Prop) (rank : S → Nat) (L : Nat) {s₀ : S} (init : A s₀)
    (rule : ∀ a, A a →
      (∃ u ≤ L, goal (iter dflt u a)) ∨
      (∃ u ≤ L, ∃ b, intervene (iter dflt u a) b ∧ A b ∧ rank b < rank a)) :
    ∃ k steps, k ≤ rank s₀ ∧ steps ≤ (rank s₀ + 1) * L + rank s₀ ∧
      DynRoute dflt intervene goal s₀ k steps := by
  suffices ∀ h a, rank a ≤ h → A a →
      ∃ k steps, k ≤ h ∧ steps ≤ (h + 1) * L + h ∧
        DynRoute dflt intervene goal a k steps from
    this (rank s₀) s₀ (Nat.le_refl _) init
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro a hle ha
    rcases rule a ha with ⟨u, hu, hgoal⟩ | ⟨u, hu, b, hxy, hb, hlt⟩
    · refine ⟨0, u, Nat.zero_le _, ?_, ?_⟩
      · have hmul : L ≤ (h + 1) * L := by
          have := Nat.mul_le_mul_right L (show 1 ≤ h + 1 by omega)
          simpa using this
        omega
      · simpa only [Nat.zero_add] using dynRoute_drift_iter u (DynRoute.stop hgoal)
    · obtain ⟨k, steps, hk, hs, tail⟩ := ih (rank b) (by omega) b (Nat.le_refl _) hb
      refine ⟨k + 1, steps + 1 + u, by omega, ?_, ?_⟩
      · have hmul : (rank b + 1) * L ≤ h * L :=
          Nat.mul_le_mul_right L (by omega)
        have hstep : (h + 1) * L = h * L + L := by rw [Nat.add_mul, Nat.one_mul]
        omega
      · exact dynRoute_drift_iter u (DynRoute.act hxy tail)

/-- General lower bound on interventions: any height function that vanishes on `goal`,
    cannot drop under `default`, and drops by at most `1` under `intervene` bounds
    every route's intervention count from below. -/
theorem intervention_floor (dflt : S → S) (intervene : S → S → Prop) (goal : S → Prop)
    (height : S → Nat)
    (zero : ∀ a, goal a → height a = 0)
    (drift_drop : ∀ a, 0 < height a → height a ≤ height (dflt a))
    (act_drop : ∀ a b, 0 < height a → intervene a b → height a ≤ height b + 1)
    {s₀ : S} {k steps : Nat}
    (r : DynRoute dflt intervene goal s₀ k steps) :
    height s₀ ≤ k := by
  induction r with
  | stop hg => exact Nat.le_of_eq (zero _ hg)
  | @drift x _ _ _ ih =>
    by_cases pos : 0 < height x
    · exact Nat.le_trans (drift_drop x pos) ih
    · omega
  | @act x y _ _ hxy _ ih =>
    by_cases pos : 0 < height x
    · exact Nat.le_trans (act_drop x y pos hxy) (Nat.add_le_add_right ih 1)
    · omega

/-- Obstruction compatibility: any closed set `C` (closed under both `default` and
    `intervene`) containing `s₀` and missing `goal` refutes every `(A, rank, L)`
    rank-descent rule starting at `s₀`. -/
theorem closed_refutes_descent (dflt : S → S) (intervene : S → S → Prop) (goal : S → Prop)
    (C : S → Prop) {s₀ : S} (hs₀ : C s₀)
    (hclosed_dflt : ∀ a, C a → C (dflt a))
    (hclosed_act : ∀ a b, C a → intervene a b → C b)
    (hmiss : ∀ a, C a → ¬ goal a)
    (A : S → Prop) (rank : S → Nat) (L : Nat) (init : A s₀) :
    ¬ (∀ a, A a →
        (∃ u ≤ L, goal (iter dflt u a)) ∨
        (∃ u ≤ L, ∃ b, intervene (iter dflt u a) b ∧ A b ∧ rank b < rank a)) := by
  intro rule
  obtain ⟨k, steps, _, _, route⟩ :=
    ranked_descent_bound dflt intervene goal A rank L init rule
  have go : ∀ {x k' s'}, C x → DynRoute dflt intervene goal x k' s' → False := by
    intro x k' s' hx r
    induction r with
    | stop hg => exact hmiss _ hx hg
    | drift _ ih => exact ih (hclosed_dflt _ hx)
    | act hxy _ ih => exact ih (hclosed_act _ _ hx hxy)
  exact go hs₀ route

end Dynamics

end Unified.Reachability
