import fusion.Transfer
import fusion.ChoiceExamples
import fusion.ReachabilityExamples
import fusion.SignedEnergyExamples
import fusion.FiniteSwitching

/- Instantiations of Project G (`Unified.Transfer`):
   1. Cross-domain positive reuse (budgeted lift, dynamic rank-descent lift, executable policy lift).
   2. Arithmetic impossibility return (`N = 6142` simulation onto a 2-state trap).
   3. All FOUR mapping-failure counterexamples (state-merging projection, unliftable path,
      cost inflation, goal distortion).
   4. ProofMesh-inspired cross-domain witnesses (`L-erdos-p282` modular lift failure,
      `L-collatz-descent-open-v2` exact `Link` transfer `3 → 1` and `31 → 27`). -/
namespace Unified.Transfer.Examples

open Unified.Reachability (Reach Closed Blocked BReach BClosed DynRoute)
open Unified.Reachability.Examples (cycleExitStep cycleExitCost LockedState
  lockedDefault lockedSwitch lockedGoal lockedActive lockedRank)
open NonErgodicParityDynamics (isPrimeB isPrimeB_eq_true_iff)
open MultiOrbitSiphonDynamics (crnEdge)
open CycleReflection (Reflects)
open FiniteSwitching (closed6142)

section PositiveReuse

/-- Concrete product system adding an auxiliary parity/tag bit `Bool` to `LockedState`. -/
def prodDefault (p : LockedState × Bool) : LockedState × Bool :=
  (lockedDefault p.1, !p.2)

def prodSwitch (p q : LockedState × Bool) : Prop :=
  lockedSwitch p.1 q.1 ∧ q.2 = p.2

def prodGoal (p : LockedState × Bool) : Prop := lockedGoal p.1

/-- Cross-domain positive reuse (Part F → G): lift the abstract `LockedState` rank-descent
    rule to ANY concrete product state `(l2a, tag)` preserving `k ≤ 2` and `steps ≤ 8`. -/
theorem prod_locked_descent_transfer (tag : Bool) :
    ∃ k steps, k ≤ 2 ∧ steps ≤ 8 ∧
      DynRoute prodDefault prodSwitch prodGoal (.l2a, tag) k steps := by
  let m : DynLiftMorphism prodDefault prodSwitch prodGoal
      lockedDefault lockedSwitch lockedGoal := {
    φ := Prod.fst
    dflt_comm := fun _ => rfl
    act_lift := fun s b hsw => ⟨(b, s.2), rfl, hsw, rfl⟩
    goal_reflect := fun _ hg => hg
  }
  have h := transfer_ranked_descent m lockedActive lockedRank 2
    (s₀ := (.l2a, tag)) trivial (by
      intro a ha
      cases a with
      | l2a => exact .inr ⟨2, Nat.le_refl _, .l1a, trivial, trivial, by decide⟩
      | l1a => exact .inr ⟨2, Nat.le_refl _, .pre0, trivial, trivial, by decide⟩
      | pre0 => exact .inl ⟨2, Nat.le_refl _, rfl⟩
      | _ => cases ha)
  simpa [m, lockedRank] using h

/-- Concrete 4-state tagged system lifting the abstract 3-state `cycleExit` system
    with cost scaling `cScale = 2` (abstract `B = 1` lifts to concrete `B = 2`). -/
def taggedStep (p q : Nat × Bool) : Prop := cycleExitStep p.1 q.1 ∧ q.2 = !p.2
def taggedCost (p q : Nat × Bool) : Nat := 2 * cycleExitCost p.1 q.1
def taggedGoal (p : Nat × Bool) : Prop := p.1 = 2

theorem tagged_cycle_lift_reuse (tag : Bool) :
    ∃ k', k' ≤ 2 ∧ BReach taggedStep taggedCost taggedGoal (0, tag) k' 2 := by
  let m : LiftMorphism taggedStep taggedCost taggedGoal
      cycleExitStep cycleExitCost (fun s => s = 2) := {
    φ := Prod.fst
    cScale := 2
    goal_reflect := fun _ hg => hg
    step_lift := fun s a' hst => ⟨(a', !s.2), rfl, ⟨hst, rfl⟩, Nat.le_refl _⟩
  }
  have h1 : BReach cycleExitStep cycleExitCost (fun s => s = 2) 0 1 2 := by
    have h := BReach.step (step := cycleExitStep) (cost := cycleExitCost)
      (goal := fun s => s = 2) (a := 0) (b := 1) trivial
      (BReach.step (a := 1) (b := 2) trivial (BReach.stop rfl))
    simpa [cycleExitCost] using h
  simpa [m] using lift_breach m (s₀ := (0, tag)) (B := 1) (Nat.le_refl 1) h1

/-- Executable policy transfer (Part A/C → G): lift the 3-port parity policy from
    `ChoiceExamples` to a concrete 6-state `(port, tag)` system without changing readings. -/
theorem tagged_port_policy_transfer :
    let actsC : List (Fin 3 × Bool) := [(0, false), (1, false), (2, false)]
    let SC : (Fin 3 × Bool) → (Fin 3 × Bool) → Prop := fun w a => w.1 ≠ a.1
    let RC : Bool → (Fin 3 × Bool) → Prop := fun y w => decide (w.1.val % 2 = 0) = y
    let gC : Bool → (Fin 3 × Bool) := fun y => (if y then 1 else 0, false)
    ∀ y, gC y ∈ actsC ∧ ∀ w, RC y w → SC w (gC y) := by
  intro actsC SC RC gC
  let actsA : List (Fin 3) := [0, 1, 2]
  let SA : Fin 3 → Fin 3 → Prop := fun w a => w ≠ a
  let RA : Bool → Fin 3 → Prop := fun y w => decide (w.val % 2 = 0) = y
  let m : ChoiceMorphism actsC SC RC actsA SA RA := {
    φ := Prod.fst
    ψ := id
    lift := fun a => (a, false)
    read_compat := fun _ _ h => h
    act_mem := fun aa _ => by
      obtain ⟨v, hv⟩ := aa
      rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl <;>
        simp [actsC, Fin.ext_iff]
    success_reflect := fun _ _ h => h
  }
  exact transfer_executable_policy m (fun y => if y then 1 else 0) (by
    intro y
    cases y
    · refine ⟨by decide, fun w hw => ?_⟩
      obtain ⟨v, hv⟩ := w
      rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl <;>
        simp_all [SA, RA]
    · refine ⟨by decide, fun w hw => ?_⟩
      obtain ⟨v, hv⟩ := w
      rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl <;>
        simp_all [SA, RA])

end PositiveReuse

section ArithmeticReturn

/-- 2-state abstract boolean trap: `false` is closed and misses `goal`, `true` is outside. -/
def trapStep (a b : Bool) : Prop := a = false → b = false
def trapGoal (a : Bool) : Prop := a = true

/-- Arithmetic impossibility return: simulate `N = 6142` (`crnEdge 6142`, `Reflects 6142`)
    onto the 2-state trap via `φ p := decide (p ∉ closed6142)` and pull back `Blocked`.
    Added arithmetic assumptions (explicitly required):
    (1) every `p ∈ closed6142` has composite `6142 - p`, and
    (2) every `p ∈ closed6142` has `6142 - p ∣ closed6142.prod ^ 4`. -/
theorem arithmetic_6142_obstruction_via_sim :
    Blocked (crnEdge 6142) (fun p => p ∈ closed6142) (Reflects 6142) := by
  have data : ∀ a ∈ closed6142, isPrimeB a = true ∧ isPrimeB (6142 - a) = false ∧
      6142 - a ∣ closed6142.prod ^ 4 := by decide
  have closed_edge (a b : Nat) (ha : a ∈ closed6142) (e : crnEdge 6142 a b) : b ∈ closed6142 :=
    FiniteSwitching.covered (fun c hc => (data c hc).1) (data a ha).2.2 e
  let φ : Nat → Bool := fun p => if p ∈ closed6142 then false else true
  exact pullback_closed (stepA := trapStep) (goalA := trapGoal) φ
    (fun p hp => by
      by_cases h : p ∈ closed6142
      · obtain ⟨b, _, pr, eq, _⟩ := hp
        have hd := (data p h).2.1
        rw [show 6142 - p = b by omega, isPrimeB_eq_true_iff.mpr pr] at hd
        contradiction
      · simp [φ, h, trapGoal])
    (fun p q e => by
      intro hfp
      by_cases hp : p ∈ closed6142
      · have hq := closed_edge p q hp e
        simp [φ, hq]
      · simp [φ, hp] at hfp)
    (CA := fun b => b = false)
    (fun p hp => by simp [φ, hp])
    (fun a b ha hst => hst ha)
    (fun a ha hg => by rw [ha] at hg; cases hg)

end ArithmeticReturn

section FourFailureModes

/-- Failure 1 (projection merges states): collapsing two conflicting concrete worlds
    into one abstract world makes `Choice.Common` hold abstractly while failing concretely. -/
theorem failure_1_projection_merges_states :
    let actsA : List (Fin 2) := [0, 1]
    let SA : Unit → Fin 2 → Prop := fun _ _ => True
    let SC : Fin 2 → Fin 2 → Prop := fun w a => w = a
    Choice.Common actsA SA (fun _ => True) ∧
    ¬ Choice.Common actsA SC (fun _ => True) := by
  intro actsA SA SC
  refine ⟨⟨0, by decide, fun _ _ => trivial⟩, ?_⟩
  have hconf : Choice.Conflict actsA SC [0, 1] := by
    intro a _
    obtain ⟨v, hv⟩ := a
    rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl
    · exact ⟨1, by decide, by simp [SC, Fin.ext_iff]⟩
    · exact ⟨0, by decide, by simp [SC, Fin.ext_iff]⟩
  exact hconf.refute (fun _ _ => trivial)

/-- Failure 2 (abstract path cannot be lifted): `φ(0)=0, φ(1)=0, φ(2)=1` with abstract
    edge `0 → 1` (`goalA 1`), concrete edge ONLY `1 → 2`. State `0` reaches `goalA` in
    1 abstract step yet is completely blocked concretely. -/
def fail2StepC (a b : Nat) : Prop := a = 1 ∧ b = 2
def fail2StepA (a b : Nat) : Prop := a = 0 ∧ b = 1
def fail2Phi (n : Nat) : Nat := if n = 2 then 1 else 0

theorem failure_2_abstract_path_not_liftable :
    (∃ n, Reach fail2StepA (fun s => s = 1) (fail2Phi 0) n) ∧
    Blocked fail2StepC (fun s => s = 0) (fun s => s = 2) := by
  refine ⟨⟨1, .step ⟨rfl, rfl⟩ (.stop rfl)⟩, ?_⟩
  refine ⟨fun s => s = 0, fun _ h => h, ?_, ?_⟩
  · intro a b ha hst
    obtain ⟨h1, _⟩ := hst
    rw [ha] at h1
    cases h1
  · intro a ha hg
    omega

/-- Failure 3 (cost inflation): identical graph `0 → 1` and exact lifting, but
    `costA 0 1 = 1 < 2 = costC 0 1`. Abstract succeeds at `B = 1`, concrete fails at `B = 1`. -/
def step01 (a b : Nat) : Prop := a = 0 ∧ b = 1

theorem failure_3_cost_inflation :
    (∃ k n, k ≤ 1 ∧ BReach step01 (fun _ _ => 1) (fun s => s = 1) 0 k n) ∧
    (¬ ∃ k n, k ≤ 1 ∧ BReach step01 (fun _ _ => 2) (fun s => s = 1) 0 k n) ∧
    (∃ k n, k ≤ 2 ∧ BReach step01 (fun _ _ => 2) (fun s => s = 1) 0 k n) := by
  refine ⟨⟨1, 1, Nat.le_refl _, .step ⟨rfl, rfl⟩ (.stop rfl)⟩, ?_,
    ⟨2, 1, Nat.le_refl _, .step ⟨rfl, rfl⟩ (.stop rfl)⟩⟩
  rintro ⟨k, n, hk, br⟩
  cases br with
  | stop hg => cases hg
  | step hst tail =>
    obtain ⟨_, rfl⟩ := hst
    cases tail with
    | stop _ => omega
    | step hst' _ => cases hst'.1

/-- Failure 4 (goal distortion): identical zero-cost graph with `goalA (φ s) = True`
    while `goalC s = False`. Abstract succeeds in 0 steps, concrete is blocked forever. -/
theorem failure_4_goal_distortion :
    (∃ n, Reach (fun _ _ : Unit => False) (fun _ : Unit => True) () n) ∧
    Blocked (fun _ _ : Nat => False) (fun s => s = 0) (fun _ => False) := by
  refine ⟨⟨0, .stop trivial⟩,
    ⟨fun _ => True, fun _ _ => trivial, fun _ _ _ h => False.elim h, fun _ _ hg => hg⟩⟩

end FourFailureModes

section ProofMeshCrossDomain

/-- ProofMesh `L-erdos-p282` witness: concrete base triple `(y=7, d=2, c=1)` fails the
    Step-0 mod-2 lifting congruence `1*(u₀+u₁) ≡ 2*u₀² + 1 (mod 2)` for all odd `u₀, u₁`. -/
theorem p282_modular_lift_failure :
    ∀ u0 u1 : Nat, u0 % 2 = 1 → u1 % 2 = 1 →
      (1 * (u0 + u1)) % 2 ≠ (2 * u0 * u0 + 1) % 2 := by
  intro u0 u1 h0 h1
  have hl : (1 * (u0 + u1)) % 2 = 0 := by omega
  have hr : (2 * u0 * u0 + 1) % 2 = 1 := by
    rw [Nat.mul_assoc]
    omega
  rw [hl, hr]
  decide

/-- ProofMesh `L-collatz-descent-open-v2` exact `Link` transfer witnesses:
    `T(x) = if x%2=0 then x/2 else (3x+1)/2`. -/
def collatzT (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def collatzIter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => collatzIter n (collatzT x)

def collatzW (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if x % 2 = 1 then 1 else 0) + collatzW (collatzT x) n

def collatzGood (x k : Nat) : Prop := ∀ n, n ≤ k → 2 ^ n ≤ 3 ^ collatzW x n

def collatzLink (x y i j : Nat) : Prop :=
  0 < y ∧ y < x ∧ collatzGood y i ∧ collatzIter i y = collatzIter j x ∧
    2 ^ i * 3 ^ collatzW x j ≤ 2 ^ j * 3 ^ collatzW y i

/-- Certified `Link` transfers: `31` links directly down to `27` (`i=3, j=0`), and
    `3` links down to `1` (`i=0, j=5`). -/
theorem collatz_link_descent_transfer :
    collatzLink 3 1 0 5 ∧ collatzLink 31 27 3 0 := by
  refine ⟨⟨by decide, by decide, ?_, by decide, by decide⟩,
    ⟨by decide, by decide, ?_, by decide, by decide⟩⟩
  · intro n hn
    have : n = 0 := by omega
    subst n; decide
  · intro n hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

end ProofMeshCrossDomain

end Unified.Transfer.Examples
