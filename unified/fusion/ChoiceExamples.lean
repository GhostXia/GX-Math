import fusion.Choice
import fusion.Reseeding

namespace Unified.Choice

-- A single broken port. The sensor sees only its bank, not which port failed.
namespace Ports
def ports : List (Fin 3) := [0, 1, 2]
def bank (w : Fin 3) (_ : Unit) := w.val % 2

theorem pairwise (u v : Fin 3) : ∃ a ∈ ports, u ≠ a ∧ v ≠ a := by
  revert u v
  decide

theorem triple : Minimal ports (fun w a => w ≠ a) ports :=
  ⟨tight.mpr (List.Subset.refl _), fun _ _ h => tight.mp h⟩

theorem bank_iff (D : List Unit) :
    (∀ y, Common ports (fun w a => w ≠ a) (Fiber D bank 0 y)) ↔ () ∈ D := by
  rw [hitting_iff (by decide)]
  constructor
  · intro hit
    obtain ⟨i, hi, _⟩ := hit ports triple
    exact hi
  · intro hi U h
    have sub := tight.mp h.1
    exact ⟨(), hi, 0, sub (by decide), 1, sub (by decide), by decide⟩

def spare (r : Nat) : Fin 3 := if r = 0 then 1 else 0

theorem safe : ∀ w, w ≠ spare (bank w ()) := by decide

theorem hidden : ¬ ∃ g : List Nat → Bool, ∀ w, g ([()].map (bank w)) = decide (w = 2) := by
  intro h
  have eq := (label_iff (D := [()]) (read := bank) (fun w => decide (w = 2))).mpr h
  exact (by decide : decide ((0 : Fin 3) = 2) ≠ decide ((2 : Fin 3) = 2)) (eq 0 2 (by decide))

#print axioms bank_iff
#print axioms hidden
end Ports

namespace Rows6142
open FiniteSwitching
open CycleReflection (Reflects signed sources)
open NonErgodicParityDynamics (IsPrime isPrimeB isPrimeB_eq_true_iff)
open Reseeding (Repair repair_at_6142)

-- false = alternate, true = repaired. Only the ordered residues are public.
def row (b : Bool) : Nat × Nat := if b then (3157, 2985) else (2737, 3405)

theorem identify (b : Bool) (x y : Int) (r : if b then Repair x y else Row6142 true x y)
    (hx : signed x = -1) (hy : signed y = -1) : (x.natAbs, y.natAbs) = row b := by
  cases b
  · obtain ⟨rfl, rfl⟩ := (paths_at_6142 true).2.2.2 x y r hx hy
    rfl
  · change Repair x y at r
    cases r <;> revert hx hy <;> decide

theorem realized (b : Bool) : ∃ x y : Int, (if b then Repair x y else Row6142 true x y) ∧
    signed x = -1 ∧ signed y = -1 ∧ (x.natAbs, y.natAbs) = row b := by
  cases b
  · obtain ⟨x, y, r, hx, hy, _⟩ := reseed_at_6142
    exact ⟨x, y, r, hx, hy, identify false x y r hx hy⟩
  · obtain ⟨x, y, r, hx, hy⟩ := repair_at_6142.2.2.2.2.1
    exact ⟨x, y, r, hx, hy, identify true x y r hx hy⟩

def seeds (b : Bool) := sources (row b).1 ++ sources (row b).2
def actions : List Nat := [3, 5, 7, 11, 17, 23, 41, 199, 227]

-- Check completeness, since sources by itself only returns three slots per end.
theorem legal (b : Bool) (p : Nat) :
    p ∈ seeds b ↔ IsPrime p ∧ (p ∣ (row b).1 ∨ p ∣ (row b).2) := by
  have data : ∀ a ∈ seeds b, isPrimeB a = true ∧ (a ∣ (row b).1 ∨ a ∣ (row b).2) := by
    cases b <;> decide
  constructor
  · intro h
    exact ⟨isPrimeB_eq_true_iff.mp (data p h).1, (data p h).2⟩
  · rintro ⟨hp, hd⟩
    apply covered (N := (row b).1 * (row b).2) (p := 0) (fun a ha => (data a ha).1)
    · cases b <;> decide
    · exact ⟨hp, hd.elim (fun d => Nat.dvd_mul_right_of_dvd d _)
        (fun d => Nat.dvd_mul_left_of_dvd d _)⟩

theorem menu (b : Bool) : seeds b ⊆ actions := by
  cases b <;> decide

def success (B : Nat) (b : Bool) (p : Nat) :=
  (IsPrime p ∧ (p ∣ (row b).1 ∨ p ∣ (row b).2)) ∧ ∃ k ≤ B, Route 6142 (Reflects 6142) p k

def start (b : Bool) := if b then 11 else 23

open ReflectionDescentDynamics (iterPsi)

-- The one-switch shortcut 23 → 29 is optional. The first free hit takes two edges.
theorem first_free_hit : (∀ t < 2, ¬ Reflects 6142 (iterPsi 6142 t 23)) ∧
    Reflects 6142 (iterPsi 6142 2 23) := by
  constructor
  · rintro t ht ⟨q, _, prime, eq, _⟩
    have composite : isPrimeB (6142 - iterPsi 6142 t 23) = false := by
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> decide
    rw [show 6142 - iterPsi 6142 t 23 = q by omega, isPrimeB_eq_true_iff.mpr prime] at composite
    contradiction
  · rw [show iterPsi 6142 2 23 = 659 by decide]
    exact ⟨5483, isPrimeB_eq_true_iff.mp (by decide), isPrimeB_eq_true_iff.mp (by decide),
      by decide, by decide, by decide⟩

theorem wins (b : Bool) (B : Nat := 1) : start b ∈ actions ∧ success B b (start b) := by
  cases b
  · exact ⟨by decide, (legal false 23).mp (by decide), 0, Nat.zero_le _,
      drift (N := 6142) (p := 23) (by decide)
        ⟨isPrimeB_eq_true_iff.mp (by decide), by decide, by decide, by decide⟩
        2 (.stop first_free_hit.2)⟩
  · exact ⟨by decide, (legal true 11).mp (by decide), 0, Nat.zero_le _, .stop repair_at_6142.2.2.2.1⟩

-- The first row alone reduces any surviving menu to at most one candidate.
theorem only23 {B p : Nat} (h : success B false p) : p = 23 := by
  have check : ∀ q ∈ seeds false, q = 23 ∨ q ∈ closed6142 := by decide
  rcases check p ((legal false p).mpr h.1) with eq | mem
  · exact eq
  obtain ⟨k, _, route⟩ := h.2
  exact False.elim (reachable_iff.mp ⟨k, route⟩ (closed_at_6142 p mem).2)

theorem blocked (B : Nat) : Conflict actions (success B) [false, true] := by
  intro p _
  by_cases h : p = 23
  · subst p
    exact ⟨true, by decide, fun s => (by decide : 23 ∉ seeds true) ((legal true 23).mpr s.1)⟩
  · exact ⟨false, by decide, fun s => h (only23 s)⟩

inductive Probe where
  | left | right | extra
  deriving DecidableEq
open Probe

def obs (b : Bool) : Probe → Nat
  | left => (row b).1 % 210
  | right => (row b).2 % 210
  | extra => (row b).1 % 8

theorem coarse (B : Nat) : ¬ Common actions (success B) (Fiber [left, right] obs 0 (obs false)) :=
  (blocked B).refute (by intro b _; cases b <;> apply exact_iff.mpr <;> decide)

def pick (residue : Nat) := if residue = 1 then 23 else 11

theorem correct (b : Bool) (B : Nat := 1) : success B b (pick (obs b extra)) := by
  cases b
  · exact (wins false B).2
  · exact (wins true B).2

theorem sharp (D : List Probe) (B : Nat := 1) :
    (∀ y, Common actions (success B) (Fiber D obs 0 y)) ↔ extra ∈ D := by
  constructor
  · intro ok
    obtain ⟨i, hi, u, _, v, _, diff⟩ := (blocked B).hit (by decide) ok
    cases i
    · exact False.elim (diff (by cases u <;> cases v <;> rfl))
    · exact False.elim (diff (by cases u <;> cases v <;> rfl))
    · exact hi
  · intro hi y
    refine ⟨pick (y extra), ?_, ?_⟩
    · unfold pick
      split <;> decide
    · intro b hb
      rw [← exact_iff.mp hb extra hi]
      exact correct b B

#print axioms realized
#print axioms legal
#print axioms first_free_hit
#print axioms wins
#print axioms only23
#print axioms coarse
#print axioms correct
#print axioms sharp
end Rows6142
end Unified.Choice
