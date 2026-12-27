import ArithmeticFiberEnergyTheorem

/- A stress test for the fiber master. Weights are doubled, so 1 represents
   a half and a full product coefficient is 4. Pair (i,j) is encoded by 8*i+j. -/
namespace CyclicFactorTest
open ArithmeticFiberEnergyTheorem

def pairs := List.range 64
def degree (x : Nat) := x / 8 + x % 8
def residue (x : Nat) := degree x % 8
def a (i : Nat) : Int := if i = 0 then 2 else if i = 2 ∨ i = 6 then 1 else 0
def b (j : Nat) : Int := if j % 4 = 0 then 2 else if j % 2 = 1 then 1 else 0
def mixed (x : Nat) := a (x / 8) * b (x % 8)
def fair (x : Nat) : Int := (if x / 8 < 2 then 2 else 0) * (if x % 2 = 0 then 2 else 0)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem test :
    (∀ r : Fin 8, fiberSum pairs residue mixed r = 4 ∧
      fiberSum pairs residue fair r = 4) ∧
    a 2 = 1 ∧ b 1 = 1 ∧
    fiberSum pairs degree mixed 1 = 2 ∧ fiberSum pairs degree fair 1 = 4 := by
  decide +kernel

-- No choice of involution or two-level partition recovers the lost distinction.
theorem blind (p m : Nat) (hm : 0 < m) (size : p * m = 8) (σ : Nat → Nat)
    (hc : ∀ r, r < p * m → σ r < p * m)
    (hi : ∀ r, r < p * m → σ (σ r) = r) :
    fiberInvolutionEnergy pairs residue σ p m mixed =
      fiberInvolutionEnergy pairs residue σ p m fair ∧
    fiberDiffEnergy pairs residue p m mixed = fiberDiffEnergy pairs residue p m fair ∧
    fiberSum pairs degree mixed 9 - fiberSum pairs degree fair 9 = 2 := by
  have bound : ∀ x ∈ pairs, degree x < 2 * (p*m) := by
    rw [size]
    intro x hx
    have hx' : x < 64 := List.mem_range.mp hx
    unfold degree
    omega
  have same : ∀ r, r < p*m → fiberSum pairs (fun x => degree x % (p*m)) mixed r =
      fiberSum pairs (fun x => degree x % (p*m)) fair r := by
    rw [size]
    intro r hr
    exact (test.1 ⟨r,hr⟩).1.trans (test.1 ⟨r,hr⟩).2.symm
  have h := fiber_two_lift_master pairs degree σ p m hm hc hi bound mixed fair same
  simp only [size] at h
  refine ⟨h.1,h.2.1,?_⟩
  have gap := h.2.2 1 (by decide)
  rw [test.2.2.2.1, test.2.2.2.2, show 1 + 8 = (9 : Nat) by decide] at gap
  omega

#print axioms test
#print axioms blind
end CyclicFactorTest
