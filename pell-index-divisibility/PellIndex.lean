import Mathlib.Data.Nat.PrimeFin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.GCD.BigOperators

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify
namespace PellIndex
private theorem pellInduction (D A B : ℕ) (P : ℕ → ℕ → Prop)
    (hd : 1 < D) (hb : 0 < B) (unit : A^2 = D*B^2+1)
    (small : ∀ x : Fin A, ∀ y : Fin B, x.val^2 = D*y.val^2+1 → y.val = 0)
    (base : P 1 0)
    (step : ∀ u v, P u v → P (A*u+D*B*v) (B*u+A*v))
    (x y : ℕ) (he : x^2 = D*y^2+1) : P x y := by
  induction y using Nat.strong_induction_on generalizing x with
  | ind y ih =>
    by_cases hz : y = 0
    · subst y
      have : x = 1 := by nlinarith
      subst x
      exact base
    have hy : B ≤ y := by
      by_contra! h
      have hx : x < A := by
        by_contra! h'
        nlinarith only [he, unit, Nat.pow_le_pow_left h' 2,
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)) (show 0 < D by omega)]
      exact hz (small ⟨x,hx⟩ ⟨y,h⟩ he)
    have h₁ : D*B*y ≤ A*x := by
      by_contra! h
      nlinarith only [Nat.pow_le_pow_left h.le 2, congrArg (fun t => t*x^2) unit,
        congrArg (fun t => D*B^2*t) he, show 0 < x^2 by omega, Nat.zero_le (D*B^2)]
    have h₂ : B*x ≤ A*y := by
      by_contra! h
      nlinarith only [Nat.pow_lt_pow_left h (by decide : 2 ≠ 0), Nat.pow_le_pow_left hy 2,
        congrArg (fun t => t*y^2) unit, congrArg (fun t => B^2*t) he]
    have hxy : y ≤ B*x := by
      have : y ≤ x := by
        by_contra! h
        nlinarith [Nat.pow_le_pow_left h.le 2, Nat.le_mul_of_pos_left (y^2) (show 0 < D by omega)]
      exact this.trans (Nat.le_mul_of_pos_left x hb)
    have lt : A*y < B*x+y := by
      by_contra! h
      nlinarith only [Nat.pow_le_pow_left h 2, Nat.mul_le_mul_right y hxy,
        congrArg (fun t => t*y^2) unit, congrArg (fun t => B^2*t) he,
        Nat.zero_le (y^2), show 0 < B^2 from Nat.pow_pos hb]
    let u := A*x-D*B*y
    let v := A*y-B*x
    have hu : u+D*B*y = A*x := Nat.sub_add_cancel h₁
    have hv : v+B*x = A*y := Nat.sub_add_cancel h₂
    have hvlt : v < y := by omega
    have equations : u^2 = D*v^2+1 ∧ x = A*u+D*B*v ∧ y = B*u+A*v := by
      zify at hu hv unit he ⊢
      have eu : (u:ℤ) = A*x-(D:ℤ)*B*y := by linarith only [hu]
      have ev : (v:ℤ) = A*y-(B:ℤ)*x := by linarith only [hv]
      rw [eu, ev]
      refine ⟨?_, ?_, ?_⟩
      · linear_combination ((x:ℤ)^2-D*y^2)*unit + he
      · linear_combination -(x:ℤ)*unit
      · linear_combination -(y:ℤ)*unit
    rw [equations.2.1, equations.2.2]
    exact step u v (ih v hvlt u equations.1)

def pellPower (D A B : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | k+1 => let z := pellPower D A B k
           (A*z.1+D*B*z.2, B*z.1+A*z.2)

-- A*y ≡ k*B*x mod D. Every common divisor of D and y divides k*B.
theorem forcedPell (D A B : ℕ)
    (hd : 1 < D) (hb : 0 < B) (unit : A^2 = D*B^2+1)
    (small : ∀ x : Fin A, ∀ y : Fin B, x.val^2 = D*y.val^2+1 → y.val = 0)
    (x y : ℕ) (he : x^2 = D*y^2+1) :
    ∃ k : ℕ, pellPower D A B k = (x,y) ∧ Nat.gcd D y ∣ k*B := by
  let P := fun u v => ∃ k : ℕ, pellPower D A B k = (u,v) ∧ A*v ≡ k*B*u [MOD D]
  have step : ∀ u v, P u v → P (A*u+D*B*v) (B*u+A*v) := by
    rintro u v ⟨k, eq, hm⟩
    refine ⟨k+1, by simp [pellPower, eq], ?_⟩
    have hz : A*u+D*B*v ≡ A*u [MOD D] :=
      Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right D B) v)
    calc
      A*(B*u+A*v) = A*(B*u)+A*(A*v) := by ring
      _ ≡ A*(B*u)+A*(k*B*u) [MOD D] := (hm.mul_left A).add_left _
      _ = (k+1)*B*(A*u) := by ring
      _ ≡ (k+1)*B*(A*u+D*B*v) [MOD D] := hz.symm.mul_left _
  obtain ⟨k, eq, hm⟩ := pellInduction D A B P hd hb unit small
    ⟨0,rfl,by simp [Nat.ModEq]⟩ step x y he
  refine ⟨k,eq,?_⟩
  have hx : x^2 ≡ 1 [MOD D] := by rw [he]; exact Nat.add_modEq_right_iff.mpr (dvd_mul_right D _)
  have hc : A*y*x ≡ k*B [MOD D] := calc
    A*y*x ≡ k*B*x*x [MOD D] := hm.mul_right x
    _ = k*B*x^2 := by ring
    _ ≡ k*B*1 [MOD D] := hx.mul_left _
    _ = k*B := mul_one _
  exact (hc.dvd_iff (Nat.gcd_dvd_left D y)).mp
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_right D y) A) x)

def rad (n : ℕ) := n.primeFactors.prod id

-- Applies to (m,n) = (n,n+1), (n+1,n+2) and (n,n+2).
theorem pairIndex {m n a b A B X t : ℕ}
    (hm : 0 < m) (hn : 0 < n)
    (ha : m = rad m ^ 2 * a) (hb : n = rad n ^ 2 * b)
    (hd : 1 < a*b) (hB : 0 < B) (unit : A^2 = a*b*B^2+1)
    (small : ∀ x : Fin A, ∀ y : Fin B, x.val^2 = a*b*y.val^2+1 → y.val = 0)
    (he : X^2 = m*n*t^2+1) :
    ∃ k : ℕ, pellPower (a*b) A B k = (X,rad m*rad n*t) ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ a*b → ¬ p ∣ B → p ∣ k := by
  have eq : X^2 = a*b*(rad m*rad n*t)^2+1 := by
    calc
      _ = m*n*t^2+1 := he
      _ = (rad m^2*a)*(rad n^2*b)*t^2+1 := by rw [← ha, ← hb]
      _ = _ := by ring
  obtain ⟨k, hk, hdiv⟩ := forcedPell (a*b) A B hd hB unit small X _ eq
  refine ⟨k, hk, ?_⟩
  intro p hp hd' hnot
  have aux : ∀ r c : ℕ, 0 < r → r = rad r ^ 2 * c → p ∣ c → p ∣ rad r := by
    intro r c hr hr' hc
    have hpr : p ∣ r := hr' ▸ dvd_mul_of_dvd_right hc _
    exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp,hpr,hr.ne'⟩)
  have hy : p ∣ rad m * rad n := by
    rcases hp.dvd_mul.mp hd' with h|h
    · exact dvd_mul_of_dvd_left (aux m a hm ha h) _
    · exact dvd_mul_of_dvd_right (aux n b hn hb h) _
  exact (hp.dvd_mul.mp ((Nat.dvd_gcd hd' (dvd_mul_of_dvd_left hy t)).trans hdiv)).resolve_right hnot

#print axioms forcedPell
#print axioms pairIndex
end PellIndex
