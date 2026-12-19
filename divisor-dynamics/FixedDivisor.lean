import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum

/-! A local obstruction to testing a family of fixed divisors at two inputs. -/
namespace FixedDivisor

def value (n x : ℕ) := x^(2*n+1) - x

private theorem squareDvd {p y j : ℕ} (hp : p.Prime) (unit : ¬ p ∣ y)
    (mult : p * (p-1) ∣ 2*j) : p^2 ∣ value j y := by
  have cp := (hp.coprime_iff_not_dvd.mpr unit).symm.pow_right 2
  let u := ZMod.unitOfCoprime y cp
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h : u ^ Fintype.card (ZMod (p^2))ˣ = 1 := pow_card_eq_one
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by decide)] at h
  have e : u ^ (p*(p-1)) = 1 := by simpa using h
  obtain ⟨k,hk⟩ := mult
  have z : u^(2*j) = 1 := by rw [hk,pow_mul,e,one_pow]
  have m : y^(2*j) ≡ 1 [MOD p^2] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
    exact congrArg Units.val z
  have pos : 0 < y := Nat.pos_of_ne_zero (fun h0 => unit (h0 ▸ dvd_zero _))
  unfold value
  rw [pow_succ y]
  apply (Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_left y (pow_pos pos _))).mp
  simpa only [one_mul] using m.symm.mul_right y

/-- At i, a false positive forces the second input to be a unit.
At j, the first value and every unit input carry a repeated factor. -/
theorem collision {p a i j L H : ℕ} (hp : p.Prime) (sq : p^2 ∣ value j a) (hit : p ∣ value i a)
    (absent : ¬ p ∣ L) (mult : p*(p-1) ∣ 2*j) (simple : ¬ p^2 ∣ H)
    (b : ℕ) (first : Nat.gcd (value i a) (value i b) = L) :
    Nat.gcd (value j a) (value j b) ≠ H := by
  have good (x : ℕ) (d : p ∣ x) : p ∣ value i x :=
    Nat.dvd_sub (dvd_pow d (by omega)) d
  have ub : ¬ p ∣ b := fun d => absent (first ▸ Nat.dvd_gcd hit (good b d))
  intro last
  exact simple (last ▸ Nat.dvd_gcd sq (squareDvd hp ub mult))

theorem anchorTwo (b : ℕ) (first : Nat.gcd (value 4 2) (value 4 b) = 30) :
    Nat.gcd (value 136 2) (value 136 b) ≠ 69870 :=
  collision (p := 17) (by decide) (squareDvd (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) b first

#print axioms collision
#print axioms anchorTwo
end FixedDivisor
