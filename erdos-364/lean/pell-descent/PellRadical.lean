import PellEscape

/-! Entry 081. A radical bound on a Pell window with a prescribed multiplier. -/
namespace PellDescent.Escape
def radical (n : ℕ) := ∏ p ∈ n.primeFactors, p

private lemma radPos (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
local notation "Q" => halfLucas

/-- The multiplier must supply each missing second copy of a prime. -/
theorem radicalDebt {d u : ℕ} (od : Odd d) (ou : Odd u)
    (big : Powerful (Q (d*u))) :
    radical (Q d) ^ 2 ∣ Q d * Nat.gcd (Q d) u := by
  rw [radical, ← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp (Nat.Coprime.pow 2 2
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr ne))
  · intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    by_cases sq : p^2 ∣ Q d
    · exact dvd_mul_of_dvd_left sq _
    rw [pow_two]
    exact mul_dvd_mul dv (Nat.dvd_gcd dv (halfForce od ou rfl big p pr dv sq))

/-- The two neighbors of the square have a common factor 2.
The odd-index norm makes the upper neighbor twice a square. -/
theorem windowRadical {d : ℕ} (od : Odd d) (large : 1 < Q d) :
    let m := Q d ^ 2 - 1
    radical (m * (m+1) * (m+2)) ^ 2 ≤ m^3 * radical (Q d)^2 := by
  intro m
  have norm : Q d^2 + 1 = 2 * R d^2 := (halfOdd od).1
  have e : m + 1 = Q d^2 := Nat.sub_add_cancel (by nlinarith)
  have e' : m+2 = 2*R d^2 := by omega
  have mp : 0 < m := by nlinarith
  have rp : 0 < R d := by nlinarith
  have ev : 2 ∣ m := by omega
  have dv : radical (m * (m+1) * (m+2)) ∣ m * radical (Q d) * R d := by
    rw [radical, Nat.prod_primeFactors_dvd_iff
      (by have := radPos (Q d); positivity)]
    intro p hp
    obtain ⟨pr,pd,_⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨pr,?_,by have := radPos (Q d); positivity⟩
    rw [e,e'] at pd
    rcases pr.dvd_mul.mp pd with h|h
    · apply dvd_mul_of_dvd_left
      rcases pr.dvd_mul.mp h with h|h
      · exact dvd_mul_of_dvd_left h _
      · apply dvd_mul_of_dvd_right
        rw [radical]
        exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr
          ⟨pr,pr.dvd_of_dvd_pow h,(halfPos d).ne'⟩)
    · rcases pr.dvd_mul.mp h with h|h
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h.trans ev) _) _
      · exact dvd_mul_of_dvd_right (pr.dvd_of_dvd_pow h) _
  have l := Nat.le_of_dvd (by have := radPos (Q d); positivity) dv
  calc
    _ ≤ (m * radical (Q d) * R d)^2 := Nat.pow_le_pow_left l 2
    _ = (m * radical (Q d))^2 * (R d)^2 := mul_pow _ _ _
    _ ≤ (m * radical (Q d))^2 * m := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- Only a fixed-gap radical estimate at this single window is assumed. -/
theorem multiplierBound {d u A : ℕ} (od : Odd d) (ou : Odd u) (large : 1 < Q d)
    (big : Powerful (Q (d*u)))
    (lower : let m := Q d^2 - 1
             m^15 ≤ A * radical (m * (m+1) * (m+2))^8) :
    Q d^2 ≤ 8 * A * Nat.gcd (Q d) u ^ 4 := by
  let m := Q d^2 - 1
  let g := Nat.gcd (Q d) u
  have e : m + 1 = Q d^2 := Nat.sub_add_cancel (by nlinarith)
  have mp : 0 < m := by nlinarith
  have debt : radical (Q d)^2 ≤ Q d * g :=
    Nat.le_of_dvd (Nat.mul_pos (halfPos _) (Nat.gcd_pos_of_pos_left u (halfPos _)))
      (radicalDebt od ou big)
  have up := (windowRadical od large).trans (Nat.mul_le_mul_left _ debt)
  have b : m^3 ≤ A * Q d^4 * g^4 := by
    apply le_of_mul_le_mul_left _ (pow_pos mp 12)
    calc
      _ = m^15 := by ring
      _ ≤ _ := lower
      _ = A * (radical (m * (m+1) * (m+2))^2)^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left A (Nat.pow_le_pow_left up 4)
      _ = _ := by unfold m; ring
  apply le_of_mul_le_mul_left _ (pow_pos (halfPos d) 4)
  calc
    _ = (Q d^2)^3 := by ring
    _ ≤ (2*m)^3 := Nat.pow_le_pow_left (by omega) 3
    _ = 8*m^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left 8 b
    _ = _ := by unfold g; ring

#print axioms radicalDebt
#print axioms windowRadical
#print axioms multiplierBound
end PellDescent.Escape
