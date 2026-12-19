import DivisorDynamics
import Mathlib.Tactic.IntervalCases

/-! Three strict rounds with prime exponents capped at two. -/
namespace DivisorDynamics
open Finset

private def price (a b c : ℕ) :=
  if b < c then (if a = 0 ∧ 0 < b then 4 else 3)
  else if a < b then 2 else 1

private lemma cost {a b c p C : ℕ} (hp : p.Prime) (ab : a ≤ b) (bc : b ≤ c)
    (lo : 0 < c) (hc : c ≤ 2) (first : 0 < a → C ≤ p)
    (second : a < b → C^2 ≤ p^(a+1)) (third : b < c → C^3 ≤ p^(b+1)) :
    C^price a b c ≤ p^c ∧
    (if 0 < a then 1 else 0) + 3*(if a < b then 1 else 0) +
      5*(if b < c then 1 else 0) ≤ 2*price a b c := by
  unfold price
  constructor
  · split
    next lt =>
      split
      next h =>
        obtain ⟨rfl,hb⟩ := h
        rw [show c = 2 by omega,show 4 = 2*2 by decide,pow_mul]
        exact Nat.pow_le_pow_left (by simpa using second hb) _
      next => exact (third lt).trans (Nat.pow_le_pow_right hp.pos lt)
    next =>
      split
      next lt => exact (second lt).trans (Nat.pow_le_pow_right hp.pos (by omega))
      next =>
        rw [pow_one]
        exact (first (by omega)).trans (Nat.le_self_pow (by omega) _)
  · split_ifs <;> omega

private lemma count {x y z : ℕ} (hz : 0 < z) (d : y ∣ z) :
    branches x y = ∑ p ∈ z.primeFactors, if x.factorization p < y.factorization p then 1 else 0 := by
  rw [branches,card_eq_sum_ones,sum_filter]
  apply sum_subset (Nat.primeFactors_mono d hz.ne')
  intro p h no
  have e := Nat.factorization_eq_zero_of_not_dvd (n := y) (p := p)
    (fun u => no (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,u,
      (Nat.pos_of_dvd_of_pos d hz).ne'⟩))
  simp [e]

theorem threeRound {C B : ℕ} {D : ℕ → ℕ} (pos : ∀ m > 0, 0 < D m)
    (hc : 2 ≤ C) (scale : ScaledTriggers C D)
    (width : ∀ t < 3, B ≤ branches (orbit D 1 t) (orbit D 1 (t+1)))
    (cap : ∀ p ∈ (orbit D 1 3).primeFactors, (orbit D 1 3).factorization p ≤ 2) :
    C^((9*B+1)/2) ≤ orbit D 1 3 := by
  let x := orbit D 1
  let v := fun t p => (x t).factorization p
  have hx : ∀ t, 0 < x t := orbitPos pos (by decide)
  have step (t : ℕ) : x t ∣ x (t+1) := Nat.dvd_lcm_left _ _
  have mono (t p : ℕ) : v t p ≤ v (t+1) p :=
    (Nat.factorization_le_iff_dvd (hx t).ne' (hx _).ne').mpr (step t) p
  have late (t p : ℕ) (hp : p.Prime) (h : v t p < v (t+1) p) :
      C^(t+1) ≤ p^(v t p+1) := by
    have d := (hp.pow_dvd_iff_le_factorization (hx (t+1)).ne').mpr h
    by_contra! lt
    have u := scaledPropagation pos (by decide : 0 < 1) scale (hx (t+1))
      (supportedAt pos (scale.small hc) (by decide) (t+1)) t _ d lt
    exact Nat.not_succ_le_self _ ((hp.pow_dvd_iff_le_factorization (hx t).ne').mp u)
  let S := (x 3).primeFactors
  let f := fun p => price (v 1 p) (v 2 p) (v 3 p)
  have each (p : ℕ) (h : p ∈ S) : C^f p ≤ p^v 3 p ∧
      (if 0 < v 1 p then 1 else 0) + 3*(if v 1 p < v 2 p then 1 else 0) +
      5*(if v 2 p < v 3 p then 1 else 0) ≤ 2*f p := by
    have hp := Nat.prime_of_mem_primeFactors h
    have zero : v 0 p = 0 := by simp [v,x,orbit]
    have lo : 0 < v 3 p := hp.factorization_pos_of_dvd (hx 3).ne' (Nat.dvd_of_mem_primeFactors h)
    exact cost (C := C) hp (mono 1 p) (mono 2 p) lo (cap p h)
      (fun a => by simpa [zero] using late 0 p hp (by rw [zero]; exact a))
      (late 1 p hp) (late 2 p hp)
  have sum : 9*B ≤ 2 * ∑ p ∈ S, f p := by
    have h := sum_le_sum (fun p hp => (each p hp).2)
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h
    have a : B ≤ branches (x 0) (x 1) := width 0 (by decide)
    have b : B ≤ branches (x 1) (x 2) := width 1 (by decide)
    have c : B ≤ branches (x 2) (x 3) := width 2 (by decide)
    rw [count (hx 3) ((step 1).trans (step 2))] at a
    rw [count (hx 3) (step 2)] at b
    rw [count (hx 3) (dvd_refl _)] at c
    simp only [show x 0 = 1 by rfl,Nat.factorization_one,Finsupp.zero_apply] at a
    apply le_trans _ h
    exact (show 9*B = B + 3*B + 5*B by ring).le.trans
      (Nat.add_le_add (Nat.add_le_add a (Nat.mul_le_mul_left 3 b)) (Nat.mul_le_mul_left 5 c))
  apply (Nat.pow_le_pow_right (by omega : 0 < C)
    (show (9*B+1)/2 ≤ ∑ p ∈ S, f p by omega)).trans
  rw [← prod_pow_eq_pow_sum]
  exact (prod_le_prod fun p hp => (each p hp).1).trans
    (Nat.prod_factorization_pow_eq_self (hx 3).ne').le

#print axioms threeRound

/-- At ratio two, the optimal size exceeds the power-law bound of 32. -/
theorem min36 {D : ℕ → ℕ} (pos : ∀ m > 0, 0 < D m) (scale : SmallTriggers D)
    (moving : ∀ t < 3, orbit D 1 (t+1) ≠ orbit D 1 t)
    (cap : ∀ p ∈ (orbit D 1 3).primeFactors, (orbit D 1 3).factorization p ≤ 2) :
    36 ≤ orbit D 1 3 := by
  let x := orbit D 1
  have hx : ∀ t, 0 < x t := orbitPos pos (by decide)
  have step (t : ℕ) : x t ∣ x (t+1) := Nat.dvd_lcm_left _ _
  obtain ⟨p,i,hp,lo,h,miss⟩ := newPower pos scale (by decide : 0 < 1) 1 (moving 1 (by decide))
  obtain ⟨q,j,hq,hi,g,no⟩ := newPower pos scale (by decide : 0 < 1) 2 (moving 2 (by decide))
  have u : p^i ∣ x 2 := Nat.dvd_lcm_of_dvd_right h _
  have v : q^j ∣ x 3 := Nat.dvd_lcm_of_dvd_right g _
  have jp : j ≠ 0 := by intro e; simp [e] at no
  have jc : j ≤ 2 := ((hq.pow_dvd_iff_le_factorization (hx 3).ne').mp v).trans
    (cap q (Nat.mem_primeFactors.mpr ⟨hq,(dvd_pow_self q jp).trans v,(hx 3).ne'⟩))
  by_cases same : p = q
  · subst q
    have ij : i < j := lt_of_not_ge fun d => no ((pow_dvd_pow p d).trans u)
    have ip : i ≠ 0 := by intro e; simp [e] at miss
    rw [show i = 1 by omega,pow_one] at lo miss
    rw [show j = 2 by omega] at v
    have five : 5 ≤ p := by
      by_contra! lt
      exact absurd (show p = 4 by omega) (fun e => (by decide : ¬Nat.Prime 4) (e ▸ hp))
    have big : 2 ≤ x 1 := by
      have ne : x 1 ≠ 1 := moving 0 (by decide)
      have := hx 1
      omega
    have m := ((hp.coprime_iff_not_dvd.mpr miss).pow_left 2).mul_dvd_of_dvd_of_dvd
      v ((step 1).trans (step 2))
    exact (show 36 ≤ 5^2*2 by decide).trans
      ((Nat.mul_le_mul (Nat.pow_le_pow_left five 2) big).trans (Nat.le_of_dvd (hx 3) m))
  have nine : 9 ≤ q^j := by
    rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
    · rw [pow_one] at hi ⊢
      by_contra! lt
      exact absurd (show q = 8 by omega) (fun e => (by decide : ¬Nat.Prime 8) (e ▸ hq))
    · by_cases e : q = 2
      · subst q; exact absurd hi (by decide)
      exact Nat.pow_le_pow_left (show 3 ≤ q by have := hq.two_le; omega) 2
  have m := (Nat.Coprime.pow i j ((Nat.coprime_primes hp hq).mpr same)).mul_dvd_of_dvd_of_dvd
    (u.trans (step 2)) v
  exact (Nat.mul_le_mul lo nine).trans (Nat.le_of_dvd (hx 3) m)

theorem attain36 :
    ∃ D : ℕ → ℕ, (∀ m > 0, 0 < D m) ∧ SmallTriggers D ∧
    (∀ t < 3, orbit D 1 (t+1) ≠ orbit D 1 t) ∧
    (∀ p ∈ (orbit D 1 3).primeFactors, (orbit D 1 3).factorization p ≤ 2) ∧
    orbit D 1 3 = 36 := by
  let D := fun m : ℕ => if 4 ∣ m then 36 else if 2 ∣ m then 12 else 6
  have last : orbit D 1 3 = 36 := by unfold D; decide
  refine ⟨D,fun m _ => by unfold D; split_ifs <;> decide,?_,?_,?_,last⟩
  · intro m _ p e hp he hit
    have lower := hp.two_le.trans (Nat.le_self_pow he.ne' p)
    generalize p^e = q at hit lower ⊢
    have div : q ∣ 36 := hit.trans (by unfold D; split_ifs <;> decide)
    by_cases h6 : q ∣ 6
    · exact ⟨1,one_dvd _,lower,fun x _ _ => h6.trans (by unfold D; split_ifs <;> decide)⟩
    by_cases h12 : q ∣ 12
    · have d : 2 ∣ m := by
        by_contra h
        exact h6 (by simpa [D,h,show ¬4 ∣ m by omega] using hit)
      have s : 4 ≤ q := by
        by_contra! lt
        interval_cases q <;> exact h6 (by decide)
      refine ⟨2,d,s,fun x _ u => h12.trans ?_⟩
      simp only [D,ite_eq_left u]; split <;> decide
    have d : 4 ∣ m := by
      by_contra h
      unfold D at hit
      rw [ite_eq_right h] at hit
      split at hit
      · exact h12 hit
      · exact h6 hit
    have s : 8 ≤ q := by
      by_contra! lt
      interval_cases q <;> first | exact h12 (by decide) | exact absurd div (by decide)
    exact ⟨4,d,s,fun x _ u => by simpa [D,u] using div⟩
  · intro t ht
    interval_cases t <;> unfold D <;> decide
  · rw [last]
    decide +kernel

#print axioms min36
#print axioms attain36
end DivisorDynamics
