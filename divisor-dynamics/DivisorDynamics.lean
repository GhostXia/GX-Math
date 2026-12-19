import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

/-! Inverse orbits for divisibility rules with small triggering divisors. -/

namespace DivisorDynamics

/-- Each prime power in the output has a sufficient input divisor
smaller by a factor of C. Different inputs may have different witnesses. -/
def ScaledTriggers (C : ℕ) (D : ℕ → ℕ) : Prop :=
  ∀ m > 0, ∀ p k : ℕ, p.Prime → 0 < k → p^k ∣ D m →
    ∃ r, r ∣ m ∧ C*r ≤ p^k ∧ ∀ x > 0, r ∣ x → p^k ∣ D x

def SmallTriggers (D : ℕ → ℕ) := ScaledTriggers 2 D

def orbit (D : ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => n
  | t+1 => Nat.lcm (orbit D n t) (D (orbit D n t))

variable {D : ℕ → ℕ} {n M : ℕ}

private lemma splitPower {p k a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (h : p^k ∣ Nat.lcm a b) : p^k ∣ a ∨ p^k ∣ b := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha.ne' hb.ne'),
    Nat.factorization_lcm ha.ne' hb.ne'] at h
  rw [hp.pow_dvd_iff_le_factorization ha.ne',hp.pow_dvd_iff_le_factorization hb.ne']
  exact le_max_iff.mp h

theorem SmallTriggers.mono (tr : SmallTriggers D) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ab : a ∣ b) : D a ∣ D b := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p k hp h
  by_cases z : k = 0
  · simp [z]
  obtain ⟨r,d,_,force⟩ := tr a ha p k hp (by omega) h
  exact force b hb (d.trans ab)

theorem seedDvd (D : ℕ → ℕ) (n t : ℕ) : n ∣ orbit D n t := by
  induction t with
  | zero => exact dvd_refl _
  | succ t ih => exact ih.trans (Nat.dvd_lcm_left _ _)

variable (pos : ∀ m > 0, 0 < D m) (tr : SmallTriggers D) (hn : 0 < n)

include pos hn in
lemma orbitPos (t : ℕ) : 0 < orbit D n t := by
  induction t with
  | zero => exact hn
  | succ t ih => exact Nat.lcm_pos ih (pos _ ih)

variable {C : ℕ}

lemma ScaledTriggers.small (h : ScaledTriggers C D) (hc : 2 ≤ C) : SmallTriggers D := by
  intro m hm p e hp he d
  obtain ⟨r,u,l,f⟩ := h m hm p e hp he d
  exact ⟨r,u,(Nat.mul_le_mul_right r hc).trans l,f⟩

include pos hn in
theorem scaledPropagation (scale : ScaledTriggers C D) (hm : 0 < M)
    (supported : M ∣ Nat.lcm n (D M)) (t : ℕ) :
    ∀ d, d ∣ M → d < C^(t+1) → d ∣ orbit D n t := by
  induction t with
  | zero =>
    intro d hd le
    rw [pow_one] at le
    apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
    intro p k hp h
    by_cases z : k = 0
    · simp [z]
    rcases splitPower hp hn (pos M hm) (h.trans (hd.trans supported)) with a|b
    · exact a
    obtain ⟨r,dr,small,_⟩ := scale M hm p k hp (by omega) b
    have l := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd hm) h
    have := Nat.le_mul_of_pos_right C (Nat.pos_of_dvd_of_pos dr hm)
    omega
  | succ t ih =>
    intro d hd le
    apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
    intro p k hp h
    by_cases z : k = 0
    · simp [z]
    rcases splitPower hp hn (pos M hm) (h.trans (hd.trans supported)) with a|b
    · exact a.trans (seedDvd _ _ _)
    obtain ⟨r,dr,small,force⟩ := scale M hm p k hp (by omega) b
    have l := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd hm) h
    rw [pow_succ'] at le
    have lt := Nat.lt_of_mul_lt_mul_left (small.trans_lt (l.trans_lt le))
    exact Nat.dvd_lcm_of_dvd_right (force _ (orbitPos pos hn t) (ih r dr lt)) _

include pos tr hn in
theorem propagation_lt (hm : 0 < M) (supported : M ∣ Nat.lcm n (D M)) (t : ℕ) :
    ∀ d, d ∣ M → d < 2^(t+1) → d ∣ orbit D n t :=
  scaledPropagation pos hn tr hm supported t

include pos tr hn in
theorem propagation (hm : 0 < M) (supported : M ∣ Nat.lcm n (D M)) (t : ℕ) :
    ∀ d, d ∣ M → d ≤ 2^t → d ∣ orbit D n t :=
  fun d hd le => propagation_lt pos tr hn hm supported t d hd
    (le.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))

include pos tr hn in
lemma staysBelow (hm : 0 < M) (fixed : D M ∣ M) (seed : n ∣ M) (t : ℕ) :
    orbit D n t ∣ M := by
  induction t with
  | zero => exact seed
  | succ t ih => exact Nat.lcm_dvd ih ((tr.mono (orbitPos pos hn t) hm ih).trans fixed)

include pos tr hn in
lemma supportedAt (t : ℕ) :
    orbit D n t ∣ Nat.lcm n (D (orbit D n t)) := by
  induction t with
  | zero => exact Nat.dvd_lcm_left _ _
  | succ t ih =>
    have step : orbit D n t ∣ orbit D n (t+1) := Nat.dvd_lcm_left _ _
    have d := (tr.mono (orbitPos pos hn t) (orbitPos pos hn (t+1)) step).trans
      (Nat.dvd_lcm_right n _)
    exact Nat.lcm_dvd (ih.trans (Nat.lcm_dvd (Nat.dvd_lcm_left _ _) d)) d

include pos tr hn in
/-- All seeds reaching a fixed point can be recognized from its output alone. -/
theorem basin (hm : 0 < M) (fixed : D M ∣ M) :
    (∃ t, orbit D n t = M) ↔ Nat.lcm n (D M) = M := by
  constructor
  · rintro ⟨t,rfl⟩
    exact Nat.dvd_antisymm (Nat.lcm_dvd (seedDvd _ _ _) fixed) (supportedAt pos tr hn t)
  · intro eq
    have seed : n ∣ M := (Nat.dvd_lcm_left _ _).trans (dvd_of_eq eq)
    refine ⟨M,Nat.dvd_antisymm (staysBelow pos tr hn hm fixed seed M) ?_⟩
    exact propagation pos tr hn hm (dvd_of_eq eq.symm) M M (dvd_refl _) Nat.lt_two_pow_self.le

#print axioms propagation
#print axioms basin


include pos tr hn in
theorem newPower (t : ℕ) (change : orbit D n (t+1) ≠ orbit D n t) :
    ∃ p k : ℕ, p.Prime ∧ 2^(t+1) ≤ p^k ∧ p^k ∣ D (orbit D n t) ∧ ¬p^k ∣ orbit D n t := by
  let x := orbit D n t
  have bad : ¬ D x ∣ x := by
    intro d
    exact change (Nat.dvd_antisymm (Nat.lcm_dvd (dvd_refl _) d) (Nat.dvd_lcm_left _ _))
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at bad
  push Not at bad
  obtain ⟨p,k,hp,dk,nk⟩ := bad
  refine ⟨p,k,hp,?_,dk,nk⟩
  by_contra! lt
  exact nk (propagation_lt pos tr hn (orbitPos pos hn (t+1))
    (supportedAt pos tr hn (t+1)) t _ (Nat.dvd_lcm_of_dvd_right dk _) lt)

include pos tr hn in
theorem sharpStep (sf : ∀ m > 0, Squarefree (D m)) (t : ℕ)
    (change : orbit D n (t+1) ≠ orbit D n t) :
    ∃ p : ℕ, p.Prime ∧ 2^(t+1) ≤ p ∧ p * orbit D n t ∣ orbit D n (t+1) := by
  obtain ⟨p,k,hp,lt,dk,nk⟩ := newPower pos tr hn t change
  have one : k = 1 := by
    by_cases z : k = 0
    · simp [z] at nk
    by_contra ne
    have two := (pow_dvd_pow p (show 2 ≤ k by omega)).trans dk
    rw [sq] at two
    exact Nat.squarefree_iff_prime_squarefree.mp (sf _ (orbitPos pos hn t)) p hp two
  rw [one,pow_one] at dk nk lt
  have d : p ∣ orbit D n (t+1) := Nat.dvd_lcm_of_dvd_right dk _
  exact ⟨p,hp,lt,(hp.coprime_iff_not_dvd.mpr nk).mul_dvd_of_dvd_of_dvd d
    (Nat.dvd_lcm_left _ _)⟩

include pos tr hn in
theorem strictStep (sf : ∀ m > 0, Squarefree (D m)) (t : ℕ)
    (change : orbit D n (t+1) ≠ orbit D n t) :
    ∃ p : ℕ, p.Prime ∧ 2^t < p ∧ p * orbit D n t ∣ orbit D n (t+1) := by
  obtain ⟨p,hp,l,d⟩ := sharpStep pos tr hn sf t change
  exact ⟨p,hp,(Nat.pow_lt_pow_right (by decide) (by omega)).trans_le l,d⟩

include pos tr hn in
theorem sharpGrowth (sf : ∀ m > 0, Squarefree (D m)) (k : ℕ)
    (moving : ∀ t < k, orbit D n (t+1) ≠ orbit D n t) :
    n * 2^(k*(k+1)/2) ≤ orbit D n k := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    obtain ⟨p,_,lt,d⟩ := sharpStep pos tr hn sf k (moving k (by omega))
    have b := ih (fun t h => moving t (by omega))
    have e : (k+1)*(k+1+1)/2 = k*(k+1)/2 + (k+1) := by
      have : (k+1)*(k+1+1) = k*(k+1) + 2*(k+1) := by ring
      omega
    rw [e,pow_add,← mul_assoc,mul_comm _ (2^(k+1))]
    exact (Nat.mul_le_mul lt b).trans (Nat.le_of_dvd (orbitPos pos hn (k+1)) d)

include pos tr hn in
theorem growth (sf : ∀ m > 0, Squarefree (D m)) (k : ℕ)
    (moving : ∀ t < k, orbit D n (t+1) ≠ orbit D n t) :
    n * 2^(k*(k-1)/2) ≤ orbit D n k := by
  apply le_trans _ (sharpGrowth pos tr hn sf k moving)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_right (Nat.mul_le_mul_left k (by omega))))

#print axioms newPower
#print axioms sharpGrowth
#print axioms strictStep
#print axioms growth


/-- A divisor d has a prime witness larger than d whose first occurrence
is at d. Only divisors of the current input are relevant. -/
def PrimitiveAt (D : ℕ → ℕ) (n : ℕ) :=
  ∀ d : ℕ, d ∣ n → 1 < d → ∃ q : ℕ, q.Prime ∧ d < q ∧ q ∣ D n ∧
    ∀ m : ℕ, m ∣ n → (q ∣ D m ↔ d ∣ m)

/-- Use the smallest prime of the input for divisor 1. It is too small
to collide with any of the primitive witnesses. -/
theorem branching (h : 1 < n) (hd : 0 < D n) (prim : PrimitiveAt D n) :
    n.divisors.card ≤ (Nat.lcm n (D n)).primeFactors.card := by
  classical
  let M := Nat.lcm n (D n)
  have nz : M ≠ 0 := (Nat.lcm_pos (by omega : 0 < n) hd).ne'
  have pick : ∀ d : ℕ, ∃ q, d ∈ n.divisors → q ∈ M.primeFactors ∧
      (d = 1 ∧ q = n.minFac ∨ n.minFac < q ∧ ∀ m : ℕ, m ∣ n → (q ∣ D m ↔ d ∣ m)) := by
    intro d
    by_cases a : d ∈ n.divisors
    · obtain ⟨dn,nn⟩ := Nat.mem_divisors.mp a
      by_cases b : d = 1
      · exact ⟨n.minFac,fun _ => ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime h.ne',Nat.dvd_lcm_of_dvd_left (Nat.minFac_dvd _) _,nz⟩,
          .inl ⟨b,rfl⟩⟩⟩
      have dd := Nat.pos_of_dvd_of_pos dn (by omega)
      obtain ⟨q,hq,l,dq,r⟩ := prim d dn (by omega)
      exact ⟨q,fun _ => ⟨Nat.mem_primeFactors.mpr ⟨hq,Nat.dvd_lcm_of_dvd_right dq _,nz⟩,
        .inr ⟨(Nat.minFac_le_of_dvd (by omega) dn).trans_lt l,r⟩⟩⟩
    · exact ⟨0,fun m => (a m).elim⟩
  choose f hf using pick
  apply Finset.card_le_card_of_injOn f (fun d a => (hf d a).1)
  intro a ma b mb eq
  have ra := (hf a ma).2
  have rb := (hf b mb).2
  rw [eq] at ra
  rcases ra with ⟨ea,_⟩|⟨la,ra⟩ <;> rcases rb with ⟨eb,_⟩|⟨lb,rb⟩
  · exact ea.trans eb.symm
  · omega
  · omega
  have da := (Nat.mem_divisors.mp ma).1
  have db := (Nat.mem_divisors.mp mb).1
  exact Nat.dvd_antisymm ((ra b db).mp ((rb b db).mpr (dvd_refl _)))
    ((rb a da).mp ((ra a da).mpr (dvd_refl _)))

theorem exponentialStep (h : 1 < n) (hd : 0 < D n) (prim : PrimitiveAt D n) :
    2^n.primeFactors.card ≤ (Nat.lcm n (D n)).primeFactors.card := by
  apply le_trans _ (branching h hd prim)
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (fun s : Finset ℕ => ∏ p ∈ s, p)
  · intro s hs
    have sub := Finset.mem_powerset.mp hs
    exact Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ id sub).trans
      n.prod_primeFactors_dvd,by omega⟩
  · intro a ma b mb eq
    have aux (s : Finset ℕ) (m : s ∈ n.primeFactors.powerset) :
        (∏ p ∈ s, p).primeFactors = s :=
      Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp m hp)
    exact (aux a ma).symm.trans ((congrArg Nat.primeFactors eq).trans (aux b mb))

#print axioms branching
#print axioms exponentialStep

include pos tr hn in
/-- A pointwise enlargement can only accelerate divisibility. -/
theorem compare {E : ℕ → ℕ} (ep : ∀ m > 0, 0 < E m)
    (sub : ∀ m > 0, D m ∣ E m) (t : ℕ) : orbit D n t ∣ orbit E n t := by
  induction t with
  | zero => exact dvd_refl _
  | succ t ih =>
    have a := orbitPos pos hn t
    have b := orbitPos ep hn t
    have d := (tr.mono a b ih).trans (sub _ b)
    exact Nat.lcm_dvd (Nat.dvd_lcm_of_dvd_left ih _) (Nat.dvd_lcm_of_dvd_right d _)

include pos tr hn in
/-- Equality on the divisor lattice of M suffices for every starting divisor. -/
theorem localAgreement {E : ℕ → ℕ} (hm : 0 < M) (fixed : D M ∣ M)
    (seed : n ∣ M) (agree : ∀ m : ℕ, m ∣ M → D m = E m) (t : ℕ) :
    orbit D n t = orbit E n t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit,orbit,← ih,agree _ (staysBelow pos tr hn hm fixed seed t)]

#print axioms compare
#print axioms localAgreement

open Finset

/-- The full prime powers of M not supplied by its output. -/
def seedCore (D : ℕ → ℕ) (M : ℕ) :=
  (M.primeFactors.filter fun p => ¬p^M.factorization p ∣ D M).lcm
    (fun p => p^M.factorization p)

lemma coreDvd (D : ℕ → ℕ) (M : ℕ) : seedCore D M ∣ M := by
  apply Finset.lcm_dvd
  exact fun p _ => Nat.ordProj_dvd M p

include pos tr hn in
theorem interval (hm : 0 < M) (fixed : D M ∣ M) :
    (∃ t, orbit D n t = M) ↔ seedCore D M ∣ n ∧ n ∣ M := by
  rw [basin pos tr hn hm fixed]
  constructor
  · intro e
    refine ⟨Finset.lcm_dvd (fun p h => ?_), (Nat.dvd_lcm_left _ _).trans (dvd_of_eq e)⟩
    obtain ⟨m,no⟩ := mem_filter.mp h
    exact (splitPower (Nat.prime_of_mem_primeFactors m) hn (pos M hm)
      ((Nat.ordProj_dvd M p).trans (dvd_of_eq e.symm))).resolve_right no
  rintro ⟨c,d⟩
  refine Nat.dvd_antisymm (Nat.lcm_dvd d fixed) ((Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr ?_)
  intro p k hp h
  by_cases z : k = 0
  · simp [z]
  have le := (hp.pow_dvd_iff_le_factorization hm.ne').mp h
  apply (pow_dvd_pow p le).trans
  by_cases out : p^M.factorization p ∣ D M
  · exact Nat.dvd_lcm_of_dvd_right out _
  have m := Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self _ z).trans h,hm.ne'⟩
  exact Nat.dvd_lcm_of_dvd_left ((Finset.dvd_lcm (f := fun p => p^M.factorization p)
    (mem_filter.mpr ⟨m,out⟩)).trans c) _

open scoped Classical in
include pos tr in
theorem basinCount (hm : 0 < M) (fixed : D M ∣ M) :
    (M.divisors.filter fun n => ∃ t, orbit D n t = M).card =
      (M / seedCore D M).divisors.card := by
  classical
  let c := seedCore D M
  have d : c ∣ M := coreDvd D M
  have cp := Nat.pos_of_dvd_of_pos d hm
  have nz := (Nat.div_pos (Nat.le_of_dvd hm d) cp).ne'
  symm
  apply card_bij (fun k _ => c*k)
  · intro k h
    have a := (Nat.mem_divisors.mp h).1
    have b : c*k ∣ M := (mul_dvd_mul_left c a).trans (dvd_of_eq (Nat.mul_div_cancel' d))
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨b,hm.ne'⟩,
      (interval pos tr (Nat.pos_of_dvd_of_pos b hm) hm fixed).mpr ⟨dvd_mul_right _ _,b⟩⟩
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left cp e
  intro x h
  obtain ⟨m,w⟩ := mem_filter.mp h
  have a := (Nat.mem_divisors.mp m).1
  obtain ⟨k,rfl⟩ := ((interval pos tr (Nat.pos_of_dvd_of_pos a hm) hm fixed).mp w).1
  refine ⟨k,Nat.mem_divisors.mpr ⟨?_,nz⟩,rfl⟩
  apply Nat.dvd_of_mul_dvd_mul_left cp
  rwa [Nat.mul_div_cancel' d]

#print axioms interval
#print axioms basinCount

/-- Square of the product of all prime powers dividing x, each counted once. -/
def powerWeight (x : ℕ) :=
  ∏ p ∈ x.primeFactors, p^(x.factorization p * (x.factorization p + 1))

/-- Count changing primes once, or count every new exponent level. -/
def branches (x y : ℕ) := (y.primeFactors.filter fun p => x.factorization p < y.factorization p).card
def levels (x y : ℕ) := ∑ p ∈ y.primeFactors, (y.factorization p - x.factorization p)

lemma branches_eq_sum {x y z : ℕ} (hz : 0 < z) (d : y ∣ z) :
    branches x y = ∑ p ∈ z.primeFactors, if x.factorization p < y.factorization p then 1 else 0 := by
  rw [branches,card_eq_sum_ones,sum_filter]
  apply sum_subset (Nat.primeFactors_mono d hz.ne')
  intro p h no
  have e := Nat.factorization_eq_zero_of_not_dvd (n := y) (p := p)
    (fun u => no (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,u,
      (Nat.pos_of_dvd_of_pos d hz).ne'⟩))
  simp [e]

lemma branches_le_levels (x y : ℕ) : branches x y ≤ levels x y := by
  unfold branches levels
  rw [card_eq_sum_ones, sum_filter]
  apply sum_le_sum
  intro p _
  split <;> omega

private lemma weightStep {x y L : ℕ} (hx : 0 < x) (hy : 0 < y) (d : x ∣ y)
    (late : ∀ p e : ℕ, p.Prime → p^e ∣ y → ¬p^e ∣ x → L ≤ p^e) :
    powerWeight x * L^(2 * levels x y) ≤ powerWeight y := by
  let f := fun (a q : ℕ) => q^(a.factorization q * (a.factorization q + 1))
  have eq : powerWeight x = ∏ q ∈ y.primeFactors, f x q := by
    apply Finset.prod_subset (Nat.primeFactors_mono d hy.ne')
    intro q h no
    have z : x.factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hq => no (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors h,hq,hx.ne'⟩))
    simp [z]
  rw [eq,levels,Finset.mul_sum,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro p h
  have hp := Nat.prime_of_mem_primeFactors h
  let a := x.factorization p
  let b := y.factorization p
  have ab : a ≤ b := (Nat.factorization_le_iff_dvd hx.ne' hy.ne').mpr d p
  change p^(a*(a+1)) * L^(2*(b-a)) ≤ p^(b*(b+1))
  rcases ab.eq_or_lt with e|lt
  · simp [e]
  have l := late p (a+1) hp ((hp.pow_dvd_iff_le_factorization hy.ne').mpr lt)
    (mt (hp.pow_dvd_iff_le_factorization hx.ne').mp (Nat.not_succ_le_self a))
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l (2*(b-a)))).trans
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right hp.pos
  have u : b = a + (b-a) := by omega
  nlinarith [Nat.mul_le_mul_left (b-a) (show 1 ≤ b-a by omega),
    congrArg (fun z : ℕ => z * (z+1)) u]

include pos hn in
theorem levelGrowth (hc : 2 ≤ C) (scale : ScaledTriggers C D) (k : ℕ) :
    powerWeight n * C^(∑ t ∈ range k, 2*(t+1)*levels (orbit D n t) (orbit D n (t+1))) ≤
      powerWeight (orbit D n k) := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    have hy := orbitPos pos hn (k+1)
    have late := scaledPropagation pos hn scale hy (supportedAt pos (scale.small hc) hn (k+1)) k
    have step := weightStep (L := C^(k+1)) (orbitPos pos hn k) hy (Nat.dvd_lcm_left _ _)
      (fun _ _ _ h no => le_of_not_gt fun lt => no (late _ h lt))
    rw [sum_range_succ,pow_add,← mul_assoc,mul_comm 2 (k+1),mul_assoc (k+1),pow_mul C (k+1)]
    exact (Nat.mul_le_mul_right _ ih).trans step

include pos hn in
theorem branchGrowth (hc : 2 ≤ C) (scale : ScaledTriggers C D) (k : ℕ) (b : ℕ → ℕ)
    (width : ∀ t < k, b t ≤ branches (orbit D n t) (orbit D n (t+1))) :
    powerWeight n * C^(∑ t ∈ range k, 2*(t+1)*b t) ≤ powerWeight (orbit D n k) := by
  apply le_trans _ (levelGrowth pos hn hc scale k)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by omega)
  exact sum_le_sum fun t h =>
    Nat.mul_le_mul_left _ ((width t (mem_range.mp h)).trans (branches_le_levels _ _))

#print axioms levelGrowth
#print axioms branchGrowth

include pos tr hn in
theorem weightedGrowth (k : ℕ) (moving : ∀ t < k, orbit D n (t+1) ≠ orbit D n t) :
    powerWeight n * 2^(k*(k+1)) ≤ powerWeight (orbit D n k) := by
  have e : ∑ t ∈ range k, 2*(t+1)*1 = k*(k+1) := by
    clear moving
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih]; ring
  rw [← e]
  apply branchGrowth pos hn (by decide) tr k (fun _ => 1)
  intro t ht
  obtain ⟨p,k,hp,_,hit,miss⟩ := newPower pos tr hn t (moving t ht)
  have hy := (orbitPos pos hn (t+1)).ne'
  have d : p^k ∣ orbit D n (t+1) := Nat.dvd_lcm_of_dvd_right hit _
  have u := lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization (orbitPos pos hn t).ne').mpr miss)
  exact Finset.card_pos.mpr ⟨p,mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p (by omega : k ≠ 0)).trans d,hy⟩,
      u.trans_le ((hp.pow_dvd_iff_le_factorization hy).mp d)⟩⟩

lemma weightCap {x r : ℕ} (hx : 0 < x) (cap : ∀ p ∈ x.primeFactors, x.factorization p ≤ r) :
    powerWeight x ≤ x^(r+1) := by
  have e : (∏ p ∈ x.primeFactors, p^x.factorization p) = x :=
    Nat.prod_factorization_pow_eq_self hx.ne'
  conv_rhs => rw [← e,← Finset.prod_pow]
  apply Finset.prod_le_prod
  intro p h
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors h).pos
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (cap p h)))

include pos hn in
theorem classifiedGrowth (hc : 2 ≤ C) (scale : ScaledTriggers C D) (k r : ℕ) (b : ℕ → ℕ)
    (width : ∀ t < k, b t ≤ branches (orbit D n t) (orbit D n (t+1)))
    (cap : ∀ p ∈ (orbit D n k).primeFactors, (orbit D n k).factorization p ≤ r) :
    powerWeight n * C^(∑ t ∈ range k, 2*(t+1)*b t) ≤ (orbit D n k)^(r+1) :=
  (branchGrowth pos hn hc scale k b width).trans (weightCap (orbitPos pos hn k) cap)

#print axioms classifiedGrowth

include pos tr hn in
theorem boundedMultiplicity (k r : ℕ) (moving : ∀ t < k, orbit D n (t+1) ≠ orbit D n t)
    (cap : ∀ p ∈ (orbit D n k).primeFactors, (orbit D n k).factorization p ≤ r) :
    powerWeight n * 2^(k*(k+1)) ≤ (orbit D n k)^(r+1) := by
  apply (weightedGrowth pos tr hn k moving).trans
  exact weightCap (orbitPos pos hn k) cap

#print axioms weightedGrowth
#print axioms boundedMultiplicity

/-- Equality in weightedGrowth is attained simultaneously at every time. -/
theorem weightSharp :
    ∃ F : ℕ → ℕ, (∀ x > 0, 0 < F x) ∧ SmallTriggers F ∧
      ∀ t, orbit F 1 t = 2^t ∧ powerWeight (orbit F 1 t) = powerWeight 1 * 2^(t*(t+1)) := by
  let F := fun x : ℕ => 2^(x.factorization 2 + 1)
  refine ⟨F,fun x _ => pow_pos (by decide) _,?_,?_⟩
  · intro m hm p k hp hk hit
    have ep : p = 2 :=
      ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp
        (hp.dvd_of_dvd_pow ((dvd_pow_self p hk.ne').trans hit))).symm
    subst p
    have le : k ≤ m.factorization 2 + 1 :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        (Nat.le_of_dvd (pow_pos (by decide) _) hit)
    refine ⟨2^(k-1),(Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mpr (by omega),
      ?_,fun x hx d => ?_⟩
    · rw [← pow_succ', Nat.sub_add_cancel hk]
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mp d
    exact pow_dvd_pow 2 (show k ≤ x.factorization 2 + 1 by omega)
  intro t
  have eq : orbit F 1 t = 2^t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [orbit,ih,show F (2^t) = 2^(t+1) by simp [F,Nat.prime_two.factorization_self]]
      exact Nat.dvd_antisymm (Nat.lcm_dvd (pow_dvd_pow _ (by omega)) (dvd_refl _))
        (Nat.dvd_lcm_right _ _)
  refine ⟨eq,?_⟩
  rw [eq]
  cases t with
  | zero => simp
  | succ t =>
    simp [powerWeight,Nat.primeFactors_prime_pow (Nat.succ_ne_zero t) Nat.prime_two,
      Nat.prime_two.factorization_self]

#print axioms weightSharp

/-- A table needs entries only at divisors of M. -/
def FiniteRule (C M : ℕ) (F : ℕ → ℕ) : Prop :=
  (∀ m, m ∣ M → F m ∣ M) ∧
  ∀ m, m ∣ M → ∀ p e : ℕ, p.Prime → 0 < e → p^e ∣ F m →
    ∃ r, r ∣ m ∧ C*r ≤ p^e ∧ ∀ x, x ∣ M → r ∣ x → p^e ∣ F x

theorem extendTable {F : ℕ → ℕ} (hm : 0 < M) (tab : FiniteRule C M F) :
    (∀ x > 0, 0 < F (Nat.gcd x M)) ∧ ScaledTriggers C (fun x => F (Nat.gcd x M)) := by
  refine ⟨fun x _ => Nat.pos_of_dvd_of_pos (tab.1 _ (Nat.gcd_dvd_right _ _)) hm,?_⟩
  intro x _ p e hp he h
  obtain ⟨r,d,l,w⟩ := tab.2 _ (Nat.gcd_dvd_right x M) p e hp he h
  exact ⟨r,d.trans (Nat.gcd_dvd_left _ _),l,fun y _ a =>
    w _ (Nat.gcd_dvd_right y M) (Nat.dvd_gcd a (d.trans (Nat.gcd_dvd_right _ _)))⟩

include pos hn in
theorem finiteReduction (scale : ScaledTriggers C D) (k : ℕ) :
    ∃ F, FiniteRule C (orbit D n k) F ∧ ∀ t ≤ k,
      orbit (fun x => F (Nat.gcd x (orbit D n k))) n t = orbit D n t := by
  let m := orbit D n k
  have hm : 0 < m := orbitPos pos hn k
  have below : ∀ t ≤ k, orbit D n t ∣ m := by
    intro t ht
    clear hm
    unfold m
    induction ht with
    | refl => exact dvd_refl _
    | step _ ih => exact ih.trans (Nat.dvd_lcm_left _ _)
  refine ⟨fun x => Nat.gcd (D x) m, ⟨fun _ _ => Nat.gcd_dvd_right _ _,?_⟩,?_⟩
  · intro x dx p e hp he hit
    obtain ⟨u,v⟩ := Nat.dvd_gcd_iff.mp hit
    obtain ⟨r,d,l,w⟩ := scale x (Nat.pos_of_dvd_of_pos dx hm) p e hp he u
    exact ⟨r,d,l,fun y dy a => Nat.dvd_gcd (w y (Nat.pos_of_dvd_of_pos dy hm) a) v⟩
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have d : D (orbit D n t) ∣ m := (Nat.dvd_lcm_right _ _).trans (below (t+1) ht)
    rw [orbit,ih (by omega),Nat.gcd_eq_left_iff_dvd.mpr (below t (by omega))]
    exact congrArg (Nat.lcm _) (Nat.gcd_eq_left_iff_dvd.mpr d)

#print axioms extendTable
#print axioms finiteReduction
end DivisorDynamics
