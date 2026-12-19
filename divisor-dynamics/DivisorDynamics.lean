import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

/-! Inverse orbits for divisibility rules with small triggering divisors. -/

namespace DivisorDynamics

/-- Each prime power in the output has a sufficient input divisor
at most half its size. Different inputs may have different witnesses. -/
def SmallTriggers (D : ℕ → ℕ) : Prop :=
  ∀ m > 0, ∀ p k : ℕ, p.Prime → 0 < k → p^k ∣ D m →
    ∃ r, r ∣ m ∧ 2*r ≤ p^k ∧ ∀ x > 0, r ∣ x → p^k ∣ D x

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

include pos tr hn in
theorem propagation_lt (hm : 0 < M) (supported : M ∣ Nat.lcm n (D M)) (t : ℕ) :
    ∀ d, d ∣ M → d < 2^(t+1) → d ∣ orbit D n t := by
  induction t with
  | zero =>
    intro d hd le
    have := Nat.pos_of_dvd_of_pos hd hm
    norm_num at le
    rw [show d = 1 by omega]
    exact one_dvd _
  | succ t ih =>
    intro d hd le
    apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
    intro p k hp h
    by_cases z : k = 0
    · simp [z]
    rcases splitPower hp hn (pos M hm) (h.trans (hd.trans supported)) with a|b
    · exact a.trans (seedDvd _ _ _)
    obtain ⟨r,dr,small,force⟩ := tr M hm p k hp (by omega) b
    have l := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd hm) h
    rw [pow_succ] at le
    exact Nat.dvd_lcm_of_dvd_right (force _ (orbitPos pos hn t) (ih r dr (by omega))) _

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

private lemma weightStep {x y p e : ℕ} (hx : 0 < x) (hy : 0 < y) (d : x ∣ y)
    (hp : p.Prime) (hit : p^e ∣ y) (miss : ¬p^e ∣ x) :
    powerWeight x * (p^e)^2 ≤ powerWeight y := by
  have l := (hp.pow_dvd_iff_le_factorization hy.ne').mp hit
  have u := lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization hx.ne').mpr miss)
  have pm := Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p (by omega : e ≠ 0)).trans hit,hy.ne'⟩
  let f := fun (a q : ℕ) => q^(a.factorization q * (a.factorization q + 1))
  have eq : powerWeight x = ∏ q ∈ y.primeFactors, f x q := by
    apply Finset.prod_subset (Nat.primeFactors_mono d hy.ne')
    intro q h no
    have z : x.factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hq => no (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors h,hq,hx.ne'⟩))
    simp [z]
  have rest : (∏ q ∈ y.primeFactors.erase p, f x q) ≤
      ∏ q ∈ y.primeFactors.erase p, f y q := by
    apply Finset.prod_le_prod
    intro q h
    have v := (Nat.factorization_le_iff_dvd hx.ne' hy.ne').mpr d q
    exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (mem_erase.mp h).2).pos
      (Nat.mul_le_mul v (Nat.succ_le_succ v))
  change powerWeight x * (p^e)^2 ≤ ∏ q ∈ y.primeFactors, f y q
  rw [eq,← prod_erase_mul _ (f x) pm,← prod_erase_mul _ (f y) pm,mul_assoc]
  apply Nat.mul_le_mul rest
  unfold f
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right hp.pos
  nlinarith [Nat.mul_le_mul (show x.factorization p + 1 ≤ y.factorization p by omega)
    (show x.factorization p ≤ y.factorization p by omega)]

include pos tr hn in
theorem weightedGrowth (k : ℕ) (moving : ∀ t < k, orbit D n (t+1) ≠ orbit D n t) :
    powerWeight n * 2^(k*(k+1)) ≤ powerWeight (orbit D n k) := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    obtain ⟨p,e,hp,l,hit,miss⟩ := newPower pos tr hn k (moving k (by omega))
    have w := weightStep (orbitPos pos hn k) (orbitPos pos hn (k+1))
      (Nat.dvd_lcm_left _ _) hp (Nat.dvd_lcm_of_dvd_right hit _) miss
    rw [show (k+1)*(k+1+1) = k*(k+1) + (k+1)*2 by ring,pow_add,pow_mul 2 (k+1),← mul_assoc]
    exact (Nat.mul_le_mul (ih fun t h => moving t (by omega)) (Nat.pow_le_pow_left l 2)).trans w

include pos tr hn in
theorem boundedMultiplicity (k r : ℕ) (moving : ∀ t < k, orbit D n (t+1) ≠ orbit D n t)
    (cap : ∀ p ∈ (orbit D n k).primeFactors, (orbit D n k).factorization p ≤ r) :
    powerWeight n * 2^(k*(k+1)) ≤ (orbit D n k)^(r+1) := by
  apply (weightedGrowth pos tr hn k moving).trans
  let x := orbit D n k
  have e : (∏ p ∈ x.primeFactors, p^x.factorization p) = x :=
    Nat.prod_factorization_pow_eq_self (orbitPos pos hn k).ne'
  change powerWeight x ≤ x^(r+1)
  conv_rhs => rw [← e,← Finset.prod_pow]
  apply Finset.prod_le_prod
  intro p h
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors h).pos
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (cap p h)))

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
end DivisorDynamics
