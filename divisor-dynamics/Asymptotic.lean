import DivisorDynamics
import Mathlib.Algebra.Order.Ring.Pow

/-! Time charges, shared triggers and the cost of replacing a short tail. -/
namespace DivisorDynamics
open Finset

variable {C M : ℕ} {D : ℕ → ℕ}

private lemma absentPower {r x : ℕ} (miss : ¬ r ∣ x) :
    ∃ q i : ℕ, q.Prime ∧ 0 < i ∧ q^i ∣ r ∧ ¬ q^i ∣ x := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at miss
  push Not at miss
  obtain ⟨q,i,hq,d,no⟩ := miss
  exact ⟨q,i,hq,by by_contra! z; simp [show i = 0 by omega] at no,d,no⟩

variable (pos : ∀ m > 0, 0 < D m) (hc : 2 ≤ C) (scale : ScaledTriggers C D)
  (hm : 0 < M) (sup : M ∣ D M)
  (cap : ∀ p ∈ M.primeFactors, M.factorization p ≤ 2)

include pos scale hm sup in
private lemma late {t q : ℕ} (d : q ∣ M) (no : ¬q ∣ orbit D 1 t) : C^(t+1) ≤ q := by
  by_contra! lt
  exact no (scaledPropagation pos (by decide : 0 < 1) scale hm
    (sup.trans (Nat.dvd_lcm_right _ _)) t q d lt)

include pos hc scale hm sup cap in
/-- With round numbers starting at one, the first visits s,t cost at least s+t-1. -/
theorem pairedTime (b a p : ℕ) (hp : p.Prime) (ab : a ≤ b) (hit : p^2 ∣ M)
    (first : ¬p ∣ orbit D 1 a) (last : ¬p^2 ∣ orbit D 1 b) :
    C^(a+b+1) ≤ p^2 := by
  induction b generalizing a p with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact late pos scale hm sup hit last
  | succ b ih =>
    cases a with
    | zero => simpa using late pos scale hm sup hit last
    | succ a =>
      obtain ⟨r,rm,lr,fr⟩ := scale M hm p 2 hp (by decide) (hit.trans sup)
      have hr := Nat.pos_of_dvd_of_pos rm hm
      have pr : p ∣ D r :=
        (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (fr r hr (dvd_refl _))
      obtain ⟨s,sr,ls,fs⟩ := scale r hr p 1 hp (by decide) (by simpa using pr)
      rw [pow_one] at ls
      have hs : ¬s ∣ orbit D 1 a := by
        intro d
        have w := fs _ (orbitPos pos (by decide) a) d
        rw [pow_one] at w
        exact first (Nat.dvd_lcm_of_dvd_right w _)
      have hR : ¬r ∣ orbit D 1 b := fun d =>
        last (Nat.dvd_lcm_of_dvd_right (fr _ (orbitPos pos (by decide) b) d) _)
      obtain ⟨u,i,hu,hi,du,nu⟩ := absentPower hs
      obtain ⟨v,j,hv,hj,dv,nv⟩ := absentPower hR
      have lu := late pos scale hm sup ((du.trans sr).trans rm) nu
      have lv := late pos scale hm sup (dv.trans rm) nv
      by_cases same : u = v
      · subst v
        by_cases ge : j ≤ i
        · have d := (pow_dvd_pow u ge).trans du
          have w := (Nat.mul_le_mul_left C (lv.trans
            (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos sr hr) d))).trans ls
          rw [← pow_succ'] at w
          apply le_trans _ (Nat.pow_le_pow_left w 2)
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have m := dv.trans rm
        have bound := ((hu.pow_dvd_iff_le_factorization hm.ne').mp m).trans
          (cap u (Nat.mem_primeFactors.mpr ⟨hu,(dvd_pow_self _ hj.ne').trans m,hm.ne'⟩))
        rw [show i = 1 by omega,pow_one] at du nu
        rw [show j = 2 by omega] at m nv
        have w := ih a u hu (by omega) m nu nv
        have upper := (Nat.mul_le_mul_left C
          (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos sr hr) du)).trans ls
        rw [show a+1+(b+1)+1 = 2+(a+b+1) by omega,pow_add]
        exact (Nat.mul_le_mul_left _ w).trans (by rw [← mul_pow]; exact Nat.pow_le_pow_left upper 2)
      have d := (Nat.Coprime.pow i j ((Nat.coprime_primes hu hv).mpr same)).mul_dvd_of_dvd_of_dvd
        (du.trans sr) dv
      rw [pow_succ',pow_add]
      exact (Nat.mul_le_mul_left C ((Nat.mul_le_mul lu lv).trans (Nat.le_of_dvd hr d))).trans lr

#print axioms pairedTime
private def charge (D : ℕ → ℕ) (p k : ℕ) :=
  ∑ t ∈ range k, (2*t+1) * (if (orbit D 1 t).factorization p <
    (orbit D 1 (t+1)).factorization p then 1 else 0)

include pos hc scale hm sup cap in
private lemma chargeBound (p : ℕ) (hp : p.Prime) (k : ℕ) (below : orbit D 1 k ∣ M) :
    C^charge D p k ≤ (p^(orbit D 1 k).factorization p)^2 := by
  let x := orbit D 1
  let v := fun t => (x t).factorization p
  have hx : ∀ t, 0 < x t := orbitPos pos (by decide)
  have step (t : ℕ) : x t ∣ x (t+1) := Nat.dvd_lcm_left _ _
  have le (t : ℕ) : v t ≤ v (t+1) :=
    (Nat.factorization_le_iff_dvd (hx t).ne' (hx _).ne').mpr (step t) p
  have recEq (t : ℕ) : charge D p (t+1) = charge D p t +
      (2*t+1) * (if v t < v (t+1) then 1 else 0) := sum_range_succ _ _
  have eq0 (t : ℕ) (z : v t = 0) : charge D p t = 0 := by
    induction t with
    | zero => simp [charge]
    | succ t ih => simp [recEq,ih ((le t).trans_eq z |>.antisymm (Nat.zero_le _)),z]
  have eq1 (t : ℕ) (one : v t = 1) :
      ∃ a < t, ¬p ∣ x a ∧ charge D p t = 2*a+1 := by
    induction t with
    | zero => simp [v,x,orbit] at one
    | succ t ih =>
      have := le t
      rcases (show v t = 0 ∨ v t = 1 by omega) with z|o
      · refine ⟨t,by omega,fun d => ?_,by simp [recEq,eq0 t z,z,one]⟩
        exact (hp.factorization_pos_of_dvd (hx t).ne' d).ne' z
      obtain ⟨a,lt,d,e⟩ := ih o
      exact ⟨a,by omega,d,by simp [recEq,e,o,one]⟩
  change C^charge D p k ≤ (p^v k)^2
  induction k with
  | zero => simp [charge,v,x,orbit]
  | succ k ih =>
    have m := le k
    rw [recEq]
    rcases m.eq_or_lt with e|lt
    · simpa [e] using ih ((step k).trans below)
    rw [ite_eq_left lt,mul_one]
    have d : p^v (k+1) ∣ M := (Nat.ordProj_dvd (x (k+1)) p).trans below
    have pm := (dvd_pow_self p (by omega : v (k+1) ≠ 0)).trans d
    have mx : v (k+1) ≤ 2 := ((hp.pow_dvd_iff_le_factorization hm.ne').mp d).trans
      (cap p (Nat.mem_primeFactors.mpr ⟨hp,pm,hm.ne'⟩))
    by_cases z : v k = 0
    · have l := late pos scale hm sup pm (t := k)
        (fun h => (hp.factorization_pos_of_dvd (hx k).ne' h).ne' z)
      rw [eq0 k z,zero_add]
      apply le_trans _ (Nat.pow_le_pow_left (l.trans (Nat.le_self_pow (by omega : v (k+1) ≠ 0) _)) 2)
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have o : v k = 1 := by omega
    obtain ⟨a,ak,h,e⟩ := eq1 k o
    rw [show v (k+1) = 2 by omega] at d ⊢
    have l := pairedTime pos hc scale hm sup cap k a p hp ak.le d h
      (fun h => by have : 2 ≤ v k := (hp.pow_dvd_iff_le_factorization (hx k).ne').mp h; omega)
    rw [e,show 2*a+1+(2*k+1) = (a+k+1)*2 by omega,pow_mul]
    exact Nat.pow_le_pow_left l 2

include pos hc scale in
theorem cubeFreeGrowth (k B : ℕ)
    (width : ∀ t < k, B ≤ branches (orbit D 1 t) (orbit D 1 (t+1)))
    (bound : ∀ p ∈ (orbit D 1 k).primeFactors, (orbit D 1 k).factorization p ≤ 2) :
    C^(B*k^2) ≤ (orbit D 1 k)^2 := by
  let x := orbit D 1
  have hx : ∀ t, 0 < x t := orbitPos pos (by decide)
  have supported : x k ∣ D (x k) := by
    simpa using supportedAt pos (scale.small hc) (by decide : 0 < 1) k
  have below (t : ℕ) (ht : t ≤ k) : x t ∣ x k := by
    clear supported width bound
    induction ht with
    | refl => exact dvd_refl _
    | step _ ih => exact ih.trans (Nat.dvd_lcm_left _ _)
  have e (m : ℕ) : ∑ t ∈ range m, (2*t+1)*B = B*m^2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih]; ring
  have total : B*k^2 ≤ ∑ p ∈ (x k).primeFactors, charge D p k := by
    unfold charge
    rw [sum_comm,← e]
    apply sum_le_sum
    intro t ht
    rw [← mul_sum,← branches_eq_sum (hx k) (below (t+1) (mem_range.mp ht))]
    exact Nat.mul_le_mul_left _ (width t (mem_range.mp ht))
  apply (Nat.pow_le_pow_right (by omega : 0 < C) total).trans
  rw [← prod_pow_eq_pow_sum]
  have h := prod_le_prod (s := (x k).primeFactors) (fun p m =>
    chargeBound pos hc scale (hx k) supported bound p (Nat.prime_of_mem_primeFactors m) k (dvd_refl _))
  rw [prod_pow] at h
  exact h.trans (Nat.pow_le_pow_left (Nat.prod_factorization_pow_eq_self (hx k).ne').le 2)

#print axioms cubeFreeGrowth

/-- Cost in the real-weight relaxation of one additional branch over 16m rounds.
The last 5m coordinates each appear three times. -/
def extraCost (m : ℕ) :=
  (∑ i ∈ range m, (i+1)) +
  ∑ i ∈ range (5*m), max (3*(m+2*(i+1))) (12*m+3*i+3)

theorem extraCost_eq (m : ℕ) : extraCost m = 104*m^2 + 11*m := by
  have lin (n a b : ℕ) : 2*(∑ i ∈ range n, (a*i+b)) = a*n*(n-1) + 2*b*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,ih]
      cases n with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel]; ring
  have split : (∑ i ∈ range (5*m), max (3*(m+2*(i+1))) (12*m+3*i+3)) =
      (∑ i ∈ range (3*m), (3*i+(12*m+3))) +
      ∑ i ∈ range (2*m), (6*i+(21*m+6)) := by
    rw [show 5*m = 3*m + 2*m by omega,sum_range_add]
    congr 1
    · apply sum_congr rfl
      intro i h
      have := mem_range.mp h
      omega
    · apply sum_congr rfl
      intro i _
      omega
  unfold extraCost
  rw [split]
  have a := lin m 1 1
  simp only [one_mul] at a
  have b := lin (3*m) 3 (12*m+3)
  have c := lin (2*m) 6 (21*m+6)
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel] at a
    rw [show 3*(m+1)-1 = 3*m+2 by omega] at b
    rw [show 2*(m+1)-1 = 2*m+1 by omega] at c
    nlinarith only [a,b,c]

#print axioms extraCost_eq

/-- Discrete estimate for optimal suffix costs S. The hypothesis is obtained
by eliminating the minimum layer cost from the two replacement inequalities.
The power form avoids extracting roots in the rational relaxation. -/
theorem tailEstimate {k h R : ℕ} {B : ℚ} {S : ℕ → ℚ}
    (hr : 1 ≤ R) (hb : 0 ≤ B) (hs : ∀ d, 0 ≤ S d)
    (recurrence : ∀ d : ℕ, 1 ≤ d → d < k →
      S d ≤ R * (d : ℚ) * (S (d+1) - S d) + B*d*(d+1)/2)
    (hh : 1 ≤ h) (hk : h ≤ k) :
    (k : ℚ) * (S h + B*h^2)^R ≤ h * (S k + B*k^2)^R := by
  let U (d : ℕ) := S d + B*d^2
  have nonneg (d : ℕ) : 0 ≤ U d := add_nonneg (hs d) (mul_nonneg hb (sq_nonneg _))
  have step (d : ℕ) (hd : 1 ≤ d) (lt : d < k) :
      ((d : ℚ)+1) * U d^R ≤ d * U (d+1)^R := by
    have r : (1 : ℚ) ≤ R := by exact_mod_cast hr
    have h1 : (1 : ℚ) ≤ d := by exact_mod_cast hd
    have dp : (0 : ℚ) < d := by linarith
    have u : U d ≤ R * (d : ℚ) * (U (d+1) - U d) := by
      unfold U
      rw [Nat.cast_add, Nat.cast_one]
      have aux : (0:ℚ) ≤ B*d*(2*d+1)*(R-1) := by
        exact mul_nonneg (mul_nonneg (mul_nonneg hb dp.le) (by linarith)) (by linarith)
      nlinarith only [recurrence d hd lt,aux,mul_nonneg hb dp.le,mul_nonneg hb (sq_nonneg (d:ℚ))]
    have br := pow_add_mul_le_add_pow (nonneg d)
      (show 0 ≤ 2*U d + (U (d+1) - U d) by linarith [nonneg d,nonneg (d+1)]) R
    rw [add_sub_cancel] at br
    have w := mul_le_mul_of_nonneg_right u (pow_nonneg (nonneg d) (R-1))
    rw [show U d * U d^(R-1) = U d^R by rw [← pow_succ', Nat.sub_add_cancel hr]] at w
    linarith only [w,mul_le_mul_of_nonneg_left br dp.le]
  change (k : ℚ) * U h^R ≤ h * U k^R
  suffices all : ∀ d : ℕ, h ≤ d → d ≤ k → (d : ℚ)*U h^R ≤ h*U d^R from all k hk le_rfl
  intro d hd
  induction hd with
  | refl => exact fun _ => le_rfl
  | @step d hd ih =>
    intro l
    have d1 : 1 ≤ d := le_trans hh hd
    have dp : (0 : ℚ) < d := by exact_mod_cast (show 0 < d from d1)
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ dp
    linarith only [mul_le_mul_of_nonneg_left (ih (by omega)) (show 0 ≤ (d:ℚ)+1 by linarith),
      mul_le_mul_of_nonneg_left (step d d1 l) (Nat.cast_nonneg (α := ℚ) h)]

#print axioms tailEstimate
end DivisorDynamics
