import DivisorDynamics
import Mathlib.Basic.Real.Basic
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

/-- A group of g positions spends y units and releases g units for later groups.
Only the first occurrence of a group spends any of the available budget. -/
inductive GroupBudget : ℝ → ℕ → ℝ → Prop
  | nil (u : ℝ) : GroupBudget u 0 0
  | step {u y v : ℝ} {g n : ℕ} (hy : 0 ≤ y) (hu : y ≤ u)
      (tail : GroupBudget (u - y + g) n v) : GroupBudget u (g+n) (g*y+v)

private theorem budgetSplit {u v : ℝ} {n : ℕ} (h : GroupBudget u n v) :
    ∃ x z : ℕ, x + z = n ∧ v ≤ x * (u + z) := by
  induction h with
  | nil => exact ⟨0, 0, rfl, by simp⟩
  | @step u y v g n hy hu _ ih =>
    obtain ⟨x,z,rfl,hv⟩ := ih
    rcases le_total g x with le|le
    · refine ⟨x,z+g,by omega,?_⟩
      push_cast
      linarith only [hv, mul_le_mul_of_nonneg_right
        (show (g:ℝ) ≤ x by exact_mod_cast le) hy]
    · refine ⟨z+g,x,by omega,?_⟩
      push_cast
      have hx : (x:ℝ) ≤ g := by exact_mod_cast le
      nlinarith only [hv, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hu),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) z) (hy.trans hu)]

/-- Sharp value for the prefix budgets 1,...,n. -/
theorem groupBudgetBound {n : ℕ} {v : ℝ} (h : GroupBudget 1 n v) :
    v ≤ (↑((n+1)^2 / 4 : ℕ) : ℝ) := by
  obtain ⟨x,z,rfl,hv⟩ := budgetSplit h
  apply hv.trans
  have hnat : x*(1+z) ≤ (x+z+1)^2 / 4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    have hsq := sq_nonneg ((x : ℤ) - (1 + z))
    zify
    nlinarith only [hsq]
  exact_mod_cast hnat

#print axioms groupBudgetBound

/-- Preloading j-1 layers and then spending j on the remaining d is optimal
when the two factors are balanced. -/
theorem groupBudgetAttained (j d : ℕ) (hj : 1 ≤ j) (bal : j = d ∨ j = d+1) :
    GroupBudget 1 (j-1+d) (↑(((j-1+d)+1)^2 / 4 : ℕ) : ℝ) := by
  have eq : ((j-1+d)+1)^2 / 4 = d*j := by
    rw [show j-1+d+1 = j+d by omega]
    rcases bal with rfl|rfl <;> apply Nat.div_eq_of_lt_le <;> nlinarith
  rw [eq]
  have h : GroupBudget (1 - 0 + ↑(j-1 : ℕ)) d (d*(j:ℝ)) := by
    have hy : (j:ℝ) ≤ 1 - 0 + ↑(j-1 : ℕ) := by
      rw [Nat.cast_sub hj]
      norm_num
    simpa using (GroupBudget.step (g := d) (Nat.cast_nonneg _) hy
      (GroupBudget.nil _))
  simpa using (GroupBudget.step (g := j-1) (by norm_num : (0:ℝ) ≤ 0) zero_le_one h)

#print axioms groupBudgetAttained

/-- One-source step in the simultaneous induction. In a tight transition
the rank bonus either pays for the time shift or the first budget does. -/
theorem sourceShift {H G w y ρ a n b b' : ℚ}
    (hg : 0 ≤ G) (ha : 0 < a)
    (scale : y ≤ ρ*w)
    (dom : ρ*G ≤ H)
    (tight : ρ*G = H → b' + n ≤ b ∨ (a*y + 1 ≤ a*ρ*w ∧ n*a ≤ G ∧ b' ≤ b))
    (loose : ρ*G < H → n + b' ≤ (H-ρ*G)*w + b) :
    G*y + b' + n ≤ H*w + b := by
  have hcost : G*y ≤ ρ*G*w := by
    linarith only [mul_le_mul_of_nonneg_left scale hg]
  rcases dom.eq_or_lt with h|h
  · have eq : ρ*G*w = H*w := congrArg (fun x => x*w) h
    rcases tight h with bonus|⟨step,width,bonus⟩
    · linarith only [hcost, eq, bonus]
    have gap : G*y + n ≤ ρ*G*w := by
      apply le_of_mul_le_mul_left _ ha
      linarith only [width, mul_le_mul_of_nonneg_left step hg]
    linarith only [gap, eq, bonus]
  · linarith only [hcost, loose h]

#print axioms sourceShift

/-- The initial column advances one layer per round. Later columns copy
the same level from the preceding column. The indices start at zero. -/
def diagonalHit (t i r : ℕ) : Prop :=
  match t, i, r with
  | 0, _, _ => False
  | _+1, 0, 0 => True
  | t+1, 0, r+1 => diagonalHit t 0 r
  | t+1, i+1, r => diagonalHit t i r

theorem diagonalHit_iff (t i r : ℕ) : diagonalHit t i r ↔ i + r < t := by
  induction t generalizing i r with
  | zero => simp [diagonalHit]
  | succ t ih =>
    cases i <;> cases r <;> simp [diagonalHit, ih]
    omega

/-- For copies of level j+r, after multiplication by j, the required log-price increment is j. -/
theorem diagonalPrice (i j r : ℕ) :
    (j+r)*(j+i) + j ≤ (j+r)*(j+(i+1)) := by nlinarith

#print axioms diagonalHit_iff
#print axioms diagonalPrice

/-- Round t (zero-based) receives exactly min (t+1) d pulses along the
diagonals i+r=t with 0 ≤ r < d. -/
theorem diagonalCount (t d : ℕ) :
    ((range d).filter (fun r => r ≤ t)).card = min (t+1) d := by
  have h : (range d).filter (fun r => r ≤ t) = range (min (t+1) d) := by
    ext r
    simp only [mem_filter, mem_range, lt_min_iff]
    omega
  rw [h,card_range]

#print axioms diagonalCount
end DivisorDynamics
