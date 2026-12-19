import PellEscape
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Linarith

/-! A covering bound for pairs of odd indices. -/
namespace PellDescent.Escape
open Finset

private def hits (M T d : ℕ) :=
  ((Icc 1 T).filter fun t => M*t ≡ 1 [MOD d]) ∪
  ((Icc 1 T).filter fun t => M*t+1 ≡ 0 [MOD d])

private lemma hitsBound {M T d : ℕ} (cp : d.Coprime M) :
    (hits M T d).card ≤ 2*(T/d+1) := by
  have count (s : Finset ℕ) (sub : s ⊆ Icc 1 T)
      (same : ∀ x ∈ s, ∀ y ∈ s, M*x ≡ M*y [MOD d]) : s.card ≤ T/d+1 := by
    rw [← card_range (T/d+1)]
    apply card_le_card_of_injOn (fun x => x/d)
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (sub hx)).2))
    · intro x hx y hy eq
      have h : x%d = y%d := Nat.ModEq.cancel_left_of_coprime cp (same x hx y hy)
      change x/d = y/d at eq
      have a := Nat.mod_add_div x d
      rw [h,eq,Nat.mod_add_div] at a
      exact a.symm
  unfold hits
  rw [two_mul]
  refine (card_union_le _ _).trans (Nat.add_le_add (count _ (filter_subset _ _) ?_)
    (count _ (filter_subset _ _) ?_))
  · intro x hx y hy
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · intro x hx y hy
    exact Nat.ModEq.add_right_cancel' 1 ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

private lemma countBound {M T K : ℕ} {s : Finset ℕ}
    (cond : ∀ d ∈ s, 0 < d ∧ d.Coprime M ∧ d ≤ K*T) :
    ((s.biUnion (hits M T)).card : ℝ) ≤ 2*(1+(K:ℝ))*T * ∑ d ∈ s, (d:ℝ)⁻¹ := by
  rw [mul_sum]
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨pd,cp,b⟩ := cond d hd
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have le := Nat.mul_le_mul_right d (hitsBound (T := T) cp)
  have z := Nat.div_mul_le_self T d
  have r : (hits M T d).card * d ≤ 2*(1+K)*T := by nlinarith
  exact_mod_cast r


open Classical in
theorem reciprocalDivergence (unbounded : ∀ N, ∃ B, N < h B) :
    ¬ Summable (fun d : ℕ => if Active d then (d:ℝ)⁻¹ else 0) := by
  classical
  intro sum
  have tail : ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ s : Finset ℕ,
      (∀ d ∈ s, L < d ∧ Active d) → ∑ d ∈ s, (d:ℝ)⁻¹ < ε := by
    intro ε pos
    obtain ⟨u,hu⟩ := summable_iff_vanishing_norm.mp sum ε pos
    refine ⟨u.sup id,fun s hs => ?_⟩
    have dis : Disjoint s u := disjoint_left.mpr fun d hd du =>
      (hs d hd).1.not_ge (le_sup (f := id) du)
    have lt := (le_abs_self _).trans_lt (Real.norm_eq_abs _ ▸ hu s dis)
    refine lt_of_eq_of_lt (sum_congr rfl ?_) lt
    intro d hd
    exact (ite_eq_left (hs d hd).2).symm
  obtain ⟨Y,small⟩ := tail (1/8) (by norm_num)
  let M := 4 * Y.factorial
  have m : 4 ≤ M := by have := Nat.factorial_pos Y; unfold M; omega
  obtain ⟨Z,large⟩ := tail (1/(4*((M:ℝ)+2))) (by positivity)
  let T := Z+1
  let s := (Ioc Y T).filter fun d => Active d ∧ d.Coprime M
  let u := (Ioc T ((M+1)*T)).filter fun d => Active d ∧ d.Coprime M
  have cover : Icc 1 T ⊆ (s.biUnion (hits M T)) ∪ (u.biUnion (hits M T)) := by
    intro t ht
    obtain ⟨a,b⟩ := mem_Icc.mp ht
    have l := Nat.le_mul_of_pos_right M a
    have o : Odd (M*t-1) := by rw [Nat.odd_iff]; unfold M at l ⊢; rw [mul_assoc] at l ⊢; omega
    obtain ⟨d,act,div⟩ := rankCover unbounded (by omega) o
    have cp : d.Coprime M := by
      apply Nat.coprime_of_dvd'
      intro p _ pd pm
      have dm := dvd_mul_of_dvd_left pm t
      rcases div with e|e
      · have h := pd.trans e
        rw [show M*t = (M*t-1)+1 by omega] at dm
        exact (Nat.dvd_add_right h).mp dm
      · rw [show M*t-1+2 = M*t+1 by omega] at e
        exact (Nat.dvd_add_right dm).mp (pd.trans e)
    have yd : Y < d := by
      by_contra! le
      have dm : d ∣ M := dvd_mul_of_dvd_right (Nat.dvd_factorial (by have := act.1; omega) le) _
      exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) act.1)
        (cp.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl d) dm)
    have upper : d ≤ (M+1)*T := by
      have v := Nat.mul_le_mul_left M b
      rw [add_mul,one_mul]
      rcases div with e|e <;> have := Nat.le_of_dvd (by omega) e <;> omega
    have hit : t ∈ hits M T d := by
      apply mem_union.mpr
      rcases div with e|e
      · left
        have h := (Nat.modEq_zero_iff_dvd.mpr e).add_right 1
        rw [Nat.sub_add_cancel (by omega),zero_add] at h
        exact mem_filter.mpr ⟨ht,h⟩
      · right
        rw [show M*t-1+2 = M*t+1 by omega] at e
        exact mem_filter.mpr ⟨ht,Nat.modEq_zero_iff_dvd.mpr e⟩
    apply mem_union.mpr
    rcases le_or_gt d T with e|e
    · exact .inl (mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_Ioc.mpr ⟨yd,e⟩,act,cp⟩,hit⟩)
    · exact .inr (mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_Ioc.mpr ⟨e,upper⟩,act,cp⟩,hit⟩)
  have left := countBound (M := M) (T := T) (K := 1) (s := s) (by
    intro d hd
    obtain ⟨i,act,cp⟩ := mem_filter.mp hd
    exact ⟨lt_trans Nat.zero_lt_one act.1,cp,by simpa using (mem_Ioc.mp i).2⟩)
  have right := countBound (M := M) (T := T) (K := M+1) (s := u) (by
    intro d hd
    obtain ⟨i,act,cp⟩ := mem_filter.mp hd
    exact ⟨lt_trans Nat.zero_lt_one act.1,cp,(mem_Ioc.mp i).2⟩)
  have sl := small s (fun d hd => ⟨(mem_Ioc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2.1⟩)
  have ul := large u (fun d hd => ⟨lt_trans (Nat.lt_succ_self Z)
    (mem_Ioc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2.1⟩)
  rw [lt_div_iff₀ (by positivity)] at ul
  have pt : (0:ℝ) < T := by exact_mod_cast Nat.succ_pos Z
  have cs := (card_le_card cover).trans (card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at cs
  have cs' := Nat.cast_le (α := ℝ) |>.mpr cs
  rw [Nat.cast_add (s.biUnion (hits M T)).card] at cs'
  push_cast at left right
  linarith only [cs',left,right,mul_lt_mul_of_pos_left sl pt,mul_lt_mul_of_pos_left ul pt]

#print axioms reciprocalDivergence
end PellDescent.Escape
