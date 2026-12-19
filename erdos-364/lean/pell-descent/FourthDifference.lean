import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Primitive form of Fermat's right triangle theorem for the Pell orbit. -/
namespace PellDescent

private lemma splitPow {a b c k : ℕ} (cp : a.Coprime b) (e : a*b = c^k) :
    ∃ x y : ℕ, a = x^k ∧ b = y^k ∧ x.Coprime y := by
  by_cases hk : k = 0
  · subst k
    simp at e
    exact ⟨1,1,by simp_all⟩
  obtain ⟨x,hx⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cp.gcd_eq_one) e
  obtain ⟨y,hy⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cp.symm.gcd_eq_one)
    ((mul_comm b a).trans e)
  rw [hx,hy] at cp
  exact ⟨x,y,hx,hy,cp.of_dvd (dvd_pow_self _ hk) (dvd_pow_self _ hk)⟩

private lemma halfPair {a b : ℕ} (cp : a.Coprime b) (lt : b < a) (oa : Odd a) (ob : Odd b) :
    ∃ u v : ℕ, u+v = a ∧ u = v+b ∧ u.Coprime v := by
  rw [Nat.odd_iff] at oa ob
  let u := (a+b)/2
  let v := (a-b)/2
  have e : u+v = a := by unfold u v; omega
  have f : u = v+b := by unfold u v; omega
  refine ⟨u,v,e,f,Nat.coprime_of_dvd' fun p _ du dv => ?_⟩
  have da : p ∣ a := e ▸ dvd_add du dv
  rw [f] at du
  have db := (Nat.dvd_add_right dv).mp du
  exact cp.gcd_eq_one ▸ Nat.dvd_gcd da db

private lemma squareMod (n : ℕ) : n^2 % 4 = 0 ∨ n^2 % 4 = 1 := by
  rcases Nat.even_or_odd n with ⟨k,h⟩ | ⟨k,h⟩
  · left; rw [h, show (k+k)^2 = 4*k^2 by ring]; omega
  · right; rw [h, show (2*k+1)^2 = 4*(k^2+k)+1 by ring]; omega


private lemma evenBranch {a b r s : ℕ} (pos : 0 < b) (oa : Odd a)
    (cp : r.Coprime s) (o : Odd r) (e : r^2+s^2 = a^2) (d : 2*r*s = b^2) :
    ∃ x y z : ℕ, x < a ∧ 0 < y ∧ y < x ∧ x.Coprime y ∧ x^4 = y^4 + z^2 := by
  obtain ⟨m,n,hr,hs,_⟩ := splitPow ((Nat.coprime_two_left.mpr o).symm.mul_right cp)
    (show r*(2*s) = b^2 by nlinarith)
  have en : 2 ∣ n := Nat.prime_two.dvd_of_dvd_pow (hs ▸ dvd_mul_right 2 s : 2 ∣ n^2)
  obtain ⟨k,rfl⟩ := en
  have small : r < a := by
    have : 0 < s := Nat.pos_of_ne_zero (fun h => by rw [h] at d; nlinarith)
    nlinarith
  have ar : a.Coprime r := by
    apply Nat.coprime_of_dvd'
    intro p hp pa pr
    have h := dvd_pow pa (by decide : 2 ≠ 0)
    rw [← e] at h
    have ps := hp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow pr (by decide : 2 ≠ 0))).mp h)
    exact cp.gcd_eq_one ▸ Nat.dvd_gcd pr ps
  obtain ⟨u,v,eq,uv,c⟩ := halfPair ar small oa o
  have sk : s = 2*k^2 := by nlinarith
  have prod : u*v = k^4 := by rw [← eq,uv,sk] at e; rw [uv]; nlinarith
  obtain ⟨x,y,hx,hy,cxy⟩ := splitPow c prod
  have vp : 0 < v := by omega
  have rp : 0 < r := by rw [Nat.odd_iff] at o; omega
  have yl : y^4 < x^4 := by omega
  have yp : 0 < y := Nat.pos_of_ne_zero (fun h => by simp [h] at hy; omega)
  have xl : x ≤ x^4 := Nat.le_self_pow (by decide) _
  exact ⟨x,y,m,by omega,yp,lt_of_not_ge fun h => (not_le_of_gt yl) (Nat.pow_le_pow_left h _),
    cxy,by omega⟩

set_option maxHeartbeats 800000 in
private lemma descent {a b z : ℕ} (pos : 0 < b) (lt : b < a) (cp : a.Coprime b)
    (eq : a^4 = b^4 + z^2) :
    ∃ x y w : ℕ, x < a ∧ 0 < y ∧ y < x ∧ x.Coprime y ∧ x^4 = y^4 + w^2 := by
  have l : b^2 < a^2 := by nlinarith
  have c := (cp.pow_left 2).pow_right 2
  have oa : Odd a := by
    by_contra bad
    have da : 2 ∣ a := by rw [Nat.odd_iff] at bad; omega
    have ob := Nat.coprime_two_left.mp (cp.of_dvd_left da)
    have ea : 4 ∣ a^4 := by
      have hd := Nat.mul_dvd_mul da da
      exact hd.trans (by rw [← sq, show a^4=(a^2)^2 by ring]; exact dvd_pow_self _ (by decide))
    have f := (ob.pow : Odd (b^4))
    have g := squareMod (b^2)
    rw [← pow_mul, show 2*2=4 by rfl] at g
    rw [Nat.odd_iff] at f
    have := squareMod z
    omega
  rcases Nat.even_or_odd b with eb|ob
  · let A := a^2+b^2
    let C := a^2-b^2
    have ec : C+b^2 = a^2 := by unfold C; omega
    have ac : A = C+2*b^2 := by unfold A; omega
    have c1 := (oa.pow : Odd (a^2))
    have c2 := eb.pow_of_ne_zero (by decide : 2 ≠ 0)
    rw [Nat.odd_iff] at c1
    rw [Nat.even_iff] at c2
    have oc : Odd C := Nat.odd_iff.mpr (by omega)
    have cc : A.Coprime C := by
      rw [ac,Nat.add_comm,Nat.coprime_add_self_left]
      exact (Nat.coprime_two_left.mpr oc).mul_left ((Nat.coprime_sub_self_right l.le).mpr c.symm)
    have d : A*C = z^2 := by
      rw [ac]
      have h : (C+b^2)^2 = (a^2)^2 := congrArg (fun x : ℕ => x^2) ec
      nlinarith only [h,eq]
    obtain ⟨u,v,hu,hv,cu⟩ := splitPow cc d
    have ou : Odd u := (Nat.odd_iff.mpr (show A%2=1 by omega)).of_dvd_nat
      (by rw [hu]; exact dvd_pow_self u (by decide : 2 ≠ 0))
    have ov : Odd v := oc.of_dvd_nat (by rw [hv]; exact dvd_pow_self v (by decide : 2 ≠ 0))
    have vu : v < u := by nlinarith
    obtain ⟨r,s,h1,h2,cr⟩ := halfPair cu vu ou ov
    have h3 : r^2+s^2 = a^2 := by rw [← h1] at hu; rw [h2] at hu ⊢; nlinarith
    have h4 : 2*r*s = b^2 := by rw [← h1] at hu; rw [h2] at hu ⊢; nlinarith
    rw [Nat.odd_iff] at ou
    by_cases h : Odd r
    · exact evenBranch pos oa cr h h3 h4
    · rw [Nat.odd_iff] at h
      exact evenBranch pos oa cr.symm (Nat.odd_iff.mpr (by omega)) (by nlinarith) (by nlinarith)
  · obtain ⟨u,v,e,f,cu⟩ := halfPair c l ((oa.pow : Odd (a^2))) ((ob.pow : Odd (b^2)))
    have t : (2*u)*(2*v) = z^2 := by
      have h : (u+v)^2 = (b^2)^2 + z^2 := by rw [e, ← pow_mul, ← pow_mul]; exact eq
      rw [f] at h ⊢
      nlinarith
    have dz := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ z^2 by rw [← t]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    obtain ⟨k,rfl⟩ := dz
    obtain ⟨x,y,hx,hy,cxy⟩ := splitPow cu (show u*v = k^2 by nlinarith)
    have vp : 0 < v := by omega
    have yp : 0 < y := Nat.pos_of_ne_zero (fun h => by simp [h] at hy; omega)
    refine ⟨x,y,a*b,by nlinarith,yp,by nlinarith,cxy,?_⟩
    rw [hx,hy] at e f
    rw [show x^4=(x^2)^2 by ring, show y^4=(y^2)^2 by ring, f, mul_pow]
    rw [f] at e
    nlinarith [congrArg (fun t : ℕ => t*b^2) e]


theorem noFourthDifference {a b z : ℕ} (pos : 0 < b) (lt : b < a) (cp : a.Coprime b)
    (eq : a^4 = b^4 + z^2) : False := by
  induction a using Nat.strong_induction_on generalizing b z with
  | ind a ih =>
    obtain ⟨x,y,w,xa,py,yx,c,e⟩ := descent pos lt cp eq
    exact ih x xa py yx c e

#print axioms noFourthDifference
end PellDescent
