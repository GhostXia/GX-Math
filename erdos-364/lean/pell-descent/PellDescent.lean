import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Zify
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Sqrt

/-! Pell descent for powerful triples. The proofs build on GX-Math entry 001. -/

namespace PellDescent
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

def Powerful (n : ℕ) := ∀ p ∈ n.primeFactors, p ^ 2 ∣ n

lemma middle {n : ℕ} (h : Powerful n) (i : Powerful (n+1)) (j : Powerful (n+2)) :
    0 < n ∧ 4 ∣ n+1 := by
  have aux : ∀ m, Powerful m → 2 ∣ m → 4 ∣ m := by
    intro m hm he
    by_cases hz : m = 0
    · simp [hz]
    exact hm 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he, hz⟩)
  have := aux n h
  have := aux (n+1) i
  have := aux (n+2) j
  omega

private lemma axisParity {D A B k x y : ℕ} (unit : A^2 = D*B^2+1)
    (hk : pellPower D A B k = (x,y)) (hd : 4 ∣ x) : Odd k ∧ 4 ∣ A := by
  let X := fun i => (pellPower D A B i).1
  have recX (i : ℕ) : X (i+2) + X i = 2 * (A * X (i+1)) := by
    simp only [X, pellPower]
    symm
    linear_combination (pellPower D A B i).1 * unit
  have aux (i : ℕ) : X (2*i) % 2 = 1 ∧ X (2*i+1) % 4 = A % 4 := by
    induction i with
    | zero => simp [X, pellPower]
    | succ i ih =>
      rw [Nat.mul_succ]
      have he : X (2*i+2) % 2 = 1 := by
        have := recX (2*i)
        omega
      refine ⟨he, ?_⟩
      have hm : (A * X (2*i+2)) % 2 = A % 2 := by
        rw [Nat.mul_mod, he, mul_one, Nat.mod_mod]
      have hr : X (2*i+2+1) + X (2*i+1) = 2 * (A * X (2*i+2)) := recX (2*i+1)
      omega
  have hx : X k = x := by simp [X, hk]
  obtain ⟨he, ho⟩ := aux (k/2)
  have h : k = 2*(k/2)+1 := by
    by_contra hn
    rw [show 2*(k/2) = k by omega, hx] at he
    omega
  rw [← h, hx] at ho
  exact ⟨⟨k/2, h⟩, by omega⟩
private lemma oddPowerMod (D A B j : ℕ) :
    let z := pellPower D A B (2*j+1)
    let q := D*B^2
    z.1 ≡ (2*j+1)*A*q^j [MOD A*A] ∧ A*z.2 ≡ A*B*q^j [MOD A*A] := by
  induction j with
  | zero => simp [pellPower, Nat.ModEq]
  | succ j ih =>
    let z := pellPower D A B (2*j+1)
    let q := D*B^2
    have step : pellPower D A B (2*(j+1)+1) =
        (q*z.1 + 2*D*B*(A*z.2) + A*A*z.1, q*z.2 + A*(2*B*z.1+A*z.2)) := by
      rw [show 2*(j+1)+1 = 2*j+1+1+1 by omega, pellPower, pellPower]
      change (A*(A*z.1+D*B*z.2)+D*B*(B*z.1+A*z.2),
              B*(A*z.1+D*B*z.2)+A*(B*z.1+A*z.2)) = _
      unfold q
      congr 1 <;> ring
    dsimp only
    rw [step]
    constructor
    · calc
        _ ≡ q*z.1 + 2*D*B*(A*z.2) [MOD A*A] :=
          Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
        _ ≡ q*((2*j+1)*A*q^j) + 2*D*B*(A*B*q^j) [MOD A*A] :=
          (ih.1.mul_left q).add (ih.2.mul_left _)
        _ = (2*(j+1)+1)*A*(D*B^2)^(j+1) := by unfold q; ring
    · calc
        _ = q*(A*z.2) + A*A*(2*B*z.1+A*z.2) := by ring
        _ ≡ q*(A*z.2) [MOD A*A] := Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
        _ ≡ q*(A*B*q^j) [MOD A*A] := ih.2.mul_left q
        _ = A*B*(D*B^2)^(j+1) := by unfold q; ring

private theorem middleIndexSigned {D A B k X Y : ℕ}
    (unit : A^2 = D*B^2+1 ∨ A^2+1 = D*B^2)
    (ho : Odd k) (hk : pellPower D A B k = (X,Y)) (hx : 0 < X) (h : Powerful X) :
    A ∣ X ∧ ∀ p : ℕ, Nat.Prime p → p ∣ A → ¬ p^2 ∣ A → p ∣ k := by
  obtain ⟨j,rfl⟩ := ho
  have hm := (oddPowerMod D A B j).1
  rw [hk] at hm
  have ha : A ∣ X := (hm.dvd_iff (dvd_mul_right A A)).mpr
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  refine ⟨ha, ?_⟩
  intro p hp hd hn
  have hp2 : p^2 ∣ X := h p (Nat.mem_primeFactors.mpr ⟨hp,hd.trans ha,hx.ne'⟩)
  have hq : ¬ p ∣ D*B^2 := by
    intro bad
    have hpow : p ∣ A^2 := dvd_pow hd (by decide)
    rcases unit with u|u
    · rw [u] at hpow
      exact hp.not_dvd_one ((Nat.dvd_add_right bad).mp hpow)
    · rw [← u] at bad
      exact hp.not_dvd_one ((Nat.dvd_add_right hpow).mp bad)
  have hm' : p^2 ∣ A*A := by rw [sq]; exact Nat.mul_dvd_mul hd hd
  obtain ⟨m, em⟩ := hd
  have hc := (hm.dvd_iff hm').mp hp2
  have hm0 : ¬ p ∣ m := by
    intro hpm
    apply hn
    rw [em, sq]
    exact Nat.mul_dvd_mul_left p hpm
  rw [em, sq, show (2*j+1)*(p*m)*(D*B^2)^j = p*((2*j+1)*m*(D*B^2)^j) by ring] at hc
  have hh := (Nat.dvd_of_mul_dvd_mul_left hp.pos hc)
  exact (hp.dvd_mul.mp ((hp.dvd_mul.mp hh).resolve_right
    (fun e => hq (hp.dvd_of_dvd_pow e)))).resolve_right hm0

theorem middleIndex {D A B k X Y : ℕ} (unit : A^2 = D*B^2+1)
    (ho : Odd k) (hk : pellPower D A B k = (X,Y)) (hx : 0 < X) (h : Powerful X) :
    A ∣ X ∧ ∀ p : ℕ, Nat.Prime p → p ∣ A → ¬ p^2 ∣ A → p ∣ k :=
  middleIndexSigned (.inl unit) ho hk hx h

private lemma powerGrowth (D A B k : ℕ) : A^k ≤ (pellPower D A B k).1 := by
  induction k with
  | zero => simp [pellPower]
  | succ k ih =>
    rw [pow_succ, mul_comm]
    exact le_trans (Nat.mul_le_mul_left A ih) (Nat.le_add_right _ _)

lemma pullPower {m q k : ℕ} (hm : 0 < m) (hq : 0 < q) (h : Powerful (m*q))
    (control : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ∣ q → p ∣ k)
    (good : ∀ p : ℕ, Nat.Prime p → p ∣ k → p ∣ m → p^2 ∣ m) : Powerful m := by
  intro p hp
  obtain ⟨pr, d, _⟩ := Nat.mem_primeFactors.mp hp
  by_cases e : p ∣ q
  · exact good p pr (control p pr d e) d
  exact ((pr.coprime_iff_not_dvd.mpr e).pow_left 2).dvd_of_dvd_mul_right
    (h p (Nat.mem_primeFactors.mpr ⟨pr, dvd_mul_of_dvd_left d q, (Nat.mul_pos hm hq).ne'⟩))

lemma powerfulPairIff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : Nat.Coprime a b) :
    Powerful (a*b) ↔ Powerful a ∧ Powerful b := by
  have left {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (c : Nat.Coprime x y)
      (h : Powerful (x*y)) : Powerful x := by
    refine pullPower (k := 1) hx hy h ?_ ?_
    · exact fun p _ d e => (Nat.Coprime.of_dvd_left d c).gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) e
    · exact fun p pr e _ => (pr.not_dvd_one e).elim
  constructor
  · intro h
    exact ⟨left ha hb hc h, left hb ha hc.symm (by rwa [mul_comm])⟩
  · rintro ⟨u,v⟩ p hp
    rw [Nat.primeFactors_mul ha.ne' hb.ne', Finset.mem_union] at hp
    exact hp.elim (fun d => dvd_mul_of_dvd_left (u p d) b)
      (fun d => dvd_mul_of_dvd_right (v p d) a)

lemma productTriple {z : ℕ} (hz : 1 < z) (h4 : 4 ∣ z) :
    Powerful ((z-1)*z*(z+1)) ↔ Powerful (z-1) ∧ Powerful z ∧ Powerful (z+1) := by
  have c : Nat.Coprime (z-1) z := by
    exact (show Nat.Coprime (z-1) (z-1+1) by simp) |>.of_dvd_right (by rw [Nat.sub_add_cancel (by omega)])
  have e : Nat.Coprime (z-1) (z+1) := by
    rw [show z+1 = z-1+2 by omega, Nat.coprime_self_add_right]
    exact Nat.coprime_two_right.mpr ⟨(z-1)/2, by omega⟩
  rw [powerfulPairIff (Nat.mul_pos (by omega) (by omega)) (by omega) (e.mul_left (by simp)),
    powerfulPairIff (by omega) (by omega) c, and_assoc]

lemma pellPowerAdd (D A B n k : ℕ) : pellPower D A B (n+k) =
    let x := pellPower D A B k
    let y := pellPower D A B n
    (x.1*y.1+D*x.2*y.2, x.2*y.1+x.1*y.2) := by
  induction k with
  | zero => simp [pellPower]
  | succ k ih =>
    rw [← Nat.add_assoc, pellPower, ih]; simp only [pellPower]
    apply Prod.ext <;> dsimp <;> ring

lemma powerCompose (D A B j m : ℕ) : pellPower D A B (j*m) =
    pellPower D (pellPower D A B j).1 (pellPower D A B j).2 m := by
  induction m with
  | zero => simp [pellPower]
  | succ m ih => rw [Nat.mul_succ, pellPowerAdd, ih]; rfl

lemma normPower {D A B : ℕ} (unit : A^2 = D*B^2+1) (j : ℕ) :
    (pellPower D A B j).1^2 = D*(pellPower D A B j).2^2+1 := by
  induction j with
  | zero => simp [pellPower]
  | succ j ih =>
    simp only [pellPower]
    generalize pellPower D A B j = z at ih ⊢
    zify at unit ih ⊢
    linear_combination ((z.1:ℤ)^2-D*z.2^2)*unit + ih

lemma positivePower {D A B j : ℕ} (ha : 1 < A) (hb : 0 < B) (hj : 0 < j) :
    1 < (pellPower D A B j).1 ∧ 0 < (pellPower D A B j).2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => simpa [pellPower] using And.intro ha hb
    | succ j =>
      obtain ⟨hx, hy⟩ := ih (Nat.succ_pos _)
      rw [pellPower]
      exact ⟨ha.trans_le ((Nat.le_mul_of_pos_right A (Nat.zero_lt_of_lt hx)).trans
        (Nat.le_add_right _ _)), Nat.add_pos_left (Nat.mul_pos hb (Nat.zero_lt_of_lt hx)) _⟩

lemma endpointFactor {D z v X Y m : ℕ} (unit : z^2 = D*v^2+1)
    (hk : pellPower D z v m = (X,Y)) :
    ∃ t : ℕ, Y = v*t ∧ ∀ p : ℕ, Nat.Prime p → p ∣ D*v^2 → (p ∣ t ↔ p ∣ m) := by
  let N := D*v^2
  have aux : ∃ t : ℕ, Y = v*t ∧ z*t ≡ m*X [MOD N] ∧ X^2 ≡ 1 [MOD N] := by
    induction m generalizing X Y with
    | zero =>
      simp only [pellPower, Prod.mk.injEq] at hk
      obtain ⟨rfl,rfl⟩ := hk
      exact ⟨0, by simp, by simp [Nat.ModEq], by simp [Nat.ModEq]⟩
    | succ m ih =>
      obtain ⟨a,b,h⟩ : ∃ a b, pellPower D z v m = (a,b) := ⟨_,_,rfl⟩
      obtain ⟨t,rfl,ht,ha⟩ := ih h
      simp only [pellPower, h, Prod.mk.injEq] at hk
      obtain ⟨rfl,rfl⟩ := hk
      have he : z*a+D*v*(v*t) ≡ z*a [MOD N] :=
        Nat.add_modEq_left_iff.mpr ⟨t, by unfold N; ring⟩
      refine ⟨a+z*t, by ring, ?_, ?_⟩
      · calc
          z*(a+z*t) = z*a+z*(z*t) := by ring
          _ ≡ z*a+z*(m*a) [MOD N] := (ht.mul_left z).add_left _
          _ = (m+1)*(z*a) := by ring
          _ ≡ _ [MOD N] := he.symm.mul_left _
      · have hz : z^2 ≡ 1 [MOD N] := by rw [unit]; exact Nat.add_modEq_right_iff.mpr dvd_rfl
        apply (he.pow 2).trans
        rw [mul_pow]
        simpa using hz.mul ha
  obtain ⟨t,hy,ht,hx⟩ := aux
  refine ⟨t,hy,fun p hp hd => ?_⟩
  have cancel : ∀ a b : ℕ, a^2 ≡ 1 [MOD N] → (p ∣ b*a ↔ p ∣ b) := by
    intro a b ha
    refine ⟨fun h => (hp.dvd_mul.mp h).resolve_right (fun h' => ?_), fun h => dvd_mul_of_dvd_left h _⟩
    exact hp.not_dvd_one ((ha.dvd_iff hd).mp (dvd_pow h' (by decide : 2 ≠ 0)))
  have hz : z^2 ≡ 1 [MOD N] := by rw [unit]; exact Nat.add_modEq_right_iff.mpr dvd_rfl
  rw [mul_comm z t] at ht
  exact (cancel z t hz).symm.trans ((ht.dvd_iff hd).trans (cancel X m hx))

def Triple (x : ℕ) := Powerful (x-1) ∧ Powerful x ∧ Powerful (x+1)

private lemma conicProduct {D x y : ℕ} (hx : 1 < x) (he : x^2 = D*y^2+1) :
    (x-1)*x*(x+1) = x*(D*y^2) := by
  have e : (x-1)*(x+1) = D*y^2 := by
    nlinarith [Nat.sub_add_cancel (show 1 ≤ x by omega)]
  rw [← e]
  ring

/-- A prime occurring exactly once in the base product must divide
every index giving a powerful triple on this Pell orbit. -/
theorem defectForcesIndex {D z v X Y m p : ℕ} (unit : z^2 = D*v^2+1)
    (hk : pellPower D z v m = (X,Y)) (hx : 1 < X) (h4 : 4 ∣ X) (hX : Triple X)
    (hp : Nat.Prime p) (d : p ∣ z*(D*v^2)) (bad : ¬p^2 ∣ z*(D*v^2)) : p ∣ m := by
  have ho := (axisParity unit hk h4).1
  have he := normPower unit m
  rw [hk] at he
  change X^2 = D*Y^2+1 at he
  have big := (productTriple hx h4).mpr hX
  rw [conicProduct hx he] at big
  rcases hp.dvd_mul.mp d with a|a
  · exact (middleIndex unit ho hk (by omega) hX.2.1).2 p hp a
      (fun e => bad (dvd_mul_of_dvd_left e _))
  obtain ⟨t,ht,eq⟩ := endpointFactor unit hk
  apply (eq p hp a).mp
  have e : D*Y^2 = D*v^2*t^2 := by rw [ht]; ring
  have dy : p ∣ D*Y^2 := e.symm ▸ dvd_mul_of_dvd_left a (t^2)
  have nx : ¬ p ∣ X := by
    intro u
    have w : p ∣ X^2 := dvd_pow u (by decide)
    rw [he] at w
    exact hp.not_dvd_one ((Nat.dvd_add_right dy).mp w)
  have sq := big p (Nat.mem_primeFactors.mpr
    ⟨hp,dvd_mul_of_dvd_right dy X,(Nat.mul_pos (by omega) (by nlinarith)).ne'⟩)
  have w := ((hp.coprime_iff_not_dvd.mpr nx).pow_left 2).dvd_of_dvd_mul_left sq
  rw [e] at w
  by_contra nt
  exact bad (dvd_mul_of_dvd_right
    (((hp.coprime_iff_not_dvd.mpr nt).pow_left 2).pow_right 2 |>.dvd_of_dvd_mul_right w) z)

-- Only primes dividing the covering degree need to be checked downstairs.
theorem conicDescent {D z v X Y m : ℕ} (unit : z^2 = D*v^2+1)
    (hk : pellPower D z v m = (X,Y)) (hz : 1 < z) (h4 : 4 ∣ X)
    (hm : 1 < m) (hX : Triple X) :
    z < X ∧ (Triple z ↔ ∀ p : ℕ, Nat.Prime p → p ∣ m →
      p ∣ z*(D*v^2) → p^2 ∣ z*(D*v^2)) := by
  have growth : z^m ≤ X := (powerGrowth D z v m).trans (le_of_eq (congrArg Prod.fst hk))
  have lt : z < X := lt_of_lt_of_le (by simpa using Nat.pow_lt_pow_right hz hm) growth
  have hx := hz.trans lt
  obtain ⟨_,hz4⟩ := axisParity unit hk h4
  have small := productTriple hz hz4
  rw [conicProduct hz unit] at small
  refine ⟨lt, small.symm.trans ?_⟩
  constructor
  · intro h p hp _ d
    exact h p (Nat.mem_primeFactors.mpr ⟨hp,d,(Nat.mul_pos (by omega) (by nlinarith)).ne'⟩)
  intro good p h
  obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp h
  by_contra bad
  apply bad
  apply good p hp _ d
  exact defectForcesIndex unit hk hx h4 hX hp d bad

/-- Successful positive indices on one fixed Pell orbit are gcd-closed. -/
theorem tripleGcd {D A B i j : ℕ} (unit : A^2 = D*B^2+1)
    (ha : 1 < A) (hb : 0 < B) (hi : 0 < i) (hj : 0 < j)
    (si : 4 ∣ (pellPower D A B i).1 ∧ Triple (pellPower D A B i).1)
    (sj : 4 ∣ (pellPower D A B j).1 ∧ Triple (pellPower D A B j).1) :
    4 ∣ (pellPower D A B (i.gcd j)).1 ∧ Triple (pellPower D A B (i.gcd j)).1 := by
  let g := i.gcd j
  have hg : 0 < g := Nat.gcd_pos_of_pos_left j hi
  have step (k : ℕ) (h : g ∣ k) :
      pellPower D (pellPower D A B g).1 (pellPower D A B g).2 (k/g) =
      pellPower D A B k := by
    rw [← powerCompose, Nat.mul_div_cancel' h]
  have ei := step i (Nat.gcd_dvd_left i j)
  have ej := step j (Nat.gcd_dvd_right i j)
  have u := normPower unit g
  have hz := (positivePower (D := D) ha hb hg).1
  have h4 := (axisParity u ei si.1).2
  refine ⟨h4, (productTriple hz h4).mp ?_⟩
  rw [conicProduct hz u]
  intro p h
  obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp h
  by_contra bad
  have pi := defectForcesIndex u ei (positivePower (D := D) ha hb hi).1 si.1 si.2 hp d bad
  have pj := defectForcesIndex u ej (positivePower (D := D) ha hb hj).1 sj.1 sj.2 hp d bad
  have h1 : (i/g).gcd (j/g) = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left hi
  exact hp.not_dvd_one (h1 ▸ Nat.dvd_gcd pi pj)

/-- Only minimality within this orbit is required. -/
theorem leastTripleDivides {D A B i j : ℕ} (unit : A^2 = D*B^2+1)
    (ha : 1 < A) (hb : 0 < B) (hi : 0 < i) (hj : 0 < j)
    (si : 4 ∣ (pellPower D A B i).1 ∧ Triple (pellPower D A B i).1)
    (sj : 4 ∣ (pellPower D A B j).1 ∧ Triple (pellPower D A B j).1)
    (least : ∀ k, 0 < k → 4 ∣ (pellPower D A B k).1 ∧
      Triple (pellPower D A B k).1 → i ≤ k) : i ∣ j := by
  have lo := least _ (Nat.gcd_pos_of_pos_left j hi) (tripleGcd unit ha hb hi hj si sj)
  have e := le_antisymm lo (Nat.le_of_dvd hi (Nat.gcd_dvd_left i j))
  exact e.symm ▸ Nat.gcd_dvd_right i j

#print axioms defectForcesIndex
#print axioms tripleGcd
#print axioms leastTripleDivides

/-- A single occurrence at any divisor d of a successful index k forces d*q | k. -/
theorem forceAtDivisor {D A B k d q : ℕ} (unit : A^2 = D*B^2+1)
    (ha : 1 < A) (hb : 0 < B) (hk : 0 < k)
    (sk : 4 ∣ (pellPower D A B k).1 ∧ Triple (pellPower D A B k).1)
    (hd : d ∣ k) (hq : Nat.Prime q)
    (h : q ∣ (pellPower D A B d).1 * ((pellPower D A B d).1^2 - 1))
    (once : ¬q^2 ∣ (pellPower D A B d).1 * ((pellPower D A B d).1^2 - 1)) :
    d*q ∣ k := by
  obtain ⟨m, rfl⟩ := hd
  have step := (powerCompose D A B d m).symm
  have u := normPower unit d
  rw [u, Nat.add_sub_cancel] at h once
  exact Nat.mul_dvd_mul_left d
    (defectForcesIndex u step (positivePower (D := D) ha hb hk).1 sk.1 sk.2 hq h once)

/-- A successful index has a largest prime P. At every divisor of the
index, every prime above P dividing the triple product occurs repeatedly. -/
theorem terminalBarrier {D A B k : ℕ} (unit : A^2 = D*B^2+1)
    (ha : 1 < A) (hb : 0 < B) (hk : 1 < k)
    (sk : 4 ∣ (pellPower D A B k).1 ∧ Triple (pellPower D A B k).1) :
    ∃ P : ℕ, Nat.Prime P ∧ P ∣ k ∧ (∀ q : ℕ, Nat.Prime q → q ∣ k → q ≤ P) ∧
      ∀ d : ℕ, d ∣ k → ∀ q : ℕ, Nat.Prime q → P < q →
      q ∣ (pellPower D A B d).1 * ((pellPower D A B d).1^2 - 1) →
      q^2 ∣ (pellPower D A B d).1 * ((pellPower D A B d).1^2 - 1) := by
  let f := fun q : ℕ => Nat.Prime q ∧ q ∣ k
  let P := Nat.findGreatest f k
  have maximal : ∀ q : ℕ, Nat.Prime q → q ∣ k → q ≤ P :=
    fun q prime dv => Nat.le_findGreatest (Nat.le_of_dvd (by omega) dv) ⟨prime, dv⟩
  obtain ⟨p, hp, dp⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have nz : P ≠ 0 := (hp.pos.trans_le (maximal p hp dp)).ne'
  have hP : f P := Nat.findGreatest_of_ne_zero rfl nz
  refine ⟨P, hP.1, hP.2, maximal, ?_⟩
  intro d hd q hq gt v
  by_contra once
  have h := forceAtDivisor unit ha hb (by omega : 0 < k) sk hd hq v once
  exact (not_le_of_gt gt) (maximal q hq (dvd_trans (dvd_mul_left q d) h))

#print axioms forceAtDivisor
#print axioms terminalBarrier

/-- One expanding branch per possible largest prime suffices. The uniform
existence of that branch is an explicit hypothesis, not a primality claim. -/
theorem noTripleOfBranchCover {D A B R p0 k : ℕ} (unit : A^2 = D*B^2+1)
    (ha : 1 < A) (hb : 0 < B) (hk : 0 < k)
    (hp0 : Nat.Prime p0) (base : p0 ∣ k) (block : R ∣ k)
    (cover : ∀ P : ℕ, Nat.Prime P → p0 ≤ P →
      ∃ e q : ℕ, e ∣ R ∧ ¬P ∣ e ∧ Nat.Prime q ∧ P < q ∧
        q ∣ (pellPower D A B (e*P)).1 * ((pellPower D A B (e*P)).1^2 - 1) ∧
        ¬q^2 ∣ (pellPower D A B (e*P)).1 * ((pellPower D A B (e*P)).1^2 - 1)) :
    ¬(4 ∣ (pellPower D A B k).1 ∧ Triple (pellPower D A B k).1) := by
  intro sk
  have big := hp0.one_lt.trans_le (Nat.le_of_dvd hk base)
  obtain ⟨P, hp, pd, largest, barrier⟩ := terminalBarrier unit ha hb big sk
  obtain ⟨e, q, er, pe, hq, gt, dv, once⟩ := cover P hp (largest p0 hp0 base)
  have ed := dvd_trans er block
  have ep := (hp.coprime_iff_not_dvd.mpr pe).symm.mul_dvd_of_dvd_of_dvd ed pd
  exact once (barrier _ ep q hq gt dv)

#print axioms noTripleOfBranchCover

/-- If the three homogeneous squared coordinates with common step delta
are powerful, only primes of the step can cause loss on normalization. -/
theorem normalizeRay {m delta : ℕ} (hm : 1 < m) (h4 : 4 ∣ m) (hd : 0 < delta)
    (hl : Powerful (delta*(m-1))) (hc : Powerful (delta*m)) (hr : Powerful (delta*(m+1))) :
    Triple m ↔ ∀ p : ℕ, Nat.Prime p → p ∣ delta → p ∣ (m-1)*m*(m+1) →
      p^2 ∣ (m-1)*m*(m+1) := by
  rw [show Triple m ↔ Powerful ((m-1)*m*(m+1)) from (productTriple hm h4).symm]
  have pos : 0 < (m-1)*m*(m+1) := by
    have : 0 < m-1 := by omega
    positivity
  constructor
  · intro h p hp _ d
    exact h p (Nat.mem_primeFactors.mpr ⟨hp,d,pos.ne'⟩)
  intro good p hp
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
  by_cases dv : p ∣ delta
  · exact good p pr dv d
  have keep {b : ℕ} (hb : 0 < b) (h : Powerful (delta*b)) (e : p ∣ b) : p^2 ∣ b :=
    ((pr.coprime_iff_not_dvd.mpr dv).pow_left 2).dvd_of_dvd_mul_left
      (h p (Nat.mem_primeFactors.mpr ⟨pr,dvd_mul_of_dvd_right e _,(Nat.mul_pos hd hb).ne'⟩))
  rcases pr.dvd_mul.mp d with l|r
  · rcases pr.dvd_mul.mp l with a|b
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (keep (by omega) hl a) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (keep (by omega) hc b) _) _
  · exact dvd_mul_of_dvd_right (keep (by omega) hr r) _

/-- A projective descent with a shared Pell trace power. U is the decoded
pair product, V the missing entry. Only primes of the index need testing in U. -/
theorem projectiveTraceIff {D y v X W k m U V c : ℕ}
    (unit : y^2 = D*v^2+1) (hk : pellPower D y v k = (X,W))
    (source : Powerful (D*W^2)) (hw : 0 < W)
    (hm : 1 < m) (h4 : 4 ∣ m)
    (split : (m-1)*m*(m+1) = U*V) (cop : Nat.Coprime U V)
    (pair : D*v^2 = c*U) (scale : c = 1 ∨ c = 4 ∧ 4 ∣ U) :
    Triple m ↔ Powerful V ∧ ∀ p : ℕ, Nat.Prime p → p ∣ k → p ∣ U → p^2 ∣ U := by
  have pos : 0 < U*V := by
    rw [← split]
    have : 0 < m-1 := by omega
    positivity
  have hu := Nat.pos_of_mul_pos_right pos
  have hv := Nat.pos_of_mul_pos_left pos
  rw [show Triple m ↔ Powerful ((m-1)*m*(m+1)) from (productTriple hm h4).symm,
    split, powerfulPairIff hu hv cop]
  constructor
  · rintro ⟨u,b⟩
    exact ⟨b, fun p hp _ d => u p (Nat.mem_primeFactors.mpr ⟨hp,d,hu.ne'⟩)⟩
  rintro ⟨b,good⟩
  refine ⟨?_,b⟩
  obtain ⟨t,ht,prop⟩ := endpointFactor unit hk
  have ht0 : 0 < t := by by_contra! e; rw [show t = 0 by omega, mul_zero] at ht; omega
  have hc : 0 < c := by omega
  rw [ht,mul_pow,← mul_assoc,pair,mul_comm c U,mul_assoc] at source
  apply pullPower (k := c*k) hu (by positivity) source
  · intro p hp pu pt
    rcases hp.dvd_mul.mp pt with h|h
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right ((prop p hp (by rw [pair]; exact dvd_mul_of_dvd_right pu _)).mp
      (hp.dvd_of_dvd_pow h)) _
  intro p hp pk pu
  rcases hp.dvd_mul.mp pk with d|d
  · rcases scale with e|⟨e,h⟩
    · exact (hp.not_dvd_one (e ▸ d)).elim
    rw [e] at d
    have two := hp.dvd_of_dvd_pow (show p ∣ 2^2 from d)
    rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp two]
    exact h
  exact good p hp d pu

#print axioms normalizeRay
#print axioms projectiveTraceIff

/-- Entry 080. On a progression whose step trace is 1 modulo M, the
trace is affine modulo M. In applications M = p² and b is a multiple of p. -/
theorem traceProgression {D A B h r M a b : ℕ} (unit : A^2 = D*B^2+1)
    (step : (pellPower D A B h).1 ≡ 1 [MOD M])
    (first : (pellPower D A B r).1 ≡ a [MOD M])
    (second : (pellPower D A B (r+h)).1 ≡ a+b [MOD M]) (t : ℕ) :
    (pellPower D A B (r+h*t)).1 ≡ a+b*t [MOD M] := by
  let X := fun i => (pellPower D A B i).1
  have recX (i : ℕ) : X (i+h+h) + X i = 2 * (X h * X (i+h)) := by
    unfold X
    rw [pellPowerAdd D A B (i+h) h, pellPowerAdd D A B i h]
    dsimp only
    symm
    linear_combination (pellPower D A B i).1 * normPower unit h
  have aux (i : ℕ) : X (r+h*i) ≡ a+b*i [MOD M] ∧ X (r+h*i+h) ≡ a+b*i+b [MOD M] := by
    induction i with
    | zero => simpa [X] using And.intro first second
    | succ i ih =>
      rw [Nat.mul_succ, Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc]
      refine ⟨ih.2, Nat.ModEq.add_right_cancel ih.1 ?_⟩
      rw [recX]
      have e := (step.mul ih.2).mul_left 2
      rw [show 2*(1*(a+b*i+b)) = a+b*i+b+b+(a+b*i) by ring] at e
      exact e
  exact (aux t).1

/-- The third coordinate m-1 in the trace-17 family is hit exactly once
by 7 outside the surviving classes. No bound on k is assumed. -/
theorem thirdSeven {k m : ℕ} (eq : (pellPower 288 17 1 k).1 = 2*m+1)
    (hm : 1 ≤ m) :
    (7 ∣ m-1 → 49 ∣ m-1) ↔ (3 ∣ k ∨ k%21 = 10 ∨ k%21 = 11) := by
  have prog (r a b : ℕ) (f : (pellPower 288 17 1 r).1 ≡ a [MOD 49])
      (s : (pellPower 288 17 1 (r+3)).1 ≡ a+b [MOD 49]) :=
    traceProgression (D := 288) (A := 17) (B := 1) (h := 3) (by decide) (by decide) f s (k/3)
  have alt : k = 0+3*(k/3) ∨ k = 1+3*(k/3) ∨ k = 2+3*(k/3) := by omega
  rcases alt with e|e|e
  · have h := prog 0 1 0 (by decide) (by decide)
    rw [← e, eq] at h
    unfold Nat.ModEq at h
    omega
  · have h := prog 1 17 28 (by decide) (by decide)
    rw [← e, eq] at h
    unfold Nat.ModEq at h
    omega
  · have h := prog 2 38 21 (by decide) (by decide)
    rw [← e, eq] at h
    unfold Nat.ModEq at h
    omega

#print axioms traceProgression
#print axioms thirdSeven

private lemma repair {D z v X Y p : ℕ} (unit : z^2 = D*v^2+1)
    (hk : pellPower D z v p = (X,Y)) (hp : Nat.Prime p) (ho : Odd p)
    (d : p ∣ z*(D*v^2)) : p^2 ∣ X*(D*Y^2) := by
  rcases hp.dvd_mul.mp d with a|a
  · apply dvd_mul_of_dvd_left
    obtain ⟨j,hj⟩ := ho
    have h := (oddPowerMod D z v j).1
    rw [← hj,hk] at h
    rw [sq]
    exact (h.dvd_iff (Nat.mul_dvd_mul a a)).mpr
      (dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl p) a) _)
  obtain ⟨t,ht,eq⟩ := endpointFactor unit hk
  have pt := (eq p hp a).mpr (dvd_refl p)
  rw [ht,mul_pow]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd pt 2) _) _) _

theorem doubleDescent {D z v X Y p : ℕ} (unit : z^2 = D*v^2+1)
    (hk : pellPower D z v (p*p) = (X,Y)) (hz : 1 < z) (hv : 0 < v)
    (h4 : 4 ∣ X) (hp : Nat.Prime p) (hX : Triple X) :
    z < (pellPower D z v p).1 ∧ (pellPower D z v p).1 < X ∧
      (Triple z ∨ Triple (pellPower D z v p).1) := by
  have h := (conicDescent unit hk hz h4 (hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hp.pos)) hX).2
  rw [powerCompose] at hk
  have hu := normPower unit p
  have hl := (positivePower (D := D) hz hv hp.pos).1
  have step := conicDescent hu hk hl h4 hp.one_lt hX
  have lt : z < z^p := by simpa using Nat.pow_lt_pow_right hz hp.one_lt
  refine ⟨lt.trans_le (powerGrowth D z v p),step.1,?_⟩
  by_cases d : p ∣ z*(D*v^2)
  · right
    apply step.2.mpr
    intro q hq e _
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp e
    subst q
    exact repair unit (show pellPower D z v p = (_,_) from rfl) hp (axisParity hu hk h4).1 d
  left
  apply h.mpr
  intro q hq e a
  have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp ((hq.dvd_mul.mp e).elim id id)
  subst q
  exact (d a).elim

theorem minimalIndex {D A B k X Y : ℕ} (unit : A^2 = D*B^2+1)
    (hk : pellPower D A B k = (X,Y)) (ha : 1 < A) (hb : 0 < B)
    (h4 : 4 ∣ X) (hX : Triple X) (least : ∀ z, 1 < z → z < X → ¬ Triple z) :
    Squarefree k := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  rintro p hp ⟨j,ej⟩
  have pos : 0 < j := by
    by_contra! h
    rw [ej,show j = 0 by omega,mul_zero,pellPower] at hk
    have : 1 = X := congrArg Prod.fst hk
    omega
  rw [ej,mul_comm (p*p) j,powerCompose] at hk
  obtain ⟨hz,hv⟩ := positivePower (D := D) ha hb pos
  obtain ⟨a,b,c⟩ := doubleDescent (normPower unit j) hk hz hv h4 hp hX
  exact c.elim (least _ hz (a.trans b)) (least _ (hz.trans a) b)

theorem minimalObstruction {D A B k X Y : ℕ} (unit : A^2 = D*B^2+1)
    (hk : pellPower D A B k = (X,Y)) (ha : 1 < A) (hb : 0 < B)
    (h4 : 4 ∣ X) (hX : Triple X) (least : ∀ z, 1 < z → z < X → ¬ Triple z)
    (p j : ℕ) (hp : Nat.Prime p) (ej : k = j*p) :
    let z := (pellPower D A B j).1
    p ∣ (z-1)*z*(z+1) ∧ ¬ p^2 ∣ (z-1)*z*(z+1) := by
  have pos : 0 < j := by
    obtain ⟨r,hr⟩ := (axisParity unit hk h4).1
    by_contra! h
    rw [show j = 0 by omega,zero_mul] at ej
    omega
  rw [ej,powerCompose] at hk
  have hz := (positivePower (D := D) ha hb pos).1
  have hu := normPower unit j
  obtain ⟨lt,iff⟩ := conicDescent hu hk hz h4 hp.one_lt hX
  dsimp only
  rw [conicProduct hz hu]
  by_contra bad
  apply least _ hz lt
  apply iff.mpr
  intro q hq d a
  have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp d
  subst q
  exact Classical.byContradiction (fun e => bad ⟨a,e⟩)

lemma residue {m r k : ℕ} (he : m = r^2*k) (ho : m%2 = 1) : m%8 = k%8 := by
  have h : ∀ a c : Fin 8, (a.val^2*c.val)%8%2 = 1 → (a.val^2*c.val)%8 = c.val := by decide
  have hh := h ⟨r%8, Nat.mod_lt _ (by decide)⟩ ⟨k%8, Nat.mod_lt _ (by decide)⟩
  have eq : m%8 = ((r%8)^2*(k%8))%8 := by rw [he, Nat.mul_mod, Nat.pow_mod]; simp
  rw [eq]
  apply hh
  change ((r%8)^2*(k%8))%8%2 = 1
  rw [← eq]
  omega

-- The sublattice s | W of x² - d W² = 1 is the curve with D = d*s².
lemma scalePower (d s A B k : ℕ) :
    pellPower d A (s*B) k =
      ((pellPower (d*s^2) A B k).1, s*(pellPower (d*s^2) A B k).2) := by
  induction k with
  | zero => simp [pellPower]
  | succ k ih =>
    rw [pellPower, ih, pellPower]
    apply Prod.ext <;> dsimp <;> ring

theorem crossIndex {d s a b r A B k X Y : ℕ}
    (hu : a^2 = d*b^2+1) (ha : 1 < a) (hb : 0 < b)
    (hr : pellPower d a b r = (A,s*B))
    (hk : pellPower (d*s^2) A B k = (X,Y)) (four : 4 ∣ X)
    (hX : Triple X) (least : ∀ z, 1 < z → z < X → ¬ Triple z) :
    Squarefree (r*k) := by
  have eq : pellPower d a b (r*k) = (X,s*Y) := by
    rw [powerCompose,hr]
    change pellPower d A (s*B) k = _
    rw [scalePower,hk]
  exact minimalIndex hu eq ha hb four hX least

-- A cubic point becomes fundamental on every proper sublattice containing it.
theorem primitiveCube {d s z X Y : ℕ} (hd : 1 < d) (hs : 1 < s)
    (u : z^2 = d*1^2+1) (hc : pellPower d z 1 3 = (X,s*Y)) :
    0 < Y ∧ X^2 = (d*s^2)*Y^2+1 ∧
    (∀ x y : ℕ, 0 < y → x^2 = (d*s^2)*y^2+1 → Y ≤ y) := by
  have hz : 1 < z := by nlinarith
  have h := normPower u 3
  rw [hc] at h
  have vp := (positivePower (D := d) hz (show 0 < 1 by decide) (show 0 < 3 by decide)).2
  rw [hc] at vp
  change 0 < s*Y at vp
  refine ⟨Nat.pos_of_mul_pos_left vp,?_,?_⟩
  · change X^2 = d*(s*Y)^2+1 at h
    rw [h]; ring
  intro x y hy he
  obtain ⟨m,hm,_⟩ := forcedPell d z 1 hd (by decide) u (by intro x y _; exact Nat.eq_zero_of_le_zero (by omega))
    x (s*y) (by rw [he]; ring)
  have mono : Monotone (fun i => (pellPower d z 1 i).2) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [pellPower]
    exact (Nat.le_mul_of_pos_left _ (show 0 < z by omega)).trans (Nat.le_add_left _ _)
  have bound : 3 ≤ m := by
    by_contra! small
    have eq := congrArg Prod.snd hm
    have e := congrArg Prod.snd hc
    match m with
    | 0 => simp [pellPower] at eq; omega
    | 1 => simp [pellPower] at eq; nlinarith
    | 2 =>
      simp [pellPower] at eq e
      have id : s*Y+1 = (s*y)^2 := by nlinarith
      have bad : s ∣ 1 := (Nat.dvd_add_right (dvd_mul_right s Y)).mp
        (id.symm ▸ dvd_pow (dvd_mul_right s y) (by decide : 2 ≠ 0))
      have := Nat.le_of_dvd (by decide) bad
      omega
    | m+3 => omega
  have le := mono bound
  dsimp only at le
  rw [hc,hm] at le
  exact Nat.le_of_mul_le_mul_left le (by omega : 0 < s)

-- The third coordinate records the lattice spacing. No root on the old
-- curve is assumed. At degree three the test is just z = 0, ±1 modulo 9.
theorem crossCube {d s z : ℕ} (hd : 1 < d) (hs : 1 < s)
    (u : z^2 = d+1) (div : s ∣ 4*d+3) (four : 4 ∣ z) :
    ∃ X Y : ℕ, X = z*(4*d+1) ∧ s*Y = 4*d+3 ∧ 4 ∣ X ∧
      0 < Y ∧ X^2 = (d*s^2)*Y^2+1 ∧
      (∀ x y : ℕ, 0 < y → x^2 = (d*s^2)*y^2+1 → Y ≤ y) ∧
      z < X ∧ (Triple X → (Triple z ↔ 9 ∣ z*d)) := by
  obtain ⟨Y,hy⟩ := div
  have hz : 1 < z := by nlinarith
  have unit : z^2 = d*1^2+1 := by simpa using u
  have eq : pellPower d z 1 3 = (z*(4*d+1),s*Y) := by
    rw [← hy]
    simp only [pellPower]
    apply Prod.ext <;> dsimp <;> nlinarith [congrArg (fun n => z*n) u]
  obtain ⟨pos,norm,least⟩ := primitiveCube hd hs unit eq
  have hx := dvd_mul_of_dvd_left four (4*d+1)
  refine ⟨_,Y,rfl,hy.symm,hx,pos,norm,least,by nlinarith,?_⟩
  intro h
  rw [(conicDescent unit eq hz hx (by decide) h).2]
  simp only [one_pow,mul_one]
  have a : 3 ∣ z*d := by
    have e : z*d+z = z^3 := by nlinarith [congrArg (fun n => z*n) u]
    have m : z^3 % 3 = z % 3 := by
      rw [Nat.pow_mod]
      rcases (show z%3 = 0 ∨ z%3 = 1 ∨ z%3 = 2 by omega) with r|r|r <;> rw [r]
    omega
  constructor
  · exact fun g => g 3 Nat.prime_three (dvd_refl _) a
  intro good p hp dp _
  have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp dp
  subst p
  exact good

theorem crossFamily (t : ℕ) :
    let z := 900*t+288
    let d := z^2-1
    ∃ X Y : ℕ, X = z*(4*d+1) ∧ 25 ∣ 4*d+3 ∧ 4 ∣ X ∧
      0 < Y ∧ X^2 = (d*5^2)*Y^2+1 ∧
      (∀ x y : ℕ, 0 < y → x^2 = (d*5^2)*y^2+1 → Y ≤ y) ∧
      z < X ∧ (Triple X → Triple z) := by
  intro z d
  have hz : 288 ≤ z := by unfold z; omega
  have u : z^2 = d+1 := by
    unfold d
    have : 1 ≤ z^2 := by nlinarith
    omega
  have div : 25 ∣ 4*d+3 := by
    have e : 4*d+3+1 = 4*z^2 := by omega
    unfold z at e
    ring_nf at e
    omega
  obtain ⟨X,Y,hx,_,four,pos,norm,least,lt,step⟩ :=
    crossCube (d := d) (s := 5) (by nlinarith) (by decide) u
      (dvd_trans (by decide : 5 ∣ 25) div) (by unfold z; omega)
  exact ⟨X,Y,hx,div,four,pos,norm,least,lt,fun h =>
    (step h).mpr (dvd_mul_of_dvd_left (by unfold z; omega) d)⟩

theorem indexCoprime {d a b m X W : ℕ}
    (hu : a^2 = d*b^2+1) (ha : 1 < a) (hb : 0 < b)
    (hk : pellPower d a b m = (X,W)) (four : 4 ∣ X)
    (hX : Triple X) (least : ∀ z, 1 < z → z < X → ¬ Triple z) :
    Nat.Coprime m b := by
  apply Nat.coprime_of_dvd
  rintro p hp ⟨j,ej⟩ pb
  rw [mul_comm] at ej
  have bad := minimalObstruction hu hk ha hb four hX least p j hp ej
  have pos : 0 < j := by
    obtain ⟨i,hi⟩ := (axisParity hu hk four).1
    by_contra! h
    rw [show j = 0 by omega,zero_mul] at ej
    omega
  have hz := (positivePower (D := d) ha hb pos).1
  obtain ⟨t,ht,_⟩ := endpointFactor hu (show pellPower d a b j = (_,_) from rfl)
  apply bad.2
  rw [conicProduct hz (normPower hu j),ht]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left pb t) 2) d) _

-- Every prime of the squarefree coefficient belongs to exactly one of b and m.
theorem splitPrimes {d a b m X W : ℕ} (sf : Squarefree d)
    (hu : a^2 = d*b^2+1) (hk : pellPower d a b m = (X,W))
    (hx : 1 < X) (four : 4 ∣ X) (hX : Triple X) (co : Nat.Coprime m b)
    (p : ℕ) (hp : Nat.Prime p) (pd : p ∣ d) : p ∣ m ↔ ¬ p ∣ b := by
  constructor
  · intro pm pb
    exact hp.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd pm pb)
  intro nb
  obtain ⟨t,ht,e⟩ := endpointFactor hu hk
  apply (e p hp (dvd_mul_of_dvd_left pd _)).mp
  have he := normPower hu m
  rw [hk] at he
  change X^2 = d*W^2+1 at he
  have nx : ¬ p ∣ X := by
    intro px
    have h : p ∣ X^2 := dvd_pow px (by decide)
    rw [he] at h
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left pd _)).mp h)
  have big := (productTriple hx four).mpr hX
  rw [conicProduct hx he] at big
  have sq := big p (Nat.mem_primeFactors.mpr
    ⟨hp,dvd_mul_of_dvd_right (dvd_mul_of_dvd_left pd _) _,(Nat.mul_pos (by omega) (by nlinarith)).ne'⟩)
  have w := ((hp.coprime_iff_not_dvd.mpr nx).pow_left 2).dvd_of_dvd_mul_left sq
  suffices p ∣ W by rw [ht] at this; exact (hp.dvd_mul.mp this).resolve_left nb
  by_contra nw
  have bad := ((hp.coprime_iff_not_dvd.mpr nw).pow_left 2).pow_right 2 |>.dvd_of_dvd_mul_right w
  rw [pow_two] at bad
  exact Nat.squarefree_iff_prime_squarefree.mp sf p hp bad

theorem normalizeAxis {D A B k X Y : ℕ}
    (hd : D%8 = 7) (hB : 0 < B) (unit : A^2 = D*B^2+1)
    (hk : pellPower D A B k = (X,Y)) (four : 4 ∣ X)
    (hX : Triple X) (least : ∀ z, 1 < z → z < X → ¬ Triple z) :
    ∃ d s a b r : ℕ, D = d*s^2 ∧ Squarefree d ∧ d%8 = 7 ∧ 0 < s ∧
      1 < a ∧ 0 < b ∧ a^2 = d*b^2+1 ∧
      (∀ x y : ℕ, 0 < y → x^2 = d*y^2+1 → b ≤ y) ∧
      pellPower d a b r = (A,s*B) ∧ pellPower d a b (r*k) = (X,s*Y) ∧
      Odd (r*k) ∧ Squarefree (r*k) ∧ Nat.Coprime (r*k) b ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ d → (p ∣ r*k ↔ ¬ p ∣ b)) ∧
      ∀ p j : ℕ, Nat.Prime p → r*k = j*p →
        let z := (pellPower d a b j).1
        p ∣ (z-1)*z*(z+1) ∧ ¬ p^2 ∣ (z-1)*z*(z+1) := by
  classical
  obtain ⟨s,d,e,sf⟩ := exists_sq_mul_squarefree D
  have res := (residue e.symm (by omega)).symm.trans hd
  have hs : 0 < s := by
    by_contra! h
    rw [show s = 0 by omega] at e
    simp at e
    omega
  have eq : D = d*s^2 := by rw [mul_comm]; exact e.symm
  clear e
  subst D
  have he : A^2 = d*(s*B)^2+1 := by rw [unit]; ring
  have ex : ∃ y : ℕ, 0 < y ∧ ∃ x : ℕ, x^2 = d*y^2+1 :=
    ⟨s*B,Nat.mul_pos hs hB,A,he⟩
  let b := Nat.find ex
  obtain ⟨hb,a,hu⟩ := Nat.find_spec ex
  have ha : 1 < a := by nlinarith [Nat.mul_pos (show 0 < d by omega) (pow_pos hb 2)]
  have minB : ∀ x y : ℕ, 0 < y → x^2 = d*y^2+1 → b ≤ y :=
    fun x y pos h => Nat.find_min' ex ⟨pos,x,h⟩
  have small : ∀ x : Fin a, ∀ y : Fin b, x.val^2 = d*y.val^2+1 → y.val = 0 := by
    intro x y h
    by_contra hy
    exact (Nat.not_le_of_gt y.isLt) (minB _ _ (Nat.pos_of_ne_zero hy) h)
  obtain ⟨r,hr,_⟩ := forcedPell d a b (by omega) hb hu small A _ he
  have h : pellPower d a b (r*k) = (X,s*Y) := by
    rw [powerCompose,hr]
    change pellPower d A (s*B) k = _
    rw [scalePower,hk]
  have co := indexCoprime hu ha hb h four hX least
  have pos : 0 < r*k := by obtain ⟨i,hi⟩ := (axisParity hu h four).1; omega
  have hx := (positivePower (D := d) ha hb pos).1
  rw [h] at hx
  exact ⟨d,s,a,b,r,rfl,sf,res,hs,ha,hb,hu,minB,hr,h,(axisParity hu h four).1,
    crossIndex hu ha hb hr hk four hX least,co,splitPrimes sf hu h hx four hX co,
    minimalObstruction hu h ha hb four hX least⟩

/-! ## 004. Local obstructions and bounded-height lifting for powerful triples -/

def DropTest (z t : ℕ) : Prop :=
  (∀ p : ℕ, Nat.Prime p → p ∣ t+1 → p ∣ z → p^2 ∣ z) ∧
  (∀ p : ℕ, Nat.Prime p → p ∣ 2*t-1 → p ∣ z-1 → p^2 ∣ z-1) ∧
  (∀ p : ℕ, Nat.Prime p → p ∣ 2*t-1 → p ∣ z+1 → p^2 ∣ z+1)

-- The two endpoints exchange places. The parameter t controls which
-- primes can hide a missing square downstairs.
theorem reflectedDescent {X z t : ℕ} (hz : 4 ≤ z) (ht : 0 < t)
    (eq : X+z = t*z*(z^2-1)) (big : Triple X) :
    z < X ∧ (Triple z ↔ DropTest z t) := by
  unfold DropTest
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hz
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ht
  unfold Triple at *
  simp only [show 4+n-1 = 3+n by omega, show 2*(1+r)-1 = 1+2*r by omega] at *
  let z := 4+n
  let t := 1+r
  have e : X+z+t*z = t*z*z^2 := by
    rw [eq]
    change t*z*(z^2-1)+t*z = _
    nlinarith [congrArg (fun k => t*z*k) (Nat.sub_add_cancel (show 1 ≤ z^2 by unfold z; nlinarith))]
  let a := t*(n+6)
  let b := t*(n+2)
  let u := 1+2*r
  let q := t*(n^2+8*n+14)+r
  have lm : X+1 = (3+n)*((3+n)*a+u) := by
    unfold z t at e
    unfold a u t
    nlinarith only [e]
  have lp : X = (4+n+1)*((4+n+1)*b+u)+1 := by
    unfold z t at e
    unfold b u t
    nlinarith only [e]
  have mid : X = (4+n)*q := by
    unfold z t at e
    unfold q t
    nlinarith only [e]
  have mq : q+(1+r+1) = t*(4+n)^2 := by unfold q t; ring
  have qp : 1 < q := by unfold q t; nlinarith
  have lt : 4+n < X := by rw [mid]; nlinarith
  refine ⟨lt,?_⟩
  constructor
  · rintro ⟨l,c,h⟩
    exact ⟨fun p hp _ d => c p (Nat.mem_primeFactors.mpr ⟨hp,d,by omega⟩),
      fun p hp _ d => l p (Nat.mem_primeFactors.mpr ⟨hp,d,by omega⟩),
      fun p hp _ d => h p (Nat.mem_primeFactors.mpr ⟨hp,d,by omega⟩)⟩
  rintro ⟨g,h,i⟩
  obtain ⟨L,C,R⟩ := big
  rw [lm] at R
  rw [lp,Nat.add_sub_cancel] at L
  rw [mid] at C
  have up : 0 < u := by unfold u; omega
  refine ⟨pullPower (by omega) (by omega) R ?_ h, pullPower (by omega) (by omega) C ?_ g,
    pullPower (by omega) (by omega) L ?_ i⟩
  · exact fun p _ d f => (Nat.dvd_add_right (dvd_mul_of_dvd_left d a)).mp f
  · intro p _ d f
    apply (Nat.dvd_add_right f).mp
    rw [mq]
    exact dvd_mul_of_dvd_right (dvd_pow d (by decide)) _
  · exact fun p _ d f => (Nat.dvd_add_right (dvd_mul_of_dvd_left d b)).mp f

-- Reduce the root to an even representative of ±u, then descend on the divisor.
private lemma noThreeDivisor (n : ℕ) (hn : n%4 = 3) (u : ℕ) : ¬ n ∣ u^2+1 := by
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    intro d
    let r := u%n
    have hr : r < n := Nat.mod_lt _ (by omega)
    have dr : n ∣ r^2+1 :=
      (((Nat.mod_modEq u n).pow 2 |>.add_right 1).dvd_iff (dvd_refl n)).mpr d
    obtain ⟨s,hs,even,ds⟩ : ∃ s : ℕ, s < n ∧ 2 ∣ s ∧ n ∣ s^2+1 := by
      by_cases h : 2 ∣ r
      · exact ⟨r,hr,h,dr⟩
      refine ⟨n-r,by omega,by omega,?_⟩
      have e : (n-r)^2+1 = n*n+(r^2+1)-n*(2*r) := by
        have : (n-r)^2+1+n*(2*r) = n*n+(r^2+1) := by
          nlinarith [congrArg (fun x : ℕ => x^2) (Nat.sub_add_cancel hr.le),
            congrArg (fun x : ℕ => x*r) (Nat.sub_add_cancel hr.le)]
        omega
      rw [e]
      exact Nat.dvd_sub (dvd_add (dvd_mul_right _ _) dr) (dvd_mul_right _ _)
    obtain ⟨q,hq⟩ := ds
    have lt : q < n := by
      by_contra! h
      by_cases hs0 : s = 0
      · subst s; have := Nat.mul_le_mul_left n h; nlinarith [show 3 ≤ n by omega]
      nlinarith [show 0 < s by omega,Nat.mul_le_mul_left n h, Nat.pow_le_pow_left (show s+1 ≤ n by omega) 2]
    have mod : q%4 = 3 := by
      obtain ⟨a,ha⟩ := even
      have eq : s^2+1 = 4*a^2+1 := by rw [ha]; ring
      have hm := congrArg (fun x : ℕ => x%4) hq
      rw [eq,Nat.mul_mod n q,hn] at hm
      omega
    exact ih q lt mod s ⟨n,by rw [hq,mul_comm]⟩

-- A square input has no reflected root divisible by four.
theorem squareBarrier {u z t : ℕ} (hz : 4 ≤ z) (four : 4 ∣ z) :
    u^2+z ≠ t*z*(z^2-1) := by
  intro e
  have d : z-1 ∣ u^2+1 := by
    have h : z^2-1 = (z-1)*(z+1) := by
      have : z^2 = (z-1)*(z+1)+1 := by
        nlinarith [Nat.sub_add_cancel (show 1 ≤ z by omega)]
      omega
    have f : z-1 ∣ u^2+z := by
      rw [e,h]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rw [show u^2+1 = u^2+z-(z-1) by omega]
    exact Nat.dvd_sub f (dvd_refl _)
  exact noThreeDivisor (z-1) (by omega) u d

def PassesAt (x p : ℕ) : Prop :=
  (p ∣ x-1 → p^2 ∣ x-1) ∧ (p ∣ x → p^2 ∣ x) ∧ (p ∣ x+1 → p^2 ∣ x+1)

private lemma passMultiple {p x : ℕ} (hp : Nat.Prime p) (hx : 1 ≤ x) (d : p^2 ∣ x) :
    PassesAt x p := by
  have w : p ∣ x := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans d
  refine ⟨fun a => ?_,fun _ => d,fun a => (hp.not_dvd_one ((Nat.dvd_add_right w).mp a)).elim⟩
  exact (hp.not_dvd_one (by simpa [show x-(x-1) = 1 by omega] using Nat.dvd_sub w a)).elim


private lemma factorsDrop {z : ℕ} (hz : 4 ≤ z) :
    z ∣ z*(z^2-1) ∧ z-1 ∣ z*(z^2-1) ∧ z+1 ∣ z*(z^2-1) := by
  have e : z^2 = (z-1)*(z+1)+1 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ z by omega)]
  rw [e,Nat.add_sub_cancel]
  exact ⟨dvd_mul_right _ _,dvd_mul_of_dvd_right (dvd_mul_right _ _) _,
    dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩

theorem modularShadow {X : ℕ} (four : 4 ∣ X) (M H : ℕ) (hm : 0 < M) :
    ∃ z t : ℕ, H < z ∧ 4 ≤ z ∧ 4 ∣ z ∧ 0 < t ∧
      X+z ≡ t*z*(z^2-1) [MOD M] ∧ DropTest z t := by
  let z := M*(4*(X+H+1))-X
  have e : X+z = M*(4*(X+H+1)) := by
    unfold z
    have := Nat.le_mul_of_pos_left (4*(X+H+1)) hm
    omega
  have l := Nat.le_mul_of_pos_left (4*(X+H+1)) hm
  have hz : 4 ≤ z := by omega
  have f : 4 ∣ z := (Nat.dvd_add_right four).mp (by
    rw [e]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  let t := M*(z*(z^2-1))
  have ht : 0 < t := Nat.mul_pos hm (Nat.mul_pos (by omega) (by
    have : 2 ≤ z^2 := by nlinarith
    omega))
  refine ⟨z,t,by omega,hz,f,ht,?_,?_⟩
  · have d : M ∣ t*z*(z^2-1) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    exact (Nat.modEq_zero_iff_dvd.mpr ⟨_,e⟩).trans (Nat.modEq_zero_iff_dvd.mpr d).symm
  obtain ⟨a,b,c⟩ := factorsDrop hz
  have no {p : ℕ} (hp : Nat.Prime p) (d : p ∣ 2*t-1) (u : p ∣ z*(z^2-1)) : False := by
    have v : p ∣ 2*t := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right u M) _
    exact hp.not_dvd_one (by simpa [show 2*t-(2*t-1) = 1 by omega] using Nat.dvd_sub v d)
  exact ⟨fun _ hp d u => (hp.not_dvd_one ((Nat.dvd_add_right
      (dvd_mul_of_dvd_right (u.trans a) M)).mp d)).elim,
    fun _ hp d u => (no hp d (u.trans b)).elim,fun _ hp d u => (no hp d (u.trans c)).elim⟩
-- All prime tests up to B can hold while no reflected root is divisible by four.
theorem finiteBlindSpot (B : ℕ) :
    ∃ X : ℕ, B < X ∧ 4 ∣ X ∧ (∀ p : ℕ, Nat.Prime p → p ≤ B → PassesAt X p) ∧
      (∀ M H : ℕ, 0 < M → ∃ z t : ℕ, H < z ∧ 4 ≤ z ∧ 4 ∣ z ∧ 0 < t ∧
        X+z ≡ t*z*(z^2-1) [MOD M] ∧ DropTest z t) ∧
      ∀ z t : ℕ, 4 ≤ z → 4 ∣ z → X+z ≠ t*z*(z^2-1) := by
  let u := 2*((B+1)*B.factorial)
  have hu : B < u := by
    have := Nat.le_mul_of_pos_right (B+1) (Nat.factorial_pos B)
    unfold u; omega
  have hx : B < u^2 := by nlinarith
  have four : 4 ∣ u^2 := pow_dvd_pow_of_dvd (dvd_mul_right 2 _) 2
  refine ⟨u^2,hx,four,?_,modularShadow four,fun _ _ hz f => squareBarrier hz f⟩
  intro p hp le
  exact passMultiple hp (by omega) (pow_dvd_pow_of_dvd
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos le) _) _) 2)

-- A single finite modulus controls all roots up to H, without bounding t.
theorem boundedLift {X z t M : ℕ} (hz : 4 ≤ z) (ht : 0 < t)
    (size : (z*(z^2-1))^2 ∣ M)
    (e : X+z ≡ t*z*(z^2-1) [MOD M]) (test : DropTest z t) :
    ∃ q : ℕ, 0 < q ∧ X+z = q*z*(z^2-1) ∧ DropTest z q := by
  let F := z*(z^2-1)
  have pos : 0 < F := Nat.mul_pos (by omega) (by
    have : 2 ≤ z^2 := by nlinarith
    omega)
  rw [mul_assoc t, mul_comm t] at e
  have ee : X+z ≡ F*t [MOD F*F] := e.of_dvd (by rw [← sq]; exact size)
  obtain ⟨q,hq⟩ := (ee.dvd_iff (dvd_mul_right F F)).mpr (dvd_mul_right F t)
  have qp : 0 < q := by by_contra! h; rw [show q = 0 by omega,mul_zero] at hq; omega
  rw [hq] at ee
  have eq := Nat.ModEq.mul_left_cancel' pos.ne' ee
  have eq2 : 2*q-1 ≡ 2*t-1 [MOD F] :=
    Nat.ModEq.sub (by omega) (by omega) (eq.mul_left 2) (Nat.ModEq.refl _)
  obtain ⟨a,b,c⟩ := factorsDrop hz
  refine ⟨q,qp,by rw [hq,mul_assoc q,mul_comm q],?_,?_,?_⟩
  · exact fun p hp d u => test.1 p hp (((eq.add_right 1).dvd_iff (u.trans a)).mp d) u
  · exact fun p hp d u => test.2.1 p hp ((eq2.dvd_iff (u.trans b)).mp d) u
  · exact fun p hp d u => test.2.2 p hp ((eq2.dvd_iff (u.trans c)).mp d) u

theorem heightBridge {X H : ℕ} (big : Triple X) :
    (∃ z t : ℕ, 4 ≤ z ∧ z ≤ H ∧ 0 < t ∧ X+z = t*z*(z^2-1) ∧ z < X ∧ Triple z) ↔
    (∃ z t : ℕ, 4 ≤ z ∧ z ≤ H ∧ 0 < t ∧
      X+z ≡ t*z*(z^2-1) [MOD (H+1).factorial^2] ∧ DropTest z t) := by
  constructor
  · rintro ⟨z,t,hz,le,ht,e,_,h⟩
    exact ⟨z,t,hz,le,ht,by rw [e],(reflectedDescent hz ht e big).2.mp h⟩
  rintro ⟨z,t,hz,le,ht,e,test⟩
  have sz : (z*(z^2-1))^2 ∣ (H+1).factorial^2 := by
    have f : z^2 = (z-1)*(z+1)+1 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ z by omega)]
    apply pow_dvd_pow_of_dvd
    apply dvd_trans _ (Nat.factorial_dvd_factorial (show z+1 ≤ H+1 by omega))
    refine ⟨(z-2).factorial,?_⟩
    have fac (a : ℕ) (ha : 1 ≤ a) : a.factorial = a*(a-1).factorial := by
      simpa [Nat.sub_add_cancel ha] using Nat.factorial_succ (a-1)
    rw [f,Nat.add_sub_cancel,Nat.factorial_succ,fac z (by omega),fac (z-1) (by omega),
      show z-1-1 = z-2 by omega]
    ring
  obtain ⟨q,hq,eq,good⟩ := boundedLift hz ht sz e test
  obtain ⟨lt,iff⟩ := reflectedDescent hz hq eq big
  exact ⟨z,q,hz,le,hq,eq,lt,iff.mpr good⟩

-- Keep the endpoints in order. A square target already has a powerful center.
theorem squareTarget {X z t u : ℕ} (h : Triple X) (hz : 4 ≤ z) (hu : z = u^2)
    (ht : 0 < t) (eq : X = z+t*(z^2-1)) :
    z < X ∧ (Triple z ↔
      (∀ p : ℕ, Nat.Prime p → p ∣ 2*t+1 → p ∣ z-1 → p^2 ∣ z-1) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ 2*t-1 → p ∣ z+1 → p^2 ∣ z+1)) := by
  have f : z^2 = (z-1)*(z+1)+1 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ z by omega)]
  rw [f,Nat.add_sub_cancel] at eq
  have pos : 0 < t*((z-1)*(z+1)) := Nat.mul_pos ht (Nat.mul_pos (by omega) (by omega))
  have l : X-1 = (z-1)*(t*(z+1)+1) := by
    have e : X = (z-1)*(t*(z+1)+1)+1 := by
      rw [eq]; nlinarith only [Nat.sub_add_cancel (show 1 ≤ z by omega)]
    omega
  have r : X+1 = (z+1)*(t*(z-1)+1) := by rw [eq]; ring
  refine ⟨by omega,?_⟩
  constructor
  · rintro ⟨a,_,b⟩
    exact ⟨fun p hp _ d => a p (Nat.mem_primeFactors.mpr ⟨hp,d,by omega⟩),
      fun p hp _ d => b p (Nat.mem_primeFactors.mpr ⟨hp,d,by omega⟩)⟩
  rintro ⟨a,b⟩
  obtain ⟨L,_,R⟩ := h
  rw [l] at L
  rw [r] at R
  refine ⟨pullPower (by omega) (by omega) L ?_ a,?_,pullPower (by omega) (by omega) R ?_ b⟩
  · intro p _ d v
    have e : t*(z+1)+1 = t*(z-1)+(2*t+1) := by
      rw [show z+1 = z-1+2 by omega]; ring
    rw [e] at v
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right d t)).mp v
  · intro p hp
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    rw [hu] at d ⊢
    exact pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow d) 2
  · intro p _ d v
    have e : t*(z+1) = (t*(z-1)+1)+(2*t-1) := by
      rw [show z+1 = z-1+2 by omega,mul_add]; omega
    apply (Nat.dvd_add_right v).mp
    rw [← e]
    exact dvd_mul_of_dvd_right d _

-- Square inputs admit a different test with the endpoints kept in order.
theorem squareBypass {X z u : ℕ} (hz : 4 ≤ z) (hu : z = u^2)
    (eq : X = z*(2*z^2-1)^2) :
    X = (u*(2*z^2-1))^2 ∧ (Triple X → z < X ∧ (Triple z ↔ (3 ∣ z-1 → 9 ∣ z-1))) := by
  refine ⟨by rw [eq,mul_pow,← hu],?_⟩
  intro h
  have e : X = z+4*z^3*(z^2-1) := by
    have k : 1 ≤ z^2 := by nlinarith
    have a := Nat.sub_add_cancel k
    have b := Nat.sub_add_cancel (show 1 ≤ 2*z^2 by omega)
    rw [eq]
    calc
      _ = z*((2*z^2-1)+1)^2 - z*(2*(2*z^2-1)+1) := by
        have f : z*((2*z^2-1)+1)^2 = z*(2*z^2-1)^2+z*(2*(2*z^2-1)+1) := by ring
        omega
      _ = _ := by
        rw [b]
        have f : z*(2*z^2)^2 = z+4*z^3*(z^2-1)+z*(2*(2*z^2-1)+1) := by
          nlinarith only [congrArg (fun w => 4*z^3*w) a,congrArg (fun w => 2*z*w) b]
        omega
  have hp : 0 < 4*z^3 := Nat.mul_pos (by decide) (pow_pos (by omega) _)
  obtain ⟨lt,iff⟩ := squareTarget h hz hu hp e
  refine ⟨lt,?_⟩
  constructor
  · exact fun good d => good.1 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d,by omega⟩)
  intro ok
  apply iff.mpr
  constructor
  · intro p pr d a
    have w : p ∣ 9 := by
      have id : 2*(4*z^3)+1 = 8*(z-1)*(z^2+z+1)+9 := by
        have f := Nat.sub_add_cancel (show 1 ≤ z by omega)
        nlinarith only [congrArg (fun i => 8*i*(z^2+z+1)) f]
      rw [id] at d
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right a _) _)).mp d
    have pe := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp
      (pr.dvd_of_dvd_pow (show p ∣ 3^2 from w))
    subst p
    exact ok a
  intro p pr d a
  have w : p ∣ 9 := by
    have id : 2*(4*z^3)-1+9 = 8*(z+1)*(z^2-z+1) := by
      have f := Nat.sub_add_cancel (show z ≤ z^2 by nlinarith)
      have g : 2*(4*z^3)+8 = 8*(z+1)*(z^2-z+1) := by
        nlinarith only [congrArg (fun i => 8*(z+1)*i) f]
      omega
    apply (Nat.dvd_add_right d).mp
    rw [id]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right a _) _
  have pe := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp
    (pr.dvd_of_dvd_pow (show p ∣ 3^2 from w))
  subst p
  rw [hu] at a
  have m : u^2%3 = 0 ∨ u^2%3 = 1 := by
    rw [Nat.pow_mod]
    rcases (show u%3 = 0 ∨ u%3 = 1 ∨ u%3 = 2 by omega) with v|v|v <;> simp [v]
  omega

/-! ## 005. Bounded lattice projections and obstructions for powerful triples -/

private theorem pellOrbit (D A B M : ℕ) (S : List (ℕ × ℕ))
    (hd : 1 < D) (hb : 0 < B) (unit : A^2 = D*B^2+1)
    (small : ∀ x : Fin A, ∀ y : Fin B, x.val^2 = D*y.val^2+1 → y.val = 0)
    (base : (1 % M,0 % M) ∈ S)
    (step : ∀ p ∈ S, ((A*p.1+D*B*p.2) % M,(B*p.1+A*p.2) % M) ∈ S)
    (x y : ℕ) (he : x^2 = D*y^2+1) : (x % M,y % M) ∈ S := by
  apply pellInduction D A B (fun u v => (u % M, v % M) ∈ S) hd hb unit small base _ x y he
  intro u v huv
  have hh := step _ huv
  change ((A*(u%M)+D*B*(v%M))%M,(B*(u%M)+A*(v%M))%M) ∈ S at hh
  simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using hh

def rad (n : ℕ) := n.primeFactors.prod id
lemma rad_sq_dvd {n : ℕ} (h : Powerful n) : rad n ^ 2 ∣ n := by
  unfold rad
  rw [← Finset.prod_pow]
  suffices ∀ s : Finset ℕ, s ⊆ n.primeFactors → (∏ p ∈ s, id p ^ 2) ∣ n from
    this _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro hs
    rw [Finset.prod_insert ha]
    have hx := hs (Finset.mem_insert_self a s)
    have ht : s ⊆ n.primeFactors := fun _ hp => hs (Finset.mem_insert_of_mem hp)
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (h a hx) (ih ht)
    refine Nat.coprime_prod_right_iff.mpr fun p hp => Nat.Coprime.pow 2 2 ?_
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hx)
      (Nat.prime_of_mem_primeFactors (ht hp))).mpr (fun e => ha (e ▸ hp))

theorem squareCube {n : ℕ} (hn : 0 < n) (h : Powerful n) :
    ∃ d u : ℕ, 0 < d ∧ 0 < u ∧ n = u^2*d^3 := by
  obtain ⟨a, ha⟩ := rad_sq_dvd h
  obtain ⟨b,d,hb,hs⟩ := exists_sq_mul_squarefree a
  have hd : d ∣ n := by rw [ha, ← hb]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hr : d ∣ rad n := by
    have hm := Nat.primeFactors_mono hd hn.ne'
    have hh := Finset.prod_dvd_prod_of_subset _ _ id hm
    simpa [rad, id, Nat.prod_primeFactors_of_squarefree hs] using hh
  obtain ⟨t,ht⟩ := hr
  have eq : n = (t*b)^2*d^3 := by rw [ha, ht, ← hb]; ring
  exact ⟨d,t*b,Nat.pos_of_ne_zero hs.ne_zero, Nat.pos_of_ne_zero (by
    intro h0; rw [h0] at eq; simp at eq; omega),eq⟩

private lemma cancelSquare {a b x : ℕ} (ha : 0 < a) (e : a^2*b = x^2) :
    ∃ r : ℕ, b = r^2 := by
  obtain ⟨r,hr⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show a^2 ∣ x^2 from ⟨b,e.symm⟩)
  rw [hr,mul_pow] at e
  exact ⟨r,Nat.eq_of_mul_eq_mul_left (pow_pos ha 2) e⟩
-- A shared cube coefficient would make the product a square.
def DifferentClass (x y : ℕ) : Prop := ¬ ∃ r : ℕ, x*y = r^2

-- A smaller point over a fundamental solution has to change square class.
theorem fundamentalGap {d Y X z s q : ℕ} (hd : d%8 = 7)
    (unit : X^2 = d*Y^2+1)
    (first : ∀ x y : ℕ, 0 < y → x^2 = d*y^2+1 → Y ≤ y)
    (hz : 1 < z) (lt : z < X) (four : 4 ∣ z) (eq : z^2 = d*s^2*q+1) :
    q%8 = 1 ∧ (¬ ∃ r : ℕ, q = r^2) ∧ 17 ≤ q := by
  have ns : ¬ ∃ r : ℕ, q = r^2 := by
    rintro ⟨r,rfl⟩
    have e : z^2 = d*(s*r)^2+1 := by rw [eq]; ring
    have pos : 0 < s*r := by
      by_contra! h
      rw [show s*r = 0 by omega] at e
      nlinarith
    have le := first _ _ pos e
    have h := Nat.mul_le_mul_left d (Nat.pow_le_pow_left le 2)
    have := Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0)
    omega
  have eight : 8 ∣ z^2 := dvd_trans (by decide : 8 ∣ 4^2) (pow_dvd_pow_of_dvd four 2)
  have m : (d*s^2*q)%8 = 7 := by omega
  have r := residue (m := d*s^2*q) (r := s) (k := d*q) (by ring) (by omega)
  rw [Nat.mul_mod d q,hd] at r
  have one : q%8 = 1 := by omega
  refine ⟨one,ns,?_⟩
  by_contra! h
  rcases (show q = 1 ∨ q = 9 by omega) with a|a
  · exact ns ⟨1,by omega⟩
  · exact ns ⟨3,by omega⟩

-- A prime missing its square must occur once in the quotient and miss the grid.
private lemma gridProduct {A k : ℕ} (ha : 0 < A) (hk : 0 < k) (good : Powerful A) :
    Powerful (A*k) ↔ ∀ p : ℕ, Nat.Prime p → ¬ p ∣ A → p ∣ k → p^2 ∣ k := by
  constructor
  · intro h p pr miss dv
    exact ((pr.coprime_iff_not_dvd.mpr miss).pow_left 2).dvd_of_dvd_mul_left
      (h p (Nat.mem_primeFactors.mpr ⟨pr,dvd_mul_of_dvd_right dv A,(Nat.mul_pos ha hk).ne'⟩))
  intro h p hp
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
  by_cases a : p ∣ A
  · exact dvd_mul_of_dvd_left (good p (Nat.mem_primeFactors.mpr ⟨pr,a,ha.ne'⟩)) _
  exact dvd_mul_of_dvd_right (h p pr a ((pr.dvd_mul.mp d).resolve_left a)) _

theorem gridTest {z D B q k : ℕ} (hz : 1 < z) (four : 4 ∣ z)
    (hd : Powerful D) (hb : Powerful B)
    (ends : z^2 = D*q+1) (mid : z = B*k) :
    Triple z ↔ ∀ p : ℕ, Nat.Prime p → ¬ p ∣ B*D → p ∣ k*q → p^2 ∣ k*q := by
  have ep : 0 < D*q := by nlinarith
  have mp : 0 < B*k := by omega
  have e : (z-1)*(z+1) = D*q := by nlinarith [Nat.sub_add_cancel (show 1 ≤ z by omega)]
  have a : 0 < B := Nat.pos_of_mul_pos_right mp
  have b : 0 < D := Nat.pos_of_mul_pos_right ep
  have g : Powerful (B*D) := (gridProduct a b hb).mpr
    (fun p pr _ d => hd p (Nat.mem_primeFactors.mpr ⟨pr,d,b.ne'⟩))
  have f : (z-1)*z*(z+1) = B*D*(k*q) := by
    rw [show (z-1)*z*(z+1) = z*((z-1)*(z+1)) by ring,e,mid]; ring
  have r := productTriple hz four
  rw [f] at r
  exact r.symm.trans (gridProduct (Nat.mul_pos a b)
    (Nat.mul_pos (Nat.pos_of_mul_pos_left mp) (Nat.pos_of_mul_pos_left ep)) g)
private lemma gridSquare {d N : ℕ} (sf : Squarefree d) (hp : 0 < N)
    (h : Powerful N) (dv : d ∣ N) : d^2 ∣ N := by
  have hm := Nat.primeFactors_mono dv hp.ne'
  have hh := Finset.prod_dvd_prod_of_subset _ _ id hm
  have dr : d ∣ rad N := by simpa [rad,id,Nat.prod_primeFactors_of_squarefree sf] using hh
  exact (pow_dvd_pow_of_dvd dr 2).trans (rad_sq_dvd h)

lemma endPower {z : ℕ} (hz : 1 < z) (big : Triple z) : Powerful (z^2-1) := by
  have e : z^2 = (z-1)*(z+1)+1 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ z by omega)]
  rw [e,Nat.add_sub_cancel]
  exact (gridProduct (by omega) (by omega) big.1).mpr
    (fun p hp _ d => big.2.2 p (Nat.mem_primeFactors.mpr ⟨hp,d,by omega⟩))

-- The entire first period, even allowing independent signs at primes of d.
theorem firstCellGap {d z : ℕ} (sf : Squarefree d) (hd : d%8 = 7)
    (hz : 1 < z) (four : 4 ∣ z) (big : Triple z) (dv : d ∣ z^2-1) :
    d^2 ∣ z^2-1 ∧ 23*d^2+1 ≤ z^2 ∧ 4*d < z := by
  have pos : 0 < z^2-1 := by
    have : 1 < z^2 := by nlinarith
    omega
  have sq := gridSquare sf pos (endPower hz big) dv
  refine ⟨sq,?_⟩
  obtain ⟨q,eq⟩ := sq
  have e : z^2 = q*d^2+1 := by rw [mul_comm]; omega
  have eight : 8 ∣ z^2 := dvd_trans (by decide : 8 ∣ 4^2) (pow_dvd_pow_of_dvd four 2)
  have m : q%8 = 7 := by
    have := residue eq (by omega)
    omega
  have lower : 23 ≤ q := by
    by_contra! h
    rcases (show q = 7 ∨ q = 15 by omega) with a|a
    · subst q
      have r := pellOrbit 7 8 3 8 [(1,0),(0,3),(7,0),(0,5)]
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) z d e
      simp [hd] at r
    subst q
    have p3 : 3 ∣ z^2-1 := eq.symm ▸ dvd_mul_of_dvd_right (by decide : 3 ∣ 15) (d^2)
    have p9 := endPower hz big 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,p3,pos.ne'⟩)
    rw [eq] at p9
    have p : 3 ∣ d := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ d^2 by omega)
    have r := pellOrbit 15 4 1 9 [(1,0),(4,1),(4,8)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) z d e
    simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at r
    have rem : 3 ∣ d%9 := ((Nat.mod_modEq d 9).dvd_iff (by decide : 3 ∣ 9)).mpr p
    have r0 : d%9 = 0 := by
      rcases r with a|a|a|a
      · exact a.2
      · rw [a.2] at rem; contradiction
      · rw [a.2] at rem; contradiction
      · contradiction
    exact Nat.squarefree_iff_prime_squarefree.mp sf 3 Nat.prime_three (Nat.dvd_of_mod_eq_zero r0)
  have bound : 23*d^2+1 ≤ z^2 := by rw [e]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ lower) _
  refine ⟨bound,?_⟩
  by_contra! h
  nlinarith [Nat.pow_le_pow_left h 2]

-- Take the least absolute residue modulo B*D, with B dividing X and D dividing X²−1.
theorem gridRoot {X B D : ℕ} (hb : 4 ∣ B) (bx : B ∣ X)
    (hd : 1 < D) (dx : D ∣ X^2-1) (hx : 1 < X) (fit : B*D ≤ X) (bp : 0 < B) :
    ∃ z k q : ℕ, 1 < z ∧ 4 ∣ z ∧ 2*z ≤ B*D ∧ z < X ∧ z = B*k ∧
      z^2 = D*q+1 ∧ (X ≡ z [MOD B*D] ∨ B*D ∣ X+z) := by
  let M := B*D
  let r := X%M
  have mp : 0 < M := Nat.mul_pos bp (by omega)
  have lt : r < M := Nat.mod_lt X mp
  have eq : X ≡ r [MOD M] := (Nat.mod_modEq _ _).symm
  have bm : B ∣ M := dvd_mul_right _ _
  have dm : D ∣ M := dvd_mul_left _ _
  have br := (eq.dvd_iff bm).mp bx
  have x1 : X^2 ≡ 1 [MOD D] := by
    obtain ⟨w,hw⟩ := dx
    have : X^2 = D*w+1 := by
      have : 1 ≤ X^2 := by nlinarith
      omega
    rw [this]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_right _ _)
  have r1 := ((eq.of_dvd dm).pow 2).symm.trans x1
  have rp : 0 < r := by
    by_contra! h
    rw [show r = 0 by omega,zero_pow (by decide : 2 ≠ 0)] at r1
    have d := (r1.dvd_iff (dvd_refl D)).mp (dvd_zero _)
    have := Nat.le_of_dvd (by decide) d
    omega
  obtain ⟨z,zp,bz,small,ze,sign⟩ : ∃ z : ℕ, 0 < z ∧ B ∣ z ∧ 2*z ≤ M ∧
      z^2 ≡ 1 [MOD D] ∧ (X ≡ z [MOD M] ∨ M ∣ X+z) := by
    by_cases a : 2*r ≤ M
    · exact ⟨r,rp,br,a,r1,Or.inl eq⟩
    have e : (M-r)^2+r*(2*M) = M*M+r^2 := by
      nlinarith [congrArg (fun i : ℕ => i^2) (Nat.sub_add_cancel lt.le),
        congrArg (fun i : ℕ => i*M) (Nat.sub_add_cancel lt.le)]
    have w : (M-r)^2 ≡ r^2 [MOD D] := by
      calc
        _ ≡ (M-r)^2+r*(2*M) [MOD D] := (Nat.add_modEq_left_iff.mpr
          (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dm _) _)).symm
        _ = _ := e
        _ ≡ r^2 [MOD D] := Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left dm _)
    refine ⟨M-r,by omega,Nat.dvd_sub bm br,by omega,w.trans r1,Or.inr ?_⟩
    exact ((eq.add_right (M-r)).dvd_iff (dvd_refl M)).mpr (by rw [Nat.add_sub_of_le lt.le])
  have f := hb.trans bz
  have hz : 1 < z := by omega
  have dv : D ∣ z^2-1 := by
    have e := Nat.ModEq.sub (show 1 ≤ z^2 by nlinarith) (le_refl 1) ze (Nat.ModEq.refl 1)
    rw [Nat.sub_self] at e
    exact Nat.modEq_zero_iff_dvd.mp e
  obtain ⟨q,hq⟩ := dv
  obtain ⟨k,hk⟩ := bz
  have : 1 ≤ z^2 := by nlinarith
  exact ⟨z,k,q,hz,f,small,by unfold M at small; omega,hk,by omega,sign⟩

-- Every center yields a smaller candidate, even when the original point is fundamental.
theorem tiltedRoot {X : ℕ} (hx : 1 < X) (four : 4 ∣ X) (big : Triple X) :
    ∃ z a s : ℕ, 1 < z ∧ 8 ∣ z ∧ 3*z+4 ≤ X ∧ z+1 = s^2 ∧
      X = a*(z+1)+1 ∧ a%4 = 3 ∧ a ∣ s ∧
      DifferentClass (X^2-1) (z^2-1) ∧
      (Triple z ↔ Powerful (z-1) ∧ Powerful z) := by
  obtain ⟨a,u,ha,hu,h⟩ := squareCube (by omega) big.1
  let s := u*a
  have e : X-1 = s^2*a := by unfold s; rw [h]; ring
  have odd : a%4 = 3 := by
    have := residue e (by omega)
    omega
  have a3 : 3 ≤ a := by omega
  have s3 : 3 ≤ s := a3.trans (Nat.le_mul_of_pos_left _ hu)
  have s2 : 9 ≤ s^2 := by nlinarith
  have sm : s^2%8 = 1 := by
    have h1 : s^2%2 = 1 := by
      by_contra! h0
      have : 2 ∣ s^2*a := dvd_mul_of_dvd_left (by omega : 2 ∣ s^2) _
      omega
    simpa using (residue (m := s^2) (r := s) (k := 1) (by simp) h1)
  let z := s^2-1
  have ez : z+1 = s^2 := by unfold z; omega
  have hz : 1 < z := by omega
  have ex : X = a*(z+1)+1 := by rw [ez,mul_comm]; omega
  have small : 3*z+4 ≤ X := by nlinarith
  have da : a ∣ s := dvd_mul_left _ _
  refine ⟨z,a,s,hz,by omega,small,ez,ex,odd,da,?_,?_⟩
  · have ca : Nat.Coprime a 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    have cl : Nat.Coprime a (X+1) := by
      rw [ex, Nat.add_assoc, Nat.coprime_mul_left_add_right]
      exact ca
    have cr : Nat.Coprime a (z-1) := by
      apply Nat.coprime_of_dvd
      intro p pr d v
      have dz : p ∣ z+1 := by rw [ez]; exact dvd_pow (d.trans da) (by decide)
      have d2 : p ∣ 2 := by simpa [show z+1-(z-1) = 2 by omega] using Nat.dvd_sub dz v
      exact pr.not_dvd_one (ca.gcd_eq_one ▸ Nat.dvd_gcd d d2)
    have f (n : ℕ) (hn : 1 < n) : n^2-1 = (n-1)*(n+1) := by
      have : n^2 = (n-1)*(n+1)+1 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ n by omega)]
      omega
    rintro ⟨r,hr⟩
    have id : (z+1)^2*(a*((X+1)*(z-1))) = r^2 := by
      rw [← hr,f X hx,f z hz,show X-1 = a*(z+1) by omega]
      ring
    obtain ⟨b,hb⟩ := cancelSquare (by omega) id
    have g : IsUnit (gcd a ((X+1)*(z-1))) :=
      Nat.isUnit_iff.mpr (cl.mul_right cr).gcd_eq_one
    obtain ⟨k,hk⟩ := exists_eq_pow_of_mul_eq_pow g hb
    rw [hk,Nat.pow_mod] at odd
    rcases (show k%4 = 0 ∨ k%4 = 1 ∨ k%4 = 2 ∨ k%4 = 3 by omega) with v|v|v|v <;>
      simp [v] at odd
  · refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
    rw [ez]
    intro p hp
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    exact pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow d) 2

private lemma shiftedDefect {p a v b N : ℕ} (hp : Nat.Prime p) (pv : p ∣ v)
    (once : ¬ p^2 ∣ v) (pa : ¬ p ∣ a) (pos : 0 < N) (pow : Powerful N)
    (eq : N = a*v+b) : ¬ p^2 ∣ b := by
  intro db
  have d : p ∣ N := by
    rw [eq]
    exact dvd_add (dvd_mul_of_dvd_right pv _) ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans db)
  have sq := pow p (Nat.mem_primeFactors.mpr ⟨hp,d,pos.ne'⟩)
  rw [eq] at sq
  exact once (((hp.coprime_iff_not_dvd.mpr pa).pow_left 2).dvd_of_dvd_mul_left
    ((Nat.dvd_add_left db).mp sq))

theorem leastTilt {X : ℕ} (hx : 1 < X) (four : 4 ∣ X) (big : Triple X)
    (least : ∀ z, 1 < z → z < X → ¬ Triple z) :
    ∃ z a s p : ℕ, 1 < z ∧ 8 ∣ z ∧ 3*z+4 ≤ X ∧ z+1 = s^2 ∧
      X = a*(z+1)+1 ∧ a%4 = 3 ∧ a ∣ s ∧ DifferentClass (X^2-1) (z^2-1) ∧
      Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ X-1 ∧ ¬ p^2 ∣ a+1 ∧
      ((p ∣ z ∧ ¬ p^2 ∣ z ∧ ¬ p^2 ∣ a+2) ∨
       (p ∣ z-1 ∧ ¬ p^2 ∣ z-1 ∧ ¬ p^2 ∣ 2*a+1)) := by
  obtain ⟨z,a,s,hz,div,bd,ez,ex,odd,da,cl,iff⟩ := tiltedRoot hx four big
  have fail : ¬ (Powerful (z-1) ∧ Powerful z) :=
    fun h => least _ hz (by omega) (iff.mpr h)
  have defect (v : ℕ) (h : ¬ Powerful v) : ∃ p : ℕ, Nat.Prime p ∧ p ∣ v ∧ ¬ p^2 ∣ v := by
    unfold Powerful at h
    push Not at h
    obtain ⟨p,mem,once⟩ := h
    exact ⟨p,(Nat.mem_primeFactors.mp mem).1,(Nat.mem_primeFactors.mp mem).2.1,once⟩
  have away (p : ℕ) (hp : Nat.Prime p) (h : ¬ p ∣ z+1) : ¬ p ∣ a ∧ ¬ p ∣ X-1 := by
    have n : ¬ p ∣ a := fun e => h (by rw [ez]; exact dvd_pow (e.trans da) (by decide))
    rw [show X-1 = a*(z+1) by omega]
    exact ⟨n,fun e => (hp.dvd_mul.mp e).elim n h⟩
  by_cases good : Powerful (z-1)
  · obtain ⟨p,hp,d,o⟩ := defect z (fun h => fail ⟨good,h⟩)
    obtain ⟨n,m⟩ := away p hp (fun h => hp.not_dvd_one ((Nat.dvd_add_right d).mp h))
    have gt : 2 < p := by
      have := hp.two_le
      by_contra! h
      apply o
      rw [show p = 2 by omega]; omega
    exact ⟨z,a,s,p,hz,div,bd,ez,ex,odd,da,cl,hp,gt,m,
      shiftedDefect hp d o n (by omega) big.2.1 (by rw [ex]; ring),
      Or.inl ⟨d,o,shiftedDefect hp d o n (by omega) big.2.2 (by rw [ex]; ring)⟩⟩
  obtain ⟨p,hp,d,o⟩ := defect _ good
  have gt : 2 < p := by
    have := hp.two_le
    by_contra! h
    rw [show p = 2 by omega] at d; omega
  obtain ⟨n,m⟩ := away p hp (fun h => by
    have d2 : p ∣ 2 := by simpa [show z+1-(z-1) = 2 by omega] using Nat.dvd_sub h d
    exact (not_le_of_gt gt) (Nat.le_of_dvd (by decide) d2))
  have f : X = a*(z-1)+(2*a+1) := by rw [ex,show z+1 = z-1+2 by omega]; ring
  have g := shiftedDefect (b := 2*(a+1)) hp d o n (by omega) big.2.2 (by rw [f]; ring)
  exact ⟨z,a,s,p,hz,div,bd,ez,ex,odd,da,cl,hp,gt,m,
    fun e => g (dvd_mul_of_dvd_right e _),
    Or.inr ⟨d,o,shiftedDefect hp d o n (by omega) big.2.1 f⟩⟩

-- The nearest representative retains a prime of d exactly once.
theorem fundamentalFold {X d Y : ℕ} (hx : 1 < X) (four : 4 ∣ X) (big : Triple X)
    (sf : Squarefree d) (hd : d%8 = 7) (unit : X^2 = d*Y^2+1)
    (first : ∀ x y : ℕ, 0 < y → x^2 = d*y^2+1 → Y ≤ y) :
    ∃ z q p : ℕ, 1 < z ∧ 4 ∣ z ∧ z ≤ 2*d ∧ z < X ∧
      (X ≡ z [MOD 4*d] ∨ 4*d ∣ X+z) ∧ z^2 = d*q+1 ∧
      q%8 = 1 ∧ 17 ≤ q ∧ (¬ ∃ r : ℕ, q = r^2) ∧
      Nat.Prime p ∧ p ∣ d ∧ ¬ p ∣ q ∧ ¬ p^2 ∣ z^2-1 ∧ ¬ Triple z := by
  have dv : d ∣ X^2-1 := by rw [unit,Nat.add_sub_cancel]; exact dvd_mul_right _ _
  have fit := (firstCellGap sf hd hx four big dv).2.2
  obtain ⟨z,k,q,hz,f,sz,lt,_,e,sign⟩ :=
    gridRoot (by decide : 4 ∣ 4) four (by omega : 1 < d) dv hx fit.le (by decide)
  have eq : z^2 = d*1^2*q+1 := by simpa using e
  obtain ⟨m,ns,low⟩ := fundamentalGap hd unit first hz lt f eq
  have miss : ¬ d ∣ q := by
    rintro ⟨r,er⟩
    have rr : z^2 = d^2*r+1 := by rw [e,er]; ring
    have eight : 8 ∣ z^2 := dvd_trans (by decide : 8 ∣ 4^2) (pow_dvd_pow_of_dvd f 2)
    have r7 := residue (m := z^2-1) (r := d) (k := r) (by omega) (by omega)
    have rlo : 7 ≤ r := by omega
    nlinarith [Nat.mul_le_mul_left (d^2) rlo,Nat.pow_le_pow_left (show z ≤ 2*d by omega) 2]
  have ex : ∃ p : ℕ, Nat.Prime p ∧ p ∣ d ∧ ¬ p ∣ q := by
    by_contra! h
    have sub : d.primeFactors ⊆ q.primeFactors := by
      intro p hp
      obtain ⟨pr,dv',_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨pr,h p pr dv',by omega⟩
    have w := Finset.prod_dvd_prod_of_subset _ _ id sub
    simp only [id,Nat.prod_primeFactors_of_squarefree sf] at w
    exact miss (w.trans (Nat.prod_primeFactors_dvd q))
  obtain ⟨p,hp,pd,pq⟩ := ex
  have bad : ¬ p^2 ∣ z^2-1 := by
    rw [e,Nat.add_sub_cancel]
    intro h
    have sq := ((hp.coprime_iff_not_dvd.mpr pq).pow_left 2).dvd_of_dvd_mul_right h
    rw [pow_two] at sq
    exact Nat.squarefree_iff_prime_squarefree.mp sf p hp sq
  exact ⟨z,q,p,hz,f,by omega,lt,sign,e,m,low,ns,hp,pd,pq,bad,
    fun h => (not_lt_of_ge (show z ≤ 4*d by omega)) (firstCellGap sf hd hz f h
      (by rw [e,Nat.add_sub_cancel]; exact dvd_mul_right _ _)).2.2⟩

theorem leastGrid {X B D : ℕ} (hx : 1 < X)
    (least : ∀ z, 1 < z → z < X → ¬ Triple z)
    (hb : 4 ∣ B) (bx : B ∣ X) (hd : 1 < D) (dx : D ∣ X^2-1)
    (fit : B*D ≤ X) (bp : 0 < B) (hB : Powerful B) (hD : Powerful D) :
    ∃ z k q p : ℕ, 1 < z ∧ 4 ∣ z ∧ 2*z ≤ B*D ∧ z < X ∧
      (X ≡ z [MOD B*D] ∨ B*D ∣ X+z) ∧ z = B*k ∧ z^2 = D*q+1 ∧
      Nat.Prime p ∧ ¬ p ∣ B*D ∧ p ∣ k*q ∧ ¬ p^2 ∣ k*q := by
  obtain ⟨z,k,q,hz,f,sz,lt,e,eq,sign⟩ := gridRoot hb bx hd dx hx fit bp
  have fail := mt (gridTest hz f hD hB eq e).mpr (least z hz lt)
  push Not at fail
  obtain ⟨p,pr,miss,d,o⟩ := fail
  exact ⟨z,k,q,p,hz,f,sz,lt,sign,e,eq,pr,miss,d,o⟩

/-! ## 006. Four-ball contact, energy gaps and descent of integer powers -/

-- Offsets from the candidate contact point (t-1,t,t+1).
def fourBalls (a b c : ℝ) : Prop :=
  (a-1)^2+(b-1)^2+(c-1)^2 ≤ 3 ∧ (a-1)^2+(b+1)^2+(c+1)^2 ≤ 3 ∧
  (a+1)^2+(b-1)^2+(c+1)^2 ≤ 3 ∧ (a+1)^2+(b+1)^2+(c-1)^2 ≤ 3

theorem ballContact (a b c : ℝ) : fourBalls a b c ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · rintro ⟨h,i,j,k⟩
    have e : a^2+b^2+c^2 ≤ 0 := by linarith
    refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c]
  rintro ⟨rfl,rfl,rfl⟩
  norm_num [fourBalls]

def energy (x y z : ℕ) : ℤ :=
  ((x:ℤ)-y+1)^2+((y:ℤ)-z+1)^2+((x:ℤ)-z+2)^2

theorem energyContact (x y z : ℕ) :
    energy x y z = 0 ↔ y = x+1 ∧ z = y+1 := by
  unfold energy
  constructor
  · intro e
    have h : (x:ℤ)-y+1 = 0 := by nlinarith [sq_nonneg ((y:ℤ)-z+1),sq_nonneg ((x:ℤ)-z+2)]
    have i : (y:ℤ)-z+1 = 0 := by nlinarith [sq_nonneg ((x:ℤ)-y+1),sq_nonneg ((x:ℤ)-z+2)]
    omega
  rintro ⟨rfl,rfl⟩
  push_cast
  ring

theorem energyBalls (x y z : ℕ) : energy x y z = 0 ↔
    fourBalls ((x:ℝ)-(y-1)) 0 ((z:ℝ)-(y+1)) := by
  rw [energyContact,ballContact]
  constructor
  · rintro ⟨rfl,rfl⟩
    push_cast
    exact ⟨by ring,rfl,by ring⟩
  rintro ⟨a,_,b⟩
  have h : (y:ℝ) = x+1 := by linarith
  have i : (z:ℝ) = y+1 := by linarith
  exact ⟨by exact_mod_cast h,by exact_mod_cast i⟩

theorem energyGap (x y z : ℕ) : energy x y z = 0 ∨ 2 ≤ energy x y z := by
  let a : ℤ := (x:ℤ)-y+1
  let b : ℤ := (y:ℤ)-z+1
  have e : energy x y z = 2*(a^2+a*b+b^2) := by unfold energy a b; ring
  have pos : 0 ≤ energy x y z := by unfold energy; positivity
  omega

def admissible (x y z : ℕ) := 0 < x ∧ 0 < y ∧ 0 < z ∧ Powerful x ∧ Powerful y ∧ Powerful z

def MinEnergy (d : ℤ) : Prop :=
  (∃ x y z, admissible x y z ∧ energy x y z = d) ∧
  ∀ x y z, admissible x y z → d ≤ energy x y z

private lemma powerIsPowerful (a n : ℕ) (hn : 2 ≤ n) : Powerful (a^n) := by
  intro p hp
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
  exact (pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow d) 2).trans (pow_dvd_pow a hn)

theorem deltaTwo : MinEnergy 2 ↔ ¬ ∃ X, 1 < X ∧ Triple X := by
  constructor
  · rintro ⟨_,lb⟩ ⟨X,hx,h,i,j⟩
    have le := lb (X-1) X (X+1) ⟨by omega,by omega,by omega,h,i,j⟩
    rw [(energyContact _ _ _).mpr ⟨by omega,rfl⟩] at le
    omega
  intro no
  refine ⟨⟨8,9,9,⟨by decide,by decide,by decide,
    powerIsPowerful 2 3 (by decide),powerIsPowerful 3 2 le_rfl,powerIsPowerful 3 2 le_rfl⟩,by decide⟩,?_⟩
  rintro x y z ⟨hx,_,_,h,i,j⟩
  rcases energyGap x y z with e|e
  · obtain ⟨rfl,rfl⟩ := (energyContact _ _ _).mp e
    exact (no ⟨x+1,by omega,by simpa using h,i,j⟩).elim
  exact e

theorem deltaCases : MinEnergy 0 ∨ MinEnergy 2 := by
  by_cases e : ∃ X, 1 < X ∧ Triple X
  · obtain ⟨X,hx,h,i,j⟩ := e
    left
    refine ⟨⟨X-1,X,X+1,⟨by omega,by omega,by omega,h,i,j⟩,
      (energyContact _ _ _).mpr ⟨by omega,rfl⟩⟩,?_⟩
    intro x y z _
    rcases energyGap x y z with a|a <;> omega
  exact Or.inr (deltaTwo.mpr e)

-- The second factor in (1+a)^m - 1 is m modulo a.
private lemma powerFactor (a m : ℕ) :
    ∃ t : ℕ, (a+1)^m = a*t+1 ∧ t ≡ m [MOD a] := by
  induction m with
  | zero => exact ⟨0,by simp,Nat.ModEq.refl _⟩
  | succ m ih =>
    obtain ⟨t,e,h⟩ := ih
    refine ⟨a*t+(t+1),by rw [pow_succ,e]; ring,?_⟩
    exact (Nat.add_modEq_right_iff.mpr (dvd_mul_right a t)).trans (h.add_right 1)

theorem powerDescent {z m : ℕ} (hz : 1 < z) (hm : 1 < m) (mid : Powerful z)
    (big : Triple (z^m)) :
    z < z^m ∧ (Triple z ↔ ∀ p : ℕ, Nat.Prime p → p ∣ m →
      p ∣ z^2-1 → p^2 ∣ z^2-1) := by
  have lt : z < z^m := by simpa using Nat.pow_lt_pow_right hz hm
  have pos : 0 < z^2-1 := by
    have : 1 < z^2 := by nlinarith
    omega
  have four : 4 ∣ z := by
    have even : 2 ∣ z^m := (by decide : 2 ∣ 4).trans
      (show 4 ∣ z^m by
        have r := (middle (n := z^m-1) big.1 (by rw [Nat.sub_add_cancel (by omega)]; exact big.2.1)
          (by rw [show z^m-1+2 = z^m+1 by omega]; exact big.2.2)).2
        rwa [Nat.sub_add_cancel (by omega)] at r)
    exact mid 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.prime_two.dvd_of_dvd_pow even,by omega⟩)
  refine ⟨lt,?_⟩
  constructor
  · exact fun h p pr _ d => endPower hz h p (Nat.mem_primeFactors.mpr ⟨pr,d,pos.ne'⟩)
  intro ok
  have e : (z^m)^2 = (z^2-1+1)^m := by
    rw [Nat.sub_add_cancel (by omega),← pow_mul,← pow_mul,mul_comm m 2]
  obtain ⟨t,et,con⟩ := powerFactor (z^2-1) m
  rw [et] at e
  have upper := endPower (hz.trans lt) big
  rw [e,Nat.add_sub_cancel] at upper
  have tp : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega,mul_zero] at e
    nlinarith [show 1 < z^m by omega]
  have ends := pullPower (k := m) pos tp upper
    (fun p _ d u => (con.dvd_iff d).mp u) ok
  have f : z^2 = (z-1)*(z+1)+1 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ z by omega)]
  apply (productTriple hz four).mp
  rw [show (z-1)*z*(z+1) = z*(z^2-1) by rw [f,Nat.add_sub_cancel]; ring]
  exact (gridProduct (by omega) pos mid).mpr
    (fun p pr _ d => ends p (Nat.mem_primeFactors.mpr ⟨pr,d,pos.ne'⟩))

private lemma squareExponentRepair {y p : ℕ} (hy : 1 < y) (hp : Nat.Prime p)
    (d : p ∣ (y^p)^2-1) : p^2 ∣ (y^p)^2-1 := by
  let a := y^2-1
  have e : (y^p)^2 = (a+1)^p := by
    unfold a
    rw [Nat.sub_add_cancel (show 1 ≤ y^2 by nlinarith),← pow_mul,← pow_mul,mul_comm p 2]
  obtain ⟨r,h⟩ := exists_add_pow_prime_eq hp a 1
  simp only [one_pow,Nat.cast_id,mul_one] at h
  have f : (y^p)^2-1 = a^p+p*a*r := by omega
  rw [f] at d ⊢
  have pa := hp.dvd_of_dvd_pow ((Nat.dvd_add_left
    (dvd_mul_of_dvd_left (dvd_mul_right p a) r)).mp d)
  exact dvd_add ((pow_dvd_pow_of_dvd pa 2).trans (pow_dvd_pow a hp.two_le))
    (dvd_mul_of_dvd_left (by rw [sq]; exact Nat.mul_dvd_mul (dvd_refl _) pa) r)

theorem repeatedExponent {y p : ℕ} (hy : 1 < y) (hp : Nat.Prime p)
    (big : Triple ((y^p)^p)) : y^p < (y^p)^p ∧ Triple (y^p) := by
  obtain ⟨lt,iff⟩ := powerDescent (Nat.one_lt_pow hp.ne_zero hy) hp.one_lt
    (powerIsPowerful y p hp.two_le) big
  refine ⟨lt,iff.mpr ?_⟩
  intro q hq d a
  have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp d
  subst q
  exact squareExponentRepair hy hp a

theorem leastExponent {X y n : ℕ} (hy : 1 < y) (e : X = y^n) (big : Triple X)
    (least : ∀ z, 1 < z → z < X → ¬ Triple z) : Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  rintro p hp ⟨j,ej⟩
  have pos : 0 < j := by
    by_contra! h
    rw [ej,show j = 0 by omega,mul_zero,pow_zero] at e
    subst X
    have bad := big.2.2 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by decide,by decide⟩)
    contradiction
  rw [ej,mul_comm (p*p),← mul_assoc,pow_mul,pow_mul] at e
  subst X
  have h := Nat.one_lt_pow pos.ne' hy
  obtain ⟨lt,g⟩ := repeatedExponent h hp big
  exact least _ (Nat.one_lt_pow hp.ne_zero h) lt g

private lemma secondOrder (a m : ℕ) :
    2*(a+1)^m ≡ 2+2*m*a+m*(m-1)*a^2 [MOD a^3] := by
  induction m with
  | zero => simp; exact Nat.ModEq.refl _
  | succ m ih =>
    rw [pow_succ (a+1) m,← mul_assoc]
    apply (ih.mul_right (a+1)).trans
    rw [Nat.succ_sub_one]
    have e : (2+2*m*a+m*(m-1)*a^2)*(a+1) =
        m*(m-1)*a^3+(2+2*(m+1)*a+(m+1)*m*a^2) := by
      cases m with
      | zero => simp; ring
      | succ j => rw [Nat.succ_sub_one]; ring
    rw [e]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_left _ _)

private lemma exactTwo {z p : ℕ} (hz : 1 < z) (hp : Nat.Prime p)
    (odd : p ≠ 2) (d : p ∣ z^2-1) (once : ¬ p^2 ∣ z^2-1) :
    ¬ p^3 ∣ (z^p)^2-1 := by
  let a := z^2-1
  have e : (z^p)^2 = (a+1)^p := by
    unfold a
    rw [Nat.sub_add_cancel (show 1 ≤ z^2 by nlinarith),← pow_mul,← pow_mul,mul_comm p 2]
  intro bad
  rw [e] at bad
  have pos : 1 ≤ (a+1)^p := Nat.one_le_pow _ _ (by omega)
  have c : (a+1)^p ≡ 1 [MOD p^3] := by
    obtain ⟨t,ht⟩ := bad
    rw [show (a+1)^p = p^3*t+1 by omega]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_right _ _)
  have h := ((secondOrder a p).of_dvd (pow_dvd_pow_of_dvd d 3)).symm.trans (c.mul_left 2)
  rw [mul_one,add_assoc] at h
  have div := Nat.add_modEq_left_iff.mp h
  have last : p^3 ∣ p*(p-1)*a^2 := by
    rw [show p^3 = p*p^2 by ring]
    exact Nat.mul_dvd_mul (dvd_mul_right _ _) (pow_dvd_pow_of_dvd d 2)
  have mid := (Nat.dvd_add_left last).mp div
  rw [show p^3 = p*p^2 by ring,show 2*p*a = p*(2*a) by ring] at mid
  have n2 : ¬ p ∣ 2 := fun u => odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp u)
  exact once (((hp.coprime_iff_not_dvd.mpr n2).pow_left 2).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left hp.pos mid))

private lemma failedPowerPrime {z p X : ℕ} (hz : 1 < z) (mid : Powerful z)
    (hp : Nat.Prime p) (e : X = z^p) (big : Triple X)
    (failed : ¬ Triple z) :
    p ≠ 2 ∧ p ∣ z^2-1 ∧ ¬ p^2 ∣ z^2-1 ∧ p ∣ X^2-1 ∧ ¬ p^3 ∣ X^2-1 := by
  subst X
  obtain ⟨_,iff⟩ := powerDescent hz hp.one_lt mid big
  have fail := mt iff.mpr failed
  push Not at fail
  obtain ⟨q,hq,d,v,once⟩ := fail
  have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp d
  subst q
  have ev : 2 ∣ z := by
    have f := (middle (n := z^p-1) big.1 (by rw [Nat.sub_add_cancel (by omega)]; exact big.2.1)
      (by rw [show z^p-1+2 = z^p+1 by omega]; exact big.2.2)).2
    rw [Nat.sub_add_cancel (by omega)] at f
    exact Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 4).trans f)
  have h1 : z^2-1+1 = z^2 := Nat.sub_add_cancel (by nlinarith)
  have odd : p ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ z^2 := dvd_pow ev (by decide)
    omega
  refine ⟨odd,v,once,?_,exactTwo hz hp odd v once⟩
  obtain ⟨t,ht,_⟩ := powerFactor (z^2-1) p
  rw [h1,← pow_mul,mul_comm,pow_mul] at ht
  rw [ht,Nat.add_sub_cancel]
  exact dvd_mul_of_dvd_left v _

theorem leastPowerPrime {z p X : ℕ} (hz : 1 < z) (mid : Powerful z)
    (hp : Nat.Prime p) (e : X = z^p) (big : Triple X)
    (least : ∀ w, 1 < w → w < X → ¬ Triple w) :
    p ≠ 2 ∧ p ∣ z^2-1 ∧ ¬ p^2 ∣ z^2-1 ∧ p ∣ X^2-1 ∧ ¬ p^3 ∣ X^2-1 := by
  have lt : z < X := by rw [e]; simpa using Nat.pow_lt_pow_right hz hp.one_lt
  exact failedPowerPrime hz mid hp e big (least z hz lt)

-- Decide descent from the upper endpoints alone once the root is powerful.
theorem primeRootTest {X z p : ℕ} (hz : 1 < z) (hp : Nat.Prime p)
    (e : X = z^p) (big : Triple X) :
    Triple z ↔ Powerful z ∧ (p ∣ X^2-1 → p^3 ∣ X^2-1) := by
  constructor
  · intro h
    refine ⟨h.2.1,?_⟩
    subst X
    intro d
    have pos : 0 < z^2-1 := by
      have : 1 < z^2 := by nlinarith
      omega
    have f : (z^p)^2 = (z^2-1+1)^p := by
      rw [Nat.sub_add_cancel (by omega),← pow_mul,← pow_mul,mul_comm 2 p]
    obtain ⟨r,hr⟩ := exists_add_pow_prime_eq hp (z^2-1) 1
    simp only [one_pow,Nat.cast_id,mul_one] at hr
    have g : (z^p)^2-1 = (z^2-1)^p+p*(z^2-1)*r := by omega
    rw [g] at d ⊢
    have pa := hp.dvd_of_dvd_pow ((Nat.dvd_add_left
      (dvd_mul_of_dvd_left (dvd_mul_right p (z^2-1)) r)).mp d)
    have sq := endPower hz h p (Nat.mem_primeFactors.mpr ⟨hp,pa,pos.ne'⟩)
    apply dvd_add
    · exact (pow_dvd_pow p (show 3 ≤ 2*p by have := hp.two_le; omega)).trans
        (by rw [pow_mul]; exact pow_dvd_pow_of_dvd sq p)
    rw [show p^3 = p*p^2 by ring]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl _) sq) _
  rintro ⟨mid,ok⟩
  by_contra fail
  obtain ⟨_,_,_,d,nd⟩ := failedPowerPrime hz mid hp e big fail
  exact nd (ok d)

-- A genuine energy gap on an infinite family, with no least-center hypothesis.
theorem axisEnergyGap {x X w z m p : ℕ} (h : admissible x X w)
    (hz : 1 < z) (hm : 0 < m) (e : X = z^m)
    (hp : Nat.Prime p) (dv : p ∣ z^2-1) (once : ¬ p^2 ∣ z^2-1)
    (miss : ¬ p ∣ m) : 2 ≤ energy x X w := by
  rcases energyGap x X w with zero|ok
  · obtain ⟨a,c⟩ := (energyContact x X w).mp zero
    obtain ⟨_,_,_,l,b,r⟩ := h
    have big : Triple X := ⟨by rwa [show X-1 = x by omega],b,by rwa [← c]⟩
    rw [e] at big
    have ends := endPower (Nat.one_lt_pow (show m ≠ 0 by omega) hz) big
    obtain ⟨t,ht,eq⟩ := powerFactor (z^2-1) m
    rw [Nat.sub_add_cancel (show 1 ≤ z^2 by nlinarith),← pow_mul,mul_comm,pow_mul] at ht
    rw [ht,Nat.add_sub_cancel] at ends
    have nt : ¬ p ∣ t := fun d => miss ((eq.dvd_iff dv).mp d)
    have pos : 0 < (z^2-1)*t := by
      have : 1 < z^m := Nat.one_lt_pow (by omega) hz
      nlinarith
    have sq := ends p (Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_left dv _,pos.ne'⟩)
    exact (once (((hp.coprime_iff_not_dvd.mpr nt).pow_left 2).dvd_of_dvd_mul_right sq)).elim
  exact ok

-- Propagate missing endpoint squares through 2, 2^3, 2^7 and 2^21.
theorem binaryEnergyGap {x n w : ℕ} (h : admissible x (2^n) w)
    (miss : ¬ 209430786243 ∣ n) : 2 ≤ energy x (2^n) w := by
  rcases energyGap x (2^n) w with e|ok
  · have pos : 0 < n := by
      have a := (energyContact _ _ _).mp e
      have b := h.1
      by_contra! f
      rw [show n = 0 by omega,pow_zero] at a
      omega
    have step : ∀ j p : ℕ, 0 < j → j ∣ n → Nat.Prime p →
        p ∣ (2^j)^2-1 → ¬ p^2 ∣ (2^j)^2-1 → j*p ∣ n := by
      intro j p hj d hp v once
      obtain ⟨m,em⟩ := d
      have hm : 0 < m := by
        by_contra! f
        rw [show m = 0 by omega,mul_zero] at em
        omega
      have ep : 2^n = (2^j)^m := by rw [em,pow_mul]
      have pm : p ∣ m := by
        by_contra bad
        have bound := axisEnergyGap h (Nat.one_lt_pow hj.ne' (by decide : 1 < 2)) hm ep hp v once bad
        omega
      rw [em]
      exact Nat.mul_dvd_mul_left _ pm
    have a := step 1 3 (by decide) (one_dvd _) Nat.prime_three (by decide) (by decide)
    have b := step 3 7 (by decide) a (by decide) (by decide) (by decide)
    have c := step 7 127 (by decide) (dvd_trans (by decide : 7 ∣ 3*7) b)
      (by decide) (by decide) (by decide)
    have d := step 7 43 (by decide) (dvd_trans (by decide : 7 ∣ 3*7) b)
      (by decide) (by decide) (by decide)
    have prime (p k : ℕ) (lo : 2 ≤ p) (up : p < k^2)
        (check : ∀ i : Fin k, 2 ≤ i.val → ¬ i.val ∣ p) : Nat.Prime p := by
      rw [Nat.prime_def_le_sqrt]
      refine ⟨lo,?_⟩
      intro i h le
      have lt : i < k := by
        by_contra! b
        have := Nat.pow_le_pow_left b 2
        have u := Nat.le_sqrt.mp le
        rw [← sq] at u
        exact (not_lt_of_ge (this.trans u)) up
      exact check ⟨i,lt⟩ h
    have f := step 21 337 (by decide) b (prime 337 19 (by decide) (by decide) (by decide)) (by norm_num) (by norm_num)
    have g := step 21 5419 (by decide) b (prime 5419 74 (by decide) (by decide) (by decide)) (by norm_num) (by norm_num)
    have c1 := (by decide : Nat.Coprime 21 127).mul_dvd_of_dvd_of_dvd b ((dvd_mul_left 127 7).trans c)
    have c2 := (by decide : Nat.Coprime 2667 43).mul_dvd_of_dvd_of_dvd c1 ((dvd_mul_left 43 7).trans d)
    have c3 := (by decide : Nat.Coprime 114681 337).mul_dvd_of_dvd_of_dvd c2 ((dvd_mul_left 337 21).trans f)
    exact (miss ((by decide : Nat.Coprime 38647497 5419).mul_dvd_of_dvd_of_dvd c3
      ((dvd_mul_left 5419 21).trans g))).elim
  exact ok

-- On this infinite subdomain the minimum is attained and equals two.
theorem binaryDeltaTwo :
    (∃ x n w : ℕ, admissible x (2^n) w ∧ ¬ 209430786243 ∣ n ∧ energy x (2^n) w = 2) ∧
    (∀ x n w : ℕ, admissible x (2^n) w → ¬ 209430786243 ∣ n → 2 ≤ energy x (2^n) w) := by
  exact ⟨⟨8,3,9,⟨by decide,by decide,by decide,powerIsPowerful 2 3 (by decide),
    powerIsPowerful 2 3 (by decide),powerIsPowerful 3 2 le_rfl⟩,by decide,by decide⟩,
    fun _ _ _ h d => binaryEnergyGap h d⟩

theorem separatePellPrime {D A B k X Y z p : ℕ}
    (unit : A^2 = D*B^2+1) (hk : pellPower D A B k = (X,Y))
    (ha : 1 < A) (hb : 0 < B) (four : 4 ∣ X) (big : Triple X)
    (least : ∀ w, 1 < w → w < X → ¬ Triple w)
    (hz : 1 < z) (mid : Powerful z) (hp : Nat.Prime p) (e : X = z^p) :
    ¬ p ∣ k := by
  obtain ⟨_,_,_,pv,cube⟩ := leastPowerPrime hz mid hp e big least
  rintro ⟨j,ej⟩
  rw [mul_comm] at ej
  have step := (minimalObstruction unit hk ha hb four big least p j hp ej).1
  have pos : 0 < j := by
    obtain ⟨r,hr⟩ := (axisParity unit hk four).1
    by_contra! h
    rw [show j = 0 by omega,zero_mul] at ej
    omega
  have hu := normPower unit j
  have hl := (positivePower (D := D) ha hb pos).1
  rw [conicProduct hl hu] at step
  have norm := normPower unit k
  rw [hk] at norm
  change X^2 = D*Y^2+1 at norm
  rw [norm,Nat.add_sub_cancel] at pv cube
  rw [ej,powerCompose] at hk
  rcases hp.dvd_mul.mp step with a|a
  · have x : 0 < X := by rw [e]; exact pow_pos (by omega) _
    have px := a.trans (middleIndex hu (axisParity hu hk four).1 hk x big.2.1).1
    have pp : p ∣ X^2 := dvd_pow px (by decide)
    rw [norm] at pp
    exact hp.not_dvd_one ((Nat.dvd_add_right pv).mp pp)
  obtain ⟨t,et,div⟩ := endpointFactor hu hk
  have pt := (div p hp a).mpr (dvd_refl p)
  apply cube
  rw [et,mul_pow,← mul_assoc,show p^3 = p*p^2 by ring]
  exact Nat.mul_dvd_mul a (pow_dvd_pow_of_dvd pt 2)

-- A composite ordinary exponent and the Pell index cannot share a prime.
theorem independentIndices {D A B k X Y y n : ℕ}
    (unit : A^2 = D*B^2+1) (hk : pellPower D A B k = (X,Y))
    (ha : 1 < A) (hb : 0 < B) (four : 4 ∣ X) (big : Triple X)
    (least : ∀ w, 1 < w → w < X → ¬ Triple w)
    (hy : 1 < y) (hn : 1 < n) (composite : ¬ Nat.Prime n) (e : X = y^n) :
    Squarefree n ∧ Odd n ∧ Nat.Coprime n k := by
  have root : ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≠ 2 ∧ ¬ p ∣ k := by
    rintro p hp ⟨j,ej⟩
    have hj : 2 ≤ j := by
      by_contra! h
      rcases (show j = 0 ∨ j = 1 by omega) with a|a
      · rw [a,mul_zero] at ej; omega
      rw [a,mul_one] at ej
      exact composite (ej.symm ▸ hp)
    rw [ej,mul_comm p j,pow_mul] at e
    have hz := Nat.one_lt_pow (show j ≠ 0 by omega) hy
    have mid := powerIsPowerful y j hj
    exact ⟨(leastPowerPrime hz mid hp e big least).1,
      separatePellPrime unit hk ha hb four big least hz mid hp e⟩
  refine ⟨leastExponent hy e big least, Nat.odd_iff.mpr ?_, Nat.coprime_of_dvd ?_⟩
  · have h : ¬ 2 ∣ n := fun d => (root 2 Nat.prime_two d).1 rfl
    omega
  exact fun p hp d => (root p hp d).2

-- In particular for index one, the lost prime divides the fundamental
-- second coordinate exactly once, and cannot divide the squarefree coefficient.
theorem fundamentalPrime {X d Y z p : ℕ} (unit : X^2 = d*Y^2+1)
    (sf : Squarefree d) (big : Triple X) (least : ∀ w, 1 < w → w < X → ¬ Triple w)
    (hz : 1 < z) (mid : Powerful z) (hp : Nat.Prime p) (e : X = z^p) :
    ¬ p ∣ d ∧ p ∣ Y ∧ ¬ p^2 ∣ Y := by
  obtain ⟨_,_,_,pv,cube⟩ := leastPowerPrime hz mid hp e big least
  have hx : 1 < X := by rw [e]; exact Nat.one_lt_pow hp.ne_zero hz
  have pos : 0 < X^2-1 := by
    have : 1 < X^2 := by nlinarith
    omega
  have sq := endPower hx big p (Nat.mem_primeFactors.mpr ⟨hp,pv,pos.ne'⟩)
  rw [unit,Nat.add_sub_cancel] at sq cube
  have py : p ∣ Y := by
    by_contra n
    have bad := (((hp.coprime_iff_not_dvd.mpr n).pow_left 2).pow_right 2).dvd_of_dvd_mul_right sq
    rw [pow_two] at bad
    exact Nat.squarefree_iff_prime_squarefree.mp sf p hp bad
  refine ⟨fun pd => cube ?_,py,fun p2 => cube ?_⟩
  · rw [show p^3 = p*p^2 by ring]
    exact Nat.mul_dvd_mul pd (pow_dvd_pow_of_dvd py 2)
  exact dvd_mul_of_dvd_right ((pow_dvd_pow p (by decide : 3 ≤ 2*2)).trans
    (by rw [pow_mul]; exact pow_dvd_pow_of_dvd p2 2)) _

private def fits (m d : ℕ) : Bool :=
  d^3 ∣ m && (m / d^3).sqrt ^ 2 == m / d^3

private lemma fits_of_eq {m u d : ℕ} (hd : 0 < d) (he : m = u^2*d^3) :
    fits m d = true := by
  have eq : m / d^3 = u^2 := by rw [he, Nat.mul_div_cancel _ (Nat.pow_pos hd)]
  have dv : d^3 ∣ m := he ▸ dvd_mul_left _ _
  simp [fits, dv, eq]

private def smallPrimes : List ℕ := [3,5,7,11,13,17,19,23,29,31]
private def blocked (n : ℕ) : Bool :=
  smallPrimes.any fun p =>
    ((n+1)%p == 0 && (n+1)%(p*p) != 0) || ((n+2)%p == 0 && (n+2)%(p*p) != 0)

private theorem unblocked {n : ℕ} (i : Powerful (n+1)) (j : Powerful (n+2)) :
    blocked n = false := by
  have aux : ∀ m, 0 < m → Powerful m → ∀ p ∈ smallPrimes, m%p = 0 → m%(p*p) = 0 := by
    intro m hm hp p hmem hd
    have prime := (show ∀ q ∈ smallPrimes, Nat.Prime q by decide) p hmem
    rw [← sq, ← Nat.dvd_iff_mod_eq_zero]
    exact hp p (Nat.mem_primeFactors.mpr ⟨prime,Nat.dvd_of_mod_eq_zero hd,hm.ne'⟩)
  simp [blocked, List.any_eq_false]
  intro p hp
  exact ⟨aux _ (by omega) i p hp, aux _ (by omega) j p hp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem finiteCheck :
    ∀ j : Fin 116, let d := 4*j.val+3
      ∀ k : Fin (Nat.sqrt (100000000 / d^3) + 1),
        let m := k.val^2*d^3
        m%4 = 3 → blocked m = false → (∀ r : Fin 116, fits (m+2) (4*r.val+1) = false) ∨
          (∀ r : Fin 464, fits (m+1) (r.val+1) = false) := by decide +kernel

private theorem boundedForm {m : ℕ} (hm : 0 < m) (h : Powerful m)
    (limit : m ≤ 100000001) :
    ∃ d u : ℕ, 0 < d ∧ d ≤ 464 ∧ m = u^2*d^3 := by
  obtain ⟨d,u,hd,hu,he⟩ := squareCube hm h
  have hle : d^3 ≤ m := by rw [he]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hu)
  have bd : d ≤ 464 := by
    by_contra! hbig
    have := Nat.pow_le_pow_left (show 465 ≤ d by omega) 3
    omega
  exact ⟨d,u,hd,bd,he⟩

theorem centerBound {n : ℕ} (h : Powerful n) (i : Powerful (n+1)) (j : Powerful (n+2)) :
    100000000 ≤ n+1 := by
  obtain ⟨hn,h4⟩ := middle h i j
  by_contra! hl
  obtain ⟨d,u,hd,bd,he⟩ := boundedForm hn h (by omega)
  have hodd := residue (m:=n) (r:=u*d) (k:=d) (by rw [he]; ring) (by omega)
  have hm : 4*(d/4)+3 = d := by omega
  have hu : u < Nat.sqrt (100000000 / d^3)+1 := by
    apply Nat.lt_succ_of_le
    rw [Nat.le_sqrt', Nat.le_div_iff_mul_le (Nat.pow_pos hd)]
    omega
  have cert := finiteCheck ⟨d/4,by omega⟩
  dsimp only at cert
  rw [hm] at cert
  have bad := cert ⟨u,hu⟩
  dsimp only at bad
  rw [← he] at bad
  have aux : ∀ m, 0 < m → Powerful m → m ≤ 100000001 →
      (∀ r : Fin 464, fits m (r.val+1) = false) → False := by
    intro m hm hp hl' impossible
    obtain ⟨e,v,he',be,eq⟩ := boundedForm hm hp hl'
    have ht := impossible ⟨e-1,by omega⟩
    change fits m (e-1+1) = false at ht
    rw [Nat.sub_add_cancel he', fits_of_eq he' eq] at ht
    contradiction
  rcases bad (by omega) (unblocked i j) with ht|ht
  · obtain ⟨e,v,he',be,eq⟩ := boundedForm (show 0 < n+2 by omega) j (by omega)
    have ho := residue (m:=n+2) (r:=v*e) (k:=e) (by rw [eq]; ring) (by omega)
    have hf := ht ⟨e/4,by omega⟩
    change fits (n+2) (4*(e/4)+1) = false at hf
    rw [show 4*(e/4)+1=e by omega, fits_of_eq he' eq] at hf
    contradiction
  · exact aux _ (by omega) i (by omega) ht

private lemma outerAxis {n : ℕ} (h : Powerful n) (i : Powerful (n+1)) (j : Powerful (n+2)) :
    ∃ D Y : ℕ, 1 < D ∧ Squarefree Y ∧ (n+1)^2 = D*Y^2+1 ∧
      Y = rad n * rad (n+2) ∧ D%8 = 7 := by
  obtain ⟨_, hd⟩ := middle h i j
  have hc : n.Coprime (n+2) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
  have hr : (rad n).Coprime (rad (n+2)) :=
    hc.of_dvd ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (rad_sq_dvd h))
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (rad_sq_dvd j))
  obtain ⟨D, he⟩ := mul_dvd_mul (rad_sq_dvd h) (rad_sq_dvd j)
  rw [← mul_pow] at he
  have hm : n*(n+2)%8 = 7 := by
    rw [Nat.mul_mod]
    rcases (show n%8 = 3 ∧ (n+2)%8 = 5 ∨ n%8 = 7 ∧ (n+2)%8 = 1 by omega) with
      ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
  have hD := (residue he (by omega)).symm.trans hm
  refine ⟨D, _, by omega, (Nat.squarefree_mul hr).mpr
    ⟨Nat.squarefree_prod_primeFactors _, Nat.squarefree_prod_primeFactors _⟩, ?_, rfl, hD⟩
  rw [mul_comm D, ← he]
  ring

theorem zeroReduction (zero : MinEnergy 0) :
    ∃ X d Y a b m : ℕ, 100000000 ≤ X ∧ Triple X ∧
      (∀ w, 1 < w → w < X → ¬ Triple w) ∧
      fourBalls (((X-1:ℕ):ℝ)-((X:ℝ)-1)) 0 (((X+1:ℕ):ℝ)-((X:ℝ)+1)) ∧
      Squarefree d ∧ d%8 = 7 ∧ X^2 = d*Y^2+1 ∧
      a^2 = d*b^2+1 ∧ 0 < b ∧ (∀ x y : ℕ, 0 < y → x^2 = d*y^2+1 → b ≤ y) ∧
      Odd m ∧ Squarefree m ∧ pellPower d a b m = (X,Y) ∧
      (∀ y n : ℕ, 1 < y → X = y^n → Squarefree n ∧
        (1 < n → ¬ Nat.Prime n → Odd n ∧ Nat.Coprime n m)) ∧
      (∀ z p : ℕ, 1 < z → Powerful z → Nat.Prime p → X = z^p →
        ¬ p ∣ d ∧ p ∣ Y ∧ ¬ p^2 ∣ Y) := by
  classical
  have existsX : ∃ X : ℕ, 1 < X ∧ Triple X := by
    obtain ⟨x,y,z,⟨hx,_,_,h,i,j⟩,e⟩ := zero.1
    obtain ⟨rfl,rfl⟩ := (energyContact _ _ _).mp e
    exact ⟨x+1,by omega,by simpa using h,i,j⟩
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find existsX ≠ 0 from by have := (Nat.find_spec existsX).1; omega)
  have spec := Nat.find_spec existsX
  rw [eq] at spec
  have least : ∀ z, 1 < z → z < n+1 → ¬ Triple z := by
    intro z hz lt h
    have := Nat.find_min' existsX ⟨hz,h⟩
    omega
  have h : Powerful n := by simpa using spec.2.1
  have i := spec.2.2.1
  have j := spec.2.2.2
  obtain ⟨D,Y,_,sy,unit,_,hr⟩ := outerAxis h i j
  have hb : 0 < Y := Nat.pos_of_ne_zero sy.ne_zero
  have hk : pellPower D (n+1) Y 1 = (n+1,Y) := by simp [pellPower]
  have four := (middle h i j).2
  obtain ⟨d,s,a,b,r,_,hs,res,_,pa,pb,hu,minB,_,power,ho,hkfree,_⟩ :=
    normalizeAxis hr hb unit hk four spec.2 least
  have norm := normPower hu (r*1)
  rw [power] at norm
  refine ⟨n+1,d,s*Y,a,b,r*1,centerBound h i j,spec.2,least,?_,hs,res,norm,hu,pb,minB,
    ho,hkfree,power,?_,?_⟩
  · apply (energyBalls _ _ _).mp
    exact (energyContact _ _ _).mpr ⟨by omega,rfl⟩
  · intro y l hy e
    exact ⟨leastExponent hy e spec.2 least,fun hl notPrime =>
      (independentIndices hu power pa pb four spec.2 least hy hl notPrime e).2⟩
  intro z p hz mid hp e
  exact fundamentalPrime norm hs spec.2 least hz mid hp e

-- The squarefree discriminant always divides Y.  This restriction survives in
-- the hard branch (Pell index one, no ordinary power): if p | d but p ∤ Y, then
-- p^2 divides d, contradicting squarefreeness, because the powerful endpoints
-- X-1 and X+1 are coprime and each carries p with exponent at least two.
theorem squarefreeDiscDividesY {X d Y : ℕ}
    (unit : X^2 = d*Y^2+1) (sf : Squarefree d)
    (four : 4 ∣ X)
    (hleft : Powerful (X-1)) (hright : Powerful (X+1)) : d ∣ Y := by
  classical
  by_cases hd0 : d = 0
  · subst d
    simp at unit
    omega
  by_cases hY0 : Y = 0
  · subst Y
    simp at unit
    omega
  have h4 : 4 ≤ X := by
    rcases four with ⟨k,hk⟩
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · have hX0 : X = 0 := by simpa using hk
        have hsq0 : X^2 = 0 := by rw [hX0]; simp
        omega
      · exact hpos
    omega
  have hx2m1 : X^2 - 1 = d*Y^2 := by
    rw [unit]
    omega
  have hfac : X^2 - 1 = (X-1)*(X+1) := by
    have xp : 1 ≤ X := by omega
    have h1 : X^2 = (X-1)*(X+1)+1 := by nlinarith [Nat.sub_add_cancel xp]
    omega
  have hprod : (X-1)*(X+1) = d*Y^2 := by rw [← hfac, hx2m1]
  have hsubset : d.primeFactors ⊆ Y.primeFactors := by
    intro p hp
    obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    have hpdprod : p ∣ (X-1)*(X+1) := by
      rw [hprod]
      exact dvd_mul_of_dvd_left hpd (Y^2)
    rcases hpr.dvd_mul.mp hpdprod with hpl | hpright
    · have hp2 : p^2 ∣ X-1 := hleft p (Nat.mem_primeFactors.mpr ⟨hpr,hpl,by omega⟩)
      by_contra hnYmem
      have hnYdvd : ¬ p ∣ Y := by
        intro pd
        exact hnYmem (Nat.mem_primeFactors.mpr ⟨hpr,pd,by omega⟩)
      have hp2prod : p^2 ∣ d*Y^2 := by
        rw [← hprod]
        exact dvd_mul_of_dvd_left hp2 _
      have bad := (((hpr.coprime_iff_not_dvd.mpr hnYdvd).pow_left 2).pow_right 2).dvd_of_dvd_mul_right hp2prod
      rw [pow_two] at bad
      exact (Nat.squarefree_iff_prime_squarefree.mp sf p hpr) bad
    · have hp2 : p^2 ∣ X+1 := hright p (Nat.mem_primeFactors.mpr ⟨hpr,hpright,by omega⟩)
      by_contra hnYmem
      have hnYdvd : ¬ p ∣ Y := by
        intro pd
        exact hnYmem (Nat.mem_primeFactors.mpr ⟨hpr,pd,by omega⟩)
      have hp2prod : p^2 ∣ d*Y^2 := by
        rw [← hprod]
        exact dvd_mul_of_dvd_right hp2 _
      have bad := (((hpr.coprime_iff_not_dvd.mpr hnYdvd).pow_left 2).pow_right 2).dvd_of_dvd_mul_right hp2prod
      rw [pow_two] at bad
      exact (Nat.squarefree_iff_prime_squarefree.mp sf p hpr) bad
  have w := Finset.prod_dvd_prod_of_subset _ _ id hsubset
  simp only [id,Nat.prod_primeFactors_of_squarefree sf] at w
  exact w.trans (Nat.prod_primeFactors_dvd Y)

-- Packaging the discriminant divisibility into the zero-energy reduction.
-- Any zero-energy state forces the squarefree discriminant to divide the second
-- Pell coordinate, and when the Pell index is one the coordinate is the
-- fundamental solution itself, so d divides b there as well.
theorem zeroEnergyDiscDividesY (zero : MinEnergy 0) :
    ∃ X d Y a b m : ℕ, 100000000 ≤ X ∧ Triple X ∧
      Squarefree d ∧ d%8 = 7 ∧ X^2 = d*Y^2+1 ∧ d ∣ Y ∧
      a^2 = d*b^2+1 ∧ 0 < b ∧ Odd m ∧ pellPower d a b m = (X,Y) ∧
      (m = 1 → d ∣ b) := by
  obtain ⟨X,d,Y,a,b,m,hX,hT,_,_,hsf,hres,unit,hu,hb,_,ho,_,power,_,_⟩ :=
    zeroReduction zero
  have hx1 : X - 1 + 1 = X := by omega
  have hx2 : X - 1 + 2 = X + 1 := by omega
  have h4 : 4 ∣ X := by
    have mm := (middle (n := X-1) hT.1 (by rw [hx1]; exact hT.2.1)
      (by rw [hx2]; exact hT.2.2)).2
    rw [hx1] at mm
    exact mm
  have hdvd : d ∣ Y := squarefreeDiscDividesY unit hsf h4 hT.1 hT.2.2
  refine ⟨X,d,Y,a,b,m,hX,hT,hsf,hres,unit,hdvd,hu,hb,ho,power,?_⟩
  rintro rfl
  have hp : pellPower d a b 1 = (a,b) := by simp [pellPower]
  have hY : Y = b := (Prod.mk.inj (hp.symm.trans power)).2.symm
  rw [← hY]
  exact hdvd

-- The discriminant divisibility turns into a concrete size bound: the second
-- Pell coordinate is at least the discriminant, hence at least seven.  In the
-- hard branch (Pell index one) this bounds the fundamental solution away from
-- all degenerate small cases.
theorem zeroEnergyFundamentalLowerBound (zero : MinEnergy 0) :
    ∃ X d Y a b m : ℕ, 100000000 ≤ X ∧ Triple X ∧
      Squarefree d ∧ d%8 = 7 ∧ X^2 = d*Y^2+1 ∧ 7 ≤ Y ∧
      a^2 = d*b^2+1 ∧ 0 < b ∧ pellPower d a b m = (X,Y) ∧
      (m = 1 → 7 ≤ b ∧ d ∣ b) := by
  obtain ⟨X,d,Y,a,b,m,hX,hT,hsf,hres,unit,hdvd,hu,hb,_,power,hard⟩ :=
    zeroEnergyDiscDividesY zero
  have hd7 : 7 ≤ d := by omega
  have hY0 : 0 < Y := by
    by_contra hz
    have hY' : Y = 0 := by omega
    subst Y
    have hsq : X ^ 2 = 1 := by simpa using unit
    have hX1 : X = 1 := (Nat.pow_eq_one.mp hsq).resolve_right (by decide)
    omega
  have hY7 : 7 ≤ Y := le_trans hd7 (Nat.le_of_dvd hY0 hdvd)
  refine ⟨X,d,Y,a,b,m,hX,hT,hsf,hres,unit,hY7,hu,hb,power,?_⟩
  intro hm
  exact ⟨le_trans hd7 (Nat.le_of_dvd hb (hard hm)), hard hm⟩

-- The divisibility d ∣ Y upgrades the endpoint restrictions from squares to
-- cubes: writing Y = d*t gives X^2 - 1 = d^3*t^2, and since d is odd the two
-- endpoints X-1 and X+1 cannot both carry any prime factor of d.  So every prime
-- factor of the discriminant divides one endpoint to at least the third power.
theorem discCubeSplits {X d Y : ℕ} (unit : X^2 = d*Y^2+1) (hdvd : d ∣ Y)
    (hdodd : d%8 = 7) (four : 4 ∣ X) :
    ∀ p ∈ d.primeFactors, p^3 ∣ X-1 ∨ p^3 ∣ X+1 := by
  intro p hp
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨t,ht⟩ := hdvd
  have xp : 1 ≤ X := by
    rcases four with ⟨k,hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · have hX0 : X = 0 := by simpa using hk
      have hsq0 : X^2 = 0 := by rw [hX0]; simp
      omega
    · omega
  have hfac : (X-1)*(X+1) = d^3*t^2 := by
    have h1 : X^2 = (X-1)*(X+1)+1 := by nlinarith [Nat.sub_add_cancel xp]
    have h2 : X^2 = d^3*t^2+1 := by rw [unit, ht]; ring
    omega
  have h3 : p^3 ∣ (X-1)*(X+1) := by
    rw [hfac]
    exact (pow_dvd_pow_of_dvd hpd 3).mul_right (t^2)
  have hodd : p ≠ 2 := by
    intro h2
    subst h2
    have : 2 ∣ d := hpd
    omega
  have hnotboth : ¬ (p ∣ X-1 ∧ p ∣ X+1) := by
    rintro ⟨hl,hr⟩
    have hsub : (X+1)-(X-1) = 2 := by omega
    have hp2 : p ∣ 2 := by rw [← hsub]; exact Nat.dvd_sub hr hl
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    have hgt : 1 < p := hpr.one_lt
    omega
  by_cases hpl : p ∣ X-1
  · left
    have hnpr : ¬ p ∣ X+1 := fun h => hnotboth ⟨hpl, h⟩
    have hcop : Nat.Coprime (p^3) (X+1) := (hpr.coprime_iff_not_dvd.mpr hnpr).pow_left 3
    have h3' : p^3 ∣ (X+1)*(X-1) := by rw [mul_comm]; exact h3
    exact hcop.dvd_of_dvd_mul_left h3'
  · right
    have hcop : Nat.Coprime (p^3) (X-1) := (hpr.coprime_iff_not_dvd.mpr hpl).pow_left 3
    have h3' : p^3 ∣ (X-1)*(X+1) := h3
    exact hcop.dvd_of_dvd_mul_left h3'

-- Packaging the cube splitting into the zero-energy reduction, including the
-- hard branch where the Pell index is one.
theorem zeroEnergyCubeSplits (zero : MinEnergy 0) :
    ∃ X d Y a b m : ℕ, 100000000 ≤ X ∧ Triple X ∧
      Squarefree d ∧ d%8 = 7 ∧ X^2 = d*Y^2+1 ∧ d ∣ Y ∧
      (∀ p ∈ d.primeFactors, p^3 ∣ X-1 ∨ p^3 ∣ X+1) ∧
      a^2 = d*b^2+1 ∧ 0 < b ∧ Odd m ∧ pellPower d a b m = (X,Y) ∧
      (m = 1 → d ∣ b ∧ 7 ≤ b) := by
  obtain ⟨X,d,Y,a,b,m,hX,hT,hsf,hres,unit,hdvd,hu,hb,ho,power,hard⟩ :=
    zeroEnergyDiscDividesY zero
  have hx1 : X - 1 + 1 = X := by omega
  have hx2 : X - 1 + 2 = X + 1 := by omega
  have h4 : 4 ∣ X := by
    have mm := (middle (n := X-1) hT.1 (by rw [hx1]; exact hT.2.1)
      (by rw [hx2]; exact hT.2.2)).2
    rw [hx1] at mm
    exact mm
  have hcube := discCubeSplits unit hdvd hres h4
  refine ⟨X,d,Y,a,b,m,hX,hT,hsf,hres,unit,hdvd,hcube,hu,hb,ho,power,?_⟩
  intro hm
  have hb7 : 7 ≤ b := le_trans (by omega : 7 ≤ d) (Nat.le_of_dvd hb (hard hm))
  exact ⟨hard hm, hb7⟩

-- When the Pell index is one and d divides the fundamental second coordinate,
-- the fundamental point (a,b) also solves the Pell equation for d^3, with
-- second coordinate b/d.  This is a strong structural restriction on the hard
-- branch: the two Pell curves d and d^3 share their fundamental point.
theorem fundamentalRecoversCube {d a b : ℕ} (sf : Squarefree d) (hb : 0 < b)
    (unit : a^2 = d*b^2+1) (dvd : d ∣ b) :
    ∃ t : ℕ, b = d*t ∧ a^2 = d^3*t^2+1 := by
  obtain ⟨t, ht⟩ := dvd
  refine ⟨t, ht, ?_⟩
  rw [ht] at unit
  rw [unit]
  ring

-- The restriction survives at the zero-energy minimum: in the m=1 branch the
-- discriminant divides the fundamental coordinate, hence the fundamental point
-- also solves the cubic Pell equation.
theorem zeroEnergyCubeFundamental (zero : MinEnergy 0) :
    ∃ X d Y a b m : ℕ, 100000000 ≤ X ∧ Triple X ∧
      Squarefree d ∧ d%8 = 7 ∧ X^2 = d*Y^2+1 ∧ d ∣ Y ∧
      a^2 = d*b^2+1 ∧ 0 < b ∧ pellPower d a b m = (X,Y) ∧
      (m = 1 → ∃ t : ℕ, b = d*t ∧ a^2 = d^3*t^2+1) := by
  obtain ⟨X,d,Y,a,b,m,hX,hT,hsf,hres,unit,hdvd,hu,hb,_,power,_⟩ :=
    zeroEnergyDiscDividesY zero
  refine ⟨X,d,Y,a,b,m,hX,hT,hsf,hres,unit,hdvd,hu,hb,power,?_⟩
  intro hm
  have hbY : Y = b := by
    have hp : pellPower d a b 1 = (a,b) := by simp [pellPower]
    rw [hm] at power
    exact (Prod.mk.inj (hp.symm.trans power)).2.symm
  have dvd_b : d ∣ b := by rw [← hbY]; exact hdvd
  exact fundamentalRecoversCube hsf hb hu dvd_b

/-! ## 008. The extremal set of the energy functional -/

-- The offsets of energy two are exactly the six units of the Eisenstein norm.
private lemma eisenstein_one (a b : ℤ) (h : a^2+a*b+b^2 = 1) :
    (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = -1 ∧ b = 1) ∨
    (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = -1) ∨ (a = 1 ∧ b = -1) := by
  have h2 : (2*a+b)^2+3*b^2 = 4 := by linear_combination 4*h
  have hb3 : 3*b^2 ≤ 4 := by linarith [h2, sq_nonneg (2*a+b)]
  have hb : b^2 ≤ 1 := by omega
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg (b-1)]
  have hb2 : -1 ≤ b := by nlinarith [sq_nonneg (b+1)]
  have ha3 : (2*a+b)^2 ≤ 4 := by linarith [h2, sq_nonneg b]
  have haU : 2*a+b ≤ 2 := by nlinarith [ha3, sq_nonneg (2*a+b-2)]
  have haL : -2 ≤ 2*a+b := by nlinarith [ha3, sq_nonneg (2*a+b+2)]
  have ha1 : a ≤ 1 := by omega
  have ha2 : -1 ≤ a := by omega
  interval_cases a <;> interval_cases b <;> omega

private lemma energyTwo_mp (x y z : ℕ) (h : energy x y z = 2) :
    (y = x ∧ z = y+1) ∨ (y = x+1 ∧ z = y) ∨ (y = x ∧ z = y+2) ∨
    (y = x+2 ∧ z = y) ∨ (y = x+2 ∧ z = y+1) ∨ (y = x+1 ∧ z = y+2) := by
  have e : energy x y z =
      2*(((x:ℤ)-y+1)^2+((x:ℤ)-y+1)*((y:ℤ)-z+1)+((y:ℤ)-z+1)^2) := by
    unfold energy; ring
  have h1 : ((x:ℤ)-y+1)^2+((x:ℤ)-y+1)*((y:ℤ)-z+1)+((y:ℤ)-z+1)^2 = 1 := by
    linarith [e, h]
  rcases eisenstein_one ((x:ℤ)-y+1) ((y:ℤ)-z+1) h1 with
    ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega

-- Energy two is the gap ladder next to contact: two entries coincide and the
-- third differs by one or two, or the three are distinct with gaps one and two.
theorem energyTwo (x y z : ℕ) :
    energy x y z = 2 ↔
      (y = x ∧ z = y+1) ∨ (y = x+1 ∧ z = y) ∨ (y = x ∧ z = y+2) ∨
      (y = x+2 ∧ z = y) ∨ (y = x+2 ∧ z = y+1) ∨ (y = x+1 ∧ z = y+2) := by
  constructor
  · exact energyTwo_mp x y z
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
      (unfold energy; push_cast; ring)

-- Every consecutive powerful pair produces two admissible triples of energy two,
-- and every powerful pair at distance two produces two more. These are the
-- configurations that any argument excluding zero energy must not exclude.
theorem energyTwo_of_pair {u : ℕ} (hu : 1 < u) (h0 : Powerful u) (h1 : Powerful (u+1)) :
    admissible u u (u+1) ∧ energy u u (u+1) = 2 ∧
    admissible u (u+1) (u+1) ∧ energy u (u+1) (u+1) = 2 := by
  refine ⟨⟨by omega,by omega,by omega,h0,h0,h1⟩,?_,⟨by omega,by omega,by omega,h0,h1,h1⟩,?_⟩
  · unfold energy; push_cast; ring
  · unfold energy; push_cast; ring

theorem energyTwo_of_gap2 {u : ℕ} (hu : 1 < u) (h0 : Powerful u) (h2 : Powerful (u+2)) :
    admissible u u (u+2) ∧ energy u u (u+2) = 2 ∧
    admissible u (u+2) (u+2) ∧ energy u (u+2) (u+2) = 2 := by
  refine ⟨⟨by omega,by omega,by omega,h0,h0,h2⟩,?_,⟨by omega,by omega,by omega,h0,h2,h2⟩,?_⟩
  · unfold energy; push_cast; ring
  · unfold energy; push_cast; ring

-- The sharp form: no triple exists exactly when no consecutive powerful pair has
-- a powerful successor.
theorem triple_iff_pair (u : ℕ) : Triple (u+1) ↔ Powerful u ∧ Powerful (u+1) ∧ Powerful (u+2) := by
  unfold Triple
  simp

theorem noTriple_iff_noPairSucc :
    (¬ ∃ X, 1 < X ∧ Triple X) ↔
      ∀ u, 1 < u → Powerful u → Powerful (u+1) → ¬ Powerful (u+2) := by
  constructor
  · intro h u hu h0 h1 h2
    exact h ⟨u+1, by omega, (triple_iff_pair u).mpr ⟨h0,h1,h2⟩⟩
  · rintro h ⟨X, hX, hT⟩
    by_cases h2 : 2 < X
    · obtain ⟨h0,h1,h3⟩ := hT
      have k := h (X-1) (by omega) h0
      have e1 : X-1+1 = X := by omega
      have e2 : X-1+2 = X+1 := by omega
      rw [e1, e2] at k
      exact k h1 h3
    · have eX : X = 2 := by omega
      subst eX
      obtain ⟨_,h1,_⟩ := hT
      have hnot : ¬ Powerful 2 := by
        intro hp
        have mem : 2 ∈ (2:ℕ).primeFactors := by
          rw [Nat.mem_primeFactors]
          exact ⟨by decide, by decide, by decide⟩
        exact absurd (hp 2 mem) (by decide)
      exact hnot h1

/-! ## 009. The contact normal form without minimality -/

-- `squareCube` with the squarefreeness of the cube part exposed.  The proof is
-- the proof of `squareCube`; only the statement is strengthened.
theorem squareCubeSquarefree {n : ℕ} (hn : 0 < n) (h : Powerful n) :
    ∃ d u : ℕ, Squarefree d ∧ 0 < d ∧ 0 < u ∧ n = u^2*d^3 := by
  obtain ⟨a, ha⟩ := rad_sq_dvd h
  obtain ⟨b,d,hb,hs⟩ := exists_sq_mul_squarefree a
  have hd : d ∣ n := by rw [ha, ← hb]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hr : d ∣ rad n := by
    have hm := Nat.primeFactors_mono hd hn.ne'
    have hh := Finset.prod_dvd_prod_of_subset _ _ id hm
    simpa [rad, id, Nat.prod_primeFactors_of_squarefree hs] using hh
  obtain ⟨t,ht⟩ := hr
  have eq : n = (t*b)^2*d^3 := by rw [ha, ht, ← hb]; ring
  exact ⟨d,t*b,hs,Nat.pos_of_ne_zero hs.ne_zero, Nat.pos_of_ne_zero (by
    intro h0; rw [h0] at eq; simp at eq; omega),eq⟩

-- A contact triple splits its two endpoints into coprime cube parts, the two
-- parts differ by two, and their residues modulo eight are forced: either the
-- lower cube part is 3 mod 8 and the upper one 5 mod 8, or they are 7 and 1.
theorem contactCubeParts {X : ℕ} (hX : 1 < X) (big : Triple X) :
    ∃ a b s t : ℕ, X-1 = s^2*a^3 ∧ X+1 = t^2*b^3 ∧ Squarefree a ∧ Squarefree b ∧
      Nat.Coprime a b ∧ b^3*t^2 = a^3*s^2+2 ∧
      ((a%8 = 3 ∧ b%8 = 5) ∨ (a%8 = 7 ∧ b%8 = 1)) := by
  have h1 : 1 ≤ X := by omega
  obtain ⟨_,h4⟩ := middle (n := X-1) big.1
    (by rw [Nat.sub_add_cancel h1]; exact big.2.1)
    (by rw [show X-1+2 = X+1 by omega]; exact big.2.2)
  rw [Nat.sub_add_cancel h1] at h4
  have heven : X % 2 = 0 := by omega
  obtain ⟨a,s,ha,_,_,hleft⟩ := squareCubeSquarefree (by omega : 0 < X-1) big.1
  obtain ⟨b,t,hb,_,_,hright⟩ := squareCubeSquarefree (by omega : 0 < X+1) big.2.2
  have hcop : Nat.Coprime (X-1) (X+1) := by
    rw [show X+1 = (X-1)+2 by omega]
    exact Nat.coprime_self_add_right.mpr
      (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
  have hadvd : a ∣ X-1 := ⟨s^2*a^2, by rw [hleft]; ring⟩
  have hbdvd : b ∣ X+1 := ⟨t^2*b^2, by rw [hright]; ring⟩
  have hab : Nat.Coprime a b := hcop.of_dvd hadvd hbdvd
  have hres1 : (X-1)%8 = a%8 :=
    residue (m := X-1) (r := s*a) (k := a) (by rw [hleft]; ring) (by omega)
  have hres2 : (X+1)%8 = b%8 :=
    residue (m := X+1) (r := t*b) (k := b) (by rw [hright]; ring) (by omega)
  have hdich : (a%8 = 3 ∧ b%8 = 5) ∨ (a%8 = 7 ∧ b%8 = 1) := by
    rcases h4 with ⟨k,hk⟩
    rcases (show X%8 = 0 ∨ X%8 = 4 by omega) with hX8 | hX8
    · right
      exact ⟨by omega, by omega⟩
    · left
      exact ⟨by omega, by omega⟩
  refine ⟨a,b,s,t,hleft,hright,ha,hb,hab,?_,hdich⟩
  have hfac : X+1 = (X-1)+2 := by omega
  rw [hleft, hright] at hfac
  linear_combination hfac

-- The Pell normal form of a contact triple, with no minimality hypothesis:
-- a squarefree discriminant congruent to 7 mod 8, dividing the second coordinate.
theorem contactNormalForm {X : ℕ} (hX : 1 < X) (big : Triple X) :
    ∃ d Y : ℕ, Squarefree d ∧ d%8 = 7 ∧ X^2 = d*Y^2+1 ∧ d ∣ Y := by
  obtain ⟨a,b,s,t,hleft,hright,ha,hb,hab,_,hdich⟩ := contactCubeParts hX big
  refine ⟨a*b, a*b*s*t, (Nat.squarefree_mul hab).mpr ⟨ha,hb⟩, ?_, ?_, ?_⟩
  · rw [Nat.mul_mod]
    rcases hdich with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2]
  · have hX2 : X^2 = (X-1)*(X+1)+1 := by
      nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ X)]
    rw [hX2, hleft, hright]
    ring
  · exact ⟨s*t, by ring⟩

-- The cube splitting of the discriminant also needs no minimality.
theorem contactCubeSplits {X : ℕ} (hX : 1 < X) (big : Triple X) :
    ∃ d Y : ℕ, Squarefree d ∧ d%8 = 7 ∧ X^2 = d*Y^2+1 ∧ d ∣ Y ∧
      ∀ p ∈ d.primeFactors, p^3 ∣ X-1 ∨ p^3 ∣ X+1 := by
  obtain ⟨d,Y,hsf,hres,unit,hdvd⟩ := contactNormalForm hX big
  have h1 : 1 ≤ X := by omega
  obtain ⟨_,h4⟩ := middle (n := X-1) big.1
    (by rw [Nat.sub_add_cancel h1]; exact big.2.1)
    (by rw [show X-1+2 = X+1 by omega]; exact big.2.2)
  rw [Nat.sub_add_cancel h1] at h4
  exact ⟨d,Y,hsf,hres,unit,hdvd, discCubeSplits unit hdvd hres h4⟩

-- The lower endpoint of a contact triple is never a square.
theorem contactLeftNotSquare {X : ℕ} (hX : 1 < X) (big : Triple X) (r : ℕ)
    (hr : X-1 = r^2) : False := by
  have h1 : 1 ≤ X := by omega
  obtain ⟨_,h4⟩ := middle (n := X-1) big.1
    (by rw [Nat.sub_add_cancel h1]; exact big.2.1)
    (by rw [show X-1+2 = X+1 by omega]; exact big.2.2)
  rw [Nat.sub_add_cancel h1] at h4
  have hodd : (X-1)%2 = 1 := by omega
  have hodd' : r^2%2 = 1 := by rw [← hr]; exact hodd
  have hsq : (X-1)%8 = 1 := by
    rw [hr]
    have h := residue (m := r^2) (r := r) (k := 1) (by ring) hodd'
    omega
  rcases h4 with ⟨k,hk⟩
  omega

-- The sharp form of the remaining task: no triple exists exactly when no triple
-- admits the normal form.
theorem noTriple_iff_noContactNormalForm :
    (¬ ∃ X, 1 < X ∧ Triple X) ↔
    (∀ X d Y : ℕ, 1 < X → Triple X → Squarefree d → d%8 = 7 → X^2 = d*Y^2+1 → d ∣ Y → False) := by
  constructor
  · rintro h X d Y hX big _ _ _ _
    exact h ⟨X, hX, big⟩
  · rintro h ⟨X, hX, big⟩
    obtain ⟨d,Y,hsf,hres,unit,hdvd⟩ := contactNormalForm hX big
    exact h X d Y hX big hsf hres unit hdvd

theorem deltaTwo_of_noContactNormalForm
    (h : ∀ X d Y : ℕ, 1 < X → Triple X → Squarefree d → d%8 = 7 → X^2 = d*Y^2+1 → d ∣ Y → False) :
    MinEnergy 2 := deltaTwo.mpr (noTriple_iff_noContactNormalForm.mpr h)

/-! ## 010. The contact triple lies on the Pell orbit -/

-- The normal form of entry 009 puts the middle term on the orbit of the
-- fundamental solution, with no minimality hypothesis: the index is odd, the
-- fundamental first coordinate is divisible by four, the fundamental second
-- coordinate is odd, and the discriminant divides the product of the index and
-- that second coordinate.
theorem contactOrbit {X : ℕ} (hX : 1 < X) (big : Triple X) :
    ∃ d Y a b m : ℕ, Squarefree d ∧ d%8 = 7 ∧ X^2 = d*Y^2+1 ∧ d ∣ Y ∧
      1 < a ∧ 0 < b ∧ Odd b ∧ a^2 = d*b^2+1 ∧
      (∀ x y : ℕ, 0 < y → x^2 = d*y^2+1 → b ≤ y) ∧
      pellPower d a b m = (X,Y) ∧ Odd m ∧ 4 ∣ a ∧ d ∣ m*b := by
  classical
  obtain ⟨d,Y,hsf,hres,unit,hdvd⟩ := contactNormalForm hX big
  have h1 : 1 ≤ X := by omega
  obtain ⟨_,h4⟩ := middle (n := X-1) big.1
    (by rw [Nat.sub_add_cancel h1]; exact big.2.1)
    (by rw [show X-1+2 = X+1 by omega]; exact big.2.2)
  rw [Nat.sub_add_cancel h1] at h4
  have hd1 : 1 < d := by omega
  have hY0 : 0 < Y := by
    by_contra hz
    have hY' : Y = 0 := by omega
    rw [hY'] at unit
    have hsq : X^2 = 1 := by simpa using unit
    have hX1 : X = 1 := (Nat.pow_eq_one.mp hsq).resolve_right (by decide)
    omega
  have ex : ∃ y : ℕ, 0 < y ∧ ∃ x : ℕ, x^2 = d*y^2+1 := ⟨Y,hY0,X,unit⟩
  let b := Nat.find ex
  obtain ⟨hb,a,hu⟩ := Nat.find_spec ex
  have minB : ∀ x y : ℕ, 0 < y → x^2 = d*y^2+1 → b ≤ y :=
    fun x y pos h => Nat.find_min' ex ⟨pos,x,h⟩
  have ha : 1 < a := by nlinarith [Nat.mul_pos (show 0 < d by omega) (pow_pos hb 2)]
  have small : ∀ x : Fin a, ∀ y : Fin b, x.val^2 = d*y.val^2+1 → y.val = 0 := by
    intro x y h
    by_contra hy
    exact (Nat.not_le_of_gt y.isLt) (minB _ _ (Nat.pos_of_ne_zero hy) h)
  obtain ⟨m,hm,hgcd⟩ := forcedPell d a b hd1 hb hu small X Y unit
  have par := axisParity hu hm h4
  have hbodd : Odd b := by
    rw [Nat.odd_iff]
    by_contra h
    obtain ⟨k,hk⟩ : ∃ k, b = 2*k := ⟨b/2, by omega⟩
    have hsq : b^2 = 4*k^2 := by rw [hk]; ring
    have heq : a^2 = 4*(d*k^2)+1 := by rw [hu, hsq]; ring
    have h16 : 16 ∣ a^2 := by simpa using pow_dvd_pow_of_dvd par.2 2
    omega
  refine ⟨d,Y,a,b,m,hsf,hres,unit,hdvd,ha,hb,hbodd,hu,minB,hm,par.1,par.2,?_⟩
  have hgd : Nat.gcd d Y = d := Nat.gcd_eq_left hdvd
  rw [hgd] at hgcd
  exact hgcd

-- The middle term also solves the Pell equation for the cube of the
-- discriminant, with second coordinate s*t.
theorem contactCubePell {X : ℕ} (hX : 1 < X) (big : Triple X) :
    ∃ d s t : ℕ, Squarefree d ∧ d%8 = 7 ∧ X^2 = d^3*(s*t)^2+1 := by
  obtain ⟨a,b,s,t,hleft,hright,ha,hb,hab,_,hdich⟩ := contactCubeParts hX big
  refine ⟨a*b, s, t, (Nat.squarefree_mul hab).mpr ⟨ha,hb⟩, ?_, ?_⟩
  · rw [Nat.mul_mod]
    rcases hdich with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2]
  · have hX2 : X^2 = (X-1)*(X+1)+1 := by
      nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ X)]
    rw [hX2, hleft, hright]
    ring

-- The upper endpoint may be a square, but only in the case 8 ∣ X.
theorem contactRightSquare {X : ℕ} (hX : 1 < X) (big : Triple X) (r : ℕ)
    (hr : X+1 = r^2) : 8 ∣ X := by
  have h1 : 1 ≤ X := by omega
  obtain ⟨_,h4⟩ := middle (n := X-1) big.1
    (by rw [Nat.sub_add_cancel h1]; exact big.2.1)
    (by rw [show X-1+2 = X+1 by omega]; exact big.2.2)
  rw [Nat.sub_add_cancel h1] at h4
  have hodd : (X+1)%2 = 1 := by omega
  have hodd' : r^2%2 = 1 := by rw [← hr]; exact hodd
  have hsq : (X+1)%8 = 1 := by
    rw [hr]
    have h := residue (m := r^2) (r := r) (k := 1) (by ring) hodd'
    omega
  rcases h4 with ⟨k,hk⟩
  omega

/-! ## 011. The spectrum of the energy functional -/

/-- The norm form `a^2+ab+b^2` of the Eisenstein integers. -/
def loeschian (a b : ℤ) : ℤ := a^2+a*b+b^2

-- The energy of a triple is twice the Eisenstein norm of its two offsets.
theorem energyLoeschian (x y z : ℕ) :
    energy x y z = 2*loeschian ((x:ℤ)-y+1) ((y:ℤ)-z+1) := by
  unfold energy loeschian
  ring

theorem loeschian_nonneg (a b : ℤ) : 0 ≤ loeschian a b := by
  unfold loeschian
  have e : 2*(a^2+a*b+b^2) = (a+b)^2+a^2+b^2 := by ring
  have h1 : 0 ≤ (a+b)^2 := sq_nonneg _
  have h2 : 0 ≤ a^2 := sq_nonneg _
  have h3 : 0 ≤ b^2 := sq_nonneg _
  linarith

-- The ground state of the norm form is non-degenerate.
theorem loeschian_zero (a b : ℤ) : loeschian a b = 0 ↔ a = 0 ∧ b = 0 := by
  unfold loeschian
  constructor
  · intro h
    have e : 2*(a^2+a*b+b^2) = (a+b)^2+a^2+b^2 := by ring
    have h1 : 0 ≤ (a+b)^2 := sq_nonneg _
    have h2 : 0 ≤ a^2 := sq_nonneg _
    have h3 : 0 ≤ b^2 := sq_nonneg _
    have ha : a^2 = 0 := by linarith
    have hb : b^2 = 0 := by linarith
    have ha' : a*a = 0 := by rw [← sq]; exact ha
    have hb' : b*b = 0 := by rw [← sq]; exact hb
    exact ⟨mul_self_eq_zero.mp ha', mul_self_eq_zero.mp hb'⟩
  · rintro ⟨rfl,rfl⟩
    ring

theorem energyEven (x y z : ℕ) : Even (energy x y z) := by
  rw [energyLoeschian]
  exact ⟨loeschian ((x:ℤ)-y+1) ((y:ℤ)-z+1), by ring⟩

-- The full spectrum: a value is an energy of some triple exactly when it is
-- twice a value of the Eisenstein norm form.
theorem energySpectrum (n : ℤ) :
    (∃ x y z : ℕ, energy x y z = n) ↔ ∃ a b : ℤ, n = 2*loeschian a b := by
  constructor
  · rintro ⟨x,y,z,rfl⟩
    exact ⟨(x:ℤ)-y+1, (y:ℤ)-z+1, energyLoeschian x y z⟩
  · rintro ⟨a,b,rfl⟩
    obtain ⟨x,y,z,hx,hy⟩ : ∃ x y z : ℕ, (x:ℤ)-y+1 = a ∧ (y:ℤ)-z+1 = b := by
      let m : ℤ := max 0 (max (1-a) (b-1))
      let y : ℕ := m.toNat
      have hym : (y:ℤ) = m := Int.toNat_of_nonneg (le_max_left 0 _)
      have hya : 1 - a ≤ (y:ℤ) := by
        rw [hym]
        exact le_trans (le_max_left (1-a) (b-1)) (le_max_right 0 (max (1-a) (b-1)))
      have hyb : b - 1 ≤ (y:ℤ) := by
        rw [hym]
        exact le_trans (le_max_right (1-a) (b-1)) (le_max_right 0 (max (1-a) (b-1)))
      let x : ℕ := (a + (y:ℤ) - 1).toNat
      have hx0 : 0 ≤ a + (y:ℤ) - 1 := by linarith
      have hxx : (x:ℤ) = a + (y:ℤ) - 1 := Int.toNat_of_nonneg hx0
      let z : ℕ := ((y:ℤ) + 1 - b).toNat
      have hz0 : 0 ≤ (y:ℤ) + 1 - b := by linarith
      have hzz : (z:ℤ) = (y:ℤ) + 1 - b := Int.toNat_of_nonneg hz0
      exact ⟨x,y,z,by linarith,by linarith⟩
    refine ⟨x,y,z,?_⟩
    rw [energyLoeschian, hx, hy]

-- The first excited state is occupied by the admissible spectrum.
theorem admissibleEnergyTwo : ∃ x y z, admissible x y z ∧ energy x y z = 2 :=
  ⟨8,9,9,⟨by decide,by decide,by decide,powerIsPowerful 2 3 (by decide),
    powerIsPowerful 3 2 le_rfl,powerIsPowerful 3 2 le_rfl⟩,by decide⟩

-- The ground state is occupied exactly when a triple of consecutive powerful
-- numbers exists.
theorem admissibleZero_iff_triple :
    (∃ x y z, admissible x y z ∧ energy x y z = 0) ↔ ∃ X, 1 < X ∧ Triple X := by
  constructor
  · rintro ⟨x,y,z,⟨hx,_,_,h,i,j⟩,e⟩
    obtain ⟨rfl,rfl⟩ := (energyContact _ _ _).mp e
    exact ⟨x+1,by omega,by simpa using h,i,j⟩
  · rintro ⟨X,hX,hT⟩
    obtain ⟨h0,h1,h2⟩ := hT
    refine ⟨X-1,X,X+1,⟨by omega,by omega,by omega,h0,h1,h2⟩,?_⟩
    rw [energyContact]
    exact ⟨by omega,by omega⟩

theorem minEnergyTwo_iff_noAdmissibleZero :
    MinEnergy 2 ↔ ¬ ∃ x y z, admissible x y z ∧ energy x y z = 0 := by
  rw [deltaTwo, admissibleZero_iff_triple]

-- The admissible spectrum contains the first excited state and has no level
-- strictly between the ground state and it.
theorem admissibleSpectrum : (∃ x y z, admissible x y z ∧ energy x y z = 2) ∧
    (∀ x y z, admissible x y z → energy x y z = 0 ∨ 2 ≤ energy x y z) :=
  ⟨admissibleEnergyTwo, fun x y z _ => energyGap x y z⟩

/-! ## 012. Interfacing with a certified finite search -/

-- A center is the same thing as a distance-2 pair of powerful numbers whose
-- middle term is powerful.  This is the shape a certified enumeration of
-- distance-2 pairs produces.
theorem triple_iff_gapPairWithMiddle (X : ℕ) :
    Triple X ↔ Powerful (X-1) ∧ Powerful (X+1) ∧ Powerful X := by
  constructor
  · rintro ⟨h0,h1,h2⟩
    exact ⟨h0,h2,h1⟩
  · rintro ⟨h0,h2,h1⟩
    exact ⟨h0,h1,h2⟩

-- A prime dividing one of the three terms exactly once kills the center.  This is
-- the general form of the explicit non-powerfulness witnesses used by a
-- certified enumeration.
theorem notTriple_of_witness {X : ℕ} (hX : 1 < X) {p : ℕ} (hp : p.Prime)
    (hw : (p ∣ X-1 ∧ ¬ p^2 ∣ X-1) ∨ (p ∣ X ∧ ¬ p^2 ∣ X) ∨ (p ∣ X+1 ∧ ¬ p^2 ∣ X+1)) :
    ¬ Triple X := by
  rintro ⟨h0,h1,h2⟩
  rcases hw with ⟨hd,hn⟩ | ⟨hd,hn⟩ | ⟨hd,hn⟩
  · exact hn (h0 p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))
  · exact hn (h1 p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))
  · exact hn (h2 p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))

-- The smallest distance-2 pair of powerful numbers, with its middle term killed
-- by the witness 13.
theorem gapPair_25_27 : Powerful 25 ∧ Powerful 27 :=
  ⟨powerIsPowerful 5 2 le_rfl, powerIsPowerful 3 3 (by decide)⟩

theorem notTriple_26 : ¬ Triple 26 :=
  notTriple_of_witness (by decide) (p := 13) (by decide)
    (Or.inr (Or.inl ⟨by decide,by decide⟩))

-- If every distance-2 pair of powerful numbers has a non-powerful middle term,
-- then no triple exists.
theorem noTriple_of_noGapPair
    (h : ∀ n : ℕ, Powerful n → Powerful (n+2) → ¬ Powerful (n+1)) :
    ¬ ∃ X, 1 < X ∧ Triple X := by
  rintro ⟨X,hX,big⟩
  have e1 : X-1+2 = X+1 := by omega
  have e2 : X-1+1 = X := by omega
  exact h (X-1) big.1 (e1 ▸ big.2.2) (e2 ▸ big.2.1)

theorem deltaTwo_of_noGapPair
    (h : ∀ n : ℕ, Powerful n → Powerful (n+2) → ¬ Powerful (n+1)) :
    MinEnergy 2 := deltaTwo.mpr (noTriple_of_noGapPair h)

-- The bounded form: a certified check of the distance-2 pairs below `B` rules out
-- every center up to `B`.
theorem noTriple_le_of_noGapPair (B : ℕ)
    (h : ∀ n < B, Powerful n → Powerful (n+2) → ¬ Powerful (n+1)) :
    ∀ X, 1 < X → X ≤ B → ¬ Triple X := by
  intro X hX hB big
  have e1 : X-1+2 = X+1 := by omega
  have e2 : X-1+1 = X := by omega
  exact h (X-1) (by omega) big.1 (e1 ▸ big.2.2) (e2 ▸ big.2.1)

-- The discriminant of the normal form is bounded by the center: `d^3 < X^2`.
theorem discCube_lt_of_normalForm {X d Y : ℕ} (hX : 1 < X) (unit : X^2 = d*Y^2+1)
    (hdvd : d ∣ Y) : d^3 < X^2 := by
  have hY0 : 0 < Y := by
    by_contra hz
    have hY' : Y = 0 := by omega
    rw [hY'] at unit
    have hsq : X^2 = 1 := by simpa using unit
    have hX1 : X = 1 := (Nat.pow_eq_one.mp hsq).resolve_right (by decide)
    omega
  obtain ⟨k,hk⟩ := hdvd
  have hk0 : 0 < k := by
    by_contra hk'
    have hk0' : k = 0 := by omega
    rw [hk0'] at hk
    omega
  have heq : X^2 = d^3*k^2+1 := by rw [unit, hk]; ring
  rw [heq]
  have h1 : 1 ≤ k^2 := Nat.one_le_pow 2 k hk0
  have h2 : d^3*1 ≤ d^3*k^2 := Nat.mul_le_mul_left (d^3) h1
  omega

theorem contactDiscCube {X : ℕ} (hX : 1 < X) (big : Triple X) :
    ∃ d Y : ℕ, Squarefree d ∧ d%8 = 7 ∧ X^2 = d*Y^2+1 ∧ d ∣ Y ∧ d^3 < X^2 := by
  obtain ⟨d,Y,hsf,hres,unit,hdvd⟩ := contactNormalForm hX big
  exact ⟨d,Y,hsf,hres,unit,hdvd,discCube_lt_of_normalForm hX unit hdvd⟩

-- The search space of a center: a squarefree discriminant congruent to 7 mod 8,
-- bounded by the center, whose fundamental solution and odd index reproduce the
-- center and its second coordinate.
theorem contactSearchSpace {X : ℕ} (hX : 1 < X) (big : Triple X) :
    ∃ d Y a b m : ℕ, Squarefree d ∧ d%8 = 7 ∧ X^2 = d*Y^2+1 ∧ d ∣ Y ∧ d^3 < X^2 ∧
      1 < a ∧ 0 < b ∧ Odd b ∧ a^2 = d*b^2+1 ∧
      (∀ x y : ℕ, 0 < y → x^2 = d*y^2+1 → b ≤ y) ∧
      pellPower d a b m = (X,Y) ∧ Odd m ∧ 4 ∣ a ∧ d ∣ m*b := by
  obtain ⟨d,Y,a,b,m,hsf,hres,unit,hdvd,ha,hb,hbodd,hu,minB,hm,hodd,h4a,hdm⟩ :=
    contactOrbit hX big
  exact ⟨d,Y,a,b,m,hsf,hres,unit,hdvd,discCube_lt_of_normalForm hX unit hdvd,
    ha,hb,hbodd,hu,minB,hm,hodd,h4a,hdm⟩

-- The same search space below a fixed height `B`: only discriminants with
-- `d^3 < B^2` have to be enumerated.
theorem contactSearchSpace_le {X : ℕ} (hX : 1 < X) (big : Triple X) {B : ℕ} (hB : X ≤ B) :
    ∃ d Y a b m : ℕ, Squarefree d ∧ d%8 = 7 ∧ X^2 = d*Y^2+1 ∧ d ∣ Y ∧ d^3 < B^2 ∧
      1 < a ∧ 0 < b ∧ Odd b ∧ a^2 = d*b^2+1 ∧
      (∀ x y : ℕ, 0 < y → x^2 = d*y^2+1 → b ≤ y) ∧
      pellPower d a b m = (X,Y) ∧ Odd m ∧ 4 ∣ a ∧ d ∣ m*b := by
  obtain ⟨d,Y,a,b,m,hsf,hres,unit,hdvd,hbound,ha,hb,hbodd,hu,minB,hm,hodd,h4a,hdm⟩ :=
    contactSearchSpace hX big
  have hXB : X^2 ≤ B^2 := Nat.pow_le_pow_left hB 2
  exact ⟨d,Y,a,b,m,hsf,hres,unit,hdvd,by omega,ha,hb,hbodd,hu,minB,hm,hodd,h4a,hdm⟩

/-! ## 013. Reduction to the endpoint equation -/

/-- A positive solution of the endpoint equation `b^3 t^2 = a^3 s^2 + 2` in the
    residue class forced by a contact triple. -/
def CubePairSolution (a b s t : ℕ) : Prop :=
  0 < a ∧ 0 < s ∧ 0 < b ∧ 0 < t ∧
  Squarefree a ∧ Squarefree b ∧ Nat.Coprime a b ∧
  ((a%8 = 3 ∧ b%8 = 5) ∨ (a%8 = 7 ∧ b%8 = 1)) ∧
  b^3*t^2 = a^3*s^2+2

theorem powerful_mul {a b : ℕ} (ha0 : 0 < a) (hb0 : 0 < b) (ha : Powerful a) (hb : Powerful b) :
    Powerful (a*b) := by
  intro p hp
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
  rcases pr.dvd_mul.mp d with h | h
  · exact dvd_mul_of_dvd_left (ha p (Nat.mem_primeFactors.mpr ⟨pr,h,ha0.ne'⟩)) b
  · exact dvd_mul_of_dvd_right (hb p (Nat.mem_primeFactors.mpr ⟨pr,h,hb0.ne'⟩)) a

theorem powerful_cube_mul_sq {a s : ℕ} (ha0 : 0 < a) (hs0 : 0 < s) : Powerful (a^3*s^2) :=
  powerful_mul (pow_pos ha0 3) (pow_pos hs0 2)
    (powerIsPowerful a 3 (by decide)) (powerIsPowerful s 2 le_rfl)

/- Entry 080. Q_i is the real coefficient of (1 + √2)^i. -/
def halfLucas (i : ℕ) := (pellPower 2 1 1 i).1

def adjacentCenter (i : ℕ) := halfLucas i * halfLucas (i+2) + 1

private lemma halfPos (i : ℕ) : 0 < halfLucas i := by
  have h : 1 ≤ halfLucas i := by simpa [halfLucas] using powerGrowth 2 1 1 i
  exact h

private lemma halfOdd {i : ℕ} (hi : Odd i) :
    let a := pellPower 2 1 1 i
    a.1^2 + 1 = 2*a.2^2 ∧ Odd a.1 ∧ Odd a.2 := by
  obtain ⟨j,rfl⟩ := hi
  induction j with
  | zero => exact ⟨rfl, ⟨0,rfl⟩, ⟨0,rfl⟩⟩
  | succ j ih =>
    rw [show 2*(j+1)+1 = 2*j+1+1+1 by omega, pellPower, pellPower]
    dsimp only at *
    obtain ⟨e,⟨x,hx⟩,⟨y,hy⟩⟩ := ih
    refine ⟨by nlinarith, ⟨3*x+4*y+3, by omega⟩, ⟨2*x+3*y+2, by omega⟩⟩

theorem adjacentIff {i : ℕ} (hi : Odd i) :
    Triple (adjacentCenter i) ↔ Powerful (halfLucas i) ∧ Powerful (halfLucas (i+2)) := by
  let a := (pellPower 2 1 1 i).1
  let b := (pellPower 2 1 1 i).2
  obtain ⟨e,oa,ob⟩ := halfOdd hi
  change a^2 + 1 = 2*b^2 at e
  have next : halfLucas (i+2) = 3*a+4*b := by
    unfold halfLucas a b
    rw [pellPower, pellPower]
    dsimp only
    ring
  have cp : Nat.Coprime (halfLucas i) (halfLucas (i+2)) := by
    rw [next]
    apply Nat.coprime_of_dvd'
    intro p hp pa pc
    change p ∣ a at pa
    have pb := (Nat.dvd_add_right (dvd_mul_of_dvd_right pa 3)).mp pc
    have nb : ¬ p ∣ 4 := by
      intro h
      have h2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from h)
      rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2] at pa
      obtain ⟨v,hv⟩ := oa
      change a = _ at hv
      omega
    have db := (hp.dvd_mul.mp pb).resolve_left nb
    have h := dvd_mul_of_dvd_right (dvd_pow db (by decide : 2 ≠ 0)) 2
    rw [← e] at h
    exact (Nat.dvd_add_right (dvd_pow pa (by decide : 2 ≠ 0))).mp h
  have mid : adjacentCenter i = 2*(a+b)^2 := by
    unfold adjacentCenter
    rw [next]
    change a*(3*a+4*b)+1 = _
    nlinarith
  have top : adjacentCenter i + 1 = (a+2*b)^2 := by rw [mid]; nlinarith
  have midPower : Powerful (adjacentCenter i) := by
    obtain ⟨x,hx⟩ := oa
    obtain ⟨y,hy⟩ := ob
    change a = _ at hx
    change b = _ at hy
    rw [mid, hx, hy, show 2*(2*x+1+(2*y+1))^2 = 2^3*(x+y+1)^2 by ring]
    exact powerful_cube_mul_sq (by decide) (by omega)
  have topPower : Powerful (adjacentCenter i + 1) := by
    rw [top]; exact powerIsPowerful _ _ le_rfl
  unfold Triple
  rw [and_iff_left (And.intro midPower topPower)]
  unfold adjacentCenter
  rw [Nat.add_sub_cancel, powerfulPairIff (halfPos _) (halfPos _) cp]

theorem halfForce {i j u : ℕ} (hi : Odd i) (hu : Odd u) (eq : j = i*u)
    (big : Powerful (halfLucas j)) :
    ∀ p : ℕ, Nat.Prime p → p ∣ halfLucas i → ¬ p^2 ∣ halfLucas i → p ∣ u := by
  have link := powerCompose 2 1 1 i u
  rw [← eq] at link
  exact (middleIndexSigned (Or.inr (halfOdd hi).1) hu link.symm (halfPos j) big).2

private lemma halfPull {i j u : ℕ} (hi : Odd i) (hu : Odd u) (eq : j = i*u)
    (cop : Nat.Coprime (halfLucas i) u) (big : Powerful (halfLucas j)) :
    Powerful (halfLucas i) := by
  intro p h
  obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp h
  by_contra bad
  exact hp.not_dvd_one ((Nat.Coprime.of_dvd_left d cop).gcd_eq_one ▸
    Nat.dvd_gcd (dvd_refl p) (halfForce hi hu eq big p hp d bad))

/-- On the subfamily k = 2 + 15*r, the two simple divisors of 287
force a single residue class. This is only a necessary condition. -/
theorem pair287Restriction {r : ℕ} (src : Triple (adjacentCenter (3+30*r))) :
    r % 287 = 198 := by
  obtain ⟨l,h⟩ := (adjacentIff (i := 3+30*r) ⟨1+15*r, by omega⟩).mp src
  obtain ⟨a,ha⟩ := halfForce (i := 3) (u := 1+10*r) ⟨1,rfl⟩ ⟨5*r, by omega⟩
    (by omega) l 7 (by decide) (by decide) (by decide)
  obtain ⟨b,hb⟩ := halfForce (i := 5) (u := 1+6*r) ⟨2,rfl⟩ ⟨3*r, by omega⟩
    (by omega) h 41 (by decide) (by decide) (by decide)
  have he : 89 + r + 287*(3*r) = 287*(2*a+b) := by omega
  omega

#print axioms halfForce
#print axioms pair287Restriction

/-- Synchronized pullback of the two factors of the missing entry.
Neither the target triple nor the powerfulness of any target entry is assumed. -/
theorem synchronizedPullback {i j u v : ℕ} (hi : Odd i) (hj : Odd j)
    (hu : Odd u) (hv : Odd v) (left : j = i*u) (right : j+2 = (i+2)*v)
    (cl : Nat.Coprime (halfLucas i) u) (cr : Nat.Coprime (halfLucas (i+2)) v)
    (source : Triple (adjacentCenter j)) : Triple (adjacentCenter i) := by
  obtain ⟨l,r⟩ := (adjacentIff hj).mp source
  apply (adjacentIff hi).mpr
  exact ⟨halfPull hi hu left cl l, halfPull (hi.add_even (by decide : Even 2)) hv right cr r⟩

#print axioms adjacentIff
#print axioms synchronizedPullback

theorem trace17Center (k : ℕ) :
    (pellPower 288 17 1 (k+1)).1 = 2*adjacentCenter (2*k+1)+1 := by
  have scale (t : ℕ) :
      (pellPower 2 17 12 t).1 = (pellPower 288 17 1 t).1 ∧
      (pellPower 2 17 12 t).2 = 12*(pellPower 288 17 1 t).2 := by
    induction t with
    | zero => simp [pellPower]
    | succ t ih => simp only [pellPower, ih.1, ih.2]; constructor <;> ring
  rw [← (scale (k+1)).1]
  have eq : pellPower 2 1 1 (4*(k+1)) = pellPower 2 17 12 (k+1) :=
    powerCompose 2 1 1 4 (k+1)
  rw [← eq, show 4*(k+1) = (2*k+1+2)+(2*k+1) by omega]
  rw [pellPowerAdd 2 1 1 (2*k+1+2) (2*k+1)]
  unfold adjacentCenter halfLucas
  have h := (halfOdd (i := 2*k+1) ⟨k,rfl⟩).1
  generalize 2*k+1 = r at h ⊢
  rw [pellPower, pellPower]
  dsimp only
  nlinarith

theorem synchronizedFamily {i t : ℕ} (hi : Odd i) (ht : 0 < t) :
    let j := i + 2*i*(i+2)*(halfLucas i * halfLucas (i+2))*t
    adjacentCenter i < adjacentCenter j ∧
      (Triple (adjacentCenter j) → Triple (adjacentCenter i)) := by
  intro j
  have pi := halfPos i
  have pn := halfPos (i+2)
  have ip : 0 < i := by obtain ⟨a,ha⟩ := hi; omega
  have ij : i < j := by unfold j; exact Nat.lt_add_of_pos_right (by positivity)
  have rise (r : ℕ) : halfLucas r < halfLucas (r+2) := by
    have h := halfPos r
    unfold halfLucas at *
    rw [pellPower, pellPower]
    dsimp only
    omega
  have hj : Odd j := by
    obtain ⟨a,ha⟩ := hi
    exact ⟨a+i*(i+2)*(halfLucas i * halfLucas (i+2))*t, by unfold j; nlinarith⟩
  constructor
  · have grow (r s : ℕ) (lt : r < s) (o : Odd r) (o' : Odd s) :
        halfLucas r < halfLucas s := by
      obtain ⟨a,rfl⟩ := o
      obtain ⟨b,rfl⟩ := o'
      apply (strictMono_nat_of_lt_succ (f := fun z => halfLucas (2*z+1)) ?_)
        (show a < b by omega)
      intro z
      rw [show 2*(z+1)+1 = 2*z+1+2 by omega]
      exact rise _
    unfold adjacentCenter
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_lt_of_lt (grow _ _ ij hi hj)
      (grow _ _ (show i+2 < j+2 by omega) (hi.add_even (by decide : Even 2))
        (hj.add_even (by decide : Even 2)))) _
  · let a := (i+2)*(halfLucas i * halfLucas (i+2))*t
    let b := i*(halfLucas i * halfLucas (i+2))*t
    apply synchronizedPullback hi hj (show Odd (2*a+1) from ⟨a,rfl⟩)
      (show Odd (2*b+1) from ⟨b,rfl⟩)
    · unfold j a; ring
    · unfold j b; ring
    · rw [show 2*a+1 = 1 + halfLucas i * (2*(i+2)*halfLucas (i+2)*t) by unfold a; ring]
      simp
    · rw [show 2*b+1 = 1 + halfLucas (i+2) * (2*i*halfLucas i*t) by unfold b; ring]
      simp

#print axioms trace17Center
#print axioms synchronizedFamily

theorem notPowerful_of_witness {n p : ℕ} (hp : p.Prime) (hd : p ∣ n) (hn : ¬ p^2 ∣ n) :
    ¬ Powerful n := by
  intro h
  have hne : n ≠ 0 := by
    intro h0
    rw [h0] at hn
    exact hn (dvd_zero (p^2))
  exact hn (h p (Nat.mem_primeFactors.mpr ⟨hp,hd,hne⟩))

-- The reduction: a triple exists exactly when the endpoint equation has a
-- solution in the forced class whose middle term is powerful.
theorem triple_iff_cubePairMiddle :
    (∃ X, 1 < X ∧ Triple X) ↔
    (∃ a b s t : ℕ, CubePairSolution a b s t ∧ Powerful (a^3*s^2+1)) := by
  constructor
  · rintro ⟨X,hX,big⟩
    obtain ⟨a,b,s,t,hleft,hright,ha,hb,hab,heq,hdich⟩ := contactCubeParts hX big
    have hs0 : 0 < s := by
      by_contra h
      have hs' : s = 0 := by omega
      have hpos : 0 < s^2*a^3 := by rw [← hleft]; omega
      rw [hs'] at hpos
      simp at hpos
    have ht0 : 0 < t := by
      by_contra h
      have ht' : t = 0 := by omega
      have hpos : 0 < t^2*b^3 := by rw [← hright]; omega
      rw [ht'] at hpos
      simp at hpos
    have ha0 : 0 < a := by rcases hdich with ⟨h1,_⟩ | ⟨h1,_⟩ <;> omega
    have hb0 : 0 < b := by rcases hdich with ⟨_,h2⟩ | ⟨_,h2⟩ <;> omega
    refine ⟨a,b,s,t,⟨ha0,hs0,hb0,ht0,ha,hb,hab,hdich,heq⟩,?_⟩
    have hXeq : a^3*s^2+1 = X := by
      have : X = (X-1)+1 := by omega
      rw [this, hleft]
      ring
    rw [hXeq]
    exact big.2.1
  · rintro ⟨a,b,s,t,⟨ha0,hs0,hb0,ht0,ha,hb,hab,hdich,heq⟩,hmid⟩
    refine ⟨a^3*s^2+1, ?_, ?_⟩
    · have hpos : 0 < a^3*s^2 := Nat.mul_pos (pow_pos ha0 3) (pow_pos hs0 2)
      omega
    · refine ⟨?_, hmid, ?_⟩
      · have e : a^3*s^2+1-1 = a^3*s^2 := by omega
        rw [e]
        exact powerful_cube_mul_sq ha0 hs0
      · have e : a^3*s^2+1+1 = b^3*t^2 := by omega
        rw [e]
        exact powerful_cube_mul_sq hb0 ht0

theorem noTriple_of_noCubePairMiddle
    (h : ∀ a b s t : ℕ, CubePairSolution a b s t → ¬ Powerful (a^3*s^2+1)) :
    ¬ ∃ X, 1 < X ∧ Triple X := by
  rintro ⟨X,hX,big⟩
  obtain ⟨a,b,s,t,hsol,hmid⟩ := triple_iff_cubePairMiddle.mp ⟨X,hX,big⟩
  exact h a b s t hsol hmid

theorem deltaTwo_of_noCubePairMiddle
    (h : ∀ a b s t : ℕ, CubePairSolution a b s t → ¬ Powerful (a^3*s^2+1)) :
    MinEnergy 2 := deltaTwo.mpr (noTriple_of_noCubePairMiddle h)

-- The known solution of the endpoint equation, and the fact that its middle term
-- is not powerful: 130576328 = 2^3 * 29 * 197 * 2857.
theorem knownCubePairSolution : CubePairSolution 7 1 617 11427 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_⟩
  · refine Nat.squarefree_iff_prime_squarefree.mpr ?_
    intro p hp hpp
    have hd : p ∣ 7 := dvd_trans (dvd_mul_right p p) hpp
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd with h1 | h7
    · have := hp.one_lt
      omega
    · rw [h7] at hpp
      exact absurd hpp (by decide)
  · exact squarefree_one
  · exact Nat.coprime_one_right 7
  · exact Or.inr ⟨by decide,by decide⟩
  · norm_num

theorem notPowerful_knownMiddle : ¬ Powerful (7^3*617^2+1) :=
  notPowerful_of_witness (p := 29) (by decide) (by decide) (by decide)

/-! ## 014. The defect operator: positivity is the conjecture -/

/-- The number of primes that divide `n` exactly once. -/
def defect (n : ℕ) : ℕ := (n.primeFactors.filter (fun p => ¬ p^2 ∣ n)).card

theorem defect_zero_iff (n : ℕ) : defect n = 0 ↔ Powerful n := by
  unfold defect Powerful
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- A defect for powerfulness: a nonnegative function vanishing exactly on the
    powerful numbers. -/
def IsPowerfulDefect (f : ℕ → ℕ) : Prop := ∀ n, f n = 0 ↔ Powerful n

theorem defect_isPowerfulDefect : IsPowerfulDefect defect := defect_zero_iff

theorem notPowerful_two : ¬ Powerful 2 := by
  intro h
  have hp : (2:ℕ) ∈ (2:ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
  exact absurd (h 2 hp) (by decide)

-- The no-go statement: for any defect `f` for powerfulness and any nonnegative
-- functional `g` vanishing exactly on the contact configurations, the diagonal
-- operator with entries `g + f(x) + f(y) + f(z)` is positive definite exactly
-- when the global statement `MinEnergy 2` holds.
theorem defectOperator_pos_iff (f : ℕ → ℕ) (hf : IsPowerfulDefect f)
    (g : ℕ → ℕ → ℕ → ℤ) (hg0 : ∀ x y z, 0 ≤ g x y z)
    (hgc : ∀ x y z, g x y z = 0 ↔ y = x+1 ∧ z = y+1) :
    (∀ x y z, 0 < g x y z + ((f x + f y + f z : ℕ) : ℤ)) ↔ MinEnergy 2 := by
  constructor
  · intro h
    rw [deltaTwo]
    rintro ⟨X,hX,big⟩
    obtain ⟨h0,h1,h2⟩ := big
    have hg : g (X-1) X (X+1) = 0 := (hgc _ _ _).mpr ⟨by omega, by omega⟩
    have hfx : f (X-1) = 0 := (hf _).mpr h0
    have hfy : f X = 0 := (hf _).mpr h1
    have hfz : f (X+1) = 0 := (hf _).mpr h2
    have hzero : g (X-1) X (X+1) + ((f (X-1) + f X + f (X+1) : ℕ) : ℤ) = 0 := by
      rw [hg, hfx, hfy, hfz]
      simp
    have hpos := h (X-1) X (X+1)
    omega
  · intro hmin x y z
    by_contra hle
    have hsum : g x y z + ((f x + f y + f z : ℕ) : ℤ) = 0 := by
      have hnn : (0:ℤ) ≤ ((f x + f y + f z : ℕ) : ℤ) := Nat.cast_nonneg _
      have := hg0 x y z
      omega
    have hg : g x y z = 0 := by
      have hnn : (0:ℤ) ≤ ((f x + f y + f z : ℕ) : ℤ) := Nat.cast_nonneg _
      have := hg0 x y z
      omega
    have hfc : f x + f y + f z = 0 := by
      have : ((f x + f y + f z : ℕ) : ℤ) = 0 := by omega
      exact Nat.cast_eq_zero.mp this
    have hfx : f x = 0 := by omega
    have hfy : f y = 0 := by omega
    have hfz : f z = 0 := by omega
    obtain ⟨hy,hz⟩ := (hgc x y z).mp hg
    have hpx : Powerful x := (hf x).mp hfx
    have hpy : Powerful y := (hf y).mp hfy
    have hpz : Powerful z := (hf z).mp hfz
    have hT : Triple (x+1) := by
      refine ⟨?_, ?_, ?_⟩
      · have e : x+1-1 = x := by omega
        rw [e]
        exact hpx
      · rw [← hy]
        exact hpy
      · have e : x+1+1 = z := by omega
        rw [e]
        exact hpz
    have hx1 : 1 < x+1 := by
      by_contra hx0
      have hx' : x = 0 := by omega
      have hz2 : z = 2 := by omega
      rw [hz2] at hpz
      exact notPowerful_two hpz
    exact (deltaTwo.mp hmin) ⟨x+1,hx1,hT⟩

-- The defect operator built from the energy functional and the arithmetic defect.
theorem energyDefect_pos_iff :
    (∀ x y z, 0 < energy x y z + ((defect x + defect y + defect z : ℕ) : ℤ)) ↔ MinEnergy 2 :=
  defectOperator_pos_iff defect defect_isPowerfulDefect energy
    (fun x y z => by
      have h := energyGap x y z
      rcases h with h | h <;> omega)
    energyContact

theorem energyDefect_nonneg (x y z : ℕ) :
    0 ≤ energy x y z + ((defect x + defect y + defect z : ℕ) : ℤ) := by
  have hnn : (0:ℤ) ≤ ((defect x + defect y + defect z : ℕ) : ℤ) := Nat.cast_nonneg _
  have h := energyGap x y z
  rcases h with h | h <;> omega

theorem energyDefect_zero_iff (x y z : ℕ) :
    energy x y z + ((defect x + defect y + defect z : ℕ) : ℤ) = 0 ↔
      y = x+1 ∧ z = y+1 ∧ Powerful x ∧ Powerful y ∧ Powerful z := by
  constructor
  · intro h
    have hnn : (0:ℤ) ≤ ((defect x + defect y + defect z : ℕ) : ℤ) := Nat.cast_nonneg _
    have he : energy x y z = 0 := by
      have := energyGap x y z
      rcases this with h1 | h1 <;> omega
    have hfc : defect x + defect y + defect z = 0 := by
      have : ((defect x + defect y + defect z : ℕ) : ℤ) = 0 := by omega
      exact Nat.cast_eq_zero.mp this
    obtain ⟨hy,hz⟩ := (energyContact x y z).mp he
    refine ⟨hy,hz,(defect_zero_iff x).mp (by omega),(defect_zero_iff y).mp (by omega),
      (defect_zero_iff z).mp (by omega)⟩
  · rintro ⟨hy,hz,hpx,hpy,hpz⟩
    have he : energy x y z = 0 := (energyContact x y z).mpr ⟨hy,hz⟩
    have hfx : defect x = 0 := (defect_zero_iff x).mpr hpx
    have hfy : defect y = 0 := (defect_zero_iff y).mpr hpy
    have hfz : defect z = 0 := (defect_zero_iff z).mpr hpz
    rw [he, hfx, hfy, hfz]
    simp

/-! ## 015. The negative Pell descent leaf reduces to one coprimality statement -/

/-- The negative Pell equation for `B`: `x^2 + 1 = B * y^2`. -/
def NegPell (B x y : ℕ) : Prop := x^2 + 1 = B * y^2

/-- A solution of the negative Pell equation is fundamental when its first
    coordinate is the smallest among all solutions. -/
def IsFundamentalNeg (B x0 y0 : ℕ) : Prop :=
  NegPell B x0 y0 ∧ ∀ w v, NegPell B w v → x0 ≤ w

/-- The descent conclusion: every solution whose second coordinate is divisible
    by `B` admits a strictly smaller solution. -/
def NegPellDescent (B : ℕ) : Prop :=
  ∀ x y, NegPell B x y → B ∣ y → ∃ w v, NegPell B w v ∧ w < x

/-- The divisibility premise of the descent leaf is equivalent to `B ∣ y`; no
    squarefreeness is needed, since `B^2 ∣ y^2` already forces `B ∣ y`. -/
theorem negPell_cube_iff_dvd (B x y : ℕ) (hB : 0 < B) (h : NegPell B x y) :
    B^3 ∣ x^2 + 1 ↔ B ∣ y := by
  have hh : x^2 + 1 = B * y^2 := h
  constructor
  · intro hd
    have hd' : B^3 ∣ B * y^2 := by rwa [hh] at hd
    have hB2 : B^2 ∣ y^2 := by
      have : B * B^2 ∣ B * y^2 := by
        simpa [show B^3 = B * B^2 by ring] using hd'
      exact (Nat.mul_dvd_mul_iff_left hB).mp this
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hB2
  · intro hd
    have hB2 : B^2 ∣ y^2 := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr hd
    have hB3 : B * B^2 ∣ B * y^2 := (Nat.mul_dvd_mul_iff_left hB).mpr hB2
    have hd' : B^3 ∣ B * y^2 := by
      simpa [show B^3 = B * B^2 by ring] using hB3
    rwa [← hh] at hd'

/-- If the fundamental solution never has `B` dividing its second coordinate,
    then every solution with `B ∣ y` is non-fundamental, and the fundamental
    solution itself is the descent witness. -/
theorem negPellDescent_of_fundamental_coprime (B : ℕ) (hB : 0 < B)
    (h : ∀ x0 y0, IsFundamentalNeg B x0 y0 → ¬ B ∣ y0) : NegPellDescent B := by
  classical
  intro x y hx hy
  have hex : ∃ w, ∃ v, NegPell B w v := ⟨x, y, hx⟩
  obtain ⟨y0, hy0⟩ : ∃ v, NegPell B (Nat.find hex) v := Nat.find_spec hex
  have hfund : IsFundamentalNeg B (Nat.find hex) y0 :=
    ⟨hy0, fun w v hwv => Nat.find_min' hex ⟨v, hwv⟩⟩
  have hcop : ¬ B ∣ y0 := h (Nat.find hex) y0 hfund
  refine ⟨Nat.find hex, y0, hy0, ?_⟩
  have hle : Nat.find hex ≤ x := Nat.find_min' hex ⟨y, hx⟩
  refine Nat.lt_of_le_of_ne hle ?_
  intro heq
  have e1 : (Nat.find hex)^2 + 1 = B * y0^2 := hy0
  have e2 : x^2 + 1 = B * y^2 := hx
  have hsq : B * y0^2 = B * y^2 := by
    calc B * y0^2 = (Nat.find hex)^2 + 1 := e1.symm
      _ = x^2 + 1 := by rw [heq]
      _ = B * y^2 := e2
  have hy2 : y0^2 = y^2 := Nat.eq_of_mul_eq_mul_left hB hsq
  have heqy : y0 = y := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hy2
  exact hcop (by rw [heqy]; exact hy)

/-- Conversely, the descent conclusion applied to the fundamental solution
    forbids `B ∣ y0`. -/
theorem fundamental_coprime_of_negPellDescent (B : ℕ)
    (hd : NegPellDescent B) (x0 y0 : ℕ) (hfund : IsFundamentalNeg B x0 y0) :
    ¬ B ∣ y0 := by
  intro hdvd
  obtain ⟨w, v, hwv, hlt⟩ := hd x0 y0 hfund.1 hdvd
  have hle : x0 ≤ w := hfund.2 w v hwv
  omega

/-- The descent leaf is equivalent to the coprimality statement for the
    fundamental solution. -/
theorem negPellDescent_iff_fundamental_coprime (B : ℕ) (hB : 0 < B) :
    NegPellDescent B ↔ ∀ x0 y0, IsFundamentalNeg B x0 y0 → ¬ B ∣ y0 :=
  ⟨fun hd x0 y0 hfund => fundamental_coprime_of_negPellDescent B hd x0 y0 hfund,
   fun h => negPellDescent_of_fundamental_coprime B hB h⟩

/-- The same statement in the divisibility form used by the descent leaf:
    `B^3 ∣ x^2 + 1` in place of `B ∣ y`. -/
theorem negPellDescent_cube_of_fundamental_coprime (B : ℕ) (hB : 0 < B)
    (h : ∀ x0 y0, IsFundamentalNeg B x0 y0 → ¬ B ∣ y0) :
    ∀ x y, NegPell B x y → B^3 ∣ x^2 + 1 → ∃ w v, NegPell B w v ∧ w < x := by
  intro x y hx hd
  exact negPellDescent_of_fundamental_coprime B hB h x y hx
    ((negPell_cube_iff_dvd B x y hB hx).mp hd)

/-- `B = 5`: the fundamental solution is `(2,1)`, while `ε^5 = (682,305)` has
    `5 ∣ 305`, so the descent applies to it. -/
theorem negPell5_example : NegPell 5 682 305 ∧ 5 ∣ 305 :=
  ⟨by unfold NegPell; decide, by decide⟩

theorem negPell5_descent : ∃ w v, NegPell 5 w v ∧ w < 682 :=
  ⟨2, 1, by unfold NegPell; decide, by decide⟩

end PellDescent

#print axioms PellDescent.middle
#print axioms PellDescent.conicDescent
#print axioms PellDescent.doubleDescent
#print axioms PellDescent.minimalIndex
#print axioms PellDescent.minimalObstruction
#print axioms PellDescent.crossCube
#print axioms PellDescent.crossFamily
#print axioms PellDescent.normalizeAxis
#print axioms PellDescent.reflectedDescent
#print axioms PellDescent.squareBarrier
#print axioms PellDescent.finiteBlindSpot
#print axioms PellDescent.boundedLift
#print axioms PellDescent.heightBridge
#print axioms PellDescent.squareTarget
#print axioms PellDescent.squareBypass
#print axioms PellDescent.fundamentalGap
#print axioms PellDescent.gridTest
#print axioms PellDescent.firstCellGap
#print axioms PellDescent.gridRoot
#print axioms PellDescent.tiltedRoot
#print axioms PellDescent.leastTilt
#print axioms PellDescent.fundamentalFold
#print axioms PellDescent.leastGrid
#print axioms PellDescent.ballContact
#print axioms PellDescent.energyBalls
#print axioms PellDescent.energyGap
#print axioms PellDescent.deltaCases
#print axioms PellDescent.powerDescent
#print axioms PellDescent.repeatedExponent
#print axioms PellDescent.leastExponent
#print axioms PellDescent.leastPowerPrime
#print axioms PellDescent.separatePellPrime
#print axioms PellDescent.independentIndices
#print axioms PellDescent.fundamentalPrime
#print axioms PellDescent.zeroReduction
#print axioms PellDescent.primeRootTest
#print axioms PellDescent.axisEnergyGap
#print axioms PellDescent.binaryEnergyGap
#print axioms PellDescent.binaryDeltaTwo
#print axioms PellDescent.squarefreeDiscDividesY
#print axioms PellDescent.discCubeSplits
#print axioms PellDescent.zeroEnergyDiscDividesY
#print axioms PellDescent.zeroEnergyFundamentalLowerBound
#print axioms PellDescent.zeroEnergyCubeSplits
#print axioms PellDescent.fundamentalRecoversCube
#print axioms PellDescent.zeroEnergyCubeFundamental
#print axioms PellDescent.energyTwo
#print axioms PellDescent.energyTwo_of_pair
#print axioms PellDescent.energyTwo_of_gap2
#print axioms PellDescent.triple_iff_pair
#print axioms PellDescent.noTriple_iff_noPairSucc
#print axioms PellDescent.squareCubeSquarefree
#print axioms PellDescent.contactCubeParts
#print axioms PellDescent.contactNormalForm
#print axioms PellDescent.contactCubeSplits
#print axioms PellDescent.contactLeftNotSquare
#print axioms PellDescent.noTriple_iff_noContactNormalForm
#print axioms PellDescent.deltaTwo_of_noContactNormalForm
#print axioms PellDescent.contactOrbit
#print axioms PellDescent.contactCubePell
#print axioms PellDescent.contactRightSquare
#print axioms PellDescent.energyLoeschian
#print axioms PellDescent.loeschian_nonneg
#print axioms PellDescent.loeschian_zero
#print axioms PellDescent.energyEven
#print axioms PellDescent.energySpectrum
#print axioms PellDescent.admissibleEnergyTwo
#print axioms PellDescent.admissibleZero_iff_triple
#print axioms PellDescent.minEnergyTwo_iff_noAdmissibleZero
#print axioms PellDescent.admissibleSpectrum
#print axioms PellDescent.triple_iff_gapPairWithMiddle
#print axioms PellDescent.notTriple_of_witness
#print axioms PellDescent.gapPair_25_27
#print axioms PellDescent.notTriple_26
#print axioms PellDescent.noTriple_of_noGapPair
#print axioms PellDescent.deltaTwo_of_noGapPair
#print axioms PellDescent.noTriple_le_of_noGapPair
#print axioms PellDescent.discCube_lt_of_normalForm
#print axioms PellDescent.contactDiscCube
#print axioms PellDescent.contactSearchSpace
#print axioms PellDescent.contactSearchSpace_le
#print axioms PellDescent.powerful_mul
#print axioms PellDescent.powerful_cube_mul_sq
#print axioms PellDescent.notPowerful_of_witness
#print axioms PellDescent.triple_iff_cubePairMiddle
#print axioms PellDescent.noTriple_of_noCubePairMiddle
#print axioms PellDescent.deltaTwo_of_noCubePairMiddle
#print axioms PellDescent.knownCubePairSolution
#print axioms PellDescent.notPowerful_knownMiddle
#print axioms PellDescent.defect_zero_iff
#print axioms PellDescent.defect_isPowerfulDefect
#print axioms PellDescent.notPowerful_two
#print axioms PellDescent.defectOperator_pos_iff
#print axioms PellDescent.energyDefect_pos_iff
#print axioms PellDescent.energyDefect_nonneg
#print axioms PellDescent.energyDefect_zero_iff
#print axioms PellDescent.negPell_cube_iff_dvd
#print axioms PellDescent.negPellDescent_of_fundamental_coprime
#print axioms PellDescent.fundamental_coprime_of_negPellDescent
#print axioms PellDescent.negPellDescent_iff_fundamental_coprime
#print axioms PellDescent.negPellDescent_cube_of_fundamental_coprime
#print axioms PellDescent.negPell5_example
#print axioms PellDescent.negPell5_descent
