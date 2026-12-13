import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.GCD.BigOperators

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify
import Mathlib.Data.Nat.Squarefree

/-! Pell descent for triples of consecutive powerful numbers.
The initial Pell recurrence and forcedPell are shared with GX-Math entry 001.
All statements about a least triple are conditional on its existence. -/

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

theorem middleIndex {D A B k X Y : ℕ} (unit : A^2 = D*B^2+1)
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
    rw [unit] at hpow
    exact hp.not_dvd_one ((Nat.dvd_add_right bad).mp hpow)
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

lemma productTriple {z : ℕ} (hz : 1 < z) (h4 : 4 ∣ z) :
    Powerful ((z-1)*z*(z+1)) ↔ Powerful (z-1) ∧ Powerful z ∧ Powerful (z+1) := by
  have pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : Nat.Coprime a b) :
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
  have c : Nat.Coprime (z-1) z := by
    exact (show Nat.Coprime (z-1) (z-1+1) by simp) |>.of_dvd_right (by rw [Nat.sub_add_cancel (by omega)])
  have e : Nat.Coprime (z-1) (z+1) := by
    rw [show z+1 = z-1+2 by omega, Nat.coprime_self_add_right]
    exact Nat.coprime_two_right.mpr ⟨(z-1)/2, by omega⟩
  rw [pair (Nat.mul_pos (by omega) (by omega)) (by omega) (e.mul_left (by simp)),
    pair (by omega) (by omega) c, and_assoc]

lemma powerCompose (D A B j m : ℕ) : pellPower D A B (j*m) =
    pellPower D (pellPower D A B j).1 (pellPower D A B j).2 m := by
  have add (n k : ℕ) : pellPower D A B (n+k) =
      let x := pellPower D A B k
      let y := pellPower D A B n
      (x.1*y.1+D*x.2*y.2, x.2*y.1+x.1*y.2) := by
    induction k with
    | zero => simp [pellPower]
    | succ k ih =>
      rw [← Nat.add_assoc, pellPower, ih]; simp only [pellPower]
      apply Prod.ext <;> dsimp <;> ring
  induction m with
  | zero => simp [pellPower]
  | succ m ih => rw [Nat.mul_succ, add, ih]; rfl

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

-- Only primes dividing the covering degree need to be checked downstairs.
theorem conicDescent {D z v X Y m : ℕ} (unit : z^2 = D*v^2+1)
    (hk : pellPower D z v m = (X,Y)) (hz : 1 < z) (h4 : 4 ∣ X)
    (hm : 1 < m) (hX : Triple X) :
    z < X ∧ (Triple z ↔ ∀ p : ℕ, Nat.Prime p → p ∣ m →
      p ∣ z*(D*v^2) → p^2 ∣ z*(D*v^2)) := by
  have growth : z^m ≤ X := (powerGrowth D z v m).trans (le_of_eq (congrArg Prod.fst hk))
  have lt : z < X := lt_of_lt_of_le (by simpa using Nat.pow_lt_pow_right hz hm) growth
  have hx := hz.trans lt
  obtain ⟨ho,hz4⟩ := axisParity unit hk h4
  have he := normPower unit m
  rw [hk] at he
  change X^2 = D*Y^2+1 at he
  have big := (productTriple hx h4).mpr hX
  rw [conicProduct hx he] at big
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
