import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import PellDescent
import FourthDifference
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Primorial
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Entry 080 supplement. Escape on the odd half-Lucas orbit. -/
namespace PellDescent.Escape

local notation "Q" => halfLucas
def R (n : ℕ) := (pellPower 2 1 1 n).2

private lemma norm {n : ℕ} (h : Odd n) : Q n ^ 2 + 1 = 2 * R n ^ 2 :=
  (halfOdd h).1

private lemma step (n : ℕ) : Q (n+1) = Q n + 2 * R n ∧ R (n+1) = Q n + R n := by
  simp [halfLucas, R, pellPower]

private lemma monotoneQ : Monotone halfLucas :=
  monotone_nat_of_le_succ fun n => by rw [(step n).1]; omega

private lemma root {n q : ℕ} (hn : Odd n) (d : q ∣ Q n) :
    ∃ t : ZMod q, t^2 = 2 := by
  have e : (Q n : ZMod q)^2 + 1 = 2 * (R n : ZMod q)^2 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using
      congrArg (fun x : ℕ => (x : ZMod q)) (norm hn)
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr d] at e
  exact ⟨2 * R n, by linear_combination -2 * e⟩

def unit {q : ℕ} (t : ZMod q) (ht : t^2 = 2) : (ZMod q)ˣ :=
  ⟨1+t, t-1, by linear_combination ht, by linear_combination ht⟩

private lemma evalPow {q : ℕ} {t : ZMod q} (ht : t^2 = 2) (n : ℕ) :
    (1+t)^n = Q n + (R n : ZMod q)*t := by
  induction n with
  | zero => simp [halfLucas, R, pellPower]
  | succ n ih =>
    rw [pow_succ, ih, (step n).1, (step n).2]
    push_cast
    linear_combination (R n : ZMod q) * ht

private lemma hit {n q : ℕ} (hn : Odd n) (hq : Odd q) {t : ZMod q} (ht : t^2 = 2) :
    q ∣ Q n ↔ (unit t ht ^ 2)^n = 1 := by
  have e : (Q n : ZMod q)^2 + 1 = 2 * (R n : ZMod q)^2 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using
      congrArg (fun x : ℕ => (x : ZMod q)) (norm hn)
  let u := unit t ht
  have id : (↑(u^n) : ZMod q)^2 = 1 + 2 * (Q n : ZMod q) * ↑(u^n) := by
    rw [Units.val_pow_eq_pow_val]
    change ((1+t)^n)^2 = 1 + 2 * (Q n : ZMod q) * (1+t)^n
    rw [evalPow ht]
    linear_combination (R n : ZMod q)^2 * ht - e
  rw [← pow_mul, mul_comm, pow_mul, ← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_one, id,
    add_eq_left, Units.mul_left_eq_zero, ← Nat.cast_two (R := ZMod q),
    ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact ⟨fun h => dvd_mul_of_dvd_right h _, (Nat.coprime_two_left.mpr hq).symm.dvd_of_dvd_mul_left⟩

private lemma rank {n q : ℕ} (hn : Odd n) (hq : q.Prime) (d : q ∣ Q n)
    {t : ZMod q} (ht : t^2 = 2) :
    let r := orderOf (unit t ht ^ 2)
    1 < r ∧ r ∣ n ∧ r ∣ q-1 := by
  let : NeZero q := ⟨hq.ne_zero⟩
  have oq := (halfOdd hn).2.1.of_dvd_nat d
  have dn := orderOf_dvd_of_pow_eq_one ((hit hn oq ht).mp d)
  have dp := orderOf_dvd_card (x := unit t ht ^ 2)
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq] at dp
  refine ⟨?_, dn, dp⟩
  have pos := Nat.pos_of_dvd_of_pos dp (by have := hq.two_le; omega)
  by_contra! bad
  have h := pow_orderOf_eq_one (unit t ht ^ 2)
  rw [show orderOf (unit t ht ^ 2) = 1 by omega] at h
  exact hq.not_dvd_one ((hit (show Odd 1 from ⟨0,rfl⟩) oq ht).mpr h)

theorem primeRank {p q : ℕ} (hp : p.Prime) (op : Odd p) (hq : q.Prime) (d : q ∣ Q p) :
    p ∣ q-1 ∧ ∀ (t : ZMod q) (ht : t^2 = 2), orderOf (unit t ht ^ 2) = p := by
  have eq : ∀ (t : ZMod q) (ht : t^2 = 2), orderOf (unit t ht ^ 2) = p := by
    intro t ht
    obtain ⟨a,b,_⟩ := rank op hq d ht
    exact (hp.eq_one_or_self_of_dvd _ b).resolve_left a.ne'
  obtain ⟨t,ht⟩ := root op d
  exact ⟨eq t ht ▸ (rank op hq d ht).2.2, eq⟩

/-- Removing a block of the smallest prime factors preserves powerfulness.
A missing square would require a prime in the removed block larger than
a prime still present in d. -/
theorem peelSmall {d u : ℕ} (od : Odd d) (ou : Odd u)
    (order : ∀ p ∈ u.primeFactors, ∀ r ∈ d.primeFactors, p ≤ r)
    (big : Powerful (Q (d*u))) : Powerful (Q d) := by
  intro q hq
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
  by_contra bad
  have du := halfForce od ou rfl big q pr dv bad
  obtain ⟨t,ht⟩ := root od dv
  obtain ⟨lt,dd,dq⟩ := rank od pr dv ht
  obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd lt.ne'
  have le := order q (Nat.mem_primeFactors.mpr ⟨pr,du,by obtain ⟨k,hk⟩ := ou; omega⟩) r
    (Nat.mem_primeFactors.mpr ⟨hr,dr.trans dd,by obtain ⟨k,hk⟩ := od; omega⟩)
  have := Nat.le_of_dvd (by have := pr.two_le; omega : 0 < q-1) (dr.trans dq)
  have := pr.two_le
  omega

#print axioms peelSmall

def Pass (B n : ℕ) := ∀ q : ℕ, q.Prime → q ≤ B → q ∣ Q n → q^2 ∣ Q n
def Candidate (B j : ℕ) := 1 < j ∧ Odd j ∧ Pass B j ∧ Pass B (j+2)

private theorem existsCandidate (B : ℕ) : ∃ j, Candidate B j := by
  let M := 4 * B.factorial
  have m : 4 ≤ M := by have := Nat.factorial_pos B; unfold M; omega
  have avoid : ∀ n, Odd n → (n+1 = M ∨ n = M+1) → Pass B n := by
    intro n hn eq q hq le d
    obtain ⟨t,ht⟩ := root hn d
    obtain ⟨lt,dn,dp⟩ := rank hn hq d ht
    have dm : orderOf (unit t ht ^ 2) ∣ M :=
      dvd_mul_of_dvd_right (dp.trans (Nat.dvd_factorial (by have := hq.two_le; omega) (by omega))) _
    exfalso
    apply Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) lt
    rcases eq with e|e
    · rw [← e] at dm; exact (Nat.dvd_add_right dn).mp dm
    · rw [e] at dn; exact (Nat.dvd_add_right dm).mp dn
  have o : Odd (M-1) := Nat.odd_iff.mpr (by unfold M; omega)
  exact ⟨M-1, by omega, o, avoid _ o (.inl (by omega)),
    avoid _ (o.add_even (by decide : Even 2)) (.inr (by omega))⟩

open Classical in
noncomputable def h (B : ℕ) := Nat.find (existsCandidate B)

theorem spec (B : ℕ) : Candidate B (h B) := by
  classical
  exact Nat.find_spec (existsCandidate B)


private lemma least {B j : ℕ} (c : Candidate B j) : h B ≤ j := by
  classical
  exact Nat.find_min' (existsCandidate B) c

theorem increasing : Monotone h := by
  intro B C le
  obtain ⟨a,b,c,d⟩ := spec C
  exact least ⟨a,b,fun p hp l => c p hp (l.trans le),fun p hp l => d p hp (l.trans le)⟩

private lemma full {n B : ℕ} (p : Pass B n) (le : Q n ≤ B) : Powerful (Q n) := by
  intro q mem
  obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp mem
  exact p q hp ((Nat.le_of_dvd (halfPos _) d).trans le) d

private lemma pass {n C : ℕ} (big : Powerful (Q n)) : Pass C n :=
  fun q hp _ dq => big q (Nat.mem_primeFactors.mpr ⟨hp,dq,(halfPos _).ne'⟩)

theorem stop {B : ℕ} (le : Q (h B+2) ≤ B) :
    Triple (adjacentCenter (h B)) ∧ ∀ C ≥ B, h C = h B := by
  obtain ⟨a,b,c,d⟩ := spec B
  have x := full c ((monotoneQ (Nat.le_add_right _ 2)).trans le)
  have y := full d le
  exact ⟨(adjacentIff b).mpr ⟨x,y⟩, fun _ l =>
    le_antisymm (least ⟨a,b,pass x,pass y⟩) (increasing l)⟩

private lemma evalReal (n : ℕ) :
    (1+Real.sqrt 2)^n = Q n + (R n : ℝ)*Real.sqrt 2 := by
  induction n with
  | zero => simp [halfLucas, R, pellPower]
  | succ n ih =>
    rw [pow_succ, ih, (step n).1, (step n).2]
    push_cast
    linear_combination (R n : ℝ) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

noncomputable def threshold (B : ℕ) : ℝ :=
  Real.log (B + Real.sqrt ((B:ℝ)^2+1)) / Real.log (1+Real.sqrt 2) - 2

theorem dichotomy (B : ℕ) :
    threshold B < h B ∨ (Triple (adjacentCenter (h B)) ∧ ∀ C ≥ B, h C = h B) := by
  by_cases le : Q (h B+2) ≤ B
  · exact .inr (stop le)
  left
  let n := h B+2
  have hn : Odd n := (spec B).2.1.add_even (by decide : Even 2)
  have lt : (B:ℝ) < Q n := by exact_mod_cast Nat.lt_of_not_le le
  have eq : (Q n : ℝ)^2 + 1 = 2 * (R n : ℝ)^2 := by exact_mod_cast norm hn
  have sq : (B:ℝ)^2 + 1 ≤ ((R n:ℝ)*Real.sqrt 2)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  have s := Real.sqrt_le_sqrt sq
  rw [Real.sqrt_sq (by positivity)] at s
  have cmp := Real.log_lt_log (by positivity : (0:ℝ) < B + Real.sqrt ((B:ℝ)^2+1)) (add_lt_add_of_lt_of_le lt s)
  rw [← evalReal, Real.log_pow] at cmp
  unfold threshold
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (Real.log_pos (by
    have : 0 < Real.sqrt 2 := by positivity
    linarith))]
  simpa [n] using cmp

theorem unboundedIff :
    (∀ N, ∃ B, N < h B) ↔ ∀ j, 1 < j → Odd j → ¬ Triple (adjacentCenter j) := by
  constructor
  · intro ub j lt o tr
    obtain ⟨x,y⟩ := (adjacentIff o).mp tr
    obtain ⟨B,hB⟩ := ub j
    exact hB.not_ge (least ⟨lt,o,pass x,pass y⟩)
  · intro no N
    let B := Q (N+2)
    refine ⟨B,lt_of_not_ge fun le => ?_⟩
    have st := stop (B := B) (monotoneQ (Nat.add_le_add_right le 2))
    exact no _ (spec B).1 (spec B).2.1 st.1

theorem logBound (ub : ∀ N, ∃ B, N < h B) (B : ℕ) : threshold B < h B :=
  (dichotomy B).resolve_right fun e => unboundedIff.mp ub _ (spec B).1 (spec B).2.1 e.1

#print axioms logBound
#print axioms dichotomy
#print axioms primeRank

theorem terminal {n : ℕ} (on' : Odd n) (lt : 1 < n) (big : Powerful (Q n)) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ n ∧ Powerful (Q p) := by
  obtain ⟨k,hk,dk⟩ := Nat.exists_prime_and_dvd lt.ne'
  have ne : n.primeFactors.Nonempty := ⟨k,Nat.mem_primeFactors.mpr ⟨hk,dk,by omega⟩⟩
  let p := n.primeFactors.max' ne
  obtain ⟨hp,dp,_⟩ := Nat.mem_primeFactors.mp (n.primeFactors.max'_mem ne)
  have op := on'.of_dvd_nat dp
  refine ⟨p,hp,op,dp,?_⟩
  intro q mem
  obtain ⟨hq,dq,_⟩ := Nat.mem_primeFactors.mp mem
  by_contra bad
  obtain ⟨u,hu⟩ := dp
  have ou := on'.of_dvd_nat (show u ∣ n by rw [hu]; exact dvd_mul_left _ _)
  have du := halfForce op ou hu big q hq dq bad
  have dn : q ∣ n := by rw [hu]; exact dvd_mul_of_dvd_right du _
  have le : q ≤ p := Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hq,dn,by omega⟩)
  have := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1) (primeRank hp op hq dq).1
  have := hq.two_le
  omega

theorem twoTerminals {j : ℕ} (o : Odd j) (lt : 1 < j) (big : Triple (adjacentCenter j)) :
    ∃ p r : ℕ, p ≠ r ∧ p.Prime ∧ Odd p ∧ Powerful (Q p) ∧ r.Prime ∧ Odd r ∧ Powerful (Q r) := by
  obtain ⟨x,y⟩ := (adjacentIff o).mp big
  obtain ⟨p,hp,op,dp,a⟩ := terminal o lt x
  obtain ⟨r,hr,orr,dr,b⟩ := terminal (o.add_even (by decide : Even 2)) (by omega) y
  refine ⟨p,r,?_,hp,op,a,hr,orr,b⟩
  rintro rfl
  have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((Nat.dvd_add_right dp).mp dr)
  rw [Nat.odd_iff] at op
  omega

theorem escapeOfUnique
    (unique : ∀ p r : ℕ, p.Prime → Odd p → Powerful (Q p) →
      r.Prime → Odd r → Powerful (Q r) → p = r) (B : ℕ) : threshold B < h B := by
  refine (dichotomy B).resolve_right fun e => ?_
  obtain ⟨p,r,ne,hp,op,a,hr,orr,b⟩ := twoTerminals (spec B).2.1 (spec B).1 e.1
  exact ne (unique p r hp op a hr orr b)

#print axioms escapeOfUnique


private lemma cubeUnit {p q : ℕ} (op : Odd p) (d : q^3 ∣ Q p)
    (dp : p ∣ q-1) : Q (q-1) ≡ 1 [MOD q^3] ∧ q^3 ∣ R (q-1) := by
  have oq := (halfOdd op).2.1.of_dvd_nat ((dvd_pow_self q (by decide : 3 ≠ 0)).trans d)
  have two : 2 ∣ q-1 := by rw [Nat.odd_iff] at oq; omega
  obtain ⟨m,e⟩ := (Nat.coprime_two_left.mpr op).symm.mul_dvd_of_dvd_of_dvd dp two
  have double : Q (p*2) = 2 * Q p ^ 2 + 1 ∧ R (p*2) = 2 * Q p * R p := by
    unfold halfLucas R
    rw [mul_two, pellPowerAdd]
    dsimp only
    have h := norm op
    unfold halfLucas R at h
    constructor <;> nlinarith
  have a : Q (p*2) ≡ 1 [MOD q^3] := by
    rw [double.1]
    exact Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right (dvd_pow d (by decide : 2 ≠ 0)) _))
  have b : R (p*2) ≡ 0 [MOD q^3] := by
    rw [double.2]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _)
  rw [e, ← Nat.modEq_zero_iff_dvd]
  clear e
  induction m with
  | zero => exact ⟨by simp [halfLucas,pellPower]; rfl,by simp [R,pellPower]; rfl⟩
  | succ m ih =>
    rw [Nat.mul_succ]
    unfold halfLucas R
    rw [pellPowerAdd]
    exact ⟨by simpa [halfLucas,R] using
      (a.mul ih.1).add ((b.mul_left 2).mul ih.2),
      by simpa [halfLucas,R] using (b.mul ih.1).add (a.mul ih.2)⟩

theorem nonsquare {n : ℕ} (o : Odd n) (lt : 1 < n) (x : ℕ) (e : Q n = x^2) : False := by
  have h := norm o
  rw [e, ← pow_mul, show 2*2=4 by rfl] at h
  have l : 3 ≤ x^2 := by
    rw [← e]
    exact le_trans (show 3 ≤ Q 2 by decide) (monotoneQ lt)
  have cp : (R n).Coprime x := by
    apply Nat.coprime_of_dvd'
    intro p _ dr dx
    have d := dvd_mul_of_dvd_right (dvd_pow dr (by decide : 2 ≠ 0)) 2
    rw [← h] at d
    exact (Nat.dvd_add_right (dvd_pow dx (by decide))).mp d
  have g : x^2 < R n ^ 2 := by nlinarith [show x^4 = (x^2)^2 by ring]
  have t : R n ^ 2 = R n ^ 2 - 1 + 1 := by omega
  apply noFourthDifference (show 0 < x by nlinarith) (show x < R n by nlinarith) cp
    (z := R n ^ 2 - 1)
  rw [show R n ^ 4 = (R n ^ 2)^2 by ring]
  nlinarith [congrArg (fun a : ℕ => a^2) t]

def Lift (p q : ℕ) := q.Prime ∧ q^3 ∣ Q p ∧ p ∣ q-1 ∧
  Q (q-1) ≡ 1 [MOD q^3] ∧ q^3 ∣ R (q-1)

theorem liftExists {p : ℕ} (hp : p.Prime) (op : Odd p) (big : Powerful (Q p)) :
    ∃ q, Lift p q := by
  obtain ⟨d,u,_,_,_,e⟩ := squareCubeSquarefree (halfPos _) big
  have ne : d ≠ 1 := by
    rintro rfl
    exact nonsquare op hp.one_lt u (by simpa using e)
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd ne
  have cube : q^3 ∣ Q p := by rw [e]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dq 3) _
  have dp := (primeRank hp op hq ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans cube)).1
  exact ⟨q,hq,cube,dp,cubeUnit op cube dp⟩

theorem doubleLift {j : ℕ} (o : Odd j) (lt : 1 < j) (big : Triple (adjacentCenter j)) :
    ∃ p r q s, p ≠ r ∧ q ≠ s ∧ p.Prime ∧ Odd p ∧ r.Prime ∧ Odd r ∧ Lift p q ∧ Lift r s := by
  obtain ⟨p,r,ne,hp,op,a,hr,orr,b⟩ := twoTerminals o lt big
  obtain ⟨q,l⟩ := liftExists hp op a
  obtain ⟨s,k⟩ := liftExists hr orr b
  refine ⟨p,r,q,s,ne,?_,hp,op,hr,orr,l,k⟩
  rintro rfl
  have dq := (dvd_pow_self _ (by decide : 3 ≠ 0)).trans l.2.1
  have ds := (dvd_pow_self _ (by decide : 3 ≠ 0)).trans k.2.1
  obtain ⟨t,ht⟩ := root op dq
  exact ne (((primeRank hp op l.1 dq).2 t ht).symm.trans ((primeRank hr orr k.1 ds).2 t ht))

#print axioms doubleLift


/-- Odd first indices carrying a simple prime. Each index is counted only once. -/
def Active (d : ℕ) := 1 < d ∧ Odd d ∧ ∃ q : ℕ, q.Prime ∧ ¬ q^2 ∣ Q d ∧
  ∀ m : ℕ, Odd m → (q ∣ Q m ↔ d ∣ m)

private lemma activeDivisor {n : ℕ} (o : Odd n) (bad : ¬ Powerful (Q n)) :
    ∃ d, Active d ∧ d ∣ n := by
  unfold Powerful at bad
  push Not at bad
  obtain ⟨q,mem,simple⟩ := bad
  obtain ⟨hq,dq,_⟩ := Nat.mem_primeFactors.mp mem
  obtain ⟨t,ht⟩ := root o dq
  let d := orderOf (unit t ht ^ 2)
  obtain ⟨lt,dn,_⟩ := rank o hq dq ht
  have od := o.of_dvd_nat dn
  refine ⟨d,⟨lt,od,q,hq,?_,?_⟩,dn⟩
  · intro sq
    obtain ⟨u,hu⟩ := dn
    obtain ⟨k,rfl⟩ := o.of_dvd_nat (show u ∣ n by rw [hu]; exact dvd_mul_left _ _)
    apply simple
    unfold halfLucas
    rw [hu,powerCompose]
    have hm := (oddPowerMod 2 (Q d) (R d) k).1
    exact (hm.dvd_iff (dvd_mul_of_dvd_left sq _)).mpr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right sq _) _)
  · intro m om
    rw [hit om ((halfOdd o).2.1.of_dvd_nat dq) ht]
    exact orderOf_dvd_iff_pow_eq_one.symm

theorem rankCover (unbounded : ∀ N, ∃ B, N < h B) {j : ℕ} (lt : 1 < j) (o : Odd j) :
    ∃ d, Active d ∧ (d ∣ j ∨ d ∣ j+2) := by
  obtain ⟨B,hB⟩ := unbounded j
  by_cases x : Powerful (Q j)
  · have y : ¬ Powerful (Q (j+2)) := by
      intro y
      exact hB.not_ge (least ⟨lt,o,pass x,pass y⟩)
    obtain ⟨d,a,b⟩ := activeDivisor (o.add_even (by decide : Even 2)) y
    exact ⟨d,a,.inr b⟩
  · obtain ⟨d,a,b⟩ := activeDivisor o x
    exact ⟨d,a,.inl b⟩

#print axioms rankCover

/- Restrict the divisibility graph to primes congruent to three modulo four. -/
private lemma factorThree {n : ℕ} (e : n % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases h : p % 4 = 3
    · exact ⟨p,hp,h,dp⟩
    obtain ⟨k,rfl⟩ := dp
    have op := (Nat.odd_iff.mpr (show p*k % 2 = 1 by omega)).of_dvd_nat (dvd_mul_right p k)
    rw [Nat.odd_iff] at op
    have l : k < p*k := by
      have kp : 0 < k := Nat.pos_of_ne_zero (fun ez => by simp [ez] at e)
      nlinarith [hp.two_le]
    rw [Nat.mul_mod,show p % 4 = 1 by omega,one_mul,Nat.mod_mod] at e
    obtain ⟨q,hq,m,dq⟩ := ih k l e
    exact ⟨q,hq,m,dvd_mul_of_dvd_right dq _⟩

private lemma cubeThree {n : ℕ} (e : n % 4 = 3)
    (sq : ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ n → q^2 ∣ n) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q^3 ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨p,hp,mp,dp⟩ := factorThree e
    obtain ⟨k,ek⟩ := sq p hp mp dp
    by_cases pk : p ∣ k
    · exact ⟨p,hp,mp,by rw [ek,pow_succ]; exact Nat.mul_dvd_mul (dvd_refl _) pk⟩
    have mk := e
    rw [ek,Nat.mul_mod,Nat.pow_mod,mp,show (3:ℕ)^2 % 4 = 1 by decide,one_mul,Nat.mod_mod] at mk
    have lt : k < n := by
      have a : 1 < p^2 := by nlinarith [hp.two_le]
      rw [ek]; exact lt_mul_of_one_lt_left (by omega) a
    have sub : k ∣ n := by rw [ek]; exact dvd_mul_left _ _
    have sk : ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ k → q^2 ∣ k := by
      intro q hq mq dq
      have cp : q.Coprime p := hq.coprime_iff_not_dvd.mpr fun d =>
        pk ((Nat.prime_dvd_prime_iff_eq hq hp).mp d ▸ dq)
      have big := sq q hq mq (dq.trans sub)
      rw [ek] at big
      exact ((cp.pow_left 2).pow_right 2).dvd_of_dvd_mul_left big
    obtain ⟨q,hq,mq,dq⟩ := ih k lt mk sk
    exact ⟨q,hq,mq,dq.trans sub⟩

private lemma oddTraceModFour {n : ℕ} (o : Odd n) : Q n % 4 = n % 4 := by
  obtain ⟨k,rfl⟩ := o
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, (step (2*k+1+1)).1,
      (step (2*k+1)).1, (step (2*k+1)).2]
    omega

private theorem classTerminal {n : ℕ} (o : Odd n) (big : Powerful (Q n))
    (start : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n ∧
      ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ Q p → q^2 ∣ Q p := by
  let s := n.primeFactors.filter fun p => p % 4 = 3
  obtain ⟨r,hr,mr,dr⟩ := start
  have nz : n ≠ 0 := by rw [Nat.odd_iff] at o; omega
  have ne : s.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,dr,nz⟩,mr⟩⟩
  let p := s.max' ne
  obtain ⟨mem,mp⟩ := Finset.mem_filter.mp (s.max'_mem ne)
  obtain ⟨hp,dp,_⟩ := Nat.mem_primeFactors.mp mem
  have op := o.of_dvd_nat dp
  have sq : ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ Q p → q^2 ∣ Q p := by
    intro q hq mq dq
    by_contra bad
    obtain ⟨u,hu⟩ := dp
    have ou := o.of_dvd_nat (show u ∣ n by rw [hu]; exact dvd_mul_left _ _)
    have du := halfForce op ou hu big q hq dq bad
    have dn : q ∣ n := by rw [hu]; exact dvd_mul_of_dvd_right du _
    have le : q ≤ p := Finset.le_max' s q (Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hq,dn,nz⟩,mq⟩)
    have l := hq.two_le
    have := Nat.le_of_dvd (by omega : 0 < q-1) (primeRank hp op hq dq).1
    omega
  exact ⟨p,hp,mp,dp,sq⟩

theorem restrictedLift {n : ℕ} (o : Odd n) (big : Powerful (Q n))
    (start : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n) :
    ∃ p q : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ Lift p q := by
  obtain ⟨p,hp,mp,dp,sq⟩ := classTerminal o big start
  have op := o.of_dvd_nat dp
  obtain ⟨q,hq,mq,dq⟩ := cubeThree ((oddTraceModFour op).trans mp) sq
  have d := (primeRank hp op hq ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans dq)).1
  exact ⟨p,q,hp,dp,mp,mq,hq,dq,d,cubeUnit op dq d⟩

theorem adjacentRestrictedLift {j : ℕ} (o : Odd j) (tr : Triple (adjacentCenter j)) :
    ∃ p q : ℕ, p.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ Lift p q := by
  obtain ⟨a,b⟩ := (adjacentIff o).mp tr
  by_cases e : j % 4 = 3
  · obtain ⟨p,q,hp,_,mp,mq,l⟩ := restrictedLift o a (factorThree e)
    exact ⟨p,q,hp,mp,mq,l⟩
  · have m : (j+2) % 4 = 3 := by rw [Nat.odd_iff] at o; omega
    obtain ⟨p,q,hp,_,mp,mq,l⟩ := restrictedLift (o.add_even (by decide : Even 2)) b (factorThree m)
    exact ⟨p,q,hp,mp,mq,l⟩

/-- It suffices to continue just the 3 mod 4 branch at every prime of this class. -/
theorem escapeOfClassWitness
    (next : ∀ p : ℕ, p.Prime → p % 4 = 3 →
      ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ∣ Q p ∧ ¬ q^2 ∣ Q p)
    (B : ℕ) : threshold B < h B := by
  apply (dichotomy B).resolve_right
  intro st
  obtain ⟨a,b⟩ := (adjacentIff (spec B).2.1).mp st.1
  have impossible {n : ℕ} (o : Odd n) (big : Powerful (Q n)) (m : n % 4 = 3) : False := by
    obtain ⟨p,hp,mp,dp,sq⟩ := classTerminal o big (factorThree m)
    obtain ⟨q,hq,mq,dq,bad⟩ := next p hp mp
    exact bad (sq q hq mq dq)
  have o := (spec B).2.1
  by_cases e : h B % 4 = 3
  · exact impossible o a e
  · exact impossible (o.add_even (by decide : Even 2)) b (by rw [Nat.odd_iff] at o; omega)

#print axioms escapeOfClassWitness
#print axioms adjacentRestrictedLift

/- Each prime-power layer has its own first occurrence. -/
private lemma layerQuotient {m p : ℕ} (om : Odd m) (op : Odd p) :
    ∃ w, Q (m*p) = Q m * w ∧ w ≡ p [MOD Q m] := by
  obtain ⟨k,rfl⟩ := op
  have h : Q (m*(2*k+1)) ≡ (2*k+1)*Q m*(2*R m^2)^k [MOD Q m*Q m] := by
    unfold halfLucas R
    rw [powerCompose]
    exact (oddPowerMod 2 (Q m) (R m) k).1
  obtain ⟨w,hw⟩ := (h.dvd_iff (dvd_mul_right (Q m) (Q m))).mpr
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  rw [hw, mul_comm (2*k+1) (Q m), mul_assoc] at h
  have t : 2*R m^2 ≡ 1 [MOD Q m] := by
    rw [← norm om]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ (by decide : 2 ≠ 0))).add_right 1
  refine ⟨w,hw,(Nat.ModEq.mul_left_cancel' (halfPos m).ne' h).trans ?_⟩
  simpa using (t.pow k).mul_left (2*k+1)

open scoped NumberTheorySymbols

def layer (m i : ℕ) := Q (m*i) / Q m

private lemma layerEq {m i : ℕ} (om : Odd m) (oi : Odd i) :
    Q (m*i) = Q m * layer m i := by
  obtain ⟨w,e,_⟩ := layerQuotient om oi
  unfold layer
  rw [e, Nat.mul_div_cancel_left _ (halfPos m)]

private lemma layerFour {m i : ℕ} (om : Odd m) (oi : Odd i) :
    layer m i % 4 = i % 4 := by
  have h : Q m * layer m i ≡ Q m*i [MOD 4] := by
    rw [← layerEq om oi]
    exact (show Q (m*i) ≡ m*i [MOD 4] from oddTraceModFour (om.mul oi)).trans
      ((show Q m ≡ m [MOD 4] from oddTraceModFour om).symm.mul_right i)
  exact Nat.ModEq.cancel_left_of_coprime
    ((Nat.coprime_two_left.mpr (halfOdd om).2.1).pow_left 2) h

private lemma layerOdd {m i : ℕ} (om : Odd m) (oi : Odd i) : Odd (layer m i) := by
  have := layerFour om oi
  rw [Nat.odd_iff] at oi ⊢
  omega

private lemma traceDouble (b c : ℕ) (ob : Odd b) :
    Q (2*b+c) = 2*Q b*Q (b+c) + Q c := by
  have h := norm ob
  rw [two_mul,add_assoc]
  unfold halfLucas R at *
  rw [pellPowerAdd 2 1 1 b (b+c),pellPowerAdd 2 1 1 b c]
  dsimp only
  linear_combination (pellPower 2 1 1 c).1 * h.symm

private lemma traceReflect (c d : ℕ) (ed : Even d) :
    Q (c+d+d) + Q c = 2*Q (c+d)*Q d := by
  have h : Q d^2 = 2*R d^2+1 := by
    obtain ⟨k,hk⟩ := ed
    rw [← two_mul] at hk
    unfold halfLucas R
    rw [hk,powerCompose]
    exact normPower (D := 2) (A := 3) (B := 2) (by decide) k
  unfold halfLucas R at *
  rw [pellPowerAdd 2 1 1 (c+d) d,pellPowerAdd 2 1 1 c d]
  dsimp only
  linear_combination (pellPower 2 1 1 c).1 * h.symm

private lemma jadd {x y z : ℕ} (h : z ∣ x+y) :
    J(x | z) = J(-(y:ℤ) | z) := by
  apply jacobiSym.mod_left'
  apply Int.modEq_iff_dvd.mpr
  rw [show -(y:ℤ)-x = -↑(x+y : ℕ) by push_cast; ring, Int.dvd_neg]
  exact_mod_cast h

private lemma jstep {x y z : ℕ} (h : ∃ k, x = z*k + y) :
    J(x | z) = J(y | z) := by
  obtain ⟨k,rfl⟩ := h
  apply jacobiSym.mod_left'
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-(k:ℤ),by push_cast; ring⟩


/-- Jacobi symbols of odd trace quotients reproduce those of their indices. -/
theorem layerJacobi {m : ℕ} (om : Odd m) (a b : ℕ) (oa : Odd a) (ob : Odd b) :
    J(layer m a | layer m b) = J(a | b) := by
  suffices main : ∀ N x y : ℕ, x+y = N → Odd x → Odd y →
      J(layer m x | layer m y) = J(x | y) from main _ a b rfl oa ob
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have reduce (x y : ℕ) (sum : x+y = N) (ox : Odd x) (oy : Odd y) (le : y ≤ x) :
        J(layer m x | layer m y) = J(x | y) := by
      have px := Nat.odd_iff.mp ox
      have py := Nat.odd_iff.mp oy
      by_cases eq : x = y
      · subst x
        by_cases one : y = 1
        · rw [one,show layer m 1 = 1 by unfold layer; rw [mul_one,Nat.div_self (halfPos m)]]
        have lt : 1 < layer m y := by
          have pm := Nat.odd_iff.mp om
          have mm : m+1 ≤ m*y := by nlinarith [show 2 ≤ y by omega, show 1 ≤ m by omega]
          have h := monotoneQ mm
          rw [(step m).1,layerEq om oy] at h
          have pos : 0 < R m := by nlinarith [norm om]
          by_contra! bad
          have := Nat.mul_le_mul_left (Q m) bad
          omega
        have diag (t : ℕ) (ht : 1 < t) : J(t | t) = 0 :=
          (jstep (x:=t) (y:=0) (z:=t) ⟨1,by ring⟩).trans (jacobiSym.zero_left ht)
        rw [diag _ lt,diag y (by omega)]
      by_cases large : 2*y < x
      · let c := x-2*y
        have oc : Odd c := Nat.odd_iff.mpr (by omega)
        have shift : layer m x = layer m y*(2*Q (m*y+m*c))+layer m c := by
          apply Nat.eq_of_mul_eq_mul_left (halfPos m)
          rw [mul_add,← mul_assoc,← layerEq om ox,← layerEq om oy,← layerEq om oc,
            show m*x=2*(m*y)+m*c by rw [show x=2*y+c by omega]; ring,
            traceDouble _ _ (om.mul oy)]
          ring
        exact (jstep ⟨_,shift⟩).trans ((ih (c+y) (by omega) c y rfl oc oy).trans
          (jstep (x:=x) (z:=y) (y:=c) ⟨2,by omega⟩).symm)
      let c := 2*y-x
      let d := x-y
      have oc : Odd c := Nat.odd_iff.mpr (by omega)
      have ed : Even d := Nat.even_iff.mpr (by omega)
      have shift : layer m y ∣ layer m x + layer m c := by
        refine ⟨2*Q (m*d),?_⟩
        apply Nat.eq_of_mul_eq_mul_left (halfPos m)
        rw [mul_add,← mul_assoc,← layerEq om ox,← layerEq om oy,← layerEq om oc]
        have h := traceReflect (m*c) (m*d) (ed.mul_left m)
        rw [show m*c+m*d=m*y by rw [← mul_add,show c+d=y by omega],
            show m*y+m*d=m*x by rw [← mul_add,show y+d=x by omega]] at h
        rw [h]
        ring
      have dv : y ∣ x+c := ⟨2,by omega⟩
      rw [jadd shift,jadd dv,jacobiSym.neg _ (layerOdd om oy),jacobiSym.neg _ oy,
        ih (c+y) (by omega) c y rfl oc oy,ZMod.χ₄_nat_mod_four (layer m y),
        layerFour om oy,← ZMod.χ₄_nat_mod_four y]
    intro x y sum ox oy
    rcases le_total y x with h|h
    · exact reduce x y sum ox oy h
    rw [← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp (layerOdd om ox))
          (Nat.odd_iff.mp (layerOdd om oy)),
        ← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp ox) (Nat.odd_iff.mp oy),
        layerFour om ox,layerFour om oy,reduce y x (by omega) oy ox h]

theorem layerNotSquare {m l : ℕ} (om : Odd m) (ol : Odd l) (pl : l.Prime) :
    ¬ IsSquare (layer m l) := by
  let : Fact l.Prime := ⟨pl⟩
  have char : ringChar (ZMod l) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    have := Nat.odd_iff.mp ol
    omega
  obtain ⟨v,hv⟩ := FiniteField.exists_nonsquare char
  obtain ⟨a,oa,cv⟩ : ∃ a : ℕ, Odd a ∧ (a : ZMod l) = v := by
    by_cases h : Odd v.val
    · exact ⟨_,h,ZMod.natCast_zmod_val _⟩
    refine ⟨v.val+l,?_,by simp⟩
    rw [Nat.odd_iff] at h ol ⊢
    omega
  have h : J(a | l) = -1 := by
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one,Int.cast_natCast,cv]
    exact hv
  rintro ⟨z,hz⟩
  rw [← layerJacobi om a l oa ol,hz,← sq,jacobiSym.pow_right] at h
  exact (sq_nonneg _).not_gt (h.trans_lt (by decide))

#print axioms layerJacobi
#print axioms layerNotSquare

/-- In a sorted descent, every odd prime multiplier forces a new cube.
The new prime need not have full rank m*l. -/
theorem freshLayerCube {m l : ℕ} (om : Odd m) (ol : Odd l) (pl : l.Prime)
    (small : ∀ r ∈ m.primeFactors, l ≤ r)
    (big : Powerful (Q (m*l))) :
    ∃ q : ℕ, q.Prime ∧ ¬ q ∣ Q m ∧ q^3 ∣ Q (m*l) ∧ l ∣ q-1 ∧
      (¬ q ∣ m → Q (q-1) ≡ 1 [MOD q^3] ∧ q^3 ∣ R (q-1)) := by
  obtain ⟨w,e,c⟩ := layerQuotient om ol
  have wp : 0 < w := by have h := halfPos (m*l); rw [e] at h; exact Nat.pos_of_mul_pos_left h
  have fresh (q : ℕ) (hq : q.Prime) (dw : q ∣ w) : ¬ q ∣ Q m := by
    intro old
    have same := (Nat.prime_dvd_prime_iff_eq hq pl).mp ((c.dvd_iff old).mp dw)
    obtain ⟨t,ht⟩ := root om old
    obtain ⟨lt,dm,dq⟩ := rank om hq old ht
    obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd lt.ne'
    have le := small r (Nat.mem_primeFactors.mpr ⟨hr,dr.trans dm,by obtain ⟨k,hk⟩ := om; omega⟩)
    have := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1) (dr.trans dq)
    have := hq.two_le
    omega
  have bw : Powerful w := by
    intro q h
    obtain ⟨hq,dw,_⟩ := Nat.mem_primeFactors.mp h
    have sq := big q (Nat.mem_primeFactors.mpr ⟨hq,by rw [e]; exact dvd_mul_of_dvd_right dw _,
      (halfPos _).ne'⟩)
    rw [e] at sq
    exact ((hq.coprime_iff_not_dvd.mpr (fresh q hq dw)).pow_left 2).dvd_of_dvd_mul_left sq
  obtain ⟨a,z,_,_,_,ha⟩ := squareCubeSquarefree wp bw
  have ne : a ≠ 1 := by
    intro one
    apply layerNotSquare om ol pl
    refine ⟨z,?_⟩
    rw [Nat.eq_of_mul_eq_mul_left (halfPos m) ((layerEq om ol).symm.trans e)]
    simpa [one,sq] using ha
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd ne
  have cube : q^3 ∣ w := by rw [ha]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dq 3) _
  have dw := (dvd_pow_self q (by decide : 3 ≠ 0)).trans cube
  have dn : q ∣ Q (m*l) := by rw [e]; exact dvd_mul_of_dvd_right dw _
  have cc : q^3 ∣ Q (m*l) := by rw [e]; exact dvd_mul_of_dvd_right cube _
  obtain ⟨t,ht⟩ := root (om.mul ol) dn
  let r := orderOf (unit t ht ^ 2)
  obtain ⟨_,dr,dp⟩ := rank (om.mul ol) hq dn ht
  have oq := (halfOdd (om.mul ol)).2.1.of_dvd_nat dn
  have nd : ¬ r ∣ m := fun h => fresh q hq dw
    ((hit om oq ht).mpr (orderOf_dvd_iff_pow_eq_one.mp h))
  have lr : l ∣ r := by
    by_contra no
    exact nd ((pl.coprime_iff_not_dvd.mpr no).symm.dvd_of_dvd_mul_right dr)
  have rd : q ∣ Q r := (hit ((om.mul ol).of_dvd_nat dr) oq ht).mpr (pow_orderOf_eq_one _)
  refine ⟨q,hq,fresh q hq dw,cc,lr.trans dp,?_⟩
  intro outside
  have orank : Odd r := (om.mul ol).of_dvd_nat dr
  obtain ⟨s,hs⟩ := dr
  have su : Odd s := (om.mul ol).of_dvd_nat (show s ∣ m*l by rw [hs]; exact dvd_mul_left _ _)
  obtain ⟨v,ev,cv⟩ := layerQuotient orank su
  have cop : ¬ q ∣ v := by
    intro div
    have qs := (cv.dvd_iff rd).mp div
    have qm := (hq.dvd_mul.mp (show q ∣ m*l by rw [hs]; exact dvd_mul_of_dvd_right qs _))
    rcases qm with h|h
    · exact outside h
    have same := (Nat.prime_dvd_prime_iff_eq hq pl).mp h
    have le := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1) (lr.trans dp)
    have := hq.two_le
    omega
  rw [hs,ev] at cc
  exact cubeUnit orank
    (((hq.coprime_iff_not_dvd.mpr cop).pow_left 3).dvd_of_dvd_mul_right cc) dp

#print axioms freshLayerCube

/-- Each prime factor of the odd index, counted with multiplicity, costs a
distinct prime cube in the powerful trace. -/
theorem cubeCount {n : ℕ} (on' : Odd n) (big : Powerful (Q n)) :
    n.primeFactorsList.length ≤ ((Q n).primeFactors.filter (fun q => q^3 ∣ Q n)).card := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases one : n = 1
    · simp [one]
    let l := n.minFac
    let m := n / l
    have pl : l.Prime := Nat.minFac_prime one
    have eq : m*l = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
    have dm : m ∣ n := ⟨l,eq.symm⟩
    have om := on'.of_dvd_nat dm
    have ol := on'.of_dvd_nat (Nat.minFac_dvd n)
    have small : ∀ r ∈ m.primeFactors, l ≤ r := by
      intro r hr
      obtain ⟨pr,dr,_⟩ := Nat.mem_primeFactors.mp hr
      exact Nat.minFac_le_of_dvd pr.two_le (dr.trans dm)
    rw [← eq] at big ⊢
    have old := peelSmall om ol (fun t ht => by
      obtain ⟨pt,dv,_⟩ := Nat.mem_primeFactors.mp ht
      rw [(Nat.prime_dvd_prime_iff_eq pt pl).mp dv]
      exact small) big
    obtain ⟨q,hq,no,cube,_⟩ := freshLayerCube om ol pl small big
    have lower := ih m (Nat.div_lt_self (by have := Nat.odd_iff.mp on'; omega) pl.one_lt) om old
    let S := (Q m).primeFactors.filter (fun r => r^3 ∣ Q m)
    have fresh : q ∉ S := fun h => no (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).2.1
    have sub : insert q S ⊆ (Q (m*l)).primeFactors.filter (fun r => r^3 ∣ Q (m*l)) := by
      intro r hr
      have pair : r.Prime ∧ r^3 ∣ Q (m*l) := by
        rcases Finset.mem_insert.mp hr with rfl|h
        · exact ⟨hq,cube⟩
        obtain ⟨mem,d⟩ := Finset.mem_filter.mp h
        exact ⟨(Nat.mem_primeFactors.mp mem).1,d.trans ⟨_,layerEq om ol⟩⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨pair.1,(dvd_pow_self r (by decide : 3 ≠ 0)).trans pair.2,(halfPos _).ne'⟩,pair.2⟩
    have len := (Nat.perm_primeFactorsList_mul (show m ≠ 0 by
      have := Nat.odd_iff.mp om; omega) pl.ne_zero).length_eq
    rw [List.length_append,Nat.primeFactorsList_prime pl,List.length_singleton] at len
    apply le_trans _ (Finset.card_le_card sub)
    rw [len,Finset.card_insert_of_notMem fresh]
    exact Nat.add_le_add_right lower 1

#print axioms cubeCount


/-- A two-prime index needs distinct cubes, even when the primes are equal. -/
theorem twoLayerCubes {p l : ℕ} (pp : p.Prime) (op : Odd p) (pl : l.Prime)
    (ol : Odd l) (le : l ≤ p) (big : Powerful (Q (p*l))) :
    ∃ a q : ℕ, a ≠ q ∧ Lift p a ∧ q.Prime ∧ l ∣ q-1 ∧
      ¬ q ∣ Q p ∧ (a*q)^3 ∣ Q (p*l) := by
  have small : ∀ r ∈ p.primeFactors, l ≤ r := by
    intro r hr
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hr
    exact le.trans_eq ((Nat.prime_dvd_prime_iff_eq pr pp).mp dv).symm
  have old := peelSmall op ol (fun t ht => by
    obtain ⟨pt,dv,_⟩ := Nat.mem_primeFactors.mp ht
    rw [(Nat.prime_dvd_prime_iff_eq pt pl).mp dv]
    exact small) big
  obtain ⟨a,ha⟩ := liftExists pp op old
  obtain ⟨q,hq,no,cube,dq,_⟩ := freshLayerCube op ol pl small big
  have ne : a ≠ q := by
    intro eq
    apply no
    rw [← eq]
    exact (dvd_pow_self _ (by decide : 3 ≠ 0)).trans ha.2.1
  obtain ⟨w,e,_⟩ := layerQuotient op ol
  refine ⟨a,q,ne,ha,hq,dq,no,?_⟩
  rw [mul_pow]
  apply (Nat.Coprime.pow 3 3 ((Nat.coprime_primes ha.1 hq).mpr ne)).mul_dvd_of_dvd_of_dvd _ cube
  rw [e]
  exact dvd_mul_of_dvd_left ha.2.1 _

#print axioms twoLayerCubes

/-- A prime dividing a new layer cannot be inherited from its predecessor. -/
private lemma layerRank {p k q w : ℕ} (hp : p.Prime) (op : Odd p)
    (e : Q (p^k*p) = Q (p^k)*w) (c : w ≡ p [MOD Q (p^k)])
    (hq : q.Prime) (dw : q ∣ w) :
    q ∣ Q (p^(k+1)) ∧ p^(k+1) ∣ q-1 ∧
    (∀ m, Odd m → (q ∣ Q m ↔ p^(k+1) ∣ m)) ∧
    (q^2 ∣ Q (p^(k+1)) → q^2 ∣ w) := by
  have prev : ¬ q ∣ Q (p^k) := by
    intro old
    have qp := (Nat.prime_dvd_prime_iff_eq hq hp).mp ((c.dvd_iff old).mp dw)
    obtain ⟨t,ht⟩ := root op.pow old
    obtain ⟨l,d,b⟩ := rank op.pow hq old ht
    obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow hp).mp d
    rw [ha] at l b
    have pa : a ≠ 0 := fun z => by simp [z] at l
    have le := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1)
      ((dvd_pow_self p pa).trans b)
    have := hp.two_le
    omega
  have hitNext : q ∣ Q (p^(k+1)) := by
    rw [pow_succ p k,e]; exact dvd_mul_of_dvd_right dw _
  obtain ⟨t,ht⟩ := root op.pow hitNext
  obtain ⟨_,dn,dp⟩ := rank op.pow hq hitNext ht
  have oq := (halfOdd (op.pow : Odd (p^(k+1)))).2.1.of_dvd_nat hitNext
  obtain ⟨a,le,ha⟩ := (Nat.dvd_prime_pow hp).mp dn
  have al : a = k+1 := by
    by_contra bad
    apply prev
    rw [hit op.pow oq ht, ← orderOf_dvd_iff_pow_eq_one, ha]
    exact pow_dvd_pow _ (by omega)
  rw [al] at ha
  rw [ha] at dp
  refine ⟨hitNext,dp,?_,?_⟩
  · intro m om
    rw [hit om oq ht, ← orderOf_dvd_iff_pow_eq_one, ha]
  · rw [pow_succ p k,e]
    exact ((hq.coprime_iff_not_dvd.mpr prev).pow_left 2).dvd_of_dvd_mul_left

/-- At every positive power of a class-three prime, a new class-three prime
occurs either once or at least three times. -/
theorem layerAlternative {p : ℕ} (hp : p.Prime) (mp : p % 4 = 3) (k : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ p^(k+1) ∣ q-1 ∧
      (∀ m, Odd m → (q ∣ Q m ↔ p^(k+1) ∣ m)) ∧
      (¬ q^2 ∣ Q (p^(k+1)) ∨ Lift (p^(k+1)) q) := by
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have om : Odd (p^k) := op.pow
  obtain ⟨w,e,c⟩ := layerQuotient om op
  have mw : w % 4 = 3 := by
    have h : Q (p^k)*w ≡ Q (p^k)*p [MOD 4] := by
      rw [← e]
      exact (show Q (p^k*p) ≡ p^k*p [MOD 4] from oddTraceModFour (om.mul op)).trans
        ((show Q (p^k) ≡ p^k [MOD 4] from oddTraceModFour om).symm.mul_right p)
    have cp : Nat.Coprime 4 (Q (p^k)) := (Nat.coprime_two_left.mpr (halfOdd om).2.1).pow_left 2
    exact Eq.trans (Nat.ModEq.cancel_left_of_coprime cp h : w%4 = p%4) mp
  by_cases all : ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ w → q^2 ∣ w
  · obtain ⟨q,hq,mq,cube⟩ := cubeThree mw all
    obtain ⟨_,dp,r,_⟩ := layerRank hp op e c hq ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans cube)
    have d : q^3 ∣ Q (p^(k+1)) := by rw [pow_succ p k,e]; exact dvd_mul_of_dvd_right cube _
    exact ⟨q,hq,mq,dp,r,.inr ⟨hq,d,dp,cubeUnit op.pow d dp⟩⟩
  · push Not at all
    obtain ⟨q,hq,mq,dq,simple⟩ := all
    obtain ⟨_,dp,r,pull⟩ := layerRank hp op e c hq dq
    exact ⟨q,hq,mq,dp,r,.inl (fun h => simple (pull h))⟩

#print axioms layerAlternative

/-- Distinct layers require distinct primes. A simple factor has to be
paid for by a larger prime divisor of the index. -/
theorem layerInjection {n : ℕ} (o : Odd n) (big : Powerful (Q n))
    (S : Finset ℕ) (layers : ∀ d ∈ S, d ∣ n ∧ ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧ d = p^(k+1)) :
    ∃ f : ℕ → ℕ, Set.InjOn f S ∧ ∀ d ∈ S, (f d).Prime ∧ f d % 4 = 3 ∧
      (∀ m, Odd m → (f d ∣ Q m ↔ d ∣ m)) ∧
      ((d < f d ∧ f d ∣ n) ∨ Lift d (f d)) := by
  classical
  have aux : ∀ d : ℕ, ∃ q : ℕ, d ∈ S → q.Prime ∧ q % 4 = 3 ∧
      (∀ m, Odd m → (q ∣ Q m ↔ d ∣ m)) ∧ ((d < q ∧ q ∣ n) ∨ Lift d q) := by
    intro d
    by_cases mem : d ∈ S
    · obtain ⟨dn,p,k,hp,mp,rfl⟩ := layers d mem
      obtain ⟨q,hq,mq,dp,r,alt⟩ := layerAlternative hp mp k
      refine ⟨q,fun _ => ⟨hq,mq,r,alt.imp_left fun simple => ?_⟩⟩
      have od := o.of_dvd_nat dn
      obtain ⟨u,e⟩ := dn
      have ou := o.of_dvd_nat (show u ∣ n by rw [e]; exact dvd_mul_left _ _)
      have du := halfForce od ou e big q hq ((r _ od).mpr (dvd_refl _)) simple
      have l := hq.two_le
      have := Nat.le_of_dvd (by omega : 0 < q-1) dp
      exact ⟨by omega,by rw [e]; exact dvd_mul_of_dvd_right du _⟩
    · exact ⟨0,fun h => (mem h).elim⟩
  choose f hf using aux
  refine ⟨f,?_,hf⟩
  intro a ha b hb eq
  have ra := (hf a ha).2.2.1
  have rb := (hf b hb).2.2.1
  rw [eq] at ra
  have oa := o.of_dvd_nat (layers a ha).1
  have ob := o.of_dvd_nat (layers b hb).1
  exact Nat.dvd_antisymm ((ra b ob).mp ((rb b ob).mpr (dvd_refl _)))
    ((rb a oa).mp ((ra a oa).mpr (dvd_refl _)))

#print axioms layerInjection

/-- At a cutoff L, each layer at or above L needs either a distinct
class-three prime of n above L, or a distinct cubic lift. -/
theorem layerCount {n L : ℕ} (o : Odd n) (big : Powerful (Q n))
    (S : Finset ℕ) (layers : ∀ d ∈ S, d ∣ n ∧ ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧ d = p^(k+1))
    (cut : ∀ d ∈ S, L ≤ d) :
    ∃ C : Finset ℕ,
      S.card ≤ (n.primeFactors.filter (fun q => q % 4 = 3 ∧ L < q)).card + C.card ∧
      ∀ q ∈ C, q % 4 = 3 ∧ ¬ q ∣ n ∧ ∃ d ∈ S, Lift d q ∧
        ∀ m, Odd m → (q ∣ Q m ↔ d ∣ m) := by
  obtain ⟨f,inj,hf⟩ := layerInjection o big S layers
  let T := n.primeFactors.filter fun q => q % 4 = 3 ∧ L < q
  refine ⟨S.image f \ T,?_,?_⟩
  · have sub : S.image f ⊆ T ∪ (S.image f \ T) := by
      intro q hq
      by_cases mem : q ∈ T
      · exact Finset.mem_union.mpr (.inl mem)
      · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨hq,mem⟩))
    have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rwa [Finset.card_image_of_injOn inj] at le
  · intro q hq
    obtain ⟨im,notT⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp im
    obtain ⟨prime,mq,r,alt⟩ := hf d hd
    have lt : d < f d := by
      rcases alt with h|h
      · exact h.1
      · have := prime.two_le
        have := Nat.le_of_dvd (by omega : 0 < f d-1) h.2.2.1
        omega
    have nd : ¬ f d ∣ n := fun dn => notT (Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨prime,dn,by rw [Nat.odd_iff] at o; omega⟩,mq,(cut d hd).trans_lt lt⟩)
    exact ⟨mq,nd,d,hd,alt.resolve_left (fun h => nd h.2),r⟩

#print axioms layerCount

/-- Transfer a covered interval to a lower bound for *every* prime factor.
Pick p in the inverse class of the integer just before the interval. -/
theorem coveredGap {p q Y a G : ℕ} (hp : p.Prime) (op : Odd p)
    (res : p*a ≡ 1 [MOD primorial Y])
    (cover : ∀ k : ℕ, 0 < k → k ≤ G → ∃ r : ℕ, r.Prime ∧ r ≤ Y ∧ r ∣ k+a)
    (hq : q.Prime) (dq : q ∣ Q p) : (G+1)*p < q := by
  obtain ⟨k,e⟩ := (primeRank hp op hq dq).1
  have qp := hq.two_le
  have eq : q = p*k + 1 := by omega
  have kp : 0 < k := Nat.pos_of_ne_zero (fun z => by simp [z] at eq; omega)
  have yp : Y < p := by
    by_contra! bad
    exact hp.not_dvd_one ((res.dvd_iff (hp.dvd_primorial_iff.mpr bad)).mp (dvd_mul_right p a))
  have gk : G < k := by
    by_contra! bad
    obtain ⟨r,hr,le,d⟩ := cover k kp bad
    have h := (res.of_dvd (hr.dvd_primorial_iff.mpr le)).add_left (p*k)
    rw [← mul_add,← eq] at h
    have rq := (h.dvd_iff (dvd_refl r)).mp (dvd_mul_of_dvd_right d p)
    have := (Nat.prime_dvd_prime_iff_eq hr hq).mp rq
    have := Nat.le_mul_of_pos_right p kp
    omega
  rw [eq,mul_comm (G+1)]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_left p gk)

#print axioms coveredGap

/- Finite forward closure on the full graph, including both odd residue classes. -/
def Edge (p q : ℕ) :=
  p.Prime ∧ Odd p ∧ q.Prime ∧ q ∣ Q p ∧ ¬ q^2 ∣ Q p

def ForwardClosed (S : Finset ℕ) := ∀ ⦃p q⦄, p ∈ S → Edge p q → q ∈ S
def Trapped (p : ℕ) := ∃ S : Finset ℕ, p ∈ S ∧ ForwardClosed S
def NoTrap := ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ Trapped p

theorem Edge.lt {p q : ℕ} (e : Edge p q) : p < q := by
  obtain ⟨hp,op,hq,dq,_⟩ := e
  have := hq.two_le
  have := Nat.le_of_dvd (by omega : 0 < q-1) (primeRank hp op hq dq).1
  omega

theorem Edge.uniqueParent {p r q : ℕ} (a : Edge p q) (b : Edge r q) : p = r := by
  obtain ⟨hp,op,hq,d,_⟩ := a
  obtain ⟨hr,orr,_,e,_⟩ := b
  obtain ⟨t,ht⟩ := root op d
  exact ((primeRank hp op hq d).2 t ht).symm.trans ((primeRank hr orr hq e).2 t ht)

theorem singletonClosed {p : ℕ} (hp : p.Prime) (op : Odd p) :
    ForwardClosed {p} ↔ Powerful (Q p) := by
  constructor
  · intro cl q mem
    obtain ⟨hq,dq,_⟩ := Nat.mem_primeFactors.mp mem
    by_contra bad
    have e : Edge p q := ⟨hp,op,hq,dq,bad⟩
    exact e.lt.ne' (Finset.mem_singleton.mp (cl (Finset.mem_singleton_self p) e))
  · intro big r q mem e
    obtain rfl := Finset.mem_singleton.mp mem
    obtain ⟨_,_,hq,dq,bad⟩ := e
    exact (bad (big q (Nat.mem_primeFactors.mpr ⟨hq,dq,(halfPos _).ne'⟩))).elim

/-- The finite union of the traps of all children, together with the parent,
is a trap. This uses finite branching, not a uniform bound on the children. -/
theorem trappedIff (p : ℕ) : Trapped p ↔ ∀ q, Edge p q → Trapped q := by
  classical
  constructor
  · rintro ⟨S,m,c⟩ q e
    exact ⟨S,c m e,c⟩
  · intro all
    have aux : ∀ q, ∃ S : Finset ℕ, ForwardClosed S ∧ (Edge p q → q ∈ S) := by
      intro q
      by_cases e : Edge p q
      · obtain ⟨S,m,c⟩ := all q e
        exact ⟨S,c,fun _ => m⟩
      · exact ⟨∅,fun _ _ h _ => by simp at h,fun h => (e h).elim⟩
    choose S hs using aux
    refine ⟨insert p ((Q p).primeFactors.biUnion S),Finset.mem_insert_self _ _,?_⟩
    intro a b ha ab
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_insert.mp ha with rfl|m
    · exact Finset.mem_biUnion.mpr ⟨b,Nat.mem_primeFactors.mpr
        ⟨ab.2.2.1,ab.2.2.2.1,(halfPos _).ne'⟩,(hs b).2 ab⟩
    · obtain ⟨i,mi,ai⟩ := Finset.mem_biUnion.mp m
      exact Finset.mem_biUnion.mpr ⟨i,mi,(hs i).1 ai ab⟩

def Ray (p : ℕ) (f : ℕ → ℕ) := f 0 = p ∧ ∀ i, Edge (f i) (f (i+1))

theorem rayIff (p : ℕ) : ¬ Trapped p ↔ ∃ f, Ray p f := by
  classical
  constructor
  · intro start
    have stepFree : ∀ a : {x // ¬ Trapped x}, ∃ b : {x // ¬ Trapped x}, Edge a.val b.val := by
      intro a
      have h := a.property
      rw [trappedIff] at h
      push Not at h
      obtain ⟨q,e,nq⟩ := h
      exact ⟨⟨q,nq⟩,e⟩
    choose step hs using stepFree
    let f : ℕ → {x // ¬ Trapped x} := Nat.rec ⟨p,start⟩ (fun _ a => step a)
    exact ⟨fun i => (f i).val,rfl,fun i => hs (f i)⟩
  · rintro ⟨f,e,edges⟩ ⟨S,m,c⟩
    have ne : S.Nonempty := ⟨p,m⟩
    have aux (i : ℕ) : f i ∈ S ∧ i ≤ f i := by
      induction i with
      | zero => exact ⟨e.symm ▸ m,Nat.zero_le _⟩
      | succ i ih => exact ⟨c ih.1 (edges i),Nat.succ_le_of_lt (ih.2.trans_lt (edges i).lt)⟩
    obtain ⟨mem,le⟩ := aux (S.max' ne + 1)
    exact (Nat.not_succ_le_self _) (le.trans (Finset.le_max' _ _ mem))

theorem indexClosed {n : ℕ} (o : Odd n) (big : Powerful (Q n)) :
    ForwardClosed n.primeFactors := by
  intro p q mem e
  obtain ⟨_,⟨u,hu⟩,nz⟩ := Nat.mem_primeFactors.mp mem
  obtain ⟨_,op,hq,dq,bad⟩ := e
  have ou := o.of_dvd_nat (show u ∣ n by rw [hu]; exact dvd_mul_left _ _)
  have du := halfForce op ou hu big q hq dq bad
  exact Nat.mem_primeFactors.mpr ⟨hq,by rw [hu]; exact dvd_mul_of_dvd_right du _,nz⟩

theorem escapeOfNoTrap (nt : NoTrap) (B : ℕ) : threshold B < h B := by
  apply (dichotomy B).resolve_right
  intro st
  have no {n : ℕ} (o : Odd n) (big : Powerful (Q n)) (m : n % 4 = 3) : False := by
    obtain ⟨p,hp,mp,d⟩ := factorThree m
    exact nt p hp mp ⟨n.primeFactors,Nat.mem_primeFactors.mpr ⟨hp,d,by omega⟩,indexClosed o big⟩
  have o := (spec B).2.1
  obtain ⟨a,b⟩ := (adjacentIff o).mp st.1
  by_cases m : h B % 4 = 3
  · exact no o a m
  · exact no (o.add_even (by decide : Even 2)) b (by rw [Nat.odd_iff] at o; omega)

#print axioms rayIff
#print axioms escapeOfNoTrap

/-- Any obstruction reduces to one class-three prime and a closed set
of class-one primes. The latter can be empty (a singleton obstruction). -/
def Obstruction (p q : ℕ) (T : Finset ℕ) :=
  p.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ Lift p q ∧ ForwardClosed T ∧
    (∀ r ∈ T, r.Prime ∧ r % 4 = 1 ∧ 4*p < r) ∧ (∀ r, Edge p r → r ∈ T)

theorem obstructionIff : ¬ NoTrap ↔ ∃ p q T, Obstruction p q T := by
  classical
  constructor
  · intro bad
    unfold NoTrap at bad
    push Not at bad
    obtain ⟨a,ha,ma,S,mem,cl⟩ := bad
    let U := S.filter fun i => Nat.Prime i ∧ i % 4 = 3
    have ne : U.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨mem,ha,ma⟩⟩
    let p := U.max' ne
    obtain ⟨ps,hp,mp⟩ := Finset.mem_filter.mp (U.max'_mem ne)
    have op : Odd p := Nat.odd_iff.mpr (by omega)
    have one {r : ℕ} (rs : r ∈ S) (hr : r.Prime) (orr : Odd r) (lt : p < r) : r % 4 = 1 := by
      by_contra h
      rw [Nat.odd_iff] at orr
      exact lt.not_ge (Finset.le_max' U r (Finset.mem_filter.mpr ⟨rs,hr,by omega⟩))
    have sq : ∀ r : ℕ, r.Prime → r % 4 = 3 → r ∣ Q p → r^2 ∣ Q p := by
      intro r hr mr d
      by_contra notSq
      have e : Edge p r := ⟨hp,op,hr,d,notSq⟩
      have := one (cl ps e) hr ((halfOdd op).2.1.of_dvd_nat d) e.lt
      omega
    obtain ⟨q,hq,mq,dq⟩ := cubeThree ((oddTraceModFour op).trans mp) sq
    have dp := (primeRank hp op hq ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans dq)).1
    let T := S.filter fun r => Nat.Prime r ∧ r % 4 = 1 ∧ 4*p < r
    refine ⟨p,q,T,hp,mp,mq,⟨hq,dq,dp,cubeUnit op dq dp⟩,?_,fun _ h =>
      (Finset.mem_filter.mp h).2,?_⟩
    · intro r s m e
      obtain ⟨rs,_,_,l⟩ := Finset.mem_filter.mp m
      have ss := cl rs e
      have os := (halfOdd e.2.1).2.1.of_dvd_nat e.2.2.2.1
      have lt := l.trans e.lt
      exact Finset.mem_filter.mpr ⟨ss,e.2.2.1,one ss e.2.2.1 os (by omega),lt⟩
    · intro r e
      have rs := cl ps e
      have mr := one rs e.2.2.1 ((halfOdd op).2.1.of_dvd_nat e.2.2.2.1) e.lt
      refine Finset.mem_filter.mpr ⟨rs,e.2.2.1,mr,?_⟩
      have dr := (primeRank hp op e.2.2.1 e.2.2.2.1).1
      have cp : Nat.Coprime 4 p := (Nat.coprime_two_left.mpr op).pow_left 2
      have div := cp.mul_dvd_of_dvd_of_dvd (by omega : 4 ∣ r-1) dr
      have := e.2.2.1.two_le
      have := Nat.le_of_dvd (by omega : 0 < r-1) div
      omega
  · rintro ⟨p,q,T,hp,mp,_,_,cl,_,out⟩ nt
    apply nt p hp mp
    refine ⟨insert p T,Finset.mem_insert_self _ _,?_⟩
    intro a b m e
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_insert.mp m with rfl|h
    · exact out b e
    · exact cl h e

theorem obstructionEnd {p q : ℕ} {T : Finset ℕ} (h : Obstruction p q T) :
    Powerful (Q p) ∨ ∃ r s, r.Prime ∧ r % 4 = 1 ∧ 4*p < r ∧ Powerful (Q r) ∧
      Lift r s ∧ q ≠ s := by
  obtain ⟨hp,mp,_,l,cl,types,out⟩ := h
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  rcases T.eq_empty_or_nonempty with empty|ne
  · left
    apply (singletonClosed hp op).mp
    intro a b m e
    obtain rfl := Finset.mem_singleton.mp m
    have := out b e
    simp [empty] at this
  let r := T.max' ne
  have mem : r ∈ T := T.max'_mem ne
  obtain ⟨hr,mr,lt⟩ := types r mem
  have o : Odd r := Nat.odd_iff.mpr (by omega)
  have big : Powerful (Q r) := by
    intro s ms
    obtain ⟨hs,ds,_⟩ := Nat.mem_primeFactors.mp ms
    by_contra bad
    have e : Edge r s := ⟨hr,o,hs,ds,bad⟩
    exact e.lt.not_ge (Finset.le_max' T s (cl mem e))
  obtain ⟨s,k⟩ := liftExists hr o big
  refine .inr ⟨r,s,hr,mr,lt,big,k,?_⟩
  rintro rfl
  have dp := (dvd_pow_self _ (by decide : 3 ≠ 0)).trans l.2.1
  have dr := (dvd_pow_self _ (by decide : 3 ≠ 0)).trans k.2.1
  obtain ⟨t,ht⟩ := root op dp
  have := ((primeRank hp op l.1 dp).2 t ht).symm.trans ((primeRank hr o k.1 dr).2 t ht)
  omega

#print axioms Edge.uniqueParent
#print axioms singletonClosed
#print axioms obstructionIff
#print axioms obstructionEnd

open Classical in
/-- Branches cannot merge: every immediate child costs a separate powerful
prime index in the class-one part of an obstruction. -/
theorem obstructionWidth {p q : ℕ} {T : Finset ℕ} (h : Obstruction p q T) :
    ((Q p).primeFactors.filter (fun r => ¬ r^2 ∣ Q p)).card ≤
      (T.filter (fun r => Powerful (Q r))).card := by
  classical
  obtain ⟨hp,mp,_,_,cl,types,out⟩ := h
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  let D := (Q p).primeFactors.filter (fun r => ¬ r^2 ∣ Q p)
  let I := T.filter (fun r => ¬ Powerful (Q r))
  have child : ∀ r ∈ D, Edge p r := by
    intro r m
    obtain ⟨mem,bad⟩ := Finset.mem_filter.mp m
    obtain ⟨hr,d,_⟩ := Nat.mem_primeFactors.mp mem
    exact ⟨hp,op,hr,d,bad⟩
  have pick : ∀ r : ℕ, ∃ s, r ∈ I → Edge r s := by
    intro r
    by_cases mem : r ∈ I
    · obtain ⟨m,bad⟩ := Finset.mem_filter.mp mem
      obtain ⟨hr,mr,_⟩ := types r m
      unfold Powerful at bad
      push Not at bad
      obtain ⟨s,ms,ns⟩ := bad
      obtain ⟨hs,d,_⟩ := Nat.mem_primeFactors.mp ms
      exact ⟨s,fun _ => ⟨hr,Nat.odd_iff.mpr (by omega),hs,d,ns⟩⟩
    · exact ⟨0,fun m => (mem m).elim⟩
  choose f hf using pick
  have inj : Set.InjOn f I := by
    intro a ma b mb e
    have ha := hf a ma
    rw [e] at ha
    exact ha.uniqueParent (hf b mb)
  have dis : Disjoint D (I.image f) := by
    apply Finset.disjoint_left.mpr
    intro r mr m
    obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp m
    have eq := (child _ mr).uniqueParent (hf a ma)
    have := (types a (Finset.mem_filter.mp ma).1).2.1
    omega
  have sub : D ∪ I.image f ⊆ T := by
    intro r m
    rcases Finset.mem_union.mp m with md|mi
    · exact out r (child r md)
    obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp mi
    exact cl (Finset.mem_filter.mp ma).1 (hf a ma)
  have le := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injOn inj] at le
  have eq : (T.filter (fun r => Powerful (Q r))).card + I.card = T.card :=
    Finset.card_filter_add_card_filter_not (fun r => Powerful (Q r))
  change D.card ≤ _
  omega

#print axioms obstructionWidth

/-! A small Diophantine-geometric certificate for the adjacent orbit. -/

def SquareAreaTriangle (k : ℕ) : Prop :=
  ∃ x y z s : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < s ∧
    x^2 + y^2 = z^2 ∧ x*y = 2*k*s^2

theorem squareAreaFromNorm {A U X S : ℕ} (hU : 0 < U)
    (hX : X = A*U^2) (hbig : 1 < X) (hN : X^2 + 1 = 2*S^2) :
    SquareAreaTriangle A := by
  have hp : 1 ≤ X^2 := by nlinarith
  have hx : 0 < X^2-1 := Nat.sub_pos_of_lt (by nlinarith)
  have hs : 0 < S := by nlinarith
  refine ⟨(X^2-1)^2, 8*X*S^2, (X^2+1)^2+4*X^2,
    2*U*S*(X^2-1), by positivity, by positivity, by positivity, by positivity, ?_, ?_⟩
  · rw [show 8*X*S^2 = 4*X*(X^2+1) by rw [hN]; ring]
    zify [hp]
    ring
  · rw [hX]
    ring

theorem squareAreaFromCenter {D Z N S T : ℕ} (hD : 0 < D) (hZ : 0 < Z)
    (hN : N = D*Z^2) (hS : N+1 = 2*S^2) (hT : N+2 = T^2) :
    SquareAreaTriangle (2*D) := by
  have hn : 0 < N := hN.symm ▸ (show 0 < D*Z^2 by positivity)
  have hs : 0 < S := by nlinarith
  have ht : 0 < T := by nlinarith
  refine ⟨N*(N+2), 4*S^2, (N+1)^2+1, Z*T*S, by positivity, by positivity,
    by positivity, by positivity, ?_, ?_⟩
  · rw [show 4*S^2 = 2*(N+1) by omega]
    ring
  · rw [hT,hN]
    ring

/-- Ljunggren's uniqueness input is explicit. -/
theorem fixedSquareClassIndexUnique {A i j u v : ℕ}
    (unique : ∀ r u s v : ℕ, 0 < r → 0 < u → 0 < s → 0 < v →
      2*r^2 = A^2*u^4+1 → 2*s^2 = A^2*v^4+1 → u = v)
    (oi : Odd i) (oj : Odd j) (hu : 0 < u) (hv : 0 < v)
    (hi : Q i = A*u^2) (hj : Q j = A*v^2) : i = j := by
  have pos {k : ℕ} (o : Odd k) : 0 < R k := by nlinarith [norm o]
  have eq := unique (R i) u (R j) v (pos oi) hu (pos oj) hv
    (by rw [← norm oi,hi]; ring) (by rw [← norm oj,hj]; ring)
  have lt {a b : ℕ} (o : Odd a) (h : a < b) : Q a < Q b := by
    apply lt_of_lt_of_le _ (monotoneQ h)
    rw [(step a).1]
    have := pos o
    omega
  have same : Q i = Q j := by rw [hi,hj,eq]
  exact le_antisymm (le_of_not_gt fun h => (lt oj h).ne same.symm)
    (le_of_not_gt fun h => (lt oi h).ne same)

theorem adjacentGeometricCertificates {i : ℕ} (oi : Odd i) (hi : 1 < i)
    (big : Triple (adjacentCenter i)) :
    ∃ A B U V : ℕ, Squarefree A ∧ Squarefree B ∧ 0 < A ∧ 0 < B ∧
      0 < U ∧ 0 < V ∧ Q i = U^2*A^3 ∧ Q (i+2) = V^2*B^3 ∧
      SquareAreaTriangle A ∧ SquareAreaTriangle B ∧
      SquareAreaTriangle (2*(A*B)) := by
  obtain ⟨bi,bj⟩ := (adjacentIff oi).mp big
  obtain ⟨A,U,sa,pa,pu,ei⟩ := squareCubeSquarefree (halfPos i) bi
  obtain ⟨B,V,sb,pb,pv,ej⟩ := squareCubeSquarefree (halfPos _) bj
  have xi : Q i = A*(A*U)^2 := by rw [ei]; ring
  have xj : Q (i+2) = B*(B*V)^2 := by rw [ej]; ring
  have li : 1 < Q i := lt_of_lt_of_le (show 1 < Q 2 by decide) (monotoneQ hi)
  have lj : 1 < Q (i+2) := lt_of_lt_of_le li (monotoneQ (by omega))
  refine ⟨A,B,U,V,sa,sb,pa,pb,pu,pv,ei,ej,
    squareAreaFromNorm (mul_pos pa pu) xi li (norm oi),
    squareAreaFromNorm (mul_pos pb pv) xj lj (norm (oi.add_even (by decide : Even 2))),?_⟩
  have e : Q (i+2) = 3*Q i + 4*R i := by
    rw [(step (i+1)).1,(step i).1,(step i).2]
    ring
  apply squareAreaFromCenter (N := Q i * Q (i+2)) (S := R i + Q i) (T := Q i + 2*R i)
    (mul_pos pa pb) (mul_pos (mul_pos pa pu) (mul_pos pb pv))
  · rw [xi,xj]; ring
  · rw [e]; nlinarith [norm oi]
  · rw [e]; nlinarith [norm oi]

#print axioms squareAreaFromNorm
#print axioms squareAreaFromCenter
#print axioms fixedSquareClassIndexUnique
#print axioms adjacentGeometricCertificates








/-! Entry 085. A direct obstruction independent of quartic uniqueness. -/

private lemma traceJacobi {a b : ℕ} (oa : Odd a) (ob : Odd b) :
    J(Q a | Q b) = J(a | b) := by
  have one : Q 1 = 1 := by decide
  simpa only [layer,one_mul,one,Nat.div_one] using layerJacobi (m:=1) (by decide) a b oa ob

private lemma forceIndex {i p q : ℕ} (oi : Odd i) (hp : p.Prime) (op : Odd p)
    (hq : q.Prime) (eq : Q p = q) (d : q ∣ Q i) (big : Powerful (Q i)) : q ∣ i := by
  have dp : q ∣ Q p := eq.symm ▸ dvd_refl _
  obtain ⟨t,ht⟩ := root op dp
  have di := (rank oi hq d ht).2.1
  rw [(primeRank hp op hq dp).2 t ht] at di
  obtain ⟨u,e⟩ := di
  have ou := oi.of_dvd_nat (show u ∣ i from ⟨p,by rw [e,mul_comm]⟩)
  have nd : ¬ q^2 ∣ Q p := by
    rw [eq]
    exact Nat.not_dvd_of_pos_of_lt hq.pos (by nlinarith [hq.two_le])
  exact (halfForce op ou e big q hq dp nd).trans ⟨p,by rw [e,mul_comm]⟩

private lemma crossObstruction {i p q r z : ℕ} (oi : Odd i)
    (hp : p.Prime) (op : Odd p) (hq : q.Prime) (oq : Odd q) (or' : Odd r)
    (eq : Q p = q) (d : q ∣ Q i) (big : Powerful (Q i))
    (next : Q (i+2) = Q r*z^2) (pos : J(2 | q) = 1) (neg : J(r | q) = -1) : False := by
  obtain ⟨u,eu⟩ := forceIndex oi hp op hq eq d big
  have h := traceJacobi (oi.add_even (by decide : Even 2)) oq
  rw [next,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.pow_left,
    traceJacobi or' oq,neg,jstep (x:=i+2) (z:=q) (y:=2) ⟨u,by rw [eu]⟩] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [pos] at h
  nlinarith [sq_nonneg (jacobiSym z (Q q))]

private lemma pullSquare {x y a b z : ℕ} (cp : x.Coprime y)
    (pa : 0 < a) (pb : 0 < b) (da : a ∣ x) (db : b ∣ y)
    (e : x*y = a*b*z^2) : ∃ v, y = b*v^2 := by
  obtain ⟨u,rfl⟩ := da
  obtain ⟨v,rfl⟩ := db
  have cv : v.Coprime u := Nat.Coprime.of_dvd_left (dvd_mul_left _ b)
    (Nat.Coprime.of_dvd_right (dvd_mul_left _ a) cp.symm)
  have eq : v*u = z^2 := by
    apply Nat.eq_of_mul_eq_mul_left (mul_pos pa pb)
    rw [← e]; ring
  obtain ⟨k,hk⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cv.gcd_eq_one) eq
  exact ⟨k,by rw [hk]⟩

theorem noAdjacent287 {i w : ℕ} (oi : Odd i)
    (e : Q i * Q (i+2) = 287^3*w^2) : False := by
  have oj := oi.add_even (by decide : Even 2)
  have hi : 1 < i := by
    have := Nat.odd_iff.mp oi
    by_contra! bad
    have f : i = 1 := by omega
    rw [f,show Q 1 * Q (1+2) = 7 by decide] at e
    omega
  have cp : (Q i).Coprime (Q (i+2)) := by
    have next : Q (i+2) = 3*Q i + 4*R i := by
      rw [(step (i+1)).1,(step i).1,(step i).2]; ring
    apply Nat.coprime_of_dvd
    intro p hp dx dy
    rw [next] at dy
    have d := (Nat.dvd_add_right (dvd_mul_of_dvd_right dx 3)).mp dy
    have np : ¬ p ∣ 4 := by
      intro f
      have h := hp.dvd_of_dvd_pow (show p ∣ 2^2 from f)
      rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h] at dx
      have odd : Q i % 2 = 1 := Nat.odd_iff.mp (halfOdd oi).2.1
      have := Nat.mod_eq_zero_of_dvd dx
      omega
    have dr := (hp.dvd_mul.mp d).resolve_left np
    have h := dvd_mul_of_dvd_right (dvd_pow dr (by decide : 2 ≠ 0)) 2
    rw [← norm oi] at h
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow dx (by decide))).mp h)
  have pw : 0 < w := by
    have := mul_pos (halfPos i) (halfPos (i+2))
    by_contra! h
    rw [show w = 0 by omega] at e
    exact this.ne' (by simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using e)
  have big := ((powerfulPairIff (halfPos _) (halfPos _) cp).mp
    (e.symm ▸ powerful_cube_mul_sq (by decide : 0 < 287) pw))
  have eq : Q i * Q (i+2) = 287 * (287*w)^2 := by rw [e]; ring
  have p7 : Nat.Prime 7 := by decide
  have p41 : Nat.Prime 41 := by decide
  have d7 : 7 ∣ Q i * Q (i+2) := by rw [eq]; exact dvd_mul_of_dvd_left (by decide) _
  have d41 : 41 ∣ Q i * Q (i+2) := by rw [eq]; exact dvd_mul_of_dvd_left (by decide) _
  have same {x y : ℕ} (c : x.Coprime y) (d : 7 ∣ x) (f : 41 ∣ x)
      (h : x*y = 287*(287*w)^2) : ∃ v, y = v^2 := by
    have dx : 287 ∣ x := (show Nat.Coprime 7 41 by decide).mul_dvd_of_dvd_of_dvd d f
    simpa using pullSquare c (by decide : 0 < 287) (by decide : 0 < 1)
      dx (one_dvd _) (by simpa using h : x*y = 287*1*(287*w)^2)
  rcases p7.dvd_mul.mp d7 with x|y <;> rcases p41.dvd_mul.mp d41 with u|v
  · obtain ⟨k,h⟩ := same cp x u eq
    exact nonsquare oj (by omega) k h
  · obtain ⟨k,h⟩ := pullSquare cp (by decide) (by decide) x v
      (show Q i * Q (i+2) = 7*41*(287*w)^2 from eq)
    apply crossObstruction (p:=3) (r:=5) (z:=k) oi (by decide) (by decide) p7
      (by decide) (by decide) (by decide) x big.1 h
    · rw [jacobiSym.at_two (by decide : Odd 7)]; decide
    · rw [← jacobiSym.quadratic_reciprocity_if (by decide : 5%2=1) (by decide : 7%2=1)]
      rw [ite_eq_right (by decide),jstep (x:=7) (z:=5) (y:=2) ⟨1,by decide⟩,
        Nat.cast_ofNat,jacobiSym.at_two (by decide : Odd 5)]; decide
  · obtain ⟨k,h⟩ := pullSquare cp (by decide) (by decide) u y
      (show Q i * Q (i+2) = 41*7*(287*w)^2 from eq)
    apply crossObstruction (p:=5) (r:=3) (z:=k) oi (by decide) (by decide) p41
      (by decide) (by decide) (by decide) u big.1 h
    · rw [jacobiSym.at_two (by decide : Odd 41)]; decide
    · rw [← jacobiSym.quadratic_reciprocity_if (by decide : 3%2=1) (by decide : 41%2=1)]
      rw [ite_eq_right (by decide),jstep (x:=41) (z:=3) (y:=2) ⟨13,by decide⟩,
        Nat.cast_ofNat,jacobiSym.at_two (by decide : Odd 3)]; decide
  · obtain ⟨k,h⟩ := same cp.symm y v (by rw [mul_comm]; exact eq)
    exact nonsquare oi hi k h

#print axioms noAdjacent287

/-- Reconstruct adjacent odd traces from the odd integral point. -/
theorem oddCurveToAdjacent {N h : ℕ} (o : Odd N)
    (e : 2*h^2 = (N+1)*(N+2)) : ∃ i, Odd i ∧ Q i * Q (i+2) = N := by
  obtain ⟨a,ha⟩ := o
  have eq : (a+1)*(N+2) = h^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [e,← mul_assoc,show 2*(a+1) = N+1 by omega]
  have cp : (a+1).Coprime (N+2) := by
    apply Nat.coprime_of_dvd'
    intro p _ da dn
    have f := dvd_mul_of_dvd_right da 2
    rw [show 2*(a+1) = N+1 by omega] at f
    exact (Nat.dvd_add_right f).mp dn
  obtain ⟨s,hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cp.gcd_eq_one) eq
  obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cp.symm.gcd_eq_one)
    ((mul_comm _ _).trans eq)
  have pell : t^2 = 2*s^2+1 := by omega
  obtain ⟨k,hk,_⟩ := forcedPell 2 3 2 (by decide) (by decide) (by decide)
    (by decide) t s pell
  cases k with
  | zero =>
    have : s = 0 := (congrArg Prod.snd hk).symm
    rw [this] at hs
    omega
  | succ k =>
    let i := 2*k+1
    have oi : Odd i := ⟨k,rfl⟩
    have f : pellPower 2 1 1 (i+1) = (t,s) := by
      rw [show i+1 = 2*(k+1) by omega,powerCompose]
      exact hk
    have qt : Q (i+1) = t := congrArg Prod.fst f
    rw [(step i).1] at qt
    refine ⟨i,oi,?_⟩
    rw [(step (i+1)).1,(step i).1,(step i).2]
    rw [← qt] at ht
    nlinarith [norm oi]

theorem noOddCurve287 {w h : ℕ} (ow : Odd w)
    (e : 2*h^2 = (287^3*w^2+1)*(287^3*w^2+2)) : False := by
  obtain ⟨_,oi,eq⟩ := oddCurveToAdjacent ((show Odd (287^3) by decide).mul ow.pow) e
  exact noAdjacent287 oi eq

#print axioms oddCurveToAdjacent
#print axioms noOddCurve287

private lemma lift287 (k : ℕ) :
    ∃ w s : ℕ, Odd w ∧ 287^3*w^2 = 7 + 2^(k+3)*s := by
  induction k with
  | zero => exact ⟨1,(287^3-7)/8,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨w,s,ow,e⟩ := ih
    rcases Nat.even_or_odd s with ⟨a,ha⟩|⟨a,ha⟩
    · refine ⟨w,a,ow,?_⟩
      rw [e,ha]; ring
    obtain ⟨b,hb⟩ := (show Odd (287^3) by decide).mul ow
    refine ⟨w+4*2^k,a+b+1+287^3*2^k,ow.add_even (by exact (show Even 4 by decide).mul_right _),?_⟩
    calc
      _ = 287^3*w^2 + 2^(k+3)*(287^3*w + 2*287^3*2^k) := by ring
      _ = _ := by rw [e,ha,hb]; ring

theorem localCurve287 (M : ℕ) (hm : 0 < M) :
    ∃ w h : ℕ, Odd w ∧ 2*h^2 ≡ (287^3*w^2+1)*(287^3*w^2+2) [MOD M] := by
  obtain ⟨k,m,om,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  obtain ⟨v,s,ov,e⟩ := lift287 k
  have cp := (Nat.coprime_two_left.mpr om).pow_left (k+3)
  obtain ⟨w,wv,w0⟩ := Nat.chineseRemainder cp v 0
  obtain ⟨h,h6,h1⟩ := Nat.chineseRemainder cp 6 1
  have parity : w ≡ v [MOD 2] := wv.of_dvd (dvd_pow_self _ (by omega))
  refine ⟨w,h,Nat.odd_iff.mpr (Eq.trans (show w%2 = v%2 from parity) (Nat.odd_iff.mp ov)),?_⟩
  apply Nat.ModEq.of_dvd (Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega : k ≤ k+3)) (dvd_refl m))
  apply (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
  constructor
  · have f : 287^3*w^2 ≡ 7 [MOD 2^(k+3)] := by
      apply ((wv.pow 2).mul_left (287^3)).trans
      rw [e]
      exact (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm
    exact ((h6.pow 2).mul_left 2).trans ((f.add_right 1).mul (f.add_right 2)).symm
  · have f : 287^3*w^2 ≡ 0 [MOD m] := by
      simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using (w0.pow 2).mul_left (287^3)
    exact ((h1.pow 2).mul_left 2).trans ((f.add_right 1).mul (f.add_right 2)).symm

#print axioms localCurve287

/-! Entry 086. Parity checks on the opposite term, without fixing its square class. -/

private lemma symbolProduct (s : Finset ℕ) (m : ℕ) :
    J((∏ p ∈ s, p : ℕ) | m) = ∏ p ∈ s, J(p | m) := by
  induction s using Finset.induction_on with
  | empty => simp [jacobiSym.one_left]
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.cast_mul, jacobiSym.mul_left, ih]

/-- Removing the square part preserves every nonzero check. -/
theorem kernelCheck {n a u m : ℕ} (sf : Squarefree a) (e : n = u^2*a^3)
    (nz : J(n | m) ≠ 0) : (∏ p ∈ a.primeFactors, J(p | m)) = J(n | m) := by
  rw [← symbolProduct,Nat.prod_primeFactors_of_squarefree sf]
  rw [e,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,jacobiSym.mul_left,
    jacobiSym.pow_left,jacobiSym.pow_left] at nz ⊢
  rcases jacobiSym.trichotomy u m with hu|hu|hu <;>
    rcases jacobiSym.trichotomy a m with ha|ha|ha <;> rw [hu,ha] at nz ⊢ <;> norm_num at *

/-- A negative check detects a prime in the squarefree cubic part. -/
theorem negativeCheck {n m : ℕ} (hn : 0 < n) (big : Powerful n) (neg : J(n | m) = -1) :
    ∃ a u : ℕ, Squarefree a ∧ n = u^2*a^3 ∧
      (∏ p ∈ a.primeFactors, J(p | m)) = -1 ∧
      ∃ p ∈ a.primeFactors, p^3 ∣ n ∧ J(p | m) = -1 := by
  obtain ⟨a,u,sf,_,_,e⟩ := squareCubeSquarefree hn big
  have h := (kernelCheck sf e (m:=m) (by rw [neg]; decide)).trans neg
  refine ⟨a,u,sf,e,h,?_⟩
  by_contra! bad
  have le : 0 ≤ ∏ p ∈ a.primeFactors, J(p | m) := by
    apply Finset.prod_nonneg
    intro p hp
    have d : p^3 ∣ n := by
      rw [e]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.mem_primeFactors.mp hp).2.1 3) _
    rcases jacobiSym.trichotomy p m with z|z|z
    · exact z.ge
    · omega
    · exact (bad p hp d z).elim
  omega

/-- Either orientation is allowed. The divisor need not be prime. -/
theorem oppositeCheck {i j d : ℕ} (oi : Odd i) (oj : Odd j) (di : d ∣ i)
    (adj : j = i+2 ∨ i = j+2) (plus : J(2 | d) = -1) (minus : J(-2 | d) = -1) :
    J(Q j | Q d) = -1 := by
  rw [traceJacobi oj (oi.of_dvd_nat di)]
  rcases adj with h|h
  · obtain ⟨k,hk⟩ := di
    rw [jstep (x:=j) (z:=d) (y:=2) ⟨k,by rw [h,hk]⟩,Nat.cast_ofNat,plus]
  · rw [h] at di
    rw [jadd di,Nat.cast_ofNat,minus]

private lemma positive205 {r : ℕ} (o : Odd r) (h : J(r | 205) = 1) :
    J(Q r | Q 205) = 1 :=
  (traceJacobi o (by decide)).trans h

/-- If one index is divisible by five, the opposite cubic part must
contain a prime detected by the check at 205. Neither 7 nor 239 works. -/
theorem oppositeFive {i j : ℕ} (oi : Odd i) (oj : Odd j) (di : 5 ∣ i)
    (adj : j = i+2 ∨ i = j+2) (bi : Powerful (Q i)) (bj : Powerful (Q j)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 7 ∧ p ≠ 239 ∧ p^3 ∣ Q j ∧ J(p | Q 205) = -1 := by
  obtain ⟨u,e⟩ := di
  have ou := oi.of_dvd_nat (show u ∣ i from ⟨5,by rw [e,mul_comm]⟩)
  have d := halfForce (by decide : Odd 5) ou e bi 41 (by decide) (by decide) (by decide)
  have dd : 205 ∣ i := by
    obtain ⟨k,hk⟩ := d
    exact ⟨k,by rw [e,hk]; ring⟩
  have neg := oppositeCheck oi oj dd adj
    (by rw [jacobiSym.at_two (by decide : Odd 205)]; decide)
    (by rw [jacobiSym.at_neg_two (by decide : Odd 205)]; decide)
  obtain ⟨_,_,_,_,_,p,hp,cube,h⟩ := negativeCheck (halfPos j) bj neg
  refine ⟨p,(Nat.mem_primeFactors.mp hp).1,?_,?_,cube,h⟩
  · intro eq
    have f := positive205 (by decide : Odd 3) (by
      rw [← jacobiSym.quadratic_reciprocity_if (by decide : 3%2=1) (by decide : 205%2=1),
        ite_eq_right (by decide),jstep (x:=205) (z:=3) (y:=1) ⟨68,by decide⟩,
        Nat.cast_one,jacobiSym.one_left])
    rw [show Q 3 = 7 by decide,← eq,h] at f
    contradiction
  · intro eq
    have f := positive205 (by decide : Odd 7) (by
      rw [← jacobiSym.quadratic_reciprocity_if (by decide : 7%2=1) (by decide : 205%2=1),
        ite_eq_right (by decide),jstep (x:=205) (z:=7) (y:=2) ⟨29,by decide⟩,
        Nat.cast_ofNat,jacobiSym.at_two (by decide : Odd 7)]
      decide)
    rw [show Q 7 = 239 by decide,← eq,h] at f
    contradiction

#print axioms kernelCheck
#print axioms negativeCheck
#print axioms oppositeCheck
#print axioms oppositeFive

end PellDescent.Escape
