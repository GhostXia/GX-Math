import PellDescent
import FourthDifference
import Mathlib.Data.Nat.Totient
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
end PellDescent.Escape
