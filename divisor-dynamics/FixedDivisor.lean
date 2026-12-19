import Mathlib.NumberTheory.Bernoulli
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Simultaneous fixed divisors of the family X^(2n+1) - X. -/
namespace FixedDivisor

def value (n x : ℕ) := x^(2*n+1) - x

private theorem squareDvd {p y j : ℕ} (hp : p.Prime) (unit : ¬ p ∣ y)
    (mult : p * (p-1) ∣ 2*j) : p^2 ∣ value j y := by
  have cp := (hp.coprime_iff_not_dvd.mpr unit).symm.pow_right 2
  let u := ZMod.unitOfCoprime y cp
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h : u ^ Fintype.card (ZMod (p^2))ˣ = 1 := pow_card_eq_one
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by decide)] at h
  have e : u ^ (p*(p-1)) = 1 := by simpa using h
  obtain ⟨k,hk⟩ := mult
  have z : u^(2*j) = 1 := by rw [hk,pow_mul,e,one_pow]
  have m : y^(2*j) ≡ 1 [MOD p^2] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
    exact congrArg Units.val z
  have pos : 0 < y := Nat.pos_of_ne_zero (fun h0 => unit (h0 ▸ dvd_zero _))
  unfold value
  rw [pow_succ y]
  apply (Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_left y (pow_pos pos _))).mp
  simpa only [one_mul] using m.symm.mul_right y

/-- At i, a false positive forces the second input to be a unit.
At j, the first value and every unit input carry a repeated factor. -/
theorem collision {p a i j L H : ℕ} (hp : p.Prime) (sq : p^2 ∣ value j a) (hit : p ∣ value i a)
    (absent : ¬ p ∣ L) (mult : p*(p-1) ∣ 2*j) (simple : ¬ p^2 ∣ H)
    (b : ℕ) (first : Nat.gcd (value i a) (value i b) = L) :
    Nat.gcd (value j a) (value j b) ≠ H := by
  have good (x : ℕ) (d : p ∣ x) : p ∣ value i x :=
    Nat.dvd_sub (dvd_pow d (by omega)) d
  have ub : ¬ p ∣ b := fun d => absent (first ▸ Nat.dvd_gcd hit (good b d))
  intro last
  exact simple (last ▸ Nat.dvd_gcd sq (squareDvd hp ub mult))

theorem anchorTwo (b : ℕ) (first : Nat.gcd (value 4 2) (value 4 b) = 30) :
    Nat.gcd (value 136 2) (value 136 b) ≠ 69870 :=
  collision (p := 17) (by decide) (squareDvd (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) b first

#print axioms collision
#print axioms anchorTwo
open Finset

def primes (n : ℕ) := (range (2*n+2)).filter (fun p => p.Prime ∧ p-1 ∣ 2*n)
def target (n : ℕ) := ∏ p ∈ primes n, p

variable {p n a b : ℕ}

lemma prime_of_mem {q : ℕ} (hq : q ∈ primes n) : q.Prime := (mem_filter.mp hq).2.1

lemma simple (n : ℕ) : Squarefree (target n) := by
  have h := Nat.squarefree_prod_primeFactors (target n)
  rwa [show (target n).primeFactors = primes n from Nat.primeFactors_prod
    (fun _ h => prime_of_mem h)] at h

lemma test (hn : 0 < n) (hp : p.Prime) : p ∣ target n ↔ p-1 ∣ 2*n := by
  have e := Nat.mem_primeFactors_of_ne_zero (p := p) (simple n).ne_zero
  rw [and_iff_right hp] at e
  rw [← e,
    show (target n).primeFactors = primes n from Nat.primeFactors_prod
      (fun _ h => prime_of_mem h), primes, mem_filter, mem_range]
  exact ⟨fun h => h.2.2, fun h => ⟨by have := Nat.le_of_dvd (by omega : 0 < 2*n) h; omega, hp, h⟩⟩

lemma dvd_value {m : ℕ} : m ∣ value n a ↔ (a : ZMod m)^(2*n+1) = a := by
  have le : a ≤ a^(2*n+1) := Nat.le_self_pow (by omega) _
  rw [value, ← Nat.modEq_iff_dvd' le, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, eq_comm]

lemma unit_test {m : ℕ} (u : (ZMod m)ˣ) (e : (a : ZMod m) = u.val) :
    m ∣ value n a ↔ orderOf u ∣ 2*n := by
  rw [dvd_value, e, pow_succ, orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h
    apply Units.ext
    simpa using (u.isUnit.mul_right_cancel (show (u.val)^(2*n) * u.val = 1 * u.val by simpa using h))
  · intro h
    have z : u.val^(2*n) = 1 := by simpa using congrArg Units.val h
    rw [z, one_mul]

lemma generator (hp : p.Prime) (odd : p ≠ 2) :
    ∃ g : ℕ, ∀ n, (p ∣ value n g ↔ p-1 ∣ 2*n) ∧
      (p^2 ∣ value n g ↔ p*(p-1) ∣ 2*n) := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let := ZMod.isCyclic_units_of_prime_pow p hp odd 2
  obtain ⟨u,hu⟩ := IsCyclic.exists_generator (α := (ZMod (p^2))ˣ)
  have d : p ∣ p^2 := dvd_pow_self _ (by decide)
  have hv : ∀ v, v ∈ Subgroup.zpowers (ZMod.unitsMap d u) := by
    intro v
    obtain ⟨w,rfl⟩ := ZMod.unitsMap_surjective d v
    obtain ⟨k,rfl⟩ := hu w
    exact ⟨k, (map_zpow _ _ _).symm⟩
  have e : (↑u.val.val : ZMod p) = (ZMod.unitsMap d u).val := by
    change _ = ZMod.castHom d (ZMod p) u.val
    simpa only [map_natCast] using congrArg (ZMod.castHom d (ZMod p)) (ZMod.natCast_zmod_val u.val)
  refine ⟨u.val.val, fun n => ?_⟩
  rw [unit_test _ e, unit_test _ (ZMod.natCast_zmod_val u.val),
      orderOf_eq_card_of_forall_mem_zpowers hu, orderOf_eq_card_of_forall_mem_zpowers hv,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      ZMod.card_units_eq_totient, Nat.totient_prime hp, Nat.totient_prime_pow hp (by decide)]
  simp

lemma universal (hp : p.Prime) (d : p-1 ∣ 2*n) (x : ℕ) : p ∣ value n x := by
  let : Fact p.Prime := ⟨hp⟩
  rw [dvd_value, pow_succ]
  by_cases z : (x : ZMod p) = 0
  · rw [z, mul_zero]
  obtain ⟨k,hk⟩ := d
  rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one z, one_pow, one_mul]

lemma once (hn : 0 < n) (hp : p.Prime) : ¬p^2 ∣ value n p := by
  intro h
  have d : p^2 ∣ p^(2*n+1) := pow_dvd_pow p (by omega)
  have l : p ≤ p^(2*n+1) := Nat.le_self_pow (by omega) _
  have w := (Nat.dvd_sub_iff_right l d).mp h
  exact (Nat.not_le_of_gt (by simpa using Nat.pow_lt_pow_right hp.one_lt (show 1 < 2 by decide)))
    (Nat.le_of_dvd hp.pos w)

lemma lift_test {m : ℕ} (e : a ≡ b [MOD m]) : m ∣ value n a ↔ m ∣ value n b := by
  rw [dvd_value, dvd_value, (ZMod.natCast_eq_natCast_iff ..).mpr e]

lemma crt (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) (f : ℕ → ℕ) :
    ∃ b ≥ 2, ∀ p ∈ S, b ≡ f p [MOD p^2] := by
  have nz : ∀ p ∈ S, p^2 ≠ 0 := fun p h => pow_ne_zero _ (hs p h).ne_zero
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset f (fun p => p^2) S nz
    (fun p hp q hq ne => (((Nat.coprime_primes (hs p hp) (hs q hq)).mpr ne).pow_left 2).pow_right 2)
  have pos := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr nz)
  refine ⟨k + (∏ p ∈ S, p^2)*2, by omega, fun p h => ?_⟩
  have z : (∏ p ∈ S, p^2)*2 ≡ 0 [MOD p^2] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_prod_of_mem _ h) _)
  simpa using (hk p h).add z

def Works (I : Finset ℕ) (a b : ℕ) :=
  ∀ n ∈ I, Nat.gcd (value n a) (value n b) = target n

def Conflict (I : Finset ℕ) (a : ℕ) :=
  ∃ p, p.Prime ∧ (∃ i ∈ I, p ∣ value i a ∧ ¬p-1 ∣ 2*i) ∧
    ∃ j ∈ I, p*(p-1) ∣ 2*j ∧ p^2 ∣ value j a

variable {I : Finset ℕ}

lemma localChoice (pos : ∀ n ∈ I, 0 < n) (ok : ¬Conflict I a) (hp : p.Prime) :
    ∃ g, ∀ n ∈ I, (p ∣ value n a → p ∣ value n g → p-1 ∣ 2*n) ∧
      (p^2 ∣ value n a → ¬p^2 ∣ value n g) := by
  by_cases h : ∃ i ∈ I, p ∣ value i a ∧ ¬p-1 ∣ 2*i
  · have odd : p ≠ 2 := by
      rintro rfl
      obtain ⟨_,_,_,no⟩ := h
      exact no (one_dvd _)
    obtain ⟨g,hg⟩ := generator hp odd
    exact ⟨g, fun n hn => ⟨fun _ => (hg n).1.mp,
      fun d e => ok ⟨p,hp,h,n,hn,(hg n).2.mp e,d⟩⟩⟩
  exact ⟨p, fun n hn => ⟨fun d _ => by_contra fun no => h ⟨n,hn,d,no⟩,
    fun _ => once (pos n hn) hp⟩⟩

lemma value_pos (hn : 0 < n) (ha : 2 ≤ a) : 0 < value n a := by
  apply Nat.sub_pos_of_lt
  simpa using Nat.pow_lt_pow_right (show 1 < a by omega) (show 1 < 2*n+1 by omega)

lemma exact_target {z : ℕ} (hn : 0 < n) (sf : Squarefree z)
    (spec : ∀ p : ℕ, p.Prime → (p ∣ z ↔ p-1 ∣ 2*n)) : z = target n := by
  have e : z.primeFactors = (target n).primeFactors := by
    ext q
    rw [Nat.mem_primeFactors_of_ne_zero sf.ne_zero,
      Nat.mem_primeFactors_of_ne_zero (simple n).ne_zero]
    exact and_congr_right fun h => (spec q h).trans (test hn h).symm
  exact (Nat.prod_primeFactors_of_squarefree sf).symm.trans
    ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) e).trans
      (Nat.prod_primeFactors_of_squarefree (simple n)))

theorem criterion (pos : ∀ n ∈ I, 0 < n) (ha : 2 ≤ a) :
    (∃ b ≥ 2, Works I a b) ↔ ¬Conflict I a := by
  constructor
  · rintro ⟨b,_,hb⟩ ⟨p,hp,⟨i,hi,hit,no⟩,j,hj,mult,sq⟩
    exact collision hp sq hit (fun h => no ((test (pos i hi) hp).mp h)) mult
      (by rw [pow_two]; exact Nat.squarefree_iff_prime_squarefree.mp (simple j) p hp)
      b (hb i hi) (hb j hj)
  intro ok
  let S := I.biUnion (fun i => (value i a).primeFactors)
  have ps : ∀ p ∈ S, Nat.Prime p := by
    intro p h
    obtain ⟨_,_,d⟩ := mem_biUnion.mp h
    exact Nat.prime_of_mem_primeFactors d
  choose! g hg using fun p h => localChoice pos ok (ps p h)
  obtain ⟨b,hb,eb⟩ := crt S ps g
  refine ⟨b,hb,fun n hn => ?_⟩
  have mem (p : ℕ) (hp : p.Prime) (d : p ∣ value n a) : p ∈ S :=
    mem_biUnion.mpr ⟨n,hn,Nat.mem_primeFactors.mpr ⟨hp,d,(value_pos (pos n hn) ha).ne'⟩⟩
  apply exact_target (pos n hn)
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp d
    rw [← pow_two, Nat.dvd_gcd_iff] at d
    have m := mem p hp ((dvd_pow_self p (by decide : 2 ≠ 0)).trans d.1)
    exact (hg p m n hn).2 d.1 ((lift_test (eb p m)).mp d.2)
  intro p hp
  rw [Nat.dvd_gcd_iff]
  refine ⟨fun ⟨u,v⟩ => ?_, fun d => ⟨universal hp d _,universal hp d _⟩⟩
  have m := mem p hp u
  exact (hg p m n hn).1 u ((lift_test ((eb p m).of_dvd (dvd_pow_self _ (by decide)))).mp v)

theorem freePair (pos : ∀ n ∈ I, 0 < n) : ∃ a ≥ 2, ∃ b ≥ 2, Works I a b := by
  obtain ⟨a,ha,ea⟩ := crt (I.biUnion primes) (by
    intro p h
    obtain ⟨_,_,d⟩ := mem_biUnion.mp h
    exact prime_of_mem d) id
  refine ⟨a,ha,(criterion pos ha).mpr ?_⟩
  rintro ⟨p,hp,_,j,hj,mult,sq⟩
  have d := (dvd_mul_left (p-1) p).trans mult
  have m : p ∈ primes j := by
    have := Nat.le_of_dvd (show 0 < 2*j by have := pos j hj; omega) d
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,d⟩
  exact once (pos j hj) hp ((lift_test (ea p (mem_biUnion.mpr ⟨j,hj,m⟩))).mp sq)

#print axioms criterion
#print axioms freePair

private lemma smallPrime (hp : p.Prime) (lt : p < 17) (hit : p ∣ value n 2) :
    p-1 ∣ 2*n := by
  by_cases two : p = 2
  · simp [two]
  have large := hp.two_le
  have table : ∀ i : Fin (p-1), p ∣ value i.val 2 → p-1 ∣ 2*i.val := by
    interval_cases p <;> first | exact (absurd hp (by decide)) | decide
  let : Fact p.Prime := ⟨hp⟩
  have nz : (↑(2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun d => two ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp d).symm
  have t := ZMod.pow_card_sub_one_eq_one nz
  have e : ((↑(2 : ℕ) : ZMod p)^2)^(p-1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, t, one_pow]
  have d := table ⟨n % (p-1),Nat.mod_lt _ (by omega)⟩ (by
    rw [dvd_value,pow_succ,pow_mul] at hit ⊢
    rwa [pow_eq_pow_mod n e] at hit)
  change p-1 ∣ 2*(n % (p-1)) at d
  rw [← Nat.mod_add_div n (p-1), mul_add]
  exact dvd_add d (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

def initial (N : ℕ) := Icc 1 N

lemma initial_pos (N : ℕ) : ∀ n ∈ initial N, 0 < n := fun _ h => (mem_Icc.mp h).1

theorem threshold (N : ℕ) : (∃ b ≥ 2, Works (initial N) 2 b) ↔ N < 136 := by
  rw [criterion (initial_pos N) (by decide)]
  constructor
  · intro ok
    by_contra! ge
    exact ok ⟨17,by decide,⟨4,mem_Icc.mpr ⟨by decide,by omega⟩,by decide,by decide⟩,
      136,mem_Icc.mpr ⟨by decide,ge⟩,by decide,squareDvd (by decide) (by decide) (by decide)⟩
  rintro lt ⟨p,hp,⟨i,_,hit,no⟩,j,hj,d,_⟩
  obtain ⟨lo,hi⟩ := mem_Icc.mp hj
  have le := Nat.le_of_dvd (show 0 < 2*j by omega) d
  apply no (smallPrime hp _ hit)
  by_contra! ge
  have := Nat.mul_le_mul ge (show 16 ≤ p-1 by omega)
  omega

theorem single (N : ℕ) : (∃ a ≥ 2, ∀ n ∈ initial N, value n a = target n) ↔ N ≤ 2 := by
  constructor
  · rintro ⟨a,ha,h⟩
    by_contra! ge
    have e := h 1 (mem_Icc.mpr ⟨by decide, by omega⟩)
    rw [show target 1 = 6 by decide, value] at e
    have ea : a = 2 := by
      by_contra ne
      have d : 9*a ≤ a^3 := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ (by nlinarith [show 3 ≤ a by omega])
      change a^3 - a = 6 at e
      omega
    subst a
    exact absurd (h 3 (mem_Icc.mpr ⟨by decide,ge⟩)) (by decide)
  intro le
  refine ⟨2,by decide,fun n hn => ?_⟩
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  have : n ≤ 2 := hi.trans le
  interval_cases n <;> decide

theorem target_dvd (hn : 0 < n) (x : ℕ) : target n ∣ value n x := by
  rw [← Nat.prod_primeFactors_of_squarefree (simple n)]
  exact Finset.prod_primes_dvd _ (fun p h => (Nat.prime_of_mem_primeFactors h).prime)
    (fun p h => universal (Nat.prime_of_mem_primeFactors h)
      ((test hn (Nat.prime_of_mem_primeFactors h)).mp (Nat.dvd_of_mem_primeFactors h)) _)

theorem fixedDivisor (hn : 0 < n) (d : ℕ) :
    d ∣ target n ↔ ∀ x ≥ 2, d ∣ value n x := by
  refine ⟨fun h x _ => h.trans (target_dvd hn x),fun h => ?_⟩
  obtain ⟨a,ha,b,hb,pair⟩ := freePair (I := {n}) (by simpa)
  rw [← pair n (by simp)]
  exact Nat.dvd_gcd (h a ha) (h b hb)

#print axioms fixedDivisor

theorem three (pos : ∀ n ∈ I, 0 < n) (a : ℕ) :
    ∃ b ≥ 2, ∃ c ≥ 2, ∀ n ∈ I,
      Nat.gcd (value n a) (Nat.gcd (value n b) (value n c)) = target n := by
  obtain ⟨b,hb,c,hc,pair⟩ := freePair pos
  refine ⟨b,hb,c,hc,fun n hn => ?_⟩
  rw [pair n hn, Nat.gcd_eq_right_iff_dvd]
  exact target_dvd (pos n hn) _

private lemma square_mod (hp : p.Prime) (h8 : p % 8 = 1) :
    ∀ x : ℕ, p ≡ 1 [MOD x] → IsSquare (x : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  apply induction_on_primes
  · intro _; simp
  · intro _; simp
  intro q x hq ih eq
  rw [Nat.cast_mul]
  refine IsSquare.mul ?_ (ih (eq.of_dvd (dvd_mul_left _ _)))
  by_cases tq : q = 2
  · rw [tq,Nat.cast_ofNat]
    exact (ZMod.exists_sq_eq_two_iff (by omega)).mpr (.inl h8)
  let : Fact q.Prime := ⟨hq⟩
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) tq,
    (ZMod.natCast_eq_natCast_iff ..).mpr (eq.of_dvd (dvd_mul_right _ _)),Nat.cast_one]
  exact ⟨1, by simp⟩

theorem globalFailure (A : Finset ℕ) (ha : ∀ x ∈ A, 2 ≤ x) (N : ℕ) :
    ∃ n > N, ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ target n ∧ ∀ x ∈ A, p ∣ value n x := by
  have nz : (8:ℕ)*(∏ x ∈ A, x) ≠ 0 :=
    mul_ne_zero (by decide) (prod_ne_zero_iff.mpr fun x h => by have := ha x h; omega)
  obtain ⟨p,hp,gt,e⟩ := Nat.exists_prime_gt_modEq_one (4*N+8) nz
  have h8 : p % 8 = 1 := e.of_dvd (dvd_mul_right 8 _)
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨(p-1)/4,by omega,p,hp,by omega,fun d => ?_,fun x h => ?_⟩
  · have := Nat.le_of_dvd (show 0 < 2*((p-1)/4) by omega) ((test (by omega) hp).mp d)
    omega
  obtain ⟨y,hy⟩ := square_mod hp h8 x (e.of_dvd (dvd_mul_of_dvd_right (dvd_prod_of_mem _ h) _))
  rw [dvd_value,pow_succ,hy,← pow_two,← pow_mul,show 2*(2*((p-1)/4)) = p-1 by omega]
  by_cases z : y = 0
  · simp [z]
  rw [ZMod.pow_card_sub_one_eq_one z,one_mul]

#print axioms threshold
#print axioms single
#print axioms three
#print axioms globalFailure
theorem denominator (hn : 0 < n) : (bernoulli (2*n)).den = target n := by
  apply Nat.dvd_antisymm
  · obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen n
    change (z : ℚ) = bernoulli (2*n) + ∑ q ∈ primes n, (1 : ℚ)/q at hz
    rw [eq_sub_iff_add_eq.mpr hz.symm, Rat.intCast_sub_den]
    apply (Rat.den_sum_dvd_prod_den _ _).trans
    apply dvd_of_eq
    exact prod_congr rfl fun q h => by simp [(prime_of_mem h).ne_zero]
  exact Finset.prod_primes_dvd _ (fun _ h => (prime_of_mem h).prime) fun p h => by
    let : Fact p.Prime := ⟨prime_of_mem h⟩
    exact Bernoulli.dvd_den_bernoulli hn (mem_filter.mp h).2.2

#print axioms denominator
end FixedDivisor
