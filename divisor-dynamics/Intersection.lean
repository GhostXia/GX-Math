import Primitive
import DivisorDynamics
import FixedDivisor

/-! Odd squarefree intersections, with one distinguished base to bound the support. -/
namespace DivisorDynamics
open FixedDivisor Finset

noncomputable section
open scoped Classical

variable {p n a M : ℕ} {A : Set ℕ}

def support (a : ℕ) (A : Set ℕ) (n : ℕ) :=
  (value n a).primeFactors.filter (fun p => p ≠ 2 ∧ ∀ x ∈ A, p ∣ value n x)

def rule (a : ℕ) (A : Set ℕ) (n : ℕ) := ∏ p ∈ support a A n, p

lemma factors (a : ℕ) (A : Set ℕ) (n : ℕ) :
    (rule a A n).primeFactors = support a A n :=
  Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1

lemma sf (a : ℕ) (A : Set ℕ) (n : ℕ) : Squarefree (rule a A n) := by
  have h := Nat.squarefree_prod_primeFactors (rule a A n)
  rwa [factors] at h

lemma positive (a : ℕ) (A : Set ℕ) (n : ℕ) (_ : 0 < n) : 0 < rule a A n :=
  Nat.pos_of_ne_zero (sf a A n).ne_zero

lemma member (ha : 2 ≤ a) (hn : 0 < n) (hp : p.Prime) :
    p ∣ rule a A n ↔ p ≠ 2 ∧ p ∣ value n a ∧ ∀ x ∈ A, p ∣ value n x := by
  have e := Nat.mem_primeFactors_of_ne_zero (p := p) (sf a A n).ne_zero
  rw [and_iff_right hp] at e
  rw [← e,factors,support,mem_filter,Nat.mem_primeFactors_of_ne_zero (value_pos hn ha).ne_zero,
    and_iff_right hp,and_left_comm]

lemma transport (hp : p.Prime) {x m : ℕ} (hit : p ∣ value n x)
    (d : Nat.gcd (2*n) (p-1) ∣ 2*m) : p ∣ value m x := by
  by_cases h : p ∣ x
  · exact Nat.dvd_sub (dvd_pow h (by omega)) h
  let u := ZMod.unitOfCoprime x (hp.coprime_iff_not_dvd.mpr h).symm
  have e : (x : ZMod p) = u.val := rfl
  rw [unit_test _ e] at hit ⊢
  let : NeZero p := ⟨hp.ne_zero⟩
  have ord := orderOf_dvd_natCard u
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp] at ord
  exact (Nat.dvd_gcd hit ord).trans d

theorem triggers (ha : 2 ≤ a) (A : Set ℕ) : SmallTriggers (rule a A) := by
  intro n hn p k hp hk h
  have one : k = 1 := by
    by_contra ne
    have d := (pow_dvd_pow p (show 2 ≤ k by omega)).trans h
    rw [pow_two] at d
    exact Nat.squarefree_iff_prime_squarefree.mp (sf a A n) p hp d
  rw [one,pow_one] at h ⊢
  obtain ⟨odd,hx,all⟩ := (member ha hn hp).mp h
  obtain ⟨r,hr⟩ := hp.even_sub_one odd
  have e : p-1 = 2*r := by omega
  refine ⟨Nat.gcd n r,Nat.gcd_dvd_left _ _,?_,fun m hm u => ?_⟩
  · have l := Nat.le_of_dvd (show 0 < r by have := hp.two_le; omega) (Nat.gcd_dvd_right n r)
    omega
  have d : Nat.gcd (2*n) (p-1) ∣ 2*m := by
    rw [e,Nat.gcd_mul_left]
    exact mul_dvd_mul_left 2 u
  exact (member ha hm hp).mpr ⟨odd,transport hp hx d,fun x hx => transport hp (all x hx) d⟩

abbrev full := rule 2 Set.univ
abbrev pair (b : ℕ) := rule 2 {b}

theorem full_test (hn : 0 < n) (hp : p.Prime) :
    p ∣ full n ↔ p ≠ 2 ∧ p-1 ∣ 2*n := by
  rw [full,member (by decide) hn hp]
  refine ⟨fun ⟨ne,_,h⟩ => ⟨ne,?_⟩,fun ⟨ne,d⟩ => ⟨ne,universal hp d _,fun x _ => universal hp d x⟩⟩
  exact (test hn hp).mp ((fixedDivisor hn _).mpr fun x _ => h x trivial)

theorem simulation (hm : 0 < M) :
    ∃ b ≥ 2, 2 ∣ b ∧ ∀ n : ℕ, n ∣ M → full n = pair b n := by
  have chooseLocal : ∀ p : ℕ, p.Prime → ∃ g : ℕ, (p = 2 → g = 2) ∧
      (p ≠ 2 → ∀ n, p ∣ value n g → p-1 ∣ 2*n) := by
    intro p hp
    by_cases e : p = 2
    · exact ⟨2,fun _ => rfl,fun h => (h e).elim⟩
    obtain ⟨g,hg⟩ := generator hp e
    exact ⟨g,fun h => (e h).elim,fun _ n => (hg n).1.mp⟩
  choose! g hg using chooseLocal
  obtain ⟨b,hb,e⟩ := crt (insert 2 (value M 2).primeFactors) (by
    intro p h
    rcases mem_insert.mp h with rfl | m
    · exact Nat.prime_two
    exact Nat.prime_of_mem_primeFactors m) g
  refine ⟨b,hb,?_,fun n d => ?_⟩
  · have eq := e 2 (mem_insert_self ..)
    rw [(hg 2 Nat.prime_two).1 rfl] at eq
    exact (eq.dvd_iff (by decide : 2 ∣ 2^2)).mpr (dvd_refl _)
  have hn := Nat.pos_of_dvd_of_pos d hm
  unfold full pair rule
  congr 1
  ext p
  simp only [support,mem_filter,Set.mem_univ,forall_const,Set.mem_singleton_iff,forall_eq]
  refine ⟨fun ⟨m,ne,h⟩ => ⟨m,ne,h b⟩,fun ⟨m,ne,h⟩ => ⟨m,ne,?_⟩⟩
  obtain ⟨hp,hit,_⟩ := Nat.mem_primeFactors.mp m
  have u := transport hp hit ((Nat.gcd_dvd_left _ _).trans (mul_dvd_mul_left 2 d))
  have z := e p (mem_insert_of_mem (Nat.mem_primeFactors.mpr
    ⟨hp,u,(value_pos hm (by decide)).ne'⟩))
  exact universal hp ((hg p hp).2 ne n ((lift_test (z.of_dvd (dvd_pow_self _ (by decide)))).mp h))

def Stops (D : ℕ → ℕ) (n : ℕ) := ∃ t, orbit D n (t+1) = orbit D n t

theorem stop_iff (hn : 0 < n) : Stops full n ↔ ∃ b ≥ 2, 2 ∣ b ∧ Stops (pair b) n := by
  have tr : SmallTriggers full := triggers (by decide) _
  have pos := positive 2 Set.univ
  constructor
  · rintro ⟨t,h⟩
    have hm := orbitPos pos hn t
    have fix : full (orbit full n t) ∣ orbit full n t :=
      (Nat.dvd_lcm_right _ _).trans (dvd_of_eq h)
    obtain ⟨b,hb,ev,agree⟩ := simulation hm
    have eq := localAgreement pos tr hn hm fix (seedDvd _ _ _) agree
    exact ⟨b,hb,ev,t,by rw [← eq,← eq,h]⟩
  rintro ⟨b,_,_,t,h⟩
  let M := orbit (pair b) n t
  have hm : 0 < M := orbitPos (positive _ _) hn t
  have fix : full M ∣ M := by
    have sub : full M ∣ pair b M := by
      apply Finset.prod_dvd_prod_of_subset
      intro p hp
      obtain ⟨m,ne,all⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨m,ne,fun x _ => all x trivial⟩
    exact sub.trans ((Nat.dvd_lcm_right _ _).trans (dvd_of_eq h))
  refine ⟨M,by_contra fun change => ?_⟩
  obtain ⟨p,_,large,d⟩ := strictStep pos tr hn (fun m _ => sf _ _ m) M change
  have l := Nat.le_of_dvd hm ((dvd_mul_right p _).trans
    (d.trans (staysBelow pos tr hn hm fix (seedDvd _ _ t) _)))
  exact (Nat.lt_two_pow_self.trans large).not_ge l

theorem singletonGrowth (ha : 2 ≤ a) (ev : 2 ∣ a) (hn : 0 < n) :
    n.divisors.card ≤ (Nat.lcm n (rule a ∅ n)).primeFactors.card ∧
    2^n.primeFactors.card ≤ (Nat.lcm n (rule a ∅ n)).primeFactors.card := by
  by_cases one : n = 1
  · subst n
    have d : 3 ∣ rule a ∅ 1 := (member ha (by decide) (by decide : Nat.Prime 3)).mpr
      ⟨by decide,universal (by decide) (by decide) _,by simp⟩
    have h : 3 ∈ (Nat.lcm 1 (rule a ∅ 1)).primeFactors := Nat.mem_primeFactors.mpr
      ⟨by decide,Nat.dvd_lcm_of_dvd_right d _,Nat.lcm_ne_zero (by decide) (sf _ _ _).ne_zero⟩
    have c := Finset.card_pos.mpr ⟨3,h⟩
    simpa using c
  have l : 1 < n := by omega
  suffices prim : PrimitiveAt (rule a ∅) n from
    ⟨branching l (positive _ _ _ hn) prim,exponentialStep l (positive _ _ _ hn) prim⟩
  intro d dn hd
  obtain ⟨p,hp,ne,u,e,ord⟩ := evenOrders ha ev hd
  let : NeZero p := ⟨hp.ne_zero⟩
  have l := orderOf_dvd_natCard (u^2)
  rw [ord,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp] at l
  have lt := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) l
  have iff (m : ℕ) (hm : 0 < m) : p ∣ rule a ∅ m ↔ d ∣ m := by
    rw [member ha hm hp,unit_test u e,← ord,orderOf_dvd_iff_pow_eq_one,
      orderOf_dvd_iff_pow_eq_one,pow_mul]
    simp [ne]
  exact ⟨p,hp,by omega,(iff n (by omega)).mpr dn,
    fun m dm => iff m (Nat.pos_of_dvd_of_pos dm (by omega))⟩

#print axioms triggers
#print axioms full_test
#print axioms simulation
#print axioms stop_iff
#print axioms singletonGrowth
end
end DivisorDynamics
