import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic.Linarith

/-! The even-base case needed here of the classical Bang–Zsigmondy theorem. -/
namespace DivisorDynamics
open Polynomial Finset

variable {b n p : ℕ}

private lemma square_le_three_pow (k : ℕ) : k^2 ≤ 3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k < 2
    · rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> decide
    rw [pow_succ 3]
    nlinarith

private lemma size_bound {c : ℕ} (hc : Squarefree c) (odd : ¬2 ∣ c) (d : c ∣ n)
    (hn : 0 < n) : c ≤ 3^n.totient := by
  have h : c ≤ c.totient^2 := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hc,
      Nat.div_self (Nat.pos_of_ne_zero hc.ne_zero),one_mul,← Finset.prod_pow]
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hc]
    apply Finset.prod_le_prod
    intro p h
    have l := (Nat.prime_of_mem_primeFactors h).two_le
    have ne : p ≠ 2 := fun e => odd (e ▸ Nat.dvd_of_mem_primeFactors h)
    have t : 2 ≤ p-1 := by omega
    nlinarith [show p = p-1+1 by omega]
  exact h.trans ((square_le_three_pow _).trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd d))))

private lemma root (hit : p ∣ (eval (b : ℤ) (cyclotomic n ℤ)).natAbs) :
    IsRoot (cyclotomic n (ZMod p)) (Nat.castRingHom (ZMod p) b) := by
  rw [IsRoot.def, ← map_cyclotomic_int n (ZMod p), eval_map, Nat.coe_castRingHom,
    ← Int.cast_natCast, show ((b : ℤ) : ZMod p) = Int.castRingHom (ZMod p) b by simp,
    eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.dvd_natAbs.mp (by exact_mod_cast hit)

private lemma simpleFactor (hb : 1 < b) (hn : 1 < n) (hp : p.Prime) (odd : p ≠ 2)
    (pn : p ∣ n) : ¬p^2 ∣ (eval (b : ℤ) (cyclotomic n ℤ)).natAbs := by
  let : Fact p.Prime := ⟨hp⟩
  intro h
  obtain ⟨k,hk⟩ := pn
  have kp : 0 < k := Nat.pos_of_dvd_of_pos (hk.symm ▸ dvd_mul_left k p : k ∣ n) (by omega)
  have lt : k < n := by rw [hk]; nlinarith [hp.one_lt]
  have kd : k ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨hk.symm ▸ dvd_mul_left k p,lt⟩
  have mul := map_dvd (evalRingHom (b : ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ kd)
  simp only [coe_evalRingHom,eval_mul,eval_sub,eval_pow,eval_X,eval_one] at mul
  have e : (p : ℤ)^2 ∣ eval (b : ℤ) (cyclotomic n ℤ) :=
    Int.dvd_natAbs.mp (by exact_mod_cast h)
  let x := (b : ℤ)^k
  have d : (x-1)*(p:ℤ)^2 ∣ x^p - 1 := by
    unfold x
    rw [← pow_mul, mul_comm k, ← hk]
    exact (mul_dvd_mul_left _ e).trans mul
  have nz : x-1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt
    (one_lt_pow₀ (by exact_mod_cast hb : 1 < (b:ℤ)) kp.ne'))
  rw [← geom_sum_mul x p, mul_comm _ (x-1), mul_dvd_mul_iff_left nz] at d
  have e1 : (p : ℤ) ∣ x - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have z : (p : ℤ) ∣ x^p - 1 := by
      have z := (dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)).trans d
      rw [← geom_sum_mul]
      exact dvd_mul_of_dvd_left z _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,Int.cast_pow,ZMod.pow_card,
      Int.cast_one] at z
    simpa using z
  obtain ⟨r,hr⟩ := e1
  have w := odd_sq_dvd_geom_sum₂_sub (1 : ℤ) r (hp.odd_of_ne_two odd)
  rw [← eq_add_of_sub_eq' hr] at w
  simp only [one_pow,mul_one] at w
  have absurd := (dvd_iff_dvd_of_dvd_sub w).mp d
  have small : p^2 ∣ p := by exact_mod_cast absurd
  exact (Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 2)).not_ge
    (by simpa using Nat.le_of_dvd hp.pos small)

theorem evenOrders {a : ℕ} (ha : 2 ≤ a) (ev : 2 ∣ a) (hn : 1 < n) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ∃ u : (ZMod p)ˣ, (a : ZMod p) = u.val ∧
      orderOf (u^2) = n := by
  let b := a^2
  have hb : 4 ≤ b := by unfold b; nlinarith
  let c := (eval (b : ℤ) (cyclotomic n ℤ)).natAbs
  have big : 3^n.totient < c := lt_of_le_of_lt
    (Nat.pow_le_pow_left (show 3 ≤ b-1 by omega) _)
    (sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn (by omega))
  have cp (p : ℕ) (hp : p.Prime) (h : p ∣ c) : b.Coprime p := by
    let : Fact p.Prime := ⟨hp⟩
    exact coprime_of_root_cyclotomic (root h)
  have odd : ¬2 ∣ c := fun h => (Nat.prime_two.coprime_iff_not_dvd.mp
    (cp 2 Nat.prime_two h).symm) (dvd_pow ev (by decide))
  have existsPrime : ∃ p : ℕ, p.Prime ∧ p ∣ c ∧ ¬p ∣ n := by
    by_contra! bad
    have sf : Squarefree c := by
      apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p hp sq
      have hit := (dvd_mul_right p p).trans sq
      exact simpleFactor (by omega : 1 < b) hn hp (fun e => odd (e ▸ hit))
        (bad p hp hit) (by rwa [pow_two])
    have d : c ∣ n := by
      rw [← Nat.prod_primeFactors_of_squarefree sf]
      exact Finset.prod_primes_dvd _ (fun _ h => (Nat.prime_of_mem_primeFactors h).prime)
        fun p h => bad p (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)
    exact big.not_ge (size_bound sf odd d (by omega))
  obtain ⟨p,hp,hit,no⟩ := existsPrime
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (n : ZMod p) := NeZero.of_not_dvd (ZMod p) no
  have ap := Nat.Coprime.of_dvd_left (dvd_pow_self a (by decide : 2 ≠ 0)) (cp p hp hit)
  refine ⟨p,hp,fun e => odd (e ▸ hit),ZMod.unitOfCoprime a ap,rfl,?_⟩
  rw [← orderOf_units, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← Nat.cast_pow]
  exact (isRoot_cyclotomic_iff.mp (root hit)).eq_orderOf.symm

#print axioms evenOrders
end DivisorDynamics
