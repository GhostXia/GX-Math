/-
  parity-tools/PrimePowerHierarchy.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  **Universal `m`-Free Divisibility Observability Hierarchy Theorem**
  (Born from GX-Genesis Loop C's late-onset `N = 56` `p²`-blind counterexample and
   distilled to arbitrary level `m ≥ 2`):

  Define `IsMFree m d` ("`d` is `m`-free"): `0 < d ∧ ∀ p, IsPrime p → ¬(p ^ m ∣ d)`.
  - `m = 2`: squarefree observables (Selberg / Brun / linear sieves);
  - `m = 3`: cubefree observables (squarefree ∪ prime squares `p²`);
  - General `m`: all moduli with `v_p(d) ≤ m - 1` for every prime `p`.

  Main Unconditional Theorems:
  1. `mFree_dvd_prime_pow_iff`:
     For EVERY `m ≥ 2`, EVERY prime `p`, EVERY exponent `e ≥ m - 1`, and EVERY `m`-free `d`:
       `d ∣ p ^ e ↔ d ∣ p ^ (m - 1)`.
     Hence NO `m`-free divisibility observation system (even ALL `m`-free moduli!) can
     distinguish `p ^ (m - 1)` from `p ^ m` (or any higher power `p ^ e`).
  2. `mFree_strict_hierarchy_witness`:
     For EVERY `m ≥ 2` and EVERY prime `p`:
     - `IsMFree (m + 1) (p ^ m)` (the prime power `p^m` enters at level `m + 1`),
     - `¬(p ^ m ∣ p ^ (m - 1))` and `p ^ m ∣ p ^ m`,
     proving that the aliasing kernels form an **infinite strictly descending chain**:
       `ker(O_{2-free}) ⊃neq ker(O_{3-free}) ⊃neq ker(O_{4-free}) ⊃neq ...`
  3. `mFree_dvd_iff_of_same_m_trunc`:
     General `m`-truncated `p`-adic quotient theorem: if `a, b > 0` agree on all prime powers
     `p ^ k` with `k < m`, then `d ∣ a ↔ d ∣ b` for EVERY `m`-free modulus `d`.
-/

namespace ParityTools.PrimePowerHierarchy

/-! ### 0. Self-Contained Elementary Primality & Prime-Power Divisibility -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 1 < d → d < p → ¬(d ∣ p)

/-- `d` is `m`-free iff `0 < d` and no prime `m`-th power `p^m` divides `d`. -/
def IsMFree (m d : Nat) : Prop :=
  0 < d ∧ ∀ p, IsPrime p → ¬(p ^ m ∣ d)

theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : ∀ d, 1 < d → d < n → ¬(d ∣ n)
    · exact ⟨n, ⟨hn, hp⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d, 1 < d ∧ d < n ∧ d ∣ n := by
        apply Classical.byContradiction
        intro hnone
        apply hp
        intro d hd1 hdn hdiv
        exact hnone ⟨d, hd1, hdn, hdiv⟩
      rcases hex with ⟨d, hd1, hdn, hdiv⟩
      have ⟨p, hpr, hpd⟩ := ih d hdn (by omega)
      exact ⟨p, hpr, Nat.dvd_trans hpd hdiv⟩

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgcd1 : Nat.gcd p a = 1 := by
      have hdvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      have hdvd_a : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
      have hpos : 0 < Nat.gcd p a := Nat.gcd_pos_of_pos_left a (by have := hp.1; omega)
      have hle : Nat.gcd p a ≤ p := Nat.le_of_dvd (by have := hp.1; omega) hdvd_p
      by_cases heq : Nat.gcd p a = p
      · rw [heq] at hdvd_a; exact False.elim (ha hdvd_a)
      · by_cases h1 : Nat.gcd p a = 1
        · exact h1
        · exact False.elim (hp.2 (Nat.gcd p a) (by omega) (by omega) hdvd_p)
    have hcop : Nat.Coprime p a := hgcd1
    exact hcop.dvd_of_dvd_mul_left h

theorem prime_dvd_of_dvd_pow {p q : Nat} (hp : IsPrime p) : ∀ e : Nat, p ∣ q ^ e → p ∣ q
  | 0, h => by
    simp only [Nat.pow_zero] at h
    have hle := Nat.le_of_dvd (by omega) h
    have := hp.1; omega
  | e + 1, h => by
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact prime_dvd_of_dvd_pow hp e h1
    · exact h2

theorem prime_eq_of_dvd {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hdvd : p ∣ q) : p = q := by
  have hle : p ≤ q := Nat.le_of_dvd (by have := hq.1; omega) hdvd
  by_cases heq : p = q
  · exact heq
  · exact False.elim (hq.2 p (by have := hp.1; omega) (by omega) hdvd)

theorem pow_dvd_pow_of_le (p : Nat) {a b : Nat} (hab : a ≤ b) : p ^ a ∣ p ^ b := by
  refine ⟨p ^ (b - a), ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_of_le hab]

theorem pow_lt_pow_right {p a b : Nat} (hp : 2 ≤ p) (hab : a < b) : p ^ a < p ^ b := by
  induction b with
  | zero => omega
  | succ k ih =>
    rw [Nat.pow_succ]
    have hpos : 0 < p ^ k := Nat.pow_pos (by omega)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
    · have : p ^ a * 1 < p ^ a * p := Nat.mul_lt_mul_of_pos_left (by omega) hpos
      omega
    · have h1 := ih hlt
      have h2 : p ^ k * 1 < p ^ k * p := Nat.mul_lt_mul_of_pos_left (by omega) hpos
      omega

theorem not_pow_dvd_pow_of_gt {p a b : Nat} (hp : 2 ≤ p) (hba : b < a) : ¬(p ^ a ∣ p ^ b) := by
  intro hdvd
  have hpos : 0 < p ^ b := Nat.pow_pos (by omega)
  have hle : p ^ a ≤ p ^ b := Nat.le_of_dvd hpos hdvd
  have hlt : p ^ b < p ^ a := pow_lt_pow_right hp hba
  omega

/-- Every divisor `d` of `p^e` (with `IsPrime p`) is itself a power `p^j` with `j ≤ e`. -/
theorem dvd_prime_pow_eq_pow {p : Nat} (hp : IsPrime p) :
    ∀ (e d : Nat), d ∣ p ^ e → ∃ j, j ≤ e ∧ d = p ^ j := by
  intro e
  induction e with
  | zero =>
    intro d hd
    simp only [Nat.pow_zero] at hd
    have hd1 : d = 1 := Nat.eq_one_of_dvd_one hd
    exact ⟨0, Nat.le_refl 0, by rw [hd1]; rfl⟩
  | succ k ih =>
    intro d hd
    by_cases hd1 : d = 1
    · exact ⟨0, Nat.zero_le _, by rw [hd1]; rfl⟩
    · have hd0 : 0 < d := by
        cases d with
        | zero =>
          have hpos : 0 < p ^ (k + 1) := Nat.pow_pos (by have := hp.1; omega)
          rcases hd with ⟨m, hm⟩
          rw [Nat.zero_mul] at hm
          omega
        | succ _ => omega
      have ⟨q, hq, hqd⟩ := exists_prime_dvd d (by omega)
      have hqp_pow : q ∣ p ^ (k + 1) := Nat.dvd_trans hqd hd
      have hqp : q ∣ p := prime_dvd_of_dvd_pow hq (k + 1) hqp_pow
      have hq_eq : q = p := prime_eq_of_dvd hq hp hqp
      rw [hq_eq] at hqd
      rcases hqd with ⟨d', hd'⟩
      have hd'_dvd : d' ∣ p ^ k := by
        rcases hd with ⟨m, hm⟩
        rw [hd', Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc] at hm
        have hpos : 0 < p := by have := hp.1; omega
        exact ⟨m, Nat.eq_of_mul_eq_mul_left hpos hm⟩
      have ⟨j, hjk, hdj⟩ := ih d' hd'_dvd
      refine ⟨j + 1, by omega, ?_⟩
      rw [hd', hdj, Nat.pow_succ, Nat.mul_comm]

/-! ### 1. Main Theorem 1: Universal `m`-Free Prime-Power Blindness -/

/-- **Universal `m`-Free Prime-Power Blindness Theorem**:
    For EVERY level `m ≥ 2`, EVERY prime `p`, EVERY exponent `e ≥ m - 1`, and EVERY
    `m`-free modulus `d`:
      `d ∣ p ^ e ↔ d ∣ p ^ (m - 1)`.
    In particular, NO `m`-free divisibility observation system can distinguish `p^(m-1)` from `p^m`! -/
theorem mFree_dvd_prime_pow_iff {m p e d : Nat}
    (hm : 2 ≤ m) (hp : IsPrime p) (he : m - 1 ≤ e) (hdm : IsMFree m d) :
    d ∣ p ^ e ↔ d ∣ p ^ (m - 1) := by
  constructor
  · intro hd
    have ⟨j, _, hdj⟩ := dvd_prime_pow_eq_pow hp e d hd
    have hj_lt : j < m := by
      by_cases hlt : j < m
      · exact hlt
      · have hmj : m ≤ j := by omega
        have hpm : p ^ m ∣ d := by rw [hdj]; exact pow_dvd_pow_of_le p hmj
        exact False.elim (hdm.2 p hp hpm)
    rw [hdj]
    exact pow_dvd_pow_of_le p (by omega)
  · intro hd
    exact Nat.dvd_trans hd (pow_dvd_pow_of_le p he)

/-! ### 2. Main Theorem 2: Infinite Strictly Descending Aliasing-Kernel Hierarchy -/

/-- Monotonicity of `m`-freeness: every `m`-free modulus is `(m + 1)`-free. -/
theorem isMFree_mono {m d : Nat} (h : IsMFree m d) : IsMFree (m + 1) d := by
  refine ⟨h.1, fun p hp hpm1 => ?_⟩
  exact h.2 p hp (Nat.dvd_trans (pow_dvd_pow_of_le p (Nat.le_succ m)) hpm1)

/-- **Strict Separation Witness at Every Level `m → m + 1`**:
    For EVERY `m ≥ 2` and EVERY prime `p`:
    1. `p ^ m` is `(m + 1)`-free (belongs to level `m + 1` observables);
    2. `p ^ m` strictly separates `p ^ (m - 1)` from `p ^ m` (`¬(p^m ∣ p^(m-1)) ∧ p^m ∣ p^m`);
    3. Yet EVERY `m`-free modulus `d` is completely blind to `(p^(m-1), p^m)`. -/
theorem mFree_strict_hierarchy_witness {m p : Nat} (hm : 2 ≤ m) (hp : IsPrime p) :
    IsMFree (m + 1) (p ^ m) ∧
    ¬(p ^ m ∣ p ^ (m - 1)) ∧
    (p ^ m ∣ p ^ m) ∧
    (∀ d, IsMFree m d → (d ∣ p ^ m ↔ d ∣ p ^ (m - 1))) := by
  have hp2 : 2 ≤ p := hp.1
  have hpos : 0 < p ^ m := Nat.pow_pos (by omega)
  refine ⟨?_, not_pow_dvd_pow_of_gt hp2 (by omega), Nat.dvd_refl _, fun d hd =>
    mFree_dvd_prime_pow_iff hm hp (by omega) hd⟩
  refine ⟨hpos, fun q hq hqm1 => ?_⟩
  have hq_dvd_qm1 : q ∣ q ^ (m + 1) := by
    conv => lhs; rw [← Nat.pow_one q]
    exact pow_dvd_pow_of_le q (by omega)
  have hqp : q ∣ p := prime_dvd_of_dvd_pow hq m (Nat.dvd_trans hq_dvd_qm1 hqm1)
  have hqeq : q = p := prime_eq_of_dvd hq hp hqp
  subst hqeq
  exact not_pow_dvd_pow_of_gt hp2 (Nat.lt_succ_self m) hqm1

/-! ### 3. Main Theorem 3: General `m`-Truncated Valuation Quotient Theorem -/

/-- Two positive integers `a, b` have identical `m`-truncated `p`-adic valuations. -/
def SameMTruncVal (m a b : Nat) : Prop :=
  0 < a ∧ 0 < b ∧ ∀ p, IsPrime p → ∀ k, k < m → (p ^ k ∣ a ↔ p ^ k ∣ b)

/-- Helper: extract the maximum power `p^k ∣ d` (`k < m`) for an `m`-free `d` and prime `p ∣ d`,
    leaving a cofactor `q` coprime to `p` with `q < d`. -/
private theorem extract_prime_power_mFree {m : Nat} (hm : 2 ≤ m) :
    ∀ (d p : Nat), IsMFree m d → IsPrime p → p ∣ d →
      ∃ k q, 1 ≤ k ∧ k < m ∧ d = p ^ k * q ∧ ¬(p ∣ q) ∧ q < d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro p hdm hp hpd
    rcases hpd with ⟨r, hr⟩
    have hr_pos : 0 < r := by
      cases r with | zero => simp at hr; have := hdm.1; omega | succ _ => omega
    have hr_lt : r < d := by
      have : 2 * r ≤ p * r := Nat.mul_le_mul_right r hp.1
      omega
    by_cases hpr : p ∣ r
    · have hr_mfree : IsMFree m r := by
        refine ⟨hr_pos, fun q hq hqr => ?_⟩
        exact hdm.2 q hq (Nat.dvd_trans hqr ⟨p, by rw [Nat.mul_comm, hr]⟩)
      have ⟨k, q, hk1, hkm, hrq, hpq, hqr_lt⟩ := ih r hr_lt p hr_mfree hp hpr
      have hkm1 : k + 1 < m := by
        by_cases hlt : k + 1 < m
        · exact hlt
        · have heq : k + 1 = m := by omega
          have hpm : p ^ m ∣ d := by
            refine ⟨q, ?_⟩
            rw [hr, hrq, ← Nat.mul_assoc, ← heq, Nat.pow_succ, Nat.mul_comm (p ^ k) p]
          exact False.elim (hdm.2 p hp hpm)
      refine ⟨k + 1, q, by omega, hkm1, ?_, hpq, by omega⟩
      rw [hr, hrq, ← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (p ^ k) p]
    · refine ⟨1, r, Nat.le_refl 1, by omega, ?_, hpr, hr_lt⟩
      rw [Nat.pow_one]; exact hr

/-- Helper: if `p` is prime and `¬(p ∣ q)`, then `Nat.Coprime (p ^ k) q`. -/
private theorem coprime_prime_pow_of_not_dvd {p q : Nat} (hp : IsPrime p) (hnd : ¬(p ∣ q)) :
    ∀ k, Nat.Coprime (p ^ k) q
  | 0 => by simp [Nat.Coprime]
  | k + 1 => by
    rw [Nat.pow_succ]
    have hcop_p : Nat.Coprime p q := by
      have h1 : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
      have h2 : Nat.gcd p q ∣ q := Nat.gcd_dvd_right p q
      have hpos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q (by have := hp.1; omega)
      have hle : Nat.gcd p q ≤ p := Nat.le_of_dvd (by have := hp.1; omega) h1
      by_cases heq : Nat.gcd p q = p
      · rw [heq] at h2; exact False.elim (hnd h2)
      · by_cases hg1 : Nat.gcd p q = 1
        · exact hg1
        · exact False.elim (hp.2 (Nat.gcd p q) (by omega) (by omega) h1)
    exact Nat.Coprime.mul_left (coprime_prime_pow_of_not_dvd hp hnd k) hcop_p

/-- **General `m`-Truncated Valuation Quotient Theorem (Main Theorem 3)**:
    If `a, b > 0` agree on all prime powers `p^k` with `k < m`, then for EVERY `m`-free `d`:
      `d ∣ a ↔ d ∣ b`. -/
theorem mFree_dvd_iff_of_same_m_trunc {m a b d : Nat} (hm : 2 ≤ m)
    (hsame : SameMTruncVal m a b) (hdm : IsMFree m d) :
    d ∣ a ↔ d ∣ b := by
  have hdir : ∀ x y, SameMTruncVal m x y → ∀ t, IsMFree m t → t ∣ x → t ∣ y := by
    intro x y hxy t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro htm htx
      by_cases ht1 : t = 1
      · subst ht1; exact Nat.one_dvd y
      · have ht2 : 2 ≤ t := by have := htm.1; omega
        have ⟨p, hp, hpt⟩ := exists_prime_dvd t ht2
        have ⟨k, q, _, hkm, ht_eq, hpq, hqt_lt⟩ := extract_prime_power_mFree hm t p htm hp hpt
        have hq_pos : 0 < q := by
          cases q with | zero => simp at ht_eq; have := htm.1; omega | succ _ => omega
        have hq_mfree : IsMFree m q := by
          refine ⟨hq_pos, fun r hr hrq => ?_⟩
          exact htm.2 r hr (Nat.dvd_trans hrq ⟨p ^ k, by rw [Nat.mul_comm, ht_eq]⟩)
        have hpk_x : p ^ k ∣ x := Nat.dvd_trans ⟨q, ht_eq⟩ htx
        have hq_x : q ∣ x := Nat.dvd_trans ⟨p ^ k, by rw [Nat.mul_comm, ht_eq]⟩ htx
        have hpk_y : p ^ k ∣ y := (hxy.2.2 p hp k hkm).mp hpk_x
        have hq_y : q ∣ y := ih q hqt_lt hq_mfree hq_x
        have hcop : Nat.Coprime (p ^ k) q := coprime_prime_pow_of_not_dvd hp hpq k
        rw [ht_eq]
        exact hcop.mul_dvd_of_dvd_of_dvd hpk_y hq_y
  have hsymm : SameMTruncVal m b a :=
    ⟨hsame.2.1, hsame.1, fun p hp k hk => (hsame.2.2 p hp k hk).symm⟩
  exact ⟨hdir a b hsame d hdm, hdir b a hsymm d hdm⟩

end ParityTools.PrimePowerHierarchy

#print axioms ParityTools.PrimePowerHierarchy.mFree_dvd_prime_pow_iff
#print axioms ParityTools.PrimePowerHierarchy.mFree_strict_hierarchy_witness
#print axioms ParityTools.PrimePowerHierarchy.mFree_dvd_iff_of_same_m_trunc
