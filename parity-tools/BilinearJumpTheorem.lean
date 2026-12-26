/-
  parity-tools/BilinearJumpTheorem.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  **The Bilinear Jump Theorem for adjacent prime powers**:
  Unifies `PrimePowerHierarchy.lean`, `ObservabilityKernel.lean`, and `DirichletConvRing.lean`
  by proving unconditionally that:
  1. `divCount n := ∑_{1 ≤ d ≤ n, d ∣ n} 1` (the exact degree-2 bilinear Dirichlet convolution
     `(ζ * ζ)(n)`) satisfies `divCount_prime_pow`:
       `∀ p, IsPrime p → ∀ k : Nat, divCount (p ^ k) = (k : Int) + 1`.
  2. **The Bilinear Jump Master Theorem (`bilinear_tau_jumps_infinite_mFree_hierarchy`)**:
     For EVERY finite level `m ≥ 2` and EVERY prime `p`:
     - NO `m`-free linear divisibility observable `d` (`IsMFree m d`) can separate `p^(m-1)` from `p^m`:
         `∀ d, IsMFree m d → (d ∣ p ^ m ↔ d ∣ p ^ (m - 1))`;
     - Yet the SINGLE fixed bilinear convolution observable `τ = ζ * ζ` (`divCount`) strictly
       separates `p^(m-1)` from `p^m` at EVERY level `m ≥ 2` simultaneously with unit gap:
         `divCount (p ^ m) - divCount (p ^ (m - 1)) = 1`.
  3. **Quadratic-Moment Asymmetric Jump Theorem (`quad_moment_asymmetric_jump`)**:
     For ANY equal-length background distribution `base : List Int` and ANY two distinct
     indices `i ≠ j` where `base[i] ≠ base[j]`, adding a single unit impulse at `i` vs `j`
     produces an exact quadratic-moment gap:
       `quadMoment (addUnit base i) - quadMoment (addUnit base j) = 2 * (base_i - base_j) ≠ 0`,
     distinguishing this particular pair. Neither theorem asserts recovery on mixtures.
     The map from input weights to their weighted sum of divisor counts is linear.
-/

namespace ParityTools.BilinearJump

/-! ### 0. Self-Contained List Sum & Elementary Divisibility Primitives -/

def sumL {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun x acc => f x + acc) 0

theorem sumL_nil {α : Type} (f : α → Int) : sumL ([] : List α) f = 0 := rfl
theorem sumL_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumL (x :: xs) f = f x + sumL xs f := rfl

theorem sumL_append {α : Type} (l₁ l₂ : List α) (f : α → Int) :
    sumL (l₁ ++ l₂) f = sumL l₁ f + sumL l₂ f := by
  induction l₁ with
  | nil => simp [sumL_nil]
  | cons x xs ih => simp only [List.cons_append, sumL_cons, ih]; omega

theorem sumL_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) : sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumL_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumL_range_extend (m n : Nat) (hmn : m ≤ n) (f : Nat → Int)
    (hzero : ∀ k, m ≤ k → k < n → f k = 0) :
    sumL (List.range m) f = sumL (List.range n) f := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hle : m ≤ k := by omega
      rw [List.range_succ, sumL_append, sumL_cons, sumL_nil, hzero k hle (Nat.lt_succ_self k)]
      have := ih hle (fun j hj1 hj2 => hzero j hj1 (Nat.lt_succ_of_lt hj2))
      omega

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 1 < d → d < p → ¬(d ∣ p)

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
        intro hnone; apply hp
        intro d hd1 hdn hdiv; exact hnone ⟨d, hd1, hdn, hdiv⟩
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

theorem pow_le_pow_right {p a b : Nat} (hp : 1 ≤ p) (hab : a ≤ b) : p ^ a ≤ p ^ b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl 1
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact Nat.le_refl _
    · rw [Nat.pow_succ]
      have h1 := ih (by omega)
      have h2 : p ^ k * 1 ≤ p ^ k * p := Nat.mul_le_mul_left (p ^ k) hp
      omega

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
          rw [Nat.zero_mul] at hm; omega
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

theorem mFree_dvd_prime_pow_iff {m p e d : Nat}
    (hm : 2 ≤ m) (hp : IsPrime p) (he : m - 1 ≤ e) (hdm : IsMFree m d) :
    d ∣ p ^ e ↔ d ∣ p ^ (m - 1) := by
  constructor
  · intro hd
    have ⟨j, _, hdj⟩ := dvd_prime_pow_eq_pow hp e d hd
    have hj_lt : j < m := by
      by_cases hlt : j < m
      · exact hlt
      · have hpm : p ^ m ∣ d := by rw [hdj]; exact pow_dvd_pow_of_le p (by omega)
        exact False.elim (hdm.2 p hp hpm)
    rw [hdj]
    exact pow_dvd_pow_of_le p (by omega)
  · intro hd
    exact Nat.dvd_trans hd (pow_dvd_pow_of_le p he)

/-! ### 1. Exact Bilinear Divisor-Count Observable `τ(n) = (ζ * ζ)(n)` -/

/-- Exact divisor count `τ(n) = (ζ * ζ)(n) = ∑_{1 ≤ d ≤ n, d ∣ n} 1`. -/
def divCount (n : Nat) : Int :=
  sumL (List.range (n + 1)) (fun d => if d > 0 ∧ n % d = 0 then (1 : Int) else 0)

/-- **Exact Prime-Power Divisor-Count Theorem**:
    For EVERY prime `p` and EVERY `k : Nat`, `τ(p^k) = k + 1`. -/
theorem divCount_prime_pow {p : Nat} (hp : IsPrime p) :
    ∀ k : Nat, divCount (p ^ k) = (k : Int) + 1 := by
  intro k
  induction k with
  | zero =>
    unfold divCount
    simp [Nat.pow_zero, List.range_succ, sumL_cons, sumL_nil]
  | succ m ih =>
    unfold divCount at ih ⊢
    rw [List.range_succ, sumL_append, sumL_cons, sumL_nil]
    have hpos_succ : 0 < p ^ (m + 1) := Nat.pow_pos (by have := hp.1; omega)
    have hself : p ^ (m + 1) > 0 ∧ p ^ (m + 1) % p ^ (m + 1) = 0 := ⟨hpos_succ, Nat.mod_self _⟩
    simp only [hself, and_self, ↓reduceIte]
    have hlt_pow : p ^ m < p ^ (m + 1) := pow_lt_pow_right hp.1 (Nat.lt_succ_self m)
    -- Every divisor `d < p^(m+1)` of `p^(m+1)` actually satisfies `d ≤ p^m` and `d ∣ p^m`
    have hext :
        sumL (List.range (p ^ m + 1)) (fun d => if d > 0 ∧ p ^ (m + 1) % d = 0 then (1 : Int) else 0) =
        sumL (List.range (p ^ (m + 1))) (fun d => if d > 0 ∧ p ^ (m + 1) % d = 0 then (1 : Int) else 0) := by
      apply sumL_range_extend (p ^ m + 1) (p ^ (m + 1)) (by omega)
      intro d hd1 hd2
      by_cases hcond : d > 0 ∧ p ^ (m + 1) % d = 0
      · have hdvd : d ∣ p ^ (m + 1) := Nat.dvd_of_mod_eq_zero hcond.2
        have ⟨j, hjm1, hdj⟩ := dvd_prime_pow_eq_pow hp (m + 1) d hdvd
        rcases Nat.eq_or_lt_of_le hjm1 with rfl | hjm
        · omega
        · have hle : p ^ j ≤ p ^ m := pow_le_pow_right (by have := hp.1; omega) (by omega)
          omega
      · simp [hcond]
    rw [← hext]
    have hcongr :
        sumL (List.range (p ^ m + 1)) (fun d => if d > 0 ∧ p ^ (m + 1) % d = 0 then (1 : Int) else 0) =
        sumL (List.range (p ^ m + 1)) (fun d => if d > 0 ∧ p ^ m % d = 0 then (1 : Int) else 0) := by
      apply sumL_congr; intro d hd
      have hd_le : d ≤ p ^ m := by have := List.mem_range.mp hd; omega
      by_cases hd0 : d = 0
      · subst hd0; simp
      · have hdpos : 0 < d := by omega
        have hiff : p ^ (m + 1) % d = 0 ↔ p ^ m % d = 0 := by
          constructor
          · intro hmod
            have hdvd : d ∣ p ^ (m + 1) := Nat.dvd_of_mod_eq_zero hmod
            have ⟨j, hjm1, hdj⟩ := dvd_prime_pow_eq_pow hp (m + 1) d hdvd
            rcases Nat.eq_or_lt_of_le hjm1 with rfl | hjm
            · omega
            · exact Nat.mod_eq_zero_of_dvd (by rw [hdj]; exact pow_dvd_pow_of_le p (by omega))
          · intro hmod
            have hdvd : d ∣ p ^ m := Nat.dvd_of_mod_eq_zero hmod
            exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (pow_dvd_pow_of_le p (Nat.le_succ m)))
        by_cases h2 : p ^ m % d = 0
        · have h1 : p ^ (m + 1) % d = 0 := hiff.mpr h2
          simp [hdpos, h1, h2]
        · have h1 : p ^ (m + 1) % d ≠ 0 := fun h => h2 (hiff.mp h)
          simp [hdpos, h1, h2]
    rw [hcongr, ih]
    simp only [Int.natCast_add, Int.natCast_one]
    omega

/-! ### 2. Main Theorem 1: The Bilinear Jump Theorem -/

/-- **The Bilinear Jump Master Theorem**:
    For EVERY finite level `m ≥ 2` and EVERY prime `p`:
    1. Every `m`-free linear divisibility observable `d` is completely blind to `(p^(m-1), p^m)`;
    2. Yet the SINGLE fixed bilinear convolution observable `τ = ζ * ζ` (`divCount`)
       strictly separates `p^(m-1)` and `p^m` with exact unit gap `1` for ALL `m ≥ 2` at once! -/
theorem bilinear_tau_jumps_infinite_mFree_hierarchy {m p : Nat} (hm : 2 ≤ m) (hp : IsPrime p) :
    (∀ d, IsMFree m d → (d ∣ p ^ m ↔ d ∣ p ^ (m - 1))) ∧
    divCount (p ^ m) - divCount (p ^ (m - 1)) = 1 ∧
    divCount (p ^ m) ≠ divCount (p ^ (m - 1)) := by
  have hblind : ∀ d, IsMFree m d → (d ∣ p ^ m ↔ d ∣ p ^ (m - 1)) :=
    fun d hd => mFree_dvd_prime_pow_iff hm hp (by omega) hd
  have h1 := divCount_prime_pow hp m
  have h2 := divCount_prime_pow hp (m - 1)
  have hsub : ((m - 1 : Nat) : Int) + 1 = (m : Int) := by omega
  refine ⟨hblind, ?_, ?_⟩ <;> omega

/-! ### 3. Main Theorem 2: Quadratic-Moment Asymmetric Jump Over Arbitrary Linear Aliases -/

/-- Add a unit impulse `+1` at index `i` of a distribution `v : List Int`. -/
def addUnit : List Int → Nat → List Int
  | [], _ => []
  | x :: xs, 0 => (x + 1) :: xs
  | x :: xs, i + 1 => x :: addUnit xs i

/-- Quadratic moment `Q(v) = ∑ v_k²`. -/
def quadMoment (v : List Int) : Int :=
  sumL v (fun x => x * x)

/-- Exact quadratic-moment increment under a unit impulse at index `i < v.length`:
    `Q(addUnit v i) = Q(v) + 2 * v[i] + 1`. -/
theorem quadMoment_addUnit (v : List Int) :
    ∀ (i : Nat) (hi : i < v.length),
      quadMoment (addUnit v i) = quadMoment v + 2 * v[i] + 1 := by
  induction v with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [addUnit, quadMoment, sumL_cons, List.getElem_cons_zero]
      grind
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [addUnit, quadMoment, sumL_cons, List.getElem_cons_succ]
      have hrec := ih k (by omega)
      unfold quadMoment at hrec
      omega

/-- **Quadratic-Moment Asymmetric Jump Theorem**:
    For ANY background distribution `v` and ANY two indices `i, j < v.length`:
      `quadMoment (addUnit v i) - quadMoment (addUnit v j) = 2 * (v[i] - v[j])`.
    Thus, whenever `v[i] ≠ v[j]`, the SINGLE fixed degree-2 quadratic moment strictly
    separates `addUnit v i` from `addUnit v j`, regardless of how large the linear
    aliasing kernel containing `e_i - e_j` is! -/
theorem quad_moment_asymmetric_jump (v : List Int) (i j : Nat)
    (hi : i < v.length) (hj : j < v.length) :
    quadMoment (addUnit v i) - quadMoment (addUnit v j) = 2 * (v[i] - v[j]) := by
  rw [quadMoment_addUnit v i hi, quadMoment_addUnit v j hj]
  omega

theorem quad_moment_separates_of_asymmetric (v : List Int) (i j : Nat)
    (hi : i < v.length) (hj : j < v.length) (hne : v[i] ≠ v[j]) :
    quadMoment (addUnit v i) ≠ quadMoment (addUnit v j) := by
  have h := quad_moment_asymmetric_jump v i j hi hj
  omega

end ParityTools.BilinearJump

#print axioms ParityTools.BilinearJump.divCount_prime_pow
#print axioms ParityTools.BilinearJump.bilinear_tau_jumps_infinite_mFree_hierarchy
#print axioms ParityTools.BilinearJump.quad_moment_asymmetric_jump
#print axioms ParityTools.BilinearJump.quad_moment_separates_of_asymmetric
