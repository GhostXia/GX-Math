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
  4. `paired_alias_survives` gives a finite obstruction on mixtures. Paired blocks
     annihilate all squarefree and prime-power rows and the first K divisor-count
     moments. Each additional divisibility row detects at most one block from
     pairwise coprime cofactors. The existence of prime windows containing the
     support uses Lê–Wolf, Theorem 4, outside this dependency-free file.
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

private theorem coprime_of_prime_not_dvd {p a : Nat} (hp : IsPrime p) (ha : ¬p ∣ a) :
    Nat.Coprime p a := by
  have hdvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  have hdvd_a : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
  have hpos : 0 < Nat.gcd p a := Nat.gcd_pos_of_pos_left a (by have := hp.1; omega)
  have hle : Nat.gcd p a ≤ p := Nat.le_of_dvd (by have := hp.1; omega) hdvd_p
  by_cases heq : Nat.gcd p a = p
  · rw [heq] at hdvd_a; exact False.elim (ha hdvd_a)
  · by_cases h1 : Nat.gcd p a = 1
    · exact h1
    · exact False.elim (hp.2 (Nat.gcd p a) (by omega) (by omega) hdvd_p)

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((coprime_of_prime_not_dvd hp ha).dvd_of_dvd_mul_left h)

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

private def divisors (n : Nat) : List Nat :=
  (List.range (n+1)).filter fun d => decide (0 < d ∧ n % d = 0)

private theorem count_length (n : Nat) : divCount n = ((divisors n).length : Int) := by
  unfold divCount divisors
  generalize List.range (n+1) = l
  induction l with
  | nil => rfl
  | cons d l ih =>
    by_cases h : 0 < d ∧ n % d = 0 <;> simp [List.filter, h, sumL_cons, ih, Int.add_comm]

private theorem mem_divisors {n d : Nat} (hn : 0 < n) : d ∈ divisors n ↔ d ∣ n := by
  simp only [divisors, List.mem_filter, List.mem_range, decide_eq_true_eq, ← Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun h => h.2.2, fun hd =>
    ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hd), Nat.pos_of_dvd_of_pos hd hn, hd⟩⟩

private theorem nodup_divisors (n : Nat) : (divisors n).Nodup :=
  List.Pairwise.filter _ List.nodup_range

/-- Divisors of p^(i+1)*b split into divisors of b and p times a divisor of p^i*b.
    No primality or squarefreeness assumption on the cofactor b is needed. -/
theorem divCount_prime_pow_mul {p b : Nat} (hp : IsPrime p) (hb : 0 < b)
    (hpb : ¬ p ∣ b) (i : Nat) :
    divCount (p ^ i * b) = ((i : Int) + 1) * divCount b := by
  have hp0 : 0 < p := by have := hp.1; omega
  induction i with
  | zero => simp
  | succ i ih =>
    let m := p ^ i * b
    have hm : 0 < m := Nat.mul_pos (Nat.pow_pos hp0) hb
    have hpM : 0 < p * m := Nat.mul_pos hp0 hm
    have hnd : (divisors b ++ (divisors m).map (p * ·)).Nodup := by
      refine List.nodup_append.mpr ⟨nodup_divisors _, ?_, ?_⟩
      · exact List.Pairwise.map _ (fun _ _ h heq => h (Nat.mul_left_cancel hp0 heq)) (nodup_divisors m)
      · intro d hd z hz heq
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hz
        subst d
        exact hpb (Nat.dvd_trans (Nat.dvd_mul_right p e) ((mem_divisors hb).mp hd))
    have perm : (divisors (p*m)).Perm (divisors b ++ (divisors m).map (p * ·)) := by
      apply (List.perm_ext_iff_of_nodup (nodup_divisors _) hnd).mpr
      intro d
      rw [mem_divisors hpM, List.mem_append, mem_divisors hb, List.mem_map]
      constructor
      · intro hd
        by_cases h : p ∣ d
        · obtain ⟨e, rfl⟩ := h
          exact Or.inr ⟨e, (mem_divisors hm).mpr (Nat.dvd_of_mul_dvd_mul_left hp0 hd), rfl⟩
        · left
          have hc := (coprime_of_prime_not_dvd hp h).symm
          exact (hc.pow_right i).dvd_of_dvd_mul_left (hc.dvd_of_dvd_mul_left hd)
      · rintro (h | ⟨e, he, rfl⟩)
        · exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd h _) _
        · exact (Nat.mul_dvd_mul_iff_left hp0).mpr ((mem_divisors hm).mp he)
    have step : divCount (p*m) = divCount b + divCount m := by
      simp only [count_length, perm.length_eq, List.length_append, List.length_map, Int.natCast_add]
    change divCount m = _ at ih
    rw [Nat.pow_succ', Nat.mul_assoc, step, ih, Int.natCast_succ]
    simp only [Int.add_mul, Int.one_mul]
    omega

theorem divCount_prime_pow {p : Nat} (hp : IsPrime p) :
    ∀ k : Nat, divCount (p ^ k) = (k : Int) + 1 := by
  intro k
  have h : divCount 1 = 1 := by decide
  simpa [h] using divCount_prime_pow_mul hp (b := 1) (by decide)
    (fun hd => by have := Nat.eq_one_of_dvd_one hd; have := hp.1; omega) k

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

/-! ### 4. Signed binary witnesses for a fixed list of divisor-count moments -/

/-- Successive differences with strides 1, 2, 4, ... . Each index below 2^k
    occurs once, with sign given by the parity of its binary digit sum. -/
def block : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | k+1, f => block k (fun i => f i - f (i + 2^k))

private theorem block_congr (k : Nat) {f g : Nat → Int}
    (h : ∀ i, i < 2^k → f i = g i) : block k f = block k g := by
  induction k generalizing f g with
  | zero => exact h 0 (by decide)
  | succ k ih =>
    simp only [Nat.pow_succ] at h
    apply ih
    intro i hi
    rw [h i (by omega), h (i + 2^k) (by omega)]

private theorem block_sub (k : Nat) (f g : Nat → Int) :
    block k (fun i => f i - g i) = block k f - block k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [block]
    rw [← ih]
    apply block_congr
    intros
    omega

private theorem sumL_pair (xs : List Nat) (f g : Nat → Int) (a : Nat) :
    sumL xs f + sumL (xs.map (a + ·)) g = sumL xs (fun i => f i + g (a+i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumL_cons]; omega

/-- The block uses only unit signs on distinct indices. This is stronger than
    an integer vector with unrestricted multiplicities. -/
theorem block_unit_signs (k : Nat) :
    ∃ s : Nat → Int, (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ f, block k f = sumL (List.range (2^k)) (fun i => s i * f i) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩
    intro f
    simp [block, List.range_succ, sumL_cons, sumL_nil]
  | succ k ih =>
    obtain ⟨s, hs, hsum⟩ := ih
    refine ⟨fun i => if i < 2^k then s i else -s (i-2^k), ?_, ?_⟩
    · intro i
      dsimp only
      split
      · exact hs i
      · rcases hs (i-2^k) with h | h <;> simp [h]
    · intro f
      rw [block, hsum, Nat.pow_succ, Nat.mul_two, List.range_add, sumL_append, sumL_pair]
      apply sumL_congr
      intro i hi
      have hlt := List.mem_range.mp hi
      have hge : ¬2^k + i < 2^k := by omega
      simp only [hlt, hge, ↓reduceIte, Nat.add_sub_cancel_left, Int.neg_mul, Int.mul_sub]
      rw [Nat.add_comm i]
      omega

/-- All k-fold differences vanish. -/
private def Vanishes : Nat → (Nat → Int) → Prop
  | 0, f => ∀ i, f i = 0
  | k+1, f => ∀ h, Vanishes k (fun i => f i - f (i+h))

private theorem vanish_const (k : Nat) (c : Int) : Vanishes (k+1) (fun _ => c) := by
  induction k generalizing c with
  | zero => intro h i; simp
  | succ k ih => intro h; exact ih (c-c)

private theorem vanish_sub_mul {k : Nat} {f g : Nat → Int}
    (hf : Vanishes k f) (hg : Vanishes k g) (c : Int) :
    Vanishes k (fun i => f i - c * g i) := by
  induction k generalizing f g with
  | zero =>
    simp only [Vanishes] at *
    intro i
    simp [hf i, hg i]
  | succ k ih =>
    intro h
    have eq : (fun i => f i - c * g i - (f (i+h) - c * g (i+h))) =
        (fun i => f i - f (i+h) - c * (g i - g (i+h))) := by
      funext i
      rw [Int.mul_sub]
      omega
    rw [eq]
    exact ih (hf h) (hg h)

private theorem vanish_affine_mul {k : Nat} {f : Nat → Int} (hf : Vanishes k f) (a b : Int) :
    Vanishes (k+1) (fun i => (a * (i : Int) + b) * f i) := by
  induction k generalizing f b with
  | zero =>
    intro h i
    simp only [Vanishes] at hf
    simp [hf]
  | succ k ih =>
    intro h
    have eq : (fun i : Nat => (a * (i : Int) + b) * f i -
          (a * ((i+h : Nat) : Int) + b) * f (i+h)) =
        (fun i : Nat => (a * (i : Int) + (b + a * h)) * (f i - f (i+h)) -
          (a * h) * f i) := by
      funext i
      simp only [Int.natCast_add, Int.mul_sub, Int.mul_add, Int.add_mul]
      omega
    rw [eq]
    exact vanish_sub_mul (ih (hf h) (b + a * h)) hf _

private theorem vanish_pow {j k : Nat} (hj : j ≤ k) (a b : Int) :
    Vanishes (k+1) (fun i : Nat => (a * (i : Int) + b) ^ j) := by
  induction j generalizing k with
  | zero => simpa only [Int.pow_zero] using vanish_const k 1
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [Int.pow_succ']
      exact vanish_affine_mul (ih (by omega : j ≤ k)) a b

private theorem block_zero {k : Nat} {f : Nat → Int} (hf : Vanishes k f) : block k f = 0 := by
  induction k generalizing f with
  | zero => exact hf 0
  | succ k ih => exact ih (hf (2^k))

/-- Evaluate a row on paired powers and their multiples by b. -/
def pairedGap (K p b : Nat) (row : Nat → Int) : Int :=
  block (K+1) fun i => row (p^(i+1)) - row (p^(i+1)*b)

/-- All the first K divisor-count moments cancel, even when b is composite. -/
theorem paired_moments_zero {p b K j : Nat} (hp : IsPrime p)
    (hb : 0 < b) (hpb : ¬p ∣ b) (hj : j ≤ K) :
    pairedGap K p b (fun x => divCount x ^ j) = 0 := by
  unfold pairedGap
  rw [block_sub]
  have h₁ := block_zero (vanish_pow hj 1 2)
  have h₂ := block_zero (vanish_pow hj (divCount b) (2 * divCount b))
  have hcount (i : Nat) : divCount (p^(i+1)*b) =
      divCount b * (i : Int) + 2 * divCount b := by
    rw [divCount_prime_pow_mul hp hb hpb, Int.natCast_succ, Int.mul_comm (divCount b)]
    simp only [Int.add_mul, Int.one_mul, Int.two_mul]
    omega
  simp only [divCount_prime_pow hp, Int.natCast_succ, Int.add_assoc, hcount]
  simp only [Int.one_mul] at h₁
  rw [h₂, Int.sub_zero]
  exact h₁

def divRow (d x : Nat) : Int := if d ∣ x then 1 else 0

private theorem small_power_dvd {p d : Nat} (hp : IsPrime p) (hd : ¬ p^2 ∣ d)
    (i b : Nat) : d ∣ p^(i+1)*b ↔ d ∣ p*b := by
  constructor
  · intro h
    obtain ⟨a, c, ha, hc, rfl⟩ := Nat.dvd_mul.mp h
    obtain ⟨j, _, rfl⟩ := dvd_prime_pow_eq_pow hp _ _ ha
    have hj : j ≤ 1 := by
      by_cases hj : j ≤ 1
      · exact hj
      · exact False.elim (hd (Nat.dvd_mul_right_of_dvd (pow_dvd_pow_of_le p (by omega : 2 ≤ j)) c))
    have hdiv := pow_dvd_pow_of_le p hj
    rw [Nat.pow_one] at hdiv
    exact Nat.mul_dvd_mul hdiv hc
  · intro h
    have hdiv := pow_dvd_pow_of_le p (by omega : 1 ≤ i+1)
    rw [Nat.pow_one] at hdiv
    exact Nat.dvd_trans h (Nat.mul_dvd_mul hdiv (Nat.dvd_refl b))

/-- A separating modulus has to contain p². -/
theorem paired_gap_needs_square {p d : Nat} (hp : IsPrime p) (K b : Nat)
    (hd : ¬ p^2 ∣ d) : pairedGap K p b (divRow d) = 0 := by
  have pure (i : Nat) : d ∣ p^(i+1) ↔ d ∣ p := by simpa using small_power_dvd hp hd i 1
  unfold pairedGap divRow
  simp only [pure, small_power_dvd hp hd]
  exact block_zero (vanish_const _ _)

private theorem pure_divisor_gap {p d b e : Nat} (hp : IsPrime p)
    (hpb : ¬p ∣ b) (hd : d ∣ p^e) (K : Nat) :
    pairedGap K p b (divRow d) = 0 := by
  obtain ⟨j, _, rfl⟩ := dvd_prime_pow_eq_pow hp _ _ hd
  have hc := (coprime_of_prime_not_dvd hp hpb).pow_left j
  have iff_dvd (x : Nat) : p^j ∣ x*b ↔ p^j ∣ x :=
    ⟨hc.dvd_of_dvd_mul_right, fun h => Nat.dvd_mul_right_of_dvd h b⟩
  unfold pairedGap divRow
  simp only [iff_dvd, Int.sub_self]
  exact block_zero (vanish_const _ _)

/-- The witness survives every squarefree row and even every pure prime power. -/
theorem paired_baseline_zero {p b d : Nat} (hp : IsPrime p) (hpb : ¬p ∣ b) (K : Nat)
    (hd : IsMFree 2 d ∨ ∃ q e : Nat, IsPrime q ∧ d = q^e) :
    pairedGap K p b (divRow d) = 0 := by
  rcases hd with h | ⟨q, e, hq, rfl⟩
  · exact paired_gap_needs_square hp _ _ (h.2 p hp)
  · by_cases h : p^2 ∣ q^e
    · have hpq := prime_dvd_of_dvd_pow hp e (Nat.dvd_trans (by simpa [Nat.pow_succ] using Nat.dvd_mul_right p p : p ∣ p^2) h)
      have := prime_eq_of_dvd hp hq hpq
      subst q
      exact pure_divisor_gap hp hpb (Nat.dvd_refl _) _
    · exact paired_gap_needs_square hp _ _ h

private theorem detecting_divides {p b d K : Nat} (h : pairedGap K p b (divRow d) ≠ 0) :
    d ∣ p^(2^(K+1))*b := by
  by_cases hdiv : d ∣ p^(2^(K+1))*b
  · exact hdiv
  · apply False.elim
    apply h
    refine Eq.trans (block_congr (K+1) (g := fun _ => 0) ?_) (block_zero (vanish_const _ _))
    intro i hi
    have ha : ¬d ∣ p^(i+1)*b := fun hx =>
      hdiv (Nat.dvd_trans hx (Nat.mul_dvd_mul (pow_dvd_pow_of_le p hi) (Nat.dvd_refl b)))
    have hb : ¬d ∣ p^(i+1) := fun hx => ha (Nat.dvd_mul_right_of_dvd hx b)
    simp [divRow, ha, hb]

/-- Coprime cofactors have disjoint sets of separating divisibility rows. -/
theorem one_row_at_most_one {p b c d K : Nat} (hp : IsPrime p) (hpb : ¬p ∣ b)
    (hbc : Nat.Coprime b c) (h : pairedGap K p b (divRow d) ≠ 0) :
    pairedGap K p c (divRow d) = 0 := by
  by_cases hc : pairedGap K p c (divRow d) = 0
  · exact hc
  · have hd := Nat.dvd_gcd (detecting_divides h) (detecting_divides hc)
    rw [Nat.gcd_mul_left, hbc.gcd_eq_one, Nat.mul_one] at hd
    exact False.elim (h (pure_divisor_gap hp hpb hd K))

private theorem block_spike (k : Nat) :
    block k (fun i => if i = 0 then 1 else 0) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [block]
    refine Eq.trans (block_congr k ?_) ih
    intro i _
    simp

open Classical in
noncomputable def primeRow (x : Nat) : Int := if IsPrime x then 1 else 0

/-- Only the coordinate p contributes to the prime target. -/
theorem paired_target_one {p b : Nat} (hp : IsPrime p) (hb : 1 < b) (K : Nat) :
    pairedGap K p b primeRow = 1 := by
  have hp1 := hp.1
  have composite (x : Nat) (hx : 1 < x) : ¬IsPrime (p*x) := by
    intro h
    have hlt : p < p*x := by simpa using Nat.mul_lt_mul_of_pos_left hx (by omega : 0 < p)
    exact h.2 p (by omega) hlt (Nat.dvd_mul_right p x)
  refine Eq.trans (block_congr (K+1) ?_) (block_spike (K+1))
  intro i _
  have hpow : 1 ≤ p^i := Nat.pow_pos (by omega)
  have hx : 1 < p^i*b := Nat.lt_of_lt_of_le hb (Nat.le_mul_of_pos_left b hpow)
  rw [Nat.pow_succ', Nat.mul_assoc]
  have h := composite _ hx
  cases i with
  | zero => simp [primeRow, hp, composite b hb]
  | succ i =>
    have hn := composite (p^(i+1)) (by simpa using pow_lt_pow_right hp.1 (by omega : 0 < i+1))
    simp only [primeRow, hn, h, ↓reduceIte, Int.sub_zero, Nat.succ_ne_zero]

private theorem keep_all_but_one {p : Nat} (hp : IsPrime p) (K d : Nat)
    (bs : List Nat) (hc : bs.Pairwise Nat.Coprime) (hn : ∀ b ∈ bs, ¬p ∣ b) :
    bs.length ≤ (bs.filter fun b => decide (pairedGap K p b (divRow d) = 0)).length + 1 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hc
    by_cases h : pairedGap K p b (divRow d) = 0
    · have := ih htail (fun c hmem => hn c (List.mem_cons_of_mem _ hmem))
      simp only [List.filter_cons, decide_eq_true h, ↓reduceIte, List.length_cons]
      omega
    · have hall : (bs.filter fun c => decide (pairedGap K p c (divRow d) = 0)) = bs := by
        apply List.filter_eq_self.mpr
        intro c hmem
        exact decide_eq_true (one_row_at_most_one hp (hn b (by simp)) (hhead c hmem) h)
      simp only [List.filter_cons, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, hall]
      exact Nat.le_refl _

/-- A list of fewer additional divisibility rows than coprime cofactors leaves
    one gap intact. The statement is finite and needs no prime-pattern axiom. -/
theorem paired_alias_survives {p : Nat} (hp : IsPrime p) (K : Nat)
    (bs rows : List Nat) (hc : bs.Pairwise Nat.Coprime)
    (hb : ∀ b ∈ bs, 1 < b ∧ ¬p ∣ b) (hlt : rows.length < bs.length) :
    ∃ b ∈ bs, pairedGap K p b primeRow = 1 ∧
      (∀ j ≤ K, pairedGap K p b (fun x => divCount x ^ j) = 0) ∧
      (∀ d, IsMFree 2 d ∨ (∃ q e : Nat, IsPrime q ∧ d = q^e) ∨ d ∈ rows →
        pairedGap K p b (divRow d) = 0) := by
  induction rows generalizing bs with
  | nil =>
    cases bs with
    | nil => simp at hlt
    | cons b bs =>
      have ⟨hbig, hnp⟩ := hb b (by simp)
      refine ⟨b, by simp, paired_target_one hp hbig K, ?_, ?_⟩
      · exact fun _ hj => paired_moments_zero hp (by omega) hnp hj
      · intro d hd
        exact paired_baseline_zero hp hnp K (by simpa using hd)
  | cons d ds ih =>
    let keep := fun b => decide (pairedGap K p b (divRow d) = 0)
    have hlen : ds.length < (bs.filter keep).length := by
      have h : bs.length ≤ (bs.filter keep).length + 1 :=
        keep_all_but_one hp K d bs hc (fun b h => (hb b h).2)
      rw [List.length_cons] at hlt
      omega
    obtain ⟨b, hmem, ht, hm, hv⟩ := ih _ (hc.filter keep)
      (fun b h => hb b (List.mem_filter.mp h).1) hlen
    obtain ⟨hbs, hk⟩ := List.mem_filter.mp hmem
    refine ⟨b, hbs, ht, hm, ?_⟩
    intro e he
    rcases he with h | h | h
    · exact hv e (Or.inl h)
    · exact hv e (Or.inr (Or.inl h))
    · rcases List.mem_cons.mp h with rfl | h
      · exact of_decide_eq_true hk
      · exact hv e (Or.inr (Or.inr h))

end ParityTools.BilinearJump

#print axioms ParityTools.BilinearJump.divCount_prime_pow
#print axioms ParityTools.BilinearJump.bilinear_tau_jumps_infinite_mFree_hierarchy
#print axioms ParityTools.BilinearJump.quad_moment_asymmetric_jump
#print axioms ParityTools.BilinearJump.quad_moment_separates_of_asymmetric
#print axioms ParityTools.BilinearJump.divCount_prime_pow_mul
#print axioms ParityTools.BilinearJump.paired_moments_zero
#print axioms ParityTools.BilinearJump.paired_gap_needs_square
#print axioms ParityTools.BilinearJump.paired_baseline_zero
#print axioms ParityTools.BilinearJump.one_row_at_most_one
#print axioms ParityTools.BilinearJump.paired_target_one
#print axioms ParityTools.BilinearJump.block_unit_signs
#print axioms ParityTools.BilinearJump.paired_alias_survives
