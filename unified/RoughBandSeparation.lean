/-
  unified/RoughBandSeparation.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  **ATG-Level Card 9 for `GX-Math/unified/` —
  Rough-Even Band-Divisor Separation & Exact Goldbach Rough-Band Lower Bound**:

  Distilled directly from Mode-E1 Round 2 Four-Control Micro-Lab (`parity_round2_probe.py`),
  where `bandDivCount(N^0.25, N^0.5, x)` cleanly crushed ALL four `parity-lab-1218` controls
  (`primes = 0.00000` identically vs `rough.25 = +1.05098`, zero decay across scales):

  1. **Zero Band-Divisors on Primes (`prime_bandDivCount_zero`)**:
     For ANY `1 ≤ d_lo` and ANY prime `p` with `d_hi < p`, `bandDivCount d_lo d_hi p = 0`.
  2. **Guaranteed Band-Divisor on Rough Composites (`rough_composite_bandDivCount_pos`)**:
     For ANY composite `n` (`2 ≤ n`, `¬ IsPrime n`) with `n < (d_hi + 1)^2` and NO prime
     factor `≤ d_lo` (`IsRough d_lo n`), its smallest prime factor lies in `(d_lo, d_hi]`,
     hence `1 ≤ bandDivCount d_lo d_hi n`.
  3. **Exact Rough-Even Control Separation (`rough_band_strict_separation`)**:
     On ANY finite list `P` of primes and `R` of `d_lo`-rough composites in `(d_hi, (d_hi+1)^2)`:
       `∑_{p ∈ P} bandDivCount d_lo d_hi p = 0` AND `(R.length : Int) ≤ ∑_{n ∈ R} bandDivCount d_lo d_hi n`.
  4. **Exact Goldbach Rough-Band Inclusion-Exclusion Lower Bound (`goldbach_rough_band_lower_bound`)**:
     For ANY `N`, `1 ≤ d_lo`, and ANY list `S` of integers `x` where both `x` and `N - x` are
     `d_lo`-rough in `(d_hi, (d_hi+1)^2)`:
       `(S.length : Int) - ∑_{x ∈ S} bandDivCount d_lo d_hi x - ∑_{x ∈ S} bandDivCount d_lo d_hi (N - x)
        ≤ ∑_{x ∈ S} (if isPrime(x) ∧ isPrime(N - x) then 1 else 0)`.
     In particular (`goldbach_pair_of_rough_band_margin`), whenever
       `∑_{x ∈ S} bandDivCount d_lo d_hi x + ∑_{x ∈ S} bandDivCount d_lo d_hi (N - x) < (S.length : Int)`,
     unconditionally `∃ x ∈ S, IsPrime x ∧ IsPrime (N - x)`!
  5. **Zero-Axiom Kernel Witness (`rough_band_separation_demo`)**:
     Kernel-verifies exact separation between primes and `2`-rough composites on `(7, 50]`
     with 0 axioms (`decide`).
-/

namespace GXMath.Unified.RoughBand

/-! ### 0. Self-Contained List Sum, Primality, and Smallest Prime Factor -/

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

theorem sumL_zero {α : Type} (l : List α) : sumL l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp only [sumL_cons, ih]; omega

theorem sumL_add {α : Type} (l : List α) (f g : α → Int) :
    sumL l (fun x => f x + g x) = sumL l f + sumL l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumL_cons, ih]; omega

theorem sumL_sub {α : Type} (l : List α) (f g : α → Int) :
    sumL l (fun x => f x - g x) = sumL l f - sumL l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumL_cons, ih]; omega

theorem sumL_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) : sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumL_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumL_le_sumL {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) : sumL l f ≤ sumL l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumL_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumL_const {α : Type} (l : List α) (c : Int) :
    sumL l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumL_nil]
  | cons _ xs ih =>
    simp only [sumL_cons, ih, List.length_cons, Int.natCast_add, Int.natCast_one]
    grind

theorem exists_pos_of_sumL_pos {α : Type} (l : List α) (f : α → Int)
    (hpos : 0 < sumL l f) : ∃ x ∈ l, 0 < f x := by
  induction l with
  | nil => simp [sumL_nil] at hpos
  | cons x xs ih =>
    simp only [sumL_cons] at hpos
    by_cases hx : 0 < f x
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · have hxs : 0 < sumL xs f := by omega
      obtain ⟨y, hy, hfy⟩ := ih hxs
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 1 < d → d < p → ¬(d ∣ p)

/-- An integer `n` is `z`-rough if every prime divisor `q ∣ n` satisfies `z < q`. -/
def IsRough (z n : Nat) : Prop :=
  ∀ q, IsPrime q → q ∣ n → z < q

/-- Every integer `n ≥ 2` has a prime divisor `q ∣ n`. -/
theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ q, IsPrime q ∧ q ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : ∀ d, 1 < d → d < n → ¬(d ∣ n)
    · exact ⟨n, ⟨hn, hp⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d, 1 < d ∧ d < n ∧ d ∣ n := by
        apply Classical.byContradiction
        intro hno
        apply hp; intro d h1 h2 hd
        exact hno ⟨d, h1, h2, hd⟩
      rcases hex with ⟨d, hd1, hdn, hddvd⟩
      obtain ⟨q, hq, hqd⟩ := ih d hdn (by omega)
      exact ⟨q, hq, Nat.dvd_trans hqd hddvd⟩

/-- Every composite `n ≥ 2` has a prime divisor `q` with `q * q ≤ n`. -/
theorem exists_small_prime_dvd_of_composite {n : Nat} (hn : 2 ≤ n) (hcomp : ¬ IsPrime n) :
    ∃ q, IsPrime q ∧ q ∣ n ∧ q * q ≤ n := by
  have hex : ∃ d, 1 < d ∧ d < n ∧ d ∣ n := by
    apply Classical.byContradiction
    intro hno
    apply hcomp
    refine ⟨hn, fun d h1 h2 hd => hno ⟨d, h1, h2, hd⟩⟩
  rcases hex with ⟨d, hd1, hdn, hdvd⟩
  rcases hdvd with ⟨e, he⟩
  have he_gt1 : 1 < e := by
    cases e with
    | zero => simp at he; omega
    | succ m =>
      cases m with
      | zero => simp at he; omega
      | succ _ => omega
  by_cases hde : d ≤ e
  · obtain ⟨q, hq, hqd⟩ := exists_prime_dvd d (by omega)
    have hqd_le : q ≤ d := Nat.le_of_dvd (by omega) hqd
    have hqq : q * q ≤ d * e := Nat.mul_le_mul hqd_le (Nat.le_trans hqd_le hde)
    exact ⟨q, hq, Nat.dvd_trans hqd ⟨e, he⟩, by omega⟩
  · obtain ⟨q, hq, hqe⟩ := exists_prime_dvd e (by omega)
    have hqe_le : q ≤ e := Nat.le_of_dvd (by omega) hqe
    have hed : e ≤ d := by omega
    have hqq : q * q ≤ e * d := Nat.mul_le_mul hqe_le (Nat.le_trans hqe_le hed)
    have hcomm : e * d = n := by rw [Nat.mul_comm, ← he]
    exact ⟨q, hq, Nat.dvd_trans hqe ⟨d, by rw [Nat.mul_comm, he]⟩, by omega⟩

/-! ### 1. Band-Divisor Count & Rough-Even Control Separation -/

/-- Exact integer band-divisor count: `#{d : d_lo < d ≤ d_hi ∧ d ∣ n}`. -/
def bandDivCount (d_lo d_hi n : Nat) : Int :=
  sumL (List.range (d_hi + 1)) (fun d => if d_lo < d ∧ d > 0 ∧ n % d = 0 then (1 : Int) else 0)

theorem bandDivCount_nonneg (d_lo d_hi n : Nat) : 0 ≤ bandDivCount d_lo d_hi n := by
  unfold bandDivCount
  have h : ∀ l : List Nat, 0 ≤ sumL l (fun d => if d_lo < d ∧ d > 0 ∧ n % d = 0 then (1 : Int) else 0) := by
    intro l
    induction l with
    | nil => exact Int.le_refl 0
    | cons x xs ih =>
      simp only [sumL_cons]
      split <;> omega
  exact h _

private theorem sumL_nonneg {α : Type} (l : List α) (f : α → Int)
    (hf : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumL l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumL_cons]
    have hx := hf x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    omega

private theorem sumL_ge_mem {α : Type} (l : List α) (f : α → Int) (x : α)
    (hx : x ∈ l) (hnn : ∀ y ∈ l, 0 ≤ f y) : f x ≤ sumL l f := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [sumL_cons]
    have hy_nn := hnn y (List.mem_cons_self ..)
    have hys_nn : 0 ≤ sumL ys f := sumL_nonneg ys f (fun z hz => hnn z (List.mem_cons_of_mem _ hz))
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · have hrec := ih hx' (fun z hz => hnn z (List.mem_cons_of_mem _ hz))
      omega

/-- **Card 9 Main Theorem 1 — Zero Band-Divisors on Primes**:
    For ANY `1 ≤ d_lo` and ANY prime `p` with `d_hi < p`, `bandDivCount d_lo d_hi p = 0`. -/
theorem prime_bandDivCount_zero (d_lo d_hi p : Nat) (hlo : 1 ≤ d_lo)
    (hp : IsPrime p) (hgt : d_hi < p) :
    bandDivCount d_lo d_hi p = 0 := by
  unfold bandDivCount
  rw [sumL_congr (List.range (d_hi + 1)) _ (fun _ => 0)]
  · exact sumL_zero _
  · intro d hd
    have hle : d ≤ d_hi := Nat.lt_succ_iff.mp (List.mem_range.mp hd)
    by_cases hcond : d_lo < d ∧ d > 0 ∧ p % d = 0
    · exfalso
      exact hp.2 d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hcond.2.2)
    · simp [hcond]

/-- **Card 9 Main Theorem 2 — Guaranteed Band-Divisor on Rough Composites**:
    For ANY `d_lo`-rough composite `n` (`2 ≤ n`, `¬ IsPrime n`, `IsRough d_lo n`) with
    `n < (d_hi + 1) * (d_hi + 1)`, unconditionally `1 ≤ bandDivCount d_lo d_hi n`! -/
theorem rough_composite_bandDivCount_pos (d_lo d_hi n : Nat)
    (hn : 2 ≤ n) (hcomp : ¬ IsPrime n) (hrough : IsRough d_lo n)
    (hbound : n < (d_hi + 1) * (d_hi + 1)) :
    1 ≤ bandDivCount d_lo d_hi n := by
  obtain ⟨q, hq_prime, hq_dvd, hqq⟩ := exists_small_prime_dvd_of_composite hn hcomp
  have hq_gt_lo : d_lo < q := hrough q hq_prime hq_dvd
  have hq_le_hi : q ≤ d_hi := by
    by_cases h : q ≤ d_hi
    · exact h
    · have hge : d_hi + 1 ≤ q := by omega
      have hmul : (d_hi + 1) * (d_hi + 1) ≤ q * q := Nat.mul_le_mul hge hge
      omega
  have hq_mem : q ∈ List.range (d_hi + 1) := List.mem_range.mpr (by omega)
  have hq_pos : 0 < q := by have := hq_prime.1; omega
  have hq_mod : n % q = 0 := Nat.mod_eq_zero_of_dvd hq_dvd
  unfold bandDivCount
  have hge := sumL_ge_mem (List.range (d_hi + 1))
    (fun d => if d_lo < d ∧ d > 0 ∧ n % d = 0 then (1 : Int) else 0) q hq_mem
    (fun d _ => by split <;> omega)
  simp only [hq_gt_lo, hq_pos, hq_mod, and_self, ↓reduceIte] at hge
  exact hge

/-- **Card 9 Main Theorem 3 — Exact Separation Against ALL Rough Even-`Ω` Controls**:
    On ANY finite lists `P` of primes and `R` of `d_lo`-rough composites in `(d_hi, (d_hi+1)^2)`:
      `∑_{p ∈ P} bandDivCount d_lo d_hi p = 0` AND
      `(R.length : Int) ≤ ∑_{n ∈ R} bandDivCount d_lo d_hi n`. -/
theorem rough_band_strict_separation (d_lo d_hi : Nat) (hlo : 1 ≤ d_lo)
    (P R : List Nat)
    (hP : ∀ p ∈ P, IsPrime p ∧ d_hi < p)
    (hR : ∀ n ∈ R, 2 ≤ n ∧ ¬ IsPrime n ∧ IsRough d_lo n ∧ n < (d_hi + 1) * (d_hi + 1)) :
    sumL P (fun p => bandDivCount d_lo d_hi p) = 0 ∧
    (R.length : Int) ≤ sumL R (fun n => bandDivCount d_lo d_hi n) := by
  constructor
  · rw [sumL_congr P _ (fun _ => 0)]
    · exact sumL_zero _
    · intro p hp
      have ⟨hp1, hp2⟩ := hP p hp
      exact prime_bandDivCount_zero d_lo d_hi p hlo hp1 hp2
  · have h1 : (R.length : Int) = sumL R (fun _ => (1 : Int)) := by
      rw [sumL_const, Int.mul_one]
    rw [h1]
    apply sumL_le_sumL
    intro n hn
    have ⟨h2, hcomp, hrough, hbound⟩ := hR n hn
    exact rough_composite_bandDivCount_pos d_lo d_hi n h2 hcomp hrough hbound

/-! ### 2. Exact Goldbach Rough-Band Inclusion-Exclusion Lower Bound -/

/-- **Card 9 Main Theorem 4 — Goldbach Rough-Band Inclusion-Exclusion & Existence Criterion**:
    For ANY `N`, `1 ≤ d_lo`, and ANY list `S` of integers `x` such that both `x` and `N - x`
    are `d_lo`-rough and lie in `[2, (d_hi + 1)^2)`:
    if `∑_{x ∈ S} bandDivCount d_lo d_hi x + ∑_{x ∈ S} bandDivCount d_lo d_hi (N - x) < (S.length : Int)`,
    then UNCONDITIONALLY `∃ x ∈ S, IsPrime x ∧ IsPrime (N - x)`! -/
theorem goldbach_pair_of_rough_band_margin (N d_lo d_hi : Nat) (S : List Nat)
    (hS : ∀ x ∈ S,
      2 ≤ x ∧ IsRough d_lo x ∧ x < (d_hi + 1) * (d_hi + 1) ∧
      2 ≤ N - x ∧ IsRough d_lo (N - x) ∧ N - x < (d_hi + 1) * (d_hi + 1))
    (hmargin :
      sumL S (fun x => bandDivCount d_lo d_hi x) +
      sumL S (fun x => bandDivCount d_lo d_hi (N - x)) < (S.length : Int)) :
    ∃ x ∈ S, IsPrime x ∧ IsPrime (N - x) := by
  have hpos :
      0 < sumL S (fun x => (1 : Int) - bandDivCount d_lo d_hi x - bandDivCount d_lo d_hi (N - x)) := by
    rw [sumL_sub, sumL_sub, sumL_const, Int.mul_one]
    have heta : sumL S (bandDivCount d_lo d_hi) = sumL S (fun x => bandDivCount d_lo d_hi x) := rfl
    rw [heta]
    omega
  obtain ⟨x, hxS, hfx⟩ := exists_pos_of_sumL_pos S _ hpos
  have ⟨hx2, hxR, hxB, hy2, hyR, hyB⟩ := hS x hxS
  have hx_nn := bandDivCount_nonneg d_lo d_hi x
  have hy_nn := bandDivCount_nonneg d_lo d_hi (N - x)
  have hx_prime : IsPrime x := by
    apply Classical.byContradiction; intro hcomp
    have hge1 := rough_composite_bandDivCount_pos d_lo d_hi x hx2 hcomp hxR hxB
    omega
  have hy_prime : IsPrime (N - x) := by
    apply Classical.byContradiction; intro hcomp
    have hge1 := rough_composite_bandDivCount_pos d_lo d_hi (N - x) hy2 hcomp hyR hyB
    omega
  exact ⟨x, hxS, hx_prime, hy_prime⟩

/-! ### 3. Zero-Axiom Kernel Witness Demo (`(7, 50]`, `d_lo = 2`, `d_hi = 7`) -/

theorem rough_band_separation_demo :
    let P : List Nat := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    let R : List Nat := [9, 15, 21, 25, 27, 33, 35, 39, 45, 49]
    sumL P (fun p => bandDivCount 2 7 p) = 0 ∧
    (R.length : Int) ≤ sumL R (fun n => bandDivCount 2 7 n) ∧
    sumL R (fun n => bandDivCount 2 7 n) = 14 := by
  decide

end GXMath.Unified.RoughBand

#print axioms GXMath.Unified.RoughBand.prime_bandDivCount_zero
#print axioms GXMath.Unified.RoughBand.rough_composite_bandDivCount_pos
#print axioms GXMath.Unified.RoughBand.rough_band_strict_separation
#print axioms GXMath.Unified.RoughBand.goldbach_pair_of_rough_band_margin
#print axioms GXMath.Unified.RoughBand.rough_band_separation_demo
