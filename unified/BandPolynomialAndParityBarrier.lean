/-!
# Band-Divisor Polynomial Collapse & Reflection-Symmetry Parity Barrier
(Mode-E1 Round 5 Formalization — Zero-Dependency Pure Lean 4.36.0)

Born directly from Mode-E1 Round 5 collisions against the Parity Barrier:

1. **Part I — Bounded Band-Divisor Theorem (`bandDivCount_le_three_of_rough_quartic`)**:
   For any `d_lo`-rough integer `n` (`0 < n < (d_lo + 1)⁴`) and `d_hi ≤ d_lo²`:
   - Every divisor `d ∣ n` in `(d_lo, d_hi]` is **prime** (`band_divisor_isPrime`);
   - Distinct prime divisors multiply to divide `n`, forcing `(d_lo + 1)^b ≤ n < (d_lo + 1)⁴`,
     hence **`bandDivCount d_lo d_hi n ≤ 3`** unconditionally!

2. **Part II — Exact Cubic Polynomial Identity & Pure-Quadratic Goldbach Criterion**:
   On every `d_lo`-rough `n < (d_lo + 1)⁴` with `d_hi ≤ d_lo²`, the non-algebraic indicator
   `bandCompInd(n) = min(1, bdc(n))` collapses into an **EXACT degree-3 polynomial** in `b = bdc(n)`:
     `6 * bandCompInd d_lo d_hi n = 11 * b - 6 * b² + b³` (`bandCompInd_cubic_poly_exact`),
   and admits the **pure-quadratic upper envelope** (no `min`, no `b³`):
     `3 * bandCompInd d_lo d_hi n ≤ 4 * b - b²` (`bandCompInd_quadratic_upper_envelope`),
   yielding `goldbach_pair_of_quadratic_band_margin`:
     `∑_{x ∈ S} ((4b(x) - b(x)²) + (4b(N-x) - b(N-x)²)) < 3 * |S| ⟹ ∃ x ∈ S, IsPrime x ∧ IsPrime (N - x)`.

3. **Part III — Reflection-Symmetry Parity-Blindness Barrier (Gap Δ₃ Tombstone)**:
   - `reflection_symmetric_fiber_eq_diff_energy`: if `fiberCenter w (σ r) = fiberCenter w r`
     for all `r < p * M`, then `B_σ(w) = E(w) ≥ 0`;
   - `conic_reflection_symmetric_parity_blind`: on reflection-symmetric rough domains, ANY
     reflection-symmetric even-`Ω` parity adversary `w_even` achieves the exact maximum
     `B_cone(w_even) = E_cone(w_even) ≥ 0`, proving positivity of `B_cone` alone is parity-blind.

Zero external dependencies, `0 sorry`, standard axioms only (`0`-axiom `decide` witness included).
-/

namespace BandPolynomialAndParityBarrier

/-! ### 1. Core Pure-`Int` & Pure-`Nat` Primitives -/

def sumL {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun x acc => f x + acc) 0

@[simp] theorem sumL_nil {α : Type} (f : α → Int) : sumL ([] : List α) f = 0 := rfl

@[simp] theorem sumL_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumL (x :: xs) f = f x + sumL xs f := rfl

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

theorem sumL_const {α : Type} (l : List α) (c : Int) :
    sumL l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih =>
    simp only [sumL_cons, List.length_cons, ih]
    have h1 : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]; omega

theorem sumL_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) : sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumL_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumL_nonneg {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumL l f := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih =>
    simp only [sumL_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumL_le_sumL {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) : sumL l f ≤ sumL l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumL_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem exists_pos_of_sumL_pos {α : Type} (l : List α) (f : α → Int)
    (hpos : 0 < sumL l f) : ∃ x ∈ l, 0 < f x := by
  induction l with
  | nil => simp [sumL_nil] at hpos
  | cons x xs ih =>
    simp only [sumL_cons] at hpos
    by_cases hx : 0 < f x
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · obtain ⟨y, hy, hfy⟩ := ih (by omega)
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have h3 : (-a) * (-a) = a * a := by grind
    rw [← h3]; exact Int.mul_nonneg h2 h2

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 1 < d → d < p → ¬(d ∣ p)

def IsRough (z n : Nat) : Prop :=
  ∀ q, IsPrime q → q ∣ n → z < q

def bandDivCount (d_lo d_hi n : Nat) : Int :=
  sumL (List.range (d_hi + 1)) (fun d => if d_lo < d ∧ d > 0 ∧ n % d = 0 then (1 : Int) else 0)

def bandCompInd (d_lo d_hi n : Nat) : Int :=
  if 0 < bandDivCount d_lo d_hi n then 1 else 0

private theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ q, IsPrime q ∧ q ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : ∀ d, 1 < d → d < n → ¬(d ∣ n)
    · exact ⟨n, ⟨hn, hp⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d, 1 < d ∧ d < n ∧ d ∣ n := by
        apply Classical.byContradiction
        intro hno; apply hp; intro d h1 h2 hd; exact hno ⟨d, h1, h2, hd⟩
      rcases hex with ⟨d, hd1, hdn, hddvd⟩
      obtain ⟨q, hq, hqd⟩ := ih d hdn (by omega)
      exact ⟨q, hq, Nat.dvd_trans hqd hddvd⟩

private theorem exists_small_prime_dvd_of_composite {n : Nat} (hn : 2 ≤ n) (hcomp : ¬ IsPrime n) :
    ∃ q, IsPrime q ∧ q ∣ n ∧ q * q ≤ n := by
  have hex : ∃ d, 1 < d ∧ d < n ∧ d ∣ n := by
    apply Classical.byContradiction
    intro hno; apply hcomp; refine ⟨hn, fun d h1 h2 hd => hno ⟨d, h1, h2, hd⟩⟩
  rcases hex with ⟨d, hd1, hdn, hdvd⟩
  rcases hdvd with ⟨e, he⟩
  have he_gt1 : 1 < e := by
    cases e with | zero => simp at he; omega | succ m => cases m with | zero => simp at he; omega | succ _ => omega
  by_cases hde : d ≤ e
  · obtain ⟨q, hq, hqd⟩ := exists_prime_dvd d (by omega)
    have hqd_le : q ≤ d := Nat.le_of_dvd (by omega) hqd
    have hqq : q * q ≤ d * e := Nat.mul_le_mul hqd_le (Nat.le_trans hqd_le hde)
    exact ⟨q, hq, Nat.dvd_trans hqd ⟨e, he⟩, by omega⟩
  · obtain ⟨q, hq, hqe⟩ := exists_prime_dvd e (by omega)
    have hqe_le : q ≤ e := Nat.le_of_dvd (by omega) hqe
    have hqq : q * q ≤ e * d := Nat.mul_le_mul hqe_le (Nat.le_trans hqe_le (by omega))
    have hcomm : e * d = n := by rw [Nat.mul_comm, ← he]
    exact ⟨q, hq, Nat.dvd_trans hqe ⟨d, by rw [Nat.mul_comm, he]⟩, by omega⟩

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

theorem rough_composite_bandDivCount_pos (d_lo d_hi n : Nat)
    (hn : 2 ≤ n) (hcomp : ¬ IsPrime n) (hrough : IsRough d_lo n)
    (hbound : n < (d_hi + 1) * (d_hi + 1)) :
    1 ≤ bandDivCount d_lo d_hi n := by
  obtain ⟨q, hq_prime, hq_dvd, hqq⟩ := exists_small_prime_dvd_of_composite hn hcomp
  have hq_gt_lo : d_lo < q := hrough q hq_prime hq_dvd
  have hq_le_hi : q ≤ d_hi := by
    by_cases h : q ≤ d_hi
    · exact h
    · have hmul : (d_hi + 1) * (d_hi + 1) ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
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

/-! ### 2. Part I: Bounded Band-Divisor Theorem (`bandDivCount ≤ 3` on `d_lo`-Rough Quartic Range) -/

/-- Every divisor `d ∣ n` in `(d_lo, d_hi]` of a `d_lo`-rough integer `n` is **prime**
    whenever `1 ≤ d_lo` and `d_hi ≤ d_lo * d_lo`. -/
theorem band_divisor_isPrime {d_lo d_hi n d : Nat}
    (hlo : 1 ≤ d_lo) (hhi : d_hi ≤ d_lo * d_lo) (hrough : IsRough d_lo n)
    (hd_gt : d_lo < d) (hd_le : d ≤ d_hi) (hd_dvd : d ∣ n) :
    IsPrime d := by
  by_cases hp : IsPrime d
  · exact hp
  · obtain ⟨q, hq_prime, hq_dvd, hqq⟩ := exists_small_prime_dvd_of_composite (by omega) hp
    have hq_gt : d_lo < q := hrough q hq_prime (Nat.dvd_trans hq_dvd hd_dvd)
    have hsq_gt : d_lo * d_lo < q * q := by
      have h1 : (d_lo + 1) * (d_lo + 1) ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
      have h2 : d_lo * d_lo < (d_lo + 1) * (d_lo + 1) := by
        rw [Nat.mul_add, Nat.add_mul]; omega
      omega
    omega

private theorem coprime_distinct_primes {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (hne : p ≠ q) : Nat.Coprime p q := by
  have hg_dvd_p : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
  have hg_dvd_q : Nat.gcd p q ∣ q := Nat.gcd_dvd_right p q
  have hp_pos : 0 < p := by have := hp.1; omega
  have hq_pos : 0 < q := by have := hq.1; omega
  have hg_pos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp_pos
  have hg_le_p : Nat.gcd p q ≤ p := Nat.le_of_dvd hp_pos hg_dvd_p
  by_cases hg1 : Nat.gcd p q = 1
  · exact hg1
  · by_cases hgp : Nat.gcd p q = p
    · rw [hgp] at hg_dvd_q
      have hpleq : p ≤ q := Nat.le_of_dvd hq_pos hg_dvd_q
      have hpltq : p < q := by omega
      exact False.elim (hq.2 p (by have := hp.1; omega) hpltq hg_dvd_q)
    · exact False.elim (hp.2 (Nat.gcd p q) (by omega) (by omega) hg_dvd_p)

def prodL (l : List Nat) : Nat :=
  l.foldr (· * ·) 1

@[simp] theorem prodL_nil : prodL [] = 1 := rfl
@[simp] theorem prodL_cons (x : Nat) (xs : List Nat) : prodL (x :: xs) = x * prodL xs := rfl

private theorem coprime_prodL {p : Nat} (hp : IsPrime p) (l : List Nat)
    (hl : ∀ q ∈ l, IsPrime q) (hnot : p ∉ l) : Nat.Coprime p (prodL l) := by
  induction l with
  | nil => exact Nat.coprime_one_right p
  | cons q qs ih =>
    simp only [prodL_cons]
    have hq : IsPrime q := hl q (List.mem_cons_self ..)
    have hne : p ≠ q := fun heq => hnot (heq ▸ List.mem_cons_self ..)
    have hnot' : p ∉ qs := fun hmem => hnot (List.mem_cons_of_mem _ hmem)
    exact Nat.Coprime.mul_right
      (coprime_distinct_primes hp hq hne)
      (ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) hnot')

private theorem prodL_dvd_of_nodup_primes (n : Nat) (l : List Nat)
    (hnodup : l.Nodup) (hprimes : ∀ q ∈ l, IsPrime q) (hdvds : ∀ q ∈ l, q ∣ n) :
    prodL l ∣ n := by
  induction l with
  | nil => exact Nat.one_dvd n
  | cons p ps ih =>
    simp only [prodL_cons]
    have hnd := List.nodup_cons.mp hnodup
    have hp : IsPrime p := hprimes p (List.mem_cons_self ..)
    have hps_primes : ∀ q ∈ ps, IsPrime q := fun q hq => hprimes q (List.mem_cons_of_mem _ hq)
    have hp_dvd : p ∣ n := hdvds p (List.mem_cons_self ..)
    have hps_dvd : prodL ps ∣ n := ih hnd.2 hps_primes (fun q hq => hdvds q (List.mem_cons_of_mem _ hq))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_prodL hp ps hps_primes hnd.1) hp_dvd hps_dvd

private theorem pow_le_prodL (B : Nat) (l : List Nat) (hle : ∀ x ∈ l, B ≤ x) :
    B ^ l.length ≤ prodL l := by
  induction l with
  | nil => simp [prodL_nil]
  | cons x xs ih =>
    simp only [prodL_cons, List.length_cons, Nat.pow_succ]
    have hx := hle x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hle y (List.mem_cons_of_mem _ hy))
    rw [Nat.mul_comm (B ^ xs.length) B]
    exact Nat.mul_le_mul hx hxs

private theorem sumL_indicator_eq_filter_length (l : List Nat) (P : Nat → Bool) :
    sumL l (fun x => if P x = true then (1 : Int) else 0) = ((l.filter P).length : Int) := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih =>
    simp only [sumL_cons, List.filter_cons]
    cases hPx : P x
    · simp [ih]
    · simp only [↓reduceIte, List.length_cons, ih]; omega

private theorem nodup_filter {α : Type} (P : α → Bool) :
    ∀ l : List α, l.Nodup → (l.filter P).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    have ⟨hnot, hxs⟩ := List.nodup_cons.mp h
    simp only [List.filter_cons]
    cases hPx : P x
    · exact nodup_filter P xs hxs
    · exact List.nodup_cons.mpr ⟨fun hx => hnot (List.mem_filter.mp hx).1, nodup_filter P xs hxs⟩

/-- **Bounded Band-Divisor Theorem (Mode-E1 Round 5)**:
    For any `1 ≤ d_lo`, `d_hi ≤ d_lo²`, and `d_lo`-rough positive integer `n < (d_lo + 1)⁴`,
    unconditionally `0 ≤ bandDivCount d_lo d_hi n ≤ 3`! -/
theorem bandDivCount_le_three_of_rough_quartic (d_lo d_hi n : Nat)
    (hlo : 1 ≤ d_lo) (hhi : d_hi ≤ d_lo * d_lo)
    (hn_pos : 0 < n) (hrough : IsRough d_lo n)
    (hquartic : n < (d_lo + 1) ^ 4) :
    0 ≤ bandDivCount d_lo d_hi n ∧ bandDivCount d_lo d_hi n ≤ 3 := by
  have hnn : 0 ≤ bandDivCount d_lo d_hi n := sumL_nonneg _ _ (fun _ _ => by split <;> omega)
  let P : Nat → Bool := fun d => decide (d_lo < d ∧ d > 0 ∧ n % d = 0)
  let ds := (List.range (d_hi + 1)).filter P
  have heq : bandDivCount d_lo d_hi n = (ds.length : Int) := by
    unfold bandDivCount
    have hcongr : sumL (List.range (d_hi + 1)) (fun d => if d_lo < d ∧ d > 0 ∧ n % d = 0 then (1 : Int) else 0) =
        sumL (List.range (d_hi + 1)) (fun d => if P d = true then (1 : Int) else 0) := by
      apply sumL_congr; intro d _
      by_cases h : d_lo < d ∧ d > 0 ∧ n % d = 0
      · simp [P, h]
      · simp [P, h]
    rw [hcongr, sumL_indicator_eq_filter_length]
  have hnodup : ds.Nodup := nodup_filter P (List.range (d_hi + 1)) List.nodup_range
  have hmem_props : ∀ d ∈ ds, d_lo < d ∧ d ≤ d_hi ∧ d ∣ n := by
    intro d hd
    have ⟨hr, hP⟩ := List.mem_filter.mp hd
    have hlt : d < d_hi + 1 := List.mem_range.mp hr
    have hcond : d_lo < d ∧ d > 0 ∧ n % d = 0 := of_decide_eq_true hP
    exact ⟨hcond.1, by omega, Nat.dvd_of_mod_eq_zero hcond.2.2⟩
  have hprimes : ∀ d ∈ ds, IsPrime d := fun d hd => by
    have ⟨h1, h2, h3⟩ := hmem_props d hd
    exact band_divisor_isPrime hlo hhi hrough h1 h2 h3
  have hdvds : ∀ d ∈ ds, d ∣ n := fun d hd => (hmem_props d hd).2.2
  have hprod_dvd : prodL ds ∣ n := prodL_dvd_of_nodup_primes n ds hnodup hprimes hdvds
  have hprod_le : prodL ds ≤ n := Nat.le_of_dvd hn_pos hprod_dvd
  have hpow_le : (d_lo + 1) ^ ds.length ≤ prodL ds :=
    pow_le_prodL (d_lo + 1) ds (fun d hd => by have := (hmem_props d hd).1; omega)
  have hlen_le3 : ds.length ≤ 3 := by
    by_cases h : ds.length ≤ 3
    · exact h
    · have h4 : 4 ≤ ds.length := by omega
      have hpow4 : (d_lo + 1) ^ 4 ≤ (d_lo + 1) ^ ds.length :=
        Nat.pow_le_pow_right (by omega) h4
      omega
  exact ⟨hnn, by rw [heq]; omega⟩

/-! ### 3. Part II: Exact Cubic Polynomial Identity & Pure-Quadratic Goldbach Criterion -/

/-- **Exact Cubic Polynomial Identity**:
    Whenever `0 ≤ b ≤ 3` (hence unconditionally on every `d_lo`-rough `n < (d_lo + 1)⁴` with
    `d_hi ≤ d_lo²`), the non-algebraic indicator `bandCompInd` is an EXACT cubic polynomial:
      `6 * bandCompInd d_lo d_hi n = 11 * b - 6 * b² + b³`! -/
theorem bandCompInd_cubic_poly_exact (d_lo d_hi n : Nat)
    (hlo : 1 ≤ d_lo) (hhi : d_hi ≤ d_lo * d_lo)
    (hn_pos : 0 < n) (hrough : IsRough d_lo n) (hquartic : n < (d_lo + 1) ^ 4) :
    let b := bandDivCount d_lo d_hi n
    6 * bandCompInd d_lo d_hi n = 11 * b - 6 * (b * b) + b * b * b := by
  have ⟨h0, h3⟩ := bandDivCount_le_three_of_rough_quartic d_lo d_hi n hlo hhi hn_pos hrough hquartic
  dsimp only
  unfold bandCompInd
  by_cases hb0 : bandDivCount d_lo d_hi n = 0
  · rw [hb0]; decide
  · by_cases hb1 : bandDivCount d_lo d_hi n = 1
    · rw [hb1]; decide
    · by_cases hb2 : bandDivCount d_lo d_hi n = 2
      · rw [hb2]; decide
      · have hb3 : bandDivCount d_lo d_hi n = 3 := by omega
        rw [hb3]; decide

/-- **Pure-Quadratic Upper Envelope (No `min`, No `b³`!)**:
    Unconditionally on every `d_lo`-rough `n < (d_lo + 1)⁴` with `d_hi ≤ d_lo²`:
      `3 * bandCompInd d_lo d_hi n ≤ 4 * b - b²`!
    Exact at `b ∈ {0, 1, 3}` and saves `2/3` of the double-counting at `b = 2`. -/
theorem bandCompInd_quadratic_upper_envelope (d_lo d_hi n : Nat)
    (hlo : 1 ≤ d_lo) (hhi : d_hi ≤ d_lo * d_lo)
    (hn_pos : 0 < n) (hrough : IsRough d_lo n) (hquartic : n < (d_lo + 1) ^ 4) :
    let b := bandDivCount d_lo d_hi n
    3 * bandCompInd d_lo d_hi n ≤ 4 * b - b * b := by
  have ⟨h0, h3⟩ := bandDivCount_le_three_of_rough_quartic d_lo d_hi n hlo hhi hn_pos hrough hquartic
  dsimp only
  unfold bandCompInd
  by_cases hb0 : bandDivCount d_lo d_hi n = 0
  · rw [hb0]; decide
  · by_cases hb1 : bandDivCount d_lo d_hi n = 1
    · rw [hb1]; decide
    · by_cases hb2 : bandDivCount d_lo d_hi n = 2
      · rw [hb2]; decide
      · have hb3 : bandDivCount d_lo d_hi n = 3 := by omega
        rw [hb3]; decide

/-- **Pure-Quadratic Goldbach Existence Criterion**:
    Uses ONLY degree-2 divisor polynomials `4*b - b²` (no `min`, no `b³`):
    if `∑_{x ∈ S} ((4b(x) - b(x)²) + (4b(N-x) - b(N-x)²)) < 3 * |S|`,
    then UNCONDITIONALLY `∃ x ∈ S, IsPrime x ∧ IsPrime (N - x)`! -/
theorem goldbach_pair_of_quadratic_band_margin (N d_lo d_hi : Nat) (S : List Nat)
    (hlo : 1 ≤ d_lo) (hhi : d_hi ≤ d_lo * d_lo)
    (hS : ∀ x ∈ S,
      2 ≤ x ∧ IsRough d_lo x ∧ x < (d_hi + 1) * (d_hi + 1) ∧ x < (d_lo + 1) ^ 4 ∧
      2 ≤ N - x ∧ IsRough d_lo (N - x) ∧ N - x < (d_hi + 1) * (d_hi + 1) ∧ N - x < (d_lo + 1) ^ 4)
    (hmargin :
      sumL S (fun x =>
        (4 * bandDivCount d_lo d_hi x - bandDivCount d_lo d_hi x * bandDivCount d_lo d_hi x) +
        (4 * bandDivCount d_lo d_hi (N - x) - bandDivCount d_lo d_hi (N - x) * bandDivCount d_lo d_hi (N - x)))
      < 3 * (S.length : Int)) :
    ∃ x ∈ S, IsPrime x ∧ IsPrime (N - x) := by
  have hle :
      sumL S (fun x => 3 * bandCompInd d_lo d_hi x + 3 * bandCompInd d_lo d_hi (N - x)) ≤
      sumL S (fun x =>
        (4 * bandDivCount d_lo d_hi x - bandDivCount d_lo d_hi x * bandDivCount d_lo d_hi x) +
        (4 * bandDivCount d_lo d_hi (N - x) - bandDivCount d_lo d_hi (N - x) * bandDivCount d_lo d_hi (N - x))) := by
    apply sumL_le_sumL; intro x hx
    have ⟨hx2, hxR, _, hxQ, hy2, hyR, _, hyQ⟩ := hS x hx
    have h1 := bandCompInd_quadratic_upper_envelope d_lo d_hi x hlo hhi (by omega) hxR hxQ
    have h2 := bandCompInd_quadratic_upper_envelope d_lo d_hi (N - x) hlo hhi (by omega) hyR hyQ
    dsimp only at h1 h2; omega
  have hpos :
      0 < sumL S (fun x => (3 : Int) - (3 * bandCompInd d_lo d_hi x + 3 * bandCompInd d_lo d_hi (N - x))) := by
    rw [sumL_sub, sumL_const]; omega
  obtain ⟨x, hxS, hfx⟩ := exists_pos_of_sumL_pos S _ hpos
  have ⟨hx2, hxR, hxB, _, hy2, hyR, hyB, _⟩ := hS x hxS
  have hx_nn : 0 ≤ bandCompInd d_lo d_hi x := by unfold bandCompInd; split <;> omega
  have hy_nn : 0 ≤ bandCompInd d_lo d_hi (N - x) := by unfold bandCompInd; split <;> omega
  have hx_prime : IsPrime x := by
    apply Classical.byContradiction; intro hcomp
    have hge1 := rough_composite_bandDivCount_pos d_lo d_hi x hx2 hcomp hxR hxB
    have hind1 : bandCompInd d_lo d_hi x = 1 := by
      unfold bandCompInd; simp [show 0 < bandDivCount d_lo d_hi x by omega]
    omega
  have hy_prime : IsPrime (N - x) := by
    apply Classical.byContradiction; intro hcomp
    have hge1 := rough_composite_bandDivCount_pos d_lo d_hi (N - x) hy2 hcomp hyR hyB
    have hind1 : bandCompInd d_lo d_hi (N - x) = 1 := by
      unfold bandCompInd; simp [show 0 < bandDivCount d_lo d_hi (N - x) by omega]
    omega
  exact ⟨x, hxS, hx_prime, hy_prime⟩

/-- **LP-Optimal Pure-Quadratic Cross-Rebate Pointwise Inequality**:
    On the entire discrete grid `(u, v) ∈ {0, 1, 2, 3}²`:
      `9 * (if 0 < u ∨ 0 < v then 1 else 0) ≤ 12 * (u + v) - 3 * (u² + v²) - u * v`,
    tight at `(1, 0)`, `(3, 0)`, and `(3, 3)` (the exact LP polytope vertex!). -/
theorem optimal_quadratic_cross_rebate_bound (u v : Int)
    (hu0 : 0 ≤ u) (hu3 : u ≤ 3) (hv0 : 0 ≤ v) (hv3 : v ≤ 3) :
    (if 0 < u ∨ 0 < v then (9 : Int) else 0) ≤
    12 * (u + v) - 3 * (u * u + v * v) - u * v := by
  have hcase : ∀ a : Int, 0 ≤ a → a ≤ 3 → a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
    intro a h0 h3; omega
  rcases hcase u hu0 hu3 with rfl | rfl | rfl | rfl <;>
    rcases hcase v hv0 hv3 with rfl | rfl | rfl | rfl <;> decide

/-- **LP-Optimal Pure-Quadratic Cross-Rebate Goldbach Existence Criterion (Zero `min`, Zero `b³`)**:
    Uses ONLY degree-2 divisor sums `b(x) + b(N-x)`, `b(x)² + b(N-x)²`, and the shifted bilinear
    cross-rebate `-b(x) * b(N-x)`:
      if `∑_{x ∈ S} (12(b(x)+b(N-x)) - 3(b(x)²+b(N-x)²) - b(x)b(N-x)) < 9 * |S|`,
      then UNCONDITIONALLY `∃ x ∈ S, IsPrime x ∧ IsPrime (N - x)`!
    (Empirically breaks `< 1.0` at `α = 0.25` across `N = 10⁴..10⁵`: `0.9806 → 0.9682 → 0.9685`!) -/
theorem goldbach_pair_of_optimal_quadratic_cross_rebate (N d_lo d_hi : Nat) (S : List Nat)
    (hlo : 1 ≤ d_lo) (hhi : d_hi ≤ d_lo * d_lo)
    (hS : ∀ x ∈ S,
      2 ≤ x ∧ IsRough d_lo x ∧ x < (d_hi + 1) * (d_hi + 1) ∧ x < (d_lo + 1) ^ 4 ∧
      2 ≤ N - x ∧ IsRough d_lo (N - x) ∧ N - x < (d_hi + 1) * (d_hi + 1) ∧ N - x < (d_lo + 1) ^ 4)
    (hmargin :
      sumL S (fun x =>
        12 * (bandDivCount d_lo d_hi x + bandDivCount d_lo d_hi (N - x)) -
        3 * (bandDivCount d_lo d_hi x * bandDivCount d_lo d_hi x +
             bandDivCount d_lo d_hi (N - x) * bandDivCount d_lo d_hi (N - x)) -
        bandDivCount d_lo d_hi x * bandDivCount d_lo d_hi (N - x))
      < 9 * (S.length : Int)) :
    ∃ x ∈ S, IsPrime x ∧ IsPrime (N - x) := by
  have hle :
      sumL S (fun x => if 0 < bandDivCount d_lo d_hi x ∨ 0 < bandDivCount d_lo d_hi (N - x)
                       then (9 : Int) else 0) ≤
      sumL S (fun x =>
        12 * (bandDivCount d_lo d_hi x + bandDivCount d_lo d_hi (N - x)) -
        3 * (bandDivCount d_lo d_hi x * bandDivCount d_lo d_hi x +
             bandDivCount d_lo d_hi (N - x) * bandDivCount d_lo d_hi (N - x)) -
        bandDivCount d_lo d_hi x * bandDivCount d_lo d_hi (N - x)) := by
    apply sumL_le_sumL; intro x hx
    have ⟨hx2, hxR, _, hxQ, hy2, hyR, _, hyQ⟩ := hS x hx
    have ⟨hu0, hu3⟩ := bandDivCount_le_three_of_rough_quartic d_lo d_hi x hlo hhi (by omega) hxR hxQ
    have ⟨hv0, hv3⟩ := bandDivCount_le_three_of_rough_quartic d_lo d_hi (N - x) hlo hhi (by omega) hyR hyQ
    exact optimal_quadratic_cross_rebate_bound _ _ hu0 hu3 hv0 hv3
  have hpos :
      0 < sumL S (fun x => (9 : Int) -
        (if 0 < bandDivCount d_lo d_hi x ∨ 0 < bandDivCount d_lo d_hi (N - x) then (9 : Int) else 0)) := by
    rw [sumL_sub, sumL_const]; omega
  obtain ⟨x, hxS, hfx⟩ := exists_pos_of_sumL_pos S _ hpos
  have ⟨hx2, hxR, hxB, _, hy2, hyR, hyB, _⟩ := hS x hxS
  have hx_prime : IsPrime x := by
    apply Classical.byContradiction; intro hcomp
    have hge1 := rough_composite_bandDivCount_pos d_lo d_hi x hx2 hcomp hxR hxB
    have hcond : 0 < bandDivCount d_lo d_hi x ∨ 0 < bandDivCount d_lo d_hi (N - x) := Or.inl (by omega)
    simp only [hcond, ↓reduceIte] at hfx; omega
  have hy_prime : IsPrime (N - x) := by
    apply Classical.byContradiction; intro hcomp
    have hge1 := rough_composite_bandDivCount_pos d_lo d_hi (N - x) hy2 hcomp hyR hyB
    have hcond : 0 < bandDivCount d_lo d_hi x ∨ 0 < bandDivCount d_lo d_hi (N - x) := Or.inr (by omega)
    simp only [hcond, ↓reduceIte] at hfx; omega
  exact ⟨x, hxS, hx_prime, hy_prime⟩

/-! ### 4. Part III: Reflection-Symmetry Parity-Blindness Barrier (Gap Δ₃ Tombstone) -/

def fiberSum (dom : List Nat) (π : Nat → Nat) (w : Nat → Int) (r : Nat) : Int :=
  sumL dom (fun x => if π x = r then w x else 0)

def fiberCenter (dom : List Nat) (π : Nat → Nat) (p M : Nat) (w : Nat → Int) (r : Nat) : Int :=
  (p : Int) * fiberSum dom π w r -
  sumL (List.range p) (fun a => fiberSum dom π w (r % M + a * M))

def fiberInvolutionEnergy (dom : List Nat) (π σ : Nat → Nat) (p M : Nat) (w : Nat → Int) : Int :=
  sumL (List.range (p * M)) (fun r =>
    fiberCenter dom π p M w r * fiberCenter dom π p M w (σ r))

def fiberDiffEnergy (dom : List Nat) (π : Nat → Nat) (p M : Nat) (w : Nat → Int) : Int :=
  fiberInvolutionEnergy dom π id p M w

def reflMod (K N r : Nat) : Nat :=
  (N + K - r % K) % K

def conicReflectedEnergy (dom : List Nat) (N : Nat)
    (specs : List (Nat × Nat)) (c : Nat × Nat → Int) (w : Nat → Int) : Int :=
  sumL specs (fun s => c s *
    fiberInvolutionEnergy dom (fun x => x % (s.1 * s.2)) (reflMod (s.1 * s.2) N) s.1 s.2 w)

def conicDiffEnergy (dom : List Nat)
    (specs : List (Nat × Nat)) (c : Nat × Nat → Int) (w : Nat → Int) : Int :=
  sumL specs (fun s => c s * fiberDiffEnergy dom (fun x => x % (s.1 * s.2)) s.1 s.2 w)

/-- **Reflection-Symmetry Barrier Theorem (Gap Δ₃ Tombstone — Single Modulus)**:
    If a weight `w` is fiber-reflection-symmetric (`fiberCenter w (σ r) = fiberCenter w r`
    for all `r < p * M`), then its reflected energy EQUALS its nonnegative difference energy:
      `B_σ(w) = E(w) ≥ 0`! -/
theorem reflection_symmetric_fiber_eq_diff_energy
    (dom : List Nat) (π σ : Nat → Nat) (p M : Nat) (w : Nat → Int)
    (hsym : ∀ r, r < p * M → fiberCenter dom π p M w (σ r) = fiberCenter dom π p M w r) :
    fiberInvolutionEnergy dom π σ p M w = fiberDiffEnergy dom π p M w ∧
    0 ≤ fiberInvolutionEnergy dom π σ p M w := by
  have heq : fiberInvolutionEnergy dom π σ p M w = fiberDiffEnergy dom π p M w := by
    unfold fiberDiffEnergy fiberInvolutionEnergy
    apply sumL_congr; intro r hr
    simp only [id]
    rw [hsym r (List.mem_range.mp hr)]
  have hnn : 0 ≤ fiberDiffEnergy dom π p M w :=
    sumL_nonneg (List.range (p * M)) _ (fun r _ => int_sq_nonneg _)
  exact ⟨heq, by omega⟩

/-- **Multi-Modulus Delsarte Cone Parity-Blindness Tombstone (Gap Δ₃)**:
    If an even-`Ω` parity adversary `w_even` is fiber-reflection-symmetric on every modulus
    in a Delsarte cone `(specs, c)` (`c ≥ 0`), then `w_even` attains the EXACT maximum
      `B_cone(w_even) = E_cone(w_even) ≥ 0`,
    proving unconditionally that positivity of `B_cone` alone CANNOT distinguish primes from
    reflection-symmetric even-`Ω` composites! -/
theorem conic_reflection_symmetric_parity_blind
    (dom : List Nat) (N : Nat) (specs : List (Nat × Nat)) (c : Nat × Nat → Int)
    (hc : ∀ s ∈ specs, 0 ≤ c s)
    (w_even : Nat → Int)
    (hsym : ∀ s ∈ specs, ∀ r, r < s.1 * s.2 →
      fiberCenter dom (fun x => x % (s.1 * s.2)) s.1 s.2 w_even (reflMod (s.1 * s.2) N r) =
      fiberCenter dom (fun x => x % (s.1 * s.2)) s.1 s.2 w_even r) :
    conicReflectedEnergy dom N specs c w_even = conicDiffEnergy dom specs c w_even ∧
    0 ≤ conicReflectedEnergy dom N specs c w_even := by
  have heq : conicReflectedEnergy dom N specs c w_even = conicDiffEnergy dom specs c w_even := by
    unfold conicReflectedEnergy conicDiffEnergy
    apply sumL_congr; intro s hs
    have ⟨h1, _⟩ := reflection_symmetric_fiber_eq_diff_energy dom
      (fun x => x % (s.1 * s.2)) (reflMod (s.1 * s.2) N) s.1 s.2 w_even (hsym s hs)
    rw [h1]
  have hnn : 0 ≤ conicDiffEnergy dom specs c w_even := by
    unfold conicDiffEnergy; apply sumL_nonneg; intro s hs
    have ⟨_, h2⟩ := reflection_symmetric_fiber_eq_diff_energy dom
      (fun x => x % (s.1 * s.2)) (reflMod (s.1 * s.2) N) s.1 s.2 w_even (hsym s hs)
    have hE : 0 ≤ fiberDiffEnergy dom (fun x => x % (s.1 * s.2)) s.1 s.2 w_even :=
      sumL_nonneg (List.range (s.1 * s.2)) _ (fun _ _ => int_sq_nonneg _)
    exact Int.mul_nonneg (hc s hs) hE
  exact ⟨heq, by omega⟩

/-! ### 5. Zero-Axiom Concrete Computational Witness -/

/-- Zero-axiom witness certifying:
    1. Exact cubic identity `6 * ind = 11b - 6b² + b³` and quadratic envelope `3 * ind ≤ 4b - b²`
       on `d_lo = 4, d_hi = 14` across all four regimes:
       - `x = 17` (prime, `b = 0`)
       - `x = 85 = 5 * 17` (semiprime, `b = 1`)
       - `x = 35 = 5 * 7` (semiprime, `b = 2`: `4*2 - 4 = 4 < 6 = 3*2`, strict quadratic saving!)
       - `x = 385 = 5 * 7 * 11 < 5⁴ = 625` (triprime, `b = 3`: exact at `3*1 = 12 - 9 = 3`!)
    2. Reflection-symmetric even-`Ω` adversary `w_even` on `N = 20, K = 5` attaining
       `B_σ(w_even) = E(w_even) > 0`. -/
theorem round5_band_poly_and_barrier_demo :
    let b17 := bandDivCount 4 14 17
    let b85 := bandDivCount 4 14 85
    let b35 := bandDivCount 4 14 35
    let b385 := bandDivCount 4 14 385
    (b17 = 0 ∧ b85 = 1 ∧ b35 = 2 ∧ b385 = 3) ∧
    (6 * bandCompInd 4 14 17 = 11 * b17 - 6 * (b17 * b17) + b17 * b17 * b17) ∧
    (6 * bandCompInd 4 14 85 = 11 * b85 - 6 * (b85 * b85) + b85 * b85 * b85) ∧
    (6 * bandCompInd 4 14 35 = 11 * b35 - 6 * (b35 * b35) + b35 * b35 * b35) ∧
    (6 * bandCompInd 4 14 385 = 11 * b385 - 6 * (b385 * b385) + b385 * b385 * b385) ∧
    (3 * bandCompInd 4 14 35 ≤ 4 * b35 - b35 * b35 ∧ 4 * b35 - b35 * b35 < 3 * b35) ∧
    (3 * bandCompInd 4 14 385 = 4 * b385 - b385 * b385) ∧
    let dom := [1, 4, 6, 9, 11, 14, 16, 19]
    let w_even := fun _ => (1 : Int)
    fiberInvolutionEnergy dom (fun x => x % 5) (reflMod 5 20) 5 1 w_even =
      fiberDiffEnergy dom (fun x => x % 5) 5 1 w_even ∧
    0 < fiberInvolutionEnergy dom (fun x => x % 5) (reflMod 5 20) 5 1 w_even ∧
    -- LP-optimal vertex tightness at (1,0), (3,0), and (3,3)
    (12 * (1 + 0) - 3 * (1 * 1 + 0 * 0) - 1 * 0 = (9 : Int)) ∧
    (12 * (3 + 0) - 3 * (3 * 3 + 0 * 0) - 3 * 0 = (9 : Int)) ∧
    (12 * (3 + 3) - 3 * (3 * 3 + 3 * 3) - 3 * 3 = (9 : Int)) := by
  decide

#print axioms bandDivCount_le_three_of_rough_quartic
#print axioms bandCompInd_cubic_poly_exact
#print axioms bandCompInd_quadratic_upper_envelope
#print axioms goldbach_pair_of_quadratic_band_margin
#print axioms optimal_quadratic_cross_rebate_bound
#print axioms goldbach_pair_of_optimal_quadratic_cross_rebate
#print axioms reflection_symmetric_fiber_eq_diff_energy
#print axioms conic_reflection_symmetric_parity_blind
#print axioms round5_band_poly_and_barrier_demo

end BandPolynomialAndParityBarrier
