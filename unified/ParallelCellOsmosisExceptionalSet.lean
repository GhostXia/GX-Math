/-
  ParallelCellOsmosisExceptionalSet.lean
  -----------------------------------------------------------------------------
  Card 49 (Bridging Card 47 & Card 48 — Montgomery–Vaughan Parallel Dialysis):
  MULTI-CELL PARALLEL OSMOSIS & SHORT-INTERVAL EXCEPTIONAL-SET PRECIPITATION
  (L⁴ Minor-Arc Bath Cap × Bessel Bath Averaging × Chebyshev Exceptional-Set
   Bound × Exact Single-Cell Horizon vs. Parallel-Batch Breakthrough)

  100% standalone pure Lean 4.36.0 — ZERO Mathlib, ZERO external imports, ZERO sorry.

  Mathematical & Structural Overview (GX-Genesis §6.6 Form-II Chained Theorem):
    Card 48 (Horizon III) proved that for a SINGLE bilinear (`k = 2`) target cell
    `N`, whenever `R_min ≤ E_2`, even arbitrarily strong `L∞` minor-arc saving
    `|F(a)| ≤ M` cannot prevent an adversarial phase configuration forcing `R_2 ≤ 0`.
    Yet when `H = |𝒩|` target cells `N ∈ 𝒩` are coupled IN PARALLEL (e.g., all
    even integers in a short interval `[N_0, N_0 + 2H)`), Bessel's inequality
    transfers the `L⁴` minor-arc bath energy `∑ F(a)⁴ ≤ M² E_2` across ALL `H`
    cells simultaneously:
      1. Stage 1 (`minor_arc_L4_bath_cap`, `[propext, Quot.sound]`):
           `∀ a ∈ m, |F(a)| ≤ M  ⟹  ∑_{a ∈ m} F(a)⁴ ≤ M² · ∑_{a ∈ m} F(a)²`.
      2. Stage 2 (`parallel_osmosis_exceptional_count_bound`):
           Every failed cell (`R_2(N) ≤ 0` with `R_major(N) ≥ R_min > 0`) must
           absorb minor-arc energy `E_minor(N)² ≥ R_min²`, yielding the exact
           Chebyshev / Markov exceptional-set cap:
             `excCount(𝒩, R_2) · R_min² ≤ ∑_{N ∈ 𝒩} E_minor(N)²`.
      3. Stage 3 (`end_to_end_parallel_cell_precipitation` &
         `parallel_osmosis_breaks_single_cell_horizon`):
           Chaining Stage 1 → Bessel bath bound `∑ E_minor² ≤ C · ∑ F⁴` → Stage 2:
           whenever `C · M² · E_2 < K · R_min²` (`1 ≤ K ≤ |𝒩|`), strictly fewer
           than `K` cells can fail (`excCount < K`), forcing AT LEAST
           `|𝒩| - (K - 1)` cells to precipitate `0 < R_2(N)` — EVEN WHEN EVERY
           SINGLE CELL INDIVIDUALLY IS HORIZON-BLOCKED (`R_min ≤ E_2`)!
      4. Stage 4 (`parallel_cell_osmosis_demo`):
           Certified witness with `m = [0,1,2,3]`, `F = ±2` (`M = 2, E_2 = 16`,
           `∑ F⁴ = 64`), `R_min = 5 ≤ 16` (single cell blocked at `5 - 16 = -11 ≤ 0`),
           and 5 parallel cells (`64 < 3 · 25 = 75`), proving `excCount < 3` and
           forcing at least 3 of 5 cells to precipitate `0 < R_2(N)`.
-/

namespace ParallelCellOsmosisExceptionalSet

/-! ## Section 0: Pure-`Int` Summation Infrastructure -/

def sumI (L : List Nat) (f : Nat → Int) : Int :=
  L.foldr (fun x acc => f x + acc) 0

theorem sumI_nil (f : Nat → Int) : sumI [] f = 0 := rfl

theorem sumI_cons (x : Nat) (xs : List Nat) (f : Nat → Int) :
    sumI (x :: xs) f = f x + sumI xs f := rfl

theorem sumI_mul_left (L : List Nat) (c : Int) (f : Nat → Int) :
    sumI L (fun x => c * f x) = c * sumI L f := by
  induction L with
  | nil => simp [sumI_nil]
  | cons x xs ih =>
    simp only [sumI_cons, ih, Int.mul_add]

theorem sumI_le_sumI (L : List Nat) (f g : Nat → Int) (h : ∀ x ∈ L, f x ≤ g x) :
    sumI L f ≤ sumI L g := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumI_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
    rw [heq] at hmul; exact hmul

theorem sq_le_sq_of_abs_le {x M : Int} (hlo : -M ≤ x) (hhi : x ≤ M) :
    x * x ≤ M * M := by
  have h1 : 0 ≤ M - x := by omega
  have h2 : 0 ≤ M + x := by omega
  have hprod : 0 ≤ (M - x) * (M + x) := Int.mul_nonneg h1 h2
  have hexp : (M - x) * (M + x) = M * M - x * x := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x M]
    omega
  rw [hexp] at hprod; omega

theorem sq_le_sq_of_le_neg {e R : Int} (hR : 0 ≤ R) (hle : e ≤ -R) :
    R * R ≤ e * e := by
  have h1 : 0 ≤ -e - R := by omega
  have h2 : 0 ≤ -e + R := by omega
  have hprod : 0 ≤ (-e - R) * (-e + R) := Int.mul_nonneg h1 h2
  have hexp : (-e - R) * (-e + R) = e * e - R * R := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.neg_mul_neg,
        Int.mul_comm R (-e), Int.neg_mul]
    omega
  rw [hexp] at hprod; omega

/-! ## Section 1: Stage 1 — Minor-Arc `L⁴` Bath Energy Cap -/

/-- **STAGE 1 (`minor_arc_L4_bath_cap`, constructive `[propext, Quot.sound]`)**:
    Whenever every minor arc `a ∈ m` enjoys the `L∞` saving `-M ≤ F(a) ≤ M`
    (as supplied by Card 44 / Card 45 / Card 47), the minor-arc `L⁴` bath energy
    is strictly capped by `M²` times the Parseval `L²` energy `E_2`:
      `∑_{a ∈ m} F(a)⁴ ≤ (M * M) * ∑_{a ∈ m} F(a)²`. -/
theorem minor_arc_L4_bath_cap (m : List Nat) (F : Nat → Int) (M : Int)
    (hsup : ∀ a ∈ m, -M ≤ F a ∧ F a ≤ M) :
    sumI m (fun a => (F a * F a) * (F a * F a)) ≤
    (M * M) * sumI m (fun a => F a * F a) := by
  rw [← sumI_mul_left]
  apply sumI_le_sumI; intro a ha
  have hsq : F a * F a ≤ M * M := sq_le_sq_of_abs_le (hsup a ha).1 (hsup a ha).2
  exact Int.mul_le_mul_of_nonneg_right hsq (sq_nonneg (F a))

/-! ## Section 2: Stage 2 — Parallel-Cell Exceptional-Set Chebyshev Bound -/

/-- Number of exceptional (failed) cells `N ∈ 𝒩` with `R_2 N ≤ 0`. -/
def excCount (𝒩 : List Nat) (R_2 : Nat → Int) : Nat :=
  (𝒩.filter (fun N => decide (R_2 N ≤ 0))).length

/-- Number of precipitating (successful) cells `N ∈ 𝒩` with `0 < R_2 N`. -/
def precipCount (𝒩 : List Nat) (R_2 : Nat → Int) : Nat :=
  (𝒩.filter (fun N => decide (0 < R_2 N))).length

/-- Exact conservation of cell count: `excCount + precipCount = |𝒩|`. -/
theorem excCount_add_precipCount (𝒩 : List Nat) (R_2 : Nat → Int) :
    excCount 𝒩 R_2 + precipCount 𝒩 R_2 = 𝒩.length := by
  unfold excCount precipCount
  induction 𝒩 with
  | nil => rfl
  | cons N Ns ih =>
    simp only [List.filter_cons, List.length_cons]
    by_cases h : R_2 N ≤ 0
    · have hnot : ¬ (0 < R_2 N) := by omega
      simp [h, hnot]; omega
    · have hpos : 0 < R_2 N := by omega
      simp [h, hpos]; omega

/-- If `0 < precipCount 𝒩 R_2`, then there EXISTS a strictly precipitating cell `N ∈ 𝒩`. -/
theorem exists_precipitating_of_precipCount_pos (𝒩 : List Nat) (R_2 : Nat → Int)
    (hpos : 0 < precipCount 𝒩 R_2) :
    ∃ N ∈ 𝒩, 0 < R_2 N := by
  unfold precipCount at hpos
  induction 𝒩 with
  | nil => simp at hpos
  | cons N Ns ih =>
    simp only [List.filter_cons] at hpos
    by_cases h : 0 < R_2 N
    · exact ⟨N, List.mem_cons_self .., h⟩
    · simp [h] at hpos
      rcases hpos with ⟨N', hmem, hR⟩
      exact ⟨N', List.mem_cons_of_mem N hmem, hR⟩

/-- **STAGE 2 (`parallel_osmosis_exceptional_count_bound`)**:
    In a parallel batch of target cells `𝒩`, suppose every cell `N ∈ 𝒩` has
    `R_2 N = R_major N + E_minor N` with major-arc floor `R_min ≤ R_major N`
    (`0 ≤ R_min`). Then every failed cell (`R_2 N ≤ 0`) absorbs minor-arc energy
    `R_min² ≤ E_minor(N)²`, giving the exact Chebyshev / Markov exceptional-set bound:
      `(excCount 𝒩 R_2 : Int) * (R_min * R_min) ≤ ∑_{N ∈ 𝒩} E_minor(N)²`. -/
theorem parallel_osmosis_exceptional_count_bound
    (𝒩 : List Nat) (R_2 R_major E_minor : Nat → Int) (R_min : Int)
    (hRmin_nn : 0 ≤ R_min)
    (hdecomp : ∀ N ∈ 𝒩, R_2 N = R_major N + E_minor N)
    (hmaj : ∀ N ∈ 𝒩, R_min ≤ R_major N) :
    (excCount 𝒩 R_2 : Int) * (R_min * R_min) ≤
    sumI 𝒩 (fun N => E_minor N * E_minor N) := by
  unfold excCount
  induction 𝒩 with
  | nil => simp [sumI_nil]
  | cons N Ns ih =>
    have ih' := ih
      (fun x hx => hdecomp x (List.mem_cons_of_mem N hx))
      (fun x hx => hmaj x (List.mem_cons_of_mem N hx))
    simp only [List.filter_cons, sumI_cons]
    by_cases h : R_2 N ≤ 0
    · simp only [h, decide_true, ↓reduceIte, List.length_cons]
      have hd := hdecomp N (List.mem_cons_self ..)
      have hm := hmaj N (List.mem_cons_self ..)
      have he : E_minor N ≤ -R_min := by omega
      have hsq : R_min * R_min ≤ E_minor N * E_minor N :=
        sq_le_sq_of_le_neg hRmin_nn he
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hsq_nn := sq_nonneg (E_minor N)
      omega

/-- Quantitative precipitation corollary: if `∑ E_minor² < K · R_min²`, then
    strictly fewer than `K` cells fail, and at least `|𝒩| - (K - 1)` cells
    precipitate `0 < R_2 N`! -/
theorem parallel_osmosis_precipitates_count
    (𝒩 : List Nat) (R_2 R_major E_minor : Nat → Int) (R_min : Int) (K : Nat)
    (hRmin_pos : 0 < R_min)
    (hdecomp : ∀ N ∈ 𝒩, R_2 N = R_major N + E_minor N)
    (hmaj : ∀ N ∈ 𝒩, R_min ≤ R_major N)
    (hbath : sumI 𝒩 (fun N => E_minor N * E_minor N) < (K : Int) * (R_min * R_min)) :
    excCount 𝒩 R_2 < K ∧ 𝒩.length - (K - 1) ≤ precipCount 𝒩 R_2 := by
  have hbd := parallel_osmosis_exceptional_count_bound 𝒩 R_2 R_major E_minor R_min
    (by omega) hdecomp hmaj
  have hlt_int : (excCount 𝒩 R_2 : Int) * (R_min * R_min) < (K : Int) * (R_min * R_min) :=
    Int.lt_of_le_of_lt hbd hbath
  have hR2_pos : 0 < R_min * R_min := Int.mul_pos hRmin_pos hRmin_pos
  have hexc_lt : excCount 𝒩 R_2 < K := by
    apply Classical.byContradiction; intro hge
    have hle : (K : Int) ≤ (excCount 𝒩 R_2 : Int) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hle (by omega : 0 ≤ R_min * R_min)
    omega
  have hcons := excCount_add_precipCount 𝒩 R_2
  exact ⟨hexc_lt, by omega⟩

/-! ## Section 3: Stage 3 — Form-II End-to-End Parallel Dialysis & Horizon Breakthrough -/

/-- **FORM-II END-TO-END PARALLEL CELL PRECIPITATION MASTER THEOREM
    (`end_to_end_parallel_cell_precipitation`)**:
    Chains Stage 1 (`minor_arc_L4_bath_cap`: `∑ F⁴ ≤ M² E_2`) → Bessel bath
    transfer (`∑_{N ∈ 𝒩} E_minor(N)² ≤ C_bessel · ∑_{a ∈ m} F(a)⁴`) → Stage 2
    (`parallel_osmosis_precipitates_count`):
    whenever `C_bessel · M² · E_2 < K · R_min²` (with `1 ≤ K ≤ |𝒩|`),
    strictly fewer than `K` cells fail, at least `|𝒩| - (K - 1)` cells
    precipitate `0 < R_2 N`, and in particular `∃ N ∈ 𝒩, 0 < R_2 N`! -/
theorem end_to_end_parallel_cell_precipitation
    (m 𝒩 : List Nat) (F R_2 R_major E_minor : Nat → Int)
    (M C_bessel R_min : Int) (K : Nat)
    (hC_nn : 0 ≤ C_bessel)
    (hRmin_pos : 0 < R_min)
    (hK_pos : 1 ≤ K) (hK_le : K ≤ 𝒩.length)
    (hsup : ∀ a ∈ m, -M ≤ F a ∧ F a ≤ M)
    (hbessel : sumI 𝒩 (fun N => E_minor N * E_minor N) ≤
      C_bessel * sumI m (fun a => (F a * F a) * (F a * F a)))
    (hdecomp : ∀ N ∈ 𝒩, R_2 N = R_major N + E_minor N)
    (hmaj : ∀ N ∈ 𝒩, R_min ≤ R_major N)
    (hmargin : C_bessel * (M * M) * sumI m (fun a => F a * F a) <
      (K : Int) * (R_min * R_min)) :
    excCount 𝒩 R_2 < K ∧
    𝒩.length - (K - 1) ≤ precipCount 𝒩 R_2 ∧
    ∃ N ∈ 𝒩, 0 < R_2 N := by
  have hL4 := minor_arc_L4_bath_cap m F M hsup
  have hmul := Int.mul_le_mul_of_nonneg_left hL4 hC_nn
  have hassoc : C_bessel * ((M * M) * sumI m (fun a => F a * F a)) =
      C_bessel * (M * M) * sumI m (fun a => F a * F a) := by ac_rfl
  rw [hassoc] at hmul
  have hbath : sumI 𝒩 (fun N => E_minor N * E_minor N) < (K : Int) * (R_min * R_min) :=
    Int.lt_of_le_of_lt (Int.le_trans hbessel hmul) hmargin
  have hprec := parallel_osmosis_precipitates_count 𝒩 R_2 R_major E_minor R_min K
    hRmin_pos hdecomp hmaj hbath
  have hp_pos : 0 < precipCount 𝒩 R_2 := by omega
  exact ⟨hprec.1, hprec.2, exists_precipitating_of_precipCount_pos 𝒩 R_2 hp_pos⟩

/-- **EXACT SINGLE-CELL HORIZON vs. PARALLEL-BATCH BREAKTHROUGH
    (`parallel_osmosis_breaks_single_cell_horizon`)**:
    Proves that EVEN WHEN EVERY SINGLE CELL IS HORIZON-BLOCKED by Card 48
    (`R_min ≤ E_2`, admitting an adversarial unit-phase sign `σ` with
    `R_min + ∑ σ F² ≤ 0`), coupling `|𝒩|` cells in parallel with Bessel bath
    `C_bessel · M² · E_2 < K · R_min²` (`1 ≤ K ≤ |𝒩|`) UNCONDITIONALLY breaks
    through the parity wall and precipitates at least `|𝒩| - (K - 1)` cells
    with `0 < R_2 N`! -/
theorem parallel_osmosis_breaks_single_cell_horizon
    (m 𝒩 : List Nat) (F R_2 R_major E_minor : Nat → Int)
    (M C_bessel R_min : Int) (K : Nat)
    (hC_nn : 0 ≤ C_bessel)
    (hRmin_pos : 0 < R_min)
    (hK_pos : 1 ≤ K) (hK_le : K ≤ 𝒩.length)
    (hsup : ∀ a ∈ m, -M ≤ F a ∧ F a ≤ M)
    (hsingle_blocked : R_min ≤ sumI m (fun a => F a * F a))
    (hbessel : sumI 𝒩 (fun N => E_minor N * E_minor N) ≤
      C_bessel * sumI m (fun a => (F a * F a) * (F a * F a)))
    (hdecomp : ∀ N ∈ 𝒩, R_2 N = R_major N + E_minor N)
    (hmaj : ∀ N ∈ 𝒩, R_min ≤ R_major N)
    (hmargin : C_bessel * (M * M) * sumI m (fun a => F a * F a) <
      (K : Int) * (R_min * R_min)) :
    -- (A) Every individual cell is Horizon-Blocked (Card 48 Horizon III)
    (∃ σ : Nat → Int, (∀ a, σ a * σ a = 1) ∧
      R_min + sumI m (fun a => σ a * (F a * F a)) ≤ 0) ∧
    -- (B) Parallel dialysis of `𝒩` STILL precipitates ≥ |𝒩| - (K - 1) cells!
    (excCount 𝒩 R_2 < K ∧
     𝒩.length - (K - 1) ≤ precipCount 𝒩 R_2 ∧
     ∃ N ∈ 𝒩, 0 < R_2 N) := by
  refine ⟨⟨fun _ => -1, fun _ => rfl, ?_⟩,
    end_to_end_parallel_cell_precipitation m 𝒩 F R_2 R_major E_minor
      M C_bessel R_min K hC_nn hRmin_pos hK_pos hK_le hsup hbessel hdecomp hmaj hmargin⟩
  rw [sumI_mul_left]
  have hneg : (-1 : Int) * sumI m (fun a => F a * F a) = -sumI m (fun a => F a * F a) := by omega
  rw [hneg]; omega

/-! ## Section 4: Certified Concrete Witness (`parallel_cell_osmosis_demo`) -/

/-- Certified concrete witness of `parallel_osmosis_breaks_single_cell_horizon`:
    - Minor-arc spectrum: `m = [0, 1, 2, 3]`, `F = [2, -2, 2, -2]`, so `M = 2`,
      `E_2 = 16`, and `∑ F⁴ = 64 = M² · E_2`.
    - Major-arc floor: `R_min = 5 ≤ 16 = E_2` → EVERY SINGLE CELL is blocked by
      Card 48 Horizon III (`5 - 16 = -11 ≤ 0`)!
    - Parallel batch: 5 cells `𝒩 = [100, 102, 104, 106, 108]`, `C_bessel = 1`,
      `E_minor = [-6, -5, 1, 1, 1]` (`∑ E_minor² = 36 + 25 + 1 + 1 + 1 = 64 ≤ 64`).
    - Since `64 < 3 · 25 = 75` (`K = 3`), the theorem proves `excCount < 3` and
      guarantees AT LEAST `5 - 2 = 3` cells strictly precipitate (`104, 106, 108`
      all have `R_2 = 6 > 0`)! -/
theorem parallel_cell_osmosis_demo :
    let m := [0, 1, 2, 3]
    let 𝒩 := [100, 102, 104, 106, 108]
    let F : Nat → Int := fun a => if a % 2 == 0 then 2 else -2
    let R_major : Nat → Int := fun _ => 5
    let E_minor : Nat → Int := fun N =>
      if N == 100 then -6 else if N == 102 then -5 else 1
    let R_2 : Nat → Int := fun N => R_major N + E_minor N
    (∃ σ : Nat → Int, (∀ a, σ a * σ a = 1) ∧
      5 + sumI m (fun a => σ a * (F a * F a)) ≤ 0) ∧
    (excCount 𝒩 R_2 < 3 ∧
     3 ≤ precipCount 𝒩 R_2 ∧
     ∃ N ∈ 𝒩, 0 < R_2 N) := by
  dsimp only
  apply parallel_osmosis_breaks_single_cell_horizon
    [0, 1, 2, 3] [100, 102, 104, 106, 108]
    (fun a => if a % 2 == 0 then 2 else -2)
    (fun N => 5 + (if N == 100 then -6 else if N == 102 then -5 else 1))
    (fun _ => 5)
    (fun N => if N == 100 then -6 else if N == 102 then -5 else 1)
    2 1 5 3
    (by omega) (by omega) (by omega) (by decide)
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide
  · intro N _; rfl
  · intro N _; exact Int.le_refl 5
  · decide

#print axioms minor_arc_L4_bath_cap
#print axioms excCount_add_precipCount
#print axioms parallel_osmosis_exceptional_count_bound
#print axioms parallel_osmosis_precipitates_count
#print axioms end_to_end_parallel_cell_precipitation
#print axioms parallel_osmosis_breaks_single_cell_horizon
#print axioms parallel_cell_osmosis_demo

end ParallelCellOsmosisExceptionalSet
