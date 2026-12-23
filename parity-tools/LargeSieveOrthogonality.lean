/-
  parity-tools/LargeSieveOrthogonality.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry).

  Discrete Large Sieve, Gram-Matrix Duality, and Modular Orthogonality toolkit:
  1. Exact Integer Bessel Inequality (`bessel_orthogonal_bound`):
     for any orthogonal system `ψ_i` of uniform squared norm `c > 0`,
       `∑_i ⟨f, ψ_i⟩² ≤ c * ‖f‖₂²`.
  2. Exact Integer Large-Sieve / Schur-Gram Duality Theorem (`large_sieve_gram_bound`):
     for ANY kernel `K : ι → α → Int` whose Gram matrix `G(i, j) = ∑_x K(i, x) K(j, x)`
     satisfies the row-sum bound `∑_j |G(i, j)| ≤ Δ`,
       `∑_x (∑_i b(i) K(i, x))² ≤ Δ * ∑_i b(i)²`.
  3. Direct Bridge to Type-II Bilinear Dispersion (`typeII_bilinear_large_sieve`):
     combines Cauchy-Schwarz + Large-Sieve Gram Duality to bound any bilinear sum
     `(∑_x α(x) ∑_i β(i) K(i, x))² ≤ Δ * ‖α‖₂² * ‖β‖₂²`.
  4. Exact Modular Residue-Class Partition & AP Variance Identity (`ap_variance_identity`):
     for any modulus `q > 0` and finite sequence `f` on `dom`, proves
     `∑_{r < q} S(q, r) = S_tot` and
     `∑_{r < q} (q * S(q, r) - S_tot)² = q² * ∑_{r < q} S(q, r)² - q * S_tot² ≥ 0`.
-/

namespace ParityTools.LargeSieve

/-! ### 0. Self-Contained List Sum & Integer Primitives -/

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

theorem sumL_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumL l (fun x => c * f x) = c * sumL l f := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih => simp only [sumL_cons, ih, Int.mul_add]

theorem sumL_mul_right {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumL l (fun x => f x * c) = sumL l f * c := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih => simp only [sumL_cons, ih, Int.add_mul]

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

theorem sumL_nonneg {α : Type} (l : List α) (f : α → Int)
    (hf : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumL l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumL_cons]
    have hx := hf x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    omega

theorem sumL_comm {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    sumL la (fun a => sumL lb (fun b => f a b)) =
    sumL lb (fun b => sumL la (fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [sumL_nil]
    induction lb with
    | nil => rfl
    | cons _ bs ihb => simp only [sumL_cons, ← ihb]; omega
  | cons _ as iha => simp only [sumL_cons, iha, ← sumL_add]

theorem sumL_range_ite_eq (n k : Nat) (hk : k < n) (f : Nat → Int) :
    sumL (List.range n) (fun x => if x = k then f x else 0) = f k := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, sumL_append, sumL_cons, sumL_nil]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · have h0 : sumL (List.range k) (fun x => if x = k then f x else 0) = 0 := by
        rw [sumL_congr (List.range k) _ (fun _ => 0)]
        · exact sumL_zero _
        · intro x hx
          have hxk : x < k := List.mem_range.mp hx
          have hne : x ≠ k := by omega
          simp [hne]
      simp [h0]
    · have hne : m ≠ k := by omega
      simp [hne, ih hlt]

theorem sumL_const {α : Type} (l : List α) (c : Int) :
    sumL l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumL_nil]
  | cons _ xs ih =>
    simp only [sumL_cons, ih, List.length_cons, Int.natCast_add, Int.natCast_one]
    grind

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    have eq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

/-- Exact integer absolute value (as `Int`). -/
def iabs (x : Int) : Int := if 0 ≤ x then x else -x

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs; split <;> omega

/-- Fundamental Schur/AM-GM inequality in `Int`:
    `2 * (a * b * g) ≤ iabs g * (a * a + b * b)`. -/
theorem two_mul_le_iabs_sq_sum (a b g : Int) :
    2 * (a * b * g) ≤ iabs g * (a * a + b * b) := by
  unfold iabs
  split
  · rename_i hg
    have hsq : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
    have h1 : 0 ≤ g * ((a - b) * (a - b)) := Int.mul_nonneg hg hsq
    grind
  · rename_i hg
    have hng : 0 ≤ -g := by omega
    have hsq : 0 ≤ (a + b) * (a + b) := int_sq_nonneg (a + b)
    have h1 : 0 ≤ (-g) * ((a + b) * (a + b)) := Int.mul_nonneg hng hsq
    grind

theorem cauchy_schwarz_list {α : Type} (l : List α) (a b : α → Int) :
    sumL l (fun x => a x * b x) * sumL l (fun x => a x * b x) ≤
    sumL l (fun x => a x * a x) * sumL l (fun x => b x * b x) := by
  have hlag :
      2 * (sumL l (fun x => a x * a x) * sumL l (fun x => b x * b x) -
           sumL l (fun x => a x * b x) * sumL l (fun x => a x * b x)) =
      sumL l (fun x => sumL l (fun y =>
        (a x * b y - a y * b x) * (a x * b y - a y * b x))) := by
    have h1 : sumL l (fun x => sumL l (fun y =>
        (a x * b y - a y * b x) * (a x * b y - a y * b x))) =
        sumL l (fun x => sumL l (fun y =>
          (a x * a x) * (b y * b y) + (a y * a y) * (b x * b x) +
          (-(2 * ((a x * b x) * (a y * b y)))))) := by
      congr 1; funext x; congr 1; funext y; grind
    rw [h1]
    simp only [sumL_add]
    have t1 : sumL l (fun x => sumL l (fun y => (a x * a x) * (b y * b y))) =
        sumL l (fun x => a x * a x) * sumL l (fun y => b y * b y) := by
      simp only [sumL_mul_left, sumL_mul_right]
    have t2 : sumL l (fun x => sumL l (fun y => (a y * a y) * (b x * b x))) =
        sumL l (fun x => a x * a x) * sumL l (fun y => b y * b y) := by
      rw [sumL_comm]
      simp only [sumL_mul_left, sumL_mul_right]
    have t3 : sumL l (fun x => sumL l (fun y => -(2 * ((a x * b x) * (a y * b y))))) =
        -(2 * (sumL l (fun x => a x * b x) * sumL l (fun y => a y * b y))) := by
      have hrew : sumL l (fun x => sumL l (fun y => -(2 * ((a x * b x) * (a y * b y))))) =
          sumL l (fun x => sumL l (fun y => (-2) * ((a x * b x) * (a y * b y)))) := by
        congr 1; funext x; congr 1; funext y; omega
      rw [hrew]
      simp only [sumL_mul_left, sumL_mul_right]
      grind
    rw [t1, t2, t3]
    omega
  have hnonneg : 0 ≤ sumL l (fun x => sumL l (fun y =>
      (a x * b y - a y * b x) * (a x * b y - a y * b x))) :=
    sumL_nonneg l _ (fun x _ => sumL_nonneg l _ (fun y _ => int_sq_nonneg _))
  omega

/-! ### 1. Exact Integer Large-Sieve / Schur-Gram Duality Theorem -/

/-- Gram matrix entry `G(i, j) = ∑_{x ∈ dom} K(i, x) * K(j, x)`. -/
def gramEntry {ι α : Type} (dom : List α) (K : ι → α → Int) (i j : ι) : Int :=
  sumL dom (fun x => K i x * K j x)

theorem gramEntry_symm {ι α : Type} (dom : List α) (K : ι → α → Int) (i j : ι) :
    gramEntry dom K i j = gramEntry dom K j i := by
  unfold gramEntry
  apply sumL_congr; intro x _
  exact Int.mul_comm (K i x) (K j x)

/-- Exact quadratic-to-Gram expansion:
    `∑_{x ∈ dom} (∑_{i ∈ idx} b(i) K(i, x))² = ∑_{i, j ∈ idx} b(i) b(j) G(i, j)`. -/
theorem quad_eq_gram_form {ι α : Type} (dom : List α) (idx : List ι)
    (K : ι → α → Int) (b : ι → Int) :
    sumL dom (fun x => sumL idx (fun i => b i * K i x) * sumL idx (fun i => b i * K i x)) =
    sumL idx (fun i => sumL idx (fun j => b i * b j * gramEntry dom K i j)) := by
  have h1 :
      sumL dom (fun x => sumL idx (fun i => b i * K i x) * sumL idx (fun i => b i * K i x)) =
      sumL dom (fun x =>
        sumL idx (fun i => sumL idx (fun j => b i * b j * (K i x * K j x)))) := by
    apply sumL_congr; intro x _
    rw [← sumL_mul_right]
    apply sumL_congr; intro i _
    rw [← sumL_mul_left]
    apply sumL_congr; intro j _
    grind
  rw [h1, sumL_comm]
  apply sumL_congr; intro i _
  rw [sumL_comm]
  apply sumL_congr; intro j _
  exact sumL_mul_left dom (b i * b j) (fun x => K i x * K j x)

/-- **Exact Integer Large-Sieve / Schur-Gram Duality Bound**:
    If the Gram matrix `G(i, j) = ∑_{x ∈ dom} K(i, x) K(j, x)` satisfies the
    Gershgorin / Schur row-sum bound `∑_{j ∈ idx} |G(i, j)| ≤ Δ` for all `i ∈ idx`,
    then for EVERY sequence `b : ι → Int`:
      `∑_{x ∈ dom} (∑_{i ∈ idx} b(i) K(i, x))² ≤ Δ * ∑_{i ∈ idx} b(i)²`. -/
theorem large_sieve_gram_bound {ι α : Type} (dom : List α) (idx : List ι)
    (K : ι → α → Int) (b : ι → Int) (Δ : Int)
    (hrow : ∀ i ∈ idx, sumL idx (fun j => iabs (gramEntry dom K i j)) ≤ Δ) :
    sumL dom (fun x => sumL idx (fun i => b i * K i x) * sumL idx (fun i => b i * K i x)) ≤
    Δ * sumL idx (fun i => b i * b i) := by
  rw [quad_eq_gram_form]
  have h2 :
      2 * sumL idx (fun i => sumL idx (fun j => b i * b j * gramEntry dom K i j)) ≤
      2 * (Δ * sumL idx (fun i => b i * b i)) := by
    rw [← sumL_mul_left]
    have hstep1 :
        sumL idx (fun i => 2 * sumL idx (fun j => b i * b j * gramEntry dom K i j)) ≤
        sumL idx (fun i => sumL idx (fun j =>
          iabs (gramEntry dom K i j) * (b i * b i + b j * b j))) := by
      apply sumL_le_sumL; intro i _
      rw [← sumL_mul_left]
      apply sumL_le_sumL; intro j _
      exact two_mul_le_iabs_sq_sum (b i) (b j) (gramEntry dom K i j)
    have hsplit :
        sumL idx (fun i => sumL idx (fun j =>
          iabs (gramEntry dom K i j) * (b i * b i + b j * b j))) =
        2 * sumL idx (fun i => (b i * b i) * sumL idx (fun j => iabs (gramEntry dom K i j))) := by
      have hexp :
          sumL idx (fun i => sumL idx (fun j =>
            iabs (gramEntry dom K i j) * (b i * b i + b j * b j))) =
          sumL idx (fun i => sumL idx (fun j => iabs (gramEntry dom K i j) * (b i * b i))) +
          sumL idx (fun i => sumL idx (fun j => iabs (gramEntry dom K i j) * (b j * b j))) := by
        rw [← sumL_add]
        apply sumL_congr; intro i _
        rw [← sumL_add]
        apply sumL_congr; intro j _
        exact Int.mul_add _ _ _
      rw [hexp]
      have hleft :
          sumL idx (fun i => sumL idx (fun j => iabs (gramEntry dom K i j) * (b i * b i))) =
          sumL idx (fun i => (b i * b i) * sumL idx (fun j => iabs (gramEntry dom K i j))) := by
        apply sumL_congr; intro i _
        rw [sumL_mul_right, Int.mul_comm]
      have hright :
          sumL idx (fun i => sumL idx (fun j => iabs (gramEntry dom K i j) * (b j * b j))) =
          sumL idx (fun i => (b i * b i) * sumL idx (fun j => iabs (gramEntry dom K i j))) := by
        rw [sumL_comm]
        apply sumL_congr; intro j _
        rw [sumL_mul_right, Int.mul_comm]
        congr 1
        apply sumL_congr; intro i _
        rw [gramEntry_symm]
      rw [hleft, hright]
      omega
    have hbound :
        sumL idx (fun i => (b i * b i) * sumL idx (fun j => iabs (gramEntry dom K i j))) ≤
        Δ * sumL idx (fun i => b i * b i) := by
      rw [← sumL_mul_left]
      apply sumL_le_sumL; intro i hi
      have hbi : 0 ≤ b i * b i := int_sq_nonneg (b i)
      have hri := hrow i hi
      have hmul : (b i * b i) * sumL idx (fun j => iabs (gramEntry dom K i j)) ≤ (b i * b i) * Δ :=
        Int.mul_le_mul_of_nonneg_left hri hbi
      rw [Int.mul_comm Δ (b i * b i)]
      exact hmul
    omega
  omega

/-- **Direct Bridge to Type-II Bilinear Dispersion**:
    Combining Cauchy-Schwarz + `large_sieve_gram_bound` gives the universal
    bilinear Large Sieve bound:
      `(∑_{x ∈ dom} α(x) ∑_{i ∈ idx} β(i) K(i, x))² ≤ Δ * ‖α‖₂² * ‖β‖₂²`. -/
theorem typeII_bilinear_large_sieve {ι α : Type} (dom : List α) (idx : List ι)
    (K : ι → α → Int) (a : α → Int) (b : ι → Int) (Δ : Int)
    (hrow : ∀ i ∈ idx, sumL idx (fun j => iabs (gramEntry dom K i j)) ≤ Δ) :
    sumL dom (fun x => a x * sumL idx (fun i => b i * K i x)) *
    sumL dom (fun x => a x * sumL idx (fun i => b i * K i x)) ≤
    Δ * sumL dom (fun x => a x * a x) * sumL idx (fun i => b i * b i) := by
  have hcs := cauchy_schwarz_list dom a (fun x => sumL idx (fun i => b i * K i x))
  have hls := large_sieve_gram_bound dom idx K b Δ hrow
  have ha2 : 0 ≤ sumL dom (fun x => a x * a x) :=
    sumL_nonneg dom _ (fun x _ => int_sq_nonneg (a x))
  have hmul :
      sumL dom (fun x => a x * a x) *
        sumL dom (fun x => sumL idx (fun i => b i * K i x) * sumL idx (fun i => b i * K i x)) ≤
      sumL dom (fun x => a x * a x) * (Δ * sumL idx (fun i => b i * b i)) :=
    Int.mul_le_mul_of_nonneg_left hls ha2
  have hassoc :
      sumL dom (fun x => a x * a x) * (Δ * sumL idx (fun i => b i * b i)) =
      Δ * sumL dom (fun x => a x * a x) * sumL idx (fun i => b i * b i) := by
    grind
  omega

/-! ### 2. Exact Integer Bessel Inequality for Orthogonal Systems -/

/-- **Exact Integer Bessel Inequality**:
    If `ψ : Nat → α → Int` is pairwise orthogonal on `dom` over `0..M-1`
    with uniform squared norm `c > 0` (i.e., `G(i, i) = c` and `G(i, j) = 0` for `i ≠ j`),
    then for EVERY `f : α → Int`:
      `∑_{i < M} (∑_{x ∈ dom} f(x) ψ(i, x))² ≤ c * ∑_{x ∈ dom} f(x)²`. -/
theorem bessel_orthogonal_bound {α : Type} (dom : List α) (M : Nat)
    (ψ : Nat → α → Int) (f : α → Int) (c : Int) (hc : 0 < c)
    (hdiag : ∀ i < M, gramEntry dom ψ i i = c)
    (horth : ∀ i < M, ∀ j < M, i ≠ j → gramEntry dom ψ i j = 0) :
    sumL (List.range M) (fun i =>
      sumL dom (fun x => f x * ψ i x) * sumL dom (fun x => f x * ψ i x)) ≤
    c * sumL dom (fun x => f x * f x) := by
  let coeff : Nat → Int := fun i => sumL dom (fun x => f x * ψ i x)
  -- Expand 0 ≤ ∑_{x ∈ dom} (c * f x - ∑_{i < M} coeff i * ψ i x)²
  have hnonneg :
      0 ≤ sumL dom (fun x =>
        (c * f x - sumL (List.range M) (fun i => coeff i * ψ i x)) *
        (c * f x - sumL (List.range M) (fun i => coeff i * ψ i x))) :=
    sumL_nonneg dom _ (fun x _ => int_sq_nonneg _)
  have hexp :
      sumL dom (fun x =>
        (c * f x - sumL (List.range M) (fun i => coeff i * ψ i x)) *
        (c * f x - sumL (List.range M) (fun i => coeff i * ψ i x))) =
      c * c * sumL dom (fun x => f x * f x) -
      2 * c * sumL (List.range M) (fun i => coeff i * coeff i) +
      sumL dom (fun x =>
        sumL (List.range M) (fun i => coeff i * ψ i x) *
        sumL (List.range M) (fun i => coeff i * ψ i x)) := by
    have hpoint :
        sumL dom (fun x =>
          (c * f x - sumL (List.range M) (fun i => coeff i * ψ i x)) *
          (c * f x - sumL (List.range M) (fun i => coeff i * ψ i x))) =
        sumL dom (fun x => c * c * (f x * f x)) +
        sumL dom (fun x => -(2 * c * (f x * sumL (List.range M) (fun i => coeff i * ψ i x)))) +
        sumL dom (fun x =>
          sumL (List.range M) (fun i => coeff i * ψ i x) *
          sumL (List.range M) (fun i => coeff i * ψ i x)) := by
      rw [← sumL_add, ← sumL_add]
      apply sumL_congr; intro x _
      grind
    rw [hpoint, sumL_mul_left]
    have hcross :
        sumL dom (fun x => -(2 * c * (f x * sumL (List.range M) (fun i => coeff i * ψ i x)))) =
        -(2 * c * sumL (List.range M) (fun i => coeff i * coeff i)) := by
      have hneg :
          sumL dom (fun x => -(2 * c * (f x * sumL (List.range M) (fun i => coeff i * ψ i x)))) =
          sumL dom (fun x => (- (2 * c)) * (f x * sumL (List.range M) (fun i => coeff i * ψ i x))) := by
        apply sumL_congr; intro x _; grind
      rw [hneg, sumL_mul_left]
      have hswap :
          sumL dom (fun x => f x * sumL (List.range M) (fun i => coeff i * ψ i x)) =
          sumL (List.range M) (fun i => coeff i * coeff i) := by
        have h1 :
            sumL dom (fun x => f x * sumL (List.range M) (fun i => coeff i * ψ i x)) =
            sumL dom (fun x => sumL (List.range M) (fun i => coeff i * (f x * ψ i x))) := by
          apply sumL_congr; intro x _
          rw [← sumL_mul_left]
          apply sumL_congr; intro i _; grind
        rw [h1, sumL_comm]
        apply sumL_congr; intro i _
        rw [sumL_mul_left]
      rw [hswap]; grind
    rw [hcross]; omega
  have hgram :
      sumL dom (fun x =>
        sumL (List.range M) (fun i => coeff i * ψ i x) *
        sumL (List.range M) (fun i => coeff i * ψ i x)) =
      c * sumL (List.range M) (fun i => coeff i * coeff i) := by
    rw [quad_eq_gram_form, ← sumL_mul_left]
    apply sumL_congr; intro i hi
    have hiM : i < M := List.mem_range.mp hi
    have hinner :
        sumL (List.range M) (fun j => coeff i * coeff j * gramEntry dom ψ i j) =
        sumL (List.range M) (fun j => if j = i then coeff i * coeff i * c else 0) := by
      apply sumL_congr; intro j hj
      have hjM : j < M := List.mem_range.mp hj
      by_cases hij : j = i
      · subst hij; simp [hdiag j hjM]
      · have hne : i ≠ j := fun h => hij h.symm
        simp [hij, horth i hiM j hjM hne]
    rw [hinner, sumL_range_ite_eq M i hiM]
    grind
  rw [hgram] at hexp
  have hineq : c * sumL (List.range M) (fun i => coeff i * coeff i) ≤
      c * (c * sumL dom (fun x => f x * f x)) := by
    have h1 : c * c * sumL dom (fun x => f x * f x) = c * (c * sumL dom (fun x => f x * f x)) := by
      grind
    have h2 : 2 * c * sumL (List.range M) (fun i => coeff i * coeff i) =
        2 * (c * sumL (List.range M) (fun i => coeff i * coeff i)) := by
      grind
    omega
  -- Cancel positive factor `c > 0`
  by_cases hle : sumL (List.range M) (fun i => coeff i * coeff i) ≤ c * sumL dom (fun x => f x * f x)
  · exact hle
  · have hgt : c * sumL dom (fun x => f x * f x) + 1 ≤
        sumL (List.range M) (fun i => coeff i * coeff i) := by omega
    have hmul : c * (c * sumL dom (fun x => f x * f x) + 1) ≤
        c * sumL (List.range M) (fun i => coeff i * coeff i) :=
      Int.mul_le_mul_of_nonneg_left hgt (by omega)
    have hdist : c * (c * sumL dom (fun x => f x * f x) + 1) =
        c * (c * sumL dom (fun x => f x * f x)) + c := by grind
    omega

/-! ### 3. Exact Modular Residue-Class Partition & AP Variance Identity -/

/-- Sum of `f` restricted to the residue class `n ≡ r (mod q)` over `dom`. -/
def resClassSum (dom : List Nat) (f : Nat → Int) (q r : Nat) : Int :=
  sumL dom (fun n => if n % q = r then f n else 0)

/-- Exact partition of `∑_{n ∈ dom} f(n)` into residue classes mod `q > 0`. -/
theorem resClassSum_partition (dom : List Nat) (f : Nat → Int) (q : Nat) (hq : 0 < q) :
    sumL (List.range q) (fun r => resClassSum dom f q r) = sumL dom f := by
  unfold resClassSum
  rw [sumL_comm]
  apply sumL_congr; intro n _
  have hmod : n % q < q := Nat.mod_lt n hq
  have hrew :
      sumL (List.range q) (fun r => if n % q = r then f n else 0) =
      sumL (List.range q) (fun r => if r = n % q then f n else 0) := by
    apply sumL_congr; intro r _
    by_cases h : r = n % q
    · subst h; simp
    · have h' : n % q ≠ r := fun eq => h eq.symm
      simp [h, h']
  rw [hrew, sumL_range_ite_eq q (n % q) hmod]

/-- **Exact Cleared-Denominator Arithmetic-Progression Variance Identity**:
    For any modulus `q > 0`, letting `S(r) = resClassSum dom f q r` and `S_tot = sumL dom f`:
      `∑_{r < q} (q * S(r) - S_tot)² = q² * ∑_{r < q} S(r)² - q * S_tot²`. -/
theorem ap_variance_identity (dom : List Nat) (f : Nat → Int) (q : Nat) (hq : 0 < q) :
    let qI : Int := (q : Int)
    let S_tot := sumL dom f
    sumL (List.range q) (fun r =>
      (qI * resClassSum dom f q r - S_tot) * (qI * resClassSum dom f q r - S_tot)) =
    qI * qI * sumL (List.range q) (fun r => resClassSum dom f q r * resClassSum dom f q r) -
    qI * (S_tot * S_tot) := by
  intro qI S_tot
  have hpart : sumL (List.range q) (fun r => resClassSum dom f q r) = S_tot :=
    resClassSum_partition dom f q hq
  have hexp :
      sumL (List.range q) (fun r =>
        (qI * resClassSum dom f q r - S_tot) * (qI * resClassSum dom f q r - S_tot)) =
      sumL (List.range q) (fun r => qI * qI * (resClassSum dom f q r * resClassSum dom f q r)) +
      sumL (List.range q) (fun r => -(2 * qI * S_tot) * resClassSum dom f q r) +
      sumL (List.range q) (fun _ => S_tot * S_tot) := by
    rw [← sumL_add, ← sumL_add]
    apply sumL_congr; intro r _
    grind
  rw [hexp, sumL_mul_left, sumL_mul_left, hpart, sumL_const, List.length_range]
  grind

/-- Unconditional AP-variance nonnegativity / Cauchy-Schwarz corollary:
    `S_tot² ≤ q * ∑_{r < q} S(q, r)²`. -/
theorem ap_total_sq_le_q_mul_res_sq (dom : List Nat) (f : Nat → Int) (q : Nat) (hq : 0 < q) :
    sumL dom f * sumL dom f ≤
    (q : Int) * sumL (List.range q) (fun r => resClassSum dom f q r * resClassSum dom f q r) := by
  have hid := ap_variance_identity dom f q hq
  dsimp only at hid
  have hnn : 0 ≤ sumL (List.range q) (fun r =>
      ((q : Int) * resClassSum dom f q r - sumL dom f) *
      ((q : Int) * resClassSum dom f q r - sumL dom f)) :=
    sumL_nonneg (List.range q) _ (fun r _ => int_sq_nonneg _)
  have hqpos : (0 : Int) < (q : Int) := by omega
  have hqmul : (q : Int) * (sumL dom f * sumL dom f) ≤
      (q : Int) * ((q : Int) * sumL (List.range q) (fun r => resClassSum dom f q r * resClassSum dom f q r)) := by
    have : (q : Int) * (q : Int) * sumL (List.range q) (fun r => resClassSum dom f q r * resClassSum dom f q r) =
        (q : Int) * ((q : Int) * sumL (List.range q) (fun r => resClassSum dom f q r * resClassSum dom f q r)) := by
      grind
    omega
  by_cases hle : sumL dom f * sumL dom f ≤
      (q : Int) * sumL (List.range q) (fun r => resClassSum dom f q r * resClassSum dom f q r)
  · exact hle
  · have hgt : (q : Int) * sumL (List.range q) (fun r => resClassSum dom f q r * resClassSum dom f q r) + 1 ≤
        sumL dom f * sumL dom f := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hgt (by omega : (0 : Int) ≤ (q : Int))
    have hdist : (q : Int) * ((q : Int) * sumL (List.range q) (fun r => resClassSum dom f q r * resClassSum dom f q r) + 1) =
        (q : Int) * ((q : Int) * sumL (List.range q) (fun r => resClassSum dom f q r * resClassSum dom f q r)) + (q : Int) := by
      grind
    omega

end ParityTools.LargeSieve

#print axioms ParityTools.LargeSieve.large_sieve_gram_bound
#print axioms ParityTools.LargeSieve.typeII_bilinear_large_sieve
#print axioms ParityTools.LargeSieve.bessel_orthogonal_bound
#print axioms ParityTools.LargeSieve.ap_variance_identity
#print axioms ParityTools.LargeSieve.ap_total_sq_le_q_mul_res_sq
