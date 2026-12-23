/-
  parity-tools/TypeIIDispersion.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry).

  End-to-end concrete bridge connecting:
  1. Concrete Dirichlet convolution `dConv (α, β)` over `0..N-1`;
  2. Exact bilinear reformulation (`typeII_conv_as_bilinear`):
       ∑_{n < N} (α * β)(n) W(n) = ∑_{a < N} α(a) ∑_{b < N} β(b) K_N(W, a, b),
     where `K_N(W, a, b) = if a * b < N then W (a * b) else 0`;
  3. Concrete Type-II Bilinear Dispersion Bound (`typeII_dispersion_bound`):
       (∑_{n < N} (α * β)(n) W(n))² ≤ ‖α‖₂² * (Diag_N(β, W) + OffDiag_N(β, W));
  4. Support-restricted Type-II block identity (`typeII_support_bilinear`);
  5. Concrete Parity-Closure Reduction (`typeII_parity_closure`):
     given sieve lower bound `L`, semiprime upper bound `U < L`, and a Type-II
     bilinear dispersion error `E = ∑_{n < N} (α * β)(n) W(n)` satisfying
     `‖α‖₂² * (D + O) < (L - U)²`, concludes `0 < R_main - R_semi + E` and
     `0 < R_main - R_semi - E` unconditionally.
-/

namespace ParityTools.TypeII

/-! ### 0. Finite List Sum Primitives (self-contained, zero external imports) -/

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
  | cons _ xs ih => simp only [sumL_cons, ih, Int.mul_add]

theorem sumL_mul_right {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumL l (fun x => f x * c) = sumL l f * c := by
  induction l with
  | nil => simp [sumL_nil]
  | cons _ xs ih => simp only [sumL_cons, ih, Int.add_mul]

theorem sumL_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) : sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumL_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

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

theorem sumL_range_extend (m n : Nat) (hmn : m ≤ n) (f : Nat → Int)
    (hzero : ∀ k, m ≤ k → f k = 0) :
    sumL (List.range m) f = sumL (List.range n) f := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hle : m ≤ k := by omega
      rw [List.range_succ, sumL_append, sumL_cons, sumL_nil, hzero k hle]
      have := ih hle
      omega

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

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    have eq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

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
      have hneg : ∀ (u : Int), -u = (-1) * u := fun u => by omega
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

/-! ### 1. Concrete Dirichlet Convolution ↔ Type-II Bilinear Sum -/

/-- Exact Dirichlet convolution `(α * β)(n)` (same definition as `DirichletConvRing.dConvVal`). -/
def dConv (α β : Nat → Int) (n : Nat) : Int :=
  sumL (List.range (n + 1)) (fun a =>
    sumL (List.range (n + 1)) (fun b =>
      if a * b = n then α a * β b else 0))

/-- Cutoff bilinear kernel `K_N(W, a, b) = if a * b < N then W (a * b) else 0`. -/
def cutoffKernel (N : Nat) (W : Nat → Int) (a b : Nat) : Int :=
  if a * b < N then W (a * b) else 0

/-- Extending the factor range of `dConv α β n` from `n + 1` to any `N ≥ n + 1`. -/
theorem dConv_eq_range (α β : Nat → Int) (hα0 : α 0 = 0) (hβ0 : β 0 = 0)
    (n N : Nat) (hN : n + 1 ≤ N) :
    dConv α β n =
    sumL (List.range N) (fun a =>
      sumL (List.range N) (fun b =>
        if a * b = n then α a * β b else 0)) := by
  unfold dConv
  have hinner : ∀ a,
      sumL (List.range (n + 1)) (fun b => if a * b = n then α a * β b else 0) =
      sumL (List.range N) (fun b => if a * b = n then α a * β b else 0) := by
    intro a
    apply sumL_range_extend (n + 1) N hN
    intro b hb
    split
    · rename_i hab
      by_cases ha0 : a = 0
      · subst ha0; simp [hα0]
      · have : b ≤ a * b := Nat.le_mul_of_pos_left b (by omega)
        omega
    · rfl
  have houter :
      sumL (List.range (n + 1)) (fun a =>
        sumL (List.range N) (fun b => if a * b = n then α a * β b else 0)) =
      sumL (List.range N) (fun a =>
        sumL (List.range N) (fun b => if a * b = n then α a * β b else 0)) := by
    apply sumL_range_extend (n + 1) N hN
    intro a ha
    rw [sumL_congr (List.range N) _ (fun _ => 0)]
    · exact sumL_zero _
    · intro b _
      split
      · rename_i hab
        by_cases hb0 : b = 0
        · subst hb0; simp [hβ0]
        · have : a ≤ a * b := Nat.le_mul_of_pos_right a (by omega)
          omega
      · rfl
  rw [sumL_congr (List.range (n + 1)) _ _ (fun a _ => hinner a)]
  exact houter

/-- **Exact Type-II Convolution-to-Bilinear Identity**:
    For any arithmetic functions `α, β` vanishing at `0` and any weight `W : Nat → Int`,
      `∑_{n < N} (α * β)(n) * W(n) = ∑_{a < N} α(a) * ∑_{b < N} β(b) * K_N(W, a, b)`. -/
theorem typeII_conv_as_bilinear (α β W : Nat → Int)
    (hα0 : α 0 = 0) (hβ0 : β 0 = 0) (N : Nat) :
    sumL (List.range N) (fun n => dConv α β n * W n) =
    sumL (List.range N) (fun a =>
      α a * sumL (List.range N) (fun b => β b * cutoffKernel N W a b)) := by
  have h1 :
      sumL (List.range N) (fun n => dConv α β n * W n) =
      sumL (List.range N) (fun n =>
        sumL (List.range N) (fun a =>
          sumL (List.range N) (fun b =>
            if a * b = n then α a * β b * W n else 0))) := by
    apply sumL_congr; intro n hn
    have hnN : n + 1 ≤ N := by
      have := List.mem_range.mp hn
      omega
    rw [dConv_eq_range α β hα0 hβ0 n N hnN, ← sumL_mul_right]
    apply sumL_congr; intro a _
    rw [← sumL_mul_right]
    apply sumL_congr; intro b _
    split <;> simp
  rw [h1, sumL_comm]
  apply sumL_congr; intro a _
  rw [sumL_comm, ← sumL_mul_left]
  apply sumL_congr; intro b _
  by_cases hab : a * b < N
  · have hrew :
        sumL (List.range N) (fun n => if a * b = n then α a * β b * W n else 0) =
        sumL (List.range N) (fun n => if n = a * b then α a * β b * W n else 0) := by
      apply sumL_congr; intro n _
      by_cases h : n = a * b
      · subst h; simp
      · have h' : a * b ≠ n := fun eq => h eq.symm
        simp [h, h']
    rw [hrew, sumL_range_ite_eq N (a * b) hab]
    unfold cutoffKernel
    simp only [hab, ite_true]
    exact Int.mul_assoc (α a) (β b) (W (a * b))
  · unfold cutoffKernel
    simp only [hab, ite_false, Int.mul_zero]
    rw [sumL_congr (List.range N) _ (fun _ => 0)]
    · exact sumL_zero _
    · intro n hn
      have hnN : n < N := List.mem_range.mp hn
      have hne : a * b ≠ n := by omega
      simp [hne]

/-! ### 2. Concrete Type-II Diagonal / Off-Diagonal Dispersion Bound -/

/-- L² norm squared of `α` over `0..N-1`. -/
def normSqN (N : Nat) (α : Nat → Int) : Int :=
  sumL (List.range N) (fun a => α a * α a)

/-- Diagonal dispersion term over `b < N`. -/
def typeIIDiag (N : Nat) (β W : Nat → Int) : Int :=
  sumL (List.range N) (fun b =>
    β b * β b * sumL (List.range N) (fun a => cutoffKernel N W a b * cutoffKernel N W a b))

/-- Off-diagonal dispersion term over `b₁ ≠ b₂ < N`. -/
def typeIIOffDiag (N : Nat) (β W : Nat → Int) : Int :=
  sumL (List.range N) (fun b₁ =>
    sumL (List.range N) (fun b₂ =>
      if b₁ = b₂ then 0 else
        β b₁ * β b₂ * sumL (List.range N) (fun a => cutoffKernel N W a b₁ * cutoffKernel N W a b₂)))

/-- Exact quadratic expansion of `∑_{a < N} (∑_{b < N} β(b) K_N(W, a, b))² = Diag + OffDiag`. -/
theorem typeII_inner_sq_split (N : Nat) (β W : Nat → Int) :
    sumL (List.range N) (fun a =>
      sumL (List.range N) (fun b => β b * cutoffKernel N W a b) *
      sumL (List.range N) (fun b => β b * cutoffKernel N W a b)) =
    typeIIDiag N β W + typeIIOffDiag N β W := by
  have hexp :
      sumL (List.range N) (fun a =>
        sumL (List.range N) (fun b => β b * cutoffKernel N W a b) *
        sumL (List.range N) (fun b => β b * cutoffKernel N W a b)) =
      sumL (List.range N) (fun b₁ =>
        sumL (List.range N) (fun b₂ =>
          β b₁ * β b₂ *
          sumL (List.range N) (fun a => cutoffKernel N W a b₁ * cutoffKernel N W a b₂))) := by
    have h1 :
        sumL (List.range N) (fun a =>
          sumL (List.range N) (fun b => β b * cutoffKernel N W a b) *
          sumL (List.range N) (fun b => β b * cutoffKernel N W a b)) =
        sumL (List.range N) (fun a =>
          sumL (List.range N) (fun b₁ =>
            sumL (List.range N) (fun b₂ =>
              β b₁ * β b₂ * (cutoffKernel N W a b₁ * cutoffKernel N W a b₂)))) := by
      apply sumL_congr; intro a _
      rw [← sumL_mul_right]
      apply sumL_congr; intro b₁ _
      rw [← sumL_mul_left]
      apply sumL_congr; intro b₂ _
      grind
    rw [h1, sumL_comm]
    apply sumL_congr; intro b₁ _
    rw [sumL_comm]
    apply sumL_congr; intro b₂ _
    exact sumL_mul_left (List.range N) (β b₁ * β b₂) _
  rw [hexp]
  unfold typeIIDiag typeIIOffDiag
  rw [← sumL_add]
  apply sumL_congr; intro b₁ hb₁
  have hb1N : b₁ < N := List.mem_range.mp hb₁
  have hdiag :
      β b₁ * β b₁ * sumL (List.range N) (fun a => cutoffKernel N W a b₁ * cutoffKernel N W a b₁) =
      sumL (List.range N) (fun b₂ =>
        if b₁ = b₂ then
          β b₁ * β b₂ * sumL (List.range N) (fun a => cutoffKernel N W a b₁ * cutoffKernel N W a b₂)
        else 0) := by
    have hrew :
        sumL (List.range N) (fun b₂ =>
          if b₁ = b₂ then
            β b₁ * β b₂ * sumL (List.range N) (fun a => cutoffKernel N W a b₁ * cutoffKernel N W a b₂)
          else 0) =
        sumL (List.range N) (fun b₂ =>
          if b₂ = b₁ then
            β b₁ * β b₂ * sumL (List.range N) (fun a => cutoffKernel N W a b₁ * cutoffKernel N W a b₂)
          else 0) := by
      apply sumL_congr; intro b₂ _
      by_cases h : b₂ = b₁
      · subst h; simp
      · have h' : b₁ ≠ b₂ := fun eq => h eq.symm
        simp [h, h']
    rw [hrew, sumL_range_ite_eq N b₁ hb1N]
  rw [hdiag, ← sumL_add]
  apply sumL_congr; intro b₂ _
  by_cases h : b₁ = b₂
  · simp [h]
  · simp [h]

/-- **Concrete Type-II Bilinear Dispersion Bound**:
    For any arithmetic functions `α, β` with `α 0 = β 0 = 0` and any weight `W`:
      `(∑_{n < N} (α * β)(n) * W(n))² ≤ normSqN N α * (typeIIDiag N β W + typeIIOffDiag N β W)`. -/
theorem typeII_dispersion_bound (α β W : Nat → Int)
    (hα0 : α 0 = 0) (hβ0 : β 0 = 0) (N : Nat) :
    sumL (List.range N) (fun n => dConv α β n * W n) *
    sumL (List.range N) (fun n => dConv α β n * W n) ≤
    normSqN N α * (typeIIDiag N β W + typeIIOffDiag N β W) := by
  rw [typeII_conv_as_bilinear α β W hα0 hβ0 N]
  have hcs := cauchy_schwarz_list (List.range N) α
    (fun a => sumL (List.range N) (fun b => β b * cutoffKernel N W a b))
  rw [typeII_inner_sq_split N β W] at hcs
  exact hcs

/-! ### 3. End-to-End Type-II Parity-Closure Theorem -/

/-- Helper: if `e * e < m * m` and `0 < m`, then `-m < e ∧ e < m`. -/
theorem abs_lt_of_sq_lt (e m : Int) (hm : 0 < m) (hsq : e * e < m * m) :
    -m < e ∧ e < m := by
  constructor
  · by_cases h : -m < e
    · exact h
    · have h2 : m ≤ -e := by omega
      have h3 : m * m ≤ (-e) * (-e) := Int.mul_le_mul h2 h2 (by omega) (by omega)
      have h4 : (-e) * (-e) = e * e := Int.neg_mul_neg e e
      omega
  · by_cases h : e < m
    · exact h
    · have h1 : m ≤ e := by omega
      have h2 : m * m ≤ e * e := Int.mul_le_mul h1 h1 (by omega) (by omega)
      omega

/-- **Concrete End-to-End Type-II Parity-Closure Theorem**:
    Suppose:
    - Main sieve lower bound `L ≤ R_main`,
    - Semiprime pollution upper bound `R_semi ≤ U`, with `U < L`,
    - Type-II bilinear remainder `E = ∑_{n < N} (α * β)(n) * W(n)`,
    - Diagonal bound `typeIIDiag N β W ≤ D` and off-diagonal cancellation `typeIIOffDiag N β W ≤ O`,
    - And `normSqN N α * (D + O) < (L - U)²`.
    Then BOTH `0 < R_main - R_semi + E` and `0 < R_main - R_semi - E` hold unconditionally. -/
theorem typeII_parity_closure
    (α β W : Nat → Int) (hα0 : α 0 = 0) (hβ0 : β 0 = 0) (N : Nat)
    (R_main R_semi L U D O : Int)
    (hL : L ≤ R_main)
    (hU : R_semi ≤ U)
    (hgap : U < L)
    (hD : typeIIDiag N β W ≤ D)
    (hO : typeIIOffDiag N β W ≤ O)
    (hdisp : normSqN N α * (D + O) < (L - U) * (L - U)) :
    let E := sumL (List.range N) (fun n => dConv α β n * W n)
    0 < R_main - R_semi + E ∧ 0 < R_main - R_semi - E := by
  intro E
  have hnorm : 0 ≤ normSqN N α :=
    sumL_nonneg (List.range N) _ (fun a _ => int_sq_nonneg (α a))
  have hbound : E * E ≤ normSqN N α * (typeIIDiag N β W + typeIIOffDiag N β W) :=
    typeII_dispersion_bound α β W hα0 hβ0 N
  have hDO : typeIIDiag N β W + typeIIOffDiag N β W ≤ D + O := by omega
  have hmul : normSqN N α * (typeIIDiag N β W + typeIIOffDiag N β W) ≤ normSqN N α * (D + O) :=
    Int.mul_le_mul_of_nonneg_left hDO hnorm
  have hsq : E * E < (L - U) * (L - U) := by omega
  have ⟨hlo, hhi⟩ := abs_lt_of_sq_lt E (L - U) (by omega) hsq
  omega

end ParityTools.TypeII

#print axioms ParityTools.TypeII.typeII_conv_as_bilinear
#print axioms ParityTools.TypeII.typeII_dispersion_bound
#print axioms ParityTools.TypeII.typeII_parity_closure
