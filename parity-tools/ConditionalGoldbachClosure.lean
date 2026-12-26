/-
  parity-tools/ConditionalGoldbachClosure.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  Conditional Goldbach witness extraction. The caller supplies a sound indicator,
  a lower bound for its count via the decomposition, and the analytic estimates.
  These hypotheses are not established for all even N.

  Chain proved end-to-end:
    Concrete Dirichlet convolution `E = ∑_{n < N} (α * β)(n) W(n)`
      → Exact bilinear reformulation `∑_{a < N} α(a) ∑_{b < N} β(b) K_N(W, a, b)`
      → Cauchy-Schwarz + Large-Sieve Schur-Gram Duality: `E² ≤ Δ * ‖α‖₂² * ‖β‖₂²`
      → Parity Closure: if `Δ * ‖α‖₂² * ‖β‖₂² < (L - U)²`, then `0 < R_main - R_semi + E`
      → Positive indicator sum and soundness give `∃ p < N, IsPrime p ∧ IsPrime (N - p)`.
-/

namespace ParityTools.ConditionalGoldbach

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

def iabs (x : Int) : Int := if 0 ≤ x then x else -x

theorem two_mul_le_iabs_sq_sum (a b g : Int) :
    2 * (a * b * g) ≤ iabs g * (a * a + b * b) := by
  unfold iabs
  split
  · rename_i hg
    have h1 : 0 ≤ g * ((a - b) * (a - b)) := Int.mul_nonneg hg (int_sq_nonneg (a - b))
    grind
  · rename_i hg
    have h1 : 0 ≤ (-g) * ((a + b) * (a + b)) := Int.mul_nonneg (by omega) (int_sq_nonneg (a + b))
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
    rw [h1]; simp only [sumL_add]
    have t1 : sumL l (fun x => sumL l (fun y => (a x * a x) * (b y * b y))) =
        sumL l (fun x => a x * a x) * sumL l (fun y => b y * b y) := by
      simp only [sumL_mul_left, sumL_mul_right]
    have t2 : sumL l (fun x => sumL l (fun y => (a y * a y) * (b x * b x))) =
        sumL l (fun x => a x * a x) * sumL l (fun y => b y * b y) := by
      rw [sumL_comm]; simp only [sumL_mul_left, sumL_mul_right]
    have t3 : sumL l (fun x => sumL l (fun y => -(2 * ((a x * b x) * (a y * b y))))) =
        -(2 * (sumL l (fun x => a x * b x) * sumL l (fun y => a y * b y))) := by
      have hrew : sumL l (fun x => sumL l (fun y => -(2 * ((a x * b x) * (a y * b y))))) =
          sumL l (fun x => sumL l (fun y => (-2) * ((a x * b x) * (a y * b y)))) := by
        congr 1; funext x; congr 1; funext y; omega
      rw [hrew]; simp only [sumL_mul_left, sumL_mul_right]; grind
    rw [t1, t2, t3]; omega
  have hnonneg : 0 ≤ sumL l (fun x => sumL l (fun y =>
      (a x * b y - a y * b x) * (a x * b y - a y * b x))) :=
    sumL_nonneg l _ (fun x _ => sumL_nonneg l _ (fun y _ => int_sq_nonneg _))
  omega

/-! ### 1. Concrete Type-II Convolution + Large-Sieve Gram Bound -/

def dConv (α β : Nat → Int) (n : Nat) : Int :=
  sumL (List.range (n + 1)) (fun a =>
    sumL (List.range (n + 1)) (fun b =>
      if a * b = n then α a * β b else 0))

def cutoffKernel (N : Nat) (W : Nat → Int) (a b : Nat) : Int :=
  if a * b < N then W (a * b) else 0

def gramN (N : Nat) (W : Nat → Int) (b₁ b₂ : Nat) : Int :=
  sumL (List.range N) (fun a => cutoffKernel N W a b₁ * cutoffKernel N W a b₂)

def normSqN (N : Nat) (f : Nat → Int) : Int :=
  sumL (List.range N) (fun x => f x * f x)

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
    intro a; apply sumL_range_extend (n + 1) N hN; intro b hb
    split
    · rename_i hab
      by_cases ha0 : a = 0
      · subst ha0; simp [hα0]
      · have : b ≤ a * b := Nat.le_mul_of_pos_left b (by omega); omega
    · rfl
  have houter :
      sumL (List.range (n + 1)) (fun a =>
        sumL (List.range N) (fun b => if a * b = n then α a * β b else 0)) =
      sumL (List.range N) (fun a =>
        sumL (List.range N) (fun b => if a * b = n then α a * β b else 0)) := by
    apply sumL_range_extend (n + 1) N hN; intro a ha
    rw [sumL_congr (List.range N) _ (fun _ => 0)]
    · exact sumL_zero _
    · intro b _; split
      · rename_i hab
        by_cases hb0 : b = 0
        · subst hb0; simp [hβ0]
        · have : a ≤ a * b := Nat.le_mul_of_pos_right a (by omega); omega
      · rfl
  rw [sumL_congr (List.range (n + 1)) _ _ (fun a _ => hinner a)]
  exact houter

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
    have hnN : n + 1 ≤ N := by have := List.mem_range.mp hn; omega
    rw [dConv_eq_range α β hα0 hβ0 n N hnN, ← sumL_mul_right]
    apply sumL_congr; intro a _; rw [← sumL_mul_right]
    apply sumL_congr; intro b _; split <;> simp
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
      · have h' : a * b ≠ n := fun eq => h eq.symm; simp [h, h']
    rw [hrew, sumL_range_ite_eq N (a * b) hab]
    unfold cutoffKernel; simp only [hab, ite_true]
    exact Int.mul_assoc (α a) (β b) (W (a * b))
  · unfold cutoffKernel; simp only [hab, ite_false, Int.mul_zero]
    rw [sumL_congr (List.range N) _ (fun _ => 0)]
    · exact sumL_zero _
    · intro n hn
      have hnN : n < N := List.mem_range.mp hn
      have hne : a * b ≠ n := by omega
      simp [hne]

theorem typeII_conv_large_sieve_bound (α β W : Nat → Int)
    (hα0 : α 0 = 0) (hβ0 : β 0 = 0) (N : Nat) (Δ : Int)
    (hgram : ∀ b₁ < N, sumL (List.range N) (fun b₂ => iabs (gramN N W b₁ b₂)) ≤ Δ) :
    sumL (List.range N) (fun n => dConv α β n * W n) *
    sumL (List.range N) (fun n => dConv α β n * W n) ≤
    Δ * normSqN N α * normSqN N β := by
  rw [typeII_conv_as_bilinear α β W hα0 hβ0 N]
  have hcs := cauchy_schwarz_list (List.range N) α
    (fun a => sumL (List.range N) (fun b => β b * cutoffKernel N W a b))
  have hquad :
      sumL (List.range N) (fun a =>
        sumL (List.range N) (fun b => β b * cutoffKernel N W a b) *
        sumL (List.range N) (fun b => β b * cutoffKernel N W a b)) ≤
      Δ * normSqN N β := by
    have hexp :
        sumL (List.range N) (fun a =>
          sumL (List.range N) (fun b => β b * cutoffKernel N W a b) *
          sumL (List.range N) (fun b => β b * cutoffKernel N W a b)) =
        sumL (List.range N) (fun b₁ => sumL (List.range N) (fun b₂ =>
          β b₁ * β b₂ * gramN N W b₁ b₂)) := by
      have h1 :
          sumL (List.range N) (fun a =>
            sumL (List.range N) (fun b => β b * cutoffKernel N W a b) *
            sumL (List.range N) (fun b => β b * cutoffKernel N W a b)) =
          sumL (List.range N) (fun a =>
            sumL (List.range N) (fun b₁ => sumL (List.range N) (fun b₂ =>
              β b₁ * β b₂ * (cutoffKernel N W a b₁ * cutoffKernel N W a b₂)))) := by
        apply sumL_congr; intro a _; rw [← sumL_mul_right]
        apply sumL_congr; intro b₁ _; rw [← sumL_mul_left]
        apply sumL_congr; intro b₂ _; grind
      rw [h1, sumL_comm]; apply sumL_congr; intro b₁ _
      rw [sumL_comm]; apply sumL_congr; intro b₂ _
      exact sumL_mul_left (List.range N) (β b₁ * β b₂) _
    rw [hexp]
    have hsymm : ∀ b₁ b₂, gramN N W b₁ b₂ = gramN N W b₂ b₁ := by
      intro b₁ b₂; unfold gramN; apply sumL_congr; intro a _; exact Int.mul_comm _ _
    have h2 :
        2 * sumL (List.range N) (fun b₁ => sumL (List.range N) (fun b₂ =>
          β b₁ * β b₂ * gramN N W b₁ b₂)) ≤
        2 * (Δ * normSqN N β) := by
      rw [← sumL_mul_left]
      have hstep1 :
          sumL (List.range N) (fun b₁ => 2 * sumL (List.range N) (fun b₂ =>
            β b₁ * β b₂ * gramN N W b₁ b₂)) ≤
          sumL (List.range N) (fun b₁ => sumL (List.range N) (fun b₂ =>
            iabs (gramN N W b₁ b₂) * (β b₁ * β b₁ + β b₂ * β b₂))) := by
        apply sumL_le_sumL; intro b₁ _; rw [← sumL_mul_left]
        apply sumL_le_sumL; intro b₂ _
        exact two_mul_le_iabs_sq_sum (β b₁) (β b₂) (gramN N W b₁ b₂)
      have hsplit :
          sumL (List.range N) (fun b₁ => sumL (List.range N) (fun b₂ =>
            iabs (gramN N W b₁ b₂) * (β b₁ * β b₁ + β b₂ * β b₂))) =
          2 * sumL (List.range N) (fun b₁ =>
            (β b₁ * β b₁) * sumL (List.range N) (fun b₂ => iabs (gramN N W b₁ b₂))) := by
        have hadd :
            sumL (List.range N) (fun b₁ => sumL (List.range N) (fun b₂ =>
              iabs (gramN N W b₁ b₂) * (β b₁ * β b₁ + β b₂ * β b₂))) =
            sumL (List.range N) (fun b₁ => sumL (List.range N) (fun b₂ =>
              iabs (gramN N W b₁ b₂) * (β b₁ * β b₁))) +
            sumL (List.range N) (fun b₁ => sumL (List.range N) (fun b₂ =>
              iabs (gramN N W b₁ b₂) * (β b₂ * β b₂))) := by
          rw [← sumL_add]; apply sumL_congr; intro b₁ _
          rw [← sumL_add]; apply sumL_congr; intro b₂ _; exact Int.mul_add _ _ _
        rw [hadd]
        have hl :
            sumL (List.range N) (fun b₁ => sumL (List.range N) (fun b₂ =>
              iabs (gramN N W b₁ b₂) * (β b₁ * β b₁))) =
            sumL (List.range N) (fun b₁ =>
              (β b₁ * β b₁) * sumL (List.range N) (fun b₂ => iabs (gramN N W b₁ b₂))) := by
          apply sumL_congr; intro b₁ _; rw [sumL_mul_right, Int.mul_comm]
        have hr :
            sumL (List.range N) (fun b₁ => sumL (List.range N) (fun b₂ =>
              iabs (gramN N W b₁ b₂) * (β b₂ * β b₂))) =
            sumL (List.range N) (fun b₁ =>
              (β b₁ * β b₁) * sumL (List.range N) (fun b₂ => iabs (gramN N W b₁ b₂))) := by
          rw [sumL_comm]; apply sumL_congr; intro b₂ _
          rw [sumL_mul_right, Int.mul_comm]; congr 1
          apply sumL_congr; intro b₁ _; rw [hsymm]
        rw [hl, hr]; omega
      have hbd :
          sumL (List.range N) (fun b₁ =>
            (β b₁ * β b₁) * sumL (List.range N) (fun b₂ => iabs (gramN N W b₁ b₂))) ≤
          Δ * normSqN N β := by
        unfold normSqN; rw [← sumL_mul_left]
        apply sumL_le_sumL; intro b₁ hb₁
        have hb1N : b₁ < N := List.mem_range.mp hb₁
        have hmul := Int.mul_le_mul_of_nonneg_left (hgram b₁ hb1N) (int_sq_nonneg (β b₁))
        rw [Int.mul_comm Δ (β b₁ * β b₁)]; exact hmul
      omega
    omega
  have ha2 : 0 ≤ normSqN N α := sumL_nonneg (List.range N) _ (fun a _ => int_sq_nonneg (α a))
  have hmul := Int.mul_le_mul_of_nonneg_left hquad ha2
  have hassoc : normSqN N α * (Δ * normSqN N β) = Δ * normSqN N α * normSqN N β := by grind
  unfold normSqN at hcs hmul hassoc ⊢
  omega

/-! ### 2. Explicit Conditional Analytic Input & End-to-End Witness Extraction -/

/-- Witness extraction from any positive 0/1 indicator sum over `List.range N`. -/
theorem exists_witness_of_indicator_sum_pos (N : Nat) (pred : Nat → Bool)
    (hpos : 0 < sumL (List.range N) (fun p => if pred p then (1 : Int) else 0)) :
    ∃ p < N, pred p = true := by
  have haux : ∀ (l : List Nat),
      0 < sumL l (fun p => if pred p then (1 : Int) else 0) →
      ∃ p ∈ l, pred p = true := by
    intro l
    induction l with
    | nil => intro h; simp [sumL_nil] at h
    | cons x xs ih =>
      intro h
      simp only [sumL_cons] at h
      cases hx : pred x with
      | true => exact ⟨x, List.mem_cons_self .., hx⟩
      | false =>
        simp only [hx, Bool.false_eq_true, ite_false] at h
        have ⟨p, hp, hpt⟩ := ih (by omega)
        exact ⟨p, List.mem_cons_of_mem _ hp, hpt⟩
  have ⟨p, hp, hpt⟩ := haux (List.range N) hpos
  exact ⟨p, List.mem_range.mp hp, hpt⟩

def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-- **Explicit Conditional Analytic Input for Binary Goldbach Parity Closure**:
    Bundles the exact open analytic estimates (sieve lower bound `L`, semiprime upper
    bound `U < L`, Type-II Gram cancellation `Δ`, and margin `Δ * ‖α‖₂² * ‖β‖₂² < (L - U)²`)
    as an explicit structure argument — ZERO global axioms. -/
structure GoldbachAnalyticInput where
  N : Nat
  isPrimePair : Nat → Bool
  hPair_sound : ∀ p < N, isPrimePair p = true → IsPrime p ∧ IsPrime (N - p)
  α : Nat → Int
  β : Nat → Int
  W : Nat → Int
  hα0 : α 0 = 0
  hβ0 : β 0 = 0
  R_main : Int
  R_semi : Int
  L : Int
  U : Int
  Δ : Int
  hL : L ≤ R_main
  hU : R_semi ≤ U
  hgap : U < L
  hgram : ∀ b₁ < N, sumL (List.range N) (fun b₂ => iabs (gramN N W b₁ b₂)) ≤ Δ
  hmargin : Δ * normSqN N α * normSqN N β < (L - U) * (L - U)
  hdecomp : R_main - R_semi + sumL (List.range N) (fun n => dConv α β n * W n) ≤
            sumL (List.range N) (fun p => if isPrimePair p then (1 : Int) else 0)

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

/-- The decomposition and bounds force a positive count of certified prime pairs. -/
theorem goldbach_witness_of_analytic_input (H : GoldbachAnalyticInput) :
    ∃ p < H.N, IsPrime p ∧ IsPrime (H.N - p) := by
  let E := sumL (List.range H.N) (fun n => dConv H.α H.β n * H.W n)
  have hls : E * E ≤ H.Δ * normSqN H.N H.α * normSqN H.N H.β :=
    typeII_conv_large_sieve_bound H.α H.β H.W H.hα0 H.hβ0 H.N H.Δ H.hgram
  have hm := H.hmargin
  have hg := H.hgap
  have hsq : E * E < (H.L - H.U) * (H.L - H.U) := by omega
  have ⟨hlo, _⟩ := abs_lt_of_sq_lt E (H.L - H.U) (by omega : 0 < H.L - H.U) hsq
  have hpos : 0 < sumL (List.range H.N) (fun p => if H.isPrimePair p then (1 : Int) else 0) := by
    have hd := H.hdecomp
    have hL := H.hL
    have hU := H.hU
    dsimp only [E] at hlo
    omega
  obtain ⟨p, hp, h⟩ := exists_witness_of_indicator_sum_pos H.N H.isPrimePair hpos
  exact ⟨p, hp, H.hPair_sound p hp h⟩

/-- A flag selecting zero cannot certify a prime pair. -/
example (H : GoldbachAnalyticInput) (h : 0 < H.N) : H.isPrimePair 0 ≠ true := by
  intro h0
  have := (H.hPair_sound 0 h h0).1.1
  omega

/-- Concrete instance of all hypotheses for 4 = 2 + 2. -/
example : ∃ p < 4, IsPrime p ∧ IsPrime (4 - p) := by
  have h2 : IsPrime 2 := by
    refine ⟨by decide, fun d hd => ?_⟩
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd
    omega
  exact goldbach_witness_of_analytic_input {
    N := 4, isPrimePair := fun p => p == 2
    hPair_sound := by
      intro p _ hp
      have : p = 2 := by simpa using hp
      subst p
      exact ⟨h2, h2⟩
    α := fun _ => 0, β := fun _ => 0, W := fun _ => 0
    hα0 := rfl, hβ0 := rfl, R_main := 1, R_semi := 0, L := 1, U := 0, Δ := 0
    hL := by decide
    hU := by decide
    hgap := by decide
    hgram := by
      intro b hb
      have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    hmargin := by decide
    hdecomp := by decide }

end ParityTools.ConditionalGoldbach

#print axioms ParityTools.ConditionalGoldbach.typeII_conv_large_sieve_bound
#print axioms ParityTools.ConditionalGoldbach.exists_witness_of_indicator_sum_pos
#print axioms ParityTools.ConditionalGoldbach.goldbach_witness_of_analytic_input
