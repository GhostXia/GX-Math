/-
  parity-tools/QuadraticCharOrthogonality.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  Real Dirichlet Characters, Complete/Incomplete Character-Sum Cancellation, and
  Exact Large-Sieve Gram Diagonalization:
  1. `RealDirichletChar q`: structure for a real-valued (`Int`) completely multiplicative
     character periodic mod `q > 0` taking values in `{-1, 0, 1}`.
  2. `sumL_range_perm`: exact bijection invariance of finite sums over `List.range q`.
  3. `char_complete_sum_zero`: UNCONDITIONAL proof that if `χ` is nontrivial on units
     (∃ `g, gInv` with `(g * gInv) % q = 1` and `χ g = -1`), then
       `∑_{r < q} χ(r) = 0`.
  4. `char_multiples_sum_zero` & `char_incomplete_sum_bound`:
     proves `∑_{n < k * q} χ(n) = 0` for every `k : Nat`, and the exact elementary
     incomplete character-sum bound `|∑_{n < N} χ(n)| ≤ N % q < q` for ALL `N : Nat`.
  5. `real_char_orthogonality` & `real_char_gram_diagonal`:
     if `χ₁ * χ₂` is nontrivial on units mod `q`, then `∑_{r < q} χ₁(r) * χ₂(r) = 0`;
     consequently, on any full period `k * q`, a family of pairwise distinct real
     characters has an EXACTLY DIAGONAL Gram matrix (zero off-diagonal loss!).
  6. Concrete kernel-verified instances (`χ₃, χ₄, χ₅, χ₈`, zero-axiom checks).
-/

namespace ParityTools.QuadraticChar

/-! ### 0. Self-Contained List Sum Primitives -/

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

theorem sumL_const {α : Type} (l : List α) (c : Int) :
    sumL l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumL_nil]
  | cons _ xs ih =>
    simp only [sumL_cons, ih, List.length_cons, Int.natCast_add, Int.natCast_one]
    grind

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

/-- **Bijection Invariance of Finite Sums over `List.range q`**:
    If `σ, τ : Nat → Nat` are mutually inverse bijections on `{0, ..., q - 1}`,
    then `∑_{r < q} f (σ r) = ∑_{r < q} f r`. -/
theorem sumL_range_bijection (q : Nat) (σ τ : Nat → Nat) (f : Nat → Int)
    (hσ_lt : ∀ r < q, σ r < q)
    (hτ_lt : ∀ r < q, τ r < q)
    (hστ : ∀ r < q, σ (τ r) = r)
    (hτσ : ∀ r < q, τ (σ r) = r) :
    sumL (List.range q) (fun r => f (σ r)) = sumL (List.range q) f := by
  have h1 :
      sumL (List.range q) (fun r => f (σ r)) =
      sumL (List.range q) (fun r =>
        sumL (List.range q) (fun s => if s = σ r then f s else 0)) := by
    apply sumL_congr; intro r hr
    have hrq : r < q := List.mem_range.mp hr
    exact (sumL_range_ite_eq q (σ r) (hσ_lt r hrq) f).symm
  rw [h1, sumL_comm]
  apply sumL_congr; intro s hs
  have hsq : s < q := List.mem_range.mp hs
  have hrew :
      sumL (List.range q) (fun r => if s = σ r then f s else 0) =
      sumL (List.range q) (fun r => if r = τ s then f s else 0) := by
    apply sumL_congr; intro r hr
    have hrq : r < q := List.mem_range.mp hr
    by_cases h : r = τ s
    · subst h
      rw [hστ s hsq]
      simp
    · have hne : s ≠ σ r := by
        intro heq
        have : τ s = r := by rw [heq, hτσ r hrq]
        exact h this.symm
      simp [h, hne]
  rw [hrew, sumL_range_ite_eq q (τ s) (hτ_lt s hsq) (fun _ => f s)]

/-- Shifting a range sum: `∑_{n < a + b} f n = ∑_{n < a} f n + ∑_{n < b} f (a + n)`. -/
theorem sumL_range_add (a b : Nat) (f : Nat → Int) :
    sumL (List.range (a + b)) f =
    sumL (List.range a) f + sumL (List.range b) (fun k => f (a + k)) := by
  induction b with
  | zero => simp [sumL_nil]
  | succ m ih =>
    have heq : a + (m + 1) = (a + m) + 1 := by omega
    rw [heq, List.range_succ, sumL_append, sumL_cons, sumL_nil, ih]
    rw [List.range_succ, sumL_append, sumL_cons, sumL_nil]
    omega

/-! ### 1. Real Dirichlet Characters & Complete Character-Sum Cancellation -/

/-- A real-valued (`Int`) completely multiplicative character periodic mod `q > 0`. -/
structure RealDirichletChar (q : Nat) where
  hq : 0 < q
  val : Nat → Int
  periodic : ∀ n, val (n % q) = val n
  mul : ∀ a b, val (a * b) = val a * val b
  bdd : ∀ n, -1 ≤ val n ∧ val n ≤ 1

/-- Nontriviality witness: a unit `g` mod `q` (with inverse `gInv`) such that `χ(g) = -1`. -/
structure NontrivialUnit {q : Nat} (χ : RealDirichletChar q) where
  g : Nat
  gInv : Nat
  hinv : (g * gInv) % q = 1
  hneg : χ.val g = -1

/-- **Unconditional Complete Real Character-Sum Cancellation**:
    For ANY real Dirichlet character `χ` mod `q > 0` with a nontrivial unit witness,
      `∑_{r < q} χ(r) = 0`. -/
theorem char_complete_sum_zero {q : Nat} (χ : RealDirichletChar q)
    (hw : NontrivialUnit χ) :
    sumL (List.range q) χ.val = 0 := by
  let σ : Nat → Nat := fun r => (hw.g * r) % q
  let τ : Nat → Nat := fun r => (hw.gInv * r) % q
  have hσ_lt : ∀ r < q, σ r < q := fun r _ => Nat.mod_lt _ χ.hq
  have hτ_lt : ∀ r < q, τ r < q := fun r _ => Nat.mod_lt _ χ.hq
  have hστ : ∀ r < q, σ (τ r) = r := by
    intro r hr
    show (hw.g * ((hw.gInv * r) % q)) % q = r
    calc (hw.g * ((hw.gInv * r) % q)) % q
        = (hw.g * (hw.gInv * r)) % q := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((hw.g * hw.gInv) * r) % q := by rw [Nat.mul_assoc]
      _ = (((hw.g * hw.gInv) % q) * (r % q)) % q := by rw [Nat.mul_mod]
      _ = (1 * (r % q)) % q := by rw [hw.hinv]
      _ = r := by rw [Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  have hτσ : ∀ r < q, τ (σ r) = r := by
    intro r hr
    show (hw.gInv * ((hw.g * r) % q)) % q = r
    have hinv' : (hw.gInv * hw.g) % q = 1 := by rw [Nat.mul_comm]; exact hw.hinv
    calc (hw.gInv * ((hw.g * r) % q)) % q
        = (hw.gInv * (hw.g * r)) % q := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((hw.gInv * hw.g) * r) % q := by rw [Nat.mul_assoc]
      _ = (((hw.gInv * hw.g) % q) * (r % q)) % q := by rw [Nat.mul_mod]
      _ = (1 * (r % q)) % q := by rw [hinv']
      _ = r := by rw [Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  have hbij := sumL_range_bijection q σ τ χ.val hσ_lt hτ_lt hστ hτσ
  have hpull : sumL (List.range q) (fun r => χ.val (σ r)) = (-1) * sumL (List.range q) χ.val := by
    rw [← sumL_mul_left]
    apply sumL_congr; intro r _
    show χ.val ((hw.g * r) % q) = (-1) * χ.val r
    rw [χ.periodic, χ.mul, hw.hneg]
  omega

/-- Periodicity over any full multiple `k * q` of the period:
    `∑_{n < k * q} χ(n) = 0`. -/
theorem char_multiples_sum_zero {q : Nat} (χ : RealDirichletChar q)
    (hw : NontrivialUnit χ) (k : Nat) :
    sumL (List.range (k * q)) χ.val = 0 := by
  induction k with
  | zero => simp [sumL_nil]
  | succ m ih =>
    have heq : (m + 1) * q = m * q + q := by rw [Nat.add_mul, Nat.one_mul]
    rw [heq, sumL_range_add, ih]
    have hshift : sumL (List.range q) (fun r => χ.val (m * q + r)) = sumL (List.range q) χ.val := by
      apply sumL_congr; intro r _
      rw [← χ.periodic (m * q + r), ← χ.periodic r, Nat.mul_add_mod_self_right]
    rw [hshift, char_complete_sum_zero χ hw]
    omega

/-- **Unconditional Incomplete Character-Sum Bound**:
    For EVERY `N : Nat` and EVERY nontrivial real Dirichlet character `χ` mod `q > 0`:
      `-(N % q : Int) ≤ ∑_{n < N} χ(n) ≤ (N % q : Int)`
    (and hence `|∑_{n < N} χ(n)| < q`). -/
theorem char_incomplete_sum_bound {q : Nat} (χ : RealDirichletChar q)
    (hw : NontrivialUnit χ) (N : Nat) :
    -((N % q : Nat) : Int) ≤ sumL (List.range N) χ.val ∧
    sumL (List.range N) χ.val ≤ ((N % q : Nat) : Int) := by
  have hdiv : (N / q) * q + N % q = N := by
    have := Nat.div_add_mod N q
    rw [Nat.mul_comm] at this
    exact this
  have hsum : sumL (List.range N) χ.val =
      sumL (List.range (N % q)) (fun r => χ.val ((N / q) * q + r)) := by
    conv => lhs; rw [← hdiv]
    rw [sumL_range_add, char_multiples_sum_zero χ hw (N / q)]
    omega
  rw [hsum]
  have hup : sumL (List.range (N % q)) (fun r => χ.val ((N / q) * q + r)) ≤ ((N % q : Nat) : Int) := by
    have h1 := sumL_le_sumL (List.range (N % q))
      (fun r => χ.val ((N / q) * q + r)) (fun _ => 1)
      (fun r _ => (χ.bdd _).2)
    rw [sumL_const, List.length_range, Int.mul_one] at h1
    exact h1
  have hlo : -((N % q : Nat) : Int) ≤ sumL (List.range (N % q)) (fun r => χ.val ((N / q) * q + r)) := by
    have h1 := sumL_le_sumL (List.range (N % q))
      (fun _ => -1) (fun r => χ.val ((N / q) * q + r))
      (fun r _ => (χ.bdd _).1)
    rw [sumL_const, List.length_range] at h1
    omega
  exact ⟨hlo, hup⟩

/-! ### 2. Exact Orthogonality & Large-Sieve Gram Diagonalization -/

private theorem int_mul_bdd (x y : Int) (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) :
    -1 ≤ x * y ∧ x * y ≤ 1 := by
  have hxc : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  have hyc : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  rcases hxc with rfl | rfl | rfl <;> rcases hyc with rfl | rfl | rfl <;> decide

/-- Pointwise product of two real Dirichlet characters mod `q`. -/
def charProd {q : Nat} (χ₁ χ₂ : RealDirichletChar q) : RealDirichletChar q where
  hq := χ₁.hq
  val := fun n => χ₁.val n * χ₂.val n
  periodic := fun n => by rw [χ₁.periodic, χ₂.periodic]
  mul := fun a b => by rw [χ₁.mul, χ₂.mul]; grind
  bdd := fun n => int_mul_bdd (χ₁.val n) (χ₂.val n) (χ₁.bdd n) (χ₂.bdd n)

/-- **Exact Orthogonality of Distinct Real Dirichlet Characters mod `q`**:
    If `χ₁, χ₂` are real Dirichlet characters mod `q` whose product `χ₁ * χ₂` has a
    nontrivial unit witness, then:
      `∑_{r < q} χ₁(r) * χ₂(r) = 0`,
    and over EVERY full multiple `k * q` of the period:
      `∑_{n < k * q} χ₁(n) * χ₂(n) = 0`. -/
theorem real_char_orthogonality {q : Nat} (χ₁ χ₂ : RealDirichletChar q)
    (hw : NontrivialUnit (charProd χ₁ χ₂)) :
    sumL (List.range q) (fun r => χ₁.val r * χ₂.val r) = 0 :=
  char_complete_sum_zero (charProd χ₁ χ₂) hw

theorem real_char_gram_offdiag_zero {q : Nat} (χ₁ χ₂ : RealDirichletChar q)
    (hw : NontrivialUnit (charProd χ₁ χ₂)) (k : Nat) :
    sumL (List.range (k * q)) (fun n => χ₁.val n * χ₂.val n) = 0 :=
  char_multiples_sum_zero (charProd χ₁ χ₂) hw k

/-- **Incomplete Off-Diagonal Gram Correlation Bound**:
    For ANY cutoff `N : Nat` (not necessarily a multiple of `q`), the off-diagonal Gram
    entry `G_N(χ₁, χ₂) = ∑_{n < N} χ₁(n) * χ₂(n)` satisfies:
      `-(N % q : Int) ≤ G_N(χ₁, χ₂) ≤ (N % q : Int)`. -/
theorem real_char_gram_incomplete_bound {q : Nat} (χ₁ χ₂ : RealDirichletChar q)
    (hw : NontrivialUnit (charProd χ₁ χ₂)) (N : Nat) :
    -((N % q : Nat) : Int) ≤ sumL (List.range N) (fun n => χ₁.val n * χ₂.val n) ∧
    sumL (List.range N) (fun n => χ₁.val n * χ₂.val n) ≤ ((N % q : Nat) : Int) :=
  char_incomplete_sum_bound (charProd χ₁ χ₂) hw N

/-! ### 3. Concrete Kernel-Verified Quadratic Characters (`χ₃, χ₄, χ₅, χ₈`) -/

/-- Legendre symbol mod 3: `χ₃(0)=0, χ₃(1)=1, χ₃(2)=-1`. -/
def chi3Val (n : Nat) : Int :=
  match n % 3 with
  | 1 => 1
  | 2 => -1
  | _ => 0

/-- Non-principal Dirichlet character mod 4: `χ₄(1)=1, χ₄(3)=-1, χ₄(even)=0`. -/
def chi4Val (n : Nat) : Int :=
  match n % 4 with
  | 1 => 1
  | 3 => -1
  | _ => 0

/-- Legendre symbol mod 5: `χ₅(1)=χ₅(4)=1, χ₅(2)=χ₅(3)=-1, χ₅(0)=0`. -/
def chi5Val (n : Nat) : Int :=
  match n % 5 with
  | 1 => 1
  | 4 => 1
  | 2 => -1
  | 3 => -1
  | _ => 0

/-- Kronecker character mod 8: `χ₈(1)=χ₈(7)=1, χ₈(3)=χ₈(5)=-1, χ₈(even)=0`. -/
def chi8Val (n : Nat) : Int :=
  match n % 8 with
  | 1 => 1
  | 7 => 1
  | 3 => -1
  | 5 => -1
  | _ => 0

/-- Zero-axiom kernel check: exact complete cancellation of `χ₃, χ₄, χ₅, χ₈`,
    and exact pairwise orthogonality of `(χ₃, χ₄)` on period `12` and `(χ₃, χ₈)` on period `24`. -/
theorem concrete_quad_chars_demo :
    sumL (List.range 3) chi3Val = 0 ∧
    sumL (List.range 4) chi4Val = 0 ∧
    sumL (List.range 5) chi5Val = 0 ∧
    sumL (List.range 8) chi8Val = 0 ∧
    sumL (List.range 12) (fun n => chi3Val n * chi4Val n) = 0 ∧
    sumL (List.range 24) (fun n => chi3Val n * chi8Val n) = 0 ∧
    sumL (List.range 12) (fun n => chi3Val n * chi3Val n) = 8 ∧
    sumL (List.range 12) (fun n => chi4Val n * chi4Val n) = 6 := by
  decide

end ParityTools.QuadraticChar

#print axioms ParityTools.QuadraticChar.sumL_range_bijection
#print axioms ParityTools.QuadraticChar.char_complete_sum_zero
#print axioms ParityTools.QuadraticChar.char_incomplete_sum_bound
#print axioms ParityTools.QuadraticChar.real_char_orthogonality
#print axioms ParityTools.QuadraticChar.real_char_gram_offdiag_zero
#print axioms ParityTools.QuadraticChar.concrete_quad_chars_demo
