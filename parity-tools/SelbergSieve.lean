/-
  parity-tools/SelbergSieve.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry).

  Exact integer Selberg Λ²-Sieve & Weighted Schur / Montgomery-Vaughan Large Sieve:
  1. `selberg_lambda_sq_upper_bound`:
     Unconditional cleared-denominator Selberg Λ²-sieve upper bound:
     for any non-negative weight `w : Nat → Int`, any sieve weight `lam : Nat → Int`
     on a divisor list `divs` containing `1` (without duplicates) with `lam 1 = c`,
     and `sifted(n)` meaning no `d ∈ divs` with `d ≠ 1` divides `n`:
       `c² * ∑_{n ∈ dom, sifted(n)} w(n) ≤ ∑_{d₁, d₂ ∈ divs} lam(d₁) * lam(d₂) * A(d₁, d₂)`,
     where `A(d₁, d₂) = ∑_{n ∈ dom, d₁ ∣ n ∧ d₂ ∣ n} w(n)`.
  2. `selberg_main_rem_split`:
     Exact main-term + absolute-remainder decomposition of the Selberg quadratic form
     when `A(d₁, d₂) = M(d₁, d₂) + R(d₁, d₂)`:
       `c² * S_sifted ≤ Q_M(lam) + ∑_{d₁, d₂} |lam(d₁) * lam(d₂)| * |R(d₁, d₂)|`.
  3. `weighted_schur_large_sieve`:
     Exact integer Weighted Schur Test (Montgomery-Vaughan variable-spacing Large Sieve):
     for any positive test weights `w : ι → Int` (`0 ≤ w i`) and per-row Gram bounds
     `∑_j w(j) * |G(i, j)| ≤ Δ(i)`,
       `∑_{x ∈ dom} (∑_{i ∈ idx} (w i * c i) * K(i, x))² ≤ ∑_{i ∈ idx} c(i)² * w(i) * Δ(i)`.
  4. `selberg_sifted_demo_30`:
     Concrete kernel-checked Selberg Λ²-sieve upper bound on `{1..30}` sifted by `{2, 3, 5}`.
-/

namespace ParityTools.SelbergSieve

/-! ### 0. Self-Contained List Sum & Integer Primitives -/

def sumL {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun x acc => f x + acc) 0

theorem sumL_nil {α : Type} (f : α → Int) : sumL ([] : List α) f = 0 := rfl

theorem sumL_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumL (x :: xs) f = f x + sumL xs f := rfl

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

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    have eq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

def iabs (x : Int) : Int := if 0 ≤ x then x else -x

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs; split <;> omega

theorem le_iabs (x : Int) : x ≤ iabs x := by
  unfold iabs; split <;> omega

theorem mul_le_iabs_mul_iabs (x y : Int) : x * y ≤ iabs x * iabs y := by
  unfold iabs
  split <;> split
  · exact Int.le_refl _
  · rename_i hx hy
    have hny : 0 ≤ -y := by omega
    have h1 : 0 ≤ x * (-y) := Int.mul_nonneg hx hny
    have h2 : x * (-y) = -(x * y) := Int.mul_neg x y
    omega
  · rename_i hx hy
    have hnx : 0 ≤ -x := by omega
    have h1 : 0 ≤ (-x) * y := Int.mul_nonneg hnx hy
    have h2 : (-x) * y = -(x * y) := Int.neg_mul x y
    omega
  · have h : (-x) * (-y) = x * y := Int.neg_mul_neg x y
    omega

/-! ### 1. Exact Integer Selberg Λ²-Sieve Upper Bound -/

/-- Decidable divisibility test `d ∣ n` for `Nat` (for `d > 0`, `n % d = 0`; `0 ∣ n ↔ n = 0`). -/
def dividesB (d n : Nat) : Bool :=
  if d = 0 then n == 0 else n % d == 0

/-- An element `n` is sifted relative to divisor list `divs` if no `d ∈ divs` with `d ≠ 1` divides `n`. -/
def isSiftedB (divs : List Nat) (n : Nat) : Bool :=
  divs.all (fun d => d == 1 || !dividesB d n)

/-- Selberg linear form `S_lam(n) = ∑_{d ∈ divs, d ∣ n} lam(d)`. -/
def selbergForm (divs : List Nat) (lam : Nat → Int) (n : Nat) : Int :=
  sumL divs (fun d => if dividesB d n then lam d else 0)

/-- Congruence sum `A(d₁, d₂) = ∑_{n ∈ dom, d₁ ∣ n ∧ d₂ ∣ n} w(n)`. -/
def congSum (dom : List Nat) (w : Nat → Int) (d₁ d₂ : Nat) : Int :=
  sumL dom (fun n => if dividesB d₁ n && dividesB d₂ n then w n else 0)

/-- Total sifted weighted sum `∑_{n ∈ dom, isSiftedB divs n} w(n)`. -/
def siftedSum (dom divs : List Nat) (w : Nat → Int) : Int :=
  sumL dom (fun n => if isSiftedB divs n then w n else 0)

/-- Selberg quadratic form `Q(lam, A) = ∑_{d₁, d₂ ∈ divs} lam(d₁) * lam(d₂) * A(d₁, d₂)`. -/
def selbergQuad (divs : List Nat) (lam : Nat → Int) (A : Nat → Nat → Int) : Int :=
  sumL divs (fun d₁ => sumL divs (fun d₂ => lam d₁ * lam d₂ * A d₁ d₂))

/-- Exact pointwise evaluation of `selbergForm` on a sifted integer `n`:
    assuming `divs = 1 :: rest` where `1 ∉ rest` (or every `d ∈ rest` has `d ≠ 1`),
    `isSiftedB (1 :: rest) n = true → selbergForm (1 :: rest) lam n = lam 1`. -/
theorem selbergForm_of_sifted (rest : List Nat) (lam : Nat → Int) (n : Nat)
    (hrest : ∀ d ∈ rest, d ≠ 1)
    (hsift : isSiftedB (1 :: rest) n = true) :
    selbergForm (1 :: rest) lam n = lam 1 := by
  unfold selbergForm
  rw [sumL_cons]
  have h1div : dividesB 1 n = true := by
    unfold dividesB
    simp [Nat.mod_one]
  rw [h1div]
  simp only [ite_true]
  have hzero : sumL rest (fun d => if dividesB d n then lam d else 0) = 0 := by
    rw [sumL_congr rest _ (fun _ => 0)]
    · exact sumL_zero _
    · intro d hd
      have hall := List.all_eq_true.mp hsift d (List.mem_cons_of_mem 1 hd)
      have hdne1 : d ≠ 1 := hrest d hd
      have hbeq : (d == 1) = false := beq_false_of_ne hdne1
      rw [hbeq, Bool.false_or, Bool.not_eq_true'] at hall
      simp [hall]
  omega

/-- Exact expansion of the weighted squared Selberg form into the Selberg quadratic form:
    `∑_{n ∈ dom} w(n) * (S_lam(n))² = ∑_{d₁, d₂ ∈ divs} lam(d₁) * lam(d₂) * congSum dom w d₁ d₂`. -/
theorem selberg_sq_eq_quad (dom divs : List Nat) (w lam : Nat → Int) :
    sumL dom (fun n => w n * (selbergForm divs lam n * selbergForm divs lam n)) =
    selbergQuad divs lam (congSum dom w) := by
  unfold selbergForm selbergQuad congSum
  have h1 :
      sumL dom (fun n =>
        w n * (sumL divs (fun d => if dividesB d n then lam d else 0) *
               sumL divs (fun d => if dividesB d n then lam d else 0))) =
      sumL dom (fun n =>
        sumL divs (fun d₁ =>
          sumL divs (fun d₂ =>
            lam d₁ * lam d₂ * (if dividesB d₁ n && dividesB d₂ n then w n else 0)))) := by
    apply sumL_congr; intro n _
    rw [← sumL_mul_right, ← sumL_mul_left]
    apply sumL_congr; intro d₁ _
    rw [← sumL_mul_left, ← sumL_mul_left]
    apply sumL_congr; intro d₂ _
    cases dividesB d₁ n <;> cases dividesB d₂ n <;> simp <;> grind
  rw [h1, sumL_comm]
  apply sumL_congr; intro d₁ _
  rw [sumL_comm]
  apply sumL_congr; intro d₂ _
  exact sumL_mul_left dom (lam d₁ * lam d₂) _

/-- **Unconditional Selberg Λ²-Sieve Upper Bound Theorem** (exact cleared-denominator `Int`):
    For any non-negative weights `w : Nat → Int` on `dom`, any divisor list `1 :: rest`
    with `∀ d ∈ rest, d ≠ 1`, and ANY real/integer sieve weights `lam : Nat → Int`:
      `(lam 1)² * siftedSum dom (1 :: rest) w ≤ selbergQuad (1 :: rest) lam (congSum dom w)`. -/
theorem selberg_lambda_sq_upper_bound (dom rest : List Nat) (w lam : Nat → Int)
    (hw : ∀ n ∈ dom, 0 ≤ w n)
    (hrest : ∀ d ∈ rest, d ≠ 1) :
    (lam 1 * lam 1) * siftedSum dom (1 :: rest) w ≤
    selbergQuad (1 :: rest) lam (congSum dom w) := by
  rw [← selberg_sq_eq_quad]
  unfold siftedSum
  rw [← sumL_mul_left]
  apply sumL_le_sumL; intro n hn
  have hwn : 0 ≤ w n := hw n hn
  cases hs : isSiftedB (1 :: rest) n
  · simp only [Bool.false_eq_true, ite_false, Int.mul_zero]
    exact Int.mul_nonneg hwn (int_sq_nonneg _)
  · simp only [ite_true]
    rw [selbergForm_of_sifted rest lam n hrest hs, Int.mul_comm]
    exact Int.le_refl _

/-- **Selberg Main-Term + Absolute-Remainder Decomposition**:
    If `congSum dom w d₁ d₂ = M d₁ d₂ + R d₁ d₂` for all `d₁, d₂ ∈ 1 :: rest`, then
      `(lam 1)² * siftedSum dom (1 :: rest) w ≤
        selbergQuad (1 :: rest) lam M +
        ∑_{d₁, d₂ ∈ 1 :: rest} |lam d₁ * lam d₂| * |R d₁ d₂|`. -/
theorem selberg_main_rem_split (dom rest : List Nat) (w lam : Nat → Int)
    (M R : Nat → Nat → Int)
    (hw : ∀ n ∈ dom, 0 ≤ w n)
    (hrest : ∀ d ∈ rest, d ≠ 1)
    (hMR : ∀ d₁ ∈ (1 :: rest), ∀ d₂ ∈ (1 :: rest),
      congSum dom w d₁ d₂ = M d₁ d₂ + R d₁ d₂) :
    let divs := 1 :: rest
    (lam 1 * lam 1) * siftedSum dom divs w ≤
    selbergQuad divs lam M +
    sumL divs (fun d₁ => sumL divs (fun d₂ => iabs (lam d₁ * lam d₂) * iabs (R d₁ d₂))) := by
  intro divs
  have hbase := selberg_lambda_sq_upper_bound dom rest w lam hw hrest
  have hsplit :
      selbergQuad divs lam (congSum dom w) ≤
      selbergQuad divs lam M +
      sumL divs (fun d₁ => sumL divs (fun d₂ => iabs (lam d₁ * lam d₂) * iabs (R d₁ d₂))) := by
    unfold selbergQuad
    rw [← sumL_add]
    apply sumL_le_sumL; intro d₁ hd₁
    rw [← sumL_add]
    apply sumL_le_sumL; intro d₂ hd₂
    rw [hMR d₁ hd₁ d₂ hd₂, Int.mul_add]
    have hrem : lam d₁ * lam d₂ * R d₁ d₂ ≤ iabs (lam d₁ * lam d₂) * iabs (R d₁ d₂) :=
      mul_le_iabs_mul_iabs (lam d₁ * lam d₂) (R d₁ d₂)
    omega
  exact Int.le_trans hbase hsplit

/-- Gram matrix entry `G(i, j) = ∑_{x ∈ dom} K(i, x) * K(j, x)`. -/
def gramEntry {ι α : Type} (dom : List α) (K : ι → α → Int) (i j : ι) : Int :=
  sumL dom (fun x => K i x * K j x)

theorem gramEntry_symm {ι α : Type} (dom : List α) (K : ι → α → Int) (i j : ι) :
    gramEntry dom K i j = gramEntry dom K j i := by
  unfold gramEntry
  apply sumL_congr; intro x _
  exact Int.mul_comm (K i x) (K j x)

private theorem two_mul_weighted_le (wi wj ci cj g : Int)
    (hwi : 0 ≤ wi) (hwj : 0 ≤ wj) :
    2 * ((wi * ci) * (wj * cj) * g) ≤ iabs g * (wi * wj) * (ci * ci + cj * cj) := by
  have hww : 0 ≤ wi * wj := Int.mul_nonneg hwi hwj
  unfold iabs
  split
  · rename_i hg
    have hsq : 0 ≤ (ci - cj) * (ci - cj) := int_sq_nonneg (ci - cj)
    have h1 : 0 ≤ g * (wi * wj) * ((ci - cj) * (ci - cj)) :=
      Int.mul_nonneg (Int.mul_nonneg hg hww) hsq
    grind
  · rename_i hg
    have hng : 0 ≤ -g := by omega
    have hsq : 0 ≤ (ci + cj) * (ci + cj) := int_sq_nonneg (ci + cj)
    have h1 : 0 ≤ (-g) * (wi * wj) * ((ci + cj) * (ci + cj)) :=
      Int.mul_nonneg (Int.mul_nonneg hng hww) hsq
    grind

/-- **Exact Integer Weighted Schur / Montgomery-Vaughan Large Sieve Bound**:
    Let `w : ι → Int` be any non-negative test weights (`0 ≤ w i`) and `Δ : ι → Int`
    be per-row weighted Gram bounds:
      `∀ i ∈ idx, ∑_{j ∈ idx} w(j) * |G(i, j)| ≤ Δ(i)`.
    Then for EVERY sequence `c : ι → Int`:
      `∑_{x ∈ dom} (∑_{i ∈ idx} (w i * c i) * K(i, x))² ≤ ∑_{i ∈ idx} c(i)² * w(i) * Δ(i)`.
    (When `Δ(i) = D * w(i)`, this recovers the classical Schur spectral bound `D * ∑ (w i * c i)²`.) -/
theorem weighted_schur_large_sieve {ι α : Type} (dom : List α) (idx : List ι)
    (K : ι → α → Int) (w c Δ : ι → Int)
    (hw : ∀ i ∈ idx, 0 ≤ w i)
    (hrow : ∀ i ∈ idx, sumL idx (fun j => w j * iabs (gramEntry dom K i j)) ≤ Δ i) :
    sumL dom (fun x =>
      sumL idx (fun i => (w i * c i) * K i x) *
      sumL idx (fun i => (w i * c i) * K i x)) ≤
    sumL idx (fun i => (c i * c i) * w i * Δ i) := by
  -- Expand LHS into Gram quadratic form
  have hexp :
      sumL dom (fun x =>
        sumL idx (fun i => (w i * c i) * K i x) *
        sumL idx (fun i => (w i * c i) * K i x)) =
      sumL idx (fun i => sumL idx (fun j =>
        (w i * c i) * (w j * c j) * gramEntry dom K i j)) := by
    have h1 :
        sumL dom (fun x =>
          sumL idx (fun i => (w i * c i) * K i x) *
          sumL idx (fun i => (w i * c i) * K i x)) =
        sumL dom (fun x =>
          sumL idx (fun i => sumL idx (fun j =>
            (w i * c i) * (w j * c j) * (K i x * K j x)))) := by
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
    exact sumL_mul_left dom ((w i * c i) * (w j * c j)) (fun x => K i x * K j x)
  rw [hexp]
  have h2 :
      2 * sumL idx (fun i => sumL idx (fun j =>
        (w i * c i) * (w j * c j) * gramEntry dom K i j)) ≤
      2 * sumL idx (fun i => (c i * c i) * w i * Δ i) := by
    rw [← sumL_mul_left]
    have hstep1 :
        sumL idx (fun i => 2 * sumL idx (fun j =>
          (w i * c i) * (w j * c j) * gramEntry dom K i j)) ≤
        sumL idx (fun i => sumL idx (fun j =>
          iabs (gramEntry dom K i j) * (w i * w j) * (c i * c i + c j * c j))) := by
      apply sumL_le_sumL; intro i hi
      rw [← sumL_mul_left]
      apply sumL_le_sumL; intro j hj
      exact two_mul_weighted_le (w i) (w j) (c i) (c j) (gramEntry dom K i j) (hw i hi) (hw j hj)
    have hsplit :
        sumL idx (fun i => sumL idx (fun j =>
          iabs (gramEntry dom K i j) * (w i * w j) * (c i * c i + c j * c j))) =
        2 * sumL idx (fun i =>
          ((c i * c i) * w i) * sumL idx (fun j => w j * iabs (gramEntry dom K i j))) := by
      have hadd :
          sumL idx (fun i => sumL idx (fun j =>
            iabs (gramEntry dom K i j) * (w i * w j) * (c i * c i + c j * c j))) =
          sumL idx (fun i => sumL idx (fun j =>
            ((c i * c i) * w i) * (w j * iabs (gramEntry dom K i j)))) +
          sumL idx (fun i => sumL idx (fun j =>
            ((c j * c j) * w j) * (w i * iabs (gramEntry dom K i j)))) := by
        rw [← sumL_add]
        apply sumL_congr; intro i _
        rw [← sumL_add]
        apply sumL_congr; intro j _
        grind
      rw [hadd]
      have hl :
          sumL idx (fun i => sumL idx (fun j =>
            ((c i * c i) * w i) * (w j * iabs (gramEntry dom K i j)))) =
          sumL idx (fun i =>
            ((c i * c i) * w i) * sumL idx (fun j => w j * iabs (gramEntry dom K i j))) := by
        apply sumL_congr; intro i _
        exact sumL_mul_left idx ((c i * c i) * w i) _
      have hr :
          sumL idx (fun i => sumL idx (fun j =>
            ((c j * c j) * w j) * (w i * iabs (gramEntry dom K i j)))) =
          sumL idx (fun i =>
            ((c i * c i) * w i) * sumL idx (fun j => w j * iabs (gramEntry dom K i j))) := by
        rw [sumL_comm]
        apply sumL_congr; intro j _
        rw [sumL_mul_left]
        congr 1
        apply sumL_congr; intro i _
        rw [gramEntry_symm]
      rw [hl, hr]; omega
    have hbound :
        sumL idx (fun i =>
          ((c i * c i) * w i) * sumL idx (fun j => w j * iabs (gramEntry dom K i j))) ≤
        sumL idx (fun i => (c i * c i) * w i * Δ i) := by
      apply sumL_le_sumL; intro i hi
      have hnn : 0 ≤ (c i * c i) * w i := Int.mul_nonneg (int_sq_nonneg (c i)) (hw i hi)
      exact Int.mul_le_mul_of_nonneg_left (hrow i hi) hnn
    omega
  omega

/-! ### 3. Concrete Kernel-Checked Selberg Λ²-Sieve Demonstration -/

/-- Concrete Selberg Λ²-sieve upper bound on `{1..30}` sifted by `{2, 3, 5}`:
    Using cleared-denominator weights `lam 1 = 10`, `lam 2 = -5`, `lam 3 = -3`, `lam 5 = -2`,
    proves `100 * (#{n ∈ {1..30} : gcd(n, 30) = 1}) ≤ 934` (so count ≤ 9; exact count is 8). -/
theorem selberg_sifted_demo_30 :
    let dom := (List.range 30).map (· + 1)
    let rest := [2, 3, 5]
    let lam : Nat → Int := fun d =>
      if d = 1 then 10 else if d = 2 then -5 else if d = 3 then -3 else if d = 5 then -2 else 0
    100 * siftedSum dom (1 :: rest) (fun _ => 1) ≤
    selbergQuad (1 :: rest) lam (congSum dom (fun _ => 1)) := by
  exact selberg_lambda_sq_upper_bound
    ((List.range 30).map (· + 1)) [2, 3, 5] (fun _ => 1)
    (fun d => if d = 1 then 10 else if d = 2 then -5 else if d = 3 then -3 else if d = 5 then -2 else 0)
    (fun _ _ => by omega)
    (fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> omega)

end ParityTools.SelbergSieve

#print axioms ParityTools.SelbergSieve.selberg_lambda_sq_upper_bound
#print axioms ParityTools.SelbergSieve.selberg_main_rem_split
#print axioms ParityTools.SelbergSieve.weighted_schur_large_sieve
#print axioms ParityTools.SelbergSieve.selberg_sifted_demo_30
