/-
  parity-tools/DirichletConvRing.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry).

  Constructs the concrete Dirichlet convolution ring on arithmetic functions
  `ArithFn = { f : Nat → Int // f 0 = 0 }` from scratch using symmetric factor-pair sums:
    `(f * g)(n) = ∑_{a=0}^n ∑_{b=0}^n (if a * b = n then f a * g b else 0)`.
  Proves all commutative ring axioms, establishes the exact support-vanishing theorem
  `pow_vanishes_below` (`R(n) = 0` for `n ≤ U` implies `R^k(n) = 0` for `n < (U + 1)^k`),
  and instantiates the universal `k`-fold Heath-Brown identity on `ArithFn`:
    `∀ k n, n < (U + 1)^k → Λ(n) = (hbPoly (M * ζ) k * Λ)(n)`.
-/

namespace ParityTools.DirichletRing

/-- Finite sum over a list of integers. -/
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
  | cons _ xs ih => simp only [sumL_cons, ih]; omega

theorem sumL_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) : sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumL_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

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

theorem sumL_comm {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    sumL la (fun a => sumL lb (fun b => f a b)) =
    sumL lb (fun b => sumL la (fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [sumL_nil]
    induction lb with
    | nil => rfl
    | cons _ bs ihb => simp only [sumL_cons, ← ihb]; omega
  | cons _ _ iha =>
    simp only [sumL_cons, iha, ← sumL_add]

theorem sumL_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    sumL (l1 ++ l2) f = sumL l1 f + sumL l2 f := by
  induction l1 with
  | nil => simp [sumL_nil]
  | cons _ xs ih => simp only [List.cons_append, sumL_cons, ih]; omega

/-- Extending `List.range` when `f` vanishes for all indices `≥ m`. -/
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

/-- Exact single-point extraction from `List.range n` when `k < n`. -/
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

/-! ### 1. Concrete Arithmetic Function Ring `ArithFn` -/

/-- Arithmetic functions `ℕ → ℤ` vanishing at `0` (so `0` is cleanly excluded from `a * b = n`). -/
structure ArithFn where
  val : Nat → Int
  zero_eq : val 0 = 0

theorem ArithFn.ext {f g : ArithFn} (h : ∀ n, f.val n = g.val n) : f = g := by
  cases f; cases g
  simp only [ArithFn.mk.injEq]
  funext n
  exact h n

def ArithFn.zero : ArithFn := ⟨fun _ => 0, rfl⟩

def ArithFn.one : ArithFn := ⟨fun n => if n = 1 then 1 else 0, rfl⟩

def ArithFn.add (f g : ArithFn) : ArithFn :=
  ⟨fun n => f.val n + g.val n, by simp [f.zero_eq, g.zero_eq]⟩

def ArithFn.neg (f : ArithFn) : ArithFn :=
  ⟨fun n => -f.val n, by simp [f.zero_eq]⟩

def ArithFn.sub (f g : ArithFn) : ArithFn :=
  ArithFn.add f (ArithFn.neg g)

/-- Symmetric factor-pair Dirichlet convolution:
    `(f * g)(n) = ∑_{a=0}^n ∑_{b=0}^n (if a * b = n then f a * g b else 0)`. -/
def dConvVal (f g : ArithFn) (n : Nat) : Int :=
  sumL (List.range (n + 1)) (fun a =>
    sumL (List.range (n + 1)) (fun b =>
      if a * b = n then f.val a * g.val b else 0))

theorem dConvVal_zero (f g : ArithFn) : dConvVal f g 0 = 0 := by
  simp [dConvVal, List.range_succ, sumL_cons, sumL_nil, f.zero_eq]

def ArithFn.mul (f g : ArithFn) : ArithFn :=
  ⟨dConvVal f g, dConvVal_zero f g⟩

/-- Any product `a * b = n` with `f a * g b ≠ 0` has `a ≤ n` and `b ≤ n`. -/
private theorem factor_le_of_mul_eq (f g : ArithFn) {a b n : Nat}
    (hab : a * b = n) (hne : f.val a * g.val b ≠ 0) : a ≤ n ∧ b ≤ n := by
  have ha : a ≠ 0 := fun h => hne (by simp [h, f.zero_eq])
  have hb : b ≠ 0 := fun h => hne (by simp [h, g.zero_eq])
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  constructor
  · calc a = a * 1 := (Nat.mul_one a).symm
      _ ≤ a * b := Nat.mul_le_mul_left a hb1
      _ = n := hab
  · calc b = 1 * b := (Nat.one_mul b).symm
      _ ≤ a * b := Nat.mul_le_mul_right b ha1
      _ = n := hab

/-- Extending the outer/inner range of `dConvVal` to any `M ≥ n + 1`. -/
theorem dConvVal_eq_range (f g : ArithFn) (n M : Nat) (hM : n + 1 ≤ M) :
    dConvVal f g n =
    sumL (List.range M) (fun a =>
      sumL (List.range M) (fun b =>
        if a * b = n then f.val a * g.val b else 0)) := by
  unfold dConvVal
  rw [sumL_range_extend (n + 1) M hM]
  · apply sumL_congr
    intro a _
    exact sumL_range_extend (n + 1) M hM _ (fun b hb => by
      split
      · rename_i hab
        by_cases hne : f.val a * g.val b = 0
        · exact hne
        · have := (factor_le_of_mul_eq f g hab hne).2
          omega
      · rfl)
  · intro a ha
    rw [sumL_congr (List.range (n + 1)) _ (fun _ => 0)]
    · exact sumL_zero _
    · intro b _
      split
      · rename_i hab
        by_cases hne : f.val a * g.val b = 0
        · exact hne
        · have := (factor_le_of_mul_eq f g hab hne).1
          omega
      · rfl

theorem ArithFn.add_assoc (a b c : ArithFn) :
    ArithFn.add (ArithFn.add a b) c = ArithFn.add a (ArithFn.add b c) := by
  apply ArithFn.ext; intro n; simp only [ArithFn.add]; omega

theorem ArithFn.add_comm (a b : ArithFn) :
    ArithFn.add a b = ArithFn.add b a := by
  apply ArithFn.ext; intro n; simp only [ArithFn.add]; omega

theorem ArithFn.zero_add (a : ArithFn) :
    ArithFn.add ArithFn.zero a = a := by
  apply ArithFn.ext; intro n; simp only [ArithFn.add, ArithFn.zero]; omega

theorem ArithFn.neg_add (a : ArithFn) :
    ArithFn.add (ArithFn.neg a) a = ArithFn.zero := by
  apply ArithFn.ext; intro n; simp only [ArithFn.add, ArithFn.neg, ArithFn.zero]; omega

theorem ArithFn.mul_comm (f g : ArithFn) :
    ArithFn.mul f g = ArithFn.mul g f := by
  apply ArithFn.ext
  intro n
  simp only [ArithFn.mul, dConvVal]
  rw [sumL_comm]
  apply sumL_congr; intro b _
  apply sumL_congr; intro a _
  rw [Nat.mul_comm a b, Int.mul_comm (f.val a) (g.val b)]

theorem ArithFn.one_mul (f : ArithFn) :
    ArithFn.mul ArithFn.one f = f := by
  apply ArithFn.ext
  intro n
  cases n with
  | zero =>
    simp only [ArithFn.mul, dConvVal_zero, f.zero_eq]
  | succ m =>
    simp only [ArithFn.mul, dConvVal]
    have h1lt : 1 < m + 1 + 1 := by omega
    have hinner : ∀ a ∈ List.range (m + 1 + 1),
        sumL (List.range (m + 1 + 1)) (fun b =>
          if a * b = m + 1 then ArithFn.one.val a * f.val b else 0) =
        if a = 1 then f.val (m + 1) else 0 := by
      intro a _
      by_cases ha : a = 1
      · subst ha
        simp only [ite_true, Nat.one_mul, ArithFn.one, Int.one_mul]
        exact sumL_range_ite_eq (m + 1 + 1) (m + 1) (by omega) f.val
      · simp only [ha, ite_false]
        rw [sumL_congr (List.range (m + 1 + 1)) _ (fun _ => 0)]
        · exact sumL_zero _
        · intro b _
          simp [ArithFn.one, ha]
    rw [sumL_congr _ _ _ hinner]
    exact sumL_range_ite_eq (m + 1 + 1) 1 h1lt (fun _ => f.val (m + 1))

theorem ArithFn.left_distrib (f g h : ArithFn) :
    ArithFn.mul f (ArithFn.add g h) = ArithFn.add (ArithFn.mul f g) (ArithFn.mul f h) := by
  apply ArithFn.ext
  intro n
  simp only [ArithFn.mul, ArithFn.add, dConvVal]
  rw [← sumL_add]
  apply sumL_congr; intro a _
  rw [← sumL_add]
  apply sumL_congr; intro b _
  split
  · exact Int.mul_add _ _ _
  · omega

/-- Associativity of Dirichlet convolution: both sides equal the exact triple factor sum. -/
theorem ArithFn.mul_assoc (f g h : ArithFn) :
    ArithFn.mul (ArithFn.mul f g) h = ArithFn.mul f (ArithFn.mul g h) := by
  apply ArithFn.ext
  intro n
  change dConvVal (ArithFn.mul f g) h n = dConvVal f (ArithFn.mul g h) n
  let M := n + 1
  -- Express LHS as triple sum over `List.range M`
  have hlhs : dConvVal (ArithFn.mul f g) h n =
      sumL (List.range M) (fun a =>
        sumL (List.range M) (fun b =>
          sumL (List.range M) (fun c =>
            if a * b * c = n then f.val a * g.val b * h.val c else 0))) := by
    have hstep1 :
        sumL (List.range M) (fun d =>
          sumL (List.range M) (fun c =>
            if d * c = n then dConvVal f g d * h.val c else 0)) =
        sumL (List.range M) (fun d =>
          sumL (List.range M) (fun c =>
            sumL (List.range M) (fun a =>
              sumL (List.range M) (fun b =>
                if d * c = n then (if a * b = d then f.val a * g.val b * h.val c else 0) else 0)))) := by
      apply sumL_congr; intro d hd
      have hd_le : d + 1 ≤ M := by
        have := List.mem_range.mp hd
        omega
      apply sumL_congr; intro c _
      split
      · rw [dConvVal_eq_range f g d M hd_le, ← sumL_mul_right]
        apply sumL_congr; intro a _
        rw [← sumL_mul_right]
        apply sumL_congr; intro b _
        split <;> simp
      · rw [sumL_congr (List.range M) _ (fun _ => 0)]
        · exact (sumL_zero _).symm
        · intro a _; exact sumL_zero _
    change sumL (List.range M) (fun d =>
      sumL (List.range M) (fun c =>
        if d * c = n then dConvVal f g d * h.val c else 0)) = _
    rw [hstep1]
    -- Pull `d` inside `(a, b, c)` and collapse `if a * b = d`
    rw [sumL_comm (List.range M) (List.range M)]
    -- Now order is c, d, a, b -> move a, b outside d
    have hswap : ∀ c,
        sumL (List.range M) (fun d =>
          sumL (List.range M) (fun a =>
            sumL (List.range M) (fun b =>
              if d * c = n then (if a * b = d then f.val a * g.val b * h.val c else 0) else 0))) =
        sumL (List.range M) (fun a =>
          sumL (List.range M) (fun b =>
            if a * b * c = n then f.val a * g.val b * h.val c else 0)) := by
      intro c
      rw [sumL_comm]
      apply sumL_congr; intro a _
      rw [sumL_comm]
      apply sumL_congr; intro b _
      by_cases habc : a * b * c = n
      · by_cases hne : f.val a * g.val b * h.val c = 0
        · simp only [habc, ite_true, hne]
          rw [sumL_congr (List.range M) _ (fun _ => 0)]
          · exact sumL_zero _
          · intro d _; simp
        · have hc0 : c ≠ 0 := fun hc => hne (by simp [hc, h.zero_eq])
          have hab_le : a * b < M := by
            have hc1 : 1 ≤ c := by omega
            have : a * b ≤ a * b * c := Nat.le_mul_of_pos_right (a * b) (by omega)
            omega
          have hrew : sumL (List.range M) (fun d =>
              if d * c = n then (if a * b = d then f.val a * g.val b * h.val c else 0) else 0) =
              sumL (List.range M) (fun d =>
                if d = a * b then f.val a * g.val b * h.val c else 0) := by
            apply sumL_congr; intro d _
            by_cases hdeq : d = a * b
            · subst hdeq; simp [habc]
            · have hne' : a * b ≠ d := fun h => hdeq h.symm
              simp [hdeq, hne']
          rw [hrew, sumL_range_ite_eq M (a * b) hab_le]
          simp [habc]
      · simp only [habc, ite_false]
        rw [sumL_congr (List.range M) _ (fun _ => 0)]
        · exact sumL_zero _
        · intro d _
          split
          · rename_i hdc
            split
            · rename_i habd
              exact False.elim (habc (by rw [habd, hdc]))
            · rfl
          · rfl
    rw [sumL_congr (List.range M) _ _ (fun c _ => hswap c)]
    -- Move c to innermost: c, a, b -> a, b, c
    rw [sumL_comm]
    apply sumL_congr; intro a _
    rw [sumL_comm]
  -- Similarly express RHS as the same triple sum
  have hrhs : dConvVal f (ArithFn.mul g h) n =
      sumL (List.range M) (fun a =>
        sumL (List.range M) (fun b =>
          sumL (List.range M) (fun c =>
            if a * b * c = n then f.val a * g.val b * h.val c else 0))) := by
    have hstep1 :
        sumL (List.range M) (fun a =>
          sumL (List.range M) (fun e =>
            if a * e = n then f.val a * dConvVal g h e else 0)) =
        sumL (List.range M) (fun a =>
          sumL (List.range M) (fun e =>
            sumL (List.range M) (fun b =>
              sumL (List.range M) (fun c =>
                if a * e = n then (if b * c = e then f.val a * (g.val b * h.val c) else 0) else 0)))) := by
      apply sumL_congr; intro a _
      apply sumL_congr; intro e he
      have he_le : e + 1 ≤ M := by
        have := List.mem_range.mp he
        omega
      split
      · rw [dConvVal_eq_range g h e M he_le, ← sumL_mul_left]
        apply sumL_congr; intro b _
        rw [← sumL_mul_left]
        apply sumL_congr; intro c _
        split <;> simp
      · rw [sumL_congr (List.range M) _ (fun _ => 0)]
        · exact (sumL_zero _).symm
        · intro b _; exact sumL_zero _
    change sumL (List.range M) (fun a =>
      sumL (List.range M) (fun e =>
        if a * e = n then f.val a * dConvVal g h e else 0)) = _
    rw [hstep1]
    apply sumL_congr; intro a _
    rw [sumL_comm]
    apply sumL_congr; intro b _
    rw [sumL_comm]
    apply sumL_congr; intro c _
    by_cases habc : a * b * c = n
    · by_cases hne : f.val a * (g.val b * h.val c) = 0
      · have hne2 : f.val a * g.val b * h.val c = 0 := by rw [Int.mul_assoc]; exact hne
        simp only [habc, ite_true, hne2]
        rw [sumL_congr (List.range M) _ (fun _ => 0)]
        · exact sumL_zero _
        · intro e _; simp [hne]
      · have ha0 : a ≠ 0 := fun ha => hne (by simp [ha, f.zero_eq])
        have hbc_le : b * c < M := by
          have : b * c ≤ a * (b * c) := Nat.le_mul_of_pos_left (b * c) (by omega)
          rw [← Nat.mul_assoc] at this
          omega
        have hrew : sumL (List.range M) (fun e =>
            if a * e = n then (if b * c = e then f.val a * (g.val b * h.val c) else 0) else 0) =
            sumL (List.range M) (fun e =>
              if e = b * c then f.val a * (g.val b * h.val c) else 0) := by
          apply sumL_congr; intro e _
          by_cases heeq : e = b * c
          · subst heeq
            have : a * (b * c) = n := by rw [← Nat.mul_assoc]; exact habc
            simp [this]
          · have hne' : b * c ≠ e := fun h => heeq h.symm
            simp [heeq, hne']
        rw [hrew, sumL_range_ite_eq M (b * c) hbc_le]
        simp [habc, Int.mul_assoc]
    · simp only [habc, ite_false]
      rw [sumL_congr (List.range M) _ (fun _ => 0)]
      · exact sumL_zero _
      · intro e _
        split
        · rename_i hae
          split
          · rename_i hbce
            exact False.elim (habc (by rw [Nat.mul_assoc, hbce, hae]))
          · rfl
        · rfl
  rw [hlhs, hrhs]

/-! ### 2. Exact Support-Vanishing Theorem for Powers of Remainder `R^k` -/

def ArithFn.pow (f : ArithFn) : Nat → ArithFn
  | 0 => ArithFn.one
  | k + 1 => ArithFn.mul f (ArithFn.pow f k)

/-- If `f` vanishes on `0..A` and `g` vanishes on `0..B`, then `f * g` vanishes on
    every `n < (A + 1) * (B + 1)`. -/
theorem conv_vanishes_below (f g : ArithFn) (A B : Nat)
    (hf : ∀ a ≤ A, f.val a = 0) (hg : ∀ b ≤ B, g.val b = 0) :
    ∀ n < (A + 1) * (B + 1), (ArithFn.mul f g).val n = 0 := by
  intro n hn
  simp only [ArithFn.mul, dConvVal]
  rw [sumL_congr (List.range (n + 1)) _ (fun _ => 0)]
  · exact sumL_zero _
  · intro a _
    rw [sumL_congr (List.range (n + 1)) _ (fun _ => 0)]
    · exact sumL_zero _
    · intro b _
      split
      · rename_i hab
        by_cases ha : a ≤ A
        · simp [hf a ha]
        · by_cases hb : b ≤ B
          · simp [hg b hb]
          · have ha1 : A + 1 ≤ a := by omega
            have hb1 : B + 1 ≤ b := by omega
            have hmul : (A + 1) * (B + 1) ≤ a * b := Nat.mul_le_mul ha1 hb1
            omega
      · rfl

/-- If `R` vanishes on `0..U`, then `R^k` vanishes on all `n < (U + 1)^k`. -/
theorem pow_vanishes_below (R : ArithFn) (U : Nat)
    (hR : ∀ n ≤ U, R.val n = 0) :
    ∀ k n, n < (U + 1) ^ k → (ArithFn.pow R k).val n = 0 := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    rfl
  | succ k ih =>
    intro n hn
    simp only [ArithFn.pow]
    have hpow : (U + 1) ^ (k + 1) = (U + 1) * (U + 1) ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hn
    cases hk : (U + 1) ^ k with
    | zero =>
      have : 0 < (U + 1) ^ k := Nat.pow_pos (by omega)
      omega
    | succ m =>
      rw [hk] at hn ih
      exact conv_vanishes_below R (ArithFn.pow R k) U m hR (fun b hb => ih b (by omega)) n hn

/-- Concrete Heath-Brown polynomial on `ArithFn`. -/
def hbPolyFn (x : ArithFn) : Nat → ArithFn
  | 0 => ArithFn.zero
  | k + 1 => ArithFn.add x (ArithFn.mul (ArithFn.sub ArithFn.one x) (hbPolyFn x k))

theorem hbPolyFn_add_rem (x : ArithFn) (k : Nat) :
    ArithFn.add (hbPolyFn x k) (ArithFn.pow (ArithFn.sub ArithFn.one x) k) = ArithFn.one := by
  induction k with
  | zero =>
    simp only [hbPolyFn, ArithFn.pow, ArithFn.zero_add]
  | succ k ih =>
    simp only [hbPolyFn, ArithFn.pow]
    rw [ArithFn.add_assoc, ← ArithFn.left_distrib, ih, ArithFn.mul_comm _ ArithFn.one,
      ArithFn.one_mul]
    apply ArithFn.ext; intro n
    simp only [ArithFn.add, ArithFn.sub, ArithFn.neg]
    omega

/-- **Concrete Heath-Brown Truncation Theorem on `ArithFn`**:
    Let `M` be any truncated Möbius function and `ζ` be the constant-1 function such that
    the remainder `R = δ - M * ζ` vanishes on all `n ≤ U` (which holds whenever `M(d) = μ(d)` for `d ≤ U`).
    Then for EVERY `k ≥ 1` and EVERY `n < (U + 1)^k`, the `k`-fold Heath-Brown identity is EXACT:
      `Λ(n) = (hbPolyFn (M * ζ) k * Λ)(n)`. -/
theorem heath_brown_exact_below_pow (M ζ Λ : ArithFn) (U k : Nat)
    (hR : ∀ n ≤ U, (ArithFn.sub ArithFn.one (ArithFn.mul M ζ)).val n = 0) :
    ∀ n < (U + 1) ^ k, Λ.val n = (ArithFn.mul (hbPolyFn (ArithFn.mul M ζ) k) Λ).val n := by
  intro n hn
  have hgen : Λ = ArithFn.add
      (ArithFn.mul (hbPolyFn (ArithFn.mul M ζ) k) Λ)
      (ArithFn.mul (ArithFn.pow (ArithFn.sub ArithFn.one (ArithFn.mul M ζ)) k) Λ) := by
    have h1 := hbPolyFn_add_rem (ArithFn.mul M ζ) k
    calc Λ = ArithFn.mul ArithFn.one Λ := (ArithFn.one_mul Λ).symm
      _ = ArithFn.mul (ArithFn.add (hbPolyFn (ArithFn.mul M ζ) k)
            (ArithFn.pow (ArithFn.sub ArithFn.one (ArithFn.mul M ζ)) k)) Λ := by rw [h1]
      _ = ArithFn.add (ArithFn.mul (hbPolyFn (ArithFn.mul M ζ) k) Λ)
            (ArithFn.mul (ArithFn.pow (ArithFn.sub ArithFn.one (ArithFn.mul M ζ)) k) Λ) := by
          rw [ArithFn.mul_comm, ArithFn.left_distrib, ArithFn.mul_comm Λ, ArithFn.mul_comm Λ]
  have hrem0 : (ArithFn.mul (ArithFn.pow (ArithFn.sub ArithFn.one (ArithFn.mul M ζ)) k) Λ).val n = 0 := by
    have hpow_pos : 0 < (U + 1) ^ k := Nat.pow_pos (by omega)
    cases hpk : (U + 1) ^ k with
    | zero => omega
    | succ m =>
      rw [hpk] at hn
      have hvan : ∀ a ≤ m, (ArithFn.pow (ArithFn.sub ArithFn.one (ArithFn.mul M ζ)) k).val a = 0 :=
        fun a ha => pow_vanishes_below _ U hR k a (by omega)
      have h0 : ∀ b ≤ 0, Λ.val b = 0 := fun b hb => by
        have : b = 0 := by omega
        subst this; exact Λ.zero_eq
      exact conv_vanishes_below _ Λ m 0 hvan h0 n (by omega)
  have heval := congrArg (fun f => f.val n) hgen
  simp only [ArithFn.add, hrem0] at heval
  omega

end ParityTools.DirichletRing

#print axioms ParityTools.DirichletRing.ArithFn.mul_assoc
#print axioms ParityTools.DirichletRing.ArithFn.mul_comm
#print axioms ParityTools.DirichletRing.pow_vanishes_below
#print axioms ParityTools.DirichletRing.heath_brown_exact_below_pow
