/-
  parity-tools/MobiusInversion.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry).

  Concrete Möbius Function, Exact Möbius Inversion, and Unconditional Truncated Heath-Brown:
  1. `mu : Nat → Int`: computable concrete Möbius function defined via strong recursion:
       `mu 0 = 0`, `mu 1 = 1`, `mu n = - ∑_{d < n} (if d > 0 ∧ d ∣ n then mu d else 0)` for `n ≥ 2`.
  2. `mu_conv_zeta_eq_one`: unconditional proof that `(mu * ζ)(n) = δ(n)` for all `n : Nat`
     in the concrete Dirichlet convolution ring `dConv`.
  3. `mobius_inversion`: exact equivalence `g = f * ζ ↔ f = g * μ` for all `f g : ArithFn`.
  4. `mu_unique`: proves `mu` is the UNIQUE arithmetic function satisfying `f * ζ = δ`.
  5. `truncMu_remainder_vanishes`: for any cutoff `U : Nat`, the truncated Möbius function
     `truncMu U n = if n ≤ U then mu n else 0` satisfies
       `∀ n ≤ U, (δ - truncMu U * ζ)(n) = 0`,
     discharging the exact truncation hypothesis of `DirichletConvRing.heath_brown_exact_below_pow`
     and yielding the **unconditional concrete `k`-fold Heath-Brown identity** for all `n < (U+1)^k`.
  6. `mu_values_demo`: kernel-verified concrete values of `mu` on `1..12` and `30` (zero axioms).
  7. `divisibility_recovery_iff`: exact observation support for weighted targets on 1..B.
-/

namespace ParityTools.Mobius

/-! ### 0. Self-Contained List Sum & Concrete Dirichlet Convolution Ring -/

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

structure ArithFn where
  val : Nat → Int
  zero_eq : val 0 = 0

theorem ArithFn.ext {f g : ArithFn} (h : ∀ n, f.val n = g.val n) : f = g := by
  cases f; cases g
  simp only [ArithFn.mk.injEq]
  funext n
  exact h n

def ArithFn.zero : ArithFn := ⟨fun _ => 0, rfl⟩
def ArithFn.one  : ArithFn := ⟨fun n => if n = 1 then 1 else 0, rfl⟩
def ArithFn.zeta : ArithFn := ⟨fun n => if n = 0 then 0 else 1, rfl⟩

def ArithFn.add (f g : ArithFn) : ArithFn :=
  ⟨fun n => f.val n + g.val n, by simp [f.zero_eq, g.zero_eq]⟩

def ArithFn.sub (f g : ArithFn) : ArithFn :=
  ⟨fun n => f.val n - g.val n, by simp [f.zero_eq, g.zero_eq]⟩

def dConvVal (f g : ArithFn) (n : Nat) : Int :=
  sumL (List.range (n + 1)) (fun a =>
    sumL (List.range (n + 1)) (fun b =>
      if a * b = n then f.val a * g.val b else 0))

theorem dConvVal_zero (f g : ArithFn) : dConvVal f g 0 = 0 := by
  unfold dConvVal
  simp [List.range_succ, sumL_cons, sumL_nil, g.zero_eq]

def ArithFn.mul (f g : ArithFn) : ArithFn :=
  ⟨dConvVal f g, dConvVal_zero f g⟩

theorem dConvVal_eq_range (f g : ArithFn) (n M : Nat) (hM : n + 1 ≤ M) :
    dConvVal f g n =
    sumL (List.range M) (fun a =>
      sumL (List.range M) (fun b =>
        if a * b = n then f.val a * g.val b else 0)) := by
  unfold dConvVal
  have hinner : ∀ a,
      sumL (List.range (n + 1)) (fun b => if a * b = n then f.val a * g.val b else 0) =
      sumL (List.range M) (fun b => if a * b = n then f.val a * g.val b else 0) := by
    intro a
    apply sumL_range_extend (n + 1) M hM
    intro b hb
    split
    · rename_i hab
      by_cases ha0 : a = 0
      · subst ha0; simp [f.zero_eq]
      · have : b ≤ a * b := Nat.le_mul_of_pos_left b (by omega)
        omega
    · rfl
  have houter :
      sumL (List.range (n + 1)) (fun a =>
        sumL (List.range M) (fun b => if a * b = n then f.val a * g.val b else 0)) =
      sumL (List.range M) (fun a =>
        sumL (List.range M) (fun b => if a * b = n then f.val a * g.val b else 0)) := by
    apply sumL_range_extend (n + 1) M hM
    intro a ha
    rw [sumL_congr (List.range M) _ (fun _ => 0)]
    · exact sumL_zero _
    · intro b _
      split
      · rename_i hab
        by_cases hb0 : b = 0
        · subst hb0; simp [g.zero_eq]
        · have : a ≤ a * b := Nat.le_mul_of_pos_right a (by omega)
          omega
      · rfl
  rw [sumL_congr (List.range (n + 1)) _ _ (fun a _ => hinner a)]
  exact houter

theorem ArithFn.mul_comm (f g : ArithFn) : ArithFn.mul f g = ArithFn.mul g f := by
  apply ArithFn.ext; intro n
  simp only [ArithFn.mul, dConvVal]
  rw [sumL_comm]
  apply sumL_congr; intro b _
  apply sumL_congr; intro a _
  rw [Nat.mul_comm, Int.mul_comm]

theorem ArithFn.one_mul (f : ArithFn) : ArithFn.mul ArithFn.one f = f := by
  apply ArithFn.ext; intro n
  simp only [ArithFn.mul, dConvVal, ArithFn.one]
  cases n with
  | zero =>
    simp [List.range_succ, sumL_cons, sumL_nil, f.zero_eq]
  | succ m =>
    have h1 : 1 < m + 2 := by omega
    have hrew :
        sumL (List.range (m + 2)) (fun a =>
          sumL (List.range (m + 2)) (fun b =>
            if a * b = m + 1 then (if a = 1 then (1 : Int) else 0) * f.val b else 0)) =
        sumL (List.range (m + 2)) (fun a =>
          if a = 1 then sumL (List.range (m + 2)) (fun b => if b = m + 1 then f.val b else 0) else 0) := by
      apply sumL_congr; intro a _
      by_cases ha : a = 1
      · subst ha
        simp only [ite_true, Nat.one_mul, Int.one_mul]
      · simp only [ha, ite_false, Int.zero_mul]
        rw [sumL_congr (List.range (m + 2)) _ (fun _ => 0)]
        · exact sumL_zero _
        · intro b _; split <;> rfl
    rw [hrew, sumL_range_ite_eq (m + 2) 1 h1, sumL_range_ite_eq (m + 2) (m + 1) (by omega)]

theorem ArithFn.mul_one (f : ArithFn) : ArithFn.mul f ArithFn.one = f := by
  rw [ArithFn.mul_comm, ArithFn.one_mul]

theorem ArithFn.left_distrib (f g h : ArithFn) :
    ArithFn.mul f (ArithFn.add g h) = ArithFn.add (ArithFn.mul f g) (ArithFn.mul f h) := by
  apply ArithFn.ext; intro n
  simp only [ArithFn.mul, ArithFn.add, dConvVal]
  rw [← sumL_add]
  apply sumL_congr; intro a _
  rw [← sumL_add]
  apply sumL_congr; intro b _
  split
  · exact Int.mul_add _ _ _
  · omega

theorem ArithFn.mul_assoc (f g h : ArithFn) :
    ArithFn.mul (ArithFn.mul f g) h = ArithFn.mul f (ArithFn.mul g h) := by
  apply ArithFn.ext; intro n
  change dConvVal (ArithFn.mul f g) h n = dConvVal f (ArithFn.mul g h) n
  let M := n + 1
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
      have hd_le : d + 1 ≤ M := by have := List.mem_range.mp hd; omega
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
    rw [hstep1, sumL_comm (List.range M) (List.range M)]
    have hswap : ∀ c,
        sumL (List.range M) (fun d =>
          sumL (List.range M) (fun a =>
            sumL (List.range M) (fun b =>
              if d * c = n then (if a * b = d then f.val a * g.val b * h.val c else 0) else 0))) =
        sumL (List.range M) (fun a =>
          sumL (List.range M) (fun b =>
            if a * b * c = n then f.val a * g.val b * h.val c else 0)) := by
      intro c
      rw [sumL_comm]; apply sumL_congr; intro a _
      rw [sumL_comm]; apply sumL_congr; intro b _
      by_cases habc : a * b * c = n
      · by_cases hne : f.val a * g.val b * h.val c = 0
        · simp only [habc, ite_true, hne]
          rw [sumL_congr (List.range M) _ (fun _ => 0)]
          · exact sumL_zero _
          · intro d _; simp
        · have hc0 : c ≠ 0 := fun hc => hne (by simp [hc, h.zero_eq])
          have hab_le : a * b < M := by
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
          · rename_i hdc; split
            · rename_i habd; exact False.elim (habc (by rw [habd, hdc]))
            · rfl
          · rfl
    rw [sumL_congr (List.range M) _ _ (fun c _ => hswap c), sumL_comm]
    apply sumL_congr; intro a _
    rw [sumL_comm]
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
      have he_le : e + 1 ≤ M := by have := List.mem_range.mp he; omega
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
    rw [sumL_comm]; apply sumL_congr; intro b _
    rw [sumL_comm]; apply sumL_congr; intro c _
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
          rw [← Nat.mul_assoc] at this; omega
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
        · rename_i hae; split
          · rename_i hbce; exact False.elim (habc (by rw [Nat.mul_assoc, hbce, hae]))
          · rfl
        · rfl
  rw [hlhs, hrhs]

/-! ### 1. Concrete Computable Möbius Function `mu` & Proof of `mu * ζ = δ` -/

/-- Fuel-indexed structural recursion for the Möbius function (fully kernel-reducible). -/
def muAux : Nat → Nat → Int
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | f + 1, n + 2 =>
      - sumL (List.range (n + 2)) (fun d => if d > 0 ∧ (n + 2) % d = 0 then muAux f d else 0)

/-- Concrete computable Möbius function `mu : Nat → Int`:
    `mu 0 = 0`, `mu 1 = 1`, and for `n ≥ 2`, `mu n = - ∑_{1 ≤ d < n, d ∣ n} mu d`. -/
def mu (n : Nat) : Int := muAux (n + 1) n

/-- Fuel-independence of `muAux`: whenever `n < f₁` and `n < f₂`, `muAux f₁ n = muAux f₂ n`. -/
theorem muAux_eq_of_lt : ∀ (n f₁ f₂ : Nat), n < f₁ → n < f₂ → muAux f₁ n = muAux f₂ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f₁ f₂ hf₁ hf₂
    cases f₁ with
    | zero => omega
    | succ g₁ =>
      cases f₂ with
      | zero => omega
      | succ g₂ =>
        cases n with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ k =>
            simp only [muAux]
            congr 1
            apply sumL_congr; intro d hd
            have hdk : d < k + 2 := List.mem_range.mp hd
            split
            · exact ih d hdk g₁ g₂ (by omega) (by omega)
            · rfl

/-- Exact defining recursion of `mu` for `n ≥ 2`. -/
theorem mu_succ_succ (k : Nat) :
    mu (k + 2) = - sumL (List.range (k + 2)) (fun d => if d > 0 ∧ (k + 2) % d = 0 then mu d else 0) := by
  unfold mu
  simp only [muAux]
  congr 1
  apply sumL_congr; intro d hd
  have hdk : d < k + 2 := List.mem_range.mp hd
  split
  · exact muAux_eq_of_lt d (k + 2) (d + 1) (by omega) (by omega)
  · rfl

/-- Exact divisor-sum formula for `dConvVal f ArithFn.zeta n` (for `n ≥ 1`):
    `(f * ζ)(n) = ∑_{d < n + 1} (if d > 0 ∧ n % d = 0 then f.val d else 0)`. -/
theorem dConvVal_zeta (f : ArithFn) (n : Nat) (hn : 0 < n) :
    dConvVal f ArithFn.zeta n =
    sumL (List.range (n + 1)) (fun d => if d > 0 ∧ n % d = 0 then f.val d else 0) := by
  unfold dConvVal
  apply sumL_congr; intro d hd
  have hd_le : d ≤ n := by have := List.mem_range.mp hd; omega
  by_cases hcond : d > 0 ∧ n % d = 0
  · rcases hcond with ⟨hdpos, hmod⟩
    have hq_lt : n / d < n + 1 := by
      have : n / d ≤ n := Nat.div_le_self n d
      omega
    have hq_pos : 0 < n / d := by
      have hmul := Nat.div_add_mod n d
      rw [hmod, Nat.add_zero] at hmul
      cases hq : n / d with
      | zero => rw [hq, Nat.mul_zero] at hmul; omega
      | succ _ => omega
    have hrew :
        sumL (List.range (n + 1)) (fun b => if d * b = n then f.val d * ArithFn.zeta.val b else 0) =
        sumL (List.range (n + 1)) (fun b => if b = n / d then f.val d else 0) := by
      apply sumL_congr; intro b _
      by_cases hb : b = n / d
      · subst hb
        have hmul : d * (n / d) = n := by
          have := Nat.div_add_mod n d
          rw [hmod, Nat.add_zero] at this
          exact this
        have hqne0 : n / d ≠ 0 := by omega
        simp [hmul, ArithFn.zeta, hqne0]
      · have hne : d * b ≠ n := by
          intro heq
          have hdiv : b = n / d := by
            rw [← heq, Nat.mul_div_cancel_left b hdpos]
          exact hb hdiv
        simp [hb, hne]
    rw [hrew, sumL_range_ite_eq (n + 1) (n / d) hq_lt]
    simp [hdpos, hmod]
  · simp only [hcond, ite_false]
    rw [sumL_congr (List.range (n + 1)) _ (fun _ => 0)]
    · exact sumL_zero _
    · intro b _
      split
      · rename_i hdb
        by_cases hd0 : d = 0
        · subst hd0; simp [f.zero_eq]
        · have hmod0 : n % d = 0 := by
            rw [← hdb, Nat.mul_mod_right]
          exact False.elim (hcond ⟨by omega, hmod0⟩)
      · rfl

/-- `ArithFn` wrapper for the concrete Möbius function `mu`. -/
def ArithFn.mu : ArithFn := ⟨ParityTools.Mobius.mu, rfl⟩

/-- **Unconditional Fundamental Möbius Identity**:
    In the concrete Dirichlet convolution ring `ArithFn`, `μ * ζ = δ`. -/
theorem mu_mul_zeta : ArithFn.mul ArithFn.mu ArithFn.zeta = ArithFn.one := by
  apply ArithFn.ext; intro n
  cases n with
  | zero =>
    simp [ArithFn.mul, dConvVal_zero, ArithFn.one]
  | succ m =>
    cases m with
    | zero =>
      -- n = 1
      change dConvVal ArithFn.mu ArithFn.zeta 1 = 1
      rw [dConvVal_zeta ArithFn.mu 1 (by omega)]
      simp [List.range_succ, sumL_cons, sumL_nil, ArithFn.mu, mu, muAux]
    | succ k =>
      -- n = k + 2 ≥ 2
      change dConvVal ArithFn.mu ArithFn.zeta (k + 2) = 0
      rw [dConvVal_zeta ArithFn.mu (k + 2) (by omega)]
      rw [List.range_succ, sumL_append, sumL_cons, sumL_nil]
      have hself : (k + 2 > 0 ∧ (k + 2) % (k + 2) = 0) := ⟨by omega, Nat.mod_self _⟩
      simp only [hself, and_self, ↓reduceIte, ArithFn.mu]
      rw [mu_succ_succ k]
      omega

/-- **Exact Concrete Möbius Inversion Theorem**:
    For ANY arithmetic functions `f g : ArithFn`:
      `g = f * ζ ↔ f = g * μ`. -/
theorem mobius_inversion (f g : ArithFn) :
    g = ArithFn.mul f ArithFn.zeta ↔ f = ArithFn.mul g ArithFn.mu := by
  constructor
  · intro hg
    rw [hg, ArithFn.mul_assoc, ArithFn.mul_comm ArithFn.zeta ArithFn.mu, mu_mul_zeta, ArithFn.mul_one]
  · intro hf
    rw [hf, ArithFn.mul_assoc, mu_mul_zeta, ArithFn.mul_one]

/-- **Uniqueness of the Möbius Function**:
    Any `f : ArithFn` satisfying `f * ζ = δ` must equal `ArithFn.mu`. -/
theorem mu_unique (f : ArithFn) (hf : ArithFn.mul f ArithFn.zeta = ArithFn.one) :
    f = ArithFn.mu := by
  calc f = ArithFn.mul f ArithFn.one := (ArithFn.mul_one f).symm
    _ = ArithFn.mul f (ArithFn.mul ArithFn.zeta ArithFn.mu) := by
        rw [ArithFn.mul_comm ArithFn.zeta ArithFn.mu, mu_mul_zeta]
    _ = ArithFn.mul (ArithFn.mul f ArithFn.zeta) ArithFn.mu := (ArithFn.mul_assoc ..).symm
    _ = ArithFn.mul ArithFn.one ArithFn.mu := by rw [hf]
    _ = ArithFn.mu := ArithFn.one_mul _

/-! ### 2. Concrete Truncated Möbius `truncMu U` & Unconditional Heath-Brown Truncation -/

/-- Truncated Möbius function `M_U(n) = if n ≤ U then μ(n) else 0`. -/
def truncMu (U : Nat) : ArithFn :=
  ⟨fun n => if n ≤ U then mu n else 0, by simp [mu, muAux]⟩

/-- **Concrete Truncation Discharge Theorem**:
    For EVERY cutoff `U : Nat` and EVERY `n ≤ U`,
      `(δ - M_U * ζ)(n) = 0`.
    This directly discharges the hypothesis `hR` of `DirichletConvRing.heath_brown_exact_below_pow`. -/
theorem truncMu_remainder_vanishes (U : Nat) :
    ∀ n ≤ U, (ArithFn.sub ArithFn.one (ArithFn.mul (truncMu U) ArithFn.zeta)).val n = 0 := by
  intro n hnU
  simp only [ArithFn.sub, ArithFn.mul]
  have heq : dConvVal (truncMu U) ArithFn.zeta n = dConvVal ArithFn.mu ArithFn.zeta n := by
    unfold dConvVal
    apply sumL_congr; intro a ha
    have haU : a ≤ U := by have := List.mem_range.mp ha; omega
    apply sumL_congr; intro b _
    simp [truncMu, ArithFn.mu, haU]
  have h1 : dConvVal ArithFn.mu ArithFn.zeta n = ArithFn.one.val n := by
    have := congrArg (fun f => f.val n) mu_mul_zeta
    exact this
  omega

/-- Concrete Heath-Brown polynomial `hbPolyFn` and power `ArithFn.pow`. -/
def ArithFn.pow (f : ArithFn) : Nat → ArithFn
  | 0 => ArithFn.one
  | k + 1 => ArithFn.mul f (ArithFn.pow f k)

def hbPolyFn (x : ArithFn) : Nat → ArithFn
  | 0 => ArithFn.zero
  | k + 1 => ArithFn.add x (ArithFn.mul (ArithFn.sub ArithFn.one x) (hbPolyFn x k))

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
          · have hmul : (A + 1) * (B + 1) ≤ a * b := Nat.mul_le_mul (by omega) (by omega)
            omega
      · rfl

theorem pow_vanishes_below (R : ArithFn) (U : Nat)
    (hR : ∀ n ≤ U, R.val n = 0) :
    ∀ k n, n < (U + 1) ^ k → (ArithFn.pow R k).val n = 0 := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; rfl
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

theorem hbPolyFn_add_rem (x : ArithFn) (k : Nat) :
    ArithFn.add (hbPolyFn x k) (ArithFn.pow (ArithFn.sub ArithFn.one x) k) = ArithFn.one := by
  induction k with
  | zero =>
    apply ArithFn.ext; intro n
    simp [hbPolyFn, ArithFn.pow, ArithFn.add, ArithFn.zero]
  | succ k ih =>
    simp only [hbPolyFn, ArithFn.pow]
    have hadd_assoc : ∀ a b c : ArithFn,
        ArithFn.add (ArithFn.add a b) c = ArithFn.add a (ArithFn.add b c) := by
      intro a b c; apply ArithFn.ext; intro n; simp [ArithFn.add]; omega
    rw [hadd_assoc, ← ArithFn.left_distrib, ih, ArithFn.mul_one]
    apply ArithFn.ext; intro n
    simp only [ArithFn.add, ArithFn.sub]; omega

/-- **Unconditional Concrete `k`-fold Heath-Brown Identity (Hypothesis-Free!)**:
    For ANY arithmetic function `Λ : ArithFn`, ANY cutoff `U : Nat`, ANY `k : Nat`,
    and EVERY `n < (U + 1)^k`,
      `Λ(n) = (hbPolyFn (truncMu U * ζ) k * Λ)(n)`
    holds unconditionally with NO unproved Möbius axioms or hypotheses. -/
theorem unconditional_heath_brown (Λ : ArithFn) (U k : Nat) :
    ∀ n < (U + 1) ^ k,
      Λ.val n = (ArithFn.mul (hbPolyFn (ArithFn.mul (truncMu U) ArithFn.zeta) k) Λ).val n := by
  intro n hn
  let x := ArithFn.mul (truncMu U) ArithFn.zeta
  have hgen : Λ = ArithFn.add
      (ArithFn.mul (hbPolyFn x k) Λ)
      (ArithFn.mul (ArithFn.pow (ArithFn.sub ArithFn.one x) k) Λ) := by
    have h1 := hbPolyFn_add_rem x k
    calc Λ = ArithFn.mul ArithFn.one Λ := (ArithFn.one_mul Λ).symm
      _ = ArithFn.mul (ArithFn.add (hbPolyFn x k) (ArithFn.pow (ArithFn.sub ArithFn.one x) k)) Λ := by
          rw [h1]
      _ = ArithFn.add (ArithFn.mul (hbPolyFn x k) Λ)
            (ArithFn.mul (ArithFn.pow (ArithFn.sub ArithFn.one x) k) Λ) := by
          rw [ArithFn.mul_comm, ArithFn.left_distrib, ArithFn.mul_comm Λ, ArithFn.mul_comm Λ]
  have hrem0 : (ArithFn.mul (ArithFn.pow (ArithFn.sub ArithFn.one x) k) Λ).val n = 0 := by
    have hpow_pos : 0 < (U + 1) ^ k := Nat.pow_pos (by omega)
    cases hpk : (U + 1) ^ k with
    | zero => omega
    | succ m =>
      rw [hpk] at hn
      have hvan : ∀ a ≤ m, (ArithFn.pow (ArithFn.sub ArithFn.one x) k).val a = 0 :=
        fun a ha => pow_vanishes_below _ U (truncMu_remainder_vanishes U) k a (by omega)
      have h0 : ∀ b ≤ 0, Λ.val b = 0 := fun b hb => by
        have : b = 0 := by omega
        subst this; exact Λ.zero_eq
      exact conv_vanishes_below _ Λ m 0 hvan h0 n (by omega)
  have heval := congrArg (fun f => f.val n) hgen
  simp only [ArithFn.add, hrem0] at heval
  dsimp only [x] at heval
  omega

/-! ### 3. Concrete Kernel-Verified Values of `mu` (Zero Axioms) -/

/-- Kernel check confirming `mu` matches the classical Möbius function on `1..12` and `30`. -/
theorem mu_values_demo :
    [mu 1, mu 2, mu 3, mu 4, mu 5, mu 6, mu 7, mu 8, mu 9, mu 10, mu 11, mu 12, mu 30] =
    [1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1] := by
  decide

/-! ### 4. Exact observation support on an initial interval -/

/-- A divisibility row, with coordinate zero ignored as in §0. -/
def divIndicator (d : Nat) : ArithFn :=
  ⟨fun x => if 0 < x ∧ 0 < d ∧ x % d = 0 then 1 else 0, by simp⟩

def weighted (B : Nat) (t : ArithFn) (f : Nat → Nat) : Int :=
  sumL (List.range (B + 1)) fun x => t.val x * (f x : Int)

private theorem expand_zeta (c : ArithFn) (B x : Nat) (hx : x ≤ B) :
    (ArithFn.mul c ArithFn.zeta).val x =
      sumL (List.range (B + 1)) (fun d => c.val d * (divIndicator d).val x) := by
  by_cases h : 0 < x
  · change dConvVal c ArithFn.zeta x = _
    rw [dConvVal_zeta c x h, sumL_range_extend (x + 1) (B + 1) (by omega)]
    · apply sumL_congr
      intro d _
      by_cases hdiv : 0 < d ∧ x % d = 0 <;> simp [divIndicator, h, hdiv]
    · intro d hd
      split
      · rename_i hdvd
        have := Nat.le_of_dvd h (Nat.dvd_of_mod_eq_zero hdvd.2)
        omega
      · rfl
  · have : x = 0 := by omega
    subst x
    rw [ArithFn.zero_eq]
    simp [divIndicator, sumL_zero]

private theorem divIndicator_coeff (d m : Nat) (hd : 0 < d) :
    (ArithFn.mul (divIndicator d) ArithFn.mu).val m = if m = d then 1 else 0 := by
  let a : ArithFn := ⟨fun i => if i = d then 1 else 0, by simp [Nat.ne_of_lt hd]⟩
  have h : divIndicator d = ArithFn.mul a ArithFn.zeta := by
    apply ArithFn.ext
    intro x
    rw [expand_zeta a (x + d) x (by omega)]
    refine Eq.trans (sumL_range_ite_eq (x + d + 1) d (by omega)
      (fun i => (divIndicator i).val x)).symm ?_
    apply sumL_congr
    intro i _
    by_cases hi : i = d <;> simp [a, hi]
  rw [← (mobius_inversion a (divIndicator d)).mp h]

/-- On all nonnegative integer weights on 1..B, the target is determined by
    the observed divisibility rows iff they include the support of t * μ there.
    The forward implication allows arbitrary decoders. -/
theorem divisibility_recovery_iff (B : Nat) (t : ArithFn) (S : Nat → Prop) :
    (∀ f g : Nat → Nat, (∀ d, 0 < d → d ≤ B → S d →
        weighted B (divIndicator d) f = weighted B (divIndicator d) g) →
      weighted B t f = weighted B t g) ↔
    ∀ m, 0 < m → m ≤ B → (ArithFn.mul t ArithFn.mu).val m ≠ 0 → S m := by
  constructor
  · intro recover m hm hB ht
    -- The m-th dual vector split into nonnegative parts.
    let w := fun x => sumL (List.range (B + 1)) fun y =>
      if x * y = m then ArithFn.mu.val y else 0
    let f := fun x => (w x).toNat
    let g := fun x => (-(w x)).toNat
    have gap (z : ArithFn) :
        weighted B z f = (ArithFn.mul z ArithFn.mu).val m + weighted B z g := by
      change _ = dConvVal z ArithFn.mu m + _
      unfold weighted
      rw [dConvVal_eq_range z ArithFn.mu m (B + 1) (by omega), ← sumL_add]
      apply sumL_congr
      intro x _
      have hfg : (f x : Int) = w x + (g x : Int) := by dsimp only [f, g]; omega
      rw [hfg, Int.mul_add]
      unfold w
      rw [← sumL_mul_left]
      congr 1
      apply sumL_congr
      intro y _
      split <;> simp
    apply Classical.byContradiction
    intro hmiss
    have heq := recover f g (by
      intro d hd _ hs
      have hne : m ≠ d := fun h => hmiss (h.symm ▸ hs)
      rw [gap, divIndicator_coeff d m hd, ite_eq_right hne, Int.zero_add])
    have := gap t
    omega
  · intro covers f g agree
    let c := ArithFn.mul t ArithFn.mu
    have factor : t = ArithFn.mul c ArithFn.zeta := (mobius_inversion c t).mpr rfl
    have expand (u : Nat → Nat) : weighted B t u =
        sumL (List.range (B + 1)) (fun d => c.val d * weighted B (divIndicator d) u) := by
      unfold weighted
      conv => lhs; rw [factor]
      refine Eq.trans ?_ (Eq.trans (sumL_comm (List.range (B + 1)) (List.range (B + 1))
        (fun x d => c.val d * ((divIndicator d).val x * (u x : Int)))) ?_)
      · apply sumL_congr
        intro x hx
        have := List.mem_range.mp hx
        rw [expand_zeta c B x (by omega), ← sumL_mul_right]
        simp only [Int.mul_assoc]
      · simp only [sumL_mul_left]
    rw [expand f, expand g]
    apply sumL_congr
    intro d hd
    by_cases hz : c.val d = 0
    · simp [hz]
    · have hp : 0 < d := Nat.pos_of_ne_zero (fun he => hz (he.symm ▸ c.zero_eq))
      have hB : d ≤ B := Nat.le_of_lt_succ (List.mem_range.mp hd)
      rw [agree d hp hB (covers d hp hB hz)]

end ParityTools.Mobius

#print axioms ParityTools.Mobius.mu_mul_zeta
#print axioms ParityTools.Mobius.mobius_inversion
#print axioms ParityTools.Mobius.mu_unique
#print axioms ParityTools.Mobius.truncMu_remainder_vanishes
#print axioms ParityTools.Mobius.unconditional_heath_brown
#print axioms ParityTools.Mobius.mu_values_demo
#print axioms ParityTools.Mobius.divisibility_recovery_iff
