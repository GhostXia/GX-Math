/-
  parity-tools/RamanujanSums.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  Exact Integer Ramanujan Sums `c_q(n)`, Divisor-Sum Orthogonality, Gauss's Totient Theorem,
  and the Exact Goldbach Singular-Series Local Factors:
  1. `ramanujanSum q n`: exact integer Kluyver-Möbius formula
       `c_q(n) = ∑_{d ∣ q, d ∣ n} d * μ(q / d) = (g_n * μ)(q)`,
     where `g_n(d) = if d ∣ n then d else 0`.
  2. `ramanujanSum_divisor_sum_eq`: UNCONDITIONAL exact orthogonality / divisor-sum theorem
     via concrete Möbius inversion `(g_n * μ) * ζ = g_n`:
       `∑_{d ∣ q} c_d(n) = if q ∣ n then (q : Int) else 0` (for all `q ≥ 1`).
  3. `gauss_totient_divisor_sum`: 1-line corollary at `n = 0` (`φ(q) := c_q(0)`):
       `∑_{d ∣ q} φ(d) = q` for every `q ≥ 1`.
  4. `ramanujanSum_periodicity`: `c_q(n % q) = c_q(n)` for all `q ≥ 1`.
  5. `ramanujanSum_coprime`: if `Nat.gcd q n = 1`, then `c_q(n) = μ(q)`.
  6. `ramanujanSum_prime`: for every prime `p`,
       `c_p(n) = if p ∣ n then (p - 1 : Int) else -1`.
  7. `goldbach_local_factor_exact` & `goldbach_odd_prime_factor_pos`:
     exact cleared-denominator Goldbach singular-series local factor `(p - 1)² + c_p(N)`:
     - equals `p * (p - 1) > 0` when `p ∣ N`,
     - equals `p * (p - 2) > 0` when `p ≥ 3` and `¬(p ∣ N)`,
     - equals `2` when `p = 2, 2 ∣ N`, and `0` when `p = 2, ¬(2 ∣ N)`.
  8. `ramanujan_table_demo` (propext, Quot.sound): concrete kernel-checked values of `c_q(n)` & `φ(q)`.
-/

namespace ParityTools.Ramanujan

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

def ArithFn.one  : ArithFn := ⟨fun n => if n = 1 then 1 else 0, rfl⟩
def ArithFn.zeta : ArithFn := ⟨fun n => if n = 0 then 0 else 1, rfl⟩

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
    intro a; apply sumL_range_extend (n + 1) M hM; intro b hb
    split
    · rename_i hab
      by_cases ha0 : a = 0
      · subst ha0; simp [f.zero_eq]
      · have : b ≤ a * b := Nat.le_mul_of_pos_left b (by omega); omega
    · rfl
  have houter :
      sumL (List.range (n + 1)) (fun a =>
        sumL (List.range M) (fun b => if a * b = n then f.val a * g.val b else 0)) =
      sumL (List.range M) (fun a =>
        sumL (List.range M) (fun b => if a * b = n then f.val a * g.val b else 0)) := by
    apply sumL_range_extend (n + 1) M hM; intro a ha
    rw [sumL_congr (List.range M) _ (fun _ => 0)]
    · exact sumL_zero _
    · intro b _; split
      · rename_i hab
        by_cases hb0 : b = 0
        · subst hb0; simp [g.zero_eq]
        · have : a ≤ a * b := Nat.le_mul_of_pos_right a (by omega); omega
      · rfl
  rw [sumL_congr (List.range (n + 1)) _ _ (fun a _ => hinner a)]
  exact houter

theorem ArithFn.mul_comm (f g : ArithFn) : ArithFn.mul f g = ArithFn.mul g f := by
  apply ArithFn.ext; intro n
  simp only [ArithFn.mul, dConvVal]
  rw [sumL_comm]
  apply sumL_congr; intro b _; apply sumL_congr; intro a _
  rw [Nat.mul_comm, Int.mul_comm]

theorem ArithFn.one_mul (f : ArithFn) : ArithFn.mul ArithFn.one f = f := by
  apply ArithFn.ext; intro n
  simp only [ArithFn.mul, dConvVal, ArithFn.one]
  cases n with
  | zero => simp [List.range_succ, sumL_cons, sumL_nil, f.zero_eq]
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
      · subst ha; simp only [ite_true, Nat.one_mul, Int.one_mul]
      · simp only [ha, ite_false, Int.zero_mul]
        rw [sumL_congr (List.range (m + 2)) _ (fun _ => 0)]
        · exact sumL_zero _
        · intro b _; split <;> rfl
    rw [hrew, sumL_range_ite_eq (m + 2) 1 h1, sumL_range_ite_eq (m + 2) (m + 1) (by omega)]

theorem ArithFn.mul_one (f : ArithFn) : ArithFn.mul f ArithFn.one = f := by
  rw [ArithFn.mul_comm, ArithFn.one_mul]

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
        apply sumL_congr; intro a _; rw [← sumL_mul_right]
        apply sumL_congr; intro b _; split <;> simp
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
            have : a * b ≤ a * b * c := Nat.le_mul_of_pos_right (a * b) (by omega); omega
          have hrew : sumL (List.range M) (fun d =>
              if d * c = n then (if a * b = d then f.val a * g.val b * h.val c else 0) else 0) =
              sumL (List.range M) (fun d =>
                if d = a * b then f.val a * g.val b * h.val c else 0) := by
            apply sumL_congr; intro d _
            by_cases hdeq : d = a * b
            · subst hdeq; simp [habc]
            · have hne' : a * b ≠ d := fun h => hdeq h.symm; simp [hdeq, hne']
          rw [hrew, sumL_range_ite_eq M (a * b) hab_le]; simp [habc]
      · simp only [habc, ite_false]
        rw [sumL_congr (List.range M) _ (fun _ => 0)]
        · exact sumL_zero _
        · intro d _; split
          · rename_i hdc; split
            · rename_i habd; exact False.elim (habc (by rw [habd, hdc]))
            · rfl
          · rfl
    rw [sumL_congr (List.range M) _ _ (fun c _ => hswap c), sumL_comm]
    apply sumL_congr; intro a _; rw [sumL_comm]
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
        apply sumL_congr; intro b _; rw [← sumL_mul_left]
        apply sumL_congr; intro c _; split <;> simp
      · rw [sumL_congr (List.range M) _ (fun _ => 0)]
        · exact (sumL_zero _).symm
        · intro b _; exact sumL_zero _
    change sumL (List.range M) (fun a =>
      sumL (List.range M) (fun e =>
        if a * e = n then f.val a * dConvVal g h e else 0)) = _
    rw [hstep1]
    apply sumL_congr; intro a _; rw [sumL_comm]
    apply sumL_congr; intro b _; rw [sumL_comm]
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
          · have hne' : b * c ≠ e := fun h => heeq h.symm; simp [heeq, hne']
        rw [hrew, sumL_range_ite_eq M (b * c) hbc_le]; simp [habc, Int.mul_assoc]
    · simp only [habc, ite_false]
      rw [sumL_congr (List.range M) _ (fun _ => 0)]
      · exact sumL_zero _
      · intro e _; split
        · rename_i hae; split
          · rename_i hbce; exact False.elim (habc (by rw [Nat.mul_assoc, hbce, hae]))
          · rfl
        · rfl
  rw [hlhs, hrhs]

/-! ### 1. Concrete Möbius Function `mu` & `mu * ζ = δ` -/

def muAux : Nat → Nat → Int
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | f + 1, n + 2 =>
      - sumL (List.range (n + 2)) (fun d => if d > 0 ∧ (n + 2) % d = 0 then muAux f d else 0)

def mu (n : Nat) : Int := muAux (n + 1) n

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
            simp only [muAux]; congr 1
            apply sumL_congr; intro d hd
            have hdk : d < k + 2 := List.mem_range.mp hd
            split
            · exact ih d hdk g₁ g₂ (by omega) (by omega)
            · rfl

theorem mu_succ_succ (k : Nat) :
    mu (k + 2) = - sumL (List.range (k + 2)) (fun d => if d > 0 ∧ (k + 2) % d = 0 then mu d else 0) := by
  unfold mu; simp only [muAux]; congr 1
  apply sumL_congr; intro d hd
  have hdk : d < k + 2 := List.mem_range.mp hd
  split
  · exact muAux_eq_of_lt d (k + 2) (d + 1) (by omega) (by omega)
  · rfl

theorem dConvVal_divisor_form (f g : ArithFn) (n : Nat) (_hn : 0 < n) :
    dConvVal f g n =
    sumL (List.range (n + 1)) (fun d => if d > 0 ∧ n % d = 0 then f.val d * g.val (n / d) else 0) := by
  unfold dConvVal
  apply sumL_congr; intro d hd
  have hd_le : d ≤ n := by have := List.mem_range.mp hd; omega
  by_cases hcond : d > 0 ∧ n % d = 0
  · rcases hcond with ⟨hdpos, hmod⟩
    have hq_lt : n / d < n + 1 := by have := Nat.div_le_self n d; omega
    have hrew :
        sumL (List.range (n + 1)) (fun b => if d * b = n then f.val d * g.val b else 0) =
        sumL (List.range (n + 1)) (fun b => if b = n / d then f.val d * g.val b else 0) := by
      apply sumL_congr; intro b _
      by_cases hb : b = n / d
      · subst hb
        have hmul : d * (n / d) = n := by
          have := Nat.div_add_mod n d; rw [hmod, Nat.add_zero] at this; exact this
        simp [hmul]
      · have hne : d * b ≠ n := by
          intro heq
          have : b = n / d := by rw [← heq, Nat.mul_div_cancel_left b hdpos]
          exact hb this
        simp [hb, hne]
    rw [hrew, sumL_range_ite_eq (n + 1) (n / d) hq_lt]
    simp [hdpos, hmod]
  · simp only [hcond, ite_false]
    rw [sumL_congr (List.range (n + 1)) _ (fun _ => 0)]
    · exact sumL_zero _
    · intro b _; split
      · rename_i hdb
        by_cases hd0 : d = 0
        · subst hd0; simp [f.zero_eq]
        · have hmod0 : n % d = 0 := by rw [← hdb, Nat.mul_mod_right]
          exact False.elim (hcond ⟨by omega, hmod0⟩)
      · rfl

theorem dConvVal_zeta (f : ArithFn) (n : Nat) (hn : 0 < n) :
    dConvVal f ArithFn.zeta n =
    sumL (List.range (n + 1)) (fun d => if d > 0 ∧ n % d = 0 then f.val d else 0) := by
  rw [dConvVal_divisor_form f ArithFn.zeta n hn]
  apply sumL_congr; intro d _
  by_cases hcond : d > 0 ∧ n % d = 0
  · rcases hcond with ⟨hdpos, hmod⟩
    have hq_pos : 0 < n / d := by
      have hmul := Nat.div_add_mod n d; rw [hmod, Nat.add_zero] at hmul
      cases hq : n / d with
      | zero => rw [hq, Nat.mul_zero] at hmul; omega
      | succ _ => omega
    have hqne0 : n / d ≠ 0 := by omega
    simp [hdpos, hmod, ArithFn.zeta, hqne0]
  · simp [hcond]

def ArithFn.mu : ArithFn := ⟨ParityTools.Ramanujan.mu, rfl⟩

theorem mu_mul_zeta : ArithFn.mul ArithFn.mu ArithFn.zeta = ArithFn.one := by
  apply ArithFn.ext; intro n
  cases n with
  | zero => simp [ArithFn.mul, dConvVal_zero, ArithFn.one]
  | succ m =>
    cases m with
    | zero =>
      change dConvVal ArithFn.mu ArithFn.zeta 1 = 1
      rw [dConvVal_zeta ArithFn.mu 1 (by omega)]
      simp [List.range_succ, sumL_cons, sumL_nil, ArithFn.mu, mu, muAux]
    | succ k =>
      change dConvVal ArithFn.mu ArithFn.zeta (k + 2) = 0
      rw [dConvVal_zeta ArithFn.mu (k + 2) (by omega)]
      rw [List.range_succ, sumL_append, sumL_cons, sumL_nil]
      have hself : (k + 2 > 0 ∧ (k + 2) % (k + 2) = 0) := ⟨by omega, Nat.mod_self _⟩
      simp only [hself, and_self, ↓reduceIte, ArithFn.mu]
      rw [mu_succ_succ k]
      omega

/-! ### 2. Exact Integer Ramanujan Sums `c_q(n)` & Divisor Orthogonality -/

/-- Arithmetic function `g_n(d) = if d > 0 ∧ n % d = 0 then (d : Int) else 0`. -/
def divIdFn (n : Nat) : ArithFn :=
  ⟨fun d => if d > 0 ∧ n % d = 0 then (d : Int) else 0, by simp⟩

/-- **Exact Integer Ramanujan Sum `c_q(n)`** via Kluyver-Möbius convolution `g_n * μ`. -/
def ramanujanFn (n : Nat) : ArithFn :=
  ArithFn.mul (divIdFn n) ArithFn.mu

def ramanujanSum (q n : Nat) : Int :=
  (ramanujanFn n).val q

/-- Explicit Kluyver-Möbius divisor formula for `c_q(n)` (`q ≥ 1`):
    `c_q(n) = ∑_{1 ≤ d ≤ q, d ∣ q ∧ d ∣ n} d * μ(q / d)`. -/
theorem ramanujanSum_kluyver_eq (q n : Nat) (hq : 0 < q) :
    ramanujanSum q n =
    sumL (List.range (q + 1)) (fun d =>
      if d > 0 ∧ q % d = 0 ∧ n % d = 0 then (d : Int) * mu (q / d) else 0) := by
  unfold ramanujanSum ramanujanFn
  change dConvVal (divIdFn n) ArithFn.mu q = _
  rw [dConvVal_divisor_form (divIdFn n) ArithFn.mu q hq]
  apply sumL_congr; intro d _
  by_cases h1 : d > 0 ∧ q % d = 0
  · by_cases h2 : n % d = 0
    · simp [h1.1, h1.2, h2, divIdFn, ArithFn.mu]
    · simp [h1.1, h1.2, h2, divIdFn]
  · have hnot : ¬(d > 0 ∧ q % d = 0 ∧ n % d = 0) := fun h => h1 ⟨h.1, h.2.1⟩
    simp [h1, hnot]

/-- **Unconditional Ramanujan Divisor-Sum Orthogonality Theorem**:
    For EVERY `q ≥ 1` and EVERY `n : Nat`:
      `∑_{d ∣ q} c_d(n) = if q ∣ n then (q : Int) else 0`. -/
theorem ramanujanSum_divisor_sum_eq (q n : Nat) (hq : 0 < q) :
    sumL (List.range (q + 1)) (fun d => if d > 0 ∧ q % d = 0 then ramanujanSum d n else 0) =
    if n % q = 0 then (q : Int) else 0 := by
  have hconv : ArithFn.mul (ramanujanFn n) ArithFn.zeta = divIdFn n := by
    unfold ramanujanFn
    rw [ArithFn.mul_assoc, mu_mul_zeta, ArithFn.mul_one]
  have heval := congrArg (fun f => f.val q) hconv
  change dConvVal (ramanujanFn n) ArithFn.zeta q = (divIdFn n).val q at heval
  rw [dConvVal_zeta (ramanujanFn n) q hq] at heval
  simp only [divIdFn, hq, true_and] at heval
  exact heval

/-- Euler's totient `φ(q) := c_q(0) = ∑_{d ∣ q} d * μ(q / d)`. -/
def totient (q : Nat) : Int := ramanujanSum q 0

/-- **Gauss's Totient Divisor-Sum Theorem** (1-line corollary at `n = 0`):
    For EVERY `q ≥ 1`, `∑_{d ∣ q} φ(d) = q`. -/
theorem gauss_totient_divisor_sum (q : Nat) (hq : 0 < q) :
    sumL (List.range (q + 1)) (fun d => if d > 0 ∧ q % d = 0 then totient d else 0) = (q : Int) := by
  have h := ramanujanSum_divisor_sum_eq q 0 hq
  simp at h
  exact h

/-- **Periodicity of Ramanujan Sums**: `c_q(n % q) = c_q(n)` for all `q ≥ 1`. -/
theorem ramanujanSum_periodicity (q n : Nat) (hq : 0 < q) :
    ramanujanSum q (n % q) = ramanujanSum q n := by
  rw [ramanujanSum_kluyver_eq q (n % q) hq, ramanujanSum_kluyver_eq q n hq]
  apply sumL_congr; intro d _
  by_cases h1 : d > 0 ∧ q % d = 0
  · have hdiv_iff : (n % q) % d = 0 ↔ n % d = 0 := by
      have hqmul : d * (q / d) = q := by
        have := Nat.div_add_mod q d; rw [h1.2, Nat.add_zero] at this; exact this
      have hndiv : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
      have hq_k : q * (n / q) = d * ((q / d) * (n / q)) := by
        rw [← Nat.mul_assoc, hqmul]
      have hmod_eq : n % d = (n % q) % d := by
        calc n % d = (q * (n / q) + n % q) % d := by rw [← hndiv]
          _ = (d * ((q / d) * (n / q)) + n % q) % d := by rw [hq_k]
          _ = (n % q) % d := Nat.mul_add_mod d ((q / d) * (n / q)) (n % q)
      rw [hmod_eq]
    by_cases h2 : n % d = 0
    · have h2' : (n % q) % d = 0 := hdiv_iff.mpr h2
      simp [h1.1, h1.2, h2, h2']
    · have h2' : (n % q) % d ≠ 0 := fun h => h2 (hdiv_iff.mp h)
      simp [h1.1, h1.2, h2, h2']
  · have hnot1 : ¬(d > 0 ∧ q % d = 0 ∧ (n % q) % d = 0) := fun h => h1 ⟨h.1, h.2.1⟩
    have hnot2 : ¬(d > 0 ∧ q % d = 0 ∧ n % d = 0) := fun h => h1 ⟨h.1, h.2.1⟩
    simp [hnot1, hnot2]

/-- **Coprime Evaluation**: if `∀ d, d > 0 → q % d = 0 → n % d = 0 → d = 1` (i.e. `gcd(q, n) = 1`),
    then `c_q(n) = μ(q)`. -/
theorem ramanujanSum_coprime (q n : Nat) (hq : 0 < q)
    (hcop : ∀ d, d > 0 → q % d = 0 → n % d = 0 → d = 1) :
    ramanujanSum q n = mu q := by
  rw [ramanujanSum_kluyver_eq q n hq]
  have h1lt : 1 < q + 1 := by omega
  have hrew :
      sumL (List.range (q + 1)) (fun d =>
        if d > 0 ∧ q % d = 0 ∧ n % d = 0 then (d : Int) * mu (q / d) else 0) =
      sumL (List.range (q + 1)) (fun d => if d = 1 then mu q else 0) := by
    apply sumL_congr; intro d _
    by_cases hd1 : d = 1
    · subst hd1; simp [Nat.mod_one]
    · have hnot : ¬(d > 0 ∧ q % d = 0 ∧ n % d = 0) :=
        fun h => hd1 (hcop d h.1 h.2.1 h.2.2)
      simp [hd1, hnot]
  rw [hrew, sumL_range_ite_eq (q + 1) 1 h1lt (fun _ => mu q)]

/-! ### 3. Prime Evaluation & Exact Goldbach Singular-Series Local Factors -/

/-- Elementary primality predicate (no Mathlib needed). -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 1 < d → d < p → p % d ≠ 0

theorem mu_prime (p : Nat) (hp : IsPrimeNat p) : mu p = -1 := by
  rcases hp with ⟨hp2, hnodiv⟩
  cases p with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k =>
      rw [mu_succ_succ k]
      have h1lt : 1 < k + 2 := by omega
      have hrew :
          sumL (List.range (k + 2)) (fun d => if d > 0 ∧ (k + 2) % d = 0 then mu d else 0) =
          sumL (List.range (k + 2)) (fun d => if d = 1 then mu 1 else 0) := by
        apply sumL_congr; intro d hd
        have hdk : d < k + 2 := List.mem_range.mp hd
        by_cases hd1 : d = 1
        · subst hd1; simp [Nat.mod_one]
        · by_cases hd0 : d = 0
          · subst hd0; simp
          · have hgt1 : 1 < d := by omega
            have hne := hnodiv d hgt1 hdk
            simp [hd1, hne]
      rw [hrew, sumL_range_ite_eq (k + 2) 1 h1lt (fun _ => mu 1)]
      decide

/-- **Exact Prime Ramanujan Sum Formula**:
    For every prime `p` and every `n : Nat`:
      `c_p(n) = if n % p = 0 then (p : Int) - 1 else -1`. -/
theorem ramanujanSum_prime (p n : Nat) (hp : IsPrimeNat p) :
    ramanujanSum p n = if n % p = 0 then (p : Int) - 1 else -1 := by
  rcases hp with ⟨hp2, hnodiv⟩
  rw [ramanujanSum_kluyver_eq p n (by omega)]
  by_cases hdiv : n % p = 0
  · simp only [hdiv, ite_true]
    -- Only d = 1 and d = p survive
    rw [List.range_succ, sumL_append, sumL_cons, sumL_nil]
    have hself : p > 0 ∧ p % p = 0 ∧ n % p = 0 := ⟨by omega, Nat.mod_self p, hdiv⟩
    simp only [hself, and_self, ↓reduceIte, Nat.div_self (by omega : 0 < p)]
    have h1lt : 1 < p := by omega
    have hrew :
        sumL (List.range p) (fun d =>
          if d > 0 ∧ p % d = 0 ∧ n % d = 0 then (d : Int) * mu (p / d) else 0) =
        sumL (List.range p) (fun d => if d = 1 then mu p else 0) := by
      apply sumL_congr; intro d hd
      have hdp : d < p := List.mem_range.mp hd
      by_cases hd1 : d = 1
      · subst hd1; simp [Nat.mod_one]
      · by_cases hd0 : d = 0
        · subst hd0; simp
        · have hne := hnodiv d (by omega) hdp
          simp [hd1, hne]
    rw [hrew, sumL_range_ite_eq p 1 h1lt (fun _ => mu p), mu_prime p ⟨hp2, hnodiv⟩]
    have hmu1 : mu 1 = 1 := by decide
    rw [hmu1]
    omega
  · simp only [hdiv, ite_false]
    -- Only d = 1 survives since p ∤ n
    have hcop : ∀ d, d > 0 → p % d = 0 → n % d = 0 → d = 1 := by
      intro d hd0 hpd hnd
      have hdle : d ≤ p := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hpd)
      by_cases hdp : d = p
      · subst hdp; exact False.elim (hdiv hnd)
      · by_cases hd1 : d = 1
        · exact hd1
        · exact False.elim (hnodiv d (by omega) (by omega) hpd)
    rw [← ramanujanSum_kluyver_eq p n (by omega), ramanujanSum_coprime p n (by omega) hcop]
    exact mu_prime p ⟨hp2, hnodiv⟩

/-- **Exact Cleared-Denominator Goldbach Singular-Series Local Factor**:
    For any prime `p` and any `N : Nat`, the cleared-denominator local factor
    `L_p(N) := (p - 1)² + c_p(N)` (which is `(p - 1)² * (1 + c_p(N) / φ(p)²)`) equals:
    - `p * (p - 1)` when `p ∣ N`,
    - `p * (p - 2)` when `¬(p ∣ N)`. -/
theorem goldbach_local_factor_exact (p N : Nat) (hp : IsPrimeNat p) :
    ((p : Int) - 1) * ((p : Int) - 1) + ramanujanSum p N =
    if N % p = 0 then (p : Int) * ((p : Int) - 1) else (p : Int) * ((p : Int) - 2) := by
  rw [ramanujanSum_prime p N hp]
  split <;> grind

/-- **Unconditional Positivity of Odd-Prime Goldbach Local Factors**:
    For EVERY odd prime `p ≥ 3` and EVERY `N : Nat`, `0 < (p - 1)² + c_p(N)`. -/
theorem goldbach_odd_prime_factor_pos (p N : Nat) (hp : IsPrimeNat p) (hodd : 3 ≤ p) :
    0 < ((p : Int) - 1) * ((p : Int) - 1) + ramanujanSum p N := by
  rw [goldbach_local_factor_exact p N hp]
  split
  · have h1 : (0 : Int) < (p : Int) := by omega
    have h2 : (0 : Int) < (p : Int) - 1 := by omega
    exact Int.mul_pos h1 h2
  · have h1 : (0 : Int) < (p : Int) := by omega
    have h2 : (0 : Int) < (p : Int) - 2 := by omega
    exact Int.mul_pos h1 h2

/-! ### 4. Concrete Kernel-Verified Ramanujan & Totient Table (standard axioms) -/

theorem ramanujan_table_demo :
    totient 1 = 1 ∧ totient 2 = 1 ∧ totient 6 = 2 ∧ totient 12 = 4 ∧
    ramanujanSum 2 0 = 1 ∧ ramanujanSum 2 1 = -1 ∧
    ramanujanSum 3 0 = 2 ∧ ramanujanSum 3 1 = -1 ∧ ramanujanSum 3 2 = -1 ∧
    ramanujanSum 6 0 = 2 ∧ ramanujanSum 6 1 = 1 ∧ ramanujanSum 6 2 = -1 ∧ ramanujanSum 6 3 = -2 ∧
    sumL (List.range 6) (fun n => ramanujanSum 6 n) = 0 := by
  decide

end ParityTools.Ramanujan

#print axioms ParityTools.Ramanujan.ramanujanSum_kluyver_eq
#print axioms ParityTools.Ramanujan.ramanujanSum_divisor_sum_eq
#print axioms ParityTools.Ramanujan.gauss_totient_divisor_sum
#print axioms ParityTools.Ramanujan.ramanujanSum_periodicity
#print axioms ParityTools.Ramanujan.ramanujanSum_coprime
#print axioms ParityTools.Ramanujan.ramanujanSum_prime
#print axioms ParityTools.Ramanujan.goldbach_local_factor_exact
#print axioms ParityTools.Ramanujan.goldbach_odd_prime_factor_pos
#print axioms ParityTools.Ramanujan.ramanujan_table_demo
