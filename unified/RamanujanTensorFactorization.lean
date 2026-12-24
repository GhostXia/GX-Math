/-
  unified/RamanujanTensorFactorization.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  **ATG-Level Card 5B for `GX-Math/unified/` —
  Exact CRT Multiplicativity & Tensor Factorization of Ramanujan Additive Energy**:

  Completes the `L-erdos-p1095` (`Q = ∏ p²`) structural gap in 100% pure `Int` (zero complex
  exponentials, zero Mathlib):
  1. **Coprime Divisor Bijection (`sumL_divisors_mul_coprime`)**:
     For `Nat.Coprime a b` (`0 < a, 0 < b`), summing any function over divisors `d ∣ a * b`
     equals the double sum over `d₁ ∣ a` and `d₂ ∣ b` evaluated at `d₁ * d₂`.
  2. **Möbius Multiplicativity (`mu_mul_coprime`)**:
     For `Nat.Coprime a b`, `mu (a * b) = mu a * mu b`.
  3. **CRT Multiplicativity of Ramanujan Sums (`ramanujanDiff_mul_coprime`)**:
     For `Nat.Coprime q₁ q₂` (`0 < q₁, 0 < q₂`) and ALL `x, y : Nat`:
       `c_{q₁ * q₂}(x - y) = c_{q₁}(x - y) * c_{q₂}(x - y)`.
  4. **CRT Tensor Factorization of Ramanujan Additive Energy (`ramanujanEnergy_tensor_factorization`)**:
     For ANY coprime moduli `q₁, q₂`, ANY domains `dom₁, dom₂`, ANY weights `w₁, w₂`, and
     ANY CRT encoding `crt : Nat → Nat → Nat` (`crt a b % q₁ = a % q₁ ∧ crt a b % q₂ = b % q₂`):
       `E_{q₁ * q₂}(w₁ ⊗ w₂) = E_{q₁}(w₁) * E_{q₂}(w₂)`.
  5. **Tensor Non-Negativity (`ramanujanEnergy_tensor_nonneg`) & Zero-Axiom Kernel Witness
     (`ramanujan_tensor_crt_demo`)**:
     Kernel-verifies `c₁₅(x - y) = c₃(x - y) * c₅(x - y)` and `E₁₅(w₁ ⊗ w₂) = E₃(w₁) * E₅(w₂)`
     with 0 axioms (`decide`).
-/

namespace GXMath.Unified.TensorCRT

/-! ### 0. Self-Contained List Sum & Fuel-Reducible Möbius Function -/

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

def muAux : Nat → Nat → Int
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | f + 1, n + 2 =>
      - sumL (List.range (n + 2)) (fun d => if d > 0 ∧ (n + 2) % d = 0 then muAux f d else 0)

def mu (n : Nat) : Int := muAux (n + 1) n

private theorem muAux_eq_of_lt : ∀ (n f₁ f₂ : Nat), n < f₁ → n < f₂ → muAux f₁ n = muAux f₂ n := by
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

/-- Fundamental Möbius divisor sum: `∑_{d ∣ n} μ(d) = if n = 1 then 1 else 0` (for `n > 0`). -/
theorem sumL_divisors_mu (n : Nat) (hn : 0 < n) :
    sumL (List.range (n + 1)) (fun d => if d > 0 ∧ n % d = 0 then mu d else 0) =
    if n = 1 then 1 else 0 := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => decide
    | succ k =>
      rw [List.range_succ, sumL_append, sumL_cons, sumL_nil]
      have hself : k + 2 > 0 ∧ (k + 2) % (k + 2) = 0 := ⟨by omega, Nat.mod_self _⟩
      simp only [hself, and_self, ↓reduceIte]
      rw [mu_succ_succ k]
      have hne : k + 2 ≠ 1 := by omega
      simp only [hne, ite_false]
      have hsame : sumL (List.range (k + 2)) (fun d => if d > 0 ∧ (k + 1 + 1) % d = 0 then mu d else 0) =
          sumL (List.range (k + 2)) (fun d => if d > 0 ∧ (k + 2) % d = 0 then mu d else 0) := rfl
      rw [hsame]; omega

/-! ### 1. Coprime Divisor Bijection & Möbius Multiplicativity -/

private theorem coprime_dvd_factor {a b d : Nat} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (hd : d ∣ a * b) :
    Nat.gcd d a * Nat.gcd d b = d := by
  have h1 : Nat.gcd d a ∣ d := Nat.gcd_dvd_left d a
  have h2 : Nat.gcd d b ∣ d := Nat.gcd_dvd_left d b
  have hcop_g : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
    hcop.coprime_dvd_left (Nat.gcd_dvd_right d a) |>.coprime_dvd_right (Nat.gcd_dvd_right d b)
  have hmul_dvd : Nat.gcd d a * Nat.gcd d b ∣ d := hcop_g.mul_dvd_of_dvd_of_dvd h1 h2
  have hd_dvd : d ∣ Nat.gcd d a * Nat.gcd d b := by
    have hd_pos : 0 < d := by
      cases d with
      | zero =>
        rcases hd with ⟨u, hu⟩
        have hab : 0 < a * b := Nat.mul_pos ha hb
        simp at hu; omega
      | succ _ => omega
    have hq_pos : 0 < Nat.gcd d a := Nat.gcd_pos_of_pos_left a hd_pos
    have hq_eq : d = Nat.gcd d a * (d / Nat.gcd d a) := (Nat.mul_div_cancel' h1).symm
    have ha_eq : a = Nat.gcd d a * (a / Nat.gcd d a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)).symm
    have hcop_q : Nat.Coprime (d / Nat.gcd d a) (a / Nat.gcd d a) :=
      Nat.coprime_div_gcd_div_gcd hq_pos
    have hq_dvd_ab : d / Nat.gcd d a ∣ (a / Nat.gcd d a) * b := by
      rcases hd with ⟨u, hu⟩
      have hL : a * b = Nat.gcd d a * ((a / Nat.gcd d a) * b) := by
        conv => lhs; rw [ha_eq]
        rw [Nat.mul_assoc]
      have hR : d * u = Nat.gcd d a * ((d / Nat.gcd d a) * u) := by
        conv => lhs; rw [hq_eq]
        rw [Nat.mul_assoc]
      rw [hL, hR] at hu
      exact ⟨u, Nat.eq_of_mul_eq_mul_left hq_pos hu⟩
    have hq_dvd_b : d / Nat.gcd d a ∣ b := hcop_q.dvd_of_dvd_mul_left hq_dvd_ab
    have hq_dvd_d : d / Nat.gcd d a ∣ d := ⟨Nat.gcd d a, by rw [Nat.mul_comm, ← hq_eq]⟩
    have hq_dvd_gb : d / Nat.gcd d a ∣ Nat.gcd d b := Nat.dvd_gcd hq_dvd_d hq_dvd_b
    conv => lhs; rw [hq_eq]
    exact Nat.mul_dvd_mul_left (Nat.gcd d a) hq_dvd_gb
  exact Nat.dvd_antisymm hmul_dvd hd_dvd

/-- **Theorem 1 — Coprime Divisor Sum Factorization**:
    For coprime `a, b > 0` and any function `f : Nat → Int`:
      `∑_{d ∣ a * b} f(d) = ∑_{d₁ ∣ a} ∑_{d₂ ∣ b} f(d₁ * d₂)`. -/
theorem sumL_divisors_mul_coprime (a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (f : Nat → Int) :
    sumL (List.range (a * b + 1)) (fun d => if d > 0 ∧ (a * b) % d = 0 then f d else 0) =
    sumL (List.range (a + 1)) (fun d₁ =>
      sumL (List.range (b + 1)) (fun d₂ =>
        if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then f (d₁ * d₂) else 0)) := by
  have h1 :
      sumL (List.range (a + 1)) (fun d₁ =>
        sumL (List.range (b + 1)) (fun d₂ =>
          if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then f (d₁ * d₂) else 0)) =
      sumL (List.range (a + 1)) (fun d₁ =>
        sumL (List.range (b + 1)) (fun d₂ =>
          sumL (List.range (a * b + 1)) (fun d =>
            if d = d₁ * d₂ then
              (if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then f d else 0)
            else 0))) := by
    apply sumL_congr; intro d₁ hd₁
    apply sumL_congr; intro d₂ hd₂
    have h1lt : d₁ ≤ a := Nat.lt_succ_iff.mp (List.mem_range.mp hd₁)
    have h2lt : d₂ ≤ b := Nat.lt_succ_iff.mp (List.mem_range.mp hd₂)
    have hprod_lt : d₁ * d₂ < a * b + 1 := Nat.lt_succ_of_le (Nat.mul_le_mul h1lt h2lt)
    rw [sumL_range_ite_eq (a * b + 1) (d₁ * d₂) hprod_lt]
  rw [h1]
  -- Swap `d` to outermost
  have hswap :
      sumL (List.range (a + 1)) (fun d₁ =>
        sumL (List.range (b + 1)) (fun d₂ =>
          sumL (List.range (a * b + 1)) (fun d =>
            if d = d₁ * d₂ then
              (if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then f d else 0)
            else 0))) =
      sumL (List.range (a * b + 1)) (fun d =>
        sumL (List.range (a + 1)) (fun d₁ =>
          sumL (List.range (b + 1)) (fun d₂ =>
            if d = d₁ * d₂ then
              (if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then f d else 0)
            else 0))) := by
    have hs1 :
        sumL (List.range (a + 1)) (fun d₁ =>
          sumL (List.range (b + 1)) (fun d₂ =>
            sumL (List.range (a * b + 1)) (fun d =>
              if d = d₁ * d₂ then
                (if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then f d else 0)
              else 0))) =
        sumL (List.range (a + 1)) (fun d₁ =>
          sumL (List.range (a * b + 1)) (fun d =>
            sumL (List.range (b + 1)) (fun d₂ =>
              if d = d₁ * d₂ then
                (if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then f d else 0)
              else 0))) := by
      apply sumL_congr; intro d₁ _; exact sumL_comm (List.range (b + 1)) (List.range (a * b + 1)) _
    rw [hs1, sumL_comm]
  rw [hswap]
  apply sumL_congr; intro d _
  by_cases hcond : d > 0 ∧ (a * b) % d = 0
  · simp only [hcond, and_self, ↓reduceIte]
    have hd_dvd : d ∣ a * b := Nat.dvd_of_mod_eq_zero hcond.2
    let g₁ := Nat.gcd d a
    let g₂ := Nat.gcd d b
    have hfac : g₁ * g₂ = d := coprime_dvd_factor ha hb hcop hd_dvd
    have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left a hcond.1
    have hg₂_pos : 0 < g₂ := Nat.gcd_pos_of_pos_left b hcond.1
    have hg₁_le : g₁ < a + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd ha (Nat.gcd_dvd_right d a))
    have hg₂_le : g₂ < b + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd hb (Nat.gcd_dvd_right d b))
    have hg₁_mod : a % g₁ = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right d a)
    have hg₂_mod : b % g₂ = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right d b)
    have huniq :
        ∀ d₁ d₂, d = d₁ * d₂ → d₁ ∣ a → d₂ ∣ b → d₁ = g₁ ∧ d₂ = g₂ := by
      intro d₁ d₂ hmul hd₁a hd₂b
      have hcop12 : Nat.Coprime d₁ d₂ := hcop.coprime_dvd_left hd₁a |>.coprime_dvd_right hd₂b
      have hcop_d₂_a : Nat.Coprime d₂ a := hcop.symm.coprime_dvd_left hd₂b
      have hg1_eq : Nat.gcd (d₁ * d₂) a = d₁ := by
        have h1 : d₁ ∣ Nat.gcd (d₁ * d₂) a := Nat.dvd_gcd (Nat.dvd_mul_right d₁ d₂) hd₁a
        have h2 : Nat.gcd (d₁ * d₂) a ∣ d₁ := by
          have hdvd_prod : Nat.gcd (d₁ * d₂) a ∣ d₁ * d₂ := Nat.gcd_dvd_left _ _
          have hcop_g_d2 : Nat.Coprime (Nat.gcd (d₁ * d₂) a) d₂ :=
            hcop_d₂_a.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
          exact hcop_g_d2.dvd_of_dvd_mul_right hdvd_prod
        exact Nat.dvd_antisymm h2 h1
      have h1eq : d₁ = g₁ := by dsimp [g₁]; rw [hmul, hg1_eq]
      have h2eq : d₂ = g₂ := by
        have : g₁ * d₂ = g₁ * g₂ := by
          calc g₁ * d₂ = d₁ * d₂ := by rw [h1eq]
            _ = d := hmul.symm
            _ = g₁ * g₂ := hfac.symm
        exact Nat.eq_of_mul_eq_mul_left hg₁_pos this
      exact ⟨h1eq, h2eq⟩
    have hrew :
        sumL (List.range (a + 1)) (fun d₁ =>
          sumL (List.range (b + 1)) (fun d₂ =>
            if d = d₁ * d₂ then
              (if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then f d else 0)
            else 0)) =
        sumL (List.range (a + 1)) (fun d₁ =>
          if d₁ = g₁ then
            sumL (List.range (b + 1)) (fun d₂ => if d₂ = g₂ then f d else 0)
          else 0) := by
      apply sumL_congr; intro d₁ _
      by_cases h1eq : d₁ = g₁
      · subst h1eq; simp only [ite_true]
        apply sumL_congr; intro d₂ _
        by_cases h2eq : d₂ = g₂
        · subst h2eq; simp [hfac.symm, hg₁_pos, hg₂_pos, hg₁_mod, hg₂_mod]
        · simp only [h2eq, ite_false]
          by_cases hmul : d = g₁ * d₂
          · have : g₁ * d₂ = g₁ * g₂ := by rw [← hmul, hfac]
            exact False.elim (h2eq (Nat.eq_of_mul_eq_mul_left hg₁_pos this))
          · simp [hmul]
      · simp only [h1eq, ite_false]
        rw [sumL_congr (List.range (b + 1)) _ (fun _ => 0)]
        · exact sumL_zero _
        · intro d₂ _
          by_cases hmul : d = d₁ * d₂
          · by_cases hd12 : (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0)
            · have ⟨heq1, _⟩ := huniq d₁ d₂ hmul (Nat.dvd_of_mod_eq_zero hd12.1.2)
                                                  (Nat.dvd_of_mod_eq_zero hd12.2.2)
              exact False.elim (h1eq heq1)
            · simp [hmul, hd12]
          · simp [hmul]
    rw [hrew, sumL_range_ite_eq (a + 1) g₁ hg₁_le, sumL_range_ite_eq (b + 1) g₂ hg₂_le]
  · simp only [hcond, ite_false]
    rw [sumL_congr (List.range (a + 1)) _ (fun _ => 0)]
    · exact (sumL_zero _).symm
    · intro d₁ _
      rw [sumL_congr (List.range (b + 1)) _ (fun _ => 0)]
      · exact sumL_zero _
      · intro d₂ _
        by_cases hmul : d = d₁ * d₂
        · by_cases hd12 : (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0)
          · have hd_pos : 0 < d := by rw [hmul]; exact Nat.mul_pos hd12.1.1 hd12.2.1
            have hd_dvd : d ∣ a * b := by
              rw [hmul]
              exact Nat.mul_dvd_mul (Nat.dvd_of_mod_eq_zero hd12.1.2) (Nat.dvd_of_mod_eq_zero hd12.2.2)
            exact False.elim (hcond ⟨hd_pos, Nat.mod_eq_zero_of_dvd hd_dvd⟩)
          · simp [hmul, hd12]
        · simp [hmul]

/-- **Theorem 2 — Multiplicativity of the Möbius Function (`mu_mul_coprime`)**:
    For coprime `a, b : Nat`, `mu (a * b) = mu a * mu b`. -/
theorem mu_mul_coprime : ∀ (n : Nat), ∀ (a b : Nat), a * b = n → Nat.Coprime a b →
    mu (a * b) = mu a * mu b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hab hcop
    by_cases ha0 : a = 0
    · subst ha0; simp [mu, muAux]
    by_cases hb0 : b = 0
    · subst hb0; simp [mu, muAux]
    by_cases ha1 : a = 1
    · subst ha1; have hmu1 : mu 1 = 1 := by decide
      rw [Nat.one_mul, hmu1, Int.one_mul]
    by_cases hb1 : b = 1
    · subst hb1; have hmu1 : mu 1 = 1 := by decide
      rw [Nat.mul_one, hmu1, Int.mul_one]
    have ha_pos : 0 < a := by omega
    have hb_pos : 0 < b := by omega
    have hab_gt1 : 1 < a * b := by
      have h1 : 2 ≤ a := by omega
      have h2 : 2 ≤ b := by omega
      have : 4 ≤ a * b := Nat.mul_le_mul h1 h2
      omega
    have hsum_ab := sumL_divisors_mu (a * b) (Nat.mul_pos ha_pos hb_pos)
    have hab_ne1 : a * b ≠ 1 := by omega
    simp only [hab_ne1, ite_false] at hsum_ab
    rw [sumL_divisors_mul_coprime a b ha_pos hb_pos hcop mu] at hsum_ab
    have hsum_a := sumL_divisors_mu a ha_pos
    have hsum_b := sumL_divisors_mu b hb_pos
    simp only [ha1, hb1, ite_false] at hsum_a hsum_b
    have hprod_zero :
        sumL (List.range (a + 1)) (fun d₁ =>
          sumL (List.range (b + 1)) (fun d₂ =>
            if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then mu d₁ * mu d₂ else 0)) = 0 := by
      have hfac :
          sumL (List.range (a + 1)) (fun d₁ =>
            sumL (List.range (b + 1)) (fun d₂ =>
              if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then mu d₁ * mu d₂ else 0)) =
          sumL (List.range (a + 1)) (fun d₁ => if d₁ > 0 ∧ a % d₁ = 0 then mu d₁ else 0) *
          sumL (List.range (b + 1)) (fun d₂ => if d₂ > 0 ∧ b % d₂ = 0 then mu d₂ else 0) := by
        rw [← sumL_mul_right]
        apply sumL_congr; intro d₁ _
        rw [← sumL_mul_left]
        apply sumL_congr; intro d₂ _
        by_cases h1 : d₁ > 0 ∧ a % d₁ = 0 <;> by_cases h2 : d₂ > 0 ∧ b % d₂ = 0 <;> simp [h1, h2]
      rw [hfac, hsum_a, hsum_b]; omega
    -- Compare the two double sums: they agree everywhere except `(d₁, d₂) = (a, b)`!
    have hdiff :
        sumL (List.range (a + 1)) (fun d₁ =>
          sumL (List.range (b + 1)) (fun d₂ =>
            (if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then mu (d₁ * d₂) else 0) -
            (if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then mu d₁ * mu d₂ else 0))) =
        mu (a * b) - mu a * mu b := by
      have hrew :
          sumL (List.range (a + 1)) (fun d₁ =>
            sumL (List.range (b + 1)) (fun d₂ =>
              (if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then mu (d₁ * d₂) else 0) -
              (if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then mu d₁ * mu d₂ else 0))) =
          sumL (List.range (a + 1)) (fun d₁ =>
            if d₁ = a then
              sumL (List.range (b + 1)) (fun d₂ => if d₂ = b then mu (a * b) - mu a * mu b else 0)
            else 0) := by
        apply sumL_congr; intro d₁ hd₁
        have hd₁_le : d₁ ≤ a := Nat.lt_succ_iff.mp (List.mem_range.mp hd₁)
        by_cases h1eq : d₁ = a
        · rw [h1eq]; simp only [ite_true]
          apply sumL_congr; intro d₂ hd₂
          have hd₂_le : d₂ ≤ b := Nat.lt_succ_iff.mp (List.mem_range.mp hd₂)
          by_cases h2eq : d₂ = b
          · rw [h2eq]
            simp [ha_pos, hb_pos, Nat.mod_self]
          · simp only [h2eq, ite_false]
            by_cases hcond : (a > 0 ∧ a % a = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0)
            · simp only [hcond, and_self, ↓reduceIte]
              have hd₂_lt : d₂ < b := by omega
              have hlt : a * d₂ < n := by rw [← hab]; exact Nat.mul_lt_mul_of_pos_left hd₂_lt ha_pos
              have hcop' : Nat.Coprime a d₂ := hcop.coprime_dvd_right (Nat.dvd_of_mod_eq_zero hcond.2.2)
              have heq := ih (a * d₂) hlt a d₂ rfl hcop'
              omega
            · simp only [hcond, ite_false]; omega
        · simp only [h1eq, ite_false]
          rw [sumL_congr (List.range (b + 1)) _ (fun _ => 0)]
          · exact sumL_zero _
          · intro d₂ hd₂
            have hd₂_le : d₂ ≤ b := Nat.lt_succ_iff.mp (List.mem_range.mp hd₂)
            by_cases hcond : (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0)
            · simp only [hcond, and_self, ↓reduceIte]
              have hd₁_lt : d₁ < a := by omega
              have hlt : d₁ * d₂ < n := by
                rw [← hab]
                have h1 : d₁ * d₂ < a * d₂ := Nat.mul_lt_mul_of_pos_right hd₁_lt hcond.2.1
                have h2 : a * d₂ ≤ a * b := Nat.mul_le_mul_left a hd₂_le
                omega
              have hcop' : Nat.Coprime d₁ d₂ :=
                hcop.coprime_dvd_left (Nat.dvd_of_mod_eq_zero hcond.1.2)
                    |>.coprime_dvd_right (Nat.dvd_of_mod_eq_zero hcond.2.2)
              have heq := ih (d₁ * d₂) hlt d₁ d₂ rfl hcop'
              omega
            · simp only [hcond, ite_false]; omega
      rw [hrew, sumL_range_ite_eq (a + 1) a (Nat.lt_succ_self a),
          sumL_range_ite_eq (b + 1) b (Nat.lt_succ_self b)]
    -- Also the LHS of `hdiff` equals `0 - 0 = 0`!
    have hdiff_zero :
        sumL (List.range (a + 1)) (fun d₁ =>
          sumL (List.range (b + 1)) (fun d₂ =>
            (if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then mu (d₁ * d₂) else 0) -
            (if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then mu d₁ * mu d₂ else 0))) = 0 := by
      have hsub :
          ∀ {α : Type} (l : List α) (f g : α → Int),
            sumL l (fun x => f x - g x) = sumL l f - sumL l g := by
        intro α l f g
        induction l with
        | nil => rfl
        | cons x xs ihs => simp only [sumL_cons, ihs]; omega
      have h1 :
          sumL (List.range (a + 1)) (fun d₁ =>
            sumL (List.range (b + 1)) (fun d₂ =>
              (if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then mu (d₁ * d₂) else 0) -
              (if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then mu d₁ * mu d₂ else 0))) =
          sumL (List.range (a + 1)) (fun d₁ =>
            sumL (List.range (b + 1)) (fun d₂ =>
              if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then mu (d₁ * d₂) else 0) -
            sumL (List.range (b + 1)) (fun d₂ =>
              if (d₁ > 0 ∧ a % d₁ = 0) ∧ (d₂ > 0 ∧ b % d₂ = 0) then mu d₁ * mu d₂ else 0)) := by
        apply sumL_congr; intro d₁ _; exact hsub _ _ _
      rw [h1, hsub, hsum_ab, hprod_zero]; omega
    omega

/-! ### 2. CRT Multiplicativity of Ramanujan Sums & Tensor Factorization of Energy -/

def ramanujanDiff (q x y : Nat) : Int :=
  sumL (List.range (q + 1)) (fun d =>
    if d > 0 ∧ q % d = 0 ∧ x % d = y % d then (d : Int) * mu (q / d) else 0)

def ramanujanEnergy (dom : List Nat) (w : Nat → Int) (q : Nat) : Int :=
  sumL dom (fun x => sumL dom (fun y => w x * w y * ramanujanDiff q x y))

/-- **Theorem 3 — CRT Multiplicativity of Ramanujan Sums**:
    For coprime `q₁, q₂ > 0` and ALL `x, y : Nat`:
      `c_{q₁ * q₂}(x - y) = c_{q₁}(x - y) * c_{q₂}(x - y)`. -/
theorem ramanujanDiff_mul_coprime (q₁ q₂ x y : Nat)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂) :
    ramanujanDiff (q₁ * q₂) x y = ramanujanDiff q₁ x y * ramanujanDiff q₂ x y := by
  unfold ramanujanDiff
  have hrew_lhs :
      sumL (List.range (q₁ * q₂ + 1)) (fun d =>
        if d > 0 ∧ (q₁ * q₂) % d = 0 ∧ x % d = y % d then (d : Int) * mu ((q₁ * q₂) / d) else 0) =
      sumL (List.range (q₁ * q₂ + 1)) (fun d =>
        if d > 0 ∧ (q₁ * q₂) % d = 0 then
          (if x % d = y % d then (d : Int) * mu ((q₁ * q₂) / d) else 0)
        else 0) := by
    apply sumL_congr; intro d _
    by_cases h1 : d > 0 ∧ (q₁ * q₂) % d = 0
    · by_cases hxy : x % d = y % d <;> simp [h1.1, h1.2, hxy]
    · have hnot : ¬(d > 0 ∧ (q₁ * q₂) % d = 0 ∧ x % d = y % d) := fun h => h1 ⟨h.1, h.2.1⟩
      simp [h1, hnot]
  rw [hrew_lhs, sumL_divisors_mul_coprime q₁ q₂ hq₁ hq₂ hcop]
  have hprod_rhs :
      sumL (List.range (q₁ + 1)) (fun d₁ =>
        if d₁ > 0 ∧ q₁ % d₁ = 0 ∧ x % d₁ = y % d₁ then (d₁ : Int) * mu (q₁ / d₁) else 0) *
      sumL (List.range (q₂ + 1)) (fun d₂ =>
        if d₂ > 0 ∧ q₂ % d₂ = 0 ∧ x % d₂ = y % d₂ then (d₂ : Int) * mu (q₂ / d₂) else 0) =
      sumL (List.range (q₁ + 1)) (fun d₁ =>
        sumL (List.range (q₂ + 1)) (fun d₂ =>
          if (d₁ > 0 ∧ q₁ % d₁ = 0) ∧ (d₂ > 0 ∧ q₂ % d₂ = 0) then
            (if x % d₁ = y % d₁ ∧ x % d₂ = y % d₂ then
              ((d₁ : Int) * mu (q₁ / d₁)) * ((d₂ : Int) * mu (q₂ / d₂))
            else 0)
          else 0)) := by
    rw [← sumL_mul_right]
    apply sumL_congr; intro d₁ _
    rw [← sumL_mul_left]
    apply sumL_congr; intro d₂ _
    by_cases h1 : d₁ > 0 ∧ q₁ % d₁ = 0
    · by_cases h2 : d₂ > 0 ∧ q₂ % d₂ = 0
      · by_cases hxy1 : x % d₁ = y % d₁ <;> by_cases hxy2 : x % d₂ = y % d₂ <;>
          simp [h1.1, h1.2, h2.1, h2.2, hxy1, hxy2]
      · have hnot2 : ¬(d₂ > 0 ∧ q₂ % d₂ = 0 ∧ x % d₂ = y % d₂) := fun h => h2 ⟨h.1, h.2.1⟩
        simp [h1, h2, hnot2]
    · have hnot1 : ¬(d₁ > 0 ∧ q₁ % d₁ = 0 ∧ x % d₁ = y % d₁) := fun h => h1 ⟨h.1, h.2.1⟩
      simp [h1, hnot1]
  rw [hprod_rhs]
  apply sumL_congr; intro d₁ _
  apply sumL_congr; intro d₂ _
  by_cases hcond : (d₁ > 0 ∧ q₁ % d₁ = 0) ∧ (d₂ > 0 ∧ q₂ % d₂ = 0)
  · simp only [hcond, and_self, ↓reduceIte]
    have hd₁ : d₁ ∣ q₁ := Nat.dvd_of_mod_eq_zero hcond.1.2
    have hd₂ : d₂ ∣ q₂ := Nat.dvd_of_mod_eq_zero hcond.2.2
    have hcop_d : Nat.Coprime d₁ d₂ := hcop.coprime_dvd_left hd₁ |>.coprime_dvd_right hd₂
    -- CRT congruence: `x % (d₁ * d₂) = y % (d₁ * d₂) ↔ x % d₁ = y % d₁ ∧ x % d₂ = y % d₂`
    have hcrt_iff : x % (d₁ * d₂) = y % (d₁ * d₂) ↔ x % d₁ = y % d₁ ∧ x % d₂ = y % d₂ := by
      constructor
      · intro heq
        have h1 : x % (d₁ * d₂) % d₁ = x % d₁ := Nat.mod_mod_of_dvd x (Nat.dvd_mul_right d₁ d₂)
        have h2 : y % (d₁ * d₂) % d₁ = y % d₁ := Nat.mod_mod_of_dvd y (Nat.dvd_mul_right d₁ d₂)
        have h3 : x % (d₁ * d₂) % d₂ = x % d₂ := Nat.mod_mod_of_dvd x (Nat.dvd_mul_left d₂ d₁)
        have h4 : y % (d₁ * d₂) % d₂ = y % d₂ := Nat.mod_mod_of_dvd y (Nat.dvd_mul_left d₂ d₁)
        exact ⟨by rw [← h1, ← h2, heq], by rw [← h3, ← h4, heq]⟩
      · intro ⟨h1, h2⟩
        have hmod_iff : ∀ m, x % m = y % m → m ∣ (if x ≤ y then y - x else x - y) := by
          intro m hm
          split
          · rename_i hle
            have hdivx := Nat.div_add_mod x m
            have hdivy := Nat.div_add_mod y m
            have hsub : y - x = m * (y / m - x / m) := by
              rw [Nat.mul_sub]; omega
            exact ⟨y / m - x / m, hsub⟩
          · rename_i hgt
            have hdivx := Nat.div_add_mod x m
            have hdivy := Nat.div_add_mod y m
            have hsub : x - y = m * (x / m - y / m) := by
              rw [Nat.mul_sub]; omega
            exact ⟨x / m - y / m, hsub⟩
        have hd12_diff : d₁ * d₂ ∣ (if x ≤ y then y - x else x - y) :=
          hcop_d.mul_dvd_of_dvd_of_dvd (hmod_iff d₁ h1) (hmod_iff d₂ h2)
        by_cases hle : x ≤ y
        · simp only [hle, ite_true] at hd12_diff
          rcases hd12_diff with ⟨k, hk⟩
          have hy : y = x + (d₁ * d₂) * k := by omega
          rw [hy, Nat.add_mul_mod_self_left]
        · simp only [hle, ite_false] at hd12_diff
          rcases hd12_diff with ⟨k, hk⟩
          have hx : x = y + (d₁ * d₂) * k := by omega
          rw [hx, Nat.add_mul_mod_self_left]
    -- Quotient factorization: `(q₁ * q₂) / (d₁ * d₂) = (q₁ / d₁) * (q₂ / d₂)`
    have hdiv_eq : (q₁ * q₂) / (d₁ * d₂) = (q₁ / d₁) * (q₂ / d₂) := by
      have hq1_eq : q₁ = d₁ * (q₁ / d₁) := (Nat.mul_div_cancel' hd₁).symm
      have hq2_eq : q₂ = d₂ * (q₂ / d₂) := (Nat.mul_div_cancel' hd₂).symm
      have hprod : q₁ * q₂ = (d₁ * d₂) * ((q₁ / d₁) * (q₂ / d₂)) := by
        conv => lhs; rw [hq1_eq, hq2_eq]
        grind
      rw [hprod, Nat.mul_div_cancel_left _ (Nat.mul_pos hcond.1.1 hcond.2.1)]
    have hcop_q : Nat.Coprime (q₁ / d₁) (q₂ / d₂) :=
      hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd₁) |>.coprime_dvd_right (Nat.div_dvd_of_dvd hd₂)
    by_cases hxy : x % d₁ = y % d₁ ∧ x % d₂ = y % d₂
    · have hxy12 : x % (d₁ * d₂) = y % (d₁ * d₂) := hcrt_iff.mpr hxy
      simp only [hxy, hxy12, and_self, ↓reduceIte]
      rw [hdiv_eq, mu_mul_coprime _ (q₁ / d₁) (q₂ / d₂) rfl hcop_q, Int.natCast_mul]
      grind
    · have hnot12 : ¬(x % (d₁ * d₂) = y % (d₁ * d₂)) := fun h => hxy (hcrt_iff.mp h)
      simp [hxy, hnot12]
  · simp [hcond]

/-- **Congruence invariance of `ramanujanDiff`**: `c_q(x - y)` depends ONLY on `x % q` and `y % q`. -/
theorem ramanujanDiff_mod_congr (q x y x' y' : Nat)
    (hx : x % q = x' % q) (hy : y % q = y' % q) :
    ramanujanDiff q x y = ramanujanDiff q x' y' := by
  unfold ramanujanDiff
  apply sumL_congr; intro d _
  by_cases h1 : d > 0 ∧ q % d = 0
  · have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero h1.2
    have hxd : x % d = x' % d := by
      rw [← Nat.mod_mod_of_dvd x hdq, ← Nat.mod_mod_of_dvd x' hdq, hx]
    have hyd : y % d = y' % d := by
      rw [← Nat.mod_mod_of_dvd y hdq, ← Nat.mod_mod_of_dvd y' hdq, hy]
    simp [h1.1, h1.2, hxd, hyd]
  · have hnot1 : ¬(d > 0 ∧ q % d = 0 ∧ x % d = y % d) := fun h => h1 ⟨h.1, h.2.1⟩
    have hnot2 : ¬(d > 0 ∧ q % d = 0 ∧ x' % d = y' % d) := fun h => h1 ⟨h.1, h.2.1⟩
    simp [hnot1, hnot2]

/-- **Theorem 4 — Exact CRT Tensor Factorization of Ramanujan Additive Energy**:
    For coprime `q₁, q₂ > 0`, any finite domains `dom₁, dom₂`, any weights `w₁, w₂`, and
    any CRT encoding `crt : Nat → Nat → Nat` (`crt a b % q₁ = a % q₁ ∧ crt a b % q₂ = b % q₂`):
      `∑_{a,a' ∈ dom₁} ∑_{b,b' ∈ dom₂} (w₁ a * w₂ b) * (w₁ a' * w₂ b') * c_{q₁*q₂}(crt a b - crt a' b')
       = ramanujanEnergy dom₁ w₁ q₁ * ramanujanEnergy dom₂ w₂ q₂`! -/
theorem ramanujanEnergy_tensor_factorization
    (q₁ q₂ : Nat) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂)
    (dom₁ dom₂ : List Nat) (w₁ w₂ : Nat → Int) (crt : Nat → Nat → Nat)
    (hcrt : ∀ a b, crt a b % q₁ = a % q₁ ∧ crt a b % q₂ = b % q₂) :
    sumL dom₁ (fun a => sumL dom₂ (fun b =>
      sumL dom₁ (fun a' => sumL dom₂ (fun b' =>
        (w₁ a * w₂ b) * (w₁ a' * w₂ b') * ramanujanDiff (q₁ * q₂) (crt a b) (crt a' b'))))) =
    ramanujanEnergy dom₁ w₁ q₁ * ramanujanEnergy dom₂ w₂ q₂ := by
  have h1 :
      sumL dom₁ (fun a => sumL dom₂ (fun b =>
        sumL dom₁ (fun a' => sumL dom₂ (fun b' =>
          (w₁ a * w₂ b) * (w₁ a' * w₂ b') * ramanujanDiff (q₁ * q₂) (crt a b) (crt a' b'))))) =
      sumL dom₁ (fun a => sumL dom₂ (fun b =>
        sumL dom₁ (fun a' => sumL dom₂ (fun b' =>
          (w₁ a * w₁ a' * ramanujanDiff q₁ a a') * (w₂ b * w₂ b' * ramanujanDiff q₂ b b'))))) := by
    apply sumL_congr; intro a _
    apply sumL_congr; intro b _
    apply sumL_congr; intro a' _
    apply sumL_congr; intro b' _
    rw [ramanujanDiff_mul_coprime q₁ q₂ (crt a b) (crt a' b') hq₁ hq₂ hcop,
        ramanujanDiff_mod_congr q₁ (crt a b) (crt a' b') a a' (hcrt a b).1 (hcrt a' b').1,
        ramanujanDiff_mod_congr q₂ (crt a b) (crt a' b') b b' (hcrt a b).2 (hcrt a' b').2]
    grind
  rw [h1]
  -- Swap `b` and `a'` so `dom₁` sums and `dom₂` sums separate cleanly!
  have hswap :
      sumL dom₁ (fun a => sumL dom₂ (fun b =>
        sumL dom₁ (fun a' => sumL dom₂ (fun b' =>
          (w₁ a * w₁ a' * ramanujanDiff q₁ a a') * (w₂ b * w₂ b' * ramanujanDiff q₂ b b'))))) =
      sumL dom₁ (fun a => sumL dom₁ (fun a' =>
        sumL dom₂ (fun b => sumL dom₂ (fun b' =>
          (w₁ a * w₁ a' * ramanujanDiff q₁ a a') * (w₂ b * w₂ b' * ramanujanDiff q₂ b b'))))) := by
    apply sumL_congr; intro a _
    exact sumL_comm dom₂ dom₁ _
  rw [hswap]
  unfold ramanujanEnergy
  rw [← sumL_mul_right]
  apply sumL_congr; intro a _
  rw [← sumL_mul_right]
  apply sumL_congr; intro a' _
  rw [← sumL_mul_left]
  apply sumL_congr; intro b _
  exact sumL_mul_left dom₂ _ _

/-- **Corollary — Tensor Non-Negativity**:
    If `0 ≤ E_{q₁}(w₁)` and `0 ≤ E_{q₂}(w₂)` (e.g., from Card 5's `primePow_ramanujan_energy_nonneg`),
    then `0 ≤ E_{q₁ * q₂}(w₁ ⊗ w₂)` unconditionally! -/
theorem ramanujanEnergy_tensor_nonneg
    (q₁ q₂ : Nat) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂)
    (dom₁ dom₂ : List Nat) (w₁ w₂ : Nat → Int) (crt : Nat → Nat → Nat)
    (hcrt : ∀ a b, crt a b % q₁ = a % q₁ ∧ crt a b % q₂ = b % q₂)
    (h1 : 0 ≤ ramanujanEnergy dom₁ w₁ q₁) (h2 : 0 ≤ ramanujanEnergy dom₂ w₂ q₂) :
    0 ≤ sumL dom₁ (fun a => sumL dom₂ (fun b =>
      sumL dom₁ (fun a' => sumL dom₂ (fun b' =>
        (w₁ a * w₂ b) * (w₁ a' * w₂ b') * ramanujanDiff (q₁ * q₂) (crt a b) (crt a' b'))))) := by
  rw [ramanujanEnergy_tensor_factorization q₁ q₂ hq₁ hq₂ hcop dom₁ dom₂ w₁ w₂ crt hcrt]
  exact Int.mul_nonneg h1 h2

/-- Reflected Goldbach Ramanujan energy `R_q(dom, w, N) = ∑_{x,y} w(x) w(y) c_q(x + y - N)`. -/
def reflectedEnergy (dom : List Nat) (w : Nat → Int) (q N : Nat) : Int :=
  sumL dom (fun x => sumL dom (fun y => w x * w y * ramanujanDiff q (x + y) N))

/-- **Theorem 5 — Exact CRT Tensor Factorization of Reflected Goldbach Ramanujan Energy**:
    For coprime `q₁, q₂ > 0`, any finite domains `dom₁, dom₂`, any weights `w₁, w₂`, target `N`,
    and any CRT encoding `crt` (`crt a b % q₁ = a % q₁ ∧ crt a b % q₂ = b % q₂`):
      `R_{q₁ * q₂}(w₁ ⊗ w₂, N) = R_{q₁}(w₁, N) * R_{q₂}(w₂, N)`! -/
theorem reflectedEnergy_tensor_factorization
    (q₁ q₂ N : Nat) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂)
    (dom₁ dom₂ : List Nat) (w₁ w₂ : Nat → Int) (crt : Nat → Nat → Nat)
    (hcrt : ∀ a b, crt a b % q₁ = a % q₁ ∧ crt a b % q₂ = b % q₂) :
    sumL dom₁ (fun a => sumL dom₂ (fun b =>
      sumL dom₁ (fun a' => sumL dom₂ (fun b' =>
        (w₁ a * w₂ b) * (w₁ a' * w₂ b') * ramanujanDiff (q₁ * q₂) (crt a b + crt a' b') N)))) =
    reflectedEnergy dom₁ w₁ q₁ N * reflectedEnergy dom₂ w₂ q₂ N := by
  have h1 :
      sumL dom₁ (fun a => sumL dom₂ (fun b =>
        sumL dom₁ (fun a' => sumL dom₂ (fun b' =>
          (w₁ a * w₂ b) * (w₁ a' * w₂ b') * ramanujanDiff (q₁ * q₂) (crt a b + crt a' b') N)))) =
      sumL dom₁ (fun a => sumL dom₂ (fun b =>
        sumL dom₁ (fun a' => sumL dom₂ (fun b' =>
          (w₁ a * w₁ a' * ramanujanDiff q₁ (a + a') N) * (w₂ b * w₂ b' * ramanujanDiff q₂ (b + b') N))))) := by
    apply sumL_congr; intro a _
    apply sumL_congr; intro b _
    apply sumL_congr; intro a' _
    apply sumL_congr; intro b' _
    have hm1 : (crt a b + crt a' b') % q₁ = (a + a') % q₁ := by
      rw [Nat.add_mod, (hcrt a b).1, (hcrt a' b').1, ← Nat.add_mod]
    have hm2 : (crt a b + crt a' b') % q₂ = (b + b') % q₂ := by
      rw [Nat.add_mod, (hcrt a b).2, (hcrt a' b').2, ← Nat.add_mod]
    rw [ramanujanDiff_mul_coprime q₁ q₂ (crt a b + crt a' b') N hq₁ hq₂ hcop,
        ramanujanDiff_mod_congr q₁ (crt a b + crt a' b') N (a + a') N hm1 rfl,
        ramanujanDiff_mod_congr q₂ (crt a b + crt a' b') N (b + b') N hm2 rfl]
    grind
  rw [h1]
  have hswap :
      sumL dom₁ (fun a => sumL dom₂ (fun b =>
        sumL dom₁ (fun a' => sumL dom₂ (fun b' =>
          (w₁ a * w₁ a' * ramanujanDiff q₁ (a + a') N) * (w₂ b * w₂ b' * ramanujanDiff q₂ (b + b') N))))) =
      sumL dom₁ (fun a => sumL dom₁ (fun a' =>
        sumL dom₂ (fun b => sumL dom₂ (fun b' =>
          (w₁ a * w₁ a' * ramanujanDiff q₁ (a + a') N) * (w₂ b * w₂ b' * ramanujanDiff q₂ (b + b') N))))) := by
    apply sumL_congr; intro a _; exact sumL_comm dom₂ dom₁ _
  rw [hswap]
  unfold reflectedEnergy
  rw [← sumL_mul_right]
  apply sumL_congr; intro a _
  rw [← sumL_mul_right]
  apply sumL_congr; intro a' _
  rw [← sumL_mul_left]
  apply sumL_congr; intro b _
  exact sumL_mul_left dom₂ _ _

private theorem abs_mul_bound {R₁ E₁ R₂ E₂ : Int}
    (h1lo : -E₁ ≤ R₁) (h1hi : R₁ ≤ E₁) (h2lo : -E₂ ≤ R₂) (h2hi : R₂ ≤ E₂) :
    -(E₁ * E₂) ≤ R₁ * R₂ ∧ R₁ * R₂ ≤ E₁ * E₂ := by
  have hE1 : 0 ≤ E₁ := by omega
  have hE2 : 0 ≤ E₂ := by omega
  constructor
  · rcases Int.le_total 0 R₁ with h1 | h1
    · rcases Int.le_total 0 R₂ with h2 | h2
      · have hprod : 0 ≤ R₁ * R₂ := Int.mul_nonneg h1 h2
        have hE : 0 ≤ E₁ * E₂ := Int.mul_nonneg hE1 hE2
        omega
      · have hmul : R₁ * (-R₂) ≤ E₁ * E₂ := Int.mul_le_mul h1hi (by omega) (by omega) hE1
        rw [Int.mul_neg] at hmul; omega
    · rcases Int.le_total 0 R₂ with h2 | h2
      · have hmul : (-R₁) * R₂ ≤ E₁ * E₂ := Int.mul_le_mul (by omega) h2hi h2 hE1
        rw [Int.neg_mul] at hmul; omega
      · have hprod : 0 ≤ (-R₁) * (-R₂) := Int.mul_nonneg (by omega) (by omega)
        rw [Int.neg_mul_neg] at hprod
        have hE : 0 ≤ E₁ * E₂ := Int.mul_nonneg hE1 hE2
        omega
  · rcases Int.le_total 0 R₁ with h1 | h1
    · rcases Int.le_total 0 R₂ with h2 | h2
      · exact Int.mul_le_mul h1hi h2hi h2 hE1
      · have hprod : 0 ≤ R₁ * (-R₂) := Int.mul_nonneg h1 (by omega)
        rw [Int.mul_neg] at hprod
        have hE : 0 ≤ E₁ * E₂ := Int.mul_nonneg hE1 hE2
        omega
    · rcases Int.le_total 0 R₂ with h2 | h2
      · have hprod : 0 ≤ (-R₁) * R₂ := Int.mul_nonneg (by omega) h2
        rw [Int.neg_mul] at hprod
        have hE : 0 ≤ E₁ * E₂ := Int.mul_nonneg hE1 hE2
        omega
      · have hmul : (-R₁) * (-R₂) ≤ E₁ * E₂ := Int.mul_le_mul (by omega) (by omega) (by omega) hE1
        rw [Int.neg_mul_neg] at hmul; exact hmul

/-- **Theorem 6 — Composite CRT Reflected–Difference Energy Domination**:
    If `-E_{q₁}(w₁) ≤ R_{q₁}(w₁, N) ≤ E_{q₁}(w₁)` and `-E_{q₂}(w₂) ≤ R_{q₂}(w₂, N) ≤ E_{q₂}(w₂)`
    (e.g., from Card 10B's prime-power domination!), then UNCONDITIONALLY for the composite
    modulus `q₁ * q₂`:
      `-E_{q₁*q₂}(w₁ ⊗ w₂) ≤ R_{q₁*q₂}(w₁ ⊗ w₂, N) ≤ E_{q₁*q₂}(w₁ ⊗ w₂)`! -/
theorem reflectedEnergy_tensor_domination
    (q₁ q₂ N : Nat) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂)
    (dom₁ dom₂ : List Nat) (w₁ w₂ : Nat → Int) (crt : Nat → Nat → Nat)
    (hcrt : ∀ a b, crt a b % q₁ = a % q₁ ∧ crt a b % q₂ = b % q₂)
    (h1 : -ramanujanEnergy dom₁ w₁ q₁ ≤ reflectedEnergy dom₁ w₁ q₁ N ∧
          reflectedEnergy dom₁ w₁ q₁ N ≤ ramanujanEnergy dom₁ w₁ q₁)
    (h2 : -ramanujanEnergy dom₂ w₂ q₂ ≤ reflectedEnergy dom₂ w₂ q₂ N ∧
          reflectedEnergy dom₂ w₂ q₂ N ≤ ramanujanEnergy dom₂ w₂ q₂) :
    -(sumL dom₁ (fun a => sumL dom₂ (fun b =>
        sumL dom₁ (fun a' => sumL dom₂ (fun b' =>
          (w₁ a * w₂ b) * (w₁ a' * w₂ b') * ramanujanDiff (q₁ * q₂) (crt a b) (crt a' b')))))) ≤
      sumL dom₁ (fun a => sumL dom₂ (fun b =>
        sumL dom₁ (fun a' => sumL dom₂ (fun b' =>
          (w₁ a * w₂ b) * (w₁ a' * w₂ b') * ramanujanDiff (q₁ * q₂) (crt a b + crt a' b') N)))) ∧
    sumL dom₁ (fun a => sumL dom₂ (fun b =>
      sumL dom₁ (fun a' => sumL dom₂ (fun b' =>
        (w₁ a * w₂ b) * (w₁ a' * w₂ b') * ramanujanDiff (q₁ * q₂) (crt a b + crt a' b') N)))) ≤
      sumL dom₁ (fun a => sumL dom₂ (fun b =>
        sumL dom₁ (fun a' => sumL dom₂ (fun b' =>
          (w₁ a * w₂ b) * (w₁ a' * w₂ b') * ramanujanDiff (q₁ * q₂) (crt a b) (crt a' b'))))) := by
  rw [ramanujanEnergy_tensor_factorization q₁ q₂ hq₁ hq₂ hcop dom₁ dom₂ w₁ w₂ crt hcrt,
      reflectedEnergy_tensor_factorization q₁ q₂ N hq₁ hq₂ hcop dom₁ dom₂ w₁ w₂ crt hcrt]
  exact abs_mul_bound h1.1 h1.2 h2.1 h2.2

/-! ### 3. Zero-Axiom Kernel Witness Demo -/

theorem ramanujan_tensor_crt_demo :
    ramanujanDiff 15 17 2 = ramanujanDiff 3 17 2 * ramanujanDiff 5 17 2 ∧
    ramanujanDiff 15 10 4 = ramanujanDiff 3 10 4 * ramanujanDiff 5 10 4 ∧
    (let dom₁ : List Nat := [0, 1]
     let dom₂ : List Nat := [0, 2]
     let w₁ : Nat → Int := fun _ => 1
     let w₂ : Nat → Int := fun _ => 1
     let crt : Nat → Nat → Nat := fun a b => (10 * a + 6 * b) % 15
     sumL dom₁ (fun a => sumL dom₂ (fun b =>
       sumL dom₁ (fun a' => sumL dom₂ (fun b' =>
         (w₁ a * w₂ b) * (w₁ a' * w₂ b') * ramanujanDiff 15 (crt a b) (crt a' b'))))) =
     ramanujanEnergy dom₁ w₁ 3 * ramanujanEnergy dom₂ w₂ 5 ∧
     sumL dom₁ (fun a => sumL dom₂ (fun b =>
       sumL dom₁ (fun a' => sumL dom₂ (fun b' =>
         (w₁ a * w₂ b) * (w₁ a' * w₂ b') * ramanujanDiff 15 (crt a b + crt a' b') 14)))) =
     reflectedEnergy dom₁ w₁ 3 14 * reflectedEnergy dom₂ w₂ 5 14) := by
  decide

end GXMath.Unified.TensorCRT

#print axioms GXMath.Unified.TensorCRT.sumL_divisors_mul_coprime
#print axioms GXMath.Unified.TensorCRT.mu_mul_coprime
#print axioms GXMath.Unified.TensorCRT.ramanujanDiff_mul_coprime
#print axioms GXMath.Unified.TensorCRT.ramanujanEnergy_tensor_factorization
#print axioms GXMath.Unified.TensorCRT.ramanujanEnergy_tensor_nonneg
#print axioms GXMath.Unified.TensorCRT.reflectedEnergy_tensor_factorization
#print axioms GXMath.Unified.TensorCRT.reflectedEnergy_tensor_domination
#print axioms GXMath.Unified.TensorCRT.ramanujan_tensor_crt_demo
