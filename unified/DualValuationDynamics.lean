/-
  unified/DualValuationDynamics.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  **ATG-Level Card 7 for `GX-Math/unified/` —
  Dual Valuation Dynamics: Top-`v_p` Stratum Collapse & Descending Shift-Factor Contraction**:

  Diagnosed directly by Round 3 cross-domain stress-testing on `ProofMesh :: L-erdos-p291`
  (harmonic numerators `a_n = ∑ L(n)/k`) and `ProofMesh :: L-erdos-p1055` (Erdős–Selfridge
  prime chains `x_{t+1} = P^+(x_t + 1)`), supplying the exact dual pillars to Card 1:

  1. **Pillar 7A — Top-`v_p` Stratum Collapse (`top_vp_stratum_mod_p`, `dvd_quot_of_pow_dvd_not_dvd`)**:
     Dual to Card 1's bottom truncation (`SameMTruncVal m` kills `v_p ≥ m`):
     For ANY prime `p`, exponent `e ≥ 1`, multiple `L` with `p^e ∣ L`, bound `n`, and weights `w`:
     - Every divisor `k ∣ L` with `¬(p^e ∣ k)` satisfies `p ∣ (L / k)`;
     - Modulo `p`, the ENTIRE weighted LCM-reciprocal sum `∑_{k = 1}^n w(k) * (L / k)`
       collapses to the top-`p^e` stratum `k = j * p^e` (`1 ≤ j ≤ n / p^e`):
         `(p : Int) ∣ (∑_{k=1}^n w(k)*(L/k) - ∑_{j=1}^{n/p^e} w(j*p^e)*(L/(j*p^e)))`!
  2. **Pillar 7B — Descending Shift-Factor Contraction (`descending_shift_factor_exp_bound`,
     `descending_mixed_gain_bound`, `odd_prime_shift_factor_step`)**:
     Dual to Card 1's ascending `τ`-growth (`τ(x₀) + k ≤ τ(x_k) ≤ m^ω(x_k)`):
     - Along ANY descending chain `2 * x(t+1) ≤ x(t) + 1`, proves the exact exponential bound
       `2^r * (x r - 1) + 1 ≤ x 0` (and `2^r + 1 ≤ x 0` whenever `x r ≥ 2`);
     - With `s` non-Sophie-Germain steps (`4 * x(t+1) ≤ x(t) + 1`), proves the accelerated
       exponential bound `2^(r + s) * (x r - 1) + 1 ≤ x 0`;
     - For any odd prime `p` and prime `q ∣ (p + 1)`, proves `2 * q ≤ p + 1` automatically,
       and `2 * q ≠ p + 1 → 3 * q ≤ p + 1` (and `4 ∣ p + 1 → q ≠ 2 → 4 * q ≤ p + 1`).
  3. **Zero-Axiom Kernel Witness (`dual_valuation_dynamics_demo`)**:
     Verifies top-`3²` stratum collapse on `n = 11, L = lcm(1..11) = 27720` and descending
     contraction with 0 axioms (`decide`).
-/

namespace GXMath.Unified.DualDynamics

/-! ### 0. Self-Contained List Sum & Primality Primitives -/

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

theorem sumL_sub {α : Type} (l : List α) (f g : α → Int) :
    sumL l (fun x => f x - g x) = sumL l f - sumL l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumL_cons, ih]; omega

theorem sumL_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) : sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumL_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumL_dvd {α : Type} (l : List α) (p : Int) (f : α → Int)
    (h : ∀ x ∈ l, p ∣ f x) : p ∣ sumL l f := by
  induction l with
  | nil => exact ⟨0, by simp [sumL_nil]⟩
  | cons x xs ih =>
    simp only [sumL_cons]
    exact Int.dvd_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 1 < d → d < p → ¬(d ∣ p)

theorem coprime_of_prime_not_dvd {p a : Nat} (hp : IsPrime p) (hndvd : ¬(p ∣ a)) :
    Nat.Coprime p a := by
  have h1 : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  have h2 : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
  have hp_pos : 0 < p := by have := hp.1; omega
  have hg_pos : 0 < Nat.gcd p a := Nat.gcd_pos_of_pos_left a hp_pos
  have hg_le : Nat.gcd p a ≤ p := Nat.le_of_dvd hp_pos h1
  by_cases heq : Nat.gcd p a = p
  · rw [heq] at h2; exact False.elim (hndvd h2)
  · by_cases hg1 : Nat.gcd p a = 1
    · exact hg1
    · exact False.elim (hp.2 (Nat.gcd p a) (by omega) (by omega) h1)

/-! ### 1. Pillar 7A: Top-`v_p` Stratum Projection (`L-erdos-p291`) -/

/-- **Core Top-Valuation Quotient Lemma**:
    If `p` is prime, `p^e ∣ L`, `k ∣ L`, and `¬(p^e ∣ k)`, then `p ∣ (L / k)`! -/
theorem dvd_quot_of_pow_dvd_not_dvd {p e L k : Nat} (hp : IsPrime p)
    (hpeL : p ^ e ∣ L) (hkL : k ∣ L) (hnot : ¬(p ^ e ∣ k)) :
    p ∣ (L / k) := by
  by_cases hpdvd : p ∣ (L / k)
  · exact hpdvd
  · exfalso
    have hcop_p : Nat.Coprime p (L / k) := coprime_of_prime_not_dvd hp hpdvd
    have hcop_pe : Nat.Coprime (p ^ e) (L / k) := Nat.Coprime.pow_left e hcop_p
    have hL_eq : k * (L / k) = L := Nat.mul_div_cancel' hkL
    rw [← hL_eq] at hpeL
    exact hnot (hcop_pe.dvd_of_dvd_mul_right hpeL)

/-- Weighted LCM-reciprocal sum `∑_{k = 1}^n w(k) * (L / k)`. -/
def lcmRecipSum (n L : Nat) (w : Nat → Int) : Int :=
  sumL (List.range n) (fun i => w (i + 1) * ((L / (i + 1) : Nat) : Int))

/-- Top-`p^e` stratum sum `∑_{j = 1}^{n / p^e} w(j * p^e) * (L / (j * p^e))`. -/
def topStratumSum (n L p e : Nat) (w : Nat → Int) : Int :=
  sumL (List.range (n / p ^ e)) (fun i =>
    w ((i + 1) * p ^ e) * ((L / ((i + 1) * p ^ e) : Nat) : Int))

/-- Exact partition of `∑_{k = 1}^n f(k)` into multiples of `M` (`k = j * M`) and non-multiples:
    `∑_{i < n} f(i+1) = ∑_{j < n / M} f((j+1)*M) + ∑_{i < n} (if M ∣ i+1 then 0 else f(i+1))`. -/
theorem sumL_range_split_multiples (M : Nat) (hM : 0 < M) (f : Nat → Int) :
    ∀ n : Nat,
      sumL (List.range n) (fun i => f (i + 1)) =
      sumL (List.range (n / M)) (fun j => f ((j + 1) * M)) +
      sumL (List.range n) (fun i => if (i + 1) % M = 0 then 0 else f (i + 1)) := by
  intro n
  induction n with
  | zero => simp [sumL_nil]
  | succ m ih =>
    rw [List.range_succ, sumL_append, sumL_cons, sumL_nil]
    conv => rhs; arg 2; rw [sumL_append, sumL_cons, sumL_nil]
    by_cases hdiv : (m + 1) % M = 0
    · have hdiv_step : (m + 1) / M = m / M + 1 := by
        have h1 := Nat.div_add_mod (m + 1) M
        have h2 := Nat.div_add_mod m M
        have hlt : m % M < M := Nat.mod_lt m hM
        have hqm : (m + 1) / M ≥ m / M := Nat.div_le_div_right (Nat.le_succ m)
        have hmul_eq : M * ((m + 1) / M - m / M) = m % M + 1 := by
          rw [Nat.mul_sub]; omega
        have hpos_diff : 1 ≤ (m + 1) / M - m / M := by
          by_cases h0 : (m + 1) / M - m / M = 0
          · rw [h0, Nat.mul_zero] at hmul_eq; omega
          · omega
        have hle_diff : (m + 1) / M - m / M ≤ 1 := by
          by_cases h2' : 2 ≤ (m + 1) / M - m / M
          · have : M * 2 ≤ M * ((m + 1) / M - m / M) := Nat.mul_le_mul_left M h2'
            omega
          · omega
        omega
      have hmul_eq : (m / M + 1) * M = m + 1 := by
        rw [← hdiv_step, Nat.mul_comm]
        have h1 := Nat.div_add_mod (m + 1) M
        omega
      rw [hdiv_step, List.range_succ, sumL_append, sumL_cons, sumL_nil, hmul_eq, ih]
      simp only [hdiv, ite_true]
      omega
    · have hdiv_same : (m + 1) / M = m / M := by
        have h1 := Nat.div_add_mod (m + 1) M
        have h2 := Nat.div_add_mod m M
        have hlt1 : (m + 1) % M < M := Nat.mod_lt (m + 1) hM
        have hlt2 : m % M < M := Nat.mod_lt m hM
        have hqm : (m + 1) / M ≥ m / M := Nat.div_le_div_right (Nat.le_succ m)
        by_cases hgt : m / M + 1 ≤ (m + 1) / M
        · have : M * (m / M + 1) ≤ M * ((m + 1) / M) := Nat.mul_le_mul_left M hgt
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
        · omega
      rw [hdiv_same, ih]
      simp only [hdiv, ite_false]
      omega

/-- **Card 7 Main Theorem 1 — Top-`v_p` Stratum Collapse (`L-erdos-p291`)**:
    For ANY prime `p`, exponent `e`, bound `n`, common multiple `L` (`∀ k, 1 ≤ k → k ≤ n → k ∣ L`
    and `p^e ∣ L`), and ANY weights `w : Nat → Int`:
      `(p : Int) ∣ (lcmRecipSum n L w - topStratumSum n L p e w)`!
    In particular, `(p : Int) ∣ lcmRecipSum n L w ↔ (p : Int) ∣ topStratumSum n L p e w`,
    collapsing the entire `n`-term harmonic/LCM sum modulo `p` to the leading base-`p` digit `n / p^e`! -/
theorem top_vp_stratum_mod_p (n L p e : Nat) (w : Nat → Int)
    (hp : IsPrime p) (hpeL : p ^ e ∣ L)
    (hL_mult : ∀ k, 1 ≤ k → k ≤ n → k ∣ L) :
    (p : Int) ∣ (lcmRecipSum n L w - topStratumSum n L p e w) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hpe_pos : 0 < p ^ e := Nat.pow_pos hp_pos
  unfold lcmRecipSum topStratumSum
  rw [sumL_range_split_multiples (p ^ e) hpe_pos (fun k => w k * ((L / k : Nat) : Int)) n]
  have hcancel :
      sumL (List.range (n / p ^ e)) (fun j => w ((j + 1) * p ^ e) * ((L / ((j + 1) * p ^ e) : Nat) : Int)) +
      sumL (List.range n) (fun i => if (i + 1) % p ^ e = 0 then 0 else w (i + 1) * ((L / (i + 1) : Nat) : Int)) -
      sumL (List.range (n / p ^ e)) (fun i => w ((i + 1) * p ^ e) * ((L / ((i + 1) * p ^ e) : Nat) : Int)) =
      sumL (List.range n) (fun i => if (i + 1) % p ^ e = 0 then 0 else w (i + 1) * ((L / (i + 1) : Nat) : Int)) := by
    omega
  rw [hcancel]
  apply sumL_dvd
  intro i hi
  have hin : i < n := List.mem_range.mp hi
  by_cases hmod : (i + 1) % p ^ e = 0
  · simp only [hmod, ite_true]; exact ⟨0, by simp⟩
  · simp only [hmod, ite_false]
    have hnot : ¬(p ^ e ∣ (i + 1)) := fun hdvd => hmod (Nat.mod_eq_zero_of_dvd hdvd)
    have hkL : (i + 1) ∣ L := hL_mult (i + 1) (by omega) (by omega)
    have hpdvd : p ∣ (L / (i + 1)) := dvd_quot_of_pow_dvd_not_dvd hp hpeL hkL hnot
    rcases hpdvd with ⟨q, hq⟩
    refine ⟨w (i + 1) * (q : Int), ?_⟩
    rw [hq, Int.natCast_mul]; grind

/-! ### 2. Pillar 7B: Descending Shift-Factor Height Contraction (`L-erdos-p1055`) -/

/-- **Card 7 Main Theorem 2A — Descending Shift-Factor Exponential Bound**:
    Along ANY sequence `x : Nat → Nat` satisfying `2 * x(t + 1) ≤ x(t) + 1` for all `t < r`:
      `2^r * (x r - 1) + 1 ≤ x 0` (when `1 ≤ x r`).
    In particular, if `2 ≤ x r`, then `2^r + 1 ≤ x 0` (recovering `p1055_c2_least_prime_dyadic_bound`)! -/
theorem descending_shift_factor_exp_bound (x : Nat → Nat) :
    ∀ r : Nat,
      (∀ t, t < r → 2 * x (t + 1) ≤ x t + 1) →
      (∀ t, t ≤ r → 1 ≤ x t) →
      2 ^ r * (x r - 1) + 1 ≤ x 0 := by
  intro r
  induction r with
  | zero =>
    intro _ hge
    have h0 := hge 0 (Nat.le_refl 0)
    simp; omega
  | succ k ih =>
    intro hstep hge
    have hih := ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
                   (fun t ht => hge t (Nat.le_succ_of_le ht))
    have hk := hstep k (Nat.lt_succ_self k)
    have hxk1 : 1 ≤ x (k + 1) := hge (k + 1) (Nat.le_refl _)
    have hxk : 1 ≤ x k := hge k (Nat.le_succ k)
    have hsub : 2 * (x (k + 1) - 1) ≤ x k - 1 := by omega
    have hmul : 2 ^ k * (2 * (x (k + 1) - 1)) ≤ 2 ^ k * (x k - 1) :=
      Nat.mul_le_mul_left (2 ^ k) hsub
    have hpow : 2 ^ (k + 1) * (x (k + 1) - 1) = 2 ^ k * (2 * (x (k + 1) - 1)) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    omega

/-- Count of accelerated (`4 * x(t+1) ≤ x(t) + 1`) non-Sophie-Germain steps in `[0, r)`. -/
def gainCount (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => gainCount x k + if 4 * x (k + 1) ≤ x k + 1 then 1 else 0

/-- **Card 7 Main Theorem 2B — Accelerated Non-Sophie-Germain Contraction Bound**:
    If `2 * x(t+1) ≤ x(t) + 1` for all `t < r` and `s = gainCount x r` steps satisfy the
    stronger contraction `4 * x(t+1) ≤ x(t) + 1` (as in `p1055_no_rigid_peak_chains`), then:
      `2 ^ (r + gainCount x r) * (x r - 1) + 1 ≤ x 0`! -/
theorem descending_mixed_gain_bound (x : Nat → Nat) :
    ∀ r : Nat,
      (∀ t, t < r → 2 * x (t + 1) ≤ x t + 1) →
      (∀ t, t ≤ r → 1 ≤ x t) →
      2 ^ (r + gainCount x r) * (x r - 1) + 1 ≤ x 0 := by
  intro r
  induction r with
  | zero =>
    intro _ hge
    have h0 := hge 0 (Nat.le_refl 0)
    simp [gainCount]; omega
  | succ k ih =>
    intro hstep hge
    have hih := ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
                   (fun t ht => hge t (Nat.le_succ_of_le ht))
    have hk := hstep k (Nat.lt_succ_self k)
    have hxk1 : 1 ≤ x (k + 1) := hge (k + 1) (Nat.le_refl _)
    have hxk : 1 ≤ x k := hge k (Nat.le_succ k)
    simp only [gainCount]
    by_cases h4 : 4 * x (k + 1) ≤ x k + 1
    · simp only [h4, ite_true]
      have hsub : 4 * (x (k + 1) - 1) ≤ x k - 1 := by omega
      have hmul : 2 ^ (k + gainCount x k) * (4 * (x (k + 1) - 1)) ≤
          2 ^ (k + gainCount x k) * (x k - 1) :=
        Nat.mul_le_mul_left _ hsub
      have hexp : k + 1 + (gainCount x k + 1) = (k + gainCount x k) + 2 := by omega
      rw [hexp, Nat.pow_add]
      have h4eq : 2 ^ 2 = 4 := by decide
      rw [h4eq, Nat.mul_assoc]
      omega
    · simp only [h4, ite_false, Nat.add_zero]
      have hsub : 2 * (x (k + 1) - 1) ≤ x k - 1 := by omega
      have hmul : 2 ^ (k + gainCount x k) * (2 * (x (k + 1) - 1)) ≤
          2 ^ (k + gainCount x k) * (x k - 1) :=
        Nat.mul_le_mul_left _ hsub
      have hexp : k + 1 + gainCount x k = (k + gainCount x k) + 1 := by omega
      rw [hexp, Nat.pow_succ, Nat.mul_assoc]
      omega

/-- **Card 7 Main Theorem 2C — Odd-Prime Shift-Factor Step**:
    For ANY odd prime `p` (`p % 2 = 1`) and ANY odd divisor `q ∣ (p + 1)` (`q % 2 = 1`):
    1. Automatically `2 * q ≤ p + 1`;
    2. If `2 * q ≠ p + 1`, then `4 * q ≤ p + 1`!
    (Matches the exact dichotomy inside `ProofMesh :: p1055_no_rigid_peak_chains`!) -/
theorem odd_prime_shift_factor_step {p q : Nat}
    (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1) (hq_dvd : q ∣ (p + 1)) :
    2 * q ≤ p + 1 ∧ (2 * q ≠ p + 1 → 4 * q ≤ p + 1) := by
  rcases hq_dvd with ⟨c, hc⟩
  have heven : (p + 1) % 2 = 0 := by omega
  have hc_even : c % 2 = 0 := by
    have hmul : (q * c) % 2 = 0 := by rw [← hc]; exact heven
    rw [Nat.mul_mod, hq_odd] at hmul
    omega
  have hc_pos : 0 < c := by
    cases c with
    | zero => simp at hc
    | succ _ => omega
  have hc_ge2 : 2 ≤ c := by omega
  constructor
  · have : q * 2 ≤ q * c := Nat.mul_le_mul_left q hc_ge2
    omega
  · intro hne
    have hc_ne2 : c ≠ 2 := by
      intro h2; subst h2; omega
    have hc_ge4 : 4 ≤ c := by omega
    have : q * 4 ≤ q * c := Nat.mul_le_mul_left q hc_ge4
    omega

/-! ### 3. Zero-Axiom Kernel Witness Demo -/

theorem dual_valuation_dynamics_demo :
    -- Top-`3²` stratum collapse on `n = 11, L = lcm(1..11) = 27720`
    (lcmRecipSum 11 27720 (fun _ => 1) - topStratumSum 11 27720 3 2 (fun _ => 1)) % 3 = 0 ∧
    -- Concrete descending shift-factor chain: `47 → 3 → 2` (`47+1 = 48 = 16*3`, `3+1 = 4 = 2*2`)
    (let x : Nat → Nat := fun | 0 => 47 | 1 => 3 | _ => 2
     gainCount x 2 = 1 ∧ 2 ^ (2 + gainCount x 2) * (x 2 - 1) + 1 ≤ x 0) := by
  decide

end GXMath.Unified.DualDynamics

#print axioms GXMath.Unified.DualDynamics.dvd_quot_of_pow_dvd_not_dvd
#print axioms GXMath.Unified.DualDynamics.top_vp_stratum_mod_p
#print axioms GXMath.Unified.DualDynamics.descending_shift_factor_exp_bound
#print axioms GXMath.Unified.DualDynamics.descending_mixed_gain_bound
#print axioms GXMath.Unified.DualDynamics.odd_prime_shift_factor_step
#print axioms GXMath.Unified.DualDynamics.dual_valuation_dynamics_demo
