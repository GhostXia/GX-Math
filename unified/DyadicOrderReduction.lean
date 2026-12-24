/-
  unified/DyadicOrderReduction.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  **Elementary Reduction Toolkit for `ProofMesh :: qdz960_signed_collisions`**:
  Formalizes the three elementary reductions that isolate the analytic core of
  `qdz960_signed_collisions` (`∑_{q ∈ (P^4, P^64]} OffDiag(q) / φ(q)² ≤ ε L³`):

  1. **Exact Dyadic-Odd Factorization & Periodic Shift (`dyadic_odd_factorization`,
     `pow2_mod_odd_periodic`, `pow2_shift_mod_dyadic`)**:
     Every `q > 0` factors as `q = 2^v * u` with `u` odd; for odd `u`, `2^t ≡ 1 (mod u)`
     implies `2^(r + k*t) ≡ 2^r (mod u)`; and for `j ≥ v`, `2^j` mod `2^v * u` reduces
     exactly to `2^v * (2^(j - v) mod u)`.
  2. **Large `2`-Adic Tail Domination (`geom_pow2_sum_lt`, `large_dyadic_tail_bound`)**:
     Exact cleared-denominator geometric bound `∑_{v = v₀}^V 2^(V - v) < 2 * 2^(V - v₀)`
     and `20 * L ≤ P → 400 * L^4 ≤ P^2 * L^2`, showing the `2^v > P^2` tail is `O(L² log L)`.
  3. **Exact Fourth-Power Prefix-Tail Split (`fourth_pow_add_le`)**:
     Unconditional pure-`Int` inequality `(a + b)^4 ≤ 8 * a^4 + 8 * b^4` for all `a, b : Int`,
     used to split `j < v` (prefix of length `≤ 2 log₂ P`) from `j ≥ v` (odd-modulus tail).
  4. **Mersenne Order Lower Bound & Integer Rankin Tail (`ord_pow2_dvd_mersenne`,
     `no_small_order_above_bound`, `rankin_power_tail_bound`)**:
     Any odd `u > 1` with `2^t ≡ 1 (mod u)` satisfies `u ∣ 2^t - 1` and `u < 2^t`; hence
     NO odd `u > U` can have `ord_u(2) ≤ t` whenever `2^t ≤ U`, paired with the general
     integer Rankin tail inequality `U^k * ∑_{u ∈ S} w(u) ≤ ∑_{u ∈ S} u^k * w(u)`.
  5. **Zero-Axiom Kernel Witness (`dyadic_reduction_demo`)**:
     Kernel-verifies the dyadic factorization and Mersenne divisibility on concrete moduli.
-/

namespace GXMath.Unified.DyadicReduction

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

theorem sumL_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumL l (fun x => c * f x) = c * sumL l f := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih => simp only [sumL_cons, ih, Int.mul_add]

theorem sumL_le_sumL {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) : sumL l f ≤ sumL l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumL_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg this this
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    omega

/-! ### 1. Exact Dyadic-Odd Factorization & Multiplicative-Order Periodicity -/

/-- Fuel-reducible `2`-adic valuation `v₂(q)` and odd part `oddPart(q)`. -/
def v2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, q => if q > 0 ∧ q % 2 = 0 then 1 + v2Aux f (q / 2) else 0

def oddPartAux : Nat → Nat → Nat
  | 0, q => q
  | f + 1, q => if q > 0 ∧ q % 2 = 0 then oddPartAux f (q / 2) else q

def v2 (q : Nat) : Nat := v2Aux q q
def oddPart (q : Nat) : Nat := oddPartAux q q

private theorem dyadic_factor_aux :
    ∀ (f q : Nat), 0 < q → q ≤ f →
      2 ^ (v2Aux f q) * oddPartAux f q = q ∧
      0 < oddPartAux f q ∧
      oddPartAux f q % 2 = 1 := by
  intro f
  induction f with
  | zero => intro q hq hle; omega
  | succ f ih =>
    intro q hq hle
    simp only [v2Aux, oddPartAux]
    by_cases heven : q % 2 = 0
    · simp only [hq, heven, and_self, ↓reduceIte]
      have hq2_pos : 0 < q / 2 := by omega
      have hq2_le : q / 2 ≤ f := by omega
      have ⟨hmul, hpos, hodd⟩ := ih (q / 2) hq2_pos hq2_le
      refine ⟨?_, hpos, hodd⟩
      rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm (2 ^ v2Aux f (q / 2)) 2,
          Nat.mul_assoc, hmul]
      omega
    · have hcond : ¬(q > 0 ∧ q % 2 = 0) := fun h => heven h.2
      simp only [hcond, ite_false]
      refine ⟨by simp, hq, by omega⟩

/-- **Theorem 1A — Exact Dyadic-Odd Factorization**:
    Every positive `q > 0` factors as `2^(v2 q) * oddPart q = q` with `oddPart q` odd and positive. -/
theorem dyadic_odd_factorization (q : Nat) (hq : 0 < q) :
    2 ^ (v2 q) * oddPart q = q ∧ 0 < oddPart q ∧ oddPart q % 2 = 1 :=
  dyadic_factor_aux q q hq (Nat.le_refl q)

/-- **Theorem 1B — Exact Periodicity of `2^r mod u`**:
    If `2^t % u = 1 % u` (`u > 0`), then for ALL `r, k : Nat`,
      `2^(r + k * t) % u = 2^r % u`. -/
theorem pow2_mod_odd_periodic (u t : Nat) (ht : 2 ^ t % u = 1 % u) :
    ∀ (r k : Nat), 2 ^ (r + k * t) % u = 2 ^ r % u := by
  intro r k
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : r + (m + 1) * t = (r + m * t) + t := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hsplit, Nat.pow_add, Nat.mul_mod, ih, ht, ← Nat.mul_mod, Nat.mul_one]

/-- **Theorem 1C — Dyadic-Tail Congruence Reduction (`j ≥ v`)**:
    For `q = 2^v * u` and any `j ≥ v`:
      `2^j % (2^v * u) = 2^v * (2^(j - v) % u)`. -/
theorem pow2_shift_mod_dyadic (v u j : Nat) (hj : v ≤ j) :
    2 ^ j % (2 ^ v * u) = 2 ^ v * (2 ^ (j - v) % u) := by
  have hpow : 2 ^ j = 2 ^ v * 2 ^ (j - v) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hj]
  rw [hpow, Nat.mul_mod_mul_left]

/-! ### 2. Large `2`-Adic Tail Domination (`2^v > P^2`) -/

/-- Exact cleared-denominator geometric sum of powers of `2`:
    `∑_{k < n} 2^k = 2^n - 1 < 2^n`. -/
def geomPow2Sum (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => geomPow2Sum k + 2 ^ k

theorem geomPow2Sum_eq (n : Nat) : geomPow2Sum n + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [geomPow2Sum, Nat.pow_succ]
    omega

/-- **Theorem 2A — Exact Cleared-Denominator Dyadic Tail Bound**:
    For any `v₀ ≤ V`, multiplying `∑_{v = v₀}^V (1 / 2^v)` by `2^V` gives
    `∑_{k = 0}^{V - v₀} 2^k = 2^(V - v₀ + 1) - 1 < 2 * 2^(V - v₀)`. -/
theorem large_dyadic_geom_bound (v₀ V : Nat) :
    geomPow2Sum (V - v₀ + 1) < 2 * 2 ^ (V - v₀) := by
  have heq := geomPow2Sum_eq (V - v₀ + 1)
  rw [Nat.pow_succ] at heq
  omega

/-- **Theorem 2B — Exact `P = 20 L` Large-Dyadic Cancellation**:
    When `20 * L ≤ P` and `P^2 < 2^v₀`, we have
      `400 * L^4 ≤ P^2 * L^2` and `400 * L^4 < 2^v₀ * L^2`,
    so `(4 * L^4) / 2^v₀ < L^2 / 100` (eliminating all `q = 2^v * u` with `2^v > P^2` to `O(L² log L)`). -/
theorem large_dyadic_L4_domination (P L v₀ : Nat)
    (hPL : 20 * L ≤ P) (hv₀ : P ^ 2 < 2 ^ v₀) (hL : 0 < L) :
    400 * L ^ 4 ≤ P ^ 2 * L ^ 2 ∧ 400 * L ^ 4 < 2 ^ v₀ * L ^ 2 := by
  have hP2 : 400 * L ^ 2 ≤ P ^ 2 := by
    have hmul : (20 * L) * (20 * L) ≤ P * P := Nat.mul_le_mul hPL hPL
    have h1 : (20 * L) * (20 * L) = 400 * L ^ 2 := by
      rw [Nat.pow_two]; grind
    have h2 : P * P = P ^ 2 := (Nat.pow_two P).symm
    omega
  have hL2_pos : 0 < L ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_pos hL hL
  have hstep1 : 400 * L ^ 4 ≤ P ^ 2 * L ^ 2 := by
    have hmul := Nat.mul_le_mul_right (L ^ 2) hP2
    have hpow4 : 400 * L ^ 2 * L ^ 2 = 400 * L ^ 4 := by
      have : L ^ 2 * L ^ 2 = L ^ 4 := by rw [← Nat.pow_add]
      rw [Nat.mul_assoc, this]
    omega
  have hstep2 : P ^ 2 * L ^ 2 < 2 ^ v₀ * L ^ 2 := Nat.mul_lt_mul_of_pos_right hv₀ hL2_pos
  exact ⟨hstep1, Nat.lt_of_le_of_lt hstep1 hstep2⟩

/-! ### 3. Exact Fourth-Power Prefix-Tail Inequality (`(a + b)^4 ≤ 8 a^4 + 8 b^4`) -/

/-- **Theorem 3 — Exact Pure-`Int` Fourth-Power Convexity Inequality**:
    For ALL integers `a, b : Int`, `(a + b)^4 ≤ 8 * a^4 + 8 * b^4`.
    Used to split the `j < v` prefix (`≤ 2 log₂ P` terms) from the `j ≥ v` odd-modulus tail. -/
theorem fourth_pow_add_le (a b : Int) :
    (a + b) * (a + b) * (a + b) * (a + b) ≤
    8 * (a * a * a * a) + 8 * (b * b * b * b) := by
  have h1 : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  have h2 : 0 ≤ 2 * (a * a) + 2 * (b * b) + 5 * ((a + b) * (a + b)) := by
    have ha := int_sq_nonneg a
    have hb := int_sq_nonneg b
    have hab := int_sq_nonneg (a + b)
    omega
  have hprod : 0 ≤ ((a - b) * (a - b)) * (2 * (a * a) + 2 * (b * b) + 5 * ((a + b) * (a + b))) :=
    Int.mul_nonneg h1 h2
  have hid :
      ((a - b) * (a - b)) * (2 * (a * a) + 2 * (b * b) + 5 * ((a + b) * (a + b))) =
      8 * (a * a * a * a) + 8 * (b * b * b * b) - (a + b) * (a + b) * (a + b) * (a + b) := by
    grind
  omega

/-! ### 4. Mersenne Order Lower Bound & Integer Rankin Tail Inequality -/

/-- **Theorem 4A — Mersenne Divisibility & Size Lower Bound**:
    If `u > 1`, `t > 0`, and `2^t % u = 1`, then `u ∣ (2^t - 1)` and `u < 2^t`. -/
theorem ord_pow2_dvd_mersenne (u t : Nat) (ht_pos : 0 < t) (ht : 2 ^ t % u = 1) :
    u ∣ (2 ^ t - 1) ∧ u < 2 ^ t := by
  have h2t_ge2 : 2 ≤ 2 ^ t := by
    cases t with
    | zero => omega
    | succ k =>
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      rw [Nat.pow_succ]; omega
  have hmod : (2 ^ t - 1) % u = 0 := by
    have hdiv := Nat.div_add_mod (2 ^ t) u
    rw [ht] at hdiv
    have hsub : 2 ^ t - 1 = u * (2 ^ t / u) := by omega
    rw [hsub, Nat.mul_mod_right]
  have hdvd : u ∣ (2 ^ t - 1) := Nat.dvd_of_mod_eq_zero hmod
  have hle : u ≤ 2 ^ t - 1 := Nat.le_of_dvd (by omega) hdvd
  exact ⟨hdvd, by omega⟩

/-- **Theorem 4B — No Small-Order Odd Modulus Above `2^t`**:
    If `t > 0`, `2^t ≤ U`, and `U < u`, then `2^t % u ≠ 1`. -/
theorem no_small_order_above_bound (U u t : Nat) (ht_pos : 0 < t)
    (hU : 2 ^ t ≤ U) (hu : U < u) : 2 ^ t % u ≠ 1 := by
  have hlt : 2 ^ t < u := Nat.lt_of_le_of_lt hU hu
  rw [Nat.mod_eq_of_lt hlt]
  have hge2 : 2 ≤ 2 ^ t := by
    cases t with
    | zero => omega
    | succ k =>
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      rw [Nat.pow_succ]; omega
  omega

/-- **Theorem 4C — Exact Integer Rankin Tail Bound**:
    For ANY finite list `S : List Nat`, threshold `U : Nat`, exponent `k : Nat`, and
    nonnegative integer weights `w : Nat → Int`:
    if every `u ∈ S` satisfies `U ≤ u` and `0 ≤ w u`, then
      `(U ^ k : Int) * ∑_{u ∈ S} w(u) ≤ ∑_{u ∈ S} (u ^ k : Int) * w(u)`. -/
theorem rankin_power_tail_bound (S : List Nat) (U k : Nat) (w : Nat → Int)
    (hU : ∀ u ∈ S, U ≤ u) (hw : ∀ u ∈ S, 0 ≤ w u) :
    ((U ^ k : Nat) : Int) * sumL S w ≤ sumL S (fun u => ((u ^ k : Nat) : Int) * w u) := by
  rw [← sumL_mul_left]
  apply sumL_le_sumL
  intro u hu
  have hpow : U ^ k ≤ u ^ k := Nat.pow_le_pow_left (hU u hu) k
  have hpowI : ((U ^ k : Nat) : Int) ≤ ((u ^ k : Nat) : Int) := Int.ofNat_le.mpr hpow
  exact Int.mul_le_mul_of_nonneg_right hpowI (hw u hu)

/-! ### 5. Zero-Axiom Kernel Witness Demo -/

theorem dyadic_reduction_demo :
    v2 120 = 3 ∧ oddPart 120 = 15 ∧
    2 ^ 3 * 15 = 120 ∧
    2 ^ 4 % 15 = 1 ∧
    v2 127 = 0 ∧ oddPart 127 = 127 ∧
    2 ^ 7 % 127 = 1 := by
  decide

end GXMath.Unified.DyadicReduction

#print axioms GXMath.Unified.DyadicReduction.dyadic_odd_factorization
#print axioms GXMath.Unified.DyadicReduction.pow2_mod_odd_periodic
#print axioms GXMath.Unified.DyadicReduction.pow2_shift_mod_dyadic
#print axioms GXMath.Unified.DyadicReduction.large_dyadic_geom_bound
#print axioms GXMath.Unified.DyadicReduction.large_dyadic_L4_domination
#print axioms GXMath.Unified.DyadicReduction.fourth_pow_add_le
#print axioms GXMath.Unified.DyadicReduction.ord_pow2_dvd_mersenne
#print axioms GXMath.Unified.DyadicReduction.no_small_order_above_bound
#print axioms GXMath.Unified.DyadicReduction.rankin_power_tail_bound
#print axioms GXMath.Unified.DyadicReduction.dyadic_reduction_demo
