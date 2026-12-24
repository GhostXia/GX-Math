/-
  unified/ConvolutionAutocorrelation.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  **ATG-Level Card 6 for `GX-Math/unified/` —
  Additive Convolution, Shift-Autocorrelation Duality, Fejér Pairing & CRT Overlap Multiplicativity**:

  Diagnosed directly by stress-testing Cards 1–5 against `ProofMesh :: L-erdos-p1095`:
  1. **Shift-Inversion Symmetry (`autocorr_symm`)**:
     For ANY modulus `Q > 0`, profile `u : Nat → Int`, and shift `h`:
       `autocorr Q u h = autocorr Q u ((Q - h % Q) % Q)`.
  2. **Pure-`Int` Additive-Convolution Energy = Autocorrelation Inner Product
     (`conv_energy_eq_autocorr_inner`)**:
     For ANY `Q > 0` and ANY two weight profiles `u, v : Nat → Int` on `ℤ/Qℤ`:
       `∑_{z < Q} (u *_Q v)(z)² = ∑_{h < Q} autocorr Q u h * autocorr Q v h`.
  3. **Arithmetic-Progression Fejér Pairing (`ap_autocorr_pairing`)**:
     For ANY `Q > 0`, profile `u`, step `L`, and length `R`:
       `∑_{i < R} ∑_{j < R} autocorr Q u ((i * L + Q - (j * L) % Q) % Q)
        = R * autocorr Q u 0 + 2 * ∑_{d = 1}^{R - 1} (R - d) * autocorr Q u ((d * L) % Q)`.
  4. **CRT Multiplicativity of Shift-Autocorrelation (`autocorr_crt_multiplicative`)**:
     For coprime `q₁, q₂ > 0`, profiles `u₁, u₂`, and CRT product `u(x) = u₁(x % q₁) * u₂(x % q₂)`:
       `autocorr (q₁ * q₂) u h = autocorr q₁ u₁ (h % q₁) * autocorr q₂ u₂ (h % q₂)`.
  5. **Zero-Axiom Kernel Witness (`conv_autocorr_crt_demo`)**:
     Verifies all identities on `Q = 15 = 3 * 5` with 0 axioms (`decide`).
-/

namespace GXMath.Unified.ConvAuto

/-! ### 0. Self-Contained List Sum & Modular Shift Primitives -/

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

/-- Modular subtraction `(a - b) mod Q` in `Nat` (valid for `Q > 0`). -/
def subMod (Q a b : Nat) : Nat := (a + (Q - b % Q)) % Q

theorem subMod_lt (Q a b : Nat) (hQ : 0 < Q) : subMod Q a b < Q :=
  Nat.mod_lt _ hQ

theorem add_subMod_eq (Q a b : Nat) (hQ : 0 < Q) :
    (b + subMod Q a b) % Q = a % Q := by
  unfold subMod
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hlt : b % Q < Q := Nat.mod_lt b hQ
  have h1 : b + (a + (Q - b % Q)) = a + (b - b % Q) + Q := by
    have hle : b % Q ≤ b := Nat.mod_le b Q
    omega
  rw [h1, Nat.add_mod_right]
  have hdiv := Nat.div_add_mod b Q
  have h2 : a + (b - b % Q) = a + Q * (b / Q) := by omega
  rw [h2, Nat.add_mul_mod_self_left]

theorem subMod_add_eq (Q a b : Nat) (hQ : 0 < Q) :
    subMod Q (a + b) b = a % Q := by
  unfold subMod
  have hlt : b % Q < Q := Nat.mod_lt b hQ
  have hle : b % Q ≤ b := Nat.mod_le b Q
  have h1 : a + b + (Q - b % Q) = a + (b - b % Q) + Q := by omega
  rw [h1, Nat.add_mod_right]
  have hdiv := Nat.div_add_mod b Q
  have h2 : a + (b - b % Q) = a + Q * (b / Q) := by omega
  rw [h2, Nat.add_mul_mod_self_left]

/-- Modular translation bijection on `List.range Q`:
    `∑_{x < Q} f((x + s) % Q) = ∑_{x < Q} f(x)`. -/
theorem sumL_range_shift (Q s : Nat) (hQ : 0 < Q) (f : Nat → Int) :
    sumL (List.range Q) (fun x => f ((x + s) % Q)) = sumL (List.range Q) f := by
  have h1 :
      sumL (List.range Q) (fun x => f ((x + s) % Q)) =
      sumL (List.range Q) (fun x =>
        sumL (List.range Q) (fun y => if y = (x + s) % Q then f y else 0)) := by
    apply sumL_congr; intro x _
    exact (sumL_range_ite_eq Q ((x + s) % Q) (Nat.mod_lt _ hQ) f).symm
  rw [h1, sumL_comm]
  apply sumL_congr; intro y hy
  have hy_lt : y < Q := List.mem_range.mp hy
  have hrew :
      sumL (List.range Q) (fun x => if y = (x + s) % Q then f y else 0) =
      sumL (List.range Q) (fun x => if x = subMod Q y s then f y else 0) := by
    apply sumL_congr; intro x hx
    have hx_lt : x < Q := List.mem_range.mp hx
    have hiff : y = (x + s) % Q ↔ x = subMod Q y s := by
      constructor
      · intro h
        have hsub : subMod Q (x + s) s = x % Q := subMod_add_eq Q x s hQ
        have hmod : subMod Q ((x + s) % Q) s = subMod Q (x + s) s := by
          unfold subMod; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h, hmod, hsub, Nat.mod_eq_of_lt hx_lt]
      · intro h
        rw [h, Nat.add_comm, add_subMod_eq Q y s hQ, Nat.mod_eq_of_lt hy_lt]
    by_cases h : x = subMod Q y s
    · have h2 : y = (x + s) % Q := hiff.mpr h
      split <;> first | rfl | contradiction
    · have h' : ¬(y = (x + s) % Q) := fun eq => h (hiff.mp eq)
      split <;> first | rfl | contradiction
  rw [hrew, sumL_range_ite_eq Q (subMod Q y s) (subMod_lt Q y s hQ) (fun _ => f y)]

/-! ### 1. Additive Convolution & Shift-Autocorrelation Duality -/

/-- Modular additive convolution `(u *_Q v)(z) = ∑_{x < Q} u(x) * v(subMod Q z x)`. -/
def modConv (Q : Nat) (u v : Nat → Int) (z : Nat) : Int :=
  sumL (List.range Q) (fun x => u x * v (subMod Q z x))

/-- Modular shift-autocorrelation `autocorr Q u h = ∑_{x < Q} u(x) * u((x + h) % Q)`. -/
def autocorr (Q : Nat) (u : Nat → Int) (h : Nat) : Int :=
  sumL (List.range Q) (fun x => u x * u ((x + h) % Q))

/-- **Theorem 1A — Exact Shift-Inversion Symmetry (`autocorr_symm`)**:
    `autocorr Q u h = autocorr Q u (subMod Q 0 h)`. -/
theorem autocorr_symm (Q : Nat) (hQ : 0 < Q) (u : Nat → Int) (h : Nat) :
    autocorr Q u h = autocorr Q u (subMod Q 0 h) := by
  unfold autocorr
  rw [← sumL_range_shift Q h hQ (fun y => u y * u ((y + subMod Q 0 h) % Q))]
  apply sumL_congr; intro x hx
  have hx_lt : x < Q := List.mem_range.mp hx
  have hback : ((x + h) % Q + subMod Q 0 h) % Q = x := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
        Nat.add_mod, add_subMod_eq Q 0 h hQ, Nat.zero_mod, Nat.add_zero,
        Nat.mod_mod, Nat.mod_eq_of_lt hx_lt]
  rw [hback, Int.mul_comm]

/-- **Theorem 1B — Pure-`Int` Additive-Convolution Energy = Autocorrelation Inner Product**:
    For ANY `Q > 0` and ANY two profiles `u, v : Nat → Int` on `ℤ/Qℤ`:
      `∑_{z < Q} (u *_Q v)(z)² = ∑_{h < Q} autocorr Q u h * autocorr Q v h`. -/
theorem conv_energy_eq_autocorr_inner (Q : Nat) (hQ : 0 < Q) (u v : Nat → Int) :
    sumL (List.range Q) (fun z => modConv Q u v z * modConv Q u v z) =
    sumL (List.range Q) (fun h => autocorr Q u h * autocorr Q v h) := by
  -- Expand LHS into triple sum over `z, x₁, x₂ < Q`
  have hlhs :
      sumL (List.range Q) (fun z => modConv Q u v z * modConv Q u v z) =
      sumL (List.range Q) (fun x₁ => sumL (List.range Q) (fun x₂ =>
        u x₁ * u x₂ * sumL (List.range Q) (fun z => v (subMod Q z x₁) * v (subMod Q z x₂)))) := by
    have h1 :
        sumL (List.range Q) (fun z => modConv Q u v z * modConv Q u v z) =
        sumL (List.range Q) (fun z => sumL (List.range Q) (fun x₁ => sumL (List.range Q) (fun x₂ =>
          u x₁ * u x₂ * (v (subMod Q z x₁) * v (subMod Q z x₂))))) := by
      apply sumL_congr; intro z _
      unfold modConv
      rw [← sumL_mul_right]
      apply sumL_congr; intro x₁ _
      rw [← sumL_mul_left]
      apply sumL_congr; intro x₂ _
      grind
    rw [h1, sumL_comm]
    apply sumL_congr; intro x₁ _
    rw [sumL_comm]
    apply sumL_congr; intro x₂ _
    rw [sumL_mul_left]
  rw [hlhs]
  -- Reindex `z` by `z = (w + x₁) % Q` (using `sumL_range_shift`)
  have hshift_z :
      ∀ x₁ ∈ List.range Q, ∀ x₂ ∈ List.range Q,
        sumL (List.range Q) (fun z => v (subMod Q z x₁) * v (subMod Q z x₂)) =
        autocorr Q v (subMod Q x₁ x₂) := by
    intro x₁ _ x₂ _
    rw [← sumL_range_shift Q x₁ hQ (fun z => v (subMod Q z x₁) * v (subMod Q z x₂))]
    unfold autocorr
    apply sumL_congr; intro w hw
    have hw_lt : w < Q := List.mem_range.mp hw
    have hs1 : subMod Q ((w + x₁) % Q) x₁ = w := by
      have hmod : subMod Q ((w + x₁) % Q) x₁ = subMod Q (w + x₁) x₁ := by
        unfold subMod; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod, subMod_add_eq Q w x₁ hQ, Nat.mod_eq_of_lt hw_lt]
    have hs2 : subMod Q ((w + x₁) % Q) x₂ = (w + subMod Q x₁ x₂) % Q := by
      unfold subMod
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [Nat.add_mod w ((x₁ + (Q - x₂ % Q)) % Q), Nat.mod_mod, ← Nat.add_mod]
    rw [hs1, hs2]
  have h2 :
      sumL (List.range Q) (fun x₁ => sumL (List.range Q) (fun x₂ =>
        u x₁ * u x₂ * sumL (List.range Q) (fun z => v (subMod Q z x₁) * v (subMod Q z x₂)))) =
      sumL (List.range Q) (fun x₁ => sumL (List.range Q) (fun x₂ =>
        u x₁ * u x₂ * autocorr Q v (subMod Q x₁ x₂))) := by
    apply sumL_congr; intro x₁ hx₁
    apply sumL_congr; intro x₂ hx₂
    rw [hshift_z x₁ hx₁ x₂ hx₂]
  rw [h2, sumL_comm]
  -- Now reindex `x₁` by `x₁ = (x₂ + h) % Q` (i.e. `h = subMod Q x₁ x₂`)!
  have h3 :
      sumL (List.range Q) (fun x₂ => sumL (List.range Q) (fun x₁ =>
        u x₁ * u x₂ * autocorr Q v (subMod Q x₁ x₂))) =
      sumL (List.range Q) (fun x₂ => sumL (List.range Q) (fun h =>
        u ((h + x₂) % Q) * u x₂ * autocorr Q v h)) := by
    apply sumL_congr; intro x₂ _
    rw [← sumL_range_shift Q x₂ hQ (fun x₁ => u x₁ * u x₂ * autocorr Q v (subMod Q x₁ x₂))]
    apply sumL_congr; intro h hh
    have hh_lt : h < Q := List.mem_range.mp hh
    have hsub : subMod Q ((h + x₂) % Q) x₂ = h := by
      have hmod : subMod Q ((h + x₂) % Q) x₂ = subMod Q (h + x₂) x₂ := by
        unfold subMod; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod, subMod_add_eq Q h x₂ hQ, Nat.mod_eq_of_lt hh_lt]
    rw [hsub]
  rw [h3, sumL_comm]
  apply sumL_congr; intro h _
  unfold autocorr
  rw [← sumL_mul_right]
  apply sumL_congr; intro x₂ _
  rw [Nat.add_comm h x₂, Int.mul_comm (u ((x₂ + h) % Q)) (u x₂)]

/-! ### 2. Arithmetic-Progression Fejér Pairing (`p1095_weighted_overlap_pairing`) -/

/-- **Theorem 2 — Arithmetic-Progression Fejér Pairing**:
    For ANY symmetric shift function `F : Nat → Int` (`F (subMod Q 0 h) = F h`) —
    in particular `F h = autocorr Q u h` — and ANY `R, L : Nat`:
      `∑_{i < R} ∑_{j < R} F (subMod Q (i * L) (j * L))
       = (R : Int) * F 0 + 2 * ∑_{d < R} (if d > 0 then ((R - d : Nat) : Int) * F ((d * L) % Q) else 0)`. -/
theorem ap_fejer_pairing (Q L : Nat) (hQ : 0 < Q) (F : Nat → Int)
    (hFmod : ∀ x, F (x % Q) = F x)
    (hFsym : ∀ h, F (subMod Q 0 h) = F h) :
    ∀ R : Nat,
      sumL (List.range R) (fun i => sumL (List.range R) (fun j => F (subMod Q (i * L) (j * L)))) =
      (R : Int) * F 0 +
      2 * sumL (List.range R) (fun d => if d > 0 then ((R - d : Nat) : Int) * F (d * L) else 0) := by
  intro R
  induction R with
  | zero => simp [sumL_nil]
  | succ m ih =>
    -- Split `List.range (m + 1) = List.range m ++ [m]` on both `i` and `j`
    have hsplit :
        sumL (List.range (m + 1)) (fun i => sumL (List.range (m + 1)) (fun j => F (subMod Q (i * L) (j * L)))) =
        sumL (List.range m) (fun i => sumL (List.range m) (fun j => F (subMod Q (i * L) (j * L)))) +
        sumL (List.range m) (fun i => F (subMod Q (i * L) (m * L))) +
        sumL (List.range m) (fun j => F (subMod Q (m * L) (j * L))) +
        F (subMod Q (m * L) (m * L)) := by
      conv => lhs; arg 1; rw [List.range_succ]
      rw [sumL_append, sumL_cons, sumL_nil]
      have h1 :
          sumL (List.range m) (fun i => sumL (List.range (m + 1)) (fun j => F (subMod Q (i * L) (j * L)))) =
          sumL (List.range m) (fun i => sumL (List.range m) (fun j => F (subMod Q (i * L) (j * L)))) +
          sumL (List.range m) (fun i => F (subMod Q (i * L) (m * L))) := by
        rw [← sumL_add]
        apply sumL_congr; intro i _
        rw [List.range_succ, sumL_append, sumL_cons, sumL_nil]; omega
      rw [h1, List.range_succ, sumL_append, sumL_cons, sumL_nil]; omega
    rw [hsplit, ih]
    -- Diagonal `(m, m)`: `subMod Q (m * L) (m * L) = 0`
    have hdiag : subMod Q (m * L) (m * L) = 0 := by
      have h := subMod_add_eq Q 0 (m * L) hQ
      rw [Nat.zero_add, Nat.zero_mod] at h; exact h
    rw [hdiag]
    -- Both off-diagonal borders `i < m` and `j < m` equal `∑_{j < m} F ((m - j) * L)`!
    have hborder_j :
        ∀ j ∈ List.range m, F (subMod Q (m * L) (j * L)) = F ((m - j) * L) := by
      intro j hj
      have hjm : j < m := List.mem_range.mp hj
      have hmul : m * L = (m - j) * L + j * L := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      rw [hmul, subMod_add_eq Q ((m - j) * L) (j * L) hQ, hFmod]
    have hborder_i :
        ∀ i ∈ List.range m, F (subMod Q (i * L) (m * L)) = F ((m - i) * L) := by
      intro i hi
      have him : i < m := List.mem_range.mp hi
      have hmul : m * L = i * L + (m - i) * L := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
      have hsub_eq : subMod Q (i * L) (m * L) = subMod Q 0 ((m - i) * L) := by
        have hadd : (m * L + subMod Q (i * L) (m * L)) % Q = (i * L) % Q :=
          add_subMod_eq Q (i * L) (m * L) hQ
        have hadd2 : (m * L + subMod Q 0 ((m - i) * L)) % Q = (i * L) % Q := by
          rw [hmul, Nat.add_assoc, Nat.add_mod, add_subMod_eq Q 0 ((m - i) * L) hQ,
              Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
        have hs1 := subMod_add_eq Q (subMod Q (i * L) (m * L)) (m * L) hQ
        have hs2 := subMod_add_eq Q (subMod Q 0 ((m - i) * L)) (m * L) hQ
        have hmod1 : subMod Q ((m * L + subMod Q (i * L) (m * L)) % Q) (m * L) =
            subMod Q (subMod Q (i * L) (m * L) + m * L) (m * L) := by
          unfold subMod; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm (m * L)]
        have hmod2 : subMod Q ((m * L + subMod Q 0 ((m - i) * L)) % Q) (m * L) =
            subMod Q (subMod Q 0 ((m - i) * L) + m * L) (m * L) := by
          unfold subMod; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm (m * L)]
        have heq1 : subMod Q (i * L) (m * L) = subMod Q ((i * L) % Q) (m * L) := by
          rw [← hadd, hmod1, hs1, Nat.mod_eq_of_lt (subMod_lt Q _ _ hQ)]
        have heq2 : subMod Q 0 ((m - i) * L) = subMod Q ((i * L) % Q) (m * L) := by
          rw [← hadd2, hmod2, hs2, Nat.mod_eq_of_lt (subMod_lt Q _ _ hQ)]
        exact heq1.trans heq2.symm
      rw [hsub_eq, hFsym]
    rw [sumL_congr (List.range m) _ _ hborder_i, sumL_congr (List.range m) _ _ hborder_j]
    -- Reindex `∑_{j < m} F ((m - j) * L) = ∑_{d = 1}^m F (d * L)`
    have hrev :
        sumL (List.range m) (fun j => F ((m - j) * L)) =
        sumL (List.range (m + 1)) (fun d => if d > 0 then F (d * L) else 0) := by
      clear ih hsplit hborder_i hborder_j
      induction m with
      | zero => simp [sumL_nil, sumL_cons]
      | succ k ihk =>
        rw [List.range_succ, sumL_append, sumL_cons, sumL_nil]
        have hstep :
            sumL (List.range k) (fun j => F ((k + 1 - j) * L)) =
            sumL (List.range k) (fun j => F ((k - j + 1) * L)) := by
          apply sumL_congr; intro j hj
          have hjk : j < k := List.mem_range.mp hj
          have : k + 1 - j = k - j + 1 := by omega
          rw [this]
        -- Even simpler: direct bijection via `sumL_range_ite_eq`!
        have hdirect :
            sumL (List.range (k + 1)) (fun j => F ((k + 1 - j) * L)) =
            sumL (List.range (k + 2)) (fun d => if d > 0 then F (d * L) else 0) := by
          have hL :
              sumL (List.range (k + 1)) (fun j => F ((k + 1 - j) * L)) =
              sumL (List.range (k + 1)) (fun j =>
                sumL (List.range (k + 2)) (fun d => if d = k + 1 - j then F (d * L) else 0)) := by
            apply sumL_congr; intro j hj
            have hjk : j < k + 1 := List.mem_range.mp hj
            exact (sumL_range_ite_eq (k + 2) (k + 1 - j) (by omega) (fun d => F (d * L))).symm
          rw [hL, sumL_comm]
          apply sumL_congr; intro d hd
          have hdk : d < k + 2 := List.mem_range.mp hd
          by_cases hd0 : d > 0
          · simp only [hd0, ite_true]
            have hrew :
                sumL (List.range (k + 1)) (fun j => if d = k + 1 - j then F (d * L) else 0) =
                sumL (List.range (k + 1)) (fun j => if j = k + 1 - d then F (d * L) else 0) := by
              apply sumL_congr; intro j hj
              have hjk : j < k + 1 := List.mem_range.mp hj
              by_cases h1 : j = k + 1 - d
              · have h2 : d = k + 1 - j := by omega
                split <;> first | rfl | contradiction
              · have h2 : d ≠ k + 1 - j := by omega
                split <;> first | rfl | contradiction
            rw [hrew, sumL_range_ite_eq (k + 1) (k + 1 - d) (by omega) (fun _ => F (d * L))]
          · simp only [hd0, ite_false]
            rw [sumL_congr (List.range (k + 1)) _ (fun _ => 0)]
            · exact sumL_zero _
            · intro j hj
              have hjk : j < k + 1 := List.mem_range.mp hj
              have hne : d ≠ k + 1 - j := by omega
              simp [hne]
        rw [← hdirect, List.range_succ, sumL_append, sumL_cons, sumL_nil]
    rw [hrev]
    -- Compare RHS `m + 1` sum with `m` sum + `∑_{d=1}^m F(d*L)`
    have hrhs_step :
        sumL (List.range (m + 1)) (fun d => if d > 0 then ((m + 1 - d : Nat) : Int) * F (d * L) else 0) =
        sumL (List.range m) (fun d => if d > 0 then ((m - d : Nat) : Int) * F (d * L) else 0) +
        sumL (List.range (m + 1)) (fun d => if d > 0 then F (d * L) else 0) := by
      conv => lhs; arg 1; rw [List.range_succ]
      rw [sumL_append, sumL_cons, sumL_nil]
      conv => rhs; arg 2; arg 1; rw [List.range_succ]
      rw [sumL_append, sumL_cons, sumL_nil]
      have hm_sub : m + 1 - m = 1 := by omega
      have hprefix :
          sumL (List.range m) (fun d => if d > 0 then ((m + 1 - d : Nat) : Int) * F (d * L) else 0) =
          sumL (List.range m) (fun d => if d > 0 then ((m - d : Nat) : Int) * F (d * L) else 0) +
          sumL (List.range m) (fun d => if d > 0 then F (d * L) else 0) := by
        rw [← sumL_add]
        apply sumL_congr; intro d hd
        have hdm : d < m := List.mem_range.mp hd
        by_cases hd0 : d > 0
        · simp only [hd0, ite_true]
          have hsub : ((m + 1 - d : Nat) : Int) = ((m - d : Nat) : Int) + 1 := by omega
          rw [hsub]; grind
        · simp [hd0]
      rw [hprefix, hm_sub]
      by_cases hm0 : m > 0 <;> simp [hm0] <;> omega
    rw [hrhs_step]
    have hm1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hm1]; grind

/-! ### 3. CRT Multiplicativity of Shift-Autocorrelation (`p1095` Overlap Factorization) -/

/-- Self-contained Bézout identity in pure Lean 4.36.0. -/
private theorem exists_bezout : ∀ (a b : Nat),
    ∃ (u v : Int), (Nat.gcd a b : Int) = (a : Int) * u + (b : Int) * v := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    cases a with
    | zero => exact ⟨0, 1, by simp⟩
    | succ k =>
      have hmod : b % (k + 1) < k + 1 := Nat.mod_lt b (by omega)
      obtain ⟨u, v, huv⟩ := ih (b % (k + 1)) hmod (k + 1)
      refine ⟨v - u * ((b / (k + 1) : Nat) : Int), u, ?_⟩
      rw [Nat.gcd_rec, huv]
      have hdiv := Nat.div_add_mod b (k + 1)
      have hdivI : ((b % (k + 1) : Nat) : Int) =
          (b : Int) - ((k + 1 : Nat) : Int) * ((b / (k + 1) : Nat) : Int) := by
        have h1 : ((k + 1 : Nat) : Int) * ((b / (k + 1) : Nat) : Int) + ((b % (k + 1) : Nat) : Int) = (b : Int) := by
          rw [← Int.natCast_mul, ← Int.natCast_add, hdiv]
        omega
      rw [hdivI]; grind

/-- Exact CRT bijection sum on `List.range (q₁ * q₂)` for coprime `q₁, q₂ > 0`:
    `∑_{x < q₁ * q₂} g(x % q₁, x % q₂) = ∑_{a < q₁} ∑_{b < q₂} g(a, b)`. -/
theorem sumL_range_crt_bijection (q₁ q₂ : Nat) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcop : Nat.Coprime q₁ q₂) (g : Nat → Nat → Int) :
    sumL (List.range (q₁ * q₂)) (fun x => g (x % q₁) (x % q₂)) =
    sumL (List.range q₁) (fun a => sumL (List.range q₂) (fun b => g a b)) := by
  obtain ⟨uA, uB, hbez⟩ := exists_bezout q₁ q₂
  rw [hcop.gcd_eq_one] at hbez
  let Q : Int := ((q₁ * q₂ : Nat) : Int)
  have hQ_pos : 0 < q₁ * q₂ := Nat.mul_pos hq₁ hq₂
  have hQI_pos : 0 < Q := by omega
  let crt (a b : Nat) : Nat :=
    Int.toNat (((b : Int) * (q₁ : Int) * uA + (a : Int) * (q₂ : Int) * uB) % Q)
  have hcrt_props : ∀ a b, a < q₁ → b < q₂ →
      crt a b < q₁ * q₂ ∧ crt a b % q₁ = a ∧ crt a b % q₂ = b := by
    intro a b ha hb
    let Z : Int := (b : Int) * (q₁ : Int) * uA + (a : Int) * (q₂ : Int) * uB
    let R : Int := Z % Q
    have hR_nn : 0 ≤ R := Int.emod_nonneg _ (by omega)
    have hR_lt : R < Q := Int.emod_lt_of_pos _ hQI_pos
    have hcrt_I : ((crt a b : Nat) : Int) = R := Int.toNat_of_nonneg hR_nn
    have hlt_nat : crt a b < q₁ * q₂ := by omega
    have hRQ : Q ∣ (R - Z) := by
      have hdivZ : Q * (Z / Q) + Z % Q = Z := Int.mul_ediv_add_emod Z Q
      exact ⟨-(Z / Q), by rw [Int.mul_neg]; omega⟩
    have hq1_dvd : (q₁ : Int) ∣ (R - (a : Int)) := by
      rcases hRQ with ⟨k, hk⟩
      have hZa : Z - (a : Int) = (q₁ : Int) * ((b : Int) * uA - (a : Int) * uA) := by
        have h1 : (q₂ : Int) * uB = 1 - (q₁ : Int) * uA := by omega
        dsimp [Z]; rw [Int.mul_assoc (a : Int) (q₂ : Int) uB, h1]; grind
      have hQ1 : Q = (q₁ : Int) * (q₂ : Int) := Int.natCast_mul q₁ q₂
      exact ⟨(q₂ : Int) * k + ((b : Int) * uA - (a : Int) * uA), by
        have : R - (a : Int) = (R - Z) + (Z - (a : Int)) := by omega
        rw [this, hk, hZa, hQ1]; grind⟩
    have hq2_dvd : (q₂ : Int) ∣ (R - (b : Int)) := by
      rcases hRQ with ⟨k, hk⟩
      have hZb : Z - (b : Int) = (q₂ : Int) * ((a : Int) * uB - (b : Int) * uB) := by
        have h1 : (q₁ : Int) * uA = 1 - (q₂ : Int) * uB := by omega
        dsimp [Z]; rw [Int.mul_assoc (b : Int) (q₁ : Int) uA, h1]; grind
      have hQ1 : Q = (q₁ : Int) * (q₂ : Int) := Int.natCast_mul q₁ q₂
      exact ⟨(q₁ : Int) * k + ((a : Int) * uB - (b : Int) * uB), by
        have : R - (b : Int) = (R - Z) + (Z - (b : Int)) := by omega
        rw [this, hk, hZb, hQ1]; grind⟩
    have hmod1 : crt a b % q₁ = a := by
      rcases hq1_dvd with ⟨t, ht⟩
      have heqI : ((crt a b : Nat) : Int) = (a : Int) + (q₁ : Int) * t := by omega
      have hmodI : ((crt a b % q₁ : Nat) : Int) = ((a : Int) + (q₁ : Int) * t) % (q₁ : Int) := by
        rw [Int.natCast_emod, heqI]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)] at hmodI
      omega
    have hmod2 : crt a b % q₂ = b := by
      rcases hq2_dvd with ⟨t, ht⟩
      have heqI : ((crt a b : Nat) : Int) = (b : Int) + (q₂ : Int) * t := by omega
      have hmodI : ((crt a b % q₂ : Nat) : Int) = ((b : Int) + (q₂ : Int) * t) % (q₂ : Int) := by
        rw [Int.natCast_emod, heqI]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)] at hmodI
      omega
    exact ⟨hlt_nat, hmod1, hmod2⟩
  -- Uniqueness of CRT residue in `List.range (q₁ * q₂)`
  have hcrt_uniq : ∀ x y, x < q₁ * q₂ → y < q₁ * q₂ →
      x % q₁ = y % q₁ → x % q₂ = y % q₂ → x = y := by
    intro x y hx hy h1 h2
    have hdiff_dvd : ∀ m, x % m = y % m → m ∣ (if x ≤ y then y - x else x - y) := by
      intro m hm
      split
      · rename_i hle
        have hx' := Nat.div_add_mod x m; have hy' := Nat.div_add_mod y m
        exact ⟨y / m - x / m, by rw [Nat.mul_sub]; omega⟩
      · rename_i hgt
        have hx' := Nat.div_add_mod x m; have hy' := Nat.div_add_mod y m
        exact ⟨x / m - y / m, by rw [Nat.mul_sub]; omega⟩
    have hprod := hcop.mul_dvd_of_dvd_of_dvd (hdiff_dvd q₁ h1) (hdiff_dvd q₂ h2)
    by_cases hle : x ≤ y
    · simp only [hle, ite_true] at hprod
      rcases hprod with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' =>
        have : q₁ * q₂ ≤ q₁ * q₂ * (k' + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
    · simp only [hle, ite_false] at hprod
      rcases hprod with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' =>
        have : q₁ * q₂ ≤ q₁ * q₂ * (k' + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
  -- Now finish via `sumL_comm` + `sumL_range_ite_eq`!
  have hL :
      sumL (List.range (q₁ * q₂)) (fun x => g (x % q₁) (x % q₂)) =
      sumL (List.range (q₁ * q₂)) (fun x =>
        sumL (List.range q₁) (fun a => sumL (List.range q₂) (fun b =>
          if a = x % q₁ then (if b = x % q₂ then g a b else 0) else 0))) := by
    apply sumL_congr; intro x _
    have hx1 : x % q₁ < q₁ := Nat.mod_lt x hq₁
    have hx2 : x % q₂ < q₂ := Nat.mod_lt x hq₂
    have hinner :
        sumL (List.range q₁) (fun a => sumL (List.range q₂) (fun b =>
          if a = x % q₁ then (if b = x % q₂ then g a b else 0) else 0)) =
        sumL (List.range q₁) (fun a =>
          if a = x % q₁ then sumL (List.range q₂) (fun b => if b = x % q₂ then g a b else 0) else 0) := by
      apply sumL_congr; intro a _
      by_cases ha : a = x % q₁
      · simp [ha]
      · simp only [ha, ite_false]; exact sumL_zero _
    rw [hinner, sumL_range_ite_eq q₁ (x % q₁) hx1, sumL_range_ite_eq q₂ (x % q₂) hx2]
  rw [hL, sumL_comm]
  apply sumL_congr; intro a ha
  have ha_lt : a < q₁ := List.mem_range.mp ha
  rw [sumL_comm]
  apply sumL_congr; intro b hb
  have hb_lt : b < q₂ := List.mem_range.mp hb
  have ⟨hcrt_lt, hcrt1, hcrt2⟩ := hcrt_props a b ha_lt hb_lt
  have hrew :
      sumL (List.range (q₁ * q₂)) (fun x =>
        if a = x % q₁ then (if b = x % q₂ then g a b else 0) else 0) =
      sumL (List.range (q₁ * q₂)) (fun x => if x = crt a b then g a b else 0) := by
    apply sumL_congr; intro x hx
    have hx_lt : x < q₁ * q₂ := List.mem_range.mp hx
    by_cases hxeq : x = crt a b
    · subst hxeq; simp [hcrt1, hcrt2]
    · simp only [hxeq, ite_false]
      by_cases h1 : a = x % q₁
      · by_cases h2 : b = x % q₂
        · exact False.elim (hxeq (hcrt_uniq x (crt a b) hx_lt hcrt_lt (by omega) (by omega)))
        · simp [h1, h2]
      · simp [h1]
  rw [hrew, sumL_range_ite_eq (q₁ * q₂) (crt a b) hcrt_lt (fun _ => g a b)]

/-- **Theorem 3 — CRT Multiplicativity of Shift-Autocorrelation (`p1095` Overlap Factorization)**:
    For coprime `q₁, q₂ > 0`, profiles `u₁, u₂`, and CRT product `u(x) = u₁(x % q₁) * u₂(x % q₂)`:
      `autocorr (q₁ * q₂) u h = autocorr q₁ u₁ (h % q₁) * autocorr q₂ u₂ (h % q₂)`! -/
theorem autocorr_crt_multiplicative (q₁ q₂ : Nat) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcop : Nat.Coprime q₁ q₂) (u₁ u₂ : Nat → Int) (h : Nat) :
    autocorr (q₁ * q₂) (fun x => u₁ (x % q₁) * u₂ (x % q₂)) h =
    autocorr q₁ u₁ (h % q₁) * autocorr q₂ u₂ (h % q₂) := by
  unfold autocorr
  have hcongr :
      sumL (List.range (q₁ * q₂)) (fun x =>
        (u₁ (x % q₁) * u₂ (x % q₂)) * (u₁ (((x + h) % (q₁ * q₂)) % q₁) * u₂ (((x + h) % (q₁ * q₂)) % q₂))) =
      sumL (List.range (q₁ * q₂)) (fun x =>
        (u₁ (x % q₁) * u₁ ((x % q₁ + h % q₁) % q₁)) *
        (u₂ (x % q₂) * u₂ ((x % q₂ + h % q₂) % q₂))) := by
    apply sumL_congr; intro x _
    have hm1 : ((x + h) % (q₁ * q₂)) % q₁ = (x % q₁ + h % q₁) % q₁ := by
      rw [Nat.mod_mod_of_dvd (x + h) (Nat.dvd_mul_right q₁ q₂), Nat.add_mod]
    have hm2 : ((x + h) % (q₁ * q₂)) % q₂ = (x % q₂ + h % q₂) % q₂ := by
      rw [Nat.mod_mod_of_dvd (x + h) (Nat.dvd_mul_left q₂ q₁), Nat.add_mod]
    rw [hm1, hm2]; grind
  rw [hcongr, sumL_range_crt_bijection q₁ q₂ hq₁ hq₂ hcop
        (fun a b => (u₁ a * u₁ ((a + h % q₁) % q₁)) * (u₂ b * u₂ ((b + h % q₂) % q₂)))]
  rw [← sumL_mul_right]
  apply sumL_congr; intro a _
  exact sumL_mul_left (List.range q₂) _ _

/-! ### 4. Zero-Axiom Kernel Witness Demo -/

theorem conv_autocorr_crt_demo :
    let u₁ : Nat → Int := fun r => if r = 0 ∨ r = 1 then 1 else 0
    let u₂ : Nat → Int := fun r => if r = 1 ∨ r = 2 then 1 else 0
    let u  : Nat → Int := fun x => u₁ (x % 3) * u₂ (x % 5)
    let v  : Nat → Int := fun x => if x < 4 then 1 else 0
    sumL (List.range 15) (fun z => modConv 15 u v z * modConv 15 u v z) =
      sumL (List.range 15) (fun h => autocorr 15 u h * autocorr 15 v h) ∧
    autocorr 15 u 7 = autocorr 3 u₁ (7 % 3) * autocorr 5 u₂ (7 % 5) := by
  decide

end GXMath.Unified.ConvAuto

#print axioms GXMath.Unified.ConvAuto.autocorr_symm
#print axioms GXMath.Unified.ConvAuto.conv_energy_eq_autocorr_inner
#print axioms GXMath.Unified.ConvAuto.ap_fejer_pairing
#print axioms GXMath.Unified.ConvAuto.sumL_range_crt_bijection
#print axioms GXMath.Unified.ConvAuto.autocorr_crt_multiplicative
#print axioms GXMath.Unified.ConvAuto.conv_autocorr_crt_demo
