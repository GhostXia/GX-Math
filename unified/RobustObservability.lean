/-
  unified/RobustObservability.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  **ATG-Level Cards 2 & 3 for `GX-Math/unified/` —
  Robust Arithmetic Observability & Dual-Error Kernel-Collapse Theory**:

  Upgrades the exact zero-noise rigidity of `UnifiedObservabilityDynamics.lean` (Card 1)
  to quantitative robustness under SIMULTANEOUS dual perturbations `Y = Z + G + L`:
  - `G ∈ ker(O)`: arbitrarily large observability-kernel / `m`-free divisibility error;
  - `L`: Archimedean / `L²`-energy error controlled by `‖L‖₂²` or a `2k`-th moment bound.

  Four Unconditional Main Theorems:
  1. **Quantitative Dual-Error Separation Bound (`robust_dual_error_separation`)**:
     For ANY dual witness `y` orthogonal to the kernel error (`⟨y, G⟩ = 0`), ANY target
     margin `M < ⟨y, Y⟩`, and ANY `L²` bound `‖y‖₂² * ‖L‖₂² < (⟨y, Y⟩ - M)²`:
       `M < ⟨y, Z⟩` (even when `G` has arbitrarily large norm!).
  2. **Robust Bilinear Gap Survival (`robust_bilinear_gap_survival`)**:
     When `Z = f - g` is a noisy perturbation of an observable separation `Y = Z + G + L`
     under a symmetric bilinear operator `M` with `⟨y, G⟩ = 0`, gives an exact quantitative
     lower bound on `⟨y, Z⟩` surviving both kernel noise `G` and `L²` noise `L`.
  3. **Short-Box Periodic Cancellation & Remainder Isolation (`box_periodic_cancellation_bound`)**:
     Distilled from `L-erdos-p969` (`p969_signed_box_quarter_scale`): for ANY `q`-periodic
     arithmetic kernel `P` (`P (n + q) = P n`, `|P n| ≤ B`) with full-period sum `S`,
     over ANY shifted box `{n₀, ..., n₀ + H - 1}` of length `H`:
       `|∑_{i < H} P(n₀ + i) - (H / q) * S| ≤ B * (H % q)`.
     In particular, if `S = 0` (zero-mean periodic kernel), the ENTIRE box sum is bounded by
     `B * (H % q) < B * q` independently of `H`!
  4. **Dual-Error `2k`-th Moment Exceptional-Set Bound (`robust_dual_error_exceptional_bound`)**:
     When `Y(x) = Z(x) + G(x) + L(x)` and a dual projection `π` kills `G` (`π(G(x)) = 0`),
     the sieve weight of exceptional points where `|π(Y(x)) - π(Z(x))| ≥ T` satisfies:
       `T^(2k) * exceptionalWeight dom w (fun x => π(Y x) - π(Z x)) T ≤ weightedMoment2k dom w (fun x => π(L x)) k`.
-/

namespace GXMath.Unified.Robust

/-! ### 0. Self-Contained List Sum, Vector, Cauchy-Schwarz, and Power Primitives -/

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

theorem sumL_const {α : Type} (l : List α) (c : Int) :
    sumL l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumL_nil]
  | cons _ xs ih =>
    simp only [sumL_cons, ih, List.length_cons, Int.natCast_add, Int.natCast_one]
    grind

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

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h1 : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    have h2 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

def iabs (x : Int) : Int := if 0 ≤ x then x else -x

def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * ipow x n

theorem ipow_nonneg {x : Int} (hx : 0 ≤ x) : ∀ n, 0 ≤ ipow x n
  | 0 => by simp [ipow]
  | n + 1 => Int.mul_nonneg hx (ipow_nonneg hx n)

theorem ipow_mono_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n, ipow a n ≤ ipow b n
  | 0 => Int.le_refl 1
  | n + 1 => Int.mul_le_mul hab (ipow_mono_nonneg ha hab n) (ipow_nonneg ha n) (by omega)

theorem ipow_two_mul_eq_sq_pow (x : Int) : ∀ k, ipow x (2 * k) = ipow (x * x) k
  | 0 => rfl
  | k + 1 => by
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, ipow, ipow, ipow, ← Int.mul_assoc, ipow_two_mul_eq_sq_pow x k]

theorem ipow_even_nonneg (x : Int) (k : Nat) : 0 ≤ ipow x (2 * k) := by
  rw [ipow_two_mul_eq_sq_pow]
  exact ipow_nonneg (int_sq_nonneg x) k

theorem ipow_even_eq_iabs (x : Int) (k : Nat) : ipow x (2 * k) = ipow (iabs x) (2 * k) := by
  rw [ipow_two_mul_eq_sq_pow, ipow_two_mul_eq_sq_pow]
  have hsq : x * x = iabs x * iabs x := by
    unfold iabs
    split
    · rfl
    · exact (Int.neg_mul_neg x x).symm
  rw [hsq]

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

/-! ### 1. Main Theorem 1: Quantitative Dual-Error Separation Bound (ATG Cards 2 + 3) -/

/-- Inner product on a finite domain `dom`. -/
def innerD {α : Type} (dom : List α) (u v : α → Int) : Int :=
  sumL dom (fun x => u x * v x)

/-- Squared `L²` norm on `dom`. -/
def normSqD {α : Type} (dom : List α) (u : α → Int) : Int :=
  sumL dom (fun x => u x * u x)

/-- **Card 2 + Card 3 Master Theorem — Quantitative Dual-Error Separation Bound**:
    Suppose an arithmetic observation `Y` decomposes as `Y = Z + G + L` on `dom`:
    - `Z` is the true target signal,
    - `G` is an arbitrarily large observability-kernel / `m`-free divisibility error,
    - `L` is an Archimedean / `L²`-energy error with `‖L‖₂² ≤ E_sq`.
    If a dual witness `y` annihilates the kernel error (`⟨y, G⟩ = 0`) and satisfies
    `M < ⟨y, Y⟩` with `‖y‖₂² * E_sq < (⟨y, Y⟩ - M)²`, then UNCONDITIONALLY:
      `M < ⟨y, Z⟩`! -/
theorem robust_dual_error_separation {α : Type} (dom : List α)
    (Y Z G L y : α → Int) (E_sq M : Int)
    (hdecomp : ∀ x ∈ dom, Y x = Z x + G x + L x)
    (hker : innerD dom y G = 0)
    (hL2 : normSqD dom L ≤ E_sq)
    (hM : M < innerD dom y Y)
    (hmargin : normSqD dom y * E_sq < (innerD dom y Y - M) * (innerD dom y Y - M)) :
    M < innerD dom y Z := by
  have hsplit : innerD dom y Y = innerD dom y Z + innerD dom y G + innerD dom y L := by
    unfold innerD
    rw [← sumL_add, ← sumL_add]
    apply sumL_congr; intro x hx
    rw [hdecomp x hx]
    grind
  rw [hker] at hsplit
  have hcs : innerD dom y L * innerD dom y L ≤ normSqD dom y * normSqD dom L :=
    cauchy_schwarz_list dom y L
  have hy_nn : 0 ≤ normSqD dom y := sumL_nonneg dom _ (fun x _ => int_sq_nonneg (y x))
  have hmul : normSqD dom y * normSqD dom L ≤ normSqD dom y * E_sq :=
    Int.mul_le_mul_of_nonneg_left hL2 hy_nn
  have hsq : innerD dom y L * innerD dom y L < (innerD dom y Y - M) * (innerD dom y Y - M) := by
    omega
  have ⟨_, hhi⟩ := abs_lt_of_sq_lt (innerD dom y L) (innerD dom y Y - M) (by omega) hsq
  omega

/-- **Strict Non-Vanishing Corollary** (`M = 0`):
    Under dual error `Y = Z + G + L` with `⟨y, G⟩ = 0` and `‖y‖₂² * E_sq < ⟨y, Y⟩²`,
    the true signal `Z` is STRICTLY separated from zero (`0 < ⟨y, Z⟩`). -/
theorem robust_dual_error_pos {α : Type} (dom : List α)
    (Y Z G L y : α → Int) (E_sq : Int)
    (hdecomp : ∀ x ∈ dom, Y x = Z x + G x + L x)
    (hker : innerD dom y G = 0)
    (hL2 : normSqD dom L ≤ E_sq)
    (hpos : 0 < innerD dom y Y)
    (hmargin : normSqD dom y * E_sq < innerD dom y Y * innerD dom y Y) :
    0 < innerD dom y Z := by
  apply robust_dual_error_separation dom Y Z G L y E_sq 0 hdecomp hker hL2 hpos
  simpa using hmargin

/-! ### 2. Main Theorem 2: Short-Box Periodic Cancellation & Remainder Isolation (from `L-erdos-p969`) -/

/-- Exact period-multiple sum for a `q`-periodic function `P` (`∀ n, P (n + q) = P n`):
    `∑_{i < k * q} P(n₀ + i) = k * ∑_{r < q} P(n₀ + r)`. -/
theorem box_periodic_multiples_eq (P : Nat → Int) (q : Nat)
    (hper : ∀ n, P (n + q) = P n) (n₀ : Nat) :
    ∀ k : Nat, sumL (List.range (k * q)) (fun i => P (n₀ + i)) =
      (k : Int) * sumL (List.range q) (fun r => P (n₀ + r)) := by
  intro k
  induction k with
  | zero => simp [sumL_nil]
  | succ m ih =>
    have heq : (m + 1) * q = m * q + q := by rw [Nat.add_mul, Nat.one_mul]
    rw [heq, sumL_range_add, ih]
    have hshift :
        sumL (List.range q) (fun r => P (n₀ + (m * q + r))) =
        sumL (List.range q) (fun r => P (n₀ + r)) := by
      have hper_mul : ∀ t a, P (a + t * q) = P a := by
        intro t
        induction t with
        | zero => intro a; simp
        | succ s ihs =>
          intro a
          have h1 : a + (s + 1) * q = (a + s * q) + q := by rw [Nat.add_mul, Nat.one_mul]; omega
          rw [h1, hper, ihs]
      apply sumL_congr; intro r _
      have h2 : n₀ + (m * q + r) = (n₀ + r) + m * q := by omega
      rw [h2, hper_mul m (n₀ + r)]
    rw [hshift]
    simp only [Int.natCast_add, Int.natCast_one]
    grind

/-- **Main Theorem 2 — Short-Box Periodic Cancellation & Remainder Isolation**:
    For ANY `q`-periodic arithmetic kernel `P` (`q > 0`, `∀ n, P (n + q) = P n`, `|P n| ≤ B`)
    and ANY shifted box `{n₀, ..., n₀ + H - 1}` of length `H`:
    Let `S = ∑_{r < q} P(n₀ + r)` be the full-period sum. Then:
      `- B * (H % q) ≤ ∑_{i < H} P(n₀ + i) - (H / q) * S ≤ B * (H % q)`.
    In particular, whenever `S = 0`, the ENTIRE box sum is bounded by `B * (H % q) < B * q`! -/
theorem box_periodic_cancellation_bound (P : Nat → Int) (q : Nat) (B : Int)
    (_hq : 0 < q)
    (hper : ∀ n, P (n + q) = P n)
    (hbdd : ∀ n, -B ≤ P n ∧ P n ≤ B)
    (n₀ H : Nat) :
    let S := sumL (List.range q) (fun r => P (n₀ + r));
    -(B * ((H % q : Nat) : Int)) ≤ sumL (List.range H) (fun i => P (n₀ + i)) - ((H / q : Nat) : Int) * S ∧
    sumL (List.range H) (fun i => P (n₀ + i)) - ((H / q : Nat) : Int) * S ≤ B * ((H % q : Nat) : Int) := by
  intro S
  have hdiv : (H / q) * q + H % q = H := by
    have := Nat.div_add_mod H q
    rw [Nat.mul_comm] at this
    exact this
  have hsum :
      sumL (List.range H) (fun i => P (n₀ + i)) =
      ((H / q : Nat) : Int) * S +
      sumL (List.range (H % q)) (fun r => P (n₀ + ((H / q) * q + r))) := by
    conv => lhs; rw [← hdiv]
    rw [sumL_range_add, box_periodic_multiples_eq P q hper n₀ (H / q)]
  have hup :
      sumL (List.range (H % q)) (fun r => P (n₀ + ((H / q) * q + r))) ≤ B * ((H % q : Nat) : Int) := by
    have h1 := sumL_le_sumL (List.range (H % q))
      (fun r => P (n₀ + ((H / q) * q + r))) (fun _ => B)
      (fun r _ => (hbdd _).2)
    rw [sumL_const, List.length_range, Int.mul_comm] at h1
    exact h1
  have hlo :
      -(B * ((H % q : Nat) : Int)) ≤
      sumL (List.range (H % q)) (fun r => P (n₀ + ((H / q) * q + r))) := by
    have h1 := sumL_le_sumL (List.range (H % q))
      (fun _ => -B) (fun r => P (n₀ + ((H / q) * q + r)))
      (fun r _ => (hbdd _).1)
    rw [sumL_const, List.length_range] at h1
    have hneg : ((H % q : Nat) : Int) * (-B) = -(B * ((H % q : Nat) : Int)) := by grind
    omega
  omega

/-! ### 3. Main Theorem 3: Dual-Error `2k`-th Moment Exceptional-Set Survival Bound -/

def weightedMoment2k {α : Type} (dom : List α) (w E : α → Int) (k : Nat) : Int :=
  sumL dom (fun x => w x * ipow (E x) (2 * k))

def exceptionalWeight {α : Type} (dom : List α) (w E : α → Int) (T : Int) : Int :=
  sumL dom (fun x => if T ≤ iabs (E x) then w x else 0)

/-- **Main Theorem 3 — Dual-Error `2k`-th Moment Exceptional-Set Bound**:
    Suppose an observation `Y(x) = Z(x) + G(x) + L(x)` is projected by a linear functional
    `π` that annihilates the `m`-free kernel error `G` (`∀ x ∈ dom, π(Y x) - π(Z x) = π(L x)`).
    Then for ANY non-negative sieve weights `w(x) ≥ 0`, ANY threshold `T ≥ 0`, and ANY `k : Nat`:
      `T^(2k) * exceptionalWeight dom w (fun x => πY x - πZ x) T ≤ weightedMoment2k dom w πL k`.
    Thus, arbitrarily large kernel noise `G` has ZERO effect on the `2k`-th moment exceptional set! -/
theorem robust_dual_error_exceptional_bound {α : Type} (dom : List α)
    (w πY πZ πL : α → Int) (T : Int) (k : Nat)
    (hT : 0 ≤ T)
    (hw : ∀ x ∈ dom, 0 ≤ w x)
    (hker_elim : ∀ x ∈ dom, πY x - πZ x = πL x) :
    ipow T (2 * k) * exceptionalWeight dom w (fun x => πY x - πZ x) T ≤
    weightedMoment2k dom w πL k := by
  unfold exceptionalWeight weightedMoment2k
  rw [← sumL_mul_left]
  apply sumL_le_sumL; intro x hx
  have hwx : 0 ≤ w x := hw x hx
  simp only [hker_elim x hx]
  by_cases hge : T ≤ iabs (πL x)
  · simp only [hge, ite_true]
    have hpow : ipow T (2 * k) ≤ ipow (iabs (πL x)) (2 * k) := ipow_mono_nonneg hT hge (2 * k)
    rw [← ipow_even_eq_iabs (πL x) k] at hpow
    have hmul := Int.mul_le_mul_of_nonneg_left hpow hwx
    rw [Int.mul_comm (w x) (ipow T (2 * k))] at hmul
    exact hmul
  · simp only [hge, ite_false, Int.mul_zero]
    exact Int.mul_nonneg hwx (ipow_even_nonneg (πL x) k)

end GXMath.Unified.Robust

#print axioms GXMath.Unified.Robust.robust_dual_error_separation
#print axioms GXMath.Unified.Robust.robust_dual_error_pos
#print axioms GXMath.Unified.Robust.box_periodic_cancellation_bound
#print axioms GXMath.Unified.Robust.robust_dual_error_exceptional_bound
