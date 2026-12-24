/-
  parity-tools/ObservabilityKernel.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  **Arithmetic Observability & Nonlinear Moment-Kernel Reduction Theory**:
  A general information-theoretic formalization unifying:
  1. `Aliased O f g` & `InAliasKernel O δ`:
     Exact equivalence `aliased_iff_sub_in_kernel` (two distributions `f, g` produce identical
     observation vectors under linear observable family `O` iff `f - g ∈ ker(O)`).
  2. `unrecoverable_of_alias_pair`:
     **Information-Theoretic Unrecoverability Master Theorem** — if `Aliased O f g` and
     `dot target f ≠ dot target g`, then NO decoder `R : List Int → Int` (linear OR nonlinear,
     computable OR uncomputable) acting on `obsVec O ·` can recover `dot target` on both `f` and `g`.
  3. `essential_observable_of_ablation`:
     **Ablation Essentiality Theorem** — if removing an observable `r` from `O` creates a
     target-splitting alias pair `(f, g)` that `r` separates, then `r` is strictly necessary
     for any exact recovery decoder.
  4. `weighted_2k_moment_exceptional_bound` & `piecewise_moment_exceptional_bound`:
     **Unconditional Sieve-Weighted 2k-th Moment & Piecewise Exceptional-Set Bounds** over `Int`:
       `T^(2k) * ∑_{x ∈ dom, |E(x)| ≥ T} w(x) ≤ ∑_{x ∈ dom} w(x) * E(x)^(2k)`.
  5. `observability_kernel_collapse_demo` (0 axioms):
     Concrete kernel-verified demonstration where two distributions are completely aliased
     under linear observations (`obsVec O f = obsVec O g`), yet strictly separated under a
     quadratic moment lift (`moment2k` strictly shrinks the aliasing kernel).
-/

namespace ParityTools.Observability

/-! ### 0. Self-Contained Vector, Sum, and Even-Power Primitives -/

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

def iabs (x : Int) : Int := if 0 ≤ x then x else -x

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs; split <;> omega

/-- Exact integer power `x ^ n` (for `n : Nat`). -/
def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * ipow x n

theorem ipow_nonneg {x : Int} (hx : 0 ≤ x) : ∀ n, 0 ≤ ipow x n
  | 0 => by simp [ipow]
  | n + 1 => Int.mul_nonneg hx (ipow_nonneg hx n)

theorem ipow_mono_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n, ipow a n ≤ ipow b n
  | 0 => Int.le_refl 1
  | n + 1 =>
    Int.mul_le_mul hab (ipow_mono_nonneg ha hab n) (ipow_nonneg ha n) (by omega)

theorem ipow_two_mul_eq_sq_pow (x : Int) : ∀ k, ipow x (2 * k) = ipow (x * x) k
  | 0 => rfl
  | k + 1 => by
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, ipow, ipow, ipow, ← Int.mul_assoc, ipow_two_mul_eq_sq_pow x k]

theorem ipow_even_nonneg (x : Int) (k : Nat) : 0 ≤ ipow x (2 * k) := by
  rw [ipow_two_mul_eq_sq_pow]
  have hsq : 0 ≤ x * x := by
    rcases Int.le_total 0 x with h | h
    · exact Int.mul_nonneg h h
    · have h1 : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
      have h2 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
      omega
  exact ipow_nonneg hsq k

theorem ipow_even_eq_iabs (x : Int) (k : Nat) : ipow x (2 * k) = ipow (iabs x) (2 * k) := by
  rw [ipow_two_mul_eq_sq_pow, ipow_two_mul_eq_sq_pow]
  have hsq : x * x = iabs x * iabs x := by
    unfold iabs
    split
    · rfl
    · exact (Int.neg_mul_neg x x).symm
  rw [hsq]

/-! ### 1. Linear Observability System, Aliasing Kernel, and Unrecoverability -/

def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

def vecSub : List Int → List Int → List Int
  | [], [] => []
  | x :: xs, [] => x :: xs
  | [], y :: ys => (-y) :: vecSub [] ys
  | x :: xs, y :: ys => (x - y) :: vecSub xs ys

theorem dot_vecSub (r f g : List Int) (hfg : f.length = g.length) :
    dot r (vecSub f g) = dot r f - dot r g := by
  induction r generalizing f g with
  | nil => simp [dot]
  | cons a as ih =>
    cases f with
    | nil =>
      cases g with
      | nil => simp [vecSub, dot]
      | cons _ _ => simp at hfg
    | cons x xs =>
      cases g with
      | nil => simp at hfg
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hfg
        simp only [vecSub, dot, ih xs ys hfg]
        have hdist : a * (x - y) = a * x - a * y := Int.mul_sub a x y
        omega

/-- Observation vector `O(f) = [⟨r₁, f⟩, ..., ⟨r_m, f⟩]`. -/
def obsVec (O : List (List Int)) (f : List Int) : List Int :=
  O.map (fun r => dot r f)

/-- Two distributions `f, g` are `O`-aliased iff every observable in `O` gives the same value. -/
def Aliased (O : List (List Int)) (f g : List Int) : Prop :=
  ∀ r ∈ O, dot r f = dot r g

/-- A perturbation `δ` lies in the aliasing kernel of `O` iff `⟨r, δ⟩ = 0` for all `r ∈ O`. -/
def InAliasKernel (O : List (List Int)) (δ : List Int) : Prop :=
  ∀ r ∈ O, dot r δ = 0

/-- Exact characterization: `Aliased O f g ↔ obsVec O f = obsVec O g`. -/
theorem aliased_iff_obsVec_eq (O : List (List Int)) (f g : List Int) :
    Aliased O f g ↔ obsVec O f = obsVec O g := by
  unfold Aliased obsVec
  constructor
  · intro h
    induction O with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨h r (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩
  · intro h r hr
    induction O with
    | nil => cases hr
    | cons x xs ih =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hxs
      · exact h.1
      · exact ih h.2 hxs

/-- Exact kernel characterization: for equal-length `f, g`,
    `Aliased O f g ↔ InAliasKernel O (vecSub f g)`. -/
theorem aliased_iff_sub_in_kernel (O : List (List Int)) (f g : List Int)
    (hfg : f.length = g.length) :
    Aliased O f g ↔ InAliasKernel O (vecSub f g) := by
  unfold Aliased InAliasKernel
  constructor
  · intro h r hr
    rw [dot_vecSub r f g hfg, h r hr]
    omega
  · intro h r hr
    have hk := h r hr
    rw [dot_vecSub r f g hfg] at hk
    omega

/-- **Information-Theoretic Unrecoverability Master Theorem**:
    If `f` and `g` are `O`-aliased (`Aliased O f g`) yet disagree on `target`
    (`dot target f ≠ dot target g`), then NO decoder `R : List Int → Int` (linear or
    nonlinear, computable or uncomputable) acting on `obsVec O ·` can recover `dot target`
    on both `f` and `g`. -/
theorem unrecoverable_of_alias_pair (O : List (List Int)) (target f g : List Int)
    (halias : Aliased O f g)
    (hdiff : dot target f ≠ dot target g) :
    ¬ ∃ R : List Int → Int, R (obsVec O f) = dot target f ∧ R (obsVec O g) = dot target g := by
  rintro ⟨R, hRf, hRg⟩
  have heq : obsVec O f = obsVec O g := (aliased_iff_obsVec_eq O f g).mp halias
  rw [heq] at hRf
  exact hdiff (hRf.symm.trans hRg)

/-- **Ablation Essentiality Theorem**:
    Suppose removing observable `r` from `r :: rest` leaves a target-splitting alias pair
    `(f, g)` (`Aliased rest f g` and `dot target f ≠ dot target g`). Then NO decoder using
    only `rest` can recover `target` on `{f, g}` — proving `r` cannot be ablated. -/
theorem essential_observable_of_ablation (rest : List (List Int)) (target f g : List Int)
    (halias_without : Aliased rest f g)
    (hdiff : dot target f ≠ dot target g) :
    ¬ ∃ R : List Int → Int, R (obsVec rest f) = dot target f ∧ R (obsVec rest g) = dot target g :=
  unrecoverable_of_alias_pair rest target f g halias_without hdiff

/-! ### 2. Sieve-Weighted 2k-th Moment & Piecewise Exceptional-Set Bounds -/

/-- Sieve-weighted `2k`-th moment `M_{2k}(dom, w, E) = ∑_{x ∈ dom} w(x) * E(x)^(2k)`. -/
def weightedMoment2k {α : Type} (dom : List α) (w E : α → Int) (k : Nat) : Int :=
  sumL dom (fun x => w x * ipow (E x) (2 * k))

/-- Total sieve weight of the exceptional set `{x ∈ dom : |E(x)| ≥ T}`. -/
def exceptionalWeight {α : Type} (dom : List α) (w E : α → Int) (T : Int) : Int :=
  sumL dom (fun x => if T ≤ iabs (E x) then w x else 0)

/-- **Unconditional Sieve-Weighted 2k-th Moment Exceptional-Set Bound**:
    For ANY non-negative sieve weights `w(x) ≥ 0`, ANY signed function `E : α → Int`,
    ANY threshold `T ≥ 0`, and ANY moment order `k : Nat`:
      `T^(2k) * exceptionalWeight dom w E T ≤ weightedMoment2k dom w E k`. -/
theorem weighted_2k_moment_exceptional_bound {α : Type} (dom : List α)
    (w E : α → Int) (T : Int) (k : Nat)
    (hT : 0 ≤ T)
    (hw : ∀ x ∈ dom, 0 ≤ w x) :
    ipow T (2 * k) * exceptionalWeight dom w E T ≤ weightedMoment2k dom w E k := by
  unfold exceptionalWeight weightedMoment2k
  rw [← sumL_mul_left]
  apply sumL_le_sumL; intro x hx
  have hwx : 0 ≤ w x := hw x hx
  by_cases hge : T ≤ iabs (E x)
  · simp only [hge, ite_true]
    have hpow : ipow T (2 * k) ≤ ipow (iabs (E x)) (2 * k) := ipow_mono_nonneg hT hge (2 * k)
    rw [← ipow_even_eq_iabs (E x) k] at hpow
    have hmul := Int.mul_le_mul_of_nonneg_left hpow hwx
    rw [Int.mul_comm (w x) (ipow T (2 * k))] at hmul
    exact hmul
  · simp only [hge, ite_false, Int.mul_zero]
    exact Int.mul_nonneg hwx (ipow_even_nonneg (E x) k)

/-- **Piecewise / Dyadic Higher-Moment Union Bound**:
    If `dom` is split into blocks `b₁ ++ b₂` (iteratively any finite list of blocks),
    and each block `b_i` satisfies its own moment bound `M_i` at threshold `T ≥ 0`,
    then `T^(2k) * exceptionalWeight (b₁ ++ b₂) w E T ≤ M₁ + M₂`. -/
theorem piecewise_moment_exceptional_bound {α : Type} (b₁ b₂ : List α)
    (w E : α → Int) (T M₁ M₂ : Int) (k : Nat)
    (hT : 0 ≤ T)
    (hw₁ : ∀ x ∈ b₁, 0 ≤ w x)
    (hw₂ : ∀ x ∈ b₂, 0 ≤ w x)
    (hM₁ : weightedMoment2k b₁ w E k ≤ M₁)
    (hM₂ : weightedMoment2k b₂ w E k ≤ M₂) :
    ipow T (2 * k) * exceptionalWeight (b₁ ++ b₂) w E T ≤ M₁ + M₂ := by
  have h1 := weighted_2k_moment_exceptional_bound b₁ w E T k hT hw₁
  have h2 := weighted_2k_moment_exceptional_bound b₂ w E T k hT hw₂
  unfold exceptionalWeight at h1 h2 ⊢
  rw [sumL_append, Int.mul_add]
  omega

/-! ### 3. Concrete Kernel-Verified Moment-Lift Kernel Collapse Demo (0 Axioms) -/

/-- Quadratic moment functional `∑ x_i²` on a finite distribution `f : List Int`. -/
def quadMoment (f : List Int) : Int :=
  sumL f (fun x => x * x)

/-- **Zero-Axiom Kernel-Verified Demonstration of Linear Aliasing + Nonlinear Moment Collapse**:
    - Linear observables `O = [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 0, 1]]` (total mass + mod-2 residue counts);
    - Two distributions `f = [2, 0, 0, 2]` and `g = [1, 1, 1, 1]`;
    - `obsVec O f = obsVec O g = [4, 2, 2]` (100% aliased under ALL linear decoders from `O`!);
    - Yet `quadMoment f = 8 ≠ 4 = quadMoment g`: lifting to the 2nd moment STRICTLY BREAKS
      the linear aliasing kernel! -/
theorem observability_kernel_collapse_demo :
    let O : List (List Int) := [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 0, 1]]
    let f : List Int := [2, 0, 0, 2]
    let g : List Int := [1, 1, 1, 1]
    obsVec O f = obsVec O g ∧ quadMoment f ≠ quadMoment g := by
  decide

end ParityTools.Observability

#print axioms ParityTools.Observability.aliased_iff_sub_in_kernel
#print axioms ParityTools.Observability.unrecoverable_of_alias_pair
#print axioms ParityTools.Observability.essential_observable_of_ablation
#print axioms ParityTools.Observability.weighted_2k_moment_exceptional_bound
#print axioms ParityTools.Observability.piecewise_moment_exceptional_bound
#print axioms ParityTools.Observability.observability_kernel_collapse_demo
