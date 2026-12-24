/-
  unified/ReflectedEnergyDecomposition.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  **ATG-Level Card 10B for `GX-Math/unified/` —
  Exact Orthogonal + Cross-Term Decomposition of Reflected Energy &
  Prime-Power `p^k` Reflection–Difference Domination**:

  Born directly from Mode-E1 Round 4 Collision (`p = 3` exposed a `4,876x` cross-term
  when `p ∤ N`, refuting naive `|R_p - R_unif| ≤ E_perp`, while Collision 3 confirmed
  `|R_q| ≤ E_q` holds beyond primes to prime powers `p^k`):

  1. **Exact Difference-Energy Pythagorean Orthogonality (`diff_energy_pythagorean`)**:
     For ANY prime `p` (`p ≥ 2`), letting `S_unit = ∑_{1 ≤ r < p} W(p, r)`,
     `D = (p - 1) * W(p, 0) - S_unit`, and `u_perp(r) = (p - 1) * W(p, r) - S_unit`:
       `(p - 1)² * E_p(w) = (p - 1) * D² + p * ∑_{1 ≤ r < p} u_perp(r)²`
     (EXACT zero cross-term in the difference energy!).
  2. **Exact Reflected-Energy Orthogonal + Cross-Term Decomposition (`reflected_energy_exact_decomp`)**:
     - When `N % p = 0`:
         `(p - 1)² * R_p(w, N) = (p - 1) * D² + p * ∑_{1 ≤ r < p} u_perp(r) * u_perp(subMod p N r)`
       (ZERO cross-term! Hence `|(p-1)² (R_p - E_unif)| ≤ (p-1)² E_perp`!);
     - When `N % p ≠ 0`:
         `(p - 1)² * R_p(w, N) = -D² + 2 * p * D * u_perp(N % p) + p * ∑_{r ≠ 0, r ≠ N % p} u_perp(r) * u_perp(subMod p N r)`
       EXACTLY exposing the `2 * p * D * u_perp(N % p)` linear cross-term that caused the `4,876x`
       spike in Round 4!
  3. **Prime-Power `p^k` Reflection–Difference Domination (`primePow_reflected_le_diff_energy`)**:
     Upgrades Card 10 from prime `p` to EVERY prime power `p^k` (more generally ANY `p * M`,
     `p > 0, M > 0`) via fiber-wise Cauchy–Schwarz on `s ↔ subMod M N s`:
       `R_{p, M}(w, N)² ≤ E_{p, M}(w)²` AND `-E_{p, M}(w) ≤ R_{p, M}(w, N) ≤ E_{p, M}(w)`!
  4. **Zero-Axiom Kernel Witness (`reflected_decomp_demo`)**:
     Verifies the exact cross-term identity on a non-uniform mod-5 profile and prime-power
     domination on `3² = 9` with 0 axioms (`decide`).
-/

namespace GXMath.Unified.ReflectedDecomp

/-! ### 0. Self-Contained List Sum, Modular Reflection, and Cauchy-Schwarz -/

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

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg this this
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    omega

theorem cauchy_schwarz_list {α : Type} (l : List α) (a b : α → Int) :
    sumL l (fun x => a x * b x) * sumL l (fun x => a x * b x) ≤
    sumL l (fun x => a x * a x) * sumL l (fun x => b x * b x) := by
  have hlagrange :
      sumL l (fun x => sumL l (fun y => (a x * b y - a y * b x) * (a x * b y - a y * b x))) =
      2 * (sumL l (fun x => a x * a x) * sumL l (fun y => b y * b y) -
           sumL l (fun x => a x * b x) * sumL l (fun y => a y * b y)) := by
    have h1 :
        sumL l (fun x => sumL l (fun y => (a x * b y - a y * b x) * (a x * b y - a y * b x))) =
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
  have hnn : 0 ≤ sumL l (fun x => sumL l (fun y =>
      (a x * b y - a y * b x) * (a x * b y - a y * b x))) :=
    sumL_nonneg l _ (fun x _ => sumL_nonneg l _ (fun y _ => int_sq_nonneg _))
  omega

def subMod (d N r : Nat) : Nat := (N + (d - r % d)) % d

theorem subMod_lt (d N r : Nat) (hd : 0 < d) : subMod d N r < d := Nat.mod_lt _ hd

theorem add_subMod_eq (d N x : Nat) (hd : 0 < d) :
    (x + subMod d N x) % d = N % d := by
  unfold subMod
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hlt : x % d < d := Nat.mod_lt x hd
  have hdiv := Nat.div_add_mod x d
  have hsum : x + (N + (d - x % d)) = N + d * (x / d) + d := by omega
  rw [hsum, Nat.add_mod_right, Nat.add_mul_mod_self_left]

theorem subMod_involutive (d N r : Nat) (hd : 0 < d) (hr : r < d) :
    subMod d N (subMod d N r) = r := by
  have h1 : (r + subMod d N r) % d = N % d := add_subMod_eq d N r hd
  have h2 : (subMod d N (subMod d N r) + subMod d N r) % d = N % d := by
    rw [Nat.add_comm]; exact add_subMod_eq d N (subMod d N r) hd
  have hy_lt : subMod d N (subMod d N r) < d := subMod_lt d N _ hd
  have hmod_cancel : ∀ a b s, a < d → b < d → (a + s) % d = (b + s) % d → a = b := by
    intro a b s ha hb heq
    have hsub : ∀ x, x < d → ((x + s) + (d - s % d)) % d = x := by
      intro x hx
      have hsl : s % d < d := Nat.mod_lt s hd
      have hdiv := Nat.div_add_mod s d
      have h1 : x + s + (d - s % d) = x + d * (s / d) + d := by omega
      rw [h1, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have hA : ((a + s) % d + (d - s % d)) % d = a := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsub a ha
    have hB : ((b + s) % d + (d - s % d)) % d = b := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsub b hb
    rw [← hA, ← hB, heq]
  exact hmod_cancel _ _ _ hy_lt hr (h2.trans h1.symm)

theorem sumL_range_reflect (d N : Nat) (hd : 0 < d) (f : Nat → Int) :
    sumL (List.range d) (fun r => f (subMod d N r)) = sumL (List.range d) f := by
  have h1 :
      sumL (List.range d) (fun r => f (subMod d N r)) =
      sumL (List.range d) (fun r =>
        sumL (List.range d) (fun s => if s = subMod d N r then f s else 0)) := by
    apply sumL_congr; intro r _
    exact (sumL_range_ite_eq d (subMod d N r) (subMod_lt d N r hd) f).symm
  rw [h1, sumL_comm]
  apply sumL_congr; intro s hs
  have hs_lt : s < d := List.mem_range.mp hs
  have hrew :
      sumL (List.range d) (fun r => if s = subMod d N r then f s else 0) =
      sumL (List.range d) (fun r => if r = subMod d N s then f s else 0) := by
    apply sumL_congr; intro r hr
    have hr_lt : r < d := List.mem_range.mp hr
    have hiff : s = subMod d N r ↔ r = subMod d N s := by
      constructor
      · intro h; rw [h, subMod_involutive d N r hd hr_lt]
      · intro h; rw [h, subMod_involutive d N s hd hs_lt]
    by_cases h : r = subMod d N s
    · have h2 : s = subMod d N r := hiff.mpr h
      split <;> first | rfl | contradiction
    · have h2 : ¬(s = subMod d N r) := fun eq => h (hiff.mp eq)
      split <;> first | rfl | contradiction
  rw [hrew, sumL_range_ite_eq d (subMod d N s) (subMod_lt d N s hd) (fun _ => f s)]

theorem sumL_range_mul (p M : Nat) (f : Nat → Int) :
    sumL (List.range (p * M)) f =
    sumL (List.range M) (fun s => sumL (List.range p) (fun a => f (s + a * M))) := by
  induction p with
  | zero => simp only [Nat.zero_mul, List.range_zero, sumL_nil]; exact (sumL_zero _).symm
  | succ k ih =>
    have hsplit : (k + 1) * M = k * M + M := by rw [Nat.add_mul, Nat.one_mul]
    rw [hsplit]
    have hrange_add : ∀ (A B : Nat) (g : Nat → Int),
        sumL (List.range (A + B)) g = sumL (List.range A) g + sumL (List.range B) (fun s => g (A + s)) := by
      intro A B g
      induction B with
      | zero => simp [sumL_nil]
      | succ b ihb =>
        rw [Nat.add_succ, List.range_succ, sumL_append, sumL_cons, sumL_nil, ihb,
            List.range_succ, sumL_append, sumL_cons, sumL_nil]; omega
    rw [hrange_add (k * M) M f, ih]
    have hrhs :
        sumL (List.range M) (fun s => sumL (List.range (k + 1)) (fun a => f (s + a * M))) =
        sumL (List.range M) (fun s => sumL (List.range k) (fun a => f (s + a * M))) +
        sumL (List.range M) (fun s => f (k * M + s)) := by
      rw [← sumL_add]
      apply sumL_congr; intro s _
      rw [List.range_succ, sumL_append, sumL_cons, sumL_nil, Nat.add_comm s (k * M)]; omega
    exact hrhs.symm

/-! ### 1. Residue Weights, Orthogonal Decomposition & Exact Cross-Term Identity -/

def resWeight (dom : List Nat) (w : Nat → Int) (d r : Nat) : Int :=
  sumL dom (fun x => if x % d = r then w x else 0)

theorem resWeight_partition (dom : List Nat) (w : Nat → Int) (d : Nat) (hd : 0 < d) :
    sumL (List.range d) (fun r => resWeight dom w d r) = sumL dom w := by
  unfold resWeight; rw [sumL_comm]
  apply sumL_congr; intro x _
  have hmod : x % d < d := Nat.mod_lt x hd
  have hrew :
      sumL (List.range d) (fun r => if x % d = r then w x else 0) =
      sumL (List.range d) (fun r => if r = x % d then w x else 0) := by
    apply sumL_congr; intro r _
    by_cases h : r = x % d
    · subst h; simp
    · have h' : x % d ≠ r := fun eq => h eq.symm; simp [h, h']
  rw [hrew, sumL_range_ite_eq d (x % d) hmod]

def diffEnergyPrime (dom : List Nat) (w : Nat → Int) (p : Nat) : Int :=
  (p : Int) * sumL (List.range p) (fun r => resWeight dom w p r * resWeight dom w p r) -
  sumL dom w * sumL dom w

def reflEnergyPrime (dom : List Nat) (w : Nat → Int) (p N : Nat) : Int :=
  (p : Int) * sumL (List.range p) (fun r => resWeight dom w p r * resWeight dom w p (subMod p N r)) -
  sumL dom w * sumL dom w

/-- Sum over nonzero residue classes `S_unit = ∑_{1 ≤ r < p} W(p, r) = W_tot - W(p, 0)`. -/
def unitSum (dom : List Nat) (w : Nat → Int) (p : Nat) : Int :=
  sumL dom w - resWeight dom w p 0

/-- Scaled zero-class excess `D = (p - 1) * W(p, 0) - S_unit`. -/
def zeroExcess (dom : List Nat) (w : Nat → Int) (p : Nat) : Int :=
  ((p : Int) - 1) * resWeight dom w p 0 - unitSum dom w p

/-- Scaled unit-class fluctuation `u_perp(r) = (p - 1) * W(p, r) - S_unit` (for `1 ≤ r < p`, `0` at `r = 0`). -/
def unitFluct (dom : List Nat) (w : Nat → Int) (p r : Nat) : Int :=
  if r = 0 then 0 else ((p : Int) - 1) * resWeight dom w p r - unitSum dom w p

theorem unitFluct_sum_zero (dom : List Nat) (w : Nat → Int) (p : Nat) (hp : 2 ≤ p) :
    sumL (List.range p) (fun r => unitFluct dom w p r) = 0 := by
  have hp_pos : 0 < p := by omega
  unfold unitFluct unitSum
  have h1 :
      sumL (List.range p) (fun r => if r = 0 then (0 : Int) else ((p : Int) - 1) * resWeight dom w p r - (sumL dom w - resWeight dom w p 0)) =
      sumL (List.range p) (fun r => ((p : Int) - 1) * resWeight dom w p r - (sumL dom w - resWeight dom w p 0)) +
      sumL (List.range p) (fun r => if r = 0 then -(((p : Int) - 1) * resWeight dom w p 0 - (sumL dom w - resWeight dom w p 0)) else 0) := by
    rw [← sumL_add]
    apply sumL_congr; intro r _
    by_cases h0 : r = 0
    · subst h0; simp; omega
    · simp [h0]
  rw [h1, sumL_range_ite_eq p 0 hp_pos]
  have h2 :
      sumL (List.range p) (fun r => ((p : Int) - 1) * resWeight dom w p r - (sumL dom w - resWeight dom w p 0)) =
      ((p : Int) - 1) * sumL (List.range p) (fun r => resWeight dom w p r) +
      sumL (List.range p) (fun _ => -(sumL dom w - resWeight dom w p 0)) := by
    rw [← sumL_mul_left, ← sumL_add]
    apply sumL_congr; intro r _; omega
  rw [h2, resWeight_partition dom w p hp_pos, sumL_const, List.length_range]
  grind

/-- **Card 10B Main Theorem 1 — Exact Pythagorean Orthogonality in Difference Energy**:
    For EVERY `p ≥ 2`, letting `D = zeroExcess dom w p` and `u_perp = unitFluct dom w p`:
      `((p : Int) - 1) * ((p : Int) - 1) * E_p(w)
       = ((p : Int) - 1) * (D * D) + (p : Int) * ∑_{r < p} u_perp(r)²`
    (EXACT zero cross-term in difference energy!). -/
theorem diff_energy_pythagorean (dom : List Nat) (w : Nat → Int) (p : Nat) (hp : 2 ≤ p) :
    let D := zeroExcess dom w p
    ((p : Int) - 1) * ((p : Int) - 1) * diffEnergyPrime dom w p =
    ((p : Int) - 1) * (D * D) +
    (p : Int) * sumL (List.range p) (fun r => unitFluct dom w p r * unitFluct dom w p r) := by
  intro D
  have hp_pos : 0 < p := by omega
  let S := unitSum dom w p
  let p1 : Int := (p : Int) - 1
  -- Express `p1 * W(p, r) = S + u_perp(r)` for `r ≠ 0`, and `p1 * W(p, 0) = S + D`!
  have hW0 : p1 * resWeight dom w p 0 = S + D := by
    dsimp [p1, S, D, zeroExcess, unitSum]; omega
  have hWr : ∀ r, r ≠ 0 → p1 * resWeight dom w p r = S + unitFluct dom w p r := by
    intro r hr; dsimp [p1, S, unitFluct]; simp [hr]; omega
  have hWtot : sumL dom w = resWeight dom w p 0 + S := by
    dsimp [S, unitSum]; omega
  -- Expand `p1² * ∑_{r < p} W(p, r)²`
  have hsq_sum :
      p1 * p1 * sumL (List.range p) (fun r => resWeight dom w p r * resWeight dom w p r) =
      (S + D) * (S + D) +
      sumL (List.range p) (fun r => if r = 0 then (0 : Int) else (S + unitFluct dom w p r) * (S + unitFluct dom w p r)) := by
    rw [← sumL_mul_left]
    have hsplit :
        sumL (List.range p) (fun r => p1 * p1 * (resWeight dom w p r * resWeight dom w p r)) =
        sumL (List.range p) (fun r => if r = 0 then (S + D) * (S + D) else 0) +
        sumL (List.range p) (fun r => if r = 0 then (0 : Int) else (S + unitFluct dom w p r) * (S + unitFluct dom w p r)) := by
      rw [← sumL_add]
      apply sumL_congr; intro r _
      by_cases h0 : r = 0
      · subst h0; simp only [ite_true, Int.add_zero]
        have : p1 * p1 * (resWeight dom w p 0 * resWeight dom w p 0) =
            (p1 * resWeight dom w p 0) * (p1 * resWeight dom w p 0) := by grind
        rw [this, hW0]
      · simp only [h0, ite_false, Int.zero_add]
        have : p1 * p1 * (resWeight dom w p r * resWeight dom w p r) =
            (p1 * resWeight dom w p r) * (p1 * resWeight dom w p r) := by grind
        rw [this, hWr r h0]
    rw [hsplit, sumL_range_ite_eq p 0 hp_pos]
  have hunits :
      sumL (List.range p) (fun r => if r = 0 then (0 : Int) else (S + unitFluct dom w p r) * (S + unitFluct dom w p r)) =
      p1 * (S * S) + sumL (List.range p) (fun r => unitFluct dom w p r * unitFluct dom w p r) := by
    have hexp :
        sumL (List.range p) (fun r => if r = 0 then (0 : Int) else (S + unitFluct dom w p r) * (S + unitFluct dom w p r)) =
        sumL (List.range p) (fun r => if r = 0 then -(S * S) else 0) +
        sumL (List.range p) (fun _ => S * S) +
        sumL (List.range p) (fun r => (2 * S) * unitFluct dom w p r) +
        sumL (List.range p) (fun r => unitFluct dom w p r * unitFluct dom w p r) := by
      rw [← sumL_add, ← sumL_add, ← sumL_add]
      apply sumL_congr; intro r _
      by_cases h0 : r = 0
      · subst h0; simp [unitFluct]; omega
      · simp only [h0, ite_false, Int.zero_add]; grind
    rw [hexp, sumL_range_ite_eq p 0 hp_pos, sumL_const, List.length_range,
        sumL_mul_left, unitFluct_sum_zero dom w p hp]
    dsimp [p1]; grind
  unfold diffEnergyPrime
  have hmul : p1 * p1 * ((p : Int) * sumL (List.range p) (fun r => resWeight dom w p r * resWeight dom w p r) -
      sumL dom w * sumL dom w) =
      (p : Int) * (p1 * p1 * sumL (List.range p) (fun r => resWeight dom w p r * resWeight dom w p r)) -
      (p1 * sumL dom w) * (p1 * sumL dom w) := by grind
  have hp1_tot : p1 * sumL dom w = (p : Int) * S + D := by
    rw [hWtot, Int.mul_add, hW0]; dsimp [p1]; grind
  rw [hmul, hsq_sum, hunits, hp1_tot]
  dsimp [p1]; grind

/-- **Card 10B Main Theorem 2 — Exact Reflected-Energy Orthogonal + Cross-Term Decomposition**:
    For EVERY `p ≥ 2` and ANY target `N`:
    1. If `N % p = 0` (zero cross-term):
         `(p - 1)² * R_p(w, N) = (p - 1) * D² + p * ∑_{r < p} u_perp(r) * u_perp(subMod p N r)`;
    2. If `N % p ≠ 0` (EXACT `2 * D * u_perp(N % p)` cross-term):
         `(p - 1)² * R_p(w, N) = -D² + 2 * D * u_perp(N % p) + p * ∑_{r < p} u_perp(r) * u_perp(subMod p N r)`!
    (Note: since `u_perp(0) = 0`, the sum `∑_{r < p} u_perp(r) * u_perp(subMod p N r)`
    automatically excludes both `r = 0` and `r = N % p`!) -/
theorem reflected_energy_exact_decomp (dom : List Nat) (w : Nat → Int) (p N : Nat) (hp : 2 ≤ p) :
    let D := zeroExcess dom w p
    let R_perp := (p : Int) * sumL (List.range p) (fun r => unitFluct dom w p r * unitFluct dom w p (subMod p N r))
    (N % p = 0 → ((p : Int) - 1) * ((p : Int) - 1) * reflEnergyPrime dom w p N =
      ((p : Int) - 1) * (D * D) + R_perp) ∧
    (N % p ≠ 0 → ((p : Int) - 1) * ((p : Int) - 1) * reflEnergyPrime dom w p N =
      -(D * D) + 2 * (p : Int) * D * unitFluct dom w p (N % p) + R_perp) := by
  intro D R_perp
  have hp_pos : 0 < p := by omega
  let S := unitSum dom w p
  let p1 : Int := (p : Int) - 1
  have hW0 : p1 * resWeight dom w p 0 = S + D := by
    dsimp [p1, S, D, zeroExcess, unitSum]; omega
  have hWr : ∀ r, r ≠ 0 → p1 * resWeight dom w p r = S + unitFluct dom w p r := by
    intro r hr; dsimp [p1, S, unitFluct]; simp [hr]; omega
  have hWtot : sumL dom w = resWeight dom w p 0 + S := by
    dsimp [S, unitSum]; omega
  have hp1_tot : p1 * sumL dom w = (p : Int) * S + D := by
    rw [hWtot, Int.mul_add, hW0]; dsimp [p1]; grind
  -- Express `p1 * W(p, r) = S + (if r = 0 then D else u_perp(r))` for ALL `r`!
  have hWall : ∀ r, p1 * resWeight dom w p r = S + (if r = 0 then D else unitFluct dom w p r) := by
    intro r
    by_cases h0 : r = 0
    · subst h0; simp [hW0]
    · simp [h0, hWr r h0]
  have hsum_delta : sumL (List.range p) (fun r => if r = 0 then D else unitFluct dom w p r) = D := by
    have hsplit :
        sumL (List.range p) (fun r => if r = 0 then D else unitFluct dom w p r) =
        sumL (List.range p) (fun r => if r = 0 then D else 0) +
        sumL (List.range p) (fun r => unitFluct dom w p r) := by
      rw [← sumL_add]
      apply sumL_congr; intro r _
      by_cases h0 : r = 0
      · subst h0; simp [unitFluct]
      · simp [h0]
    rw [hsplit, sumL_range_ite_eq p 0 hp_pos, unitFluct_sum_zero dom w p hp]; omega
  -- General expansion of `p1² * reflEnergyPrime` in terms of `δ(r) = if r = 0 then D else u_perp(r)`:
  let δ : Nat → Int := fun r => if r = 0 then D else unitFluct dom w p r
  have hgen :
      p1 * p1 * reflEnergyPrime dom w p N =
      (p : Int) * sumL (List.range p) (fun r => δ r * δ (subMod p N r)) - D * D := by
    unfold reflEnergyPrime
    have hmul :
        p1 * p1 * ((p : Int) * sumL (List.range p) (fun r => resWeight dom w p r * resWeight dom w p (subMod p N r)) -
          sumL dom w * sumL dom w) =
        (p : Int) * sumL (List.range p) (fun r => (p1 * resWeight dom w p r) * (p1 * resWeight dom w p (subMod p N r))) -
        (p1 * sumL dom w) * (p1 * sumL dom w) := by
      have hcongr : sumL (List.range p) (fun r => p1 * p1 * (resWeight dom w p r * resWeight dom w p (subMod p N r))) =
          sumL (List.range p) (fun r => (p1 * resWeight dom w p r) * (p1 * resWeight dom w p (subMod p N r))) := by
        apply sumL_congr; intro r _; grind
      rw [← hcongr, sumL_mul_left]; grind
    rw [hmul, hp1_tot]
    have hexp :
        sumL (List.range p) (fun r => (p1 * resWeight dom w p r) * (p1 * resWeight dom w p (subMod p N r))) =
        sumL (List.range p) (fun _ => S * S) +
        sumL (List.range p) (fun r => S * δ r) +
        sumL (List.range p) (fun r => S * δ (subMod p N r)) +
        sumL (List.range p) (fun r => δ r * δ (subMod p N r)) := by
      rw [← sumL_add, ← sumL_add, ← sumL_add]
      apply sumL_congr; intro r _
      rw [hWall r, hWall (subMod p N r)]; dsimp [δ]; grind
    rw [hexp, sumL_const, List.length_range, sumL_mul_left, sumL_mul_left,
        sumL_range_reflect p N hp_pos δ, hsum_delta]
    grind
  constructor
  · intro hN0
    rw [hgen]
    have hs0 : subMod p N 0 = 0 := by unfold subMod; simp [Nat.zero_mod, Nat.add_mod_right, hN0]
    have hsplit :
        sumL (List.range p) (fun r => δ r * δ (subMod p N r)) =
        sumL (List.range p) (fun r => if r = 0 then D * D else 0) +
        sumL (List.range p) (fun r => unitFluct dom w p r * unitFluct dom w p (subMod p N r)) := by
      rw [← sumL_add]
      apply sumL_congr; intro r hr
      have hr_lt : r < p := List.mem_range.mp hr
      by_cases h0 : r = 0
      · subst h0; simp [δ, hs0, unitFluct]
      · have hs_ne0 : subMod p N r ≠ 0 := by
          intro heq
          have hback := subMod_involutive p N r hp_pos hr_lt
          rw [heq, hs0] at hback; exact h0 hback.symm
        simp [δ, h0, hs_ne0]
    rw [hsplit, sumL_range_ite_eq p 0 hp_pos]
    dsimp [R_perp, p1]; grind
  · intro hNne0
    rw [hgen]
    have hNlt : N % p < p := Nat.mod_lt N hp_pos
    have hs0 : subMod p N 0 = N % p := by unfold subMod; simp [Nat.zero_mod, Nat.add_mod_right]
    have hsN : subMod p N (N % p) = 0 := by
      have hback := subMod_involutive p N 0 hp_pos hp_pos
      rw [hs0] at hback; exact hback
    have hsplit :
        sumL (List.range p) (fun r => δ r * δ (subMod p N r)) =
        sumL (List.range p) (fun r => if r = 0 then D * unitFluct dom w p (N % p) else 0) +
        sumL (List.range p) (fun r => if r = N % p then D * unitFluct dom w p (N % p) else 0) +
        sumL (List.range p) (fun r => unitFluct dom w p r * unitFluct dom w p (subMod p N r)) := by
      rw [← sumL_add, ← sumL_add]
      apply sumL_congr; intro r hr
      have hr_lt : r < p := List.mem_range.mp hr
      by_cases h0 : r = 0
      · subst h0
        have h0ne : (0 : Nat) ≠ N % p := fun h => hNne0 h.symm
        simp [δ, hs0, h0ne, hNne0, unitFluct]
      · by_cases hN : r = N % p
        · subst hN
          simp [δ, h0, hsN, unitFluct, Int.mul_comm]
        · have hsr_ne0 : subMod p N r ≠ 0 := by
            intro heq
            have hback := subMod_involutive p N r hp_pos hr_lt
            rw [heq, hs0] at hback; exact hN hback.symm
          simp [δ, h0, hN, hsr_ne0]
    rw [hsplit, sumL_range_ite_eq p 0 hp_pos, sumL_range_ite_eq p (N % p) hNlt]
    dsimp [R_perp, p1]; grind

/-! ### 2. Card 10B Main Theorem 3: Prime-Power `p^k` Reflection–Difference Domination -/

def primePowDiffEnergy (dom : List Nat) (w : Nat → Int) (p M : Nat) : Int :=
  ((p * M : Nat) : Int) * sumL (List.range (p * M)) (fun r => resWeight dom w (p * M) r * resWeight dom w (p * M) r) -
  (M : Int) * sumL (List.range M) (fun s => resWeight dom w M s * resWeight dom w M s)

def primePowReflEnergy (dom : List Nat) (w : Nat → Int) (p M N : Nat) : Int :=
  ((p * M : Nat) : Int) * sumL (List.range (p * M)) (fun r => resWeight dom w (p * M) r * resWeight dom w (p * M) (subMod (p * M) N r)) -
  (M : Int) * sumL (List.range M) (fun s => resWeight dom w M s * resWeight dom w M (subMod M N s))

/-- Exact `p`-adic fiber partition: `∑_{a < p} W(p * M, s + a * M) = W(M, s)`. -/
theorem resWeight_fiber_partition (dom : List Nat) (w : Nat → Int) (p M s : Nat)
    (hp : 0 < p) (hM : 0 < M) (hs : s < M) :
    sumL (List.range p) (fun a => resWeight dom w (p * M) (s + a * M)) =
    resWeight dom w M s := by
  unfold resWeight; rw [sumL_comm]
  apply sumL_congr; intro x _
  by_cases hxs : x % M = s
  · have ha0_lt : (x % (p * M)) / M < p := by
      have hmod : x % (p * M) < M * p := by
        rw [Nat.mul_comm p M]; exact Nat.mod_lt x (Nat.mul_pos hM hp)
      exact Nat.div_lt_of_lt_mul hmod
    have hrem : (x % (p * M)) % M = s := by
      have h1 : x % (p * M) % M = x % M := Nat.mod_mod_of_dvd x ⟨p, Nat.mul_comm p M⟩
      rw [h1, hxs]
    have hdecomp : x % (p * M) = s + ((x % (p * M)) / M) * M := by
      have hdiv := Nat.div_add_mod (x % (p * M)) M
      rw [hrem, Nat.mul_comm] at hdiv; omega
    have hrew :
        sumL (List.range p) (fun a => if x % (p * M) = s + a * M then w x else 0) =
        sumL (List.range p) (fun a => if a = (x % (p * M)) / M then w x else 0) := by
      apply sumL_congr; intro a _
      by_cases ha : a = (x % (p * M)) / M
      · subst ha; rw [← hdecomp]; simp
      · have hne : x % (p * M) ≠ s + a * M := by
          rw [hdecomp]; intro heq
          have hmul : ((x % (p * M)) / M) * M = a * M := by omega
          exact ha (Nat.eq_of_mul_eq_mul_right hM hmul).symm
        simp [ha, hne]
    rw [hrew, sumL_range_ite_eq p ((x % (p * M)) / M) ha0_lt (fun _ => w x)]
    simp [hxs]
  · have hzero : sumL (List.range p) (fun a => if x % (p * M) = s + a * M then w x else 0) = 0 := by
      rw [sumL_congr (List.range p) _ (fun _ => 0)]
      · exact sumL_zero _
      · intro a _
        have hne : x % (p * M) ≠ s + a * M := by
          intro heq
          have h1 : x % (p * M) % M = x % M := Nat.mod_mod_of_dvd x ⟨p, Nat.mul_comm p M⟩
          have h2 : (s + a * M) % M = s := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
          rw [heq, h2] at h1; exact hxs h1.symm
        simp [hne]
    rw [hzero]; simp [hxs]

/-- Centered fiber profile `F(r) = p * W(p * M, r) - W(M, r % M)` for `r < p * M`. -/
def fiberCentered (dom : List Nat) (w : Nat → Int) (p M r : Nat) : Int :=
  (p : Int) * resWeight dom w (p * M) r - resWeight dom w M (r % M)

theorem primePow_diff_centered (dom : List Nat) (w : Nat → Int) (p M : Nat)
    (hp : 0 < p) (hM : 0 < M) :
    (p : Int) * primePowDiffEnergy dom w p M =
    (M : Int) * sumL (List.range (p * M)) (fun r => fiberCentered dom w p M r * fiberCentered dom w p M r) := by
  unfold primePowDiffEnergy fiberCentered
  rw [sumL_range_mul p M (fun r => resWeight dom w (p * M) r * resWeight dom w (p * M) r),
      sumL_range_mul p M]
  have hfib : ∀ s ∈ List.range M,
      sumL (List.range p) (fun a =>
        ((p : Int) * resWeight dom w (p * M) (s + a * M) - resWeight dom w M ((s + a * M) % M)) *
        ((p : Int) * resWeight dom w (p * M) (s + a * M) - resWeight dom w M ((s + a * M) % M))) =
      (p : Int) * ((p : Int) * sumL (List.range p) (fun a => resWeight dom w (p * M) (s + a * M) * resWeight dom w (p * M) (s + a * M)) -
        resWeight dom w M s * resWeight dom w M s) := by
    intro s hs_mem
    have hs : s < M := List.mem_range.mp hs_mem
    let pI : Int := (p : Int)
    let Ws := resWeight dom w M s
    have hmod : ∀ a, (s + a * M) % M = s := fun a => by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
    have hexp :
        sumL (List.range p) (fun a =>
          (pI * resWeight dom w (p * M) (s + a * M) - resWeight dom w M ((s + a * M) % M)) *
          (pI * resWeight dom w (p * M) (s + a * M) - resWeight dom w M ((s + a * M) % M))) =
        sumL (List.range p) (fun a => pI * pI * (resWeight dom w (p * M) (s + a * M) * resWeight dom w (p * M) (s + a * M))) +
        sumL (List.range p) (fun a => -(2 * pI * Ws) * resWeight dom w (p * M) (s + a * M)) +
        sumL (List.range p) (fun _ => Ws * Ws) := by
      rw [← sumL_add, ← sumL_add]; apply sumL_congr; intro a _; rw [hmod a]; grind
    rw [hexp, sumL_mul_left, sumL_mul_left, resWeight_fiber_partition dom w p M s hp hM hs,
        sumL_const, List.length_range]; grind
  rw [sumL_congr (List.range M) _ _ hfib, sumL_mul_left]
  have hsub :
      sumL (List.range M) (fun s =>
        (p : Int) * sumL (List.range p) (fun a => resWeight dom w (p * M) (s + a * M) * resWeight dom w (p * M) (s + a * M)) -
        resWeight dom w M s * resWeight dom w M s) =
      (p : Int) * sumL (List.range M) (fun s => sumL (List.range p) (fun a => resWeight dom w (p * M) (s + a * M) * resWeight dom w (p * M) (s + a * M))) -
      sumL (List.range M) (fun s => resWeight dom w M s * resWeight dom w M s) := by
    have hrew : ∀ s, (p : Int) * sumL (List.range p) (fun a => resWeight dom w (p * M) (s + a * M) * resWeight dom w (p * M) (s + a * M)) -
        resWeight dom w M s * resWeight dom w M s =
        (p : Int) * sumL (List.range p) (fun a => resWeight dom w (p * M) (s + a * M) * resWeight dom w (p * M) (s + a * M)) +
        ((-1 : Int) * (resWeight dom w M s * resWeight dom w M s)) := fun _ => by omega
    rw [sumL_congr (List.range M) _ _ (fun s _ => hrew s), sumL_add, sumL_mul_left, sumL_mul_left]; omega
  rw [hsub, Int.natCast_mul]; grind

theorem primePow_refl_centered (dom : List Nat) (w : Nat → Int) (p M N : Nat)
    (hp : 0 < p) (hM : 0 < M) :
    (p : Int) * primePowReflEnergy dom w p M N =
    (M : Int) * sumL (List.range (p * M)) (fun r =>
      fiberCentered dom w p M r * fiberCentered dom w p M (subMod (p * M) N r)) := by
  have hpM_pos : 0 < p * M := Nat.mul_pos hp hM
  -- Key mod compatibility: `(subMod (p * M) N r) % M = subMod M N (r % M)`!
  have hsub_mod : ∀ r, subMod (p * M) N r % M = subMod M N (r % M) := by
    intro r
    have hadd1 : (r + subMod (p * M) N r) % (p * M) = N % (p * M) := add_subMod_eq (p * M) N r hpM_pos
    have haddM : (r + subMod (p * M) N r) % M = N % M := by
      have hdvd : M ∣ p * M := Nat.dvd_mul_left M p
      rw [← Nat.mod_mod_of_dvd (r + subMod (p * M) N r) hdvd, hadd1, Nat.mod_mod_of_dvd N hdvd]
    have hadd2 : (r + subMod M N (r % M)) % M = N % M := by
      have h1 := add_subMod_eq M N (r % M) hM
      rw [Nat.add_mod, Nat.mod_eq_of_lt (subMod_lt M N (r % M) hM), h1]
    have hlt1 : subMod (p * M) N r % M < M := Nat.mod_lt _ hM
    have hlt2 : subMod M N (r % M) < M := subMod_lt M N (r % M) hM
    have hcancel : ∀ a b, a < M → b < M → (r + a) % M = (r + b) % M → a = b := by
      intro a b ha hb heq
      have hsub : ∀ x, x < M → ((r + x) + (M - r % M)) % M = x := by
        intro x hx
        have hlt : r % M < M := Nat.mod_lt r hM
        have hdiv := Nat.div_add_mod r M
        have h1 : r + x + (M - r % M) = x + M * (r / M) + M := by omega
        rw [h1, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have hA : ((r + a) % M + (M - r % M)) % M = a := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsub a ha
      have hB : ((r + b) % M + (M - r % M)) % M = b := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsub b hb
      rw [← hA, ← hB, heq]
    have hadd1' : (r + subMod (p * M) N r % M) % M = N % M := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, haddM]
    exact hcancel _ _ hlt1 hlt2 (hadd1'.trans hadd2.symm)
  -- Expand the RHS fiber-by-fiber using `sumL_range_mul` and `resWeight_fiber_partition`
  unfold primePowReflEnergy fiberCentered
  have hexp_all :
      sumL (List.range (p * M)) (fun r =>
        ((p : Int) * resWeight dom w (p * M) r - resWeight dom w M (r % M)) *
        ((p : Int) * resWeight dom w (p * M) (subMod (p * M) N r) - resWeight dom w M (subMod (p * M) N r % M))) =
      (p : Int) * (p : Int) * sumL (List.range (p * M)) (fun r => resWeight dom w (p * M) r * resWeight dom w (p * M) (subMod (p * M) N r)) +
      (-(p : Int)) * sumL (List.range (p * M)) (fun r => resWeight dom w (p * M) r * resWeight dom w M (subMod M N (r % M))) +
      (-(p : Int)) * sumL (List.range (p * M)) (fun r => resWeight dom w M (r % M) * resWeight dom w (p * M) (subMod (p * M) N r)) +
      sumL (List.range (p * M)) (fun r => resWeight dom w M (r % M) * resWeight dom w M (subMod M N (r % M))) := by
    rw [← sumL_mul_left, ← sumL_mul_left, ← sumL_mul_left, ← sumL_add, ← sumL_add, ← sumL_add]
    apply sumL_congr; intro r _
    rw [hsub_mod r]; grind
  rw [hexp_all]
  -- Evaluate the 3 lower-level terms via `sumL_range_mul` + `resWeight_fiber_partition`!
  have hT2 :
      sumL (List.range (p * M)) (fun r => resWeight dom w (p * M) r * resWeight dom w M (subMod M N (r % M))) =
      sumL (List.range M) (fun s => resWeight dom w M s * resWeight dom w M (subMod M N s)) := by
    rw [sumL_range_mul p M]
    apply sumL_congr; intro s hs_mem
    have hs : s < M := List.mem_range.mp hs_mem
    have hcongr :
        sumL (List.range p) (fun a => resWeight dom w (p * M) (s + a * M) * resWeight dom w M (subMod M N ((s + a * M) % M))) =
        sumL (List.range p) (fun a => resWeight dom w (p * M) (s + a * M) * resWeight dom w M (subMod M N s)) := by
      apply sumL_congr; intro a _; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
    rw [hcongr, sumL_mul_right, resWeight_fiber_partition dom w p M s hp hM hs]
  have hT3 :
      sumL (List.range (p * M)) (fun r => resWeight dom w M (r % M) * resWeight dom w (p * M) (subMod (p * M) N r)) =
      sumL (List.range M) (fun s => resWeight dom w M s * resWeight dom w M (subMod M N s)) := by
    rw [← sumL_range_reflect (p * M) N hpM_pos
          (fun r => resWeight dom w M (r % M) * resWeight dom w (p * M) (subMod (p * M) N r))]
    have hcongr :
        sumL (List.range (p * M)) (fun r => resWeight dom w M (subMod (p * M) N r % M) *
          resWeight dom w (p * M) (subMod (p * M) N (subMod (p * M) N r))) =
        sumL (List.range (p * M)) (fun r => resWeight dom w (p * M) r * resWeight dom w M (subMod M N (r % M))) := by
      apply sumL_congr; intro r hr
      rw [hsub_mod r, subMod_involutive (p * M) N r hpM_pos (List.mem_range.mp hr), Int.mul_comm]
    rw [hcongr, hT2]
  have hT4 :
      sumL (List.range (p * M)) (fun r => resWeight dom w M (r % M) * resWeight dom w M (subMod M N (r % M))) =
      (p : Int) * sumL (List.range M) (fun s => resWeight dom w M s * resWeight dom w M (subMod M N s)) := by
    rw [sumL_range_mul p M, ← sumL_mul_left]
    apply sumL_congr; intro s hs_mem
    have hs : s < M := List.mem_range.mp hs_mem
    have hcongr :
        sumL (List.range p) (fun a => resWeight dom w M ((s + a * M) % M) * resWeight dom w M (subMod M N ((s + a * M) % M))) =
        sumL (List.range p) (fun _ => resWeight dom w M s * resWeight dom w M (subMod M N s)) := by
      apply sumL_congr; intro a _; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
    rw [hcongr, sumL_const, List.length_range]
  rw [hT2, hT3, hT4, Int.natCast_mul]
  grind

/-- **Card 10B Main Theorem 3 — Universal Prime-Power `p^k` Reflection–Difference Domination**:
    For ANY `p > 0`, `M > 0` (in particular `M = p^(k-1)` for EVERY prime power `p^k`, `k ≥ 1`),
    ANY domain `dom`, ANY weights `w`, and ANY target `N`:
      `R_{p, M}(w, N)² ≤ E_{p, M}(w)²` AND `-E_{p, M}(w) ≤ R_{p, M}(w, N) ≤ E_{p, M}(w)`! -/
theorem primePow_reflected_le_diff_energy (dom : List Nat) (w : Nat → Int) (p M N : Nat)
    (hp : 0 < p) (hM : 0 < M) :
    primePowReflEnergy dom w p M N * primePowReflEnergy dom w p M N ≤
      primePowDiffEnergy dom w p M * primePowDiffEnergy dom w p M ∧
    -primePowDiffEnergy dom w p M ≤ primePowReflEnergy dom w p M N ∧
    primePowReflEnergy dom w p M N ≤ primePowDiffEnergy dom w p M := by
  have hpM_pos : 0 < p * M := Nat.mul_pos hp hM
  have hpI_pos : 0 < (p : Int) := by omega
  have hMI_pos : 0 < (M : Int) := by omega
  have hcs := cauchy_schwarz_list (List.range (p * M))
    (fun r => fiberCentered dom w p M r)
    (fun r => fiberCentered dom w p M (subMod (p * M) N r))
  rw [sumL_range_reflect (p * M) N hpM_pos (fun r => fiberCentered dom w p M r * fiberCentered dom w p M r)] at hcs
  have hR_eq := primePow_refl_centered dom w p M N hp hM
  have hE_eq := primePow_diff_centered dom w p M hp hM
  have hM2_nn : 0 ≤ (M : Int) * (M : Int) := Int.mul_nonneg (by omega) (by omega)
  have hcs_M := Int.mul_le_mul_of_nonneg_left hcs hM2_nn
  have hscaled :
      ((p : Int) * (p : Int)) * (primePowReflEnergy dom w p M N * primePowReflEnergy dom w p M N) ≤
      ((p : Int) * (p : Int)) * (primePowDiffEnergy dom w p M * primePowDiffEnergy dom w p M) := by
    have hL : ((p : Int) * (p : Int)) * (primePowReflEnergy dom w p M N * primePowReflEnergy dom w p M N) =
        ((p : Int) * primePowReflEnergy dom w p M N) * ((p : Int) * primePowReflEnergy dom w p M N) := by grind
    have hR : ((p : Int) * (p : Int)) * (primePowDiffEnergy dom w p M * primePowDiffEnergy dom w p M) =
        ((p : Int) * primePowDiffEnergy dom w p M) * ((p : Int) * primePowDiffEnergy dom w p M) := by grind
    rw [hL, hR, hR_eq, hE_eq]
    have hL2 : ((M : Int) * sumL (List.range (p * M)) (fun r => fiberCentered dom w p M r * fiberCentered dom w p M (subMod (p * M) N r))) *
        ((M : Int) * sumL (List.range (p * M)) (fun r => fiberCentered dom w p M r * fiberCentered dom w p M (subMod (p * M) N r))) =
        ((M : Int) * (M : Int)) * (sumL (List.range (p * M)) (fun r => fiberCentered dom w p M r * fiberCentered dom w p M (subMod (p * M) N r)) *
          sumL (List.range (p * M)) (fun r => fiberCentered dom w p M r * fiberCentered dom w p M (subMod (p * M) N r))) := by grind
    have hR2 : ((M : Int) * sumL (List.range (p * M)) (fun r => fiberCentered dom w p M r * fiberCentered dom w p M r)) *
        ((M : Int) * sumL (List.range (p * M)) (fun r => fiberCentered dom w p M r * fiberCentered dom w p M r)) =
        ((M : Int) * (M : Int)) * (sumL (List.range (p * M)) (fun r => fiberCentered dom w p M r * fiberCentered dom w p M r) *
          sumL (List.range (p * M)) (fun r => fiberCentered dom w p M r * fiberCentered dom w p M r)) := by grind
    omega
  have hp2_pos : 0 < (p : Int) * (p : Int) := Int.mul_pos hpI_pos hpI_pos
  have hsq : primePowReflEnergy dom w p M N * primePowReflEnergy dom w p M N ≤
      primePowDiffEnergy dom w p M * primePowDiffEnergy dom w p M := by
    by_cases h : primePowReflEnergy dom w p M N * primePowReflEnergy dom w p M N ≤
        primePowDiffEnergy dom w p M * primePowDiffEnergy dom w p M
    · exact h
    · have hmul := Int.mul_pos hp2_pos (by omega : 0 < primePowReflEnergy dom w p M N * primePowReflEnergy dom w p M N -
        primePowDiffEnergy dom w p M * primePowDiffEnergy dom w p M)
      rw [Int.mul_sub] at hmul; omega
  have hE_nn : 0 ≤ primePowDiffEnergy dom w p M := by
    have hnn : 0 ≤ (M : Int) * sumL (List.range (p * M)) (fun r => fiberCentered dom w p M r * fiberCentered dom w p M r) :=
      Int.mul_nonneg (by omega) (sumL_nonneg _ _ (fun _ _ => int_sq_nonneg _))
    by_cases h : 0 ≤ primePowDiffEnergy dom w p M
    · exact h
    · have hmul := Int.mul_pos hpI_pos (by omega : 0 < -primePowDiffEnergy dom w p M)
      rw [Int.mul_neg] at hmul; omega
  have hlo : -primePowDiffEnergy dom w p M ≤ primePowReflEnergy dom w p M N := by
    by_cases h : -primePowDiffEnergy dom w p M ≤ primePowReflEnergy dom w p M N
    · exact h
    · have hgt : primePowDiffEnergy dom w p M < -primePowReflEnergy dom w p M N := by omega
      have hposR : 0 < -primePowReflEnergy dom w p M N := by omega
      have h1 := Int.mul_le_mul_of_nonneg_left (by omega : primePowDiffEnergy dom w p M ≤ -primePowReflEnergy dom w p M N) hE_nn
      have h2 := Int.mul_lt_mul_of_pos_right hgt hposR
      rw [Int.neg_mul_neg] at h2; omega
  have hhi : primePowReflEnergy dom w p M N ≤ primePowDiffEnergy dom w p M := by
    by_cases h : primePowReflEnergy dom w p M N ≤ primePowDiffEnergy dom w p M
    · exact h
    · have hgt : primePowDiffEnergy dom w p M < primePowReflEnergy dom w p M N := by omega
      have hposR : 0 < primePowReflEnergy dom w p M N := by omega
      have h1 := Int.mul_le_mul_of_nonneg_left (by omega : primePowDiffEnergy dom w p M ≤ primePowReflEnergy dom w p M N) hE_nn
      have h2 := Int.mul_lt_mul_of_pos_right hgt hposR
      omega
  exact ⟨hsq, hlo, hhi⟩

/-! ### 3. Zero-Axiom Kernel Witness Demo -/

theorem reflected_decomp_demo :
    -- Non-uniform mod-5 profile `[0, 5, 10, 1, 1, 2, 3]` at `N = 11` (`11 % 5 = 1 ≠ 0`):
    -- `W(5,0)=3, W(5,1)=2, W(5,2)=1, W(5,3)=1, W(5,4)=0`, `S_unit=4, D=8, u_perp(1)=4 ≠ 0`!
    let dom : List Nat := [0, 5, 10, 1, 1, 2, 3]
    let w : Nat → Int := fun _ => 1
    let D := zeroExcess dom w 5
    unitFluct dom w 5 1 = 4 ∧
    16 * reflEnergyPrime dom w 5 11 =
      -(D * D) + 2 * 5 * D * unitFluct dom w 5 1 +
      5 * sumL (List.range 5) (fun r => unitFluct dom w 5 r * unitFluct dom w 5 (subMod 5 11 r)) ∧
    -- Prime-power `3² = 9` domination (`p = 3, M = 3`)
    -primePowDiffEnergy dom w 3 3 ≤ primePowReflEnergy dom w 3 3 11 ∧
    primePowReflEnergy dom w 3 3 11 ≤ primePowDiffEnergy dom w 3 3 := by
  decide

end GXMath.Unified.ReflectedDecomp

#print axioms GXMath.Unified.ReflectedDecomp.diff_energy_pythagorean
#print axioms GXMath.Unified.ReflectedDecomp.reflected_energy_exact_decomp
#print axioms GXMath.Unified.ReflectedDecomp.primePow_reflected_le_diff_energy
#print axioms GXMath.Unified.ReflectedDecomp.reflected_decomp_demo
