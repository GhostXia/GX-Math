/-
  unified/ReflectedRamanujanEnergy.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  **ATG-Level Card 10 for `GX-Math/unified/` —
  Reflected Goldbach Ramanujan Energy, Reflection–Difference Domination &
  Exact Unit-Uniform Singular-Series Ratio Law**:

  Distilled directly from Mode-E1 Round 3 spectral anatomy of the Frontier Type-II `(3,3)`
  signed quaternary convolution (`a₁ b₁ + a₂ b₂ = N`, 1,400x cancellation), where
  `R_p(τ_μ, N) / E_p(τ_μ)` hit `+1` for `p ∣ N` and `-1 / (p - 1)` for `p ∤ N`!

  Four Unconditional Main Theorems (100% pure `Int`, zero complex numbers):
  1. **Exact Reflected Ramanujan Energy Identity (`reflected_ramanujan_energy_identity`)**:
     For EVERY modulus `q > 0`, ANY domain `dom`, ANY weights `w`, and ANY target `N`:
       `R_q(w, N) := ∑_{x, y ∈ dom} w(x) w(y) c_q(x + y - N)
                   = ∑_{d ∣ q} d * μ(q / d) * ∑_{r < d} W(d, r) * W(d, subMod d N r)`.
  2. **Exact Prime-Modulus Centered Reflection Identity (`reflected_energy_prime_centered`)**:
     For EVERY prime `p`:
       `p * R_p(w, N) = ∑_{r < p} c_w(r) * c_w(subMod p N r)`,
     where `c_w(r) = p * W(p, r) - W_tot`.
  3. **Universal Reflection–Difference Energy Domination (`reflected_energy_le_diff_energy`)**:
     For EVERY prime `p`, ANY domain `dom`, ANY weights `w`, and ANY target `N`:
       `R_p(w, N)² ≤ E_p(w)²` AND `-E_p(w) ≤ R_p(w, N) ≤ E_p(w)`!
     Caps the worst-case one-sided negative flip of Goldbach reflection energy by the
     nonnegative difference energy `E_p(w)`.
  4. **Exact Unit-Uniform Singular-Series Ratio Law (`reflected_energy_unit_uniform_law`)**:
     If `w` is uniform on nonzero residue classes mod `p` (`∀ r, 0 < r → r < p → W(p, r) = U`)
     with excess `Δ = W(p, 0) - U`, then:
     - `E_p(w) = (p - 1) * Δ²`;
     - If `p ∣ N`: `R_p(w, N) = (p - 1) * Δ² = E_p(w)`;
     - If `¬(p ∣ N)`: `R_p(w, N) = -Δ²`, hence `(p - 1) * R_p(w, N) = -E_p(w)`!
  5. **Zero-Axiom Kernel Witness (`reflected_ramanujan_demo`)**:
     Verifies both the domination bound and the exact `+1` / `-1/(p-1)` ratio law with 0 axioms.
-/

namespace GXMath.Unified.ReflectedRamanujan

/-! ### 0. Self-Contained List Sum, Modular Subtraction, Möbius, and Cauchy-Schwarz -/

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

/-- Modular subtraction `(N - r) mod d`. -/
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
  -- Both `r` and `subMod d N (subMod d N r)` are `< d` and have the same sum mod `d` with `s`
  have hs_lt : subMod d N r < d := subMod_lt d N r hd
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

private theorem mu_succ_succ (k : Nat) :
    mu (k + 2) = - sumL (List.range (k + 2)) (fun d => if d > 0 ∧ (k + 2) % d = 0 then mu d else 0) := by
  unfold mu; simp only [muAux]; congr 1
  apply sumL_congr; intro d hd
  have hdk : d < k + 2 := List.mem_range.mp hd
  split
  · exact muAux_eq_of_lt d (k + 2) (d + 1) (by omega) (by omega)
  · rfl

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 1 < d → d < p → p % d ≠ 0

theorem mu_prime (p : Nat) (hp : IsPrime p) : mu p = -1 := by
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
          · have hne := hnodiv d (by omega) hdk
            simp [hd1, hne]
      rw [hrew, sumL_range_ite_eq (k + 2) 1 h1lt (fun _ => mu 1)]
      decide

/-! ### 1. Reflected Ramanujan Energy & Difference Energy Definitions -/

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

/-- Reflected Ramanujan sum `c_q(x + y - N)`:
    `∑_{d ∣ q, (x + y) % d = N % d} d * μ(q / d)`. -/
def ramanujanSumRefl (q N x y : Nat) : Int :=
  sumL (List.range (q + 1)) (fun d =>
    if d > 0 ∧ q % d = 0 ∧ (x + y) % d = N % d then (d : Int) * mu (q / d) else 0)

/-- Reflected Goldbach Ramanujan energy `R_q(dom, w, N) = ∑_{x,y} w(x) w(y) c_q(x + y - N)`. -/
def reflectedEnergy (dom : List Nat) (w : Nat → Int) (q N : Nat) : Int :=
  sumL dom (fun x => sumL dom (fun y => w x * w y * ramanujanSumRefl q N x y))

/-- Prime-modulus difference Ramanujan energy `E_p(dom, w) = p ∑ W(p, r)² - W_tot²`. -/
def diffEnergyPrime (dom : List Nat) (w : Nat → Int) (p : Nat) : Int :=
  (p : Int) * sumL (List.range p) (fun r => resWeight dom w p r * resWeight dom w p r) -
  sumL dom w * sumL dom w

/-- Centered residue profile `c_w(r) = p * W(p, r) - W_tot`. -/
def centeredRes (dom : List Nat) (w : Nat → Int) (p r : Nat) : Int :=
  (p : Int) * resWeight dom w p r - sumL dom w

/-- Modular reflected collision count `∑_{x,y ∈ dom, (x+y)%d = N%d} w(x) w(y) = ∑_{r<d} W(d,r) W(d, subMod d N r)`. -/
theorem modRefl_eq_resClass_conv (dom : List Nat) (w : Nat → Int) (d N : Nat) (hd : 0 < d) :
    sumL dom (fun x => sumL dom (fun y => if (x + y) % d = N % d then w x * w y else 0)) =
    sumL (List.range d) (fun r => resWeight dom w d r * resWeight dom w d (subMod d N r)) := by
  unfold resWeight
  have hexp :
      sumL (List.range d) (fun r =>
        sumL dom (fun x => if x % d = r then w x else 0) *
        sumL dom (fun y => if y % d = subMod d N r then w y else 0)) =
      sumL dom (fun x => sumL dom (fun y =>
        sumL (List.range d) (fun r =>
          if x % d = r then (if y % d = subMod d N r then w x * w y else 0) else 0))) := by
    have h1 :
        sumL (List.range d) (fun r =>
          sumL dom (fun x => if x % d = r then w x else 0) *
          sumL dom (fun y => if y % d = subMod d N r then w y else 0)) =
        sumL (List.range d) (fun r =>
          sumL dom (fun x => sumL dom (fun y =>
            if x % d = r then (if y % d = subMod d N r then w x * w y else 0) else 0))) := by
      apply sumL_congr; intro r _
      rw [← sumL_mul_right]
      apply sumL_congr; intro x _
      rw [← sumL_mul_left]
      apply sumL_congr; intro y _
      by_cases hx : x % d = r <;> by_cases hy : y % d = subMod d N r <;> simp [hx, hy]
    rw [h1, sumL_comm]
    apply sumL_congr; intro x _
    rw [sumL_comm]
  rw [hexp]
  apply sumL_congr; intro x _
  apply sumL_congr; intro y _
  have hxlt : x % d < d := Nat.mod_lt x hd
  have hylt : y % d < d := Nat.mod_lt y hd
  have hiff : (x + y) % d = N % d ↔ y % d = subMod d N (x % d) := by
    constructor
    · intro h
      have h1 : (x % d + y % d) % d = N % d := by rw [← Nat.add_mod, h]
      have h2 : (x % d + subMod d N (x % d)) % d = N % d := add_subMod_eq d N (x % d) hd
      have hsub : ∀ a, a < d → ((x % d + a) + (d - x % d)) % d = a := by
        intro a ha
        have hsum : x % d + a + (d - x % d) = a + d := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      have hA : ((x % d + y % d) % d + (d - x % d)) % d = y % d := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsub (y % d) hylt
      have hB : ((x % d + subMod d N (x % d)) % d + (d - x % d)) % d = subMod d N (x % d) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsub _ (subMod_lt d N (x % d) hd)
      rw [← hA, ← hB, h1, h2]
    · intro h
      rw [Nat.add_mod, h]
      exact add_subMod_eq d N (x % d) hd
  have hrew :
      sumL (List.range d) (fun r =>
        if x % d = r then (if y % d = subMod d N r then w x * w y else 0) else 0) =
      sumL (List.range d) (fun r =>
        if r = x % d then (if (x + y) % d = N % d then w x * w y else 0) else 0) := by
    apply sumL_congr; intro r _
    by_cases hrx : r = x % d
    · subst hrx
      by_cases hxy : (x + y) % d = N % d
      · have hy := hiff.mp hxy; simp [hxy, hy]
      · have hny : y % d ≠ subMod d N (x % d) := fun hy => hxy (hiff.mpr hy)
        simp [hxy, hny]
    · have hxr : x % d ≠ r := fun h => hrx h.symm
      simp [hrx, hxr]
  rw [hrew, sumL_range_ite_eq d (x % d) hxlt]

/-- **Card 10 Main Theorem 1 — Exact Reflected Ramanujan Energy Identity**:
    For EVERY `q > 0`, ANY domain `dom`, ANY weights `w`, and ANY target `N`:
      `R_q(w, N) = ∑_{d ∣ q} d * μ(q / d) * ∑_{r < d} W(d, r) * W(d, subMod d N r)`. -/
theorem reflected_ramanujan_energy_identity (dom : List Nat) (w : Nat → Int) (q N : Nat) :
    reflectedEnergy dom w q N =
    sumL (List.range (q + 1)) (fun d =>
      if d > 0 ∧ q % d = 0 then
        (d : Int) * mu (q / d) *
          sumL (List.range d) (fun r => resWeight dom w d r * resWeight dom w d (subMod d N r))
      else 0) := by
  unfold reflectedEnergy ramanujanSumRefl
  have h1 :
      sumL dom (fun x => sumL dom (fun y =>
        w x * w y * sumL (List.range (q + 1)) (fun d =>
          if d > 0 ∧ q % d = 0 ∧ (x + y) % d = N % d then (d : Int) * mu (q / d) else 0))) =
      sumL dom (fun x => sumL dom (fun y =>
        sumL (List.range (q + 1)) (fun d =>
          if d > 0 ∧ q % d = 0 then
            (d : Int) * mu (q / d) * (if (x + y) % d = N % d then w x * w y else 0)
          else 0))) := by
    apply sumL_congr; intro x _
    apply sumL_congr; intro y _
    rw [← sumL_mul_left]
    apply sumL_congr; intro d _
    by_cases h1 : d > 0 ∧ q % d = 0
    · by_cases hxy : (x + y) % d = N % d
      · simp [h1.1, h1.2, hxy, Int.mul_comm]
      · simp [h1.1, h1.2, hxy]
    · have hnot : ¬(d > 0 ∧ q % d = 0 ∧ (x + y) % d = N % d) := fun h => h1 ⟨h.1, h.2.1⟩
      simp [h1, hnot]
  rw [h1]
  have hswap :
      sumL dom (fun x => sumL dom (fun y =>
        sumL (List.range (q + 1)) (fun d =>
          if d > 0 ∧ q % d = 0 then
            (d : Int) * mu (q / d) * (if (x + y) % d = N % d then w x * w y else 0)
          else 0))) =
      sumL (List.range (q + 1)) (fun d =>
        sumL dom (fun x => sumL dom (fun y =>
          if d > 0 ∧ q % d = 0 then
            (d : Int) * mu (q / d) * (if (x + y) % d = N % d then w x * w y else 0)
          else 0))) := by
    have h2 :
        sumL dom (fun x => sumL dom (fun y =>
          sumL (List.range (q + 1)) (fun d =>
            if d > 0 ∧ q % d = 0 then
              (d : Int) * mu (q / d) * (if (x + y) % d = N % d then w x * w y else 0)
            else 0))) =
        sumL dom (fun x => sumL (List.range (q + 1)) (fun d =>
          sumL dom (fun y =>
            if d > 0 ∧ q % d = 0 then
              (d : Int) * mu (q / d) * (if (x + y) % d = N % d then w x * w y else 0)
            else 0))) := by
      apply sumL_congr; intro x _; exact sumL_comm dom (List.range (q + 1)) _
    rw [h2, sumL_comm]
  rw [hswap]
  apply sumL_congr; intro d _
  by_cases hcond : d > 0 ∧ q % d = 0
  · simp only [hcond, and_self, ↓reduceIte]
    have hpull :
        sumL dom (fun x => sumL dom (fun y =>
          (d : Int) * mu (q / d) * (if (x + y) % d = N % d then w x * w y else 0))) =
        (d : Int) * mu (q / d) *
          sumL dom (fun x => sumL dom (fun y => if (x + y) % d = N % d then w x * w y else 0)) := by
      rw [← sumL_mul_left]
      apply sumL_congr; intro x _
      exact sumL_mul_left dom ((d : Int) * mu (q / d)) _
    rw [hpull, modRefl_eq_resClass_conv dom w d N hcond.1]
  · simp only [hcond, ite_false]
    rw [sumL_congr dom _ (fun _ => 0)]
    · exact sumL_zero _
    · intro x _; exact sumL_zero _

/-! ### 2. Prime-Modulus Reflected Energy & Reflection–Difference Domination -/

theorem reflected_energy_prime_eq (dom : List Nat) (w : Nat → Int) (p N : Nat) (hp : IsPrime p) :
    reflectedEnergy dom w p N =
    (p : Int) * sumL (List.range p) (fun r => resWeight dom w p r * resWeight dom w p (subMod p N r)) -
    sumL dom w * sumL dom w := by
  rw [reflected_ramanujan_energy_identity]
  rcases hp with ⟨hp2, hnodiv⟩
  rw [List.range_succ, sumL_append, sumL_cons, sumL_nil]
  have hself : p > 0 ∧ p % p = 0 := ⟨by omega, Nat.mod_self p⟩
  simp only [hself, and_self, ↓reduceIte, Nat.div_self (by omega : 0 < p)]
  have hmu1 : mu 1 = 1 := by decide
  rw [hmu1, Int.mul_one]
  have h1lt : 1 < p := by omega
  have hrew :
      sumL (List.range p) (fun d =>
        if d > 0 ∧ p % d = 0 then
          (d : Int) * mu (p / d) *
            sumL (List.range d) (fun r => resWeight dom w d r * resWeight dom w d (subMod d N r))
        else 0) =
      sumL (List.range p) (fun d =>
        if d = 1 then mu p * (sumL dom w * sumL dom w) else 0) := by
    apply sumL_congr; intro d hd
    have hdp : d < p := List.mem_range.mp hd
    by_cases hd1 : d = 1
    · subst hd1
      simp only [Nat.div_one, Nat.mod_one, Int.natCast_one, Int.one_mul, ite_true]
      have h1gt : 1 > 0 := by omega
      simp only [h1gt, true_and, ↓reduceIte]
      have hr1 : sumL (List.range 1) (fun r => resWeight dom w 1 r * resWeight dom w 1 (subMod 1 N r)) =
          sumL dom w * sumL dom w := by
        simp only [List.range_succ, List.range_zero, List.nil_append, sumL_cons, sumL_nil, subMod, Nat.mod_one]
        have hw1 : resWeight dom w 1 0 = sumL dom w := by
          unfold resWeight; apply sumL_congr; intro x _; simp [Nat.mod_one]
        rw [hw1]; omega
      rw [hr1]
    · by_cases hd0 : d = 0
      · subst hd0; simp
      · have hne := hnodiv d (by omega) hdp
        simp [hd1, hne]
  rw [hrew, sumL_range_ite_eq p 1 h1lt, mu_prime p ⟨hp2, hnodiv⟩]
  omega

/-- **Card 10 Main Theorem 2 — Prime-Modulus Centered Reflection Identity**:
    `p * R_p(w, N) = ∑_{r < p} c_w(r) * c_w(subMod p N r)`. -/
theorem reflected_energy_prime_centered (dom : List Nat) (w : Nat → Int) (p N : Nat) (hp : IsPrime p) :
    (p : Int) * reflectedEnergy dom w p N =
    sumL (List.range p) (fun r => centeredRes dom w p r * centeredRes dom w p (subMod p N r)) := by
  rw [reflected_energy_prime_eq dom w p N hp]
  unfold centeredRes
  have hp_pos : 0 < p := by have := hp.1; omega
  let pI : Int := (p : Int)
  let Wtot := sumL dom w
  have hexp :
      sumL (List.range p) (fun r => (pI * resWeight dom w p r - Wtot) *
                                    (pI * resWeight dom w p (subMod p N r) - Wtot)) =
      sumL (List.range p) (fun r => pI * pI * (resWeight dom w p r * resWeight dom w p (subMod p N r))) +
      sumL (List.range p) (fun r => -(pI * Wtot) * resWeight dom w p r) +
      sumL (List.range p) (fun r => -(pI * Wtot) * resWeight dom w p (subMod p N r)) +
      sumL (List.range p) (fun _ => Wtot * Wtot) := by
    rw [← sumL_add, ← sumL_add, ← sumL_add]; apply sumL_congr; intro r _; grind
  rw [hexp, sumL_mul_left, sumL_mul_left, sumL_mul_left,
      sumL_range_reflect p N hp_pos (fun r => resWeight dom w p r),
      resWeight_partition dom w p hp_pos, sumL_const, List.length_range]
  grind

theorem diff_energy_prime_centered (dom : List Nat) (w : Nat → Int) (p : Nat) (hp : IsPrime p) :
    (p : Int) * diffEnergyPrime dom w p =
    sumL (List.range p) (fun r => centeredRes dom w p r * centeredRes dom w p r) := by
  unfold diffEnergyPrime centeredRes
  have hp_pos : 0 < p := by have := hp.1; omega
  let pI : Int := (p : Int)
  let Wtot := sumL dom w
  have hexp :
      sumL (List.range p) (fun r => (pI * resWeight dom w p r - Wtot) * (pI * resWeight dom w p r - Wtot)) =
      sumL (List.range p) (fun r => pI * pI * (resWeight dom w p r * resWeight dom w p r)) +
      sumL (List.range p) (fun r => -(2 * pI * Wtot) * resWeight dom w p r) +
      sumL (List.range p) (fun _ => Wtot * Wtot) := by
    rw [← sumL_add, ← sumL_add]; apply sumL_congr; intro r _; grind
  rw [hexp, sumL_mul_left, sumL_mul_left, resWeight_partition dom w p hp_pos, sumL_const, List.length_range]
  grind

/-- **Card 10 Main Theorem 3 — Universal Reflection–Difference Energy Domination**:
    For EVERY prime `p`, ANY domain `dom`, ANY weights `w`, and ANY target `N`:
      `R_p(w, N)² ≤ E_p(w)²` AND `-E_p(w) ≤ R_p(w, N) ≤ E_p(w)`! -/
theorem reflected_energy_le_diff_energy (dom : List Nat) (w : Nat → Int) (p N : Nat) (hp : IsPrime p) :
    reflectedEnergy dom w p N * reflectedEnergy dom w p N ≤
      diffEnergyPrime dom w p * diffEnergyPrime dom w p ∧
    -diffEnergyPrime dom w p ≤ reflectedEnergy dom w p N ∧
    reflectedEnergy dom w p N ≤ diffEnergyPrime dom w p := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hpI_pos : 0 < (p : Int) := by omega
  have hcs := cauchy_schwarz_list (List.range p)
    (fun r => centeredRes dom w p r)
    (fun r => centeredRes dom w p (subMod p N r))
  rw [sumL_range_reflect p N hp_pos (fun r => centeredRes dom w p r * centeredRes dom w p r),
      ← reflected_energy_prime_centered dom w p N hp,
      ← diff_energy_prime_centered dom w p hp] at hcs
  have hscaled :
      ((p : Int) * (p : Int)) * (reflectedEnergy dom w p N * reflectedEnergy dom w p N) ≤
      ((p : Int) * (p : Int)) * (diffEnergyPrime dom w p * diffEnergyPrime dom w p) := by
    have hL : ((p : Int) * reflectedEnergy dom w p N) * ((p : Int) * reflectedEnergy dom w p N) =
        ((p : Int) * (p : Int)) * (reflectedEnergy dom w p N * reflectedEnergy dom w p N) := by grind
    have hR : ((p : Int) * diffEnergyPrime dom w p) * ((p : Int) * diffEnergyPrime dom w p) =
        ((p : Int) * (p : Int)) * (diffEnergyPrime dom w p * diffEnergyPrime dom w p) := by grind
    omega
  have hp2_pos : 0 < (p : Int) * (p : Int) := Int.mul_pos hpI_pos hpI_pos
  have hsq : reflectedEnergy dom w p N * reflectedEnergy dom w p N ≤
      diffEnergyPrime dom w p * diffEnergyPrime dom w p := by
    by_cases h : reflectedEnergy dom w p N * reflectedEnergy dom w p N ≤
        diffEnergyPrime dom w p * diffEnergyPrime dom w p
    · exact h
    · have hlt : 0 < reflectedEnergy dom w p N * reflectedEnergy dom w p N -
          diffEnergyPrime dom w p * diffEnergyPrime dom w p := by omega
      have hmul := Int.mul_pos hp2_pos hlt
      rw [Int.mul_sub] at hmul; omega
  have hE_nn : 0 ≤ diffEnergyPrime dom w p := by
    have h1 := diff_energy_prime_centered dom w p hp
    have hnn : 0 ≤ sumL (List.range p) (fun r => centeredRes dom w p r * centeredRes dom w p r) :=
      sumL_nonneg _ _ (fun _ _ => int_sq_nonneg _)
    by_cases h : 0 ≤ diffEnergyPrime dom w p
    · exact h
    · have hmul := Int.mul_pos hpI_pos (by omega : 0 < -diffEnergyPrime dom w p)
      rw [Int.mul_neg] at hmul; omega
  have hlo : -diffEnergyPrime dom w p ≤ reflectedEnergy dom w p N := by
    by_cases h : -diffEnergyPrime dom w p ≤ reflectedEnergy dom w p N
    · exact h
    · have hgt : diffEnergyPrime dom w p < -reflectedEnergy dom w p N := by omega
      have hmul2 : diffEnergyPrime dom w p * diffEnergyPrime dom w p <
          (-reflectedEnergy dom w p N) * (-reflectedEnergy dom w p N) := by
        have hposR : 0 < -reflectedEnergy dom w p N := by omega
        have h1 : diffEnergyPrime dom w p * diffEnergyPrime dom w p ≤
            diffEnergyPrime dom w p * (-reflectedEnergy dom w p N) :=
          Int.mul_le_mul_of_nonneg_left (by omega) hE_nn
        have h2 : diffEnergyPrime dom w p * (-reflectedEnergy dom w p N) <
            (-reflectedEnergy dom w p N) * (-reflectedEnergy dom w p N) :=
          Int.mul_lt_mul_of_pos_right hgt hposR
        omega
      rw [Int.neg_mul_neg] at hmul2; omega
  have hhi : reflectedEnergy dom w p N ≤ diffEnergyPrime dom w p := by
    by_cases h : reflectedEnergy dom w p N ≤ diffEnergyPrime dom w p
    · exact h
    · have hgt : diffEnergyPrime dom w p < reflectedEnergy dom w p N := by omega
      have hposR : 0 < reflectedEnergy dom w p N := by omega
      have h1 : diffEnergyPrime dom w p * diffEnergyPrime dom w p ≤
          diffEnergyPrime dom w p * reflectedEnergy dom w p N :=
        Int.mul_le_mul_of_nonneg_left (by omega) hE_nn
      have h2 : diffEnergyPrime dom w p * reflectedEnergy dom w p N <
          reflectedEnergy dom w p N * reflectedEnergy dom w p N :=
        Int.mul_lt_mul_of_pos_right hgt hposR
      omega
  exact ⟨hsq, hlo, hhi⟩

/-! ### 3. Card 10 Main Theorem 4: Exact Unit-Uniform Singular-Series Ratio Law (`+1` vs `-1/(p-1)`) -/

/-- **Card 10 Main Theorem 4 — Exact Unit-Uniform Singular-Series Ratio Law**:
    If `w` is uniform on all nonzero residue classes mod `p` (`∀ r, 0 < r → r < p → W(p, r) = U`)
    with excess `Δ = W(p, 0) - U`:
    1. `E_p(w) = ((p : Int) - 1) * Δ * Δ`;
    2. If `N % p = 0`: `R_p(w, N) = E_p(w)`;
    3. If `N % p ≠ 0`: `R_p(w, N) = -(Δ * Δ)`, hence `((p : Int) - 1) * R_p(w, N) = -E_p(w)`! -/
theorem reflected_energy_unit_uniform_law (dom : List Nat) (w : Nat → Int) (p N : Nat) (U : Int)
    (hp : IsPrime p) (hunif : ∀ r, 0 < r → r < p → resWeight dom w p r = U) :
    let Δ := resWeight dom w p 0 - U
    diffEnergyPrime dom w p = ((p : Int) - 1) * (Δ * Δ) ∧
    (N % p = 0 → reflectedEnergy dom w p N = diffEnergyPrime dom w p) ∧
    (N % p ≠ 0 → reflectedEnergy dom w p N = -(Δ * Δ) ∧
                 ((p : Int) - 1) * reflectedEnergy dom w p N = -diffEnergyPrime dom w p) := by
  intro Δ
  have hp_pos : 0 < p := by have := hp.1; omega
  have hpI_pos : 0 < (p : Int) := by omega
  -- Total weight `W_tot = W(p, 0) + (p - 1) * U`
  have hWtot : sumL dom w = resWeight dom w p 0 + ((p : Int) - 1) * U := by
    rw [← resWeight_partition dom w p hp_pos]
    have hsplit : sumL (List.range p) (fun r => resWeight dom w p r) =
        sumL (List.range p) (fun r => if r = 0 then resWeight dom w p 0 - U else 0) +
        sumL (List.range p) (fun _ => U) := by
      rw [← sumL_add]
      apply sumL_congr; intro r hr
      have hr_lt : r < p := List.mem_range.mp hr
      by_cases h0 : r = 0
      · subst h0; simp
      · simp only [h0, ite_false, Int.zero_add]; exact hunif r (by omega) hr_lt
    rw [hsplit, sumL_range_ite_eq p 0 hp_pos, sumL_const, List.length_range]
    grind
  -- Centered profile: `c_w(0) = (p - 1) * Δ`, `c_w(r) = -Δ` for `0 < r < p`!
  have hc0 : centeredRes dom w p 0 = ((p : Int) - 1) * Δ := by
    unfold centeredRes; rw [hWtot]; dsimp [Δ]; grind
  have hcr : ∀ r, 0 < r → r < p → centeredRes dom w p r = -Δ := by
    intro r hr1 hr2
    unfold centeredRes; rw [hunif r hr1 hr2, hWtot]; dsimp [Δ]; grind
  -- Helper: cancel positive `(p : Int) * A = (p : Int) * B → A = B`
  have cancel_p : ∀ A B : Int, (p : Int) * A = (p : Int) * B → A = B := by
    intro A B h
    have h0 : (p : Int) * (A - B) = 0 := by rw [Int.mul_sub]; omega
    rcases Int.mul_eq_zero.mp h0 with hp0 | hab0
    · omega
    · omega
  -- (1) Difference energy `E_p(w) = (p - 1) * Δ²`
  have hE : diffEnergyPrime dom w p = ((p : Int) - 1) * (Δ * Δ) := by
    apply cancel_p
    rw [diff_energy_prime_centered dom w p hp]
    have hsum :
        sumL (List.range p) (fun r => centeredRes dom w p r * centeredRes dom w p r) =
        sumL (List.range p) (fun r => if r = 0 then (((p : Int) - 1) * ((p : Int) - 1) - 1) * (Δ * Δ) else 0) +
        sumL (List.range p) (fun _ => Δ * Δ) := by
      rw [← sumL_add]
      apply sumL_congr; intro r hr
      have hr_lt : r < p := List.mem_range.mp hr
      by_cases h0 : r = 0
      · subst h0; simp only [ite_true]; rw [hc0]; grind
      · simp only [h0, ite_false, Int.zero_add]; rw [hcr r (by omega) hr_lt, Int.neg_mul_neg]
    rw [hsum, sumL_range_ite_eq p 0 hp_pos, sumL_const, List.length_range]
    grind
  refine ⟨hE, ?_, ?_⟩
  · -- (2) `N % p = 0`: `subMod p N 0 = 0`, and `subMod p N r ≠ 0` for `0 < r < p`
    intro hN0
    apply cancel_p
    rw [reflected_energy_prime_centered dom w p N hp, diff_energy_prime_centered dom w p hp]
    apply sumL_congr; intro r hr
    have hr_lt : r < p := List.mem_range.mp hr
    by_cases h0 : r = 0
    · subst h0
      have hs0 : subMod p N 0 = 0 := by
        unfold subMod; simp [Nat.zero_mod, Nat.add_mod_right, hN0]
      rw [hs0]
    · have hs_ne0 : subMod p N r ≠ 0 := by
        intro heq
        have hback := subMod_involutive p N r hp_pos hr_lt
        rw [heq] at hback
        have hs0 : subMod p N 0 = 0 := by
          unfold subMod; simp [Nat.zero_mod, Nat.add_mod_right, hN0]
        rw [hs0] at hback; exact h0 hback.symm
      rw [hcr r (by omega) hr_lt, hcr (subMod p N r) (by omega) (subMod_lt p N r hp_pos)]
  · -- (3) `N % p ≠ 0`: `subMod p N 0 = N % p ≠ 0` and `subMod p N (N % p) = 0`!
    intro hNne0
    have hR : reflectedEnergy dom w p N = -(Δ * Δ) := by
      apply cancel_p
      rw [reflected_energy_prime_centered dom w p N hp]
      have hNlt : N % p < p := Nat.mod_lt N hp_pos
      have hs0 : subMod p N 0 = N % p := by
        unfold subMod; simp [Nat.zero_mod, Nat.add_mod_right]
      have hsN : subMod p N (N % p) = 0 := by
        have hback := subMod_involutive p N 0 hp_pos hp_pos
        rw [hs0] at hback; exact hback
      have hsum :
          sumL (List.range p) (fun r => centeredRes dom w p r * centeredRes dom w p (subMod p N r)) =
          sumL (List.range p) (fun r => if r = 0 then -((p : Int) * (Δ * Δ)) else 0) +
          sumL (List.range p) (fun r => if r = N % p then -((p : Int) * (Δ * Δ)) else 0) +
          sumL (List.range p) (fun _ => Δ * Δ) := by
        rw [← sumL_add, ← sumL_add]
        apply sumL_congr; intro r hr
        have hr_lt : r < p := List.mem_range.mp hr
        by_cases h0 : r = 0
        · subst h0
          have h0ne : (0 : Nat) ≠ N % p := fun h => hNne0 h.symm
          simp only [ite_true, h0ne, ite_false, Int.add_zero]
          rw [hs0, hc0, hcr (N % p) (by omega) hNlt]; grind
        · by_cases hN : r = N % p
          · subst hN
            simp only [h0, ite_false, ite_true, Int.zero_add]
            rw [hsN, hc0, hcr (N % p) (by omega) hNlt]; grind
          · simp only [h0, hN, ite_false, Int.zero_add]
            have hsr_ne0 : subMod p N r ≠ 0 := by
              intro heq
              have hback := subMod_involutive p N r hp_pos hr_lt
              rw [heq, hs0] at hback; exact hN hback.symm
            rw [hcr r (by omega) hr_lt, hcr (subMod p N r) (by omega) (subMod_lt p N r hp_pos),
                Int.neg_mul_neg]
      rw [hsum, sumL_range_ite_eq p 0 hp_pos, sumL_range_ite_eq p (N % p) hNlt,
          sumL_const, List.length_range]
      grind
    exact ⟨hR, by rw [hR, hE]; grind⟩

/-! ### 4. Zero-Axiom Kernel Witness Demo -/

theorem reflected_ramanujan_demo :
    -- Unit-uniform weight on mod 5: `W(5,0) = 3`, `W(5,1..4) = 1` (`Δ = 2`, `E_5 = 4 * 4 = 16`)
    let dom : List Nat := [0, 5, 10, 1, 2, 3, 4]
    let w : Nat → Int := fun _ => 1
    diffEnergyPrime dom w 5 = 16 ∧
    reflectedEnergy dom w 5 10 = 16 ∧
    reflectedEnergy dom w 5 12 = -4 ∧
    4 * reflectedEnergy dom w 5 12 = -diffEnergyPrime dom w 5 := by
  decide

end GXMath.Unified.ReflectedRamanujan

#print axioms GXMath.Unified.ReflectedRamanujan.reflected_ramanujan_energy_identity
#print axioms GXMath.Unified.ReflectedRamanujan.reflected_energy_prime_centered
#print axioms GXMath.Unified.ReflectedRamanujan.reflected_energy_le_diff_energy
#print axioms GXMath.Unified.ReflectedRamanujan.reflected_energy_unit_uniform_law
#print axioms GXMath.Unified.ReflectedRamanujan.reflected_ramanujan_demo
