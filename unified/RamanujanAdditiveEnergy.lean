/-
  unified/RamanujanAdditiveEnergy.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  **ATG-Level Card 4 for `GX-Math/unified/` —
  Additive-Multiplicative Ramanujan Energy Coupling**:
  Distilled directly from `ProofMesh :: qdz960_signed_collisions` (where signed Möbius
  Ramanujan collisions exhibit 12,000x cancellation over triangle-inequality bounds).

  Four Unconditional Main Theorems (100% pure `Int`, zero complex numbers):
  1. **Modular Residue-Class `L²` Energy (`modEnergy_eq_resClass_sq_sum`)**:
     For any `d > 0`, finite domain `dom : List Nat`, and weights `w : Nat → Int`:
       `∑_{x, y ∈ dom, x ≡ y (mod d)} w(x) w(y) = ∑_{r < d} (∑_{x ∈ dom, x ≡ r (mod d)} w(x))²`.
  2. **Exact Ramanujan Additive-Energy Identity (`ramanujan_additive_energy_identity`)**:
     For EVERY modulus `q > 0`:
       `∑_{x, y ∈ dom} w(x) w(y) c_q(x - y) = ∑_{d ∣ q} d * μ(q / d) * ∑_{r < d} W(d, r)²`.
  3. **Exact Prime-Modulus Variance & Non-Negativity (`ramanujan_energy_prime_nonneg`)**:
     For EVERY prime `p`:
       `p * ∑_{x, y ∈ dom} w(x) w(y) c_p(x - y) = ∑_{r < p} (p * W(p, r) - W_tot)² ≥ 0`,
     hence `0 ≤ ∑_{x, y ∈ dom} w(x) w(y) c_p(x - y)` unconditionally!
  4. **Exact Off-Diagonal Signed-Collision Decomposition (`ramanujan_offdiag_collision_split`)**:
     Separates the diagonal `x = y` (mass `φ(q) * ∑ w(x)²`) from the off-diagonal signed
     collisions `x ≠ y`, giving the exact `qdz960` spectral-energy decomposition.
  5. **Zero-Axiom Binary-Power Demo (`ramanujan_energy_binary_demo`)**:
     Kernel-verifies the identity on the lacunary set `{2, 4, 8, 16}` at `q = 3, 5, 6`.
-/

namespace GXMath.Unified.RamanujanEnergy

/-! ### 0. Self-Contained List Sum, Möbius Function, and Primality -/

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

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h1 : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    have h2 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

/-- Fuel-reducible computable Möbius function `mu`. -/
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

/-! ### 1. Modular Residue-Class `L²` Energy & Ramanujan Additive-Energy Identity -/

/-- Exact integer Ramanujan sum `c_q(x - y)` via Kluyver-Möbius formula:
    `c_q(x - y) = ∑_{1 ≤ d ≤ q, d ∣ q ∧ x ≡ y (mod d)} d * μ(q / d)`. -/
def ramanujanDiff (q x y : Nat) : Int :=
  sumL (List.range (q + 1)) (fun d =>
    if d > 0 ∧ q % d = 0 ∧ x % d = y % d then (d : Int) * mu (q / d) else 0)

/-- Euler totient `φ(q) = c_q(0) = ∑_{d ∣ q} d * μ(q / d)`. -/
def totient (q : Nat) : Int :=
  sumL (List.range (q + 1)) (fun d =>
    if d > 0 ∧ q % d = 0 then (d : Int) * mu (q / d) else 0)

theorem ramanujanDiff_self (q x : Nat) : ramanujanDiff q x x = totient q := by
  unfold ramanujanDiff totient
  apply sumL_congr; intro d _
  simp

/-- Weighted residue-class sum `W(d, r) = ∑_{x ∈ dom, x % d = r} w(x)`. -/
def resWeight (dom : List Nat) (w : Nat → Int) (d r : Nat) : Int :=
  sumL dom (fun x => if x % d = r then w x else 0)

/-- Modular `L²` collision energy `E_d(dom, w) = ∑_{x, y ∈ dom, x % d = y % d} w(x) w(y)`. -/
def modEnergy (dom : List Nat) (w : Nat → Int) (d : Nat) : Int :=
  sumL dom (fun x => sumL dom (fun y => if x % d = y % d then w x * w y else 0))

/-- **Main Theorem 1 — Modular Collision Energy = Sum of Squared Residue-Class Weights**:
    For every `d > 0`, `modEnergy dom w d = ∑_{r < d} (resWeight dom w d r)²`. -/
theorem modEnergy_eq_resClass_sq_sum (dom : List Nat) (w : Nat → Int) (d : Nat) (hd : 0 < d) :
    modEnergy dom w d = sumL (List.range d) (fun r => resWeight dom w d r * resWeight dom w d r) := by
  unfold modEnergy resWeight
  have hexp :
      sumL (List.range d) (fun r =>
        sumL dom (fun x => if x % d = r then w x else 0) *
        sumL dom (fun y => if y % d = r then w y else 0)) =
      sumL dom (fun x => sumL dom (fun y =>
        sumL (List.range d) (fun r =>
          if x % d = r then (if y % d = r then w x * w y else 0) else 0))) := by
    have h1 :
        sumL (List.range d) (fun r =>
          sumL dom (fun x => if x % d = r then w x else 0) *
          sumL dom (fun y => if y % d = r then w y else 0)) =
        sumL (List.range d) (fun r =>
          sumL dom (fun x => sumL dom (fun y =>
            if x % d = r then (if y % d = r then w x * w y else 0) else 0))) := by
      apply sumL_congr; intro r _
      rw [← sumL_mul_right]
      apply sumL_congr; intro x _
      rw [← sumL_mul_left]
      apply sumL_congr; intro y _
      by_cases hx : x % d = r <;> by_cases hy : y % d = r <;> simp [hx, hy]
    rw [h1, sumL_comm]
    apply sumL_congr; intro x _
    rw [sumL_comm]
  rw [hexp]
  apply sumL_congr; intro x _
  apply sumL_congr; intro y _
  have hxlt : x % d < d := Nat.mod_lt x hd
  have hrew :
      sumL (List.range d) (fun r =>
        if x % d = r then (if y % d = r then w x * w y else 0) else 0) =
      sumL (List.range d) (fun r =>
        if r = x % d then (if x % d = y % d then w x * w y else 0) else 0) := by
    apply sumL_congr; intro r _
    by_cases hrx : r = x % d
    · subst hrx
      by_cases hxy : x % d = y % d
      · simp [hxy]
      · have hyx : y % d ≠ x % d := fun h => hxy h.symm
        simp [hxy, hyx]
    · have hxr : x % d ≠ r := fun h => hrx h.symm
      simp [hrx, hxr]
  rw [hrew, sumL_range_ite_eq d (x % d) hxlt]

/-- Total Ramanujan additive energy `∑_{x, y ∈ dom} w(x) w(y) c_q(x - y)`. -/
def ramanujanEnergy (dom : List Nat) (w : Nat → Int) (q : Nat) : Int :=
  sumL dom (fun x => sumL dom (fun y => w x * w y * ramanujanDiff q x y))

/-- **Main Theorem 2 — Exact Integer Ramanujan Additive-Energy Identity**:
    For EVERY modulus `q > 0`, ANY finite domain `dom : List Nat`, and ANY weights `w : Nat → Int`:
      `∑_{x, y ∈ dom} w(x) w(y) c_q(x - y) = ∑_{d ∣ q} d * μ(q / d) * ∑_{r < d} W(d, r)²`. -/
theorem ramanujan_additive_energy_identity (dom : List Nat) (w : Nat → Int) (q : Nat) :
    ramanujanEnergy dom w q =
    sumL (List.range (q + 1)) (fun d =>
      if d > 0 ∧ q % d = 0 then
        (d : Int) * mu (q / d) * sumL (List.range d) (fun r => resWeight dom w d r * resWeight dom w d r)
      else 0) := by
  unfold ramanujanEnergy ramanujanDiff
  have h1 :
      sumL dom (fun x => sumL dom (fun y =>
        w x * w y * sumL (List.range (q + 1)) (fun d =>
          if d > 0 ∧ q % d = 0 ∧ x % d = y % d then (d : Int) * mu (q / d) else 0))) =
      sumL dom (fun x => sumL dom (fun y =>
        sumL (List.range (q + 1)) (fun d =>
          if d > 0 ∧ q % d = 0 then
            (d : Int) * mu (q / d) * (if x % d = y % d then w x * w y else 0)
          else 0))) := by
    apply sumL_congr; intro x _
    apply sumL_congr; intro y _
    rw [← sumL_mul_left]
    apply sumL_congr; intro d _
    by_cases h1 : d > 0 ∧ q % d = 0
    · by_cases hxy : x % d = y % d
      · simp [h1.1, h1.2, hxy, Int.mul_comm]
      · simp [h1.1, h1.2, hxy]
    · have hnot : ¬(d > 0 ∧ q % d = 0 ∧ x % d = y % d) := fun h => h1 ⟨h.1, h.2.1⟩
      simp [h1, hnot]
  rw [h1]
  -- Swap `d` to outermost
  have hswap :
      sumL dom (fun x => sumL dom (fun y =>
        sumL (List.range (q + 1)) (fun d =>
          if d > 0 ∧ q % d = 0 then
            (d : Int) * mu (q / d) * (if x % d = y % d then w x * w y else 0)
          else 0))) =
      sumL (List.range (q + 1)) (fun d =>
        sumL dom (fun x => sumL dom (fun y =>
          if d > 0 ∧ q % d = 0 then
            (d : Int) * mu (q / d) * (if x % d = y % d then w x * w y else 0)
          else 0))) := by
    have h2 :
        sumL dom (fun x => sumL dom (fun y =>
          sumL (List.range (q + 1)) (fun d =>
            if d > 0 ∧ q % d = 0 then
              (d : Int) * mu (q / d) * (if x % d = y % d then w x * w y else 0)
            else 0))) =
        sumL dom (fun x => sumL (List.range (q + 1)) (fun d =>
          sumL dom (fun y =>
            if d > 0 ∧ q % d = 0 then
              (d : Int) * mu (q / d) * (if x % d = y % d then w x * w y else 0)
            else 0))) := by
      apply sumL_congr; intro x _; exact sumL_comm dom (List.range (q + 1)) _
    rw [h2, sumL_comm]
  rw [hswap]
  apply sumL_congr; intro d _
  by_cases hcond : d > 0 ∧ q % d = 0
  · simp only [hcond, and_self, ↓reduceIte]
    have hpull :
        sumL dom (fun x => sumL dom (fun y =>
          (d : Int) * mu (q / d) * (if x % d = y % d then w x * w y else 0))) =
        (d : Int) * mu (q / d) * modEnergy dom w d := by
      unfold modEnergy
      rw [← sumL_mul_left]
      apply sumL_congr; intro x _
      exact sumL_mul_left dom ((d : Int) * mu (q / d)) _
    rw [hpull, modEnergy_eq_resClass_sq_sum dom w d hcond.1]
  · simp only [hcond, ite_false]
    rw [sumL_congr dom _ (fun _ => 0)]
    · exact sumL_zero _
    · intro x _; exact sumL_zero _

/-! ### 2. Main Theorem 3: Exact Prime-Modulus Variance & Non-Negativity -/

theorem resWeight_partition (dom : List Nat) (w : Nat → Int) (d : Nat) (hd : 0 < d) :
    sumL (List.range d) (fun r => resWeight dom w d r) = sumL dom w := by
  unfold resWeight
  rw [sumL_comm]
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

/-- **Exact Prime-Modulus Ramanujan Energy = Residue-Class Variance**:
    For EVERY prime `p`:
      `ramanujanEnergy dom w p = p * ∑_{r < p} W(p, r)² - (∑_{x ∈ dom} w(x))²`. -/
theorem ramanujan_energy_prime_eq (dom : List Nat) (w : Nat → Int) (p : Nat) (hp : IsPrime p) :
    ramanujanEnergy dom w p =
    (p : Int) * sumL (List.range p) (fun r => resWeight dom w p r * resWeight dom w p r) -
    sumL dom w * sumL dom w := by
  rw [ramanujan_additive_energy_identity]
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
          (d : Int) * mu (p / d) * sumL (List.range d) (fun r => resWeight dom w d r * resWeight dom w d r)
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
      have hr1 : sumL (List.range 1) (fun r => resWeight dom w 1 r * resWeight dom w 1 r) =
          sumL dom w * sumL dom w := by
        simp only [List.range_succ, List.range_zero, List.nil_append, sumL_cons, sumL_nil]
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

/-- **Unconditional Non-Negativity of Prime-Modulus Ramanujan Additive Energy**:
    For EVERY prime `p`, `0 ≤ ramanujanEnergy dom w p`! -/
theorem ramanujan_energy_prime_nonneg (dom : List Nat) (w : Nat → Int) (p : Nat) (hp : IsPrime p) :
    0 ≤ ramanujanEnergy dom w p := by
  rw [ramanujan_energy_prime_eq dom w p hp]
  have hp_pos : 0 < p := by have := hp.1; omega
  let pI : Int := (p : Int)
  let Wtot := sumL dom w
  have hvar :
      sumL (List.range p) (fun r => (pI * resWeight dom w p r - Wtot) * (pI * resWeight dom w p r - Wtot)) =
      pI * (pI * sumL (List.range p) (fun r => resWeight dom w p r * resWeight dom w p r) - Wtot * Wtot) := by
    have hexp :
        sumL (List.range p) (fun r => (pI * resWeight dom w p r - Wtot) * (pI * resWeight dom w p r - Wtot)) =
        sumL (List.range p) (fun r => pI * pI * (resWeight dom w p r * resWeight dom w p r)) +
        sumL (List.range p) (fun r => -(2 * pI * Wtot) * resWeight dom w p r) +
        sumL (List.range p) (fun _ => Wtot * Wtot) := by
      rw [← sumL_add, ← sumL_add]; apply sumL_congr; intro r _; grind
    rw [hexp, sumL_mul_left, sumL_mul_left, resWeight_partition dom w p hp_pos, sumL_const, List.length_range]
    grind
  have hnn : 0 ≤ sumL (List.range p) (fun r =>
      (pI * resWeight dom w p r - Wtot) * (pI * resWeight dom w p r - Wtot)) :=
    sumL_nonneg (List.range p) _ (fun r _ => int_sq_nonneg _)
  have hpI_pos : 0 < pI := by omega
  by_cases h : 0 ≤ pI * sumL (List.range p) (fun r => resWeight dom w p r * resWeight dom w p r) - Wtot * Wtot
  · exact h
  · have hneg : 0 < -(pI * sumL (List.range p) (fun r => resWeight dom w p r * resWeight dom w p r) - Wtot * Wtot) := by
      omega
    have hmul : 0 < pI * (-(pI * sumL (List.range p) (fun r => resWeight dom w p r * resWeight dom w p r) - Wtot * Wtot)) :=
      Int.mul_pos hpI_pos hneg
    have hpull : pI * (-(pI * sumL (List.range p) (fun r => resWeight dom w p r * resWeight dom w p r) - Wtot * Wtot)) =
        -(pI * (pI * sumL (List.range p) (fun r => resWeight dom w p r * resWeight dom w p r) - Wtot * Wtot)) :=
      Int.mul_neg _ _
    omega

/-! ### 3. Main Theorem 4: Exact Off-Diagonal Signed-Collision Split (`qdz960` Decomposition) -/

/-- Off-diagonal signed Ramanujan collision sum over `x ≠ y` in `dom`. -/
def ramanujanOffDiag (dom : List Nat) (w : Nat → Int) (q : Nat) : Int :=
  sumL dom (fun x => sumL dom (fun y => if x = y then 0 else w x * w y * ramanujanDiff q x y))

/-- Diagonal collision sum `∑_{x, y ∈ dom, x = y} w(x) w(y) c_q(0)`. -/
def ramanujanDiag (dom : List Nat) (w : Nat → Int) (q : Nat) : Int :=
  sumL dom (fun x => sumL dom (fun y => if x = y then w x * w y * totient q else 0))

/-- **Exact Off-Diagonal Signed-Collision Decomposition**:
    `ramanujanOffDiag dom w q = ramanujanEnergy dom w q - ramanujanDiag dom w q`. -/
theorem ramanujan_offdiag_collision_split (dom : List Nat) (w : Nat → Int) (q : Nat) :
    ramanujanOffDiag dom w q = ramanujanEnergy dom w q - ramanujanDiag dom w q := by
  have hsum : ramanujanEnergy dom w q = ramanujanDiag dom w q + ramanujanOffDiag dom w q := by
    unfold ramanujanEnergy ramanujanDiag ramanujanOffDiag
    rw [← sumL_add]
    apply sumL_congr; intro x _
    rw [← sumL_add]
    apply sumL_congr; intro y _
    by_cases hxy : x = y
    · subst hxy; simp [ramanujanDiff_self]
    · simp [hxy]
  omega

/-! ### 4. Concrete Zero-Axiom Demo on Lacunary Binary Powers `{2, 4, 8, 16}` -/

theorem ramanujan_energy_binary_demo :
    let A : List Nat := [2, 4, 8, 16]
    let w : Nat → Int := fun _ => 1
    ramanujanEnergy A w 3 = 8 ∧
    ramanujanEnergy A w 5 = 4 ∧
    ramanujanEnergy A w 6 = 8 ∧
    0 ≤ ramanujanEnergy A w 3 ∧
    0 ≤ ramanujanEnergy A w 5 ∧
    0 ≤ ramanujanEnergy A w 6 := by
  decide

end GXMath.Unified.RamanujanEnergy

#print axioms GXMath.Unified.RamanujanEnergy.modEnergy_eq_resClass_sq_sum
#print axioms GXMath.Unified.RamanujanEnergy.ramanujan_additive_energy_identity
#print axioms GXMath.Unified.RamanujanEnergy.ramanujan_energy_prime_eq
#print axioms GXMath.Unified.RamanujanEnergy.ramanujan_energy_prime_nonneg
#print axioms GXMath.Unified.RamanujanEnergy.ramanujan_offdiag_collision_split
#print axioms GXMath.Unified.RamanujanEnergy.ramanujan_energy_binary_demo
