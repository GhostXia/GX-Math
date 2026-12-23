/-
  parity-tools/CombinatorialSieve.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry).

  Combinatorial Sieve, Exact Buchstab Identity, and Brun's Pure Sieve:
  1. `comb_sieve_upper_bound` & `comb_sieve_lower_bound`:
     Universal linear combinatorial sieve master inequalities (Rosser-Iwaniec / β-sieve
     framework) with exact main-term + absolute-remainder decomposition.
  2. `buchstab_step` & `buchstab_exact_identity`:
     Unconditional exact Buchstab recursion for arbitrary weights `w : Nat → Int` and
     arbitrary finite prime/modulus lists `ps`:
       `S(dom, base) = S(dom, base ++ ps) + ∑_{j} S(dom_div(p_j), base ++ ps_{<j})`.
  3. `buchstab_iterated_lower_bound`:
     Connects `buchstab_exact_identity` directly to Harman-Buchstab lower-bound bounds:
     if `L ≤ S(dom, base)` and each branch is bounded above by `U_j`, then
     `L - ∑ U_j ≤ S(dom, base ++ ps)`.
  4. `alt_binom_sum_eq` & `brun_pure_even_upper` & `brun_pure_odd_lower`:
     Exact Pascal telescoping identity `∑_{j=0}^t (-1)^j C(m+1, j) = (-1)^t C(m, t)`,
     yielding Brun's Pure Sieve (1919) even-truncation upper bound and odd-truncation
     lower bound for all `m, r : Nat`.
-/

namespace ParityTools.CombinatorialSieve

/-! ### 0. Self-Contained List Sum & Integer Primitives -/

def sumL {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun x acc => f x + acc) 0

theorem sumL_nil {α : Type} (f : α → Int) : sumL ([] : List α) f = 0 := rfl

theorem sumL_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumL (x :: xs) f = f x + sumL xs f := rfl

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

def iabs (x : Int) : Int := if 0 ≤ x then x else -x

theorem mul_le_iabs_mul_iabs (x y : Int) : x * y ≤ iabs x * iabs y := by
  unfold iabs
  split <;> split
  · exact Int.le_refl _
  · rename_i hx hy
    have h1 : 0 ≤ x * (-y) := Int.mul_nonneg hx (by omega)
    have h2 : x * (-y) = -(x * y) := Int.mul_neg x y
    omega
  · rename_i hx hy
    have h1 : 0 ≤ (-x) * y := Int.mul_nonneg (by omega) hy
    have h2 : (-x) * y = -(x * y) := Int.neg_mul x y
    omega
  · have h : (-x) * (-y) = x * y := Int.neg_mul_neg x y
    omega

theorem neg_iabs_mul_le_mul (x y : Int) : -(iabs x * iabs y) ≤ x * y := by
  have h := mul_le_iabs_mul_iabs (-x) y
  have h1 : (-x) * y = -(x * y) := Int.neg_mul x y
  have h2 : iabs (-x) = iabs x := by unfold iabs; split <;> split <;> omega
  rw [h1, h2] at h
  omega

/-! ### 1. Universal Combinatorial Sieve Master Upper & Lower Bounds -/

def dividesB (d n : Nat) : Bool :=
  if d = 0 then n == 0 else n % d == 0

/-- Single-divisor congruence sum `A(d) = ∑_{n ∈ dom, d ∣ n} w(n)`. -/
def congSum1 (dom : List Nat) (w : Nat → Int) (d : Nat) : Int :=
  sumL dom (fun n => if dividesB d n then w n else 0)

/-- Indicator `1` if `n` has no divisor in `ps`, else `0`. -/
def siftedInd (ps : List Nat) (n : Nat) : Int :=
  if ps.all (fun p => !dividesB p n) then 1 else 0

/-- Sifted weighted sum `S(dom, ps, w) = ∑_{n ∈ dom, ∀ p ∈ ps, ¬(p ∣ n)} w(n)`. -/
def siftedWeightSum (dom ps : List Nat) (w : Nat → Int) : Int :=
  sumL dom (fun n => w n * siftedInd ps n)

/-- Exact interchange of summation for any linear sieve weight `lam : Nat → Int`:
    `∑_{n ∈ dom} w(n) * (∑_{d ∈ divs, d ∣ n} lam(d)) = ∑_{d ∈ divs} lam(d) * congSum1 dom w d`. -/
theorem linear_sieve_interchange (dom divs : List Nat) (w lam : Nat → Int) :
    sumL dom (fun n => w n * sumL divs (fun d => if dividesB d n then lam d else 0)) =
    sumL divs (fun d => lam d * congSum1 dom w d) := by
  unfold congSum1
  have h1 :
      sumL dom (fun n => w n * sumL divs (fun d => if dividesB d n then lam d else 0)) =
      sumL dom (fun n => sumL divs (fun d => lam d * (if dividesB d n then w n else 0))) := by
    apply sumL_congr; intro n _
    rw [← sumL_mul_left]
    apply sumL_congr; intro d _
    cases dividesB d n <;> simp [Int.mul_comm]
  rw [h1, sumL_comm]
  apply sumL_congr; intro d _
  exact sumL_mul_left dom (lam d) _

/-- **Universal Combinatorial Sieve Upper Bound** (Rosser-Iwaniec / Brun framework):
    If `0 ≤ w n` for all `n ∈ dom`, `lam⁺` is an upper-bound sieve weight
    (`siftedInd ps n ≤ ∑_{d ∈ divs, d ∣ n} lam⁺ d`), and `congSum1 dom w d = M d + R d`, then
      `siftedWeightSum dom ps w ≤ ∑_{d ∈ divs} lam⁺ d * M d + ∑_{d ∈ divs} |lam⁺ d| * |R d|`. -/
theorem comb_sieve_upper_bound (dom ps divs : List Nat) (w lam M R : Nat → Int)
    (hw : ∀ n ∈ dom, 0 ≤ w n)
    (hup : ∀ n ∈ dom, siftedInd ps n ≤ sumL divs (fun d => if dividesB d n then lam d else 0))
    (hMR : ∀ d ∈ divs, congSum1 dom w d = M d + R d) :
    siftedWeightSum dom ps w ≤
    sumL divs (fun d => lam d * M d) + sumL divs (fun d => iabs (lam d) * iabs (R d)) := by
  have h1 : siftedWeightSum dom ps w ≤
      sumL dom (fun n => w n * sumL divs (fun d => if dividesB d n then lam d else 0)) := by
    unfold siftedWeightSum
    apply sumL_le_sumL; intro n hn
    exact Int.mul_le_mul_of_nonneg_left (hup n hn) (hw n hn)
  rw [linear_sieve_interchange] at h1
  have h2 :
      sumL divs (fun d => lam d * congSum1 dom w d) ≤
      sumL divs (fun d => lam d * M d) + sumL divs (fun d => iabs (lam d) * iabs (R d)) := by
    rw [← sumL_add]
    apply sumL_le_sumL; intro d hd
    rw [hMR d hd, Int.mul_add]
    have hrem := mul_le_iabs_mul_iabs (lam d) (R d)
    omega
  omega

/-- **Universal Combinatorial Sieve Lower Bound** (Rosser-Iwaniec / Brun framework):
    If `0 ≤ w n` for all `n ∈ dom`, `lam⁻` is a lower-bound sieve weight
    (`∑_{d ∈ divs, d ∣ n} lam⁻ d ≤ siftedInd ps n`), and `congSum1 dom w d = M d + R d`, then
      `∑_{d ∈ divs} lam⁻ d * M d - ∑_{d ∈ divs} |lam⁻ d| * |R d| ≤ siftedWeightSum dom ps w`. -/
theorem comb_sieve_lower_bound (dom ps divs : List Nat) (w lam M R : Nat → Int)
    (hw : ∀ n ∈ dom, 0 ≤ w n)
    (hlo : ∀ n ∈ dom, sumL divs (fun d => if dividesB d n then lam d else 0) ≤ siftedInd ps n)
    (hMR : ∀ d ∈ divs, congSum1 dom w d = M d + R d) :
    sumL divs (fun d => lam d * M d) - sumL divs (fun d => iabs (lam d) * iabs (R d)) ≤
    siftedWeightSum dom ps w := by
  have h1 :
      sumL dom (fun n => w n * sumL divs (fun d => if dividesB d n then lam d else 0)) ≤
      siftedWeightSum dom ps w := by
    unfold siftedWeightSum
    apply sumL_le_sumL; intro n hn
    exact Int.mul_le_mul_of_nonneg_left (hlo n hn) (hw n hn)
  rw [linear_sieve_interchange] at h1
  have h2 :
      sumL divs (fun d => lam d * M d) - sumL divs (fun d => iabs (lam d) * iabs (R d)) ≤
      sumL divs (fun d => lam d * congSum1 dom w d) := by
    have hneg :
        sumL divs (fun d => lam d * M d - iabs (lam d) * iabs (R d)) =
        sumL divs (fun d => lam d * M d) - sumL divs (fun d => iabs (lam d) * iabs (R d)) := by
      have hrew : sumL divs (fun d => lam d * M d - iabs (lam d) * iabs (R d)) =
          sumL divs (fun d => lam d * M d + (-(iabs (lam d) * iabs (R d)))) := by
        apply sumL_congr; intro d _; omega
      rw [hrew, sumL_add]
      have hmin : sumL divs (fun d => -(iabs (lam d) * iabs (R d))) =
          -sumL divs (fun d => iabs (lam d) * iabs (R d)) := by
        have : sumL divs (fun d => -(iabs (lam d) * iabs (R d))) =
            sumL divs (fun d => (-1) * (iabs (lam d) * iabs (R d))) := by
          apply sumL_congr; intro d _; omega
        rw [this, sumL_mul_left]; omega
      omega
    rw [← hneg]
    apply sumL_le_sumL; intro d hd
    rw [hMR d hd, Int.mul_add]
    have hrem := neg_iabs_mul_le_mul (lam d) (R d)
    omega
  omega

/-! ### 2. Exact Buchstab Identity & Iterated Lower Bound -/

/-- Single-prime Buchstab step:
    `S(dom, base, w) = S(dom, p :: base, w) + S(dom, base, fun n => if p ∣ n then w n else 0)`. -/
theorem buchstab_step (dom base : List Nat) (p : Nat) (w : Nat → Int) :
    siftedWeightSum dom base w =
    siftedWeightSum dom (p :: base) w +
    siftedWeightSum dom base (fun n => if dividesB p n then w n else 0) := by
  unfold siftedWeightSum
  rw [← sumL_add]
  apply sumL_congr; intro n _
  unfold siftedInd
  simp only [List.all_cons]
  by_cases hp : dividesB p n = true <;> by_cases hb : base.all (fun q => !dividesB q n) = true <;>
    simp [hp, hb]

/-- Buchstab subtraction sum over a list of primes `ps` starting from base sieve `base`:
    recursively sums `S(dom_div(p_j), base ++ ps_{<j})`. -/
def buchstabBranches (dom base : List Nat) (w : Nat → Int) : List Nat → Int
  | [] => 0
  | p :: rest =>
      siftedWeightSum dom base (fun n => if dividesB p n then w n else 0) +
      buchstabBranches dom (p :: base) w rest

/-- **Exact Buchstab Identity** (unconditional for any signed/unsigned weights `w` and any `ps`):
    `S(dom, base, w) = S(dom, ps.reverse ++ base, w) + buchstabBranches dom base w ps`. -/
theorem buchstab_exact_identity (dom : List Nat) (w : Nat → Int) :
    ∀ (ps base : List Nat),
    siftedWeightSum dom base w =
    siftedWeightSum dom (ps.reverse ++ base) w + buchstabBranches dom base w ps := by
  intro ps
  induction ps with
  | nil =>
    intro base
    simp [buchstabBranches]
  | cons p rest ih =>
    intro base
    have h1 := buchstab_step dom base p w
    have h2 := ih (p :: base)
    have hrev : (p :: rest).reverse ++ base = rest.reverse ++ (p :: base) := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev]
    unfold buchstabBranches
    omega

/-- **Iterated Buchstab Lower Bound**:
    If `L ≤ S(dom, base, w)` and `buchstabBranches dom base w ps ≤ U`, then
      `L - U ≤ S(dom, ps.reverse ++ base, w)`. -/
theorem buchstab_iterated_lower_bound (dom base ps : List Nat) (w : Nat → Int) (L U : Int)
    (hL : L ≤ siftedWeightSum dom base w)
    (hU : buchstabBranches dom base w ps ≤ U) :
    L - U ≤ siftedWeightSum dom (ps.reverse ++ base) w := by
  have hid := buchstab_exact_identity dom w ps base
  omega

/-! ### 3. Brun's Pure Sieve (1919): Exact Alternating Binomial Truncation -/

/-- Standard binomial coefficient `C(n, k)` over `Nat`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Sign `(-1)^k : Int`. -/
def signPow (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

theorem signPow_succ (k : Nat) : signPow (k + 1) = -signPow k := by
  unfold signPow
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

/-- Alternating truncated binomial sum `∑_{j=0}^t (-1)^j C(n, j)`. -/
def altBinomSum (n : Nat) : Nat → Int
  | 0 => (binom n 0 : Int)
  | t + 1 => altBinomSum n t + signPow (t + 1) * (binom n (t + 1) : Int)

/-- **Exact Pascal Telescoping Identity**:
    For every `m, t : Nat`:
      `∑_{j=0}^t (-1)^j C(m + 1, j) = (-1)^t C(m, t)`. -/
theorem altBinomSum_succ (m t : Nat) :
    altBinomSum (m + 1) t = signPow t * (binom m t : Int) := by
  induction t with
  | zero =>
    simp [altBinomSum, binom, signPow]
  | succ k ih =>
    simp only [altBinomSum, ih, binom, Int.natCast_add, signPow_succ]
    grind

/-- At `m = 0`, `altBinomSum 0 t = 1` for every `t : Nat`. -/
theorem altBinomSum_zero (t : Nat) : altBinomSum 0 t = 1 := by
  induction t with
  | zero => simp [altBinomSum, binom]
  | succ k ih => simp [altBinomSum, ih, binom]

/-- **Brun's Pure Sieve Even-Truncation Upper Bound** (1919):
    For EVERY `m, r : Nat`:
      `(if m = 0 then 1 else 0) ≤ ∑_{j=0}^{2r} (-1)^j C(m, j)`. -/
theorem brun_pure_even_upper (m r : Nat) :
    (if m = 0 then (1 : Int) else 0) ≤ altBinomSum m (2 * r) := by
  cases m with
  | zero =>
    simp [altBinomSum_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false]
    rw [altBinomSum_succ]
    have hsign : signPow (2 * r) = 1 := by unfold signPow; simp
    rw [hsign, Int.one_mul]
    exact Int.natCast_nonneg _

/-- **Brun's Pure Sieve Odd-Truncation Lower Bound** (1919):
    For EVERY `m, r : Nat`:
      `∑_{j=0}^{2r+1} (-1)^j C(m, j) ≤ (if m = 0 then 1 else 0)`. -/
theorem brun_pure_odd_lower (m r : Nat) :
    altBinomSum m (2 * r + 1) ≤ (if m = 0 then (1 : Int) else 0) := by
  cases m with
  | zero =>
    simp [altBinomSum_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false]
    rw [altBinomSum_succ]
    have hsign : signPow (2 * r + 1) = -1 := by
      unfold signPow; simp
    rw [hsign]
    have hnn : (0 : Int) ≤ (binom k (2 * r + 1) : Int) := Int.natCast_nonneg _
    omega

end ParityTools.CombinatorialSieve

#print axioms ParityTools.CombinatorialSieve.comb_sieve_upper_bound
#print axioms ParityTools.CombinatorialSieve.comb_sieve_lower_bound
#print axioms ParityTools.CombinatorialSieve.buchstab_exact_identity
#print axioms ParityTools.CombinatorialSieve.buchstab_iterated_lower_bound
#print axioms ParityTools.CombinatorialSieve.brun_pure_even_upper
#print axioms ParityTools.CombinatorialSieve.brun_pure_odd_lower
