/-
  SidonAntipodalEnergyObstruction.lean
  =============================================================================
  Card 35 · Cross-Type Stress-Testing Pillar (`L-erdos-p1103`)
  Antipodal Sum-Avoidance Energy Amplification, Sidon `B₂` Difference Packing,
  and Forced `q`-Divisible Pair-Sum Obstruction (Zero Mathlib, Pure `Nat`)

  Mathematical Origin & Connection to the Grand Theorem
  -----------------------------------------------------
  Stress-testing the `GX-Math/unified/` framework against ProofMesh frontier
  task `L-erdos-p1103` (`p1103_mixed_power_obstruction` & squarefree pairwise
  sums `∀ x y ∈ A, p² ∤ (x + y)`) exposes two missing universal mechanisms
  and chains them into a single end-to-end emergent obstruction (`GX-Genesis §6.6`
  Form II — zero fake conjunction bundling):

  1. **Antipodal Sum-Avoidance Energy Amplification (Breaking Gap `Δ₁₀`)**:
     In Card 14 (`DelsarteBinaryCollapseEscape.lean`), mod-`q` equidistribution
     drives nontrivial Ramanujan / Parseval variance `q * modEnergy - |A|²` to `0`
     (Gap `Δ₁₀` dilution tombstone).
     When pairwise sums avoid `0 (mod q)` (`∀ x y ∈ A, (x + y) % q ≠ 0`),
     self-antipodal classes (`r = 0`, and `r = q / 2` for even `q`) vanish and at
     most ONE residue from each antipodal pair `{r, q - r}` (`1 ≤ r ≤ (q - 1) / 2`)
     can be occupied. Folding `ℤ/qℤ` into `⌊(q - 1) / 2⌋` antipodal pairs proves
     for ALL `q ≥ 1` (both odd and even):
     - `|A|² ≤ ((q - 1) / 2) * modEnergyN A q`
     - `2 * |A|² ≤ (q - 1) * modEnergyN A q`
     - `(q + 1) * |A|² ≤ (q - 1) * (q * modEnergyN A q) - (q - 1) * |A|²`
       (nontrivial Parseval energy is strictly `> |A|²`, defeating `Δ₁₀` dilution).

  2. **Sidon (`B₂`) Difference Uniqueness & Mod-`q` Collision Cap**:
     For any `Nodup` Sidon set `A ⊆ [0, M]` (`a + b = c + d → a = c ∨ a = d`):
     - Every positive difference `d = x - y` (`y < x`) occurs at most once
       (`sidon_pos_diff_unique`), yielding the Erdős–Turán interval packing bound
       `|A| * (|A| - 1) ≤ 2 * M` (`sidon_interval_packing_bound`).
     - Since `[1, M]` contains only `⌊M / q⌋` multiples of `q`, off-diagonal
       mod-`q` collisions are capped at `2 * (M / q)`:
       `modEnergyN A q ≤ |A| + 2 * (M / q)` (`sidon_modEnergy_upper_bound`).

  3. **Form II Chained Emergence (Sidon × Antipodal Sum-Avoidance Obstruction)**:
     Chaining Stage 1's lower bound against Stage 2's upper bound on `modEnergyN A q`
     eliminates `modEnergyN` to produce a new quadratic inequality that neither
     Sidon theory nor local antipodal counting can prove alone:
     - `sidon_sum_avoidance_quadratic_bound`:
       `|A|² ≤ ((q - 1) / 2) * (|A| + 2 * (M / q))`
     - `sidon_mod4_fourfold_compression` (`q = 4 = 2²`):
       `|A| * (|A| - 1) ≤ 2 * (M / 4)` (4× quadratic compression vs `2 * M`!)
     - `sidon_forces_divisible_pair_sum` (`p1103` finite obstruction engine):
       Whenever `((q - 1) / 2) * (|A| + 2 * (M / q)) < |A|²`, EVERY `Nodup` Sidon
       subset `A ⊆ [0, M]` is forced to contain `x, y ∈ A` with `q ∣ (x + y)`
       (in particular `p² ∣ (x + y)` at `q = p²`).
  =============================================================================
-/

namespace SidonAntipodalEnergyObstruction

/-! ## Section 1: Pure-`Nat` Range/List Sums, Fiber Counts & Cauchy–Schwarz -/

/-- Sum of `f x` over `x ∈ L`. -/
def sumL (L : List Nat) (f : Nat → Nat) : Nat :=
  match L with
  | [] => 0
  | x :: xs => f x + sumL xs f

/-- Sum of `f lo + f (lo + 1) + ... + f (lo + len - 1)`. -/
def sumI (lo : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumI lo n f + f (lo + n)

/-- Sum of `f 0 + f 1 + ... + f (k - 1)`. -/
def sumRange (k : Nat) (f : Nat → Nat) : Nat :=
  sumI 0 k f

/-- Number of elements `x ∈ A` in residue class `r (mod q)`. -/
def fiberCount (A : List Nat) (q r : Nat) : Nat :=
  sumL A (fun x => if x % q == r then 1 else 0)

/-- Spectral / fiber `L²` mod-`q` energy `∑_{r < q} A(q, r)²`. -/
def modEnergyN (A : List Nat) (q : Nat) : Nat :=
  sumRange q (fun r => fiberCount A q r * fiberCount A q r)

/-- Physical pair mod-`q` collision count `∑_{x, y ∈ A} 1_{x ≡ y (mod q)}`. -/
def pairModCollisions (A : List Nat) (q : Nat) : Nat :=
  sumL A (fun x => sumL A (fun y => if x % q == y % q then 1 else 0))

private theorem beq_true_of_eq {a b : Nat} (h : a = b) : (a == b) = true := by
  subst h; exact Nat.beq_refl a

private theorem eq_of_beq_true {a b : Nat} (h : (a == b) = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hbeq : (a == b) with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true hbeq))

theorem sumL_add (L : List Nat) (f g : Nat → Nat) :
    sumL L (fun x => f x + g x) = sumL L f + sumL L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change (f x + g x) + sumL xs (fun y => f y + g y) =
      (f x + sumL xs f) + (g x + sumL xs g)
    rw [ih]; omega

theorem sumL_le_sumL (L : List Nat) (f g : Nat → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) : sumL L f ≤ sumL L g := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have hx : f x ≤ g x := h x List.mem_cons_self
    have hxs : sumL xs f ≤ sumL xs g := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    change f x + sumL xs f ≤ g x + sumL xs g
    omega

theorem sumL_congr (L : List Nat) (f g : Nat → Nat)
    (h : ∀ x ∈ L, f x = g x) : sumL L f = sumL L g :=
  Nat.le_antisymm (sumL_le_sumL L f g (fun x hx => Nat.le_of_eq (h x hx)))
    (sumL_le_sumL L g f (fun x hx => Nat.le_of_eq (h x hx).symm))

theorem sumL_const (L : List Nat) (c : Nat) :
    sumL L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [sumL]
  | cons x xs ih =>
    change c + sumL xs (fun _ => c) = (xs.length + 1) * c
    rw [ih, Nat.add_mul, Nat.one_mul]; omega

theorem sumL_swap (L1 L2 : List Nat) (f : Nat → Nat → Nat) :
    sumL L1 (fun x => sumL L2 (fun y => f x y)) =
      sumL L2 (fun y => sumL L1 (fun x => f x y)) := by
  induction L1 with
  | nil =>
    have h0 : sumL L2 (fun y => sumL [] (fun x => f x y)) = 0 := by
      change sumL L2 (fun _ => 0) = 0
      rw [sumL_const]; simp
    exact h0.symm
  | cons x xs ih =>
    change sumL L2 (fun y => f x y) + sumL xs (fun x' => sumL L2 (fun y => f x' y)) =
      sumL L2 (fun y => f x y + sumL xs (fun x' => f x' y))
    rw [ih, ← sumL_add]

theorem sumI_add (lo n : Nat) (f g : Nat → Nat) :
    sumI lo n (fun i => f i + g i) = sumI lo n f + sumI lo n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumI lo k (fun i => f i + g i) + (f (lo + k) + g (lo + k)) =
      (sumI lo k f + f (lo + k)) + (sumI lo k g + g (lo + k))
    rw [ih]; omega

theorem sumI_const (lo n c : Nat) :
    sumI lo n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumI]
  | succ k ih =>
    change sumI lo k (fun _ => c) + c = (k + 1) * c
    rw [ih, Nat.add_mul, Nat.one_mul]

theorem sumI_le_sumI (lo n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f (lo + i) ≤ g (lo + i)) :
    sumI lo n f ≤ sumI lo n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have hk : f (lo + k) ≤ g (lo + k) := h k (Nat.lt_succ_self k)
    have hprev : sumI lo k f ≤ sumI lo k g := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k)))
    change sumI lo k f + f (lo + k) ≤ sumI lo k g + g (lo + k)
    omega

theorem sumI_congr (lo n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f (lo + i) = g (lo + i)) :
    sumI lo n f = sumI lo n g :=
  Nat.le_antisymm (sumI_le_sumI lo n f g (fun i hi => Nat.le_of_eq (h i hi)))
    (sumI_le_sumI lo n g f (fun i hi => Nat.le_of_eq (h i hi).symm))

theorem sumI_cons (lo n : Nat) (f : Nat → Nat) :
    sumI lo (n + 1) f = f lo + sumI (lo + 1) n f := by
  induction n with
  | zero =>
    change 0 + f (lo + 0) = f lo + 0
    simp
  | succ k ih =>
    change (sumI lo (k + 1) f) + f (lo + (k + 1)) =
      f lo + (sumI (lo + 1) k f + f ((lo + 1) + k))
    rw [ih]
    have hidx : lo + (k + 1) = (lo + 1) + k := by omega
    rw [hidx]; omega

theorem sumRange_succ_left (n : Nat) (g : Nat → Nat) :
    sumRange (n + 1) g = g 0 + sumRange n (fun j => g (j + 1)) := by
  unfold sumRange
  rw [sumI_cons 0 n g]
  have hc : sumI 1 n g = sumI 0 n (fun j => g (j + 1)) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sumI, Nat.zero_add]
      rw [ih]
      have hidx : 1 + k = k + 1 := by omega
      rw [hidx]
  rw [hc]

/-- Delta evaluation over `[0, k)`: summing `if t == r then g r else 0` extracts `g t` when `t < k`. -/
theorem sumRange_delta (k t : Nat) (g : Nat → Nat) (ht : t < k) :
    sumRange k (fun r => if t == r then g r else 0) = g t := by
  unfold sumRange
  induction k with
  | zero => omega
  | succ m ih =>
    simp only [sumI, Nat.zero_add]
    cases Nat.decEq t m with
    | isTrue htm =>
      rw [← htm]
      have hzero : sumI 0 t (fun r => if t == r then g r else 0) = 0 := by
        clear ih ht htm
        have hz : sumI 0 t (fun r => if t == r then g r else 0) = sumI 0 t (fun _ => 0) := by
          apply sumI_congr
          intro i hi
          have hne : t ≠ 0 + i := by omega
          rw [beq_false_of_ne hne]
          rfl
        rw [hz, sumI_const]; simp
      rw [hzero, beq_true_of_eq rfl]; simp
    | isFalse htm =>
      have hlt : t < m := by omega
      rw [beq_false_of_ne htm]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih hlt

/-- Swapping `sumL` and `sumRange`. -/
theorem sumL_sumRange_swap (L : List Nat) (k : Nat) (f : Nat → Nat → Nat) :
    sumL L (fun x => sumRange k (fun r => f x r)) =
      sumRange k (fun r => sumL L (fun x => f x r)) := by
  unfold sumRange
  induction k with
  | zero =>
    simp only [sumI]
    rw [sumL_const]; simp
  | succ m ih =>
    simp only [sumI, Nat.zero_add]
    rw [sumL_add, ih]

/-- Partition of total mass across mod-`q` fibers: `∑_{r < q} A(q, r) = |A|`. -/
theorem sumRange_fiberCount_eq_length (A : List Nat) (q : Nat) (hq : 0 < q) :
    sumRange q (fiberCount A q) = A.length := by
  unfold fiberCount
  rw [← sumL_sumRange_swap]
  have h1 : sumL A (fun x => sumRange q (fun r => if x % q == r then 1 else 0)) =
      sumL A (fun _ => 1) := by
    induction A with
    | nil => rfl
    | cons x xs ih =>
      change sumRange q (fun r => if x % q == r then 1 else 0) + _ = 1 + _
      rw [sumRange_delta q (x % q) (fun _ => 1) (Nat.mod_lt x hq), ih]
  rw [h1, sumL_const]; omega

/-- **Mod-`q` Collision–Fiber `L²` Identity**:
    `∑_{x, y ∈ A} 1_{x ≡ y (mod q)} = ∑_{r < q} A(q, r)²`. -/
theorem pairModCollisions_eq_modEnergyN (A : List Nat) (q : Nat) (hq : 0 < q) :
    pairModCollisions A q = modEnergyN A q := by
  unfold modEnergyN pairModCollisions
  have hinner : ∀ x : Nat,
      sumL A (fun y => if x % q == y % q then 1 else 0) =
        sumRange q (fun r => (if x % q == r then 1 else 0) * fiberCount A q r) := by
    intro x
    have hdelta := sumRange_delta q (x % q) (fun r => fiberCount A q r) (Nat.mod_lt x hq)
    have hrew : sumRange q (fun r => (if x % q == r then 1 else 0) * fiberCount A q r) =
        sumRange q (fun r => if x % q == r then fiberCount A q r else 0) := by
      apply sumI_congr
      intro i _
      cases (x % q == 0 + i) <;> simp
    rw [hrew, hdelta]
    unfold fiberCount
    apply sumL_congr
    intro y _
    have hsym : (x % q == y % q) = (y % q == x % q) := by
      cases h1 : (x % q == y % q) with
      | true => exact (beq_true_of_eq (eq_of_beq_true h1).symm).symm
      | false =>
        have hne : y % q ≠ x % q := fun h => by
          rw [beq_true_of_eq h.symm] at h1; cases h1
        exact (beq_false_of_ne hne).symm
    rw [hsym]
  have hout : sumL A (fun x => sumL A (fun y => if x % q == y % q then 1 else 0)) =
      sumL A (fun x => sumRange q (fun r => (if x % q == r then 1 else 0) * fiberCount A q r)) :=
    sumL_congr A _ _ (fun x _ => hinner x)
  rw [hout, sumL_sumRange_swap]
  apply sumI_congr
  intro r _
  have hright : ∀ L : List Nat,
      sumL L (fun x => (if x % q == 0 + r then 1 else 0) * fiberCount A q (0 + r)) =
        fiberCount L q (0 + r) * fiberCount A q (0 + r) := by
    intro L
    unfold fiberCount
    induction L with
    | nil => simp [sumL]
    | cons x xs ih =>
      change (if x % q == 0 + r then 1 else 0) * _ + _ =
        ((if x % q == 0 + r then 1 else 0) + _) * _
      rw [Nat.add_mul, ih]
  exact hright A

/-- Pure-`Nat` Cauchy–Schwarz on `sumRange k`: `(∑_{i < k} g(i))² ≤ k * ∑_{i < k} g(i)²`. -/
theorem cauchy_schwarz_sumRange (k : Nat) (g : Nat → Nat) :
    sumRange k g * sumRange k g ≤ k * sumRange k (fun i => g i * g i) := by
  have hpair_ineq : ∀ x y : Nat, 2 * (y * x) ≤ x * x + y * y := by
    intro x y
    cases Nat.le_total x y with
    | inl hxy =>
      have hd : y = x + (y - x) := by omega
      have hexp : x * x + y * y = 2 * (y * x) + (y - x) * (y - x) := by
        calc x * x + y * y
            = x * x + (x + (y - x)) * (x + (y - x)) := by rw [← hd]
          _ = x * x + (x * x + x * (y - x) + ((y - x) * x + (y - x) * (y - x))) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          _ = 2 * (y * x) + (y - x) * (y - x) := by
              have h1 : x * (y - x) + x * x = y * x := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hxy, Nat.mul_comm]
              have h2 : (y - x) * x + x * x = y * x := by
                rw [Nat.mul_comm (y - x) x, h1]
              omega
      omega
    | inr hyx =>
      have hd : x = y + (x - y) := by omega
      have hexp : x * x + y * y = 2 * (y * x) + (x - y) * (x - y) := by
        calc x * x + y * y
            = (y + (x - y)) * (y + (x - y)) + y * y := by rw [← hd]
          _ = y * y + y * (x - y) + ((x - y) * y + (x - y) * (x - y)) + y * y := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          _ = 2 * (y * x) + (x - y) * (x - y) := by
              have h1 : y * (x - y) + y * y = y * x := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hyx]
              have h2 : (x - y) * y + y * y = y * x := by
                rw [Nat.mul_comm (x - y) y, h1]
              omega
      omega
  have hcross_all : ∀ (m a : Nat),
      2 * (sumI 0 m g * a) ≤ m * (a * a) + sumI 0 m (fun i => g i * g i) := by
    intro m a
    induction m with
    | zero => simp [sumI]
    | succ n ihn =>
      simp only [sumI, Nat.zero_add]
      have hp := hpair_ineq a (g n)
      have hmul : 2 * ((sumI 0 n g + g n) * a) = 2 * (sumI 0 n g * a) + 2 * (g n * a) := by
        rw [Nat.add_mul, Nat.mul_add]
      have hm1 : (n + 1) * (a * a) = n * (a * a) + a * a := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  unfold sumRange
  induction k with
  | zero => simp [sumI]
  | succ m ih =>
    simp only [sumI, Nat.zero_add]
    let S := sumI 0 m g
    let Q := sumI 0 m (fun i => g i * g i)
    let a := g m
    change (S + a) * (S + a) ≤ (m + 1) * (Q + a * a)
    have hcross : 2 * (S * a) ≤ m * (a * a) + Q := hcross_all m a
    have hexp1 : (S + a) * (S + a) = S * S + 2 * (S * a) + a * a := by
      calc (S + a) * (S + a)
          = S * S + S * a + (a * S + a * a) := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        _ = S * S + 2 * (S * a) + a * a := by rw [Nat.mul_comm a S]; omega
    have hexp2 : (m + 1) * (Q + a * a) = m * Q + Q + m * (a * a) + a * a := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]
      omega
    have hih : S * S ≤ m * Q := ih
    omega

/-! ## Section 2: Stage 1 — Antipodal Sum-Avoidance Energy Amplification (Breaking Gap `Δ₁₀`) -/

/-- Fold an even-length interval `[lo, lo + 2h)` into `h` outer-to-inner pairs. -/
theorem sumI_fold_even (h : Nat) :
    ∀ (lo : Nat) (f : Nat → Nat),
      sumI lo (2 * h) f = sumRange h (fun j => f (lo + j) + f (lo + 2 * h - 1 - j)) := by
  induction h with
  | zero => intro lo f; rfl
  | succ k ih =>
    intro lo f
    have hlen : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hstep : sumI lo (2 * (k + 1)) f = sumI lo (2 * k + 1) f + f (lo + (2 * k + 1)) := by
      rw [hlen]; rfl
    rw [hstep, sumI_cons lo (2 * k) f, ih (lo + 1) f, sumRange_succ_left k]
    have h0 : lo + 2 * (k + 1) - 1 - 0 = lo + (2 * k + 1) := by omega
    rw [h0]
    simp only [Nat.add_zero]
    have hmid : sumRange k (fun j => f (lo + 1 + j) + f (lo + 1 + 2 * k - 1 - j)) =
        sumRange k (fun j => f (lo + (j + 1)) + f (lo + 2 * (k + 1) - 1 - (j + 1))) := by
      apply sumI_congr
      intro i _
      have h1 : lo + 1 + (0 + i) = lo + (0 + i + 1) := by omega
      have h2 : lo + 1 + 2 * k - 1 - (0 + i) = lo + 2 * (k + 1) - 1 - (0 + i + 1) := by omega
      rw [h1, h2]
    rw [hmid]; omega

/-- Fold an odd-length interval `[lo, lo + 2h + 1)` into middle term `f (lo + h)` plus `h` pairs. -/
theorem sumI_fold_odd (h : Nat) :
    ∀ (lo : Nat) (f : Nat → Nat),
      sumI lo (2 * h + 1) f =
        f (lo + h) + sumRange h (fun j => f (lo + j) + f (lo + 2 * h - j)) := by
  induction h with
  | zero =>
    intro lo f
    change 0 + f (lo + 0) = f (lo + 0) + 0
    omega
  | succ k ih =>
    intro lo f
    have hlen : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
    have hstep : sumI lo (2 * (k + 1) + 1) f = sumI lo (2 * k + 2) f + f (lo + (2 * k + 2)) := by
      rw [hlen]; rfl
    rw [hstep, sumI_cons lo (2 * k + 1) f, ih (lo + 1) f, sumRange_succ_left k]
    have h0 : lo + 2 * (k + 1) - 0 = lo + (2 * k + 2) := by omega
    have hcenter : lo + 1 + k = lo + (k + 1) := by omega
    rw [h0, hcenter]
    simp only [Nat.add_zero]
    have hmid : sumRange k (fun j => f (lo + 1 + j) + f (lo + 1 + 2 * k - j)) =
        sumRange k (fun j => f (lo + (j + 1)) + f (lo + 2 * (k + 1) - (j + 1))) := by
      apply sumI_congr
      intro i _
      have h1 : lo + 1 + (0 + i) = lo + (0 + i + 1) := by omega
      have h2 : lo + 1 + 2 * k - (0 + i) = lo + 2 * (k + 1) - (0 + i + 1) := by omega
      rw [h1, h2]
    rw [hmid]; omega

/-- Universal antipodal folding of `sumRange q f` when self-antipodal endpoints vanish
    (`f 0 = 0`, and `f (q / 2) = 0` when `q` is even). Works identically for ALL `q ≥ 1`! -/
theorem sumRange_antipodal_fold (q : Nat) (f : Nat → Nat) (hq : 1 ≤ q)
    (hf0 : f 0 = 0) (hfmid : q % 2 = 0 → f (q / 2) = 0) :
    sumRange q f = sumRange ((q - 1) / 2) (fun j => f (j + 1) + f (q - 1 - j)) := by
  unfold sumRange
  have h1 : sumI 0 q f = f 0 + sumI 1 (q - 1) f := by
    cases q with
    | zero => omega
    | succ m =>
      have hm : m + 1 - 1 = m := by omega
      rw [hm]
      exact sumI_cons 0 m f
  rw [h1, hf0, Nat.zero_add]
  cases hpar : (q - 1) % 2 with
  | zero =>
    -- `q - 1 = 2 * h`, so `q = 2 * h + 1` is odd
    let h := (q - 1) / 2
    have hm : q - 1 = 2 * h := by omega
    have hh : 2 * h / 2 = h := by omega
    rw [hm, sumI_fold_even h 1 f, hh]
    unfold sumRange
    apply sumI_congr
    intro i hi
    have ha : 1 + (0 + i) = 0 + i + 1 := by omega
    have hb : 1 + 2 * h - 1 - (0 + i) = 2 * h - (0 + i) := by omega
    rw [ha, hb]
  | succ rem =>
    -- `q - 1 = 2 * h + 1`, so `q = 2 * h + 2` is even and `q / 2 = h + 1`
    let h := (q - 1) / 2
    have hm : q - 1 = 2 * h + 1 := by omega
    have hh : (2 * h + 1) / 2 = h := by omega
    have hq_even : q % 2 = 0 := by omega
    have hq_half : 1 + h = q / 2 := by omega
    rw [hm, sumI_fold_odd h 1 f, hq_half, hfmid hq_even, Nat.zero_add, hh]
    unfold sumRange
    apply sumI_congr
    intro i hi
    have ha : 1 + (0 + i) = 0 + i + 1 := by omega
    have hb : 1 + 2 * h - (0 + i) = 2 * h + 1 - (0 + i) := by omega
    rw [ha, hb]

/-- Positive `fiberCount A q r` witnesses an actual element `x ∈ A` with `x % q = r`. -/
theorem exists_mem_of_fiberCount_pos (A : List Nat) (q r : Nat)
    (hpos : 0 < fiberCount A q r) : ∃ x ∈ A, x % q = r := by
  unfold fiberCount at hpos
  induction A with
  | nil => simp [sumL] at hpos
  | cons x xs ih =>
    change 0 < (if x % q == r then 1 else 0) + sumL xs (fun y => if y % q == r then 1 else 0) at hpos
    cases hbeq : (x % q == r) with
    | true =>
      exact ⟨x, List.mem_cons_self, eq_of_beq_true hbeq⟩
    | false =>
      rw [hbeq] at hpos
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
      obtain ⟨y, hy, hyr⟩ := ih hpos
      exact ⟨y, List.mem_cons_of_mem x hy, hyr⟩

/-- Under mod-`q` pairwise sum avoidance (`∀ x y ∈ A, (x + y) % q ≠ 0`),
    for every `r < q`, if `r + s = q` (or `r = 0, s = 0`), we cannot have both `A(q, r) > 0`
    and `A(q, s) > 0`. -/
theorem antipodal_fibers_disjoint (A : List Nat) (q r s : Nat)
    (havoid : ∀ x ∈ A, ∀ y ∈ A, (x + y) % q ≠ 0)
    (hrs : (r + s) % q = 0) :
    fiberCount A q r = 0 ∨ fiberCount A q s = 0 := by
  cases hcr : fiberCount A q r with
  | zero => exact Or.inl rfl
  | succ kr =>
    cases hcs : fiberCount A q s with
    | zero => exact Or.inr rfl
    | succ ks =>
      obtain ⟨x, hxA, hxr⟩ := exists_mem_of_fiberCount_pos A q r (by omega)
      obtain ⟨y, hyA, hys⟩ := exists_mem_of_fiberCount_pos A q s (by omega)
      have hmod : (x + y) % q = 0 := by
        rw [Nat.add_mod, hxr, hys, hrs]
      exact False.elim (havoid x hxA y hyA hmod)

/-- **Stage 1 Main Theorem — Universal Antipodal Sum-Avoidance Energy Lower Bound**:
    If `1 ≤ q` and `∀ x y ∈ A, (x + y) % q ≠ 0`, then for ALL `q` (odd or even!):
      `|A|² ≤ ⌊(q - 1) / 2⌋ * modEnergyN A q`. -/
theorem antipodal_modEnergy_lower_bound (A : List Nat) (q : Nat) (hq : 1 ≤ q)
    (havoid : ∀ x ∈ A, ∀ y ∈ A, (x + y) % q ≠ 0) :
    A.length * A.length ≤ ((q - 1) / 2) * modEnergyN A q := by
  have hc0 : fiberCount A q 0 = 0 := by
    cases antipodal_fibers_disjoint A q 0 0 havoid (by simp) with
    | inl h => exact h
    | inr h => exact h
  have hcmid : q % 2 = 0 → fiberCount A q (q / 2) = 0 := by
    intro heven
    have hsum : (q / 2 + q / 2) % q = 0 := by
      have htwo : q / 2 + q / 2 = q * 1 := by omega
      rw [htwo, Nat.mul_mod_right]
    cases antipodal_fibers_disjoint A q (q / 2) (q / 2) havoid hsum with
    | inl h => exact h
    | inr h => exact h
  have hmass : A.length =
      sumRange ((q - 1) / 2) (fun j => fiberCount A q (j + 1) + fiberCount A q (q - 1 - j)) := by
    rw [← sumRange_fiberCount_eq_length A q hq]
    exact sumRange_antipodal_fold q (fiberCount A q) hq hc0 hcmid
  have henergy : modEnergyN A q =
      sumRange ((q - 1) / 2) (fun j =>
        (fiberCount A q (j + 1) + fiberCount A q (q - 1 - j)) *
          (fiberCount A q (j + 1) + fiberCount A q (q - 1 - j))) := by
    unfold modEnergyN
    rw [sumRange_antipodal_fold q (fun r => fiberCount A q r * fiberCount A q r) hq
      (by rw [hc0]) (by intro he; rw [hcmid he])]
    apply sumI_congr
    intro i hi
    let r := 0 + i + 1
    let s := q - 1 - (0 + i)
    have hrs : (r + s) % q = 0 := by
      have hsum : r + s = q * 1 := by dsimp only [r, s]; omega
      rw [hsum, Nat.mul_mod_right]
    change fiberCount A q r * fiberCount A q r + fiberCount A q s * fiberCount A q s =
      (fiberCount A q r + fiberCount A q s) * (fiberCount A q r + fiberCount A q s)
    cases antipodal_fibers_disjoint A q r s havoid hrs with
    | inl hr0 => rw [hr0]; simp
    | inr hs0 => rw [hs0]; simp
  rw [hmass, henergy]
  exact cauchy_schwarz_sumRange ((q - 1) / 2)
    (fun j => fiberCount A q (j + 1) + fiberCount A q (q - 1 - j))

/-- **Gap `Δ₁₀` Dilution Breakthrough (Nontrivial Parseval / Ramanujan Energy Amplification)**:
    Under mod-`q` sum avoidance (`1 ≤ q`), not only is `2 * |A|² ≤ (q - 1) * modEnergyN A q`,
    but the nontrivial Fourier / Ramanujan variance `E_q^⊥ := q * modEnergyN A q - |A|²`
    is strictly amplified above `|A|²`:
      `(q + 1) * |A|² ≤ (q - 1) * (q * modEnergyN A q - |A|²)`. -/
theorem antipodal_nontrivial_energy_amplification (A : List Nat) (q : Nat) (hq : 1 ≤ q)
    (havoid : ∀ x ∈ A, ∀ y ∈ A, (x + y) % q ≠ 0) :
    2 * (A.length * A.length) ≤ (q - 1) * modEnergyN A q ∧
    (q + 1) * (A.length * A.length) ≤ (q - 1) * (q * modEnergyN A q - A.length * A.length) := by
  have hlow := antipodal_modEnergy_lower_bound A q hq havoid
  have h2 : 2 * ((q - 1) / 2) ≤ q - 1 := by omega
  have hmul : 2 * (A.length * A.length) ≤ (q - 1) * modEnergyN A q := by
    calc 2 * (A.length * A.length)
        ≤ 2 * (((q - 1) / 2) * modEnergyN A q) := Nat.mul_le_mul_left 2 hlow
      _ = (2 * ((q - 1) / 2)) * modEnergyN A q := by rw [Nat.mul_assoc]
      _ ≤ (q - 1) * modEnergyN A q := Nat.mul_le_mul_right _ h2
  refine ⟨hmul, ?_⟩
  -- Note `A.length * A.length ≤ q * modEnergyN A q` by Cauchy–Schwarz on `sumRange q`!
  have hcs_full : A.length * A.length ≤ q * modEnergyN A q := by
    rw [← sumRange_fiberCount_eq_length A q hq]
    exact cauchy_schwarz_sumRange q (fiberCount A q)
  -- Now `(q - 1) * (q * E - N²) = q * ((q - 1) * E) - (q - 1) * N² ≥ q * (2 * N²) - (q - 1) * N² = (q + 1) * N²`!
  let N2 := A.length * A.length
  let E := modEnergyN A q
  change (q + 1) * N2 ≤ (q - 1) * (q * E - N2)
  have hsub : (q - 1) * (q * E - N2) = q * ((q - 1) * E) - (q - 1) * N2 := by
    rw [Nat.mul_sub_left_distrib]
    have hcomm : (q - 1) * (q * E) = q * ((q - 1) * E) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (q - 1) q, Nat.mul_assoc]
    rw [hcomm]
  have hqmul : q * (2 * N2) ≤ q * ((q - 1) * E) := Nat.mul_le_mul_left q hmul
  have halg : (q + 1) * N2 + (q - 1) * N2 = q * (2 * N2) := by
    calc (q + 1) * N2 + (q - 1) * N2
        = ((q + 1) + (q - 1)) * N2 := by rw [← Nat.add_mul]
      _ = (2 * q) * N2 := by
          have hqq : (q + 1) + (q - 1) = 2 * q := by omega
          rw [hqq]
      _ = q * (2 * N2) := by
          rw [Nat.mul_comm 2 q, Nat.mul_assoc]
  omega

/-! ## Section 3: Stage 2 — Sidon (`B₂`) Difference Uniqueness & Mod-`q` Collision Cap -/

/-- Additive Sidon (`B₂`) predicate matching ProofMesh `L-erdos-p1103`:
    `a + b = c + d → a = c ∨ a = d` for all `a, b, c, d ∈ A`. -/
def IsSidon (A : List Nat) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → a = c ∨ a = d

/-- Count of ordered pairs `(x, y) ∈ A × A` realizing positive difference `x - y = d` (`y < x`). -/
def diffCount (A : List Nat) (d : Nat) : Nat :=
  sumL A (fun x => sumL A (fun y => if decide (y < x) && (x - y == d) then 1 else 0))

/-- **Sidon Positive-Difference Uniqueness (`[propext, Quot.sound]` / elementary)**:
    In a Sidon set, every positive difference `x - y` (`y < x`) uniquely determines `(x, y)`. -/
theorem sidon_pos_diff_unique (A : List Nat) (hSid : IsSidon A)
    {x1 y1 x2 y2 : Nat} (hx1 : x1 ∈ A) (hy1 : y1 ∈ A) (hx2 : x2 ∈ A) (hy2 : y2 ∈ A)
    (h1 : y1 < x1) (h2 : y2 < x2) (hdiff : x1 - y1 = x2 - y2) :
    x1 = x2 ∧ y1 = y2 := by
  have hsum : x1 + y2 = x2 + y1 := by omega
  cases hSid x1 hx1 y2 hy2 x2 hx2 y1 hy1 hsum with
  | inl hxx => exact ⟨hxx, by omega⟩
  | inr hxy => omega

/-- If a `0/1` predicate `Q` holds for at most one element in a `Nodup` list `L`, its sum is `≤ 1`. -/
theorem sumL_unique_le_one (L : List Nat) (Q : Nat → Bool) (hnod : L.Nodup)
    (huniq : ∀ y1 ∈ L, ∀ y2 ∈ L, Q y1 = true → Q y2 = true → y1 = y2) :
    sumL L (fun y => if Q y then 1 else 0) ≤ 1 := by
  induction L with
  | nil => simp [sumL]
  | cons y ys ih =>
    have hy_not : y ∉ ys := (List.nodup_cons.mp hnod).1
    have hys_nod : ys.Nodup := (List.nodup_cons.mp hnod).2
    change (if Q y then 1 else 0) + sumL ys (fun z => if Q z then 1 else 0) ≤ 1
    cases hQy : Q y with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih hys_nod (fun z1 hz1 z2 hz2 =>
        huniq z1 (List.mem_cons_of_mem y hz1) z2 (List.mem_cons_of_mem y hz2))
    | true =>
      have hzero : sumL ys (fun z => if Q z then 1 else 0) = 0 := by
        have hz : sumL ys (fun z => if Q z then 1 else 0) = sumL ys (fun _ => 0) := by
          apply sumL_congr
          intro z hz
          cases h : Q z with
          | false => rfl
          | true =>
            have heq := huniq y List.mem_cons_self z (List.mem_cons_of_mem y hz) hQy h
            exact False.elim (hy_not (heq ▸ hz))
        rw [hz, sumL_const]; simp
      rw [hzero]; simp

/-- 2D uniqueness bound: if `P x y` holds for at most one pair `(x, y)` in `L1 × L2` (`Nodup`),
    the double sum is `≤ 1`. -/
theorem sumL_unique_pair_le_one (L1 L2 : List Nat) (P : Nat → Nat → Bool)
    (hnod1 : L1.Nodup) (hnod2 : L2.Nodup)
    (huniq : ∀ x1 ∈ L1, ∀ y1 ∈ L2, ∀ x2 ∈ L1, ∀ y2 ∈ L2,
      P x1 y1 = true → P x2 y2 = true → x1 = x2 ∧ y1 = y2) :
    sumL L1 (fun x => sumL L2 (fun y => if P x y then 1 else 0)) ≤ 1 := by
  have hex : ∀ x, 0 < sumL L2 (fun y => if P x y then 1 else 0) → ∃ y ∈ L2, P x y = true := by
    intro x hpos
    clear hnod1 hnod2 huniq
    induction L2 with
    | nil => simp [sumL] at hpos
    | cons y ys ih =>
      change 0 < (if P x y then 1 else 0) + sumL ys (fun z => if P x z then 1 else 0) at hpos
      cases hP : P x y with
      | true => exact ⟨y, List.mem_cons_self, hP⟩
      | false =>
        rw [hP] at hpos
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
        obtain ⟨z, hz, hPz⟩ := ih hpos
        exact ⟨z, List.mem_cons_of_mem y hz, hPz⟩
  induction L1 with
  | nil => simp [sumL]
  | cons x xs ih =>
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnod1).1
    have hxs_nod : xs.Nodup := (List.nodup_cons.mp hnod1).2
    change sumL L2 (fun y => if P x y then 1 else 0) +
      sumL xs (fun x' => sumL L2 (fun y => if P x' y then 1 else 0)) ≤ 1
    cases hrow : sumL L2 (fun y => if P x y then 1 else 0) with
    | zero =>
      rw [Nat.zero_add]
      exact ih hxs_nod (fun x1 hx1 y1 hy1 x2 hx2 y2 hy2 =>
        huniq x1 (List.mem_cons_of_mem x hx1) y1 hy1 x2 (List.mem_cons_of_mem x hx2) y2 hy2)
    | succ k =>
      have hle1 : sumL L2 (fun y => if P x y then 1 else 0) ≤ 1 :=
        sumL_unique_le_one L2 (P x) hnod2 (fun y1 hy1 y2 hy2 h1 h2 =>
          (huniq x List.mem_cons_self y1 hy1 x List.mem_cons_self y2 hy2 h1 h2).2)
      obtain ⟨y0, hy0, hPy0⟩ := hex x (by omega)
      have htail0 : sumL xs (fun x' => sumL L2 (fun y => if P x' y then 1 else 0)) = 0 := by
        have houter : sumL xs (fun x' => sumL L2 (fun y => if P x' y then 1 else 0)) =
            sumL xs (fun _ => 0) := by
          apply sumL_congr
          intro x' hx'
          have hinner : sumL L2 (fun y => if P x' y then 1 else 0) = sumL L2 (fun _ => 0) := by
            apply sumL_congr
            intro y hy
            cases hP : P x' y with
            | false => rfl
            | true =>
              have hxx := (huniq x List.mem_cons_self y0 hy0 x' (List.mem_cons_of_mem x hx') y hy hPy0 hP).1
              exact False.elim (hx_not (hxx ▸ hx'))
          rw [hinner, sumL_const]; simp
        rw [houter, sumL_const]; simp
      rw [htail0] at *
      omega

/-- Every positive difference `d ≥ 1` occurs at most once (`diffCount A d ≤ 1`) in a `Nodup` Sidon set. -/
theorem sidon_diffCount_le_one (A : List Nat) (d : Nat)
    (hnod : A.Nodup) (hSid : IsSidon A) :
    diffCount A d ≤ 1 := by
  unfold diffCount
  apply sumL_unique_pair_le_one A A _ hnod hnod
  intro x1 hx1 y1 hy1 x2 hx2 y2 hy2 h1 h2
  have h1' : y1 < x1 ∧ x1 - y1 = d := by
    cases hlt : decide (y1 < x1) with
    | false => rw [hlt] at h1; cases h1
    | true =>
      rw [hlt, Bool.true_and] at h1
      exact ⟨of_decide_eq_true hlt, eq_of_beq_true h1⟩
  have h2' : y2 < x2 ∧ x2 - y2 = d := by
    cases hlt : decide (y2 < x2) with
    | false => rw [hlt] at h2; cases h2
    | true =>
      rw [hlt, Bool.true_and] at h2
      exact ⟨of_decide_eq_true hlt, eq_of_beq_true h2⟩
  exact sidon_pos_diff_unique A hSid hx1 hy1 hx2 hy2 h1'.1 h2'.1 (by omega)

/-- Diagonal count in `A × A` equals `A.length` when `A.Nodup`. -/
theorem sumL_diag_eq_length (A : List Nat) (hnod : A.Nodup) :
    sumL A (fun x => sumL A (fun y => if x == y then 1 else 0)) = A.length := by
  have hrow : ∀ x ∈ A, sumL A (fun y => if x == y then 1 else 0) = 1 := by
    intro x hx
    induction A with
    | nil => cases hx
    | cons z zs ih =>
      have hz_not : z ∉ zs := (List.nodup_cons.mp hnod).1
      have hzs_nod : zs.Nodup := (List.nodup_cons.mp hnod).2
      change (if x == z then 1 else 0) + sumL zs (fun y => if x == y then 1 else 0) = 1
      cases Nat.decEq x z with
      | isTrue hxz =>
        subst hxz
        have h0 : sumL zs (fun y => if x == y then 1 else 0) = 0 := by
          clear ih hx hnod hzs_nod
          induction zs with
          | nil => rfl
          | cons w ws ihw =>
            have hne : x ≠ w := fun h => hz_not (h ▸ List.mem_cons_self)
            change (if x == w then 1 else 0) + _ = 0
            rw [beq_false_of_ne hne, ihw (fun hm => hz_not (List.mem_cons_of_mem w hm))]
            rfl
        rw [beq_true_of_eq rfl, h0]; rfl
      | isFalse hxz =>
        have hmem_zs : x ∈ zs := by
          cases hx with
          | head => exact False.elim (hxz rfl)
          | tail _ h => exact h
        rw [beq_false_of_ne hxz]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih hzs_nod hmem_zs
  have haux : ∀ L : List Nat, (∀ x ∈ L, x ∈ A) →
      sumL L (fun x => sumL A (fun y => if x == y then 1 else 0)) = L.length := by
    intro L hsub
    induction L with
    | nil => rfl
    | cons x xs ih =>
      change sumL A (fun y => if x == y then 1 else 0) + _ = xs.length + 1
      rw [hrow x (hsub x List.mem_cons_self),
          ih (fun z hz => hsub z (List.mem_cons_of_mem x hz))]
      omega
  exact haux A (fun _ h => h)

/-- Total count `∑_{x, y ∈ A} 1 = |A| * |A|`. -/
theorem sumL_all_pairs (A : List Nat) :
    sumL A (fun _ => sumL A (fun _ => 1)) = A.length * A.length := by
  have ha : sumL A (fun _ => 1) = A.length := by rw [sumL_const]; omega
  have h1 : sumL A (fun _ => sumL A (fun _ => 1)) = sumL A (fun _ => A.length) :=
    sumL_congr A _ _ (fun _ _ => ha)
  rw [h1, sumL_const]

/-- **Erdős–Turán Sidon Interval Packing Bound (Pure `Nat`, Zero Mathlib)**:
    For any `Nodup` Sidon subset `A ⊆ [0, M]`, `|A| * (|A| - 1) ≤ 2 * M`. -/
theorem sidon_interval_packing_bound (A : List Nat) (M : Nat)
    (hnod : A.Nodup) (hSid : IsSidon A) (hM : ∀ x ∈ A, x ≤ M) :
    A.length * (A.length - 1) ≤ 2 * M := by
  have htri : ∀ x y : Nat,
      1 = (if x == y then 1 else 0) +
          ((if decide (y < x) then 1 else 0) + (if decide (x < y) then 1 else 0)) := by
    intro x y
    cases Nat.decEq x y with
    | isTrue hxy =>
      subst hxy
      have hnot : ¬ (x < x) := Nat.lt_irrefl x
      rw [beq_true_of_eq rfl, decide_eq_false hnot]; rfl
    | isFalse hxy =>
      rw [beq_false_of_ne hxy]
      cases hlt : decide (y < x) with
      | true =>
        have hyx : y < x := of_decide_eq_true hlt
        have hnot : ¬ (x < y) := by omega
        rw [decide_eq_false hnot]; rfl
      | false =>
        have hnot : ¬ (y < x) := of_decide_eq_false hlt
        have hxy' : x < y := by omega
        rw [decide_eq_true hxy']; rfl
  have htot : A.length * A.length =
      A.length + 2 * sumL A (fun x => sumL A (fun y => if decide (y < x) then 1 else 0)) := by
    rw [← sumL_all_pairs A, ← sumL_diag_eq_length A hnod]
    have hexp : sumL A (fun _ => sumL A (fun _ => 1)) =
        sumL A (fun x => sumL A (fun y => if x == y then 1 else 0)) +
          (sumL A (fun x => sumL A (fun y => if decide (y < x) then 1 else 0)) +
            sumL A (fun x => sumL A (fun y => if decide (x < y) then 1 else 0))) := by
      rw [← sumL_add, ← sumL_add]
      apply sumL_congr
      intro x _
      rw [← sumL_add, ← sumL_add]
      exact sumL_congr A _ _ (fun y _ => htri x y)
    rw [hexp]
    have hsym := sumL_swap A A (fun x y => if decide (x < y) then 1 else 0)
    omega
  -- Bound `∑_{y < x} 1 = ∑_{j < M} diffCount A (j + 1) ≤ M`:
  have hord : sumL A (fun x => sumL A (fun y => if decide (y < x) then 1 else 0)) ≤ M := by
    have hbydiff : sumL A (fun x => sumL A (fun y => if decide (y < x) then 1 else 0)) =
        sumRange M (fun j => diffCount A (j + 1)) := by
      unfold diffCount
      have hpt : ∀ x ∈ A, ∀ y ∈ A,
          (if decide (y < x) then 1 else 0) =
            sumRange M (fun j => if decide (y < x) && (x - y == j + 1) then 1 else 0) := by
        intro x hx y _
        cases hlt : decide (y < x) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          unfold sumRange
          rw [sumI_const]; simp
        | true =>
          have hyx : y < x := of_decide_eq_true hlt
          have hxM : x ≤ M := hM x hx
          have hidx : x - y - 1 < M := by omega
          simp only [↓reduceIte, Bool.true_and]
          have hrew : sumRange M (fun j => if x - y == j + 1 then 1 else 0) =
              sumRange M (fun j => if x - y - 1 == j then 1 else 0) := by
            apply sumI_congr
            intro i _
            have hb : (x - y == 0 + i + 1) = (x - y - 1 == 0 + i) := by
              cases h1 : (x - y - 1 == 0 + i) with
              | true =>
                have heq := eq_of_beq_true h1
                exact beq_true_of_eq (by omega)
              | false =>
                have hne : x - y ≠ 0 + i + 1 := fun h => by
                  have : x - y - 1 = 0 + i := by omega
                  rw [beq_true_of_eq this] at h1; cases h1
                exact beq_false_of_ne hne
            rw [hb]
          rw [hrew, sumRange_delta M (x - y - 1) (fun _ => 1) hidx]
      rw [← sumL_sumRange_swap]
      apply sumL_congr
      intro x hx
      rw [← sumL_sumRange_swap]
      exact sumL_congr A _ _ (fun y hy => hpt x hx y hy)
    rw [hbydiff]
    unfold sumRange
    calc sumI 0 M (fun j => diffCount A (j + 1))
        ≤ sumI 0 M (fun _ => 1) :=
          sumI_le_sumI 0 M _ _ (fun i _ => sidon_diffCount_le_one A (0 + i + 1) hnod hSid)
      _ = M := by rw [sumI_const]; omega
  cases hlen : A.length with
  | zero => simp
  | succ k =>
    rw [hlen] at htot
    have hk : k + 1 - 1 = k := by omega
    rw [hk]
    have hsq : (k + 1) * (k + 1) = (k + 1) + (k + 1) * k := by
      calc (k + 1) * (k + 1)
          = (k + 1) * k + (k + 1) * 1 := by rw [Nat.mul_add]
        _ = (k + 1) + (k + 1) * k := by rw [Nat.mul_one]; omega
    omega

/-- Helper: if `y < x ≤ M`, `0 < q`, and `x % q = y % q`, then `x - y = ((k) + 1) * q`
    for a unique index `k < M / q` (namely `k = x / q - y / q - 1`). -/
private theorem mod_eq_diff_multiple {x y M q : Nat}
    (hq : 0 < q) (hyx : y < x) (hxM : x ≤ M) (hmod : x % q = y % q) :
    ∃ k, k < M / q ∧ x - y = (k + 1) * q := by
  have hx := Nat.div_add_mod x q
  have hy := Nat.div_add_mod y q
  have hdiv_lt : y / q < x / q := by
    cases Nat.lt_or_ge (y / q) (x / q) with
    | inl h => exact h
    | inr h =>
      have hmul := Nat.mul_le_mul_left q h
      omega
  let m := x / q - y / q
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have hm_eq : x - y = m * q := by
    dsimp only [m]
    rw [Nat.sub_mul, Nat.mul_comm (x / q) q, Nat.mul_comm (y / q) q]
    omega
  have hm_le : m ≤ M / q := by
    cases Nat.lt_or_ge (M / q) m with
    | inr h => exact h
    | inl hgt =>
      have h1 : M / q + 1 ≤ m := by omega
      have h2 : (M / q + 1) * q ≤ m * q := Nat.mul_le_mul_right q h1
      have h3 : (M / q + 1) * q = q * (M / q) + q := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (M / q) q]
      have hMdiv := Nat.div_add_mod M q
      have hMmod := Nat.mod_lt M hq
      omega
  refine ⟨m - 1, by omega, ?_⟩
  have hm1 : m - 1 + 1 = m := by omega
  rw [hm1, hm_eq]

/-- **Stage 2 Main Theorem — Sidon Mod-`q` Collision Energy Upper Bound**:
    For any `Nodup` Sidon subset `A ⊆ [0, M]` and `0 < q`,
      `modEnergyN A q ≤ A.length + 2 * (M / q)`. -/
theorem sidon_modEnergy_upper_bound (A : List Nat) (M q : Nat)
    (hq : 0 < q) (hnod : A.Nodup) (hSid : IsSidon A) (hM : ∀ x ∈ A, x ≤ M) :
    modEnergyN A q ≤ A.length + 2 * (M / q) := by
  rw [← pairModCollisions_eq_modEnergyN A q hq]
  unfold pairModCollisions
  have htri : ∀ x y : Nat,
      (if x % q == y % q then 1 else 0) =
        (if x == y then 1 else 0) +
          ((if decide (y < x) && (x % q == y % q) then 1 else 0) +
            (if decide (x < y) && (x % q == y % q) then 1 else 0)) := by
    intro x y
    cases Nat.decEq x y with
    | isTrue hxy =>
      subst hxy
      have hnot : ¬ (x < x) := Nat.lt_irrefl x
      rw [beq_true_of_eq rfl, beq_true_of_eq rfl, decide_eq_false hnot]; rfl
    | isFalse hxy =>
      rw [beq_false_of_ne hxy]
      cases hlt : decide (y < x) with
      | true =>
        have hyx : y < x := of_decide_eq_true hlt
        have hnot : ¬ (x < y) := by omega
        rw [decide_eq_false hnot]
        cases (x % q == y % q) <;> rfl
      | false =>
        have hnot : ¬ (y < x) := of_decide_eq_false hlt
        have hxy' : x < y := by omega
        rw [decide_eq_true hxy']
        cases (x % q == y % q) <;> rfl
  have hsplit : sumL A (fun x => sumL A (fun y => if x % q == y % q then 1 else 0)) =
      A.length +
        2 * sumL A (fun x => sumL A (fun y => if decide (y < x) && (x % q == y % q) then 1 else 0)) := by
    rw [← sumL_diag_eq_length A hnod]
    have hexp : sumL A (fun x => sumL A (fun y => if x % q == y % q then 1 else 0)) =
        sumL A (fun x => sumL A (fun y => if x == y then 1 else 0)) +
          (sumL A (fun x => sumL A (fun y => if decide (y < x) && (x % q == y % q) then 1 else 0)) +
            sumL A (fun x => sumL A (fun y => if decide (x < y) && (x % q == y % q) then 1 else 0))) := by
      rw [← sumL_add, ← sumL_add]
      apply sumL_congr
      intro x _
      rw [← sumL_add, ← sumL_add]
      exact sumL_congr A _ _ (fun y _ => htri x y)
    rw [hexp]
    have hsym : sumL A (fun x => sumL A (fun y => if decide (x < y) && (x % q == y % q) then 1 else 0)) =
        sumL A (fun y => sumL A (fun x => if decide (x < y) && (y % q == x % q) then 1 else 0)) := by
      rw [sumL_swap]
      apply sumL_congr
      intro y _
      apply sumL_congr
      intro x _
      have hcomm : (x % q == y % q) = (y % q == x % q) := by
        cases hb : (x % q == y % q) with
        | true => exact (beq_true_of_eq (eq_of_beq_true hb).symm).symm
        | false =>
          have hne : y % q ≠ x % q := fun h => by
            rw [beq_true_of_eq h.symm] at hb; cases hb
          exact (beq_false_of_ne hne).symm
      rw [hcomm]
    omega
  rw [hsplit]
  -- Bound the upper-triangular mod-`q` collisions by `∑_{j < M / q} diffCount A ((j + 1) * q) ≤ M / q`:
  have hord : sumL A (fun x => sumL A (fun y => if decide (y < x) && (x % q == y % q) then 1 else 0)) ≤
      M / q := by
    have hpt : ∀ x ∈ A, ∀ y ∈ A,
        (if decide (y < x) && (x % q == y % q) then 1 else 0) ≤
          sumRange (M / q) (fun j => if decide (y < x) && (x - y == (j + 1) * q) then 1 else 0) := by
      intro x hx y _
      cases hlt : decide (y < x) with
      | false => simp
      | true =>
        cases hmod : (x % q == y % q) with
        | false => simp
        | true =>
          have hyx : y < x := of_decide_eq_true hlt
          have hmeq : x % q = y % q := eq_of_beq_true hmod
          obtain ⟨k, hk_lt, hk_eq⟩ := mod_eq_diff_multiple hq hyx (hM x hx) hmeq
          simp only [Bool.true_and, ↓reduceIte]
          have hrew : sumRange (M / q) (fun j => if x - y == (j + 1) * q then 1 else 0) =
              sumRange (M / q) (fun j => if k == j then 1 else 0) := by
            apply sumI_congr
            intro i _
            rw [hk_eq]
            have hb : ((k + 1) * q == (0 + i + 1) * q) = (k == 0 + i) := by
              cases hk : (k == 0 + i) with
              | true =>
                rw [eq_of_beq_true hk]
                exact beq_true_of_eq rfl
              | false =>
                have hne : (k + 1) * q ≠ (0 + i + 1) * q := by
                  intro heq
                  have hk1 : k + 1 = 0 + i + 1 := Nat.eq_of_mul_eq_mul_right hq heq
                  have hki : k = 0 + i := by omega
                  rw [beq_true_of_eq hki] at hk; cases hk
                exact beq_false_of_ne hne
            rw [hb]
          rw [hrew, sumRange_delta (M / q) k (fun _ => 1) hk_lt]
          exact Nat.le_refl 1
    have hle_sum : sumL A (fun x => sumL A (fun y => if decide (y < x) && (x % q == y % q) then 1 else 0)) ≤
        sumRange (M / q) (fun j => diffCount A ((j + 1) * q)) := by
      unfold diffCount
      rw [← sumL_sumRange_swap]
      apply sumL_le_sumL
      intro x hx
      rw [← sumL_sumRange_swap]
      apply sumL_le_sumL
      intro y hy
      exact hpt x hx y hy
    have hcap : sumRange (M / q) (fun j => diffCount A ((j + 1) * q)) ≤ M / q := by
      unfold sumRange
      calc sumI 0 (M / q) (fun j => diffCount A ((j + 1) * q))
          ≤ sumI 0 (M / q) (fun _ => 1) :=
            sumI_le_sumI 0 (M / q) _ _ (fun i _ => sidon_diffCount_le_one A ((0 + i + 1) * q) hnod hSid)
        _ = M / q := by rw [sumI_const]; omega
    exact Nat.le_trans hle_sum hcap
  omega

/-! ## Section 4: Stage 3 — Form II Chained Emergence (Sidon × Antipodal Obstruction) -/

/-- **Form II Chained Master Inequality (`sidon_sum_avoidance_quadratic_bound`)**:
    Chaining Stage 1 (`antipodal_modEnergy_lower_bound`) with Stage 2 (`sidon_modEnergy_upper_bound`)
    eliminates `modEnergyN A q` and proves that every `Nodup` Sidon subset `A ⊆ [0, M]`
    avoiding pairwise sums `≡ 0 (mod q)` (`1 ≤ q`) satisfies:
      `|A|² ≤ ⌊(q - 1) / 2⌋ * (|A| + 2 * ⌊M / q⌋)`. -/
theorem sidon_sum_avoidance_quadratic_bound (A : List Nat) (M q : Nat)
    (hq : 1 ≤ q) (hnod : A.Nodup) (hSid : IsSidon A) (hM : ∀ x ∈ A, x ≤ M)
    (havoid : ∀ x ∈ A, ∀ y ∈ A, (x + y) % q ≠ 0) :
    A.length * A.length ≤ ((q - 1) / 2) * (A.length + 2 * (M / q)) := by
  have hlow := antipodal_modEnergy_lower_bound A q hq havoid
  have hup := sidon_modEnergy_upper_bound A M q hq hnod hSid hM
  exact Nat.le_trans hlow (Nat.mul_le_mul_left ((q - 1) / 2) hup)

/-- **4× Quadratic Compression for Mod-4 Sum-Avoiding Sidon Sets (`q = 4 = 2²`)**:
    Any `Nodup` Sidon set `A ⊆ [0, M]` whose pairwise sums are not divisible by `4`
    (in particular, any Sidon set with squarefree pairwise sums as in `L-erdos-p1103`)
    satisfies `|A| * (|A| - 1) ≤ 2 * ⌊M / 4⌋` — a **4× quadratic tightening** over `2 * M`! -/
theorem sidon_mod4_fourfold_compression (A : List Nat) (M : Nat)
    (hnod : A.Nodup) (hSid : IsSidon A) (hM : ∀ x ∈ A, x ≤ M)
    (havoid4 : ∀ x ∈ A, ∀ y ∈ A, (x + y) % 4 ≠ 0) :
    A.length * (A.length - 1) ≤ 2 * (M / 4) := by
  have h := sidon_sum_avoidance_quadratic_bound A M 4 (by omega) hnod hSid hM havoid4
  have h1 : (4 - 1) / 2 = 1 := rfl
  rw [h1, Nat.one_mul] at h
  cases hlen : A.length with
  | zero => simp
  | succ k =>
    rw [hlen] at h
    have hk : k + 1 - 1 = k := by omega
    rw [hk]
    have hsq : (k + 1) * (k + 1) = (k + 1) + (k + 1) * k := by
      calc (k + 1) * (k + 1)
          = (k + 1) * k + (k + 1) * 1 := by rw [Nat.mul_add]
        _ = (k + 1) + (k + 1) * k := by rw [Nat.mul_one]; omega
    omega

/-- **Forced `q`-Divisible Pair-Sum Obstruction for Sidon Sets (`p1103` Finite Engine)**:
    Whenever `⌊(q - 1) / 2⌋ * (|A| + 2 * ⌊M / q⌋) < |A|²` (`1 ≤ q`), EVERY `Nodup` Sidon
    subset `A ⊆ [0, M]` is forced to contain `x ∈ A` and `y ∈ A` with `q ∣ (x + y)`.
    Setting `q = p * p` yields an unconditional forced prime-square pair-sum collision `p² ∣ (x + y)`. -/
theorem sidon_forces_divisible_pair_sum (A : List Nat) (M q : Nat)
    (hq : 1 ≤ q) (hnod : A.Nodup) (hSid : IsSidon A) (hM : ∀ x ∈ A, x ≤ M)
    (hexceed : ((q - 1) / 2) * (A.length + 2 * (M / q)) < A.length * A.length) :
    ∃ x ∈ A, ∃ y ∈ A, q ∣ (x + y) := by
  -- Constructive search over the finite list `A × A` using decidability of `(x + y) % q == 0`!
  have hsearch : (∃ x ∈ A, ∃ y ∈ A, (x + y) % q = 0) ∨
      (∀ x ∈ A, ∀ y ∈ A, (x + y) % q ≠ 0) := by
    clear hq hnod hSid hM hexceed
    have h1 : ∀ L1 : List Nat,
        (∃ x ∈ L1, ∃ y ∈ A, (x + y) % q = 0) ∨ (∀ x ∈ L1, ∀ y ∈ A, (x + y) % q ≠ 0) := by
      intro L1
      induction L1 with
      | nil => exact Or.inr (fun _ hm => False.elim (List.not_mem_nil hm))
      | cons x xs ih1 =>
        have h2 : ∀ L2 : List Nat,
            (∃ y ∈ L2, (x + y) % q = 0) ∨ (∀ y ∈ L2, (x + y) % q ≠ 0) := by
          intro L2
          induction L2 with
          | nil => exact Or.inr (fun _ hm => False.elim (List.not_mem_nil hm))
          | cons y ys ih2 =>
            cases Nat.decEq ((x + y) % q) 0 with
            | isTrue h0 => exact Or.inl ⟨y, List.mem_cons_self, h0⟩
            | isFalse hne =>
              cases ih2 with
              | inl hhit =>
                obtain ⟨z, hz, hz0⟩ := hhit
                exact Or.inl ⟨z, List.mem_cons_of_mem y hz, hz0⟩
              | inr hmiss =>
                exact Or.inr (fun z hz => by
                  cases hz with
                  | head => exact hne
                  | tail _ hz' => exact hmiss z hz')
        cases h2 A with
        | inl hrow_hit =>
          obtain ⟨y, hy, hy0⟩ := hrow_hit
          exact Or.inl ⟨x, List.mem_cons_self, y, hy, hy0⟩
        | inr hrow_miss =>
          cases ih1 with
          | inl htail_hit =>
            obtain ⟨x', hx', y, hy, h0⟩ := htail_hit
            exact Or.inl ⟨x', List.mem_cons_of_mem x hx', y, hy, h0⟩
          | inr htail_miss =>
            exact Or.inr (fun x' hx' y hy => by
              cases hx' with
              | head => exact hrow_miss y hy
              | tail _ hx'' => exact htail_miss x' hx'' y hy)
    exact h1 A
  cases hsearch with
  | inl hhit =>
    obtain ⟨x, hx, y, hy, hmod0⟩ := hhit
    exact ⟨x, hx, y, hy, Nat.dvd_of_mod_eq_zero hmod0⟩
  | inr havoid =>
    have hle := sidon_sum_avoidance_quadratic_bound A M q hq hnod hSid hM havoid
    omega

/-! ## Section 5: Zero-Axiom Kernel Sharpness & Boundary Witnesses (`GX-Genesis §6.7`) -/

/-- Decidable Sidon checker for 0-axiom kernel certificates. -/
def isSidonB (A : List Nat) : Bool :=
  A.all (fun a => A.all (fun b => A.all (fun c => A.all (fun d =>
    !(a + b == c + d) || (a == c) || (a == d)))))

/-- Decidable mod-`q` sum-avoidance checker for 0-axiom kernel certificates. -/
def sumAvoidB (A : List Nat) (q : Nat) : Bool :=
  A.all (fun x => A.all (fun y => !((x + y) % q == 0)))

/-- **Zero-Axiom Four-Pillar Sharpness & Obstruction Certificate (`decide`, 0 Axioms)**:
    1. **Erdős–Turán Sidon Tightness**: Singer set `S₄ = [0, 1, 4, 6]` on `[0, 6]` is Sidon
       and achieves exact equality `|S₄| * (|S₄| - 1) = 12 = 2 * 6`.
    2. **Antipodal Parseval Amplification Tightness (`q = 9 = 3²`)**: Sidon set `B₄ = [1, 2, 6, 13]`
       avoids `9 ∣ (x + y)` (`sumAvoidB B₄ 9 = true`), occupies `4 = (9 - 1) / 2` mod-9 fibers
       `{1, 2, 6, 4}` (one from each antipodal pair `{1,8}, {2,7}, {3,6}, {4,5}`), and achieves
       exact equality in BOTH `|B₄|² = 16 = 4 * modEnergyN B₄ 9`
       and `(9 + 1) * |B₄|² = 160 = (9 - 1) * (9 * modEnergyN B₄ 9 - |B₄|²)`.
    3. **Mod-4 4× Sidon Compression Tightness (`q = 4 = 2²`)**: `A₂ = [1, 5]` on `[0, 6]` is Sidon,
       avoids `4 ∣ (x + y)`, and achieves exact equality `|A₂| * (|A₂| - 1) = 2 = 2 * (6 / 4)`.
    4. **Forced `3² ∣ (x + y)` Obstruction on Positive Sidon Set (`S₇ = [1, 2, 5, 11, 19, 24, 26]`)**:
       `S₇ ⊆ [1, 26]` is Sidon, satisfies `((9 - 1) / 2) * (7 + 2 * (26 / 9)) = 44 < 49 = 7²`,
       and indeed exhibits forced `3² = 9`-divisible pair sums `(1 + 26) % 9 = 0` and `(19 + 26) % 9 = 0`. -/
theorem sidon_antipodal_energy_demo :
    -- (1) Singer Sidon tightness on [0, 6]
    (isSidonB [0, 1, 4, 6] = true ∧ 4 * (4 - 1) = 2 * 6) ∧
    -- (2) Exact antipodal Parseval amplification tightness at q = 9 = 3²
    (isSidonB [1, 2, 6, 13] = true ∧
      sumAvoidB [1, 2, 6, 13] 9 = true ∧
      modEnergyN [1, 2, 6, 13] 9 = 4 ∧
      4 * 4 = ((9 - 1) / 2) * modEnergyN [1, 2, 6, 13] 9 ∧
      (9 + 1) * 16 = (9 - 1) * (9 * modEnergyN [1, 2, 6, 13] 9 - 16)) ∧
    -- (3) Mod-4 4× Sidon compression tightness on [0, 6]
    (isSidonB [1, 5] = true ∧
      sumAvoidB [1, 5] 4 = true ∧
      2 * (2 - 1) = 2 * (6 / 4)) ∧
    -- (4) Forced 3² = 9 pair-sum collision on positive 7-element Sidon set S₇ ⊆ [1, 26]
    (isSidonB [1, 2, 5, 11, 19, 24, 26] = true ∧
      ((9 - 1) / 2) * (7 + 2 * (26 / 9)) < 7 * 7 ∧
      (1 + 26) % 9 = 0 ∧ (19 + 26) % 9 = 0) := by
  decide

end SidonAntipodalEnergyObstruction

#print axioms SidonAntipodalEnergyObstruction.pairModCollisions_eq_modEnergyN
#print axioms SidonAntipodalEnergyObstruction.antipodal_modEnergy_lower_bound
#print axioms SidonAntipodalEnergyObstruction.antipodal_nontrivial_energy_amplification
#print axioms SidonAntipodalEnergyObstruction.sidon_interval_packing_bound
#print axioms SidonAntipodalEnergyObstruction.sidon_modEnergy_upper_bound
#print axioms SidonAntipodalEnergyObstruction.sidon_sum_avoidance_quadratic_bound
#print axioms SidonAntipodalEnergyObstruction.sidon_mod4_fourfold_compression
#print axioms SidonAntipodalEnergyObstruction.sidon_forces_divisible_pair_sum
#print axioms SidonAntipodalEnergyObstruction.sidon_antipodal_energy_demo
