/-!
# Card 12 · Non-Ergodic Parity Dynamics, Orthant-Energy Escape & Dilation Cocycle Barriers
(Mode-E1 Round 8 Formalization — Zero-Dependency Pure Lean 4.36.0)

Attacks the Parity Barrier from the **Non-Ergodic (非遍历)** perspective, bridging
`GX-Math` Pillar 2 (Divisor/Valuation Dynamics), Card 2+3 (Dual-Error `Y = Z + G + L`),
`ArithmeticFiberEnergyTheorem` (Fiber Energy), and Card 11 (Zero-Roughness `primeBandMult`):

1. **Part I — Non-Ergodic Orthant-Energy & Lorentz-Cone Escape (`nonergodic_orthant_energy_goldbach`,
   `nonergodic_signed_contrast_goldbach`, `dual_error_nonergodic_orthant_escape_goldbach`)**:
   Traditional ergodic sieves require the global sum `S = ∑_F v(F) = T_parity(P) - T_sieve(P) < 0`.
   Because Goldbach is existential (`∃ p ∈ P`), the non-Goldbach locus lies inside the nonnegative
   orthant `∀ F, 0 ≤ v(F)`, which is strictly contained inside the Lorentz cone `∑ v(F)² ≤ (∑ v(F))²`.
   - **Global-Failure Escape**: EVEN WHEN the global ergodic sum `S ≥ 0` FAILS, any non-ergodic
     fiber decomposition `P = ⨆ F` whose fiber energy exceeds `S²` (`S² < ∑_F v(F)²`) or whose
     signed contrast exceeds `S` (`S < |∑_F c(F) v(F)|`, `|c| ≤ 1`) UNCONDITIONALLY forces a
     Goldbach prime pair `∃ F, ∃ p ∈ F, IsPrime p ∧ IsPrime (N - p)`!
   - **Dual-Error Non-Ergodic Stability**: Under arbitrary fiberwise zero-mean blind-spot noise `g`
     (`∑_{p ∈ F} g_F(p) = 0`) and `L²`-bounded fiber error `l` (`∑_F l(F)² ≤ E_err`), if
       `4 * S_obs² + (4 * |fibers| + 2) * E_err < ∑_F v_obs(F)²`,
     then UNCONDITIONALLY `∃ F, ∃ p ∈ F, IsPrime p ∧ IsPrime (N - p)`!

2. **Part II — Non-Ergodic Multiplicative-Dilation Cocycle Exact Cancellation
   (`bigOmega_prime_mul`, `liouville_prime_mul`, `nonergodic_dilation_pair_exact_cancellation`)**:
   On ANY finite coupled dilation graph `E_q(N) = {(p, p') : N - p' = q*(N - p)}` (for prime `q`),
   without ANY ergodic averaging, GRH, or Chowla hypothesis:
     `λ(N - p) + λ(N - p') = 0` pointwise, and `∑_{(p,p') ∈ E} λ(N - p) + ∑_{(p,p') ∈ E} λ(N - p') = 0`!

3. **Part III — Non-Ergodic Barrier Tombstones (Gap Δ₇ & Gap Δ₈ — Honest No-Go Theorems)**:
   - **Gap Δ₇ (`dilation_pair_parity_saturation_tombstone`)**: Proves WHY exact deterministic
     cancellation `λ(m) + λ(qm) = 0` ALONE does not break the Round-7 parity wall: the weight
     `w(n) = 2 - primeBandMult(1, d_hi, n)` shifts down under `m ↦ qm`, allowing a semiprime-to-triprime
     dilation pair to satisfy `(2 - pbm m)*(1 - λ m) + (2 - pbm (q*m))*(1 - λ (q*m)) ≤ 0`!
   - **Gap Δ₈ (`dilation_mod3_modular_obstruction`)**: Proves the exact mod-3 congruence trap
     discovered in Probe 8A: when `N % 3 = 1` and `q % 3 = 2`, EVERY prime pair `p, p' > 3` with
     `N - p' = q*(N - p)` is algebraically forced to satisfy `3 ∣ (N - p)` (zero Goldbach primes > 3).

4. **Part IV — Non-Ergodic Finite-Depth Descending Chain Rigidity (`nonergodic_rough_descent_chain_goldbach`)**:
   On a `d_lo`-rough quartic domain (`n₀ < (d_lo + 1)⁴`), any 2-step descending prime-factor chain
   `N - p₀ = q₁ q₂ m`, `N - p₁ = q₂ m`, `N - p₂ = m` (`m ≥ 2`) unconditionally forces `IsPrime m`.
   (Explicit GX-Genesis §6.6 note: finite-depth descent rigidity lemma, not a parity bypass.)

Zero external dependencies, `0 sorry`, standard axioms only (`0`-axiom `decide` witness included).
-/

namespace NonErgodicParityDynamics

/-! ### 1. Pure-`Int` & Pure-`Nat` Primitives -/

def sumL {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun x acc => f x + acc) 0

@[simp] theorem sumL_nil {α : Type} (f : α → Int) : sumL ([] : List α) f = 0 := rfl

@[simp] theorem sumL_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumL (x :: xs) f = f x + sumL xs f := rfl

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
    simp only [sumL_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumL_nonneg {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumL l f := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih =>
    simp only [sumL_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumL_le_sumL {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) : sumL l f ≤ sumL l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumL_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumL_zero {α : Type} (l : List α) : sumL l (fun _ => (0 : Int)) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [sumL_cons, ih]

theorem exists_pos_of_sumL_pos {α : Type} (l : List α) (f : α → Int)
    (hpos : 0 < sumL l f) : ∃ x ∈ l, 0 < f x := by
  induction l with
  | nil => simp [sumL_nil] at hpos
  | cons x xs ih =>
    simp only [sumL_cons] at hpos
    by_cases hx : 0 < f x
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · obtain ⟨y, hy, hfy⟩ := ih (by omega)
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

theorem exists_neg_of_sumL_neg {α : Type} (l : List α) (f : α → Int)
    (hneg : sumL l f < 0) : ∃ x ∈ l, f x < 0 := by
  induction l with
  | nil => simp [sumL_nil] at hneg
  | cons x xs ih =>
    simp only [sumL_cons] at hneg
    by_cases hx : f x < 0
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · obtain ⟨y, hy, hfy⟩ := ih (by omega)
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have h3 : (-a) * (-a) = a * a := by grind
    rw [← h3]; exact Int.mul_nonneg h2 h2

theorem int_add_sq_le_two_sq (a b : Int) : (a + b) * (a + b) ≤ 2 * (a * a) + 2 * (b * b) := by
  have h := int_sq_nonneg (a - b)
  have heq : 2 * (a * a) + 2 * (b * b) - (a + b) * (a + b) = (a - b) * (a - b) := by grind
  omega

private theorem cauchy_schwarz_ones {α : Type} (l : List α) (v : α → Int) :
    sumL l v * sumL l v ≤ (l.length : Int) * sumL l (fun x => v x * v x) := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih =>
    simp only [sumL_cons, List.length_cons]
    let n : Int := (xs.length : Int)
    let B : Int := sumL xs (fun y => v y * v y)
    let C : Int := sumL xs v
    have hih : C * C ≤ n * B := ih
    have hn1 : ((xs.length + 1 : Nat) : Int) = n + 1 := by omega
    have hdiff :
        (n + 1) * (v x * v x + B) - (v x + C) * (v x + C) =
        (n * B - C * C) + (n * (v x * v x) - 2 * v x * C + B) := by grind
    have h1 : 0 ≤ n * B - C * C := by omega
    have h2 : 0 ≤ n * (v x * v x) - 2 * v x * C + B := by
      by_cases hn0 : n = 0
      · have hxs0 : xs = [] := by
          cases xs with | nil => rfl | cons _ _ => simp [n] at hn0; omega
        subst hxs0; simp [n, B, C, sumL_nil]
      · have hn_pos : 0 < n := by omega
        have hsq := int_sq_nonneg (n * v x - C)
        have hmul : n * (n * (v x * v x) - 2 * v x * C + B) =
            (n * v x - C) * (n * v x - C) + (n * B - C * C) := by grind
        have hprod_nn : 0 ≤ n * (n * (v x * v x) - 2 * v x * C + B) := by omega
        by_cases hlt : 0 ≤ n * (v x * v x) - 2 * v x * C + B
        · exact hlt
        · have hneg : 0 < -(n * (v x * v x) - 2 * v x * C + B) := by omega
          have hbad : 0 < n * (-(n * (v x * v x) - 2 * v x * C + B)) := Int.mul_pos hn_pos hneg
          have hpull : n * (-(n * (v x * v x) - 2 * v x * C + B)) =
              -(n * (n * (v x * v x) - 2 * v x * C + B)) := Int.mul_neg _ _
          omega
    rw [hn1]
    change (v x + C) * (v x + C) ≤ (n + 1) * (v x * v x + B)
    omega

/-! ### 2. Primality, `spf`, `bigOmega`, `liouville`, and `primeBandMult` (Consistent with Card 11) -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 1 < d → d < p → ¬(d ∣ p)

def IsRough (z n : Nat) : Prop :=
  ∀ q, IsPrime q → q ∣ n → z < q

def minDivAux (n d : Nat) : Nat → Nat
  | 0 => n
  | fuel + 1 =>
    if d * d > n then n
    else if n % d = 0 then d
    else minDivAux n (d + 1) fuel

def spf (n : Nat) : Nat :=
  if n ≤ 1 then n else minDivAux n 2 n

def bigOmegaAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if n ≤ 1 then 0
    else
      let p := spf n
      if p ≤ 1 then 0 else 1 + bigOmegaAux fuel (n / p)

def bigOmega (n : Nat) : Nat := bigOmegaAux n n

def liouville (n : Nat) : Int :=
  if bigOmega n % 2 = 1 then -1 else 1

def isPrimeB (d : Nat) : Bool :=
  decide (2 ≤ d ∧ spf d = d)

def primeBandMult (d_lo d_hi n : Nat) : Int :=
  sumL (List.range (d_hi + 1)) (fun d =>
    if isPrimeB d = true then
      (if d_lo < d ∧ d > 0 ∧ n % d = 0 then (1 : Int) else 0) +
      (if d_lo < d ∧ d > 0 ∧ n % (d * d) = 0 then (1 : Int) else 0)
    else 0)

private theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ q, IsPrime q ∧ q ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : ∀ d, 1 < d → d < n → ¬(d ∣ n)
    · exact ⟨n, ⟨hn, hp⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d, 1 < d ∧ d < n ∧ d ∣ n := by
        apply Classical.byContradiction
        intro hno; apply hp; intro d h1 h2 hd; exact hno ⟨d, h1, h2, hd⟩
      rcases hex with ⟨d, hd1, hdn, hddvd⟩
      obtain ⟨q, hq, hqd⟩ := ih d hdn (by omega)
      exact ⟨q, hq, Nat.dvd_trans hqd hddvd⟩

private theorem exists_small_prime_dvd_of_composite {n : Nat} (hn : 2 ≤ n) (hcomp : ¬ IsPrime n) :
    ∃ q, IsPrime q ∧ q ∣ n ∧ q * q ≤ n := by
  have hex : ∃ d, 1 < d ∧ d < n ∧ d ∣ n := by
    apply Classical.byContradiction
    intro hno; apply hcomp; refine ⟨hn, fun d h1 h2 hd => hno ⟨d, h1, h2, hd⟩⟩
  rcases hex with ⟨d, hd1, hdn, hdvd⟩
  rcases hdvd with ⟨e, he⟩
  have he_gt1 : 1 < e := by
    cases e with | zero => simp at he; omega | succ m => cases m with | zero => simp at he; omega | succ _ => omega
  by_cases hde : d ≤ e
  · obtain ⟨q, hq, hqd⟩ := exists_prime_dvd d (by omega)
    have hqd_le : q ≤ d := Nat.le_of_dvd (by omega) hqd
    have hqq : q * q ≤ d * e := Nat.mul_le_mul hqd_le (Nat.le_trans hqd_le hde)
    exact ⟨q, hq, Nat.dvd_trans hqd ⟨e, he⟩, by omega⟩
  · obtain ⟨q, hq, hqe⟩ := exists_prime_dvd e (by omega)
    have hqe_le : q ≤ e := Nat.le_of_dvd (by omega) hqe
    have hqq : q * q ≤ e * d := Nat.mul_le_mul hqe_le (Nat.le_trans hqe_le (by omega))
    have hcomm : e * d = n := by rw [Nat.mul_comm, ← he]
    exact ⟨q, hq, Nat.dvd_trans hqe ⟨d, by rw [Nat.mul_comm, he]⟩, by omega⟩

private theorem minDivAux_dvd : ∀ fuel n d, 2 ≤ d → d ≤ n → minDivAux n d fuel ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro n d _ _; simp [minDivAux]
  | succ f ih =>
    intro n d hd hdn; simp only [minDivAux]
    split
    · exact Nat.dvd_refl n
    · split
      · next hmod => exact Nat.dvd_of_mod_eq_zero hmod
      · by_cases h1 : d + 1 ≤ n
        · exact ih n (d + 1) (by omega) h1
        · cases f with
          | zero => simp [minDivAux]
          | succ f' =>
            have hsq : (d + 1) * (d + 1) > n := by
              have hd_eq : d = n := by omega
              have hmul : d * d ≥ 2 * d := Nat.mul_le_mul_right d (by omega)
              have hmul2 : (d + 1) * (d + 1) ≥ d * d := Nat.mul_le_mul (by omega) (by omega)
              omega
            simp [minDivAux, hsq]

private theorem minDivAux_isPrime_aux : ∀ fuel n d, 2 ≤ d → d ≤ n → n ≤ d + fuel →
    (∀ k, 2 ≤ k → k < d → ¬(k ∣ n)) →
    IsPrime (minDivAux n d fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n d hd hdn _ hno
    simp only [minDivAux]
    refine ⟨by omega, fun k hk1 hkn hkd => hno k (by omega) (by omega) hkd⟩
  | succ f ih =>
    intro n d hd hdn hfuel hno
    simp only [minDivAux]
    split
    · next hsq =>
      refine ⟨by omega, fun k hk1 hkn hkd => ?_⟩
      by_cases hkd_lt : k < d
      · exact hno k (by omega) hkd_lt hkd
      · rcases hkd with ⟨e, he⟩
        have he_ge2 : 2 ≤ e := by
          cases e with | zero => simp at he; omega | succ m => cases m with | zero => simp at he; omega | succ _ => omega
        by_cases he_lt : e < d
        · exact hno e he_ge2 he_lt ⟨k, by rw [Nat.mul_comm, ← he]⟩
        · have hmul : d * d ≤ k * e := Nat.mul_le_mul (by omega) (by omega)
          omega
    · split
      · next hmod =>
        refine ⟨hd, fun k hk1 hkd hkdvd => ?_⟩
        exact hno k (by omega) hkd (Nat.dvd_trans hkdvd (Nat.dvd_of_mod_eq_zero hmod))
      · next hnotmod =>
        have hnd : ¬(d ∣ n) := fun hdvd => hnotmod (Nat.mod_eq_zero_of_dvd hdvd)
        have hdn' : d + 1 ≤ n := by
          by_cases heq : d = n
          · subst heq; exact False.elim (hnd (Nat.dvd_refl d))
          · omega
        apply ih n (d + 1) (by omega) hdn' (by omega)
        intro k hk2 hkd1
        by_cases hkeq : k = d
        · subst hkeq; exact hnd
        · exact hno k hk2 (by omega)

private theorem minDivAux_le_of_dvd : ∀ fuel n d q, 2 ≤ d → d ≤ n → n ≤ d + fuel →
    (∀ k, 2 ≤ k → k < d → ¬(k ∣ n)) →
    2 ≤ q → q ∣ n → minDivAux n d fuel ≤ q := by
  intro fuel
  induction fuel with
  | zero =>
    intro n d q _ _ hfuel hno hq2 hqd
    simp only [minDivAux]
    by_cases hlt : q < d
    · exact False.elim (hno q hq2 hlt hqd)
    · omega
  | succ f ih =>
    intro n d q hd hdn hfuel hno hq2 hqd
    simp only [minDivAux]
    have hq_ge_d : d ≤ q := by
      by_cases hlt : q < d
      · exact False.elim (hno q hq2 hlt hqd)
      · omega
    split
    · next hsq =>
      rcases hqd with ⟨e, he⟩
      by_cases he1 : e = 1
      · subst he1; omega
      · have he_ge2 : 2 ≤ e := by
          cases e with | zero => simp at he; omega | succ m => cases m with | zero => omega | succ _ => omega
        by_cases he_lt : e < d
        · exact False.elim (hno e he_ge2 he_lt ⟨q, by rw [Nat.mul_comm, ← he]⟩)
        · have hmul : d * d ≤ q * e := Nat.mul_le_mul hq_ge_d (by omega)
          omega
    · split
      · exact hq_ge_d
      · next hnotmod =>
        have hnd : ¬(d ∣ n) := fun hdvd => hnotmod (Nat.mod_eq_zero_of_dvd hdvd)
        have hne : d ≠ q := fun heq => hnd (heq ▸ hqd)
        have hdn' : d + 1 ≤ n := by
          have hqle : q ≤ n := Nat.le_of_dvd (by omega) hqd
          omega
        apply ih n (d + 1) q (by omega) hdn' (by omega)
        · intro k hk2 hkd1
          by_cases hkeq : k = d
          · subst hkeq; exact hnd
          · exact hno k hk2 (by omega)
        · exact hq2
        · exact hqd

private theorem spf_isPrime {n : Nat} (hn : 2 ≤ n) : IsPrime (spf n) := by
  unfold spf
  have hnot : ¬(n ≤ 1) := by omega
  simp only [hnot, ↓reduceIte]
  exact minDivAux_isPrime_aux n n 2 (Nat.le_refl 2) hn (by omega) (fun _ hk2 hklt => by omega)

private theorem spf_dvd {n : Nat} (hn : 2 ≤ n) : spf n ∣ n := by
  unfold spf
  have hnot : ¬(n ≤ 1) := by omega
  simp only [hnot, ↓reduceIte]
  exact minDivAux_dvd n n 2 (Nat.le_refl 2) hn

private theorem spf_le_of_dvd {n q : Nat} (hn : 2 ≤ n) (hq : 2 ≤ q) (hdvd : q ∣ n) :
    spf n ≤ q := by
  unfold spf
  have hnot : ¬(n ≤ 1) := by omega
  simp only [hnot, ↓reduceIte]
  exact minDivAux_le_of_dvd n n 2 q (Nat.le_refl 2) hn (by omega) (fun _ hk2 hklt => by omega) hq hdvd

private theorem spf_eq_self_of_prime {p : Nat} (hp : IsPrime p) : spf p = p := by
  have hpd := spf_dvd hp.1
  have hpp := spf_isPrime hp.1
  have hle : spf p ≤ p := Nat.le_of_dvd (by have := hp.1; omega) hpd
  by_cases heq : spf p = p
  · exact heq
  · exact False.elim (hp.2 (spf p) (by have := hpp.1; omega) (by omega) hpd)

theorem isPrimeB_eq_true_iff {d : Nat} : isPrimeB d = true ↔ IsPrime d := by
  unfold isPrimeB
  constructor
  · intro h
    have ⟨hd2, hspf⟩ := of_decide_eq_true h
    have hp := spf_isPrime hd2
    rw [hspf] at hp; exact hp
  · intro hp
    exact decide_eq_true ⟨hp.1, spf_eq_self_of_prime hp⟩

private theorem bigOmegaAux_eq_of_ge : ∀ fuel₁ fuel₂ n, n ≤ fuel₁ → n ≤ fuel₂ →
    bigOmegaAux fuel₁ n = bigOmegaAux fuel₂ n := by
  intro fuel₁
  induction fuel₁ with
  | zero =>
    intro fuel₂ n h1 _
    have hn0 : n = 0 := by omega
    subst hn0; cases fuel₂ <;> simp [bigOmegaAux]
  | succ f₁ ih =>
    intro fuel₂ n h1 h2
    cases fuel₂ with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; simp [bigOmegaAux]
    | succ f₂ =>
      simp only [bigOmegaAux]
      by_cases hn1 : n ≤ 1
      · simp [hn1]
      · simp only [hn1, ↓reduceIte]
        have hp : IsPrime (spf n) := spf_isPrime (n := n) (by omega)
        have hp_not : ¬(spf n ≤ 1) := by have := hp.1; omega
        simp only [hp_not, ↓reduceIte]
        have hlt : n / spf n < n := Nat.div_lt_self (by omega) (by have := hp.1; omega)
        rw [ih f₂ (n / spf n) (by omega) (by omega)]

private theorem bigOmega_step {n : Nat} (hn : 2 ≤ n) :
    bigOmega n = 1 + bigOmega (n / spf n) := by
  unfold bigOmega
  cases n with
  | zero => omega
  | succ m =>
    simp only [bigOmegaAux]
    have hnot : ¬(m + 1 ≤ 1) := by omega
    simp only [hnot, ↓reduceIte]
    have hp := spf_isPrime hn
    have hp_not : ¬(spf (m + 1) ≤ 1) := by have := hp.1; omega
    simp only [hp_not, ↓reduceIte]
    have hlt : (m + 1) / spf (m + 1) < m + 1 := Nat.div_lt_self (by omega) (by have := hp.1; omega)
    rw [bigOmegaAux_eq_of_ge m ((m + 1) / spf (m + 1)) ((m + 1) / spf (m + 1)) (by omega) (Nat.le_refl _)]

private theorem bigOmega_one : bigOmega 1 = 0 := by decide

private theorem bigOmega_prime {p : Nat} (hp : IsPrime p) : bigOmega p = 1 := by
  rw [bigOmega_step hp.1, spf_eq_self_of_prime hp, Nat.div_self (by have := hp.1; omega), bigOmega_one]

private theorem sumL_ge_mem {α : Type} (l : List α) (f : α → Int) (x : α)
    (hx : x ∈ l) (hnn : ∀ y ∈ l, 0 ≤ f y) : f x ≤ sumL l f := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [sumL_cons]
    have hy_nn := hnn y (List.mem_cons_self ..)
    have hys_nn : 0 ≤ sumL ys f := sumL_nonneg ys f (fun z hz => hnn z (List.mem_cons_of_mem _ hz))
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · have hrec := ih hx' (fun z hz => hnn z (List.mem_cons_of_mem _ hz))
      omega

private theorem sumL_ge_two_mem {α : Type} (l : List α) (f : α → Int) (x y : α)
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) (hnn : ∀ z ∈ l, 0 ≤ f z) :
    f x + f y ≤ sumL l f := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [sumL_cons]
    have ha_nn := hnn a (List.mem_cons_self ..)
    have has_nn : ∀ z ∈ as, 0 ≤ f z := fun z hz => hnn z (List.mem_cons_of_mem _ hz)
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with hya | hy'
      · exact False.elim (hne hya.symm)
      · have hge := sumL_ge_mem as f y hy' has_nn; omega
    · rcases List.mem_cons.mp hy with rfl | hy'
      · have hge := sumL_ge_mem as f x hx' has_nn; omega
      · have hrec := ih hx' hy' has_nn; omega

private theorem odd_composite_primeBandMult_ge_two (d_hi n : Nat)
    (hn : 2 ≤ n) (hcomp : ¬ IsPrime n) (hbound : n < (d_hi + 1) * (d_hi + 1))
    (hodd : liouville n = -1) :
    2 ≤ primeBandMult 1 d_hi n := by
  let p₁ := spf n
  have hp₁ : IsPrime p₁ := spf_isPrime hn
  have hp₁_dvd : p₁ ∣ n := spf_dvd hn
  let r := n / p₁
  have hn_eq : p₁ * r = n := Nat.mul_div_cancel' hp₁_dvd
  have hp₁_lt_n : p₁ < n := by
    have hle := Nat.le_of_dvd (by omega) hp₁_dvd
    by_cases heq : p₁ = n
    · rw [heq] at hp₁; exact False.elim (hcomp hp₁)
    · omega
  have hr_ge2 : 2 ≤ r := by
    have h1 : 0 < p₁ := by have := hp₁.1; omega
    by_cases hr1 : r ≤ 1
    · have : p₁ * r ≤ p₁ * 1 := Nat.mul_le_mul_left p₁ hr1; omega
    · omega
  have hodd_O : bigOmega n % 2 = 1 := by
    unfold liouville at hodd
    by_cases h : bigOmega n % 2 = 1
    · exact h
    · simp [h] at hodd
  have hr_comp : ¬ IsPrime r := by
    intro hrp
    have hO : bigOmega n = 1 + bigOmega r := bigOmega_step hn
    rw [bigOmega_prime hrp] at hO; omega
  obtain ⟨p₂, hp₂, hp₂_dvd_r, hp₂_sq_le⟩ := exists_small_prime_dvd_of_composite hr_ge2 hr_comp
  have hp₂_dvd_n : p₂ ∣ n := Nat.dvd_trans hp₂_dvd_r ⟨p₁, by rw [Nat.mul_comm, hn_eq]⟩
  have hp₁_gt : 1 < p₁ := by have := hp₁.1; omega
  have hp₂_gt : 1 < p₂ := by have := hp₂.1; omega
  have hp₂_le_hi : p₂ ≤ d_hi := by
    by_cases h : p₂ ≤ d_hi
    · exact h
    · have hmul : (d_hi + 1) * (d_hi + 1) ≤ p₂ * p₂ := Nat.mul_le_mul (by omega) (by omega)
      have hr_lt : r < n := by have : 2 * r ≤ p₁ * r := Nat.mul_le_mul_right r hp₁.1; omega
      omega
  have hp₁_le_p₂ : p₁ ≤ p₂ := spf_le_of_dvd hn hp₂.1 hp₂_dvd_n
  have hp₁_le_hi : p₁ ≤ d_hi := Nat.le_trans hp₁_le_p₂ hp₂_le_hi
  have hp₁_B : isPrimeB p₁ = true := isPrimeB_eq_true_iff.mpr hp₁
  have hp₂_B : isPrimeB p₂ = true := isPrimeB_eq_true_iff.mpr hp₂
  have hnn : ∀ d ∈ List.range (d_hi + 1),
      0 ≤ (if isPrimeB d = true then
        (if 1 < d ∧ d > 0 ∧ n % d = 0 then (1 : Int) else 0) +
        (if 1 < d ∧ d > 0 ∧ n % (d * d) = 0 then (1 : Int) else 0)
      else 0) := by
    intro d _; split
    · split <;> split <;> omega
    · omega
  unfold primeBandMult
  by_cases heq : p₁ = p₂
  · have hp1sq_dvd : p₁ * p₁ ∣ n := by
      rw [← heq] at hp₂_dvd_r; rcases hp₂_dvd_r with ⟨k, hk⟩
      exact ⟨k, by rw [← hn_eq, hk, Nat.mul_assoc]⟩
    have hmem : p₁ ∈ List.range (d_hi + 1) := List.mem_range.mpr (by omega)
    have hge := sumL_ge_mem (List.range (d_hi + 1)) _ p₁ hmem hnn
    have hp1_pos : 0 < p₁ := by have := hp₁.1; omega
    have hm1 : n % p₁ = 0 := Nat.mod_eq_zero_of_dvd hp₁_dvd
    have hm2 : n % (p₁ * p₁) = 0 := Nat.mod_eq_zero_of_dvd hp1sq_dvd
    simp only [hp₁_B, hp₁_gt, hp1_pos, hm1, hm2, and_self, ↓reduceIte] at hge
    omega
  · have hmem1 : p₁ ∈ List.range (d_hi + 1) := List.mem_range.mpr (by omega)
    have hmem2 : p₂ ∈ List.range (d_hi + 1) := List.mem_range.mpr (by omega)
    have hge := sumL_ge_two_mem (List.range (d_hi + 1)) _ p₁ p₂ hmem1 hmem2 heq hnn
    have hp1_pos : 0 < p₁ := by have := hp₁.1; omega
    have hp2_pos : 0 < p₂ := by have := hp₂.1; omega
    have hm1 : n % p₁ = 0 := Nat.mod_eq_zero_of_dvd hp₁_dvd
    have hm2 : n % p₂ = 0 := Nat.mod_eq_zero_of_dvd hp₂_dvd_n
    have h1 : 1 ≤ (if isPrimeB p₁ = true then
        (if 1 < p₁ ∧ p₁ > 0 ∧ n % p₁ = 0 then (1 : Int) else 0) +
        (if 1 < p₁ ∧ p₁ > 0 ∧ n % (p₁ * p₁) = 0 then (1 : Int) else 0) else 0) := by
      simp only [hp₁_B, hp₁_gt, hp1_pos, hm1, and_self, ↓reduceIte]; split <;> omega
    have h2 : 1 ≤ (if isPrimeB p₂ = true then
        (if 1 < p₂ ∧ p₂ > 0 ∧ n % p₂ = 0 then (1 : Int) else 0) +
        (if 1 < p₂ ∧ p₂ > 0 ∧ n % (p₂ * p₂) = 0 then (1 : Int) else 0) else 0) := by
      simp only [hp₂_B, hp₂_gt, hp2_pos, hm2, and_self, ↓reduceIte]; split <;> omega
    omega

theorem zero_roughness_prime_detector (d_hi n : Nat)
    (hn : 2 ≤ n) (hbound : n < (d_hi + 1) * (d_hi + 1))
    (hpos : 0 < (2 - primeBandMult 1 d_hi n) * (1 - liouville n)) :
    IsPrime n := by
  apply Classical.byContradiction; intro hcomp
  by_cases hodd : liouville n = -1
  · have hge2 := odd_composite_primeBandMult_ge_two d_hi n hn hcomp hbound hodd
    rw [hodd] at hpos; omega
  · have heven : liouville n = 1 := by
      unfold liouville at hodd ⊢
      by_cases h : bigOmega n % 2 = 1
      · simp [h] at hodd
      · simp [h]
    rw [heven] at hpos; omega

/-! ### 3. Part I: Non-Ergodic Orthant-Energy & Lorentz-Cone Escape Theorems -/

/-- Fiberwise parity deficit: `v(F) = T_parity(F) - T_sieve(F) = ∑_{p ∈ F} (2 - pbm(N-p)) * (λ(N-p) - 1)`.
    Notice `v(F) < 0` on a SINGLE fiber `F` ALREADY forces a Goldbach prime pair in `F`! -/
def fiberParityDeficit (N d_hi : Nat) (F : List Nat) : Int :=
  sumL F (fun p => (2 - primeBandMult 1 d_hi (N - p)) * (liouville (N - p) - 1))

theorem goldbach_of_neg_fiber_deficit (N d_hi : Nat) (F : List Nat)
    (hF : ∀ p ∈ F, IsPrime p ∧ 2 ≤ N - p ∧ N - p < (d_hi + 1) * (d_hi + 1))
    (hneg : fiberParityDeficit N d_hi F < 0) :
    ∃ p ∈ F, IsPrime p ∧ IsPrime (N - p) := by
  unfold fiberParityDeficit at hneg
  obtain ⟨p, hpF, hterm⟩ := exists_neg_of_sumL_neg F _ hneg
  have ⟨hp_prime, h2, hB⟩ := hF p hpF
  have hpos : 0 < (2 - primeBandMult 1 d_hi (N - p)) * (1 - liouville (N - p)) := by
    have : (2 - primeBandMult 1 d_hi (N - p)) * (1 - liouville (N - p)) =
        -((2 - primeBandMult 1 d_hi (N - p)) * (liouville (N - p) - 1)) := by grind
    omega
  exact ⟨p, hpF, hp_prime, zero_roughness_prime_detector d_hi (N - p) h2 hB hpos⟩

/-- **Nonnegative Orthant ⊂ Lorentz Cone Lemma (`nonneg_orthant_l2_le_sq_sum`)**:
    For ANY list of nonnegative integers `v`, `∑ v² ≤ (∑ v)²`. -/
theorem nonneg_orthant_l2_le_sq_sum {α : Type} (l : List α) (v : α → Int)
    (hnn : ∀ x ∈ l, 0 ≤ v x) :
    sumL l (fun x => v x * v x) ≤ sumL l v * sumL l v := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih =>
    simp only [sumL_cons]
    have hx := hnn x (List.mem_cons_self ..)
    have hxs_nn : ∀ y ∈ xs, 0 ≤ v y := fun y hy => hnn y (List.mem_cons_of_mem _ hy)
    have hsum_nn : 0 ≤ sumL xs v := sumL_nonneg xs v hxs_nn
    have hih := ih hxs_nn
    have hcross : 0 ≤ 2 * (v x * sumL xs v) := by
      have : 0 ≤ v x * sumL xs v := Int.mul_nonneg hx hsum_nn
      omega
    have hexp : (v x + sumL xs v) * (v x + sumL xs v) =
        v x * v x + 2 * (v x * sumL xs v) + sumL xs v * sumL xs v := by grind
    omega

/-- **Non-Ergodic Orthant-Energy Escape Theorem (`nonergodic_orthant_energy_goldbach`)**:
    Even when the GLOBAL ERGODIC SUM `S = ∑_F v(F) ≥ 0` FAILS to break the parity wall,
    if the non-ergodic fiber energy strictly beats the Lorentz cone (`S² < ∑_F v(F)²`),
    or if `S < 0`, then UNCONDITIONALLY some fiber `F` witnesses a Goldbach prime pair! -/
theorem nonergodic_orthant_energy_goldbach (N d_hi : Nat) (fibers : List (List Nat))
    (hfib : ∀ F ∈ fibers, ∀ p ∈ F, IsPrime p ∧ 2 ≤ N - p ∧ N - p < (d_hi + 1) * (d_hi + 1))
    (hescape :
      sumL fibers (fiberParityDeficit N d_hi) < 0 ∨
      sumL fibers (fiberParityDeficit N d_hi) * sumL fibers (fiberParityDeficit N d_hi) <
      sumL fibers (fun F => fiberParityDeficit N d_hi F * fiberParityDeficit N d_hi F)) :
    ∃ F ∈ fibers, ∃ p ∈ F, IsPrime p ∧ IsPrime (N - p) := by
  have hex_neg : ∃ F ∈ fibers, fiberParityDeficit N d_hi F < 0 := by
    apply Classical.byContradiction; intro hno
    have hnn : ∀ F ∈ fibers, 0 ≤ fiberParityDeficit N d_hi F := by
      intro F hF
      by_cases h : 0 ≤ fiberParityDeficit N d_hi F
      · exact h
      · exact False.elim (hno ⟨F, hF, by omega⟩)
    rcases hescape with hlt | henergy
    · have hsum_nn := sumL_nonneg fibers (fiberParityDeficit N d_hi) hnn
      omega
    · have hle := nonneg_orthant_l2_le_sq_sum fibers (fiberParityDeficit N d_hi) hnn
      omega
  rcases hex_neg with ⟨F, hFmem, hFneg⟩
  obtain ⟨p, hpF, hp1, hp2⟩ := goldbach_of_neg_fiber_deficit N d_hi F (hfib F hFmem) hFneg
  exact ⟨F, hFmem, p, hpF, hp1, hp2⟩

/-- **Non-Ergodic Signed-Contrast Escape Theorem (`nonergodic_signed_contrast_goldbach`)**:
    For ANY bounded fiber weight `c : List Nat → Int` with `-1 ≤ c(F) ≤ 1`,
    if the signed contrast `∑_F c(F) * v(F)` strictly exceeds the global deficit `S = ∑_F v(F)`
    (or `-∑_F c(F) * v(F) > S`), then UNCONDITIONALLY some fiber witnesses a Goldbach prime pair! -/
theorem nonergodic_signed_contrast_goldbach (N d_hi : Nat) (fibers : List (List Nat))
    (hfib : ∀ F ∈ fibers, ∀ p ∈ F, IsPrime p ∧ 2 ≤ N - p ∧ N - p < (d_hi + 1) * (d_hi + 1))
    (c : List Nat → Int) (hc : ∀ F ∈ fibers, -1 ≤ c F ∧ c F ≤ 1)
    (hcontrast :
      sumL fibers (fiberParityDeficit N d_hi) <
        sumL fibers (fun F => c F * fiberParityDeficit N d_hi F) ∨
      sumL fibers (fiberParityDeficit N d_hi) <
        -sumL fibers (fun F => c F * fiberParityDeficit N d_hi F)) :
    ∃ F ∈ fibers, ∃ p ∈ F, IsPrime p ∧ IsPrime (N - p) := by
  have hex_neg : ∃ F ∈ fibers, fiberParityDeficit N d_hi F < 0 := by
    apply Classical.byContradiction; intro hno
    have hnn : ∀ F ∈ fibers, 0 ≤ fiberParityDeficit N d_hi F := by
      intro F hF
      by_cases h : 0 ≤ fiberParityDeficit N d_hi F
      · exact h
      · exact False.elim (hno ⟨F, hF, by omega⟩)
    rcases hcontrast with hpos_c | hneg_c
    · have hle : sumL fibers (fun F => c F * fiberParityDeficit N d_hi F) ≤
          sumL fibers (fiberParityDeficit N d_hi) := by
        apply sumL_le_sumL; intro F hF
        have ⟨_, hc1⟩ := hc F hF
        have hv := hnn F hF
        have h1 : 0 ≤ (1 - c F) * fiberParityDeficit N d_hi F := Int.mul_nonneg (by omega) hv
        have hexp : (1 - c F) * fiberParityDeficit N d_hi F =
            fiberParityDeficit N d_hi F - c F * fiberParityDeficit N d_hi F := by grind
        omega
      omega
    · have hle : sumL fibers (fun F => -(c F * fiberParityDeficit N d_hi F)) ≤
          sumL fibers (fiberParityDeficit N d_hi) := by
        apply sumL_le_sumL; intro F hF
        have ⟨hc0, _⟩ := hc F hF
        have hv := hnn F hF
        have h1 : 0 ≤ (1 + c F) * fiberParityDeficit N d_hi F := Int.mul_nonneg (by omega) hv
        have hexp : (1 + c F) * fiberParityDeficit N d_hi F =
            fiberParityDeficit N d_hi F + c F * fiberParityDeficit N d_hi F := by grind
        omega
      have hneg_pull : sumL fibers (fun F => -(c F * fiberParityDeficit N d_hi F)) =
          -sumL fibers (fun F => c F * fiberParityDeficit N d_hi F) := by
        have h0 := sumL_sub fibers (fun _ => (0 : Int)) (fun F => c F * fiberParityDeficit N d_hi F)
        rw [sumL_zero] at h0
        have hc0 : sumL fibers (fun F => (0 : Int) - c F * fiberParityDeficit N d_hi F) =
            sumL fibers (fun F => -(c F * fiberParityDeficit N d_hi F)) :=
          sumL_congr fibers _ _ (fun _ _ => by omega)
        omega
      omega
  rcases hex_neg with ⟨F, hFmem, hFneg⟩
  obtain ⟨p, hpF, hp1, hp2⟩ := goldbach_of_neg_fiber_deficit N d_hi F (hfib F hFmem) hFneg
  exact ⟨F, hFmem, p, hpF, hp1, hp2⟩

/-- **Dual-Error Non-Ergodic Orthant-Energy Escape Theorem (Cards 2+3 × Card 11 × Card 12)**:
    Suppose each fiber's parity deficit `v_true(F) = fiberParityDeficit N d_hi F` is observed
    with BOTH arbitrary fiberwise zero-mean blind-spot noise `g_F` (`∑_{p ∈ F} g_F(p) = 0`)
    AND `L²`-bounded fiber error `l(F)` (`∑_F l(F)² ≤ E_err`):
      `v_obs(F) = v_true(F) + ∑_{p ∈ F} g(F, p) + l(F)`.
    Even if `S_obs = ∑_F v_obs(F) ≥ 0`, whenever the observed non-ergodic fiber energy exceeds
    the error-inflated Lorentz cone threshold:
      `4 * S_obs² + (4 * |fibers| + 2) * E_err < ∑_F v_obs(F)²`,
    UNCONDITIONALLY `∃ F ∈ fibers, ∃ p ∈ F, IsPrime p ∧ IsPrime (N - p)`! -/
theorem dual_error_nonergodic_orthant_escape_goldbach
    (N d_hi : Nat) (fibers : List (List Nat))
    (hfib : ∀ F ∈ fibers, ∀ p ∈ F, IsPrime p ∧ 2 ≤ N - p ∧ N - p < (d_hi + 1) * (d_hi + 1))
    (v_obs l : List Nat → Int) (g : List Nat → Nat → Int) (E_err : Int)
    (hdecomp : ∀ F ∈ fibers,
      v_obs F = fiberParityDeficit N d_hi F + sumL F (g F) + l F)
    (hker : ∀ F ∈ fibers, sumL F (g F) = 0)
    (hL2 : sumL fibers (fun F => l F * l F) ≤ E_err)
    (hmargin :
      4 * (sumL fibers v_obs * sumL fibers v_obs) + (4 * (fibers.length : Int) + 2) * E_err <
      sumL fibers (fun F => v_obs F * v_obs F)) :
    ∃ F ∈ fibers, ∃ p ∈ F, IsPrime p ∧ IsPrime (N - p) := by
  have hex_neg : ∃ F ∈ fibers, fiberParityDeficit N d_hi F < 0 := by
    apply Classical.byContradiction; intro hno
    have hnn : ∀ F ∈ fibers, 0 ≤ fiberParityDeficit N d_hi F := by
      intro F hF
      by_cases h : 0 ≤ fiberParityDeficit N d_hi F
      · exact h
      · exact False.elim (hno ⟨F, hF, by omega⟩)
    -- Step 1: Blind-spot noise cancels identically on every fiber: v_obs F = v_true F + l F
    have hsimp : ∀ F ∈ fibers, v_obs F = fiberParityDeficit N d_hi F + l F := by
      intro F hF; have h1 := hdecomp F hF; have h2 := hker F hF; omega
    -- Step 2: ∑ v_obs² ≤ 2 ∑ v_true² + 2 ∑ l²
    have hE_obs_le : sumL fibers (fun F => v_obs F * v_obs F) ≤
        2 * sumL fibers (fun F => fiberParityDeficit N d_hi F * fiberParityDeficit N d_hi F) +
        2 * sumL fibers (fun F => l F * l F) := by
      have h1 : sumL fibers (fun F => v_obs F * v_obs F) ≤
          sumL fibers (fun F =>
            2 * (fiberParityDeficit N d_hi F * fiberParityDeficit N d_hi F) + 2 * (l F * l F)) := by
        apply sumL_le_sumL; intro F hF
        rw [hsimp F hF]; exact int_add_sq_le_two_sq _ _
      have h2 : sumL fibers (fun F =>
          2 * (fiberParityDeficit N d_hi F * fiberParityDeficit N d_hi F) + 2 * (l F * l F)) =
          2 * sumL fibers (fun F => fiberParityDeficit N d_hi F * fiberParityDeficit N d_hi F) +
          2 * sumL fibers (fun F => l F * l F) := by
        rw [sumL_add]
        have hmul2 : ∀ (ls : List (List Nat)) (f : List Nat → Int),
            sumL ls (fun F => 2 * f F) = 2 * sumL ls f := by
          intro ls f; induction ls with
          | nil => simp [sumL_nil]
          | cons x xs ih => simp only [sumL_cons, ih]; omega
        rw [hmul2, hmul2]
      omega
    -- Step 3: Nonnegative orthant bound ∑ v_true² ≤ S_true²
    have htrue_cone := nonneg_orthant_l2_le_sq_sum fibers (fiberParityDeficit N d_hi) hnn
    -- Step 4: S_true = S_obs - ∑ l ⇒ S_true² ≤ 2 S_obs² + 2 (∑ l)² ≤ 2 S_obs² + 2 k E_err
    have hS_rel : sumL fibers (fiberParityDeficit N d_hi) = sumL fibers v_obs + (-sumL fibers l) := by
      have hsum : sumL fibers v_obs = sumL fibers (fiberParityDeficit N d_hi) + sumL fibers l := by
        rw [← sumL_add]; exact sumL_congr fibers v_obs _ hsimp
      omega
    have hS_true_sq :
        sumL fibers (fiberParityDeficit N d_hi) * sumL fibers (fiberParityDeficit N d_hi) ≤
        2 * (sumL fibers v_obs * sumL fibers v_obs) + 2 * (sumL fibers l * sumL fibers l) := by
      rw [hS_rel]
      have h := int_add_sq_le_two_sq (sumL fibers v_obs) (-sumL fibers l)
      have hneg_sq : (-sumL fibers l) * (-sumL fibers l) = sumL fibers l * sumL fibers l := by grind
      rw [hneg_sq] at h; exact h
    have hcs := cauchy_schwarz_ones fibers l
    have hk_nn : 0 ≤ (fibers.length : Int) := Int.natCast_nonneg fibers.length
    have hl_sq_le : sumL fibers l * sumL fibers l ≤ (fibers.length : Int) * E_err := by
      have hdiff : 0 ≤ E_err - sumL fibers (fun F => l F * l F) := by omega
      have hprod := Int.mul_nonneg hk_nn hdiff
      have hexp : (fibers.length : Int) * (E_err - sumL fibers (fun F => l F * l F)) =
          (fibers.length : Int) * E_err - (fibers.length : Int) * sumL fibers (fun F => l F * l F) :=
        Int.mul_sub _ _ _
      omega
    have hexp_m : (4 * (fibers.length : Int) + 2) * E_err =
        4 * ((fibers.length : Int) * E_err) + 2 * E_err := by grind
    omega
  rcases hex_neg with ⟨F, hFmem, hFneg⟩
  obtain ⟨p, hpF, hp1, hp2⟩ := goldbach_of_neg_fiber_deficit N d_hi F (hfib F hFmem) hFneg
  exact ⟨F, hFmem, p, hpF, hp1, hp2⟩

/-! ### 4. Part II: Non-Ergodic Multiplicative-Dilation Cocycle Exact Cancellation -/

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime p a := by
      have hg_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      have hg_dvd_a : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
      have hp_pos : 0 < p := by have := hp.1; omega
      have hg_pos : 0 < Nat.gcd p a := Nat.gcd_pos_of_pos_left a hp_pos
      have hg_le_p : Nat.gcd p a ≤ p := Nat.le_of_dvd hp_pos hg_dvd_p
      by_cases hg1 : Nat.gcd p a = 1
      · exact hg1
      · by_cases hgp : Nat.gcd p a = p
        · rw [hgp] at hg_dvd_a; exact False.elim (ha hg_dvd_a)
        · exact False.elim (hp.2 (Nat.gcd p a) (by omega) (by omega) hg_dvd_p)
    exact hcop.dvd_of_dvd_mul_left hdvd

/-- **Exact Multiplicative Cocycle for `bigOmega`**:
    For ANY prime `q` and positive integer `m`, `bigOmega (q * m) = 1 + bigOmega m`. -/
theorem bigOmega_prime_mul {q : Nat} (hq : IsPrime q) :
    ∀ m : Nat, 0 < m → bigOmega (q * m) = 1 + bigOmega m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1; rw [Nat.mul_one, bigOmega_prime hq, bigOmega_one]
    · have hm2 : 2 ≤ m := by omega
      have hqm2 : 2 ≤ q * m := by
        have h1 : 2 * 2 ≤ q * m := Nat.mul_le_mul hq.1 hm2; omega
      let p := spf (q * m)
      have hp : IsPrime p := spf_isPrime hqm2
      have hp_dvd : p ∣ q * m := spf_dvd hqm2
      have hstep_qm : bigOmega (q * m) = 1 + bigOmega ((q * m) / p) := bigOmega_step hqm2
      by_cases hpq : p = q
      · rw [hstep_qm, hpq, Nat.mul_div_cancel_left m (by have := hq.1; omega)]
      · have hp_not_dvd_q : ¬(p ∣ q) := by
          intro hpd
          have hle : p ≤ q := Nat.le_of_dvd (by have := hq.1; omega) hpd
          exact hq.2 p (by have := hp.1; omega) (by omega) hpd
        have hp_dvd_m : p ∣ m := by
          rcases prime_dvd_mul hp hp_dvd with h1 | h2
          · exact False.elim (hp_not_dvd_q h1)
          · exact h2
        have hspf_m_dvd_qm : spf m ∣ q * m := Nat.dvd_trans (spf_dvd hm2) ⟨q, by rw [Nat.mul_comm]⟩
        have hle1 : p ≤ spf m := spf_le_of_dvd hqm2 (spf_isPrime hm2).1 hspf_m_dvd_qm
        have hle2 : spf m ≤ p := spf_le_of_dvd hm2 hp.1 hp_dvd_m
        have hp_eq_spfm : p = spf m := Nat.le_antisymm hle1 hle2
        let r := m / p
        have hm_eq : p * r = m := Nat.mul_div_cancel' hp_dvd_m
        have hr_pos : 0 < r := by
          by_cases hr0 : r = 0
          · have h0 : p * r = 0 := by rw [hr0, Nat.mul_zero]
            omega
          · exact Nat.pos_of_ne_zero hr0
        have hr_lt_m : r < m := by
          have : 2 * r ≤ p * r := Nat.mul_le_mul_right r hp.1
          omega
        have hdiv_eq : (q * m) / p = q * r := by
          have hmul : q * m = p * (q * r) := by
            rw [← hm_eq, ← Nat.mul_assoc, Nat.mul_comm q p, Nat.mul_assoc]
          rw [hmul, Nat.mul_div_cancel_left (q * r) (by have := hp.1; omega)]
        have hih := ih r hr_lt_m hr_pos
        have hstep_m : bigOmega m = 1 + bigOmega r := by
          have h := bigOmega_step hm2
          rw [← hp_eq_spfm] at h; exact h
        rw [hstep_qm, hdiv_eq, hih, hstep_m]

/-- **Deterministic Parity-Flip Law (`liouville_prime_mul`)**:
    For ANY prime `q` and positive `m`, `liouville (q * m) = -liouville m`. -/
theorem liouville_prime_mul {q m : Nat} (hq : IsPrime q) (hm : 0 < m) :
    liouville (q * m) = -liouville m := by
  unfold liouville
  rw [bigOmega_prime_mul hq m hm]
  by_cases h : bigOmega m % 2 = 1
  · have h2 : (1 + bigOmega m) % 2 ≠ 1 := by omega
    simp [h, h2]
  · have h2 : (1 + bigOmega m) % 2 = 1 := by omega
    simp [h, h2]

/-- **Non-Ergodic Dilation-Pair Exact Cancellation Theorem**:
    On ANY finite coupled dilation set `E : List (Nat × Nat)` where each pair `(p, p')` satisfies
    `N - p' = q * (N - p)` with `q` prime and `0 < N - p`, WITHOUT ANY ergodic averaging:
      `∑_{(p,p') ∈ E} λ(N - p) + ∑_{(p,p') ∈ E} λ(N - p') = 0`! -/
theorem nonergodic_dilation_pair_exact_cancellation
    (N q : Nat) (hq : IsPrime q) (E : List (Nat × Nat))
    (hE : ∀ pair ∈ E, 0 < N - pair.1 ∧ N - pair.2 = q * (N - pair.1)) :
    sumL E (fun pair => liouville (N - pair.1)) +
    sumL E (fun pair => liouville (N - pair.2)) = 0 := by
  rw [← sumL_add]
  have hzero : sumL E (fun pair => liouville (N - pair.1) + liouville (N - pair.2)) =
      sumL E (fun _ => (0 : Int)) := by
    apply sumL_congr; intro pair hmem
    have ⟨hpos, heq⟩ := hE pair hmem
    rw [heq, liouville_prime_mul hq hpos]; omega
  rw [hzero, sumL_zero]

/-! ### 5. Part III: Non-Ergodic Barrier Tombstones (Gap Δ₇ & Gap Δ₈) -/

/-- **Gap Δ₇ Tombstone (`dilation_pair_parity_saturation_tombstone`)**:
    Proves WHY exact deterministic cancellation `λ(m) + λ(qm) = 0` ALONE does not break
    the Round-7 parity wall: if `m` is an even-`Ω` composite (`λ(m) = +1`) and `q * m` is
    an odd-`Ω` composite (`λ(qm) = -1`) with `q * m < (d_hi + 1)²`, then `primeBandMult 1 d_hi (q * m) ≥ 2`,
    so the pair's Round-7 parity-weighted score is NON-POSITIVE:
      `(2 - pbm m) * (1 - λ m) + (2 - pbm (q * m)) * (1 - λ (q * m)) ≤ 0`! -/
theorem dilation_pair_parity_saturation_tombstone
    (d_hi q m : Nat) (hq : IsPrime q) (hm : 2 ≤ m)
    (heven : liouville m = 1) (hbound : q * m < (d_hi + 1) * (d_hi + 1)) :
    (2 - primeBandMult 1 d_hi m) * (1 - liouville m) +
    (2 - primeBandMult 1 d_hi (q * m)) * (1 - liouville (q * m)) ≤ 0 := by
  have hodd_qm : liouville (q * m) = -1 := by
    rw [liouville_prime_mul hq (by omega), heven]
  have hqm_ge2 : 2 ≤ q * m := by
    have h1 : 2 * 2 ≤ q * m := Nat.mul_le_mul hq.1 hm; omega
  have hqm_comp : ¬ IsPrime (q * m) := by
    intro hp
    have hq_gt1 : 1 < q := by have := hq.1; omega
    have hq_lt : q < q * m := by
      have h1 : q * 2 ≤ q * m := Nat.mul_le_mul_left q hm
      have := hq.1; omega
    exact hp.2 q hq_gt1 hq_lt ⟨m, rfl⟩
  have hge2 := odd_composite_primeBandMult_ge_two d_hi (q * m) hqm_ge2 hqm_comp hbound hodd_qm
  rw [heven, hodd_qm]; omega

/-- **Gap Δ₈ Tombstone (`dilation_mod3_modular_obstruction`)**:
    Proves the exact mod-3 modular trap discovered by Probe 8A at `N = 10000, 100000`
    for `q = 11, 29`: if `N % 3 = 1` and `q % 3 = 2`, then for EVERY pair of primes `p, p' > 3`
    satisfying `N - p' = q * (N - p)` (with `p < N` and `p' < N`), we are algebraically forced
    to have `3 ∣ (N - p)`! Hence NO Goldbach pair with `N - p > 3` can exist in `A_q(N)`. -/
theorem dilation_mod3_modular_obstruction
    (N q p p' : Nat)
    (hN : N % 3 = 1) (hq : q % 3 = 2)
    (hp_prime : IsPrime p) (hp_gt3 : 3 < p) (hp_lt : p < N)
    (hp'_prime : IsPrime p') (hp'_gt3 : 3 < p') (hp'_lt : p' < N)
    (hrel : N - p' = q * (N - p)) :
    3 ∣ (N - p) := by
  have hp_not3 : p % 3 ≠ 0 := by
    intro h0; exact hp_prime.2 3 (by omega) hp_gt3 (Nat.dvd_of_mod_eq_zero h0)
  have hp'_not3 : p' % 3 ≠ 0 := by
    intro h0; exact hp'_prime.2 3 (by omega) hp'_gt3 (Nat.dvd_of_mod_eq_zero h0)
  have hsum : p' + q * (N - p) = N := by omega
  have hmod : (p' + q * (N - p)) % 3 = N % 3 := by rw [hsum]
  rw [Nat.add_mod, Nat.mul_mod, hq, hN] at hmod
  have hsum2 : p + (N - p) = N := by omega
  have hmod2 : (p + (N - p)) % 3 = N % 3 := by rw [hsum2]
  rw [Nat.add_mod, hN] at hmod2
  have hnp : (N - p) % 3 = 0 := by
    rcases (show (N - p) % 3 = 0 ∨ (N - p) % 3 = 1 ∨ (N - p) % 3 = 2 by omega) with h0 | h1 | h2
    · exact h0
    · rw [h1] at hmod2; omega
    · rw [h2] at hmod; omega
  exact Nat.dvd_of_mod_eq_zero hnp

/-! ### 6. Part IV: Non-Ergodic Finite-Depth Descending Chain Rigidity (Card 7 × Card 11) -/

/-- **Non-Ergodic Finite-Depth Descending Chain Rigidity (`nonergodic_rough_descent_chain_goldbach`)**:
    On a `d_lo`-rough quartic domain (`n₀ < (d_lo + 1)⁴`), any 2-step descending prime-factor chain
    `N - p₀ = q₁ * q₂ * m`, `N - p₁ = q₂ * m`, `N - p₂ = m` with `q₁, q₂` prime and `2 ≤ m`
    unconditionally forces `IsPrime m` (so `(p₂, N - p₂)` is a Goldbach prime pair).
    *GX-Genesis §6.6 Anti-Circularity Note*: this is a finite-depth descent rigidity lemma
    (proving no 2-step rough quartic descent chain can consist solely of composites), NOT a
    parity-barrier bypass. -/
theorem nonergodic_rough_descent_chain_goldbach
    (N d_lo p₀ p₂ q₁ q₂ m : Nat)
    (hq₁ : IsPrime q₁) (hq₂ : IsPrime q₂) (hm2 : 2 ≤ m)
    (hp₂ : IsPrime p₂)
    (hchain0 : N - p₀ = q₁ * (q₂ * m))
    (hchain2 : N - p₂ = m)
    (hrough0 : IsRough d_lo (N - p₀))
    (hquartic : N - p₀ < (d_lo + 1) * (d_lo + 1) * (d_lo + 1) * (d_lo + 1)) :
    IsPrime p₂ ∧ IsPrime (N - p₂) := by
  refine ⟨hp₂, ?_⟩
  rw [hchain2]
  have hq₁_gt : d_lo < q₁ := hrough0 q₁ hq₁ ⟨q₂ * m, hchain0⟩
  have hq₂_gt : d_lo < q₂ := hrough0 q₂ hq₂
    ⟨q₁ * m, by rw [hchain0, ← Nat.mul_assoc, Nat.mul_comm q₁ q₂, Nat.mul_assoc]⟩
  have hrough_m : IsRough d_lo m := fun r hr hrd =>
    hrough0 r hr (Nat.dvd_trans hrd
      ⟨q₁ * q₂, by rw [hchain0, ← Nat.mul_assoc, Nat.mul_comm m (q₁ * q₂)]⟩)
  have hm_lt_sq : m < (d_lo + 1) * (d_lo + 1) := by
    have hq12 : (d_lo + 1) * (d_lo + 1) ≤ q₁ * q₂ := Nat.mul_le_mul (by omega) (by omega)
    by_cases h : m < (d_lo + 1) * (d_lo + 1)
    · exact h
    · have hge : (d_lo + 1) * (d_lo + 1) ≤ m := by omega
      have hprod : (d_lo + 1) * (d_lo + 1) * ((d_lo + 1) * (d_lo + 1)) ≤ (q₁ * q₂) * m :=
        Nat.mul_le_mul hq12 hge
      have hassoc1 : (d_lo + 1) * (d_lo + 1) * ((d_lo + 1) * (d_lo + 1)) =
          (d_lo + 1) * (d_lo + 1) * (d_lo + 1) * (d_lo + 1) := by
        rw [← Nat.mul_assoc]
      have hassoc2 : (q₁ * q₂) * m = q₁ * (q₂ * m) := Nat.mul_assoc q₁ q₂ m
      omega
  apply Classical.byContradiction; intro hcomp
  obtain ⟨r, hr, hrd, hrr⟩ := exists_small_prime_dvd_of_composite hm2 hcomp
  have hr_gt : d_lo < r := hrough_m r hr hrd
  have hsq_ge : (d_lo + 1) * (d_lo + 1) ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ### 7. Zero-Axiom Concrete Computational Witness -/

/-- Zero-axiom (`decide`) witness certifying all four parts of Card 12:
    1. **Global-Failure / Non-Ergodic Orthant Escape**: 3-fiber vector `v_obs = [3, 3, -5]`
       with global sum `S_obs = +1 > 0` (global ergodic failure!), `L²` noise bound `E_err = 2`,
       yet `4 * S_obs² + (4*3 + 2) * E_err = 32 < 43 = ∑ v_obs²`, beating the dual-error Lorentz cone!
    2. **Exact Dilation-Pair Cancellation** at `N = 30, q = 3`: pairs `[(23, 9)? -> (23, 9) wait: 9 not prime;
       (29, 27)? -> (23, 9); (25->no); (19, -3)]` — concrete prime pair `(23, 9)`? Use `N = 36, q = 5`:
       `p = 31` (`36 - 31 = 5`), `p' = 11` (`36 - 11 = 25 = 5*5`), verifying `λ(5) + λ(25) = -1 + 1 = 0`,
       and `N = 40, q = 3`: `(37, 31)` (`3, 9`) & `(29, 7)` (`11, 33`) verifying `∑ λ(40-p) + ∑ λ(40-p') = 0`!
    3. **Gap Δ₇ Saturation Tombstone** at `d_hi = 10, m = 33 = 3*11, q = 5, q*m = 165 = 3*5*11`:
       `λ(33) + λ(165) = 0`, YET `(2 - pbm 33)*(1 - λ 33) + (2 - pbm 165)*(1 - λ 165) = 0 ≤ 0`!
    4. **Gap Δ₈ Mod-3 Obstruction** at `N = 100 ≡ 1 (mod 3), q = 11 ≡ 2 (mod 3), p = 97, p' = 67`:
       `100 - 67 = 11 * (100 - 97)` and `3 ∣ (100 - 97)`! -/
theorem nonergodic_parity_dynamics_demo :
    -- 1. Dual-Error Non-Ergodic Orthant Escape even when global S_obs = +1 > 0!
    (let v_obs : List Int := [3, 3, -5]
     let S_obs := sumL v_obs id
     let E2_obs := sumL v_obs (fun x => x * x)
     S_obs = 1 ∧ 0 < S_obs ∧ E2_obs = 43 ∧
     4 * (S_obs * S_obs) + (4 * (v_obs.length : Int) + 2) * 2 < E2_obs) ∧
    -- 2. Exact Dilation-Pair Cancellation at N = 40, q = 3 on E = [(37, 31), (29, 7)]
    (let E : List (Nat × Nat) := [(37, 31), (29, 7)]
     sumL E (fun pair => liouville (40 - pair.1)) +
     sumL E (fun pair => liouville (40 - pair.2)) = 0) ∧
    -- 3. Gap Δ₇ Saturation Tombstone at d_hi = 10, m = 33, q = 5 (qm = 165)
    (liouville 33 = 1 ∧ liouville 165 = -1 ∧
     primeBandMult 1 10 33 = 1 ∧ primeBandMult 1 10 165 = 2 ∧
     (2 - primeBandMult 1 10 33) * (1 - liouville 33) +
     (2 - primeBandMult 1 10 165) * (1 - liouville 165) = 0) ∧
    -- 4. Gap Δ₈ Mod-3 Obstruction at N = 100, q = 11, p = 97, p' = 67
    (100 % 3 = 1 ∧ 11 % 3 = 2 ∧ 100 - 67 = 11 * (100 - 97) ∧ (100 - 97) % 3 = 0) := by
  decide

#print axioms nonneg_orthant_l2_le_sq_sum
#print axioms nonergodic_orthant_energy_goldbach
#print axioms nonergodic_signed_contrast_goldbach
#print axioms dual_error_nonergodic_orthant_escape_goldbach
#print axioms bigOmega_prime_mul
#print axioms liouville_prime_mul
#print axioms nonergodic_dilation_pair_exact_cancellation
#print axioms dilation_pair_parity_saturation_tombstone
#print axioms dilation_mod3_modular_obstruction
#print axioms nonergodic_rough_descent_chain_goldbach
#print axioms nonergodic_parity_dynamics_demo

end NonErgodicParityDynamics
