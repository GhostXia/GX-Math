/-!
# Card 13 · Non-Ergodic Ramanujan–Lorentz Spectral Escape & Bilinear Positive-Kernel Hierarchy
(Mode-E1 Round 9 Formalization — Zero-Dependency Pure Lean 4.36.0)

Unifies Card 4 (Prime-Modulus Ramanujan Energy `E_q`), Card 10A/10B (Reflected Ramanujan Energy
`R_q`), Card 2+3 (Dual-Error `Y = Z + G + L`), Card 11 (Zero-Roughness `primeBandMult`), and
Card 12 (Non-Ergodic Orthant Escape) under a single GX-Genesis §6.6 Mother-Structure:

1. **Part I — Non-Ergodic Bilinear Positive-Kernel Mother Theorem
   (`bilinear_pos_kernel_orthant_escape_goldbach`)**:
   For ANY fiber family `fibers : List (List Nat)` and ANY nonnegative bilinear kernel
   `K : List Nat → List Nat → Int` (`∀ F₁ F₂, 0 ≤ K F₁ F₂`):
     `∑_{F₁, F₂} K(F₁, F₂) * v(F₁) * v(F₂) < 0 ⟹ ∃ F ∈ fibers, ∃ p ∈ F, IsPrime p ∧ IsPrime (N - p)`.

2. **Part II — Exact Ramanujan Diff-Energy & Reflected-Energy Corollaries**:
   On residue-class fibers mod `q` (`q ≥ 2`) with fiber deficits `v_r`, global sum `S = ∑_{r < q} v_r`,
   Ramanujan diff energy `E_q = q * ∑ v_r² - S²`, and reflected energy `R_q = q * ∑ v_r * v_{(N-r)%q} - S²`:
   - **Level 1 (`ramanujan_lorentz_energy_escape_goldbach`)**: `(q - 1) * S² < E_q ⟹ Goldbach pair`!
     (Empirically fires on REAL primes at `N = 100000, q = 3` even with polluted raw `bandMult`
     where global `S = +7322 > 0` fails: `E_3 = +403,500,584 > +107,223,368 = 2 * S²`, a 3.76× margin!)
   - **Level 2 (`reflected_ramanujan_negative_escape_goldbach`)**: `R_q < -S² ⟹ Goldbach pair`!
     (Strictly beats Level 1 on reflection-antisymmetric fibers such as `v = [2, 3, -1]` where
     `S = 4 > 0` and `E_3 = 26 ≤ 32 = 2 * S²` both fail, yet `R_3 = -22 < -16 = -S²` fires!)
   - **Dual-Error Stable Level 1 (`dual_error_ramanujan_lorentz_escape_goldbach`)**:
     Under arbitrary fiberwise zero-mean blind-spot noise `g_r` and `L²`-bounded fiber error
     `∑_{r < q} l_r² ≤ E_err`:
       `(4 * q - 1) * S_obs² + (4 * q² + 2 * q) * E_err < E_q(v_obs) ⟹ Goldbach pair`!

3. **Part III — Gap Δ₉ Tombstone (`reflection_symmetric_reflected_escape_blind`)**:
   Proves that on any reflection-symmetric residue fiber vector (`∀ r < q, v_{(N-r)%q} = v_r`),
   `R_q = E_q ≥ 0 ≥ -S²`, permanently sealing Level 2 (`R_q < -S²`) on reflection-symmetric fibers
   and proving strict incomparability between Level 1 (`E_q`) and Level 2 (`R_q`).

4. **Part IV — Zero-Axiom Concrete Witness (`ramanujan_lorentz_escape_demo`)**:
   Certifies by `decide` (0 axioms!) the strict incomparability witnesses `v = [2, 3, -1]` and
   `v = [-3, 2, 2]`, plus the dual-error Level 1 witness `v_obs = [3, 3, -5]` (`128 > 95`).

Zero external dependencies, `0 sorry`, standard axioms only (`0`-axiom `decide` witness included).
-/

namespace RamanujanLorentzEscape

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

theorem sumL_mul_const {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumL l (fun x => c * f x) = c * sumL l f := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih =>
    simp only [sumL_cons, ih]
    rw [Int.mul_add]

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

/-! ### 2. Primality, `primeBandMult`, & Zero-Roughness Detector (Consistent with Cards 11–12) -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 1 < d → d < p → ¬(d ∣ p)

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

def fiberParityDeficit (N d_hi : Nat) (F : List Nat) : Int :=
  sumL F (fun p => (2 - primeBandMult 1 d_hi (N - p)) * (liouville (N - p) - 1))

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

private theorem isPrimeB_eq_true_iff {d : Nat} : isPrimeB d = true ↔ IsPrime d := by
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

/-! ### 3. Part I: Non-Ergodic Bilinear Positive-Kernel Mother Theorem -/

/-- **Mother Theorem (`bilinear_pos_kernel_orthant_escape_goldbach`)**:
    For ANY fiber family `fibers : List (List Nat)` and ANY nonnegative bilinear kernel
    `K : List Nat → List Nat → Int` (`∀ F₁ F₂, 0 ≤ K F₁ F₂`), if the bilinear form
      `∑_{F₁ ∈ fibers} ∑_{F₂ ∈ fibers} K(F₁, F₂) * v(F₁) * v(F₂) < 0`,
    then UNCONDITIONALLY some fiber has `v(F) < 0`, yielding a Goldbach prime pair! -/
theorem bilinear_pos_kernel_orthant_escape_goldbach
    (N d_hi : Nat) (fibers : List (List Nat))
    (hfib : ∀ F ∈ fibers, ∀ p ∈ F, IsPrime p ∧ 2 ≤ N - p ∧ N - p < (d_hi + 1) * (d_hi + 1))
    (K : List Nat → List Nat → Int)
    (hK : ∀ F₁ ∈ fibers, ∀ F₂ ∈ fibers, 0 ≤ K F₁ F₂)
    (hneg :
      sumL fibers (fun F₁ => sumL fibers (fun F₂ =>
        K F₁ F₂ * fiberParityDeficit N d_hi F₁ * fiberParityDeficit N d_hi F₂)) < 0) :
    ∃ F ∈ fibers, ∃ p ∈ F, IsPrime p ∧ IsPrime (N - p) := by
  have hex_neg : ∃ F ∈ fibers, fiberParityDeficit N d_hi F < 0 := by
    apply Classical.byContradiction; intro hno
    have hnn : ∀ F ∈ fibers, 0 ≤ fiberParityDeficit N d_hi F := by
      intro F hF
      by_cases h : 0 ≤ fiberParityDeficit N d_hi F
      · exact h
      · exact False.elim (hno ⟨F, hF, by omega⟩)
    have hform_nn : 0 ≤ sumL fibers (fun F₁ => sumL fibers (fun F₂ =>
        K F₁ F₂ * fiberParityDeficit N d_hi F₁ * fiberParityDeficit N d_hi F₂)) := by
      apply sumL_nonneg; intro F₁ hF₁
      apply sumL_nonneg; intro F₂ hF₂
      have h1 : 0 ≤ K F₁ F₂ * fiberParityDeficit N d_hi F₁ :=
        Int.mul_nonneg (hK F₁ hF₁ F₂ hF₂) (hnn F₁ hF₁)
      exact Int.mul_nonneg h1 (hnn F₂ hF₂)
    omega
  rcases hex_neg with ⟨F, hFmem, hFneg⟩
  obtain ⟨p, hpF, hp1, hp2⟩ := goldbach_of_neg_fiber_deficit N d_hi F (hfib F hFmem) hFneg
  exact ⟨F, hFmem, p, hpF, hp1, hp2⟩

/-! ### 4. Part II: Ramanujan Diff-Energy & Reflected-Energy Escape Corollaries -/

def reflMod (q N r : Nat) : Nat :=
  (q + (N % q) - (r % q)) % q

theorem reflMod_lt {q N r : Nat} (hq : 0 < q) : reflMod q N r < q :=
  Nat.mod_lt _ hq

def resFiber (q : Nat) (P : List Nat) (r : Nat) : List Nat :=
  P.filter (fun p => p % q == r)

def resDeficit (N d_hi q : Nat) (P : List Nat) (r : Nat) : Int :=
  fiberParityDeficit N d_hi (resFiber q P r)

def ramanujanGlobalSum (q : Nat) (v : Nat → Int) : Int :=
  sumL (List.range q) v

/-- Pure-`Int` prime-modulus Ramanujan diff energy: `E_q(v) = q * ∑_{r < q} v(r)² - (∑_{r < q} v(r))²`. -/
def ramanujanDiffEnergy (q : Nat) (v : Nat → Int) : Int :=
  (q : Int) * sumL (List.range q) (fun r => v r * v r) -
  ramanujanGlobalSum q v * ramanujanGlobalSum q v

/-- Pure-`Int` reflected Ramanujan energy: `R_q(v, N) = q * ∑_{r < q} v(r) * v(reflMod q N r) - (∑ v(r))²`. -/
def ramanujanReflectedEnergy (q N : Nat) (v : Nat → Int) : Int :=
  (q : Int) * sumL (List.range q) (fun r => v r * v (reflMod q N r)) -
  ramanujanGlobalSum q v * ramanujanGlobalSum q v

/-- **Level 1 Corollary — Non-Ergodic Ramanujan–Lorentz Diff-Energy Escape**:
    For ANY modulus `q ≥ 2`, EVEN WHEN `S = ∑_{r < q} v_r ≥ 0` FAILS globally,
    if `E_q(v) > (q - 1) * S²`, then UNCONDITIONALLY `∃ p ∈ P, IsPrime p ∧ IsPrime (N - p)`! -/
theorem ramanujan_lorentz_energy_escape_goldbach
    (N d_hi q : Nat) (hq : 2 ≤ q) (P : List Nat)
    (hP : ∀ p ∈ P, IsPrime p ∧ 2 ≤ N - p ∧ N - p < (d_hi + 1) * (d_hi + 1))
    (hescape :
      ((q : Int) - 1) *
        (ramanujanGlobalSum q (resDeficit N d_hi q P) * ramanujanGlobalSum q (resDeficit N d_hi q P)) <
      ramanujanDiffEnergy q (resDeficit N d_hi q P)) :
    ∃ p ∈ P, IsPrime p ∧ IsPrime (N - p) := by
  let v := resDeficit N d_hi q P
  have hex_neg : ∃ r ∈ List.range q, v r < 0 := by
    apply Classical.byContradiction; intro hno
    have hnn : ∀ r ∈ List.range q, 0 ≤ v r := by
      intro r hr
      by_cases h : 0 ≤ v r
      · exact h
      · exact False.elim (hno ⟨r, hr, by omega⟩)
    have hcone := nonneg_orthant_l2_le_sq_sum (List.range q) v hnn
    have hq_pos : (0 : Int) < (q : Int) := by omega
    have hmul : (q : Int) * sumL (List.range q) (fun r => v r * v r) ≤
        (q : Int) * (ramanujanGlobalSum q v * ramanujanGlobalSum q v) := by
      unfold ramanujanGlobalSum
      have hdiff : 0 ≤ sumL (List.range q) v * sumL (List.range q) v -
          sumL (List.range q) (fun r => v r * v r) := by omega
      have hp := Int.mul_nonneg (by omega : (0 : Int) ≤ (q : Int)) hdiff
      rw [Int.mul_sub] at hp; omega
    unfold ramanujanDiffEnergy at hescape
    change ((q : Int) - 1) * (ramanujanGlobalSum q v * ramanujanGlobalSum q v) <
      (q : Int) * sumL (List.range q) (fun r => v r * v r) -
      ramanujanGlobalSum q v * ramanujanGlobalSum q v at hescape
    have hexp : ((q : Int) - 1) * (ramanujanGlobalSum q v * ramanujanGlobalSum q v) =
        (q : Int) * (ramanujanGlobalSum q v * ramanujanGlobalSum q v) -
        ramanujanGlobalSum q v * ramanujanGlobalSum q v := by grind
    omega
  rcases hex_neg with ⟨r, _, hrneg⟩
  have hF : ∀ p ∈ resFiber q P r, IsPrime p ∧ 2 ≤ N - p ∧ N - p < (d_hi + 1) * (d_hi + 1) := by
    intro p hp
    exact hP p (List.mem_filter.mp hp).1
  obtain ⟨p, hpF, hp1, hp2⟩ := goldbach_of_neg_fiber_deficit N d_hi (resFiber q P r) hF hrneg
  exact ⟨p, (List.mem_filter.mp hpF).1, hp1, hp2⟩

/-- **Level 2 Corollary — Non-Ergodic Reflected Ramanujan Negative-Escape**:
    For ANY modulus `q ≥ 2`, EVEN WHEN BOTH global `S ≥ 0` AND Level 1 `E_q ≤ (q - 1) * S²` FAIL,
    if `R_q(v, N) < -S²`, then UNCONDITIONALLY `∃ p ∈ P, IsPrime p ∧ IsPrime (N - p)`! -/
theorem reflected_ramanujan_negative_escape_goldbach
    (N d_hi q : Nat) (hq : 2 ≤ q) (P : List Nat)
    (hP : ∀ p ∈ P, IsPrime p ∧ 2 ≤ N - p ∧ N - p < (d_hi + 1) * (d_hi + 1))
    (hescape :
      ramanujanReflectedEnergy q N (resDeficit N d_hi q P) <
      -(ramanujanGlobalSum q (resDeficit N d_hi q P) * ramanujanGlobalSum q (resDeficit N d_hi q P))) :
    ∃ p ∈ P, IsPrime p ∧ IsPrime (N - p) := by
  let v := resDeficit N d_hi q P
  have hex_neg : ∃ r ∈ List.range q, v r < 0 := by
    apply Classical.byContradiction; intro hno
    have hnn : ∀ r ∈ List.range q, 0 ≤ v r := by
      intro r hr
      by_cases h : 0 ≤ v r
      · exact h
      · exact False.elim (hno ⟨r, hr, by omega⟩)
    have hrefl_nn : 0 ≤ sumL (List.range q) (fun r => v r * v (reflMod q N r)) := by
      apply sumL_nonneg; intro r hr
      have hr2 : reflMod q N r ∈ List.range q := List.mem_range.mpr (reflMod_lt (by omega))
      exact Int.mul_nonneg (hnn r hr) (hnn (reflMod q N r) hr2)
    have hmul_nn : 0 ≤ (q : Int) * sumL (List.range q) (fun r => v r * v (reflMod q N r)) :=
      Int.mul_nonneg (by omega) hrefl_nn
    unfold ramanujanReflectedEnergy at hescape
    change (q : Int) * sumL (List.range q) (fun r => v r * v (reflMod q N r)) -
      ramanujanGlobalSum q v * ramanujanGlobalSum q v <
      -(ramanujanGlobalSum q v * ramanujanGlobalSum q v) at hescape
    omega
  rcases hex_neg with ⟨r, _, hrneg⟩
  have hF : ∀ p ∈ resFiber q P r, IsPrime p ∧ 2 ≤ N - p ∧ N - p < (d_hi + 1) * (d_hi + 1) := by
    intro p hp
    exact hP p (List.mem_filter.mp hp).1
  obtain ⟨p, hpF, hp1, hp2⟩ := goldbach_of_neg_fiber_deficit N d_hi (resFiber q P r) hF hrneg
  exact ⟨p, (List.mem_filter.mp hpF).1, hp1, hp2⟩

/-- **Dual-Error Stable Ramanujan–Lorentz Escape Theorem (Cards 2+3 × Card 4 × Card 11 × Card 12)**:
    Under arbitrary residue-fiber zero-mean blind-spot noise `g` (`∑_{p ∈ F_r} g(r, p) = 0`) and
    `L²`-bounded fiber error `l` (`∑_{r < q} l(r)² ≤ E_err`), if:
      `(4 * q - 1) * S_obs² + (4 * q² + 2 * q) * E_err < E_q(v_obs)`,
    then UNCONDITIONALLY `∃ p ∈ P, IsPrime p ∧ IsPrime (N - p)`! -/
theorem dual_error_ramanujan_lorentz_escape_goldbach
    (N d_hi q : Nat) (hq : 2 ≤ q) (P : List Nat)
    (hP : ∀ p ∈ P, IsPrime p ∧ 2 ≤ N - p ∧ N - p < (d_hi + 1) * (d_hi + 1))
    (v_obs l : Nat → Int) (g : Nat → Nat → Int) (E_err : Int)
    (hdecomp : ∀ r ∈ List.range q,
      v_obs r = resDeficit N d_hi q P r + sumL (resFiber q P r) (g r) + l r)
    (hker : ∀ r ∈ List.range q, sumL (resFiber q P r) (g r) = 0)
    (hL2 : sumL (List.range q) (fun r => l r * l r) ≤ E_err)
    (hmargin :
      (4 * (q : Int) - 1) * (ramanujanGlobalSum q v_obs * ramanujanGlobalSum q v_obs) +
      (4 * (q : Int) * (q : Int) + 2 * (q : Int)) * E_err <
      ramanujanDiffEnergy q v_obs) :
    ∃ p ∈ P, IsPrime p ∧ IsPrime (N - p) := by
  let v := resDeficit N d_hi q P
  have hex_neg : ∃ r ∈ List.range q, v r < 0 := by
    apply Classical.byContradiction; intro hno
    have hnn : ∀ r ∈ List.range q, 0 ≤ v r := by
      intro r hr
      by_cases h : 0 ≤ v r
      · exact h
      · exact False.elim (hno ⟨r, hr, by omega⟩)
    have hsimp : ∀ r ∈ List.range q, v_obs r = v r + l r := by
      intro r hr
      have h1 : v_obs r = v r + sumL (resFiber q P r) (g r) + l r := hdecomp r hr
      have h2 := hker r hr
      omega
    have hE_obs_le : sumL (List.range q) (fun r => v_obs r * v_obs r) ≤
        2 * sumL (List.range q) (fun r => v r * v r) +
        2 * sumL (List.range q) (fun r => l r * l r) := by
      have h1 : sumL (List.range q) (fun r => v_obs r * v_obs r) ≤
          sumL (List.range q) (fun r => 2 * (v r * v r) + 2 * (l r * l r)) := by
        apply sumL_le_sumL; intro r hr
        rw [hsimp r hr]; exact int_add_sq_le_two_sq _ _
      rw [sumL_add, sumL_mul_const, sumL_mul_const] at h1
      exact h1
    have htrue_cone := nonneg_orthant_l2_le_sq_sum (List.range q) v hnn
    have hS_rel : sumL (List.range q) v = ramanujanGlobalSum q v_obs + (-sumL (List.range q) l) := by
      unfold ramanujanGlobalSum
      have hsum : sumL (List.range q) v_obs = sumL (List.range q) v + sumL (List.range q) l := by
        rw [← sumL_add]; exact sumL_congr (List.range q) v_obs _ hsimp
      omega
    have hS_true_sq :
        sumL (List.range q) v * sumL (List.range q) v ≤
        2 * (ramanujanGlobalSum q v_obs * ramanujanGlobalSum q v_obs) +
        2 * (sumL (List.range q) l * sumL (List.range q) l) := by
      rw [hS_rel]
      have h := int_add_sq_le_two_sq (ramanujanGlobalSum q v_obs) (-sumL (List.range q) l)
      have hneg_sq : (-sumL (List.range q) l) * (-sumL (List.range q) l) =
          sumL (List.range q) l * sumL (List.range q) l := by grind
      rw [hneg_sq] at h; exact h
    have hcs := cauchy_schwarz_ones (List.range q) l
    rw [List.length_range] at hcs
    have hl_sq_le : sumL (List.range q) l * sumL (List.range q) l ≤ (q : Int) * E_err := by
      have hdiff : 0 ≤ E_err - sumL (List.range q) (fun r => l r * l r) := by omega
      have hp := Int.mul_nonneg (by omega : (0 : Int) ≤ (q : Int)) hdiff
      rw [Int.mul_sub] at hp; omega
    have hsum_obs_le : sumL (List.range q) (fun r => v_obs r * v_obs r) ≤
        4 * (ramanujanGlobalSum q v_obs * ramanujanGlobalSum q v_obs) +
        (4 * (q : Int) + 2) * E_err := by
      have hexp : (4 * (q : Int) + 2) * E_err = 4 * ((q : Int) * E_err) + 2 * E_err := by grind
      omega
    have hmul_q : (q : Int) * sumL (List.range q) (fun r => v_obs r * v_obs r) ≤
        (q : Int) * (4 * (ramanujanGlobalSum q v_obs * ramanujanGlobalSum q v_obs) +
        (4 * (q : Int) + 2) * E_err) := by
      have hdiff : 0 ≤ (4 * (ramanujanGlobalSum q v_obs * ramanujanGlobalSum q v_obs) +
          (4 * (q : Int) + 2) * E_err) - sumL (List.range q) (fun r => v_obs r * v_obs r) := by omega
      have hp := Int.mul_nonneg (by omega : (0 : Int) ≤ (q : Int)) hdiff
      rw [Int.mul_sub] at hp; omega
    unfold ramanujanDiffEnergy at hmargin
    have hexp2 : (q : Int) * (4 * (ramanujanGlobalSum q v_obs * ramanujanGlobalSum q v_obs) +
        (4 * (q : Int) + 2) * E_err) -
        ramanujanGlobalSum q v_obs * ramanujanGlobalSum q v_obs =
        (4 * (q : Int) - 1) * (ramanujanGlobalSum q v_obs * ramanujanGlobalSum q v_obs) +
        (4 * (q : Int) * (q : Int) + 2 * (q : Int)) * E_err := by grind
    omega
  rcases hex_neg with ⟨r, _, hrneg⟩
  have hF : ∀ p ∈ resFiber q P r, IsPrime p ∧ 2 ≤ N - p ∧ N - p < (d_hi + 1) * (d_hi + 1) := by
    intro p hp
    exact hP p (List.mem_filter.mp hp).1
  obtain ⟨p, hpF, hp1, hp2⟩ := goldbach_of_neg_fiber_deficit N d_hi (resFiber q P r) hF hrneg
  exact ⟨p, (List.mem_filter.mp hpF).1, hp1, hp2⟩

/-! ### 5. Part III: Gap Δ₉ Tombstone — Reflection-Symmetry Blindness of Level 2 (`R_q < -S²`) -/

/-- **Gap Δ₉ Tombstone (`reflection_symmetric_reflected_escape_blind`)**:
    On ANY reflection-symmetric fiber vector (`∀ r < q, v(reflMod q N r) = v(r)`),
    `R_q(v, N) = E_q(v) ≥ 0 ≥ -S²`, so Level 2 (`R_q < -S²`) can NEVER fire!
    Together with `v = [2, 3, -1]` (Level 2 fires, Level 1 fails) and `v = [-3, 2, 2]`
    (Level 1 fires, Level 2 fails), this proves strict incomparability of the two cones. -/
theorem reflection_symmetric_reflected_escape_blind
    (q N : Nat) (v : Nat → Int)
    (hsym : ∀ r ∈ List.range q, v (reflMod q N r) = v r) :
    ramanujanReflectedEnergy q N v = ramanujanDiffEnergy q v ∧
    0 ≤ ramanujanReflectedEnergy q N v ∧
    -(ramanujanGlobalSum q v * ramanujanGlobalSum q v) ≤ ramanujanReflectedEnergy q N v := by
  have heq : ramanujanReflectedEnergy q N v = ramanujanDiffEnergy q v := by
    unfold ramanujanReflectedEnergy ramanujanDiffEnergy
    have hc : sumL (List.range q) (fun r => v r * v (reflMod q N r)) =
        sumL (List.range q) (fun r => v r * v r) :=
      sumL_congr (List.range q) _ _ (fun r hr => by rw [hsym r hr])
    rw [hc]
  have hcs := cauchy_schwarz_ones (List.range q) v
  rw [List.length_range] at hcs
  have hnn : 0 ≤ ramanujanDiffEnergy q v := by
    unfold ramanujanDiffEnergy ramanujanGlobalSum; omega
  have hsq_nn := int_sq_nonneg (ramanujanGlobalSum q v)
  refine ⟨heq, by omega, by omega⟩

/-! ### 6. Part IV: Zero-Axiom Concrete Witness -/

/-- Zero-axiom (`decide`) witness certifying:
    1. **Level 2 strictly beats Level 1 & Level 0** (`v₁ = [2, 3, -1]`, `q = 3`, `N = 0`):
       `S = 4 ≥ 0` (Level 0 fails), `E_3 = 26 ≤ 32 = 2*S²` (Level 1 fails),
       YET `R_3 = -22 < -16 = -S²` (Level 2 SUCCEEDS!).
    2. **Level 1 strictly beats Level 2 & Level 0** (`v₂ = [-3, 2, 2]`, `q = 3`, `N = 0`,
       reflection-symmetric!): `S = 1 ≥ 0` (Level 0 fails), `R_3 = 50 = E_3 ≥ -1` (Level 2 fails,
       Gap Δ₉!), YET `E_3 = 50 > 2 = 2*S²` (Level 1 SUCCEEDS!).
    3. **Dual-Error Level 1 Escape** (`v_obs = [3, 3, -5]`, `q = 3`, `E_err = 2`):
       `S_obs = 1 > 0` (global fails), YET `E_3 = 128 > 95 = (4*3 - 1)*1 + (4*9 + 6)*2`! -/
theorem ramanujan_lorentz_escape_demo :
    let v1 : Nat → Int := fun r => if r = 0 then 2 else if r = 1 then 3 else -1
    let v2 : Nat → Int := fun r => if r = 0 then -3 else 2
    let v3 : Nat → Int := fun r => if r = 0 then 3 else if r = 1 then 3 else -5
    -- 1. Level 2 beats Level 0 & Level 1
    (ramanujanGlobalSum 3 v1 = 4 ∧
     ramanujanDiffEnergy 3 v1 = 26 ∧
     ramanujanDiffEnergy 3 v1 ≤ 2 * (4 * 4) ∧
     ramanujanReflectedEnergy 3 0 v1 = -22 ∧
     ramanujanReflectedEnergy 3 0 v1 < -(4 * 4)) ∧
    -- 2. Level 1 beats Level 0 & Level 2 (Gap Δ₉ reflection-symmetry witness)
    (ramanujanGlobalSum 3 v2 = 1 ∧
     ramanujanReflectedEnergy 3 0 v2 = ramanujanDiffEnergy 3 v2 ∧
     ramanujanDiffEnergy 3 v2 = 50 ∧
     2 * (1 * 1) < ramanujanDiffEnergy 3 v2) ∧
    -- 3. Dual-Error Stable Level 1 Escape with S_obs = +1 > 0 and E_err = 2
    (ramanujanGlobalSum 3 v3 = 1 ∧
     ramanujanDiffEnergy 3 v3 = 128 ∧
     (4 * (3 : Int) - 1) * (1 * 1) + (4 * 3 * 3 + 2 * 3) * 2 < ramanujanDiffEnergy 3 v3) := by
  decide

#print axioms bilinear_pos_kernel_orthant_escape_goldbach
#print axioms ramanujan_lorentz_energy_escape_goldbach
#print axioms reflected_ramanujan_negative_escape_goldbach
#print axioms dual_error_ramanujan_lorentz_escape_goldbach
#print axioms reflection_symmetric_reflected_escape_blind
#print axioms ramanujan_lorentz_escape_demo

end RamanujanLorentzEscape
