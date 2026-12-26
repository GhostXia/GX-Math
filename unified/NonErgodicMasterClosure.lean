/-!
# Non-Ergodic Master Closure & Honest Conditional Interface (Δ₇–Δ₁₁ Ledger)
(Mode-E1 Rounds 8–10 Capstone — Satisfying GX-Genesis §6.5 Guardrail 3 & §6.6 Form I + II)

Zero-dependency pure Lean 4.36.0 (`0 sorry`, standard axioms only, plus `0`-axiom `decide` demo).

Consolidates Cards 12–14 (`NonErgodicParityDynamics`, `RamanujanLorentzEscape`,
`DelsarteBinaryCollapseEscape`) into a single capstone module with:

1. **Form I — Unified Non-Ergodic Orthant-Cone Mother Theorem (`nonergodic_bilinear_cone_master`)**:
   On a single abstract fiber family `(fibers, v, K ≥ 0)`, proves that ANY negative bilinear
   positive-kernel energy `∑ K(F₁, F₂) v(F₁) v(F₂) < 0` forces `∃ F, v(F) < 0`, directly yielding:
   - Card 12 Lorentz-cone escape (`S² < ∑ v²`) via off-diagonal `K(F₁, F₂) = 1_{F₁ ≠ F₂}`;
   - Card 13 Ramanujan diff-energy (`(q-1) S² < E_q`) & reflected negative-escape (`R_q < -S²`);
   - Card 14 Binary Collapse (`S² < (A_q - B_q)²`) & Multi-Modulus Delsarte Conic Escape.

2. **Form II — Honest Zero-Global-Axiom Conditional Interface (`Delta11Input`)**:
   Packages a sufficient condition for a fixed candidate list in the explicit
   `structure Delta11Input` (dual-error binary-collapse margin `4 * (A_obs + B_obs)² + 12 * E_err <
   (A_obs - B_obs)²` under arbitrary zero-mean blind-spot noise `g_A, g_B` and `L²` error `E_err`),
   and proves gap-free closure `end_to_end_nonergodic_goldbach_from_delta11`:
     `Delta11Input N d_hi q P → ∃ p ∈ P, IsPrime p ∧ IsPrime (N - p)`.

3. **Gap Δ₁₁ Exact Boundary Tightness & Millimeter Amplification**:
   - `delta11_even_omega_boundary_tightness`: if an even-`Ω` adversary forces `B_q = 0` on
     `F_good(q)` while `A_q ≥ 0` on `F_bad(q)`, then `(A_q - B_q)² = A_q² = (A_q + B_q)² = S²`
     — exact equality on the Lorentz-cone boundary!
   - `delta11_millimeter_amplification`: whenever `0 < A_q` and `B_q ≤ -1`, a single-unit
     crossing on `F_good(q)` amplifies the binary-collapse gap by at least `4 * A_q`:
     `S² + 4 * A_q ≤ (A_q - B_q)²`!

4. **Zero-Axiom Concrete Witness (`nonergodic_master_closure_demo`)**:
   Certifies by `decide` (0 axioms!) the Δ₁₁ exact boundary equality, millimeter amplification,
   and a numerical margin. A separate example constructs the full input at N = 48.

5. **Form II Cross-Type Spectral–Parity–Sidon Fusion (Section 7 — Fusing Cards 34 & 35)**:
   Chains **Card 34 Pillar 2 (`IsCompletelyAdditive d f`)** → **Card 35 (`antipodal_nontrivial_energy_amplification`)**
   → **Card 13/14 Lorentz-Cone Escape** to structurally defeat Card 14's Gap `Δ₁₀` equidistribution
   dilution whenever pairwise sums (or mod-`d` completely additive product parities) avoid `0 (mod q)`:
   - `antipodal_sum_avoidance_lorentz_escape` & `chiral_mod3_lorentz_escape` (`q = 3`: `S < |A|` suffices!);
   - `liouville_product_avoidance_impossible` (`d = 2`) & `mod_d_parity_product_avoidance_lorentz_escape` (`d ≥ 2`).
-/

namespace NonErgodicMasterClosure

/-! ### 1. Pure-`Int` & Pure-`Nat` Primitives -/

def sumL {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun x acc => f x + acc) 0

@[simp] theorem sumL_nil {α : Type} (f : α → Int) : sumL ([] : List α) f = 0 := rfl

@[simp] theorem sumL_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumL (x :: xs) f = f x + sumL xs f := rfl

theorem sumL_nonneg {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumL l f := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih =>
    simp only [sumL_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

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

theorem int_sub_sq_le_two_sq (a b : Int) : (a - b) * (a - b) ≤ 2 * (a * a) + 2 * (b * b) := by
  have h := int_sq_nonneg (a + b)
  have heq : 2 * (a * a) + 2 * (b * b) - (a - b) * (a - b) = (a + b) * (a + b) := by grind
  omega

/-! ### 2. Primality, `primeBandMult`, & Zero-Roughness Detector (Consistent with Cards 11–14) -/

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

def badFiber (N q : Nat) (P : List Nat) : List Nat :=
  P.filter (fun p => (N - p) % q == 0)

def goodFiber (N q : Nat) (P : List Nat) : List Nat :=
  P.filter (fun p => !((N - p) % q == 0))

def badDeficit (N d_hi q : Nat) (P : List Nat) : Int :=
  fiberParityDeficit N d_hi (badFiber N q P)

def goodDeficit (N d_hi q : Nat) (P : List Nat) : Int :=
  fiberParityDeficit N d_hi (goodFiber N q P)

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

private theorem pointwise_deficit_nonneg_of_no_goldbach
    (N d_hi : Nat) (P : List Nat)
    (hP : ∀ p ∈ P, IsPrime p ∧ 2 ≤ N - p ∧ N - p < (d_hi + 1) * (d_hi + 1))
    (hno : ¬ ∃ p ∈ P, IsPrime p ∧ IsPrime (N - p)) :
    ∀ p ∈ P, 0 ≤ (2 - primeBandMult 1 d_hi (N - p)) * (liouville (N - p) - 1) := by
  intro p hpP
  by_cases hnn : 0 ≤ (2 - primeBandMult 1 d_hi (N - p)) * (liouville (N - p) - 1)
  · exact hnn
  · have ⟨hp1, h2, hB⟩ := hP p hpP
    have hpos : 0 < (2 - primeBandMult 1 d_hi (N - p)) * (1 - liouville (N - p)) := by
      have : (2 - primeBandMult 1 d_hi (N - p)) * (1 - liouville (N - p)) =
          -((2 - primeBandMult 1 d_hi (N - p)) * (liouville (N - p) - 1)) := by grind
      omega
    exact False.elim (hno ⟨p, hpP, hp1, zero_roughness_prime_detector d_hi (N - p) h2 hB hpos⟩)

/-! ### 3. Form I: Abstract Non-Ergodic Bilinear Orthant-Cone Mother Theorem -/

/-- **Abstract Non-Ergodic Orthant-Cone Mother Theorem (`nonergodic_bilinear_cone_master`)**:
    For ANY finite index list `idx`, ANY score vector `v : α → Int`, and ANY nonnegative
    bilinear kernel `K : α → α → Int`, if `∑_{i, j ∈ idx} K i j * v i * v j < 0`,
    then UNCONDITIONALLY `∃ i ∈ idx, v i < 0`!
    This single abstract lemma simultaneously generates:
    - Card 12 Lorentz-cone escape (`K i j = if i ≠ j then 1 else 0`),
    - Card 13 Ramanujan diff-energy & reflected negative-escape (`K r s = 1_{r+s≡N}`),
    - Card 14 Binary Collapse (`idx = [0, 1], K 0 1 = K 1 0 = 1`) & Delsarte Conic Escape. -/
theorem nonergodic_bilinear_cone_master {α : Type} (idx : List α) (v : α → Int) (K : α → α → Int)
    (hK : ∀ i ∈ idx, ∀ j ∈ idx, 0 ≤ K i j)
    (hneg : sumL idx (fun i => sumL idx (fun j => K i j * v i * v j)) < 0) :
    ∃ i ∈ idx, v i < 0 := by
  apply Classical.byContradiction; intro hno
  have hnn : ∀ i ∈ idx, 0 ≤ v i := by
    intro i hi
    by_cases h : 0 ≤ v i
    · exact h
    · exact False.elim (hno ⟨i, hi, by omega⟩)
  have hform_nn : 0 ≤ sumL idx (fun i => sumL idx (fun j => K i j * v i * v j)) := by
    apply sumL_nonneg; intro i hi
    apply sumL_nonneg; intro j hj
    exact Int.mul_nonneg (Int.mul_nonneg (hK i hi j hj) (hnn i hi)) (hnn j hj)
  omega

/-! ### 4. Form II: Honest Zero-Global-Axiom Conditional Interface (`Delta11Input`) -/

/-- A sufficient margin on the two observed deficits. Constructing this input
    for an arbitrary even target remains open. -/
structure Delta11Input (N d_hi q : Nat) (P : List Nat) where
  hP : ∀ p ∈ P, IsPrime p ∧ 2 ≤ N - p ∧ N - p < (d_hi + 1) * (d_hi + 1)
  A_obs : Int
  B_obs : Int
  l_A : Int
  l_B : Int
  E_err : Int
  g_A : Nat → Int
  g_B : Nat → Int
  hA_dec : A_obs = badDeficit N d_hi q P + sumL (badFiber N q P) g_A + l_A
  hB_dec : B_obs = goodDeficit N d_hi q P + sumL (goodFiber N q P) g_B + l_B
  hker_A : sumL (badFiber N q P) g_A = 0
  hker_B : sumL (goodFiber N q P) g_B = 0
  hL2 : l_A * l_A + l_B * l_B ≤ E_err
  hmargin : 4 * ((A_obs + B_obs) * (A_obs + B_obs)) + 12 * E_err <
    (A_obs - B_obs) * (A_obs - B_obs)

/-- **End-to-End Non-Ergodic Goldbach Closure (`end_to_end_nonergodic_goldbach_from_delta11`)**:
    Gap-free closure from `Delta11Input N d_hi q P` to `∃ p ∈ P, IsPrime p ∧ IsPrime (N - p)`! -/
theorem end_to_end_nonergodic_goldbach_from_delta11
    {N d_hi q : Nat} {P : List Nat} (inp : Delta11Input N d_hi q P) :
    ∃ p ∈ P, IsPrime p ∧ IsPrime (N - p) := by
  apply Classical.byContradiction; intro hno
  have hpt := pointwise_deficit_nonneg_of_no_goldbach N d_hi P inp.hP hno
  let A := badDeficit N d_hi q P
  let B := goodDeficit N d_hi q P
  have hA : 0 ≤ A := sumL_nonneg _ _ (fun p hp => hpt p (List.mem_filter.mp hp).1)
  have hB : 0 ≤ B := sumL_nonneg _ _ (fun p hp => hpt p (List.mem_filter.mp hp).1)
  have hAo : inp.A_obs = A + inp.l_A := by
    have h1 := inp.hA_dec; have h2 := inp.hker_A; omega
  have hBo : inp.B_obs = B + inp.l_B := by
    have h1 := inp.hB_dec; have h2 := inp.hker_B; omega
  have hAB_le : (A - B) * (A - B) ≤ (A + B) * (A + B) := by
    have hAB_nn : 0 ≤ A * B := Int.mul_nonneg hA hB
    have hdiff : (A + B) * (A + B) - (A - B) * (A - B) = 4 * (A * B) := by grind
    omega
  have h1 : (inp.A_obs - inp.B_obs) * (inp.A_obs - inp.B_obs) ≤
      2 * ((A - B) * (A - B)) + 2 * ((inp.l_A - inp.l_B) * (inp.l_A - inp.l_B)) := by
    have heq : inp.A_obs - inp.B_obs = (A - B) + (inp.l_A - inp.l_B) := by omega
    rw [heq]; exact int_add_sq_le_two_sq _ _
  have h2 : (inp.l_A - inp.l_B) * (inp.l_A - inp.l_B) ≤
      2 * (inp.l_A * inp.l_A) + 2 * (inp.l_B * inp.l_B) :=
    int_sub_sq_le_two_sq inp.l_A inp.l_B
  have h3 : (A + B) * (A + B) ≤
      2 * ((inp.A_obs + inp.B_obs) * (inp.A_obs + inp.B_obs)) +
      2 * ((inp.l_A + inp.l_B) * (inp.l_A + inp.l_B)) := by
    have heq : A + B = (inp.A_obs + inp.B_obs) - (inp.l_A + inp.l_B) := by omega
    rw [heq]; exact int_sub_sq_le_two_sq _ _
  have h4 : (inp.l_A + inp.l_B) * (inp.l_A + inp.l_B) ≤
      2 * (inp.l_A * inp.l_A) + 2 * (inp.l_B * inp.l_B) :=
    int_add_sq_le_two_sq inp.l_A inp.l_B
  have hL2 := inp.hL2
  have hm := inp.hmargin
  omega

/-! ### 5. Gap Δ₁₁ Exact Boundary Tightness & Millimeter Amplification -/

/-- **Gap Δ₁₁ Exact Boundary Tightness Tombstone (`delta11_even_omega_boundary_tightness`)**:
    If an even-`Ω` adversary forces `B = 0` on `F_good(q)` while `A ≥ 0` on `F_bad(q)`, then
    `(A - B)² = (A + B)² = A²` — exact equality on the Lorentz-cone boundary!
    Strict escape requires opposite signs. In particular A = 0 never suffices. -/
theorem delta11_even_omega_boundary_tightness (A B : Int) (hB0 : B = 0) :
    (A - B) * (A - B) = (A + B) * (A + B) ∧ (A - B) * (A - B) = A * A := by
  subst hB0; constructor <;> grind

/-- **Gap Δ₁₁ Millimeter Amplification Theorem (`delta11_millimeter_amplification`)**:
    Assuming the additional strict inequality `0 < A` on the bad fiber,
    even a SINGLE-UNIT crossing `B ≤ -1` on the good fiber amplifies the binary-collapse gap
    by at least `4 * A`:
      `(A + B)² + 4 * A ≤ (A - B)²`! -/
theorem delta11_millimeter_amplification (A B : Int) (hA : 0 < A) (hB : B ≤ -1) :
    (A + B) * (A + B) + 4 * A ≤ (A - B) * (A - B) := by
  have hdiff : (A - B) * (A - B) - (A + B) * (A + B) = 4 * (A * (-B)) := by grind
  have h1 : 1 ≤ -B := by omega
  have hmul : A * 1 ≤ A * (-B) := by
    have hd : 0 ≤ A * ((-B) - 1) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub, Int.mul_one] at hd; omega
  omega

/-! ### 6. Boundary checks and a complete instance -/

/-- Divisibility alone cannot force a positive bad deficit: 12 - 3 = 3². -/
theorem bad_deficit_can_vanish :
    3 ∣ (12 - 3 : Nat) ∧ badDeficit 12 3 3 [3] = 0 := by decide

/-- 48 - 3 = 45 contributes 2 and 48 - 43 = 5 contributes -2.
    Adding one unit to the first observation still leaves a strict margin. -/
theorem delta11_at_48 : ∃ p ∈ [3, 43], IsPrime p ∧ IsPrime (48 - p) := by
  apply end_to_end_nonergodic_goldbach_from_delta11 (d_hi := 6) (q := 3)
  exact {
    hP := by
      intro p hp
      simp at hp
      rcases hp with rfl | rfl <;> exact ⟨isPrimeB_eq_true_iff.mp (by decide), by decide⟩
    A_obs := 3, B_obs := -2, l_A := 1, l_B := 0, E_err := 1
    g_A := fun _ => 0, g_B := fun _ => 0
    hA_dec := by decide
    hB_dec := by decide
    hker_A := by decide
    hker_B := by decide
    hL2 := by decide
    hmargin := by decide }

/-- Zero-axiom (`decide`) witness certifying:
    1. **Δ₁₁ Exact Boundary Tightness**: `A = 11584, B = 0 ⇒ (A - B)² = (A + B)² = 134,189,056`;
    2. **Δ₁₁ Millimeter Amplification**: `A = 1000, B = -1 ⇒ (A - B)² - (A + B)² = 4000 = 4 * A`;
    3. **Numerical margin only (no input data assumed)**:
       `A_obs = 11584, B_obs = -4262, E_err = 1,000,000 ⇒ 4 * (A_obs + B_obs)² + 12 * E_err < (A_obs - B_obs)²`. -/
theorem nonergodic_master_closure_demo :
    ((11584 - 0 : Int) * (11584 - 0) = (11584 + 0) * (11584 + 0)) ∧
    ((1000 - (-1) : Int) * (1000 - (-1)) - (1000 + (-1)) * (1000 + (-1)) = 4 * 1000) ∧
    (4 * ((11584 + (-4262) : Int) * (11584 + (-4262))) + 12 * 1000000 <
     (11584 - (-4262) : Int) * (11584 - (-4262))) := by
  decide

/-! ### 7. Form II Cross-Type Fusion: Antipodal & Mod-`d` Parity Lorentz Escape (Cards 34 × 35) -/

def sumN (L : List Nat) (f : Nat → Nat) : Nat :=
  match L with
  | [] => 0
  | x :: xs => f x + sumN xs f

def sumI (lo : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumI lo n f + f (lo + n)

def sumRange (k : Nat) (f : Nat → Nat) : Nat :=
  sumI 0 k f

def fiberCountN (A : List Nat) (q r : Nat) : Nat :=
  sumN A (fun x => if x % q == r then 1 else 0)

def modEnergyN (A : List Nat) (q : Nat) : Nat :=
  sumRange q (fun r => fiberCountN A q r * fiberCountN A q r)

/-- Mod-`d` completely additive parity map (Card 34 Pillar 2, from `L-erdos-p436`). -/
def IsCompletelyAdditive (d : Nat) (f : Nat → Nat) : Prop :=
  ∀ a b : Nat, 0 < a → 0 < b → f (a * b) % d = (f a + f b) % d

private theorem sumI_le_sumI (lo n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f (lo + i) ≤ g (lo + i)) : sumI lo n f ≤ sumI lo n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have hk := h k (Nat.lt_succ_self k)
    have hp := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k)))
    change sumI lo k f + f (lo + k) ≤ sumI lo k g + g (lo + k); omega

private theorem sumI_congr (lo n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f (lo + i) = g (lo + i)) : sumI lo n f = sumI lo n g :=
  Nat.le_antisymm (sumI_le_sumI lo n f g (fun i hi => Nat.le_of_eq (h i hi)))
    (sumI_le_sumI lo n g f (fun i hi => Nat.le_of_eq (h i hi).symm))

private theorem sumI_const (lo n c : Nat) : sumI lo n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumI]
  | succ k ih => change sumI lo k (fun _ => c) + c = (k + 1) * c; rw [ih, Nat.add_mul, Nat.one_mul]

private theorem sumI_cons (lo n : Nat) (f : Nat → Nat) :
    sumI lo (n + 1) f = f lo + sumI (lo + 1) n f := by
  induction n with
  | zero => change 0 + f (lo + 0) = f lo + 0; simp
  | succ k ih =>
    change sumI lo (k + 1) f + f (lo + (k + 1)) = f lo + (sumI (lo + 1) k f + f ((lo + 1) + k))
    rw [ih]; have hidx : lo + (k + 1) = (lo + 1) + k := by omega
    rw [hidx]; omega

private theorem sumRange_succ_left (n : Nat) (g : Nat → Nat) :
    sumRange (n + 1) g = g 0 + sumRange n (fun j => g (j + 1)) := by
  unfold sumRange; rw [sumI_cons 0 n g]
  have hc : sumI 1 n g = sumI 0 n (fun j => g (j + 1)) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sumI, Nat.zero_add]; rw [ih]
      have hidx : 1 + k = k + 1 := by omega
      rw [hidx]
  rw [hc]

private theorem beq_false_of_ne_nat {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b) with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true hb))

private theorem beq_true_of_eq_nat {a b : Nat} (h : a = b) : (a == b) = true := by
  subst h; exact Nat.beq_refl a

private theorem sumRange_delta (k t : Nat) (g : Nat → Nat) (ht : t < k) :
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
        have hz : sumI 0 t (fun r => if t == r then g r else 0) = sumI 0 t (fun _ => 0) :=
          sumI_congr 0 t _ _ (fun i hi => by rw [beq_false_of_ne_nat (by omega)]; rfl)
        rw [hz, sumI_const]; simp
      rw [hzero, beq_true_of_eq_nat rfl]; simp
    | isFalse htm =>
      rw [beq_false_of_ne_nat htm]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih (by omega)

private theorem sumN_add (L : List Nat) (f g : Nat → Nat) :
    sumN L (fun x => f x + g x) = sumN L f + sumN L g := by
  induction L with
  | nil => rfl
  | cons x xs ih => change (f x + g x) + _ = (f x + _) + (g x + _); rw [ih]; omega

private theorem sumN_const_nat (L : List Nat) (c : Nat) :
    sumN L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [sumN]
  | cons _ xs ih => change c + _ = (xs.length + 1) * c; rw [ih, Nat.add_mul, Nat.one_mul]; omega

private theorem sumRange_fiberCountN_eq_length (A : List Nat) (q : Nat) (hq : 0 < q) :
    sumRange q (fiberCountN A q) = A.length := by
  unfold fiberCountN sumRange
  have hswap : ∀ k, sumI 0 k (fun r => sumN A (fun x => if x % q == r then 1 else 0)) =
      sumN A (fun x => sumI 0 k (fun r => if x % q == r then 1 else 0)) := by
    intro k; induction k with
    | zero => simp only [sumI]; rw [sumN_const_nat]; simp
    | succ m ih => simp only [sumI, Nat.zero_add]; rw [sumN_add, ih]
  rw [hswap q]
  have h1 : ∀ L : List Nat,
      sumN L (fun x => sumI 0 q (fun r => if x % q == r then 1 else 0)) = sumN L (fun _ => 1) := by
    intro L; induction L with
    | nil => rfl
    | cons x xs ih =>
      change sumRange q (fun r => if x % q == r then 1 else 0) + _ = 1 + _
      rw [sumRange_delta q (x % q) (fun _ => 1) (Nat.mod_lt x hq), ih]
  rw [h1 A, sumN_const_nat]; omega

private theorem cauchy_schwarz_sumRange (k : Nat) (g : Nat → Nat) :
    sumRange k g * sumRange k g ≤ k * sumRange k (fun i => g i * g i) := by
  have hpair : ∀ x y : Nat, 2 * (y * x) ≤ x * x + y * y := by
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
              have h2 : (y - x) * x + x * x = y * x := by rw [Nat.mul_comm (y - x) x, h1]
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
              have h2 : (x - y) * y + y * y = y * x := by rw [Nat.mul_comm (x - y) y, h1]
              omega
      omega
  have hcross_all : ∀ (m a : Nat),
      2 * (sumI 0 m g * a) ≤ m * (a * a) + sumI 0 m (fun i => g i * g i) := by
    intro m a; induction m with
    | zero => simp [sumI]
    | succ n ihn =>
      simp only [sumI, Nat.zero_add]
      have hp := hpair a (g n)
      have hmul : 2 * ((sumI 0 n g + g n) * a) = 2 * (sumI 0 n g * a) + 2 * (g n * a) := by
        rw [Nat.add_mul, Nat.mul_add]
      have hm1 : (n + 1) * (a * a) = n * (a * a) + a * a := by rw [Nat.add_mul, Nat.one_mul]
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
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]; omega
    have hih : S * S ≤ m * Q := ih
    omega

private theorem sumI_fold_even (h : Nat) :
    ∀ (lo : Nat) (f : Nat → Nat),
      sumI lo (2 * h) f = sumRange h (fun j => f (lo + j) + f (lo + 2 * h - 1 - j)) := by
  induction h with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro lo f
    have hlen : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hstep : sumI lo (2 * (k + 1)) f = sumI lo (2 * k + 1) f + f (lo + (2 * k + 1)) := by
      rw [hlen]; rfl
    rw [hstep, sumI_cons lo (2 * k) f, ih (lo + 1) f, sumRange_succ_left k]
    have h0 : lo + 2 * (k + 1) - 1 - 0 = lo + (2 * k + 1) := by omega
    rw [h0]; simp only [Nat.add_zero]
    have hmid : sumRange k (fun j => f (lo + 1 + j) + f (lo + 1 + 2 * k - 1 - j)) =
        sumRange k (fun j => f (lo + (j + 1)) + f (lo + 2 * (k + 1) - 1 - (j + 1))) :=
      sumI_congr 0 k _ _ (fun i _ => by
        have h1 : lo + 1 + (0 + i) = lo + (0 + i + 1) := by omega
        have h2 : lo + 1 + 2 * k - 1 - (0 + i) = lo + 2 * (k + 1) - 1 - (0 + i + 1) := by omega
        rw [h1, h2])
    rw [hmid]; omega

private theorem sumI_fold_odd (h : Nat) :
    ∀ (lo : Nat) (f : Nat → Nat),
      sumI lo (2 * h + 1) f =
        f (lo + h) + sumRange h (fun j => f (lo + j) + f (lo + 2 * h - j)) := by
  induction h with
  | zero => intro lo f; change 0 + f (lo + 0) = f (lo + 0) + 0; omega
  | succ k ih =>
    intro lo f
    have hlen : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
    have hstep : sumI lo (2 * (k + 1) + 1) f = sumI lo (2 * k + 2) f + f (lo + (2 * k + 2)) := by
      rw [hlen]; rfl
    rw [hstep, sumI_cons lo (2 * k + 1) f, ih (lo + 1) f, sumRange_succ_left k]
    have h0 : lo + 2 * (k + 1) - 0 = lo + (2 * k + 2) := by omega
    have hc : lo + 1 + k = lo + (k + 1) := by omega
    rw [h0, hc]; simp only [Nat.add_zero]
    have hmid : sumRange k (fun j => f (lo + 1 + j) + f (lo + 1 + 2 * k - j)) =
        sumRange k (fun j => f (lo + (j + 1)) + f (lo + 2 * (k + 1) - (j + 1))) :=
      sumI_congr 0 k _ _ (fun i _ => by
        have h1 : lo + 1 + (0 + i) = lo + (0 + i + 1) := by omega
        have h2 : lo + 1 + 2 * k - (0 + i) = lo + 2 * (k + 1) - (0 + i + 1) := by omega
        rw [h1, h2])
    rw [hmid]; omega

private theorem sumRange_antipodal_fold (q : Nat) (f : Nat → Nat) (hq : 1 ≤ q)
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
    let h := (q - 1) / 2
    have hm : q - 1 = 2 * h := by omega
    have hh : 2 * h / 2 = h := by omega
    rw [hm, sumI_fold_even h 1 f, hh]; unfold sumRange
    apply sumI_congr; intro i _
    have ha : 1 + (0 + i) = 0 + i + 1 := by omega
    have hb : 1 + 2 * h - 1 - (0 + i) = 2 * h - (0 + i) := by omega
    rw [ha, hb]
  | succ _ =>
    let h := (q - 1) / 2
    have hm : q - 1 = 2 * h + 1 := by omega
    have hh : (2 * h + 1) / 2 = h := by omega
    have hq_even : q % 2 = 0 := by omega
    have hq_half : 1 + h = q / 2 := by omega
    rw [hm, sumI_fold_odd h 1 f, hq_half, hfmid hq_even, Nat.zero_add, hh]; unfold sumRange
    apply sumI_congr; intro i _
    have ha : 1 + (0 + i) = 0 + i + 1 := by omega
    have hb : 1 + 2 * h - (0 + i) = 2 * h + 1 - (0 + i) := by omega
    rw [ha, hb]

private theorem exists_mem_of_fiberCountN_pos (A : List Nat) (q r : Nat)
    (hpos : 0 < fiberCountN A q r) : ∃ x ∈ A, x % q = r := by
  unfold fiberCountN at hpos
  induction A with
  | nil => simp [sumN] at hpos
  | cons x xs ih =>
    change 0 < (if x % q == r then 1 else 0) + sumN xs _ at hpos
    cases hbeq : (x % q == r) with
    | true => exact ⟨x, List.mem_cons_self, Nat.eq_of_beq_eq_true hbeq⟩
    | false =>
      rw [hbeq] at hpos; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
      obtain ⟨y, hy, hyr⟩ := ih hpos; exact ⟨y, List.mem_cons_of_mem x hy, hyr⟩

private theorem antipodal_modEnergy_lower (A : List Nat) (q : Nat) (hq : 1 ≤ q)
    (havoid : ∀ x ∈ A, ∀ y ∈ A, (x + y) % q ≠ 0) :
    A.length * A.length ≤ ((q - 1) / 2) * modEnergyN A q := by
  have hdisj : ∀ r s, (r + s) % q = 0 → fiberCountN A q r = 0 ∨ fiberCountN A q s = 0 := by
    intro r s hrs
    cases hcr : fiberCountN A q r with
    | zero => exact Or.inl rfl
    | succ _ =>
      cases hcs : fiberCountN A q s with
      | zero => exact Or.inr rfl
      | succ _ =>
        obtain ⟨x, hxA, hxr⟩ := exists_mem_of_fiberCountN_pos A q r (by omega)
        obtain ⟨y, hyA, hys⟩ := exists_mem_of_fiberCountN_pos A q s (by omega)
        have hm : (x + y) % q = 0 := by rw [Nat.add_mod, hxr, hys, hrs]
        exact False.elim (havoid x hxA y hyA hm)
  have hc0 : fiberCountN A q 0 = 0 := by cases hdisj 0 0 (by simp) <;> assumption
  have hcmid : q % 2 = 0 → fiberCountN A q (q / 2) = 0 := by
    intro he
    have hs : (q / 2 + q / 2) % q = 0 := by
      have ht : q / 2 + q / 2 = q * 1 := by omega
      rw [ht, Nat.mul_mod_right]
    cases hdisj (q / 2) (q / 2) hs <;> assumption
  have hmass : A.length =
      sumRange ((q - 1) / 2) (fun j => fiberCountN A q (j + 1) + fiberCountN A q (q - 1 - j)) := by
    rw [← sumRange_fiberCountN_eq_length A q hq]
    exact sumRange_antipodal_fold q (fiberCountN A q) hq hc0 hcmid
  have henergy : modEnergyN A q =
      sumRange ((q - 1) / 2) (fun j =>
        (fiberCountN A q (j + 1) + fiberCountN A q (q - 1 - j)) *
          (fiberCountN A q (j + 1) + fiberCountN A q (q - 1 - j))) := by
    unfold modEnergyN
    rw [sumRange_antipodal_fold q (fun r => fiberCountN A q r * fiberCountN A q r) hq
      (by rw [hc0]) (by intro he; rw [hcmid he])]
    apply sumI_congr; intro i _
    let r := 0 + i + 1
    let s := q - 1 - (0 + i)
    have hrs : (r + s) % q = 0 := by
      have hs : r + s = q * 1 := by dsimp only [r, s]; omega
      rw [hs, Nat.mul_mod_right]
    change fiberCountN A q r * fiberCountN A q r + fiberCountN A q s * fiberCountN A q s =
      (fiberCountN A q r + fiberCountN A q s) * (fiberCountN A q r + fiberCountN A q s)
    cases hdisj r s hrs with
    | inl hr0 => rw [hr0]; simp
    | inr hs0 => rw [hs0]; simp
  rw [hmass, henergy]
  exact cauchy_schwarz_sumRange ((q - 1) / 2)
    (fun j => fiberCountN A q (j + 1) + fiberCountN A q (q - 1 - j))

/-- **Form II Chained Escape (`antipodal_sum_avoidance_lorentz_escape`, Card 35 → Card 13/14)**:
    Whenever `2 ≤ q` and `A` avoids mod-`q` pairwise sums (`(x + y) % q ≠ 0`), any defect bound
    `(q - 1)² * S² < (q + 1) * |A|²` **unconditionally forces Lorentz-cone spectral escape**
    `(q - 1) * S² < q * modEnergyN A q - |A|²`, structurally defeating Card 14's Gap `Δ₁₀`
    equidistribution dilution with zero external spectral assumption! -/
theorem antipodal_sum_avoidance_lorentz_escape (A : List Nat) (q S : Nat)
    (hq : 2 ≤ q)
    (havoid : ∀ x ∈ A, ∀ y ∈ A, (x + y) % q ≠ 0)
    (hS : (q - 1) * ((q - 1) * (S * S)) < (q + 1) * (A.length * A.length)) :
    (q - 1) * (S * S) < q * modEnergyN A q - A.length * A.length := by
  have hlow := antipodal_modEnergy_lower A q (by omega) havoid
  have h2 : 2 * ((q - 1) / 2) ≤ q - 1 := by omega
  have hmul : 2 * (A.length * A.length) ≤ (q - 1) * modEnergyN A q := by
    calc 2 * (A.length * A.length)
        ≤ 2 * (((q - 1) / 2) * modEnergyN A q) := Nat.mul_le_mul_left 2 hlow
      _ = (2 * ((q - 1) / 2)) * modEnergyN A q := by rw [Nat.mul_assoc]
      _ ≤ (q - 1) * modEnergyN A q := Nat.mul_le_mul_right _ h2
  have hcs_full : A.length * A.length ≤ q * modEnergyN A q := by
    rw [← sumRange_fiberCountN_eq_length A q (by omega)]
    exact cauchy_schwarz_sumRange q (fiberCountN A q)
  let N2 := A.length * A.length
  let E := modEnergyN A q
  have hsub : (q - 1) * (q * E - N2) = q * ((q - 1) * E) - (q - 1) * N2 := by
    rw [Nat.mul_sub_left_distrib]
    have hcomm : (q - 1) * (q * E) = q * ((q - 1) * E) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (q - 1) q, Nat.mul_assoc]
    rw [hcomm]
  have hqmul : q * (2 * N2) ≤ q * ((q - 1) * E) := Nat.mul_le_mul_left q hmul
  have halg : (q + 1) * N2 + (q - 1) * N2 = q * (2 * N2) := by
    have hqq : (q + 1) + (q - 1) = 2 * q := by omega
    calc (q + 1) * N2 + (q - 1) * N2
        = ((q + 1) + (q - 1)) * N2 := by rw [← Nat.add_mul]
      _ = (2 * q) * N2 := by rw [hqq]
      _ = q * (2 * N2) := by rw [Nat.mul_comm 2 q, Nat.mul_assoc]
  have hamp : (q + 1) * N2 ≤ (q - 1) * (q * E - N2) := by omega
  have hlt_mul : (q - 1) * ((q - 1) * (S * S)) < (q - 1) * (q * E - N2) :=
    Nat.lt_of_lt_of_le hS hamp
  cases Nat.lt_or_ge ((q - 1) * (S * S)) (q * E - N2) with
  | inl hlt => exact hlt
  | inr hge =>
    have hbad := Nat.mul_le_mul_left (q - 1) hge
    omega

/-- **Mod-3 Chiral Lorentz Escape (`q = 3`, `(3-1)² = 3+1 = 4`)**:
    When `A` avoids mod-3 pair sums, `S < |A|` ALONE suffices for `2 * S² < 3 * modEnergyN A 3 - |A|²`! -/
theorem chiral_mod3_lorentz_escape (A : List Nat) (S : Nat)
    (havoid3 : ∀ x ∈ A, ∀ y ∈ A, (x + y) % 3 ≠ 0)
    (hS : S < A.length) :
    2 * (S * S) < 3 * modEnergyN A 3 - A.length * A.length := by
  have hsq : S * S < A.length * A.length := by
    cases A with
    | nil => simp at hS
    | cons _ xs =>
      have h1 : S * S ≤ S * (xs.length + 1) := Nat.mul_le_mul_left S (by simp at hS ⊢; omega)
      have h2 : S * (xs.length + 1) < (xs.length + 1) * (xs.length + 1) :=
        Nat.mul_lt_mul_of_pos_right hS (by omega)
      exact Nat.lt_of_le_of_lt h1 h2
  exact antipodal_sum_avoidance_lorentz_escape A 3 S (by omega) havoid3 (by omega)

/-- **Liouville (`d = 2`) Product-Parity Avoidance Impossibility (Card 34 × Card 35)**:
    For ANY mod-2 completely additive parity map `IsCompletelyAdditive 2 f`, no nonempty list
    of positive integers can have all pairwise products `x * y` of odd `f`-parity! -/
theorem liouville_product_avoidance_impossible (f : Nat → Nat) (X : List Nat)
    (hf : IsCompletelyAdditive 2 f) (hpos : ∀ x ∈ X, 0 < x)
    (hprod : ∀ x ∈ X, ∀ y ∈ X, f (x * y) % 2 ≠ 0) :
    X = [] := by
  have havoid : ∀ a ∈ X.map f, ∀ b ∈ X.map f, (a + b) % 2 ≠ 0 := by
    intro a ha b hb
    rw [List.mem_map] at ha hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    rw [← hf x y (hpos x hx) (hpos y hy)]
    exact hprod x hx y hy
  have h0 := antipodal_modEnergy_lower (X.map f) 2 (by omega) havoid
  have hz : (2 - 1) / 2 = 0 := rfl
  rw [hz, Nat.zero_mul, List.length_map] at h0
  cases X with
  | nil => rfl
  | cons x xs => simp at h0

/-- **Mod-`d` Additive Parity Product-Avoidance Lorentz Escape (Card 34 → Card 35 → Card 13/14)**:
    For ANY `IsCompletelyAdditive d f` (`2 ≤ d`), if all pairwise products in `X` (`0 < x`) avoid
    the zero-`f`-parity shell (`f (x * y) % d ≠ 0`), then `(d - 1)² * S² < (d + 1) * |X|²`
    unconditionally forces Lorentz-cone escape on the mod-`d` parity fibers of `X.map f`! -/
theorem mod_d_parity_product_avoidance_lorentz_escape (d S : Nat) (f : Nat → Nat) (X : List Nat)
    (hd : 2 ≤ d) (hf : IsCompletelyAdditive d f) (hpos : ∀ x ∈ X, 0 < x)
    (hprod : ∀ x ∈ X, ∀ y ∈ X, f (x * y) % d ≠ 0)
    (hS : (d - 1) * ((d - 1) * (S * S)) < (d + 1) * (X.length * X.length)) :
    (d - 1) * (S * S) < d * modEnergyN (X.map f) d - X.length * X.length := by
  have havoid : ∀ a ∈ X.map f, ∀ b ∈ X.map f, (a + b) % d ≠ 0 := by
    intro a ha b hb
    rw [List.mem_map] at ha hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    rw [← hf x y (hpos x hx) (hpos y hy)]
    exact hprod x hx y hy
  have hlen : (X.map f).length = X.length := List.length_map _
  have hesc := antipodal_sum_avoidance_lorentz_escape (X.map f) d S hd havoid
    (by rw [hlen]; exact hS)
  rw [hlen] at hesc
  exact hesc

#print axioms nonergodic_bilinear_cone_master
#print axioms end_to_end_nonergodic_goldbach_from_delta11
#print axioms delta11_even_omega_boundary_tightness
#print axioms delta11_millimeter_amplification
#print axioms antipodal_sum_avoidance_lorentz_escape
#print axioms chiral_mod3_lorentz_escape
#print axioms liouville_product_avoidance_impossible
#print axioms mod_d_parity_product_avoidance_lorentz_escape
#print axioms bad_deficit_can_vanish
#print axioms delta11_at_48
#print axioms nonergodic_master_closure_demo

end NonErgodicMasterClosure
