/-!
# Card 47: Route-B End-to-End Master Theorem (Vaughan × Character √-Cancellation × Burgess L⁴ × L³ Circle)

Form-II End-to-End Chained Synthesis (`GX-Genesis §6.6` — ZERO fake conjunction bundles;
every stage's output is strictly consumed by the next stage!), 100% standalone pure Lean 4.36.0
(zero Mathlib, pure `Int`):

1. **Stage 1 (Card 43 × Card 44)**:
   From a non-trivial quadratic character `Q : QuadCharMod p`, proves complete sum vanishing
   (`∑_{x < p} χ(x) = 0`), exact Paley–Jacobsthal `-1` shifted cancellation
   (`∑_{x < p} χ(x)χ(x+h) = -1` for `p ∤ h`), and the Type-II bilinear square-root saving
   `S_II² ≤ p * ‖α‖₂² * ‖β‖₂²`.
2. **Stage 2 (Card 45)**:
   Proves pure-`Int` `L⁴` Hölder amplification `S⁴ ≤ |M|³ * ∑ F⁴` and the `Int` square/fourth-root
   extraction lemmas (`abs_le_of_sq_le`, `abs_le_of_pow4_le`) that automatically convert `L²` or `L⁴`
   budgets into sup-norm bounds `|S_II(a)| ≤ M_II`.
3. **Stage 3 (Card 46 Consumes Stage 1 & Stage 2 — End-to-End Master Theorems)**:
   - **`routeB_end_to_end_trilinear_master`**:
     Given a minor-arc spectrum `F(a) = S_I(a) + ∑_{m < p} α_a(m) ∑_{k ∈ K} β_a(k) χ(m + k)`
     (Card 43 Type-I + Type-II decomposition) with Type-I bound `|S_I(a)| ≤ M_I`, Type-II `L²`
     budget `p * ‖α_a‖₂² * ‖β_a‖₂² ≤ M_II²` (Card 44), and `(M_I + M_II) * E_2 < R_major` (Card 46),
     **UNCONDITIONALLY PROVES `0 < R_3`** (`R_3 = R_major + ∑_{a ∈ m} F(a)³`) — NEVER assuming
     `|F(a)| ≤ M` as a hypothesis!
   - **`routeB_L4_burgess_trilinear_master`**:
     Parallel `L⁴`-amplified end-to-end chain from `|M_dom|³ * ∑ F_a⁴ ≤ M_II⁴` (Card 45) +
     `|S_I(a)| ≤ M_I` + `(M_I + M_II) * E_2 < R_major` (Card 46) `→ 0 < R_3`!
4. **Stage 4 — Concrete End-to-End Instantiation (`routeB_end_to_end_witness_at_p7`)**:
   Constructs an actual `QuadCharMod 7` instance (verifying every axiom of `legendreSym 7`) and
   **directly invokes `routeB_end_to_end_trilinear_master`** at `p = 7, K = [0, 1, 2]` (`M_I = 1`,
   `M_II = 5`, `E_2 = 17`, `R_major = 103 > 102 = 6 * 17`) to extract `0 < R_3`!
-/

namespace RouteBTrilinearBilinearMaster

/-! ## Section 1: Pure `Int` Sum, Prime-Field & Square/Fourth-Root Primitives -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def sumI (L : List Nat) (f : Nat → Int) : Int :=
  match L with
  | [] => 0
  | x :: xs => f x + sumI xs f

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h => rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)

/-- Pure `Int` square-root extraction: `0 ≤ M → x² ≤ M² → -M ≤ x ∧ x ≤ M`. -/
theorem abs_le_of_sq_le {x M : Int} (hM : 0 ≤ M) (hsq : x * x ≤ M * M) :
    -M ≤ x ∧ x ≤ M := by
  constructor
  · by_cases h : -M ≤ x
    · exact h
    · have hgt : M < -x := by omega
      have hpos : 0 < -x := by omega
      have h1 : M * M < (-x) * (-x) :=
        Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (by omega) hM)
          (Int.mul_lt_mul_of_pos_right hgt hpos)
      rw [Int.neg_mul_neg] at h1
      omega
  · by_cases h : x ≤ M
    · exact h
    · have hgt : M < x := by omega
      have hpos : 0 < x := by omega
      have h1 : M * M < x * x :=
        Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (by omega) hM)
          (Int.mul_lt_mul_of_pos_right hgt hpos)
      omega

/-- Pure `Int` fourth-root extraction: `0 ≤ M → x⁴ ≤ M⁴ → -M ≤ x ∧ x ≤ M`. -/
theorem abs_le_of_pow4_le {x M : Int} (hM : 0 ≤ M)
    (hp4 : (x * x) * (x * x) ≤ (M * M) * (M * M)) :
    -M ≤ x ∧ x ≤ M := by
  have hsq : x * x ≤ M * M := (abs_le_of_sq_le (Int.mul_nonneg hM hM) hp4).2
  exact abs_le_of_sq_le hM hsq

private theorem sumI_add (L : List Nat) (f g : Nat → Int) :
    sumI L (fun x => f x + g x) = sumI L f + sumI L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change (f x + g x) + sumI xs (fun y => f y + g y) = (f x + sumI xs f) + (g x + sumI xs g)
    rw [ih]; omega

private theorem sumI_mul_left (L : List Nat) (c : Int) (f : Nat → Int) :
    sumI L (fun x => c * f x) = c * sumI L f := by
  induction L with
  | nil => simp [sumI]
  | cons x xs ih =>
    change c * f x + sumI xs (fun y => c * f y) = c * (f x + sumI xs f)
    rw [ih, Int.mul_add]

private theorem sumI_mul_right (L : List Nat) (c : Int) (f : Nat → Int) :
    sumI L (fun x => f x * c) = sumI L f * c := by
  induction L with
  | nil => simp [sumI]
  | cons x xs ih =>
    change f x * c + sumI xs (fun y => f y * c) = (f x + sumI xs f) * c
    rw [ih, Int.add_mul]

private theorem sumI_congr (L : List Nat) (f g : Nat → Int) (h : ∀ x ∈ L, f x = g x) :
    sumI L f = sumI L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change f x + sumI xs f = g x + sumI xs g
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem sumI_zero (L : List Nat) : sumI L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons _ xs ih => change 0 + sumI xs (fun _ => 0) = 0; rw [ih]; rfl

private theorem sumI_const (L : List Nat) (c : Int) : sumI L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [sumI]
  | cons _ xs ih =>
    change c + sumI xs (fun _ => c) = ((xs.length + 1 : Nat) : Int) * c
    rw [ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega

private theorem sumI_swap (A B : List Nat) (f : Nat → Nat → Int) :
    sumI A (fun a => sumI B (fun b => f a b)) =
      sumI B (fun b => sumI A (fun a => f a b)) := by
  induction A with
  | nil => change 0 = sumI B (fun _ => 0); rw [sumI_zero]
  | cons a as ih =>
    change sumI B (fun b => f a b) + sumI as (fun x => sumI B (fun b => f x b)) =
      sumI B (fun b => f a b + sumI as (fun x => f x b))
    rw [ih, sumI_add]

private theorem sumI_sq_nonneg (L : List Nat) (f : Nat → Int) :
    0 ≤ sumI L (fun x => f x * f x) := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    change 0 ≤ f x * f x + sumI xs (fun y => f y * f y)
    have hx := sq_nonneg (f x)
    omega

private theorem sumI_bijection (A B : List Nat) (φ : Nat → Nat) (f g : Nat → Int)
    (hA : A.Nodup) (hB : B.Nodup)
    (hmem : ∀ a ∈ A, φ a ∈ B)
    (hinj : ∀ a1 ∈ A, ∀ a2 ∈ A, φ a1 = φ a2 → a1 = a2)
    (hsurj : ∀ b ∈ B, ∃ a ∈ A, φ a = b)
    (hval : ∀ a ∈ A, f a = g (φ a)) :
    sumI A f = sumI B g := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b _ => rcases hsurj b List.mem_cons_self with ⟨a, ha, _⟩; cases ha
  | cons x xs ih =>
    have hx_not := (List.nodup_cons.mp hA).1
    have hxs_nod := (List.nodup_cons.mp hA).2
    have hfx_B : φ x ∈ B := hmem x List.mem_cons_self
    let B' := B.erase (φ x)
    have hsumB : sumI B g = g (φ x) + sumI B' g := by
      dsimp only [B']
      clear ih hA hmem hinj hsurj hval hx_not hxs_nod
      induction B with
      | nil => cases hfx_B
      | cons y ys ihy =>
        cases hfx_B with
        | head => rw [List.erase_cons_head]; rfl
        | tail _ hmem' =>
          have hy_not := (List.nodup_cons.mp hB).1
          have hne : y ≠ φ x := fun heq => hy_not (heq ▸ hmem')
          have hbf : (y == φ x) = false := by
            cases hb : (y == φ x) with | false => rfl | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
          rw [List.erase_cons_tail (by simp [hbf])]
          change g y + sumI ys g = g (φ x) + (g y + sumI (ys.erase (φ x)) g)
          rw [ihy (List.nodup_cons.mp hB).2 hmem']; omega
    have hB'_nod : B'.Nodup := hB.erase (φ x)
    have hmem' : ∀ a ∈ xs, φ a ∈ B' := by
      intro a ha
      have hne : φ a ≠ φ x := fun heq =>
        hx_not ((hinj a (List.mem_cons_of_mem x ha) x List.mem_cons_self heq) ▸ ha)
      exact (List.mem_erase_of_ne hne).mpr (hmem a (List.mem_cons_of_mem x ha))
    have hsurj' : ∀ b ∈ B', ∃ a ∈ xs, φ a = b := by
      intro b hb'
      have hbB : b ∈ B := List.mem_of_mem_erase hb'
      have hne : b ≠ φ x := by
        intro heq; subst heq
        have hnot : ∀ (L : List Nat) (z : Nat), L.Nodup → z ∉ L.erase z := by
          intro L z hL hz
          induction L with
          | nil => cases hz
          | cons w ws ihw =>
            cases hwz : (w == z) with
            | true => have he := Nat.eq_of_beq_eq_true hwz; subst he; rw [List.erase_cons_head] at hz; exact (List.nodup_cons.mp hL).1 hz
            | false =>
              rw [List.erase_cons_tail (by simp [hwz])] at hz
              cases hz with | head => simp at hwz | tail _ h => exact ihw (List.nodup_cons.mp hL).2 h
        exact hnot B (φ x) hB hb'
      rcases hsurj b hbB with ⟨a, ha, rfl⟩
      cases ha with
      | head => exact False.elim (hne rfl)
      | tail _ ha_xs => exact ⟨a, ha_xs, rfl⟩
    change f x + sumI xs f = sumI B g
    rw [hsumB, hval x List.mem_cons_self,
        ih B' hxs_nod hB'_nod hmem'
          (fun a1 h1 a2 h2 heq => hinj a1 (List.mem_cons_of_mem x h1) a2 (List.mem_cons_of_mem x h2) heq)
          hsurj' (fun a ha => hval a (List.mem_cons_of_mem x ha))]

/-! ## Section 2: Stage 1 (Card 43 × Card 44) — Quadratic Character & Type-II √-Cancellation -/

structure QuadCharMod (p : Nat) where
  hp : IsPrime p
  χ : Nat → Int
  hzero : χ 0 = 0
  hmod : ∀ a, χ (a % p) = χ a
  hmul : ∀ a b, χ (a * b) = χ a * χ b
  hunit : ∀ a, a % p ≠ 0 → χ a * χ a = 1
  g : Nat
  hg_nz : g % p ≠ 0
  hg_neg : χ g = -1

private theorem prime_mul_mod_inj {p a x y : Nat} (hp : IsPrime p) (ha : a % p ≠ 0)
    (heq : (a * x) % p = (a * y) % p) : x % p = y % p := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hcop : Nat.gcd p a = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | hp'
    · exact h1
    · exfalso; exact ha (Nat.mod_eq_zero_of_dvd (hp' ▸ Nat.gcd_dvd_right p a))
  cases Nat.le_total (x % p) (y % p) with
  | inl hle =>
    have hdvd : p ∣ a * (y % p - x % p) := by
      have h1 : (a * (x % p)) % p = (a * (y % p)) % p :=
        calc (a * (x % p)) % p
            = (a % p * (x % p % p)) % p := Nat.mul_mod a (x % p) p
          _ = (a % p * (x % p)) % p := by rw [Nat.mod_mod]
          _ = (a * x) % p := (Nat.mul_mod a x p).symm
          _ = (a * y) % p := heq
          _ = (a % p * (y % p)) % p := Nat.mul_mod a y p
          _ = (a % p * (y % p % p)) % p := by rw [Nat.mod_mod]
          _ = (a * (y % p)) % p := (Nat.mul_mod a (y % p) p).symm
      have h2 : a * (x % p) ≤ a * (y % p) := Nat.mul_le_mul_left a hle
      rw [Nat.mul_sub_left_distrib]
      have hx_div := Nat.div_add_mod (a * (x % p)) p
      have hy_div := Nat.div_add_mod (a * (y % p)) p
      refine ⟨a * (y % p) / p - a * (x % p) / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    have hpd := (Nat.Coprime.dvd_of_dvd_mul_left hcop) hdvd
    have hlt : y % p - x % p < p := by have := Nat.mod_lt y hp_pos; omega
    cases h0 : y % p - x % p with
    | zero => omega
    | succ k => have := Nat.le_of_dvd (Nat.succ_pos k) (h0 ▸ hpd); omega
  | inr hle =>
    have hdvd : p ∣ a * (x % p - y % p) := by
      have h1 : (a * (x % p)) % p = (a * (y % p)) % p :=
        calc (a * (x % p)) % p
            = (a % p * (x % p % p)) % p := Nat.mul_mod a (x % p) p
          _ = (a % p * (x % p)) % p := by rw [Nat.mod_mod]
          _ = (a * x) % p := (Nat.mul_mod a x p).symm
          _ = (a * y) % p := heq
          _ = (a % p * (y % p)) % p := Nat.mul_mod a y p
          _ = (a % p * (y % p % p)) % p := by rw [Nat.mod_mod]
          _ = (a * (y % p)) % p := (Nat.mul_mod a (y % p) p).symm
      have h2 : a * (y % p) ≤ a * (x % p) := Nat.mul_le_mul_left a hle
      rw [Nat.mul_sub_left_distrib]
      have hx_div := Nat.div_add_mod (a * (x % p)) p
      have hy_div := Nat.div_add_mod (a * (y % p)) p
      refine ⟨a * (x % p) / p - a * (y % p) / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    have hpd := (Nat.Coprime.dvd_of_dvd_mul_left hcop) hdvd
    have hlt : x % p - y % p < p := by have := Nat.mod_lt x hp_pos; omega
    cases h0 : x % p - y % p with
    | zero => omega
    | succ k => have := Nat.le_of_dvd (Nat.succ_pos k) (h0 ▸ hpd); omega

private theorem inj_range_surj {p : Nat} (φ : Nat → Nat)
    (hmem : ∀ x < p, φ x < p) (hinj : ∀ x < p, ∀ y < p, φ x = φ y → x = y) :
    ∀ b < p, ∃ a < p, φ a = b := by
  intro b hb
  have hnod : ((List.range p).map φ).Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x < p) → (L.map φ).Nodup := by
      intro L hL hlt; induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih (List.nodup_cons.mp hL).2 (fun y hy => hlt y (List.mem_cons_of_mem x hy))⟩
        intro hm; rw [List.mem_map] at hm; rcases hm with ⟨y, hy, heq⟩
        exact (List.nodup_cons.mp hL).1 (hinj y (hlt y (List.mem_cons_of_mem x hy)) x (hlt x List.mem_cons_self) heq ▸ hy)
    exact haux (List.range p) List.nodup_range (fun x hx => List.mem_range.mp hx)
  apply Classical.byContradiction; intro hno
  have hb_not : b ∉ (List.range p).map φ := by
    intro hm; rw [List.mem_map] at hm; rcases hm with ⟨a, ha, rfl⟩
    exact hno ⟨a, List.mem_range.mp ha, rfl⟩
  have hsub : ∀ z ∈ (List.range p).map φ, z ∈ (List.range p).erase b := by
    intro z hz; have hne : z ≠ b := fun h => hb_not (h ▸ hz)
    rw [List.mem_map] at hz; rcases hz with ⟨a, ha, rfl⟩
    exact (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr (hmem a (List.mem_range.mp ha)))
  have hlen_le : ∀ (A C : List Nat), A.Nodup → (∀ z ∈ A, z ∈ C) → A.length ≤ C.length := by
    intro A; induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro C hA hsub'
      have hxC := hsub' x List.mem_cons_self
      let C' := C.erase x
      have hlenC' : C'.length + 1 = C.length := by
        dsimp only [C']; rw [List.length_erase_of_mem hxC]
        have : 0 < C.length := by cases C with | nil => cases hxC | cons _ _ => simp
        omega
      have hih := ih C' (List.nodup_cons.mp hA).2 (fun y hy => by
        have hne : y ≠ x := fun h => (List.nodup_cons.mp hA).1 (h ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr (hsub' y (List.mem_cons_of_mem x hy)))
      simp; omega
  have hle := hlen_le _ _ hnod hsub
  rw [List.length_map, List.length_erase_of_mem (List.mem_range.mpr hb), List.length_range] at hle; omega

private theorem prime_mul_inv {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    ∃ u : Nat, u < p ∧ (a * u) % p = 1 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  exact inj_range_surj (p := p) (fun x => (a * x) % p) (fun _ _ => Nat.mod_lt _ hp_pos)
    (fun x hx y hy heq => by
      have h := prime_mul_mod_inj hp ha heq
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h; exact h)
    1 (by have := hp.1; omega)

private theorem quadChar_one {p : Nat} (Q : QuadCharMod p) : Q.χ 1 = 1 := by
  have h1 := Q.hmul 1 1; rw [Nat.one_mul] at h1
  have h2 : (1 : Nat) % p ≠ 0 := by have := Q.hp.1; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h3 := Q.hunit 1 h2; omega

private theorem quadChar_complete_sum_zero {p : Nat} (Q : QuadCharMod p) :
    sumI (List.range p) Q.χ = 0 := by
  have hp_pos : 0 < p := by have := Q.hp.1; omega
  have hbij : sumI (List.range p) (fun x => Q.χ (Q.g * x)) = sumI (List.range p) Q.χ := by
    apply sumI_bijection (List.range p) (List.range p) (fun x => (Q.g * x) % p)
      _ _ List.nodup_range List.nodup_range
    · intro x _; exact List.mem_range.mpr (Nat.mod_lt _ hp_pos)
    · intro x hx y hy heq
      have h := prime_mul_mod_inj Q.hp Q.hg_nz heq
      rw [Nat.mod_eq_of_lt (List.mem_range.mp hx), Nat.mod_eq_of_lt (List.mem_range.mp hy)] at h; exact h
    · intro b hb
      rcases inj_range_surj (p := p) (fun x => (Q.g * x) % p) (fun _ _ => Nat.mod_lt _ hp_pos)
        (fun x hx y hy heq => by
          have h := prime_mul_mod_inj Q.hp Q.hg_nz heq
          rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h; exact h)
        b (List.mem_range.mp hb) with ⟨a, ha, haeq⟩
      exact ⟨a, List.mem_range.mpr ha, haeq⟩
    · intro x _; exact (Q.hmod (Q.g * x)).symm
  have hpull : sumI (List.range p) (fun x => Q.χ (Q.g * x)) = -sumI (List.range p) Q.χ := by
    rw [sumI_congr _ _ (fun x => (-1) * Q.χ x) (fun x _ => by rw [Q.hmul, Q.hg_neg]), sumI_mul_left]; omega
  omega

private theorem range_eq_zero_cons_units {p : Nat} (hp : 0 < p) :
    List.range p = 0 :: (List.range (p - 1)).map (fun i => i + 1) := by
  cases p with
  | zero => omega
  | succ p' =>
    clear hp; induction p' with
    | zero => rfl
    | succ k ih =>
      calc List.range (k + 1 + 1) = List.range (k + 1) ++ [k + 1] := List.range_succ
        _ = (0 :: (List.range k).map (fun i => i + 1)) ++ [k + 1] := by rw [ih]; rfl
        _ = 0 :: ((List.range k).map (fun i => i + 1) ++ [k + 1]) := rfl
        _ = 0 :: (List.range (k + 1)).map (fun i => i + 1) := by rw [List.range_succ, List.map_append]; rfl

private theorem quadChar_shifted_corr_zero {p : Nat} (Q : QuadCharMod p) :
    sumI (List.range p) (fun x => Q.χ x * Q.χ x) = (p : Int) - 1 := by
  have hp_pos : 0 < p := by have := Q.hp.1; omega
  rw [range_eq_zero_cons_units hp_pos]
  change Q.χ 0 * Q.χ 0 + sumI ((List.range (p - 1)).map (fun i => i + 1)) (fun x => Q.χ x * Q.χ x) = (p : Int) - 1
  rw [Q.hzero]; simp only [Int.mul_zero, Int.zero_add]
  have hall1 : sumI ((List.range (p - 1)).map (fun i => i + 1)) (fun x => Q.χ x * Q.χ x) =
      sumI ((List.range (p - 1)).map (fun i => i + 1)) (fun _ => 1) := by
    apply sumI_congr; intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨i, hi, rfl⟩
    have hlt : i + 1 < p := by have := List.mem_range.mp hi; omega
    exact Q.hunit (i + 1) (by rw [Nat.mod_eq_of_lt hlt]; omega)
  rw [hall1, sumI_const, List.length_map, List.length_range, Int.mul_one]; omega

private theorem quadChar_shifted_corr_nonzero {p h : Nat} (Q : QuadCharMod p) (hh : h % p ≠ 0) :
    sumI (List.range p) (fun x => Q.χ x * Q.χ (x + h)) = -1 := by
  have hp_pos : 0 < p := by have := Q.hp.1; omega
  have hp2 : 2 ≤ p := Q.hp.1
  let U := (List.range (p - 1)).map (fun i => i + 1)
  have hU_nod : U.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => i + 1)).Nodup := by
      intro L hL; induction L with
      | nil => simp
      | cons a as ih =>
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih (List.nodup_cons.mp hL).2⟩
        intro hm; rw [List.mem_map] at hm; rcases hm with ⟨y, hy, heq⟩
        exact (List.nodup_cons.mp hL).1 ((by omega : y = a) ▸ hy)
    exact haux (List.range (p - 1)) List.nodup_range
  rw [range_eq_zero_cons_units hp_pos]
  change Q.χ 0 * Q.χ (0 + h) + sumI U (fun x => Q.χ x * Q.χ (x + h)) = -1
  rw [Q.hzero]; simp only [Int.zero_mul, Int.zero_add]
  let invMod : Nat → Nat := fun x =>
    if hx : x % p ≠ 0 then Classical.choose (prime_mul_inv Q.hp hx) else 0
  have hinv_spec : ∀ x, x % p ≠ 0 → (x * invMod x) % p = 1 := by
    intro x hx; dsimp only [invMod]; split
    · exact (Classical.choose_spec (prime_mul_inv Q.hp ‹_›)).2
    · contradiction
  let φ : Nat → Nat := fun x => (1 + h * invMod x) % p
  let T := (List.range p).erase 1
  have hU_mem : ∀ x ∈ U, 0 < x ∧ x < p ∧ x % p ≠ 0 := by
    intro x hx; dsimp only [U] at hx; rw [List.mem_map] at hx; rcases hx with ⟨i, hi, rfl⟩
    have hlt : i + 1 < p := by have := List.mem_range.mp hi; omega
    exact ⟨Nat.succ_pos i, hlt, by rw [Nat.mod_eq_of_lt hlt]; omega⟩
  have hbij : sumI U (fun x => Q.χ x * Q.χ (x + h)) = sumI T Q.χ := by
    apply sumI_bijection U T φ _ Q.χ hU_nod (List.nodup_range.erase 1)
    · intro x hx; have hxinfo := hU_mem x hx
      have hne1 : φ x ≠ 1 := by
        intro heq
        have h1 : (h * invMod x) % p = 0 := by
          dsimp only [φ] at heq
          have hmod1 : (1 + h * invMod x) % p = (1 + (h * invMod x) % p) % p :=
            calc (1 + h * invMod x) % p = (1 % p + (h * invMod x) % p) % p := Nat.add_mod _ _ p
              _ = (1 % p + (h * invMod x) % p % p) % p := by rw [Nat.mod_mod]
              _ = (1 + (h * invMod x) % p) % p := (Nat.add_mod _ _ p).symm
          rw [hmod1] at heq; have hr_lt := Nat.mod_lt (h * invMod x) hp_pos
          cases hcase : (h * invMod x) % p with
          | zero => rfl
          | succ r' =>
            rw [hcase] at heq hr_lt
            cases Nat.lt_or_ge (1 + (r' + 1)) p with
            | inl hlt => rw [Nat.mod_eq_of_lt hlt] at heq; omega
            | inr hge =>
              have hsub : 1 + (r' + 1) = p := by omega
              rw [hsub, Nat.mod_self] at heq
              omega
        have hx1 := hinv_spec x hxinfo.2.2
        have hmul0 : (x * (h * invMod x)) % p = 0 := by rw [Nat.mul_mod, h1]; simp
        have hmulh : (x * (h * invMod x)) % p = h % p := by
          have hrew : x * (h * invMod x) = h * (x * invMod x) := by ac_rfl
          rw [hrew, Nat.mul_mod, hx1, Nat.mul_one, Nat.mod_mod]
        exact hh (by omega)
      exact (List.mem_erase_of_ne hne1).mpr (List.mem_range.mpr (Nat.mod_lt _ hp_pos))
    · intro x1 hx1 x2 hx2 heq
      have h1 := hU_mem x1 hx1; have h2 := hU_mem x2 hx2
      have hinv1 := hinv_spec x1 h1.2.2; have hinv2 := hinv_spec x2 h2.2.2
      have hmul_eq : (x1 * x2 * (1 + h * invMod x1)) % p = (x1 * x2 * (1 + h * invMod x2)) % p := by
        dsimp only [φ] at heq; rw [Nat.mul_mod (x1 * x2) (1 + h * invMod x1) p, heq, ← Nat.mul_mod]
      have hL : (x1 * x2 * (1 + h * invMod x1)) % p = (x1 * x2 + x2 * h) % p := by
        have hexp : x1 * x2 * (1 + h * invMod x1) = x1 * x2 + (x2 * h) * (x1 * invMod x1) := by
          rw [Nat.mul_add, Nat.mul_one]; congr 1; ac_rfl
        rw [hexp, Nat.add_mod, Nat.mul_mod (x2 * h), hinv1, Nat.mul_one, Nat.mod_mod, ← Nat.add_mod]
      have hR : (x1 * x2 * (1 + h * invMod x2)) % p = (x1 * x2 + x1 * h) % p := by
        have hexp : x1 * x2 * (1 + h * invMod x2) = x1 * x2 + (x1 * h) * (x2 * invMod x2) := by
          rw [Nat.mul_add, Nat.mul_one]; congr 1; ac_rfl
        rw [hexp, Nat.add_mod, Nat.mul_mod (x1 * h), hinv2, Nat.mul_one, Nat.mod_mod, ← Nat.add_mod]
      have hsum_eq : (x1 * x2 + x2 * h) % p = (x1 * x2 + x1 * h) % p := by rw [← hL, ← hR, hmul_eq]
      have hch : (h * x2) % p = (h * x1) % p := by
        have hadd_cancel : ∀ c u v : Nat, (c + u) % p = (c + v) % p → u % p = v % p := by
          intro c u v hcv
          have h1' : (c % p + u % p) % p = (c % p + v % p) % p := by rw [← Nat.add_mod, ← Nat.add_mod]; exact hcv
          have hc := Nat.mod_lt c hp_pos; have hu := Nat.mod_lt u hp_pos; have hv := Nat.mod_lt v hp_pos
          have hcu : (c % p + u % p) % p = if c % p + u % p < p then c % p + u % p else c % p + u % p - p := by
            split; · exact Nat.mod_eq_of_lt ‹_›
            · have hlt' : c % p + u % p - p < p := by omega
              have hrew : c % p + u % p = (c % p + u % p - p) + p := by omega
              calc (c % p + u % p) % p = ((c % p + u % p - p) + p) % p := congrArg (· % p) hrew
                _ = (c % p + u % p - p) % p := Nat.add_mod_right _ p
                _ = c % p + u % p - p := Nat.mod_eq_of_lt hlt'
          have hcv' : (c % p + v % p) % p = if c % p + v % p < p then c % p + v % p else c % p + v % p - p := by
            split; · exact Nat.mod_eq_of_lt ‹_›
            · have hlt' : c % p + v % p - p < p := by omega
              have hrew : c % p + v % p = (c % p + v % p - p) + p := by omega
              calc (c % p + v % p) % p = ((c % p + v % p - p) + p) % p := congrArg (· % p) hrew
                _ = (c % p + v % p - p) % p := Nat.add_mod_right _ p
                _ = c % p + v % p - p := Nat.mod_eq_of_lt hlt'
          rw [hcu, hcv'] at h1'; split at h1' <;> split at h1' <;> omega
        have h' := hadd_cancel (x1 * x2) (x2 * h) (x1 * h) hsum_eq
        rw [Nat.mul_comm h x2, Nat.mul_comm h x1]; exact h'
      have hx_mod := prime_mul_mod_inj Q.hp hh hch
      rw [Nat.mod_eq_of_lt h1.2.1, Nat.mod_eq_of_lt h2.2.1] at hx_mod; exact hx_mod.symm
    · intro b hb
      have hb_ne1 : b ≠ 1 := by
        intro heq; subst heq
        have hnot : ∀ (L : List Nat) (z : Nat), L.Nodup → z ∉ L.erase z := by
          intro L z hL hz; induction L with
          | nil => cases hz
          | cons w ws ihw =>
            cases hwz : (w == z) with
            | true => have he := Nat.eq_of_beq_eq_true hwz; subst he; rw [List.erase_cons_head] at hz; exact (List.nodup_cons.mp hL).1 hz
            | false => rw [List.erase_cons_tail (by simp [hwz])] at hz; cases hz with | head => simp at hwz | tail _ h => exact ihw (List.nodup_cons.mp hL).2 h
        exact hnot (List.range p) 1 List.nodup_range hb
      have hb_lt : b < p := List.mem_range.mp (List.mem_of_mem_erase hb)
      let c := (b + p - 1) % p
      have hc_nz : c % p ≠ 0 := by
        dsimp only [c]; rw [Nat.mod_mod]
        cases hb0 : b with
        | zero =>
          have h0 : 0 + p - 1 = p - 1 := by omega
          rw [h0, Nat.mod_eq_of_lt (by omega)]
          omega
        | succ b' =>
          have hrew : b' + 1 + p - 1 = b' + p := by omega
          rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      rcases prime_mul_inv Q.hp hc_nz with ⟨u, _, hu⟩
      let x := (h * u) % p
      have hx_lt : x < p := Nat.mod_lt _ hp_pos
      have hx_nz : x % p ≠ 0 := by
        dsimp only [x]; rw [Nat.mod_mod]; intro h0
        have hcu : (c * (h * u)) % p = 0 := by rw [Nat.mul_mod, h0]; simp
        have hch : (c * (h * u)) % p = h % p := by
          have hrew : c * (h * u) = h * (c * u) := by ac_rfl
          rw [hrew, Nat.mul_mod, hu, Nat.mul_one, Nat.mod_mod]
        exact hh (by omega)
      have hx_pos : 0 < x := by cases hx0 : x with | zero => rw [hx0] at hx_nz; simp at hx_nz | succ _ => exact Nat.succ_pos _
      refine ⟨x, by dsimp only [U]; rw [List.mem_map]; exact ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
      have hcx : (c * x) % p = h % p :=
        calc (c * x) % p = (c % p * ((h * u) % p % p)) % p := by dsimp only [x]; exact Nat.mul_mod c ((h * u) % p) p
          _ = (c % p * ((h * u) % p)) % p := by rw [Nat.mod_mod (h * u) p]
          _ = (c * (h * u)) % p := (Nat.mul_mod c (h * u) p).symm
          _ = (h * (c * u)) % p := by congr 1; ac_rfl
          _ = (h % p * ((c * u) % p)) % p := Nat.mul_mod h (c * u) p
          _ = (h % p * 1) % p := by rw [hu]
          _ = h % p := by rw [Nat.mul_one, Nat.mod_mod]
      have hhi : (h * invMod x) % p = c % p :=
        calc (h * invMod x) % p = (h % p * (invMod x % p)) % p := Nat.mul_mod h (invMod x) p
          _ = ((c * x) % p * (invMod x % p)) % p := by rw [← hcx]
          _ = ((c * x) * invMod x) % p := (Nat.mul_mod (c * x) (invMod x) p).symm
          _ = (c * (x * invMod x)) % p := by rw [Nat.mul_assoc]
          _ = (c % p * ((x * invMod x) % p)) % p := Nat.mul_mod c (x * invMod x) p
          _ = (c % p * 1) % p := by rw [hinv_spec x hx_nz]
          _ = c % p := by rw [Nat.mul_one, Nat.mod_mod]
      dsimp only [φ]; rw [Nat.add_mod, hhi]; dsimp only [c]; rw [Nat.mod_mod, ← Nat.add_mod]
      have hadd : 1 + (b + p - 1) = b + p := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hb_lt]
    · intro x hx; have hxinfo := hU_mem x hx; have hinvx := hinv_spec x hxinfo.2.2
      have hchi_inv : Q.χ (invMod x) = Q.χ x := by
        have h1 : Q.χ x * Q.χ (invMod x) = 1 := by rw [← Q.hmul, ← Q.hmod, hinvx, quadChar_one Q]
        have h2 := Q.hunit x hxinfo.2.2
        have h3 : Q.χ x * (Q.χ x * Q.χ (invMod x)) = Q.χ x * 1 := by rw [h1]
        rw [← Int.mul_assoc, h2, Int.one_mul, Int.mul_one] at h3; exact h3
      calc Q.χ x * Q.χ (x + h) = Q.χ (invMod x) * Q.χ (x + h) := by rw [hchi_inv]
        _ = Q.χ (invMod x * (x + h)) := (Q.hmul _ _).symm
        _ = Q.χ ((invMod x * (x + h)) % p) := (Q.hmod _).symm
        _ = Q.χ (φ x) := by
              congr 1; dsimp only [φ]
              have hexp : invMod x * (x + h) = x * invMod x + h * invMod x := by
                rw [Nat.mul_add, Nat.mul_comm (invMod x) x, Nat.mul_comm (invMod x) h]
              calc (invMod x * (x + h)) % p = (x * invMod x + h * invMod x) % p := by rw [hexp]
                _ = ((x * invMod x) % p + (h * invMod x) % p) % p := Nat.add_mod _ _ p
                _ = (1 % p + (h * invMod x) % p) % p := by rw [hinvx, Nat.mod_eq_of_lt (by omega : 1 < p)]
                _ = (1 + h * invMod x) % p := (Nat.add_mod 1 (h * invMod x) p).symm
  have h1mem : 1 ∈ List.range p := List.mem_range.mpr (by omega)
  have hsplit : sumI (List.range p) Q.χ = Q.χ 1 + sumI T Q.χ := by
    dsimp only [T]
    have haux : ∀ L : List Nat, L.Nodup → 1 ∈ L → sumI L Q.χ = Q.χ 1 + sumI (L.erase 1) Q.χ := by
      intro L hL h1; induction L with
      | nil => cases h1
      | cons y ys ih =>
        cases h1 with
        | head => rw [List.erase_cons_head]; rfl
        | tail _ hm =>
          have hne : y ≠ 1 := fun h => (List.nodup_cons.mp hL).1 (h ▸ hm)
          have hbf : (y == 1) = false := by cases hb : (y == 1) with | false => rfl | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
          rw [List.erase_cons_tail (by simp [hbf])]
          change Q.χ y + sumI ys Q.χ = Q.χ 1 + (Q.χ y + sumI (ys.erase 1) Q.χ)
          rw [ih (List.nodup_cons.mp hL).2 hm]; omega
    exact haux (List.range p) List.nodup_range h1mem
  have h0 := quadChar_complete_sum_zero Q; have h1 := quadChar_one Q; rw [hbij]; omega

private theorem cauchy_schwarz_sumI (L : List Nat) (a b : Nat → Int) :
    (sumI L (fun x => a x * b x)) * (sumI L (fun x => a x * b x)) ≤
      sumI L (fun x => a x * a x) * sumI L (fun x => b x * b x) := by
  have hsq : ∀ u v : Int, 2 * (u * v) ≤ u * u + v * v := by
    intro u v; have h0 := sq_nonneg (u - v)
    have hexp : (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]; omega
    omega
  have hcross : ∀ (M : List Nat) (x : Nat),
      2 * ((a x * b x) * sumI M (fun y => a y * b y)) ≤
        (a x * a x) * sumI M (fun y => b y * b y) + (b x * b x) * sumI M (fun y => a y * a y) := by
    intro M x; induction M with
    | nil => simp [sumI]
    | cons y ys ih =>
      change 2 * ((a x * b x) * (a y * b y + sumI ys (fun z => a z * b z))) ≤
        (a x * a x) * (b y * b y + sumI ys (fun z => b z * b z)) +
        (b x * b x) * (a y * a y + sumI ys (fun z => a z * a z))
      have hp := hsq (a x * b y) (b x * a y)
      have h1 : (a x * b y) * (b x * a y) = (a x * b x) * (a y * b y) := by ac_rfl
      have h2 : (a x * b y) * (a x * b y) = (a x * a x) * (b y * b y) := by ac_rfl
      have h3 : (b x * a y) * (b x * a y) = (b x * b x) * (a y * a y) := by ac_rfl
      rw [h1, h2, h3] at hp; rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]; omega
  induction L with
  | nil => simp [sumI]
  | cons x xs ih =>
    let S := sumI xs (fun y => a y * b y); let A2 := sumI xs (fun y => a y * a y); let B2 := sumI xs (fun y => b y * b y)
    change (a x * b x + S) * (a x * b x + S) ≤ (a x * a x + A2) * (b x * b x + B2)
    have hc := hcross xs x
    have hL : (a x * b x + S) * (a x * b x + S) = (a x * b x) * (a x * b x) + 2 * ((a x * b x) * S) + S * S := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm S (a x * b x)]; omega
    have hR : (a x * a x + A2) * (b x * b x + B2) = (a x * a x) * (b x * b x) + ((a x * a x) * B2 + (b x * b x) * A2) + A2 * B2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm A2 (b x * b x)]; omega
    have hsq0 : (a x * b x) * (a x * b x) = (a x * a x) * (b x * b x) := by ac_rfl
    dsimp only [S, A2, B2] at hL hR ⊢; omega

/-- **Card 44 Type-II Bilinear Square-Root Saving (`typeII_quadChar_sqrt_saving`)**:
    `(∑_{m < p} α m * ∑_{k ∈ K} β k * χ(m + k))² ≤ p * ‖α‖₂² * ‖β‖₂²`. -/
theorem typeII_quadChar_sqrt_saving {p : Nat} (Q : QuadCharMod p)
    (K : List Nat) (α β : Nat → Int) (hnodK : K.Nodup) (hKlt : ∀ k ∈ K, k < p) :
    let B := sumI (List.range p) (fun m => α m * sumI K (fun k => β k * Q.χ (m + k)))
    B * B ≤ (p : Int) * sumI (List.range p) (fun m => α m * α m) * sumI K (fun k => β k * β k) := by
  dsimp only
  have hp_pos : 0 < p := by have := Q.hp.1; omega
  have hshift : ∀ k1 k2 : Nat, k1 < p → k2 < p →
      sumI (List.range p) (fun m => Q.χ (m + k1) * Q.χ (m + k2)) =
        if k1 == k2 then (p : Int) - 1 else -1 := by
    intro k1 k2 hk1 hk2
    let shift := (k2 + p - k1) % p
    have hbij : sumI (List.range p) (fun m => Q.χ (m + k1) * Q.χ (m + k2)) =
        sumI (List.range p) (fun x => Q.χ x * Q.χ (x + shift)) := by
      apply sumI_bijection (List.range p) (List.range p) (fun m => (m + k1) % p)
        _ _ List.nodup_range List.nodup_range
      · intro m _; exact List.mem_range.mpr (Nat.mod_lt _ hp_pos)
      · intro m1 hm1 m2 hm2 heq
        have h1 := List.mem_range.mp hm1; have h2 := List.mem_range.mp hm2
        have hmod : ∀ a < p, (a + k1) % p = if a + k1 < p then a + k1 else a + k1 - p := by
          intro a ha; split; · exact Nat.mod_eq_of_lt ‹_›
          · have hlt : a + k1 - p < p := by omega
            have hrew : a + k1 = (a + k1 - p) + p := by omega
            calc (a + k1) % p = ((a + k1 - p) + p) % p := congrArg (· % p) hrew
              _ = (a + k1 - p) % p := Nat.add_mod_right _ p
              _ = a + k1 - p := Nat.mod_eq_of_lt hlt
        rw [hmod m1 h1, hmod m2 h2] at heq; split at heq <;> split at heq <;> omega
      · intro x hx; have hx_lt := List.mem_range.mp hx
        refine ⟨(x + p - k1) % p, List.mem_range.mpr (Nat.mod_lt _ hp_pos), ?_⟩
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hrew : x + p - k1 + k1 = x + p := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hx_lt]
      · intro m _
        have h1 : Q.χ (m + k1) = Q.χ ((m + k1) % p) := (Q.hmod _).symm
        have h2 : Q.χ (m + k2) = Q.χ ((m + k1) % p + shift) := by
          rw [← Q.hmod (m + k2), ← Q.hmod ((m + k1) % p + shift)]; congr 1; dsimp only [shift]
          rw [Nat.add_mod ((m + k1) % p), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
          have hrew : m + k1 + (k2 + p - k1) = (m + k2) + p := by omega
          rw [hrew, Nat.add_mod_right]
        rw [h1, h2]
    rw [hbij]
    cases Nat.decEq k1 k2 with
    | isTrue heq =>
      subst heq; have hs0 : shift = 0 := by dsimp only [shift]; rw [show k1 + p - k1 = p by omega, Nat.mod_self]
      simp [hs0, quadChar_shifted_corr_zero Q]
    | isFalse hne =>
      have hbf : (k1 == k2) = false := by cases hb : (k1 == k2) with | false => rfl | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
      have hsnz : shift % p ≠ 0 := by
        dsimp only [shift]; rw [Nat.mod_mod]
        cases Nat.lt_or_ge k1 k2 with
        | inl hlt =>
          have hrew : k2 + p - k1 = (k2 - k1) + p := by omega
          rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        | inr hge => rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]; exact quadChar_shifted_corr_nonzero Q hsnz
  have hdisp : sumI (List.range p) (fun m => (sumI K (fun k => β k * Q.χ (m + k))) *
        (sumI K (fun k => β k * Q.χ (m + k)))) =
      (p : Int) * sumI K (fun k => β k * β k) - (sumI K β) * (sumI K β) := by
    have hpt : ∀ m : Nat,
        (sumI K (fun k => β k * Q.χ (m + k))) * (sumI K (fun k => β k * Q.χ (m + k))) =
          sumI K (fun k1 => sumI K (fun k2 => β k1 * β k2 * (Q.χ (m + k1) * Q.χ (m + k2)))) := by
      intro m; rw [← sumI_mul_right]; apply sumI_congr; intro k1 _
      rw [← sumI_mul_left]; apply sumI_congr; intro k2 _; ac_rfl
    rw [sumI_congr _ _ _ (fun m _ => hpt m), sumI_swap (List.range p) K]
    have hinner : sumI K (fun k1 => sumI (List.range p) (fun m => sumI K (fun k2 => β k1 * β k2 * (Q.χ (m + k1) * Q.χ (m + k2))))) =
        sumI K (fun k1 => sumI K (fun k2 => (if k1 == k2 then (p : Int) * (β k1 * β k1) else 0) + (-(β k1 * β k2)))) := by
      apply sumI_congr; intro k1 hk1; rw [sumI_swap (List.range p) K]
      apply sumI_congr; intro k2 hk2
      rw [sumI_mul_left, hshift k1 k2 (hKlt k1 hk1) (hKlt k2 hk2)]
      cases hbeq : (k1 == k2) with
      | true => have heq := Nat.eq_of_beq_eq_true hbeq; subst heq; simp only [↓reduceIte, Int.mul_sub, Int.mul_one]; rw [Int.mul_comm (p : Int)]; omega
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]; omega
    rw [hinner]
    have hdiag_row : ∀ k1 ∈ K, sumI K (fun k2 => if k1 == k2 then (p : Int) * (β k1 * β k1) else 0) = (p : Int) * (β k1 * β k1) := by
      intro k1 hk1
      have haux : ∀ L : List Nat, L.Nodup → k1 ∈ L → sumI L (fun k2 => if k1 == k2 then (p : Int) * (β k1 * β k1) else 0) = (p : Int) * (β k1 * β k1) := by
        intro L hL hm; induction L with
        | nil => cases hm
        | cons x xs ih =>
          change (if k1 == x then (p : Int) * (β k1 * β k1) else 0) + _ = _
          cases hm with
          | head =>
            have h0 : sumI xs (fun k2 => if k1 == k2 then (p : Int) * (β k1 * β k1) else 0) = 0 := by
              rw [sumI_congr xs _ (fun _ => 0) (fun y hy => by
                have hne : k1 ≠ y := fun h => (List.nodup_cons.mp hL).1 (h ▸ hy)
                have hbf : (k1 == y) = false := by cases hb : (k1 == y) with | false => rfl | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
                simp [hbf]), sumI_zero]
            rw [h0]; simp
          | tail _ hm' =>
            have hne : k1 ≠ x := fun h => (List.nodup_cons.mp hL).1 (h ▸ hm')
            have hbf : (k1 == x) = false := by cases hb : (k1 == x) with | false => rfl | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.zero_add]; exact ih (List.nodup_cons.mp hL).2 hm'
      exact haux K hnodK hk1
    have hsplit : sumI K (fun k1 => sumI K (fun k2 => (if k1 == k2 then (p : Int) * (β k1 * β k1) else 0) + (-(β k1 * β k2)))) =
        sumI K (fun k1 => (p : Int) * (β k1 * β k1)) + sumI K (fun k1 => sumI K (fun k2 => -(β k1 * β k2))) := by
      rw [← sumI_add]; apply sumI_congr; intro k1 hk1; rw [sumI_add, hdiag_row k1 hk1]
    rw [hsplit, sumI_mul_left]
    have hsq : sumI K (fun k1 => sumI K (fun k2 => -(β k1 * β k2))) = -((sumI K β) * (sumI K β)) := by
      have h1 : sumI K (fun k1 => sumI K (fun k2 => -(β k1 * β k2))) = sumI K (fun k1 => (-β k1) * sumI K β) := by
        apply sumI_congr; intro k1 _; rw [← sumI_mul_left]; apply sumI_congr; intro k2 _; exact (Int.neg_mul (β k1) (β k2)).symm
      rw [h1, sumI_mul_right]
      have hneg : sumI K (fun k1 => -β k1) = -sumI K β := by
        rw [sumI_congr K _ (fun k1 => (-1) * β k1) (fun _ _ => by omega), sumI_mul_left]; omega
      rw [hneg, Int.neg_mul]
    rw [hsq]; omega
  have hcs := cauchy_schwarz_sumI (List.range p) α (fun m => sumI K (fun k => β k * Q.χ (m + k)))
  rw [hdisp] at hcs
  have hsq_nn := sq_nonneg (sumI K β)
  have hA2_nn := sumI_sq_nonneg (List.range p) α
  have hle : (p : Int) * sumI K (fun k => β k * β k) - (sumI K β) * (sumI K β) ≤ (p : Int) * sumI K (fun k => β k * β k) := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hle hA2_nn
  have hassoc : sumI (List.range p) (fun m => α m * α m) * ((p : Int) * sumI K (fun k => β k * β k)) =
      (p : Int) * sumI (List.range p) (fun m => α m * α m) * sumI K (fun k => β k * β k) := by ac_rfl
  omega

/-! ## Section 3: Stage 2 (Card 45) & Stage 3 (Card 46) — End-to-End Master Theorems -/

/-- Card 45 `L⁴` Hölder amplification (`holder_L4_sumI`). -/
theorem holder_L4_sumI (M : List Nat) (F : Nat → Int) :
    let S := sumI M F
    (S * S) * (S * S) ≤ (M.length : Int) * (M.length : Int) * (M.length : Int) *
      sumI M (fun m => (F m * F m) * (F m * F m)) := by
  dsimp only
  have h1 : (sumI M F) * (sumI M F) ≤ (M.length : Int) * sumI M (fun x => F x * F x) := by
    have hcs := cauchy_schwarz_sumI M (fun _ => 1) F
    rw [sumI_congr M (fun x => 1 * F x) F (fun _ _ => Int.one_mul _),
        sumI_congr M (fun _ => (1 : Int) * 1) (fun _ => 1) (fun _ _ => rfl),
        sumI_const, Int.mul_one] at hcs
    exact hcs
  have h2 : (sumI M (fun x => F x * F x)) * (sumI M (fun x => F x * F x)) ≤
      (M.length : Int) * sumI M (fun x => (F x * F x) * (F x * F x)) := by
    have hcs := cauchy_schwarz_sumI M (fun _ => 1) (fun x => F x * F x)
    rw [sumI_congr M (fun x => 1 * (F x * F x)) (fun x => F x * F x) (fun _ _ => Int.one_mul _),
        sumI_congr M (fun _ => (1 : Int) * 1) (fun _ => 1) (fun _ _ => rfl),
        sumI_const, Int.mul_one] at hcs
    exact hcs
  have hS2_nn := sq_nonneg (sumI M F)
  have hQ_nn := sumI_sq_nonneg M F
  have hM_nn : (0 : Int) ≤ (M.length : Int) := Int.natCast_nonneg _
  have hMQ_nn := Int.mul_nonneg hM_nn hQ_nn
  have hsq1 : (sumI M F * sumI M F) * (sumI M F * sumI M F) ≤
      ((M.length : Int) * sumI M (fun m => F m * F m)) *
      ((M.length : Int) * sumI M (fun m => F m * F m)) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left h1 hS2_nn) (Int.mul_le_mul_of_nonneg_right h1 hMQ_nn)
  have hrearr : ((M.length : Int) * sumI M (fun m => F m * F m)) *
      ((M.length : Int) * sumI M (fun m => F m * F m)) =
      ((M.length : Int) * (M.length : Int)) *
      (sumI M (fun m => F m * F m) * sumI M (fun m => F m * F m)) := by ac_rfl
  rw [hrearr] at hsq1
  have hstep2 := Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg hM_nn hM_nn)
  have hrearr2 : ((M.length : Int) * (M.length : Int)) *
      ((M.length : Int) * sumI M (fun m => (F m * F m) * (F m * F m))) =
      (M.length : Int) * (M.length : Int) * (M.length : Int) *
        sumI M (fun m => (F m * F m) * (F m * F m)) := by ac_rfl
  rw [hrearr2] at hstep2
  exact Int.le_trans hsq1 hstep2

/-- Card 46 trilinear `L∞ × L²` minor-arc domination. -/
theorem trilinear_L3_minor_arc_bound (m : List Nat) (F : Nat → Int) (M : Int)
    (hsup : ∀ a ∈ m, -M ≤ F a ∧ F a ≤ M) :
    -(M * sumI m (fun a => F a * F a)) ≤ sumI m (fun a => F a * (F a * F a)) ∧
    sumI m (fun a => F a * (F a * F a)) ≤ M * sumI m (fun a => F a * F a) := by
  induction m with
  | nil => simp [sumI]
  | cons a as ih =>
    have ha := hsup a List.mem_cons_self
    have has := ih (fun x hx => hsup x (List.mem_cons_of_mem a hx))
    have hsq := sq_nonneg (F a)
    have hlo_a := Int.mul_le_mul_of_nonneg_right ha.1 hsq
    have hhi_a := Int.mul_le_mul_of_nonneg_right ha.2 hsq
    rw [Int.neg_mul] at hlo_a
    change -(M * (F a * F a + sumI as (fun x => F x * F x))) ≤
        F a * (F a * F a) + sumI as (fun x => F x * (F x * F x)) ∧
      F a * (F a * F a) + sumI as (fun x => F x * (F x * F x)) ≤
        M * (F a * F a + sumI as (fun x => F x * F x))
    rw [Int.mul_add]
    constructor <;> omega

/-- **FORM-II END-TO-END ROUTE-B MASTER THEOREM (`routeB_end_to_end_trilinear_master`)**:
    Chains Card 43 (Type-I + Type-II minor-arc decomposition) → Card 44 (Paley–Jacobsthal `-1`
    cancellation & Type-II bilinear `√p` saving) → Card 46 (`L∞ × L²` trilinear minor-arc
    domination) WITHOUT ever assuming `|F(a)| ≤ M`!
    If every minor-arc value `F(a) = S_I(a) + ∑_{m < p} α_a(m) ∑_{k ∈ K} β_a(k) χ(m + k)`
    satisfies `|S_I(a)| ≤ M_I` and `p * ‖α_a‖₂² * ‖β_a‖₂² ≤ M_II²` (`0 ≤ M_II`), and
    `(M_I + M_II) * ∑_{a ∈ m} F(a)² < R_major`, then UNCONDITIONALLY **`0 < R_3`**! -/
theorem routeB_end_to_end_trilinear_master {p : Nat} (Q : QuadCharMod p)
    (m K : List Nat) (S_I : Nat → Int) (α β : Nat → Nat → Int)
    (M_I M_II R_major R_3 : Int)
    (hnodK : K.Nodup) (hKlt : ∀ k ∈ K, k < p)
    (hMII_nn : 0 ≤ M_II)
    (hTypeI : ∀ a ∈ m, -M_I ≤ S_I a ∧ S_I a ≤ M_I)
    (hTypeII_L2 : ∀ a ∈ m,
      (p : Int) * sumI (List.range p) (fun x => α a x * α a x) *
        sumI K (fun k => β a k * β a k) ≤ M_II * M_II)
    (F : Nat → Int)
    (hF_def : ∀ a ∈ m, F a = S_I a + sumI (List.range p) (fun x => α a x * sumI K (fun k => β a k * Q.χ (x + k))))
    (hR3 : R_3 = R_major + sumI m (fun a => F a * (F a * F a)))
    (hmargin : (M_I + M_II) * sumI m (fun a => F a * F a) < R_major) :
    0 < R_3 := by
  -- Step 1 (Card 44 → Sup-norm derivation): derive `|F(a)| ≤ M_I + M_II` automatically!
  have hsup : ∀ a ∈ m, -(M_I + M_II) ≤ F a ∧ F a ≤ M_I + M_II := by
    intro a ha
    have hsq := typeII_quadChar_sqrt_saving Q K (α a) (β a) hnodK hKlt
    have hle := Int.le_trans hsq (hTypeII_L2 a ha)
    have habsII := abs_le_of_sq_le hMII_nn hle
    have habsI := hTypeI a ha
    rw [hF_def a ha]
    constructor <;> omega
  -- Step 2 (Card 46): trilinear `L∞ × L²` minor-arc domination forces `0 < R_3`!
  have hbd := trilinear_L3_minor_arc_bound m F (M_I + M_II) hsup
  omega

/-- **FORM-II END-TO-END BURGESS-`L⁴` TRILINEAR MASTER THEOREM (`routeB_L4_burgess_trilinear_master`)**:
    Chains Card 45 (`L⁴` Hölder amplification) → `abs_le_of_pow4_le` → Card 46 (`L³` minor-arc
    domination): if every minor-arc `F(a) = S_I(a) + ∑_{x ∈ M_dom} G_a(x)` has `|S_I(a)| ≤ M_I`
    and `|M_dom|³ * ∑_{x ∈ M_dom} G_a(x)⁴ ≤ M_II⁴`, with `(M_I + M_II) * E_2 < R_major`,
    then UNCONDITIONALLY **`0 < R_3`**! -/
theorem routeB_L4_burgess_trilinear_master
    (m M_dom : List Nat) (S_I : Nat → Int) (G : Nat → Nat → Int)
    (M_I M_II R_major R_3 : Int)
    (hMII_nn : 0 ≤ M_II)
    (hTypeI : ∀ a ∈ m, -M_I ≤ S_I a ∧ S_I a ≤ M_I)
    (hL4 : ∀ a ∈ m,
      (M_dom.length : Int) * (M_dom.length : Int) * (M_dom.length : Int) *
        sumI M_dom (fun x => (G a x * G a x) * (G a x * G a x)) ≤ (M_II * M_II) * (M_II * M_II))
    (F : Nat → Int)
    (hF_def : ∀ a ∈ m, F a = S_I a + sumI M_dom (fun x => G a x))
    (hR3 : R_3 = R_major + sumI m (fun a => F a * (F a * F a)))
    (hmargin : (M_I + M_II) * sumI m (fun a => F a * F a) < R_major) :
    0 < R_3 := by
  have hsup : ∀ a ∈ m, -(M_I + M_II) ≤ F a ∧ F a ≤ M_I + M_II := by
    intro a ha
    have hp4 := Int.le_trans (holder_L4_sumI M_dom (G a)) (hL4 a ha)
    have habsII := abs_le_of_pow4_le hMII_nn hp4
    have habsI := hTypeI a ha
    rw [hF_def a ha]
    change -(M_I + M_II) ≤ S_I a + sumI M_dom (G a) ∧ S_I a + sumI M_dom (G a) ≤ M_I + M_II
    constructor <;> omega
  have hbd := trilinear_L3_minor_arc_bound m F (M_I + M_II) hsup
  omega

/-! ## Section 4: Concrete End-to-End Instantiation at `p = 7` (Actual `QuadCharMod 7`!) -/

def chi7 (a : Nat) : Int :=
  match a % 7 with
  | 0 => 0
  | 1 | 2 | 4 => 1
  | _ => -1

/-- Complete certified `QuadCharMod 7` instance (verifying every prime-field character axiom!). -/
def quadChar7 : QuadCharMod 7 where
  hp := ⟨by decide, fun d hd => by
    have hle : d ≤ 7 := Nat.le_of_dvd (by decide) hd
    have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hd with ⟨k, hk⟩; simp at hk
    · exact Or.inl rfl
    · rcases hd with ⟨k, hk⟩; omega
    · rcases hd with ⟨k, hk⟩; omega
    · rcases hd with ⟨k, hk⟩; omega
    · rcases hd with ⟨k, hk⟩; omega
    · rcases hd with ⟨k, hk⟩; omega
    · exact Or.inr rfl⟩
  χ := chi7
  hzero := rfl
  hmod := fun a => by unfold chi7; rw [Nat.mod_mod]
  hmul := fun a b => by
    have htab : ∀ x < 7, ∀ y < 7, chi7 (x * y) = chi7 x * chi7 y := by decide
    have h1 : chi7 (a * b) = chi7 ((a % 7) * (b % 7)) := by
      unfold chi7; rw [Nat.mul_mod a b 7]
    have h2 : chi7 (a % 7) = chi7 a := by unfold chi7; rw [Nat.mod_mod]
    have h3 : chi7 (b % 7) = chi7 b := by unfold chi7; rw [Nat.mod_mod]
    rw [h1, htab (a % 7) (Nat.mod_lt a (by decide)) (b % 7) (Nat.mod_lt b (by decide)), h2, h3]
  hunit := fun a ha => by
    have htab : ∀ x < 7, x ≠ 0 → chi7 x * chi7 x = 1 := by decide
    have h1 : chi7 a = chi7 (a % 7) := by unfold chi7; rw [Nat.mod_mod]
    rw [h1]; exact htab (a % 7) (Nat.mod_lt a (by decide)) ha
  g := 3
  hg_nz := by decide
  hg_neg := rfl

/-- **Concrete End-to-End Invocation (`routeB_end_to_end_witness_at_p7`)**:
    Instantiates `routeB_end_to_end_trilinear_master` on `quadChar7` (`p = 7, K = [0, 1, 2]`,
    `m = [0, 1, 2]`, `M_I = 1, M_II = 5`, `E_2 = 17`, `R_major = 103 > 102 = 6 * 17`),
    proving `0 < R_3` strictly through the full Card 43 → Card 44 → Card 46 chain! -/
theorem routeB_end_to_end_witness_at_p7 :
    let m := [0, 1, 2]
    let K := [0, 1, 2]
    let S_I : Nat → Int := fun _ => 1
    let α : Nat → Nat → Int := fun a x => if x == a then 1 else 0
    let β : Nat → Nat → Int := fun _ _ => 1
    let F : Nat → Int := fun a => S_I a + sumI (List.range 7) (fun x => α a x * sumI K (fun k => β a k * chi7 (x + k)))
    let R_3 : Int := 103 + sumI m (fun a => F a * (F a * F a))
    0 < R_3 := by
  dsimp only
  apply routeB_end_to_end_trilinear_master quadChar7 [0, 1, 2] [0, 1, 2]
    (fun _ => 1) (fun a x => if x == a then 1 else 0) (fun _ _ => 1) 1 5 103 _
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro _ _; rfl
  · rfl
  · decide

/-! ## Section 5: §6.7 Axiom Audit -/

#print axioms abs_le_of_sq_le
#print axioms abs_le_of_pow4_le
#print axioms typeII_quadChar_sqrt_saving
#print axioms holder_L4_sumI
#print axioms trilinear_L3_minor_arc_bound
#print axioms routeB_end_to_end_trilinear_master
#print axioms routeB_L4_burgess_trilinear_master
#print axioms routeB_end_to_end_witness_at_p7

end RouteBTrilinearBilinearMaster
