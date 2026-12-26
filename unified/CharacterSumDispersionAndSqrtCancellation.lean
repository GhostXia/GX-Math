/-!
# Card 44: Quadratic Character-Sum Orthogonality, Paley–Jacobsthal `-1` Cancellation & Type-II √-Saving

Route B Pillar 2 (connecting directly to Card 43's Type-II Bilinear Dispersion):
100% standalone pure Lean 4.36.0 (zero Mathlib, zero complex exponentials — pure `Int` over `𝔽_p`):

1. **Stage 1 — Axiomatic Non-Trivial Quadratic Character mod Prime `p` & Complete Sum Vanishing**:
   - Structure `QuadCharMod p` (`χ : Nat → Int` with `χ 0 = 0`, `p`-periodicity, multiplicativity,
     `χ(a)² = 1` for `p ∤ a`, and a non-residue `g` with `χ(g) = -1`).
   - Proves `quadChar_complete_sum_zero`: `∑_{x < p} χ(x) = 0` via the multiplication bijection `x ↦ g*x mod p`.
2. **Stage 2 — Exact Paley–Jacobsthal Shifted-Correlation Cancellation (`-1`)**:
   - Proves `quadChar_shifted_corr_zero`: `∑_{x < p} χ(x) * χ(x) = p - 1`.
   - Proves `quadChar_shifted_corr_nonzero`: for EVERY shift `h` with `h % p ≠ 0`,
       `∑_{x < p} χ(x) * χ(x + h) = -1`!
     (Via the exact `𝔽_pˣ` inversion bijection `x ↦ (1 + h * x⁻¹) mod p` hitting every residue except `1`!)
3. **Stage 3 — Chained Form-II Theorems: Exact Paley Variance & Type-II Bilinear Square-Root Saving**:
   - `quadChar_bilinear_dispersion_exact`: for ANY `Nodup` subset `K ⊆ {0, ..., p - 1}` and ANY
     weights `β : Nat → Int`,
       `∑_{m < p} (∑_{k ∈ K} β k * χ(m + k))² = p * (∑_{k ∈ K} (β k)²) - (∑_{k ∈ K} β k)²`.
   - `paley_jacobsthal_variance_exact` (`β ≡ 1`):
       `∑_{m < p} (∑_{k ∈ K} χ(m + k))² = |K| * (p - |K|)`.
   - `typeII_quadChar_sqrt_saving` (plugging into Card 43's Type-II Cauchy–Schwarz!):
       `(∑_{m < p} α m * ∑_{k ∈ K} β k * χ(m + k))² ≤ p * (∑_{m < p} (α m)²) * (∑_{k ∈ K} (β k)²)`,
     achieving the full Pólya–Vinogradov / Large-Sieve **square-root cancellation** in pure `Int`!
4. **Stage 4 — Zero-Axiom Kernel Verification (`char_sum_dispersion_demo`)**:
   Verifies exact Legendre sums (`= 0`), all shifted correlations (`= -1`) at `p = 7, 11, 13`,
   exact Paley–Jacobsthal variance `5 * 6 = 30` at `p = 11`, and Type-II square-root saving.
-/

namespace CharacterSumDispersionAndSqrtCancellation

/-! ## Section 1: Pure `Int` Sum & Prime-Field Bijection Primitives -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def sumI (L : List Nat) (f : Nat → Int) : Int :=
  match L with
  | [] => 0
  | x :: xs => f x + sumI xs f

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
            have hw_not := (List.nodup_cons.mp hL).1
            have hws_nod := (List.nodup_cons.mp hL).2
            cases hwz : (w == z) with
            | true =>
              have he : w = z := Nat.eq_of_beq_eq_true hwz; subst he
              rw [List.erase_cons_head] at hz; exact hw_not hz
            | false =>
              rw [List.erase_cons_tail (by simp [hwz])] at hz
              cases hz with
              | head => simp at hwz
              | tail _ h => exact ihw hws_nod h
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

/-- Prime-field cancellation: for prime `p` and `p ∤ a`, `a * x ≡ a * y (mod p) → x % p = y % p`. -/
private theorem prime_mul_mod_inj {p a x y : Nat} (hp : IsPrime p) (ha : a % p ≠ 0)
    (heq : (a * x) % p = (a * y) % p) : x % p = y % p := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hcop : Nat.gcd p a = 1 := by
    have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    rcases hp.2 _ hd with h1 | hp'
    · exact h1
    · exfalso
      have hpa : p ∣ a := hp' ▸ Nat.gcd_dvd_right p a
      exact ha (Nat.mod_eq_zero_of_dvd hpa)
  have hxy : x % p ≤ y % p ∨ y % p ≤ x % p := Nat.le_total _ _
  cases hxy with
  | inl hle =>
    have hdvd : p ∣ a * (y % p - x % p) := by
      have h1 : (a * (x % p)) % p = (a * (y % p)) % p := by
        calc (a * (x % p)) % p
            = (a % p * (x % p % p)) % p := Nat.mul_mod a (x % p) p
          _ = (a % p * (x % p)) % p := by rw [Nat.mod_mod]
          _ = (a * x) % p := (Nat.mul_mod a x p).symm
          _ = (a * y) % p := heq
          _ = (a % p * (y % p)) % p := Nat.mul_mod a y p
          _ = (a % p * (y % p % p)) % p := by rw [Nat.mod_mod]
          _ = (a * (y % p)) % p := (Nat.mul_mod a (y % p) p).symm
      have h2 : a * (x % p) ≤ a * (y % p) := Nat.mul_le_mul_left a hle
      have hdiff : a * (y % p - x % p) = a * (y % p) - a * (x % p) := Nat.mul_sub_left_distrib a _ _
      rw [hdiff]
      have hx_div := Nat.div_add_mod (a * (x % p)) p
      have hy_div := Nat.div_add_mod (a * (y % p)) p
      refine ⟨a * (y % p) / p - a * (x % p) / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    have hpd : p ∣ (y % p - x % p) := (Nat.Coprime.dvd_of_dvd_mul_left hcop) hdvd
    have hlt : y % p - x % p < p := by have := Nat.mod_lt y hp_pos; omega
    cases h0 : y % p - x % p with
    | zero => omega
    | succ k =>
      have hge := Nat.le_of_dvd (Nat.succ_pos k) (h0 ▸ hpd)
      omega
  | inr hle =>
    have hdvd : p ∣ a * (x % p - y % p) := by
      have h1 : (a * (x % p)) % p = (a * (y % p)) % p := by
        calc (a * (x % p)) % p
            = (a % p * (x % p % p)) % p := Nat.mul_mod a (x % p) p
          _ = (a % p * (x % p)) % p := by rw [Nat.mod_mod]
          _ = (a * x) % p := (Nat.mul_mod a x p).symm
          _ = (a * y) % p := heq
          _ = (a % p * (y % p)) % p := Nat.mul_mod a y p
          _ = (a % p * (y % p % p)) % p := by rw [Nat.mod_mod]
          _ = (a * (y % p)) % p := (Nat.mul_mod a (y % p) p).symm
      have h2 : a * (y % p) ≤ a * (x % p) := Nat.mul_le_mul_left a hle
      have hdiff : a * (x % p - y % p) = a * (x % p) - a * (y % p) := Nat.mul_sub_left_distrib a _ _
      rw [hdiff]
      have hx_div := Nat.div_add_mod (a * (x % p)) p
      have hy_div := Nat.div_add_mod (a * (y % p)) p
      refine ⟨a * (x % p) / p - a * (y % p) / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    have hpd : p ∣ (x % p - y % p) := (Nat.Coprime.dvd_of_dvd_mul_left hcop) hdvd
    have hlt : x % p - y % p < p := by have := Nat.mod_lt x hp_pos; omega
    cases h0 : x % p - y % p with
    | zero => omega
    | succ k =>
      have hge := Nat.le_of_dvd (Nat.succ_pos k) (h0 ▸ hpd)
      omega

/-- Pigeonhole surjectivity on `Fin` (`List.range p`): any injective self-map on `List.range p` is surjective! -/
private theorem inj_range_surj {p : Nat} (φ : Nat → Nat)
    (hmem : ∀ x < p, φ x < p)
    (hinj : ∀ x < p, ∀ y < p, φ x = φ y → x = y) :
    ∀ b < p, ∃ a < p, φ a = b := by
  intro b hb
  -- `L := (List.range p).map φ` is `Nodup` of length `p` inside `List.range p`.
  have hnod : ((List.range p).map φ).Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x < p) → (L.map φ).Nodup := by
      intro L hL hlt
      induction L with
      | nil => simp
      | cons x xs ih =>
        have hx_not := (List.nodup_cons.mp hL).1
        have hxs_nod := (List.nodup_cons.mp hL).2
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hxs_nod (fun y hy => hlt y (List.mem_cons_of_mem x hy))⟩
        intro hm; rw [List.mem_map] at hm
        rcases hm with ⟨y, hy, heq⟩
        have hxy := hinj y (hlt y (List.mem_cons_of_mem x hy)) x (hlt x List.mem_cons_self) heq
        exact hx_not (hxy ▸ hy)
    exact haux (List.range p) List.nodup_range (fun x hx => List.mem_range.mp hx)
  -- If `b ∉ L`, then `L` embeds into `(List.range p).erase b` of length `p - 1`, contradicting `|L| = p`!
  apply Classical.byContradiction
  intro hno
  have hb_not : b ∉ (List.range p).map φ := by
    intro hm; rw [List.mem_map] at hm
    rcases hm with ⟨a, ha, rfl⟩
    exact hno ⟨a, List.mem_range.mp ha, rfl⟩
  have hsub : ∀ z ∈ (List.range p).map φ, z ∈ (List.range p).erase b := by
    intro z hz
    have hne : z ≠ b := fun h => hb_not (h ▸ hz)
    rw [List.mem_map] at hz; rcases hz with ⟨a, ha, rfl⟩
    exact (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr (hmem a (List.mem_range.mp ha)))
  have hlen_le : ∀ (A C : List Nat), A.Nodup → (∀ z ∈ A, z ∈ C) → A.length ≤ C.length := by
    intro A; induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro C hA hsub'
      have hx_not := (List.nodup_cons.mp hA).1
      have hxs_nod := (List.nodup_cons.mp hA).2
      have hxC := hsub' x List.mem_cons_self
      let C' := C.erase x
      have hlenC' : C'.length + 1 = C.length := by
        dsimp only [C']; rw [List.length_erase_of_mem hxC]
        have hpos : 0 < C.length := by cases C with | nil => cases hxC | cons _ _ => simp
        omega
      have hih := ih C' hxs_nod (fun y hy => by
        have hne : y ≠ x := fun h => hx_not (h ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr (hsub' y (List.mem_cons_of_mem x hy)))
      simp; omega
  have hle := hlen_le _ _ hnod hsub
  rw [List.length_map, List.length_erase_of_mem (List.mem_range.mpr hb), List.length_range] at hle
  omega

/-- Existence of multiplicative inverse mod prime `p` (`a % p ≠ 0 → ∃ u < p, (a * u) % p = 1`). -/
private theorem prime_mul_inv {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    ∃ u : Nat, u < p ∧ (a * u) % p = 1 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hsurj := inj_range_surj (p := p) (fun x => (a * x) % p)
    (fun x _ => Nat.mod_lt _ hp_pos)
    (fun x hx y hy heq => by
      have h := prime_mul_mod_inj hp ha heq
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h; exact h)
  exact hsurj 1 (by have := hp.1; omega)

/-! ## Section 2: Stage 1 — Quadratic Character Mod Prime `p` & Complete Sum Vanishing -/

/-- Axiomatic non-trivial quadratic character mod prime `p` (the Legendre symbol mod `p`). -/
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

theorem quadChar_one {p : Nat} (Q : QuadCharMod p) : Q.χ 1 = 1 := by
  have h1 : Q.χ (1 * 1) = Q.χ 1 * Q.χ 1 := Q.hmul 1 1
  have h2 : (1 : Nat) % p ≠ 0 := by
    have := Q.hp.1; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h3 := Q.hunit 1 h2
  rw [Nat.one_mul] at h1
  omega

/-- **Complete Quadratic Character-Sum Vanishing (`quadChar_complete_sum_zero`)**:
    `∑_{x < p} χ(x) = 0` for every non-trivial quadratic character mod prime `p`! -/
theorem quadChar_complete_sum_zero {p : Nat} (Q : QuadCharMod p) :
    sumI (List.range p) Q.χ = 0 := by
  have hp_pos : 0 < p := by have := Q.hp.1; omega
  have hbij : sumI (List.range p) (fun x => Q.χ (Q.g * x)) = sumI (List.range p) Q.χ := by
    apply sumI_bijection (List.range p) (List.range p) (fun x => (Q.g * x) % p)
      (fun x => Q.χ (Q.g * x)) Q.χ List.nodup_range List.nodup_range
    · intro x _; exact List.mem_range.mpr (Nat.mod_lt _ hp_pos)
    · intro x hx y hy heq
      have h := prime_mul_mod_inj Q.hp Q.hg_nz heq
      rw [Nat.mod_eq_of_lt (List.mem_range.mp hx), Nat.mod_eq_of_lt (List.mem_range.mp hy)] at h
      exact h
    · intro b hb
      rcases inj_range_surj (p := p) (fun x => (Q.g * x) % p)
        (fun _ _ => Nat.mod_lt _ hp_pos)
        (fun x hx y hy heq => by
          have h := prime_mul_mod_inj Q.hp Q.hg_nz heq
          rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h; exact h)
        b (List.mem_range.mp hb) with ⟨a, ha, haeq⟩
      exact ⟨a, List.mem_range.mpr ha, haeq⟩
    · intro x _; exact (Q.hmod (Q.g * x)).symm
  have hpull : sumI (List.range p) (fun x => Q.χ (Q.g * x)) = -sumI (List.range p) Q.χ := by
    have h1 : sumI (List.range p) (fun x => Q.χ (Q.g * x)) =
        sumI (List.range p) (fun x => (-1) * Q.χ x) :=
      sumI_congr _ _ _ (fun x _ => by rw [Q.hmul, Q.hg_neg])
    rw [h1, sumI_mul_left]; omega
  omega

/-! ## Section 3: Stage 2 — Exact Paley–Jacobsthal Shifted-Correlation Cancellation (`-1`) -/

/-- Split `List.range p` (`p ≥ 1`) as `0 :: units`, where `units = (List.range (p - 1)).map (· + 1)`. -/
private theorem range_eq_zero_cons_units {p : Nat} (hp : 0 < p) :
    List.range p = 0 :: (List.range (p - 1)).map (fun i => i + 1) := by
  cases p with
  | zero => omega
  | succ p' =>
    have h : List.range (p' + 1) = 0 :: (List.range p').map (fun i => i + 1) := by
      clear hp
      induction p' with
      | zero => rfl
      | succ k ih =>
        calc List.range (k + 1 + 1)
            = List.range (k + 1) ++ [k + 1] := List.range_succ
          _ = (0 :: (List.range k).map (fun i => i + 1)) ++ [k + 1] := by rw [ih]
          _ = 0 :: ((List.range k).map (fun i => i + 1) ++ [k + 1]) := rfl
          _ = 0 :: (List.range (k + 1)).map (fun i => i + 1) := by
                rw [List.range_succ, List.map_append]; rfl
    exact h

/-- **Diagonal Correlation (`quadChar_shifted_corr_zero`)**:
    `∑_{x < p} χ(x) * χ(x) = p - 1`. -/
theorem quadChar_shifted_corr_zero {p : Nat} (Q : QuadCharMod p) :
    sumI (List.range p) (fun x => Q.χ x * Q.χ x) = (p : Int) - 1 := by
  have hp_pos : 0 < p := by have := Q.hp.1; omega
  rw [range_eq_zero_cons_units hp_pos]
  change Q.χ 0 * Q.χ 0 + sumI ((List.range (p - 1)).map (fun i => i + 1)) (fun x => Q.χ x * Q.χ x) =
    (p : Int) - 1
  rw [Q.hzero]; simp only [Int.mul_zero, Int.zero_add]
  have hall1 : sumI ((List.range (p - 1)).map (fun i => i + 1)) (fun x => Q.χ x * Q.χ x) =
      sumI ((List.range (p - 1)).map (fun i => i + 1)) (fun _ => 1) := by
    apply sumI_congr; intro x hx
    rw [List.mem_map] at hx; rcases hx with ⟨i, hi, rfl⟩
    have hlt : i + 1 < p := by have := List.mem_range.mp hi; omega
    apply Q.hunit (i + 1)
    rw [Nat.mod_eq_of_lt hlt]; omega
  rw [hall1, sumI_const, List.length_map, List.length_range, Int.mul_one]
  have hp1 : 1 ≤ p := by omega
  omega

/-- **Exact Paley–Jacobsthal Off-Diagonal Cancellation (`quadChar_shifted_corr_nonzero`)**:
    For EVERY shift `h` with `h % p ≠ 0`:
      `∑_{x < p} χ(x) * χ(x + h) = -1`! -/
theorem quadChar_shifted_corr_nonzero {p h : Nat} (Q : QuadCharMod p) (hh : h % p ≠ 0) :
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
  -- Split `x = 0` off: `χ(0)*χ(h) = 0`, leaving `∑_{x ∈ U} χ(x) * χ(x + h)`.
  rw [range_eq_zero_cons_units hp_pos]
  change Q.χ 0 * Q.χ (0 + h) + sumI U (fun x => Q.χ x * Q.χ (x + h)) = -1
  rw [Q.hzero]; simp only [Int.zero_mul, Int.zero_add]
  -- Define `invMod x` = multiplicative inverse of `x` mod `p` (via `Classical.choose` on `prime_mul_inv`),
  -- and `φ(x) = (1 + h * invMod x) % p`, which bijects `U` onto `(List.range p).erase 1`!
  let invMod : Nat → Nat := fun x =>
    if hx : x % p ≠ 0 then Classical.choose (prime_mul_inv Q.hp hx) else 0
  have hinv_spec : ∀ x, x % p ≠ 0 → (x * invMod x) % p = 1 := by
    intro x hx
    dsimp only [invMod]
    split
    · exact (Classical.choose_spec (prime_mul_inv Q.hp ‹_›)).2
    · contradiction
  let φ : Nat → Nat := fun x => (1 + h * invMod x) % p
  let T := (List.range p).erase 1
  have hU_mem : ∀ x ∈ U, 0 < x ∧ x < p ∧ x % p ≠ 0 := by
    intro x hx; dsimp only [U] at hx; rw [List.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hlt : i + 1 < p := by have := List.mem_range.mp hi; omega
    exact ⟨Nat.succ_pos i, hlt, by rw [Nat.mod_eq_of_lt hlt]; omega⟩
  have hbij : sumI U (fun x => Q.χ x * Q.χ (x + h)) = sumI T Q.χ := by
    apply sumI_bijection U T φ (fun x => Q.χ x * Q.χ (x + h)) Q.χ hU_nod (List.nodup_range.erase 1)
    · -- `φ(x) ∈ (List.range p).erase 1`:
      intro x hx
      have hxinfo := hU_mem x hx
      have hne1 : φ x ≠ 1 := by
        intro heq
        have h1 : (h * invMod x) % p = 0 := by
          dsimp only [φ] at heq
          have hmod1 : (1 + h * invMod x) % p = (1 + (h * invMod x) % p) % p := by
            calc (1 + h * invMod x) % p
                = (1 % p + (h * invMod x) % p) % p := Nat.add_mod 1 (h * invMod x) p
              _ = (1 % p + (h * invMod x) % p % p) % p := by rw [Nat.mod_mod]
              _ = (1 + (h * invMod x) % p) % p := (Nat.add_mod 1 ((h * invMod x) % p) p).symm
          rw [hmod1] at heq
          have hr_lt := Nat.mod_lt (h * invMod x) hp_pos
          cases hcase : (h * invMod x) % p with
          | zero => rfl
          | succ r' =>
            rw [hcase] at heq hr_lt
            cases Nat.lt_or_ge (1 + (r' + 1)) p with
            | inl hlt => rw [Nat.mod_eq_of_lt hlt] at heq; omega
            | inr hge =>
              have hsub : 1 + (r' + 1) = p := by omega
              rw [hsub, Nat.mod_self] at heq; omega
        have hx1 := hinv_spec x hxinfo.2.2
        have hmul0 : (x * (h * invMod x)) % p = 0 := by rw [Nat.mul_mod, h1]; simp
        have hmulh : (x * (h * invMod x)) % p = h % p := by
          have hrew : x * (h * invMod x) = h * (x * invMod x) := by ac_rfl
          rw [hrew, Nat.mul_mod, hx1, Nat.mul_one, Nat.mod_mod]
        exact hh (by omega)
      exact (List.mem_erase_of_ne hne1).mpr (List.mem_range.mpr (Nat.mod_lt _ hp_pos))
    · -- Injectivity of `φ` on `U`:
      intro x1 hx1 x2 hx2 heq
      have h1 := hU_mem x1 hx1
      have h2 := hU_mem x2 hx2
      have hinv1 := hinv_spec x1 h1.2.2
      have hinv2 := hinv_spec x2 h2.2.2
      -- Multiply `1 + h * invMod x1 ≡ 1 + h * invMod x2 (mod p)` by `x1 * x2`:
      have hmul_eq : (x1 * x2 * (1 + h * invMod x1)) % p = (x1 * x2 * (1 + h * invMod x2)) % p := by
        dsimp only [φ] at heq
        rw [Nat.mul_mod (x1 * x2) (1 + h * invMod x1) p, heq, ← Nat.mul_mod]
      have hL : (x1 * x2 * (1 + h * invMod x1)) % p = (x1 * x2 + x2 * h) % p := by
        have hexp : x1 * x2 * (1 + h * invMod x1) = x1 * x2 + (x2 * h) * (x1 * invMod x1) := by
          rw [Nat.mul_add, Nat.mul_one]; congr 1; ac_rfl
        rw [hexp, Nat.add_mod, Nat.mul_mod (x2 * h), hinv1, Nat.mul_one, Nat.mod_mod, ← Nat.add_mod]
      have hR : (x1 * x2 * (1 + h * invMod x2)) % p = (x1 * x2 + x1 * h) % p := by
        have hexp : x1 * x2 * (1 + h * invMod x2) = x1 * x2 + (x1 * h) * (x2 * invMod x2) := by
          rw [Nat.mul_add, Nat.mul_one]; congr 1; ac_rfl
        rw [hexp, Nat.add_mod, Nat.mul_mod (x1 * h), hinv2, Nat.mul_one, Nat.mod_mod, ← Nat.add_mod]
      have hsum_eq : (x1 * x2 + x2 * h) % p = (x1 * x2 + x1 * h) % p := by rw [← hL, ← hR, hmul_eq]
      -- Cancel `x1 * x2` mod `p`:
      have hch : (h * x2) % p = (h * x1) % p := by
        have hadd_cancel : ∀ c u v : Nat, (c + u) % p = (c + v) % p → u % p = v % p := by
          intro c u v hcv
          have h1' : (c % p + u % p) % p = (c % p + v % p) % p := by
            rw [← Nat.add_mod, ← Nat.add_mod]; exact hcv
          have hc := Nat.mod_lt c hp_pos
          have hu := Nat.mod_lt u hp_pos
          have hv := Nat.mod_lt v hp_pos
          have hcu : (c % p + u % p) % p = if c % p + u % p < p then c % p + u % p else c % p + u % p - p := by
            split
            · exact Nat.mod_eq_of_lt ‹_›
            · have hlt' : c % p + u % p - p < p := by omega
              have hrew : c % p + u % p = (c % p + u % p - p) + p := by omega
              calc (c % p + u % p) % p = ((c % p + u % p - p) + p) % p := congrArg (· % p) hrew
                _ = (c % p + u % p - p) % p := Nat.add_mod_right _ p
                _ = c % p + u % p - p := Nat.mod_eq_of_lt hlt'
          have hcv' : (c % p + v % p) % p = if c % p + v % p < p then c % p + v % p else c % p + v % p - p := by
            split
            · exact Nat.mod_eq_of_lt ‹_›
            · have hlt' : c % p + v % p - p < p := by omega
              have hrew : c % p + v % p = (c % p + v % p - p) + p := by omega
              calc (c % p + v % p) % p = ((c % p + v % p - p) + p) % p := congrArg (· % p) hrew
                _ = (c % p + v % p - p) % p := Nat.add_mod_right _ p
                _ = c % p + v % p - p := Nat.mod_eq_of_lt hlt'
          rw [hcu, hcv'] at h1'
          split at h1' <;> split at h1' <;> omega
        have h' := hadd_cancel (x1 * x2) (x2 * h) (x1 * h) hsum_eq
        rw [Nat.mul_comm h x2, Nat.mul_comm h x1]; exact h'
      have hx_mod := prime_mul_mod_inj Q.hp hh hch
      rw [Nat.mod_eq_of_lt h1.2.1, Nat.mod_eq_of_lt h2.2.1] at hx_mod
      exact hx_mod.symm
    · -- Surjectivity of `φ : U → T` (`b ∈ T` means `b < p ∧ b ≠ 1`):
      intro b hb
      have hb_ne1 : b ≠ 1 := by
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
        exact hnot (List.range p) 1 List.nodup_range hb
      have hb_lt : b < p := List.mem_range.mp (List.mem_of_mem_erase hb)
      -- Solve `1 + h * invMod x ≡ b (mod p)` ⟺ `(b + p - 1) * x ≡ h (mod p)`:
      let c := (b + p - 1) % p
      have hc_nz : c % p ≠ 0 := by
        dsimp only [c]; rw [Nat.mod_mod]
        cases hb0 : b with
        | zero =>
          have h0 : 0 + p - 1 = p - 1 := by omega
          rw [h0, Nat.mod_eq_of_lt (by omega)]; omega
        | succ b' =>
          have hrew : b' + 1 + p - 1 = b' + p := by omega
          rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      rcases prime_mul_inv Q.hp hc_nz with ⟨u, _, hu⟩
      let x := (h * u) % p
      have hx_lt : x < p := Nat.mod_lt _ hp_pos
      have hx_nz : x % p ≠ 0 := by
        dsimp only [x]; rw [Nat.mod_mod]
        intro h0
        have hcu : (c * (h * u)) % p = 0 := by rw [Nat.mul_mod, h0]; simp
        have hch : (c * (h * u)) % p = h % p := by
          have hrew : c * (h * u) = h * (c * u) := by ac_rfl
          rw [hrew, Nat.mul_mod, hu, Nat.mul_one, Nat.mod_mod]
        exact hh (by omega)
      have hx_pos : 0 < x := by
        cases hx0 : x with | zero => rw [hx0] at hx_nz; simp at hx_nz | succ _ => exact Nat.succ_pos _
      have hxU : x ∈ U := by
        dsimp only [U]; rw [List.mem_map]
        exact ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩
      refine ⟨x, hxU, ?_⟩
      -- Verify `φ x = (1 + h * invMod x) % p = b`:
      have hcx : (c * x) % p = h % p := by
        calc (c * x) % p
            = (c % p * ((h * u) % p % p)) % p := by dsimp only [x]; exact Nat.mul_mod c ((h * u) % p) p
          _ = (c % p * ((h * u) % p)) % p := by rw [Nat.mod_mod (h * u) p]
          _ = (c * (h * u)) % p := (Nat.mul_mod c (h * u) p).symm
          _ = (h * (c * u)) % p := by congr 1; ac_rfl
          _ = (h % p * ((c * u) % p)) % p := Nat.mul_mod h (c * u) p
          _ = (h % p * 1) % p := by rw [hu]
          _ = h % p := by rw [Nat.mul_one, Nat.mod_mod]
      have hinvx := hinv_spec x hx_nz
      have hhi : (h * invMod x) % p = c % p := by
        calc (h * invMod x) % p
            = (h % p * (invMod x % p)) % p := Nat.mul_mod h (invMod x) p
          _ = ((c * x) % p * (invMod x % p)) % p := by rw [← hcx]
          _ = ((c * x) * invMod x) % p := (Nat.mul_mod (c * x) (invMod x) p).symm
          _ = (c * (x * invMod x)) % p := by rw [Nat.mul_assoc]
          _ = (c % p * ((x * invMod x) % p)) % p := Nat.mul_mod c (x * invMod x) p
          _ = (c % p * 1) % p := by rw [hinvx]
          _ = c % p := by rw [Nat.mul_one, Nat.mod_mod]
      dsimp only [φ]
      rw [Nat.add_mod, hhi]
      dsimp only [c]; rw [Nat.mod_mod, ← Nat.add_mod]
      have hadd : 1 + (b + p - 1) = b + p := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hb_lt]
    · -- Value identity: `χ(x) * χ(x + h) = χ(1 + h * invMod x) = χ(φ x)`!
      intro x hx
      have hxinfo := hU_mem x hx
      have hinvx := hinv_spec x hxinfo.2.2
      have hchi_inv : Q.χ (invMod x) = Q.χ x := by
        have h1 : Q.χ x * Q.χ (invMod x) = 1 := by
          rw [← Q.hmul, ← Q.hmod, hinvx, quadChar_one Q]
        have h2 : Q.χ x * Q.χ x = 1 := Q.hunit x hxinfo.2.2
        have h3 : Q.χ x * (Q.χ x * Q.χ (invMod x)) = Q.χ x * 1 := by rw [h1]
        rw [← Int.mul_assoc, h2, Int.one_mul, Int.mul_one] at h3
        exact h3
      calc Q.χ x * Q.χ (x + h)
          = Q.χ (invMod x) * Q.χ (x + h) := by rw [hchi_inv]
        _ = Q.χ (invMod x * (x + h)) := (Q.hmul _ _).symm
        _ = Q.χ ((invMod x * (x + h)) % p) := (Q.hmod _).symm
        _ = Q.χ (φ x) := by
              congr 1; dsimp only [φ]
              have hexp : invMod x * (x + h) = x * invMod x + h * invMod x := by
                rw [Nat.mul_add, Nat.mul_comm (invMod x) x, Nat.mul_comm (invMod x) h]
              calc (invMod x * (x + h)) % p
                  = (x * invMod x + h * invMod x) % p := by rw [hexp]
                _ = ((x * invMod x) % p + (h * invMod x) % p) % p := Nat.add_mod _ _ p
                _ = (1 % p + (h * invMod x) % p) % p := by rw [hinvx, Nat.mod_eq_of_lt (by omega : 1 < p)]
                _ = (1 + h * invMod x) % p := (Nat.add_mod 1 (h * invMod x) p).symm
  -- Finally, `sumI T Q.χ = sumI (List.range p) Q.χ - Q.χ 1 = 0 - 1 = -1`!
  have h1mem : 1 ∈ List.range p := List.mem_range.mpr (by omega)
  have hsplit : sumI (List.range p) Q.χ = Q.χ 1 + sumI T Q.χ := by
    dsimp only [T]
    have haux : ∀ L : List Nat, L.Nodup → 1 ∈ L → sumI L Q.χ = Q.χ 1 + sumI (L.erase 1) Q.χ := by
      intro L hL h1
      induction L with
      | nil => cases h1
      | cons y ys ih =>
        cases h1 with
        | head => rw [List.erase_cons_head]; rfl
        | tail _ hm =>
          have hne : y ≠ 1 := fun h => (List.nodup_cons.mp hL).1 (h ▸ hm)
          have hbf : (y == 1) = false := by
            cases hb : (y == 1) with | false => rfl | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
          rw [List.erase_cons_tail (by simp [hbf])]
          change Q.χ y + sumI ys Q.χ = Q.χ 1 + (Q.χ y + sumI (ys.erase 1) Q.χ)
          rw [ih (List.nodup_cons.mp hL).2 hm]; omega
    exact haux (List.range p) List.nodup_range h1mem
  have h0 := quadChar_complete_sum_zero Q
  have h1 := quadChar_one Q
  rw [hbij]; omega

/-- Shift-invariance of complete sum mod `p`: `∑_{m < p} χ(m + k1) * χ(m + k2) = ∑_{x < p} χ(x) * χ(x + (k2 + p - k1))`. -/
private theorem quadChar_shift_invariance {p : Nat} (Q : QuadCharMod p) (k1 k2 : Nat)
    (hk1 : k1 < p) (hk2 : k2 < p) :
    sumI (List.range p) (fun m => Q.χ (m + k1) * Q.χ (m + k2)) =
      if k1 == k2 then (p : Int) - 1 else -1 := by
  have hp_pos : 0 < p := by have := Q.hp.1; omega
  let shift := (k2 + p - k1) % p
  have hbij : sumI (List.range p) (fun m => Q.χ (m + k1) * Q.χ (m + k2)) =
      sumI (List.range p) (fun x => Q.χ x * Q.χ (x + shift)) := by
    apply sumI_bijection (List.range p) (List.range p) (fun m => (m + k1) % p)
      _ _ List.nodup_range List.nodup_range
    · intro m _; exact List.mem_range.mpr (Nat.mod_lt _ hp_pos)
    · intro m1 hm1 m2 hm2 heq
      have h1 := List.mem_range.mp hm1
      have h2 := List.mem_range.mp hm2
      have hmod : ∀ a < p, (a + k1) % p = if a + k1 < p then a + k1 else a + k1 - p := by
        intro a ha; split
        · exact Nat.mod_eq_of_lt ‹_›
        · have hlt : a + k1 - p < p := by omega
          have hrew : a + k1 = (a + k1 - p) + p := by omega
          calc (a + k1) % p = ((a + k1 - p) + p) % p := congrArg (· % p) hrew
            _ = (a + k1 - p) % p := Nat.add_mod_right _ p
            _ = a + k1 - p := Nat.mod_eq_of_lt hlt
      rw [hmod m1 h1, hmod m2 h2] at heq
      split at heq <;> split at heq <;> omega
    · intro x hx
      have hx_lt := List.mem_range.mp hx
      let m := (x + p - k1) % p
      refine ⟨m, List.mem_range.mpr (Nat.mod_lt _ hp_pos), ?_⟩
      dsimp only [m]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hrew : x + p - k1 + k1 = x + p := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hx_lt]
    · intro m _
      have h1 : Q.χ (m + k1) = Q.χ ((m + k1) % p) := (Q.hmod _).symm
      have h2 : Q.χ (m + k2) = Q.χ ((m + k1) % p + shift) := by
        rw [← Q.hmod (m + k2), ← Q.hmod ((m + k1) % p + shift)]
        congr 1; dsimp only [shift]
        rw [Nat.add_mod ((m + k1) % p), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
        have hrew : m + k1 + (k2 + p - k1) = (m + k2) + p := by omega
        rw [hrew, Nat.add_mod_right]
      rw [h1, h2]
  rw [hbij]
  cases Nat.decEq k1 k2 with
  | isTrue heq =>
    subst heq
    have hs0 : shift = 0 := by
      dsimp only [shift]; have hrew : k1 + p - k1 = p := by omega
      rw [hrew, Nat.mod_self]
    simp [hs0, quadChar_shifted_corr_zero Q]
  | isFalse hne =>
    have hbf : (k1 == k2) = false := by
      cases hb : (k1 == k2) with | false => rfl | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
    have hsnz : shift % p ≠ 0 := by
      dsimp only [shift]; rw [Nat.mod_mod]
      cases Nat.lt_or_ge k1 k2 with
      | inl hlt =>
        have hrew : k2 + p - k1 = (k2 - k1) + p := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      | inr hge =>
        have hlt : k2 + p - k1 < p := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    exact quadChar_shifted_corr_nonzero Q hsnz

/-! ## Section 4: Stage 3 — Exact Paley Variance & Type-II Bilinear √-Cancellation -/

/-- Pure `Int` Cauchy–Schwarz on `sumI` (from Card 43). -/
theorem cauchy_schwarz_sumI (L : List Nat) (a b : Nat → Int) :
    (sumI L (fun x => a x * b x)) * (sumI L (fun x => a x * b x)) ≤
      sumI L (fun x => a x * a x) * sumI L (fun x => b x * b x) := by
  have hsq : ∀ u v : Int, 2 * (u * v) ≤ u * u + v * v := by
    intro u v
    have h0 : 0 ≤ (u - v) * (u - v) := by
      cases Int.le_total 0 (u - v) with
      | inl h => exact Int.mul_nonneg h h
      | inr h =>
        have hn : 0 ≤ -(u - v) := by omega
        rw [← Int.neg_mul_neg (u - v) (u - v)]; exact Int.mul_nonneg hn hn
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
    let S := sumI xs (fun y => a y * b y)
    let A2 := sumI xs (fun y => a y * a y)
    let B2 := sumI xs (fun y => b y * b y)
    change (a x * b x + S) * (a x * b x + S) ≤ (a x * a x + A2) * (b x * b x + B2)
    have hc := hcross xs x
    have hL : (a x * b x + S) * (a x * b x + S) =
        (a x * b x) * (a x * b x) + 2 * ((a x * b x) * S) + S * S := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm S (a x * b x)]; omega
    have hR : (a x * a x + A2) * (b x * b x + B2) =
        (a x * a x) * (b x * b x) + ((a x * a x) * B2 + (b x * b x) * A2) + A2 * B2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm A2 (b x * b x)]; omega
    have hsq0 : (a x * b x) * (a x * b x) = (a x * a x) * (b x * b x) := by ac_rfl
    dsimp only [S, A2, B2] at hL hR ⊢; omega

/-- **Exact Weighted Dispersion Identity (`quadChar_bilinear_dispersion_exact`)**:
    For ANY `Nodup` list `K` with `∀ k ∈ K, k < p` and ANY weights `β : Nat → Int`:
      `∑_{m < p} (∑_{k ∈ K} β k * χ(m + k))² = p * (∑_{k ∈ K} (β k)²) - (∑_{k ∈ K} β k)²`! -/
theorem quadChar_bilinear_dispersion_exact {p : Nat} (Q : QuadCharMod p)
    (K : List Nat) (β : Nat → Int) (hnodK : K.Nodup) (hKlt : ∀ k ∈ K, k < p) :
    sumI (List.range p) (fun m => (sumI K (fun k => β k * Q.χ (m + k))) *
        (sumI K (fun k => β k * Q.χ (m + k)))) =
      (p : Int) * sumI K (fun k => β k * β k) - (sumI K β) * (sumI K β) := by
  have hexp : sumI (List.range p) (fun m => (sumI K (fun k => β k * Q.χ (m + k))) *
        (sumI K (fun k => β k * Q.χ (m + k)))) =
      sumI K (fun k1 => sumI K (fun k2 =>
        β k1 * β k2 * sumI (List.range p) (fun m => Q.χ (m + k1) * Q.χ (m + k2)))) := by
    have hpt : ∀ m : Nat,
        (sumI K (fun k => β k * Q.χ (m + k))) * (sumI K (fun k => β k * Q.χ (m + k))) =
          sumI K (fun k1 => sumI K (fun k2 => β k1 * β k2 * (Q.χ (m + k1) * Q.χ (m + k2)))) := by
      intro m
      rw [← sumI_mul_right]
      apply sumI_congr; intro k1 _
      rw [← sumI_mul_left]
      apply sumI_congr; intro k2 _; ac_rfl
    rw [sumI_congr _ _ _ (fun m _ => hpt m), sumI_swap (List.range p) K]
    apply sumI_congr; intro k1 _
    rw [sumI_swap (List.range p) K]
    apply sumI_congr; intro k2 _
    exact sumI_mul_left (List.range p) (β k1 * β k2) _
  rw [hexp]
  have hsub : sumI K (fun k1 => sumI K (fun k2 =>
        β k1 * β k2 * sumI (List.range p) (fun m => Q.χ (m + k1) * Q.χ (m + k2)))) =
      sumI K (fun k1 => sumI K (fun k2 =>
        (if k1 == k2 then (p : Int) * (β k1 * β k1) else 0) + (-(β k1 * β k2)))) := by
    apply sumI_congr; intro k1 hk1
    apply sumI_congr; intro k2 hk2
    rw [quadChar_shift_invariance Q k1 k2 (hKlt k1 hk1) (hKlt k2 hk2)]
    cases hbeq : (k1 == k2) with
    | true =>
      have heq := Nat.eq_of_beq_eq_true hbeq; subst heq
      simp only [↓reduceIte, Int.mul_sub, Int.mul_one]; rw [Int.mul_comm (p : Int)]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]; omega
  rw [hsub]
  have hdiag_row : ∀ k1 ∈ K,
      sumI K (fun k2 => if k1 == k2 then (p : Int) * (β k1 * β k1) else 0) =
        (p : Int) * (β k1 * β k1) := by
    intro k1 hk1
    have haux : ∀ L : List Nat, L.Nodup → k1 ∈ L →
        sumI L (fun k2 => if k1 == k2 then (p : Int) * (β k1 * β k1) else 0) =
          (p : Int) * (β k1 * β k1) := by
      intro L hL hm
      induction L with
      | nil => cases hm
      | cons x xs ih =>
        have hx_not := (List.nodup_cons.mp hL).1
        have hxs_nod := (List.nodup_cons.mp hL).2
        change (if k1 == x then (p : Int) * (β k1 * β k1) else 0) + _ = _
        cases hm with
        | head =>
          have h0 : sumI xs (fun k2 => if k1 == k2 then (p : Int) * (β k1 * β k1) else 0) = 0 := by
            rw [sumI_congr xs _ (fun _ => 0) (fun y hy => by
              have hne : k1 ≠ y := fun h => hx_not (h ▸ hy)
              have hbf : (k1 == y) = false := by
                cases hb : (k1 == y) with | false => rfl | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
              simp [hbf]), sumI_zero]
          rw [h0]; simp
        | tail _ hm' =>
          have hne : k1 ≠ x := fun h => hx_not (h ▸ hm')
          have hbf : (k1 == x) = false := by
            cases hb : (k1 == x) with | false => rfl | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
          exact ih hxs_nod hm'
    exact haux K hnodK hk1
  have hsplit_all : sumI K (fun k1 => sumI K (fun k2 =>
        (if k1 == k2 then (p : Int) * (β k1 * β k1) else 0) + (-(β k1 * β k2)))) =
      sumI K (fun k1 => (p : Int) * (β k1 * β k1)) +
      sumI K (fun k1 => sumI K (fun k2 => -(β k1 * β k2))) := by
    rw [← sumI_add]
    apply sumI_congr; intro k1 hk1
    rw [sumI_add, hdiag_row k1 hk1]
  rw [hsplit_all, sumI_mul_left]
  have hsq : sumI K (fun k1 => sumI K (fun k2 => -(β k1 * β k2))) = -((sumI K β) * (sumI K β)) := by
    have h1 : sumI K (fun k1 => sumI K (fun k2 => -(β k1 * β k2))) =
        sumI K (fun k1 => (-β k1) * sumI K β) := by
      apply sumI_congr; intro k1 _
      rw [← sumI_mul_left]
      apply sumI_congr; intro k2 _; exact (Int.neg_mul (β k1) (β k2)).symm
    rw [h1, sumI_mul_right]
    have hneg : sumI K (fun k1 => -β k1) = -sumI K β := by
      have hc : sumI K (fun k1 => -β k1) = sumI K (fun k1 => (-1) * β k1) :=
        sumI_congr K _ _ (fun _ _ => by omega)
      rw [hc, sumI_mul_left]; omega
    rw [hneg, Int.neg_mul]
  rw [hsq]; omega

/-- **Exact Paley–Jacobsthal Variance (`paley_jacobsthal_variance_exact`)**:
    For ANY `Nodup` subset `K ⊆ {0, ..., p - 1}`:
      `∑_{m < p} (∑_{k ∈ K} χ(m + k))² = |K| * (p - |K|)`. -/
theorem paley_jacobsthal_variance_exact {p : Nat} (Q : QuadCharMod p)
    (K : List Nat) (hnodK : K.Nodup) (hKlt : ∀ k ∈ K, k < p) :
    sumI (List.range p) (fun m => (sumI K (fun k => Q.χ (m + k))) *
        (sumI K (fun k => Q.χ (m + k)))) =
      (K.length : Int) * ((p : Int) - (K.length : Int)) := by
  have h := quadChar_bilinear_dispersion_exact Q K (fun _ => 1) hnodK hKlt
  have h1 : sumI (List.range p) (fun m => (sumI K (fun k => (1 : Int) * Q.χ (m + k))) *
        (sumI K (fun k => (1 : Int) * Q.χ (m + k)))) =
      sumI (List.range p) (fun m => (sumI K (fun k => Q.χ (m + k))) *
        (sumI K (fun k => Q.χ (m + k)))) := by
    apply sumI_congr; intro m _
    have hc : sumI K (fun k => (1 : Int) * Q.χ (m + k)) = sumI K (fun k => Q.χ (m + k)) :=
      sumI_congr K _ _ (fun _ _ => Int.one_mul _)
    rw [hc]
  rw [h1] at h
  rw [h, sumI_const, sumI_const, Int.mul_one, Int.mul_one, Int.mul_sub, Int.mul_comm (p : Int)]

/-- **Form-II Chained Theorem: Type-II Bilinear Square-Root Cancellation (`typeII_quadChar_sqrt_saving`)**:
    Chains Card 43's Type-II Bilinear Cauchy–Schwarz with Stage 2's Paley–Jacobsthal `-1`
    off-diagonal cancellation:
      `(∑_{m < p} α m * ∑_{k ∈ K} β k * χ(m + k))² ≤ p * (∑_{m < p} (α m)²) * (∑_{k ∈ K} (β k)²)`.
    Achieves a full **square-root saving** (`|B| ≤ √p · ‖α‖₂ · ‖β‖₂`) in 100% pure `Int`! -/
theorem typeII_quadChar_sqrt_saving {p : Nat} (Q : QuadCharMod p)
    (K : List Nat) (α β : Nat → Int) (hnodK : K.Nodup) (hKlt : ∀ k ∈ K, k < p) :
    let B := sumI (List.range p) (fun m => α m * sumI K (fun k => β k * Q.χ (m + k)))
    B * B ≤ (p : Int) * sumI (List.range p) (fun m => α m * α m) * sumI K (fun k => β k * β k) := by
  dsimp only
  have hcs := cauchy_schwarz_sumI (List.range p) α (fun m => sumI K (fun k => β k * Q.χ (m + k)))
  rw [quadChar_bilinear_dispersion_exact Q K β hnodK hKlt] at hcs
  have hsq_nonneg : 0 ≤ (sumI K β) * (sumI K β) := by
    cases Int.le_total 0 (sumI K β) with
    | inl h => exact Int.mul_nonneg h h
    | inr h =>
      have hn : 0 ≤ -(sumI K β) := by omega
      rw [← Int.neg_mul_neg]; exact Int.mul_nonneg hn hn
  have hA2_nonneg : 0 ≤ sumI (List.range p) (fun m => α m * α m) := by
    have haux : ∀ L : List Nat, 0 ≤ sumI L (fun m => α m * α m) := by
      intro L; induction L with
      | nil => exact Int.le_refl 0
      | cons x xs ih =>
        have hx : 0 ≤ α x * α x := by
          cases Int.le_total 0 (α x) with
          | inl h => exact Int.mul_nonneg h h
          | inr h => rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)
        change 0 ≤ α x * α x + sumI xs (fun m => α m * α m); omega
    exact haux (List.range p)
  have hle : (p : Int) * sumI K (fun k => β k * β k) - (sumI K β) * (sumI K β) ≤
      (p : Int) * sumI K (fun k => β k * β k) := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hle hA2_nonneg
  have hassoc : sumI (List.range p) (fun m => α m * α m) * ((p : Int) * sumI K (fun k => β k * β k)) =
      (p : Int) * sumI (List.range p) (fun m => α m * α m) * sumI K (fun k => β k * β k) := by ac_rfl
  omega

/-! ## Section 5: Stage 4 — Zero-Axiom Kernel Verification -/

def powMod (base exp m : Nat) : Nat :=
  match exp with
  | 0 => 1 % m
  | e + 1 => (base * powMod base e m) % m

def legendreSym (p a : Nat) : Int :=
  if a % p == 0 then 0
  else if powMod a ((p - 1) / 2) p == 1 then 1
  else -1

/-- **Zero-Axiom Kernel Witness (`char_sum_dispersion_demo`)**:
    1. Exact complete Legendre sum `= 0` at `p = 7, 11, 13`;
    2. Exact Paley–Jacobsthal shifted correlation `∑_{x < p} χ(x)χ(x+h) = -1` for ALL `1 ≤ h < p`
       at `p = 7, 11, 13`;
    3. Exact Paley variance `∑_{m < 11} (∑_{k < 5} χ(m + k))² = 5 * (11 - 5) = 30`;
    4. Exact Type-II bilinear square-root saving `B² ≤ 11 * ‖α‖₂² * ‖β‖₂²` at `p = 11`. -/
theorem char_sum_dispersion_demo :
    let okP := [7, 11, 13].all (fun p =>
      (sumI (List.range p) (legendreSym p) == 0) &&
      ((List.range (p - 1)).map (fun i => i + 1)).all (fun h =>
        sumI (List.range p) (fun x => legendreSym p x * legendreSym p (x + h)) == -1))
    let K5 := [0, 1, 2, 3, 4]
    let var11 := sumI (List.range 11) (fun m =>
      let s := sumI K5 (fun k => legendreSym 11 (m + k))
      s * s)
    let α : Nat → Int := fun m => if m % 2 == 0 then 1 else -1
    let β : Nat → Int := fun k => (k : Int) + 1
    let B11 := sumI (List.range 11) (fun m => α m * sumI K5 (fun k => β k * legendreSym 11 (m + k)))
    let A2 := sumI (List.range 11) (fun m => α m * α m)
    let B2 := sumI K5 (fun k => β k * β k)
    (okP && var11 == 30 && decide (B11 * B11 ≤ 11 * A2 * B2)) = true := by
  decide

/-! ## Section 6: §6.7 Axiom Audit -/

#print axioms quadChar_complete_sum_zero
#print axioms quadChar_shifted_corr_zero
#print axioms quadChar_shifted_corr_nonzero
#print axioms quadChar_bilinear_dispersion_exact
#print axioms paley_jacobsthal_variance_exact
#print axioms typeII_quadChar_sqrt_saving
#print axioms char_sum_dispersion_demo

end CharacterSumDispersionAndSqrtCancellation
