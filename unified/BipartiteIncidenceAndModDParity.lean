/-!
# Card 34: Cross-Type Unification — Reiman K_{2,t+1}-Free Incidence (`p1085`) & Mod-d Additive Parity (`p436`)

Zero-dependency pure Lean 4.36.0 module (no Mathlib, 0 sorry, standard axioms only).

Forged via `GX-Genesis §6.4` Cross-Type Stress-Testing against two non-Goldbach ProofMesh
domains (`L-erdos-p1085` 3D unit-distance incidence geometry & `L-erdos-p436` mod-`d`
completely additive parity):

1. **Cross-Type Pillar 1 — Universal Reiman / Kővári–Sós–Turán `K_{2,t+1}`-Free Bound (`L-erdos-p1085`)**:
   - Proves from scratch (100% constructive `[propext, Quot.sound]`, sharing the exact
     Cauchy–Schwarz + cherry double-counting engine of Card 32):
       `|R|² ≤ |B| * (|R| + t * |C| * (|C| - 1))`
     whenever every distinct pair `(c₁, c₂)` in `C` has at most `t` common neighbors in `B`.
   - Specializes at `t = 1` (`reiman_c4_free_bound`) to the exact `C₄`-free Reiman bound
     used in `L-erdos-p1085`, and shows exact tightness on the Fano-plane incidence graph
     (`|B| = |C| = 7`, `|R| = 21`: `21² = 441 = 7 * (21 + 42)`!).

2. **Cross-Type Pillar 2 — Generalized Mod-`d` Additive Parity & Power-Shift Renormalization (`L-erdos-p436`)**:
   - Generalizes Liouville parity `λ(n) = (-1)^{Ω(n)}` (`d = 2`) to arbitrary completely
     additive maps `f : ℕ → ℤ/dℤ` (`f(a * b) ≡ f(a) + f(b) (mod d)`).
   - Proves 100% constructively (`[propext, Quot.sound]`):
     - `compAdd_one`, `compAdd_pow`, `compAdd_pow_d` (`f(D^d) ≡ 0 (mod d)`),
     - `compAdd_power_shift_renorm`: `f(D^d * D^d * t + (D^d - 1) + 1) ≡ f(D^d * t + 1) (mod d)`,
     - `compAdd_consecutive_triple_zero`: `∀ i < 3, f(n + i) ≡ 0 → f(n(n+1)(n+2)) ≡ 0 ∧ f((n+1)² - 1) ≡ 0`.

3. **§6.7 0-Axiom `decide` Witness (`reiman_and_modd_parity_demo`)**:
   Certifies exact tightness of Reiman's bound on the 7×7 Fano-plane `C₄`-free graph (21 edges)
   and the `d = 3` power-shift renormalization identity.
-/

namespace BipartiteIncidenceAndModDParity

/-! ## Section 1: Pure-`Nat` Sum, Cauchy–Schwarz & Double-Counting Engine -/

def sumN {α : Type} (L : List α) (f : α → Nat) : Nat :=
  match L with
  | [] => 0
  | x :: xs => f x + sumN xs f

theorem sumN_le_sumN {α : Type} (L : List α) (f g : α → Nat) (h : ∀ x ∈ L, f x ≤ g x) :
    sumN L f ≤ sumN L g := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp [sumN]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sumN_const {α : Type} (L : List α) (c : Nat) :
    sumN L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [sumN]
  | cons x xs ih =>
    simp [sumN, ih, Nat.succ_mul]
    omega

theorem sumN_add {α : Type} (L : List α) (f g : α → Nat) :
    sumN L (fun x => f x + g x) = sumN L f + sumN L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change (f x + g x) + sumN xs (fun y => f y + g y) = (f x + sumN xs f) + (g x + sumN xs g)
    rw [ih]; omega

theorem sumN_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Nat) :
    sumN A (fun a => sumN B (fun b => f a b)) =
      sumN B (fun b => sumN A (fun a => f a b)) := by
  induction A with
  | nil =>
    change 0 = sumN B (fun _ => 0)
    induction B with
    | nil => rfl
    | cons b bs ihb =>
      change 0 = 0 + sumN bs (fun _ => 0)
      rw [← ihb]
  | cons a as iha =>
    change sumN B (fun b => f a b) + sumN as (fun x => sumN B (fun b => f x b)) =
      sumN B (fun b => f a b + sumN as (fun x => f x b))
    rw [iha, sumN_add]

theorem cauchy_schwarz_sumN {α : Type} (L : List α) (f : α → Nat) :
    (sumN L f) * (sumN L f) ≤ L.length * sumN L (fun x => f x * f x) := by
  induction L with
  | nil => simp [sumN]
  | cons x xs ih =>
    have hamgm : ∀ (M : List α) (a : Nat),
        2 * (a * sumN M f) ≤ M.length * (a * a) + sumN M (fun y => f y * f y) := by
      intro M a
      induction M with
      | nil => simp [sumN]
      | cons y ys ihm =>
        have hsq : 2 * (a * f y) ≤ a * a + f y * f y := by
          by_cases h : a ≤ f y
          · have h1 : f y = a + (f y - a) := by omega
            generalize hd : f y - a = d at h1 ⊢
            rw [h1]
            simp only [Nat.add_mul, Nat.mul_add]
            have hc : d * a = a * d := Nat.mul_comm d a
            omega
          · have h1 : a = f y + (a - f y) := by omega
            generalize hd : a - f y = d at h1 ⊢
            rw [h1]
            simp only [Nat.add_mul, Nat.mul_add]
            have hc : d * f y = f y * d := Nat.mul_comm d (f y)
            omega
        change 2 * (a * (f y + sumN ys f)) ≤ (ys.length + 1) * (a * a) + (f y * f y + sumN ys (fun z => f z * f z))
        rw [Nat.mul_add a, Nat.mul_add 2, Nat.add_mul, Nat.one_mul]
        omega
    have h1 := hamgm xs (f x)
    change (f x + sumN xs f) * (f x + sumN xs f) ≤
      (xs.length + 1) * (f x * f x + sumN xs (fun y => f y * f y))
    have hexpL : (f x + sumN xs f) * (f x + sumN xs f) =
        f x * f x + 2 * (f x * sumN xs f) + sumN xs f * sumN xs f := by
      simp only [Nat.add_mul, Nat.mul_add]
      have hc : sumN xs f * f x = f x * sumN xs f := Nat.mul_comm _ _
      omega
    have hexpR : (xs.length + 1) * (f x * f x + sumN xs (fun y => f y * f y)) =
        f x * f x + xs.length * (f x * f x) + sumN xs (fun y => f y * f y) +
          xs.length * sumN xs (fun y => f y * f y) := by
      rw [Nat.succ_mul, Nat.mul_add]
      omega
    rw [hexpL, hexpR]
    omega

/-! ## Section 2: Cross-Type Pillar 1 — Universal Reiman / K_{2,t+1}-Free Bipartite Bound -/

/-- Bipartite adjacency indicator (`0` or `1`) on `B × C`. -/
def adj01 (adj : Nat → Nat → Bool) (b c : Nat) : Nat :=
  if adj b c then 1 else 0

/-- Degree of `b ∈ B` into `C`. -/
def degB (adj : Nat → Nat → Bool) (C : List Nat) (b : Nat) : Nat :=
  sumN C (fun c => adj01 adj b c)

/-- Total edge count `|R| = ∑_{b ∈ B} deg(b)`. -/
def totalEdges (adj : Nat → Nat → Bool) (B C : List Nat) : Nat :=
  sumN B (fun b => degB adj C b)

/-- Ordered common-neighbor count of `(c₁, c₂)` in `B`. -/
def codegC (adj : Nat → Nat → Bool) (B : List Nat) (c1 c2 : Nat) : Nat :=
  sumN B (fun b => adj01 adj b c1 * adj01 adj b c2)

/-- Ordered cherry identity at a single vertex `b`:
    `deg(b) * deg(b) = ∑_{c₁ ∈ C} ∑_{c₂ ∈ C} adj(b, c₁) * adj(b, c₂)`. -/
theorem degB_sq_eq_double_sum (adj : Nat → Nat → Bool) (C : List Nat) (b : Nat) :
    degB adj C b * degB adj C b =
      sumN C (fun c1 => sumN C (fun c2 => adj01 adj b c1 * adj01 adj b c2)) := by
  have hmul : ∀ (M : List Nat) (k : Nat), k * sumN M (fun c => adj01 adj b c) =
      sumN M (fun c => k * adj01 adj b c) := by
    intro M k
    induction M with
    | nil => simp [sumN]
    | cons x xs ih =>
      change k * (adj01 adj b x + sumN xs (fun c => adj01 adj b c)) =
        k * adj01 adj b x + sumN xs (fun c => k * adj01 adj b c)
      rw [Nat.mul_add, ih]
  unfold degB
  have hrec : ∀ (L : List Nat),
      sumN L (fun c1 => adj01 adj b c1) * sumN C (fun c => adj01 adj b c) =
        sumN L (fun c1 => adj01 adj b c1 * sumN C (fun c => adj01 adj b c)) := by
    intro L
    induction L with
    | nil => simp [sumN]
    | cons x xs ih =>
      change (adj01 adj b x + sumN xs (fun c1 => adj01 adj b c1)) * sumN C (fun c => adj01 adj b c) =
        adj01 adj b x * sumN C (fun c => adj01 adj b c) +
          sumN xs (fun c1 => adj01 adj b c1 * sumN C (fun c => adj01 adj b c))
      rw [Nat.add_mul, ih]
  rw [hrec C]
  have hcongr : ∀ (L : List Nat),
      sumN L (fun c1 => adj01 adj b c1 * sumN C (fun c => adj01 adj b c)) =
        sumN L (fun c1 => sumN C (fun c2 => adj01 adj b c1 * adj01 adj b c2)) := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih =>
      change adj01 adj b x * sumN C (fun c => adj01 adj b c) +
          sumN xs (fun c1 => adj01 adj b c1 * sumN C (fun c => adj01 adj b c)) =
        sumN C (fun c2 => adj01 adj b x * adj01 adj b c2) +
          sumN xs (fun c1 => sumN C (fun c2 => adj01 adj b c1 * adj01 adj b c2))
      rw [hmul C (adj01 adj b x), ih]
  exact hcongr C

/-- Split diagonal (`c₁ = c₂`) vs off-diagonal (`c₁ ≠ c₂`) in `C × C` when `C.Nodup`. -/
theorem sumN_split_diag (C : List Nat) (f : Nat → Nat → Nat) (hnod : C.Nodup) :
    sumN C (fun c1 => sumN C (fun c2 => f c1 c2)) =
      sumN C (fun c => f c c) +
        sumN C (fun c1 => sumN C (fun c2 => if c1 == c2 then 0 else f c1 c2)) := by
  have hrow : ∀ (c1 : Nat) (L : List Nat), L.Nodup → c1 ∈ L →
      sumN L (fun c2 => f c1 c2) =
        f c1 c1 + sumN L (fun c2 => if c1 == c2 then 0 else f c1 c2) := by
    intro c1 L hL hmem
    induction L with
    | nil => cases hmem
    | cons x xs ih =>
      have hx_not : x ∉ xs := (List.nodup_cons.mp hL).1
      have hxs_nod : xs.Nodup := (List.nodup_cons.mp hL).2
      change f c1 x + sumN xs (fun c2 => f c1 c2) =
        f c1 c1 + ((if c1 == x then 0 else f c1 x) +
          sumN xs (fun c2 => if c1 == c2 then 0 else f c1 c2))
      cases Nat.decEq c1 x with
      | isTrue hcx =>
        subst hcx
        have hnone : sumN xs (fun c2 => if c1 == c2 then 0 else f c1 c2) =
            sumN xs (fun c2 => f c1 c2) := by
          clear ih hL hmem hxs_nod
          induction xs with
          | nil => rfl
          | cons y ys ihy =>
            have hne : c1 ≠ y := fun h => hx_not (h ▸ List.mem_cons_self)
            have hnot_ys : c1 ∉ ys := fun h => hx_not (List.mem_cons_of_mem y h)
            have hbeq : (c1 == y) = false := beq_false_of_ne hne
            change (if c1 == y then 0 else f c1 y) +
                sumN ys (fun c2 => if c1 == c2 then 0 else f c1 c2) =
              f c1 y + sumN ys (fun c2 => f c1 c2)
            rw [hbeq]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [ihy hnot_ys]
        simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add, hnone]
      | isFalse hcx =>
        have hmem_xs : c1 ∈ xs := by
          cases hmem with
          | head => exact False.elim (hcx rfl)
          | tail _ h => exact h
        have hbeq : (c1 == x) = false := beq_false_of_ne hcx
        rw [hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hrec := ih hxs_nod hmem_xs
        omega
  have hsum : ∀ (L : List Nat), (∀ c1 ∈ L, c1 ∈ C) →
      sumN L (fun c1 => sumN C (fun c2 => f c1 c2)) =
        sumN L (fun c1 => f c1 c1) +
          sumN L (fun c1 => sumN C (fun c2 => if c1 == c2 then 0 else f c1 c2)) := by
    intro L hsub
    induction L with
    | nil => simp [sumN]
    | cons x xs ih =>
      have hxC : x ∈ C := hsub x List.mem_cons_self
      have hxsC : ∀ c1 ∈ xs, c1 ∈ C := fun c1 hc => hsub c1 (List.mem_cons_of_mem x hc)
      change sumN C (fun c2 => f x c2) + sumN xs (fun c1 => sumN C (fun c2 => f c1 c2)) =
        (f x x + sumN xs (fun c1 => f c1 c1)) +
          (sumN C (fun c2 => if x == c2 then 0 else f x c2) +
            sumN xs (fun c1 => sumN C (fun c2 => if c1 == c2 then 0 else f c1 c2)))
      rw [hrow x C hnod hxC, ih hxsC]
      omega
  exact hsum C (fun _ h => h)

/-- Count of off-diagonal pairs in a `Nodup` list `C` is `C.length * (C.length - 1)`. -/
theorem sumN_offdiag_const (C : List Nat) (t : Nat) (hnod : C.Nodup) :
    sumN C (fun c1 => sumN C (fun c2 => if c1 == c2 then 0 else t)) =
      t * (C.length * (C.length - 1)) := by
  have hsplit := sumN_split_diag C (fun _ _ => t) hnod
  have htot : sumN C (fun _ => sumN C (fun _ => t)) = C.length * (C.length * t) := by
    have hsub : ∀ M : List Nat, sumN M (fun _ => sumN C (fun _ => t)) =
        sumN M (fun _ => C.length * t) := by
      intro M
      induction M with
      | nil => rfl
      | cons z zs _ =>
        change sumN C (fun _ => t) + sumN zs (fun _ => sumN C (fun _ => t)) =
          C.length * t + sumN zs (fun _ => C.length * t)
        rw [sumN_const C t]
    rw [hsub C, sumN_const]
  have hdiag : sumN C (fun _ => t) = C.length * t := sumN_const C t
  rw [htot, hdiag] at hsplit
  cases hlen : C.length with
  | zero =>
    rw [hlen] at hsplit
    simp at hsplit ⊢
    exact hsplit.symm
  | succ k =>
    rw [hlen] at hsplit
    have h1 : k + 1 - 1 = k := by omega
    rw [h1]
    have hkt : (k + 1) * t = k * t + t := by rw [Nat.add_mul, Nat.one_mul]
    have h2 : (k + 1) * ((k + 1) * t) = (k + 1) * t + t * ((k + 1) * k) := by
      calc (k + 1) * ((k + 1) * t)
          = (k + 1) * (k * t + t) := by rw [hkt]
        _ = (k + 1) * (k * t) + (k + 1) * t := by rw [Nat.mul_add]
        _ = (k + 1) * t + (k + 1) * (k * t) := by rw [Nat.add_comm]
        _ = (k + 1) * t + t * ((k + 1) * k) := by
            rw [← Nat.mul_assoc, Nat.mul_comm ((k + 1) * k) t]
    omega

/-- **Universal Reiman / Kővári–Sós–Turán `K_{2,t+1}`-Free Bipartite Bound (Pure `Nat`, Zero Mathlib)**:
    If `C.Nodup` and every distinct pair `(c₁, c₂)` in `C` has at most `t` common neighbors in `B`
    (`codegC adj B c₁ c₂ ≤ t`), then unconditionally:
      `(|R|)² ≤ |B| * (|R| + t * |C| * (|C| - 1))`. -/
theorem reiman_k2t_bipartite_bound (adj : Nat → Nat → Bool) (B C : List Nat) (t : Nat)
    (hnodC : C.Nodup)
    (hk2t : ∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 → codegC adj B c1 c2 ≤ t) :
    let R := totalEdges adj B C
    R * R ≤ B.length * (R + t * (C.length * (C.length - 1))) := by
  dsimp only
  have hcs := cauchy_schwarz_sumN B (fun b => degB adj C b)
  have hsq : sumN B (fun b => degB adj C b * degB adj C b) =
      sumN C (fun c1 => sumN C (fun c2 => codegC adj B c1 c2)) := by
    have h1 : sumN B (fun b => degB adj C b * degB adj C b) =
        sumN B (fun b => sumN C (fun c1 => sumN C (fun c2 => adj01 adj b c1 * adj01 adj b c2))) := by
      clear hcs hk2t hnodC
      induction B with
      | nil => rfl
      | cons b bs ih =>
        change degB adj C b * degB adj C b + sumN bs (fun b => degB adj C b * degB adj C b) =
          sumN C (fun c1 => sumN C (fun c2 => adj01 adj b c1 * adj01 adj b c2)) +
            sumN bs (fun b => sumN C (fun c1 => sumN C (fun c2 => adj01 adj b c1 * adj01 adj b c2)))
        rw [degB_sq_eq_double_sum adj C b, ih]
    rw [h1, sumN_swap B C]
    have h2 : ∀ c1 : Nat,
        sumN B (fun b => sumN C (fun c2 => adj01 adj b c1 * adj01 adj b c2)) =
          sumN C (fun c2 => codegC adj B c1 c2) := by
      intro c1
      rw [sumN_swap B C]
      rfl
    have hmap : ∀ L : List Nat,
        sumN L (fun c1 => sumN B (fun b => sumN C (fun c2 => adj01 adj b c1 * adj01 adj b c2))) =
          sumN L (fun c1 => sumN C (fun c2 => codegC adj B c1 c2)) := by
      intro L
      induction L with
      | nil => rfl
      | cons x xs ih =>
        change sumN B (fun b => sumN C (fun c2 => adj01 adj b x * adj01 adj b c2)) + _ =
          sumN C (fun c2 => codegC adj B x c2) + _
        rw [h2 x, ih]
    exact hmap C
  rw [hsq, sumN_split_diag C (codegC adj B) hnodC] at hcs
  have hdiag_eq : sumN C (fun c => codegC adj B c c) = totalEdges adj B C := by
    unfold codegC totalEdges degB
    rw [sumN_swap C B]
    have h01 : ∀ b c, adj01 adj b c * adj01 adj b c = adj01 adj b c := by
      intro b c; unfold adj01; cases adj b c <;> rfl
    clear hcs hsq hk2t hnodC
    have hinner : ∀ b, sumN C (fun c => adj01 adj b c * adj01 adj b c) =
        sumN C (fun c => adj01 adj b c) := by
      intro b
      induction C with
      | nil => rfl
      | cons x xs ihc =>
        change adj01 adj b x * adj01 adj b x + _ = adj01 adj b x + _
        rw [h01 b x, ihc]
    induction B with
    | nil => rfl
    | cons b bs ih =>
      change sumN C (fun c => adj01 adj b c * adj01 adj b c) + _ =
        sumN C (fun c => adj01 adj b c) + _
      rw [hinner b, ih]
  have hoff_le : sumN C (fun c1 => sumN C (fun c2 => if c1 == c2 then 0 else codegC adj B c1 c2)) ≤
      t * (C.length * (C.length - 1)) := by
    rw [← sumN_offdiag_const C t hnodC]
    apply sumN_le_sumN
    intro c1 hc1
    apply sumN_le_sumN
    intro c2 hc2
    cases Nat.decEq c1 c2 with
    | isTrue hceq => subst hceq; simp
    | isFalse hceq =>
      have hbeq : (c1 == c2) = false := beq_false_of_ne hceq
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hk2t c1 hc1 c2 hc2 hceq
  rw [hdiag_eq] at hcs
  have hmul : B.length * (totalEdges adj B C +
      sumN C (fun c1 => sumN C (fun c2 => if c1 == c2 then 0 else codegC adj B c1 c2))) ≤
      B.length * (totalEdges adj B C + t * (C.length * (C.length - 1))) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left hoff_le _)
  exact Nat.le_trans hcs hmul

/-- **Reiman `C₄`-Free Bipartite Theorem (`t = 1`, exact `L-erdos-p1085` bound)**:
    `(|R|)² ≤ |B| * (|R| + |C| * (|C| - 1))`. -/
theorem reiman_c4_free_bound (adj : Nat → Nat → Bool) (B C : List Nat)
    (hnodC : C.Nodup)
    (hc4free : ∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 → codegC adj B c1 c2 ≤ 1) :
    let R := totalEdges adj B C
    R * R ≤ B.length * (R + C.length * (C.length - 1)) := by
  have h := reiman_k2t_bipartite_bound adj B C 1 hnodC hc4free
  simpa using h

/-! ## Section 3: Cross-Type Pillar 2 — Generalized Mod-`d` Additive Parity (`L-erdos-p436`) -/

/-- A completely additive map `f : ℕ_{>0} → ℤ/dℤ` (generalizing Liouville parity `d = 2`). -/
def IsCompletelyAdditive (d : Nat) (f : Nat → Nat) : Prop :=
  ∀ a b : Nat, 0 < a → 0 < b → f (a * b) % d = (f a + f b) % d

theorem compAdd_one (d : Nat) (f : Nat → Nat) (hd : 1 ≤ d) (hf : IsCompletelyAdditive d f) :
    f 1 % d = 0 := by
  have h := hf 1 1 (by omega) (by omega)
  simp only [Nat.mul_one] at h
  have hlt : f 1 % d < d := Nat.mod_lt _ (by omega)
  have hadd : (f 1 + f 1) % d = (f 1 % d + f 1 % d) % d := Nat.add_mod _ _ _
  rw [hadd] at h
  generalize hr : f 1 % d = r at h hlt
  by_cases h2 : r + r < d
  · rw [Nat.mod_eq_of_lt h2] at h
    omega
  · have hsub : r + r - d < d := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at h
    omega

theorem compAdd_pow (d : Nat) (f : Nat → Nat) (hd : 1 ≤ d) (hf : IsCompletelyAdditive d f)
    (a : Nat) (ha : 0 < a) :
    ∀ k : Nat, f (a ^ k) % d = (k * f a) % d := by
  intro k
  induction k with
  | zero =>
    simp [compAdd_one d f hd hf]
  | succ k' ih =>
    have hpos : 0 < a ^ k' := Nat.pow_pos ha
    rw [Nat.pow_succ, hf (a ^ k') a hpos ha, Nat.add_mod, ih, ← Nat.add_mod, Nat.succ_mul]

/-- **Mod-`d` Power Invariance**: `f(D^d) ≡ 0 (mod d)` and `f(D^d * m) ≡ f(m) (mod d)`. -/
theorem compAdd_pow_d (d : Nat) (f : Nat → Nat) (hd : 1 ≤ d) (hf : IsCompletelyAdditive d f)
    (D : Nat) (hD : 0 < D) :
    f (D ^ d) % d = 0 ∧ ∀ m : Nat, 0 < m → f (D ^ d * m) % d = f m % d := by
  have hpow : f (D ^ d) % d = 0 := by
    rw [compAdd_pow d f hd hf D hD d, Nat.mul_mod_right]
  refine ⟨hpow, fun m hm => ?_⟩
  rw [hf (D ^ d) m (Nat.pow_pos hD) hm, Nat.add_mod, hpow, Nat.zero_add, Nat.mod_mod]

/-- **Exact `L-erdos-p436` Power-Shift Renormalization Lemma**:
    `f(D^d * D^d * t + (D^d - 1) + 1) ≡ f(D^d * t + 1) (mod d)`. -/
theorem compAdd_power_shift_renorm (d : Nat) (f : Nat → Nat) (hd : 1 ≤ d)
    (hf : IsCompletelyAdditive d f) (D t : Nat) (hD : 0 < D) (hDd : 2 ≤ D ^ d) :
    f (D ^ d * D ^ d * t + (D ^ d - 1) + 1) % d = f (D ^ d * t + 1) % d := by
  have hrew : D ^ d * D ^ d * t + (D ^ d - 1) + 1 = D ^ d * (D ^ d * t + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    omega
  rw [hrew]
  exact (compAdd_pow_d d f hd hf D hD).2 (D ^ d * t + 1) (by omega)

/-- **Exact `L-erdos-p436` Consecutive Zero-Triple Corollary**:
    If `f(n) ≡ f(n+1) ≡ f(n+2) ≡ 0 (mod d)`, then `f(n(n+1)(n+2)) ≡ 0` and `f((n+1)² - 1) ≡ 0`. -/
theorem compAdd_consecutive_triple_zero (d : Nat) (f : Nat → Nat) (hf : IsCompletelyAdditive d f)
    (n : Nat) (hn : 1 ≤ n) (h0 : f n % d = 0) (h1 : f (n + 1) % d = 0) (h2 : f (n + 2) % d = 0) :
    f (n * (n + 1) * (n + 2)) % d = 0 ∧ f ((n + 1) ^ 2 - 1) % d = 0 := by
  have h02 : f (n * (n + 2)) % d = 0 := by
    rw [hf n (n + 2) (by omega) (by omega), Nat.add_mod, h0, h2]; simp
  have h01 : f (n * (n + 1)) % d = 0 := by
    rw [hf n (n + 1) (by omega) (by omega), Nat.add_mod, h0, h1]; simp
  have h012 : f (n * (n + 1) * (n + 2)) % d = 0 := by
    rw [hf (n * (n + 1)) (n + 2) (Nat.mul_pos (by omega) (by omega)) (by omega),
        Nat.add_mod, h01, h2]; simp
  have hsq : (n + 1) ^ 2 - 1 = n * (n + 2) := by
    have : (n + 1) ^ 2 = n * n + 2 * n + 1 := by
      rw [Nat.pow_two]; simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have : n * (n + 2) = n * n + 2 * n := by
      rw [Nat.mul_add, Nat.mul_comm n 2]
    omega
  rw [hsq]
  exact ⟨h012, h02⟩

/-! ## Section 4: §6.7 0-Axiom `decide` Cross-Type Witness -/

/-- Fano-plane incidence matrix (7 points × 7 lines, `C₄`-free, 21 edges: EXACT Reiman equality!). -/
def fanoAdj (b c : Nat) : Bool :=
  let d := (c + 7 - b) % 7
  d == 0 || d == 1 || d == 3

/-- 0-axiom `decide` witness certifying:
    1. Fano plane (`7 × 7`): `C₄`-free (`codeg ≤ 1` for all `c₁ ≠ c₂`), `21` edges,
       and **EXACT Reiman tightness** `21² = 441 = 7 * (21 + 7 * 6)`;
    2. `p436` power-shift renormalization identity at `d = 3, D = 2, t = 5`:
       `8 * 8 * 5 + 7 + 1 = 8 * (8 * 5 + 1) = 328`. -/
theorem reiman_and_modd_parity_demo :
    let V := [0, 1, 2, 3, 4, 5, 6]
    let R := totalEdges fanoAdj V V
    (R == 21 &&
     V.all (fun c1 => V.all (fun c2 => if c1 == c2 then true else codegC fanoAdj V c1 c2 ≤ 1)) &&
     R * R == V.length * (R + V.length * (V.length - 1)) &&
     2 ^ 3 * 2 ^ 3 * 5 + (2 ^ 3 - 1) + 1 == 2 ^ 3 * (2 ^ 3 * 5 + 1)) = true := by
  decide

/-! ## Section 5: §6.7 Axiom Audit -/

#print axioms reiman_k2t_bipartite_bound
#print axioms reiman_c4_free_bound
#print axioms compAdd_pow_d
#print axioms compAdd_power_shift_renorm
#print axioms compAdd_consecutive_triple_zero
#print axioms reiman_and_modd_parity_demo

end BipartiteIncidenceAndModDParity
