/-!
# Card 39: Quantum CSS Stabilizer Codes & `𝔽₂ʳ` Syndrome Hyperplane Mother Theorem

Cross-disciplinary forging from **Quantum Error Correction (Calderbank–Shor–Steane CSS
stabilizer codes & symplectic Pauli commutativity)**, unifying Card 38 (`(ℤ/24ℤ)ˣ ≅ 𝔽₂³`
four-subgroup confinement) and Card 25/32 (chiral parity hyperplanes) into a SINGLE
dimension-independent `𝔽₂ʳ` linear-algebra / coding-theory Mother Theorem in 100% standalone
pure Lean 4.36.0 (zero Mathlib):

1. **Stage 1 — Pure-`Nat` Bitmask `𝔽₂` Inner Product & Bilinearity**:
   - Defines `f2Dot (a b : Nat) : Bool` (bit-parity of `a &&& b`) via structural recursion on `a`.
   - Proves exact bilinearity `f2Dot_xor_left`, `f2Dot_xor_right`, symmetry `f2Dot_comm`, and
     basis-bit extraction `f2Dot_two_pow` (`f2Dot (2^r) v = v.testBit r`).
2. **Stage 2 — Form-I Mother Theorem (`f2_syndrome_avoidance_hyperplane_mother`)**:
   For ANY dimension `r : Nat`, ANY generator list `G` in `𝔽₂ʳ` (`∀ g ∈ G, g < 2^r`), and ANY
   nonzero target syndrome `t < 2^r`:
     `¬ InF2Span G t  ↔  ∃ h < 2^r, f2Dot h t = true ∧ ∀ g ∈ G, f2Dot h g = false`.
   Proved by direct constructive Gaussian elimination on the bit dimension `r`!
   - **Direct Corollary (`cor_mod24_four_subgroup_from_f2_mother`)**: instantiating `r = 3`
     via the exact isomorphism `mod24ToF2 : (ℤ/24ℤ)ˣ ≃ (𝔽₂³, ^^^)` immediately derives Card 38's
     four-subgroup confinement (`{1,5,7,11}`, `{1,5,13,17}`, `{1,7,13,19}`, `{1,11,17,19}` =
     hyperplanes orthogonal to `h ∈ {4, 2, 1, 7}`) in a few lines!
3. **Stage 3 — Quantum CSS Stabilizer Commutativity & Error Detection**:
   - Symplectic Pauli inner product `pauliSymp (x1 z1 x2 z2) = xor (f2Dot x1 z2) (f2Dot z1 x2)`.
   - `css_stabilizer_commute`: orthogonal CSS checks (`f2Dot hx hz = false`) make all X/Z
     stabilizers pairwise commute.
   - `css_detects_error_below_distance`: any nonzero X-error `e` of Hamming weight `< d` triggers
     a nonzero Z-syndrome whenever every nonzero codeword in `ker(H_Z)` has weight `≥ d`.
   - `css_logical_operator_evades_checks`: characterizes logical operators (the exact coding-theory
     dual of Parity-Barrier adversaries `e ∈ ker O`).
4. **Stage 4 — Zero-Axiom Kernel Verification (`css_syndrome_hyperplane_demo`)**:
   - Verifies the exact group isomorphism `(ℤ/24ℤ)ˣ ≃ (𝔽₂³, ^^^)` on all 64 pairs;
   - Verifies the bijection between `{h < 8 | f2Dot h 7 = true} = [1, 2, 4, 7]` and Card 38's 4 subgroups;
   - Verifies the **Steane `[[7, 1, 3]]` Quantum CSS Code** (`H = [85, 51, 15]`): all 9 stabilizer
     pairs commute, all weight-1 and weight-2 errors trigger a nonzero syndrome (`d = 3`), and
     the logical operator `L = 127` commutes with all checks while anti-commuting with itself.
-/

namespace QuantumCSSSyndromeHyperplane

/-! ## Section 1: Stage 1 — Pure-`Nat` Bitmask `𝔽₂` Inner Product & Bilinearity -/

/-- Fuel-driven bitwise `𝔽₂` inner product (100% structural recursion for 0-axiom `decide`). -/
def f2DotAux (fuel a b : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if a == 0 then false
    else xor ((a % 2 == 1) && (b % 2 == 1)) (f2DotAux fuel' (a / 2) (b / 2))

/-- Bitwise `𝔽₂` inner product `⟨a, b⟩₂` (parity of `popcount(a &&& b)`). -/
def f2Dot (a b : Nat) : Bool := f2DotAux a a b

/-- Fuel-driven Hamming weight (popcount). -/
def popcountAux (fuel a : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel' + 1 =>
    if a == 0 then 0
    else (a % 2) + popcountAux fuel' (a / 2)

/-- Hamming weight (popcount) of a `Nat` bitmask. -/
def popcount (a : Nat) : Nat := popcountAux a a

private theorem f2DotAux_zero_left (fuel b : Nat) : f2DotAux fuel 0 b = false := by
  cases fuel <;> rfl

private theorem f2DotAux_indep : ∀ (f1 f2 a b : Nat), a ≤ f1 → a ≤ f2 →
    f2DotAux f1 a b = f2DotAux f2 a b := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 a b h1 _
    have ha0 : a = 0 := by omega
    subst ha0; rw [f2DotAux_zero_left, f2DotAux_zero_left]
  | succ f1' ih =>
    intro f2 a b h1 h2
    cases f2 with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; rw [f2DotAux_zero_left, f2DotAux_zero_left]
    | succ f2' =>
      cases a with
      | zero => rw [f2DotAux_zero_left, f2DotAux_zero_left]
      | succ a' =>
        simp only [f2DotAux, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
        rw [ih f2' ((a' + 1) / 2) (b / 2) (by omega) (by omega)]

theorem f2Dot_zero_left (b : Nat) : f2Dot 0 b = false := rfl

theorem f2Dot_zero_right : ∀ a : Nat, f2Dot a 0 = false := by
  have haux : ∀ fuel a : Nat, f2DotAux fuel a 0 = false := by
    intro fuel
    induction fuel with
    | zero => intro _; rfl
    | succ f ih =>
      intro a
      cases a with
      | zero => rfl
      | succ a' =>
        simp only [f2DotAux, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.zero_mod,
          Nat.zero_div, ih ((a' + 1) / 2)]
        have h01 : ((0 : Nat) == 1) = false := rfl
        rw [h01, Bool.and_false]; rfl
  intro a; exact haux a a

private theorem xor_mod2_eq (x y : Nat) : (x ^^^ y) % 2 = (x % 2 + y % 2) % 2 := by
  have h1 : (x ^^^ y).testBit 0 = xor (x.testBit 0) (y.testBit 0) := Nat.testBit_xor x y 0
  simp only [Nat.testBit_zero] at h1
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  have hxy : (x ^^^ y) % 2 = 0 ∨ (x ^^^ y) % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hxy with hxy | hxy <;>
    simp [hx, hy, hxy] at h1 ⊢

private theorem xor_div2_eq (x y : Nat) : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two, Nat.testBit_div_two]

private theorem bool_xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem bool_xor_swap4 (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Step equation for `f2Dot` on any `a, b : Nat`. -/
private theorem f2Dot_step (a b : Nat) :
    f2Dot a b = xor ((a % 2 == 1) && (b % 2 == 1)) (f2Dot (a / 2) (b / 2)) := by
  cases a with
  | zero => rfl
  | succ a' =>
    unfold f2Dot
    simp only [f2DotAux, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
    rw [f2DotAux_indep a' ((a' + 1) / 2) ((a' + 1) / 2) (b / 2) (by omega) (Nat.le_refl _)]

/-- Symmetry: `⟨a, b⟩₂ = ⟨b, a⟩₂`. -/
theorem f2Dot_comm : ∀ a b : Nat, f2Dot a b = f2Dot b a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    cases a with
    | zero => rw [f2Dot_zero_left, f2Dot_zero_right]
    | succ a' =>
      rw [f2Dot_step (a' + 1) b, f2Dot_step b (a' + 1)]
      rw [ih ((a' + 1) / 2) (Nat.div_lt_self (Nat.succ_pos _) (by omega)) (b / 2)]
      have hbit : (((a' + 1) % 2 == 1) && (b % 2 == 1)) =
          ((b % 2 == 1) && ((a' + 1) % 2 == 1)) := by
        cases ((a' + 1) % 2 == 1) <;> cases (b % 2 == 1) <;> rfl
      rw [hbit]

/-- Left bilinearity: `⟨a ⊕ b, c⟩₂ = ⟨a, c⟩₂ ⊕ ⟨b, c⟩₂`. -/
theorem f2Dot_xor_left : ∀ a b c : Nat, f2Dot (a ^^^ b) c = xor (f2Dot a c) (f2Dot b c) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b c
    cases a with
    | zero =>
      simp [Nat.zero_xor, f2Dot_zero_left]
    | succ a' =>
      rw [f2Dot_step (a' + 1 ^^^ b) c, f2Dot_step (a' + 1) c, f2Dot_step b c]
      rw [xor_div2_eq, ih ((a' + 1) / 2) (Nat.div_lt_self (Nat.succ_pos _) (by omega)) (b / 2) (c / 2)]
      rw [bool_xor_swap4]
      congr 1
      have hmod := xor_mod2_eq (a' + 1) b
      have ha : (a' + 1) % 2 = 0 ∨ (a' + 1) % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
        simp [hmod, ha, hb, hc]

/-- Right bilinearity: `⟨a, b ⊕ c⟩₂ = ⟨a, b⟩₂ ⊕ ⟨a, c⟩₂`. -/
theorem f2Dot_xor_right (a b c : Nat) : f2Dot a (b ^^^ c) = xor (f2Dot a b) (f2Dot a c) := by
  rw [f2Dot_comm, f2Dot_xor_left, f2Dot_comm b a, f2Dot_comm c a]

/-- Basis-vector extraction: `⟨2^r, v⟩₂ = v.testBit r`. -/
theorem f2Dot_two_pow : ∀ (r v : Nat), f2Dot (2 ^ r) v = v.testBit r := by
  intro r
  induction r with
  | zero =>
    intro v
    rw [Nat.pow_zero, f2Dot_step 1 v]
    have h0 : (1 : Nat) / 2 = 0 := rfl
    rw [h0, f2Dot_zero_left, Bool.xor_false, Nat.testBit_zero]
    have hv : v % 2 = 0 ∨ v % 2 = 1 := by omega
    rcases hv with hv | hv <;> simp [hv]
  | succ r' ih =>
    intro v
    rw [Nat.pow_succ, f2Dot_step (2 ^ r' * 2) v]
    have hm : (2 ^ r' * 2) % 2 = 0 := by omega
    have hd : (2 ^ r' * 2) / 2 = 2 ^ r' := Nat.mul_div_cancel (2 ^ r') (by omega)
    rw [hm, hd]
    have h01 : ((0 : Nat) == 1) = false := rfl
    rw [h01, Bool.false_and, Bool.false_xor]
    rw [ih (v / 2), Nat.testBit_div_two]

/-- For `v < 2^r`, bit `r` is 0, so `⟨2^r, v⟩₂ = false`. -/
theorem f2Dot_two_pow_of_lt {r v : Nat} (hv : v < 2 ^ r) : f2Dot (2 ^ r) v = false := by
  rw [f2Dot_two_pow]
  exact Nat.testBit_lt_two_pow hv

/-- Bit `r` of `v < 2^(r+1)` is `true` iff `2^r ≤ v`. -/
private theorem testBit_top_of_lt_succ {r v : Nat} (hv : v < 2 ^ (r + 1)) :
    v.testBit r = decide (2 ^ r ≤ v) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := Nat.pow_succ 2 r
  have hpos : 0 < 2 ^ r := Nat.pow_pos (by omega)
  cases Nat.lt_or_ge v (2 ^ r) with
  | inl hlt =>
    have hd : v / 2 ^ r = 0 := Nat.div_eq_of_lt hlt
    rw [hd]; simp [Nat.not_le_of_lt hlt]
  | inr hge =>
    have hd1 : 1 ≤ v / 2 ^ r := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hge)
    have hd2 : v / 2 ^ r < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.mul_comm]; omega)
    have hdeq : v / 2 ^ r = 1 := by omega
    rw [hdeq]; simp [hge]

/-- Clearing the top bit: if `u, v < 2^(r+1)` both have bit `r` set, then `u ^^^ v < 2^r`. -/
private theorem xor_lt_two_pow_of_both_ge {r u v : Nat}
    (hu : u < 2 ^ (r + 1)) (hv : v < 2 ^ (r + 1))
    (hu_ge : 2 ^ r ≤ u) (hv_ge : 2 ^ r ≤ v) :
    (u ^^^ v) < 2 ^ r := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Nat.testBit_xor]
  cases Nat.eq_or_lt_of_le hi with
  | inl heq =>
    subst heq
    rw [testBit_top_of_lt_succ hu, testBit_top_of_lt_succ hv]
    simp [hu_ge, hv_ge]
  | inr hgt =>
    have hpow : 2 ^ (r + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hgt
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv hpow)]
    rfl

/-! ## Section 2: Stage 2 — Form-I Mother Theorem (`𝔽₂ʳ` Syndrome Separating Hyperplane) -/

/-- `𝔽₂`-linear span of a generator list `G` (all XOR-subproducts of `G`). -/
inductive InF2Span : List Nat → Nat → Prop
  | zero {G} : InF2Span G 0
  | cons_skip {g G v} : InF2Span G v → InF2Span (g :: G) v
  | cons_take {g G v} : InF2Span G v → InF2Span (g :: G) (g ^^^ v)

theorem inF2Span_mem {G : List Nat} {g : Nat} (hg : g ∈ G) : InF2Span G g := by
  induction G with
  | nil => cases hg
  | cons x xs ih =>
    cases hg with
    | head => simpa [Nat.xor_zero] using InF2Span.cons_take (g := g) (G := xs) InF2Span.zero
    | tail _ h => exact InF2Span.cons_skip (ih h)

theorem inF2Span_xor {G : List Nat} {u v : Nat}
    (hu : InF2Span G u) (hv : InF2Span G v) : InF2Span G (u ^^^ v) := by
  induction hu generalizing v with
  | zero => simpa [Nat.zero_xor] using hv
  | @cons_skip g G' u' _ ih =>
    cases hv with
    | zero => simpa [Nat.xor_zero] using InF2Span.cons_skip ‹InF2Span G' u'›
    | cons_skip hv' => exact InF2Span.cons_skip (ih hv')
    | @cons_take _ _ v' hv' =>
      have h := InF2Span.cons_take (g := g) (ih hv')
      have heq : g ^^^ (u' ^^^ v') = u' ^^^ (g ^^^ v') := by
        rw [Nat.xor_comm u' (g ^^^ v'), Nat.xor_assoc, Nat.xor_comm v' u']
      rw [heq] at h; exact h
  | @cons_take g G' u' _ ih =>
    cases hv with
    | zero => simpa [Nat.xor_zero] using InF2Span.cons_take ‹InF2Span G' u'›
    | cons_skip hv' =>
      have h := InF2Span.cons_take (g := g) (ih hv')
      rw [← Nat.xor_assoc] at h; exact h
    | @cons_take _ _ v' hv' =>
      have h := InF2Span.cons_skip (g := g) (ih hv')
      have heq : (g ^^^ u') ^^^ (g ^^^ v') = u' ^^^ v' := by
        rw [Nat.xor_assoc, ← Nat.xor_assoc u' g v', Nat.xor_comm u' g,
            Nat.xor_assoc g u' v', ← Nat.xor_assoc g g, Nat.xor_self, Nat.zero_xor]
      rw [heq]; exact h

/-- Soundness direction: if `h` is orthogonal to every `g ∈ G`, then `h` is orthogonal to
    the entire span `InF2Span G`. -/
theorem f2Dot_eq_false_of_inF2Span {G : List Nat} {h v : Nat}
    (horth : ∀ g ∈ G, f2Dot h g = false) (hv : InF2Span G v) :
    f2Dot h v = false := by
  induction hv with
  | zero => exact f2Dot_zero_right h
  | @cons_skip g G' v' _ ih =>
    exact ih (fun x hx => horth x (List.mem_cons_of_mem g hx))
  | @cons_take g G' v' _ ih =>
    rw [f2Dot_xor_right, horth g List.mem_cons_self,
        ih (fun x hx => horth x (List.mem_cons_of_mem g hx))]
    rfl

private theorem inF2Span_of_subset {G1 G2 : List Nat} {v : Nat}
    (hsub : ∀ x ∈ G1, InF2Span G2 x) (hv : InF2Span G1 v) : InF2Span G2 v := by
  induction hv with
  | zero => exact InF2Span.zero
  | @cons_skip g G' v' _ ih =>
    exact ih (fun x hx => hsub x (List.mem_cons_of_mem g hx))
  | @cons_take g G' v' _ ih =>
    exact inF2Span_xor (hsub g List.mem_cons_self)
      (ih (fun x hx => hsub x (List.mem_cons_of_mem g hx)))

/-- **Form-I Mother Theorem (`f2_syndrome_avoidance_hyperplane_mother`)**:
    In ANY finite dimension `r : Nat`, for ANY generator list `G` in `𝔽₂ʳ` and ANY nonzero
    target syndrome `t < 2^r`:
      `¬ InF2Span G t  ↔  ∃ h < 2^r, f2Dot h t = true ∧ ∀ g ∈ G, f2Dot h g = false`.
    Proved by constructive Gaussian elimination on the bit dimension `r`! -/
theorem f2_syndrome_avoidance_hyperplane_mother :
    ∀ (r : Nat) (G : List Nat) (t : Nat),
      (∀ g ∈ G, g < 2 ^ r) → t < 2 ^ r →
      (¬ InF2Span G t ↔ ∃ h : Nat, h < 2 ^ r ∧ f2Dot h t = true ∧ ∀ g ∈ G, f2Dot h g = false) := by
  intro r
  induction r with
  | zero =>
    intro G t _ ht
    have ht0 : t = 0 := by simp at ht; omega
    subst ht0
    constructor
    · intro hnot; exact False.elim (hnot InF2Span.zero)
    · rintro ⟨h, _, htrue, _⟩; rw [f2Dot_zero_right] at htrue; cases htrue
  | succ r' ih =>
    intro G t hG ht
    constructor
    · intro hnot
      -- Check whether some pivot `p ∈ G` has bit `r'` set (`2^r' ≤ p`):
      by_cases hpiv : ∃ p ∈ G, 2 ^ r' ≤ p
      · rcases hpiv with ⟨p, hpG, hp_ge⟩
        have hp_lt : p < 2 ^ (r' + 1) := hG p hpG
        -- Eliminate bit `r'` from `G` and `t` using pivot `p`:
        let elim := fun v => if 2 ^ r' ≤ v then v ^^^ p else v
        let G' := G.map elim
        let t' := elim t
        have hG'_lt : ∀ g' ∈ G', g' < 2 ^ r' := by
          intro g' hg'
          rw [List.mem_map] at hg'
          rcases hg' with ⟨g, hgG, rfl⟩
          dsimp only [elim]
          by_cases hge : 2 ^ r' ≤ g
          · simp only [hge, ↓reduceIte]
            exact xor_lt_two_pow_of_both_ge (hG g hgG) hp_lt hge hp_ge
          · simp only [hge, ↓reduceIte]; omega
        have ht'_lt : t' < 2 ^ r' := by
          dsimp only [t', elim]
          by_cases hge : 2 ^ r' ≤ t
          · simp only [hge, ↓reduceIte]
            exact xor_lt_two_pow_of_both_ge ht hp_lt hge hp_ge
          · simp only [hge, ↓reduceIte]; omega
        have hG'_sub : ∀ g' ∈ G', InF2Span G g' := by
          intro g' hg'
          rw [List.mem_map] at hg'
          rcases hg' with ⟨g, hgG, rfl⟩
          dsimp only [elim]
          by_cases hge : 2 ^ r' ≤ g
          · simp only [hge, ↓reduceIte]
            exact inF2Span_xor (inF2Span_mem hgG) (inF2Span_mem hpG)
          · simp only [hge, ↓reduceIte]
            exact inF2Span_mem hgG
        have ht'_not : ¬ InF2Span G' t' := by
          intro hsp
          have hspG : InF2Span G t' := inF2Span_of_subset hG'_sub hsp
          dsimp only [t', elim] at hspG
          by_cases hge : 2 ^ r' ≤ t
          · simp only [hge, ↓reduceIte] at hspG
            have htG := inF2Span_xor hspG (inF2Span_mem hpG)
            rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at htG
            exact hnot htG
          · simp only [hge, ↓reduceIte] at hspG
            exact hnot hspG
        rcases (ih G' t' hG'_lt ht'_lt).mp ht'_not with ⟨h0, hh0_lt, hh0_t', hh0_G'⟩
        -- Lift `h0 < 2^r'` to `h < 2^(r'+1)` orthogonal to `p`:
        let h := if f2Dot h0 p then h0 ^^^ (2 ^ r') else h0
        have hh_lt : h < 2 ^ (r' + 1) := by
          dsimp only [h]
          cases f2Dot h0 p with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hpow : 2 ^ r' < 2 ^ (r' + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
            omega
          | true =>
            simp only [↓reduceIte]
            apply Nat.lt_pow_two_of_testBit
            intro i hi
            rw [Nat.testBit_xor]
            have hpow1 : 2 ^ r' ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
            rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hh0_lt hpow1)]
            rw [Nat.testBit_two_pow]
            have hne : r' ≠ i := by omega
            simp [hne]
        have hf2_2p : f2Dot (2 ^ r') p = true := by
          rw [f2Dot_two_pow, testBit_top_of_lt_succ hp_lt]; simp [hp_ge]
        have hh_p : f2Dot h p = false := by
          dsimp only [h]
          cases hbp : f2Dot h0 p with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hbp
          | true => simp only [↓reduceIte]; rw [f2Dot_xor_left, hbp, hf2_2p]; rfl
        have hh_low : ∀ v : Nat, v < 2 ^ r' → f2Dot h v = f2Dot h0 v := by
          intro v hv
          dsimp only [h]
          cases f2Dot h0 p with
          | false => rfl
          | true => simp only [↓reduceIte]; rw [f2Dot_xor_left, f2Dot_two_pow_of_lt hv, Bool.xor_false]
        refine ⟨h, hh_lt, ?_, ?_⟩
        · have ht'_eq : f2Dot h t' = true := by rw [hh_low t' ht'_lt]; exact hh0_t'
          dsimp only [t', elim] at ht'_eq
          by_cases hge : 2 ^ r' ≤ t
          · simp only [hge, ↓reduceIte] at ht'_eq
            rw [f2Dot_xor_right, hh_p, Bool.xor_false] at ht'_eq
            exact ht'_eq
          · simp only [hge, ↓reduceIte] at ht'_eq
            exact ht'_eq
        · intro g hgG
          have hg'_mem : elim g ∈ G' := List.mem_map_of_mem hgG
          have hg'_eq : f2Dot h (elim g) = false := by
            rw [hh_low (elim g) (hG'_lt _ hg'_mem)]; exact hh0_G' _ hg'_mem
          dsimp only [elim] at hg'_eq
          by_cases hge : 2 ^ r' ≤ g
          · simp only [hge, ↓reduceIte] at hg'_eq
            rw [f2Dot_xor_right, hh_p, Bool.xor_false] at hg'_eq
            exact hg'_eq
          · simp only [hge, ↓reduceIte] at hg'_eq
            exact hg'_eq
      · -- No pivot has bit `r'` set: all `g ∈ G` satisfy `g < 2^r'`.
        have hG_low : ∀ g ∈ G, g < 2 ^ r' := by
          intro g hg
          apply Nat.lt_of_not_ge
          intro hge
          exact hpiv ⟨g, hg, hge⟩
        by_cases ht_ge : 2 ^ r' ≤ t
        · -- `h = 2^r'` immediately separates `t` from all `g ∈ G`!
          refine ⟨2 ^ r', Nat.pow_lt_pow_right (by omega) (by omega), ?_, ?_⟩
          · rw [f2Dot_two_pow, testBit_top_of_lt_succ ht]; simp [ht_ge]
          · intro g hg; exact f2Dot_two_pow_of_lt (hG_low g hg)
        · -- `t < 2^r'`: apply IH directly!
          have ht_low : t < 2 ^ r' := by omega
          rcases (ih G t hG_low ht_low).mp hnot with ⟨h0, hh0_lt, hh0_t, hh0_G⟩
          have hpow : 2 ^ r' < 2 ^ (r' + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
          exact ⟨h0, by omega, hh0_t, hh0_G⟩
    · -- Soundness direction (`←`):
      rintro ⟨h, _, ht_true, hG_false⟩ hsp
      have hf := f2Dot_eq_false_of_inF2Span hG_false hsp
      rw [hf] at ht_true
      cases ht_true

/-! ### Direct Corollary: Card 38's `(ℤ/24ℤ)ˣ` Four-Subgroup Confinement in 15 Lines! -/

/-- Group isomorphism `(ℤ/24ℤ)ˣ ≃ (𝔽₂³, ^^^)`:
    `1 ↦ 0, 5 ↦ 1, 7 ↦ 2, 11 ↦ 3, 13 ↦ 4, 17 ↦ 5, 19 ↦ 6, 23 ↦ 7`. -/
def mod24ToF2 (r : Nat) : Nat :=
  match r % 24 with
  | 1 => 0
  | 5 => 1
  | 7 => 2
  | 11 => 3
  | 13 => 4
  | 17 => 5
  | 19 => 6
  | 23 => 7
  | _ => 0

def isUnitMod24 (r : Nat) : Bool :=
  let m := r % 24
  m == 1 || m == 5 || m == 7 || m == 11 || m == 13 || m == 17 || m == 19 || m == 23

def inSubgroupH1 (r : Nat) : Bool := let m := r % 24; m == 1 || m == 5 || m == 7 || m == 11
def inSubgroupH2 (r : Nat) : Bool := let m := r % 24; m == 1 || m == 5 || m == 13 || m == 17
def inSubgroupH3 (r : Nat) : Bool := let m := r % 24; m == 1 || m == 7 || m == 13 || m == 19
def inSubgroupH4 (r : Nat) : Bool := let m := r % 24; m == 1 || m == 11 || m == 17 || m == 19

theorem mod24ToF2_lt8 (r : Nat) : mod24ToF2 r < 8 := by
  unfold mod24ToF2
  split <;> omega

/-- **Corollary (`cor_mod24_four_subgroup_from_f2_mother`)**:
    Instantiating `f2_syndrome_avoidance_hyperplane_mother` at `r = 3, target = 7` (`23 mod 24`)
    immediately proves Card 38's four-subgroup confinement! -/
theorem cor_mod24_four_subgroup_from_f2_mother (L : List Nat)
    (hunits : ∀ r ∈ L, isUnitMod24 r = true)
    (hnot7 : ¬ InF2Span (L.map mod24ToF2) 7) :
    (∀ r ∈ L, inSubgroupH1 r = true) ∨
    (∀ r ∈ L, inSubgroupH2 r = true) ∨
    (∀ r ∈ L, inSubgroupH3 r = true) ∨
    (∀ r ∈ L, inSubgroupH4 r = true) := by
  have hlt : ∀ g ∈ L.map mod24ToF2, g < 2 ^ 3 := by
    intro g hg; rw [List.mem_map] at hg; rcases hg with ⟨r, _, rfl⟩; exact mod24ToF2_lt8 r
  rcases (f2_syndrome_avoidance_hyperplane_mother 3 (L.map mod24ToF2) 7 hlt (by decide)).mp hnot7
    with ⟨h, hh_lt, hh7, horth⟩
  have hmem_check : ∀ m : Nat, m < 24 → isUnitMod24 m = true →
      (f2Dot 4 (mod24ToF2 m) = false → inSubgroupH1 m = true) ∧
      (f2Dot 2 (mod24ToF2 m) = false → inSubgroupH2 m = true) ∧
      (f2Dot 1 (mod24ToF2 m) = false → inSubgroupH3 m = true) ∧
      (f2Dot 7 (mod24ToF2 m) = false → inSubgroupH4 m = true) := by
    decide
  have hcases : h = 1 ∨ h = 2 ∨ h = 4 ∨ h = 7 := by
    have : ∀ k < 8, f2Dot k 7 = true → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 7 := by decide
    exact this h hh_lt hh7
  have hmod_inv : ∀ r, mod24ToF2 (r % 24) = mod24ToF2 r := by
    intro r; unfold mod24ToF2; rw [Nat.mod_mod]
  have hu_mod : ∀ r, isUnitMod24 (r % 24) = isUnitMod24 r := by
    intro r; unfold isUnitMod24; rw [Nat.mod_mod]
  rcases hcases with rfl | rfl | rfl | rfl
  · right; right; left
    intro r hr
    have h0 := horth (mod24ToF2 r) (List.mem_map_of_mem hr)
    rw [← hmod_inv r] at h0
    have h1 := (hmem_check (r % 24) (Nat.mod_lt r (by omega)) (by rw [hu_mod]; exact hunits r hr)).2.2.1 h0
    unfold inSubgroupH3 at h1 ⊢; rw [Nat.mod_mod] at h1; exact h1
  · right; left
    intro r hr
    have h0 := horth (mod24ToF2 r) (List.mem_map_of_mem hr)
    rw [← hmod_inv r] at h0
    have h1 := (hmem_check (r % 24) (Nat.mod_lt r (by omega)) (by rw [hu_mod]; exact hunits r hr)).2.1 h0
    unfold inSubgroupH2 at h1 ⊢; rw [Nat.mod_mod] at h1; exact h1
  · left
    intro r hr
    have h0 := horth (mod24ToF2 r) (List.mem_map_of_mem hr)
    rw [← hmod_inv r] at h0
    have h1 := (hmem_check (r % 24) (Nat.mod_lt r (by omega)) (by rw [hu_mod]; exact hunits r hr)).1 h0
    unfold inSubgroupH1 at h1 ⊢; rw [Nat.mod_mod] at h1; exact h1
  · right; right; right
    intro r hr
    have h0 := horth (mod24ToF2 r) (List.mem_map_of_mem hr)
    rw [← hmod_inv r] at h0
    have h1 := (hmem_check (r % 24) (Nat.mod_lt r (by omega)) (by rw [hu_mod]; exact hunits r hr)).2.2.2 h0
    unfold inSubgroupH4 at h1 ⊢; rw [Nat.mod_mod] at h1; exact h1

/-! ## Section 3: Stage 3 — Quantum CSS Stabilizer Commutativity & Error Detection -/

/-- Symplectic inner product of two `n`-qubit Pauli operators `(x1, z1)` and `(x2, z2)`:
    `false` iff they commute, `true` iff they anti-commute. -/
def pauliSymp (x1 z1 x2 z2 : Nat) : Bool :=
  xor (f2Dot x1 z2) (f2Dot z1 x2)

/-- **CSS Stabilizer Commutativity (`css_stabilizer_commute`)**:
    In a CSS code `(H_X, H_Z)` satisfying `H_X · H_Zᵀ = 0 (mod 2)`, every X-stabilizer
    `(hx, 0)` commutes with every Z-stabilizer `(0, hz)` (and same-type stabilizers always commute). -/
theorem css_stabilizer_commute (H_X H_Z : List Nat)
    (hcss : ∀ hx ∈ H_X, ∀ hz ∈ H_Z, f2Dot hx hz = false) :
    (∀ hx ∈ H_X, ∀ hz ∈ H_Z, pauliSymp hx 0 0 hz = false) ∧
    (∀ hx1 ∈ H_X, ∀ hx2 ∈ H_X, pauliSymp hx1 0 hx2 0 = false) ∧
    (∀ hz1 ∈ H_Z, ∀ hz2 ∈ H_Z, pauliSymp 0 hz1 0 hz2 = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hx hhx hz hhz
    unfold pauliSymp
    rw [hcss hx hhx hz hhz, f2Dot_zero_left]; rfl
  · intro hx1 _ hx2 _
    unfold pauliSymp
    rw [f2Dot_zero_right, f2Dot_zero_left]; rfl
  · intro hz1 _ hz2 _
    unfold pauliSymp
    rw [f2Dot_zero_left, f2Dot_zero_right]; rfl

/-- **CSS Error Detection Below Minimum Distance (`css_detects_error_below_distance`)**:
    If every nonzero codeword in `ker(H_Z)` has Hamming weight `≥ d`, then EVERY nonzero X-error
    `e` with `popcount e < d` MUST trigger a nonzero Z-syndrome (`∃ hz ∈ H_Z, f2Dot hz e = true`). -/
theorem css_detects_error_below_distance (H_Z : List Nat) (d e : Nat)
    (hdist : ∀ c : Nat, c ≠ 0 → (∀ hz ∈ H_Z, f2Dot hz c = false) → d ≤ popcount c)
    (he_nz : e ≠ 0) (he_wt : popcount e < d) :
    ∃ hz ∈ H_Z, f2Dot hz e = true := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ hz ∈ H_Z, f2Dot hz e = false := by
    intro hz hhz
    cases hval : f2Dot hz e with
    | false => rfl
    | true => exact False.elim (hno ⟨hz, hhz, hval⟩)
  have hge := hdist e he_nz hall
  omega

/-- **CSS Logical Operator / Parity-Adversary Characterization (`css_logical_evades_checks`)**:
    A logical Z-operator `lZ < 2^r` outside `Span(H_Z)` always admits an X-error `e < 2^r`
    that commutes with ALL Z-stabilizers (`∀ hz ∈ H_Z, f2Dot hz e = false`) yet anti-commutes
    with `lZ` (`f2Dot e lZ = true`) — exact coding-theory dual of Parity-Barrier kernel adversaries! -/
theorem css_logical_evades_checks (r : Nat) (H_Z : List Nat) (lZ : Nat)
    (hHZ : ∀ hz ∈ H_Z, hz < 2 ^ r) (hlZ : lZ < 2 ^ r)
    (hnontriv : ¬ InF2Span H_Z lZ) :
    ∃ e : Nat, e < 2 ^ r ∧ (∀ hz ∈ H_Z, f2Dot hz e = false) ∧ f2Dot e lZ = true := by
  rcases (f2_syndrome_avoidance_hyperplane_mother r H_Z lZ hHZ hlZ).mp hnontriv with
    ⟨e, he_lt, he_lZ, he_HZ⟩
  exact ⟨e, he_lt, fun hz hhz => by rw [f2Dot_comm]; exact he_HZ hz hhz, he_lZ⟩

/-! ## Section 4: Stage 4 — Zero-Axiom Kernel Verification (Mod-24 Iso & Steane `[[7,1,3]]` Code) -/

/-- **Zero-Axiom Kernel Witness (`css_syndrome_hyperplane_demo`)**:
    1. Exact group isomorphism `(ℤ/24ℤ)ˣ ≃ (𝔽₂³, ^^^)` verified on all `8 × 8 = 64` pairs;
    2. Exact bijection between `{h < 8 | f2Dot h 7 = true} = [1, 2, 4, 7]` and Card 38's 4 subgroups;
    3. **Steane `[[7, 1, 3]]` Quantum CSS Code** (`H = [85, 51, 15]` = `[0b1010101, 0b0110011, 0b0001111]`):
       - All 9 X/Z stabilizer pairs commute (`f2Dot hx hz = false`);
       - Every nonzero error `e < 128` of weight `1` or `2` triggers a nonzero syndrome (`d = 3`);
       - Logical operator `L = 127` (`0b1111111`) commutes with all stabilizers yet anti-commutes
         with itself (`pauliSymp 127 0 0 127 = true`). -/
theorem css_syndrome_hyperplane_demo :
    let units24 := [1, 5, 7, 11, 13, 17, 19, 23]
    let steaneH := [85, 51, 15]
    let all128 := List.range 128
    (units24.all (fun a => units24.all (fun b =>
       mod24ToF2 (a * b) == (mod24ToF2 a ^^^ mod24ToF2 b))) &&
     ((List.range 8).filter (fun h => f2Dot h 7) == [1, 2, 4, 7]) &&
     steaneH.all (fun hx => steaneH.all (fun hz => !f2Dot hx hz)) &&
     all128.all (fun e =>
       if (e != 0) && Nat.blt (popcount e) 3 then steaneH.any (fun hz => f2Dot hz e) else true) &&
     steaneH.all (fun h => !f2Dot h 127) &&
     pauliSymp 127 0 0 127) = true := by
  decide

/-! ## Section 5: §6.7 Axiom Audit -/

#print axioms f2Dot_comm
#print axioms f2Dot_xor_left
#print axioms f2Dot_xor_right
#print axioms f2Dot_two_pow
#print axioms f2_syndrome_avoidance_hyperplane_mother
#print axioms cor_mod24_four_subgroup_from_f2_mother
#print axioms css_stabilizer_commute
#print axioms css_detects_error_below_distance
#print axioms css_logical_evades_checks
#print axioms css_syndrome_hyperplane_demo

end QuantumCSSSyndromeHyperplane
