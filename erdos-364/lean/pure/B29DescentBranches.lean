/-
  B29DescentBranches.lean
  -----------------------
  Zero-dependency pure Lean 4.36.0 module (no imports, no Mathlib, no Real,
  no sorry, no admit, no axiom, no native_decide).

  Entry 060: **Unconditional closure of the four endpoint branches with `b = 29`**:
      (b, s) = (29, 3), (29, 9), (29, 19), (29, 21),
  i.e. for each `s ∈ {3, 9, 19, 21}` and all integers `a, t`:
      `29 ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2`.

  Equivalently `X ^ 2 - 58 ≠ 29 * s ^ 2 * a ^ 3` for `X = 29 ^ 2 * t`.

  Proof route (pure integer arithmetic, no ideal multiplication):
  1. Generic `Z[√D]` ring `QR.Zs D`, norm, conjugation, and the generic
     class-number-2 ideal reduction `QR.inIdeal_gen` (strong induction on the
     norm with centered residues; bases `a < 8`).
  2. Instantiation `D = 58`, `A0 = 8`: bases `a = 1, 2, 3, 6, 7`; `a = 4, 5`
     are impossible since `58 ≡ 2 (mod 4)` and `58 ≡ 3 (mod 5)` is a
     non-residue. Smallness for `a ≥ 8`: centered `|r| ≤ a/2` gives
     `|r² - 58| < a²`.
  3. Peeling of the split prime factors `s`: for each branch and each
     `δ ∈ D_s` with `N(δ) = ±s²`, a residue computation shows that one
     `δ` divides `β = X + √58`; the quotient `β' = β/δ` has
     `N(β') = ±29 a³`, lies in `I(a, X)`, and has coprime coordinates.
  4. Extraction (`extract29`): applying `inIdeal_gen` to `(a, X)` and `β'`:
     - `|Nπ| = a` would give `β' = π³ β₃` with `N(β₃) = ±29`, impossible
       since `x² - 58 y² = ±29` has no integer solution (mod 29: `2` is a
       non-residue);
     - `|Nπ| = 2a` gives `4 β' = π³ √58 u` with `|N(u)| = 1`.
     Hence `4 β = π³ √58 u δ`; unit descent mod cubes `u = c w³`
     (`c ∈ {1, ε, ε²}`, `ε = 99 + 13√58`) yields
     `4 β = (√58 c δ) (π w)³`.
  5. Comparing `√58`-coefficients gives `V_{√58 c δ}(x, y) = 4`. For every
     branch, every `δ ∈ D_s` and every `c ∈ {1, ε, ε²}`, the value
     `V_{√58 c δ}(x, y) mod 9` never equals `4` (a finite check over the
     ten residue classes of the coefficient pair and `x, y mod 9`).
  6. `Entry060Kills`, `entry060Kills_sound` and the aggregate theorem.

  All main theorems are proved unconditionally; `#print axioms` at the end
  shows only standard axioms (`propext`, `Classical.choice` if any, or none).
-/

set_option maxHeartbeats 1600000

namespace B29DescentBranches

/-! ## Part 1: Generic quadratic ring `Z[√D]` and `inIdeal_gen` -/


/- Generic pure-Int quadratic ring Z[sqrt D] engine: part 1 (ring, ideals, inIdeal_gen). -/
namespace QR

structure Zs (D : Int) where
  a : Int
  b : Int
  deriving DecidableEq

namespace Zs

@[ext]
theorem ext {D : Int} {x y : Zs D} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

def zero (D : Int) : Zs D := ⟨0, 0⟩
def one (D : Int) : Zs D := ⟨1, 0⟩
def ofInt (D : Int) (k : Int) : Zs D := ⟨k, 0⟩

def add {D : Int} (x y : Zs D) : Zs D := ⟨x.a + y.a, x.b + y.b⟩
def neg {D : Int} (x : Zs D) : Zs D := ⟨-x.a, -x.b⟩
def sub {D : Int} (x y : Zs D) : Zs D := ⟨x.a - y.a, x.b - y.b⟩
def mul {D : Int} (x y : Zs D) : Zs D := ⟨x.a * y.a + D * x.b * y.b, x.a * y.b + x.b * y.a⟩
def conj {D : Int} (x : Zs D) : Zs D := ⟨x.a, -x.b⟩
def norm {D : Int} (x : Zs D) : Int := x.a * x.a - D * (x.b * x.b)
def scale {D : Int} (k : Int) (x : Zs D) : Zs D := ⟨k * x.a, k * x.b⟩
def pow {D : Int} (x : Zs D) : Nat → Zs D
  | 0 => one D
  | n + 1 => mul (pow x n) x

instance (D : Int) : Zero (Zs D) := ⟨zero D⟩
instance (D : Int) : One (Zs D) := ⟨one D⟩
instance (D : Int) : OfNat (Zs D) 0 := ⟨zero D⟩
instance (D : Int) : OfNat (Zs D) 1 := ⟨one D⟩
instance (D : Int) : Add (Zs D) := ⟨add⟩
instance (D : Int) : Neg (Zs D) := ⟨neg⟩
instance (D : Int) : Sub (Zs D) := ⟨sub⟩
instance (D : Int) : Mul (Zs D) := ⟨mul⟩
instance (D : Int) : HPow (Zs D) Nat (Zs D) := ⟨pow⟩

local macro "z_ring" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, add, sub, neg, mul, conj, scale, ofInt,
    zero, one, pow] <;> grind))

theorem mul_comm {D : Int} (x y : Zs D) : x * y = y * x := by z_ring
theorem mul_assoc {D : Int} (x y z : Zs D) : (x * y) * z = x * (y * z) := by z_ring
theorem one_mul {D : Int} (x : Zs D) : (1 : Zs D) * x = x := by z_ring
theorem mul_one {D : Int} (x : Zs D) : x * (1 : Zs D) = x := by z_ring
theorem scale_mul_left {D : Int} (k : Int) (x y : Zs D) : scale k x * y = scale k (x * y) := by z_ring
theorem scale_mul_right {D : Int} (k : Int) (x y : Zs D) : x * scale k y = scale k (x * y) := by z_ring
theorem scale_scale {D : Int} (j k : Int) (x : Zs D) : scale j (scale k x) = scale (j * k) x := by z_ring
theorem scale_one {D : Int} (x : Zs D) : scale 1 x = x := by z_ring
theorem scale_neg_one {D : Int} (x : Zs D) : scale (-1) x = -x := by z_ring
theorem conj_mul {D : Int} (x y : Zs D) : conj (x * y) = conj x * conj y := by z_ring
theorem conj_conj {D : Int} (x : Zs D) : conj (conj x) = x := by z_ring
theorem mul_conj {D : Int} (x : Zs D) : x * conj x = scale (norm x) 1 := by
  ext <;> simp only [HMul.hMul, Mul.mul, OfNat.ofNat, mul, conj, scale, norm, one] <;> grind
theorem conj_mul_self {D : Int} (x : Zs D) : conj x * x = scale (norm x) 1 := by
  rw [mul_comm, mul_conj]

theorem norm_mul {D : Int} (x y : Zs D) : norm (x * y) = norm x * norm y := by
  unfold norm; simp only [HMul.hMul, Mul.mul, mul]; grind

theorem norm_conj {D : Int} (x : Zs D) : norm (conj x) = norm x := by
  unfold norm conj; grind

theorem norm_scale {D : Int} (k : Int) (x : Zs D) : norm (scale k x) = k * k * norm x := by
  unfold norm scale; grind

theorem norm_neg {D : Int} (x : Zs D) : norm (-x) = norm x := by
  unfold norm; simp only [Neg.neg, neg]; grind

theorem pow_zero {D : Int} (x : Zs D) : x ^ 0 = 1 := rfl
theorem pow_succ {D : Int} (x : Zs D) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one {D : Int} (x : Zs D) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]

theorem cube_eq {D : Int} (x : Zs D) : x ^ 3 = x * x * x := by
  rw [pow_succ, pow_succ, pow_succ, pow_zero, one_mul]

theorem norm_cube {D : Int} (x : Zs D) : norm (x ^ 3) = norm x * norm x * norm x := by
  rw [cube_eq, norm_mul, norm_mul]

theorem scale_cube {D : Int} (k : Int) (x : Zs D) : (scale k x) ^ 3 = scale (k * k * k) (x ^ 3) := by
  rw [cube_eq, cube_eq]; z_ring

theorem neg_cube {D : Int} (x : Zs D) : ((-x) ^ 3 : Zs D) = -(x ^ 3 : Zs D) := by
  rw [cube_eq, cube_eq]; z_ring

theorem mul_cube {D : Int} (x y : Zs D) : (x * y) ^ 3 = x ^ 3 * y ^ 3 := by
  rw [cube_eq, cube_eq, cube_eq]; z_ring

theorem scale_cancel {D : Int} {k : Int} (hk : k ≠ 0) {x y : Zs D} (h : scale k x = scale k y) : x = y := by
  ext
  · have ha : k * x.a = k * y.a := congrArg Zs.a h
    exact Int.eq_of_mul_eq_mul_left hk ha
  · have hb : k * x.b = k * y.b := congrArg Zs.b h
    exact Int.eq_of_mul_eq_mul_left hk hb

theorem mul_left_cancel_of_norm_ne_zero {D : Int} {x y z : Zs D} (hx : norm x ≠ 0) (h : x * y = x * z) :
    y = z := by
  have h1 : conj x * (x * y) = conj x * (x * z) := congrArg (conj x * ·) h
  rw [← mul_assoc, ← mul_assoc, conj_mul_self, scale_mul_left, scale_mul_left, one_mul, one_mul] at h1
  exact scale_cancel hx h1

def Dvd {D : Int} (x y : Zs D) : Prop := ∃ q : Zs D, y = x * q

theorem dvd_iff_scale_dvd {D : Int} {x y : Zs D} (hx : norm x ≠ 0) :
    Dvd x y ↔ ∃ q : Zs D, y * conj x = scale (norm x) q := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    calc (x * q) * conj x = q * (x * conj x) := by z_ring
      _ = q * scale (norm x) 1 := by rw [mul_conj]
      _ = scale (norm x) q := by rw [scale_mul_right, mul_one]
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h1 : (y * conj x) * x = scale (norm x) q * x := congrArg (· * x) hq
    rw [mul_assoc, conj_mul_self, scale_mul_right, mul_one, scale_mul_left] at h1
    rw [mul_comm q x] at h1
    exact scale_cancel hx h1

end Zs

/-! ### Ideals and even-norm parity -/

/-- Membership in the primitive 2-generator ideal `(a, b + sqrt D)` of `Z[sqrt D]`. -/
def InIdeal (D : Int) (a : Nat) (b : Int) (z : Zs D) : Prop :=
  (a : Int) ∣ (z.a - b * z.b)

theorem inIdeal_add {D : Int} {a : Nat} {b : Int} {z w : Zs D}
    (hz : InIdeal D a b z) (hw : InIdeal D a b w) : InIdeal D a b (z + w) := by
  rcases hz with ⟨k, hk⟩; rcases hw with ⟨m, hm⟩
  refine ⟨k + m, ?_⟩
  simp only [HAdd.hAdd, Add.add, Zs.add] at *
  grind

theorem inIdeal_neg {D : Int} {a : Nat} {b : Int} {z : Zs D}
    (hz : InIdeal D a b z) : InIdeal D a b (-z) := by
  rcases hz with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  simp only [Neg.neg, Zs.neg] at *
  grind

theorem inIdeal_scale {D : Int} {a : Nat} {b : Int} (k : Int) {z : Zs D}
    (hz : InIdeal D a b z) : InIdeal D a b (Zs.scale k z) := by
  rcases hz with ⟨m, hm⟩
  refine ⟨k * m, ?_⟩
  simp only [Zs.scale] at *
  grind

theorem inIdeal_mul {D : Int} {a : Nat} {b : Int} (hD : (a : Int) ∣ (b * b - D))
    {z w : Zs D} (hz : InIdeal D a b z) : InIdeal D a b (z * w) := by
  rcases hz with ⟨k, hk⟩
  rcases hD with ⟨m, hm⟩
  refine ⟨(w.a - b * w.b) * k - w.b * z.b * m, ?_⟩
  simp only [HMul.hMul, Mul.mul, Zs.mul] at *
  grind

theorem two_dvd_norm_iff {D : Int} (hD : (2 : Int) ∣ D) (x : Zs D) :
    (2 : Int) ∣ Zs.norm x ↔ (2 : Int) ∣ x.a := by
  rcases hD with ⟨d, rfl⟩
  constructor
  · rintro ⟨k, hk⟩
    have hsq : (2 : Int) ∣ x.a * x.a := by
      refine ⟨k + d * (x.b * x.b), ?_⟩
      unfold Zs.norm at hk
      grind
    rcases hsq with ⟨m, hm⟩
    have hmod : (x.a * x.a) % 2 = 0 := by
      rw [hm, Int.mul_emod]
      have h2 : (2 : Int) % 2 = 0 := by decide
      rw [h2]; simp
    have hr : x.a % 2 = 0 ∨ x.a % 2 = 1 := by omega
    rcases hr with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · exfalso; rw [Int.mul_emod, h1] at hmod; exact absurd hmod (by decide)
  · rintro ⟨k, hk⟩
    refine ⟨2 * k * k - d * (x.b * x.b), ?_⟩
    unfold Zs.norm
    grind

theorem two_dvd_mul_of_even_norm {D : Int} (hD : (2 : Int) ∣ D) {x y : Zs D}
    (hx : (2 : Int) ∣ Zs.norm x) (hy : (2 : Int) ∣ Zs.norm y) :
    ∃ z : Zs D, x * y = Zs.scale 2 z := by
  rcases hD with ⟨d, rfl⟩
  rcases (two_dvd_norm_iff ⟨d, rfl⟩ x).mp hx with ⟨xa, hxa⟩
  rcases (two_dvd_norm_iff ⟨d, rfl⟩ y).mp hy with ⟨ya, hya⟩
  refine ⟨⟨2 * xa * ya + d * x.b * y.b, xa * y.b + x.b * ya⟩, ?_⟩
  ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.scale] <;> rw [hxa, hya] <;> grind

end QR



namespace QR

local macro "z_ring" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, Zs.add, Zs.sub, Zs.neg, Zs.mul, Zs.conj, Zs.scale, Zs.ofInt,
    Zs.zero, Zs.one] <;> grind))

/-! ### Generic class-number-2 ideal reduction (Entry 059 pattern) -/

/-- Centered residue `r ≡ b (mod a)` with `|r| ≤ a / 2` (for `a ≥ 1`). -/
private theorem exists_centered_mod (a : Nat) (ha : 0 < a) (b : Int) :
    ∃ r : Int, (a : Int) ∣ (b - r) ∧ 2 * r.natAbs ≤ a := by
  let m := b % (a : Int)
  have hm0 : 0 ≤ m := Int.emod_nonneg b (by omega)
  have hma : m < (a : Int) := Int.emod_lt_of_pos b (by omega)
  by_cases hhalf : 2 * m ≤ (a : Int)
  · refine ⟨m, ?_, by omega⟩
    refine ⟨b / (a : Int), ?_⟩
    have := Int.emod_add_mul_ediv b (a : Int)
    grind
  · refine ⟨m - (a : Int), ?_, by omega⟩
    refine ⟨b / (a : Int) + 1, ?_⟩
    have := Int.emod_add_mul_ediv b (a : Int)
    grind

/-- **Core Elementary Class-Number-2 Theorem** in a generalized `Z[sqrt D]`:
    if the induction has base instances for `a < A0` and the centered-residue
    descent strictly decreases for `a ≥ A0`, then every primitive ideal
    `(a, b + sqrt D)` with `a ∣ b^2 - D` is generated up to a factor `2` by an
    element `π` with `|N π| = a` or `|N π| = 2a`. -/
theorem inIdeal_gen (D : Int) (A0 : Nat)
    (hbase : ∀ a : Nat, 0 < a → a < A0 → ∀ b : Int, (a : Int) ∣ (b * b - D) →
      (∃ π : Zs D, (Zs.norm π).natAbs = a ∧ ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π z) ∨
      (∃ π : Zs D, (Zs.norm π).natAbs = 2 * a ∧ ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π (Zs.scale 2 z)))
    (hsmall : ∀ a : Nat, A0 ≤ a → ∀ b : Int, (a : Int) ∣ (b * b - D) → ∀ r : Int,
      (a : Int) ∣ (b - r) → 2 * r.natAbs ≤ a →
      ∀ q : Int, r * r - D = (a : Int) * q → 0 < q.natAbs ∧ q.natAbs < a) :
    ∀ (a : Nat), 0 < a → ∀ b : Int, (a : Int) ∣ (b * b - D) →
      (∃ π : Zs D, (Zs.norm π).natAbs = a ∧ ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π z) ∨
      (∃ π : Zs D, (Zs.norm π).natAbs = 2 * a ∧ ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π (Zs.scale 2 z)) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha b hb
    by_cases ha_lt : a < A0
    · exact hbase a ha ha_lt b hb
    · have haA : A0 ≤ a := by omega
      rcases exists_centered_mod a ha b with ⟨r, hbr, hr_le⟩
      have hr_dvd : (a : Int) ∣ (r * r - D) := by
        rcases hb with ⟨k, hk⟩
        rcases hbr with ⟨m, hm⟩
        refine ⟨k - m * (b + r), ?_⟩
        have : r = b - (a : Int) * m := by omega
        rw [this]; grind
      rcases hr_dvd with ⟨q, hq⟩
      let a' : Nat := q.natAbs
      have hsmall' := hsmall a haA b hb r hbr hr_le q hq
      have ha'_pos : 0 < a' := hsmall'.1
      have ha'_lt : a' < a := hsmall'.2
      have ha'_dvd : (a' : Int) ∣ ((-r) * (-r) - D) := by
        have hsign : (a' : Int) ∣ q := by
          rcases Int.natAbs_eq q with hpos | hneg
          · exact ⟨1, by omega⟩
          · exact ⟨-1, by omega⟩
        rcases hsign with ⟨s, hs⟩
        refine ⟨(a : Int) * s, ?_⟩
        have : (-r) * (-r) - D = r * r - D := by grind
        rw [this, hq, hs]; grind
      let μ : Zs D := ⟨r, 1⟩
      have hnorm_μ : Zs.norm μ = (a : Int) * q := by
        simp only [Zs.norm, μ]
        simpa using hq
      have hpull : ∀ z : Zs D, InIdeal D a b z →
          ∃ w : Zs D, z * Zs.conj μ = Zs.scale (a : Int) w ∧ InIdeal D a' (-r) w := by
        intro z hz
        have hzr : (a : Int) ∣ (z.a - r * z.b) := by
          rcases hz with ⟨k, hk⟩; rcases hbr with ⟨m, hm⟩
          refine ⟨k + m * z.b, ?_⟩; grind
        rcases hzr with ⟨k, hk⟩
        let w : Zs D := ⟨r * k + q * z.b, -k⟩
        refine ⟨w, ?_, ?_⟩
        · ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj, Zs.scale, μ, w]
          · grind
          · grind
        · unfold InIdeal
          have hsign : (a' : Int) ∣ q := by
            rcases Int.natAbs_eq q with hpos | hneg
            · exact ⟨1, by omega⟩
            · exact ⟨-1, by omega⟩
          rcases hsign with ⟨s, hs⟩
          refine ⟨s * z.b, ?_⟩
          dsimp only [w]; rw [hs]; grind
      have hμ_in : InIdeal D a' (-r) (Zs.conj μ) := by
        unfold InIdeal
        refine ⟨0, ?_⟩
        simp only [Zs.conj, μ]
        grind
      -- Apply IH to (a', -r):
      rcases ih a' ha'_lt ha'_pos (-r) ha'_dvd with hres
      rcases hres with h1 | h2
      · rcases h1 with ⟨π', hnp', hdiv'⟩
        -- Subcase 1: |N π'| = a'
        rcases hdiv' (Zs.conj μ) hμ_in with ⟨τ, hτ⟩
        have hnp'_ne0 : Zs.norm π' ≠ 0 := by intro h0; rw [h0] at hnp'; omega
        have hnτ : (Zs.norm τ).natAbs = a := by
          have h1 := congrArg (fun x => (Zs.norm x).natAbs) hτ
          rw [Zs.norm_conj, hnorm_μ, Zs.norm_mul, Int.natAbs_mul, Int.natAbs_mul,
              Int.natAbs_natCast, hnp'] at h1
          exact Nat.eq_of_mul_eq_mul_left ha'_pos (by rw [Nat.mul_comm] at h1; exact h1.symm)
        have hnτ_ne0 : Zs.norm τ ≠ 0 := by intro h0; rw [h0] at hnτ; omega
        refine Or.inl ⟨Zs.conj τ, by rw [Zs.norm_conj]; exact hnτ, fun z hz => ?_⟩
        rcases hpull z hz with ⟨w, hw, hwin⟩
        rcases hdiv' w hwin with ⟨w', hw'⟩
        have hzt : z * τ = Zs.scale (a : Int) w' := by
          apply Zs.mul_left_cancel_of_norm_ne_zero hnp'_ne0
          calc π' * (z * τ) = z * (π' * τ) := by z_ring
            _ = z * Zs.conj μ := by rw [← hτ]
            _ = Zs.scale (a : Int) (π' * w') := by rw [hw, hw']
            _ = π' * Zs.scale (a : Int) w' := by rw [Zs.scale_mul_right]
        have hsign_τ : Zs.norm τ = (a : Int) ∨ Zs.norm τ = -(a : Int) := by
          rcases Int.natAbs_eq (Zs.norm τ) with hpos | hneg
          · left; omega
          · right; omega
        rcases hsign_τ with hpos | hneg
        · refine ⟨w', ?_⟩
          apply Zs.scale_cancel (by omega : (a : Int) ≠ 0)
          calc Zs.scale (a : Int) z = z * Zs.scale (Zs.norm τ) 1 := by rw [hpos, Zs.scale_mul_right, Zs.mul_one]
            _ = (z * τ) * Zs.conj τ := by rw [← Zs.mul_conj, Zs.mul_assoc]
            _ = Zs.scale (a : Int) w' * Zs.conj τ := by rw [hzt]
            _ = Zs.scale (a : Int) (Zs.conj τ * w') := by rw [Zs.scale_mul_left, Zs.mul_comm]
        · refine ⟨-w', ?_⟩
          apply Zs.scale_cancel (by omega : (a : Int) ≠ 0)
          calc Zs.scale (a : Int) z = Zs.scale (-1) (z * Zs.scale (Zs.norm τ) 1) := by
                rw [hneg, Zs.scale_mul_right, Zs.mul_one, Zs.scale_scale]; congr 1; omega
            _ = Zs.scale (-1) ((z * τ) * Zs.conj τ) := by rw [← Zs.mul_conj, Zs.mul_assoc]
            _ = Zs.scale (-1) (Zs.scale (a : Int) w' * Zs.conj τ) := by rw [hzt]
            _ = Zs.scale (a : Int) (Zs.conj τ * (-w')) := by z_ring
      · rcases h2 with ⟨π', hnp', hdiv'⟩
        -- Subcase 2: |N π'| = 2 a'
        rcases hdiv' (Zs.conj μ) hμ_in with ⟨τ, hτ⟩
        have hnp'_ne0 : Zs.norm π' ≠ 0 := by intro h0; rw [h0] at hnp'; omega
        have hnτ : (Zs.norm τ).natAbs = 2 * a := by
          have h1 := congrArg (fun x => (Zs.norm x).natAbs) hτ
          rw [Zs.norm_scale, Zs.norm_conj, hnorm_μ, Zs.norm_mul,
              Int.natAbs_mul (2 * 2), Int.natAbs_mul (a : Int),
              Int.natAbs_mul (Zs.norm π'), Int.natAbs_natCast, hnp'] at h1
          have h4 : ((2 * 2 : Int).natAbs) = 4 := by decide
          rw [h4] at h1
          have hmul : (2 * a') * (2 * a) = (2 * a') * (Zs.norm τ).natAbs := by
            have : 4 * (a * a') = (2 * a') * (2 * a) := by grind
            rw [← this]; exact h1
          exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * a') hmul).symm
        refine Or.inr ⟨Zs.conj τ, by rw [Zs.norm_conj]; exact hnτ, fun z hz => ?_⟩
        rcases hpull z hz with ⟨w, hw, hwin⟩
        rcases hdiv' w hwin with ⟨w', hw'⟩
        have hzt : z * τ = Zs.scale (a : Int) w' := by
          apply Zs.mul_left_cancel_of_norm_ne_zero hnp'_ne0
          calc π' * (z * τ) = z * (π' * τ) := by z_ring
            _ = z * Zs.scale 2 (Zs.conj μ) := by rw [← hτ]
            _ = Zs.scale 2 (z * Zs.conj μ) := by rw [Zs.scale_mul_right]
            _ = Zs.scale (a : Int) (Zs.scale 2 w) := by rw [hw, Zs.scale_scale, Zs.scale_scale]; congr 1; omega
            _ = Zs.scale (a : Int) (π' * w') := by rw [hw']
            _ = π' * Zs.scale (a : Int) w' := by rw [Zs.scale_mul_right]
        have hsign_τ : Zs.norm τ = 2 * (a : Int) ∨ Zs.norm τ = -(2 * (a : Int)) := by
          rcases Int.natAbs_eq (Zs.norm τ) with hpos | hneg
          · left; omega
          · right; omega
        rcases hsign_τ with hpos | hneg
        · refine ⟨w', ?_⟩
          apply Zs.scale_cancel (by omega : (a : Int) ≠ 0)
          calc Zs.scale (a : Int) (Zs.scale 2 z) = z * Zs.scale (Zs.norm τ) 1 := by
                rw [hpos, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one]; congr 1; omega
            _ = (z * τ) * Zs.conj τ := by rw [← Zs.mul_conj, Zs.mul_assoc]
            _ = Zs.scale (a : Int) w' * Zs.conj τ := by rw [hzt]
            _ = Zs.scale (a : Int) (Zs.conj τ * w') := by rw [Zs.scale_mul_left, Zs.mul_comm]
        · refine ⟨-w', ?_⟩
          apply Zs.scale_cancel (by omega : (a : Int) ≠ 0)
          calc Zs.scale (a : Int) (Zs.scale 2 z) = Zs.scale (-1) (z * Zs.scale (Zs.norm τ) 1) := by
                rw [hneg, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one, Zs.scale_scale]; congr 1; omega
            _ = Zs.scale (-1) ((z * τ) * Zs.conj τ) := by rw [← Zs.mul_conj, Zs.mul_assoc]
            _ = Zs.scale (-1) (Zs.scale (a : Int) w' * Zs.conj τ) := by rw [hzt]
            _ = Zs.scale (a : Int) (Zs.conj τ * (-w')) := by z_ring








end QR


open QR

/-! ## Part 2: The ring `Z[√58]`, base cases and norm lemmas -/

abbrev Z58 := QR.Zs 58

/-- `√58` as an element of `Z[√58]`. -/
def sqrt58 : Z58 := ⟨0, 1⟩

/-- Fundamental unit `ε = 99 + 13√58` of norm `-1`. -/
def eps58 : Z58 := ⟨99, 13⟩

/-- `ε⁻¹ = -99 + 13√58`. -/
def epsInv58 : Z58 := ⟨-99, 13⟩

local macro "zring" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, QR.Zs.add, QR.Zs.sub, QR.Zs.neg, QR.Zs.mul, QR.Zs.conj, QR.Zs.scale, QR.Zs.zero, QR.Zs.one] <;> grind))

local macro "z58" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, QR.Zs.add, QR.Zs.sub, QR.Zs.neg, QR.Zs.mul, QR.Zs.conj, QR.Zs.scale, QR.Zs.zero, QR.Zs.one, sqrt58, eps58, epsInv58] <;> grind))

theorem eps58_mul_inv : eps58 * epsInv58 = 1 := by decide
theorem epsInv58_mul : epsInv58 * eps58 = 1 := by decide
theorem norm_eps58 : Zs.norm eps58 = -1 := by decide
theorem norm_epsInv58 : Zs.norm epsInv58 = -1 := by decide
theorem conj_eps58 : Zs.conj eps58 = -epsInv58 := by decide

/-! ### Finite residue checks -/

private theorem roots29_check : ∀ r : Fin 29, (((r.val : Int) * r.val) % 29 = 0) →
    r.val = 0 := by decide

private theorem two_sq_fin : ∀ u : Fin 29,
    (2 * ((u.val : Int) * u.val)) % 29 ≠ 1 ∧ (2 * ((u.val : Int) * u.val)) % 29 ≠ 28 := by decide

/-! ### Elementary residue facts -/

/-- From `n ∣ x - y` one gets `x % n = y % n`. -/
theorem emod_eq_of_dvd_sub {n x y : Int} (h : n ∣ x - y) : x % n = y % n := by
  rcases h with ⟨k, hk⟩
  have hx : x = y + n * k := by omega
  rw [hx, Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]

/-- `58` is not an integer square. -/
theorem sq_ne_58 (r : Int) : r * r ≠ 58 := by
  intro h
  have hle : r.natAbs * r.natAbs = 58 := by
    have : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
    omega
  by_cases h8 : 8 ≤ r.natAbs
  · have := Nat.mul_le_mul h8 h8
    omega
  · have hc : r.natAbs = 0 ∨ r.natAbs = 1 ∨ r.natAbs = 2 ∨ r.natAbs = 3 ∨
        r.natAbs = 4 ∨ r.natAbs = 5 ∨ r.natAbs = 6 ∨ r.natAbs = 7 := by omega
    rcases hc with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] at hle <;> omega

theorem sq_mod4 (b : Int) : (b * b) % 4 = 0 ∨ (b * b) % 4 = 1 := by
  have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> (rw [Int.mul_emod, h]; decide)

theorem sq_mod5 (b : Int) : (b * b) % 5 = 0 ∨ (b * b) % 5 = 1 ∨ (b * b) % 5 = 4 := by
  have hr : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  rcases hr with h | h | h | h | h <;> (rw [Int.mul_emod, h]; decide)

/-! ### Base cases `a = 1, 2, 3, 6, 7` for the ideal reduction at `D = 58` -/

/-- `29` is prime for the purpose of squares: `29 ∣ x² → 29 ∣ x`. -/
theorem dvd29_of_sq {x : Int} (h : (29 : Int) ∣ x * x) : (29 : Int) ∣ x := by
  have hmod : (x * x) % 29 = 0 := by
    rcases h with ⟨k, hk⟩
    rw [hk, Int.mul_emod_right]
  have hred : (x * x) % 29 = ((x % 29) * (x % 29)) % 29 := by
    simp only [Int.mul_emod, Int.emod_emod]
  rw [hred] at hmod
  have hx0 : 0 ≤ x % 29 := Int.emod_nonneg x (by decide)
  have hx1 : x % 29 < 29 := Int.emod_lt_of_pos x (by decide)
  let u : Fin 29 := ⟨(x % 29).toNat, by omega⟩
  have hu : (u.val : Int) = x % 29 := by simp [u]; omega
  have hzero : (u.val : Int) * (u.val : Int) % 29 = 0 := by rw [hu]; exact hmod
  have hthis := roots29_check u hzero
  have hval : (u.val : Int) = 0 := by rw [hthis]; rfl
  rw [hu] at hval
  exact Int.dvd_of_emod_eq_zero hval

/-- `2` is a non-residue modulo `29`: `2 r² ≢ 1, -1 (mod 29)`. -/
theorem two_sq_mod29 (r : Int) : (2 * (r * r)) % 29 ≠ 1 ∧ (2 * (r * r)) % 29 ≠ 28 := by
  have hred : (2 * (r * r)) % 29 = (2 * ((r % 29) * (r % 29))) % 29 := by
    simp only [Int.mul_emod, Int.emod_emod]
  rw [hred]
  have hr0 : 0 ≤ r % 29 := Int.emod_nonneg r (by decide)
  have hr1 : r % 29 < 29 := Int.emod_lt_of_pos r (by decide)
  let u : Fin 29 := ⟨(r % 29).toNat, by omega⟩
  have hu : (u.val : Int) = r % 29 := by simp [u]; omega
  have h := two_sq_fin u
  rw [hu] at h
  exact h

/-! ### `x² - 58 y² = ±29` is impossible -/

theorem norm_ne_pm_29 (x : Z58) : Zs.norm x ≠ 29 ∧ Zs.norm x ≠ -29 := by
  constructor
  · intro h
    have h29 : (29 : Int) ∣ x.a * x.a := by
      refine ⟨2 * (x.b * x.b) + 1, ?_⟩
      unfold Zs.norm at h
      grind
    rcases dvd29_of_sq h29 with ⟨k, hk⟩
    have hb : (2 * (x.b * x.b)) % 29 = 28 := by
      have h1 : x.a * x.a - 58 * (x.b * x.b) = 29 := h
      rw [hk] at h1
      have h2 : 29 * (29 * (k * k) - 2 * (x.b * x.b)) = 29 := by grind
      have h3 : 29 * (k * k) - 2 * (x.b * x.b) = 1 := by omega
      have h4 : 2 * (x.b * x.b) = 29 * (k * k) - 1 := by omega
      rw [h4, Int.sub_emod, Int.mul_emod_right]
      decide
    exact (two_sq_mod29 x.b).2 hb
  · intro h
    have h29 : (29 : Int) ∣ x.a * x.a := by
      refine ⟨2 * (x.b * x.b) - 1, ?_⟩
      unfold Zs.norm at h
      grind
    rcases dvd29_of_sq h29 with ⟨k, hk⟩
    have hb : (2 * (x.b * x.b)) % 29 = 1 := by
      have h1 : x.a * x.a - 58 * (x.b * x.b) = -29 := h
      rw [hk] at h1
      have h2 : 29 * (29 * (k * k) - 2 * (x.b * x.b)) = -29 := by grind
      have h3 : 29 * (k * k) - 2 * (x.b * x.b) = -1 := by omega
      have h4 : 2 * (x.b * x.b) = 29 * (k * k) + 1 := by omega
      rw [h4, Int.add_emod, Int.mul_emod_right]
      decide
    exact (two_sq_mod29 x.b).1 hb

/-! ### Splitting lemmas for norms `±232` and `±58` -/

/-- `N(x) = ±232` forces `x = 2y` with `N(y) = ±58`. -/
theorem split_232 (x : Z58) (h : Zs.norm x = 232 ∨ Zs.norm x = -232) :
    ∃ y : Z58, x = Zs.scale 2 y ∧ (Zs.norm y = 58 ∨ Zs.norm y = -58) := by
  have h2x : (2 : Int) ∣ x.a := by
    apply (two_dvd_norm_iff (D := 58) (by decide : (2 : Int) ∣ 58) x).mp
    rcases h with h | h
    · rw [h]; exact ⟨116, by decide⟩
    · rw [h]; exact ⟨-116, by decide⟩
  rcases h2x with ⟨xa, hxa⟩
  have h2b : (2 : Int) ∣ x.b := by
    have hmod : (x.b * x.b) % 2 = 0 := by
      have h1 : 29 * (x.b * x.b) = 2 * (xa * xa) - 116 ∨ 29 * (x.b * x.b) = 2 * (xa * xa) + 116 := by
        rcases h with h | h <;> unfold Zs.norm at h <;> rw [hxa] at h
        · left; grind
        · right; grind
      rcases h1 with h1 | h1
      · have : x.b * x.b = 2 * (xa * xa - 58 - 14 * (x.b * x.b)) := by omega
        rw [this]; exact Int.mul_emod_right 2 _
      · have : x.b * x.b = 2 * (xa * xa + 58 - 14 * (x.b * x.b)) := by omega
        rw [this]; exact Int.mul_emod_right 2 _
    have hr : x.b % 2 = 0 ∨ x.b % 2 = 1 := by omega
    rcases hr with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · exfalso
      have : (x.b * x.b) % 2 = 1 := by rw [Int.mul_emod, h1]; decide
      omega
  rcases h2b with ⟨xb, hxb⟩
  refine ⟨(⟨xa, xb⟩ : Z58), ?_, ?_⟩
  · ext
    · simp only [QR.Zs.scale]; exact hxa
    · simp only [QR.Zs.scale]; exact hxb
  · have h4 : 4 * Zs.norm (⟨xa, xb⟩ : Z58) = 232 ∨ 4 * Zs.norm (⟨xa, xb⟩ : Z58) = -232 := by
      rcases h with h | h <;> unfold Zs.norm at h ⊢ <;> rw [hxa, hxb] at h
      · left; grind
      · right; grind
    rcases h4 with h4 | h4
    · left; omega
    · right; omega

/-- `N(x) = ±58` forces `x = √58 · u` with `|N(u)| = 1`. -/
theorem split_58 (x : Z58) (h : Zs.norm x = 58 ∨ Zs.norm x = -58) :
    ∃ u : Z58, x = sqrt58 * u ∧ (Zs.norm u = 1 ∨ Zs.norm u = -1) := by
  have h2x : (2 : Int) ∣ x.a := by
    apply (two_dvd_norm_iff (D := 58) (by decide : (2 : Int) ∣ 58) x).mp
    rcases h with h | h
    · rw [h]; exact ⟨29, by decide⟩
    · rw [h]; exact ⟨-29, by decide⟩
  have h29x : (29 : Int) ∣ x.a := by
    apply dvd29_of_sq
    rcases h with h | h
    · refine ⟨2 * (1 + x.b * x.b), ?_⟩
      unfold Zs.norm at h; grind
    · refine ⟨2 * (x.b * x.b - 1), ?_⟩
      unfold Zs.norm at h; grind
  rcases h2x with ⟨k2, hk2⟩
  rcases h29x with ⟨k29, hk29⟩
  have h2k : (2 : Int) ∣ k29 := by
    refine ⟨k2 - 14 * k29, ?_⟩
    omega
  rcases h2k with ⟨c, hc⟩
  have hxa : x.a = 58 * c := by omega
  refine ⟨(⟨x.b, c⟩ : Z58), ?_, ?_⟩
  · ext
    · simp only [sqrt58, HMul.hMul, Mul.mul, QR.Zs.mul]; grind
    · simp only [sqrt58, HMul.hMul, Mul.mul, QR.Zs.mul]; grind
  · rcases h with h | h <;> unfold Zs.norm at h ⊢ <;> rw [hxa] at h
    · right; grind
    · left; grind


/-! ## Part 3: Divisibility helpers, base cases and `inIdeal_gen` at `D = 58` -/

/-- If `π, z ∈ I(a,b)` and `a ∣ b² - D`, then `a` divides both coordinates of
    `z * conj π`. -/
theorem mem_conj_mul_scale {D : Int} {A : Nat} {b : Int} (hD : (A : Int) ∣ (b * b - D))
    {π z : QR.Zs D} (hπ : InIdeal D A b π) (hz : InIdeal D A b z) :
    ∃ q : QR.Zs D, z * Zs.conj π = Zs.scale (A : Int) q := by
  rcases hD with ⟨t, ht⟩
  rcases hπ with ⟨k, hk⟩
  rcases hz with ⟨m, hm⟩
  have hpa : π.a = b * π.b + (A : Int) * k := by omega
  have hza : z.a = b * z.b + (A : Int) * m := by omega
  have hb2 : b * b = D + (A : Int) * t := by omega
  refine ⟨⟨t * z.b * π.b + b * z.b * k + b * π.b * m + (A : Int) * m * k,
    z.b * k - m * π.b⟩, ?_⟩
  ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj, Zs.scale] <;> rw [hza, hpa] <;> grind

/-- If `π, z ∈ I(a,b)`, `a ∣ b² - D` and `N(π) = ±a`, then `π ∣ z`. -/
theorem dvd_of_inIdeal_norm {D : Int} {A : Nat} {b : Int} (hD : (A : Int) ∣ (b * b - D))
    (hA : 0 < A) {π z : QR.Zs D} (hπ : InIdeal D A b π) (hz : InIdeal D A b z)
    (hn : Zs.norm π = (A : Int) ∨ Zs.norm π = -(A : Int)) : Zs.Dvd π z := by
  rcases mem_conj_mul_scale hD hπ hz with ⟨q, hq⟩
  have hn0 : Zs.norm π ≠ 0 := by rcases hn with h | h <;> omega
  rw [Zs.dvd_iff_scale_dvd hn0]
  rcases hn with h | h
  · exact ⟨q, by rw [h]; exact hq⟩
  · refine ⟨-q, ?_⟩
    have hsc : Zs.scale (-(A : Int)) (-q) = Zs.scale (A : Int) q := by zring
    rw [h, hsc]
    exact hq

/-- If `π, z ∈ I(a,b)`, `a ∣ b² - D` and `N(π) = ±2a`, then `π ∣ 2z`. -/
theorem dvd_scale_two_of_inIdeal_norm {D : Int} {A : Nat} {b : Int} (hD : (A : Int) ∣ (b * b - D))
    (hA : 0 < A) {π z : QR.Zs D} (hπ : InIdeal D A b π) (hz : InIdeal D A b z)
    (hn : Zs.norm π = 2 * (A : Int) ∨ Zs.norm π = -(2 * (A : Int))) :
    Zs.Dvd π (Zs.scale 2 z) := by
  rcases mem_conj_mul_scale hD hπ hz with ⟨q, hq⟩
  have hn0 : Zs.norm π ≠ 0 := by rcases hn with h | h <;> omega
  rw [Zs.dvd_iff_scale_dvd hn0]
  have h2 : Zs.scale 2 z * Zs.conj π = Zs.scale (2 * (A : Int)) q := by
    rw [Zs.scale_mul_left, hq, Zs.scale_scale]
  rcases hn with h | h
  · exact ⟨q, by rw [h]; exact h2⟩
  · refine ⟨-q, ?_⟩
    have hsc : Zs.scale (-(2 * (A : Int))) (-q) = Zs.scale (2 * (A : Int)) q := by zring
    rw [h, hsc]
    exact h2

/-! ### Base cases `a = 1, 2, 3, 6, 7`; `a = 4, 5` are impossible -/

theorem inIdeal_base58 : ∀ a : Nat, 0 < a → a < 8 → ∀ b : Int, (a : Int) ∣ (b * b - 58) →
    (∃ π : Z58, (Zs.norm π).natAbs = a ∧ ∀ z : Z58, InIdeal 58 a b z → Zs.Dvd π z) ∨
    (∃ π : Z58, (Zs.norm π).natAbs = 2 * a ∧
      ∀ z : Z58, InIdeal 58 a b z → Zs.Dvd π (Zs.scale 2 z)) := by
  intro a ha ha8 b hb
  have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- a = 1
    refine Or.inl ⟨(1 : Z58), ?_, ?_⟩
    · decide
    · intro z _
      exact ⟨z, (Zs.one_mul z).symm⟩
  · -- a = 2
    have hπin : InIdeal 58 2 b (⟨2, 0⟩ : Z58) := by
      apply Int.dvd_of_emod_eq_zero
      show (2 - b * 0) % 2 = 0
      rw [show 2 - b * 0 = 2 by omega]; decide
    refine Or.inr ⟨(⟨2, 0⟩ : Z58), ?_, ?_⟩
    · decide
    · intro z hz
      exact dvd_scale_two_of_inIdeal_norm hb (by omega) hπin hz (Or.inl (by decide))
  · -- a = 3
    have hsq0 : (b * b) % 3 = 58 % 3 := emod_eq_of_dvd_sub hb
    have hsq : (b * b) % 3 = 1 := by rw [hsq0]; decide
    have hb3 : b % 3 = 1 ∨ b % 3 = 2 := by
      have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hr with h | h | h
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exact Or.inl h
      · exact Or.inr h
    rcases hb3 with hb1 | hb2
    · refine Or.inr ⟨(⟨8, -1⟩ : Z58), ?_, ?_⟩
      · decide
      · intro z hz
        refine dvd_scale_two_of_inIdeal_norm hb (by omega) ?_ hz (Or.inl (by decide))
        apply Int.dvd_of_emod_eq_zero
        show (8 - b * (-1)) % 3 = 0
        rw [show 8 - b * (-1) = 8 + b by grind, Int.add_emod, hb1]; decide
    · refine Or.inr ⟨(⟨8, 1⟩ : Z58), ?_, ?_⟩
      · decide
      · intro z hz
        refine dvd_scale_two_of_inIdeal_norm hb (by omega) ?_ hz (Or.inl (by decide))
        apply Int.dvd_of_emod_eq_zero
        show (8 - b * 1) % 3 = 0
        rw [show 8 - b * 1 = 8 - b by omega, Int.sub_emod, hb2]; decide
  · -- a = 4 : 4 ∣ b² - 58, but b² ≡ 0,1 (mod 4) and 58 ≡ 2 (mod 4)
    exfalso
    have hsq0 : (b * b) % 4 = 58 % 4 := emod_eq_of_dvd_sub hb
    have hsq : (b * b) % 4 = 2 := by rw [hsq0]; decide
    have h4 := sq_mod4 b
    omega
  · -- a = 5 : 5 ∣ b² - 58, but b² ≡ 0,1,4 (mod 5) and 58 ≡ 3 (mod 5)
    exfalso
    have hsq0 : (b * b) % 5 = 58 % 5 := emod_eq_of_dvd_sub hb
    have hsq : (b * b) % 5 = 3 := by rw [hsq0]; decide
    have h5 := sq_mod5 b
    omega
  · -- a = 6
    have hsq0 : (b * b) % 6 = 58 % 6 := emod_eq_of_dvd_sub hb
    have hsq : (b * b) % 6 = 4 := by rw [hsq0]; decide
    have hb6 : b % 6 = 2 ∨ b % 6 = 4 := by
      have hr : b % 6 = 0 ∨ b % 6 = 1 ∨ b % 6 = 2 ∨ b % 6 = 3 ∨ b % 6 = 4 ∨ b % 6 = 5 := by omega
      rcases hr with h | h | h | h | h | h
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exact Or.inl h
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exact Or.inr h
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
    rcases hb6 with hb2 | hb4
    · refine Or.inl ⟨(⟨8, 1⟩ : Z58), ?_, ?_⟩
      · decide
      · intro z hz
        refine dvd_of_inIdeal_norm hb (by omega) ?_ hz (Or.inl (by decide))
        apply Int.dvd_of_emod_eq_zero
        show (8 - b * 1) % 6 = 0
        rw [show 8 - b * 1 = 8 - b by omega, Int.sub_emod, hb2]; decide
    · refine Or.inl ⟨(⟨8, -1⟩ : Z58), ?_, ?_⟩
      · decide
      · intro z hz
        refine dvd_of_inIdeal_norm hb (by omega) ?_ hz (Or.inl (by decide))
        apply Int.dvd_of_emod_eq_zero
        show (8 - b * (-1)) % 6 = 0
        rw [show 8 - b * (-1) = 8 + b by grind, Int.add_emod, hb4]; decide
  · -- a = 7
    have hsq0 : (b * b) % 7 = 58 % 7 := emod_eq_of_dvd_sub hb
    have hsq : (b * b) % 7 = 2 := by rw [hsq0]; decide
    have hb7 : b % 7 = 3 ∨ b % 7 = 4 := by
      have hr : b % 7 = 0 ∨ b % 7 = 1 ∨ b % 7 = 2 ∨ b % 7 = 3 ∨ b % 7 = 4 ∨ b % 7 = 5 ∨ b % 7 = 6 := by omega
      rcases hr with h | h | h | h | h | h | h
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
    rcases hb7 with hb3 | hb4
    · refine Or.inl ⟨(⟨15, -2⟩ : Z58), ?_, ?_⟩
      · decide
      · intro z hz
        refine dvd_of_inIdeal_norm hb (by omega) ?_ hz (Or.inr (by decide))
        apply Int.dvd_of_emod_eq_zero
        show (15 - b * (-2)) % 7 = 0
        rw [show 15 - b * (-2) = 15 + 2 * b by grind, Int.add_emod, Int.mul_emod, hb3]; decide
    · refine Or.inl ⟨(⟨15, 2⟩ : Z58), ?_, ?_⟩
      · decide
      · intro z hz
        refine dvd_of_inIdeal_norm hb (by omega) ?_ hz (Or.inr (by decide))
        apply Int.dvd_of_emod_eq_zero
        show (15 - b * 2) % 7 = 0
        rw [show 15 - b * 2 = 15 - 2 * b by omega, Int.sub_emod, Int.mul_emod, hb4]; decide

/-! ### Smallness for `a ≥ 8` -/

theorem inIdeal_small58 : ∀ a : Nat, 8 ≤ a → ∀ b : Int, (a : Int) ∣ (b * b - 58) → ∀ r : Int,
    (a : Int) ∣ (b - r) → 2 * r.natAbs ≤ a → ∀ q : Int, r * r - 58 = (a : Int) * q →
      0 < q.natAbs ∧ q.natAbs < a := by
  intro a ha b _hb r _hbr hrle q hq
  have hr_lt : r.natAbs < a := by omega
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, Int.mul_zero] at hq; exact sq_ne_58 r (by omega)
  have hqpos : 0 < q.natAbs := Nat.pos_of_ne_zero (by intro h; exact hq_ne (Int.natAbs_eq_zero.mp h))
  refine ⟨hqpos, ?_⟩
  have h1 : a * q.natAbs = (r * r - 58).natAbs := by
    have h := congrArg Int.natAbs hq
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    exact h.symm
  have h64 : 64 ≤ a * a := by
    have h := Nat.mul_le_mul ha ha
    omega
  have hlt : a * q.natAbs < a * a := by
    rw [h1]
    by_cases hcase : r * r ≤ 58
    · have hna : ((r * r - 58).natAbs : Int) = 58 - r * r := by
        rw [Int.ofNat_natAbs_of_nonpos (by omega : r * r - 58 ≤ 0)]; omega
      have hr2 : 0 ≤ r * r := by
        have h := Int.natAbs_mul_self (a := r); omega
      have h : ((r * r - 58).natAbs : Int) < ((a * a : Nat) : Int) := by omega
      exact Int.ofNat_lt.mp h
    · have hna : ((r * r - 58).natAbs : Int) = r * r - 58 := by
        rw [Int.natAbs_of_nonneg (by omega : 0 ≤ r * r - 58)]
      have hr2lt : r * r < ((a * a : Nat) : Int) := by
        have h := Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt hr_lt) hr_lt (by omega : 0 < a)
        have h2 : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
        have h3 : ((a * a : Nat) : Int) = (a : Int) * (a : Int) := by simp
        omega
      have h : ((r * r - 58).natAbs : Int) < ((a * a : Nat) : Int) := by omega
      exact Int.ofNat_lt.mp h
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- **Class-number-2 ideal reduction at `D = 58`**: for every `a ≥ 1` and
    `X` with `a ∣ X² - 58`, there is `π ∈ Z[√58]` with `|N π| = a` dividing
    every `z ∈ I(a, X)`, or `|N π| = 2a` dividing `2z` for every `z ∈ I(a, X)`. -/
theorem inIdeal_gen58 : ∀ (a : Nat), 0 < a → ∀ b : Int, (a : Int) ∣ (b * b - 58) →
    (∃ π : Z58, (Zs.norm π).natAbs = a ∧ ∀ z : Z58, InIdeal 58 a b z → Zs.Dvd π z) ∨
    (∃ π : Z58, (Zs.norm π).natAbs = 2 * a ∧
      ∀ z : Z58, InIdeal 58 a b z → Zs.Dvd π (Zs.scale 2 z)) :=
  inIdeal_gen 58 8 inIdeal_base58 inIdeal_small58


/-! ## Part 4: Extraction of the descent relation for norm `±29 a³` -/

/-- `(A·d) ∣ g` gives `A ∣ e` from `n q = d e` and `(A·d) ∣ n`. -/
private theorem dvd_of_scaled {A d e n q : Int} (hd : 0 < d)
    (h : n * q = d * e) (hn : (A * d) ∣ n) : (A : Int) ∣ e := by
  rcases hn with ⟨t, ht⟩
  have h1 : d * (A * t * q) = d * e := by rw [← h, ht]; grind
  have h2 : A * t * q = e := Int.eq_of_mul_eq_mul_left (by omega : d ≠ 0) h1
  refine ⟨t * q, ?_⟩
  rw [← h2]; grind

/-- Norm bookkeeping for the factorization `scale m β = ρ γ`:
    `m · N(β) · (conj ρ).b = N(ρ) · (γ conj β).b`. -/
private theorem factor_scale_b {m : Int} {ρ γ β : Z58} (h : Zs.scale m β = ρ * γ) :
    m * Zs.norm β * (Zs.conj ρ).b = Zs.norm ρ * (γ * Zs.conj β).b := by
  have h1 : Zs.conj ρ * (Zs.scale m β * Zs.conj β) = Zs.conj ρ * ((ρ * γ) * Zs.conj β) := by
    rw [h]
  have h2 : Zs.conj ρ * (Zs.scale m β * Zs.conj β) = Zs.scale (m * Zs.norm β) (Zs.conj ρ) := by
    rw [Zs.scale_mul_left, Zs.mul_conj, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one]
  have h3 : Zs.conj ρ * ((ρ * γ) * Zs.conj β) = Zs.scale (Zs.norm ρ) (γ * Zs.conj β) := by
    calc Zs.conj ρ * ((ρ * γ) * Zs.conj β)
        = (Zs.conj ρ * ρ) * (γ * Zs.conj β) := by zring
      _ = Zs.scale (Zs.norm ρ) 1 * (γ * Zs.conj β) := by rw [Zs.conj_mul_self]
      _ = Zs.scale (Zs.norm ρ) (γ * Zs.conj β) := by rw [Zs.scale_mul_left, Zs.one_mul]
  have hb := congrArg Zs.b h1
  rw [h2, h3] at hb
  simpa only [Zs.scale] using hb

/-- One extraction step: if `scale m β = ρ γ` with `N(ρ) = ±m d` and `(A d) ∣ N(β)`,
    then `γ ∈ I(A, X)` (using `A | β.b k → A | k`). -/
private theorem inIdeal_of_scaled_factor {A : Nat} {X : Int} {m d : Int} {ρ γ β : Z58}
    (hd : 0 < d) (hm : m ≠ 0)
    (hβin : InIdeal 58 A X β)
    (hρ : Zs.scale m β = ρ * γ)
    (hρnorm : Zs.norm ρ = m * d ∨ Zs.norm ρ = -(m * d))
    (hAd : (A : Int) * d ∣ Zs.norm β)
    (hcancel : ∀ k : Int, (A : Int) ∣ β.b * k → (A : Int) ∣ k) :
    InIdeal 58 A X γ := by
  have hAe := factor_scale_b hρ
  have he : Zs.norm β * (Zs.conj ρ).b = d * (γ * Zs.conj β).b ∨
      Zs.norm β * (Zs.conj ρ).b = d * (-(γ * Zs.conj β).b) := by
    rcases hρnorm with hr | hr
    · left
      have h' : m * (Zs.norm β * (Zs.conj ρ).b) = m * (d * (γ * Zs.conj β).b) := by
        calc m * (Zs.norm β * (Zs.conj ρ).b) = m * Zs.norm β * (Zs.conj ρ).b := by grind
          _ = Zs.norm ρ * (γ * Zs.conj β).b := hAe
          _ = m * d * (γ * Zs.conj β).b := by rw [hr]
          _ = m * (d * (γ * Zs.conj β).b) := by grind
      exact Int.eq_of_mul_eq_mul_left hm h'
    · right
      have h' : m * (Zs.norm β * (Zs.conj ρ).b) = m * (d * (-(γ * Zs.conj β).b)) := by
        calc m * (Zs.norm β * (Zs.conj ρ).b) = m * Zs.norm β * (Zs.conj ρ).b := by grind
          _ = Zs.norm ρ * (γ * Zs.conj β).b := hAe
          _ = -(m * d) * (γ * Zs.conj β).b := by rw [hr]
          _ = m * (d * (-(γ * Zs.conj β).b)) := by grind
      exact Int.eq_of_mul_eq_mul_left hm h'
  have hdiv_e : (A : Int) ∣ (γ * Zs.conj β).b := by
    rcases he with he | he
    · exact dvd_of_scaled hd he hAd
    · rcases dvd_of_scaled hd he hAd with ⟨w, hw⟩
      exact ⟨-w, by grind⟩
  rcases hβin with ⟨m0, hm0⟩
  have hbe : β.a = X * β.b + (A : Int) * m0 := by omega
  have hee : (γ * Zs.conj β).b = -(β.b * (γ.a - X * γ.b)) + (A : Int) * m0 * γ.b := by
    simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj]; rw [hbe]; grind
  have hprod : (A : Int) ∣ β.b * (γ.a - X * γ.b) := by
    rcases hdiv_e with ⟨w, hw⟩
    refine ⟨-w + m0 * γ.b, ?_⟩
    rw [hw] at hee; grind
  rcases hcancel (γ.a - X * γ.b) hprod with ⟨w, hw⟩
  exact ⟨w, hw⟩

/-- `A²` and `A³` both divide `N(β) = ±29 A³`. -/
private theorem normβ_div (A : Nat) (β : Z58)
    (hβnorm : Zs.norm β = 29 * (A : Int) ^ 3 ∨ Zs.norm β = -(29 * (A : Int) ^ 3)) :
    ((A : Int) * (A : Int)) ∣ Zs.norm β ∧
      ((A : Int) * ((A : Int) * (A : Int))) ∣ Zs.norm β := by
  constructor
  · rcases hβnorm with h | h
    · refine ⟨29 * (A : Int), ?_⟩; rw [h]; grind
    · refine ⟨-29 * (A : Int), ?_⟩; rw [h]; grind
  · rcases hβnorm with h | h
    · refine ⟨29, ?_⟩; rw [h]; grind
    · refine ⟨-29, ?_⟩; rw [h]; grind

/-- **Extraction lemma**: if `β ∈ I(A, X)`, `N(β) = ±29 A³` and the coordinates of
    `β` are coprime, then `4 β = π³ √58 u` for some `π ∈ Z[√58]` and unit
    `u` (`N(u) = ±1`). -/
theorem extract29 (A : Nat) (hA : 0 < A) (X : Int) (hI : (A : Int) ∣ (X * X - 58))
    (β : Z58) (hβin : InIdeal 58 A X β)
    (hβnorm : Zs.norm β = 29 * (A : Int) ^ 3 ∨ Zs.norm β = -(29 * (A : Int) ^ 3))
    (hcop : ∃ u v : Int, u * β.b + v * β.a = 1) :
    ∃ (u π : Z58), (Zs.norm u = 1 ∨ Zs.norm u = -1) ∧
      Zs.scale 4 β = π ^ 3 * sqrt58 * u := by
  have hA_ne0 : (A : Int) ≠ 0 := by omega
  have hdvd_cancel : ∀ k : Int, (A : Int) ∣ β.b * k → (A : Int) ∣ k := by
    intro k hk
    rcases hcop with ⟨u0, v0, huv⟩
    rcases hβin with ⟨m, hm⟩
    have hpa : β.a = X * β.b + (A : Int) * m := by omega
    rcases hk with ⟨t, ht⟩
    refine ⟨(u0 + v0 * X) * t + v0 * m * k, ?_⟩
    grind
  rcases inIdeal_gen58 A hA X hI with ⟨π, hπabs, hdiv⟩ | ⟨π, hπabs, hdiv⟩
  · -- Case 1: `|N π| = A`
    exfalso
    have hπsign : Zs.norm π = (A : Int) ∨ Zs.norm π = -(A : Int) := by
      rcases Int.natAbs_eq (Zs.norm π) with h | h
      · left; rw [h, hπabs]
      · right; rw [h, hπabs]
    rcases hdiv β hβin with ⟨β1, hβ1⟩
    have hβ1in : InIdeal 58 A X β1 :=
      inIdeal_of_scaled_factor (A := A) (X := X) (m := 1) (d := (A : Int)) (ρ := π) (γ := β1)
        (β := β) (by omega) (by decide) hβin
        (by rw [Zs.scale_one]; exact hβ1)
        (by rcases hπsign with h | h
            · left; simpa using h
            · right; simpa using h)
        (normβ_div A β hβnorm).1 hdvd_cancel
    rcases hdiv β1 hβ1in with ⟨β2, hβ2⟩
    have hπsqnorm : Zs.norm (π * π) = (A : Int) * (A : Int) := by
      rw [Zs.norm_mul]
      rcases hπsign with h | h <;> rw [h] <;> grind
    have hβ2in : InIdeal 58 A X β2 :=
      inIdeal_of_scaled_factor (A := A) (X := X) (m := 1) (d := (A : Int) * (A : Int))
        (ρ := π * π) (γ := β2) (β := β) (by
          have h := Nat.mul_pos hA hA
          have h' : ((A * A : Nat) : Int) = (A : Int) * (A : Int) := by push_cast; rfl
          rw [← h']; exact_mod_cast h)
        (by decide) hβin
        (by rw [Zs.scale_one, hβ1, hβ2]; zring)
        (by left; rw [hπsqnorm, Int.one_mul])
        (normβ_div A β hβnorm).2 hdvd_cancel
    rcases hdiv β2 hβ2in with ⟨β3, hβ3⟩
    have hβeq : β = π * (π * (π * β3)) := by rw [hβ1, hβ2, hβ3]
    have hnorm3 : Zs.norm β3 = 29 ∨ Zs.norm β3 = -29 := by
      have h1 := congrArg Zs.norm hβeq
      rw [Zs.norm_mul, Zs.norm_mul, Zs.norm_mul] at h1
      have hA3ne0 : (A : Int) * (A : Int) * (A : Int) ≠ 0 := by
        exact Int.mul_ne_zero (Int.mul_ne_zero hA_ne0 hA_ne0) hA_ne0
      rcases hβnorm with hbn | hbn <;> rw [hbn] at h1
      · rcases hπsign with hp | hn
        · rw [hp] at h1
          left
          refine Int.eq_of_mul_eq_mul_left hA3ne0 ?_
          grind
        · rw [hn] at h1
          right
          refine Int.eq_of_mul_eq_mul_left hA3ne0 ?_
          grind
      · rcases hπsign with hp | hn
        · rw [hp] at h1
          right
          refine Int.eq_of_mul_eq_mul_left hA3ne0 ?_
          grind
        · rw [hn] at h1
          left
          refine Int.eq_of_mul_eq_mul_left hA3ne0 ?_
          grind
    rcases hnorm3 with h3 | h3
    · exact (norm_ne_pm_29 β3).1 h3
    · exact (norm_ne_pm_29 β3).2 h3
  · -- Case 2: `|N π| = 2A`
    have hπsign : Zs.norm π = 2 * (A : Int) ∨ Zs.norm π = -(2 * (A : Int)) := by
      rcases Int.natAbs_eq (Zs.norm π) with h | h
      · left; rw [h, hπabs]; omega
      · right; rw [h, hπabs]; omega
    rcases hdiv β hβin with ⟨β1, hβ1⟩
    have hβ1in : InIdeal 58 A X β1 :=
      inIdeal_of_scaled_factor (A := A) (X := X) (m := 2) (d := (A : Int)) (ρ := π) (γ := β1)
        (β := β) (by omega) (by decide) hβin hβ1
        (by rcases hπsign with h | h
            · left; simpa using h
            · right; simpa using h)
        (normβ_div A β hβnorm).1 hdvd_cancel
    rcases hdiv β1 hβ1in with ⟨β2, hβ2⟩
    have hπsqnorm : Zs.norm (π * π) = 4 * ((A : Int) * (A : Int)) := by
      rw [Zs.norm_mul]
      rcases hπsign with h | h <;> rw [h] <;> grind
    have h4β : Zs.scale 4 β = (π * π) * β2 := by
      calc Zs.scale 4 β = Zs.scale 2 (Zs.scale 2 β) := by rw [Zs.scale_scale]; congr 1
        _ = Zs.scale 2 (π * β1) := by rw [hβ1]
        _ = π * Zs.scale 2 β1 := by rw [Zs.scale_mul_right]
        _ = π * (π * β2) := by rw [hβ2]
        _ = (π * π) * β2 := by zring
    have hβ2in : InIdeal 58 A X β2 :=
      inIdeal_of_scaled_factor (A := A) (X := X) (m := 4) (d := (A : Int) * (A : Int))
        (ρ := π * π) (γ := β2) (β := β) (by
          have h := Nat.mul_pos hA hA
          have h' : ((A * A : Nat) : Int) = (A : Int) * (A : Int) := by push_cast; rfl
          rw [← h']; exact_mod_cast h)
        (by decide) hβin h4β
        (by left; exact hπsqnorm)
        (normβ_div A β hβnorm).2 hdvd_cancel
    rcases hdiv β2 hβ2in with ⟨β3, hβ3⟩
    have h8β : Zs.scale 8 β = π ^ 3 * β3 := by
      calc Zs.scale 8 β = Zs.scale 2 (Zs.scale 4 β) := by rw [Zs.scale_scale]; congr 1
        _ = Zs.scale 2 ((π * π) * β2) := by rw [h4β]
        _ = (π * π) * Zs.scale 2 β2 := by rw [Zs.scale_mul_right]
        _ = (π * π) * (π * β3) := by rw [hβ3]
        _ = π ^ 3 * β3 := by rw [Zs.cube_eq]; zring
    have hfac8 : (8 : Int) * (A : Int) * (A : Int) * (A : Int) ≠ 0 := by
      exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (by decide) hA_ne0) hA_ne0) hA_ne0
    have hnorm3 : Zs.norm β3 = 232 ∨ Zs.norm β3 = -232 := by
      have h1 := congrArg Zs.norm h8β
      rw [Zs.norm_scale, Zs.norm_mul, Zs.norm_cube] at h1
      rcases hβnorm with hbn | hbn <;> rw [hbn] at h1
      · rcases hπsign with hp | hn
        · rw [hp] at h1
          left
          refine Int.eq_of_mul_eq_mul_left hfac8 ?_
          grind
        · rw [hn] at h1
          right
          refine Int.eq_of_mul_eq_mul_left hfac8 ?_
          grind
      · rcases hπsign with hp | hn
        · rw [hp] at h1
          right
          refine Int.eq_of_mul_eq_mul_left hfac8 ?_
          grind
        · rw [hn] at h1
          left
          refine Int.eq_of_mul_eq_mul_left hfac8 ?_
          grind
    rcases split_232 β3 hnorm3 with ⟨β4, hβ3eq, hnorm4⟩
    rcases split_58 β4 hnorm4 with ⟨u, hβ4eq, hnormu⟩
    have h4β' : Zs.scale 4 β = π ^ 3 * β4 := by
      apply Zs.scale_cancel (by decide : (2 : Int) ≠ 0)
      calc Zs.scale 2 (Zs.scale 4 β) = Zs.scale 8 β := by rw [Zs.scale_scale]; congr 1
        _ = π ^ 3 * β3 := h8β
        _ = π ^ 3 * Zs.scale 2 β4 := by rw [hβ3eq]
        _ = Zs.scale 2 (π ^ 3 * β4) := by rw [Zs.scale_mul_right]
    refine ⟨u, π, hnormu, ?_⟩
    rw [h4β', hβ4eq]
    zring


/-! ## Part 5: Unit descent modulo cubes in `Z[√58]` -/

open QR.Zs

inductive UnitCoset where
  | one
  | eps
  | eps2
  deriving DecidableEq

/-- The three coset representatives `1, ε, ε²`. -/
def UnitCoset.toZ58 : UnitCoset → Z58
  | .one => 1
  | .eps => eps58
  | .eps2 => eps58 * eps58

private theorem unit_abs_eq {u : Z58} (hu : norm u = 1 ∨ norm u = -1) :
    u.a * u.a = 58 * (u.b * u.b) + 1 ∨ u.a * u.a = 58 * (u.b * u.b) - 1 := by
  unfold norm at hu
  rcases hu with h | h
  · left; omega
  · right; omega

private theorem unit_b_zero {u : Z58} (hu : norm u = 1 ∨ norm u = -1) (hb : u.b = 0) :
    u = 1 ∨ u = -1 := by
  have h := unit_abs_eq hu
  rw [hb] at h
  have hsq : u.a * u.a = 1 := by
    rcases h with h | h
    · simpa using h
    · have : 0 ≤ u.a * u.a := by
        have := Int.natAbs_mul_self (a := u.a); omega
      omega
  have ha1 : u.a.natAbs * u.a.natAbs = 1 := by
    have : ((u.a.natAbs * u.a.natAbs : Nat) : Int) = u.a * u.a := Int.natAbs_mul_self
    omega
  have ha : u.a.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right ha1
  have hcases : u.a = 1 ∨ u.a = -1 := by omega
  rcases hcases with h1 | h1
  · left; ext <;> simp only [OfNat.ofNat, Zs.one, h1, hb]
  · right; ext <;> simp only [Neg.neg, Zs.neg, OfNat.ofNat, Zs.one, h1, hb]; rfl

/-- Descent inequality for the fundamental unit `ε = 99 + 13√58`:
    `|13 u.a - 99 u.b| < u.b` for `u.a, u.b > 0` and `N(u) = ±1`. -/
private theorem unit_pos_descent {u : Z58} (hu : norm u = 1 ∨ norm u = -1)
    (ha : 0 < u.a) (hb : 0 < u.b) :
    ((u * epsInv58).b).natAbs < u.b.natAbs := by
  have hsq := unit_abs_eq hu
  have hb1 : 1 ≤ u.b * u.b := by
    have h : (1 : Int) ≤ u.b := by omega
    have hm := Int.mul_le_mul h h (by omega : (0 : Int) ≤ 1) (by omega : (0 : Int) ≤ u.b)
    omega
  have hsq' : 169 * (u.a * u.a) = 9802 * (u.b * u.b) + 169 ∨
      169 * (u.a * u.a) = 9802 * (u.b * u.b) - 169 := by
    rcases hsq with h | h
    · left; rw [h]; grind
    · right; rw [h]; grind
  have hlow : 98 * u.b < 13 * u.a := by
    by_cases hle : 98 * u.b < 13 * u.a
    · exact hle
    · exfalso
      have hle' : 13 * u.a ≤ 98 * u.b := by omega
      have hmul := Int.mul_le_mul hle' hle' (by omega : (0 : Int) ≤ 13 * u.a)
        (by omega : (0 : Int) ≤ 98 * u.b)
      have h1 : (13 * u.a) * (13 * u.a) = 169 * (u.a * u.a) := by grind
      have h2 : (98 * u.b) * (98 * u.b) = 9604 * (u.b * u.b) := by grind
      rw [h1, h2] at hmul
      rcases hsq' with hs | hs <;> omega
  have hhigh : 13 * u.a < 100 * u.b := by
    by_cases hle : 13 * u.a < 100 * u.b
    · exact hle
    · exfalso
      have hle' : 100 * u.b ≤ 13 * u.a := by omega
      have hmul := Int.mul_le_mul hle' hle' (by omega : (0 : Int) ≤ 100 * u.b)
        (by omega : (0 : Int) ≤ 13 * u.a)
      have h1 : (100 * u.b) * (100 * u.b) = 10000 * (u.b * u.b) := by grind
      have h2 : (13 * u.a) * (13 * u.a) = 169 * (u.a * u.a) := by grind
      rw [h1, h2] at hmul
      rcases hsq' with hs | hs <;> omega
  have hdb : (u * epsInv58).b = 13 * u.a - 99 * u.b := by
    simp only [HMul.hMul, Mul.mul, Zs.mul, epsInv58]; grind
  have hub : ((u.b.natAbs : Nat) : Int) = u.b := Int.natAbs_of_nonneg (by omega)
  rw [hdb]
  have hlt : (((13 * u.a - 99 * u.b).natAbs : Nat) : Int) < ((u.b.natAbs : Nat) : Int) := by
    rw [hub]
    rcases Int.natAbs_eq (13 * u.a - 99 * u.b) with hd | hd
    · rw [hd]; omega
    · rw [hd]; omega
  exact Int.ofNat_lt.mp hlt

private theorem unit_mod_cubes_aux : ∀ (B : Nat) (u : Z58), u.b.natAbs = B →
    (norm u = 1 ∨ norm u = -1) →
    ∃ (c : UnitCoset) (w : Z58), u = c.toZ58 * w ^ 3 := by
  intro B; induction B using Nat.strongRecOn with
  | ind B ih =>
    intro u hB hu
    by_cases hb0 : u.b = 0
    · rcases unit_b_zero hu hb0 with rfl | rfl
      · exact ⟨.one, 1, by simp only [UnitCoset.toZ58, cube_eq]; z58⟩
      · exact ⟨.one, -1, by simp only [UnitCoset.toZ58, cube_eq]; z58⟩
    · by_cases ha_neg : u.a < 0
      · have hneg_u : norm (-u) = 1 ∨ norm (-u) = -1 := by rwa [norm_neg]
        have hneg_b : (-u).b.natAbs = B := by
          have : (-u).b = -u.b := rfl
          rw [this, Int.natAbs_neg, hB]
        by_cases hb_pos : 0 < (-u).b
        · have hlt : ((-u) * epsInv58).b.natAbs < B := by
            rw [← hneg_b]; exact unit_pos_descent hneg_u (by show 0 < -u.a; omega) hb_pos
          have hn' : norm ((-u) * epsInv58) = 1 ∨ norm ((-u) * epsInv58) = -1 := by
            rw [norm_mul, norm_epsInv58]
            rcases hneg_u with h | h <;> rw [h] <;> decide
          rcases ih _ hlt ((-u) * epsInv58) rfl hn' with ⟨c, w, hw⟩
          have hu_eq : u = -(eps58 * ((-u) * epsInv58)) := by
            calc u = -(-u) := by z58
              _ = -((-u) * (epsInv58 * eps58)) := by rw [epsInv58_mul, mul_one]
              _ = -(eps58 * ((-u) * epsInv58)) := by z58
          rw [hu_eq, hw]
          cases c with
          | one => exact ⟨.eps, -w, by simp [UnitCoset.toZ58, neg_cube]; z58⟩
          | eps => exact ⟨.eps2, -w, by simp [UnitCoset.toZ58, neg_cube]; z58⟩
          | eps2 =>
            refine ⟨.one, -(eps58 * w), ?_⟩
            simp only [UnitCoset.toZ58, cube_eq]; z58
        · have hb_neg : 0 < u.b := by show 0 < u.b; have : (-u).b = -u.b := rfl; omega
          have hconj_u : norm (conj (-u)) = 1 ∨ norm (conj (-u)) = -1 := by rwa [norm_conj]
          have hcb_eq : (conj (-u)).b = u.b := by
            change -(-u.b) = u.b; omega
          have hlt : (conj (-u) * epsInv58).b.natAbs < B := by
            have hcb : (conj (-u)).b.natAbs = B := by rw [hcb_eq, hB]
            rw [← hcb]
            exact unit_pos_descent hconj_u (by show 0 < -u.a; omega) (by rw [hcb_eq]; exact hb_neg)
          have hn' : norm (conj (-u) * epsInv58) = 1 ∨ norm (conj (-u) * epsInv58) = -1 := by
            rw [norm_mul, norm_epsInv58]
            rcases hconj_u with h | h <;> rw [h] <;> decide
          rcases ih _ hlt (conj (-u) * epsInv58) rfl hn' with ⟨c, w, hw⟩
          have hcu : conj (-u) = eps58 * (c.toZ58 * w ^ 3) := by
            calc conj (-u) = conj (-u) * (epsInv58 * eps58) := by rw [epsInv58_mul, mul_one]
              _ = eps58 * (conj (-u) * epsInv58) := by z58
              _ = eps58 * (c.toZ58 * w ^ 3) := by rw [hw]
          have hu_eq : u = -(conj (eps58 * (c.toZ58 * w ^ 3))) := by
            have h1 := congrArg conj hcu
            rw [conj_conj] at h1
            calc u = -(-u) := by z58
              _ = -(conj (eps58 * (c.toZ58 * w ^ 3))) := by rw [h1]
          rw [hu_eq]
          cases c with
          | one =>
            refine ⟨.eps2, epsInv58 * conj w, ?_⟩
            simp only [UnitCoset.toZ58, cube_eq, conj_mul, conj_eps58]
            z58
          | eps =>
            refine ⟨.eps, -(epsInv58 * conj w), ?_⟩
            simp only [UnitCoset.toZ58, cube_eq, conj_mul, conj_eps58]
            z58
          | eps2 =>
            refine ⟨.one, epsInv58 * conj w, ?_⟩
            simp only [UnitCoset.toZ58, cube_eq, conj_mul, conj_eps58]
            z58
      · have ha_pos : 0 < u.a := by
          have hsq := unit_abs_eq hu
          have hb1 : 1 ≤ u.b * u.b := by
            have : 1 ≤ u.b.natAbs := by omega
            have h1 := Nat.mul_le_mul this this
            have h2 : ((u.b.natAbs * u.b.natAbs : Nat) : Int) = u.b * u.b := Int.natAbs_mul_self
            omega
          by_cases h0 : u.a = 0
          · rw [h0] at hsq; rcases hsq with hs | hs <;> omega
          · omega
        by_cases hb_pos : 0 < u.b
        · have hlt : (u * epsInv58).b.natAbs < B := by
            rw [← hB]; exact unit_pos_descent hu ha_pos hb_pos
          have hn' : norm (u * epsInv58) = 1 ∨ norm (u * epsInv58) = -1 := by
            rw [norm_mul, norm_epsInv58]
            rcases hu with h | h <;> rw [h] <;> decide
          rcases ih _ hlt (u * epsInv58) rfl hn' with ⟨c, w, hw⟩
          have hu_eq : u = eps58 * (u * epsInv58) := by
            calc u = u * (epsInv58 * eps58) := by rw [epsInv58_mul, mul_one]
              _ = eps58 * (u * epsInv58) := by z58
          rw [hu_eq, hw]
          cases c with
          | one => exact ⟨.eps, w, by simp [UnitCoset.toZ58]; z58⟩
          | eps => exact ⟨.eps2, w, by simp [UnitCoset.toZ58]; z58⟩
          | eps2 =>
            refine ⟨.one, eps58 * w, ?_⟩
            simp only [UnitCoset.toZ58, cube_eq]; z58
        · have hb_neg : 0 < (conj u).b := by show 0 < -u.b; omega
          have hconj_u : norm (conj u) = 1 ∨ norm (conj u) = -1 := by rwa [norm_conj]
          have hcb : (conj u).b.natAbs = B := by
            show (-u.b).natAbs = B; rw [Int.natAbs_neg, hB]
          have hlt : (conj u * epsInv58).b.natAbs < B := by
            rw [← hcb]; exact unit_pos_descent hconj_u ha_pos hb_neg
          have hn' : norm (conj u * epsInv58) = 1 ∨ norm (conj u * epsInv58) = -1 := by
            rw [norm_mul, norm_epsInv58]
            rcases hconj_u with h | h <;> rw [h] <;> decide
          rcases ih _ hlt (conj u * epsInv58) rfl hn' with ⟨c, w, hw⟩
          have hcu : conj u = eps58 * (c.toZ58 * w ^ 3) := by
            calc conj u = conj u * (epsInv58 * eps58) := by rw [epsInv58_mul, mul_one]
              _ = eps58 * (conj u * epsInv58) := by z58
              _ = eps58 * (c.toZ58 * w ^ 3) := by rw [hw]
          have hu_eq : u = conj (eps58 * (c.toZ58 * w ^ 3)) := by
            have h1 := congrArg conj hcu; rw [conj_conj] at h1; exact h1
          rw [hu_eq]
          cases c with
          | one =>
            refine ⟨.eps2, -(epsInv58 * conj w), ?_⟩
            simp only [UnitCoset.toZ58, cube_eq, conj_mul, conj_eps58]
            z58
          | eps =>
            refine ⟨.eps, epsInv58 * conj w, ?_⟩
            simp only [UnitCoset.toZ58, cube_eq, conj_mul, conj_eps58]
            z58
          | eps2 =>
            refine ⟨.one, -(epsInv58 * conj w), ?_⟩
            simp only [UnitCoset.toZ58, cube_eq, conj_mul, conj_eps58]
            z58

/-- Every unit of `Z[√58]` is a cube times one of `1, ε, ε²`. -/
theorem unit_mod_cubes58 (u : Z58) (hu : norm u = 1 ∨ norm u = -1) :
    ∃ (c : UnitCoset) (w : Z58), u = c.toZ58 * w ^ 3 :=
  unit_mod_cubes_aux u.b.natAbs u rfl hu


/-! ## Part 6: The mod-9 obstruction, peeling and the branch-killing lemma -/

/-! ### The direct-form coefficient `V` modulo 9 -/

/-- The `√58`-coefficient of `K · (x + y√58)³` for `K = C + E√58`. -/
private def V58 (C E x y : Int) : Int :=
  E * (x * x * x + 174 * (x * (y * y))) + C * (3 * ((x * x) * y) + 58 * (y * y * y))

private theorem v58_dep (C E x y : Int) :
    V58 C E x y % 9 = V58 (C % 9) (E % 9) (x % 9) (y % 9) % 9 := by
  unfold V58
  simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]

/-- The ten residue classes `(C mod 9, E mod 9)` arising from `√58 · c · δ_s`. -/
private def Good58 (C E : Int) : Prop :=
  (C % 9 = 4 ∧ E % 9 = 2) ∨ (C % 9 = 4 ∧ E % 9 = 7) ∨ (C % 9 = 5 ∧ E % 9 = 7) ∨
  (C % 9 = 2 ∧ E % 9 = 1) ∨ (C % 9 = 2 ∧ E % 9 = 8) ∨ (C % 9 = 7 ∧ E % 9 = 8) ∨
  (C % 9 = 2 ∧ E % 9 = 6) ∨ (C % 9 = 6 ∧ E % 9 = 1) ∨ (C % 9 = 6 ∧ E % 9 = 8) ∨
  (C % 9 = 7 ∧ E % 9 = 6)

private theorem v58_class_ok (c e : Int)
    (h : (c = 4 ∧ e = 2) ∨ (c = 4 ∧ e = 7) ∨ (c = 5 ∧ e = 7) ∨
      (c = 2 ∧ e = 1) ∨ (c = 2 ∧ e = 8) ∨ (c = 7 ∧ e = 8) ∨
      (c = 2 ∧ e = 6) ∨ (c = 6 ∧ e = 1) ∨ (c = 6 ∧ e = 8) ∨ (c = 7 ∧ e = 6)) :
    ∀ u v : Fin 9, V58 c e (u.val : Int) (v.val : Int) % 9 ≠ 4 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Every direct-form coefficient in the ten classes avoids `4` modulo `9`. -/
private theorem v58_not_four (C E x y : Int) (h : Good58 C E) :
    V58 C E x y % 9 ≠ 4 := by
  unfold Good58 at h
  rw [v58_dep]
  have hx0 : 0 ≤ x % 9 := Int.emod_nonneg x (by decide)
  have hx1 : x % 9 < 9 := Int.emod_lt_of_pos x (by decide)
  have hy0 : 0 ≤ y % 9 := Int.emod_nonneg y (by decide)
  have hy1 : y % 9 < 9 := Int.emod_lt_of_pos y (by decide)
  let u : Fin 9 := ⟨(x % 9).toNat, by omega⟩
  let v : Fin 9 := ⟨(y % 9).toNat, by omega⟩
  have hu : (u.val : Int) = x % 9 := by simp [u]; omega
  have hv : (v.val : Int) = y % 9 := by simp [v]; omega
  have h' := v58_class_ok (C % 9) (E % 9) h u v
  rw [hu, hv] at h'
  exact h'

/-- The `b`-coordinate of `K · γ³` is `V58 K.a K.b γ.a γ.b`. -/
private theorem b_coord_mul_cube (K γ : Z58) :
    (K * γ ^ 3).b = V58 K.a K.b γ.a γ.b := by
  rw [Zs.cube_eq]
  simp only [HMul.hMul, Mul.mul, Zs.mul, V58]
  grind

/-! ### Roots of `X² ≡ 58 (mod s²)` -/

private theorem root_sq_mod {n x : Int} (h : (x * x - 58) % n = 0) :
    ((x % n) * (x % n) - 58) % n = 0 := by
  have hx2 : (x * x) % n = (x % n * (x % n)) % n := Int.mul_emod x x n
  have h1 : (x * x - 58) % n = ((x % n) * (x % n) - 58) % n := by
    calc (x * x - 58) % n = ((x * x) % n - 58 % n) % n := Int.sub_emod (x * x) 58 n
      _ = (((x % n) * (x % n)) % n - 58 % n) % n := by rw [hx2]
      _ = ((x % n) * (x % n) - 58) % n := (Int.sub_emod ((x % n) * (x % n)) 58 n).symm
  rwa [h1] at h

private theorem roots9_check : ∀ r : Fin 9, (((r.val : Int) * r.val - 58) % 9 = 0) →
    r.val = 2 ∨ r.val = 7 := by decide

set_option maxRecDepth 10000 in
private theorem roots81_check : ∀ r : Fin 81, (((r.val : Int) * r.val - 58) % 81 = 0) →
    r.val = 25 ∨ r.val = 56 := by decide

set_option maxRecDepth 10000 in
private theorem roots361_check : ∀ r : Fin 361, (((r.val : Int) * r.val - 58) % 361 = 0) →
    r.val = 151 ∨ r.val = 210 := by decide

set_option maxRecDepth 10000 in
private theorem roots441_check : ∀ r : Fin 441, (((r.val : Int) * r.val - 58) % 441 = 0) →
    r.val = 52 ∨ r.val = 340 ∨ r.val = 101 ∨ r.val = 389 := by decide

private theorem root_mod9 {x : Int} (h : (x * x - 58) % 9 = 0) :
    x % 9 = 2 ∨ x % 9 = 7 := by
  have hrs := root_sq_mod (n := 9) h
  have hx0 : 0 ≤ x % 9 := Int.emod_nonneg x (by decide)
  have hx1 : x % 9 < 9 := Int.emod_lt_of_pos x (by decide)
  let u : Fin 9 := ⟨(x % 9).toNat, by omega⟩
  have hu : (u.val : Int) = x % 9 := by simp [u]; omega
  have hc := roots9_check u (by rw [hu]; exact hrs)
  have hc' : (u.val : Int) = 2 ∨ (u.val : Int) = 7 := by
    rcases hc with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  rw [hu] at hc'
  exact hc'

private theorem root_mod81 {x : Int} (h : (x * x - 58) % 81 = 0) :
    x % 81 = 25 ∨ x % 81 = 56 := by
  have hrs := root_sq_mod (n := 81) h
  have hx0 : 0 ≤ x % 81 := Int.emod_nonneg x (by decide)
  have hx1 : x % 81 < 81 := Int.emod_lt_of_pos x (by decide)
  let u : Fin 81 := ⟨(x % 81).toNat, by omega⟩
  have hu : (u.val : Int) = x % 81 := by simp [u]; omega
  have hc := roots81_check u (by rw [hu]; exact hrs)
  have hc' : (u.val : Int) = 25 ∨ (u.val : Int) = 56 := by
    rcases hc with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  rw [hu] at hc'
  exact hc'

private theorem root_mod361 {x : Int} (h : (x * x - 58) % 361 = 0) :
    x % 361 = 151 ∨ x % 361 = 210 := by
  have hrs := root_sq_mod (n := 361) h
  have hx0 : 0 ≤ x % 361 := Int.emod_nonneg x (by decide)
  have hx1 : x % 361 < 361 := Int.emod_lt_of_pos x (by decide)
  let u : Fin 361 := ⟨(x % 361).toNat, by omega⟩
  have hu : (u.val : Int) = x % 361 := by simp [u]; omega
  have hc := roots361_check u (by rw [hu]; exact hrs)
  have hc' : (u.val : Int) = 151 ∨ (u.val : Int) = 210 := by
    rcases hc with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  rw [hu] at hc'
  exact hc'

private theorem root_mod441 {x : Int} (h : (x * x - 58) % 441 = 0) :
    x % 441 = 52 ∨ x % 441 = 340 ∨ x % 441 = 101 ∨ x % 441 = 389 := by
  have hrs := root_sq_mod (n := 441) h
  have hx0 : 0 ≤ x % 441 := Int.emod_nonneg x (by decide)
  have hx1 : x % 441 < 441 := Int.emod_lt_of_pos x (by decide)
  let u : Fin 441 := ⟨(x % 441).toNat, by omega⟩
  have hu : (u.val : Int) = x % 441 := by simp [u]; omega
  have hc := roots441_check u (by rw [hu]; exact hrs)
  have hc' : (u.val : Int) = 52 ∨ (u.val : Int) = 340 ∨ (u.val : Int) = 101 ∨
      (u.val : Int) = 389 := by
    rcases hc with h | h | h | h
    · left; rw [h]; rfl
    · right; left; rw [h]; rfl
    · right; right; left; rw [h]; rfl
    · right; right; right; rw [h]; rfl
  rw [hu] at hc'
  exact hc'

/-! ### Positivity of `a` -/

private theorem a_pos_of_eq {a c t : Int} (hc : 3 ≤ c)
    (h : 29 ^ 3 * t ^ 2 = a ^ 3 * c + 2) : 0 < a := by
  have ht2 : 0 ≤ t * t := by have := Int.natAbs_mul_self (a := t); omega
  have htp : t ^ 2 = t * t := by simp [Int.pow_succ, Int.pow_zero]
  have h29 : (29 : Int) ^ 3 = 24389 := by decide
  have hnn : 0 ≤ 24389 * (t * t) := Int.mul_nonneg (by decide) ht2
  rw [htp, h29] at h
  by_cases ha0 : a = 0
  · exfalso
    have h0 : a ^ 3 = 0 := by rw [ha0]; decide
    rw [h0] at h
    have htt : t * t = 0 ∨ 1 ≤ t * t := by omega
    rcases htt with hz | hz <;> omega
  · by_cases ha_neg : a < 0
    · exfalso
      have ha3 : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
      have hsq : 0 < a * a := by
        have h1 : (1 : Int) ≤ -a := by omega
        have hm := Int.mul_le_mul h1 h1 (by omega : (0 : Int) ≤ 1) (by omega : (0 : Int) ≤ -a)
        have h2 : a * a = (-a) * (-a) := by grind
        omega
      have h3 : a * a * a < 0 := by
        have h4 : a * a * a = (a * a) * a := by grind
        rw [h4]; exact Int.mul_neg_of_pos_of_neg hsq (by omega)
      have hneg : a ^ 3 ≤ -1 := by rw [ha3]; omega
      have hc0 : 0 ≤ c := by omega
      have hm := Int.mul_le_mul_of_nonneg_right hneg hc0
      -- a³ * c ≤ (-1) * c
      have hle : a ^ 3 * c + 2 ≤ 0 := by
        have h5 : a ^ 3 * c ≤ -1 * c := hm
        have h6 : -1 * c = -c := by grind
        omega
      omega
    · omega

/-! ### Peeling one split-prime factor `δ` from `β = X + √58` -/

private theorem peel_generic (a : Nat) (X : Int) (s2 : Int) (hs2 : 0 < s2)
    (hXeq : X * X - 58 = 29 * s2 * (a : Int) ^ 3)
    (δ : Z58) (hδnorm : Zs.norm δ = s2 ∨ Zs.norm δ = -s2)
    (hq1 : s2 ∣ (δ.a * X - 58 * δ.b))
    (hq2 : s2 ∣ (δ.a - δ.b * X)) :
    ∃ β' : Z58, (⟨X, 1⟩ : Z58) = δ * β' ∧ InIdeal 58 a X β' ∧
      (Zs.norm β' = 29 * (a : Int) ^ 3 ∨ Zs.norm β' = -(29 * (a : Int) ^ 3)) ∧
      (∃ u v : Int, u * β'.b + v * β'.a = 1) := by
  have hNne : Zs.norm δ ≠ 0 := by rcases hδnorm with h | h <;> rw [h] <;> omega
  have hNdef : Zs.norm δ = δ.a * δ.a - 58 * (δ.b * δ.b) := rfl
  rcases hq1 with ⟨q1, hq1eq⟩
  rcases hq2 with ⟨q2, hq2eq⟩
  have hmain : ∃ p1 p2 : Int, Zs.norm δ * p1 = δ.a * X - 58 * δ.b ∧
      Zs.norm δ * p2 = δ.a - δ.b * X := by
    rcases hδnorm with hN | hN
    · exact ⟨q1, q2, by rw [hN, hq1eq], by rw [hN, hq2eq]⟩
    · refine ⟨-q1, -q2, ?_, ?_⟩
      · rw [hN]; rw [hq1eq]; grind
      · rw [hN]; rw [hq2eq]; grind
  rcases hmain with ⟨p1, p2, hp1, hp2⟩
  have hβeq : (⟨X, 1⟩ : Z58) = δ * (⟨p1, p2⟩ : Z58) := by
    ext
    · apply Int.eq_of_mul_eq_mul_left hNne
      simp only [QR.Zs.mul, HMul.hMul, Mul.mul]
      have h1 : Zs.norm δ * X = Zs.norm δ * (δ.a * p1 + 58 * δ.b * p2) := by
        have h2 : Zs.norm δ * (δ.a * p1 + 58 * δ.b * p2)
            = δ.a * (Zs.norm δ * p1) + 58 * δ.b * (Zs.norm δ * p2) := by grind
        rw [h2, hp1, hp2, hNdef]; grind
      exact h1
    · apply Int.eq_of_mul_eq_mul_left hNne
      simp only [QR.Zs.mul, HMul.hMul, Mul.mul]
      have h1 : Zs.norm δ * 1 = Zs.norm δ * (δ.a * p2 + δ.b * p1) := by
        have h2 : Zs.norm δ * (δ.a * p2 + δ.b * p1)
            = δ.a * (Zs.norm δ * p2) + δ.b * (Zs.norm δ * p1) := by grind
        rw [h2, hp1, hp2, hNdef]; grind
      exact h1
  have hqdiff : Zs.norm δ * (p1 - X * p2) = δ.b * (X * X - 58) := by
    have h1 : Zs.norm δ * (p1 - X * p2) = Zs.norm δ * p1 - X * (Zs.norm δ * p2) := by grind
    rw [h1, hp1, hp2]; grind
  have hI : InIdeal 58 a X (⟨p1, p2⟩ : Z58) := by
    change (a : Int) ∣ (p1 - X * p2)
    rcases hδnorm with hN | hN
    · have hq' : s2 * (p1 - X * p2) = δ.b * (X * X - 58) := by
        have h := hqdiff; rw [hN] at h; exact h
      have hd : p1 - X * p2 = 29 * δ.b * (a : Int) ^ 3 := by
        have h2 : s2 * (p1 - X * p2) = s2 * (29 * δ.b * (a : Int) ^ 3) := by
          rw [hq', hXeq]; grind
        exact Int.eq_of_mul_eq_mul_left (by omega : s2 ≠ 0) h2
      refine ⟨29 * δ.b * (a : Int) * (a : Int), ?_⟩
      rw [hd]; grind
    · have hq' : s2 * (p1 - X * p2) = -(δ.b * (X * X - 58)) := by
        have h := hqdiff; rw [hN] at h; grind
      have hd : p1 - X * p2 = -(29 * δ.b * (a : Int) ^ 3) := by
        have h2 : s2 * (p1 - X * p2) = s2 * (-(29 * δ.b * (a : Int) ^ 3)) := by
          rw [hq', hXeq]; grind
        exact Int.eq_of_mul_eq_mul_left (by omega : s2 ≠ 0) h2
      refine ⟨-(29 * δ.b * (a : Int) * (a : Int)), ?_⟩
      rw [hd]; grind
  have hβnorm : Zs.norm (⟨p1, p2⟩ : Z58) = 29 * (a : Int) ^ 3 ∨
      Zs.norm (⟨p1, p2⟩ : Z58) = -(29 * (a : Int) ^ 3) := by
    have hβnorm0 : Zs.norm (⟨X, 1⟩ : Z58) = X * X - 58 := by unfold Zs.norm; grind
    have hn := congrArg Zs.norm hβeq
    rw [hβnorm0, hXeq, Zs.norm_mul] at hn
    rcases hδnorm with hN | hN
    · left
      rw [hN] at hn
      have h2 : s2 * (29 * (a : Int) ^ 3) = s2 * Zs.norm (⟨p1, p2⟩ : Z58) := by grind
      exact (Int.eq_of_mul_eq_mul_left (by omega : s2 ≠ 0) h2).symm
    · right
      rw [hN] at hn
      have h2 : s2 * (29 * (a : Int) ^ 3) = s2 * (-(Zs.norm (⟨p1, p2⟩ : Z58))) := by grind
      have h3 := Int.eq_of_mul_eq_mul_left (by omega : s2 ≠ 0) h2
      omega
  have hcop : ∃ u v : Int, u * (⟨p1, p2⟩ : Z58).b + v * (⟨p1, p2⟩ : Z58).a = 1 := by
    refine ⟨δ.a, δ.b, ?_⟩
    have hb := congrArg Zs.b hβeq
    simp only [QR.Zs.mul, HMul.hMul, Mul.mul] at hb
    change δ.a * p2 + δ.b * p1 = 1
    exact hb.symm
  exact ⟨(⟨p1, p2⟩ : Z58), hβeq, hI, hβnorm, hcop⟩

/-! ### One branch killed: from one peeled root to the mod-9 contradiction -/

private theorem kill_branch (a : Nat) (ha : 0 < a) (X : Int) (δ β' : Z58)
    (hI : (a : Int) ∣ (X * X - 58))
    (hβeq : (⟨X, 1⟩ : Z58) = δ * β')
    (hβ'in : InIdeal 58 a X β')
    (hβ'norm : Zs.norm β' = 29 * (a : Int) ^ 3 ∨ Zs.norm β' = -(29 * (a : Int) ^ 3))
    (hcop : ∃ u v : Int, u * β'.b + v * β'.a = 1)
    (hgood : ∀ c : UnitCoset,
      Good58 (sqrt58 * c.toZ58 * δ).a (sqrt58 * c.toZ58 * δ).b) : False := by
  rcases extract29 a ha X hI β' hβ'in hβ'norm hcop with ⟨u, π, hnormu, h4⟩
  rcases unit_mod_cubes58 u hnormu with ⟨c, w, hu⟩
  have hK : Zs.scale 4 (⟨X, 1⟩ : Z58) = (sqrt58 * c.toZ58 * δ) * (π * w) ^ 3 := by
    calc Zs.scale 4 (⟨X, 1⟩ : Z58) = Zs.scale 4 (δ * β') := by rw [hβeq]
      _ = δ * Zs.scale 4 β' := by rw [Zs.scale_mul_right]
      _ = δ * (π ^ 3 * sqrt58 * u) := by rw [h4]
      _ = (sqrt58 * c.toZ58 * δ) * (π * w) ^ 3 := by rw [hu, Zs.mul_cube]; z58
  have hb := congrArg Zs.b hK
  have hb4 : (Zs.scale 4 (⟨X, 1⟩ : Z58)).b = 4 := by
    simp only [QR.Zs.scale]; decide
  rw [hb4, b_coord_mul_cube] at hb
  exact (v58_not_four _ _ _ _ (hgood c)) (by rw [← hb]; decide)


/-! ## Part 7: The four endpoint branches and Entry 060 -/

/-- Common setup for a branch `29³ t² = a³ c + 2` with `c = s²`:
    `a > 0`, `X = 841 t` satisfies `X² - 58 = 29 c a³`, `a ∣ X² - 58`, and
    `c ∣ X² - 58`. -/
private theorem branch_setup {a t c : Int} (hc : 3 ≤ c)
    (h : 29 ^ 3 * t ^ 2 = a ^ 3 * c + 2) :
    0 < a ∧ (841 * t) * (841 * t) - 58 = 29 * c * a ^ 3 ∧
      (a : Int) ∣ ((841 * t) * (841 * t) - 58) ∧
      ((841 * t) * (841 * t) - 58) % c = 0 := by
  have ha := a_pos_of_eq hc h
  have htp : t ^ 2 = t * t := by simp [Int.pow_succ, Int.pow_zero]
  have h1 : 24389 * (t * t) = a ^ 3 * c + 2 := by
    have h29 : (29 : Int) ^ 3 = 24389 := by decide
    rw [htp, h29] at h; exact h
  have hXeq : (841 * t) * (841 * t) - 58 = 29 * c * a ^ 3 := by
    have h2 : (841 * t) * (841 * t) = 841 * 841 * (t * t) := by grind
    have h841 : (841 : Int) * 841 = 707281 := by decide
    have h3 : 707281 * (t * t) = 29 * (a ^ 3 * c + 2) := by
      have h4 : (29 : Int) * 24389 = 707281 := by decide
      rw [← h4, ← h1]; grind
    rw [h2, h841, h3]; grind
  refine ⟨ha, hXeq, ?_, ?_⟩
  · refine ⟨29 * c * (a * a), ?_⟩
    rw [hXeq]; grind
  · have : (841 * t) * (841 * t) - 58 = c * (29 * a ^ 3) := by rw [hXeq]; grind
    rw [this]; exact Int.mul_emod_right c _

/-- **Entry 060, branch `(b, s) = (29, 3)`**: `29³ t² = a³ · 3² + 2` has no integer solutions. -/
theorem b29_s3_no_solution (a t : Int) : 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 3 ^ 2 + 2 := by
  intro h
  have h' : 29 ^ 3 * t ^ 2 = a ^ 3 * 9 + 2 := by
    rw [h, show (3 : Int) ^ 2 = 9 by decide]
  rcases branch_setup (c := 9) (by decide) h' with ⟨ha, hXeq, hI, hmod⟩
  let A : Nat := a.natAbs
  have hAint : (A : Int) = a := by dsimp [A]; exact Int.natAbs_of_nonneg (by omega)
  have haA : 0 < A := by dsimp [A]; exact Int.natAbs_pos.mpr (by omega)
  have hXeqA : (841 * t) * (841 * t) - 58 = 29 * 9 * (A : Int) ^ 3 := by rw [hAint]; exact hXeq
  have hIA : (A : Int) ∣ ((841 * t) * (841 * t) - 58) := by rw [hAint]; exact hI
  rcases root_mod9 hmod with hX2 | hX7
  · -- X ≡ 2 (mod 9): δ = 7 - √58
    have hq1 : (9 : Int) ∣ ((⟨7, -1⟩ : Z58).a * (841 * t) - 58 * (⟨7, -1⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (7 * (841 * t) - 58 * (-1)) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX2]; decide
    have hq2 : (9 : Int) ∣ ((⟨7, -1⟩ : Z58).a - (⟨7, -1⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (7 - (-1) * (841 * t)) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX2]; decide
    have hδnorm : Zs.norm (⟨7, -1⟩ : Z58) = 9 ∨ Zs.norm (⟨7, -1⟩ : Z58) = -9 := by decide
    rcases peel_generic A (841 * t) 9 (by decide) hXeqA (⟨7, -1⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨7, -1⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)
  · -- X ≡ 7 (mod 9): δ = 7 + √58
    have hq1 : (9 : Int) ∣ ((⟨7, 1⟩ : Z58).a * (841 * t) - 58 * (⟨7, 1⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (7 * (841 * t) - 58 * 1) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX7]; decide
    have hq2 : (9 : Int) ∣ ((⟨7, 1⟩ : Z58).a - (⟨7, 1⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (7 - 1 * (841 * t)) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX7]; decide
    have hδnorm : Zs.norm (⟨7, 1⟩ : Z58) = 9 ∨ Zs.norm (⟨7, 1⟩ : Z58) = -9 := by decide
    rcases peel_generic A (841 * t) 9 (by decide) hXeqA (⟨7, 1⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨7, 1⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)

/-- **Entry 060, branch `(b, s) = (29, 9)`**: `29³ t² = a³ · 9² + 2` has no integer solutions. -/
theorem b29_s9_no_solution (a t : Int) : 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 9 ^ 2 + 2 := by
  intro h
  have h' : 29 ^ 3 * t ^ 2 = a ^ 3 * 81 + 2 := by
    rw [h, show (9 : Int) ^ 2 = 81 by decide]
  rcases branch_setup (c := 81) (by decide) h' with ⟨ha, hXeq, hI, hmod⟩
  let A : Nat := a.natAbs
  have hAint : (A : Int) = a := by dsimp [A]; exact Int.natAbs_of_nonneg (by omega)
  have haA : 0 < A := by dsimp [A]; exact Int.natAbs_pos.mpr (by omega)
  have hXeqA : (841 * t) * (841 * t) - 58 = 29 * 81 * (A : Int) ^ 3 := by rw [hAint]; exact hXeq
  have hIA : (A : Int) ∣ ((841 * t) * (841 * t) - 58) := by rw [hAint]; exact hI
  rcases root_mod81 hmod with hX25 | hX56
  · -- X ≡ 25 (mod 81): δ = 107 + 14√58
    have hq1 : (81 : Int) ∣ ((⟨107, 14⟩ : Z58).a * (841 * t) - 58 * (⟨107, 14⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (107 * (841 * t) - 58 * 14) % 81 = 0
      rw [Int.sub_emod, Int.mul_emod, hX25]; decide
    have hq2 : (81 : Int) ∣ ((⟨107, 14⟩ : Z58).a - (⟨107, 14⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (107 - 14 * (841 * t)) % 81 = 0
      rw [Int.sub_emod, Int.mul_emod, hX25]; decide
    have hδnorm : Zs.norm (⟨107, 14⟩ : Z58) = 81 ∨ Zs.norm (⟨107, 14⟩ : Z58) = -81 := by decide
    rcases peel_generic A (841 * t) 81 (by decide) hXeqA (⟨107, 14⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨107, 14⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)
  · -- X ≡ 56 (mod 81): δ = 107 - 14√58
    have hq1 : (81 : Int) ∣ ((⟨107, -14⟩ : Z58).a * (841 * t) - 58 * (⟨107, -14⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (107 * (841 * t) - 58 * (-14)) % 81 = 0
      rw [Int.sub_emod, Int.mul_emod, hX56]; decide
    have hq2 : (81 : Int) ∣ ((⟨107, -14⟩ : Z58).a - (⟨107, -14⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (107 - (-14) * (841 * t)) % 81 = 0
      rw [Int.sub_emod, Int.mul_emod, hX56]; decide
    have hδnorm : Zs.norm (⟨107, -14⟩ : Z58) = 81 ∨ Zs.norm (⟨107, -14⟩ : Z58) = -81 := by decide
    rcases peel_generic A (841 * t) 81 (by decide) hXeqA (⟨107, -14⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨107, -14⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)

/-- **Entry 060, branch `(b, s) = (29, 19)`**: `29³ t² = a³ · 19² + 2` has no integer solutions. -/
theorem b29_s19_no_solution (a t : Int) : 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 19 ^ 2 + 2 := by
  intro h
  have h' : 29 ^ 3 * t ^ 2 = a ^ 3 * 361 + 2 := by
    rw [h, show (19 : Int) ^ 2 = 361 by decide]
  rcases branch_setup (c := 361) (by decide) h' with ⟨ha, hXeq, hI, hmod⟩
  let A : Nat := a.natAbs
  have hAint : (A : Int) = a := by dsimp [A]; exact Int.natAbs_of_nonneg (by omega)
  have haA : 0 < A := by dsimp [A]; exact Int.natAbs_pos.mpr (by omega)
  have hXeqA : (841 * t) * (841 * t) - 58 = 29 * 361 * (A : Int) ^ 3 := by rw [hAint]; exact hXeq
  have hIA : (A : Int) ∣ ((841 * t) * (841 * t) - 58) := by rw [hAint]; exact hI
  rcases root_mod361 hmod with hX151 | hX210
  · -- X ≡ 151 (mod 361): δ = 33 + 5√58
    have hq1 : (361 : Int) ∣ ((⟨33, 5⟩ : Z58).a * (841 * t) - 58 * (⟨33, 5⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (33 * (841 * t) - 58 * 5) % 361 = 0
      rw [Int.sub_emod, Int.mul_emod, hX151]; decide
    have hq2 : (361 : Int) ∣ ((⟨33, 5⟩ : Z58).a - (⟨33, 5⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (33 - 5 * (841 * t)) % 361 = 0
      rw [Int.sub_emod, Int.mul_emod, hX151]; decide
    have hδnorm : Zs.norm (⟨33, 5⟩ : Z58) = 361 ∨ Zs.norm (⟨33, 5⟩ : Z58) = -361 := by decide
    rcases peel_generic A (841 * t) 361 (by decide) hXeqA (⟨33, 5⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨33, 5⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)
  · -- X ≡ 210 (mod 361): δ = 33 - 5√58
    have hq1 : (361 : Int) ∣ ((⟨33, -5⟩ : Z58).a * (841 * t) - 58 * (⟨33, -5⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (33 * (841 * t) - 58 * (-5)) % 361 = 0
      rw [Int.sub_emod, Int.mul_emod, hX210]; decide
    have hq2 : (361 : Int) ∣ ((⟨33, -5⟩ : Z58).a - (⟨33, -5⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (33 - (-5) * (841 * t)) % 361 = 0
      rw [Int.sub_emod, Int.mul_emod, hX210]; decide
    have hδnorm : Zs.norm (⟨33, -5⟩ : Z58) = 361 ∨ Zs.norm (⟨33, -5⟩ : Z58) = -361 := by decide
    rcases peel_generic A (841 * t) 361 (by decide) hXeqA (⟨33, -5⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨33, -5⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)

/-- **Entry 060, branch `(b, s) = (29, 21)`**: `29³ t² = a³ · 21² + 2` has no integer solutions. -/
theorem b29_s21_no_solution (a t : Int) : 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 21 ^ 2 + 2 := by
  intro h
  have h' : 29 ^ 3 * t ^ 2 = a ^ 3 * 441 + 2 := by
    rw [h, show (21 : Int) ^ 2 = 441 by decide]
  rcases branch_setup (c := 441) (by decide) h' with ⟨ha, hXeq, hI, hmod⟩
  let A : Nat := a.natAbs
  have hAint : (A : Int) = a := by dsimp [A]; exact Int.natAbs_of_nonneg (by omega)
  have haA : 0 < A := by dsimp [A]; exact Int.natAbs_pos.mpr (by omega)
  have hXeqA : (841 * t) * (841 * t) - 58 = 29 * 441 * (A : Int) ^ 3 := by rw [hAint]; exact hXeq
  have hIA : (A : Int) ∣ ((841 * t) * (841 * t) - 58) := by rw [hAint]; exact hI
  rcases root_mod441 hmod with hX52 | hX340 | hX101 | hX389
  · -- X ≡ 52 (mod 441): δ = 79 + 10√58
    have hq1 : (441 : Int) ∣ ((⟨79, 10⟩ : Z58).a * (841 * t) - 58 * (⟨79, 10⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (79 * (841 * t) - 58 * 10) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX52]; decide
    have hq2 : (441 : Int) ∣ ((⟨79, 10⟩ : Z58).a - (⟨79, 10⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (79 - 10 * (841 * t)) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX52]; decide
    have hδnorm : Zs.norm (⟨79, 10⟩ : Z58) = 441 ∨ Zs.norm (⟨79, 10⟩ : Z58) = -441 := by decide
    rcases peel_generic A (841 * t) 441 (by decide) hXeqA (⟨79, 10⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨79, 10⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)
  · -- X ≡ 340 (mod 441): δ = -37 - 4√58
    have hq1 : (441 : Int) ∣ ((⟨-37, -4⟩ : Z58).a * (841 * t) - 58 * (⟨-37, -4⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (-37 * (841 * t) - 58 * (-4)) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX340]; decide
    have hq2 : (441 : Int) ∣ ((⟨-37, -4⟩ : Z58).a - (⟨-37, -4⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (-37 - (-4) * (841 * t)) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX340]; decide
    have hδnorm : Zs.norm (⟨-37, -4⟩ : Z58) = 441 ∨ Zs.norm (⟨-37, -4⟩ : Z58) = -441 := by decide
    rcases peel_generic A (841 * t) 441 (by decide) hXeqA (⟨-37, -4⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨-37, -4⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)
  · -- X ≡ 101 (mod 441): δ = -37 + 4√58
    have hq1 : (441 : Int) ∣ ((⟨-37, 4⟩ : Z58).a * (841 * t) - 58 * (⟨-37, 4⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (-37 * (841 * t) - 58 * 4) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX101]; decide
    have hq2 : (441 : Int) ∣ ((⟨-37, 4⟩ : Z58).a - (⟨-37, 4⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (-37 - 4 * (841 * t)) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX101]; decide
    have hδnorm : Zs.norm (⟨-37, 4⟩ : Z58) = 441 ∨ Zs.norm (⟨-37, 4⟩ : Z58) = -441 := by decide
    rcases peel_generic A (841 * t) 441 (by decide) hXeqA (⟨-37, 4⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨-37, 4⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)
  · -- X ≡ 389 (mod 441): δ = 79 - 10√58
    have hq1 : (441 : Int) ∣ ((⟨79, -10⟩ : Z58).a * (841 * t) - 58 * (⟨79, -10⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (79 * (841 * t) - 58 * (-10)) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX389]; decide
    have hq2 : (441 : Int) ∣ ((⟨79, -10⟩ : Z58).a - (⟨79, -10⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (79 - (-10) * (841 * t)) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX389]; decide
    have hδnorm : Zs.norm (⟨79, -10⟩ : Z58) = 441 ∨ Zs.norm (⟨79, -10⟩ : Z58) = -441 := by decide
    rcases peel_generic A (841 * t) 441 (by decide) hXeqA (⟨79, -10⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨79, -10⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)

/-! ### Combined theorem and Entry 060 interface -/

/-- The four branches combined: for `s ∈ {3, 9, 19, 21}` there are no integer solutions. -/
theorem b29_small_branches_no_solution (a t : Int) (s : Int)
    (hs : s = 3 ∨ s = 9 ∨ s = 19 ∨ s = 21) :
    29 ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  rcases hs with rfl | rfl | rfl | rfl
  · exact b29_s3_no_solution a t
  · exact b29_s9_no_solution a t
  · exact b29_s19_no_solution a t
  · exact b29_s21_no_solution a t

/-- The set of `(b, s)` pairs killed by Entry 060. -/
def Entry060Kills (b s : Nat) : Prop := b = 29 ∧ (s = 3 ∨ s = 9 ∨ s = 19 ∨ s = 21)

/-- Soundness of `Entry060Kills`: every killed pair has no integer solution of
    `b³ t² = a³ s² + 2`. -/
theorem entry060Kills_sound {b s : Nat} (h : Entry060Kills b s) :
    ∀ a t : Int, (b : Int) ^ 3 * t ^ 2 ≠ a ^ 3 * (s : Int) ^ 2 + 2 := by
  rcases h with ⟨rfl, hs⟩
  intro a t
  rcases hs with rfl | rfl | rfl | rfl
  · simpa using b29_s3_no_solution a t
  · simpa using b29_s9_no_solution a t
  · simpa using b29_s19_no_solution a t
  · simpa using b29_s21_no_solution a t

/-- **Entry 060 aggregate theorem**: all four `b = 29` endpoint branches are empty. -/
theorem entry060_aggregate :
    (∀ a t : Int, 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 3 ^ 2 + 2) ∧
    (∀ a t : Int, 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 9 ^ 2 + 2) ∧
    (∀ a t : Int, 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 19 ^ 2 + 2) ∧
    (∀ a t : Int, 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 21 ^ 2 + 2) :=
  ⟨b29_s3_no_solution, b29_s9_no_solution, b29_s19_no_solution, b29_s21_no_solution⟩

/-- Entry 060 aggregate in the `Entry060Kills` form. -/
theorem entry060_no_solution {b s : Nat} (h : Entry060Kills b s) :
    ∀ a t : Int, (b : Int) ^ 3 * t ^ 2 ≠ a ^ 3 * (s : Int) ^ 2 + 2 :=
  entry060Kills_sound h

#print axioms b29_s3_no_solution
#print axioms b29_s9_no_solution
#print axioms b29_s19_no_solution
#print axioms b29_s21_no_solution
#print axioms b29_small_branches_no_solution
#print axioms entry060Kills_sound
#print axioms entry060_aggregate


end B29DescentBranches
