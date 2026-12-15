/-
  B37B61B157Unconditional.lean
  ----------------------------
  Entry 063: unconditional closure of the `(37, 1)`, `(61, 1)`, and `(157, 1)`
  endpoint branches of Erdos #364, equation `b^3 t^2 = a^3 + 2`.
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  The file starts with the complete Entry 060 engine (`QuadRingDescentEngine.lean`),
  wrapped below in namespace `B37B61B157`, then adds reusable descent, extraction,
  unit-reduction, and mod-9 machinery and the three concrete closures:
  - `b37_s1_no_solution  : 37^3 * t^2 != a^3 + 2`
  - `b61_s1_no_solution  : 61^3 * t^2 != a^3 + 2`
  - `b157_s1_no_solution : 157^3 * t^2 != a^3 + 2`
  All three rings `Z[sqrt(74)]`, `Z[sqrt(122)]`, `Z[sqrt(314)]` have class number 2
  and fundamental units `43+5*sqrt(74)`, `11+sqrt(122)`, `443+25*sqrt(314)`,
  respectively.  Every unit coset is excluded modulo 9.

  Entry 060 engine part: a reusable pure-`Int` class-number-2 descent engine for quadratic
  rings `Z[sqrt D]`, generalizing Entry 059 (`B5S1Unconditional.lean`, D = 10) to arbitrary
  imaginary/real quadratic order data `D` with class number 2.

  Contents
  --------
  1. `QR.Zs D` : the ring `Z[sqrt D] = {a + b sqrt D}` with pure-Int `add`, `mul`, `conj`,
     `norm`, `scale`, `Dvd`, plus ring/norm lemmas (`norm_mul`, `mul_conj`, `dvd_iff_scale_dvd`,
     `mul_left_cancel_of_norm_ne_zero`, ...).  All lemmas are generic in `D : Int`.
  2. `QR.InIdeal D a b z := (a : Int) | (z.a - b * z.b)` : the primitive 2-generator ideal
     `(a, b + sqrt D)`, closed under addition, scaling, negation and ring multiplication
     (`inIdeal_add`, `inIdeal_scale`, `inIdeal_neg`, `inIdeal_mul`).
  3. `QR.inIdeal_gen` : generic elementary class-number-2 reduction.  Given `D`, a cutoff `A0`,
     base instances for all `a < A0` (either `|N pi| = a` and `pi | z` for all `z` in `(a,b+sqrt D)`,
     or `|N pi| = 2a` and `pi | 2z`), and a strict-centered-residue descent condition for `a >= A0`,
     it produces such a `pi` for every `a >= 1` and `b` with `a | b^2 - D`.
     This is the exact induction pattern of Entry 059's `Z10.inIdeal_gen`, with the constants
     `10, 2, 3` replaced by data `D, A0` and explicit base-case hypotheses; no ideal
     multiplication or Dedekind-domain theory is used.
  4. `QR.unit_mod_cubes` : generic unit reduction modulo cubes.  For a unit `eps` with inverse
     `epsInv` and the descent inequality on `|(u * epsInv).b|`, every unit of `Z[sqrt D]`
     (norm `+-1`) is `c * w^3` with `c in {1, eps, eps^2}`.  The conjugation coset `conj(c)`
     is supplied as an explicit hypothesis so that the statement applies to fundamental units
     of both norm `-1` (D = 10, 26, 58) and norm `+1` (D = 34).
  5. Mod-9 congruence helpers (`QR.M9`, `m9_add`, `m9_mul`, `m9_pow`, `m9_self`,
     `cubic9`, `cubic9_mod9`) used to certify that a cubic form never takes a forbidden
     residue modulo 9 by a finite kernel-checked enumeration.

  Instantiation notes (used by `B29DescentBranches.lean`, which is self-contained and does not
  import this file, following the repository's zero-import convention):
  * D = 58: `A0 = 8`; base cases `a = 1, 2, 3, 6, 7`; `a = 4, 5` are impossible because
    `58` is a non-square modulo 4 and modulo 5; for `a >= 8` the centered residue `r` gives
    `a' = |r^2 - 58| / a < a` because `58 < a^2` and `2|r| <= a`.
  * D = 10: `A0 = 4`; base cases `a = 1, 2, 3` (Entry 059).
  * D = 26: `A0 = 6`; base cases `a = 1, 2, 5` (`a = 3, 4` impossible: 26 is a non-square
    modulo 3 and modulo 4).
  * D = 34: the prime above 2 is principal (`6 + sqrt 34`), so the `2a`-dichotomy fails at
    `a = 3`; the non-principal class is represented by the prime above 3, so a `3a` version
    is required and is not formalized here.

  The generic extraction lemma (from `|N pi| in {a, 2a}` and a coprime `beta in (a, X)` to
  `4 beta = pi^3 * sqrt D * u`) is formalized in the Entry 060 branch module for D = 58.
-/
set_option maxHeartbeats 800000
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
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, Zs.add, Zs.sub, Zs.neg, Zs.mul, Zs.conj, Zs.scale, Zs.ofInt, Zs.cube_eq,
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








/-! ### Generic unit descent modulo cubes -/

inductive UnitCoset where
  | one
  | eps
  | eps2
  deriving DecidableEq

def UnitCoset.toZ {D : Int} (eps : Zs D) : UnitCoset → Zs D
  | .one => 1
  | .eps => eps
  | .eps2 => eps * eps

private theorem unit_abs_eq {D : Int} {u : Zs D} (hu : Zs.norm u = 1 ∨ Zs.norm u = -1) :
    u.a * u.a = D * (u.b * u.b) + 1 ∨ u.a * u.a = D * (u.b * u.b) - 1 := by
  unfold Zs.norm at hu
  rcases hu with h | h
  · left; omega
  · right; omega

private theorem unit_b_zero {D : Int} {u : Zs D} (hu : Zs.norm u = 1 ∨ Zs.norm u = -1) (hb : u.b = 0) :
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

/-- Generic unit reduction modulo cubes.  `eps` is a fundamental unit with inverse
    `epsInv`, `conj eps = -epsInv`, and the descent inequality holds for `epsInv`.
    Then every unit is `c * w^3` with `c ∈ {1, eps, eps^2}`. -/
theorem unit_mod_cubes (D : Int) (hD : 2 ≤ D) (eps epsInv : Zs D)
    (hmul' : epsInv * eps = 1)
    (hcoset_conj : ∀ c : UnitCoset, ∃ (c' : UnitCoset) (v : Zs D),
      Zs.conj (UnitCoset.toZ eps c) = UnitCoset.toZ eps c' * v ^ 3)
    (hnorm_epsInv : Zs.norm epsInv = 1 ∨ Zs.norm epsInv = -1)
    (hdesc : ∀ u : Zs D, (Zs.norm u = 1 ∨ Zs.norm u = -1) → 0 < u.a → 0 < u.b →
      ((u * epsInv).b).natAbs < u.b.natAbs)
    (u : Zs D) (hu : Zs.norm u = 1 ∨ Zs.norm u = -1) :
    ∃ (c : UnitCoset) (w : Zs D), u = UnitCoset.toZ eps c * w ^ 3 := by
  have hnorm_step : ∀ (v : Zs D), (Zs.norm v = 1 ∨ Zs.norm v = -1) →
      Zs.norm (v * epsInv) = 1 ∨ Zs.norm (v * epsInv) = -1 := by
    intro v hv
    rw [Zs.norm_mul]
    rcases hv with h | h <;> rcases hnorm_epsInv with he | he <;> rw [h, he] <;> decide
  have hnorm_neg_step : ∀ (v : Zs D), (Zs.norm v = 1 ∨ Zs.norm v = -1) →
      Zs.norm ((-v) * epsInv) = 1 ∨ Zs.norm ((-v) * epsInv) = -1 := by
    intro v hv
    have hv' : Zs.norm (-v) = 1 ∨ Zs.norm (-v) = -1 := by rwa [Zs.norm_neg]
    exact hnorm_step (-v) hv'
  have hnorm_conj_step : ∀ (v : Zs D), (Zs.norm v = 1 ∨ Zs.norm v = -1) →
      Zs.norm (Zs.conj v * epsInv) = 1 ∨ Zs.norm (Zs.conj v * epsInv) = -1 := by
    intro v hv
    have hv' : Zs.norm (Zs.conj v) = 1 ∨ Zs.norm (Zs.conj v) = -1 := by rwa [Zs.norm_conj]
    exact hnorm_step (Zs.conj v) hv'
  have hcoset_mul : ∀ c1 c2 : UnitCoset, ∃ (c3 : UnitCoset) (v : Zs D),
      UnitCoset.toZ eps c1 * UnitCoset.toZ eps c2 = UnitCoset.toZ eps c3 * v ^ 3 := by
    intro c1 c2
    cases c1 <;> cases c2
    · exact ⟨.one, 1, by simp only [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.eps, 1, by simp only [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.eps2, 1, by simp only [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.eps, 1, by simp only [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.eps2, 1, by simp only [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.one, eps, by simp only [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.eps2, 1, by simp only [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.one, eps, by simp only [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.eps, eps, by simp only [UnitCoset.toZ]; z_ring⟩
  have hconj_cube : ∀ x : Zs D, Zs.conj (x ^ 3) = (Zs.conj x) ^ 3 := by
    intro x; rw [Zs.cube_eq, Zs.cube_eq, Zs.conj_mul, Zs.conj_mul]
  have hneg3 : ∀ a b : Zs D, -(a * b ^ 3) = a * (-b) ^ 3 := by
    intro a b; rw [Zs.neg_cube]; z_ring
  have hmain : ∀ (B : Nat) (u : Zs D), u.b.natAbs = B →
      (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs D), u = UnitCoset.toZ eps c * w ^ 3 := by
    intro B
    induction B using Nat.strongRecOn with
    | ind B ih =>
      intro u hB hu
      by_cases hb0 : u.b = 0
      · rcases unit_b_zero hu hb0 with rfl | rfl
        · exact ⟨.one, 1, by simp only [UnitCoset.toZ]; z_ring⟩
        · exact ⟨.one, -1, by simp only [UnitCoset.toZ]; z_ring⟩
      · by_cases ha_neg : u.a < 0
        · have hneg_u : Zs.norm (-u) = 1 ∨ Zs.norm (-u) = -1 := by rwa [Zs.norm_neg]
          have hneg_b : (-u).b.natAbs = B := by
            have : (-u).b = -u.b := rfl
            rw [this, Int.natAbs_neg, hB]
          by_cases hb_pos : 0 < (-u).b
          · have hlt : ((-u) * epsInv).b.natAbs < B := by
              rw [← hneg_b]; exact hdesc (-u) hneg_u (by show 0 < -u.a; omega) hb_pos
            have hn' := hnorm_neg_step u hu
            rcases ih _ hlt ((-u) * epsInv) rfl hn' with ⟨c, w, hw⟩
            have hu_eq : u = -(eps * ((-u) * epsInv)) := by
              calc u = -(-u) := by z_ring
                _ = -((-u) * (epsInv * eps)) := by rw [hmul', Zs.mul_one]
                _ = -(eps * ((-u) * epsInv)) := by z_ring
            rw [hu_eq, hw]
            rcases hcoset_mul .eps c with ⟨c3, v, hv⟩
            have hv' : eps * UnitCoset.toZ eps c = UnitCoset.toZ eps c3 * v ^ 3 := by simpa [UnitCoset.toZ] using hv
            refine ⟨c3, -(v * w), ?_⟩
            calc -(eps * (UnitCoset.toZ eps c * w ^ 3))
                = -((eps * UnitCoset.toZ eps c) * w ^ 3) := by z_ring
              _ = -((UnitCoset.toZ eps c3 * v ^ 3) * w ^ 3) := by rw [hv']
              _ = -(UnitCoset.toZ eps c3 * (v * w) ^ 3) := by z_ring
              _ = UnitCoset.toZ eps c3 * (-(v * w)) ^ 3 := hneg3 _ _
          · have hb_neg : 0 < u.b := by show 0 < u.b; have : (-u).b = -u.b := rfl; omega
            have hconj_u : Zs.norm (Zs.conj (-u)) = 1 ∨ Zs.norm (Zs.conj (-u)) = -1 := by
              rwa [Zs.norm_conj]
            have hcb_eq : (Zs.conj (-u)).b = u.b := by
              change -(-u.b) = u.b; omega
            have hlt : (Zs.conj (-u) * epsInv).b.natAbs < B := by
              have hcb : (Zs.conj (-u)).b.natAbs = B := by rw [hcb_eq, hB]
              rw [← hcb]
              exact hdesc (Zs.conj (-u)) hconj_u (by show 0 < -u.a; omega) (by rw [hcb_eq]; exact hb_neg)
            have hn' := hnorm_conj_step (-u) hneg_u
            rcases ih _ hlt (Zs.conj (-u) * epsInv) rfl hn' with ⟨c, w, hw⟩
            have hcu : Zs.conj (-u) = eps * (UnitCoset.toZ eps c * w ^ 3) := by
              calc Zs.conj (-u) = Zs.conj (-u) * (epsInv * eps) := by rw [hmul', Zs.mul_one]
                _ = eps * (Zs.conj (-u) * epsInv) := by z_ring
                _ = eps * (UnitCoset.toZ eps c * w ^ 3) := by rw [hw]
            have hu_eq : u = -(Zs.conj (eps * (UnitCoset.toZ eps c * w ^ 3))) := by
              have h1c := congrArg Zs.conj hcu
              rw [Zs.conj_conj] at h1c
              calc u = -(-u) := by z_ring
                _ = -(Zs.conj (eps * (UnitCoset.toZ eps c * w ^ 3))) := by rw [h1c]
            rw [hu_eq]
            rcases hcoset_conj .eps with ⟨c1, v1, hv1⟩
            have hv1' : Zs.conj eps = UnitCoset.toZ eps c1 * v1 ^ 3 := by simpa [UnitCoset.toZ] using hv1
            rcases hcoset_conj c with ⟨c2, v2, hv2⟩
            rcases hcoset_mul c1 c2 with ⟨c3, v3, hv3⟩
            refine ⟨c3, -(v3 * v1 * v2 * Zs.conj w), ?_⟩
            calc -(Zs.conj (eps * (UnitCoset.toZ eps c * w ^ 3)))
                = -(Zs.conj eps * (Zs.conj (UnitCoset.toZ eps c) * (Zs.conj w) ^ 3)) := by
                    rw [Zs.conj_mul, Zs.conj_mul, hconj_cube]
              _ = -((UnitCoset.toZ eps c1 * v1 ^ 3) * ((UnitCoset.toZ eps c2 * v2 ^ 3) * (Zs.conj w) ^ 3)) := by
                    rw [hv1', hv2]
              _ = -((UnitCoset.toZ eps c1 * UnitCoset.toZ eps c2) * (v1 * v2 * Zs.conj w) ^ 3) := by z_ring
              _ = -((UnitCoset.toZ eps c3 * v3 ^ 3) * (v1 * v2 * Zs.conj w) ^ 3) := by rw [hv3]
              _ = -(UnitCoset.toZ eps c3 * (v3 * v1 * v2 * Zs.conj w) ^ 3) := by z_ring
              _ = UnitCoset.toZ eps c3 * (-(v3 * v1 * v2 * Zs.conj w)) ^ 3 := hneg3 _ _
        · have ha_pos : 0 < u.a := by
            have hsq := unit_abs_eq hu
            have hb1 : 1 ≤ u.b * u.b := by
              have : 1 ≤ u.b.natAbs := by omega
              have h1b := Nat.mul_le_mul this this
              have h2b : ((u.b.natAbs * u.b.natAbs : Nat) : Int) = u.b * u.b := Int.natAbs_mul_self
              omega
            have hbb0 : 0 ≤ u.b * u.b := by omega
            have hDbb : 2 ≤ D * (u.b * u.b) := by
              have hle := Int.mul_le_mul_of_nonneg_right (show (2 : Int) ≤ D by omega) hbb0
              have h2bb : 2 ≤ 2 * (u.b * u.b) := by omega
              omega
            by_cases h0 : u.a = 0
            · rw [h0] at hsq; rcases hsq with hs | hs <;> omega
            · omega
          by_cases hb_pos : 0 < u.b
          · have hlt : (u * epsInv).b.natAbs < B := by
              rw [← hB]; exact hdesc u hu ha_pos hb_pos
            have hn' := hnorm_step u hu
            rcases ih _ hlt (u * epsInv) rfl hn' with ⟨c, w, hw⟩
            have hu_eq : u = eps * (u * epsInv) := by
              calc u = u * (epsInv * eps) := by rw [hmul', Zs.mul_one]
                _ = eps * (u * epsInv) := by z_ring
            rw [hu_eq, hw]
            rcases hcoset_mul .eps c with ⟨c3, v, hv⟩
            have hv' : eps * UnitCoset.toZ eps c = UnitCoset.toZ eps c3 * v ^ 3 := by simpa [UnitCoset.toZ] using hv
            refine ⟨c3, v * w, ?_⟩
            calc eps * (UnitCoset.toZ eps c * w ^ 3)
                = (eps * UnitCoset.toZ eps c) * w ^ 3 := by z_ring
              _ = (UnitCoset.toZ eps c3 * v ^ 3) * w ^ 3 := by rw [hv']
              _ = UnitCoset.toZ eps c3 * (v * w) ^ 3 := by z_ring
          · have hb_neg : 0 < (Zs.conj u).b := by show 0 < -u.b; omega
            have hconj_u : Zs.norm (Zs.conj u) = 1 ∨ Zs.norm (Zs.conj u) = -1 := by rwa [Zs.norm_conj]
            have hcb : (Zs.conj u).b.natAbs = B := by
              show (-u.b).natAbs = B; rw [Int.natAbs_neg, hB]
            have hlt : (Zs.conj u * epsInv).b.natAbs < B := by
              rw [← hcb]; exact hdesc (Zs.conj u) hconj_u ha_pos hb_neg
            have hn' := hnorm_conj_step u hu
            rcases ih _ hlt (Zs.conj u * epsInv) rfl hn' with ⟨c, w, hw⟩
            have hcu : Zs.conj u = eps * (UnitCoset.toZ eps c * w ^ 3) := by
              calc Zs.conj u = Zs.conj u * (epsInv * eps) := by rw [hmul', Zs.mul_one]
                _ = eps * (Zs.conj u * epsInv) := by z_ring
                _ = eps * (UnitCoset.toZ eps c * w ^ 3) := by rw [hw]
            have hu_eq : u = Zs.conj (eps * (UnitCoset.toZ eps c * w ^ 3)) := by
              have h1c := congrArg Zs.conj hcu; rw [Zs.conj_conj] at h1c; exact h1c
            rw [hu_eq]
            rcases hcoset_conj .eps with ⟨c1, v1, hv1⟩
            have hv1' : Zs.conj eps = UnitCoset.toZ eps c1 * v1 ^ 3 := by simpa [UnitCoset.toZ] using hv1
            rcases hcoset_conj c with ⟨c2, v2, hv2⟩
            rcases hcoset_mul c1 c2 with ⟨c3, v3, hv3⟩
            refine ⟨c3, v3 * v1 * v2 * Zs.conj w, ?_⟩
            calc Zs.conj (eps * (UnitCoset.toZ eps c * w ^ 3))
                = Zs.conj eps * (Zs.conj (UnitCoset.toZ eps c) * (Zs.conj w) ^ 3) := by
                    rw [Zs.conj_mul, Zs.conj_mul, hconj_cube]
              _ = (UnitCoset.toZ eps c1 * v1 ^ 3) * ((UnitCoset.toZ eps c2 * v2 ^ 3) * (Zs.conj w) ^ 3) := by
                    rw [hv1', hv2]
              _ = (UnitCoset.toZ eps c1 * UnitCoset.toZ eps c2) * (v1 * v2 * Zs.conj w) ^ 3 := by z_ring
              _ = (UnitCoset.toZ eps c3 * v3 ^ 3) * (v1 * v2 * Zs.conj w) ^ 3 := by rw [hv3]
              _ = UnitCoset.toZ eps c3 * (v3 * v1 * v2 * Zs.conj w) ^ 3 := by z_ring
  exact hmain u.b.natAbs u rfl hu







/-! ### Generic mod-9 congruence helpers for cubic forms -/

def M9 (a b : Int) : Prop := a % 9 = b % 9

theorem m9_add {a b c d : Int} (h1 : M9 a b) (h2 : M9 c d) : M9 (a + c) (b + d) := by
  unfold M9 at *
  calc (a + c) % 9 = (a % 9 + c % 9) % 9 := Int.add_emod a c 9
    _ = (b % 9 + d % 9) % 9 := by rw [h1, h2]
    _ = (b + d) % 9 := (Int.add_emod b d 9).symm

theorem m9_mul {a b c d : Int} (h1 : M9 a b) (h2 : M9 c d) : M9 (a * c) (b * d) := by
  unfold M9 at *
  calc (a * c) % 9 = (a % 9 * (c % 9)) % 9 := Int.mul_emod a c 9
    _ = (b % 9 * (d % 9)) % 9 := by rw [h1, h2]
    _ = (b * d) % 9 := (Int.mul_emod b d 9).symm

theorem m9_refl (a : Int) : M9 a a := rfl

theorem m9_pow {a b : Int} (h : M9 a b) : ∀ n : Nat, M9 (a ^ n) (b ^ n)
  | 0 => by unfold M9; simp
  | n + 1 => by
      have ih := m9_pow h n
      simpa [Int.pow_succ] using m9_mul ih h

theorem m9_self (x : Int) : M9 x (x % 9) := by
  unfold M9
  exact (Int.emod_emod x 9).symm

/-- A general cubic binary form modulo 9 depends only on the residues of its arguments. -/
def cubic9 (A B C E x y : Int) : Int :=
  A * (x ^ 3) + B * ((x ^ 2) * y) + C * (x * (y ^ 2)) + E * (y ^ 3)

theorem cubic9_mod9 (A B C E x y : Int) :
    M9 (cubic9 A B C E x y) (cubic9 A B C E (x % 9) (y % 9)) := by
  have hx9 : M9 x (x % 9) := m9_self x
  have hy9 : M9 y (y % 9) := m9_self y
  have h3x : M9 (x ^ 3) ((x % 9) ^ 3) := m9_pow hx9 3
  have h2x : M9 (x ^ 2) ((x % 9) ^ 2) := m9_pow hx9 2
  have h2y : M9 (y ^ 2) ((y % 9) ^ 2) := m9_pow hy9 2
  have h3y : M9 (y ^ 3) ((y % 9) ^ 3) := m9_pow hy9 3
  have hx2y : M9 ((x ^ 2) * y) (((x % 9) ^ 2) * (y % 9)) := m9_mul h2x hy9
  have hxy2 : M9 (x * (y ^ 2)) ((x % 9) * ((y % 9) ^ 2)) := m9_mul hx9 h2y
  have h1 : M9 (A * (x ^ 3)) (A * ((x % 9) ^ 3)) := m9_mul (m9_refl A) h3x
  have h2 : M9 (B * ((x ^ 2) * y)) (B * (((x % 9) ^ 2) * (y % 9))) := m9_mul (m9_refl B) hx2y
  have h3 : M9 (C * (x * (y ^ 2))) (C * ((x % 9) * ((y % 9) ^ 2))) := m9_mul (m9_refl C) hxy2
  have h4 : M9 (E * (y ^ 3)) (E * ((y % 9) ^ 3)) := m9_mul (m9_refl E) h3y
  exact m9_add (m9_add (m9_add h1 h2) h3) h4


#print axioms QR.inIdeal_gen
#print axioms QR.unit_mod_cubes
#print axioms QR.cubic9_mod9

end QR

namespace B37B61B157

open QR

local macro "zr" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, QR.Zs.add, QR.Zs.sub, QR.Zs.neg, QR.Zs.mul, QR.Zs.conj, QR.Zs.scale, QR.Zs.zero, QR.Zs.one] <;> grind))

/-! ### Modular-residue wrappers -/

private theorem emod_eq_of_dvd_sub {n x y : Int} (h : n ∣ x - y) : x % n = y % n := by
  rcases h with ⟨k, hk⟩
  have hx : x = y + n * k := by omega
  rw [hx, Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]

private theorem root_mod_two {n : Nat} {D : Int} (hn : 0 < n) (r1 r2 : Nat)
    (hroots : ∀ r : Fin n,
      (((r.val : Int) * (r.val : Int) - D) % (n : Int) = 0) → r.val = r1 ∨ r.val = r2)
    {b : Int} (hb : (n : Int) ∣ b * b - D) :
    b % (n : Int) = (r1 : Int) ∨ b % (n : Int) = (r2 : Int) := by
  have hmod : (b * b - D) % (n : Int) = 0 := Int.emod_eq_zero_of_dvd hb
  have hred : (b * b - D) % (n : Int) =
      (((b % (n : Int)) * (b % (n : Int)) - D) % (n : Int)) := by
    simp only [Int.sub_emod, Int.mul_emod, Int.emod_emod]
  have hmod2 : (((b % (n : Int)) * (b % (n : Int)) - D) % (n : Int)) = 0 := by
    rw [← hred]; exact hmod
  have hb0 : 0 ≤ b % (n : Int) := Int.emod_nonneg b (by omega)
  have hb1 : b % (n : Int) < (n : Int) := Int.emod_lt_of_pos b (by omega)
  let u : Fin n := ⟨(b % (n : Int)).toNat, by omega⟩
  have hu : (u.val : Int) = b % (n : Int) := by
    simp only [u]; omega
  have hu2 : (((u.val : Int) * (u.val : Int) - D) % (n : Int)) = 0 := by
    rwa [hu]
  have hr := hroots u hu2
  rcases hr with h | h
  · left; rw [← hu]; exact_mod_cast h
  · right; rw [← hu]; exact_mod_cast h

private theorem no_root_mod {n : Nat} {D : Int} (hn : 0 < n)
    (hroots : ∀ r : Fin n,
      (((r.val : Int) * (r.val : Int) - D) % (n : Int)) ≠ 0)
    {b : Int} (hb : (n : Int) ∣ b * b - D) : False := by
  have hmod : (b * b - D) % (n : Int) = 0 := Int.emod_eq_zero_of_dvd hb
  have hred : (b * b - D) % (n : Int) =
      (((b % (n : Int)) * (b % (n : Int)) - D) % (n : Int)) := by
    simp only [Int.sub_emod, Int.mul_emod, Int.emod_emod]
  have hmod2 : (((b % (n : Int)) * (b % (n : Int)) - D) % (n : Int)) = 0 := by
    rw [← hred]; exact hmod
  have hb0 : 0 ≤ b % (n : Int) := Int.emod_nonneg b (by omega)
  have hb1 : b % (n : Int) < (n : Int) := Int.emod_lt_of_pos b (by omega)
  let u : Fin n := ⟨(b % (n : Int)).toNat, by omega⟩
  have hu : (u.val : Int) = b % (n : Int) := by
    simp only [u]; omega
  have hu2 : (((u.val : Int) * (u.val : Int) - D) % (n : Int)) = 0 := by
    rwa [hu]
  exact hroots u hu2

private theorem dvd_of_sq_of_fin {b : Nat} (hb : 0 < b)
    (hroot : ∀ r : Fin b, (((r.val : Int) * (r.val : Int)) % (b : Int) = 0) → r.val = 0)
    {x : Int} (h : (b : Int) ∣ x * x) : (b : Int) ∣ x := by
  have hmod : (x * x) % (b : Int) = 0 := Int.emod_eq_zero_of_dvd h
  have hred : (x * x) % (b : Int) = (((x % (b : Int)) * (x % (b : Int))) % (b : Int)) := by
    simp only [Int.mul_emod, Int.emod_emod]
  have hmod2 : (((x % (b : Int)) * (x % (b : Int))) % (b : Int)) = 0 := by
    rw [← hred]; exact hmod
  have hx0 : 0 ≤ x % (b : Int) := Int.emod_nonneg x (by omega)
  have hx1 : x % (b : Int) < (b : Int) := Int.emod_lt_of_pos x (by omega)
  let u : Fin b := ⟨(x % (b : Int)).toNat, by omega⟩
  have hu : (u.val : Int) = x % (b : Int) := by
    simp only [u]; omega
  have hu2 : (((u.val : Int) * (u.val : Int)) % (b : Int)) = 0 := by
    rwa [hu]
  have hzero : u.val = 0 := hroot u hu2
  apply Int.dvd_of_emod_eq_zero
  have hx : x % (b : Int) = 0 := by
    rw [← hu]; exact_mod_cast hzero
  exact hx

private theorem two_sq_not_of_fin {b : Nat} (hb : 0 < b)
    (hnot : ∀ r : Fin b,
      (2 * ((r.val : Int) * (r.val : Int))) % (b : Int) ≠ 1 ∧
      (2 * ((r.val : Int) * (r.val : Int))) % (b : Int) ≠ (b : Int) - 1)
    (r : Int) : (2 * (r * r)) % (b : Int) ≠ 1 ∧
      (2 * (r * r)) % (b : Int) ≠ (b : Int) - 1 := by
  have hred : (2 * (r * r)) % (b : Int) =
      (2 * ((r % (b : Int)) * (r % (b : Int)))) % (b : Int) := by
    simp only [Int.mul_emod, Int.emod_emod]
  rw [hred]
  have hr0 : 0 ≤ r % (b : Int) := Int.emod_nonneg r (by omega)
  have hr1 : r % (b : Int) < (b : Int) := Int.emod_lt_of_pos r (by omega)
  let u : Fin b := ⟨(r % (b : Int)).toNat, by omega⟩
  have hu : (u.val : Int) = r % (b : Int) := by
    simp only [u]; omega
  have h := hnot u
  rwa [hu] at h

private theorem two_dvd_of_odd_mul {b z : Int} (hb : b % 2 = 1)
    (h : (2 : Int) ∣ b * z) : (2 : Int) ∣ z := by
  rcases h with ⟨k, hk⟩
  have hmod : (b * z) % 2 = 0 := by rw [hk, Int.mul_emod_right]
  have hz0 : 0 ≤ z % 2 := Int.emod_nonneg z (by decide)
  have hz1 : z % 2 < 2 := Int.emod_lt_of_pos z (by decide)
  have hzcase : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases hzcase with h0 | h1
  · exact Int.dvd_of_emod_eq_zero h0
  · exfalso
    have h1' : (b * z) % 2 = 1 := by
      rw [Int.mul_emod, hb, h1]; decide
    omega

private theorem two_dvd_of_two_dvd_sq {z : Int} (h : (2 : Int) ∣ z * z) : (2 : Int) ∣ z := by
  have hmod : (z * z) % 2 = 0 := Int.emod_eq_zero_of_dvd h
  have hz0 : 0 ≤ z % 2 := Int.emod_nonneg z (by decide)
  have hz1 : z % 2 < 2 := Int.emod_lt_of_pos z (by decide)
  have hzcase : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases hzcase with h0 | h1
  · exact Int.dvd_of_emod_eq_zero h0
  · exfalso
    have h1' : (z * z) % 2 = 1 := by
      rw [Int.mul_emod, h1]; decide
    omega

/-- `N(x) = ±8b` forces `x = 2y` with `N(y) = ±2b`. -/
private theorem split_8b {b : Nat} (hb : b % 2 = 1) (x : Zs (2 * (b : Int)))
    (h : Zs.norm x = 8 * (b : Int) ∨ Zs.norm x = -(8 * (b : Int))) :
    ∃ y : Zs (2 * (b : Int)), x = Zs.scale 2 y ∧
      (Zs.norm y = 2 * (b : Int) ∨ Zs.norm y = -(2 * (b : Int))) := by
  have hbI : (b : Int) % 2 = 1 := by omega
  have h2x : (2 : Int) ∣ x.a := by
    apply (two_dvd_norm_iff (D := 2 * (b : Int)) (by exact ⟨(b : Int), rfl⟩) x).mp
    rcases h with h | h
    · rw [h]; exact ⟨4 * (b : Int), by grind⟩
    · rw [h]; exact ⟨-4 * (b : Int), by grind⟩
  rcases h2x with ⟨xa, hxa⟩
  have hb2 : (2 : Int) ∣ (b : Int) * (x.b * x.b) := by
    unfold Zs.norm at h
    rw [hxa] at h
    rcases h with h | h
    · refine ⟨xa * xa - 2 * (b : Int), ?_⟩; grind
    · refine ⟨xa * xa + 2 * (b : Int), ?_⟩; grind
  have h2b2 : (2 : Int) ∣ x.b * x.b := two_dvd_of_odd_mul hbI hb2
  have h2b : (2 : Int) ∣ x.b := two_dvd_of_two_dvd_sq h2b2
  rcases h2b with ⟨xb, hxb⟩
  refine ⟨(⟨xa, xb⟩ : Zs (2 * (b : Int))), ?_, ?_⟩
  · ext
    · simp only [Zs.scale]; exact hxa
    · simp only [Zs.scale]; exact hxb
  · have h4 : 4 * Zs.norm (⟨xa, xb⟩ : Zs (2 * (b : Int))) = 8 * (b : Int) ∨
        4 * Zs.norm (⟨xa, xb⟩ : Zs (2 * (b : Int))) = -(8 * (b : Int)) := by
      rcases h with h | h <;> unfold Zs.norm at h ⊢ <;> rw [hxa, hxb] at h
      · left; grind
      · right; grind
    rcases h4 with h4 | h4
    · left; omega
    · right; omega

/-- `N(x) = ±2b` forces `x = √(2b) · u` with `|N(u)| = 1`. -/
private theorem split_2b {b : Nat} (hb : b % 2 = 1)
    (hbsq : ∀ z : Int, (b : Int) ∣ z * z → (b : Int) ∣ z)
    (x : Zs (2 * (b : Int)))
    (h : Zs.norm x = 2 * (b : Int) ∨ Zs.norm x = -(2 * (b : Int))) :
    ∃ u : Zs (2 * (b : Int)), x = (⟨0, 1⟩ : Zs (2 * (b : Int))) * u ∧
      (Zs.norm u = 1 ∨ Zs.norm u = -1) := by
  have hbI : (b : Int) % 2 = 1 := by omega
  have h2x : (2 : Int) ∣ x.a := by
    apply (two_dvd_norm_iff (D := 2 * (b : Int)) (by exact ⟨(b : Int), rfl⟩) x).mp
    rcases h with h | h
    · rw [h]; exact ⟨(b : Int), by grind⟩
    · rw [h]; exact ⟨-(b : Int), by grind⟩
  have hb_x2 : (b : Int) ∣ x.a * x.a := by
    unfold Zs.norm at h
    rcases h with h | h
    · refine ⟨2 * (x.b * x.b) + 2, ?_⟩; grind
    · refine ⟨2 * (x.b * x.b) - 2, ?_⟩; grind
  have hbx : (b : Int) ∣ x.a := hbsq x.a hb_x2
  rcases h2x with ⟨k2, hk2⟩
  rcases hbx with ⟨kb, hkb⟩
  have hb2k : (b : Int) ∣ (2 : Int) * k2 := by
    refine ⟨kb, ?_⟩
    rw [← hkb, hk2]
  have hbk : (b : Int) ∣ k2 := by
    rcases hb2k with ⟨t, ht⟩
    have hb2t : (2 : Int) ∣ (b : Int) * t := by
      refine ⟨k2, ?_⟩
      rw [ht]
    have h2t : (2 : Int) ∣ t := two_dvd_of_odd_mul hbI hb2t
    rcases h2t with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have h2k : (2 : Int) * k2 = 2 * ((b : Int) * s) := by rw [ht, hs]; grind
    exact Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) h2k
  rcases hbk with ⟨c, hc⟩
  have hxa : x.a = 2 * (b : Int) * c := by rw [hk2, hc]; grind
  refine ⟨(⟨x.b, c⟩ : Zs (2 * (b : Int))), ?_, ?_⟩
  · ext
    · simp only [HMul.hMul, Mul.mul, Zs.mul, hxa]; grind
    · simp only [HMul.hMul, Mul.mul, Zs.mul]; grind
  · -- norm calculation
    unfold Zs.norm at h
    rw [hxa] at h
    clear hbsq
    rcases h with h | h
    · have h1 : (2 * (b : Int)) * (2 * (b : Int) * (c * c) - x.b * x.b - 1) = 0 := by grind
      rcases Int.mul_eq_zero.mp h1 with h2 | hq
      · have hbne : (b : Int) ≠ 0 := by omega
        omega
      · right; unfold Zs.norm; grind
    · have h1 : (2 * (b : Int)) * (2 * (b : Int) * (c * c) - x.b * x.b + 1) = 0 := by grind
      rcases Int.mul_eq_zero.mp h1 with h2 | hq
      · have hbne : (b : Int) ≠ 0 := by omega
        omega
      · left; unfold Zs.norm; grind

private theorem dvd_sq_of_norm_plus_b {b a c : Int}
    (h : a * a - 2 * b * (c * c) = b) : b ∣ a * a := by
  refine ⟨2 * (c * c) + 1, ?_⟩
  grind

private theorem dvd_sq_of_norm_minus_b {b a c : Int}
    (h : a * a - 2 * b * (c * c) = -(b)) : b ∣ a * a := by
  refine ⟨2 * (c * c) - 1, ?_⟩
  grind

/-- `N(x) = ±b` is impossible for odd `b ≥ 2` with `2r² ≢ ±1 (mod b)` and
    `b ∣ r² → b ∣ r`. -/
private theorem norm_ne_pm_b {b : Nat} (hb2 : 2 ≤ b)
    (hbsq : ∀ z : Int, (b : Int) ∣ z * z → (b : Int) ∣ z)
    (htwo : ∀ r : Int, (2 * (r * r)) % (b : Int) ≠ 1 ∧
      (2 * (r * r)) % (b : Int) ≠ (b : Int) - 1)
    (x : Zs (2 * (b : Int))) :
    Zs.norm x ≠ (b : Int) ∧ Zs.norm x ≠ -(b : Int) := by
  constructor
  · intro h
    unfold Zs.norm at h
    have hb_x2 : (b : Int) ∣ x.a * x.a := dvd_sq_of_norm_plus_b (b := (b : Int)) (a := x.a) (c := x.b) h
    rcases hbsq x.a hb_x2 with ⟨k, hk⟩
    clear hbsq
    have hb : (2 * (x.b * x.b)) % (b : Int) = (b : Int) - 1 := by
      have h1 : x.a * x.a - 2 * (b : Int) * (x.b * x.b) = (b : Int) := h
      rw [hk] at h1
      have h2 : (b : Int) * ((b : Int) * (k * k) - 2 * (x.b * x.b)) = (b : Int) := by grind
      have h3 : (b : Int) * (k * k) - 2 * (x.b * x.b) = 1 := by
        have h2' : (b : Int) * ((b : Int) * (k * k) - 2 * (x.b * x.b)) = (b : Int) * 1 := by
          simpa using h2
        exact Int.eq_of_mul_eq_mul_left (by omega : (b : Int) ≠ 0) h2'
      have h4 : 2 * (x.b * x.b) = (b : Int) * (k * k) - 1 := by omega
      have hdiff : (b : Int) ∣ 2 * (x.b * x.b) - ((b : Int) - 1) := by
        refine ⟨k * k - 1, ?_⟩
        rw [h4]; grind
      have hmod := emod_eq_of_dvd_sub hdiff
      have hR : ((b : Int) - 1) % (b : Int) = (b : Int) - 1 :=
        Int.emod_eq_of_lt (a := (b : Int) - 1) (b := (b : Int)) (by omega) (by omega)
      rw [hR] at hmod
      exact hmod
    exact (htwo x.b).2 hb
  · intro h
    unfold Zs.norm at h
    have hb_x2 : (b : Int) ∣ x.a * x.a := dvd_sq_of_norm_minus_b (b := (b : Int)) (a := x.a) (c := x.b) h
    rcases hbsq x.a hb_x2 with ⟨k, hk⟩
    clear hbsq
    have hb : (2 * (x.b * x.b)) % (b : Int) = 1 := by
      have h1 : x.a * x.a - 2 * (b : Int) * (x.b * x.b) = -(b : Int) := h
      rw [hk] at h1
      have h2 : (b : Int) * ((b : Int) * (k * k) - 2 * (x.b * x.b)) = -(b : Int) := by grind
      have h3 : (b : Int) * (k * k) - 2 * (x.b * x.b) = -1 := by
        have h2' : (b : Int) * ((b : Int) * (k * k) - 2 * (x.b * x.b)) = (b : Int) * (-1) := by
          simpa using h2
        exact Int.eq_of_mul_eq_mul_left (by omega : (b : Int) ≠ 0) h2'
      have h4 : 2 * (x.b * x.b) = (b : Int) * (k * k) + 1 := by omega
      have hdiff : (b : Int) ∣ 2 * (x.b * x.b) - 1 := by
        refine ⟨k * k, ?_⟩
        rw [h4]; grind
      have hmod := emod_eq_of_dvd_sub hdiff
      have hR : (1 : Int) % (b : Int) = 1 :=
        Int.emod_eq_of_lt (a := 1) (b := (b : Int)) (by omega) (by omega)
      rw [hR] at hmod
      exact hmod
    exact (htwo x.b).1 hb

private theorem unit_coset_conj {D : Int} {eps epsInv : Zs D}
    (hmul : eps * epsInv = 1) (hconj : Zs.conj eps = -epsInv) :
    ∀ c : UnitCoset, ∃ (c' : UnitCoset) (v : Zs D),
      Zs.conj (UnitCoset.toZ eps c) = UnitCoset.toZ eps c' * v ^ 3 := by
  have hmul_a : eps.a * epsInv.a + D * eps.b * epsInv.b = 1 := by
    have h := congrArg (fun z : Zs D => z.a) hmul
    simp only [HMul.hMul, Mul.mul, OfNat.ofNat, Zs.mul, Zs.one] at h
    exact h
  have hmul_b : eps.a * epsInv.b + eps.b * epsInv.a = 0 := by
    have h := congrArg (fun z : Zs D => z.b) hmul
    simp only [HMul.hMul, Mul.mul, OfNat.ofNat, Zs.mul, Zs.one] at h
    exact h
  intro c
  cases c
  · refine ⟨.one, 1, ?_⟩
    have h1 : (1 : Zs D) ^ 3 = 1 := by
      simp only [Zs.pow_succ, Zs.pow_zero, Zs.mul_one]
    simp only [UnitCoset.toZ]
    rw [h1, Zs.one_mul]
    zr
  · refine ⟨.eps2, -epsInv, ?_⟩
    change Zs.conj eps = (eps * eps) * (-epsInv) ^ 3
    rw [hconj, Zs.cube_eq]
    zr
  · refine ⟨.eps, epsInv, ?_⟩
    change Zs.conj (eps * eps) = eps * epsInv ^ 3
    rw [Zs.conj_mul, hconj, Zs.cube_eq]
    zr

/-! ### Divisibility helpers and extraction core -/

private theorem mem_conj_mul_scale {D : Int} {A : Nat} {b : Int}
    (hD : (A : Int) ∣ (b * b - D))
    {π z : Zs D} (hπ : InIdeal D A b π) (hz : InIdeal D A b z) :
    ∃ q : Zs D, z * Zs.conj π = Zs.scale (A : Int) q := by
  rcases hD with ⟨t, ht⟩
  rcases hπ with ⟨k, hk⟩
  rcases hz with ⟨m, hm⟩
  have hpa : π.a = b * π.b + (A : Int) * k := by omega
  have hza : z.a = b * z.b + (A : Int) * m := by omega
  have hb2 : b * b = D + (A : Int) * t := by omega
  refine ⟨⟨t * z.b * π.b + b * z.b * k + b * π.b * m + (A : Int) * m * k,
    z.b * k - m * π.b⟩, ?_⟩
  ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj, Zs.scale] <;>
    rw [hza, hpa] <;> grind

private theorem dvd_of_inIdeal_norm {D : Int} {A : Nat} {b : Int}
    (hD : (A : Int) ∣ (b * b - D)) (hA : 0 < A)
    {π z : Zs D} (hπ : InIdeal D A b π) (hz : InIdeal D A b z)
    (hn : Zs.norm π = (A : Int) ∨ Zs.norm π = -(A : Int)) : Zs.Dvd π z := by
  rcases mem_conj_mul_scale hD hπ hz with ⟨q, hq⟩
  have hn0 : Zs.norm π ≠ 0 := by rcases hn with h | h <;> omega
  rw [Zs.dvd_iff_scale_dvd hn0]
  rcases hn with h | h
  · exact ⟨q, by rw [h]; exact hq⟩
  · refine ⟨-q, ?_⟩
    have hsc : Zs.scale (-(A : Int)) (-q) = Zs.scale (A : Int) q := by zr
    rw [h, hsc]
    exact hq

private theorem dvd_scale_two_of_inIdeal_norm {D : Int} {A : Nat} {b : Int}
    (hD : (A : Int) ∣ (b * b - D)) (hA : 0 < A)
    {π z : Zs D} (hπ : InIdeal D A b π) (hz : InIdeal D A b z)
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
    have hsc : Zs.scale (-(2 * (A : Int))) (-q) = Zs.scale (2 * (A : Int)) q := by zr
    rw [h, hsc]
    exact h2

private theorem dvd_of_scaled {A d e n q : Int} (hd : 0 < d)
    (h : n * q = d * e) (hn : (A * d) ∣ n) : (A : Int) ∣ e := by
  rcases hn with ⟨t, ht⟩
  have h1 : d * (A * t * q) = d * e := by rw [← h, ht]; grind
  have h2 : A * t * q = e := Int.eq_of_mul_eq_mul_left (by omega : d ≠ 0) h1
  refine ⟨t * q, ?_⟩
  rw [← h2]; grind

private theorem factor_scale_b {D : Int} {m : Int} {ρ γ β : Zs D}
    (h : Zs.scale m β = ρ * γ) :
    m * Zs.norm β * (Zs.conj ρ).b = Zs.norm ρ * (γ * Zs.conj β).b := by
  have h1 : Zs.conj ρ * (Zs.scale m β * Zs.conj β) =
      Zs.conj ρ * ((ρ * γ) * Zs.conj β) := by
    rw [h]
  have h2 : Zs.conj ρ * (Zs.scale m β * Zs.conj β) =
      Zs.scale (m * Zs.norm β) (Zs.conj ρ) := by
    rw [Zs.scale_mul_left, Zs.mul_conj, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one]
  have h3 : Zs.conj ρ * ((ρ * γ) * Zs.conj β) =
      Zs.scale (Zs.norm ρ) (γ * Zs.conj β) := by
    calc Zs.conj ρ * ((ρ * γ) * Zs.conj β)
        = (Zs.conj ρ * ρ) * (γ * Zs.conj β) := by zr
      _ = Zs.scale (Zs.norm ρ) 1 * (γ * Zs.conj β) := by rw [Zs.conj_mul_self]
      _ = Zs.scale (Zs.norm ρ) (γ * Zs.conj β) := by rw [Zs.scale_mul_left, Zs.one_mul]
  have hb := congrArg Zs.b h1
  rw [h2, h3] at hb
  simpa only [Zs.scale] using hb

private theorem inIdeal_of_scaled_factor {D : Int} {A : Nat} {X : Int} {m d : Int} {ρ γ β : Zs D}
    (hd : 0 < d) (hm : m ≠ 0)
    (hβin : InIdeal D A X β)
    (hρ : Zs.scale m β = ρ * γ)
    (hρnorm : Zs.norm ρ = m * d ∨ Zs.norm ρ = -(m * d))
    (hAd : (A : Int) * d ∣ Zs.norm β)
    (hcancel : ∀ k : Int, (A : Int) ∣ β.b * k → (A : Int) ∣ k) :
    InIdeal D A X γ := by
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

private theorem normβ_div {D : Int} {n : Int} (A : Nat) (β : Zs D)
    (hβnorm : Zs.norm β = n * (A : Int) ^ 3 ∨ Zs.norm β = -(n * (A : Int) ^ 3)) :
    ((A : Int) * (A : Int)) ∣ Zs.norm β ∧
      ((A : Int) * ((A : Int) * (A : Int))) ∣ Zs.norm β := by
  constructor
  · rcases hβnorm with h | h
    · refine ⟨n * (A : Int), ?_⟩; rw [h]; grind
    · refine ⟨-(n * (A : Int)), ?_⟩; rw [h]; grind
  · rcases hβnorm with h | h
    · refine ⟨n, ?_⟩; rw [h]; grind
    · refine ⟨-n, ?_⟩; rw [h]; grind

private theorem extract_core {b : Nat} (hb : b % 2 = 1) (hb2 : 2 ≤ b)
    (hbsq : ∀ z : Int, (b : Int) ∣ z * z → (b : Int) ∣ z)
    (htwo : ∀ r : Int, (2 * (r * r)) % (b : Int) ≠ 1 ∧
      (2 * (r * r)) % (b : Int) ≠ (b : Int) - 1)
    (hgen : ∀ (a : Nat), 0 < a → ∀ (bb : Int), (a : Int) ∣ (bb * bb - 2 * (b : Int)) →
      (∃ π : Zs (2 * (b : Int)), (Zs.norm π).natAbs = a ∧
        ∀ z : Zs (2 * (b : Int)), InIdeal (2 * (b : Int)) a bb z → Zs.Dvd π z) ∨
      (∃ π : Zs (2 * (b : Int)), (Zs.norm π).natAbs = 2 * a ∧
        ∀ z : Zs (2 * (b : Int)), InIdeal (2 * (b : Int)) a bb z → Zs.Dvd π (Zs.scale 2 z)))
    (A : Nat) (hA : 0 < A) (X : Int) (hI : (A : Int) ∣ (X * X - 2 * (b : Int)))
    (β : Zs (2 * (b : Int))) (hβin : InIdeal (2 * (b : Int)) A X β)
    (hβnorm : Zs.norm β = (b : Int) * (A : Int) ^ 3 ∨
      Zs.norm β = -((b : Int) * (A : Int) ^ 3))
    (hcop : ∃ u v : Int, u * β.b + v * β.a = 1) :
    ∃ (u π : Zs (2 * (b : Int))), (Zs.norm u = 1 ∨ Zs.norm u = -1) ∧
      Zs.scale 4 β = π ^ 3 * (⟨0, 1⟩ : Zs (2 * (b : Int))) * u := by
  have hA_ne0 : (A : Int) ≠ 0 := by omega
  have hdvd_cancel : ∀ k : Int, (A : Int) ∣ β.b * k → (A : Int) ∣ k := by
    intro k hk
    rcases hcop with ⟨u0, v0, huv⟩
    rcases hβin with ⟨m, hm⟩
    have hpa : β.a = X * β.b + (A : Int) * m := by omega
    rcases hk with ⟨t, ht⟩
    refine ⟨(u0 + v0 * X) * t + v0 * m * k, ?_⟩
    grind
  rcases hgen A hA X hI with ⟨π, hπabs, hdiv⟩ | ⟨π, hπabs, hdiv⟩
  · -- Case 1: `|N π| = A`, impossible
    exfalso
    have hπsign : Zs.norm π = (A : Int) ∨ Zs.norm π = -(A : Int) := by
      rcases Int.natAbs_eq (Zs.norm π) with h | h
      · left; rw [h, hπabs]
      · right; rw [h, hπabs]
    rcases hdiv β hβin with ⟨β1, hβ1⟩
    have hβ1in : InIdeal (2 * (b : Int)) A X β1 :=
      inIdeal_of_scaled_factor (D := 2 * (b : Int)) (A := A) (X := X) (m := 1) (d := (A : Int))
        (ρ := π) (γ := β1) (β := β) (by omega) (by decide) hβin
        (by rw [Zs.scale_one]; exact hβ1)
        (by rcases hπsign with h | h
            · left; simpa using h
            · right; simpa using h)
        (normβ_div A β hβnorm).1 hdvd_cancel
    rcases hdiv β1 hβ1in with ⟨β2, hβ2⟩
    have hπsqnorm : Zs.norm (π * π) = (A : Int) * (A : Int) := by
      rw [Zs.norm_mul]
      rcases hπsign with h | h <;> rw [h] <;> grind
    have hβ2in : InIdeal (2 * (b : Int)) A X β2 :=
      inIdeal_of_scaled_factor (D := 2 * (b : Int)) (A := A) (X := X) (m := 1)
        (d := (A : Int) * (A : Int)) (ρ := π * π) (γ := β2) (β := β) (by
          have h := Nat.mul_pos hA hA
          have h' : ((A * A : Nat) : Int) = (A : Int) * (A : Int) := by push_cast; rfl
          rw [← h']; exact_mod_cast h)
        (by decide) hβin
        (by rw [Zs.scale_one, hβ1, hβ2]; zr)
        (by left; rw [hπsqnorm, Int.one_mul])
        (normβ_div A β hβnorm).2 hdvd_cancel
    rcases hdiv β2 hβ2in with ⟨β3, hβ3⟩
    have hβeq : β = π * (π * (π * β3)) := by rw [hβ1, hβ2, hβ3]
    have hnorm3 : Zs.norm β3 = (b : Int) ∨ Zs.norm β3 = -(b : Int) := by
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
    · exact (norm_ne_pm_b hb2 hbsq htwo β3).1 h3
    · exact (norm_ne_pm_b hb2 hbsq htwo β3).2 h3
  · -- Case 2: `|N π| = 2A`
    have hπsign : Zs.norm π = 2 * (A : Int) ∨ Zs.norm π = -(2 * (A : Int)) := by
      rcases Int.natAbs_eq (Zs.norm π) with h | h
      · left; rw [h, hπabs]; omega
      · right; rw [h, hπabs]; omega
    rcases hdiv β hβin with ⟨β1, hβ1⟩
    have hβ1in : InIdeal (2 * (b : Int)) A X β1 :=
      inIdeal_of_scaled_factor (D := 2 * (b : Int)) (A := A) (X := X) (m := 2) (d := (A : Int))
        (ρ := π) (γ := β1) (β := β) (by omega) (by decide) hβin hβ1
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
        _ = (π * π) * β2 := by zr
    have hβ2in : InIdeal (2 * (b : Int)) A X β2 :=
      inIdeal_of_scaled_factor (D := 2 * (b : Int)) (A := A) (X := X) (m := 4)
        (d := (A : Int) * (A : Int)) (ρ := π * π) (γ := β2) (β := β) (by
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
        _ = π ^ 3 * β3 := by rw [Zs.cube_eq]; zr
    have hfac8 : (8 : Int) * (A : Int) * (A : Int) * (A : Int) ≠ 0 := by
      exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (by decide) hA_ne0) hA_ne0) hA_ne0
    have hnorm3 : Zs.norm β3 = 8 * (b : Int) ∨ Zs.norm β3 = -(8 * (b : Int)) := by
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
    rcases split_8b hb β3 hnorm3 with ⟨β4, hβ3eq, hnorm4⟩
    rcases split_2b hb hbsq β4 hnorm4 with ⟨u, hβ4eq, hnormu⟩
    have h4β' : Zs.scale 4 β = π ^ 3 * β4 := by
      apply Zs.scale_cancel (by decide : (2 : Int) ≠ 0)
      calc Zs.scale 2 (Zs.scale 4 β) = Zs.scale 8 β := by rw [Zs.scale_scale]; congr 1
        _ = π ^ 3 * β3 := h8β
        _ = π ^ 3 * Zs.scale 2 β4 := by rw [hβ3eq]
        _ = Zs.scale 2 (π ^ 3 * β4) := by rw [Zs.scale_mul_right]
    refine ⟨u, π, hnormu, ?_⟩
    rw [h4β', hβ4eq]
    zr

/-! ### Generic unit descent for `ε = a0 + b0 √D` with `N(ε) = -1` -/

/-- If `N(ε) = -1` and `b0² < 2 a0`, then multiplication by `ε⁻¹ = -a0 + b0√D`
    strictly decreases the absolute value of the `√D`-coefficient of a unit
    with positive coordinates. -/
private theorem unit_pos_descent {D : Int} {a0 b0 : Int} (hb0 : 0 < b0)
    (hN : a0 * a0 - D * (b0 * b0) = -1) (hbig : b0 * b0 < 2 * a0)
    {u : Zs D} (hu : Zs.norm u = 1 ∨ Zs.norm u = -1)
    (ha : 0 < u.a) (hb : 0 < u.b) :
    ((u * (⟨-a0, b0⟩ : Zs D)).b).natAbs < u.b.natAbs := by
  have hu' : u.a * u.a - D * (u.b * u.b) = 1 ∨
      u.a * u.a - D * (u.b * u.b) = -1 := hu
  have hDval : D * (b0 * b0) = a0 * a0 + 1 := by omega
  have hsq' : b0 * b0 * (u.a * u.a) = (a0 * a0 + 1) * (u.b * u.b) + b0 * b0 ∨
      b0 * b0 * (u.a * u.a) = (a0 * a0 + 1) * (u.b * u.b) - b0 * b0 := by
    rcases hu' with h | h
    · left
      have hu_eq : u.a * u.a = D * (u.b * u.b) + 1 := by omega
      have h1 : b0 * b0 * (u.a * u.a) = b0 * b0 * (D * (u.b * u.b) + 1) := by
        rw [hu_eq]
      have h2 : b0 * b0 * (D * (u.b * u.b) + 1) =
          (a0 * a0 + 1) * (u.b * u.b) + b0 * b0 := by grind
      rw [h1, h2]
    · right
      have hu_eq : u.a * u.a = D * (u.b * u.b) - 1 := by omega
      have h1 : b0 * b0 * (u.a * u.a) = b0 * b0 * (D * (u.b * u.b) - 1) := by
        rw [hu_eq]
      have h2 : b0 * b0 * (D * (u.b * u.b) - 1) =
          (a0 * a0 + 1) * (u.b * u.b) - b0 * b0 := by grind
      rw [h1, h2]
  have hbsq : 0 < b0 * b0 := Int.mul_pos hb0 hb0
  have ha0 : 0 < a0 := by omega
  have hbge1 : (1 : Int) ≤ u.b := by omega
  have hb1 : 1 ≤ u.b * u.b := by
    have hm := Int.mul_le_mul hbge1 hbge1 (by decide : (0 : Int) ≤ 1) (by omega : (0 : Int) ≤ u.b)
    omega
  have hgap : 0 < 2 * a0 * (u.b * u.b) - b0 * b0 := by
    have hna : 0 ≤ 2 * a0 := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hb1 hna
    omega
  have hlow : (a0 - 1) * u.b < b0 * u.a := by
    by_cases hlt : (a0 - 1) * u.b < b0 * u.a
    · exact hlt
    · exfalso
      have hle' : b0 * u.a ≤ (a0 - 1) * u.b := by omega
      have h_lhs_nn : 0 ≤ b0 * u.a := Int.mul_nonneg (by omega) (by omega)
      have h_a0 : 0 ≤ a0 - 1 := by omega
      have h_rhs_nn : 0 ≤ (a0 - 1) * u.b := Int.mul_nonneg h_a0 (by omega)
      have hmul := Int.mul_le_mul hle' hle' h_lhs_nn h_rhs_nn
      have hmul' : b0 * b0 * (u.a * u.a) ≤ (a0 - 1) * (a0 - 1) * (u.b * u.b) := by
        have h1 : (b0 * u.a) * (b0 * u.a) = b0 * b0 * (u.a * u.a) := by grind
        have h2 : ((a0 - 1) * u.b) * ((a0 - 1) * u.b) =
            (a0 - 1) * (a0 - 1) * (u.b * u.b) := by grind
        rw [h1, h2] at hmul
        exact hmul
      have hbase : (a0 - 1) * (a0 - 1) * (u.b * u.b) <
          (a0 * a0 + 1) * (u.b * u.b) - b0 * b0 := by
        have hdiff : (a0 * a0 + 1) * (u.b * u.b) - b0 * b0 -
            (a0 - 1) * (a0 - 1) * (u.b * u.b) = 2 * a0 * (u.b * u.b) - b0 * b0 := by
          grind
        omega
      have hlower : (a0 * a0 + 1) * (u.b * u.b) - b0 * b0 ≤
          b0 * b0 * (u.a * u.a) := by
        rcases hsq' with hs | hs <;> rw [hs] <;> omega
      omega
  have hhigh : b0 * u.a < (a0 + 1) * u.b := by
    by_cases hlt : b0 * u.a < (a0 + 1) * u.b
    · exact hlt
    · exfalso
      have hle' : (a0 + 1) * u.b ≤ b0 * u.a := by omega
      have h_lhs_nn : 0 ≤ (a0 + 1) * u.b := Int.mul_nonneg (by omega) (by omega)
      have h_rhs_nn : 0 ≤ b0 * u.a := Int.mul_nonneg (by omega) (by omega)
      have hmul := Int.mul_le_mul hle' hle' h_lhs_nn h_rhs_nn
      have hmul' : (a0 + 1) * (a0 + 1) * (u.b * u.b) ≤
          b0 * b0 * (u.a * u.a) := by
        have h1 : ((a0 + 1) * u.b) * ((a0 + 1) * u.b) =
            (a0 + 1) * (a0 + 1) * (u.b * u.b) := by grind
        have h2 : (b0 * u.a) * (b0 * u.a) = b0 * b0 * (u.a * u.a) := by grind
        rw [h1, h2] at hmul
        exact hmul
      have hupper : b0 * b0 * (u.a * u.a) ≤
          (a0 * a0 + 1) * (u.b * u.b) + b0 * b0 := by
        rcases hsq' with hs | hs <;> rw [hs] <;> omega
      have hbase : (a0 * a0 + 1) * (u.b * u.b) + b0 * b0 <
          (a0 + 1) * (a0 + 1) * (u.b * u.b) := by
        have hdiff : (a0 + 1) * (a0 + 1) * (u.b * u.b) -
            ((a0 * a0 + 1) * (u.b * u.b) + b0 * b0) = 2 * a0 * (u.b * u.b) - b0 * b0 := by
          grind
        omega
      omega
  have hdb : (u * (⟨-a0, b0⟩ : Zs D)).b = b0 * u.a - a0 * u.b := by
    simp only [HMul.hMul, Mul.mul, Zs.mul]
    grind
  have hlow' : a0 * u.b - u.b < b0 * u.a := by
    have h1 : (a0 - 1) * u.b = a0 * u.b - u.b := by grind
    omega
  have hhigh' : b0 * u.a < a0 * u.b + u.b := by
    have h1 : (a0 + 1) * u.b = a0 * u.b + u.b := by grind
    omega
  have hE_low : -u.b < b0 * u.a - a0 * u.b := by omega
  have hE_high : b0 * u.a - a0 * u.b < u.b := by omega
  rw [hdb]
  have hub : ((u.b.natAbs : Nat) : Int) = u.b := Int.natAbs_of_nonneg (by omega)
  have hlt : (((b0 * u.a - a0 * u.b).natAbs : Nat) : Int) <
      ((u.b.natAbs : Nat) : Int) := by
    rw [hub]
    rcases Int.natAbs_eq (b0 * u.a - a0 * u.b) with hd | hd
    · omega
    · omega
  exact_mod_cast hlt

/-- Every unit of `Z[√D]` is a cube times one of `1, ε, ε²`, for
    `ε = a0 + b0√D` with `N(ε) = -1` and `b0² < 2 a0`. -/
private theorem unit_mod_cubes_branch (D a0 b0 : Int) (hD : 2 ≤ D)
    (hb0 : 0 < b0) (hN : a0 * a0 - D * (b0 * b0) = -1)
    (hbig : b0 * b0 < 2 * a0) (u : Zs D)
    (hu : Zs.norm u = 1 ∨ Zs.norm u = -1) :
    ∃ (c : UnitCoset) (w : Zs D),
      u = UnitCoset.toZ (⟨a0, b0⟩ : Zs D) c * w ^ 3 := by
  let eps : Zs D := ⟨a0, b0⟩
  let epsInv : Zs D := ⟨-a0, b0⟩
  have hmul' : epsInv * eps = 1 := by
    ext <;> simp only [eps, epsInv, HAdd.hAdd, Add.add, Neg.neg, HMul.hMul, Mul.mul,
      OfNat.ofNat, Zs.mul, Zs.one] <;> grind
  have hmul : eps * epsInv = 1 := by
    ext <;> simp only [eps, epsInv, HAdd.hAdd, Add.add, Neg.neg, HMul.hMul, Mul.mul,
      OfNat.ofNat, Zs.mul, Zs.one] <;> grind
  have hconj : Zs.conj eps = -epsInv := by
    ext
    · change a0 = -(-a0)
      omega
    · change -b0 = -b0
      rfl
  have hnorm_epsInv : Zs.norm epsInv = 1 ∨ Zs.norm epsInv = -1 := by
    right
    simp only [Zs.norm, epsInv]
    grind
  have hdesc : ∀ u : Zs D, (Zs.norm u = 1 ∨ Zs.norm u = -1) → 0 < u.a → 0 < u.b →
      ((u * epsInv).b).natAbs < u.b.natAbs := by
    intro u hu ha hb
    exact unit_pos_descent (D := D) (a0 := a0) (b0 := b0) hb0 hN hbig hu ha hb
  exact unit_mod_cubes D hD eps epsInv hmul'
    (unit_coset_conj (D := D) (eps := eps) (epsInv := epsInv) hmul hconj)
    hnorm_epsInv hdesc u hu

/-! ### Generic smallness for `D < A0²` -/

private theorem sq_ne_of_mod3 {D : Int} (hD : D % 3 = 2) (r : Int) : r * r ≠ D := by
  intro h
  have hr : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  have hs : (r * r) % 3 = 0 ∨ (r * r) % 3 = 1 := by
    rcases hr with h0 | h1 | h2
    · rw [Int.mul_emod, h0]; decide
    · rw [Int.mul_emod, h1]; decide
    · rw [Int.mul_emod, h2]; decide
  have hd : (r * r) % 3 = D % 3 := by rw [h]
  omega

private theorem inIdeal_small_gen {D : Int} {A0 : Nat} (hDpos : 0 < D) (hA0 : 2 ≤ A0)
    (hDsq : D < (A0 : Int) * (A0 : Int))
    (hsq : ∀ r : Int, r * r ≠ D) :
    ∀ a : Nat, A0 ≤ a → ∀ b : Int, (a : Int) ∣ (b * b - D) → ∀ r : Int,
      (a : Int) ∣ (b - r) → 2 * r.natAbs ≤ a → ∀ q : Int, r * r - D = (a : Int) * q →
      0 < q.natAbs ∧ q.natAbs < a := by
  intro a ha b _hb r _hbr hrle q hq
  have hr_lt : r.natAbs < a := by omega
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, Int.mul_zero] at hq
    exact hsq r (by omega)
  have hqpos : 0 < q.natAbs :=
    Nat.pos_of_ne_zero (by intro h; exact hq_ne (Int.natAbs_eq_zero.mp h))
  refine ⟨hqpos, ?_⟩
  have h1 : a * q.natAbs = (r * r - D).natAbs := by
    have h := congrArg Int.natAbs hq
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    exact h.symm
  have hDlt : D < (a : Int) * (a : Int) := by
    have hle : (A0 : Int) * (A0 : Int) ≤ (a : Int) * (a : Int) := by
      have h := Nat.mul_le_mul ha ha
      exact_mod_cast h
    omega
  have hlt : a * q.natAbs < a * a := by
    rw [h1]
    by_cases hcase : r * r ≤ D
    · have hna : ((r * r - D).natAbs : Int) = D - r * r := by
        rw [Int.ofNat_natAbs_of_nonpos (by omega : r * r - D ≤ 0)]; omega
      have hr2 : 0 ≤ r * r := by
        have h := Int.natAbs_mul_self (a := r); omega
      have h : ((r * r - D).natAbs : Int) < ((a * a : Nat) : Int) := by omega
      exact Int.ofNat_lt.mp h
    · have hna : ((r * r - D).natAbs : Int) = r * r - D := by
        rw [Int.natAbs_of_nonneg (by omega : 0 ≤ r * r - D)]
      have hr2lt : r * r < ((a * a : Nat) : Int) := by
        have h := Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt hr_lt) hr_lt (by omega : 0 < a)
        have h2 : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
        have h3 : ((a * a : Nat) : Int) = (a : Int) * (a : Int) := by simp
        omega
      have h : ((r * r - D).natAbs : Int) < ((a * a : Nat) : Int) := by omega
      exact Int.ofNat_lt.mp h
  exact Nat.lt_of_mul_lt_mul_left hlt

/-! ### Branch `b = 37`, `D = 74`, `A0 = 9` -/

private theorem inIdeal_base74 : ∀ a : Nat, 0 < a → a < 9 → ∀ bb : Int,
    (a : Int) ∣ (bb * bb - 74) →
    (∃ π : Zs 74, (Zs.norm π).natAbs = a ∧ ∀ z : Zs 74, InIdeal 74 a bb z → Zs.Dvd π z) ∨
    (∃ π : Zs 74, (Zs.norm π).natAbs = 2 * a ∧
      ∀ z : Zs 74, InIdeal 74 a bb z → Zs.Dvd π (Zs.scale 2 z)) := by
  intro a ha ha9 bb hbb
  have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine Or.inl ⟨(1 : Zs 74), ?_, ?_⟩
    · decide
    · intro z _
      exact ⟨z, (Zs.one_mul z).symm⟩
  · have hπin : InIdeal 74 2 bb (⟨2, 0⟩ : Zs 74) := by
      apply Int.dvd_of_emod_eq_zero
      show (2 - bb * 0) % 2 = 0
      rw [show 2 - bb * 0 = 2 by omega]; decide
    refine Or.inr ⟨(⟨2, 0⟩ : Zs 74), ?_, ?_⟩
    · decide
    · intro z hz
      exact dvd_scale_two_of_inIdeal_norm (D := 74) (A := 2) (b := bb) hbb (by omega) hπin hz (Or.inl (by decide))
  · exfalso
    exact no_root_mod (n := 3) (D := 74) (by decide) (by decide) hbb
  · exfalso
    exact no_root_mod (n := 4) (D := 74) (by decide) (by decide) hbb
  · have hb5 : bb % 5 = 2 ∨ bb % 5 = 3 :=
      root_mod_two (n := 5) (D := 74) (by decide) 2 3 (by decide) hbb
    rcases hb5 with hb2 | hb3
    · have hπin : InIdeal 74 5 bb (⟨-8, 1⟩ : Zs 74) := by
        apply Int.dvd_of_emod_eq_zero
        show (-8 - bb * 1) % 5 = 0
        rw [Int.sub_emod, Int.mul_emod, hb2]; decide
      refine Or.inr ⟨(⟨-8, 1⟩ : Zs 74), ?_, ?_⟩
      · decide
      · intro z hz
        exact dvd_scale_two_of_inIdeal_norm (D := 74) (A := 5) (b := bb) hbb (by omega) hπin hz (Or.inr (by decide))
    · have hπin : InIdeal 74 5 bb (⟨-8, -1⟩ : Zs 74) := by
        apply Int.dvd_of_emod_eq_zero
        show (-8 - bb * (-1)) % 5 = 0
        rw [Int.sub_emod, Int.mul_emod, hb3]; decide
      refine Or.inr ⟨(⟨-8, -1⟩ : Zs 74), ?_, ?_⟩
      · decide
      · intro z hz
        exact dvd_scale_two_of_inIdeal_norm (D := 74) (A := 5) (b := bb) hbb (by omega) hπin hz (Or.inr (by decide))
  · exfalso
    exact no_root_mod (n := 6) (D := 74) (by decide) (by decide) hbb
  · have hb7 : bb % 7 = 2 ∨ bb % 7 = 5 :=
      root_mod_two (n := 7) (D := 74) (by decide) 2 5 (by decide) hbb
    rcases hb7 with hb2 | hb5
    · have hπin : InIdeal 74 7 bb (⟨-17, 2⟩ : Zs 74) := by
        apply Int.dvd_of_emod_eq_zero
        show (-17 - bb * 2) % 7 = 0
        rw [Int.sub_emod, Int.mul_emod, hb2]; decide
      refine Or.inl ⟨(⟨-17, 2⟩ : Zs 74), ?_, ?_⟩
      · decide
      · intro z hz
        exact dvd_of_inIdeal_norm (D := 74) (A := 7) (b := bb) hbb (by omega) hπin hz (Or.inr (by decide))
    · have hπin : InIdeal 74 7 bb (⟨-17, -2⟩ : Zs 74) := by
        apply Int.dvd_of_emod_eq_zero
        show (-17 - bb * (-2)) % 7 = 0
        rw [Int.sub_emod, Int.mul_emod, hb5]; decide
      refine Or.inl ⟨(⟨-17, -2⟩ : Zs 74), ?_, ?_⟩
      · decide
      · intro z hz
        exact dvd_of_inIdeal_norm (D := 74) (A := 7) (b := bb) hbb (by omega) hπin hz (Or.inr (by decide))
  · exfalso
    exact no_root_mod (n := 8) (D := 74) (by decide) (by decide) hbb

private theorem inIdeal_gen74 : ∀ a : Nat, 0 < a → ∀ bb : Int,
    (a : Int) ∣ (bb * bb - 74) →
    (∃ π : Zs 74, (Zs.norm π).natAbs = a ∧ ∀ z : Zs 74, InIdeal 74 a bb z → Zs.Dvd π z) ∨
    (∃ π : Zs 74, (Zs.norm π).natAbs = 2 * a ∧
      ∀ z : Zs 74, InIdeal 74 a bb z → Zs.Dvd π (Zs.scale 2 z)) :=
  inIdeal_gen 74 9 inIdeal_base74
    (inIdeal_small_gen (D := 74) (A0 := 9) (by decide) (by decide) (by decide)
      (sq_ne_of_mod3 (D := 74) (by decide)))

/-! ### Branch `b = 61`, `D = 122`, `A0 = 12` -/

private theorem inIdeal_base122 : ∀ a : Nat, 0 < a → a < 12 → ∀ bb : Int,
    (a : Int) ∣ (bb * bb - 122) →
    (∃ π : Zs 122, (Zs.norm π).natAbs = a ∧ ∀ z : Zs 122, InIdeal 122 a bb z → Zs.Dvd π z) ∨
    (∃ π : Zs 122, (Zs.norm π).natAbs = 2 * a ∧
      ∀ z : Zs 122, InIdeal 122 a bb z → Zs.Dvd π (Zs.scale 2 z)) := by
  intro a ha ha12 bb hbb
  have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨
      a = 9 ∨ a = 10 ∨ a = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine Or.inl ⟨(1 : Zs 122), ?_, ?_⟩
    · decide
    · intro z _
      exact ⟨z, (Zs.one_mul z).symm⟩
  · have hπin : InIdeal 122 2 bb (⟨2, 0⟩ : Zs 122) := by
      apply Int.dvd_of_emod_eq_zero
      show (2 - bb * 0) % 2 = 0
      rw [show 2 - bb * 0 = 2 by omega]; decide
    refine Or.inr ⟨(⟨2, 0⟩ : Zs 122), ?_, ?_⟩
    · decide
    · intro z hz
      exact dvd_scale_two_of_inIdeal_norm (D := 122) (A := 2) (b := bb) hbb (by omega) hπin hz (Or.inl (by decide))
  · exfalso
    exact no_root_mod (n := 3) (D := 122) (by decide) (by decide) hbb
  · exfalso
    exact no_root_mod (n := 4) (D := 122) (by decide) (by decide) hbb
  · exfalso
    exact no_root_mod (n := 5) (D := 122) (by decide) (by decide) hbb
  · exfalso
    exact no_root_mod (n := 6) (D := 122) (by decide) (by decide) hbb
  · exfalso
    exact no_root_mod (n := 7) (D := 122) (by decide) (by decide) hbb
  · exfalso
    exact no_root_mod (n := 8) (D := 122) (by decide) (by decide) hbb
  · exfalso
    exact no_root_mod (n := 9) (D := 122) (by decide) (by decide) hbb
  · exfalso
    exact no_root_mod (n := 10) (D := 122) (by decide) (by decide) hbb
  · have hb11 : bb % 11 = 1 ∨ bb % 11 = 10 :=
      root_mod_two (n := 11) (D := 122) (by decide) 1 10 (by decide) hbb
    rcases hb11 with hb1 | hb10
    · have hπin : InIdeal 122 11 bb (⟨-10, 1⟩ : Zs 122) := by
        apply Int.dvd_of_emod_eq_zero
        show (-10 - bb * 1) % 11 = 0
        rw [Int.sub_emod, Int.mul_emod, hb1]; decide
      refine Or.inr ⟨(⟨-10, 1⟩ : Zs 122), ?_, ?_⟩
      · decide
      · intro z hz
        exact dvd_scale_two_of_inIdeal_norm (D := 122) (A := 11) (b := bb) hbb (by omega) hπin hz (Or.inr (by decide))
    · have hπin : InIdeal 122 11 bb (⟨-10, -1⟩ : Zs 122) := by
        apply Int.dvd_of_emod_eq_zero
        show (-10 - bb * (-1)) % 11 = 0
        rw [Int.sub_emod, Int.mul_emod, hb10]; decide
      refine Or.inr ⟨(⟨-10, -1⟩ : Zs 122), ?_, ?_⟩
      · decide
      · intro z hz
        exact dvd_scale_two_of_inIdeal_norm (D := 122) (A := 11) (b := bb) hbb (by omega) hπin hz (Or.inr (by decide))

private theorem inIdeal_gen122 : ∀ a : Nat, 0 < a → ∀ bb : Int,
    (a : Int) ∣ (bb * bb - 122) →
    (∃ π : Zs 122, (Zs.norm π).natAbs = a ∧ ∀ z : Zs 122, InIdeal 122 a bb z → Zs.Dvd π z) ∨
    (∃ π : Zs 122, (Zs.norm π).natAbs = 2 * a ∧
      ∀ z : Zs 122, InIdeal 122 a bb z → Zs.Dvd π (Zs.scale 2 z)) :=
  inIdeal_gen 122 12 inIdeal_base122
    (inIdeal_small_gen (D := 122) (A0 := 12) (by decide) (by decide) (by decide)
      (sq_ne_of_mod3 (D := 122) (by decide)))

/-! ### Branch `b = 157`, `D = 314`, `A0 = 18` -/

private theorem inIdeal_base314 : ∀ a : Nat, 0 < a → a < 18 → ∀ bb : Int,
    (a : Int) ∣ (bb * bb - 314) →
    (∃ π : Zs 314, (Zs.norm π).natAbs = a ∧ ∀ z : Zs 314, InIdeal 314 a bb z → Zs.Dvd π z) ∨
    (∃ π : Zs 314, (Zs.norm π).natAbs = 2 * a ∧
      ∀ z : Zs 314, InIdeal 314 a bb z → Zs.Dvd π (Zs.scale 2 z)) := by
  intro a ha ha18 bb hbb
  have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨
      a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · refine Or.inl ⟨(1 : Zs 314), ?_, ?_⟩
    · decide
    · intro z _
      exact ⟨z, (Zs.one_mul z).symm⟩
  · have hπin : InIdeal 314 2 bb (⟨2, 0⟩ : Zs 314) := by
      apply Int.dvd_of_emod_eq_zero
      show (2 - bb * 0) % 2 = 0
      rw [show 2 - bb * 0 = 2 by omega]; decide
    refine Or.inr ⟨(⟨2, 0⟩ : Zs 314), ?_, ?_⟩
    · decide
    · intro z hz
      exact dvd_scale_two_of_inIdeal_norm (D := 314) (A := 2) (b := bb) hbb (by omega) hπin hz (Or.inl (by decide))
  · exfalso
    exact no_root_mod (n := 3) (D := 314) (by decide) (by decide) hbb
  · exfalso
    exact no_root_mod (n := 4) (D := 314) (by decide) (by decide) hbb
  · have hb5 : bb % 5 = 2 ∨ bb % 5 = 3 :=
      root_mod_two (n := 5) (D := 314) (by decide) 2 3 (by decide) hbb
    rcases hb5 with hb2 | hb3
    · have hπin : InIdeal 314 5 bb (⟨-18, 1⟩ : Zs 314) := by
        apply Int.dvd_of_emod_eq_zero
        show (-18 - bb * 1) % 5 = 0
        rw [Int.sub_emod, Int.mul_emod, hb2]; decide
      refine Or.inr ⟨(⟨-18, 1⟩ : Zs 314), ?_, ?_⟩
      · decide
      · intro z hz
        exact dvd_scale_two_of_inIdeal_norm (D := 314) (A := 5) (b := bb) hbb (by omega) hπin hz (Or.inl (by decide))
    · have hπin : InIdeal 314 5 bb (⟨-18, -1⟩ : Zs 314) := by
        apply Int.dvd_of_emod_eq_zero
        show (-18 - bb * (-1)) % 5 = 0
        rw [Int.sub_emod, Int.mul_emod, hb3]; decide
      refine Or.inr ⟨(⟨-18, -1⟩ : Zs 314), ?_, ?_⟩
      · decide
      · intro z hz
        exact dvd_scale_two_of_inIdeal_norm (D := 314) (A := 5) (b := bb) hbb (by omega) hπin hz (Or.inl (by decide))
  · exfalso
    exact no_root_mod (n := 6) (D := 314) (by decide) (by decide) hbb
  · exfalso
    exact no_root_mod (n := 7) (D := 314) (by decide) (by decide) hbb
  · exfalso
    exact no_root_mod (n := 8) (D := 314) (by decide) (by decide) hbb
  · exfalso
    exact no_root_mod (n := 9) (D := 314) (by decide) (by decide) hbb
  · have hb10 : bb % 10 = 2 ∨ bb % 10 = 8 :=
      root_mod_two (n := 10) (D := 314) (by decide) 2 8 (by decide) hbb
    rcases hb10 with hb2 | hb8
    · have hπin : InIdeal 314 10 bb (⟨-18, 1⟩ : Zs 314) := by
        apply Int.dvd_of_emod_eq_zero
        show (-18 - bb * 1) % 10 = 0
        rw [Int.sub_emod, Int.mul_emod, hb2]; decide
      refine Or.inl ⟨(⟨-18, 1⟩ : Zs 314), ?_, ?_⟩
      · decide
      · intro z hz
        exact dvd_of_inIdeal_norm (D := 314) (A := 10) (b := bb) hbb (by omega) hπin hz (Or.inl (by decide))
    · have hπin : InIdeal 314 10 bb (⟨-18, -1⟩ : Zs 314) := by
        apply Int.dvd_of_emod_eq_zero
        show (-18 - bb * (-1)) % 10 = 0
        rw [Int.sub_emod, Int.mul_emod, hb8]; decide
      refine Or.inl ⟨(⟨-18, -1⟩ : Zs 314), ?_, ?_⟩
      · decide
      · intro z hz
        exact dvd_of_inIdeal_norm (D := 314) (A := 10) (b := bb) hbb (by omega) hπin hz (Or.inl (by decide))
  · exfalso
    exact no_root_mod (n := 11) (D := 314) (by decide) (by decide) hbb
  · exfalso
    exact no_root_mod (n := 12) (D := 314) (by decide) (by decide) hbb
  · exfalso
    exact no_root_mod (n := 13) (D := 314) (by decide) (by decide) hbb
  · exfalso
    exact no_root_mod (n := 14) (D := 314) (by decide) (by decide) hbb
  · exfalso
    exact no_root_mod (n := 15) (D := 314) (by decide) (by decide) hbb
  · exfalso
    exact no_root_mod (n := 16) (D := 314) (by decide) (by decide) hbb
  · have hb17 : bb % 17 = 5 ∨ bb % 17 = 12 :=
      root_mod_two (n := 17) (D := 314) (by decide) 5 12 (by decide) hbb
    rcases hb17 with hb5 | hb12
    · have hπin : InIdeal 314 17 bb (⟨-53, 3⟩ : Zs 314) := by
        apply Int.dvd_of_emod_eq_zero
        show (-53 - bb * 3) % 17 = 0
        rw [Int.sub_emod, Int.mul_emod, hb5]; decide
      refine Or.inl ⟨(⟨-53, 3⟩ : Zs 314), ?_, ?_⟩
      · decide
      · intro z hz
        exact dvd_of_inIdeal_norm (D := 314) (A := 17) (b := bb) hbb (by omega) hπin hz (Or.inr (by decide))
    · have hπin : InIdeal 314 17 bb (⟨-53, -3⟩ : Zs 314) := by
        apply Int.dvd_of_emod_eq_zero
        show (-53 - bb * (-3)) % 17 = 0
        rw [Int.sub_emod, Int.mul_emod, hb12]; decide
      refine Or.inl ⟨(⟨-53, -3⟩ : Zs 314), ?_, ?_⟩
      · decide
      · intro z hz
        exact dvd_of_inIdeal_norm (D := 314) (A := 17) (b := bb) hbb (by omega) hπin hz (Or.inr (by decide))

private theorem inIdeal_gen314 : ∀ a : Nat, 0 < a → ∀ bb : Int,
    (a : Int) ∣ (bb * bb - 314) →
    (∃ π : Zs 314, (Zs.norm π).natAbs = a ∧ ∀ z : Zs 314, InIdeal 314 a bb z → Zs.Dvd π z) ∨
    (∃ π : Zs 314, (Zs.norm π).natAbs = 2 * a ∧
      ∀ z : Zs 314, InIdeal 314 a bb z → Zs.Dvd π (Zs.scale 2 z)) :=
  inIdeal_gen 314 18 inIdeal_base314
    (inIdeal_small_gen (D := 314) (A0 := 18) (by decide) (by decide) (by decide)
      (sq_ne_of_mod3 (D := 314) (by decide)))

/-! ### Generic cubic coefficient modulo 9 -/

/-- The `√D`-coefficient of `K · (x + y√D)³` for `K = C + E√D`. -/
private def V9 (D C E x y : Int) : Int :=
  E * (x * x * x + 3 * D * (x * (y * y))) + C * (3 * ((x * x) * y) + D * (y * y * y))

private theorem v9_dep (D C E x y : Int) :
    V9 D C E x y % 9 = V9 D (C % 9) (E % 9) (x % 9) (y % 9) % 9 := by
  unfold V9
  simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]

private def Good74 (C E : Int) : Prop :=
  (C % 9 = 0 ∧ E % 9 = 1) ∨ (C % 9 = 1 ∧ E % 9 = 7) ∨ (C % 9 = 5 ∧ E % 9 = 0)

private def Good122 (C E : Int) : Prop :=
  (C % 9 = 0 ∧ E % 9 = 1) ∨ (C % 9 = 5 ∧ E % 9 = 2) ∨ (C % 9 = 2 ∧ E % 9 = 0)

private def Good314 (C E : Int) : Prop :=
  (C % 9 = 0 ∧ E % 9 = 1) ∨ (C % 9 = 2 ∧ E % 9 = 2) ∨ (C % 9 = 8 ∧ E % 9 = 0)

private theorem v74_class_ok (c e : Int)
    (h : (c = 0 ∧ e = 1) ∨ (c = 1 ∧ e = 7) ∨ (c = 5 ∧ e = 0)) :
    ∀ u v : Fin 9, V9 74 c e (u.val : Int) (v.val : Int) % 9 ≠ 4 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem v122_class_ok (c e : Int)
    (h : (c = 0 ∧ e = 1) ∨ (c = 5 ∧ e = 2) ∨ (c = 2 ∧ e = 0)) :
    ∀ u v : Fin 9, V9 122 c e (u.val : Int) (v.val : Int) % 9 ≠ 4 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem v314_class_ok (c e : Int)
    (h : (c = 0 ∧ e = 1) ∨ (c = 2 ∧ e = 2) ∨ (c = 8 ∧ e = 0)) :
    ∀ u v : Fin 9, V9 314 c e (u.val : Int) (v.val : Int) % 9 ≠ 4 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem v_not_four {D C E : Int}
    (hclass : ∀ u v : Fin 9, V9 D (C % 9) (E % 9) (u.val : Int) (v.val : Int) % 9 ≠ 4)
    (x y : Int) : V9 D C E x y % 9 ≠ 4 := by
  rw [v9_dep]
  have hx0 : 0 ≤ x % 9 := Int.emod_nonneg x (by decide)
  have hx1 : x % 9 < 9 := Int.emod_lt_of_pos x (by decide)
  have hy0 : 0 ≤ y % 9 := Int.emod_nonneg y (by decide)
  have hy1 : y % 9 < 9 := Int.emod_lt_of_pos y (by decide)
  let u : Fin 9 := ⟨(x % 9).toNat, by omega⟩
  let v : Fin 9 := ⟨(y % 9).toNat, by omega⟩
  have hu : (u.val : Int) = x % 9 := by simp [u]; omega
  have hv : (v.val : Int) = y % 9 := by simp [v]; omega
  have h' := hclass u v
  rw [hu, hv] at h'
  exact h'

private theorem v74_not_four (C E x y : Int) (h : Good74 C E) :
    V9 74 C E x y % 9 ≠ 4 := by
  unfold Good74 at h
  exact v_not_four (D := 74) (C := C) (E := E)
    (v74_class_ok (C % 9) (E % 9) h) x y

private theorem v122_not_four (C E x y : Int) (h : Good122 C E) :
    V9 122 C E x y % 9 ≠ 4 := by
  unfold Good122 at h
  exact v_not_four (D := 122) (C := C) (E := E)
    (v122_class_ok (C % 9) (E % 9) h) x y

private theorem v314_not_four (C E x y : Int) (h : Good314 C E) :
    V9 314 C E x y % 9 ≠ 4 := by
  unfold Good314 at h
  exact v_not_four (D := 314) (C := C) (E := E)
    (v314_class_ok (C % 9) (E % 9) h) x y

/-- The `b`-coordinate of `K · γ³` is `V9 K.a K.b γ.a γ.b`. -/
private theorem b_coord_mul_cube {D : Int} (K γ : Zs D) :
    (K * γ ^ 3).b = V9 D K.a K.b γ.a γ.b := by
  rw [Zs.cube_eq]
  simp only [HMul.hMul, Mul.mul, Zs.mul, V9]
  grind

/-! ### Positivity of the first coordinate -/

private theorem a_pos_of_eq {b : Nat} (hb : 2 ≤ b) {a t : Int}
    (h : (b : Int) ^ 3 * t ^ 2 = a ^ 3 + 2) : 0 < a := by
  have hb3 : (8 : Int) ≤ (b : Int) ^ 3 := by
    have hn : 2 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hb 3
    have h8 : (2 ^ 3 : Nat) = 8 := by decide
    rw [h8] at hn
    exact_mod_cast hn
  have ht2 : 0 ≤ t ^ 2 := Int.sq_nonneg t
  have htt : t ^ 2 = 0 ∨ 1 ≤ t ^ 2 := by omega
  by_cases ha0 : a = 0
  · subst a
    have h0 : (0 : Int) ^ 3 = 0 := by decide
    rw [h0, Int.zero_add] at h
    rcases htt with hz | hz
    · rw [hz, Int.mul_zero] at h; omega
    · have hm := Int.mul_le_mul_of_nonneg_left hz (by omega : (0 : Int) ≤ (b : Int) ^ 3)
      have h1 : (8 : Int) ≤ (b : Int) ^ 3 * 1 := by rw [Int.mul_one]; exact hb3
      omega
  · by_cases hneg : a < 0
    · exfalso
      have ha3 : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
      have hsqpos : 0 < a * a := by
        have h1 : (1 : Int) ≤ -a := by omega
        have hm := Int.mul_le_mul h1 h1 (by decide : (0 : Int) ≤ 1) (by omega : (0 : Int) ≤ -a)
        have h2 : a * a = (-a) * (-a) := by grind
        omega
      have h3 : a * a * a < 0 := by
        have h4 : a * a * a = (a * a) * a := by grind
        rw [h4]; exact Int.mul_neg_of_pos_of_neg hsqpos (by omega)
      have hLe1 : a ^ 3 ≤ -1 := by rw [ha3]; omega
      have hR : a ^ 3 + 2 ≤ 1 := by omega
      have hcube2 : a ^ 3 ≠ -2 := by
        by_cases ha1 : a = -1
        · rw [ha1]; decide
        · have ha_le : a ≤ -2 := by omega
          have hsq : (4 : Int) ≤ a * a := by
            have h1 : (2 : Int) ≤ -a := by omega
            have hm := Int.mul_le_mul h1 h1 (by decide : (0 : Int) ≤ 2) (by omega : (0 : Int) ≤ -a)
            have h2 : a * a = (-a) * (-a) := by grind
            omega
          have hmul := Int.mul_le_mul_of_nonpos_right hsq (by omega : a ≤ 0)
          have h4a : (4 : Int) * a ≤ -8 := by
            have hm := Int.mul_le_mul_of_nonneg_left ha_le (by decide : (0 : Int) ≤ 4)
            have h1 : (4 : Int) * (-2) = -8 := by decide
            omega
          have hle8 : a ^ 3 ≤ -8 := by rw [ha3]; omega
          omega
      rcases htt with hz | hz
      · rw [hz, Int.mul_zero] at h
        apply hcube2
        omega
      · have hm := Int.mul_le_mul_of_nonneg_left hz (by omega : (0 : Int) ≤ (b : Int) ^ 3)
        have h1 : (8 : Int) ≤ (b : Int) ^ 3 * 1 := by rw [Int.mul_one]; exact hb3
        omega
    · omega

/-! ### Generic killing of an `s = 1` branch -/

private theorem kill_s1 {b : Nat} (hb : b % 2 = 1) (hb2 : 2 ≤ b)
    (hbsq : ∀ z : Int, (b : Int) ∣ z * z → (b : Int) ∣ z)
    (htwo : ∀ r : Int, (2 * (r * r)) % (b : Int) ≠ 1 ∧
      (2 * (r * r)) % (b : Int) ≠ (b : Int) - 1)
    (hgen : ∀ (a : Nat), 0 < a → ∀ (bb : Int), (a : Int) ∣ (bb * bb - 2 * (b : Int)) →
      (∃ π : Zs (2 * (b : Int)), (Zs.norm π).natAbs = a ∧
        ∀ z : Zs (2 * (b : Int)), InIdeal (2 * (b : Int)) a bb z → Zs.Dvd π z) ∨
      (∃ π : Zs (2 * (b : Int)), (Zs.norm π).natAbs = 2 * a ∧
        ∀ z : Zs (2 * (b : Int)), InIdeal (2 * (b : Int)) a bb z → Zs.Dvd π (Zs.scale 2 z)))
    (eps : Zs (2 * (b : Int)))
    (hunit : ∀ u : Zs (2 * (b : Int)), (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs (2 * (b : Int))),
        u = UnitCoset.toZ eps c * w ^ 3)
    (Good : Int → Int → Prop)
    (hv : ∀ C E x y : Int, Good C E → V9 (2 * (b : Int)) C E x y % 9 ≠ 4)
    (hgood : ∀ c : UnitCoset,
      Good ((⟨0, 1⟩ : Zs (2 * (b : Int))) * UnitCoset.toZ eps c).a
           ((⟨0, 1⟩ : Zs (2 * (b : Int))) * UnitCoset.toZ eps c).b)
    {a t : Int} (h : (b : Int) ^ 3 * t ^ 2 = a ^ 3 + 2) : False := by
  have ha : 0 < a := a_pos_of_eq (b := b) hb2 h
  let A : Nat := a.natAbs
  have hAint : (A : Int) = a := by dsimp [A]; exact Int.natAbs_of_nonneg (by omega)
  have haA : 0 < A := by dsimp [A]; exact Int.natAbs_pos.mpr (by omega)
  let X : Int := (b : Int) * (b : Int) * t
  let β : Zs (2 * (b : Int)) := ⟨X, 1⟩
  have hXeq : X * X - 2 * (b : Int) = (b : Int) * (a * a * a) := by
    have h' : (b : Int) * (b : Int) * (b : Int) * (t * t) = a * a * a + 2 := by
      simpa [Int.pow_succ, Int.pow_zero] using h
    dsimp [X]
    grind
  have hI : (A : Int) ∣ (X * X - 2 * (b : Int)) := by
    rw [hXeq, ← hAint]
    refine ⟨(b : Int) * ((A : Int) * (A : Int)), ?_⟩
    grind
  have hβin : InIdeal (2 * (b : Int)) A X β := by
    simp [InIdeal, β]
  have hβnorm : Zs.norm β = (b : Int) * (A : Int) ^ 3 ∨
      Zs.norm β = -((b : Int) * (A : Int) ^ 3) := by
    left
    rw [show Zs.norm β = X * X - 2 * (b : Int) by simp [Zs.norm, β]]
    rw [hXeq, ← hAint]
    have hA3 : (A : Int) ^ 3 = (A : Int) * (A : Int) * (A : Int) := by
      simp [Int.pow_succ, Int.pow_zero]
    rw [hA3]
  have hcop : ∃ u v : Int, u * β.b + v * β.a = 1 := by
    refine ⟨1, 0, ?_⟩
    simp [β]
  rcases extract_core hb hb2 hbsq htwo hgen A haA X hI β hβin hβnorm hcop with
    ⟨u, π, hnormu, h4⟩
  rcases hunit u hnormu with ⟨c, w, hu⟩
  let K : Zs (2 * (b : Int)) := (⟨0, 1⟩ : Zs (2 * (b : Int))) * UnitCoset.toZ eps c
  have hK : Zs.scale 4 β = K * (π * w) ^ 3 := by
    calc Zs.scale 4 β = π ^ 3 * (⟨0, 1⟩ : Zs (2 * (b : Int))) * u := h4
      _ = K * (π * w) ^ 3 := by rw [hu, Zs.mul_cube]; dsimp only [K]; zr
  have hb := congrArg Zs.b hK
  have hb4 : (Zs.scale 4 β).b = 4 := by
    simp only [Zs.scale, β]
    decide
  rw [hb4, b_coord_mul_cube] at hb
  exact (hv K.a K.b (π * w).a (π * w).b (hgood c)) (by rw [← hb]; decide)

/-! ### Branch `(37, 1)` -/

private theorem hbsq37 : ∀ z : Int, (37 : Int) ∣ z * z → (37 : Int) ∣ z := by
  intro z hz
  exact dvd_of_sq_of_fin (b := 37) (by decide) (by decide) hz

private theorem htwo37 : ∀ r : Int, (2 * (r * r)) % 37 ≠ 1 ∧
    (2 * (r * r)) % 37 ≠ (37 : Int) - 1 := by
  intro r
  exact two_sq_not_of_fin (b := 37) (by decide) (by decide) r

private theorem hunit74 : ∀ u : Zs 74, (Zs.norm u = 1 ∨ Zs.norm u = -1) →
    ∃ (c : UnitCoset) (w : Zs 74),
      u = UnitCoset.toZ (⟨43, 5⟩ : Zs 74) c * w ^ 3 := by
  intro u hu
  exact unit_mod_cubes_branch 74 43 5 (by decide) (by decide) (by decide) (by decide) u hu

private theorem good74 (c : UnitCoset) :
    Good74 ((⟨0, 1⟩ : Zs 74) * UnitCoset.toZ (⟨43, 5⟩ : Zs 74) c).a
           ((⟨0, 1⟩ : Zs 74) * UnitCoset.toZ (⟨43, 5⟩ : Zs 74) c).b := by
  cases c <;> unfold Good74 <;> decide

theorem b37_s1_no_solution (a t : Int) : 37 ^ 3 * t ^ 2 ≠ a ^ 3 + 2 := by
  intro h
  exact kill_s1 (b := 37) (by decide) (by decide) hbsq37 htwo37 inIdeal_gen74
    (⟨43, 5⟩ : Zs 74) hunit74 Good74 v74_not_four good74 h

/-! ### Branch `(61, 1)` -/

private theorem hbsq61 : ∀ z : Int, (61 : Int) ∣ z * z → (61 : Int) ∣ z := by
  intro z hz
  exact dvd_of_sq_of_fin (b := 61) (by decide) (by decide) hz

private theorem htwo61 : ∀ r : Int, (2 * (r * r)) % 61 ≠ 1 ∧
    (2 * (r * r)) % 61 ≠ (61 : Int) - 1 := by
  intro r
  exact two_sq_not_of_fin (b := 61) (by decide) (by decide) r

private theorem hunit122 : ∀ u : Zs 122, (Zs.norm u = 1 ∨ Zs.norm u = -1) →
    ∃ (c : UnitCoset) (w : Zs 122),
      u = UnitCoset.toZ (⟨11, 1⟩ : Zs 122) c * w ^ 3 := by
  intro u hu
  exact unit_mod_cubes_branch 122 11 1 (by decide) (by decide) (by decide) (by decide) u hu

private theorem good122 (c : UnitCoset) :
    Good122 ((⟨0, 1⟩ : Zs 122) * UnitCoset.toZ (⟨11, 1⟩ : Zs 122) c).a
            ((⟨0, 1⟩ : Zs 122) * UnitCoset.toZ (⟨11, 1⟩ : Zs 122) c).b := by
  cases c <;> unfold Good122 <;> decide

theorem b61_s1_no_solution (a t : Int) : 61 ^ 3 * t ^ 2 ≠ a ^ 3 + 2 := by
  intro h
  exact kill_s1 (b := 61) (by decide) (by decide) hbsq61 htwo61 inIdeal_gen122
    (⟨11, 1⟩ : Zs 122) hunit122 Good122 v122_not_four good122 h

/-! ### Branch `(157, 1)` -/

private theorem hbsq157 : ∀ z : Int, (157 : Int) ∣ z * z → (157 : Int) ∣ z := by
  intro z hz
  exact dvd_of_sq_of_fin (b := 157) (by decide) (by decide) hz

set_option maxRecDepth 4000 in
private theorem htwo157 : ∀ r : Int, (2 * (r * r)) % 157 ≠ 1 ∧
    (2 * (r * r)) % 157 ≠ (157 : Int) - 1 := by
  intro r
  exact two_sq_not_of_fin (b := 157) (by decide) (by decide) r

private theorem hunit314 : ∀ u : Zs 314, (Zs.norm u = 1 ∨ Zs.norm u = -1) →
    ∃ (c : UnitCoset) (w : Zs 314),
      u = UnitCoset.toZ (⟨443, 25⟩ : Zs 314) c * w ^ 3 := by
  intro u hu
  exact unit_mod_cubes_branch 314 443 25 (by decide) (by decide) (by decide) (by decide) u hu

private theorem good314 (c : UnitCoset) :
    Good314 ((⟨0, 1⟩ : Zs 314) * UnitCoset.toZ (⟨443, 25⟩ : Zs 314) c).a
            ((⟨0, 1⟩ : Zs 314) * UnitCoset.toZ (⟨443, 25⟩ : Zs 314) c).b := by
  cases c <;> unfold Good314 <;> decide

theorem b157_s1_no_solution (a t : Int) : 157 ^ 3 * t ^ 2 ≠ a ^ 3 + 2 := by
  intro h
  exact kill_s1 (b := 157) (by decide) (by decide) hbsq157 htwo157 inIdeal_gen314
    (⟨443, 25⟩ : Zs 314) hunit314 Good314 v314_not_four good314 h

#print axioms b37_s1_no_solution
#print axioms b61_s1_no_solution
#print axioms b157_s1_no_solution

end B37B61B157
