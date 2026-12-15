/-
  QuadRingDescentEngine.lean
  --------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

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
