/-
  B3InfiniteFamily.lean
  ---------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Entry 069: Infinite-family closure criterion and unconditional concrete closures for the
  Erdős #364 endpoint equation
      b^3 * t^2 = 9 * a^3 + 2      (i.e. (b, s) = (b, 3))
  by pure-`Int` quadratic-ring descent in `Z[sqrt (2b)]`, with the split-prime divisor
  `δ_3` of norm ±9 and a kernel-certified mod-9 obstruction on all six unit cosets
  `δ_3 ε^j, conj δ_3 ε^j` (`j = 0,1,2`).
-/

set_option maxHeartbeats 800000

namespace B3Inf

/-! ### 1. Generic pure-`Int` quadratic ring `Z[sqrt D]` -/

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
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, add, sub, neg, mul, conj, scale,
    zero, one, pow] <;> grind))

theorem mul_comm {D : Int} (x y : Zs D) : x * y = y * x := by z_ring
theorem mul_assoc {D : Int} (x y z : Zs D) : (x * y) * z = x * (y * z) := by z_ring
theorem one_mul {D : Int} (x : Zs D) : (1 : Zs D) * x = x := by z_ring
theorem mul_one {D : Int} (x : Zs D) : x * (1 : Zs D) = x := by z_ring
theorem scale_mul_left {D : Int} (k : Int) (x y : Zs D) : scale k x * y = scale k (x * y) := by z_ring
theorem scale_mul_right {D : Int} (k : Int) (x y : Zs D) : x * scale k y = scale k (x * y) := by z_ring
theorem scale_scale {D : Int} (j k : Int) (x : Zs D) : scale j (scale k x) = scale (j * k) x := by z_ring
theorem scale_one {D : Int} (x : Zs D) : scale 1 x = x := by z_ring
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

theorem scale_cancel {D : Int} {k : Int} (hk : k ≠ 0) {x y : Zs D}
    (h : scale k x = scale k y) : x = y := by
  ext
  · exact Int.eq_of_mul_eq_mul_left hk (congrArg Zs.a h)
  · exact Int.eq_of_mul_eq_mul_left hk (congrArg Zs.b h)

theorem mul_left_cancel_of_norm_ne_zero {D : Int} {x y z : Zs D}
    (hx : norm x ≠ 0) (h : x * y = x * z) : y = z := by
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
    rw [mul_assoc, conj_mul_self, scale_mul_right, mul_one, scale_mul_left, mul_comm q x] at h1
    exact scale_cancel hx h1

end Zs

local macro "z_ring" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, Zs.add, Zs.sub, Zs.neg, Zs.mul,
    Zs.conj, Zs.scale, Zs.cube_eq, Zs.zero, Zs.one] <;> grind))

/-! ### 2. Generalized class-number-2 ideal reduction `inIdeal_gen_L` (arbitrary `L ≥ 1`) -/

def InIdeal (D : Int) (a : Nat) (b : Int) (z : Zs D) : Prop :=
  (a : Int) ∣ (z.a - b * z.b)

/-- Helper for base cases: if `π` lies in `(a, b + sqrt D)` and `|N(π)| = a`, then `π ∣ z`
    for every `z ∈ (a, b + sqrt D)`. -/
theorem dvd_of_inIdeal_direct {D : Int} {a : Nat} (ha : 0 < a) {b : Int}
    (hD : (a : Int) ∣ (b * b - D)) {π : Zs D}
    (hπ_in : InIdeal D a b π) (hnπ : (Zs.norm π).natAbs = a) :
    ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π z := by
  intro z hz
  have hn_ne0 : Zs.norm π ≠ 0 := by intro h0; rw [h0] at hnπ; omega
  rw [Zs.dvd_iff_scale_dvd hn_ne0]
  rcases hπ_in with ⟨kπ, hkπ⟩
  rcases hz with ⟨kz, hkz⟩
  rcases hD with ⟨m, hm⟩
  have hdiv_a : (a : Int) ∣ (z * Zs.conj π).a ∧ (a : Int) ∣ (z * Zs.conj π).b := by
    constructor
    · refine ⟨kz * π.a + b * z.b * kπ + z.b * π.b * m, ?_⟩
      simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj]
      grind
    · refine ⟨z.b * kπ - kz * π.b, ?_⟩
      simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj]
      grind
  rcases hdiv_a with ⟨⟨qa, hqa⟩, ⟨qb, hqb⟩⟩
  rcases Int.natAbs_eq (Zs.norm π) with hpos | hneg
  · have hnp : Zs.norm π = (a : Int) := by omega
    refine ⟨⟨qa, qb⟩, ?_⟩
    ext <;> simp only [Zs.scale]
    · rw [hqa, hnp]
    · rw [hqb, hnp]
  · have hnp : Zs.norm π = -(a : Int) := by omega
    refine ⟨⟨-qa, -qb⟩, ?_⟩
    ext <;> simp only [Zs.scale]
    · rw [hqa, hnp]; grind
    · rw [hqb, hnp]; grind

/-- Helper for scaled base cases: if `π` lies in `(a, b + sqrt D)` and `|N(π)| = L * a`,
    then `π ∣ L * z` for every `z ∈ (a, b + sqrt D)`. -/
theorem dvd_of_inIdeal_scaled {D : Int} {L a : Nat} (hL : 0 < L) (ha : 0 < a) {b : Int}
    (hD : (a : Int) ∣ (b * b - D)) {π : Zs D}
    (hπ_in : InIdeal D a b π) (hnπ : (Zs.norm π).natAbs = L * a) :
    ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π (Zs.scale (L : Int) z) := by
  intro z hz
  have hn_ne0 : Zs.norm π ≠ 0 := by intro h0; rw [h0] at hnπ; have := Nat.mul_pos hL ha; omega
  rw [Zs.dvd_iff_scale_dvd hn_ne0]
  rcases hπ_in with ⟨kπ, hkπ⟩
  rcases hz with ⟨kz, hkz⟩
  rcases hD with ⟨m, hm⟩
  have hdiv_a : (a : Int) ∣ (z * Zs.conj π).a ∧ (a : Int) ∣ (z * Zs.conj π).b := by
    constructor
    · refine ⟨kz * π.a + b * z.b * kπ + z.b * π.b * m, ?_⟩
      simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj]
      grind
    · refine ⟨z.b * kπ - kz * π.b, ?_⟩
      simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj]
      grind
  rcases hdiv_a with ⟨⟨qa, hqa⟩, ⟨qb, hqb⟩⟩
  have hsc : Zs.scale (L : Int) z * Zs.conj π = Zs.scale (L : Int) (z * Zs.conj π) :=
    Zs.scale_mul_left (L : Int) z (Zs.conj π)
  rw [hsc]
  rcases Int.natAbs_eq (Zs.norm π) with hpos | hneg
  · have hnp : Zs.norm π = (L : Int) * (a : Int) := by
      have hcast : ((L * a : Nat) : Int) = (L : Int) * (a : Int) := Int.natCast_mul L a
      omega
    refine ⟨⟨qa, qb⟩, ?_⟩
    ext <;> simp only [Zs.scale]
    · rw [hqa, hnp]; grind
    · rw [hqb, hnp]; grind
  · have hnp : Zs.norm π = -((L : Int) * (a : Int)) := by
      have hcast : ((L * a : Nat) : Int) = (L : Int) * (a : Int) := Int.natCast_mul L a
      omega
    refine ⟨⟨-qa, -qb⟩, ?_⟩
    ext <;> simp only [Zs.scale]
    · rw [hqa, hnp]; grind
    · rw [hqb, hnp]; grind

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

/-- **Generalized Elementary Class-Number-2 Ideal Reduction (`L ≥ 1`)**:
    Works for BOTH `L = 2` (e.g. `D = 10, 74, 122`) and `L = 3` (e.g. `D = 34`). -/
theorem inIdeal_gen_L (D : Int) (L A0 : Nat) (hL : 0 < L)
    (hbase : ∀ a : Nat, 0 < a → a < A0 → ∀ b : Int, (a : Int) ∣ (b * b - D) →
      (∃ π : Zs D, (Zs.norm π).natAbs = a ∧ ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π z) ∨
      (∃ π : Zs D, (Zs.norm π).natAbs = L * a ∧
        ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π (Zs.scale (L : Int) z)))
    (hsmall : ∀ a : Nat, A0 ≤ a → ∀ b : Int, (a : Int) ∣ (b * b - D) → ∀ r : Int,
      (a : Int) ∣ (b - r) → 2 * r.natAbs ≤ a →
      ∀ q : Int, r * r - D = (a : Int) * q → 0 < q.natAbs ∧ q.natAbs < a) :
    ∀ (a : Nat), 0 < a → ∀ b : Int, (a : Int) ∣ (b * b - D) →
      (∃ π : Zs D, (Zs.norm π).natAbs = a ∧ ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π z) ∨
      (∃ π : Zs D, (Zs.norm π).natAbs = L * a ∧
        ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π (Zs.scale (L : Int) z)) := by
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
        simp only [Zs.norm, μ]; simpa using hq
      have hpull : ∀ z : Zs D, InIdeal D a b z →
          ∃ w : Zs D, z * Zs.conj μ = Zs.scale (a : Int) w ∧ InIdeal D a' (-r) w := by
        intro z hz
        have hzr : (a : Int) ∣ (z.a - r * z.b) := by
          rcases hz with ⟨k, hk⟩; rcases hbr with ⟨m, hm⟩
          refine ⟨k + m * z.b, ?_⟩; grind
        rcases hzr with ⟨k, hk⟩
        let w : Zs D := ⟨r * k + q * z.b, -k⟩
        refine ⟨w, ?_, ?_⟩
        · ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj, Zs.scale, μ, w] <;> grind
        · unfold InIdeal
          have hsign : (a' : Int) ∣ q := by
            rcases Int.natAbs_eq q with hpos | hneg
            · exact ⟨1, by omega⟩
            · exact ⟨-1, by omega⟩
          rcases hsign with ⟨s, hs⟩
          refine ⟨s * z.b, ?_⟩
          dsimp only [w]; rw [hs]; grind
      have hμ_in : InIdeal D a' (-r) (Zs.conj μ) := by
        unfold InIdeal; refine ⟨0, ?_⟩; simp only [Zs.conj, μ]; grind
      rcases ih a' ha'_lt ha'_pos (-r) ha'_dvd with h1 | h2
      · rcases h1 with ⟨π', hnp', hdiv'⟩
        rcases hdiv' (Zs.conj μ) hμ_in with ⟨τ, hτ⟩
        have hnp'_ne0 : Zs.norm π' ≠ 0 := by intro h0; rw [h0] at hnp'; omega
        have hnτ : (Zs.norm τ).natAbs = a := by
          have h1 := congrArg (fun x => (Zs.norm x).natAbs) hτ
          rw [Zs.norm_conj, hnorm_μ, Zs.norm_mul, Int.natAbs_mul, Int.natAbs_mul,
              Int.natAbs_natCast, hnp'] at h1
          exact Nat.eq_of_mul_eq_mul_left ha'_pos (by rw [Nat.mul_comm] at h1; exact h1.symm)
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
        rcases hdiv' (Zs.conj μ) hμ_in with ⟨τ, hτ⟩
        have hnp'_ne0 : Zs.norm π' ≠ 0 := by
          intro h0; rw [h0] at hnp'; have := Nat.mul_pos hL ha'_pos; omega
        have hnτ : (Zs.norm τ).natAbs = L * a := by
          have h1 := congrArg (fun x => (Zs.norm x).natAbs) hτ
          rw [Zs.norm_scale, Zs.norm_conj, hnorm_μ, Zs.norm_mul,
              Int.natAbs_mul ((L : Int) * (L : Int)), Int.natAbs_mul (a : Int),
              Int.natAbs_mul (Zs.norm π'), Int.natAbs_natCast, hnp'] at h1
          have hLL : (((L : Int) * (L : Int)).natAbs) = L * L := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
          rw [hLL] at h1
          have hmul : (L * a') * (L * a) = (L * a') * (Zs.norm τ).natAbs := by
            have : L * L * (a * a') = (L * a') * (L * a) := by grind
            rw [← this]; exact h1
          exact (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hL ha'_pos) hmul).symm
        refine Or.inr ⟨Zs.conj τ, by rw [Zs.norm_conj]; exact hnτ, fun z hz => ?_⟩
        rcases hpull z hz with ⟨w, hw, hwin⟩
        rcases hdiv' w hwin with ⟨w', hw'⟩
        have hzt : z * τ = Zs.scale (a : Int) w' := by
          apply Zs.mul_left_cancel_of_norm_ne_zero hnp'_ne0
          calc π' * (z * τ) = z * (π' * τ) := by z_ring
            _ = z * Zs.scale (L : Int) (Zs.conj μ) := by rw [← hτ]
            _ = Zs.scale (L : Int) (z * Zs.conj μ) := by rw [Zs.scale_mul_right]
            _ = Zs.scale (a : Int) (Zs.scale (L : Int) w) := by
                  rw [hw, Zs.scale_scale, Zs.scale_scale]; congr 1; grind
            _ = Zs.scale (a : Int) (π' * w') := by rw [hw']
            _ = π' * Zs.scale (a : Int) w' := by rw [Zs.scale_mul_right]
        have hcast : ((L * a : Nat) : Int) = (L : Int) * (a : Int) := Int.natCast_mul L a
        have hsign_τ : Zs.norm τ = (L : Int) * (a : Int) ∨ Zs.norm τ = -((L : Int) * (a : Int)) := by
          rcases Int.natAbs_eq (Zs.norm τ) with hpos | hneg
          · left; omega
          · right; omega
        rcases hsign_τ with hpos | hneg
        · refine ⟨w', ?_⟩
          apply Zs.scale_cancel (by omega : (a : Int) ≠ 0)
          calc Zs.scale (a : Int) (Zs.scale (L : Int) z) = z * Zs.scale (Zs.norm τ) 1 := by
                rw [hpos, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one]; congr 1; grind
            _ = (z * τ) * Zs.conj τ := by rw [← Zs.mul_conj, Zs.mul_assoc]
            _ = Zs.scale (a : Int) w' * Zs.conj τ := by rw [hzt]
            _ = Zs.scale (a : Int) (Zs.conj τ * w') := by rw [Zs.scale_mul_left, Zs.mul_comm]
        · refine ⟨-w', ?_⟩
          apply Zs.scale_cancel (by omega : (a : Int) ≠ 0)
          calc Zs.scale (a : Int) (Zs.scale (L : Int) z) = Zs.scale (-1) (z * Zs.scale (Zs.norm τ) 1) := by
                rw [hneg, Zs.scale_mul_right, Zs.mul_one, Zs.scale_scale, Zs.scale_scale]; congr 1; grind
            _ = Zs.scale (-1) ((z * τ) * Zs.conj τ) := by rw [← Zs.mul_conj, Zs.mul_assoc]
            _ = Zs.scale (-1) (Zs.scale (a : Int) w' * Zs.conj τ) := by rw [hzt]
            _ = Zs.scale (a : Int) (Zs.conj τ * (-w')) := by z_ring

/-- Standard centered-residue strict-decrease helper when `D` is non-square and `D < A0^2`. -/
theorem centered_descent_of_lt_sq {D : Int} {A0 : Nat}
    (hD_pos : 0 < D) (hD_lt : D < (A0 : Int) * (A0 : Int))
    (hD_nsq : ∀ r : Int, r * r ≠ D) :
    ∀ a : Nat, A0 ≤ a → ∀ b : Int, (a : Int) ∣ (b * b - D) → ∀ r : Int,
      (a : Int) ∣ (b - r) → 2 * r.natAbs ≤ a →
      ∀ q : Int, r * r - D = (a : Int) * q → 0 < q.natAbs ∧ q.natAbs < a := by
  intro a haA _ _ r _ hr_le q hq
  have ha_pos : (0 : Int) < (a : Int) := by
    have hA0_pos : 0 < A0 := by
      cases A0 with
      | zero => simp at hD_lt; omega
      | succ _ => exact Nat.succ_pos _
    omega
  have hD_lt_a2 : D < (a : Int) * (a : Int) := by
    have h1 : (A0 : Int) ≤ (a : Int) := by omega
    have h2 : (A0 : Int) * (A0 : Int) ≤ (a : Int) * (a : Int) :=
      Int.mul_le_mul h1 h1 (by omega) (by omega)
    omega
  have hr2_le : 4 * (r * r) ≤ (a : Int) * (a : Int) := by
    have h1 : (2 * r.natAbs : Int) ≤ (a : Int) := by omega
    have h2 : (2 * r.natAbs : Int) * (2 * r.natAbs : Int) ≤ (a : Int) * (a : Int) :=
      Int.mul_le_mul h1 h1 (by omega) (by omega)
    have h3 : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
    have h4 : (2 * (r.natAbs : Int)) * (2 * (r.natAbs : Int)) = 4 * (r * r) := by
      have : ((r.natAbs : Int) * (r.natAbs : Int)) = r * r := by
        rw [← Int.natCast_mul]; exact h3
      grind
    omega
  have hq_ne0 : q ≠ 0 := by
    intro h0; rw [h0] at hq
    have : r * r = D := by omega
    exact hD_nsq r this
  have hq_pos : 0 < q.natAbs := Nat.pos_of_ne_zero (fun h => hq_ne0 (Int.natAbs_eq_zero.mp h))
  have hlt : q.natAbs < a := by
    have habs : (a : Int) * (q.natAbs : Int) < (a : Int) * (a : Int) := by
      rcases Int.natAbs_eq q with hp | hn
      · rw [← hp, ← hq]; omega
      · have : (a : Int) * (q.natAbs : Int) = -(r * r - D) := by rw [hq]; grind
        have hr2_nonneg : 0 ≤ r * r := by
          have : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
          omega
        omega
    by_cases hlt' : q.natAbs < a
    · exact hlt'
    · exfalso
      have hge' : (a : Int) ≤ (q.natAbs : Int) := by omega
      have hle := Int.mul_le_mul_of_nonneg_left hge' (by omega : (0 : Int) ≤ (a : Int))
      omega
  exact ⟨hq_pos, hlt⟩
/-! ### 3. Generic Unit Reduction Modulo Cubes (`N(ε) = ±1`) -/

inductive UnitCoset
  | one
  | eps
  | eps2
  deriving DecidableEq

def UnitCoset.toZ {D : Int} (eps : Zs D) : UnitCoset → Zs D
  | .one => 1
  | .eps => eps
  | .eps2 => eps * eps

private theorem unit_b_zero {D : Int} {u : Zs D} (hu : Zs.norm u = 1 ∨ Zs.norm u = -1)
    (hb : u.b = 0) : u = 1 ∨ u = -1 := by
  have hsq : u.a * u.a = 1 ∨ u.a * u.a = -1 := by
    unfold Zs.norm at hu; rw [hb] at hu; simpa using hu
  rcases hsq with h1 | hm1
  · have hpos : u.a = 1 ∨ u.a = -1 := by
      have : (u.a - 1) * (u.a + 1) = 0 := by grind
      rcases Int.mul_eq_zero.mp this with h | h
      · left; omega
      · right; omega
    rcases hpos with h | h
    · left; ext <;> simp only [h, hb, OfNat.ofNat, Zs.one]
    · right; ext <;> simp only [h, hb, Neg.neg, Zs.neg, OfNat.ofNat, Zs.one] <;> decide
  · exfalso
    have : 0 ≤ u.a * u.a := by
      have h := Int.natAbs_mul_self (a := u.a); omega
    omega

/-- Generic unit reduction modulo cubes, supporting both `N(ε) = -1` and `N(ε) = +1`. -/
theorem unit_mod_cubes {D : Int} (hD : 2 ≤ D) (eps epsInv : Zs D)
    (hmul : eps * epsInv = 1)
    (hnorm_epsInv : Zs.norm epsInv = 1 ∨ Zs.norm epsInv = -1)
    (hdesc : ∀ u : Zs D, (Zs.norm u = 1 ∨ Zs.norm u = -1) → 0 < u.a → 0 < u.b →
      (u * epsInv).b.natAbs < u.b.natAbs)
    (hconj_eps : ∃ (c : UnitCoset) (v : Zs D), Zs.conj eps = c.toZ eps * v ^ 3) :
    ∀ u : Zs D, (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs D), u = c.toZ eps * w ^ 3 := by
  have hmul' : epsInv * eps = 1 := by rw [Zs.mul_comm, hmul]
  have hcoset_mul : ∀ c1 c2 : UnitCoset,
      ∃ (c3 : UnitCoset) (v : Zs D), c1.toZ eps * c2.toZ eps = c3.toZ eps * v ^ 3 := by
    intro c1 c2
    cases c1 <;> cases c2
    · exact ⟨.one, 1, by simp [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.eps, 1, by simp [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.eps2, 1, by simp [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.eps, 1, by simp [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.eps2, 1, by simp [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.one, eps, by simp [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.eps2, 1, by simp [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.one, eps, by simp [UnitCoset.toZ]; z_ring⟩
    · exact ⟨.eps, eps, by simp [UnitCoset.toZ]; z_ring⟩
  have hcoset_conj : ∀ c : UnitCoset,
      ∃ (c' : UnitCoset) (v : Zs D), Zs.conj (c.toZ eps) = c'.toZ eps * v ^ 3 := by
    intro c
    cases c with
    | one => exact ⟨.one, 1, by simp [UnitCoset.toZ]; z_ring⟩
    | eps => exact hconj_eps
    | eps2 =>
      rcases hconj_eps with ⟨c1, v1, hv1⟩
      rcases hcoset_mul c1 c1 with ⟨c2, v2, hv2⟩
      refine ⟨c2, v2 * v1 * v1, ?_⟩
      simp only [UnitCoset.toZ] at hv1 ⊢
      rw [Zs.conj_mul, hv1]
      calc (c1.toZ eps * v1 ^ 3) * (c1.toZ eps * v1 ^ 3)
          = (c1.toZ eps * c1.toZ eps) * (v1 * v1) ^ 3 := by z_ring
        _ = (c2.toZ eps * v2 ^ 3) * (v1 * v1) ^ 3 := by rw [hv2]
        _ = c2.toZ eps * (v2 * v1 * v1) ^ 3 := by z_ring
  have hnorm_step : ∀ u : Zs D, (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      Zs.norm (u * epsInv) = 1 ∨ Zs.norm (u * epsInv) = -1 := by
    intro u hu
    rw [Zs.norm_mul]
    rcases hu with h1 | h1 <;> rcases hnorm_epsInv with h2 | h2
    · left; rw [h1, h2]; rfl
    · right; rw [h1, h2]; rfl
    · right; rw [h1, h2]; rfl
    · left; rw [h1, h2]; rfl
  have hconj_cube : ∀ w : Zs D, Zs.conj (w ^ 3) = (Zs.conj w) ^ 3 := by
    intro w; rw [Zs.cube_eq, Zs.cube_eq, Zs.conj_mul, Zs.conj_mul]
  have hneg3 : ∀ (a b : Zs D), -(a * b ^ 3) = a * (-b) ^ 3 := by
    intro a b; rw [Zs.neg_cube]; z_ring
  have hpos_step : ∀ (B : Nat) (ih : ∀ m < B, ∀ u : Zs D, u.b.natAbs = m →
      (Zs.norm u = 1 ∨ Zs.norm u = -1) → ∃ (c : UnitCoset) (w : Zs D), u = c.toZ eps * w ^ 3)
      (u : Zs D), u.b.natAbs = B → (Zs.norm u = 1 ∨ Zs.norm u = -1) → 0 < u.a → u.b ≠ 0 →
      ∃ (c : UnitCoset) (w : Zs D), u = c.toZ eps * w ^ 3 := by
    intro B ih u hB hu ha_pos hb0
    by_cases hb_pos : 0 < u.b
    · have hlt : (u * epsInv).b.natAbs < B := by rw [← hB]; exact hdesc u hu ha_pos hb_pos
      rcases ih _ hlt (u * epsInv) rfl (hnorm_step u hu) with ⟨c, w, hw⟩
      have hu_eq : u = eps * (u * epsInv) := by
        calc u = u * (epsInv * eps) := by rw [hmul', Zs.mul_one]
          _ = eps * (u * epsInv) := by z_ring
      rw [hu_eq, hw]
      rcases hcoset_mul .eps c with ⟨c3, v, hv⟩
      have hv' : eps * c.toZ eps = c3.toZ eps * v ^ 3 := by simpa [UnitCoset.toZ] using hv
      refine ⟨c3, v * w, ?_⟩
      calc eps * (c.toZ eps * w ^ 3) = (eps * c.toZ eps) * w ^ 3 := by z_ring
        _ = (c3.toZ eps * v ^ 3) * w ^ 3 := by rw [hv']
        _ = c3.toZ eps * (v * w) ^ 3 := by z_ring
    · have hb_neg : 0 < (Zs.conj u).b := by show 0 < -u.b; omega
      have hconj_u : Zs.norm (Zs.conj u) = 1 ∨ Zs.norm (Zs.conj u) = -1 := by rwa [Zs.norm_conj]
      have hcb : (Zs.conj u).b.natAbs = B := by show (-u.b).natAbs = B; rw [Int.natAbs_neg, hB]
      have hlt : (Zs.conj u * epsInv).b.natAbs < B := by
        rw [← hcb]; exact hdesc (Zs.conj u) hconj_u ha_pos hb_neg
      rcases ih _ hlt (Zs.conj u * epsInv) rfl (hnorm_step _ hconj_u) with ⟨c, w, hw⟩
      have hcu : Zs.conj u = eps * (c.toZ eps * w ^ 3) := by
        calc Zs.conj u = Zs.conj u * (epsInv * eps) := by rw [hmul', Zs.mul_one]
          _ = eps * (Zs.conj u * epsInv) := by z_ring
          _ = eps * (c.toZ eps * w ^ 3) := by rw [hw]
      have hu_eq : u = Zs.conj (eps * (c.toZ eps * w ^ 3)) := by
        have h1 := congrArg Zs.conj hcu; rw [Zs.conj_conj] at h1; exact h1
      rw [hu_eq]
      rcases hcoset_conj .eps with ⟨c1, v1, hv1⟩
      have hv1' : Zs.conj eps = c1.toZ eps * v1 ^ 3 := by simpa [UnitCoset.toZ] using hv1
      rcases hcoset_conj c with ⟨c2, v2, hv2⟩
      rcases hcoset_mul c1 c2 with ⟨c3, v3, hv3⟩
      refine ⟨c3, v3 * v1 * v2 * Zs.conj w, ?_⟩
      calc Zs.conj (eps * (c.toZ eps * w ^ 3))
          = Zs.conj eps * (Zs.conj (c.toZ eps) * (Zs.conj w) ^ 3) := by
              rw [Zs.conj_mul, Zs.conj_mul, hconj_cube]
        _ = (c1.toZ eps * v1 ^ 3) * ((c2.toZ eps * v2 ^ 3) * (Zs.conj w) ^ 3) := by rw [hv1', hv2]
        _ = (c1.toZ eps * c2.toZ eps) * (v1 * v2 * Zs.conj w) ^ 3 := by z_ring
        _ = (c3.toZ eps * v3 ^ 3) * (v1 * v2 * Zs.conj w) ^ 3 := by rw [hv3]
        _ = c3.toZ eps * (v3 * v1 * v2 * Zs.conj w) ^ 3 := by z_ring
  have hmain : ∀ (B : Nat) (u : Zs D), u.b.natAbs = B →
      (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs D), u = c.toZ eps * w ^ 3 := by
    intro B
    induction B using Nat.strongRecOn with
    | ind B ih =>
      intro u hB hu
      by_cases hb0 : u.b = 0
      · rcases unit_b_zero hu hb0 with rfl | rfl
        · exact ⟨.one, 1, by simp [UnitCoset.toZ]; z_ring⟩
        · exact ⟨.one, -1, by simp [UnitCoset.toZ]; z_ring⟩
      · by_cases ha_neg : u.a < 0
        · have hneg_u : Zs.norm (-u) = 1 ∨ Zs.norm (-u) = -1 := by rwa [Zs.norm_neg]
          have hneg_b : (-u).b.natAbs = B := by show (-u.b).natAbs = B; rw [Int.natAbs_neg, hB]
          have hneg_b0 : (-u).b ≠ 0 := by show -u.b ≠ 0; omega
          rcases hpos_step B ih (-u) hneg_b hneg_u (by show 0 < -u.a; omega) hneg_b0 with ⟨c, w, hw⟩
          refine ⟨c, -w, ?_⟩
          calc u = -(-u) := by z_ring
            _ = -(c.toZ eps * w ^ 3) := by rw [hw]
            _ = c.toZ eps * (-w) ^ 3 := hneg3 _ _
        · have ha_pos : 0 < u.a := by
            have hb1 : 1 ≤ u.b * u.b := by
              have : 1 ≤ u.b.natAbs := by omega
              have h1b := Nat.mul_le_mul this this
              have h2b : ((u.b.natAbs * u.b.natAbs : Nat) : Int) = u.b * u.b := Int.natAbs_mul_self
              omega
            have hDbb : 2 ≤ D * (u.b * u.b) := by
              have hle := Int.mul_le_mul_of_nonneg_right hD (by omega : 0 ≤ u.b * u.b)
              omega
            by_cases h0 : u.a = 0
            · unfold Zs.norm at hu; rw [h0] at hu; rcases hu with hs | hs <;> omega
            · omega
          exact hpos_step B ih u hB hu ha_pos hb0
  intro u hu
  exact hmain u.b.natAbs u rfl hu
/-- Decidable mod-9 check: for given residues `(b9, p9, q9)` modulo 9, verifies that NEITHER
    `j = 1` (`(u, v) = (p9, q9)`) NOR `j = 2` (`(u, v) = (p9^2 + 2 b9 q9^2, 2 p9 q9)`)
    can achieve `v * (m^3 + 6 b9 m n^2) + u * (3 m^2 n + 2 b9 n^3) ≡ b9 (mod 9)`. -/
def cosetMod9Blocked (b9 u v : Nat) : Bool :=
  (List.range 9).all fun m =>
    (List.range 9).all fun n =>
      let A := (m * m * m + 6 * b9 * m * n * n) % 9
      let B := (3 * m * m * n + 2 * b9 * n * n * n) % 9
      (v * A + u * B) % 9 != b9 % 9

def mod9KilledJ12 (b9 p9 q9 : Nat) : Bool :=
  let u2 := (p9 * p9 + 2 * b9 * q9 * q9) % 9
  let v2 := (2 * p9 * q9) % 9
  cosetMod9Blocked b9 p9 q9 && cosetMod9Blocked b9 u2 v2

private theorem all_range9_elim {f : Nat → Bool} (h : (List.range 9).all f = true)
    {k : Nat} (hk : k < 9) : f k = true := by
  have hmem : k ∈ List.range 9 := List.mem_range.mpr hk
  exact List.all_eq_true.mp h k hmem

private def M9 (x y : Int) : Prop := x % 9 = y % 9

private theorem m9_add {a b c d : Int} (h1 : M9 a b) (h2 : M9 c d) : M9 (a + c) (b + d) := by
  unfold M9 at *
  calc (a + c) % 9 = (a % 9 + c % 9) % 9 := Int.add_emod a c 9
    _ = (b % 9 + d % 9) % 9 := by rw [h1, h2]
    _ = (b + d) % 9 := (Int.add_emod b d 9).symm

private theorem m9_mul {a b c d : Int} (h1 : M9 a b) (h2 : M9 c d) : M9 (a * c) (b * d) := by
  unfold M9 at *
  calc (a * c) % 9 = (a % 9 * (c % 9)) % 9 := Int.mul_emod a c 9
    _ = (b % 9 * (d % 9)) % 9 := by rw [h1, h2]
    _ = (b * d) % 9 := (Int.mul_emod b d 9).symm

private theorem m9_refl (a : Int) : M9 a a := rfl

private theorem cosetMod9Blocked_sound {b u v m n : Int}
    (hchk : cosetMod9Blocked (b % 9).toNat (u % 9).toNat (v % 9).toNat = true) :
    (v * (m ^ 3 + 6 * b * m * n ^ 2) + u * (3 * m ^ 2 * n + 2 * b * n ^ 3)) % 9 ≠ b % 9 := by
  have hb0 : 0 ≤ b % 9 := Int.emod_nonneg b (by decide)
  have hu0 : 0 ≤ u % 9 := Int.emod_nonneg u (by decide)
  have hv0 : 0 ≤ v % 9 := Int.emod_nonneg v (by decide)
  have hm0 : 0 ≤ m % 9 := Int.emod_nonneg m (by decide)
  have hn0 : 0 ≤ n % 9 := Int.emod_nonneg n (by decide)
  have hm9 : (m % 9).toNat < 9 := by have := Int.emod_lt_of_pos m (by decide : (0 : Int) < 9); omega
  have hn9 : (n % 9).toNat < 9 := by have := Int.emod_lt_of_pos n (by decide : (0 : Int) < 9); omega
  have h1 := all_range9_elim (all_range9_elim hchk hm9) hn9
  simp only [bne_iff_ne, ne_eq] at h1
  let bN : Nat := (b % 9).toNat
  let uN : Nat := (u % 9).toNat
  let vN : Nat := (v % 9).toNat
  let mN : Nat := (m % 9).toNat
  let nN : Nat := (n % 9).toNat
  have hb9 : M9 b (bN : Int) := by unfold M9; omega
  have hu9 : M9 u (uN : Int) := by unfold M9; omega
  have hv9 : M9 v (vN : Int) := by unfold M9; omega
  have hm9' : M9 m (mN : Int) := by unfold M9; omega
  have hn9' : M9 n (nN : Int) := by unfold M9; omega
  have hpow2 : ∀ x : Int, x ^ 2 = x * x := fun x => by simp [Int.pow_succ, Int.pow_zero]
  have hpow3 : ∀ x : Int, x ^ 3 = x * x * x := fun x => by simp [Int.pow_succ, Int.pow_zero]
  have hM : M9 (v * (m ^ 3 + 6 * b * m * n ^ 2) + u * (3 * m ^ 2 * n + 2 * b * n ^ 3))
      ((vN : Int) * ((mN : Int) * mN * mN + 6 * bN * mN * (nN * nN)) +
       (uN : Int) * (3 * (mN * mN) * nN + 2 * bN * (nN * nN * nN))) := by
    rw [hpow3 m, hpow2 n, hpow2 m, hpow3 n]
    have hA1 := m9_mul (m9_mul hm9' hm9') hm9'
    have hA2 := m9_mul (m9_mul (m9_mul (m9_refl 6) hb9) hm9') (m9_mul hn9' hn9')
    have hB1 := m9_mul (m9_mul (m9_refl 3) (m9_mul hm9' hm9')) hn9'
    have hB2 := m9_mul (m9_mul (m9_refl 2) hb9) (m9_mul (m9_mul hn9' hn9') hn9')
    exact m9_add (m9_mul hv9 (m9_add hA1 hA2)) (m9_mul hu9 (m9_add hB1 hB2))
  unfold M9 at hM
  intro heq
  rw [heq] at hM
  have hcast : ((vN * ((mN * mN * mN + 6 * bN * mN * nN * nN) % 9) +
      uN * ((3 * mN * mN * nN + 2 * bN * nN * nN * nN) % 9)) % 9 : Nat) = bN % 9 := by
    have hLHS : (((vN : Int) * ((mN : Int) * mN * mN + 6 * bN * mN * (nN * nN)) +
        (uN : Int) * (3 * (mN * mN) * nN + 2 * bN * (nN * nN * nN))) % 9) = (bN : Int) % 9 := by
      have : b % 9 = (bN : Int) % 9 := by omega
      omega
    have hNatEq : ((vN * (mN * mN * mN + 6 * bN * mN * nN * nN) +
        uN * (3 * mN * mN * nN + 2 * bN * nN * nN * nN)) % 9 : Nat) = bN % 9 := by
      have h1' : (((vN * (mN * mN * mN + 6 * bN * mN * nN * nN) +
          uN * (3 * mN * mN * nN + 2 * bN * nN * nN * nN)) % 9 : Nat) : Int) =
          (((bN % 9 : Nat) : Int)) := by
        push_cast
        have hring : (vN : Int) * ((mN : Int) * mN * mN + 6 * bN * mN * nN * nN) +
            (uN : Int) * (3 * mN * mN * nN + 2 * bN * nN * nN * nN) =
            (vN : Int) * ((mN : Int) * mN * mN + 6 * bN * mN * (nN * nN)) +
            (uN : Int) * (3 * (mN * mN) * nN + 2 * bN * (nN * nN * nN)) := by grind
        rw [hring]; exact hLHS
      exact Int.ofNat.inj h1'
    have hmod_nat : (vN * ((mN * mN * mN + 6 * bN * mN * nN * nN) % 9) +
        uN * ((3 * mN * mN * nN + 2 * bN * nN * nN * nN) % 9)) % 9 =
        (vN * (mN * mN * mN + 6 * bN * mN * nN * nN) +
         uN * (3 * mN * mN * nN + 2 * bN * nN * nN * nN)) % 9 := by
      rw [Nat.add_mod, Nat.mul_mod vN, Nat.mod_mod, ← Nat.mul_mod vN,
          Nat.mul_mod uN, Nat.mod_mod, ← Nat.mul_mod uN, ← Nat.add_mod]
    rw [hmod_nat, hNatEq]
  exact h1 hcast

/-! ## Part 4: Divisibility helpers, residue facts, base cases and `inIdeal_gen` -/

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

theorem mem_conj_mul_scale {D : Int} {A : Nat} {b : Int} (hD : (A : Int) ∣ (b * b - D))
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
  ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj, Zs.scale] <;> rw [hza, hpa] <;> grind

theorem dvd_of_inIdeal_norm {D : Int} {A : Nat} {b : Int} (hD : (A : Int) ∣ (b * b - D))
    (hA : 0 < A) {π z : Zs D} (hπ : InIdeal D A b π) (hz : InIdeal D A b z)
    (hn : Zs.norm π = (A : Int) ∨ Zs.norm π = -(A : Int)) : Zs.Dvd π z := by
  rcases mem_conj_mul_scale hD hπ hz with ⟨q, hq⟩
  have hn0 : Zs.norm π ≠ 0 := by rcases hn with h | h <;> omega
  rw [Zs.dvd_iff_scale_dvd hn0]
  rcases hn with h | h
  · exact ⟨q, by rw [h]; exact hq⟩
  · refine ⟨-q, ?_⟩
    have hsc : Zs.scale (-(A : Int)) (-q) = Zs.scale (A : Int) q := by z_ring
    rw [h, hsc]
    exact hq

theorem dvd_scale_two_of_inIdeal_norm {D : Int} {A : Nat} {b : Int} (hD : (A : Int) ∣ (b * b - D))
    (hA : 0 < A) {π z : Zs D} (hπ : InIdeal D A b π) (hz : InIdeal D A b z)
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
    have hsc : Zs.scale (-(2 * (A : Int))) (-q) = Zs.scale (2 * (A : Int)) q := by z_ring
    rw [h, hsc]
    exact h2

/-! ### Residue facts -/

theorem sq_mod3 (b : Int) : (b * b) % 3 = 0 ∨ (b * b) % 3 = 1 := by
  have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases hr with h | h | h <;> (rw [Int.mul_emod, h]; decide)

theorem sq_mod4 (b : Int) : (b * b) % 4 = 0 ∨ (b * b) % 4 = 1 := by
  have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> (rw [Int.mul_emod, h]; decide)

theorem sq_mod5 (b : Int) : (b * b) % 5 = 0 ∨ (b * b) % 5 = 1 ∨ (b * b) % 5 = 4 := by
  have hr : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  rcases hr with h | h | h | h | h <;> (rw [Int.mul_emod, h]; decide)

theorem sq_mod7 (b : Int) : (b * b) % 7 = 0 ∨ (b * b) % 7 = 1 ∨ (b * b) % 7 = 2 ∨
    (b * b) % 7 = 4 := by
  have hr : b % 7 = 0 ∨ b % 7 = 1 ∨ b % 7 = 2 ∨ b % 7 = 3 ∨ b % 7 = 4 ∨ b % 7 = 5 ∨
      b % 7 = 6 := by omega
  rcases hr with h | h | h | h | h | h | h <;> (rw [Int.mul_emod, h]; decide)

theorem emod_eq_of_dvd_sub {n x y : Int} (h : n ∣ x - y) : x % n = y % n := by
  rcases h with ⟨k, hk⟩
  have hx : x = y + n * k := by omega
  rw [hx, Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]

private theorem roots29_check : ∀ r : Fin 29, (((r.val : Int) * r.val) % 29 = 0) →
    r.val = 0 := by decide

private theorem two_sq_fin : ∀ u : Fin 29,
    (2 * ((u.val : Int) * u.val)) % 29 ≠ 1 ∧ (2 * ((u.val : Int) * u.val)) % 29 ≠ 28 := by decide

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

theorem sq_ne_202 (r : Int) : r * r ≠ 202 := by
  intro h
  have hle : r.natAbs * r.natAbs = 202 := by
    have : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
    omega
  by_cases h15 : 15 ≤ r.natAbs
  · have := Nat.mul_le_mul h15 h15
    omega
  · have hc : r.natAbs ≤ 14 := by omega
    have hlt : r.natAbs * r.natAbs ≤ 196 := by
      have := Nat.mul_le_mul hc hc
      omega
    omega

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

theorem norm_ne_pm_29 (x : Zs 58) : Zs.norm x ≠ 29 ∧ Zs.norm x ≠ -29 := by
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

private theorem roots101_check : ∀ r : Fin 101, (((r.val : Int) * r.val) % 101 = 0) →
    r.val = 0 := by decide

private theorem two_sq_fin101 : ∀ u : Fin 101,
    (2 * ((u.val : Int) * u.val)) % 101 ≠ 1 ∧
      (2 * ((u.val : Int) * u.val)) % 101 ≠ 100 := by decide

theorem dvd101_of_sq {x : Int} (h : (101 : Int) ∣ x * x) : (101 : Int) ∣ x := by
  have hmod : (x * x) % 101 = 0 := by
    rcases h with ⟨k, hk⟩
    rw [hk, Int.mul_emod_right]
  have hred : (x * x) % 101 = ((x % 101) * (x % 101)) % 101 := by
    simp only [Int.mul_emod, Int.emod_emod]
  rw [hred] at hmod
  have hx0 : 0 ≤ x % 101 := Int.emod_nonneg x (by decide)
  have hx1 : x % 101 < 101 := Int.emod_lt_of_pos x (by decide)
  let u : Fin 101 := ⟨(x % 101).toNat, by omega⟩
  have hu : (u.val : Int) = x % 101 := by simp [u]; omega
  have hzero : (u.val : Int) * (u.val : Int) % 101 = 0 := by rw [hu]; exact hmod
  have hthis := roots101_check u hzero
  have hval : (u.val : Int) = 0 := by rw [hthis]; rfl
  rw [hu] at hval
  exact Int.dvd_of_emod_eq_zero hval

theorem two_sq_mod101 (r : Int) : (2 * (r * r)) % 101 ≠ 1 ∧
    (2 * (r * r)) % 101 ≠ 100 := by
  have hred : (2 * (r * r)) % 101 = (2 * ((r % 101) * (r % 101))) % 101 := by
    simp only [Int.mul_emod, Int.emod_emod]
  rw [hred]
  have hr0 : 0 ≤ r % 101 := Int.emod_nonneg r (by decide)
  have hr1 : r % 101 < 101 := Int.emod_lt_of_pos r (by decide)
  let u : Fin 101 := ⟨(r % 101).toNat, by omega⟩
  have hu : (u.val : Int) = r % 101 := by simp [u]; omega
  have h := two_sq_fin101 u
  rw [hu] at h
  exact h

theorem norm_ne_pm_101 (x : Zs 202) : Zs.norm x ≠ 101 ∧ Zs.norm x ≠ -101 := by
  constructor
  · intro h
    have h101 : (101 : Int) ∣ x.a * x.a := by
      refine ⟨2 * (x.b * x.b) + 1, ?_⟩
      unfold Zs.norm at h
      grind
    rcases dvd101_of_sq h101 with ⟨k, hk⟩
    have hb : (2 * (x.b * x.b)) % 101 = 100 := by
      have h1 : x.a * x.a - 202 * (x.b * x.b) = 101 := h
      rw [hk] at h1
      have h2 : 101 * (101 * (k * k) - 2 * (x.b * x.b)) = 101 := by grind
      have h3 : 101 * (k * k) - 2 * (x.b * x.b) = 1 := by omega
      have h4 : 2 * (x.b * x.b) = 101 * (k * k) - 1 := by omega
      rw [h4, Int.sub_emod, Int.mul_emod_right]
      decide
    exact (two_sq_mod101 x.b).2 hb
  · intro h
    have h101 : (101 : Int) ∣ x.a * x.a := by
      refine ⟨2 * (x.b * x.b) - 1, ?_⟩
      unfold Zs.norm at h
      grind
    rcases dvd101_of_sq h101 with ⟨k, hk⟩
    have hb : (2 * (x.b * x.b)) % 101 = 1 := by
      have h1 : x.a * x.a - 202 * (x.b * x.b) = -101 := h
      rw [hk] at h1
      have h2 : 101 * (101 * (k * k) - 2 * (x.b * x.b)) = -101 := by grind
      have h3 : 101 * (k * k) - 2 * (x.b * x.b) = -1 := by omega
      have h4 : 2 * (x.b * x.b) = 101 * (k * k) + 1 := by omega
      rw [h4, Int.add_emod, Int.mul_emod_right]
      decide
    exact (two_sq_mod101 x.b).1 hb

/-! ### Base-case witnesses and `inIdeal_gen` at `D = 58, 202` -/

private def wit58 (a r : Nat) : Nat × Nat :=
  match a, r with
  | 1, _ => (1, 0)
  | 2, _ => (2, 0)
  | 3, 1 => (38, 5)
  | 3, 2 => (8, 1)
  | 6, 2 => (8, 1)
  | 6, 4 => (38, 5)
  | 7, 3 => (23, 3)
  | 7, 4 => (15, 2)
  | _, _ => (0, 0)

private def wit202 (a r : Nat) : Nat × Nat :=
  match a, r with
  | 1, _ => (1, 0)
  | 2, _ => (2, 0)
  | 3, 1 => (668, 47)
  | 3, 2 => (14, 1)
  | 6, 2 => (14, 1)
  | 6, 4 => (668, 47)
  | 9, 2 => (199, 14)
  | 9, 7 => (71, 5)
  | 11, 2 => (128, 9)
  | 11, 9 => (270, 19)
  | _, _ => (0, 0)

private theorem base_witness_58_fin :
    ∀ (a r : Fin 8), r.val < a.val →
      ((((r.val : Int) * (r.val : Int) - 58) % (a.val : Int)) = 0) →
      let w := wit58 a.val r.val
      ((((w.1 : Int) * (w.1 : Int) - 58 * ((w.2 : Int) * (w.2 : Int)) = (a.val : Int)) ∨
       ((w.1 : Int) * (w.1 : Int) - 58 * ((w.2 : Int) * (w.2 : Int)) = -(a.val : Int)) ∨
       ((w.1 : Int) * (w.1 : Int) - 58 * ((w.2 : Int) * (w.2 : Int)) = 2 * (a.val : Int)) ∨
       ((w.1 : Int) * (w.1 : Int) - 58 * ((w.2 : Int) * (w.2 : Int)) = -(2 * (a.val : Int)))) ∧
      (((w.1 : Int) - (r.val : Int) * (w.2 : Int)) % (a.val : Int) = 0)) := by
  decide

private theorem base_witness_202_fin :
    ∀ (a r : Fin 15), r.val < a.val →
      ((((r.val : Int) * (r.val : Int) - 202) % (a.val : Int)) = 0) →
      let w := wit202 a.val r.val
      ((((w.1 : Int) * (w.1 : Int) - 202 * ((w.2 : Int) * (w.2 : Int)) = (a.val : Int)) ∨
       ((w.1 : Int) * (w.1 : Int) - 202 * ((w.2 : Int) * (w.2 : Int)) = -(a.val : Int)) ∨
       ((w.1 : Int) * (w.1 : Int) - 202 * ((w.2 : Int) * (w.2 : Int)) = 2 * (a.val : Int)) ∨
       ((w.1 : Int) * (w.1 : Int) - 202 * ((w.2 : Int) * (w.2 : Int)) = -(2 * (a.val : Int)))) ∧
      (((w.1 : Int) - (r.val : Int) * (w.2 : Int)) % (a.val : Int) = 0)) := by
  decide

private theorem base_witness_58_nat : ∀ (a r : Nat), 0 < a → a < 8 → r < a →
    (((r : Int) * (r : Int) - 58) % (a : Int)) = 0 →
    ∃ x y : Nat,
      (((x : Int) * (x : Int) - 58 * ((y : Int) * (y : Int)) = (a : Int)) ∨
       ((x : Int) * (x : Int) - 58 * ((y : Int) * (y : Int)) = -(a : Int)) ∨
       ((x : Int) * (x : Int) - 58 * ((y : Int) * (y : Int)) = 2 * (a : Int)) ∨
       ((x : Int) * (x : Int) - 58 * ((y : Int) * (y : Int)) = -(2 * (a : Int)))) ∧
      (((x : Int) - (r : Int) * (y : Int)) % (a : Int) = 0) := by
  intro a r ha ha8 hr hroot
  have h := base_witness_58_fin ⟨a, by omega⟩ ⟨r, by omega⟩ (by simpa using hr) (by simpa using hroot)
  dsimp only at h
  exact ⟨(wit58 a r).1, (wit58 a r).2, h.1, h.2⟩

private theorem base_witness_202_nat : ∀ (a r : Nat), 0 < a → a < 15 → r < a →
    (((r : Int) * (r : Int) - 202) % (a : Int)) = 0 →
    ∃ x y : Nat,
      (((x : Int) * (x : Int) - 202 * ((y : Int) * (y : Int)) = (a : Int)) ∨
       ((x : Int) * (x : Int) - 202 * ((y : Int) * (y : Int)) = -(a : Int)) ∨
       ((x : Int) * (x : Int) - 202 * ((y : Int) * (y : Int)) = 2 * (a : Int)) ∨
       ((x : Int) * (x : Int) - 202 * ((y : Int) * (y : Int)) = -(2 * (a : Int)))) ∧
      (((x : Int) - (r : Int) * (y : Int)) % (a : Int) = 0) := by
  intro a r ha ha15 hr hroot
  have h := base_witness_202_fin ⟨a, by omega⟩ ⟨r, by omega⟩ (by simpa using hr) (by simpa using hroot)
  dsimp only at h
  exact ⟨(wit202 a r).1, (wit202 a r).2, h.1, h.2⟩

private theorem base_of_witness_L2 (D : Int) (A0 : Nat)
    (hwit : ∀ (a r : Nat), 0 < a → a < A0 → r < a →
      (((r : Int) * (r : Int) - D) % (a : Int)) = 0 →
      ∃ x y : Nat,
        (((x : Int) * (x : Int) - D * ((y : Int) * (y : Int)) = (a : Int)) ∨
         ((x : Int) * (x : Int) - D * ((y : Int) * (y : Int)) = -(a : Int)) ∨
         ((x : Int) * (x : Int) - D * ((y : Int) * (y : Int)) = 2 * (a : Int)) ∨
         ((x : Int) * (x : Int) - D * ((y : Int) * (y : Int)) = -(2 * (a : Int)))) ∧
        (((x : Int) - (r : Int) * (y : Int)) % (a : Int) = 0)) :
    ∀ a : Nat, 0 < a → a < A0 → ∀ b : Int, (a : Int) ∣ (b * b - D) →
      (∃ π : Zs D, (Zs.norm π).natAbs = a ∧ ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π z) ∨
      (∃ π : Zs D, (Zs.norm π).natAbs = 2 * a ∧
        ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π (Zs.scale 2 z)) := by
  intro a ha hlt b hb
  have hbmod : (b * b - D) % (a : Int) = 0 := Int.emod_eq_zero_of_dvd hb
  have hr0 : 0 ≤ b % (a : Int) := Int.emod_nonneg b (by omega)
  have hrlt : b % (a : Int) < (a : Int) := Int.emod_lt_of_pos b (by omega)
  let r : Nat := (b % (a : Int)).toNat
  have hrval : (r : Int) = b % (a : Int) := by dsimp [r]; omega
  have hrlt' : r < a := by dsimp [r]; omega
  have hroot' : (((r : Int) * (r : Int) - D) % (a : Int)) = 0 := by
    rw [hrval]
    have h1 : (b * b - D) % (a : Int) = ((b % (a : Int)) * (b % (a : Int)) - D) % (a : Int) := by
      calc (b * b - D) % (a : Int) = ((b * b) % (a : Int) - D % (a : Int)) % (a : Int) :=
            Int.sub_emod (b * b) D (a : Int)
        _ = (((b % (a : Int)) * (b % (a : Int))) % (a : Int) - D % (a : Int)) % (a : Int) := by
              rw [Int.mul_emod]
        _ = ((b % (a : Int)) * (b % (a : Int)) - D) % (a : Int) :=
              (Int.sub_emod ((b % (a : Int)) * (b % (a : Int))) D (a : Int)).symm
    rw [← h1]; exact hbmod
  have hbr : (a : Int) ∣ (b - (r : Int)) := by
    have hdiv := Int.emod_add_mul_ediv b (a : Int)
    rw [← hrval] at hdiv
    exact ⟨b / (a : Int), by omega⟩
  rcases hwit a r ha hlt hrlt' hroot' with ⟨x, y, hxy, hxr⟩
  let π : Zs D := ⟨(x : Int), (y : Int)⟩
  have hπin : InIdeal D a b π := by
    unfold InIdeal
    have hxr' : (a : Int) ∣ (x : Int) - (r : Int) * (y : Int) :=
      Int.dvd_of_emod_eq_zero hxr
    rcases hxr' with ⟨k, hk⟩
    rcases hbr with ⟨m, hm⟩
    refine ⟨k - m * (y : Int), ?_⟩
    dsimp only [π]
    have hb_eq : b = (r : Int) + (a : Int) * m := by omega
    rw [hb_eq]
    grind
  rcases hxy with h | h | h | h
  · refine Or.inl ⟨π, ?_, ?_⟩
    · dsimp only [π, Zs.norm]; rw [h, Int.natAbs_natCast]
    · intro z hz
      exact dvd_of_inIdeal_norm hb ha hπin hz (Or.inl (by dsimp only [π, Zs.norm]; exact h))
  · refine Or.inl ⟨π, ?_, ?_⟩
    · dsimp only [π, Zs.norm]; rw [h, Int.natAbs_neg, Int.natAbs_natCast]
    · intro z hz
      exact dvd_of_inIdeal_norm hb ha hπin hz (Or.inr (by dsimp only [π, Zs.norm]; exact h))
  · refine Or.inr ⟨π, ?_, ?_⟩
    · dsimp only [π, Zs.norm]; rw [h, Int.natAbs_mul, Int.natAbs_natCast]; simp
    · intro z hz
      exact dvd_scale_two_of_inIdeal_norm hb ha hπin hz
        (Or.inl (by dsimp only [π, Zs.norm]; exact h))
  · refine Or.inr ⟨π, ?_, ?_⟩
    · dsimp only [π, Zs.norm]; rw [h, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]; simp
    · intro z hz
      exact dvd_scale_two_of_inIdeal_norm hb ha hπin hz
        (Or.inr (by dsimp only [π, Zs.norm]; exact h))

private theorem inIdeal_small_generic (D : Int) (A0 : Nat) (hA0 : 0 < A0)
    (hDlt : D < (A0 : Int) * (A0 : Int)) (hDnonneg : 0 ≤ D)
    (hsq : ∀ r : Int, r * r ≠ D) :
    ∀ a : Nat, A0 ≤ a → ∀ b : Int, (a : Int) ∣ (b * b - D) → ∀ r : Int,
      (a : Int) ∣ (b - r) → 2 * r.natAbs ≤ a → ∀ q : Int, r * r - D = (a : Int) * q →
        0 < q.natAbs ∧ q.natAbs < a := by
  intro a haA b _hb r _hbr hrle q hq
  have ha0 : 0 < a := by omega
  have hr_lt : r.natAbs < a := by omega
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, Int.mul_zero] at hq; exact hsq r (by omega)
  have hqpos : 0 < q.natAbs := Nat.pos_of_ne_zero (by intro h; exact hq_ne (Int.natAbs_eq_zero.mp h))
  refine ⟨hqpos, ?_⟩
  have h1 : a * q.natAbs = (r * r - D).natAbs := by
    have h := congrArg Int.natAbs hq
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    exact h.symm
  have hna0 : 0 ≤ a := by omega
  have haA' : (A0 : Int) ≤ (a : Int) := by exact_mod_cast haA
  have ha2 : (A0 : Int) * (A0 : Int) ≤ (a : Int) * (a : Int) := by
    have hNat : A0 * A0 ≤ a * a := Nat.mul_le_mul haA haA
    have hInt : ((A0 * A0 : Nat) : Int) ≤ ((a * a : Nat) : Int) := by exact_mod_cast hNat
    have hA0' : ((A0 * A0 : Nat) : Int) = (A0 : Int) * (A0 : Int) := by push_cast; rfl
    have ha' : ((a * a : Nat) : Int) = (a : Int) * (a : Int) := by push_cast; rfl
    rw [← hA0', ← ha']; exact hInt
  have hr2 : r * r < (a : Int) * (a : Int) := by
    have hltNat : r.natAbs * r.natAbs < a * a :=
      Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt hr_lt) hr_lt ha0
    have hcast : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
    have hcast2 : ((a * a : Nat) : Int) = (a : Int) * (a : Int) := by simp
    omega
  have hlt : a * q.natAbs < a * a := by
    rw [h1]
    by_cases hcase : r * r ≤ D
    · have hsq_nonneg : 0 ≤ r * r := by
        have := Int.natAbs_mul_self (a := r); omega
      have hna : ((r * r - D).natAbs : Int) = D - r * r := by
        rw [Int.ofNat_natAbs_of_nonpos (by omega : r * r - D ≤ 0)]; omega
      have h : ((r * r - D).natAbs : Int) < ((a * a : Nat) : Int) := by
        have h2 : D - r * r ≤ D := by omega
        have h3 : D < (a : Int) * (a : Int) := by omega
        have hcast2 : ((a * a : Nat) : Int) = (a : Int) * (a : Int) := by simp
        rw [hna, hcast2]
        omega
      exact Int.ofNat_lt.mp h
    · have hna : ((r * r - D).natAbs : Int) = r * r - D := by
        rw [Int.natAbs_of_nonneg (by omega : 0 ≤ r * r - D)]
      have h : ((r * r - D).natAbs : Int) < ((a * a : Nat) : Int) := by
        have hcast2 : ((a * a : Nat) : Int) = (a : Int) * (a : Int) := by simp
        rw [hna, hcast2]
        omega
      exact Int.ofNat_lt.mp h
  exact Nat.lt_of_mul_lt_mul_left hlt

private theorem inIdeal_base58 : ∀ a : Nat, 0 < a → a < 8 → ∀ b : Int, (a : Int) ∣ (b * b - 58) →
    (∃ π : Zs 58, (Zs.norm π).natAbs = a ∧ ∀ z : Zs 58, InIdeal 58 a b z → Zs.Dvd π z) ∨
    (∃ π : Zs 58, (Zs.norm π).natAbs = 2 * a ∧
      ∀ z : Zs 58, InIdeal 58 a b z → Zs.Dvd π (Zs.scale 2 z)) :=
  base_of_witness_L2 58 8 base_witness_58_nat

private theorem inIdeal_base202 : ∀ a : Nat, 0 < a → a < 15 → ∀ b : Int,
    (a : Int) ∣ (b * b - 202) →
    (∃ π : Zs 202, (Zs.norm π).natAbs = a ∧ ∀ z : Zs 202, InIdeal 202 a b z → Zs.Dvd π z) ∨
    (∃ π : Zs 202, (Zs.norm π).natAbs = 2 * a ∧
      ∀ z : Zs 202, InIdeal 202 a b z → Zs.Dvd π (Zs.scale 2 z)) :=
  base_of_witness_L2 202 15 base_witness_202_nat

private theorem inIdeal_gen58 : ∀ (a : Nat), 0 < a → ∀ b : Int, (a : Int) ∣ (b * b - 58) →
    (∃ π : Zs 58, (Zs.norm π).natAbs = a ∧ ∀ z : Zs 58, InIdeal 58 a b z → Zs.Dvd π z) ∨
    (∃ π : Zs 58, (Zs.norm π).natAbs = 2 * a ∧
      ∀ z : Zs 58, InIdeal 58 a b z → Zs.Dvd π (Zs.scale 2 z)) :=
  inIdeal_gen_L 58 2 8 (by decide) inIdeal_base58
    (inIdeal_small_generic 58 8 (by decide) (by decide) (by decide) sq_ne_58)

private theorem inIdeal_gen202 : ∀ (a : Nat), 0 < a → ∀ b : Int, (a : Int) ∣ (b * b - 202) →
    (∃ π : Zs 202, (Zs.norm π).natAbs = a ∧ ∀ z : Zs 202, InIdeal 202 a b z → Zs.Dvd π z) ∨
    (∃ π : Zs 202, (Zs.norm π).natAbs = 2 * a ∧
      ∀ z : Zs 202, InIdeal 202 a b z → Zs.Dvd π (Zs.scale 2 z)) :=
  inIdeal_gen_L 202 2 15 (by decide) inIdeal_base202
    (inIdeal_small_generic 202 15 (by decide) (by decide) (by decide) sq_ne_202)

/-! ## Part 5: Splitting lemmas and the two quadratic rings -/

abbrev Z58 := Zs 58
abbrev Z202 := Zs 202

/-- `√58` in `Z[√58]`. -/
def sqrt58 : Z58 := ⟨0, 1⟩

/-- `√202` in `Z[√202]`. -/
def sqrt202 : Z202 := ⟨0, 1⟩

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
    · simp only [Zs.scale]; exact hxa
    · simp only [Zs.scale]; exact hxb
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
    · simp only [sqrt58, HMul.hMul, Mul.mul, Zs.mul]; grind
    · simp only [sqrt58, HMul.hMul, Mul.mul, Zs.mul]; grind
  · rcases h with h | h <;> unfold Zs.norm at h ⊢ <;> rw [hxa] at h
    · right; grind
    · left; grind

/-- `N(x) = ±808` forces `x = 2y` with `N(y) = ±202`. -/
theorem split_808 (x : Z202) (h : Zs.norm x = 808 ∨ Zs.norm x = -808) :
    ∃ y : Z202, x = Zs.scale 2 y ∧ (Zs.norm y = 202 ∨ Zs.norm y = -202) := by
  have h2x : (2 : Int) ∣ x.a := by
    apply (two_dvd_norm_iff (D := 202) (by decide : (2 : Int) ∣ 202) x).mp
    rcases h with h | h
    · rw [h]; exact ⟨404, by decide⟩
    · rw [h]; exact ⟨-404, by decide⟩
  rcases h2x with ⟨xa, hxa⟩
  have h2b : (2 : Int) ∣ x.b := by
    have hmod : (x.b * x.b) % 2 = 0 := by
      have h1 : 101 * (x.b * x.b) = 2 * (xa * xa) - 404 ∨ 101 * (x.b * x.b) = 2 * (xa * xa) + 404 := by
        rcases h with h | h <;> unfold Zs.norm at h <;> rw [hxa] at h
        · left; grind
        · right; grind
      rcases h1 with h1 | h1
      · have : x.b * x.b = 2 * (xa * xa - 202 - 50 * (x.b * x.b)) := by omega
        rw [this]; exact Int.mul_emod_right 2 _
      · have : x.b * x.b = 2 * (xa * xa + 202 - 50 * (x.b * x.b)) := by omega
        rw [this]; exact Int.mul_emod_right 2 _
    have hr : x.b % 2 = 0 ∨ x.b % 2 = 1 := by omega
    rcases hr with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · exfalso
      have : (x.b * x.b) % 2 = 1 := by rw [Int.mul_emod, h1]; decide
      omega
  rcases h2b with ⟨xb, hxb⟩
  refine ⟨(⟨xa, xb⟩ : Z202), ?_, ?_⟩
  · ext
    · simp only [Zs.scale]; exact hxa
    · simp only [Zs.scale]; exact hxb
  · have h4 : 4 * Zs.norm (⟨xa, xb⟩ : Z202) = 808 ∨ 4 * Zs.norm (⟨xa, xb⟩ : Z202) = -808 := by
      rcases h with h | h <;> unfold Zs.norm at h ⊢ <;> rw [hxa, hxb] at h
      · left; grind
      · right; grind
    rcases h4 with h4 | h4
    · left; omega
    · right; omega

/-- `N(x) = ±202` forces `x = √202 · u` with `|N(u)| = 1`. -/
theorem split_202 (x : Z202) (h : Zs.norm x = 202 ∨ Zs.norm x = -202) :
    ∃ u : Z202, x = sqrt202 * u ∧ (Zs.norm u = 1 ∨ Zs.norm u = -1) := by
  have h2x : (2 : Int) ∣ x.a := by
    apply (two_dvd_norm_iff (D := 202) (by decide : (2 : Int) ∣ 202) x).mp
    rcases h with h | h
    · rw [h]; exact ⟨101, by decide⟩
    · rw [h]; exact ⟨-101, by decide⟩
  have h101x : (101 : Int) ∣ x.a := by
    apply dvd101_of_sq
    rcases h with h | h
    · refine ⟨2 * (1 + x.b * x.b), ?_⟩
      unfold Zs.norm at h; grind
    · refine ⟨2 * (x.b * x.b - 1), ?_⟩
      unfold Zs.norm at h; grind
  rcases h2x with ⟨k2, hk2⟩
  rcases h101x with ⟨k101, hk101⟩
  have h2k : (2 : Int) ∣ k101 := by
    refine ⟨k2 - 50 * k101, ?_⟩
    omega
  rcases h2k with ⟨c, hc⟩
  have hxa : x.a = 202 * c := by omega
  refine ⟨(⟨x.b, c⟩ : Z202), ?_, ?_⟩
  · ext
    · simp only [sqrt202, HMul.hMul, Mul.mul, Zs.mul]; grind
    · simp only [sqrt202, HMul.hMul, Mul.mul, Zs.mul]; grind
  · rcases h with h | h <;> unfold Zs.norm at h ⊢ <;> rw [hxa] at h
    · right; grind
    · left; grind

/-! ## Part 6: Generic cube extraction for `N(β) = ±b A³` -/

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
  have h1 : Zs.conj ρ * (Zs.scale m β * Zs.conj β) = Zs.conj ρ * ((ρ * γ) * Zs.conj β) := by
    rw [h]
  have h2 : Zs.conj ρ * (Zs.scale m β * Zs.conj β) = Zs.scale (m * Zs.norm β) (Zs.conj ρ) := by
    rw [Zs.scale_mul_left, Zs.mul_conj, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one]
  have h3 : Zs.conj ρ * ((ρ * γ) * Zs.conj β) = Zs.scale (Zs.norm ρ) (γ * Zs.conj β) := by
    calc Zs.conj ρ * ((ρ * γ) * Zs.conj β)
        = (Zs.conj ρ * ρ) * (γ * Zs.conj β) := by z_ring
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

private theorem normβ_div (b : Int) (A : Nat) (β : Zs (2 * b))
    (hβnorm : Zs.norm β = b * (A : Int) ^ 3 ∨ Zs.norm β = -(b * (A : Int) ^ 3)) :
    ((A : Int) * (A : Int)) ∣ Zs.norm β ∧
      ((A : Int) * ((A : Int) * (A : Int))) ∣ Zs.norm β := by
  constructor
  · rcases hβnorm with h | h
    · refine ⟨b * (A : Int), ?_⟩; rw [h]; grind
    · refine ⟨-b * (A : Int), ?_⟩; rw [h]; grind
  · rcases hβnorm with h | h
    · refine ⟨b, ?_⟩; rw [h]; grind
    · refine ⟨-b, ?_⟩; rw [h]; grind

private theorem split_8b_two {b : Int} (hb_odd : b % 2 = 1) (x : Zs (2 * b))
    (h : Zs.norm x = 8 * b ∨ Zs.norm x = -8 * b) :
    ∃ y : Zs (2 * b), x = Zs.scale 2 y ∧
      (Zs.norm y = 2 * b ∨ Zs.norm y = -2 * b) := by
  have h2a : x.a % 2 = 0 := by
    unfold Zs.norm at h
    have h2d : (2 : Int) ∣ x.a * x.a := by
      rcases h with h | h
      · exact ⟨b * (x.b * x.b) + 4 * b, by grind⟩
      · exact ⟨b * (x.b * x.b) - 4 * b, by grind⟩
    rcases h2d with ⟨m, hm⟩
    have hmod : (x.a * x.a) % 2 = 0 := by omega
    have hr : x.a % 2 = 0 ∨ x.a % 2 = 1 := by omega
    rcases hr with h0 | h1
    · exact h0
    · exfalso; rw [Int.mul_emod, h1] at hmod; exact absurd hmod (by decide)
  let xa := x.a / 2
  have hxa : x.a = 2 * xa := by omega
  have h2b : x.b % 2 = 0 := by
    unfold Zs.norm at h; rw [hxa] at h
    have h2d : (2 : Int) ∣ b * (x.b * x.b) := by
      rcases h with h | h
      · exact ⟨xa * xa - 2 * b, by grind⟩
      · exact ⟨xa * xa + 2 * b, by grind⟩
    rcases h2d with ⟨m, hm⟩
    have hmod : (b * (x.b * x.b)) % 2 = 0 := by omega
    have hr : x.b % 2 = 0 ∨ x.b % 2 = 1 := by omega
    rcases hr with h0 | h1
    · exact h0
    · exfalso
      have hbb : (x.b * x.b) % 2 = 1 := by rw [Int.mul_emod, h1]; decide
      rw [Int.mul_emod, hb_odd, hbb] at hmod
      exact absurd hmod (by decide)
  let yb := x.b / 2
  have hyb : x.b = 2 * yb := by omega
  refine ⟨(⟨xa, yb⟩ : Zs (2 * b)), ?_, ?_⟩
  · ext <;> simp only [Zs.scale, hxa, hyb]
  · unfold Zs.norm at h ⊢; rw [hxa, hyb] at h
    rcases h with h | h
    · left; dsimp only; grind
    · right; dsimp only; grind

private theorem split_2b_sqrt {b : Int} (hb_odd : b % 2 = 1) (hb_pos : 0 < b)
    (hb_sqfree : ∀ x : Int, b ∣ x * x → b ∣ x) (x : Zs (2 * b))
    (h : Zs.norm x = 2 * b ∨ Zs.norm x = -2 * b) :
    ∃ u : Zs (2 * b), x = (⟨0, 1⟩ : Zs (2 * b)) * u ∧
      (Zs.norm u = 1 ∨ Zs.norm u = -1) := by
  have h2a : x.a % 2 = 0 := by
    unfold Zs.norm at h
    have h2d : (2 : Int) ∣ x.a * x.a := by
      rcases h with h | h
      · exact ⟨b * (x.b * x.b) + b, by grind⟩
      · exact ⟨b * (x.b * x.b) - b, by grind⟩
    rcases h2d with ⟨m, hm⟩
    have hmod : (x.a * x.a) % 2 = 0 := by omega
    have hr : x.a % 2 = 0 ∨ x.a % 2 = 1 := by omega
    rcases hr with h0 | h1
    · exact h0
    · exfalso; rw [Int.mul_emod, h1] at hmod; exact absurd hmod (by decide)
  have hba : b ∣ x.a := by
    apply hb_sqfree
    unfold Zs.norm at h
    rcases h with h | h
    · exact ⟨2 * (x.b * x.b) + 2, by grind⟩
    · exact ⟨2 * (x.b * x.b) - 2, by grind⟩
  rcases Int.dvd_of_emod_eq_zero h2a with ⟨k2, hk2⟩
  rcases hba with ⟨kb, hkb⟩
  have hkb_even : kb % 2 = 0 := by
    have hmod : (b * kb) % 2 = 0 := by
      have : b * kb = 2 * k2 := by omega
      omega
    rw [Int.mul_emod, hb_odd] at hmod; omega
  let k := kb / 2
  have hkb2 : kb = 2 * k := by omega
  have h2bk : x.a = 2 * b * k := by rw [hkb, hkb2]; grind
  refine ⟨(⟨x.b, k⟩ : Zs (2 * b)), ?_, ?_⟩
  · ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul] <;> grind
  · unfold Zs.norm at h ⊢; rw [h2bk] at h
    have hb_ne0 : 2 * b ≠ 0 := by
      have := hb_pos
      omega
    rcases h with h | h
    · right; exact Int.eq_of_mul_eq_mul_left hb_ne0 (by grind)
    · left; exact Int.eq_of_mul_eq_mul_left hb_ne0 (by grind)

/-- Generic `L = 2` cube extraction: from `β ∈ I(A,X)`, `N(β) = ± b A³`, primitive
    coordinates, one obtains `4 β = π³ √(2b) u` with a unit `u`. -/
theorem extract_L2_general {b : Int} (hb_odd : b % 2 = 1) (hb_pos : 2 ≤ b)
    (hb_sqfree : ∀ x : Int, b ∣ x * x → b ∣ x)
    (hno_norm : ∀ z : Zs (2 * b), Zs.norm z ≠ b ∧ Zs.norm z ≠ -b)
    (hgen : ∀ (A : Nat), 0 < A → ∀ X : Int, (A : Int) ∣ (X * X - 2 * b) →
      (∃ π : Zs (2 * b), (Zs.norm π).natAbs = A ∧
        ∀ z : Zs (2 * b), InIdeal (2 * b) A X z → Zs.Dvd π z) ∨
      (∃ π : Zs (2 * b), (Zs.norm π).natAbs = 2 * A ∧
        ∀ z : Zs (2 * b), InIdeal (2 * b) A X z → Zs.Dvd π (Zs.scale 2 z)))
    (A : Nat) (hA : 0 < A) (X : Int) (hI : (A : Int) ∣ (X * X - 2 * b))
    (β : Zs (2 * b)) (hβin : InIdeal (2 * b) A X β)
    (hβnorm : Zs.norm β = b * (A : Int) ^ 3 ∨ Zs.norm β = -(b * (A : Int) ^ 3))
    (hcop : ∃ u v : Int, u * β.b + v * β.a = 1) :
    ∃ (u π : Zs (2 * b)), (Zs.norm u = 1 ∨ Zs.norm u = -1) ∧
      Zs.scale 4 β = π ^ 3 * (⟨0, 1⟩ : Zs (2 * b)) * u := by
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
  · exfalso
    have hπsign : Zs.norm π = (A : Int) ∨ Zs.norm π = -(A : Int) := by
      rcases Int.natAbs_eq (Zs.norm π) with h | h
      · left; rw [h, hπabs]
      · right; rw [h, hπabs]
    rcases hdiv β hβin with ⟨β1, hβ1⟩
    have hβ1in : InIdeal (2 * b) A X β1 :=
      inIdeal_of_scaled_factor (A := A) (X := X) (m := 1) (d := (A : Int)) (ρ := π) (γ := β1)
        (β := β) (by omega) (by decide) hβin
        (by rw [Zs.scale_one]; exact hβ1)
        (by rcases hπsign with h | h
            · left; simpa using h
            · right; simpa using h)
        (normβ_div b A β hβnorm).1 hdvd_cancel
    rcases hdiv β1 hβ1in with ⟨β2, hβ2⟩
    have hπsqnorm : Zs.norm (π * π) = (A : Int) * (A : Int) := by
      rw [Zs.norm_mul]
      rcases hπsign with h | h <;> rw [h] <;> grind
    have hβ2in : InIdeal (2 * b) A X β2 :=
      inIdeal_of_scaled_factor (A := A) (X := X) (m := 1) (d := (A : Int) * (A : Int))
        (ρ := π * π) (γ := β2) (β := β) (by
          have h := Nat.mul_pos hA hA
          have h' : ((A * A : Nat) : Int) = (A : Int) * (A : Int) := by push_cast; rfl
          rw [← h']; exact_mod_cast h)
        (by decide) hβin
        (by rw [Zs.scale_one, hβ1, hβ2]; z_ring)
        (by left; rw [hπsqnorm, Int.one_mul])
        (normβ_div b A β hβnorm).2 hdvd_cancel
    rcases hdiv β2 hβ2in with ⟨β3, hβ3⟩
    have hβeq : β = π * (π * (π * β3)) := by rw [hβ1, hβ2, hβ3]
    have hnorm3 : Zs.norm β3 = b ∨ Zs.norm β3 = -b := by
      have h1 := congrArg Zs.norm hβeq
      rw [Zs.norm_mul, Zs.norm_mul, Zs.norm_mul] at h1
      have hA3ne0 : (A : Int) * (A : Int) * (A : Int) ≠ 0 := by
        exact Int.mul_ne_zero (Int.mul_ne_zero hA_ne0 hA_ne0) hA_ne0
      rcases hβnorm with hbn | hbn <;> rw [hbn] at h1
      · rcases hπsign with hp | hn
        · rw [hp] at h1; left; refine Int.eq_of_mul_eq_mul_left hA3ne0 ?_; grind
        · rw [hn] at h1; right; refine Int.eq_of_mul_eq_mul_left hA3ne0 ?_; grind
      · rcases hπsign with hp | hn
        · rw [hp] at h1; right; refine Int.eq_of_mul_eq_mul_left hA3ne0 ?_; grind
        · rw [hn] at h1; left; refine Int.eq_of_mul_eq_mul_left hA3ne0 ?_; grind
    rcases hnorm3 with h3 | h3
    · exact (hno_norm β3).1 h3
    · exact (hno_norm β3).2 h3
  · have hπsign : Zs.norm π = 2 * (A : Int) ∨ Zs.norm π = -(2 * (A : Int)) := by
      rcases Int.natAbs_eq (Zs.norm π) with h | h
      · left; rw [h, hπabs]; omega
      · right; rw [h, hπabs]; omega
    rcases hdiv β hβin with ⟨β1, hβ1⟩
    have hβ1in : InIdeal (2 * b) A X β1 :=
      inIdeal_of_scaled_factor (A := A) (X := X) (m := 2) (d := (A : Int)) (ρ := π) (γ := β1)
        (β := β) (by omega) (by decide) hβin hβ1
        (by rcases hπsign with h | h
            · left; simpa using h
            · right; simpa using h)
        (normβ_div b A β hβnorm).1 hdvd_cancel
    rcases hdiv β1 hβ1in with ⟨β2, hβ2⟩
    have hπsqnorm : Zs.norm (π * π) = 4 * ((A : Int) * (A : Int)) := by
      rw [Zs.norm_mul]
      rcases hπsign with h | h <;> rw [h] <;> grind
    have h4β : Zs.scale 4 β = (π * π) * β2 := by
      calc Zs.scale 4 β = Zs.scale 2 (Zs.scale 2 β) := by rw [Zs.scale_scale]; congr 1
        _ = Zs.scale 2 (π * β1) := by rw [hβ1]
        _ = π * Zs.scale 2 β1 := by rw [Zs.scale_mul_right]
        _ = π * (π * β2) := by rw [hβ2]
        _ = (π * π) * β2 := by z_ring
    have hβ2in : InIdeal (2 * b) A X β2 :=
      inIdeal_of_scaled_factor (A := A) (X := X) (m := 4) (d := (A : Int) * (A : Int))
        (ρ := π * π) (γ := β2) (β := β) (by
          have h := Nat.mul_pos hA hA
          have h' : ((A * A : Nat) : Int) = (A : Int) * (A : Int) := by push_cast; rfl
          rw [← h']; exact_mod_cast h)
        (by decide) hβin h4β
        (by left; exact hπsqnorm)
        (normβ_div b A β hβnorm).2 hdvd_cancel
    rcases hdiv β2 hβ2in with ⟨β3, hβ3⟩
    have h8β : Zs.scale 8 β = π ^ 3 * β3 := by
      calc Zs.scale 8 β = Zs.scale 2 (Zs.scale 4 β) := by rw [Zs.scale_scale]; congr 1
        _ = Zs.scale 2 ((π * π) * β2) := by rw [h4β]
        _ = (π * π) * Zs.scale 2 β2 := by rw [Zs.scale_mul_right]
        _ = (π * π) * (π * β3) := by rw [hβ3]
        _ = π ^ 3 * β3 := by rw [Zs.cube_eq]; z_ring
    have hfac8 : (8 : Int) * (A : Int) * (A : Int) * (A : Int) ≠ 0 := by
      exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (by decide) hA_ne0) hA_ne0) hA_ne0
    have hnorm3 : Zs.norm β3 = 8 * b ∨ Zs.norm β3 = -8 * b := by
      have h1 := congrArg Zs.norm h8β
      rw [Zs.norm_scale, Zs.norm_mul, Zs.norm_cube] at h1
      rcases hβnorm with hbn | hbn <;> rw [hbn] at h1
      · rcases hπsign with hp | hn
        · rw [hp] at h1; left; refine Int.eq_of_mul_eq_mul_left hfac8 ?_; grind
        · rw [hn] at h1; right; refine Int.eq_of_mul_eq_mul_left hfac8 ?_; grind
      · rcases hπsign with hp | hn
        · rw [hp] at h1; right; refine Int.eq_of_mul_eq_mul_left hfac8 ?_; grind
        · rw [hn] at h1; left; refine Int.eq_of_mul_eq_mul_left hfac8 ?_; grind
    rcases split_8b_two hb_odd β3 hnorm3 with ⟨β4, hβ3eq, hnorm4⟩
    rcases split_2b_sqrt hb_odd (by omega) hb_sqfree β4 hnorm4 with ⟨u, hβ4eq, hnormu⟩
    have h4β' : Zs.scale 4 β = π ^ 3 * β4 := by
      apply Zs.scale_cancel (by decide : (2 : Int) ≠ 0)
      calc Zs.scale 2 (Zs.scale 4 β) = Zs.scale 8 β := by rw [Zs.scale_scale]; congr 1
        _ = π ^ 3 * β3 := h8β
        _ = π ^ 3 * Zs.scale 2 β4 := by rw [hβ3eq]
        _ = Zs.scale 2 (π ^ 3 * β4) := by rw [Zs.scale_mul_right]
    refine ⟨u, π, hnormu, ?_⟩
    rw [h4β', hβ4eq]
    z_ring

/-! ## Part 7: Unit groups of `Z[√58]` and `Z[√202]` modulo cubes -/

def eps58 : Z58 := ⟨99, 13⟩
def epsInv58 : Z58 := ⟨-99, 13⟩

theorem eps58_mul_inv : eps58 * epsInv58 = 1 := by decide
theorem epsInv58_mul : epsInv58 * eps58 = 1 := by decide
theorem norm_eps58 : Zs.norm eps58 = -1 := by decide
theorem norm_epsInv58 : Zs.norm epsInv58 = -1 := by decide

private theorem unit_pos_descent58 {u : Z58} (hu : Zs.norm u = 1 ∨ Zs.norm u = -1)
    (ha : 0 < u.a) (hb : 0 < u.b) :
    ((u * epsInv58).b).natAbs < u.b.natAbs := by
  have hsq : u.a * u.a = 58 * (u.b * u.b) + 1 ∨
      u.a * u.a = 58 * (u.b * u.b) - 1 := by
    unfold Zs.norm at hu
    rcases hu with h | h
    · left; omega
    · right; omega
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

theorem unit_mod_cubes58 : ∀ u : Z58, (Zs.norm u = 1 ∨ Zs.norm u = -1) →
    ∃ (c : UnitCoset) (w : Z58), u = c.toZ eps58 * w ^ 3 := by
  apply unit_mod_cubes (D := 58) (by decide) eps58 epsInv58 eps58_mul_inv
    (Or.inr norm_epsInv58) (fun u hu ha hb => unit_pos_descent58 hu ha hb)
  exact ⟨.eps2, -epsInv58, by decide⟩

def eps101 : Z202 := ⟨3141, 221⟩
def epsInv101 : Z202 := ⟨-3141, 221⟩

theorem eps101_mul_inv : eps101 * epsInv101 = 1 := by decide
theorem epsInv101_mul : epsInv101 * eps101 = 1 := by decide
theorem norm_eps101 : Zs.norm eps101 = -1 := by decide
theorem norm_epsInv101 : Zs.norm epsInv101 = -1 := by decide

private theorem sq_ne_201 (r : Int) : r * r ≠ 201 := by
  intro h
  have hle : r.natAbs * r.natAbs = 201 := by
    have : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
    omega
  by_cases h15 : 15 ≤ r.natAbs
  · have := Nat.mul_le_mul h15 h15
    omega
  · have hc : r.natAbs ≤ 14 := by omega
    have := Nat.mul_le_mul hc hc
    omega

private theorem sq_ne_203 (r : Int) : r * r ≠ 203 := by
  intro h
  have hle : r.natAbs * r.natAbs = 203 := by
    have : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
    omega
  by_cases h15 : 15 ≤ r.natAbs
  · have := Nat.mul_le_mul h15 h15
    omega
  · have hc : r.natAbs ≤ 14 := by omega
    have := Nat.mul_le_mul hc hc
    omega

private theorem sq_ne_807 (r : Int) : r * r ≠ 807 := by
  intro h
  have hle : r.natAbs * r.natAbs = 807 := by
    have : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
    omega
  by_cases h29 : 29 ≤ r.natAbs
  · have := Nat.mul_le_mul h29 h29
    omega
  · have hc : r.natAbs ≤ 28 := by omega
    have := Nat.mul_le_mul hc hc
    omega

private theorem sq_ne_809 (r : Int) : r * r ≠ 809 := by
  intro h
  have hle : r.natAbs * r.natAbs = 809 := by
    have : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
    omega
  by_cases h29 : 29 ≤ r.natAbs
  · have := Nat.mul_le_mul h29 h29
    omega
  · have hc : r.natAbs ≤ 28 := by omega
    have := Nat.mul_le_mul hc hc
    omega

private theorem unit_pos_descent101 {u : Z202} (hu : Zs.norm u = 1 ∨ Zs.norm u = -1)
    (ha : 0 < u.a) (hb : 0 < u.b) :
    ((u * epsInv101).b).natAbs < u.b.natAbs := by
  have hsq : u.a * u.a = 202 * (u.b * u.b) + 1 ∨
      u.a * u.a = 202 * (u.b * u.b) - 1 := by
    unfold Zs.norm at hu
    rcases hu with h | h
    · left; omega
    · right; omega
  have hb3 : 3 ≤ u.b := by
    by_cases h3 : 3 ≤ u.b
    · exact h3
    · exfalso
      have hb_le2 : u.b ≤ 2 := by omega
      have hcases : u.b = 1 ∨ u.b = 2 := by omega
      rcases hcases with h1 | h2
      · rw [h1] at hsq
        rcases hsq with h | h
        · exact sq_ne_203 u.a (by omega)
        · exact sq_ne_201 u.a (by omega)
      · rw [h2] at hsq
        rcases hsq with h | h
        · exact sq_ne_809 u.a (by omega)
        · exact sq_ne_807 u.a (by omega)
  have hb2 : 9 ≤ u.b * u.b := by
    have := Int.mul_le_mul hb3 hb3 (by decide : (0 : Int) ≤ 3) (by omega : (0 : Int) ≤ u.b)
    omega
  have h2pc : 221 * 221 < 2 * 3141 * (u.b * u.b) := by omega
  have hlow : 3140 * u.b < 221 * u.a := by
    by_cases hle : 221 * u.a ≤ 3140 * u.b
    · exfalso
      have hpos1 : (0 : Int) ≤ 221 * u.a := by
        have := Int.mul_pos (by decide : (0 : Int) < 221) ha; omega
      have hpos2 : (0 : Int) ≤ 3140 * u.b := by
        have := Int.mul_pos (by decide : (0 : Int) < 3140) hb; omega
      have hmul := Int.mul_le_mul hle hle hpos1 hpos2
      have hqa : (221 * u.a) * (221 * u.a) =
          (3141 * 3141 + 1) * (u.b * u.b) + 221 * 221 ∨
          (221 * u.a) * (221 * u.a) =
          (3141 * 3141 + 1) * (u.b * u.b) - 221 * 221 := by
        rcases hsq with hs | hs
        · left
          have h1 : (221 * u.a) * (221 * u.a) = 221 * 221 * (u.a * u.a) := by grind
          rw [h1, hs]; grind
        · right
          have h1 : (221 * u.a) * (221 * u.a) = 221 * 221 * (u.a * u.a) := by grind
          rw [h1, hs]; grind
      have hpm : (3140 * u.b) * (3140 * u.b) =
          (3141 * 3141 + 1) * (u.b * u.b) - 2 * 3141 * (u.b * u.b) := by grind
      rw [hpm] at hmul
      rcases hqa with hq | hq <;> rw [hq] at hmul <;> omega
    · omega
  have hhigh : 221 * u.a < 3142 * u.b := by
    by_cases hle : 3142 * u.b ≤ 221 * u.a
    · exfalso
      have hpos1 : (0 : Int) ≤ 221 * u.a := by
        have := Int.mul_pos (by decide : (0 : Int) < 221) ha; omega
      have hpos2 : (0 : Int) ≤ 3142 * u.b := by
        have := Int.mul_pos (by decide : (0 : Int) < 3142) hb; omega
      have hmul := Int.mul_le_mul hle hle hpos2 hpos1
      have hqa : (221 * u.a) * (221 * u.a) =
          (3141 * 3141 + 1) * (u.b * u.b) + 221 * 221 ∨
          (221 * u.a) * (221 * u.a) =
          (3141 * 3141 + 1) * (u.b * u.b) - 221 * 221 := by
        rcases hsq with hs | hs
        · left
          have h1 : (221 * u.a) * (221 * u.a) = 221 * 221 * (u.a * u.a) := by grind
          rw [h1, hs]; grind
        · right
          have h1 : (221 * u.a) * (221 * u.a) = 221 * 221 * (u.a * u.a) := by grind
          rw [h1, hs]; grind
      have hpp : (3142 * u.b) * (3142 * u.b) =
          (3141 * 3141 + 1) * (u.b * u.b) + 2 * 3141 * (u.b * u.b) := by grind
      rw [hpp] at hmul
      rcases hqa with hq | hq <;> rw [hq] at hmul <;> omega
    · omega
  have hdb : (u * epsInv101).b = 221 * u.a - 3141 * u.b := by
    simp only [HMul.hMul, Mul.mul, Zs.mul, epsInv101]; grind
  have hub : ((u.b.natAbs : Nat) : Int) = u.b := Int.natAbs_of_nonneg (by omega)
  rw [hdb]
  have hlt : (((221 * u.a - 3141 * u.b).natAbs : Nat) : Int) < ((u.b.natAbs : Nat) : Int) := by
    rw [hub]
    rcases Int.natAbs_eq (221 * u.a - 3141 * u.b) with hd | hd
    · rw [hd]; omega
    · rw [hd]; omega
  exact Int.ofNat_lt.mp hlt

theorem unit_mod_cubes101 : ∀ u : Z202, (Zs.norm u = 1 ∨ Zs.norm u = -1) →
    ∃ (c : UnitCoset) (w : Z202), u = c.toZ eps101 * w ^ 3 := by
  apply unit_mod_cubes (D := 202) (by decide) eps101 epsInv101 eps101_mul_inv
    (Or.inr norm_epsInv101) (fun u hu ha hb => unit_pos_descent101 hu ha hb)
  exact ⟨.eps2, -epsInv101, by decide⟩

/-! ## Part 8: Mod-9 obstruction for the `(b, 3)` endpoint -/

/-- Kernel-checkable mod-9 obstruction for `b^3 t^2 = 9 a^3 + 2`: the `b`-coordinate
    of `(C + E√D) (m + n√D)^3` must never equal `4` (the `b`-coordinate of
    `scale 4 (X + √(2b))`).  Here `D = 2 b9`. -/
def b3Blocked (b9 u v : Nat) : Bool :=
  (List.range 9).all fun m =>
    (List.range 9).all fun n =>
      let A := (m * m * m + 6 * b9 * m * n * n) % 9
      let B := (3 * m * m * n + 2 * b9 * n * n * n) % 9
      (v * A + u * B) % 9 != 4

private theorem b3Blocked_sound {b u v m n : Int}
    (hchk : b3Blocked (b % 9).toNat (u % 9).toNat (v % 9).toNat = true) :
    (v * (m ^ 3 + 6 * b * m * n ^ 2) + u * (3 * m ^ 2 * n + 2 * b * n ^ 3)) % 9 ≠ 4 := by
  have hb0 : 0 ≤ b % 9 := Int.emod_nonneg b (by decide)
  have hu0 : 0 ≤ u % 9 := Int.emod_nonneg u (by decide)
  have hv0 : 0 ≤ v % 9 := Int.emod_nonneg v (by decide)
  have hm0 : 0 ≤ m % 9 := Int.emod_nonneg m (by decide)
  have hn0 : 0 ≤ n % 9 := Int.emod_nonneg n (by decide)
  have hm9 : (m % 9).toNat < 9 := by have := Int.emod_lt_of_pos m (by decide : (0 : Int) < 9); omega
  have hn9 : (n % 9).toNat < 9 := by have := Int.emod_lt_of_pos n (by decide : (0 : Int) < 9); omega
  have h1 := all_range9_elim (all_range9_elim hchk hm9) hn9
  simp only [bne_iff_ne, ne_eq] at h1
  let bN : Nat := (b % 9).toNat
  let uN : Nat := (u % 9).toNat
  let vN : Nat := (v % 9).toNat
  let mN : Nat := (m % 9).toNat
  let nN : Nat := (n % 9).toNat
  have hb9 : M9 b (bN : Int) := by unfold M9; omega
  have hu9 : M9 u (uN : Int) := by unfold M9; omega
  have hv9 : M9 v (vN : Int) := by unfold M9; omega
  have hm9' : M9 m (mN : Int) := by unfold M9; omega
  have hn9' : M9 n (nN : Int) := by unfold M9; omega
  have hpow2 : ∀ x : Int, x ^ 2 = x * x := fun x => by simp [Int.pow_succ, Int.pow_zero]
  have hpow3 : ∀ x : Int, x ^ 3 = x * x * x := fun x => by simp [Int.pow_succ, Int.pow_zero]
  have hM : M9 (v * (m ^ 3 + 6 * b * m * n ^ 2) + u * (3 * m ^ 2 * n + 2 * b * n ^ 3))
      ((vN : Int) * ((mN : Int) * mN * mN + 6 * bN * mN * (nN * nN)) +
       (uN : Int) * (3 * (mN * mN) * nN + 2 * bN * (nN * nN * nN))) := by
    rw [hpow3 m, hpow2 n, hpow2 m, hpow3 n]
    have hA1 := m9_mul (m9_mul hm9' hm9') hm9'
    have hA2 := m9_mul (m9_mul (m9_mul (m9_refl 6) hb9) hm9') (m9_mul hn9' hn9')
    have hB1 := m9_mul (m9_mul (m9_refl 3) (m9_mul hm9' hm9')) hn9'
    have hB2 := m9_mul (m9_mul (m9_refl 2) hb9) (m9_mul (m9_mul hn9' hn9') hn9')
    exact m9_add (m9_mul hv9 (m9_add hA1 hA2)) (m9_mul hu9 (m9_add hB1 hB2))
  unfold M9 at hM
  intro heq
  rw [heq] at hM
  have hcast : ((vN * ((mN * mN * mN + 6 * bN * mN * nN * nN) % 9) +
      uN * ((3 * mN * mN * nN + 2 * bN * nN * nN * nN) % 9)) % 9 : Nat) = 4 := by
    have hLHS : (((vN : Int) * ((mN : Int) * mN * mN + 6 * bN * mN * (nN * nN)) +
        (uN : Int) * (3 * (mN * mN) * nN + 2 * bN * (nN * nN * nN))) % 9) = (4 : Int) := by
      omega
    have hNatEq : ((vN * (mN * mN * mN + 6 * bN * mN * nN * nN) +
        uN * (3 * mN * mN * nN + 2 * bN * nN * nN * nN)) % 9 : Nat) = 4 := by
      have h1' : (((vN * (mN * mN * mN + 6 * bN * mN * nN * nN) +
          uN * (3 * mN * mN * nN + 2 * bN * nN * nN * nN)) % 9 : Nat) : Int) = (4 : Int) := by
        push_cast
        have hring : (vN : Int) * ((mN : Int) * mN * mN + 6 * bN * mN * nN * nN) +
            (uN : Int) * (3 * mN * mN * nN + 2 * bN * nN * nN * nN) =
            (vN : Int) * ((mN : Int) * mN * mN + 6 * bN * mN * (nN * nN)) +
            (uN : Int) * (3 * (mN * mN) * nN + 2 * bN * (nN * nN * nN)) := by grind
        rw [hring]; exact hLHS
      exact Int.ofNat.inj h1'
    have hmod_nat : (vN * ((mN * mN * mN + 6 * bN * mN * nN * nN) % 9) +
        uN * ((3 * mN * mN * nN + 2 * bN * nN * nN * nN) % 9)) % 9 =
        (vN * (mN * mN * mN + 6 * bN * mN * nN * nN) +
         uN * (3 * mN * mN * nN + 2 * bN * nN * nN * nN)) % 9 := by
      rw [Nat.add_mod, Nat.mul_mod vN, Nat.mod_mod, ← Nat.mul_mod vN,
          Nat.mul_mod uN, Nat.mod_mod, ← Nat.mul_mod uN, ← Nat.add_mod]
    rw [hmod_nat, hNatEq]
  exact h1 hcast

private theorem b3_b_coord_mul_cube (b : Int) (K γ : Zs (2 * b)) :
    (K * γ ^ 3).b = K.b * (γ.a ^ 3 + 6 * b * γ.a * γ.b ^ 2) +
      K.a * (3 * γ.a ^ 2 * γ.b + 2 * b * γ.b ^ 3) := by
  rw [Zs.cube_eq]
  simp only [HMul.hMul, Mul.mul, Zs.mul]
  grind

/-! ## Part 9: Peeling `δ_3` and the generic `(b, 3)` cube-descent engine -/

private theorem peel_s3 (b : Int) (a : Nat) (X : Int) (δ : Zs (2 * b))
    (hXeq : X * X - 2 * b = 9 * b * (a : Int) ^ 3)
    (hδnorm : Zs.norm δ = 9 ∨ Zs.norm δ = -9)
    (hq1 : (9 : Int) ∣ (δ.a * X - 2 * b * δ.b))
    (hq2 : (9 : Int) ∣ (δ.a - δ.b * X)) :
    ∃ β' : Zs (2 * b), (⟨X, 1⟩ : Zs (2 * b)) = δ * β' ∧
      InIdeal (2 * b) a X β' ∧
      (Zs.norm β' = b * (a : Int) ^ 3 ∨ Zs.norm β' = -(b * (a : Int) ^ 3)) ∧
      (∃ u v : Int, u * β'.b + v * β'.a = 1) := by
  have hNne : Zs.norm δ ≠ 0 := by rcases hδnorm with h | h <;> rw [h] <;> omega
  have hNdef : Zs.norm δ = δ.a * δ.a - 2 * b * (δ.b * δ.b) := rfl
  rcases hq1 with ⟨q1, hq1eq⟩
  rcases hq2 with ⟨q2, hq2eq⟩
  have hmain : ∃ p1 p2 : Int, Zs.norm δ * p1 = δ.a * X - 2 * b * δ.b ∧
      Zs.norm δ * p2 = δ.a - δ.b * X := by
    rcases hδnorm with hN | hN
    · exact ⟨q1, q2, by rw [hN, hq1eq], by rw [hN, hq2eq]⟩
    · refine ⟨-q1, -q2, ?_, ?_⟩
      · rw [hN]; rw [hq1eq]; grind
      · rw [hN]; rw [hq2eq]; grind
  rcases hmain with ⟨p1, p2, hp1, hp2⟩
  have hβeq : (⟨X, 1⟩ : Zs (2 * b)) = δ * (⟨p1, p2⟩ : Zs (2 * b)) := by
    ext
    · apply Int.eq_of_mul_eq_mul_left hNne
      simp only [Zs.mul, HMul.hMul, Mul.mul]
      have h1 : Zs.norm δ * X = Zs.norm δ * (δ.a * p1 + 2 * b * δ.b * p2) := by
        have h2 : Zs.norm δ * (δ.a * p1 + 2 * b * δ.b * p2)
            = δ.a * (Zs.norm δ * p1) + 2 * b * δ.b * (Zs.norm δ * p2) := by grind
        rw [h2, hp1, hp2, hNdef]; grind
      exact h1
    · apply Int.eq_of_mul_eq_mul_left hNne
      simp only [Zs.mul, HMul.hMul, Mul.mul]
      have h1 : Zs.norm δ * 1 = Zs.norm δ * (δ.a * p2 + δ.b * p1) := by
        have h2 : Zs.norm δ * (δ.a * p2 + δ.b * p1)
            = δ.a * (Zs.norm δ * p2) + δ.b * (Zs.norm δ * p1) := by grind
        rw [h2, hp1, hp2, hNdef]; grind
      exact h1
  have hqdiff : Zs.norm δ * (p1 - X * p2) = δ.b * (X * X - 2 * b) := by
    have h1 : Zs.norm δ * (p1 - X * p2) = Zs.norm δ * p1 - X * (Zs.norm δ * p2) := by grind
    rw [h1, hp1, hp2]; grind
  have hI : InIdeal (2 * b) a X (⟨p1, p2⟩ : Zs (2 * b)) := by
    change (a : Int) ∣ (p1 - X * p2)
    rcases hδnorm with hN | hN
    · have hq' : 9 * (p1 - X * p2) = δ.b * (X * X - 2 * b) := by
        have h := hqdiff; rw [hN] at h; exact h
      have hd : p1 - X * p2 = b * δ.b * (a : Int) ^ 3 := by
        have h2 : 9 * (p1 - X * p2) = 9 * (b * δ.b * (a : Int) ^ 3) := by
          rw [hq', hXeq]; grind
        exact Int.eq_of_mul_eq_mul_left (by decide : (9 : Int) ≠ 0) h2
      refine ⟨b * δ.b * (a : Int) * (a : Int), ?_⟩
      rw [hd]; grind
    · have hq' : 9 * (p1 - X * p2) = -(δ.b * (X * X - 2 * b)) := by
        have h := hqdiff; rw [hN] at h; grind
      have hd : p1 - X * p2 = -(b * δ.b * (a : Int) ^ 3) := by
        have h2 : 9 * (p1 - X * p2) = 9 * (-(b * δ.b * (a : Int) ^ 3)) := by
          rw [hq', hXeq]; grind
        exact Int.eq_of_mul_eq_mul_left (by decide : (9 : Int) ≠ 0) h2
      refine ⟨-(b * δ.b * (a : Int) * (a : Int)), ?_⟩
      rw [hd]; grind
  have hβnorm : Zs.norm (⟨p1, p2⟩ : Zs (2 * b)) = b * (a : Int) ^ 3 ∨
      Zs.norm (⟨p1, p2⟩ : Zs (2 * b)) = -(b * (a : Int) ^ 3) := by
    have hβnorm0 : Zs.norm (⟨X, 1⟩ : Zs (2 * b)) = X * X - 2 * b := by
      unfold Zs.norm; grind
    have hn := congrArg Zs.norm hβeq
    rw [hβnorm0, hXeq, Zs.norm_mul] at hn
    rcases hδnorm with hN | hN
    · left
      rw [hN] at hn
      have h2 : 9 * (b * (a : Int) ^ 3) = 9 * Zs.norm (⟨p1, p2⟩ : Zs (2 * b)) := by grind
      exact (Int.eq_of_mul_eq_mul_left (by decide : (9 : Int) ≠ 0) h2).symm
    · right
      rw [hN] at hn
      have h2 : 9 * (b * (a : Int) ^ 3) = 9 * (-(Zs.norm (⟨p1, p2⟩ : Zs (2 * b)))) := by grind
      have h3 := Int.eq_of_mul_eq_mul_left (by decide : (9 : Int) ≠ 0) h2
      omega
  have hcop : ∃ u v : Int, u * (⟨p1, p2⟩ : Zs (2 * b)).b +
      v * (⟨p1, p2⟩ : Zs (2 * b)).a = 1 := by
    refine ⟨δ.a, δ.b, ?_⟩
    have hb := congrArg Zs.b hβeq
    simp only [Zs.mul, HMul.hMul, Mul.mul] at hb
    change δ.a * p2 + δ.b * p1 = 1
    exact hb.symm
  exact ⟨(⟨p1, p2⟩ : Zs (2 * b)), hβeq, hI, hβnorm, hcop⟩

/-- **Generic `(b, 3)` cube-descent engine**: from `b^3 t^2 = 9a^3 + 2` and a split-prime
    divisor `δ_3` of norm `±9` satisfying the ideal conditions, produce the unit-coset
    factorization `4(X + √(2b)) = √(2b) · c · δ_3 · γ^3`. -/
theorem b3_descent_L2 {b : Int} (hb_pos : 2 ≤ b) (hb_odd : b % 2 = 1)
    (hb_sqfree : ∀ x : Int, b ∣ x * x → b ∣ x)
    (hno_norm : ∀ z : Zs (2 * b), Zs.norm z ≠ b ∧ Zs.norm z ≠ -b)
    (hgen : ∀ (A : Nat), 0 < A → ∀ X : Int, (A : Int) ∣ (X * X - 2 * b) →
      (∃ π : Zs (2 * b), (Zs.norm π).natAbs = A ∧
        ∀ z : Zs (2 * b), InIdeal (2 * b) A X z → Zs.Dvd π z) ∨
      (∃ π : Zs (2 * b), (Zs.norm π).natAbs = 2 * A ∧
        ∀ z : Zs (2 * b), InIdeal (2 * b) A X z → Zs.Dvd π (Zs.scale 2 z)))
    (eps : Zs (2 * b)) (hunit : ∀ u : Zs (2 * b),
      (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs (2 * b)), u = c.toZ eps * w ^ 3)
    (a : Nat) (ha : 0 < a) (X : Int)
    (hXeq : X * X - 2 * b = 9 * b * (a : Int) ^ 3)
    (δ : Zs (2 * b)) (hδnorm : Zs.norm δ = 9 ∨ Zs.norm δ = -9)
    (hq1 : (9 : Int) ∣ (δ.a * X - 2 * b * δ.b))
    (hq2 : (9 : Int) ∣ (δ.a - δ.b * X)) :
    ∃ (c : UnitCoset) (w : Zs (2 * b)),
      Zs.scale 4 (⟨X, 1⟩ : Zs (2 * b)) =
        ((⟨0, 1⟩ : Zs (2 * b)) * c.toZ eps * δ) * w ^ 3 := by
  have hI : (a : Int) ∣ (X * X - 2 * b) := by
    refine ⟨9 * b * (a : Int) * (a : Int), ?_⟩
    rw [hXeq]; grind
  rcases peel_s3 b a X δ hXeq hδnorm hq1 hq2 with ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
  rcases extract_L2_general hb_odd hb_pos hb_sqfree hno_norm hgen a ha X hI β' hβ'in
      hβ'norm hcop with ⟨u, π, hnormu, h4⟩
  rcases hunit u hnormu with ⟨c, w, hu⟩
  refine ⟨c, π * w, ?_⟩
  calc Zs.scale 4 (⟨X, 1⟩ : Zs (2 * b)) = Zs.scale 4 (δ * β') := by rw [hβeq]
    _ = δ * Zs.scale 4 β' := by rw [Zs.scale_mul_right]
    _ = δ * (π ^ 3 * (⟨0, 1⟩ : Zs (2 * b)) * u) := by rw [h4]
    _ = ((⟨0, 1⟩ : Zs (2 * b)) * c.toZ eps * δ) * (π * w) ^ 3 := by
      rw [hu, Zs.mul_cube]; z_ring

private theorem kill_b3_branch {b : Int}
    (hb_pos : 2 ≤ b) (hb_odd : b % 2 = 1)
    (hb_sqfree : ∀ x : Int, b ∣ x * x → b ∣ x)
    (hno_norm : ∀ z : Zs (2 * b), Zs.norm z ≠ b ∧ Zs.norm z ≠ -b)
    (hgen : ∀ (A : Nat), 0 < A → ∀ X : Int, (A : Int) ∣ (X * X - 2 * b) →
      (∃ π : Zs (2 * b), (Zs.norm π).natAbs = A ∧
        ∀ z : Zs (2 * b), InIdeal (2 * b) A X z → Zs.Dvd π z) ∨
      (∃ π : Zs (2 * b), (Zs.norm π).natAbs = 2 * A ∧
        ∀ z : Zs (2 * b), InIdeal (2 * b) A X z → Zs.Dvd π (Zs.scale 2 z)))
    (eps : Zs (2 * b)) (hunit : ∀ u : Zs (2 * b),
      (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs (2 * b)), u = c.toZ eps * w ^ 3)
    (A : Nat) (hApos : 0 < A) (X : Int)
    (hXeqA : X * X - 2 * b = 9 * b * (A : Int) ^ 3)
    (δ : Zs (2 * b)) (hδnorm : Zs.norm δ = 9 ∨ Zs.norm δ = -9)
    (hq1 : (9 : Int) ∣ (δ.a * X - 2 * b * δ.b))
    (hq2 : (9 : Int) ∣ (δ.a - δ.b * X))
    (hgood : ∀ c : UnitCoset, b3Blocked (b % 9).toNat
      ((((⟨0, 1⟩ : Zs (2 * b)) * c.toZ eps * δ).a % 9).toNat)
      ((((⟨0, 1⟩ : Zs (2 * b)) * c.toZ eps * δ).b % 9).toNat) = true) : False := by
  rcases b3_descent_L2 hb_pos hb_odd hb_sqfree hno_norm hgen eps hunit A hApos X hXeqA
      δ hδnorm hq1 hq2 with ⟨c, w, hK⟩
  let K : Zs (2 * b) := (⟨0, 1⟩ : Zs (2 * b)) * c.toZ eps * δ
  have hK' : Zs.scale 4 (⟨X, 1⟩ : Zs (2 * b)) = K * w ^ 3 := by
    dsimp [K]; exact hK
  have hb := congrArg Zs.b hK'
  have hb4 : (Zs.scale 4 (⟨X, 1⟩ : Zs (2 * b))).b = 4 := by
    simp [Zs.scale]
  rw [hb4] at hb
  have hcoord := b3_b_coord_mul_cube b K w
  have hmod4 : (K.b * (w.a ^ 3 + 6 * b * w.a * w.b ^ 2) +
      K.a * (3 * w.a ^ 2 * w.b + 2 * b * w.b ^ 3)) % 9 = 4 := by
    rw [← hcoord, ← hb]; decide
  exact (b3Blocked_sound (b := b) (u := K.a) (v := K.b) (m := w.a) (n := w.b)
    (hgood c)) hmod4

/-! ## Part 10: Root classes modulo 9 and the unconditional `(29, 3)` / `(101, 3)` closures -/

private theorem root_sq_mod4 {x : Int} (h : (x * x - 4) % 9 = 0) :
    x % 9 = 2 ∨ x % 9 = 7 := by
  have hx2 : (x * x) % 9 = (x % 9 * (x % 9)) % 9 := Int.mul_emod x x 9
  have h1 : (x * x - 4) % 9 = ((x % 9) * (x % 9) - 4) % 9 := by
    calc (x * x - 4) % 9 = ((x * x) % 9 - 4 % 9) % 9 := Int.sub_emod (x * x) 4 9
      _ = (((x % 9) * (x % 9)) % 9 - 4 % 9) % 9 := by rw [hx2]
      _ = ((x % 9) * (x % 9) - 4) % 9 := (Int.sub_emod ((x % 9) * (x % 9)) 4 9).symm
  have h4 : ((x % 9) * (x % 9) - 4) % 9 = 0 := by rwa [h1] at h
  have hx0 : 0 ≤ x % 9 := Int.emod_nonneg x (by decide)
  have hx1 : x % 9 < 9 := Int.emod_lt_of_pos x (by decide)
  let u : Fin 9 := ⟨(x % 9).toNat, by omega⟩
  have hu : (u.val : Int) = x % 9 := by simp [u]; omega
  have hc : ∀ r : Fin 9, ((((r.val : Int) * r.val) - 4) % 9 = 0) →
      r.val = 2 ∨ r.val = 7 := by decide
  have hfin := hc u (by rw [hu]; exact h4)
  have hfin' : (u.val : Int) = 2 ∨ (u.val : Int) = 7 := by
    rcases hfin with h2 | h7
    · left; rw [h2]; rfl
    · right; rw [h7]; rfl
  rw [hu] at hfin'
  exact hfin'

private theorem root_mod9_of_b_eq2 {b : Int} (hb : b % 9 = 2) {x : Int}
    (h : (x * x - 2 * b) % 9 = 0) : x % 9 = 2 ∨ x % 9 = 7 := by
  have h2b : (2 * b) % 9 = 4 := by omega
  have h4 : (x * x - 4) % 9 = 0 := by
    have hsub : (x * x - 2 * b) % 9 = (x * x - 4) % 9 := by
      calc (x * x - 2 * b) % 9 = ((x * x) % 9 - (2 * b) % 9) % 9 :=
            Int.sub_emod (x * x) (2 * b) 9
        _ = (x * x - 4) % 9 := by
          rw [h2b]
          symm
          rw [Int.sub_emod, show (4 : Int) % 9 = 4 by decide]
    rwa [hsub] at h
  exact root_sq_mod4 h4

private theorem a_pos_of_eq_29 {a t : Int} (h : 29 ^ 3 * t ^ 2 = a ^ 3 * 9 + 2) :
    0 < a := by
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
      have hm := Int.mul_le_mul_of_nonneg_right hneg (by decide : (0 : Int) ≤ 9)
      have h5 : a ^ 3 * 9 ≤ -9 := by have := hm; omega
      omega
    · omega

private theorem a_pos_of_eq_101 {a t : Int} (h : 101 ^ 3 * t ^ 2 = a ^ 3 * 9 + 2) :
    0 < a := by
  have ht2 : 0 ≤ t * t := by have := Int.natAbs_mul_self (a := t); omega
  have htp : t ^ 2 = t * t := by simp [Int.pow_succ, Int.pow_zero]
  have h101 : (101 : Int) ^ 3 = 1030301 := by decide
  have hnn : 0 ≤ 1030301 * (t * t) := Int.mul_nonneg (by decide) ht2
  rw [htp, h101] at h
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
      have hm := Int.mul_le_mul_of_nonneg_right hneg (by decide : (0 : Int) ≤ 9)
      have h5 : a ^ 3 * 9 ≤ -9 := by have := hm; omega
      omega
    · omega

private theorem b3_branch_setup {b a t : Int}
    (h : b ^ 3 * t ^ 2 = 9 * a ^ 3 + 2) :
    (b * b * t) * (b * b * t) - 2 * b = 9 * b * a ^ 3 ∧
      (a : Int) ∣ ((b * b * t) * (b * b * t) - 2 * b) ∧
      ((b * b * t) * (b * b * t) - 2 * b) % 9 = 0 := by
  have htp : t ^ 2 = t * t := by simp [Int.pow_succ, Int.pow_zero]
  have h1 : b ^ 3 * (t * t) = 9 * a ^ 3 + 2 := by rwa [htp] at h
  have hXeq : (b * b * t) * (b * b * t) - 2 * b = 9 * b * a ^ 3 := by
    have h2 : (b * b * t) * (b * b * t) = b * (b ^ 3 * (t * t)) := by grind
    rw [h2, h1]; grind
  refine ⟨hXeq, ?_, ?_⟩
  · refine ⟨9 * b * a * a, ?_⟩
    rw [hXeq]; grind
  · have hdvd : (9 : Int) ∣ ((b * b * t) * (b * b * t) - 2 * b) :=
      ⟨b * a ^ 3, by rw [hXeq]; grind⟩
    exact Int.emod_eq_zero_of_dvd hdvd

private theorem sq_mod9_ne_two (t : Int) : (t * t) % 9 ≠ 2 := by
  have hx0 : 0 ≤ t % 9 := Int.emod_nonneg t (by decide)
  have hx1 : t % 9 < 9 := Int.emod_lt_of_pos t (by decide)
  let u : Fin 9 := ⟨(t % 9).toNat, by omega⟩
  have hu : (u.val : Int) = t % 9 := by simp [u]; omega
  have hc : ∀ r : Fin 9, ((r.val : Int) * r.val) % 9 ≠ 2 := by decide
  have h : ((t % 9) * (t % 9)) % 9 ≠ 2 := by
    have hc' := hc u
    rwa [hu] at hc'
  have hm : (t * t) % 9 = ((t % 9) * (t % 9)) % 9 := Int.mul_emod t t 9
  rwa [hm]

private theorem a_pos_of_eq_general {b a t : Int} (hb : 1 ≤ b)
    (h : b ^ 3 * t ^ 2 = 9 * a ^ 3 + 2) : 0 < a := by
  have ht2 : 0 ≤ t * t := by have := Int.natAbs_mul_self (a := t); omega
  have htp : t ^ 2 = t * t := by simp [Int.pow_succ, Int.pow_zero]
  have hb0 : 0 ≤ b := by omega
  have hbb0 : 0 ≤ b * b := Int.mul_nonneg hb0 hb0
  have hb3eq : b ^ 3 = b * b * b := by simp [Int.pow_succ, Int.pow_zero]
  have hb3nonneg : 0 ≤ b ^ 3 := by rw [hb3eq]; exact Int.mul_nonneg hbb0 hb0
  have hnn : 0 ≤ b ^ 3 * (t * t) := Int.mul_nonneg hb3nonneg ht2
  rw [htp] at h
  by_cases ha0 : a = 0
  · exfalso
    have h0 : a ^ 3 = 0 := by rw [ha0]; decide
    rw [h0] at h
    by_cases hb1 : b = 1
    · rw [hb1] at h
      have hsq : t * t = 2 := by
        have h1 : (1 : Int) ^ 3 = 1 := by decide
        rw [h1] at h; omega
      have hmod : (t * t) % 9 = 2 := by rw [hsq]; decide
      exact sq_mod9_ne_two t hmod
    · have hb2 : 2 ≤ b := by omega
      have hbb : (4 : Int) ≤ b * b := by
        have hm := Int.mul_le_mul (by omega : (2 : Int) ≤ b) (by omega : (2 : Int) ≤ b)
          (by omega : (0 : Int) ≤ 2) (by omega : (0 : Int) ≤ b)
        omega
      have h4b : (8 : Int) ≤ 4 * b := by
        have hm := Int.mul_le_mul (by omega : (4 : Int) ≤ 4) (by omega : (2 : Int) ≤ b)
          (by omega : (0 : Int) ≤ 2) (by omega : (0 : Int) ≤ 4)
        omega
      have hbb3 : (8 : Int) ≤ b * b * b := by
        have hm := Int.mul_le_mul hbb hb2 (by omega : (0 : Int) ≤ 2)
          (by omega : (0 : Int) ≤ b * b)
        have heq : b * b * b = (b * b) * b := by grind
        omega
      have hb3val : (8 : Int) ≤ b ^ 3 := by rw [hb3eq]; exact hbb3
      have htt : t * t = 0 ∨ 1 ≤ t * t := by omega
      rcases htt with hz | hz
      · rw [hz] at h
        have hzero : b ^ 3 * (0 : Int) = 0 := by grind
        omega
      · have hm := Int.mul_le_mul hb3val hz (by omega : (0 : Int) ≤ 1)
          (by omega : (0 : Int) ≤ b ^ 3)
        omega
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
      have hm := Int.mul_le_mul_of_nonneg_right hneg (by decide : (0 : Int) ≤ 9)
      have h5 : a ^ 3 * 9 ≤ -9 := by have := hm; omega
      omega
    · omega

/-- **Entry 069, parametric infinite-family theorem.**  For any `b ≥ 1`, any unit
    `ε = (p,q)` and split-prime divisor `δ_3 = (d0,d1)` of norm `±9`, a mod-9 blocking
    certificate for the six cosets and a cubic-descent witness for `b³t² = 9a³ + 2`
    imply that the endpoint equation has no integer solutions. -/
theorem b3_infinite_family_no_solution
    {b : Int} (hb : 1 ≤ b) (eps δ : Zs (2 * b))
    (_hεnorm : Zs.norm eps = 1 ∨ Zs.norm eps = -1)
    (_hδnorm : Zs.norm δ = 9 ∨ Zs.norm δ = -9)
    (hcert : ∀ c : UnitCoset, b3Blocked (b % 9).toNat
      ((((⟨0, 1⟩ : Zs (2 * b)) * c.toZ eps * δ).a % 9).toNat)
      ((((⟨0, 1⟩ : Zs (2 * b)) * c.toZ eps * δ).b % 9).toNat) = true)
    (hdesc : ∀ (a t : Int), 0 < a → b ^ 3 * t ^ 2 = 9 * a ^ 3 + 2 →
      ∃ (c : UnitCoset) (w : Zs (2 * b)),
        Zs.scale 4 (⟨b * b * t, 1⟩ : Zs (2 * b)) =
          ((⟨0, 1⟩ : Zs (2 * b)) * c.toZ eps * δ) * w ^ 3)
    (a t : Int) : b ^ 3 * t ^ 2 ≠ 9 * a ^ 3 + 2 := by
  intro h
  have ha := a_pos_of_eq_general hb h
  rcases hdesc a t ha h with ⟨c, w, hK⟩
  let K : Zs (2 * b) := (⟨0, 1⟩ : Zs (2 * b)) * c.toZ eps * δ
  have hK' : Zs.scale 4 (⟨b * b * t, 1⟩ : Zs (2 * b)) = K * w ^ 3 := by
    dsimp [K]; exact hK
  have hbcoord := congrArg Zs.b hK'
  have hb4 : (Zs.scale 4 (⟨b * b * t, 1⟩ : Zs (2 * b))).b = 4 := by simp [Zs.scale]
  rw [hb4] at hbcoord
  have hcoord := b3_b_coord_mul_cube b K w
  have hmod4 : (K.b * (w.a ^ 3 + 6 * b * w.a * w.b ^ 2) +
      K.a * (3 * w.a ^ 2 * w.b + 2 * b * w.b ^ 3)) % 9 = 4 := by
    rw [← hcoord, ← hbcoord]; decide
  exact (b3Blocked_sound (b := b) (u := K.a) (v := K.b) (m := w.a) (n := w.b)
    (hcert c)) hmod4

/-- **Entry 069, concrete closure `(b, s) = (29, 3)`**: `29³ t² = 9a³ + 2` has no integer
    solutions. -/
theorem b29_s3_no_solution (a t : Int) : (29 : Int) ^ 3 * t ^ 2 ≠ a ^ 3 * 3 ^ 2 + 2 := by
  intro h
  have h' : (29 : Int) ^ 3 * t ^ 2 = 9 * a ^ 3 + 2 := by
    rw [h, show (3 : Int) ^ 2 = 9 by decide]; grind
  have h'' : (29 : Int) ^ 3 * t ^ 2 = a ^ 3 * 9 + 2 := by rw [h']; grind
  have ha0 : 0 < a := a_pos_of_eq_29 h''
  rcases b3_branch_setup (b := 29) h' with ⟨hXeq, _, hmod⟩
  let X : Int := 29 * 29 * t
  have hXeq' : X * X - 2 * 29 = 9 * 29 * a ^ 3 := by dsimp [X]; exact hXeq
  have hmod' : (X * X - 2 * 29) % 9 = 0 := by dsimp [X]; exact hmod
  let A : Nat := a.natAbs
  have hAint : (A : Int) = a := by
    dsimp [A]; exact Int.natAbs_of_nonneg (by omega)
  have hApos : 0 < A := by dsimp [A]; exact Int.natAbs_pos.mpr (by omega)
  have hXeqA : X * X - 2 * 29 = 9 * 29 * (A : Int) ^ 3 := by
    rw [hAint]; exact hXeq'
  rcases root_mod9_of_b_eq2 (b := 29) (by decide) hmod' with hX2 | hX7
  · let δ : Z58 := ⟨7, -1⟩
    have hδnorm : Zs.norm δ = 9 ∨ Zs.norm δ = -9 := by dsimp [δ]; decide
    have hq1 : (9 : Int) ∣ (δ.a * X - 2 * 29 * δ.b) := by
      apply Int.dvd_of_emod_eq_zero
      show (7 * X - 58 * (-1)) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX2]; decide
    have hq2 : (9 : Int) ∣ (δ.a - δ.b * X) := by
      apply Int.dvd_of_emod_eq_zero
      show (7 - (-1) * X) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX2]; decide
    exact kill_b3_branch (b := 29) (by decide) (by decide) (fun x hx => dvd29_of_sq hx)
      norm_ne_pm_29 inIdeal_gen58 eps58 unit_mod_cubes58 A hApos X hXeqA δ hδnorm hq1 hq2
      (by intro c; cases c <;> decide)
  · let δ : Z58 := ⟨7, 1⟩
    have hδnorm : Zs.norm δ = 9 ∨ Zs.norm δ = -9 := by dsimp [δ]; decide
    have hq1 : (9 : Int) ∣ (δ.a * X - 2 * 29 * δ.b) := by
      apply Int.dvd_of_emod_eq_zero
      show (7 * X - 58 * 1) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX7]; decide
    have hq2 : (9 : Int) ∣ (δ.a - δ.b * X) := by
      apply Int.dvd_of_emod_eq_zero
      show (7 - 1 * X) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX7]; decide
    exact kill_b3_branch (b := 29) (by decide) (by decide) (fun x hx => dvd29_of_sq hx)
      norm_ne_pm_29 inIdeal_gen58 eps58 unit_mod_cubes58 A hApos X hXeqA δ hδnorm hq1 hq2
      (by intro c; cases c <;> decide)

/-- **Entry 069, concrete closure `(b, s) = (101, 3)`**: `101³ t² = 9a³ + 2` has no integer
    solutions.  The fundamental unit `3141 + 221√202` is large; its descent is supplied by
    `unit_pos_descent101` and the class-number-two base table `base_witness_202`. -/
theorem b101_s3_no_solution (a t : Int) : (101 : Int) ^ 3 * t ^ 2 ≠ a ^ 3 * 3 ^ 2 + 2 := by
  intro h
  have h' : (101 : Int) ^ 3 * t ^ 2 = 9 * a ^ 3 + 2 := by
    rw [h, show (3 : Int) ^ 2 = 9 by decide]; grind
  have h'' : (101 : Int) ^ 3 * t ^ 2 = a ^ 3 * 9 + 2 := by rw [h']; grind
  have ha0 : 0 < a := a_pos_of_eq_101 h''
  rcases b3_branch_setup (b := 101) h' with ⟨hXeq, _, hmod⟩
  let X : Int := 101 * 101 * t
  have hXeq' : X * X - 2 * 101 = 9 * 101 * a ^ 3 := by dsimp [X]; exact hXeq
  have hmod' : (X * X - 2 * 101) % 9 = 0 := by dsimp [X]; exact hmod
  let A : Nat := a.natAbs
  have hAint : (A : Int) = a := by
    dsimp [A]; exact Int.natAbs_of_nonneg (by omega)
  have hApos : 0 < A := by dsimp [A]; exact Int.natAbs_pos.mpr (by omega)
  have hXeqA : X * X - 2 * 101 = 9 * 101 * (A : Int) ^ 3 := by
    rw [hAint]; exact hXeq'
  rcases root_mod9_of_b_eq2 (b := 101) (by decide) hmod' with hX2 | hX7
  · let δ : Z202 := ⟨71, -5⟩
    have hδnorm : Zs.norm δ = 9 ∨ Zs.norm δ = -9 := by dsimp [δ]; decide
    have hq1 : (9 : Int) ∣ (δ.a * X - 2 * 101 * δ.b) := by
      apply Int.dvd_of_emod_eq_zero
      show (71 * X - 202 * (-5)) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX2]; decide
    have hq2 : (9 : Int) ∣ (δ.a - δ.b * X) := by
      apply Int.dvd_of_emod_eq_zero
      show (71 - (-5) * X) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX2]; decide
    exact kill_b3_branch (b := 101) (by decide) (by decide) (fun x hx => dvd101_of_sq hx)
      norm_ne_pm_101 inIdeal_gen202 eps101 unit_mod_cubes101 A hApos X hXeqA δ hδnorm
      hq1 hq2 (by intro c; cases c <;> decide)
  · let δ : Z202 := ⟨71, 5⟩
    have hδnorm : Zs.norm δ = 9 ∨ Zs.norm δ = -9 := by dsimp [δ]; decide
    have hq1 : (9 : Int) ∣ (δ.a * X - 2 * 101 * δ.b) := by
      apply Int.dvd_of_emod_eq_zero
      show (71 * X - 202 * 5) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX7]; decide
    have hq2 : (9 : Int) ∣ (δ.a - δ.b * X) := by
      apply Int.dvd_of_emod_eq_zero
      show (71 - 5 * X) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX7]; decide
    exact kill_b3_branch (b := 101) (by decide) (by decide) (fun x hx => dvd101_of_sq hx)
      norm_ne_pm_101 inIdeal_gen202 eps101 unit_mod_cubes101 A hApos X hXeqA δ hδnorm
      hq1 hq2 (by intro c; cases c <;> decide)

/-! ## Part 11: Mod-9 certificate for the `(b, 3)` infinite family (48 of 216 classes) -/

def b3NormMod9 (b9 p q : Nat) : Int :=
  ((p : Int) * p - 2 * (b9 : Int) * ((q : Int) * q)) % 9

def b3UnitClasses9 (b9 : Nat) : List (Nat × Nat) :=
  ((List.range 9).flatMap fun p => (List.range 9).map fun q => (p, q)).filter
    (fun x => b3NormMod9 b9 x.1 x.2 == 8)

def b3DeltaClasses9 (b9 : Nat) : List (Nat × Nat) :=
  ((List.range 9).flatMap fun p => (List.range 9).map fun q => (p, q)).filter
    (fun x => (b3NormMod9 b9 x.1 x.2 == 0) && (x.1 % 3 != 0 || x.2 % 3 != 0))

def b3Mul9 (b9 : Nat) (x y : Nat × Nat) : Nat × Nat :=
  ((x.1 * y.1 + 2 * b9 * x.2 * y.2) % 9, (x.1 * y.2 + x.2 * y.1) % 9)

def b3UnitPow9 (b9 : Nat) (eps : Nat × Nat) : Nat → Nat × Nat
  | 0 => (1, 0)
  | n + 1 => b3Mul9 b9 (b3UnitPow9 b9 eps n) eps

def b3SixCosets9 (b9 : Nat) (eps δ : Nat × Nat) : List (Nat × Nat) :=
  [0, 1, 2].flatMap fun j =>
    let e := b3UnitPow9 b9 eps j
    [b3Mul9 b9 e δ, b3Mul9 b9 e (δ.1, (9 - δ.2) % 9)]

structure B3Class where
  b9 : Nat
  p : Nat
  q : Nat
  d0 : Nat
  d1 : Nat

def B3Class.killed (x : B3Class) : Bool :=
  (b3SixCosets9 x.b9 (x.p, x.q) (x.d0, x.d1)).all fun K =>
    b3Blocked x.b9 K.1 K.2

def b3AllClasses : List B3Class :=
  [2, 5, 8].flatMap fun b9 =>
    (b3UnitClasses9 b9).flatMap fun e =>
      (b3DeltaClasses9 b9).map fun d =>
        { b9 := b9, p := e.1, q := e.2, d0 := d.1, d1 := d.2 }

set_option maxRecDepth 100000 in
private theorem b3_mod9_count_aux :
    b3AllClasses.length = 216 ∧
    (b3AllClasses.filter (fun x => x.killed)).length = 48 := by
  decide

/-- **Entry 069, mod-9 certificate.**  The 216 admissible residue classes are
    `3` classes of `b` (`2,5,8` mod 9) × `6` classes of units of norm `-1` × `12`
    primitive classes of `δ` of norm `0`; exactly `48` of them kill all six cosets
    `ε^j δ`, `ε^j \bar δ` (`j = 0,1,2`) modulo 9. -/
theorem b3_mod9_killed_48_of_216 :
    b3AllClasses.length = 216 ∧
    (b3AllClasses.filter (fun x => x.killed)).length = 48 ∧
    ∀ x ∈ b3AllClasses, x.killed = true →
      (b3SixCosets9 x.b9 (x.p, x.q) (x.d0, x.d1)).all
        (fun K => b3Blocked x.b9 K.1 K.2) = true := by
  refine ⟨b3_mod9_count_aux.1, b3_mod9_count_aux.2, ?_⟩
  intro x _ hk
  exact hk

#print axioms b3_mod9_killed_48_of_216
#print axioms b3_infinite_family_no_solution
#print axioms b3_descent_L2
#print axioms unit_mod_cubes58
#print axioms unit_mod_cubes101
#print axioms b29_s3_no_solution
#print axioms b101_s3_no_solution

end B3Inf
