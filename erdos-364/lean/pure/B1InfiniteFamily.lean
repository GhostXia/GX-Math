/-
  B1InfiniteFamily.lean
  ---------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Entry 062: Unified infinite-family closure criterion for the Erdős #364 endpoint equation
      b^3 * t^2 = a^3 + 2   (i.e. (b, s) = (b, 1))
  via elementary pure-`Int` quadratic-ring descent in `Z[sqrt (2b)]` (covering BOTH
  `b ≡ 5 (mod 8)` with `N(ε) = -1` AND `b ≡ 1 (mod 8)` with `N(ε) = +1`, and arbitrary
  non-principal ideal norm parameter `L` such as `L = 2` or `L = 3`), together with
  100% unconditional concrete closures:
    * `b17_s1_no_solution` : ∀ a t : Int, 17^3 * t^2 ≠ a^3 + 2
        (FIRST unconditional `b ≡ 1 (mod 8)`, `b > 1` endpoint closure; closes `(17, 1)`
         in `PAIRS29`, previously thought locally blocked because its `j = 1` coset
         `207 x^3 + 3621 x^2 y + 21114 x y^2 + 41038 y^3 = 1` collapses to `3 U^2 V + 34 V^3 = 17`!)
    * `b37_s1_no_solution` : ∀ a t : Int, 37^3 * t^2 ≠ a^3 + 2
    * `b61_s1_no_solution` : ∀ a t : Int, 61^3 * t^2 ≠ a^3 + 2
    * `b5_s1_no_solution`  : ∀ a t : Int,  5^3 * t^2 ≠ a^3 + 2  (recovers Entry 059)

  Key Mathematical Insights
  -------------------------
  1. Multiplying `(X + sqrt(2b)) = P_b * I^3` by `(b) = P_b^2` yields the UNIFORM equation
         b * (X + sqrt(2b)) = ε^j * (m + n * sqrt(2b))^3,   j ∈ {0, 1, 2},
     regardless of whether `P_b` is principal (`b = 17`) or non-principal (`b = 5, 37, 61`),
     and regardless of whether `N(ε) = +1` or `N(ε) = -1`.
  2. The `j = 0` coset `3 m^2 n + 2 b n^3 = b` is unconditionally impossible for EVERY integer
     `b ≥ 1` by pure sign/positivity (`n ≤ 0 ⇒ LHS ≤ 0 < b`; `n ≥ 1 ⇒ LHS ≥ 2 b > b`).
  3. The `j = 1, 2` cosets are simultaneously eliminated modulo 9 on 48 / 108 (44.4%) of all
     valid `(b, p, q) mod 9` triples:
       * When `N(ε) = -1`: exact 1-line criterion `p % 9 ∈ {2, 3, 6, 7}` (24 / 54 triples).
       * When `N(ε) = +1`: exact 24 / 54 mod-9 criterion (in particular, for `b % 3 = 2`,
         `q % 9 ∈ {3, 6}`, which immediately covers `b = 17` with `ε = 35 + 6√34`).
-/

set_option maxHeartbeats 800000

namespace B1Inf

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

/-! ### 4. Universal Infinite-Family Elimination Theorems (ALL `b ≥ 1`, `N(ε) = ±1`) -/

/-- **Universal `j = 0` Coset Elimination**: for EVERY integer `b ≥ 1`, the `j = 0`
    descended equation `3 m^2 n + 2 b n^3 = b` has NO integer solutions. -/
theorem coset_zero_impossible {b m n : Int} (hb : 1 ≤ b)
    (h : 3 * m ^ 2 * n + 2 * b * n ^ 3 = b) : False := by
  have hm2 : 0 ≤ m ^ 2 := by
    have : m ^ 2 = m * m := by simp [Int.pow_succ, Int.pow_zero]
    rw [this]; have := Int.natAbs_mul_self (a := m); omega
  have hn3 : n ^ 3 = n * (n * n) := by simp [Int.pow_succ, Int.pow_zero]; grind
  have hnn : 0 ≤ n * n := by have := Int.natAbs_mul_self (a := n); omega
  by_cases hn_pos : 1 ≤ n
  · have h1 : 0 ≤ 3 * m ^ 2 * n := Int.mul_nonneg (by omega) (by omega)
    have h2 : 1 ≤ n * n := by
      have := Int.mul_le_mul hn_pos hn_pos (by decide) (by omega); omega
    have h3 : 1 ≤ n ^ 3 := by
      rw [hn3]; have := Int.mul_le_mul hn_pos h2 (by decide) (by omega); omega
    have h4 : 2 * b ≤ 2 * b * n ^ 3 := by
      have := Int.mul_le_mul_of_nonneg_left h3 (by omega : 0 ≤ 2 * b); omega
    omega
  · have hn_le : n ≤ 0 := by omega
    have h1 : 3 * m ^ 2 * n ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hn_le
    have h2 : n ^ 3 ≤ 0 := by
      rw [hn3]; exact Int.mul_nonpos_of_nonpos_of_nonneg hn_le hnn
    have h3 : 2 * b * n ^ 3 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) h2
    omega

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

/-- **Universal Infinite-Family Criterion (`N(ε) = -1`)**:
    For ANY `(b, p, q)` modulo 9 with `3 ∤ b`, `p^2 - 2 b q^2 ≡ -1 (mod 9)`, and
    `p % 9 ∈ {2, 3, 6, 7}`, BOTH `j = 1` and `j = 2` cosets are blocked modulo 9! -/
theorem mod9KilledJ12_of_norm_neg_one :
    ∀ b9 p9 q9 : Nat, b9 < 9 → p9 < 9 → q9 < 9 →
      b9 % 3 ≠ 0 →
      (p9 * p9 + 1) % 9 = (2 * b9 * q9 * q9) % 9 →
      (p9 = 2 ∨ p9 = 3 ∨ p9 = 6 ∨ p9 = 7) →
      mod9KilledJ12 b9 p9 q9 = true := by
  have hcheck : (List.range 9).all (fun b9 =>
      (List.range 9).all (fun p9 =>
        (List.range 9).all (fun q9 =>
          if b9 % 3 != 0 && (p9 * p9 + 1) % 9 == (2 * b9 * q9 * q9) % 9 &&
             (p9 == 2 || p9 == 3 || p9 == 6 || p9 == 7) then
            mod9KilledJ12 b9 p9 q9
          else true))) = true := by decide
  intro b9 p9 q9 hb hp hq hb3 hnorm hp_set
  have h1 := all_range9_elim (all_range9_elim (all_range9_elim hcheck hb) hp) hq
  have hcond : (b9 % 3 != 0 && (p9 * p9 + 1) % 9 == (2 * b9 * q9 * q9) % 9 &&
      (p9 == 2 || p9 == 3 || p9 == 6 || p9 == 7)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨⟨hb3, hnorm⟩, by rcases hp_set with rfl | rfl | rfl | rfl <;> simp⟩
  simp [hcond] at h1
  exact h1

/-- **Universal Infinite-Family Criterion (`N(ε) = +1`, `b ≡ 2 (mod 3)`)**:
    For ANY `(b, p, q)` modulo 9 with `b ≡ 2 (mod 3)`, `p^2 - 2 b q^2 ≡ 1 (mod 9)`, and
    `q % 9 ∈ {3, 6}`, BOTH `j = 1` and `j = 2` cosets are blocked modulo 9!
    (Covers `b = 17` with `ε = 35 + 6√34`, `b = 89`, `b = 233`, `b = 281`, etc.) -/
theorem mod9KilledJ12_of_norm_pos_one_b2mod3 :
    ∀ b9 p9 q9 : Nat, b9 < 9 → p9 < 9 → q9 < 9 →
      b9 % 3 = 2 →
      (p9 * p9) % 9 = (2 * b9 * q9 * q9 + 1) % 9 →
      (q9 = 3 ∨ q9 = 6) →
      mod9KilledJ12 b9 p9 q9 = true := by
  have hcheck : (List.range 9).all (fun b9 =>
      (List.range 9).all (fun p9 =>
        (List.range 9).all (fun q9 =>
          if b9 % 3 == 2 && (p9 * p9) % 9 == (2 * b9 * q9 * q9 + 1) % 9 &&
             (q9 == 3 || q9 == 6) then
            mod9KilledJ12 b9 p9 q9
          else true))) = true := by decide
  intro b9 p9 q9 hb hp hq hb3 hnorm hq_set
  have h1 := all_range9_elim (all_range9_elim (all_range9_elim hcheck hb) hp) hq
  have hcond : (b9 % 3 == 2 && (p9 * p9) % 9 == (2 * b9 * q9 * q9 + 1) % 9 &&
      (q9 == 3 || q9 == 6)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨⟨hb3, hnorm⟩, by rcases hq_set with rfl | rfl <;> simp⟩
  simp [hcond] at h1
  exact h1

/-- **Main Parametric Infinite-Family Theorem**:
    Given ANY integer `b ≥ 1`, unit `ε = p + q √(2b)`, mod-9 certificate `mod9KilledJ12`,
    and a cube-descent witness `b * (X + √(2b)) = c * (m + n √(2b))^3` (`c ∈ {1, ε, ε^2}`),
    the endpoint equation `b^3 * t^2 = a^3 + 2` has NO integer solutions! -/
theorem b1_infinite_family_no_solution {b p q : Int} (hb : 1 ≤ b)
    (hmod9 : mod9KilledJ12 (b % 9).toNat (p % 9).toNat (q % 9).toNat = true)
    (hdescent : ∀ a t : Int, b ^ 3 * t ^ 2 = a ^ 3 + 2 →
      ∃ (c : UnitCoset) (m n : Int),
        Zs.scale b (⟨b ^ 2 * t, 1⟩ : Zs (2 * b)) = c.toZ ⟨p, q⟩ * (⟨m, n⟩ : Zs (2 * b)) ^ 3) :
    ∀ a t : Int, b ^ 3 * t ^ 2 ≠ a ^ 3 + 2 := by
  intro a t heq
  rcases hdescent a t heq with ⟨c, m, n, hscale⟩
  have hb_coord : b = (c.toZ (⟨p, q⟩ : Zs (2 * b)) * (⟨m, n⟩ : Zs (2 * b)) ^ 3).b := by
    have := congrArg Zs.b hscale
    simp only [Zs.scale] at this
    omega
  unfold mod9KilledJ12 at hmod9
  simp only [Bool.and_eq_true] at hmod9
  rcases hmod9 with ⟨hchk1, hchk2⟩
  cases c with
  | one =>
    have h0 : 3 * m ^ 2 * n + 2 * b * n ^ 3 = b := by
      simp only [UnitCoset.toZ, Zs.cube_eq, HMul.hMul, Mul.mul, Zs.mul, OfNat.ofNat, Zs.one] at hb_coord
      have h2 : m ^ 2 = m * m := by simp [Int.pow_succ, Int.pow_zero]
      have h3 : n ^ 3 = n * n * n := by simp [Int.pow_succ, Int.pow_zero]
      rw [h2, h3]; grind
    exact coset_zero_impossible hb h0
  | eps =>
    have h1 : q * (m ^ 3 + 6 * b * m * n ^ 2) + p * (3 * m ^ 2 * n + 2 * b * n ^ 3) = b := by
      simp only [UnitCoset.toZ, Zs.cube_eq, HMul.hMul, Mul.mul, Zs.mul] at hb_coord
      have hm2 : m ^ 2 = m * m := by simp [Int.pow_succ, Int.pow_zero]
      have hm3 : m ^ 3 = m * m * m := by simp [Int.pow_succ, Int.pow_zero]
      have hn2 : n ^ 2 = n * n := by simp [Int.pow_succ, Int.pow_zero]
      have hn3 : n ^ 3 = n * n * n := by simp [Int.pow_succ, Int.pow_zero]
      rw [hm2, hm3, hn2, hn3]; grind
    have hne := cosetMod9Blocked_sound (b := b) (u := p) (v := q) (m := m) (n := n) hchk1
    exact hne (congrArg (· % 9) h1)
  | eps2 =>
    let u2 : Int := p * p + 2 * b * q * q
    let v2 : Int := 2 * p * q
    have h2 : v2 * (m ^ 3 + 6 * b * m * n ^ 2) + u2 * (3 * m ^ 2 * n + 2 * b * n ^ 3) = b := by
      simp only [UnitCoset.toZ, Zs.cube_eq, HMul.hMul, Mul.mul, Zs.mul] at hb_coord
      have hm2 : m ^ 2 = m * m := by simp [Int.pow_succ, Int.pow_zero]
      have hm3 : m ^ 3 = m * m * m := by simp [Int.pow_succ, Int.pow_zero]
      have hn2 : n ^ 2 = n * n := by simp [Int.pow_succ, Int.pow_zero]
      have hn3 : n ^ 3 = n * n * n := by simp [Int.pow_succ, Int.pow_zero]
      rw [hm2, hm3, hn2, hn3]; grind
    have hu2_mod : (u2 % 9).toNat = ((p % 9).toNat * (p % 9).toNat +
        2 * (b % 9).toNat * (q % 9).toNat * (q % 9).toNat) % 9 := by
      have hb0 := Int.emod_nonneg b (by decide : (9 : Int) ≠ 0)
      have hp0 := Int.emod_nonneg p (by decide : (9 : Int) ≠ 0)
      have hq0 := Int.emod_nonneg q (by decide : (9 : Int) ≠ 0)
      have hu0 := Int.emod_nonneg u2 (by decide : (9 : Int) ≠ 0)
      have hM : M9 u2 (((p % 9).toNat : Int) * (p % 9).toNat +
          2 * ((b % 9).toNat : Int) * (q % 9).toNat * (q % 9).toNat) := by
        have hb9 : M9 b ((b % 9).toNat : Int) := by unfold M9; omega
        have hp9 : M9 p ((p % 9).toNat : Int) := by unfold M9; omega
        have hq9 : M9 q ((q % 9).toNat : Int) := by unfold M9; omega
        exact m9_add (m9_mul hp9 hp9) (m9_mul (m9_mul (m9_mul (m9_refl 2) hb9) hq9) hq9)
      unfold M9 at hM
      have hnat : ((u2 % 9).toNat : Int) = ((((p % 9).toNat * (p % 9).toNat +
          2 * (b % 9).toNat * (q % 9).toNat * (q % 9).toNat) % 9 : Nat) : Int) := by
        push_cast; omega
      exact Int.ofNat.inj hnat
    have hv2_mod : (v2 % 9).toNat = (2 * (p % 9).toNat * (q % 9).toNat) % 9 := by
      have hp0 := Int.emod_nonneg p (by decide : (9 : Int) ≠ 0)
      have hq0 := Int.emod_nonneg q (by decide : (9 : Int) ≠ 0)
      have hv0 := Int.emod_nonneg v2 (by decide : (9 : Int) ≠ 0)
      have hM : M9 v2 (2 * ((p % 9).toNat : Int) * (q % 9).toNat) := by
        have hp9 : M9 p ((p % 9).toNat : Int) := by unfold M9; omega
        have hq9 : M9 q ((q % 9).toNat : Int) := by unfold M9; omega
        exact m9_mul (m9_mul (m9_refl 2) hp9) hq9
      unfold M9 at hM
      have hnat : ((v2 % 9).toNat : Int) = (((2 * (p % 9).toNat * (q % 9).toNat) % 9 : Nat) : Int) := by
        push_cast; omega
      exact Int.ofNat.inj hnat
    rw [← hu2_mod, ← hv2_mod] at hchk2
    have hne := cosetMod9Blocked_sound (b := b) (u := u2) (v := v2) (m := m) (n := n) hchk2
    exact hne (congrArg (· % 9) h2)

/-! ### 5. Generic Pure-`Int` Cube Descent Engines (`L = 2` and `L = 3` Principal) -/

/-- Parity helper: if `b` is odd and `b^3 * t^2 = a^3 + 2`, then `a` is odd (hence `a ≠ 0`). -/
theorem a_odd_of_b1_eq {b a t : Int} (hb_odd : b % 2 = 1) (heq : b ^ 3 * t ^ 2 = a ^ 3 + 2) :
    a % 2 = 1 := by
  have hb3 : b ^ 3 = b * b * b := by simp [Int.pow_succ, Int.pow_zero]
  have ht2 : t ^ 2 = t * t := by simp [Int.pow_succ, Int.pow_zero]
  have ha3 : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
  rw [hb3, ht2, ha3] at heq
  have ha_mod : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha_mod with ha0 | ha1
  · exfalso
    have h8a : (a * a * a) % 8 = 0 := by
      have : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
      rcases this with ⟨k, rfl⟩
      have : (2 * k) * (2 * k) * (2 * k) = 8 * (k * k * k) := by grind
      rw [this]; omega
    have hmod8 : (b * b * b * (t * t)) % 8 = 2 := by omega
    have h1 : (b * b * b * (t * t)) % 8 = ((b % 8) * (b % 8) * (b % 8) * ((t % 8) * (t % 8))) % 8 := by
      have hm : ∀ x y : Int, (x * y) % 8 = ((x % 8) * (y % 8)) % 8 := fun x y => Int.mul_emod x y 8
      have h1' : (b * b) % 8 = ((b % 8) * (b % 8)) % 8 := hm b b
      have h2' : (b * b * b) % 8 = ((b % 8) * (b % 8) * (b % 8)) % 8 := by
        calc (b * b * b) % 8 = ((b * b) % 8 * (b % 8)) % 8 := hm (b * b) b
          _ = (((b % 8) * (b % 8)) % 8 * (b % 8)) % 8 := by rw [h1']
          _ = (((b % 8) * (b % 8)) % 8 * ((b % 8) % 8)) % 8 := by rw [Int.emod_emod]
          _ = ((b % 8) * (b % 8) * (b % 8)) % 8 := (hm ((b % 8) * (b % 8)) (b % 8)).symm
      have h3' : (t * t) % 8 = ((t % 8) * (t % 8)) % 8 := hm t t
      calc (b * b * b * (t * t)) % 8 = ((b * b * b) % 8 * ((t * t) % 8)) % 8 := hm (b * b * b) (t * t)
        _ = (((b % 8) * (b % 8) * (b % 8)) % 8 * (((t % 8) * (t % 8)) % 8)) % 8 := by rw [h2', h3']
        _ = ((b % 8) * (b % 8) * (b % 8) * ((t % 8) * (t % 8))) % 8 := (hm _ _).symm
    rw [h1] at hmod8
    have hrb : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
    have hrt : t % 8 = 0 ∨ t % 8 = 1 ∨ t % 8 = 2 ∨ t % 8 = 3 ∨
               t % 8 = 4 ∨ t % 8 = 5 ∨ t % 8 = 6 ∨ t % 8 = 7 := by omega
    rcases hrb with hb' | hb' | hb' | hb' <;>
    rcases hrt with ht' | ht' | ht' | ht' | ht' | ht' | ht' | ht' <;>
      simp [hb', ht'] at hmod8
  · exact ha1

/-- Generic `L = 2` cube-descent engine for `b^3 * t^2 = a^3 + 2` in `Z[sqrt(2b)]`
    (covers all primes `b ≡ 5 (mod 8)` with `h = 2`, such as `b = 5, 37, 61`). -/
theorem b1_descent_L2 {b : Int} (hb_pos : 2 ≤ b) (hb_odd : b % 2 = 1)
    (hb_sqfree : ∀ x : Int, b ∣ x * x → b ∣ x)
    (hno_norm_b : ∀ z : Zs (2 * b), Zs.norm z ≠ b ∧ Zs.norm z ≠ -b)
    (hgen : ∀ (N : Nat), 0 < N → ∀ X : Int, (N : Int) ∣ (X * X - 2 * b) →
      (∃ π : Zs (2 * b), (Zs.norm π).natAbs = N ∧ ∀ z : Zs (2 * b), InIdeal (2 * b) N X z → Zs.Dvd π z) ∨
      (∃ π : Zs (2 * b), (Zs.norm π).natAbs = 2 * N ∧
        ∀ z : Zs (2 * b), InIdeal (2 * b) N X z → Zs.Dvd π (Zs.scale 2 z)))
    (eps : Zs (2 * b))
    (hunit : ∀ u : Zs (2 * b), (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs (2 * b)), u = c.toZ eps * w ^ 3) :
    ∀ a t : Int, b ^ 3 * t ^ 2 = a ^ 3 + 2 →
      ∃ (c : UnitCoset) (m n : Int),
        Zs.scale b (⟨b ^ 2 * t, 1⟩ : Zs (2 * b)) = c.toZ eps * (⟨m, n⟩ : Zs (2 * b)) ^ 3 := by
  intro a t heq
  have ha_odd := a_odd_of_b1_eq hb_odd heq
  have ha_ne0 : a ≠ 0 := by intro h0; rw [h0] at ha_odd; exact absurd ha_odd (by decide)
  let X : Int := b ^ 2 * t
  have hXeq : X * X - 2 * b = b * (a * a * a) := by
    have hb2 : b ^ 2 = b * b := by simp [Int.pow_succ, Int.pow_zero]
    have hb3 : b ^ 3 = b * b * b := by simp [Int.pow_succ, Int.pow_zero]
    have ht2 : t ^ 2 = t * t := by simp [Int.pow_succ, Int.pow_zero]
    have ha3 : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
    rw [hb3, ht2, ha3] at heq
    dsimp only [X]; rw [hb2]; grind
  let N : Nat := a.natAbs
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (fun h => ha_ne0 (Int.natAbs_eq_zero.mp h))
  have hN_dvd_a : (N : Int) ∣ a := by
    rcases Int.natAbs_eq a with hpos | hneg
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
  have ha_sign : a = (N : Int) ∨ a = -(N : Int) := by
    rcases Int.natAbs_eq a with hpos | hneg
    · left; omega
    · right; omega
  have hN_dvd_X2 : (N : Int) ∣ (X * X - 2 * b) := by
    rcases hN_dvd_a with ⟨s, hs⟩
    refine ⟨b * s * a * a, ?_⟩
    rw [hXeq, hs]; grind
  let β : Zs (2 * b) := ⟨X, 1⟩
  have hnorm_β : Zs.norm β = b * a * a * a := by
    unfold Zs.norm β; grind
  have hβ_in : InIdeal (2 * b) N X β := ⟨0, by simp [β]⟩
  have hconj_β_b : ∀ z : Zs (2 * b), (z * Zs.conj β).b = -(z.a - X * z.b) := by
    intro z; simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj, β]; grind
  rcases hgen N hN_pos X hN_dvd_X2 with ⟨π, hnπ, hdiv⟩ | ⟨π, hnπ, hdiv⟩
  · -- Case 1: |norm π| = N ⇒ β = π^3 * β3 with |norm β3| = b, impossible by hno_norm_b!
    exfalso
    have hnπ_sign : Zs.norm π = a ∨ Zs.norm π = -a := by
      rcases Int.natAbs_eq (Zs.norm π) with hp | hn <;> rcases ha_sign with ha | ha <;> omega
    rcases hdiv β hβ_in with ⟨β1, hβ1⟩
    have hβ1_in : InIdeal (2 * b) N X β1 := by
      have hmul : Zs.norm π * (β1 * Zs.conj β).b = (b * a * a * a) * (Zs.conj π).b := by
        have h1 : Zs.conj π * (β * Zs.conj β) = Zs.conj π * ((π * β1) * Zs.conj β) := by rw [← hβ1]
        rw [Zs.mul_conj, Zs.scale_mul_right, Zs.mul_one, hnorm_β] at h1
        have h2 : Zs.conj π * ((π * β1) * Zs.conj β) = Zs.scale (Zs.norm π) (β1 * Zs.conj β) := by
          calc Zs.conj π * ((π * β1) * Zs.conj β) = (Zs.conj π * π) * (β1 * Zs.conj β) := by z_ring
            _ = Zs.scale (Zs.norm π) 1 * (β1 * Zs.conj β) := by rw [Zs.conj_mul_self]
            _ = Zs.scale (Zs.norm π) (β1 * Zs.conj β) := by rw [Zs.scale_mul_left, Zs.one_mul]
        rw [h2] at h1; exact (congrArg Zs.b h1).symm
      rw [hconj_β_b] at hmul
      rcases hN_dvd_a with ⟨s, hs⟩
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at hmul
        have hEq : -(β1.a - X * β1.b) = b * a * a * (Zs.conj π).b :=
          Int.eq_of_mul_eq_mul_left ha_ne0 (by grind)
        exact ⟨-b * s * a * (Zs.conj π).b, by rw [hs] at hEq; grind⟩
      · rw [hneg] at hmul
        have hEq : -(β1.a - X * β1.b) = -(b * a * a * (Zs.conj π).b) :=
          Int.eq_of_mul_eq_mul_left ha_ne0 (by grind)
        exact ⟨b * s * a * (Zs.conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β1 hβ1_in with ⟨β2, hβ2⟩
    have hβ2_in : InIdeal (2 * b) N X β2 := by
      have hmul : (Zs.norm π * Zs.norm π) * (β2 * Zs.conj β).b =
          (b * a * a * a) * (Zs.conj π * Zs.conj π).b := by
        have h1 : (Zs.conj π * Zs.conj π) * (β * Zs.conj β) =
            (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β) := by rw [← hβ2, ← hβ1]
        rw [Zs.mul_conj, Zs.scale_mul_right, Zs.mul_one, hnorm_β] at h1
        have h2 : (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β) =
            Zs.scale (Zs.norm π * Zs.norm π) (β2 * Zs.conj β) := by
          calc (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β)
              = (Zs.conj π * π) * ((Zs.conj π * π) * (β2 * Zs.conj β)) := by z_ring
            _ = Zs.scale (Zs.norm π) 1 * (Zs.scale (Zs.norm π) 1 * (β2 * Zs.conj β)) := by
                  rw [Zs.conj_mul_self]
            _ = Zs.scale (Zs.norm π * Zs.norm π) (β2 * Zs.conj β) := by
                  rw [Zs.scale_mul_left, Zs.one_mul, Zs.scale_mul_left, Zs.one_mul, Zs.scale_scale]
        rw [h2] at h1; exact (congrArg Zs.b h1).symm
      rw [hconj_β_b] at hmul
      have hsq : Zs.norm π * Zs.norm π = a * a := by rcases hnπ_sign with h | h <;> rw [h] <;> grind
      rw [hsq] at hmul
      have hEq : -(β2.a - X * β2.b) = b * a * (Zs.conj π * Zs.conj π).b :=
        Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero ha_ne0 ha_ne0) (by grind)
      rcases hN_dvd_a with ⟨s, hs⟩
      exact ⟨-b * s * (Zs.conj π * Zs.conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β2 hβ2_in with ⟨β3, hβ3⟩
    have hβ_eq : β = π * (π * (π * β3)) := by rw [hβ1, hβ2, hβ3]
    have hnorm3 : Zs.norm β3 = b ∨ Zs.norm β3 = -b := by
      have h1 := congrArg Zs.norm hβ_eq
      rw [hnorm_β, Zs.norm_mul, Zs.norm_mul, Zs.norm_mul] at h1
      have ha3_ne0 : a * a * a ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero ha_ne0 ha_ne0) ha_ne0
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at h1; left; exact (Int.eq_of_mul_eq_mul_left ha3_ne0 (by grind)).symm
      · rw [hneg] at h1; right; exact (Int.eq_of_mul_eq_mul_left ha3_ne0 (by grind)).symm
    rcases hnorm3 with h1 | h2
    · exact (hno_norm_b β3).1 h1
    · exact (hno_norm_b β3).2 h2
  · -- Case 2: |norm π| = 2 N ⇒ 8 β = π^3 * β3 with |norm β3| = 8 b ⇒ b * β = u * γ^3!
    have hnπ_sign : Zs.norm π = 2 * a ∨ Zs.norm π = -(2 * a) := by
      rcases Int.natAbs_eq (Zs.norm π) with hp | hn <;> rcases ha_sign with ha | ha <;> omega
    rcases hdiv β hβ_in with ⟨β1, hβ1⟩
    have hβ1_in : InIdeal (2 * b) N X β1 := by
      have hmul : Zs.norm π * (β1 * Zs.conj β).b = 2 * (b * a * a * a) * (Zs.conj π).b := by
        have h1 : Zs.conj π * (Zs.scale 2 β * Zs.conj β) = Zs.conj π * ((π * β1) * Zs.conj β) := by
          rw [← hβ1]
        rw [Zs.scale_mul_left, Zs.mul_conj, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one, hnorm_β] at h1
        have h2 : Zs.conj π * ((π * β1) * Zs.conj β) = Zs.scale (Zs.norm π) (β1 * Zs.conj β) := by
          calc Zs.conj π * ((π * β1) * Zs.conj β) = (Zs.conj π * π) * (β1 * Zs.conj β) := by z_ring
            _ = Zs.scale (Zs.norm π) 1 * (β1 * Zs.conj β) := by rw [Zs.conj_mul_self]
            _ = Zs.scale (Zs.norm π) (β1 * Zs.conj β) := by rw [Zs.scale_mul_left, Zs.one_mul]
        rw [h2] at h1; exact (congrArg Zs.b h1).symm
      rw [hconj_β_b] at hmul
      have h2a_ne0 : 2 * a ≠ 0 := by omega
      rcases hN_dvd_a with ⟨s, hs⟩
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at hmul
        have hEq : -(β1.a - X * β1.b) = b * a * a * (Zs.conj π).b :=
          Int.eq_of_mul_eq_mul_left h2a_ne0 (by grind)
        exact ⟨-b * s * a * (Zs.conj π).b, by rw [hs] at hEq; grind⟩
      · rw [hneg] at hmul
        have hEq : -(β1.a - X * β1.b) = -(b * a * a * (Zs.conj π).b) :=
          Int.eq_of_mul_eq_mul_left h2a_ne0 (by grind)
        exact ⟨b * s * a * (Zs.conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β1 hβ1_in with ⟨β2, hβ2⟩
    have hβ2_in : InIdeal (2 * b) N X β2 := by
      have hmul : (Zs.norm π * Zs.norm π) * (β2 * Zs.conj β).b =
          4 * (b * a * a * a) * (Zs.conj π * Zs.conj π).b := by
        have h4β : Zs.scale 4 β = π * (π * β2) := by
          calc Zs.scale 4 β = Zs.scale 2 (Zs.scale 2 β) := by rw [Zs.scale_scale]; rfl
            _ = Zs.scale 2 (π * β1) := by rw [hβ1]
            _ = π * Zs.scale 2 β1 := by rw [Zs.scale_mul_right]
            _ = π * (π * β2) := by rw [hβ2]
        have h1 : (Zs.conj π * Zs.conj π) * (Zs.scale 4 β * Zs.conj β) =
            (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β) := by rw [← h4β]
        rw [Zs.scale_mul_left, Zs.mul_conj, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one, hnorm_β] at h1
        have h2 : (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β) =
            Zs.scale (Zs.norm π * Zs.norm π) (β2 * Zs.conj β) := by
          calc (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β)
              = (Zs.conj π * π) * ((Zs.conj π * π) * (β2 * Zs.conj β)) := by z_ring
            _ = Zs.scale (Zs.norm π) 1 * (Zs.scale (Zs.norm π) 1 * (β2 * Zs.conj β)) := by
                  rw [Zs.conj_mul_self]
            _ = Zs.scale (Zs.norm π * Zs.norm π) (β2 * Zs.conj β) := by
                  rw [Zs.scale_mul_left, Zs.one_mul, Zs.scale_mul_left, Zs.one_mul, Zs.scale_scale]
        rw [h2] at h1; exact (congrArg Zs.b h1).symm
      rw [hconj_β_b] at hmul
      have hsq : Zs.norm π * Zs.norm π = 4 * a * a := by rcases hnπ_sign with h | h <;> rw [h] <;> grind
      rw [hsq] at hmul
      have h4a2_ne0 : 4 * a * a ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero (by decide) ha_ne0) ha_ne0
      have hEq : -(β2.a - X * β2.b) = b * a * (Zs.conj π * Zs.conj π).b :=
        Int.eq_of_mul_eq_mul_left h4a2_ne0 (by grind)
      rcases hN_dvd_a with ⟨s, hs⟩
      exact ⟨-b * s * (Zs.conj π * Zs.conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β2 hβ2_in with ⟨β3, hβ3⟩
    have h8β : Zs.scale 8 β = π ^ 3 * β3 := by
      calc Zs.scale 8 β = Zs.scale 2 (Zs.scale 2 (Zs.scale 2 β)) := by rw [Zs.scale_scale, Zs.scale_scale]; rfl
        _ = Zs.scale 2 (Zs.scale 2 (π * β1)) := by rw [hβ1]
        _ = Zs.scale 2 (π * Zs.scale 2 β1) := by rw [Zs.scale_mul_right]
        _ = Zs.scale 2 (π * (π * β2)) := by rw [hβ2]
        _ = π * (π * Zs.scale 2 β2) := by rw [Zs.scale_mul_right, Zs.scale_mul_right]
        _ = π * (π * (π * β3)) := by rw [hβ3]
        _ = π ^ 3 * β3 := by rw [Zs.cube_eq]; z_ring
    have hnorm3 : Zs.norm β3 = 8 * b ∨ Zs.norm β3 = -(8 * b) := by
      have h1 := congrArg Zs.norm h8β
      rw [Zs.norm_scale, hnorm_β, Zs.norm_mul, Zs.norm_cube] at h1
      have h8a3_ne0 : 8 * (a * a * a) ≠ 0 := by
        have := Int.mul_ne_zero (Int.mul_ne_zero ha_ne0 ha_ne0) ha_ne0; omega
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at h1; left; exact (Int.eq_of_mul_eq_mul_left h8a3_ne0 (by grind)).symm
      · rw [hneg] at h1; right; exact (Int.eq_of_mul_eq_mul_left h8a3_ne0 (by grind)).symm
    -- From |norm β3| = 8 b (b odd), 2 ∣ β3.a and 2 ∣ β3.b, so β3 = scale 2 β4 with |norm β4| = 2 b
    have hβ3_even : ∃ β4 : Zs (2 * b), β3 = Zs.scale 2 β4 ∧
        (Zs.norm β4 = 2 * b ∨ Zs.norm β4 = -(2 * b)) := by
      have h2a : β3.a % 2 = 0 := by
        unfold Zs.norm at hnorm3
        have h2d : (2 : Int) ∣ β3.a * β3.a := by
          rcases hnorm3 with h | h
          · exact ⟨b * (β3.b * β3.b) + 4 * b, by grind⟩
          · exact ⟨b * (β3.b * β3.b) - 4 * b, by grind⟩
        rcases h2d with ⟨m, hm⟩
        have hmod : (β3.a * β3.a) % 2 = 0 := by omega
        have hr : β3.a % 2 = 0 ∨ β3.a % 2 = 1 := by omega
        rcases hr with h0 | h1
        · exact h0
        · exfalso; rw [Int.mul_emod, h1] at hmod; exact absurd hmod (by decide)
      let xa := β3.a / 2
      have hxa : β3.a = 2 * xa := by omega
      have h2b : β3.b % 2 = 0 := by
        unfold Zs.norm at hnorm3; rw [hxa] at hnorm3
        have h2d : (2 : Int) ∣ b * (β3.b * β3.b) := by
          rcases hnorm3 with h | h
          · exact ⟨xa * xa - 2 * b, by grind⟩
          · exact ⟨xa * xa + 2 * b, by grind⟩
        rcases h2d with ⟨m, hm⟩
        have hmod : (b * (β3.b * β3.b)) % 2 = 0 := by omega
        have hr : β3.b % 2 = 0 ∨ β3.b % 2 = 1 := by omega
        rcases hr with h0 | h1
        · exact h0
        · exfalso
          have hbb : (β3.b * β3.b) % 2 = 1 := by rw [Int.mul_emod, h1]; decide
          rw [Int.mul_emod, hb_odd, hbb] at hmod
          exact absurd hmod (by decide)
      let yb := β3.b / 2
      have hyb : β3.b = 2 * yb := by omega
      refine ⟨⟨xa, yb⟩, by ext <;> simp only [Zs.scale, hxa, hyb], ?_⟩
      unfold Zs.norm at hnorm3 ⊢; rw [hxa, hyb] at hnorm3
      rcases hnorm3 with h | h
      · left; dsimp only; grind
      · right; dsimp only; grind
    rcases hβ3_even with ⟨β4, hβ3_eq, hnorm4⟩
    -- From |norm β4| = 2 b (b odd, sqfree), 2 b ∣ β4.a ⇒ β4 = ⟨0, 1⟩ * u with |norm u| = 1
    let sqrt2b : Zs (2 * b) := ⟨0, 1⟩
    have hβ4_unit : ∃ u : Zs (2 * b), β4 = sqrt2b * u ∧ (Zs.norm u = 1 ∨ Zs.norm u = -1) := by
      have h2_a : (2 : Int) ∣ β4.a := by
        unfold Zs.norm at hnorm4
        have h2d : (2 : Int) ∣ β4.a * β4.a := by
          rcases hnorm4 with h | h
          · exact ⟨b * (β4.b * β4.b) + b, by grind⟩
          · exact ⟨b * (β4.b * β4.b) - b, by grind⟩
        rcases h2d with ⟨m, hm⟩
        have hmod : (β4.a * β4.a) % 2 = 0 := by omega
        have hr : β4.a % 2 = 0 ∨ β4.a % 2 = 1 := by omega
        rcases hr with h0 | h1
        · exact Int.dvd_of_emod_eq_zero h0
        · exfalso; rw [Int.mul_emod, h1] at hmod; exact absurd hmod (by decide)
      have hb_a : b ∣ β4.a := by
        apply hb_sqfree
        unfold Zs.norm at hnorm4
        rcases hnorm4 with h | h
        · exact ⟨2 * (β4.b * β4.b) + 2, by grind⟩
        · exact ⟨2 * (β4.b * β4.b) - 2, by grind⟩
      rcases h2_a with ⟨k2, hk2⟩
      rcases hb_a with ⟨kb, hkb⟩
      have hkb_even : kb % 2 = 0 := by
        have hmod : (b * kb) % 2 = 0 := by
          have : b * kb = 2 * k2 := by omega
          omega
        rw [Int.mul_emod, hb_odd] at hmod; omega
      let k := kb / 2
      have hkb2 : kb = 2 * k := by omega
      have h2bk : β4.a = 2 * b * k := by rw [hkb, hkb2]; grind
      refine ⟨⟨β4.b, k⟩, ?_, ?_⟩
      · ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, sqrt2b] <;> grind
      · unfold Zs.norm at hnorm4 ⊢; rw [h2bk] at hnorm4
        have hb_ne0 : 2 * b ≠ 0 := by omega
        rcases hnorm4 with h | h
        · right; exact Int.eq_of_mul_eq_mul_left hb_ne0 (by grind)
        · left; exact Int.eq_of_mul_eq_mul_left hb_ne0 (by grind)
    rcases hβ4_unit with ⟨u, hβ4_eq, hnorm_u⟩
    have h4β : Zs.scale 4 β = π ^ 3 * (sqrt2b * u) := by
      apply Zs.scale_cancel (by decide : (2 : Int) ≠ 0)
      calc Zs.scale 2 (Zs.scale 4 β) = Zs.scale 8 β := by rw [Zs.scale_scale]; rfl
        _ = π ^ 3 * Zs.scale 2 β4 := by rw [h8β, hβ3_eq, Zs.scale_mul_right]
        _ = Zs.scale 2 (π ^ 3 * (sqrt2b * u)) := by rw [hβ4_eq, Zs.scale_mul_right]
    -- 2 ∣ π.a since 2 ∣ norm π, so π * sqrt2b = scale 2 γ
    have h2_πa : π.a % 2 = 0 := by
      have h2n : (2 : Int) ∣ Zs.norm π := by
        rcases hnπ_sign with h | h
        · exact ⟨a, h⟩
        · exact ⟨-a, by omega⟩
      rcases h2n with ⟨m, hm⟩
      unfold Zs.norm at hm
      have h2d : (2 : Int) ∣ π.a * π.a := ⟨b * (π.b * π.b) + m, by grind⟩
      rcases h2d with ⟨m', hm'⟩
      have hmod : (π.a * π.a) % 2 = 0 := by omega
      have hr : π.a % 2 = 0 ∨ π.a % 2 = 1 := by omega
      rcases hr with h0 | h1
      · exact h0
      · exfalso; rw [Int.mul_emod, h1] at hmod; exact absurd hmod (by decide)
    let γ : Zs (2 * b) := ⟨b * π.b, π.a / 2⟩
    have hγ : π * sqrt2b = Zs.scale 2 γ := by
      have hπa2 : π.a = 2 * (π.a / 2) := by omega
      ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.scale, sqrt2b, γ] <;> grind
    have hbβ : Zs.scale b β = u * γ ^ 3 := by
      apply Zs.scale_cancel (by decide : (8 : Int) ≠ 0)
      have hs_cube : sqrt2b ^ 3 = Zs.scale (2 * b) sqrt2b := by
        rw [Zs.cube_eq]; ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.scale, sqrt2b] <;> grind
      calc Zs.scale 8 (Zs.scale b β) = Zs.scale (2 * b) (Zs.scale 4 β) := by
            rw [Zs.scale_scale, Zs.scale_scale]; congr 1; grind
        _ = Zs.scale (2 * b) (π ^ 3 * (sqrt2b * u)) := by rw [h4β]
        _ = π ^ 3 * (Zs.scale (2 * b) sqrt2b * u) := by
              rw [← Zs.scale_mul_right, ← Zs.scale_mul_left]
        _ = π ^ 3 * (sqrt2b ^ 3 * u) := by rw [← hs_cube]
        _ = (π * sqrt2b) ^ 3 * u := by rw [Zs.mul_cube]; z_ring
        _ = (Zs.scale 2 γ) ^ 3 * u := by rw [hγ]
        _ = Zs.scale 8 (u * γ ^ 3) := by rw [Zs.scale_cube, Zs.scale_mul_left, Zs.mul_comm]; rfl
    rcases hunit u hnorm_u with ⟨c, w, hu_eq⟩
    refine ⟨c, (w * γ).a, (w * γ).b, ?_⟩
    rw [hbβ, hu_eq, Zs.mul_assoc, ← Zs.mul_cube]

/-- Generic `L = 3` principal-`P_b` cube-descent engine for `b^3 * t^2 = a^3 + 2` in `Z[sqrt(2b)]`
    (covers `b = 17`, `D = 34`, `π_17 = 17 + 3√34`, `ε = 35 + 6√34`, `L = 3`). -/
theorem b1_descent_L3_principal {b : Int} (hb_pos : 2 ≤ b) (hb_odd : b % 2 = 1)
    (hb_sqfree : ∀ x : Int, b ∣ x * x → b ∣ x)
    (piB eps : Zs (2 * b))
    (hpiB_a : b ∣ piB.a)
    (hpiB_norm : Zs.norm piB = -b)
    (hpiB_sq : piB * piB = Zs.scale b eps)
    (hno_norm_27b : ∀ z : Zs (2 * b), Zs.norm z ≠ 27 * b ∧ Zs.norm z ≠ -(27 * b))
    (hgen : ∀ (N : Nat), 0 < N → ∀ X : Int, (N : Int) ∣ (X * X - 2 * b) →
      (∃ π : Zs (2 * b), (Zs.norm π).natAbs = N ∧ ∀ z : Zs (2 * b), InIdeal (2 * b) N X z → Zs.Dvd π z) ∨
      (∃ π : Zs (2 * b), (Zs.norm π).natAbs = 3 * N ∧
        ∀ z : Zs (2 * b), InIdeal (2 * b) N X z → Zs.Dvd π (Zs.scale 3 z)))
    (hunit : ∀ u : Zs (2 * b), (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs (2 * b)), u = c.toZ eps * w ^ 3) :
    ∀ a t : Int, b ^ 3 * t ^ 2 = a ^ 3 + 2 →
      ∃ (c : UnitCoset) (m n : Int),
        Zs.scale b (⟨b ^ 2 * t, 1⟩ : Zs (2 * b)) = c.toZ eps * (⟨m, n⟩ : Zs (2 * b)) ^ 3 := by
  intro a t heq
  have ha_odd := a_odd_of_b1_eq hb_odd heq
  have ha_ne0 : a ≠ 0 := by intro h0; rw [h0] at ha_odd; exact absurd ha_odd (by decide)
  let X : Int := b ^ 2 * t
  have hXeq : X * X - 2 * b = b * (a * a * a) := by
    have hb2 : b ^ 2 = b * b := by simp [Int.pow_succ, Int.pow_zero]
    have hb3 : b ^ 3 = b * b * b := by simp [Int.pow_succ, Int.pow_zero]
    have ht2 : t ^ 2 = t * t := by simp [Int.pow_succ, Int.pow_zero]
    have ha3 : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
    rw [hb3, ht2, ha3] at heq; dsimp only [X]; rw [hb2]; grind
  let N : Nat := a.natAbs
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (fun h => ha_ne0 (Int.natAbs_eq_zero.mp h))
  have hN_dvd_a : (N : Int) ∣ a := by
    rcases Int.natAbs_eq a with hpos | hneg
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
  have ha_sign : a = (N : Int) ∨ a = -(N : Int) := by
    rcases Int.natAbs_eq a with hpos | hneg
    · left; omega
    · right; omega
  have hN_dvd_X2 : (N : Int) ∣ (X * X - 2 * b) := by
    rcases hN_dvd_a with ⟨s, hs⟩
    refine ⟨b * s * a * a, ?_⟩; rw [hXeq, hs]; grind
  let β : Zs (2 * b) := ⟨X, 1⟩
  have hnorm_β : Zs.norm β = b * a * a * a := by unfold Zs.norm β; grind
  have hβ_in : InIdeal (2 * b) N X β := ⟨0, by simp [β]⟩
  have hconj_β_b : ∀ z : Zs (2 * b), (z * Zs.conj β).b = -(z.a - X * z.b) := by
    intro z; simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj, β]; grind
  rcases hgen N hN_pos X hN_dvd_X2 with ⟨π, hnπ, hdiv⟩ | ⟨π, hnπ, hdiv⟩
  · -- Case 1: |norm π| = N ⇒ β = π^3 * β3 with |norm β3| = b ⇒ scale b β = (eps * u) * γ^3!
    have hnπ_sign : Zs.norm π = a ∨ Zs.norm π = -a := by
      rcases Int.natAbs_eq (Zs.norm π) with hp | hn <;> rcases ha_sign with ha | ha <;> omega
    rcases hdiv β hβ_in with ⟨β1, hβ1⟩
    have hβ1_in : InIdeal (2 * b) N X β1 := by
      have hmul : Zs.norm π * (β1 * Zs.conj β).b = (b * a * a * a) * (Zs.conj π).b := by
        have h1 : Zs.conj π * (β * Zs.conj β) = Zs.conj π * ((π * β1) * Zs.conj β) := by rw [← hβ1]
        rw [Zs.mul_conj, Zs.scale_mul_right, Zs.mul_one, hnorm_β] at h1
        have h2 : Zs.conj π * ((π * β1) * Zs.conj β) = Zs.scale (Zs.norm π) (β1 * Zs.conj β) := by
          calc Zs.conj π * ((π * β1) * Zs.conj β) = (Zs.conj π * π) * (β1 * Zs.conj β) := by z_ring
            _ = Zs.scale (Zs.norm π) 1 * (β1 * Zs.conj β) := by rw [Zs.conj_mul_self]
            _ = Zs.scale (Zs.norm π) (β1 * Zs.conj β) := by rw [Zs.scale_mul_left, Zs.one_mul]
        rw [h2] at h1; exact (congrArg Zs.b h1).symm
      rw [hconj_β_b] at hmul
      rcases hN_dvd_a with ⟨s, hs⟩
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at hmul
        have hEq : -(β1.a - X * β1.b) = b * a * a * (Zs.conj π).b :=
          Int.eq_of_mul_eq_mul_left ha_ne0 (by grind)
        exact ⟨-b * s * a * (Zs.conj π).b, by rw [hs] at hEq; grind⟩
      · rw [hneg] at hmul
        have hEq : -(β1.a - X * β1.b) = -(b * a * a * (Zs.conj π).b) :=
          Int.eq_of_mul_eq_mul_left ha_ne0 (by grind)
        exact ⟨b * s * a * (Zs.conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β1 hβ1_in with ⟨β2, hβ2⟩
    have hβ2_in : InIdeal (2 * b) N X β2 := by
      have hmul : (Zs.norm π * Zs.norm π) * (β2 * Zs.conj β).b =
          (b * a * a * a) * (Zs.conj π * Zs.conj π).b := by
        have h1 : (Zs.conj π * Zs.conj π) * (β * Zs.conj β) =
            (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β) := by rw [← hβ2, ← hβ1]
        rw [Zs.mul_conj, Zs.scale_mul_right, Zs.mul_one, hnorm_β] at h1
        have h2 : (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β) =
            Zs.scale (Zs.norm π * Zs.norm π) (β2 * Zs.conj β) := by
          calc (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β)
              = (Zs.conj π * π) * ((Zs.conj π * π) * (β2 * Zs.conj β)) := by z_ring
            _ = Zs.scale (Zs.norm π) 1 * (Zs.scale (Zs.norm π) 1 * (β2 * Zs.conj β)) := by
                  rw [Zs.conj_mul_self]
            _ = Zs.scale (Zs.norm π * Zs.norm π) (β2 * Zs.conj β) := by
                  rw [Zs.scale_mul_left, Zs.one_mul, Zs.scale_mul_left, Zs.one_mul, Zs.scale_scale]
        rw [h2] at h1; exact (congrArg Zs.b h1).symm
      rw [hconj_β_b] at hmul
      have hsq : Zs.norm π * Zs.norm π = a * a := by rcases hnπ_sign with h | h <;> rw [h] <;> grind
      rw [hsq] at hmul
      have hEq : -(β2.a - X * β2.b) = b * a * (Zs.conj π * Zs.conj π).b :=
        Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero ha_ne0 ha_ne0) (by grind)
      rcases hN_dvd_a with ⟨s, hs⟩
      exact ⟨-b * s * (Zs.conj π * Zs.conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β2 hβ2_in with ⟨β3, hβ3⟩
    have hβ_eq : β = π ^ 3 * β3 := by rw [hβ1, hβ2, hβ3, Zs.cube_eq]; z_ring
    have hnorm3 : Zs.norm β3 = b ∨ Zs.norm β3 = -b := by
      have h1 := congrArg Zs.norm hβ_eq
      rw [hnorm_β, Zs.norm_mul, Zs.norm_cube] at h1
      have ha3_ne0 : a * a * a ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero ha_ne0 ha_ne0) ha_ne0
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at h1; left; exact (Int.eq_of_mul_eq_mul_left ha3_ne0 (by grind)).symm
      · rw [hneg] at h1; right; exact (Int.eq_of_mul_eq_mul_left ha3_ne0 (by grind)).symm
    -- From |norm β3| = b, b ∣ β3.a; since b ∣ piB.a, β3 * Zs.conj piB = scale b u with |norm u| = 1
    have hb_β3a : b ∣ β3.a := by
      apply hb_sqfree
      unfold Zs.norm at hnorm3
      rcases hnorm3 with h | h
      · exact ⟨2 * (β3.b * β3.b) + 1, by grind⟩
      · exact ⟨2 * (β3.b * β3.b) - 1, by grind⟩
    rcases hb_β3a with ⟨k3, hk3⟩
    rcases hpiB_a with ⟨kp, hkp⟩
    let u : Zs (2 * b) := ⟨b * k3 * kp - 2 * β3.b * piB.b, β3.b * kp - k3 * piB.b⟩
    have hβ3_prod : β3 * Zs.conj piB = Zs.scale b u := by
      ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj, Zs.scale, u] <;> rw [hk3, hkp] <;> grind
    have hnorm_u : Zs.norm u = 1 ∨ Zs.norm u = -1 := by
      have h1 := congrArg Zs.norm hβ3_prod
      rw [Zs.norm_mul, Zs.norm_conj, hpiB_norm, Zs.norm_scale] at h1
      have hb2_ne0 : b * b ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
      rcases hnorm3 with h | h
      · rw [h] at h1; right; exact (Int.eq_of_mul_eq_mul_left hb2_ne0 (by grind)).symm
      · rw [h] at h1; left; exact (Int.eq_of_mul_eq_mul_left hb2_ne0 (by grind)).symm
    -- β3 * conj(piB) = b * u ⇒ -b * β3 = b * (piB * u) ⇒ β3 = -piB * u
    have hβ3_eq : β3 = -(piB * u) := by
      apply Zs.scale_cancel (by omega : b ≠ 0)
      calc Zs.scale b β3 = -(Zs.scale (-b) β3) := by z_ring
        _ = -(β3 * Zs.scale (Zs.norm piB) 1) := by
              rw [hpiB_norm, Zs.scale_mul_right, Zs.mul_one]
        _ = -((β3 * Zs.conj piB) * piB) := by rw [← Zs.conj_mul_self, Zs.mul_assoc]
        _ = -(Zs.scale b u * piB) := by rw [hβ3_prod]
        _ = Zs.scale b (-(piB * u)) := by z_ring
    -- Now multiply by b: b * β3 = -b * piB * u = ... wait: piB^2 = b * eps!
    -- So eps * (b * β3) = -(piB * piB) * piB * u = -piB^3 * u!
    -- Even better: piB^2 = b * eps ⇒ conj(piB)^2 = b * conj(eps) ⇒ b * piB = piB^3 * epsInv!
    have heps_norm : Zs.norm eps = 1 := by
      have h1 := congrArg Zs.norm hpiB_sq
      rw [Zs.norm_mul, hpiB_norm, Zs.norm_scale] at h1
      have hb2_ne0 : b * b ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
      exact (Int.eq_of_mul_eq_mul_left hb2_ne0 (by grind)).symm
    have hpiB_cube : Zs.scale b piB = piB ^ 3 * Zs.conj eps := by
      have h1 : eps * Zs.conj eps = 1 := by rw [Zs.mul_conj, heps_norm]; z_ring
      calc Zs.scale b piB = Zs.scale b (piB * (eps * Zs.conj eps)) := by rw [h1, Zs.mul_one]
        _ = (Zs.scale b eps * piB) * Zs.conj eps := by z_ring
        _ = ((piB * piB) * piB) * Zs.conj eps := by rw [← hpiB_sq]
        _ = piB ^ 3 * Zs.conj eps := by rw [Zs.cube_eq]
    have hbβ : Zs.scale b β = (-(Zs.conj eps * u)) * (π * piB) ^ 3 := by
      calc Zs.scale b β = Zs.scale b (π ^ 3 * (-(piB * u))) := by rw [hβ_eq, hβ3_eq]
        _ = π ^ 3 * (-(Zs.scale b piB * u)) := by z_ring
        _ = π ^ 3 * (-((piB ^ 3 * Zs.conj eps) * u)) := by rw [hpiB_cube]
        _ = (-(Zs.conj eps * u)) * (π ^ 3 * piB ^ 3) := by z_ring
        _ = (-(Zs.conj eps * u)) * (π * piB) ^ 3 := by rw [Zs.mul_cube]
    have hnorm_u' : Zs.norm (-(Zs.conj eps * u)) = 1 ∨ Zs.norm (-(Zs.conj eps * u)) = -1 := by
      rw [Zs.norm_neg, Zs.norm_mul, Zs.norm_conj, heps_norm]
      rcases hnorm_u with h | h <;> simp [h]
    rcases hunit (-(Zs.conj eps * u)) hnorm_u' with ⟨c, w, hu_eq⟩
    refine ⟨c, (w * (π * piB)).a, (w * (π * piB)).b, ?_⟩
    rw [hbβ, hu_eq, Zs.mul_assoc, ← Zs.mul_cube]
  · -- Case 2: |norm π| = 3 N ⇒ 27 β = π^3 * β3 with |norm β3| = 27 b, impossible by hno_norm_27b!
    exfalso
    have hnπ_sign : Zs.norm π = 3 * a ∨ Zs.norm π = -(3 * a) := by
      rcases Int.natAbs_eq (Zs.norm π) with hp | hn <;> rcases ha_sign with ha | ha <;> omega
    rcases hdiv β hβ_in with ⟨β1, hβ1⟩
    have hβ1_in : InIdeal (2 * b) N X β1 := by
      have hmul : Zs.norm π * (β1 * Zs.conj β).b = 3 * (b * a * a * a) * (Zs.conj π).b := by
        have h1 : Zs.conj π * (Zs.scale 3 β * Zs.conj β) = Zs.conj π * ((π * β1) * Zs.conj β) := by
          rw [← hβ1]
        rw [Zs.scale_mul_left, Zs.mul_conj, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one, hnorm_β] at h1
        have h2 : Zs.conj π * ((π * β1) * Zs.conj β) = Zs.scale (Zs.norm π) (β1 * Zs.conj β) := by
          calc Zs.conj π * ((π * β1) * Zs.conj β) = (Zs.conj π * π) * (β1 * Zs.conj β) := by z_ring
            _ = Zs.scale (Zs.norm π) 1 * (β1 * Zs.conj β) := by rw [Zs.conj_mul_self]
            _ = Zs.scale (Zs.norm π) (β1 * Zs.conj β) := by rw [Zs.scale_mul_left, Zs.one_mul]
        rw [h2] at h1; exact (congrArg Zs.b h1).symm
      rw [hconj_β_b] at hmul
      have h3a_ne0 : 3 * a ≠ 0 := by omega
      rcases hN_dvd_a with ⟨s, hs⟩
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at hmul
        have hEq : -(β1.a - X * β1.b) = b * a * a * (Zs.conj π).b :=
          Int.eq_of_mul_eq_mul_left h3a_ne0 (by grind)
        exact ⟨-b * s * a * (Zs.conj π).b, by rw [hs] at hEq; grind⟩
      · rw [hneg] at hmul
        have hEq : -(β1.a - X * β1.b) = -(b * a * a * (Zs.conj π).b) :=
          Int.eq_of_mul_eq_mul_left h3a_ne0 (by grind)
        exact ⟨b * s * a * (Zs.conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β1 hβ1_in with ⟨β2, hβ2⟩
    have hβ2_in : InIdeal (2 * b) N X β2 := by
      have hmul : (Zs.norm π * Zs.norm π) * (β2 * Zs.conj β).b =
          9 * (b * a * a * a) * (Zs.conj π * Zs.conj π).b := by
        have h9β : Zs.scale 9 β = π * (π * β2) := by
          calc Zs.scale 9 β = Zs.scale 3 (Zs.scale 3 β) := by rw [Zs.scale_scale]; rfl
            _ = Zs.scale 3 (π * β1) := by rw [hβ1]
            _ = π * Zs.scale 3 β1 := by rw [Zs.scale_mul_right]
            _ = π * (π * β2) := by rw [hβ2]
        have h1 : (Zs.conj π * Zs.conj π) * (Zs.scale 9 β * Zs.conj β) =
            (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β) := by rw [← h9β]
        rw [Zs.scale_mul_left, Zs.mul_conj, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one, hnorm_β] at h1
        have h2 : (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β) =
            Zs.scale (Zs.norm π * Zs.norm π) (β2 * Zs.conj β) := by
          calc (Zs.conj π * Zs.conj π) * ((π * (π * β2)) * Zs.conj β)
              = (Zs.conj π * π) * ((Zs.conj π * π) * (β2 * Zs.conj β)) := by z_ring
            _ = Zs.scale (Zs.norm π) 1 * (Zs.scale (Zs.norm π) 1 * (β2 * Zs.conj β)) := by
                  rw [Zs.conj_mul_self]
            _ = Zs.scale (Zs.norm π * Zs.norm π) (β2 * Zs.conj β) := by
                  rw [Zs.scale_mul_left, Zs.one_mul, Zs.scale_mul_left, Zs.one_mul, Zs.scale_scale]
        rw [h2] at h1; exact (congrArg Zs.b h1).symm
      rw [hconj_β_b] at hmul
      have hsq : Zs.norm π * Zs.norm π = 9 * a * a := by rcases hnπ_sign with h | h <;> rw [h] <;> grind
      rw [hsq] at hmul
      have h9a2_ne0 : 9 * a * a ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero (by decide) ha_ne0) ha_ne0
      have hEq : -(β2.a - X * β2.b) = b * a * (Zs.conj π * Zs.conj π).b :=
        Int.eq_of_mul_eq_mul_left h9a2_ne0 (by grind)
      rcases hN_dvd_a with ⟨s, hs⟩
      exact ⟨-b * s * (Zs.conj π * Zs.conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β2 hβ2_in with ⟨β3, hβ3⟩
    have h27β : Zs.scale 27 β = π ^ 3 * β3 := by
      calc Zs.scale 27 β = Zs.scale 3 (Zs.scale 3 (Zs.scale 3 β)) := by
              rw [Zs.scale_scale, Zs.scale_scale]; rfl
        _ = Zs.scale 3 (Zs.scale 3 (π * β1)) := by rw [hβ1]
        _ = Zs.scale 3 (π * Zs.scale 3 β1) := by rw [Zs.scale_mul_right]
        _ = Zs.scale 3 (π * (π * β2)) := by rw [hβ2]
        _ = π * (π * Zs.scale 3 β2) := by rw [Zs.scale_mul_right, Zs.scale_mul_right]
        _ = π * (π * (π * β3)) := by rw [hβ3]
        _ = π ^ 3 * β3 := by rw [Zs.cube_eq]; z_ring
    have hnorm3 : Zs.norm β3 = 27 * b ∨ Zs.norm β3 = -(27 * b) := by
      have h1 := congrArg Zs.norm h27β
      rw [Zs.norm_scale, hnorm_β, Zs.norm_mul, Zs.norm_cube] at h1
      have h27a3_ne0 : 27 * (a * a * a) ≠ 0 := by
        have := Int.mul_ne_zero (Int.mul_ne_zero ha_ne0 ha_ne0) ha_ne0; omega
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at h1; left; exact (Int.eq_of_mul_eq_mul_left h27a3_ne0 (by grind)).symm
      · rw [hneg] at h1; right; exact (Int.eq_of_mul_eq_mul_left h27a3_ne0 (by grind)).symm
    rcases hnorm3 with h1 | h2
    · exact (hno_norm_27b β3).1 h1
    · exact (hno_norm_27b β3).2 h2


/-! ### 6. Generic Unit Descent Helpers & Concrete Unconditional Closures (`b = 17, 37, 61, 5`) -/

/-- Generic unit descent helper when `N(ε) = -1` (`p^2 - D q^2 = -1`, `q^2 < 2 p`). -/
private theorem unit_pos_descent_neg {D p q : Int} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hnorm : p * p - D * (q * q) = -1) (hq_lt : q * q < 2 * p) :
    ∀ u : Zs D, (Zs.norm u = 1 ∨ Zs.norm u = -1) → 0 < u.a → 0 < u.b →
      (u * (⟨-p, q⟩ : Zs D)).b.natAbs < u.b.natAbs := by
  intro u hu ha hb
  have hsq : u.a * u.a = D * (u.b * u.b) + 1 ∨ u.a * u.a = D * (u.b * u.b) - 1 := by
    unfold Zs.norm at hu
    rcases hu with h | h
    · left; omega
    · right; omega
  have hb2 : 1 ≤ u.b * u.b := Int.mul_le_mul hb hb (by decide) (by omega)
  have hq2_pos : 0 < q * q := Int.mul_pos hq hq
  have h2pb2 : q * q < 2 * p * (u.b * u.b) := by
    have h1 : 2 * p ≤ 2 * p * (u.b * u.b) := by
      have := Int.mul_le_mul_of_nonneg_left hb2 (by omega : 0 ≤ 2 * p); omega
    omega
  have hlow : (p - 1) * u.b < q * u.a := by
    by_cases h : q * u.a ≤ (p - 1) * u.b
    · exfalso
      have hsq_le := Int.mul_le_mul h h (by have := Int.mul_pos hq ha; omega) (by
        have := Int.mul_nonneg (by omega : 0 ≤ p - 1) (by omega : 0 ≤ u.b); omega)
      have hqa2 : (q * u.a) * (q * u.a) = (p * p + 1) * (u.b * u.b) + q * q ∨
                  (q * u.a) * (q * u.a) = (p * p + 1) * (u.b * u.b) - q * q := by
        rcases hsq with hs | hs
        · left; grind
        · right; grind
      have hpm : ((p - 1) * u.b) * ((p - 1) * u.b) = (p * p + 1) * (u.b * u.b) - 2 * p * (u.b * u.b) := by grind
      rcases hqa2 with h1 | h1
      · rw [h1, hpm] at hsq_le; omega
      · rw [h1, hpm] at hsq_le; omega
    · omega
  have hhigh : q * u.a < (p + 1) * u.b := by
    by_cases h : (p + 1) * u.b ≤ q * u.a
    · exfalso
      have hsq_le := Int.mul_le_mul h h (by
        have := Int.mul_nonneg (by omega : 0 ≤ p + 1) (by omega : 0 ≤ u.b); omega)
        (by have := Int.mul_pos hq ha; omega)
      have hqa2 : (q * u.a) * (q * u.a) = (p * p + 1) * (u.b * u.b) + q * q ∨
                  (q * u.a) * (q * u.a) = (p * p + 1) * (u.b * u.b) - q * q := by
        rcases hsq with hs | hs
        · left; grind
        · right; grind
      have hpp : ((p + 1) * u.b) * ((p + 1) * u.b) = (p * p + 1) * (u.b * u.b) + 2 * p * (u.b * u.b) := by grind
      rcases hqa2 with h1 | h1
      · rw [h1, hpp] at hsq_le; omega
      · rw [h1, hpp] at hsq_le; omega
    · omega
  have hb_eq : (u * (⟨-p, q⟩ : Zs D)).b = q * u.a - p * u.b := by
    simp only [HMul.hMul, Mul.mul, Zs.mul]; grind
  have hpm_b : (p - 1) * u.b = p * u.b - u.b := by grind
  have hpp_b : (p + 1) * u.b = p * u.b + u.b := by grind
  rw [hb_eq]; omega

/-- Generic unit descent helper when `N(ε) = +1` (`p^2 - D q^2 = 1`, `q^2 + 2 < 2 p`). -/
private theorem unit_pos_descent_pos {D p q : Int} (hp : 2 ≤ p) (hq : 1 ≤ q)
    (hnorm : p * p - D * (q * q) = 1) (hq_lt : q * q + 2 < 2 * p) :
    ∀ u : Zs D, (Zs.norm u = 1 ∨ Zs.norm u = -1) → 0 < u.a → 0 < u.b →
      (u * (⟨p, -q⟩ : Zs D)).b.natAbs < u.b.natAbs := by
  intro u hu ha hb
  have hsq : u.a * u.a = D * (u.b * u.b) + 1 ∨ u.a * u.a = D * (u.b * u.b) - 1 := by
    unfold Zs.norm at hu
    rcases hu with h | h
    · left; omega
    · right; omega
  have hb2 : 1 ≤ u.b * u.b := Int.mul_le_mul hb hb (by decide) (by omega)
  have hq2_pos : 0 < q * q := Int.mul_pos hq hq
  have h2pb2 : q * q + 2 * (u.b * u.b) < 2 * p * (u.b * u.b) := by
    have h1 : (2 * p - 2) ≤ (2 * p - 2) * (u.b * u.b) := by
      have := Int.mul_le_mul_of_nonneg_left hb2 (by omega : 0 ≤ 2 * p - 2); omega
    have h2 : (2 * p - 2) * (u.b * u.b) = 2 * p * (u.b * u.b) - 2 * (u.b * u.b) := by grind
    omega
  have hlow : (p - 1) * u.b < q * u.a := by
    by_cases h : q * u.a ≤ (p - 1) * u.b
    · exfalso
      have hsq_le := Int.mul_le_mul h h (by have := Int.mul_pos hq ha; omega) (by
        have := Int.mul_nonneg (by omega : 0 ≤ p - 1) (by omega : 0 ≤ u.b); omega)
      have hqa2 : (q * u.a) * (q * u.a) = (p * p - 1) * (u.b * u.b) + q * q ∨
                  (q * u.a) * (q * u.a) = (p * p - 1) * (u.b * u.b) - q * q := by
        rcases hsq with hs | hs
        · left; grind
        · right; grind
      have hpm : ((p - 1) * u.b) * ((p - 1) * u.b) = (p * p - 1) * (u.b * u.b) + 2 * (u.b * u.b) - 2 * p * (u.b * u.b) := by grind
      rcases hqa2 with h1 | h1
      · rw [h1, hpm] at hsq_le; omega
      · rw [h1, hpm] at hsq_le; omega
    · omega
  have hhigh : q * u.a < (p + 1) * u.b := by
    by_cases h : (p + 1) * u.b ≤ q * u.a
    · exfalso
      have hsq_le := Int.mul_le_mul h h (by
        have := Int.mul_nonneg (by omega : 0 ≤ p + 1) (by omega : 0 ≤ u.b); omega)
        (by have := Int.mul_pos hq ha; omega)
      have hqa2 : (q * u.a) * (q * u.a) = (p * p - 1) * (u.b * u.b) + q * q ∨
                  (q * u.a) * (q * u.a) = (p * p - 1) * (u.b * u.b) - q * q := by
        rcases hsq with hs | hs
        · left; grind
        · right; grind
      have hpp : ((p + 1) * u.b) * ((p + 1) * u.b) = (p * p - 1) * (u.b * u.b) + 2 * (u.b * u.b) + 2 * p * (u.b * u.b) := by grind
      rcases hqa2 with h1 | h1
      · rw [h1, hpp] at hsq_le; omega
      · rw [h1, hpp] at hsq_le; omega
    · omega
  have hb_eq : (u * (⟨p, -q⟩ : Zs D)).b = p * u.b - q * u.a := by
    simp only [HMul.hMul, Mul.mul, Zs.mul]; grind
  have hpm_b : (p - 1) * u.b = p * u.b - u.b := by grind
  have hpp_b : (p + 1) * u.b = p * u.b + u.b := by grind
  rw [hb_eq]; omega

/-- Decidable prime-divides-square helper for concrete small primes `p`. -/
private theorem sqfree_of_mod_check (p : Int) (hp : 0 < p)
    (hchk : (List.range p.toNat).all (fun r => (r * r) % p.toNat != 0 || r == 0) = true) :
    ∀ x : Int, p ∣ x * x → p ∣ x := by
  intro x ⟨k, hk⟩
  have hr0 : 0 ≤ x % p := Int.emod_nonneg x (by omega)
  have hr_lt : (x % p).toNat < p.toNat := by
    have := Int.emod_lt_of_pos x hp; omega
  have hmem : (x % p).toNat ∈ List.range p.toNat := List.mem_range.mpr hr_lt
  have h1 := List.all_eq_true.mp hchk (x % p).toNat hmem
  simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
  have hmod0 : ((x % p).toNat * (x % p).toNat) % p.toNat = 0 := by
    have h2 : (x * x) % p = 0 := by rw [hk, Int.mul_emod_right]
    have h3 : ((x % p) * (x % p)) % p = 0 := by
      rw [← Int.mul_emod]; exact h2
    have h4 : ((((x % p).toNat * (x % p).toNat) % p.toNat : Nat) : Int) = 0 := by
      push_cast
      have hxp : ((x % p).toNat : Int) = x % p := by omega
      have hpp : (p.toNat : Int) = p := by omega
      rw [hxp, hpp]; exact h3
    exact Int.ofNat.inj h4
  rcases h1 with hne | h0
  · exact absurd hmod0 hne
  · exact Int.dvd_of_emod_eq_zero (by omega)

/-- Decidable helper: `∀ r : Int, r * r ≠ D` when `m^2 < D < (m+1)^2`. -/
private theorem not_sq_between {D m : Int} (hm : 0 ≤ m)
    (hlo : m * m < D) (hhi : D < (m + 1) * (m + 1)) : ∀ r : Int, r * r ≠ D := by
  intro r hr
  have hna : ((r.natAbs : Int) * (r.natAbs : Int)) = D := by
    have := Int.natAbs_mul_self (a := r)
    rw [Int.natCast_mul] at this; omega
  by_cases hle : (r.natAbs : Int) ≤ m
  · have := Int.mul_le_mul hle hle (by omega) hm; omega
  · have hge : m + 1 ≤ (r.natAbs : Int) := by omega
    have := Int.mul_le_mul hge hge (by omega) (by omega); omega

/-- Decidable helper: `∀ z : Zs (2 * b), Zs.norm z ≠ c ∧ Zs.norm z ≠ -c`
    when `b ∣ c` (`c = b * k`) and `∀ y ∈ [0, b-1], (2 * y^2 ± k) % b ≠ 0`. -/
private theorem no_norm_of_mod_b (b k : Int) (hb : 0 < b)
    (hb_sqfree : ∀ x : Int, b ∣ x * x → b ∣ x)
    (hchk : (List.range b.toNat).all (fun y =>
      (2 * y * y + (k % b).toNat) % b.toNat != 0 &&
      (2 * y * y + ((-k) % b).toNat) % b.toNat != 0) = true) :
    ∀ z : Zs (2 * b), Zs.norm z ≠ b * k ∧ Zs.norm z ≠ -(b * k) := by
  have aux : ∀ (s : Int), (s = k ∨ s = -k) → ∀ z : Zs (2 * b), Zs.norm z ≠ b * s := by
    intro s hs z hz
    have hba : b ∣ z.a := by
      apply hb_sqfree
      unfold Zs.norm at hz
      exact ⟨2 * (z.b * z.b) + s, by grind⟩
    rcases hba with ⟨t, ht⟩
    have hdiv : b ∣ (2 * (z.b * z.b) + s) := by
      unfold Zs.norm at hz; rw [ht] at hz
      refine ⟨t * t, ?_⟩
      exact Int.eq_of_mul_eq_mul_left (by omega : b ≠ 0) (by grind)
    have hy0 : 0 ≤ z.b % b := Int.emod_nonneg z.b (by omega)
    have hy_lt : (z.b % b).toNat < b.toNat := by have := Int.emod_lt_of_pos z.b hb; omega
    have h1 := List.all_eq_true.mp hchk (z.b % b).toNat (List.mem_range.mpr hy_lt)
    simp only [Bool.and_eq_true, bne_iff_ne] at h1
    have hmod0 : (2 * (z.b % b).toNat * (z.b % b).toNat + (s % b).toNat) % b.toNat = 0 := by
      have h0 : (2 * (z.b * z.b) + s) % b = 0 := Int.emod_eq_zero_of_dvd hdiv
      have hs0 : 0 ≤ s % b := Int.emod_nonneg s (by omega)
      have hcast : ((((2 * (z.b % b).toNat * (z.b % b).toNat + (s % b).toNat) % b.toNat : Nat)) : Int) = 0 := by
        push_cast
        have hy_eq : ((z.b % b).toNat : Int) = z.b % b := by omega
        have hs_eq : ((s % b).toNat : Int) = s % b := by omega
        have hb_eq : (b.toNat : Int) = b := by omega
        rw [hy_eq, hs_eq, hb_eq]
        have hcongr : (2 * (z.b % b) * (z.b % b) + s % b) % b = (2 * (z.b * z.b) + s) % b := by
          have hm1 : (2 * (z.b % b) * (z.b % b)) % b = (2 * (z.b * z.b)) % b := by
            have hzz : (z.b * z.b) % b = ((z.b % b) * (z.b % b)) % b := Int.mul_emod z.b z.b b
            calc (2 * (z.b % b) * (z.b % b)) % b = (2 * ((z.b % b) * (z.b % b))) % b := by congr 1; grind
              _ = ((2 % b) * (((z.b % b) * (z.b % b)) % b)) % b := Int.mul_emod 2 _ b
              _ = ((2 % b) * ((z.b * z.b) % b)) % b := by rw [← hzz]
              _ = (2 * (z.b * z.b)) % b := (Int.mul_emod 2 (z.b * z.b) b).symm
          calc (2 * (z.b % b) * (z.b % b) + s % b) % b
              = ((2 * (z.b % b) * (z.b % b)) % b + (s % b) % b) % b := Int.add_emod _ _ b
            _ = ((2 * (z.b * z.b)) % b + s % b) % b := by rw [hm1, Int.emod_emod]
            _ = (2 * (z.b * z.b) + s) % b := (Int.add_emod _ _ b).symm
        rw [hcongr, h0]
      exact Int.ofNat.inj hcast
    rcases hs with rfl | rfl
    · exact h1.1 hmod0
    · exact h1.2 hmod0
  intro z
  exact ⟨aux k (Or.inl rfl) z, by intro h; exact aux (-k) (Or.inr rfl) z (by grind)⟩

/-! #### 6.1 Unconditional Closure of `(b, s) = (17, 1)` (`17^3 * t^2 ≠ a^3 + 2`) -/

private theorem d34_inIdeal_gen :
    ∀ (a : Nat), 0 < a → ∀ b : Int, (a : Int) ∣ (b * b - 34) →
      (∃ π : Zs 34, (Zs.norm π).natAbs = a ∧ ∀ z : Zs 34, InIdeal 34 a b z → Zs.Dvd π z) ∨
      (∃ π : Zs 34, (Zs.norm π).natAbs = 3 * a ∧
        ∀ z : Zs 34, InIdeal 34 a b z → Zs.Dvd π (Zs.scale 3 z)) := by
  apply inIdeal_gen_L 34 3 6 (by decide)
  · intro a ha ha6 b hb
    have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · left; exact ⟨⟨1, 0⟩, rfl, dvd_of_inIdeal_direct (by decide) hb ⟨1, by dsimp only; omega⟩ rfl⟩
    · left
      have hb2 : b % 2 = 0 := by
        rcases hb with ⟨k, hk⟩
        have hm : (b * b) % 2 = 0 := by omega
        have hr : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases hr with h0 | h1
        · exact h0
        · exfalso; rw [Int.mul_emod, h1] at hm; exact absurd hm (by decide)
      exact ⟨⟨6, 1⟩, rfl, dvd_of_inIdeal_direct (by decide) hb ⟨3 - b / 2, by dsimp only; omega⟩ rfl⟩
    · right
      exact ⟨⟨3, 0⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) hb ⟨1, by dsimp only; omega⟩ rfl⟩
    · exfalso
      rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 4 = 2 := by omega
      have h1 : (b * b) % 4 = ((b % 4) * (b % 4)) % 4 := Int.mul_emod b b 4
      rw [h1] at hm
      have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases hr with h | h | h | h <;> simp [h] at hm
    · right
      rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 5 = 4 := by omega
      have h1 : (b * b) % 5 = ((b % 5) * (b % 5)) % 5 := Int.mul_emod b b 5
      rw [h1] at hm
      have hr : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
      rcases hr with h | h | h | h | h
      · simp [h] at hm
      · simp [h] at hm
      · exact ⟨⟨7, 1⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) ⟨k, hk⟩
          ⟨1 - b / 5, by dsimp only; omega⟩ rfl⟩
      · exact ⟨⟨-7, 1⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) ⟨k, hk⟩
          ⟨-2 - b / 5, by dsimp only; omega⟩ rfl⟩
      · simp [h] at hm
  · exact centered_descent_of_lt_sq (by decide) (by decide)
      (not_sq_between (m := 5) (by decide) (by decide) (by decide))

private theorem d34_unit_mod_cubes :
    ∀ u : Zs 34, (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs 34), u = c.toZ ⟨35, 6⟩ * w ^ 3 := by
  apply unit_mod_cubes (D := 34) (by decide) ⟨35, 6⟩ ⟨35, -6⟩ (by decide) (Or.inl rfl)
  · exact unit_pos_descent_pos (D := 34) (p := 35) (q := 6) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨.eps2, ⟨35, -6⟩, by decide⟩

/-- **BREAKTHROUGH (Entry 062)**: Unconditional closure of `(b, s) = (17, 1)` — the first
    unconditional `b ≡ 1 (mod 8)` (`b > 1`) endpoint closure in the repository, closing a
    `PAIRS29` branch previously thought locally blocked! -/
theorem b17_s1_no_solution : ∀ a t : Int, (17 : Int) ^ 3 * t ^ 2 ≠ a ^ 3 + 2 := by
  have h17_sqfree : ∀ x : Int, (17 : Int) ∣ x * x → (17 : Int) ∣ x :=
    sqfree_of_mod_check 17 (by decide) (by decide)
  have hno_459 : ∀ z : Zs (2 * 17), Zs.norm z ≠ 27 * 17 ∧ Zs.norm z ≠ -(27 * 17) := by
    have h := no_norm_of_mod_b 17 27 (by decide) h17_sqfree (by decide)
    intro z; exact ⟨by simpa [Int.mul_comm] using (h z).1, by simpa [Int.mul_comm] using (h z).2⟩
  have hdesc := b1_descent_L3_principal (b := 17) (by decide) (by decide) h17_sqfree
    ⟨17, 3⟩ ⟨35, 6⟩ ⟨1, by decide⟩ (by decide) (by decide) hno_459 d34_inIdeal_gen d34_unit_mod_cubes
  exact b1_infinite_family_no_solution (b := 17) (p := 35) (q := 6) (by decide) (by decide) hdesc

/-! #### 6.2 Unconditional Closure of `(b, s) = (37, 1)` (`37^3 * t^2 ≠ a^3 + 2`) -/

private theorem d74_inIdeal_gen :
    ∀ (a : Nat), 0 < a → ∀ b : Int, (a : Int) ∣ (b * b - 74) →
      (∃ π : Zs 74, (Zs.norm π).natAbs = a ∧ ∀ z : Zs 74, InIdeal 74 a b z → Zs.Dvd π z) ∨
      (∃ π : Zs 74, (Zs.norm π).natAbs = 2 * a ∧
        ∀ z : Zs 74, InIdeal 74 a b z → Zs.Dvd π (Zs.scale 2 z)) := by
  apply inIdeal_gen_L 74 2 9 (by decide)
  · intro a ha ha9 b hb
    have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; exact ⟨⟨1, 0⟩, rfl, dvd_of_inIdeal_direct (by decide) hb ⟨1, by dsimp only; omega⟩ rfl⟩
    · right; exact ⟨⟨2, 0⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) hb ⟨1, by dsimp only; omega⟩ rfl⟩
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 3 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hr with h | h | h <;> simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 4 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases hr with h | h | h | h <;> simp [h] at hm
    · right; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 5 = 4 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
      rcases hr with h | h | h | h | h
      · simp [h] at hm
      · simp [h] at hm
      · exact ⟨⟨-8, 1⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) ⟨k, hk⟩
          ⟨-2 - b / 5, by dsimp only; omega⟩ rfl⟩
      · exact ⟨⟨8, 1⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) ⟨k, hk⟩
          ⟨1 - b / 5, by dsimp only; omega⟩ rfl⟩
      · simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 3 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hr with h | h | h <;> simp [h] at hm
    · left; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 7 = 4 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 7 = 0 ∨ b % 7 = 1 ∨ b % 7 = 2 ∨ b % 7 = 3 ∨
                b % 7 = 4 ∨ b % 7 = 5 ∨ b % 7 = 6 := by omega
      rcases hr with h | h | h | h | h | h | h
      · simp [h] at hm
      · simp [h] at hm
      · exact ⟨⟨9, 1⟩, rfl, dvd_of_inIdeal_direct (by decide) ⟨k, hk⟩ ⟨1 - b / 7, by dsimp only; omega⟩ rfl⟩
      · simp [h] at hm
      · simp [h] at hm
      · exact ⟨⟨-9, 1⟩, rfl, dvd_of_inIdeal_direct (by decide) ⟨k, hk⟩ ⟨-2 - b / 7, by dsimp only; omega⟩ rfl⟩
      · simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 4 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases hr with h | h | h | h <;> simp [h] at hm
  · exact centered_descent_of_lt_sq (by decide) (by decide)
      (not_sq_between (m := 8) (by decide) (by decide) (by decide))

private theorem d74_unit_mod_cubes :
    ∀ u : Zs 74, (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs 74), u = c.toZ ⟨43, 5⟩ * w ^ 3 := by
  apply unit_mod_cubes (D := 74) (by decide) ⟨43, 5⟩ ⟨-43, 5⟩ (by decide) (Or.inr rfl)
  · exact unit_pos_descent_neg (D := 74) (p := 43) (q := 5) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨.eps2, ⟨43, -5⟩, by decide⟩

/-- Unconditional closure of `(b, s) = (37, 1)`: `∀ a t : Int, 37^3 * t^2 ≠ a^3 + 2`. -/
theorem b37_s1_no_solution : ∀ a t : Int, (37 : Int) ^ 3 * t ^ 2 ≠ a ^ 3 + 2 := by
  have h37_sqfree : ∀ x : Int, (37 : Int) ∣ x * x → (37 : Int) ∣ x :=
    sqfree_of_mod_check 37 (by decide) (by decide)
  have hno_37 : ∀ z : Zs (2 * 37), Zs.norm z ≠ 37 ∧ Zs.norm z ≠ -37 := by
    have h := no_norm_of_mod_b 37 1 (by decide) h37_sqfree (by decide)
    intro z; simpa using h z
  have hdesc := b1_descent_L2 (b := 37) (by decide) (by decide) h37_sqfree hno_37
    d74_inIdeal_gen ⟨43, 5⟩ d74_unit_mod_cubes
  exact b1_infinite_family_no_solution (b := 37) (p := 43) (q := 5) (by decide) (by decide) hdesc

/-! #### 6.3 Unconditional Closure of `(b, s) = (61, 1)` (`61^3 * t^2 ≠ a^3 + 2`) -/

private theorem d122_inIdeal_gen :
    ∀ (a : Nat), 0 < a → ∀ b : Int, (a : Int) ∣ (b * b - 122) →
      (∃ π : Zs 122, (Zs.norm π).natAbs = a ∧ ∀ z : Zs 122, InIdeal 122 a b z → Zs.Dvd π z) ∨
      (∃ π : Zs 122, (Zs.norm π).natAbs = 2 * a ∧
        ∀ z : Zs 122, InIdeal 122 a b z → Zs.Dvd π (Zs.scale 2 z)) := by
  apply inIdeal_gen_L 122 2 12 (by decide)
  · intro a ha ha12 b hb
    have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨
                  a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; exact ⟨⟨1, 0⟩, rfl, dvd_of_inIdeal_direct (by decide) hb ⟨1, by dsimp only; omega⟩ rfl⟩
    · right; exact ⟨⟨2, 0⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) hb ⟨1, by dsimp only; omega⟩ rfl⟩
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 3 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hr with h | h | h <;> simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 4 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases hr with h | h | h | h <;> simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 5 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
      rcases hr with h | h | h | h | h <;> simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 3 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hr with h | h | h <;> simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 7 = 3 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 7 = 0 ∨ b % 7 = 1 ∨ b % 7 = 2 ∨ b % 7 = 3 ∨
                b % 7 = 4 ∨ b % 7 = 5 ∨ b % 7 = 6 := by omega
      rcases hr with h | h | h | h | h | h | h <;> simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 4 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases hr with h | h | h | h <;> simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 3 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hr with h | h | h <;> simp [h] at hm
    · exfalso; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 5 = 2 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
      rcases hr with h | h | h | h | h <;> simp [h] at hm
    · right; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 11 = 1 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 11 = 0 ∨ b % 11 = 1 ∨ b % 11 = 2 ∨ b % 11 = 3 ∨ b % 11 = 4 ∨
                b % 11 = 5 ∨ b % 11 = 6 ∨ b % 11 = 7 ∨ b % 11 = 8 ∨ b % 11 = 9 ∨ b % 11 = 10 := by omega
      rcases hr with h | h | h | h | h | h | h | h | h | h | h
      · simp [h] at hm
      · exact ⟨⟨12, 1⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) ⟨k, hk⟩
          ⟨1 - b / 11, by dsimp only; omega⟩ rfl⟩
      · simp [h] at hm
      · simp [h] at hm
      · simp [h] at hm
      · simp [h] at hm
      · simp [h] at hm
      · simp [h] at hm
      · simp [h] at hm
      · simp [h] at hm
      · exact ⟨⟨-12, 1⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) ⟨k, hk⟩
          ⟨-2 - b / 11, by dsimp only; omega⟩ rfl⟩
  · exact centered_descent_of_lt_sq (by decide) (by decide)
      (not_sq_between (m := 11) (by decide) (by decide) (by decide))

private theorem d122_unit_mod_cubes :
    ∀ u : Zs 122, (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs 122), u = c.toZ ⟨11, 1⟩ * w ^ 3 := by
  apply unit_mod_cubes (D := 122) (by decide) ⟨11, 1⟩ ⟨-11, 1⟩ (by decide) (Or.inr rfl)
  · exact unit_pos_descent_neg (D := 122) (p := 11) (q := 1) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨.eps2, ⟨11, -1⟩, by decide⟩

/-- Unconditional closure of `(b, s) = (61, 1)`: `∀ a t : Int, 61^3 * t^2 ≠ a^3 + 2`. -/
theorem b61_s1_no_solution : ∀ a t : Int, (61 : Int) ^ 3 * t ^ 2 ≠ a ^ 3 + 2 := by
  have h61_sqfree : ∀ x : Int, (61 : Int) ∣ x * x → (61 : Int) ∣ x :=
    sqfree_of_mod_check 61 (by decide) (by decide)
  have hno_61 : ∀ z : Zs (2 * 61), Zs.norm z ≠ 61 ∧ Zs.norm z ≠ -61 := by
    have h := no_norm_of_mod_b 61 1 (by decide) h61_sqfree (by decide)
    intro z; simpa using h z
  have hdesc := b1_descent_L2 (b := 61) (by decide) (by decide) h61_sqfree hno_61
    d122_inIdeal_gen ⟨11, 1⟩ d122_unit_mod_cubes
  exact b1_infinite_family_no_solution (b := 61) (p := 11) (q := 1) (by decide) (by decide) hdesc

/-! #### 6.4 Unconditional Recovery of `(b, s) = (5, 1)` (`5^3 * t^2 ≠ a^3 + 2`) -/

private theorem d10_inIdeal_gen :
    ∀ (a : Nat), 0 < a → ∀ b : Int, (a : Int) ∣ (b * b - 10) →
      (∃ π : Zs 10, (Zs.norm π).natAbs = a ∧ ∀ z : Zs 10, InIdeal 10 a b z → Zs.Dvd π z) ∨
      (∃ π : Zs 10, (Zs.norm π).natAbs = 2 * a ∧
        ∀ z : Zs 10, InIdeal 10 a b z → Zs.Dvd π (Zs.scale 2 z)) := by
  apply inIdeal_gen_L 10 2 4 (by decide)
  · intro a ha ha4 b hb
    have hcases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · left; exact ⟨⟨1, 0⟩, rfl, dvd_of_inIdeal_direct (by decide) hb ⟨1, by dsimp only; omega⟩ rfl⟩
    · right; exact ⟨⟨2, 0⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) hb ⟨1, by dsimp only; omega⟩ rfl⟩
    · right; rcases hb with ⟨k, hk⟩
      have hm : (b * b) % 3 = 1 := by omega
      rw [Int.mul_emod] at hm
      have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hr with h | h | h
      · simp [h] at hm
      · exact ⟨⟨4, 1⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) ⟨k, hk⟩
          ⟨1 - b / 3, by dsimp only; omega⟩ rfl⟩
      · exact ⟨⟨-4, 1⟩, rfl, dvd_of_inIdeal_scaled (by decide) (by decide) ⟨k, hk⟩
          ⟨-2 - b / 3, by dsimp only; omega⟩ rfl⟩
  · exact centered_descent_of_lt_sq (by decide) (by decide)
      (not_sq_between (m := 3) (by decide) (by decide) (by decide))

private theorem d10_unit_mod_cubes :
    ∀ u : Zs 10, (Zs.norm u = 1 ∨ Zs.norm u = -1) →
      ∃ (c : UnitCoset) (w : Zs 10), u = c.toZ ⟨3, 1⟩ * w ^ 3 := by
  apply unit_mod_cubes (D := 10) (by decide) ⟨3, 1⟩ ⟨-3, 1⟩ (by decide) (Or.inr rfl)
  · exact unit_pos_descent_neg (D := 10) (p := 3) (q := 1) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨.eps2, ⟨3, -1⟩, by decide⟩

/-- Instant recovery of Entry 059 `(b, s) = (5, 1)` via the unified infinite-family engine. -/
theorem b5_s1_no_solution : ∀ a t : Int, (5 : Int) ^ 3 * t ^ 2 ≠ a ^ 3 + 2 := by
  have h5_sqfree : ∀ x : Int, (5 : Int) ∣ x * x → (5 : Int) ∣ x :=
    sqfree_of_mod_check 5 (by decide) (by decide)
  have hno_5 : ∀ z : Zs (2 * 5), Zs.norm z ≠ 5 ∧ Zs.norm z ≠ -5 := by
    have h := no_norm_of_mod_b 5 1 (by decide) h5_sqfree (by decide)
    intro z; simpa using h z
  have hdesc := b1_descent_L2 (b := 5) (by decide) (by decide) h5_sqfree hno_5
    d10_inIdeal_gen ⟨3, 1⟩ d10_unit_mod_cubes
  exact b1_infinite_family_no_solution (b := 5) (p := 3) (q := 1) (by decide) (by decide) hdesc

end B1Inf

#print axioms B1Inf.inIdeal_gen_L
#print axioms B1Inf.coset_zero_impossible
#print axioms B1Inf.mod9KilledJ12_of_norm_neg_one
#print axioms B1Inf.mod9KilledJ12_of_norm_pos_one_b2mod3
#print axioms B1Inf.b1_infinite_family_no_solution
#print axioms B1Inf.b1_descent_L2
#print axioms B1Inf.b1_descent_L3_principal
#print axioms B1Inf.b17_s1_no_solution
#print axioms B1Inf.b37_s1_no_solution
#print axioms B1Inf.b61_s1_no_solution
#print axioms B1Inf.b5_s1_no_solution
