/-
  B5S1Unconditional.lean
  ----------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Entry 059: **Unconditional complete solution of the `(b, s) = (5, 1)` endpoint branch**:
      `∀ a t : Int, 125 * t ^ 2 ≠ a ^ 3 + 2`
  (equivalently, `∀ a X : Int, X ^ 2 - 10 ≠ 5 * a ^ 3`).

  This closes the single remaining formalization gap (`Z10CubeDescent`) of Entry 058
  (`B5S1Alternate.lean`) in 100% elementary pure `Int` arithmetic — without Mathlib,
  without abstract Dedekind-domain ideal theory, and without `Real`:
  1. Pure-`Int` ring `Z10 = Z[√10]` with norm multiplicativity, even-norm parity, and
     fundamental-unit descent mod cubes (`ε = 3 + √10`, `norm ε = -1`).
  2. Elementary 2-generator ideal reduction (`inIdeal_gen`): for every `a ≥ 1` and
     `b : Int` with `a ∣ b^2 - 10`, strong induction on `a` (via `|r| ≤ a/2`,
     `a' = |r^2 - 10| / a < a` for `a ≥ 4`, and explicit base cases `a ∈ {1, 2, 3}`)
     produces `π ∈ Z[√10]` with `|norm π| = a` (dividing every `z ∈ InIdeal a b`) or
     `|norm π| = 2 a` (dividing `2 z` for every `z ∈ InIdeal a b`).
  3. Three-step cube extraction on `β = X + √10` (`norm β = 5 a^3`, `a` odd, `5 ∤ a`):
     - Case `|norm π| = |a|` yields `β = π^3 * β_3` with `|norm β_3| = 5`, impossible mod 5.
     - Case `|norm π| = 2 |a|` yields `4 β = π^3 * β_4` with `|norm β_4| = 10`, forcing
       `β_4 = √10 * u` (`|norm u| = 1`), hence `40 β = (π √10)^3 u = 8 γ^3 u` and
       `5 β = u * γ^3`.
  4. Unit descent mod cubes reduces `u` to `{1, ε, ε^2}`, proving `Z10CubeDescent`
     unconditionally.
  5. Combining with Entry 058's mod-9 obstructions (`u = 1, ε, ε^2`) proves
     `b5_s1_no_solution : ∀ a t : Int, 125 * t ^ 2 ≠ a ^ 3 + 2`.
-/

namespace B5S1Unconditional

/-! ### 1. Ring `Z[√10]` -/

structure Z10 where
  a : Int
  b : Int
  deriving DecidableEq

namespace Z10

@[ext]
theorem ext {x y : Z10} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

def zero : Z10 := ⟨0, 0⟩
def one : Z10 := ⟨1, 0⟩
def sqrt10 : Z10 := ⟨0, 1⟩
def eps : Z10 := ⟨3, 1⟩
def epsInv : Z10 := ⟨-3, 1⟩
def ofInt (k : Int) : Z10 := ⟨k, 0⟩

def add (x y : Z10) : Z10 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Z10) : Z10 := ⟨-x.a, -x.b⟩
def sub (x y : Z10) : Z10 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : Z10) : Z10 := ⟨x.a * y.a + 10 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def conj (x : Z10) : Z10 := ⟨x.a, -x.b⟩
def norm (x : Z10) : Int := x.a * x.a - 10 * (x.b * x.b)
def scale (k : Int) (x : Z10) : Z10 := ⟨k * x.a, k * x.b⟩
def pow (x : Z10) : Nat → Z10
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero Z10 := ⟨zero⟩
instance : One Z10 := ⟨one⟩
instance : OfNat Z10 0 := ⟨zero⟩
instance : OfNat Z10 1 := ⟨one⟩
instance : Add Z10 := ⟨add⟩
instance : Neg Z10 := ⟨neg⟩
instance : Sub Z10 := ⟨sub⟩
instance : Mul Z10 := ⟨mul⟩
instance : HPow Z10 Nat Z10 := ⟨pow⟩

local macro "z10_ring" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, add, sub, neg, mul, conj, scale, ofInt,
    zero, one, sqrt10, eps, epsInv] <;> grind))

theorem mul_comm (x y : Z10) : x * y = y * x := by z10_ring
theorem mul_assoc (x y z : Z10) : (x * y) * z = x * (y * z) := by z10_ring
theorem one_mul (x : Z10) : (1 : Z10) * x = x := by z10_ring
theorem mul_one (x : Z10) : x * (1 : Z10) = x := by z10_ring
theorem scale_mul_left (k : Int) (x y : Z10) : scale k x * y = scale k (x * y) := by z10_ring
theorem scale_mul_right (k : Int) (x y : Z10) : x * scale k y = scale k (x * y) := by z10_ring
theorem scale_scale (j k : Int) (x : Z10) : scale j (scale k x) = scale (j * k) x := by z10_ring
theorem scale_one (x : Z10) : scale 1 x = x := by z10_ring
theorem scale_neg_one (x : Z10) : scale (-1) x = -x := by z10_ring
theorem conj_mul (x y : Z10) : conj (x * y) = conj x * conj y := by z10_ring
theorem conj_conj (x : Z10) : conj (conj x) = x := by z10_ring
theorem mul_conj (x : Z10) : x * conj x = scale (norm x) 1 := by
  ext <;> simp only [HMul.hMul, Mul.mul, OfNat.ofNat, mul, conj, scale, norm, one] <;> grind
theorem conj_mul_self (x : Z10) : conj x * x = scale (norm x) 1 := by
  rw [mul_comm, mul_conj]

theorem norm_mul (x y : Z10) : norm (x * y) = norm x * norm y := by
  unfold norm; simp only [HMul.hMul, Mul.mul, mul]; grind

theorem norm_conj (x : Z10) : norm (conj x) = norm x := by
  unfold norm conj; grind

theorem norm_scale (k : Int) (x : Z10) : norm (scale k x) = k * k * norm x := by
  unfold norm scale; grind

theorem norm_neg (x : Z10) : norm (-x) = norm x := by
  unfold norm; simp only [Neg.neg, neg]; grind

theorem eps_mul_inv : eps * epsInv = 1 := by decide
theorem epsInv_mul : epsInv * eps = 1 := by decide
theorem norm_eps : norm eps = -1 := by decide
theorem norm_epsInv : norm epsInv = -1 := by decide

theorem pow_zero (x : Z10) : x ^ 0 = 1 := rfl
theorem pow_succ (x : Z10) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : Z10) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]

theorem cube_eq (x : Z10) : x ^ 3 = x * x * x := by
  rw [pow_succ, pow_succ, pow_succ, pow_zero, one_mul]

theorem norm_cube (x : Z10) : norm (x ^ 3) = norm x * norm x * norm x := by
  rw [cube_eq, norm_mul, norm_mul]

theorem scale_cube (k : Int) (x : Z10) : (scale k x) ^ 3 = scale (k * k * k) (x ^ 3) := by
  rw [cube_eq, cube_eq]; z10_ring

theorem neg_cube (x : Z10) : ((-x) ^ 3 : Z10) = -(x ^ 3 : Z10) := by
  rw [cube_eq, cube_eq]; z10_ring

theorem mul_cube (x y : Z10) : (x * y) ^ 3 = x ^ 3 * y ^ 3 := by
  rw [cube_eq, cube_eq, cube_eq]; z10_ring

/-- Cancellation of a nonzero integer scalar in `Z[√10]`. -/
theorem scale_cancel {k : Int} (hk : k ≠ 0) {x y : Z10} (h : scale k x = scale k y) : x = y := by
  ext
  · have ha : k * x.a = k * y.a := congrArg Z10.a h
    exact Int.eq_of_mul_eq_mul_left hk ha
  · have hb : k * x.b = k * y.b := congrArg Z10.b h
    exact Int.eq_of_mul_eq_mul_left hk hb

/-- Cancellation of a nonzero-norm element in `Z[√10]`. -/
theorem mul_left_cancel_of_norm_ne_zero {x y z : Z10} (hx : norm x ≠ 0) (h : x * y = x * z) :
    y = z := by
  have h1 : conj x * (x * y) = conj x * (x * z) := congrArg (conj x * ·) h
  rw [← mul_assoc, ← mul_assoc, conj_mul_self, scale_mul_left, scale_mul_left, one_mul, one_mul] at h1
  exact scale_cancel hx h1

/-- Divisibility by a nonzero-norm element: `π ∣ z ↔ norm π ∣ (z * conj π)` (componentwise). -/
def Dvd (x y : Z10) : Prop := ∃ q : Z10, y = x * q

theorem dvd_iff_scale_dvd {x y : Z10} (hx : norm x ≠ 0) :
    Dvd x y ↔ ∃ q : Z10, y * conj x = scale (norm x) q := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    calc (x * q) * conj x = q * (x * conj x) := by z10_ring
      _ = q * scale (norm x) 1 := by rw [mul_conj]
      _ = scale (norm x) q := by rw [scale_mul_right, mul_one]
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h1 : (y * conj x) * x = scale (norm x) q * x := congrArg (· * x) hq
    rw [mul_assoc, conj_mul_self, scale_mul_right, mul_one, scale_mul_left] at h1
    rw [mul_comm q x] at h1
    exact scale_cancel hx h1

/-! ### 2. Pure-`Int` Even-Norm Parity & Norm-10 / Norm-5 Lemmas -/

theorem two_dvd_norm_iff (x : Z10) : (2 : Int) ∣ norm x ↔ (2 : Int) ∣ x.a := by
  unfold norm
  constructor
  · intro ⟨k, hk⟩
    have hmod : (x.a * x.a) % 2 = 0 := by omega
    have hr : x.a % 2 = 0 ∨ x.a % 2 = 1 := by omega
    rcases hr with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · exfalso
      have : (x.a * x.a) % 2 = 1 := by rw [Int.mul_emod, h1]; decide
      omega
  · intro ⟨k, hk⟩
    refine ⟨2 * k * k - 5 * x.b * x.b, ?_⟩
    rw [hk]; grind

theorem two_dvd_mul_of_even_norm {x y : Z10} (hx : (2 : Int) ∣ norm x) (hy : (2 : Int) ∣ norm y) :
    ∃ z : Z10, x * y = scale 2 z := by
  rcases (two_dvd_norm_iff x).mp hx with ⟨xa, hxa⟩
  rcases (two_dvd_norm_iff y).mp hy with ⟨ya, hya⟩
  refine ⟨⟨2 * xa * ya + 5 * x.b * y.b, xa * y.b + x.b * ya⟩, ?_⟩
  ext <;> simp only [HMul.hMul, Mul.mul, mul, scale] <;> rw [hxa, hya] <;> grind

theorem norm_ne_pm_five (x : Z10) : norm x ≠ 5 ∧ norm x ≠ -5 := by
  unfold norm
  have hsq : ∀ n : Int, (n * n) % 5 = 0 ∨ (n * n) % 5 = 1 ∨ (n * n) % 5 = 4 := by
    intro n
    have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hr with h | h | h | h | h <;> (rw [Int.mul_emod, h]; decide)
  constructor <;> intro heq
  · have h5a : (5 : Int) ∣ x.a := by
      have h0 : (x.a * x.a) % 5 = 0 := by omega
      have hr : x.a % 5 = 0 ∨ x.a % 5 = 1 ∨ x.a % 5 = 2 ∨ x.a % 5 = 3 ∨ x.a % 5 = 4 := by omega
      rcases hr with h | h | h | h | h
      · exact Int.dvd_of_emod_eq_zero h
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
    rcases h5a with ⟨k, hk⟩
    rw [hk] at heq
    have h2 : (2 * (x.b * x.b)) % 5 = 4 := by
      have : 5 * (5 * (k * k) - 2 * (x.b * x.b)) = 5 := by grind
      have : 5 * (k * k) - 2 * (x.b * x.b) = 1 := by omega
      omega
    rcases hsq x.b with h | h | h <;>
      (rw [Int.mul_emod 2 (x.b * x.b), h] at h2; exact absurd h2 (by decide))
  · have h5a : (5 : Int) ∣ x.a := by
      have h0 : (x.a * x.a) % 5 = 0 := by omega
      have hr : x.a % 5 = 0 ∨ x.a % 5 = 1 ∨ x.a % 5 = 2 ∨ x.a % 5 = 3 ∨ x.a % 5 = 4 := by omega
      rcases hr with h | h | h | h | h
      · exact Int.dvd_of_emod_eq_zero h
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
    rcases h5a with ⟨k, hk⟩
    rw [hk] at heq
    have h2 : (2 * (x.b * x.b)) % 5 = 1 := by
      have : 5 * (5 * (k * k) - 2 * (x.b * x.b)) = -5 := by grind
      have : 5 * (k * k) - 2 * (x.b * x.b) = -1 := by omega
      omega
    rcases hsq x.b with h | h | h <;>
      (rw [Int.mul_emod 2 (x.b * x.b), h] at h2; exact absurd h2 (by decide))

theorem two_dvd_of_norm_pm_forty {x : Z10} (h : norm x = 40 ∨ norm x = -40) :
    ∃ y : Z10, x = scale 2 y ∧ (norm y = 10 ∨ norm y = -10) := by
  have h2a : (2 : Int) ∣ x.a := (two_dvd_norm_iff x).mp (by
    rcases h with h | h
    · exact ⟨20, by omega⟩
    · exact ⟨-20, by omega⟩)
  rcases h2a with ⟨xa, hxa⟩
  have h2b : (2 : Int) ∣ x.b := by
    unfold norm at h; rw [hxa] at h
    have hmod : (x.b * x.b) % 2 = 0 := by
      have h4 : 4 * (xa * xa) - 10 * (x.b * x.b) = 40 ∨ 4 * (xa * xa) - 10 * (x.b * x.b) = -40 := by
        rcases h with h | h
        · left; grind
        · right; grind
      rcases h4 with h4 | h4 <;> omega
    have hr : x.b % 2 = 0 ∨ x.b % 2 = 1 := by omega
    rcases hr with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · exfalso; rw [Int.mul_emod, h1] at hmod; exact absurd hmod (by decide)
  rcases h2b with ⟨xb, hxb⟩
  refine ⟨⟨xa, xb⟩, ?_, ?_⟩
  · ext <;> simp only [scale] <;> grind
  · unfold norm at h ⊢; rw [hxa, hxb] at h
    rcases h with h | h
    · left; grind
    · right; grind

theorem eq_sqrt10_mul_unit_of_norm_pm_ten {x : Z10} (h : norm x = 10 ∨ norm x = -10) :
    ∃ u : Z10, x = sqrt10 * u ∧ (norm u = 1 ∨ norm u = -1) := by
  have h2a : (2 : Int) ∣ x.a := (two_dvd_norm_iff x).mp (by
    rcases h with h | h
    · exact ⟨5, by omega⟩
    · exact ⟨-5, by omega⟩)
  have h5a : (5 : Int) ∣ x.a := by
    unfold norm at h
    have h0 : (x.a * x.a) % 5 = 0 := by rcases h with h | h <;> omega
    have hr : x.a % 5 = 0 ∨ x.a % 5 = 1 ∨ x.a % 5 = 2 ∨ x.a % 5 = 3 ∨ x.a % 5 = 4 := by omega
    rcases hr with h1 | h1 | h1 | h1 | h1
    · exact Int.dvd_of_emod_eq_zero h1
    · exfalso; rw [Int.mul_emod, h1] at h0; exact absurd h0 (by decide)
    · exfalso; rw [Int.mul_emod, h1] at h0; exact absurd h0 (by decide)
    · exfalso; rw [Int.mul_emod, h1] at h0; exact absurd h0 (by decide)
    · exfalso; rw [Int.mul_emod, h1] at h0; exact absurd h0 (by decide)
  rcases h2a with ⟨k2, hk2⟩
  rcases h5a with ⟨k5, hk5⟩
  have h10a : (10 : Int) ∣ x.a := ⟨k2 - 2 * k5, by omega⟩
  rcases h10a with ⟨c, hc⟩
  refine ⟨⟨x.b, c⟩, ?_, ?_⟩
  · ext <;> simp only [HMul.hMul, Mul.mul, mul, sqrt10] <;> grind
  · unfold norm at h ⊢; rw [hc] at h
    rcases h with h | h
    · right; grind
    · left; grind

/-! ### 3. Pure-`Int` Ideal Norm Reduction (`Cl(Z[√10]) = C_2`) -/

/-- Membership in the primitive 2-generator ideal `(a, b + √10)` of `Z[√10]`. -/
def InIdeal (a : Nat) (b : Int) (z : Z10) : Prop :=
  (a : Int) ∣ (z.a - b * z.b)

/-- No integer has square equal to `10`. -/
private theorem sq_ne_ten (r : Int) : r * r ≠ 10 := by
  intro h
  have hle : r.natAbs * r.natAbs = 10 := by
    have : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
    omega
  by_cases h4 : 4 ≤ r.natAbs
  · have := Nat.mul_le_mul h4 h4; omega
  · have : r.natAbs = 0 ∨ r.natAbs = 1 ∨ r.natAbs = 2 ∨ r.natAbs = 3 := by omega
    rcases this with h0 | h0 | h0 | h0 <;> rw [h0] at hle <;> omega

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

/-- **Core Elementary Class-Number-2 Theorem in `Z[√10]` (Zero Ideal Multiplication!)**:
    for every `a ≥ 1` and `b : Int` with `a ∣ b^2 - 10`, there exists `π ∈ Z[√10]` such that
    EITHER `(norm π).natAbs = a` and `π` divides every `z ∈ InIdeal a b`,
    OR `(norm π).natAbs = 2 * a` and `π` divides `2 * z` for every `z ∈ InIdeal a b`. -/
theorem inIdeal_gen : ∀ (a : Nat), 0 < a → ∀ (b : Int), (a : Int) ∣ (b * b - 10) →
    ∃ π : Z10,
      ((norm π).natAbs = a ∧ ∀ z : Z10, InIdeal a b z → Dvd π z) ∨
      ((norm π).natAbs = 2 * a ∧ ∀ z : Z10, InIdeal a b z → Dvd π (scale 2 z)) := by
  intro a; induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha b hb
    by_cases ha1 : a = 1
    · subst ha1
      refine ⟨1, Or.inl ⟨by decide, fun z _ => ⟨z, (one_mul z).symm⟩⟩⟩
    · by_cases ha2 : a = 2
      · subst ha2
        refine ⟨ofInt 2, Or.inr ⟨by decide, fun z _ => ⟨z, by z10_ring⟩⟩⟩
      · by_cases ha3 : a = 3
        · subst ha3
          have hb3 : b % 3 = 1 ∨ b % 3 = 2 := by
            rcases hb with ⟨k, hk⟩
            have hmod : (b * b - 10) % 3 = 0 := by rw [hk]; exact Int.mul_emod_right 3 k
            have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
            rcases hr with h0 | h1 | h2
            · exfalso
              have : (b * b) % 3 = 0 := by rw [Int.mul_emod, h0]; decide
              omega
            · exact Or.inl h1
            · exact Or.inr h2
          rcases hb3 with hb1 | hb2
          · -- b ≡ 1 (mod 3): π = 2 - √10, norm π = -6, |norm π| = 6 = 2 * 3
            refine ⟨⟨2, -1⟩, Or.inr ⟨by decide, fun z hz => ?_⟩⟩
            rw [dvd_iff_scale_dvd (by decide)]
            rcases hz with ⟨k, hk⟩
            have h3 : (3 : Int) ∣ (z.a - z.b) := by
              have hdiv : (3 : Int) ∣ (b - 1) := by rw [Int.dvd_iff_emod_eq_zero]; omega
              rcases hdiv with ⟨m, hm⟩
              refine ⟨k + m * z.b, ?_⟩; grind
            rcases h3 with ⟨q, hq⟩
            refine ⟨⟨-(2 * q + 4 * z.b), -(q + z.b)⟩, ?_⟩
            ext <;> simp only [HMul.hMul, Mul.mul, mul, conj, scale, norm] <;> grind
          · -- b ≡ 2 (mod 3): π = 2 + √10, norm π = -6, |norm π| = 6 = 2 * 3
            refine ⟨⟨2, 1⟩, Or.inr ⟨by decide, fun z hz => ?_⟩⟩
            rw [dvd_iff_scale_dvd (by decide)]
            rcases hz with ⟨k, hk⟩
            have h3 : (3 : Int) ∣ (z.a + z.b) := by
              have hdiv : (3 : Int) ∣ (b + 1) := by rw [Int.dvd_iff_emod_eq_zero]; omega
              rcases hdiv with ⟨m, hm⟩
              refine ⟨k + m * z.b, ?_⟩; grind
            rcases h3 with ⟨q, hq⟩
            refine ⟨⟨-(2 * q - 4 * z.b), q - z.b⟩, ?_⟩
            ext <;> simp only [HMul.hMul, Mul.mul, mul, conj, scale, norm] <;> grind
        · -- Inductive step: a ≥ 4
          have ha4 : 4 ≤ a := by omega
          rcases exists_centered_mod a ha b with ⟨r, hbr, hr_le⟩
          have hr_dvd : (a : Int) ∣ (r * r - 10) := by
            rcases hb with ⟨k, hk⟩
            rcases hbr with ⟨m, hm⟩
            refine ⟨k - m * (b + r), ?_⟩
            have : r = b - (a : Int) * m := by omega
            rw [this]; grind
          rcases hr_dvd with ⟨q, hq⟩
          let a' : Nat := q.natAbs
          have hq_ne0 : q ≠ 0 := by
            intro hq0; rw [hq0, Int.mul_zero] at hq
            exact sq_ne_ten r (by omega)
          have ha'_pos : 0 < a' := Nat.pos_of_ne_zero (by intro h; exact hq_ne0 (Int.natAbs_eq_zero.mp h))
          have ha'_lt : a' < a := by
            have habs : a * a' = (r * r - 10).natAbs := by
              have h1 := congrArg Int.natAbs hq
              rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
              exact h1.symm
            have hr2_le : 4 * (r.natAbs * r.natAbs) ≤ a * a := by
              have h1 := Nat.mul_le_mul hr_le hr_le
              grind
            have hr_sq : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
            by_cases ha7 : 7 ≤ a
            · by_cases h10 : r.natAbs * r.natAbs ≤ 10
              · have hdiff : (r * r - 10).natAbs ≤ 10 := by rw [← hr_sq]; omega
                have h49 : 49 ≤ a * a := Nat.mul_le_mul ha7 ha7
                have hmul : a * a' < a * a := by omega
                exact Nat.lt_of_mul_lt_mul_left hmul
              · have hdiff : (r * r - 10).natAbs ≤ r.natAbs * r.natAbs := by rw [← hr_sq]; omega
                have hmul : a * a' < a * a := by omega
                exact Nat.lt_of_mul_lt_mul_left hmul
            · -- a ∈ {4, 5, 6}: r.natAbs ≤ 3, so |r^2 - 10| ≤ 10 < 16 ≤ a^2!
              have hr3 : r.natAbs ≤ 3 := by omega
              have hr9 : r.natAbs * r.natAbs ≤ 9 := Nat.mul_le_mul hr3 hr3
              have h10 : (r * r - 10).natAbs ≤ 10 := by rw [← hr_sq]; omega
              have h16 : 16 ≤ a * a := Nat.mul_le_mul ha4 ha4
              have hmul : a * a' < a * a := by omega
              exact Nat.lt_of_mul_lt_mul_left hmul
          have ha'_dvd : (a' : Int) ∣ ((-r) * (-r) - 10) := by
            have hsign : (a' : Int) ∣ q := by
              rcases Int.natAbs_eq q with hpos | hneg
              · exact ⟨1, by omega⟩
              · exact ⟨-1, by omega⟩
            rcases hsign with ⟨s, hs⟩
            refine ⟨(a : Int) * s, ?_⟩
            have : (-r) * (-r) - 10 = r * r - 10 := by grind
            rw [this, hq, hs]; grind
          -- Helper: for any z ∈ InIdeal a b, z * (r - √10) = a * w with w ∈ InIdeal a' (-r)!
          let μ : Z10 := ⟨r, 1⟩
          have hnorm_μ : norm μ = (a : Int) * q := by unfold norm μ; exact hq
          have hpull : ∀ z : Z10, InIdeal a b z →
              ∃ w : Z10, z * conj μ = scale (a : Int) w ∧ InIdeal a' (-r) w := by
            intro z hz
            have hzr : (a : Int) ∣ (z.a - r * z.b) := by
              rcases hz with ⟨k, hk⟩; rcases hbr with ⟨m, hm⟩
              refine ⟨k + m * z.b, ?_⟩; grind
            rcases hzr with ⟨k, hk⟩
            let w : Z10 := ⟨r * k + q * z.b, -k⟩
            refine ⟨w, ?_, ?_⟩
            · ext <;> simp only [HMul.hMul, Mul.mul, mul, conj, scale, μ, w]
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
          -- Apply IH to (a', -r):
          rcases ih a' ha'_lt ha'_pos (-r) ha'_dvd with ⟨π', ⟨hnp', hdiv'⟩ | ⟨hnp', hdiv'⟩⟩
          · -- Subcase 1: |norm π'| = a' and π' ∣ w for all w ∈ InIdeal a' (-r)
            have hμ_in : InIdeal a' (-r) (conj μ) := by
              rcases hpull (ofInt a) ⟨1, by simp [ofInt]⟩ with ⟨w, hw, hwin⟩
              have heq : conj μ = w := by
                apply scale_cancel (by omega : (a : Int) ≠ 0)
                have h1 : ofInt a * conj μ = scale (a : Int) (conj μ) := by z10_ring
                rw [← h1, hw]
              rwa [heq]
            rcases hdiv' (conj μ) hμ_in with ⟨τ, hτ⟩
            have hnp'_ne0 : norm π' ≠ 0 := by intro h0; rw [h0] at hnp'; omega
            have hnτ : (norm τ).natAbs = a := by
              have h1 := congrArg (fun x => (norm x).natAbs) hτ
              rw [norm_conj, hnorm_μ, norm_mul, Int.natAbs_mul, Int.natAbs_mul,
                  Int.natAbs_natCast, hnp'] at h1
              exact Nat.eq_of_mul_eq_mul_left ha'_pos (by rw [Nat.mul_comm] at h1; exact h1.symm)
            have hnτ_ne0 : norm τ ≠ 0 := by intro h0; rw [h0] at hnτ; omega
            refine ⟨conj τ, Or.inl ⟨by rw [norm_conj]; exact hnτ, fun z hz => ?_⟩⟩
            rcases hpull z hz with ⟨w, hw, hwin⟩
            rcases hdiv' w hwin with ⟨w', hw'⟩
            have hzt : z * τ = scale (a : Int) w' := by
              apply mul_left_cancel_of_norm_ne_zero hnp'_ne0
              calc π' * (z * τ) = z * (π' * τ) := by z10_ring
                _ = z * conj μ := by rw [← hτ]
                _ = scale (a : Int) (π' * w') := by rw [hw, hw']
                _ = π' * scale (a : Int) w' := by rw [scale_mul_right]
            have hsign_τ : norm τ = (a : Int) ∨ norm τ = -(a : Int) := by
              rcases Int.natAbs_eq (norm τ) with hpos | hneg
              · left; omega
              · right; omega
            rcases hsign_τ with hpos | hneg
            · refine ⟨w', ?_⟩
              apply scale_cancel (by omega : (a : Int) ≠ 0)
              calc scale (a : Int) z = z * scale (norm τ) 1 := by rw [hpos, scale_mul_right, mul_one]
                _ = (z * τ) * conj τ := by rw [← mul_conj, mul_assoc]
                _ = scale (a : Int) w' * conj τ := by rw [hzt]
                _ = scale (a : Int) (conj τ * w') := by rw [scale_mul_left, mul_comm]
            · refine ⟨-w', ?_⟩
              apply scale_cancel (by omega : (a : Int) ≠ 0)
              calc scale (a : Int) z = scale (-1) (z * scale (norm τ) 1) := by
                    rw [hneg, scale_mul_right, mul_one, scale_scale]; congr 1; omega
                _ = scale (-1) ((z * τ) * conj τ) := by rw [← mul_conj, mul_assoc]
                _ = scale (-1) (scale (a : Int) w' * conj τ) := by rw [hzt]
                _ = scale (a : Int) (conj τ * (-w')) := by z10_ring
          · -- Subcase 2: |norm π'| = 2 * a' and π' ∣ 2 * w for all w ∈ InIdeal a' (-r)
            have hμ_in : InIdeal a' (-r) (conj μ) := by
              rcases hpull (ofInt a) ⟨1, by simp [ofInt]⟩ with ⟨w, hw, hwin⟩
              have heq : conj μ = w := by
                apply scale_cancel (by omega : (a : Int) ≠ 0)
                have h1 : ofInt a * conj μ = scale (a : Int) (conj μ) := by z10_ring
                rw [← h1, hw]
              rwa [heq]
            rcases hdiv' (conj μ) hμ_in with ⟨τ, hτ⟩
            have hnp'_ne0 : norm π' ≠ 0 := by intro h0; rw [h0] at hnp'; omega
            have hnτ : (norm τ).natAbs = 2 * a := by
              have h1 := congrArg (fun x => (norm x).natAbs) hτ
              rw [norm_scale, norm_conj, hnorm_μ, norm_mul,
                  Int.natAbs_mul (2 * 2), Int.natAbs_mul (a : Int),
                  Int.natAbs_mul (norm π'), Int.natAbs_natCast, hnp'] at h1
              have h4 : ((2 * 2 : Int).natAbs) = 4 := by decide
              rw [h4] at h1
              have hmul : (2 * a') * (2 * a) = (2 * a') * (norm τ).natAbs := by
                have : 4 * (a * a') = (2 * a') * (2 * a) := by grind
                rw [← this]; exact h1
              exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * a') hmul).symm
            refine ⟨conj τ, Or.inr ⟨by rw [norm_conj]; exact hnτ, fun z hz => ?_⟩⟩
            rcases hpull z hz with ⟨w, hw, hwin⟩
            rcases hdiv' w hwin with ⟨w', hw'⟩
            have hzt : z * τ = scale (a : Int) w' := by
              apply mul_left_cancel_of_norm_ne_zero hnp'_ne0
              calc π' * (z * τ) = z * (π' * τ) := by z10_ring
                _ = z * scale 2 (conj μ) := by rw [← hτ]
                _ = scale 2 (z * conj μ) := by rw [scale_mul_right]
                _ = scale (a : Int) (scale 2 w) := by rw [hw, scale_scale, scale_scale]; congr 1; omega
                _ = scale (a : Int) (π' * w') := by rw [hw']
                _ = π' * scale (a : Int) w' := by rw [scale_mul_right]
            have hsign_τ : norm τ = 2 * (a : Int) ∨ norm τ = -(2 * (a : Int)) := by
              rcases Int.natAbs_eq (norm τ) with hpos | hneg
              · left; omega
              · right; omega
            rcases hsign_τ with hpos | hneg
            · refine ⟨w', ?_⟩
              apply scale_cancel (by omega : (a : Int) ≠ 0)
              calc scale (a : Int) (scale 2 z) = z * scale (norm τ) 1 := by
                    rw [hpos, scale_scale, scale_mul_right, mul_one]; congr 1; omega
                _ = (z * τ) * conj τ := by rw [← mul_conj, mul_assoc]
                _ = scale (a : Int) w' * conj τ := by rw [hzt]
                _ = scale (a : Int) (conj τ * w') := by rw [scale_mul_left, mul_comm]
            · refine ⟨-w', ?_⟩
              apply scale_cancel (by omega : (a : Int) ≠ 0)
              calc scale (a : Int) (scale 2 z) = scale (-1) (z * scale (norm τ) 1) := by
                    rw [hneg, scale_scale, scale_mul_right, mul_one, scale_scale]; congr 1; omega
                _ = scale (-1) ((z * τ) * conj τ) := by rw [← mul_conj, mul_assoc]
                _ = scale (-1) (scale (a : Int) w' * conj τ) := by rw [hzt]
                _ = scale (a : Int) (conj τ * (-w')) := by z10_ring

/-! ### 4. Pure-`Int` Unit Descent Mod Cubes in `Z[√10]` -/

inductive UnitCoset where
  | one
  | eps
  | eps2
  deriving DecidableEq

def UnitCoset.toZ10 : UnitCoset → Z10
  | .one => 1
  | .eps => Z10.eps
  | .eps2 => Z10.eps * Z10.eps

private theorem unit_abs_eq {u : Z10} (hu : norm u = 1 ∨ norm u = -1) :
    u.a * u.a = 10 * (u.b * u.b) + 1 ∨ u.a * u.a = 10 * (u.b * u.b) - 1 := by
  unfold norm at hu
  rcases hu with h | h
  · left; omega
  · right; omega

private theorem unit_b_zero {u : Z10} (hu : norm u = 1 ∨ norm u = -1) (hb : u.b = 0) :
    u = 1 ∨ u = -1 := by
  unfold norm at hu; rw [hb] at hu
  have hsq : u.a * u.a = 1 := by
    rcases hu with h | h
    · omega
    · have : 0 ≤ u.a * u.a := by
        have := Int.natAbs_mul_self (a := u.a); omega
      omega
  have ha1 : u.a.natAbs * u.a.natAbs = 1 := by
    have : ((u.a.natAbs * u.a.natAbs : Nat) : Int) = u.a * u.a := Int.natAbs_mul_self
    omega
  have ha : u.a.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right ha1
  have hcases : u.a = 1 ∨ u.a = -1 := by omega
  rcases hcases with h1 | h1
  · left; ext <;> simp only [OfNat.ofNat, one, h1, hb]
  · right; ext <;> simp only [Neg.neg, neg, OfNat.ofNat, one, h1, hb]; rfl

private theorem unit_pos_descent {u : Z10} (hu : norm u = 1 ∨ norm u = -1)
    (ha : 0 < u.a) (hb : 0 < u.b) :
    (u * epsInv).b.natAbs < u.b.natAbs := by
  -- (u * (-3 + √10)).b = u.a - 3 * u.b.
  -- Since u.a^2 = 10 * u.b^2 ± 1 and u.b ≥ 1, we have 3 * u.b ≤ u.a < 4 * u.b!
  have hsq := unit_abs_eq hu
  have hlow : 3 * u.b ≤ u.a := by
    by_cases h : 3 * u.b ≤ u.a
    · exact h
    · exfalso
      have hlt : u.a ≤ 3 * u.b - 1 := by omega
      have hmul : u.a * u.a ≤ (3 * u.b - 1) * (3 * u.b - 1) :=
        Int.mul_le_mul hlt hlt (by omega) (by omega)
      have hdiff : (3 * u.b - 1) * (3 * u.b - 1) = 9 * (u.b * u.b) - 6 * u.b + 1 := by grind
      have hb2 : 1 ≤ u.b * u.b := Int.mul_le_mul hb hb (by decide) (by omega)
      rcases hsq with hs | hs <;> omega
  have hhigh : u.a < 4 * u.b := by
    by_cases h : u.a < 4 * u.b
    · exact h
    · exfalso
      have hge : 4 * u.b ≤ u.a := by omega
      have hmul : (4 * u.b) * (4 * u.b) ≤ u.a * u.a :=
        Int.mul_le_mul hge hge (by omega) (by omega)
      have h16 : (4 * u.b) * (4 * u.b) = 16 * (u.b * u.b) := by grind
      have hb2 : 1 ≤ u.b * u.b := Int.mul_le_mul hb hb (by decide) (by omega)
      rcases hsq with hs | hs <;> omega
  have hb_eq : (u * epsInv).b = u.a - 3 * u.b := by
    simp only [HMul.hMul, Mul.mul, mul, epsInv]; grind
  rw [hb_eq]; omega

private theorem unit_mod_cubes_aux : ∀ (B : Nat) (u : Z10), u.b.natAbs = B →
    (norm u = 1 ∨ norm u = -1) →
    ∃ (c : UnitCoset) (w : Z10), u = c.toZ10 * w ^ 3 := by
  intro B; induction B using Nat.strongRecOn with
  | ind B ih =>
    intro u hB hu
    by_cases hb0 : u.b = 0
    · rcases unit_b_zero hu hb0 with rfl | rfl
      · exact ⟨.one, 1, by decide⟩
      · exact ⟨.one, -1, by decide⟩
    · by_cases ha_neg : u.a < 0
      · have hneg_u : norm (-u) = 1 ∨ norm (-u) = -1 := by rwa [norm_neg]
        have hneg_b : (-u).b.natAbs = B := by
          have : (-u).b = -u.b := rfl
          rw [this, Int.natAbs_neg, hB]
        -- Recurse on -u (which has (-u).a > 0) — wait, same B! So handle sign directly:
        by_cases hb_pos : 0 < (-u).b
        · have hlt : ((-u) * epsInv).b.natAbs < B := by
            rw [← hneg_b]; exact unit_pos_descent hneg_u (by show 0 < -u.a; omega) hb_pos
          have hn' : norm ((-u) * epsInv) = 1 ∨ norm ((-u) * epsInv) = -1 := by
            rw [norm_mul, norm_epsInv]
            rcases hneg_u with h | h
            · right; omega
            · left; omega
          rcases ih _ hlt ((-u) * epsInv) rfl hn' with ⟨c, w, hw⟩
          have hu_eq : u = -(eps * ((-u) * epsInv)) := by
            calc u = -(-u) := by z10_ring
              _ = -((-u) * (epsInv * eps)) := by rw [epsInv_mul, mul_one]
              _ = -(eps * ((-u) * epsInv)) := by z10_ring
          rw [hu_eq, hw]
          cases c with
          | one => exact ⟨.eps, -w, by simp [UnitCoset.toZ10, neg_cube]; z10_ring⟩
          | eps => exact ⟨.eps2, -w, by simp [UnitCoset.toZ10, neg_cube]; z10_ring⟩
          | eps2 =>
            refine ⟨.one, -(eps * w), ?_⟩
            simp only [UnitCoset.toZ10, cube_eq]; z10_ring
        · have hb_neg : 0 < u.b := by show 0 < u.b; have : (-u).b = -u.b := rfl; omega
          have hconj_u : norm (conj (-u)) = 1 ∨ norm (conj (-u)) = -1 := by rwa [norm_conj]
          have hcb_eq : (conj (-u)).b = u.b := by
            change -(-u.b) = u.b; omega
          have hlt : (conj (-u) * epsInv).b.natAbs < B := by
            have hcb : (conj (-u)).b.natAbs = B := by rw [hcb_eq, hB]
            rw [← hcb]
            exact unit_pos_descent hconj_u (by show 0 < -u.a; omega) (by rw [hcb_eq]; exact hb_neg)
          have hn' : norm (conj (-u) * epsInv) = 1 ∨ norm (conj (-u) * epsInv) = -1 := by
            rw [norm_mul, norm_epsInv]
            rcases hconj_u with h | h
            · right; omega
            · left; omega
          rcases ih _ hlt (conj (-u) * epsInv) rfl hn' with ⟨c, w, hw⟩
          -- conj(-u) = c * w^3 * eps ⇒ -u = conj(c) * conj(w)^3 * conj(eps)
          -- Note conj(eps) = -epsInv, so u = -conj(c) * conj(w)^3 * (-epsInv) = conj(c) * epsInv * conj(w)^3
          have hcu : conj (-u) = eps * (c.toZ10 * w ^ 3) := by
            calc conj (-u) = conj (-u) * (epsInv * eps) := by rw [epsInv_mul, mul_one]
              _ = eps * (conj (-u) * epsInv) := by z10_ring
              _ = eps * (c.toZ10 * w ^ 3) := by rw [hw]
          have hu_eq : u = -(conj (eps * (c.toZ10 * w ^ 3))) := by
            have h1 := congrArg conj hcu
            rw [conj_conj] at h1
            calc u = -(-u) := by z10_ring
              _ = -(conj (eps * (c.toZ10 * w ^ 3))) := by rw [h1]
          rw [hu_eq]
          cases c with
          | one =>
            refine ⟨.eps2, epsInv * conj w, ?_⟩
            simp only [UnitCoset.toZ10, cube_eq, conj_mul]
            z10_ring
          | eps =>
            refine ⟨.eps, -(epsInv * conj w), ?_⟩
            simp only [UnitCoset.toZ10, cube_eq, conj_mul]
            z10_ring
          | eps2 =>
            refine ⟨.one, epsInv * conj w, ?_⟩
            simp only [UnitCoset.toZ10, cube_eq, conj_mul]
            z10_ring
      · -- u.a ≥ 0; since u.b ≠ 0, u.a^2 = 10*u.b^2 ± 1 ≥ 9, so u.a > 0
        have ha_pos : 0 < u.a := by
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
        · have hlt : (u * epsInv).b.natAbs < B := by
            rw [← hB]; exact unit_pos_descent hu ha_pos hb_pos
          have hn' : norm (u * epsInv) = 1 ∨ norm (u * epsInv) = -1 := by
            rw [norm_mul, norm_epsInv]
            rcases hu with h | h
            · right; omega
            · left; omega
          rcases ih _ hlt (u * epsInv) rfl hn' with ⟨c, w, hw⟩
          have hu_eq : u = eps * (u * epsInv) := by
            calc u = u * (epsInv * eps) := by rw [epsInv_mul, mul_one]
              _ = eps * (u * epsInv) := by z10_ring
          rw [hu_eq, hw]
          cases c with
          | one => exact ⟨.eps, w, by simp [UnitCoset.toZ10]; z10_ring⟩
          | eps => exact ⟨.eps2, w, by simp [UnitCoset.toZ10]; z10_ring⟩
          | eps2 =>
            refine ⟨.one, eps * w, ?_⟩
            simp only [UnitCoset.toZ10, cube_eq]; z10_ring
        · have hb_neg : 0 < (conj u).b := by show 0 < -u.b; omega
          have hconj_u : norm (conj u) = 1 ∨ norm (conj u) = -1 := by rwa [norm_conj]
          have hcb : (conj u).b.natAbs = B := by
            show (-u.b).natAbs = B; rw [Int.natAbs_neg, hB]
          have hlt : (conj u * epsInv).b.natAbs < B := by
            rw [← hcb]; exact unit_pos_descent hconj_u ha_pos hb_neg
          have hn' : norm (conj u * epsInv) = 1 ∨ norm (conj u * epsInv) = -1 := by
            rw [norm_mul, norm_epsInv]
            rcases hconj_u with h | h
            · right; omega
            · left; omega
          rcases ih _ hlt (conj u * epsInv) rfl hn' with ⟨c, w, hw⟩
          have hcu : conj u = eps * (c.toZ10 * w ^ 3) := by
            calc conj u = conj u * (epsInv * eps) := by rw [epsInv_mul, mul_one]
              _ = eps * (conj u * epsInv) := by z10_ring
              _ = eps * (c.toZ10 * w ^ 3) := by rw [hw]
          have hu_eq : u = conj (eps * (c.toZ10 * w ^ 3)) := by
            have h1 := congrArg conj hcu; rw [conj_conj] at h1; exact h1
          rw [hu_eq]
          cases c with
          | one =>
            refine ⟨.eps2, -(epsInv * conj w), ?_⟩
            simp only [UnitCoset.toZ10, cube_eq, conj_mul]
            z10_ring
          | eps =>
            refine ⟨.eps, epsInv * conj w, ?_⟩
            simp only [UnitCoset.toZ10, cube_eq, conj_mul]
            z10_ring
          | eps2 =>
            refine ⟨.one, -(epsInv * conj w), ?_⟩
            simp only [UnitCoset.toZ10, cube_eq, conj_mul]
            z10_ring

theorem unit_mod_cubes (u : Z10) (hu : norm u = 1 ∨ norm u = -1) :
    ∃ (c : UnitCoset) (w : Z10), u = c.toZ10 * w ^ 3 :=
  unit_mod_cubes_aux u.b.natAbs u rfl hu

/-! ### 5. Unconditional Proof of `Z10CubeDescent` -/

/-- **Unconditional `Z10CubeDescent` (closes Entry 058's sole remaining gap!)**:
    for every integer solution of `X^2 - 10 = 5 a^3` with `a` odd and `5 ∤ a`,
    there exist `c ∈ {1, ε, ε^2}` and `m, n : Int` such that
    `5 * (X + √10) = c * (m + n √10)^3`. -/
theorem z10_cube_descent {a X : Int} (ha_odd : a % 2 = 1) (_ha5 : ¬ (5 : Int) ∣ a)
    (heq : X ^ 2 - 10 = 5 * a ^ 3) :
    ∃ (c : UnitCoset) (m n : Int),
      scale 5 ⟨X, 1⟩ = c.toZ10 * (⟨m, n⟩ : Z10) ^ 3 := by
  have ha_ne0 : a ≠ 0 := by intro h0; rw [h0] at ha_odd; exact absurd ha_odd (by decide)
  let N : Nat := a.natAbs
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (by intro h; exact ha_ne0 (Int.natAbs_eq_zero.mp h))
  have hN_dvd_a : (N : Int) ∣ a := by
    rcases Int.natAbs_eq a with hpos | hneg
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
  have ha_sign : a = (N : Int) ∨ a = -(N : Int) := by
    rcases Int.natAbs_eq a with hpos | hneg
    · left; omega
    · right; omega
  have hN_dvd_X2 : (N : Int) ∣ (X * X - 10) := by
    rcases hN_dvd_a with ⟨s, hs⟩
    refine ⟨5 * s * a * a, ?_⟩
    have hpow : X ^ 2 = X * X := by simp [Int.pow_succ, Int.pow_zero]
    have hpow3 : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
    rw [hpow, hpow3] at heq
    rw [heq, hs]; grind
  let β : Z10 := ⟨X, 1⟩
  have hnorm_β : norm β = 5 * a * a * a := by
    unfold norm β
    have hpow : X ^ 2 = X * X := by simp [Int.pow_succ, Int.pow_zero]
    have hpow3 : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
    rw [hpow, hpow3] at heq; grind
  have hβ_in : InIdeal N X β := ⟨0, by simp [β]⟩
  -- Helper: if (k : Int) * (z * conj β) is divisible by N in its b-coord, then InIdeal N X z!
  have hconj_β_b : ∀ z : Z10, (z * conj β).b = -(z.a - X * z.b) := by
    intro z; simp only [HMul.hMul, Mul.mul, mul, conj, β]; grind
  rcases inIdeal_gen N hN_pos X hN_dvd_X2 with ⟨π, ⟨hnπ, hdiv⟩ | ⟨hnπ, hdiv⟩⟩
  · -- Case 1: |norm π| = N → β = π^3 * β_3 with |norm β_3| = 5, IMPOSSIBLE!
    exfalso
    have hnπ_sign : norm π = a ∨ norm π = -a := by
      rcases Int.natAbs_eq (norm π) with hp | hn <;> rcases ha_sign with ha | ha
      · left; omega
      · right; omega
      · right; omega
      · left; omega
    rcases hdiv β hβ_in with ⟨β1, hβ1⟩
    have hβ1_in : InIdeal N X β1 := by
      have hmul : norm π * (β1 * conj β).b = (5 * a * a * a) * (conj π).b := by
        have h1 : conj π * (β * conj β) = conj π * ((π * β1) * conj β) := by rw [← hβ1]
        rw [mul_conj, scale_mul_right, mul_one, hnorm_β] at h1
        have h2 : conj π * ((π * β1) * conj β) = scale (norm π) (β1 * conj β) := by
          calc conj π * ((π * β1) * conj β) = (conj π * π) * (β1 * conj β) := by z10_ring
            _ = scale (norm π) 1 * (β1 * conj β) := by rw [conj_mul_self]
            _ = scale (norm π) (β1 * conj β) := by rw [scale_mul_left, one_mul]
        rw [h2] at h1
        exact (congrArg Z10.b h1).symm
      rw [hconj_β_b] at hmul
      rcases hN_dvd_a with ⟨s, hs⟩
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at hmul
        have hEq : -(β1.a - X * β1.b) = 5 * a * a * (conj π).b :=
          Int.eq_of_mul_eq_mul_left ha_ne0 (by grind)
        exact ⟨-5 * s * a * (conj π).b, by rw [hs] at hEq; grind⟩
      · rw [hneg] at hmul
        have hEq : -(β1.a - X * β1.b) = -(5 * a * a * (conj π).b) :=
          Int.eq_of_mul_eq_mul_left ha_ne0 (by grind)
        exact ⟨5 * s * a * (conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β1 hβ1_in with ⟨β2, hβ2⟩
    have hβ2_in : InIdeal N X β2 := by
      have hmul : (norm π * norm π) * (β2 * conj β).b = (5 * a * a * a) * (conj π * conj π).b := by
        have h1 : (conj π * conj π) * (β * conj β) = (conj π * conj π) * ((π * (π * β2)) * conj β) := by
          rw [← hβ2, ← hβ1]
        rw [mul_conj, scale_mul_right, mul_one, hnorm_β] at h1
        have h2 : (conj π * conj π) * ((π * (π * β2)) * conj β) =
            scale (norm π * norm π) (β2 * conj β) := by
          calc (conj π * conj π) * ((π * (π * β2)) * conj β)
              = (conj π * π) * ((conj π * π) * (β2 * conj β)) := by z10_ring
            _ = scale (norm π) 1 * (scale (norm π) 1 * (β2 * conj β)) := by rw [conj_mul_self]
            _ = scale (norm π * norm π) (β2 * conj β) := by
                rw [scale_mul_left, one_mul, scale_mul_left, one_mul, scale_scale]
        rw [h2] at h1
        exact (congrArg Z10.b h1).symm
      rw [hconj_β_b] at hmul
      have hsq : norm π * norm π = a * a := by rcases hnπ_sign with h | h <;> rw [h] <;> grind
      rw [hsq] at hmul
      have ha2_ne0 : a * a ≠ 0 := Int.mul_ne_zero ha_ne0 ha_ne0
      have hEq : -(β2.a - X * β2.b) = 5 * a * (conj π * conj π).b :=
        Int.eq_of_mul_eq_mul_left ha2_ne0 (by grind)
      rcases hN_dvd_a with ⟨s, hs⟩
      exact ⟨-5 * s * (conj π * conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β2 hβ2_in with ⟨β3, hβ3⟩
    have hβ_eq : β = π * (π * (π * β3)) := by rw [hβ1, hβ2, hβ3]
    have hnorm3 : norm β3 = 5 ∨ norm β3 = -5 := by
      have h1 := congrArg norm hβ_eq
      rw [hnorm_β, norm_mul, norm_mul, norm_mul] at h1
      have ha3_ne0 : a * a * a ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero ha_ne0 ha_ne0) ha_ne0
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at h1
        left; exact (Int.eq_of_mul_eq_mul_left ha3_ne0 (by grind)).symm
      · rw [hneg] at h1
        right; exact (Int.eq_of_mul_eq_mul_left ha3_ne0 (by grind)).symm
    rcases hnorm3 with h5 | hm5
    · exact (norm_ne_pm_five β3).1 h5
    · exact (norm_ne_pm_five β3).2 hm5
  · -- Case 2: |norm π| = 2 * N → 4 * β = π^3 * β_4 with |norm β_4| = 10 → 5 * β = u * γ^3!
    have hnπ_sign : norm π = 2 * a ∨ norm π = -(2 * a) := by
      rcases Int.natAbs_eq (norm π) with hp | hn <;> rcases ha_sign with ha | ha
      · left; omega
      · right; omega
      · right; omega
      · left; omega
    rcases hdiv β hβ_in with ⟨β1, hβ1⟩
    have hβ1_in : InIdeal N X β1 := by
      have hmul : norm π * (β1 * conj β).b = 2 * (5 * a * a * a) * (conj π).b := by
        have h1 : conj π * (scale 2 β * conj β) = conj π * ((π * β1) * conj β) := by rw [← hβ1]
        rw [scale_mul_left, mul_conj, scale_scale, scale_mul_right, mul_one, hnorm_β] at h1
        have h2 : conj π * ((π * β1) * conj β) = scale (norm π) (β1 * conj β) := by
          calc conj π * ((π * β1) * conj β) = (conj π * π) * (β1 * conj β) := by z10_ring
            _ = scale (norm π) 1 * (β1 * conj β) := by rw [conj_mul_self]
            _ = scale (norm π) (β1 * conj β) := by rw [scale_mul_left, one_mul]
        rw [h2] at h1
        exact (congrArg Z10.b h1).symm
      rw [hconj_β_b] at hmul
      have h2a_ne0 : 2 * a ≠ 0 := by omega
      rcases hN_dvd_a with ⟨s, hs⟩
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at hmul
        have hEq : -(β1.a - X * β1.b) = 5 * a * a * (conj π).b :=
          Int.eq_of_mul_eq_mul_left h2a_ne0 (by grind)
        exact ⟨-5 * s * a * (conj π).b, by rw [hs] at hEq; grind⟩
      · rw [hneg] at hmul
        have hEq : -(β1.a - X * β1.b) = -(5 * a * a * (conj π).b) :=
          Int.eq_of_mul_eq_mul_left h2a_ne0 (by grind)
        exact ⟨5 * s * a * (conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β1 hβ1_in with ⟨β2, hβ2⟩
    have hβ2_in : InIdeal N X β2 := by
      have hmul : (norm π * norm π) * (β2 * conj β).b = 4 * (5 * a * a * a) * (conj π * conj π).b := by
        have h1 : (conj π * conj π) * (scale 4 β * conj β) =
            (conj π * conj π) * ((π * (π * β2)) * conj β) := by
          have h4β : scale 4 β = π * (π * β2) := by
            calc scale 4 β = scale 2 (scale 2 β) := by rw [scale_scale]; rfl
              _ = scale 2 (π * β1) := by rw [hβ1]
              _ = π * scale 2 β1 := by rw [scale_mul_right]
              _ = π * (π * β2) := by rw [hβ2]
          rw [h4β]
        rw [scale_mul_left, mul_conj, scale_scale, scale_mul_right, mul_one, hnorm_β] at h1
        have h2 : (conj π * conj π) * ((π * (π * β2)) * conj β) =
            scale (norm π * norm π) (β2 * conj β) := by
          calc (conj π * conj π) * ((π * (π * β2)) * conj β)
              = (conj π * π) * ((conj π * π) * (β2 * conj β)) := by z10_ring
            _ = scale (norm π) 1 * (scale (norm π) 1 * (β2 * conj β)) := by rw [conj_mul_self]
            _ = scale (norm π * norm π) (β2 * conj β) := by
                rw [scale_mul_left, one_mul, scale_mul_left, one_mul, scale_scale]
        rw [h2] at h1
        exact (congrArg Z10.b h1).symm
      rw [hconj_β_b] at hmul
      have hsq : norm π * norm π = 4 * a * a := by rcases hnπ_sign with h | h <;> rw [h] <;> grind
      rw [hsq] at hmul
      have h4a2_ne0 : 4 * a * a ≠ 0 :=
        Int.mul_ne_zero (Int.mul_ne_zero (by decide) ha_ne0) ha_ne0
      have hEq : -(β2.a - X * β2.b) = 5 * a * (conj π * conj π).b :=
        Int.eq_of_mul_eq_mul_left h4a2_ne0 (by grind)
      rcases hN_dvd_a with ⟨s, hs⟩
      exact ⟨-5 * s * (conj π * conj π).b, by rw [hs] at hEq; grind⟩
    rcases hdiv β2 hβ2_in with ⟨β3, hβ3⟩
    have h8β : scale 8 β = π ^ 3 * β3 := by
      calc scale 8 β = scale 2 (scale 2 (scale 2 β)) := by rw [scale_scale, scale_scale]; rfl
        _ = scale 2 (scale 2 (π * β1)) := by rw [hβ1]
        _ = scale 2 (π * scale 2 β1) := by rw [scale_mul_right]
        _ = scale 2 (π * (π * β2)) := by rw [hβ2]
        _ = π * (π * scale 2 β2) := by rw [scale_mul_right, scale_mul_right]
        _ = π * (π * (π * β3)) := by rw [hβ3]
        _ = π ^ 3 * β3 := by rw [cube_eq]; z10_ring
    have hnorm3 : norm β3 = 40 ∨ norm β3 = -40 := by
      have h1 := congrArg norm h8β
      rw [norm_scale, hnorm_β, norm_mul, norm_cube] at h1
      have h8a3_ne0 : 8 * (a * a * a) ≠ 0 := by
        have := Int.mul_ne_zero (Int.mul_ne_zero ha_ne0 ha_ne0) ha_ne0; omega
      rcases hnπ_sign with hpos | hneg
      · rw [hpos] at h1
        left; exact (Int.eq_of_mul_eq_mul_left h8a3_ne0 (by grind)).symm
      · rw [hneg] at h1
        right; exact (Int.eq_of_mul_eq_mul_left h8a3_ne0 (by grind)).symm
    rcases two_dvd_of_norm_pm_forty hnorm3 with ⟨β4, hβ3_eq, hnorm4⟩
    rcases eq_sqrt10_mul_unit_of_norm_pm_ten hnorm4 with ⟨u, hβ4_eq, hnorm_u⟩
    -- 4 * β = π^3 * √10 * u ⇒ 40 * β = (π * √10)^3 * u!
    have h4β : scale 4 β = π ^ 3 * (sqrt10 * u) := by
      apply scale_cancel (by decide : (2 : Int) ≠ 0)
      calc scale 2 (scale 4 β) = scale 8 β := by rw [scale_scale]; rfl
        _ = π ^ 3 * scale 2 β4 := by rw [h8β, hβ3_eq]
        _ = scale 2 (π ^ 3 * (sqrt10 * u)) := by rw [hβ4_eq, scale_mul_right]
    have h2_π : (2 : Int) ∣ norm π := by
      rcases hnπ_sign with h | h
      · exact ⟨a, h⟩
      · exact ⟨-a, by omega⟩
    have h2_s10 : (2 : Int) ∣ norm sqrt10 := ⟨-5, by decide⟩
    rcases two_dvd_mul_of_even_norm h2_π h2_s10 with ⟨γ, hγ⟩
    have h5β : scale 5 β = u * γ ^ 3 := by
      apply scale_cancel (by decide : (8 : Int) ≠ 0)
      have hs10_cube : sqrt10 ^ 3 = scale 10 sqrt10 := by decide
      calc scale 8 (scale 5 β) = scale 10 (scale 4 β) := by rw [scale_scale, scale_scale]; rfl
        _ = scale 10 (π ^ 3 * (sqrt10 * u)) := by rw [h4β]
        _ = π ^ 3 * (scale 10 sqrt10 * u) := by rw [← scale_mul_right, ← scale_mul_left]
        _ = π ^ 3 * (sqrt10 ^ 3 * u) := by rw [← hs10_cube]
        _ = (π * sqrt10) ^ 3 * u := by rw [mul_cube]; z10_ring
        _ = (scale 2 γ) ^ 3 * u := by rw [hγ]
        _ = scale 8 (u * γ ^ 3) := by rw [scale_cube, scale_mul_left, mul_comm]; rfl
    rcases unit_mod_cubes u hnorm_u with ⟨c, w, hu_eq⟩
    refine ⟨c, (w * γ).a, (w * γ).b, ?_⟩
    rw [h5β, hu_eq, mul_assoc, ← mul_cube]

/-! ### 6. Mod-9 Obstructions & Unconditional Theorem `125 t^2 ≠ a^3 + 2` -/

private theorem cube_mod3 (x : Int) : x * x * x % 3 = x % 3 := by
  have hr : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hr with h | h | h <;> (rw [Int.mul_emod (x * x) x, Int.mul_emod x x, h]; decide)

private theorem cube_mod9 (x : Int) : x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have hpow : x ^ 3 = x * x * x := by simp [Int.pow_succ, Int.pow_zero]
  rw [hpow]
  have hr : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨
      x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  rcases hr with h | h | h | h | h | h | h | h | h <;>
    (rw [Int.mul_emod (x * x) x, Int.mul_emod x x, h]; decide)

theorem u1_branch_impossible (m n : Int) (h : 3 * m ^ 2 * n + 10 * n ^ 3 = 5) : False := by
  have h5 : (3 * m ^ 2 * n + 10 * n ^ 3) % 3 = 5 % 3 := congrArg (· % 3) h
  have hmod : (n ^ 3) % 3 = 2 := by
    have : 3 * m ^ 2 * n + 10 * n ^ 3 = 3 * (m ^ 2 * n + 3 * n ^ 3) + n ^ 3 := by grind
    rw [this, Int.mul_add_emod_self_left] at h5
    exact h5
  have hpow : n ^ 3 = n * n * n := by simp [Int.pow_succ, Int.pow_zero]
  rw [hpow, cube_mod3] at hmod
  have hn5 : (5 : Int) ∣ n := by
    have : n ∣ (3 * m ^ 2 * n + 10 * n ^ 3) := ⟨3 * m ^ 2 + 10 * n ^ 2, by simp [Int.pow_succ, Int.pow_zero]; grind⟩
    rw [h] at this
    have hnat : n.natAbs ∣ 5 := Int.natAbs_dvd_natAbs.mpr this
    have hle : n.natAbs ≤ 5 := Nat.le_of_dvd (by decide) hnat
    have hcases : n = -5 ∨ n = -1 ∨ n = 1 ∨ n = 5 := by
      have : n.natAbs = 1 ∨ n.natAbs = 5 := by
        have : n.natAbs = 0 ∨ n.natAbs = 1 ∨ n.natAbs = 2 ∨ n.natAbs = 3 ∨ n.natAbs = 4 ∨ n.natAbs = 5 := by omega
        rcases this with h0 | h1 | h2 | h3 | h4 | h5'
        · rw [h0] at hnat; exact absurd hnat (by decide)
        · exact Or.inl h1
        · rw [h2] at hnat; exact absurd hnat (by decide)
        · rw [h3] at hnat; exact absurd hnat (by decide)
        · rw [h4] at hnat; exact absurd hnat (by decide)
        · exact Or.inr h5'
      omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨-1, by decide⟩
    · exfalso
      have hm2 : 0 ≤ m ^ 2 := by
        have : m ^ 2 = m * m := by simp [Int.pow_succ, Int.pow_zero]
        rw [this]; have := Int.natAbs_mul_self (a := m); omega
      omega
    · exfalso
      have hm2 : 0 ≤ m ^ 2 := by
        have : m ^ 2 = m * m := by simp [Int.pow_succ, Int.pow_zero]
        rw [this]; have := Int.natAbs_mul_self (a := m); omega
      omega
    · exact ⟨1, by decide⟩
  rcases hn5 with ⟨k, rfl⟩
  have h5k : k ∣ 1 := by
    refine ⟨3 * m ^ 2 + 250 * k ^ 2, ?_⟩
    have : 5 * 1 = 5 * (k * (3 * m ^ 2 + 250 * k ^ 2)) := by
      simp [Int.pow_succ, Int.pow_zero] at h ⊢; grind
    exact Int.eq_of_mul_eq_mul_left (by decide : (5 : Int) ≠ 0) this
  have hk : k = 1 ∨ k = -1 := by
    have hnat : k.natAbs ∣ 1 := Int.natAbs_dvd_natAbs.mpr h5k
    have := Nat.eq_one_of_dvd_one hnat
    omega
  have hm2 : 0 ≤ m ^ 2 := by
    have : m ^ 2 = m * m := by simp [Int.pow_succ, Int.pow_zero]
    rw [this]; have := Int.natAbs_mul_self (a := m); omega
  rcases hk with rfl | rfl
  · have : (5 * 1 : Int) ^ 3 = 125 := by decide
    omega
  · have : (5 * (-1) : Int) ^ 3 = -125 := by decide
    omega

theorem eps_branch_impossible (m n : Int) (h : m ^ 3 + 9 * m ^ 2 * n + 30 * m * n ^ 2 + 30 * n ^ 3 = 5) :
    False := by
  have h9 : (m ^ 3 + 9 * m ^ 2 * n + 30 * m * n ^ 2 + 30 * n ^ 3) % 9 = 5 := by rw [h]; decide
  have hmod9 : (m ^ 3 + 3 * m * n ^ 2 + 3 * n ^ 3) % 9 = 5 := by
    have : m ^ 3 + 9 * m ^ 2 * n + 30 * m * n ^ 2 + 30 * n ^ 3 =
        9 * (m ^ 2 * n + 3 * m * n ^ 2 + 3 * n ^ 3) + (m ^ 3 + 3 * m * n ^ 2 + 3 * n ^ 3) := by grind
    rw [this, Int.mul_add_emod_self_left] at h9
    exact h9
  have h3 : (m ^ 3) % 3 = 2 := by
    have : m ^ 3 + 3 * m * n ^ 2 + 3 * n ^ 3 = 3 * (m * n ^ 2 + n ^ 3) + m ^ 3 := by grind
    have hmod3 : (m ^ 3 + 3 * m * n ^ 2 + 3 * n ^ 3) % 3 = 2 := by omega
    rw [this, Int.mul_add_emod_self_left] at hmod3; exact hmod3
  have hm3 : m % 3 = 2 := by
    have hpow : m ^ 3 = m * m * m := by simp [Int.pow_succ, Int.pow_zero]
    rw [hpow, cube_mod3] at h3; exact h3
  have hm9 : m ^ 3 % 9 = 8 := by
    rcases cube_mod9 m with h0 | h1 | h8 <;> omega
  have hn3 : (n * n * (m + n)) % 3 = 2 := by
    have hfact : m ^ 3 + 3 * m * n ^ 2 + 3 * n ^ 3 = m ^ 3 + 3 * (n * n * (m + n)) := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    rw [hfact] at hmod9
    have : (m ^ 3 + 3 * (n * n * (m + n))) % 9 = (m ^ 3 % 9 + (3 * (n * n * (m + n))) % 9) % 9 :=
      Int.add_emod _ _ 9
    rw [this, hm9] at hmod9
    have h3m : (3 * (n * n * (m + n))) % 9 = 3 * ((n * n * (m + n)) % 3) := by
      have := Int.mul_emod_mul_of_pos (a := 3) (b := n * n * (m + n)) (c := 3) (by decide)
      simpa using this
    rw [h3m] at hmod9; omega
  have hrn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hrn with h0 | h1 | h2
  · have : (n * n * (m + n)) % 3 = 0 := by rw [Int.mul_emod (n * n) (m + n), Int.mul_emod n n, h0]; simp
    omega
  · have : (n * n * (m + n)) % 3 = 0 := by
      rw [Int.mul_emod (n * n) (m + n), Int.mul_emod n n, Int.add_emod m n, hm3, h1]; decide
    omega
  · have : (n * n * (m + n)) % 3 = 1 := by
      rw [Int.mul_emod (n * n) (m + n), Int.mul_emod n n, Int.add_emod m n, hm3, h2]; decide
    omega

theorem eps2_branch_impossible (m n : Int)
    (h : 6 * m ^ 3 + 57 * m ^ 2 * n + 180 * m * n ^ 2 + 190 * n ^ 3 = 5) : False := by
  have h9 : (6 * m ^ 3 + 57 * m ^ 2 * n + 180 * m * n ^ 2 + 190 * n ^ 3) % 9 = 5 := by rw [h]; decide
  have hmod9 : (6 * m ^ 3 + 3 * m ^ 2 * n + n ^ 3) % 9 = 5 := by
    have : 6 * m ^ 3 + 57 * m ^ 2 * n + 180 * m * n ^ 2 + 190 * n ^ 3 =
        9 * (6 * m ^ 2 * n + 20 * m * n ^ 2 + 21 * n ^ 3) + (6 * m ^ 3 + 3 * m ^ 2 * n + n ^ 3) := by grind
    rw [this, Int.mul_add_emod_self_left] at h9
    exact h9
  have h3 : (n ^ 3) % 3 = 2 := by
    have : 6 * m ^ 3 + 3 * m ^ 2 * n + n ^ 3 = 3 * (2 * m ^ 3 + m ^ 2 * n) + n ^ 3 := by grind
    have hmod3 : (6 * m ^ 3 + 3 * m ^ 2 * n + n ^ 3) % 3 = 2 := by omega
    rw [this, Int.mul_add_emod_self_left] at hmod3; exact hmod3
  have hn3 : n % 3 = 2 := by
    have hpow : n ^ 3 = n * n * n := by simp [Int.pow_succ, Int.pow_zero]
    rw [hpow, cube_mod3] at h3; exact h3
  have hn9 : n ^ 3 % 9 = 8 := by
    rcases cube_mod9 n with h0 | h1 | h8 <;> omega
  have hm3 : (m * m * (2 * m + n)) % 3 = 2 := by
    have hfact : 6 * m ^ 3 + 3 * m ^ 2 * n + n ^ 3 = n ^ 3 + 3 * (m * m * (2 * m + n)) := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    rw [hfact] at hmod9
    have : (n ^ 3 + 3 * (m * m * (2 * m + n))) % 9 = (n ^ 3 % 9 + (3 * (m * m * (2 * m + n))) % 9) % 9 :=
      Int.add_emod _ _ 9
    rw [this, hn9] at hmod9
    have h3m : (3 * (m * m * (2 * m + n))) % 9 = 3 * ((m * m * (2 * m + n)) % 3) := by
      have := Int.mul_emod_mul_of_pos (a := 3) (b := m * m * (2 * m + n)) (c := 3) (by decide)
      simpa using this
    rw [h3m] at hmod9; omega
  have hrm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hrm with h0 | h1 | h2
  · have : (m * m * (2 * m + n)) % 3 = 0 := by
      rw [Int.mul_emod (m * m) (2 * m + n), Int.mul_emod m m, h0]; simp
    omega
  · have : (m * m * (2 * m + n)) % 3 = 1 := by
      rw [Int.mul_emod (m * m) (2 * m + n), Int.mul_emod m m, Int.add_emod (2 * m) n, Int.mul_emod 2 m, h1, hn3]; decide
    omega
  · have : (m * m * (2 * m + n)) % 3 = 0 := by
      rw [Int.mul_emod (m * m) (2 * m + n), Int.mul_emod m m, Int.add_emod (2 * m) n, Int.mul_emod 2 m, h2, hn3]; decide
    omega

end Z10

/-- **Unconditional Theorem 1 (Entry 059)**:
    `X^2 - 10 = 5 * a^3` has NO integer solutions `(a, X)`. -/
theorem X2_sub_10_ne_five_cube (a X : Int) : X ^ 2 - 10 ≠ 5 * a ^ 3 := by
  intro heq
  have ha_odd : a % 2 = 1 := by
    have hpow2 : X ^ 2 = X * X := by simp [Int.pow_succ, Int.pow_zero]
    have hpow3 : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
    have hsq : (X * X) % 4 = 0 ∨ (X * X) % 4 = 1 := by
      have hr : X % 4 = 0 ∨ X % 4 = 1 ∨ X % 4 = 2 ∨ X % 4 = 3 := by omega
      rcases hr with h | h | h | h <;> (rw [Int.mul_emod, h]; decide)
    by_cases h0 : a % 2 = 0
    · exfalso
      have ha4 : (a * a * a) % 4 = 0 := by
        rcases Int.dvd_of_emod_eq_zero h0 with ⟨k, rfl⟩
        have : (2 * k) * (2 * k) * (2 * k) = 4 * (2 * k * k * k) := by grind
        rw [this]; exact Int.mul_emod_right 4 _
      rw [hpow2, hpow3] at heq
      have : (5 * (a * a * a)) % 4 = 0 := by rw [Int.mul_emod, ha4]; decide
      omega
    · omega
  have ha5 : ¬ (5 : Int) ∣ a := by
    intro ⟨k, hk⟩
    have h5X : (5 : Int) ∣ X := by
      have h0 : (X * X) % 5 = 0 := by
        have hpow2 : X ^ 2 = X * X := by simp [Int.pow_succ, Int.pow_zero]
        rw [hpow2] at heq; omega
      have hr : X % 5 = 0 ∨ X % 5 = 1 ∨ X % 5 = 2 ∨ X % 5 = 3 ∨ X % 5 = 4 := by omega
      rcases hr with h | h | h | h | h
      · exact Int.dvd_of_emod_eq_zero h
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
      · exfalso; rw [Int.mul_emod, h] at h0; exact absurd h0 (by decide)
    rcases h5X with ⟨m, hm⟩
    have h25 : (X ^ 2 - 10) % 25 = 15 := by
      have : X ^ 2 - 10 = 25 * (m * m - 1) + 15 := by
        rw [hm]; simp [Int.pow_succ, Int.pow_zero]; grind
      rw [this, Int.mul_add_emod_self_left]; decide
    have h25r : (5 * a ^ 3) % 25 = 0 := by
      have : 5 * a ^ 3 = 25 * (25 * k ^ 3) := by
        rw [hk]; simp [Int.pow_succ, Int.pow_zero]; grind
      rw [this]; exact Int.mul_emod_right 25 _
    omega
  rcases Z10.z10_cube_descent ha_odd ha5 heq with ⟨c, m, n, hfac⟩
  have hb := congrArg Z10.b hfac
  cases c with
  | one =>
    have h1 : 3 * m ^ 2 * n + 10 * n ^ 3 = 5 := by
      simp only [Z10.UnitCoset.toZ10, Z10.cube_eq, Z10.scale, OfNat.ofNat, Z10.one,
        HMul.hMul, Mul.mul, Z10.mul] at hb
      simp [Int.pow_succ, Int.pow_zero]; grind
    exact Z10.u1_branch_impossible m n h1
  | eps =>
    have h1 : m ^ 3 + 9 * m ^ 2 * n + 30 * m * n ^ 2 + 30 * n ^ 3 = 5 := by
      simp only [Z10.UnitCoset.toZ10, Z10.cube_eq, Z10.scale, Z10.eps,
        HMul.hMul, Mul.mul, Z10.mul] at hb
      simp [Int.pow_succ, Int.pow_zero]; grind
    exact Z10.eps_branch_impossible m n h1
  | eps2 =>
    have h1 : 6 * m ^ 3 + 57 * m ^ 2 * n + 180 * m * n ^ 2 + 190 * n ^ 3 = 5 := by
      simp only [Z10.UnitCoset.toZ10, Z10.cube_eq, Z10.scale, Z10.eps,
        HMul.hMul, Mul.mul, Z10.mul] at hb
      simp [Int.pow_succ, Int.pow_zero]; grind
    exact Z10.eps2_branch_impossible m n h1

/-- **Unconditional Main Theorem (Entry 059)**:
    the `(b, s) = (5, 1)` endpoint branch `125 * t^2 = a^3 + 2` has NO integer solutions! -/
theorem b5_s1_no_solution (a t : Int) : 125 * t ^ 2 ≠ a ^ 3 + 2 := by
  intro h
  have hX : (25 * t) ^ 2 - 10 = 5 * a ^ 3 := by
    simp [Int.pow_succ, Int.pow_zero] at h ⊢; grind
  exact X2_sub_10_ne_five_cube a (25 * t) hX

#print axioms Z10.inIdeal_gen
#print axioms Z10.unit_mod_cubes
#print axioms Z10.z10_cube_descent
#print axioms X2_sub_10_ne_five_cube
#print axioms b5_s1_no_solution

end B5S1Unconditional
