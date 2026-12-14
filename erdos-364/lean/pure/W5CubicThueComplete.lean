/-
  W5CubicThueComplete.lean
  ------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Complete, unconditional solution of the cubic Thue equation from Entry 035:
    `A^3 + 3 A^2 B + 6 A B^2 + 3 B^3 = -1`
  via:
  1. Pure-integer fundamental-unit descent in the negative-discriminant cubic ring
     `Z[θ]` (`θ^3 + 3θ - 1 = 0`, discriminant `-135`), using exact integer Cholesky
     sum-of-squares certificates for the positive-definite quadratic form `Q_Z(a, b, c)`
     at `t_0 = 8/25` (zero Real analysis needed!);
  2. Elementary positivity induction ruling out all negative powers `θ^(-n)` (`n ≥ 1`);
  3. Skolem's 3-adic method on `θ^(3k+r) = θ^r (1 - 3θ)^k` via exact 3-adic valuations
     of binomial coefficients `C(k, j) * 3^j`, proving `c_2(θ^n) = 0 ↔ n ∈ {0, 1, 3}`.

  Combined with Entry 035 (`ZPhiW5CubicReduction.W5_cube_implies_thue`), this
  unconditionally proves that for EVERY integer `y` with `5 ∤ y`:
    `W_5(y) = 16 y^4 - 20 y^2 + 5 = v^3  ↔  y = ±1` (and `v = 1`),
  and in particular `W_5(y)` is NEVER a cube for any even integer `y` with `5 ∤ y`!

  Main theorems (all verified over standard axioms [propext, Classical.choice, Quot.sound]):
  1. `ztheta_unit_is_pow`: every `v ∈ Z[θ]` with `norm v = 1` is `θ^n` or `(θ⁻¹)^(n+1)`.
  2. `thetaInv_pow_c_pos`: `(θ⁻¹)^(n+1)` has strictly positive `θ^2`-coordinate.
  3. `theta_pow_c_eq_zero_iff`: `(θ^n).c = 0 ↔ n = 0 ∨ n = 1 ∨ n = 3`.
  4. `thue_W5_all_solutions`:
     `A^3 + 3 A^2 B + 6 A B^2 + 3 B^3 = -1 ↔ (A, B) ∈ {(-1, 0), (-1, 1), (2, -3)}`.
  5. `W5_thue_implies_y_pm_one` & `W5_thue_no_even_y`:
     the coupled system from Entry 035 forces `y = 1 ∨ y = -1`, ruling out all even `y`.
-/

namespace W5CubicThueComplete

/-! ### 1. Cubic Ring `Z[θ]` (`θ^3 = 1 - 3θ`) -/

@[ext]
structure ZTheta where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr

namespace ZTheta

def zero : ZTheta := ⟨0, 0, 0⟩
def one  : ZTheta := ⟨1, 0, 0⟩
def theta : ZTheta := ⟨0, 1, 0⟩
def thetaInv : ZTheta := ⟨3, 0, 1⟩
def ofInt (n : Int) : ZTheta := ⟨n, 0, 0⟩
def add (x y : ZTheta) : ZTheta := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def sub (x y : ZTheta) : ZTheta := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
def scale (k : Int) (x : ZTheta) : ZTheta := ⟨k * x.a, k * x.b, k * x.c⟩

/-- Multiplication in `Z[θ]` using `θ^3 = 1 - 3θ` and `θ^4 = θ - 3θ^2`. -/
def mul (x y : ZTheta) : ZTheta :=
  ⟨x.a * y.a + x.b * y.c + x.c * y.b,
   x.a * y.b + x.b * y.a - 3 * (x.b * y.c + x.c * y.b) + x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - 3 * x.c * y.c⟩

def pow (x : ZTheta) : Nat → ZTheta
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- Norm in `Z[θ]`: determinant of multiplication by `a + bθ + cθ^2`. -/
def norm (x : ZTheta) : Int :=
  let a := x.a; let b := x.b; let c := x.c
  a * ((a - 3 * c) * (a - 3 * c) - (c - 3 * b) * b) -
  c * (b * (a - 3 * c) - (c - 3 * b) * c) +
  b * (b * b - (a - 3 * c) * c)

instance : Zero ZTheta := ⟨zero⟩
instance : One ZTheta := ⟨one⟩
instance : Add ZTheta := ⟨add⟩
instance : Sub ZTheta := ⟨sub⟩
instance : Mul ZTheta := ⟨mul⟩
instance : HPow ZTheta Nat ZTheta := ⟨pow⟩

local macro "zt_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    OfNat.ofNat, Zero.zero, One.one, mul, add, sub, zero, one, scale, ofInt, theta, thetaInv] <;> grind))

theorem mul_comm (x y : ZTheta) : x * y = y * x := by zt_ring
theorem mul_assoc (x y z : ZTheta) : (x * y) * z = x * (y * z) := by zt_ring
theorem one_mul (x : ZTheta) : (1 : ZTheta) * x = x := by zt_ring
theorem mul_one (x : ZTheta) : x * (1 : ZTheta) = x := by rw [mul_comm, one_mul]
theorem add_zero (x : ZTheta) : x + 0 = x := by zt_ring
theorem zero_add (x : ZTheta) : 0 + x = x := by zt_ring
theorem add_comm (x y : ZTheta) : x + y = y + x := by zt_ring
theorem add_assoc (x y z : ZTheta) : (x + y) + z = x + (y + z) := by zt_ring
theorem mul_add (x y z : ZTheta) : x * (y + z) = x * y + x * z := by zt_ring
theorem add_mul (x y z : ZTheta) : (x + y) * z = x * z + y * z := by zt_ring
theorem scale_mul_left (k : Int) (x y : ZTheta) : scale k x * y = scale k (x * y) := by zt_ring
theorem scale_mul_right (k : Int) (x y : ZTheta) : x * scale k y = scale k (x * y) := by zt_ring
theorem scale_add (k : Int) (x y : ZTheta) : scale k (x + y) = scale k x + scale k y := by zt_ring
theorem scale_scale (j k : Int) (x : ZTheta) : scale j (scale k x) = scale (j * k) x := by zt_ring
theorem scale_one (x : ZTheta) : scale 1 x = x := by zt_ring
theorem scale_zero (x : ZTheta) : scale 0 x = 0 := by zt_ring
theorem add_scale (j k : Int) (x : ZTheta) : scale j x + scale k x = scale (j + k) x := by zt_ring

theorem theta_mul_inv : theta * thetaInv = 1 := by ext <;> decide
theorem thetaInv_mul : thetaInv * theta = 1 := by ext <;> decide
theorem theta_cube : theta ^ 3 = ⟨1, -3, 0⟩ := by ext <;> decide

theorem pow_zero (x : ZTheta) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZTheta) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZTheta) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]

theorem pow_add (x : ZTheta) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by rw [Nat.add_zero, pow_zero, mul_one]
  | n + 1 => by rw [Nat.add_succ, pow_succ, pow_add x m n, pow_succ, mul_assoc]

theorem pow_mul (x : ZTheta) (m : Nat) : ∀ n : Nat, x ^ (m * n) = (x ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, pow_zero, pow_zero]
  | n + 1 => by rw [Nat.mul_succ, pow_add, pow_mul x m n, pow_succ]

theorem mul_theta_coords (v : ZTheta) : v * theta = ⟨v.c, v.a - 3 * v.c, v.b⟩ := by zt_ring
theorem mul_thetaInv_coords (v : ZTheta) : v * thetaInv = ⟨3 * v.a + v.b, v.c, v.a⟩ := by zt_ring

theorem norm_mul_theta (v : ZTheta) : norm (v * theta) = norm v := by
  rw [mul_theta_coords]; unfold norm; grind

theorem norm_mul_thetaInv (v : ZTheta) : norm (v * thetaInv) = norm v := by
  rw [mul_thetaInv_coords]; unfold norm; grind

/-! ### 2. Pure-Integer Fundamental Unit Descent in `Z[θ]` (Zero `Real` Needed!) -/

def Lz (a b c : Int) : Int := 625 * a + 200 * b + 64 * c
def Mz (a b c : Int) : Int := (625 * a - 100 * b - 1907 * c) ^ 2 + 1923 * (25 * b - 8 * c) ^ 2
def Qz (a b c : Int) : Int := Lz a b c ^ 2 + 2 * Mz a b c
def QzV (v : ZTheta) : Int := Qz v.a v.b v.c

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem int_pow2_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  have : x ^ 2 = x * x := by simp [Int.pow_succ, Int.pow_zero]
  rw [this]; exact int_sq_nonneg x

theorem Mz_nonneg (a b c : Int) : 0 ≤ Mz a b c := by
  unfold Mz
  have h1 := int_pow2_nonneg (625 * a - 100 * b - 1907 * c)
  have h2 := int_pow2_nonneg (25 * b - 8 * c)
  omega

theorem Qz_nonneg (a b c : Int) : 0 ≤ Qz a b c := by
  unfold Qz
  have h1 := int_pow2_nonneg (Lz a b c)
  have h2 := Mz_nonneg a b c
  omega

private theorem nonneg_of_pos_mul {K X : Int} (hK : 0 < K) (h : 0 ≤ K * X) : 0 ≤ X := by
  by_cases hX : 0 ≤ X
  · exact hX
  · exfalso
    have hpos : 0 < K * (-X) := Int.mul_pos hK (by omega)
    have hneg : K * (-X) = -(K * X) := by grind
    omega

private theorem quad_expand_sq (p q r a b c : Int) :
    (p * a + q * b + r * c) ^ 2 =
    (p * p) * a ^ 2 + (q * q) * b ^ 2 + (r * r) * c ^ 2 +
    (2 * p * q) * (a * b) + (2 * p * r) * (a * c) + (2 * q * r) * (b * c) := by
  simp [Int.pow_succ, Int.pow_zero]; grind

private theorem quad_sos_nonneg
    {A B C D E F K c1 c2 c3 p1 q1 r1 p2 q2 r2 : Int}
    (hK : 0 < K) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hA : K * A = c1 * (p1 * p1) + c2 * (p2 * p2))
    (hB : K * B = c1 * (q1 * q1) + c2 * (q2 * q2))
    (hC : K * C = c1 * (r1 * r1) + c2 * (r2 * r2) + c3)
    (hD : K * D = c1 * (2 * p1 * q1) + c2 * (2 * p2 * q2))
    (hE : K * E = c1 * (2 * p1 * r1) + c2 * (2 * p2 * r2))
    (hF : K * F = c1 * (2 * q1 * r1) + c2 * (2 * q2 * r2))
    (a b c : Int) :
    0 ≤ A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * (a * b) + E * (a * c) + F * (b * c) := by
  apply nonneg_of_pos_mul hK
  have h1 : 0 ≤ c1 * (p1 * a + q1 * b + r1 * c) ^ 2 := Int.mul_nonneg hc1 (int_pow2_nonneg _)
  have h2 : 0 ≤ c2 * (p2 * a + q2 * b + r2 * c) ^ 2 := Int.mul_nonneg hc2 (int_pow2_nonneg _)
  have h3 : 0 ≤ c3 * c ^ 2 := Int.mul_nonneg hc3 (int_pow2_nonneg _)
  have hid :
      K * (A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * (a * b) + E * (a * c) + F * (b * c)) =
      c1 * (p1 * a + q1 * b + r1 * c) ^ 2 + c2 * (p2 * a + q2 * b + r2 * c) ^ 2 + c3 * c ^ 2 := by
    rw [quad_expand_sq p1 q1 r1 a b c, quad_expand_sq p2 q2 r2 a b c]
    calc
      K * (A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * (a * b) + E * (a * c) + F * (b * c))
          = (K * A) * a ^ 2 + (K * B) * b ^ 2 + (K * C) * c ^ 2 +
            (K * D) * (a * b) + (K * E) * (a * c) + (K * F) * (b * c) := by grind
      _ = (c1 * (p1 * p1) + c2 * (p2 * p2)) * a ^ 2 +
          (c1 * (q1 * q1) + c2 * (q2 * q2)) * b ^ 2 +
          (c1 * (r1 * r1) + c2 * (r2 * r2) + c3) * c ^ 2 +
          (c1 * (2 * p1 * q1) + c2 * (2 * p2 * q2)) * (a * b) +
          (c1 * (2 * p1 * r1) + c2 * (2 * p2 * r2)) * (a * c) +
          (c1 * (2 * q1 * r1) + c2 * (2 * q2 * r2)) * (b * c) := by
        rw [hA, hB, hC, hD, hE, hF]
      _ = c1 * ((p1 * p1) * a ^ 2 + (q1 * q1) * b ^ 2 + (r1 * r1) * c ^ 2 +
                (2 * p1 * q1) * (a * b) + (2 * p1 * r1) * (a * c) + (2 * q1 * r1) * (b * c)) +
          c2 * ((p2 * p2) * a ^ 2 + (q2 * q2) * b ^ 2 + (r2 * r2) * c ^ 2 +
                (2 * p2 * q2) * (a * b) + (2 * p2 * r2) * (a * c) + (2 * q2 * r2) * (b * c)) +
          c3 * c ^ 2 := by grind
  rw [hid]; omega

/-- Exact integer Cholesky SOS certificate 1:
    `Qz(v * θ) ≥ Qz(v) → Lz^2 ≤ 6 * Mz`. -/
theorem F1_sos (a b c : Int) :
    0 ≤ 5 * (6 * Mz a b c - Lz a b c ^ 2) - 6 * (Qz c (a - 3 * c) b - Qz a b c) := by
  have hL :
      5 * (6 * Mz a b c - Lz a b c ^ 2) - 6 * (Qz c (a - 3 * c) b - Qz a b c) =
      2014375 * a ^ 2 + 5797522 * b ^ 2 + 17838628 * c ^ 2 +
      (-500000) * (a * b) + (-11342500) * (a * c) + (-1637000) * (b * c) := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  rw [hL]
  exact quad_sos_nonneg
    (K := 3223 * 1032522967) (c1 := 625 * 1032522967) (c2 := 18) (c3 := 3223 * 1517760403891776)
    (p1 := 3223) (q1 := -400) (r1 := -9074)
    (p2 := 0) (q2 := 1032522967) (r2 := -272584750)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a b c

/-- Exact integer Cholesky SOS certificate 2:
    `Qz(v * θ⁻¹) ≥ Qz(v) → Mz ≤ 7 * Lz^2`. -/
theorem F2_sos (a b c : Int) :
    0 ≤ 4 * (7 * Lz a b c ^ 2 - Mz a b c) - 3 * (Qz (3 * a + b) c a - Qz a b c) := by
  have hL :
      4 * (7 * Lz a b c ^ 2 - Mz a b c) - 3 * (Qz (3 * a + b) c a - Qz a b c) =
      866886 * a ^ 2 + 148125 * b ^ 2 + 255168 * c ^ 2 +
      468750 * (a * b) + (-37500) * (a * c) + 18000 * (b * c) := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  rw [hL]
  exact quad_sos_nonneg
    (K := 288962 * 65311865) (c1 := 3 * 65311865) (c2 := 375) (c3 := 288962 * 5 * 3297296122764)
    (p1 := 288962) (q1 := 78125) (r1 := -6250)
    (p2 := 0) (q2 := 65311865) (r2 := 10841338)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a b c

/-- Exact integer Cholesky SOS certificate 3 (Box lower bound):
    `625^2 * (2*(a - 2c)^2 + 5*b^2 + 5*c^2) ≤ Qz(a, b, c)`. -/
theorem Qbox_sos (a b c : Int) :
    390625 * (2 * (a - 2 * c) ^ 2 + 5 * b ^ 2 + 5 * c ^ 2) ≤ Qz a b c := by
  have hid :
      817 * (Qz a b c - 390625 * (2 * (a - 2 * c) ^ 2 + 5 * b ^ 2 + 5 * c ^ 2)) =
      817 * 390625 * (a - 2 * c) ^ 2 + 625 * (817 * b - 600 * c) ^ 2 + 496339921 * c ^ 2 := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  have h1 := int_pow2_nonneg (a - 2 * c)
  have h2 := int_pow2_nonneg (817 * b - 600 * c)
  have h3 := int_pow2_nonneg c
  omega

/-- Exact algebraic remainder bound:
    `400 * (625^3 * norm ⟨a, b, c⟩ - Lz * Mz)^2 ≤ Qz^3`. -/
theorem norm_remainder_bound (a b c : Int) :
    400 * (244140625 * norm ⟨a, b, c⟩ - Lz a b c * Mz a b c) ^ 2 ≤ Qz a b c ^ 3 := by
  let x := a - 2 * c
  let R := 2 * x ^ 2 + 5 * b ^ 2 + 5 * c ^ 2
  have hx2 : 0 ≤ x ^ 2 := int_pow2_nonneg x
  have hb2 : 0 ≤ b ^ 2 := int_pow2_nonneg b
  have hc2 : 0 ≤ c ^ 2 := int_pow2_nonneg c
  have hR_nonneg : 0 ≤ R := by dsimp only [R]; omega
  have hbox : 390625 * R ≤ Qz a b c := Qbox_sos a b c
  have hQ3 : (390625 * R) ^ 3 ≤ Qz a b c ^ 3 := by
    have hsq : (390625 * R) * (390625 * R) ≤ Qz a b c * Qz a b c :=
      Int.mul_le_mul hbox hbox (by omega) (Qz_nonneg a b c)
    have hcu : (390625 * R) * (390625 * R) * (390625 * R) ≤ Qz a b c * Qz a b c * Qz a b c :=
      Int.mul_le_mul hsq hbox (by omega) (Int.mul_nonneg (Qz_nonneg a b c) (Qz_nonneg a b c))
    simpa [Int.pow_succ, Int.pow_zero] using hcu
  have herr_eq :
      244140625 * norm ⟨a, b, c⟩ - Lz a b c * Mz a b c =
      -5296875 * x * b * c + 1765625 * b ^ 3 - 5296875 * b * c ^ 2 + 3518481 * c ^ 3 := by
    dsimp only [x]; unfold norm Lz Mz; simp [Int.pow_succ, Int.pow_zero]; grind
  -- Cauchy-Schwarz: (u1 + u2 + u3 + u4)^2 ≤ 4*(u1^2 + u2^2 + u3^2 + u4^2)
  let u1 := -5296875 * x * b * c
  let u2 := 1765625 * b ^ 3
  let u3 := -5296875 * b * c ^ 2
  let u4 := 3518481 * c ^ 3
  have hcs : (u1 + u2 + u3 + u4) ^ 2 ≤ 4 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) := by
    have hdiff :
        4 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) - (u1 + u2 + u3 + u4) ^ 2 =
        (u1 - u2) ^ 2 + (u1 - u3) ^ 2 + (u1 - u4) ^ 2 +
        (u2 - u3) ^ 2 + (u2 - u4) ^ 2 + (u3 - u4) ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    have h1 := int_pow2_nonneg (u1 - u2); have h2 := int_pow2_nonneg (u1 - u3)
    have h3 := int_pow2_nonneg (u1 - u4); have h4 := int_pow2_nonneg (u2 - u3)
    have h5 := int_pow2_nonneg (u2 - u4); have h6 := int_pow2_nonneg (u3 - u4)
    omega
  -- Monomial bounds in terms of R^3:
  have hR_x : 2 * x ^ 2 ≤ R := by dsimp only [R]; omega
  have hR_b : 5 * b ^ 2 ≤ R := by dsimp only [R]; omega
  have hR_c : 5 * c ^ 2 ≤ R := by dsimp only [R]; omega
  have hxb_c : 50 * (x ^ 2 * b ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (2 * x ^ 2) * (5 * b ^ 2) ≤ R * R := Int.mul_le_mul hR_x hR_b (by omega) hR_nonneg
    have h2 : ((2 * x ^ 2) * (5 * b ^ 2)) * (5 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((2 * x ^ 2) * (5 * b ^ 2)) * (5 * c ^ 2) = 50 * (x ^ 2 * b ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hb6 : 125 * (b ^ 2 * b ^ 2 * b ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * b ^ 2) * (5 * b ^ 2) ≤ R * R := Int.mul_le_mul hR_b hR_b (by omega) hR_nonneg
    have h2 : ((5 * b ^ 2) * (5 * b ^ 2)) * (5 * b ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_b (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * b ^ 2) * (5 * b ^ 2)) * (5 * b ^ 2) = 125 * (b ^ 2 * b ^ 2 * b ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hb2c4 : 125 * (b ^ 2 * c ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * b ^ 2) * (5 * c ^ 2) ≤ R * R := Int.mul_le_mul hR_b hR_c (by omega) hR_nonneg
    have h2 : ((5 * b ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * b ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) = 125 * (b ^ 2 * c ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hc6 : 125 * (c ^ 2 * c ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * c ^ 2) * (5 * c ^ 2) ≤ R * R := Int.mul_le_mul hR_c hR_c (by omega) hR_nonneg
    have h2 : ((5 * c ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * c ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) = 125 * (c ^ 2 * c ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hu1 : u1 ^ 2 = 28056884765625 * (x ^ 2 * b ^ 2 * c ^ 2) := by
    dsimp only [u1]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu2 : u2 ^ 2 = 3117431640625 * (b ^ 2 * b ^ 2 * b ^ 2) := by
    dsimp only [u2]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu3 : u3 ^ 2 = 28056884765625 * (b ^ 2 * c ^ 2 * c ^ 2) := by
    dsimp only [u3]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu4 : u4 ^ 2 = 12379708547361 * (c ^ 2 * c ^ 2 * c ^ 2) := by
    dsimp only [u4]; simp [Int.pow_succ, Int.pow_zero]; grind
  -- Combine: 250 * 1600 * (u1^2 + u2^2 + u3^2 + u4^2) ≤ 250 * (390625^3) * R^3
  have hcomb : 400 * (u1 + u2 + u3 + u4) ^ 2 ≤ (390625 * R) ^ 3 := by
    have hpow390 : (390625 * R) ^ 3 = 59604644775390625 * R ^ 3 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    rw [hpow390]
    have h1 : 250 * u1 ^ 2 ≤ 5 * 28056884765625 * R ^ 3 := by rw [hu1]; omega
    have h2 : 250 * u2 ^ 2 ≤ 2 * 3117431640625 * R ^ 3 := by rw [hu2]; omega
    have h3 : 250 * u3 ^ 2 ≤ 2 * 28056884765625 * R ^ 3 := by rw [hu3]; omega
    have h4 : 250 * u4 ^ 2 ≤ 2 * 12379708547361 * R ^ 3 := by rw [hu4]; omega
    have hR3_nn : 0 ≤ R ^ 3 := by
      have : R ^ 3 = (R * R) * R := by simp [Int.pow_succ, Int.pow_zero]
      rw [this]; exact Int.mul_nonneg (Int.mul_nonneg hR_nonneg hR_nonneg) hR_nonneg
    omega
  rw [herr_eq]
  have hcomb' : 400 * (-5296875 * x * b * c + 1765625 * b ^ 3 - 5296875 * b * c ^ 2 + 3518481 * c ^ 3) ^ 2 ≤
      (390625 * R) ^ 3 := by
    have hequ : u1 + u2 + u3 + u4 =
        -5296875 * x * b * c + 1765625 * b ^ 3 - 5296875 * b * c ^ 2 + 3518481 * c ^ 3 := by
      dsimp only [u1, u2, u3, u4]; grind
    rwa [hequ] at hcomb
  exact Int.le_trans hcomb' hQ3

/-- If `v` is a local minimum of `QzV` under multiplication by `θ` and `θ⁻¹` and `norm v = 1`,
    then `QzV v ≤ 10 * 625^2` (forcing `|v.c| ≤ 1`, `|v.b| ≤ 1`, `|v.a - 2*v.c| ≤ 1`). -/
theorem local_min_unit_bounded {v : ZTheta} (hn : norm v = 1)
    (h1 : QzV v ≤ QzV (v * theta)) (h2 : QzV v ≤ QzV (v * thetaInv)) :
    QzV v ≤ 10 * 390625 := by
  let a := v.a; let b := v.b; let c := v.c
  have h1' : Qz a b c ≤ Qz c (a - 3 * c) b := by
    unfold QzV at h1; rw [mul_theta_coords] at h1; exact h1
  have h2' : Qz a b c ≤ Qz (3 * a + b) c a := by
    unfold QzV at h2; rw [mul_thetaInv_coords] at h2; exact h2
  have hF1 := F1_sos a b c
  have hF2 := F2_sos a b c
  have hL2_le : Lz a b c ^ 2 ≤ 6 * Mz a b c := by omega
  have hM_le : Mz a b c ≤ 7 * Lz a b c ^ 2 := by omega
  let S := Lz a b c ^ 2
  let W := Mz a b c
  have hS_nn : 0 ≤ S := int_pow2_nonneg (Lz a b c)
  have hW_nn : 0 ≤ W := Mz_nonneg a b c
  -- (S + 2W)^3 ≤ 140 * S * W^2
  have hQ3_le : Qz a b c ^ 3 ≤ 140 * (Lz a b c * Mz a b c) ^ 2 := by
    have hSW2 : (Lz a b c * Mz a b c) ^ 2 = S * W ^ 2 := by
      dsimp only [S, W]; simp [Int.pow_succ, Int.pow_zero]; grind
    have hQ_eq : Qz a b c ^ 3 = S ^ 3 + 6 * (S ^ 2 * W) + 12 * (S * W ^ 2) + 8 * W ^ 3 := by
      dsimp only [S, W]; unfold Qz; simp [Int.pow_succ, Int.pow_zero]; grind
    have hS3 : S ^ 3 ≤ 36 * (S * W ^ 2) := by
      have hsq : S * S ≤ (6 * W) * (6 * W) := Int.mul_le_mul hL2_le hL2_le hS_nn (by omega)
      have hcu : S * (S * S) ≤ S * ((6 * W) * (6 * W)) := Int.mul_le_mul_of_nonneg_left hsq hS_nn
      have hL : S * (S * S) = S ^ 3 := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : S * ((6 * W) * (6 * W)) = 36 * (S * W ^ 2) := by simp [Int.pow_succ, Int.pow_zero]; grind
      rw [hL, hR] at hcu; exact hcu
    have hS2W : S ^ 2 * W ≤ 6 * (S * W ^ 2) := by
      have h1 : S * (S * W) ≤ (6 * W) * (S * W) :=
        Int.mul_le_mul_of_nonneg_right hL2_le (Int.mul_nonneg hS_nn hW_nn)
      have hL : S * (S * W) = S ^ 2 * W := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : (6 * W) * (S * W) = 6 * (S * W ^ 2) := by simp [Int.pow_succ, Int.pow_zero]; grind
      rw [hL, hR] at h1; exact h1
    have hW3 : W ^ 3 ≤ 7 * (S * W ^ 2) := by
      have h1 : W * W ^ 2 ≤ (7 * S) * W ^ 2 :=
        Int.mul_le_mul_of_nonneg_right hM_le (int_pow2_nonneg W)
      have hL : W * W ^ 2 = W ^ 3 := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : (7 * S) * W ^ 2 = 7 * (S * W ^ 2) := by grind
      rw [hL, hR] at h1; exact h1
    rw [hSW2, hQ_eq]; omega
  -- Combine with norm_remainder_bound:
  have hrem := norm_remainder_bound a b c
  have hn_eq : norm ⟨a, b, c⟩ = 1 := hn
  rw [hn_eq, Int.mul_one] at hrem
  -- (LM)^2 ≤ 2 * 244140625^2 + 2 * (244140625 - LM)^2
  have hLM_sq : (Lz a b c * Mz a b c) ^ 2 ≤
      2 * (244140625 : Int) ^ 2 + 2 * (244140625 - Lz a b c * Mz a b c) ^ 2 := by
    have hsq : 0 ≤ (2 * (244140625 : Int) - Lz a b c * Mz a b c) ^ 2 := int_pow2_nonneg _
    have h2 : 2 * (244140625 : Int) ^ 2 + 2 * (244140625 - Lz a b c * Mz a b c) ^ 2 -
              (Lz a b c * Mz a b c) ^ 2 = (2 * 244140625 - Lz a b c * Mz a b c) ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    omega
  -- 3/10 * Q^3 ≤ 280 * 244140625^2 ⇒ Q^3 ≤ 1000 * 390625^3 = (10 * 390625)^3 ⇒ Q ≤ 10 * 390625
  have hQ3_num : Qz a b c ^ 3 ≤ (10 * 390625 : Int) ^ 3 := by omega
  by_cases hle : Qz a b c ≤ 10 * 390625
  · exact hle
  · exfalso
    have hgt : 10 * 390625 + 1 ≤ Qz a b c := by omega
    have hsq : (10 * 390625 + 1 : Int) * (10 * 390625 + 1) ≤ Qz a b c * Qz a b c :=
      Int.mul_le_mul hgt hgt (by decide) (Qz_nonneg a b c)
    have hcu : (10 * 390625 + 1 : Int) * (10 * 390625 + 1) * (10 * 390625 + 1) ≤
               Qz a b c * Qz a b c * Qz a b c :=
      Int.mul_le_mul hsq hgt (by decide) (Int.mul_nonneg (Qz_nonneg a b c) (Qz_nonneg a b c))
    have hQ_pow : Qz a b c ^ 3 = Qz a b c * Qz a b c * Qz a b c := by simp [Int.pow_succ, Int.pow_zero]
    rw [hQ_pow] at hQ3_num
    omega

/-- Finite box classification: the ONLY units `v ∈ Z[θ]` with `QzV v ≤ 10 * 625^2` are
    `1 = θ^0`, `θ = θ^1`, `θ^2 = ⟨0, 0, 1⟩`, and `θ⁻¹ = ⟨3, 0, 1⟩`. -/
theorem small_unit_classification {v : ZTheta} (hn : norm v = 1) (hQ : QzV v ≤ 10 * 390625) :
    v = 1 ∨ v = theta ∨ v = theta ^ 2 ∨ v = thetaInv := by
  have hbox := Qbox_sos v.a v.b v.c
  have hR : 2 * (v.a - 2 * v.c) ^ 2 + 5 * v.b ^ 2 + 5 * v.c ^ 2 ≤ 10 := by
    unfold QzV at hQ; omega
  have hx2 : (v.a - 2 * v.c) ^ 2 ≤ 5 := by
    have := int_pow2_nonneg v.b; have := int_pow2_nonneg v.c; omega
  have hb2 : v.b ^ 2 ≤ 2 := by
    have := int_pow2_nonneg (v.a - 2 * v.c); have := int_pow2_nonneg v.c; omega
  have hc2 : v.c ^ 2 ≤ 2 := by
    have := int_pow2_nonneg (v.a - 2 * v.c); have := int_pow2_nonneg v.b; omega
  have hbound1 : ∀ z : Int, z ^ 2 ≤ 2 → z = -1 ∨ z = 0 ∨ z = 1 := by
    intro z hz
    by_cases hle : -1 ≤ z ∧ z ≤ 1
    · omega
    · exfalso
      have h2 : 2 ≤ z.natAbs := by omega
      have hsq : 4 ≤ z.natAbs * z.natAbs := Nat.mul_le_mul h2 h2
      have hcast : ((z.natAbs * z.natAbs : Nat) : Int) = z ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
  have hbound2 : ∀ z : Int, z ^ 2 ≤ 5 → z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by
    intro z hz
    by_cases hle : -2 ≤ z ∧ z ≤ 2
    · omega
    · exfalso
      have h3 : 3 ≤ z.natAbs := by omega
      have hsq : 9 ≤ z.natAbs * z.natAbs := Nat.mul_le_mul h3 h3
      have hcast : ((z.natAbs * z.natAbs : Nat) : Int) = z ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
  rcases hbound1 v.c hc2 with hc | hc | hc <;>
  rcases hbound1 v.b hb2 with hb | hb | hb <;>
  rcases hbound2 (v.a - 2 * v.c) hx2 with hx | hx | hx | hx | hx
  all_goals
    have ha : v.a = 2 * v.c + (v.a - 2 * v.c) := by omega
    rw [hx, hc] at ha
    have hv_eq : v = ⟨v.a, v.b, v.c⟩ := rfl
    rw [ha, hb, hc] at hv_eq
    rw [hv_eq] at hn ⊢
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))
    | exact absurd hn (by decide)

/-- **Fundamental Unit Theorem in `Z[θ]` (100% Pure `Int`, Zero `Real`!)**:
    every `v ∈ Z[θ]` with `norm v = 1` is either `θ^n` (`n : Nat`) or `(θ⁻¹)^(n + 1)` (`n : Nat`). -/
theorem ztheta_unit_is_pow_aux : ∀ (M : Nat) (v : ZTheta), (QzV v).natAbs = M → norm v = 1 →
    (∃ n : Nat, v = theta ^ n) ∨ (∃ n : Nat, v = thetaInv ^ (n + 1)) := by
  intro M; induction M using Nat.strongRecOn with
  | ind M ih =>
    intro v hM hn
    have hQ_nn : 0 ≤ QzV v := Qz_nonneg v.a v.b v.c
    by_cases h1 : QzV (v * theta) < QzV v
    · have hQ1_nn : 0 ≤ QzV (v * theta) := Qz_nonneg _ _ _
      have hlt : (QzV (v * theta)).natAbs < M := by omega
      rcases ih (QzV (v * theta)).natAbs hlt (v * theta) rfl (by rw [norm_mul_theta]; exact hn) with
        ⟨n, hvn⟩ | ⟨n, hvn⟩
      · cases n with
        | zero =>
          right; refine ⟨0, ?_⟩
          rw [pow_zero] at hvn
          calc v = v * 1 := (mul_one v).symm
            _ = v * (theta * thetaInv) := by rw [theta_mul_inv]
            _ = (v * theta) * thetaInv := (mul_assoc _ _ _).symm
            _ = 1 * thetaInv := by rw [hvn]
            _ = thetaInv ^ 1 := by rw [one_mul, pow_one]
        | succ n' =>
          left; refine ⟨n', ?_⟩
          calc v = v * 1 := (mul_one v).symm
            _ = v * (theta * thetaInv) := by rw [theta_mul_inv]
            _ = (v * theta) * thetaInv := (mul_assoc _ _ _).symm
            _ = (theta ^ n' * theta) * thetaInv := by rw [hvn, pow_succ]
            _ = theta ^ n' * (theta * thetaInv) := mul_assoc _ _ _
            _ = theta ^ n' := by rw [theta_mul_inv, mul_one]
      · right; refine ⟨n + 1, ?_⟩
        calc v = v * 1 := (mul_one v).symm
          _ = v * (theta * thetaInv) := by rw [theta_mul_inv]
          _ = (v * theta) * thetaInv := (mul_assoc _ _ _).symm
          _ = thetaInv ^ (n + 1) * thetaInv := by rw [hvn]
          _ = thetaInv ^ (n + 2) := rfl
    · by_cases h2 : QzV (v * thetaInv) < QzV v
      · have hQ2_nn : 0 ≤ QzV (v * thetaInv) := Qz_nonneg _ _ _
        have hlt : (QzV (v * thetaInv)).natAbs < M := by omega
        rcases ih (QzV (v * thetaInv)).natAbs hlt (v * thetaInv) rfl
          (by rw [norm_mul_thetaInv]; exact hn) with ⟨n, hvn⟩ | ⟨n, hvn⟩
        · left; refine ⟨n + 1, ?_⟩
          calc v = v * 1 := (mul_one v).symm
            _ = v * (thetaInv * theta) := by rw [thetaInv_mul]
            _ = (v * thetaInv) * theta := (mul_assoc _ _ _).symm
            _ = theta ^ n * theta := by rw [hvn]
            _ = theta ^ (n + 1) := rfl
        · cases n with
          | zero =>
            left; refine ⟨0, ?_⟩
            calc v = v * 1 := (mul_one v).symm
              _ = v * (thetaInv * theta) := by rw [thetaInv_mul]
              _ = (v * thetaInv) * theta := (mul_assoc _ _ _).symm
              _ = thetaInv * theta := by rw [hvn, pow_one]
              _ = theta ^ 0 := thetaInv_mul
          | succ n' =>
            right; refine ⟨n', ?_⟩
            calc v = v * 1 := (mul_one v).symm
              _ = v * (thetaInv * theta) := by rw [thetaInv_mul]
              _ = (v * thetaInv) * theta := (mul_assoc _ _ _).symm
              _ = (thetaInv ^ (n' + 1) * thetaInv) * theta := by rw [hvn, pow_succ]
              _ = thetaInv ^ (n' + 1) * (thetaInv * theta) := mul_assoc _ _ _
              _ = thetaInv ^ (n' + 1) := by rw [thetaInv_mul, mul_one]
      · have hle : QzV v ≤ 10 * 390625 :=
          local_min_unit_bounded hn (by omega) (by omega)
        rcases small_unit_classification hn hle with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inl ⟨1, (pow_one theta).symm⟩
        · exact Or.inl ⟨2, rfl⟩
        · exact Or.inr ⟨0, (pow_one thetaInv).symm⟩

theorem ztheta_unit_is_pow (v : ZTheta) (hn : norm v = 1) :
    (∃ n : Nat, v = theta ^ n) ∨ (∃ n : Nat, v = thetaInv ^ (n + 1)) :=
  ztheta_unit_is_pow_aux (QzV v).natAbs v rfl hn

/-! ### 3. Negative Powers `(θ⁻¹)^(n + 1)` Never Have `c = 0` -/

theorem thetaInv_pow_pos : ∀ n : Nat,
    0 < (thetaInv ^ (n + 1)).a ∧ 0 ≤ (thetaInv ^ (n + 1)).b ∧ 0 < (thetaInv ^ (n + 1)).c
  | 0 => by refine ⟨by decide, by decide, by decide⟩
  | n + 1 => by
    rcases thetaInv_pow_pos n with ⟨ha, hb, hc⟩
    rw [pow_succ, mul_thetaInv_coords]
    dsimp only
    exact ⟨by omega, by omega, ha⟩

theorem thetaInv_pow_c_ne_zero (n : Nat) : (thetaInv ^ (n + 1)).c ≠ 0 := by
  have := (thetaInv_pow_pos n).2.2; omega

/-! ### 4. Skolem's 3-Adic Method on `θ^n` (`c_2(θ^n) = 0 ↔ n ∈ {0, 1, 3}`) -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    have hgt : ∀ a b : Nat, a < b → choose a b = 0 := by
      intro a; induction a with
      | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
      | succ a ih =>
        intro b hb; cases b with
        | zero => omega
        | succ b' => simp only [choose, ih b' (by omega), ih (b' + 1) (by omega)]
    simp only [choose, choose_self n, hgt n (n + 1) (by omega)]

theorem choose_gt : ∀ a b : Nat, a < b → choose a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    simp only [choose, choose_gt a b (by omega), choose_gt a (b + 1) (by omega)]

theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by simp only [choose, choose_one n]; omega

theorem choose_two : ∀ n : Nat, 2 * choose n 2 = n * (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := choose_two (n + 1)
    have hdef : choose (n + 2) 2 = choose (n + 1) 1 + choose (n + 1) 2 := rfl
    rw [hdef, choose_one]
    have : 2 * (n + 1 + choose (n + 1) 2) = 2 * (n + 1) + 2 * choose (n + 1) 2 := by omega
    rw [this, ih]
    have h1 : (n + 1) - 1 = n := by omega
    have h2 : (n + 2) - 1 = n + 1 := by omega
    rw [h1, h2]; grind

theorem mul_choose_succ : ∀ n j : Nat, (j + 1) * choose (n + 1) (j + 1) = (n + 1) * choose n j
  | 0, 0 => rfl
  | 0, j + 1 => by simp [choose]
  | n + 1, 0 => by simp [choose, choose_one]; omega
  | n + 1, j + 1 => by
    have ih1 := mul_choose_succ n j
    have ih2 := mul_choose_succ n (j + 1)
    have hdef : choose (n + 2) (j + 2) = choose (n + 1) (j + 1) + choose (n + 1) (j + 2) := rfl
    rw [hdef, Nat.mul_add]
    have h1 : (j + 2) * choose (n + 1) (j + 1) =
              choose (n + 1) (j + 1) + (j + 1) * choose (n + 1) (j + 1) := by grind
    have h2 : (j + 2) * choose (n + 1) (j + 2) = (n + 1) * choose n (j + 1) := ih2
    have h3 : (n + 2) * choose (n + 1) (j + 1) =
              choose (n + 1) (j + 1) + (n + 1) * choose (n + 1) (j + 1) := by grind
    have h4 : choose (n + 1) (j + 1) = choose n j + choose n (j + 1) := rfl
    rw [h1, ih1, h2, h3, h4, Nat.mul_add]; grind

def sum_range (f : Nat → ZTheta) : Nat → ZTheta
  | 0 => 0
  | n + 1 => sum_range f n + f n

theorem sum_range_add (f g : Nat → ZTheta) :
    ∀ n : Nat, sum_range (fun j => f j + g j) n = sum_range f n + sum_range g n
  | 0 => by simp [sum_range, add_zero]
  | n + 1 => by
    simp only [sum_range, sum_range_add f g n]
    zt_ring

theorem mul_sum_range (x : ZTheta) (f : Nat → ZTheta) :
    ∀ n : Nat, x * sum_range f n = sum_range (fun j => x * f j) n
  | 0 => by simp only [sum_range]; zt_ring
  | n + 1 => by simp only [sum_range, mul_add, mul_sum_range x f n]

theorem sum_range_c (f : Nat → ZTheta) :
    ∀ n : Nat, (sum_range f n).c = Nat.rec (0 : Int) (fun j acc => acc + (f j).c) n
  | 0 => rfl
  | n + 1 => by
    simp only [sum_range]
    show (sum_range f n).c + (f n).c = _
    rw [sum_range_c f n]

/-- Exact binomial expansion of `(1 - 3θ)^k` in `Z[θ]`. -/
def binomTerm (k j : Nat) : ZTheta :=
  scale ((choose k j : Int) * (-3 : Int) ^ j) (theta ^ j)

theorem theta_three_mul_pow (k : Nat) :
    theta ^ (3 * k) = sum_range (binomTerm k) (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : theta ^ (3 * (k + 1)) = (⟨1, -3, 0⟩ : ZTheta) * theta ^ (3 * k) := by
      rw [Nat.mul_succ, pow_add, mul_comm, theta_cube]
    rw [hstep, ih]
    have hsplit : (⟨1, -3, 0⟩ : ZTheta) = 1 + scale (-3) theta := by ext <;> decide
    rw [hsplit, add_mul, one_mul, mul_sum_range]
    -- Re-index: sum_{j=0}^k binomTerm k j + sum_{j=0}^k (-3θ) * binomTerm k j = sum_{j=0}^{k+1} binomTerm (k+1) j
    have hshift : ∀ m : Nat,
        sum_range (binomTerm k) (m + 1) + sum_range (fun j => scale (-3) theta * binomTerm k j) m =
        sum_range (binomTerm (k + 1)) (m + 1) := by
      intro m; induction m with
      | zero =>
        simp only [sum_range, zero_add, add_zero, binomTerm, choose]
      | succ m ihm =>
        have hstep_m :
            sum_range (binomTerm k) (m + 2) +
            sum_range (fun j => scale (-3) theta * binomTerm k j) (m + 1) =
            (sum_range (binomTerm k) (m + 1) +
             sum_range (fun j => scale (-3) theta * binomTerm k j) m) +
            (binomTerm k (m + 1) + scale (-3) theta * binomTerm k m) := by
          simp only [sum_range]
          zt_ring
        rw [hstep_m, ihm]
        simp only [sum_range]
        congr 1
        unfold binomTerm
        rw [scale_mul_left, scale_mul_right, scale_scale, mul_comm theta (theta ^ m), ← pow_succ]
        have hpow_m : (-3 : Int) * ((choose k m : Int) * (-3 : Int) ^ m) =
                      (choose k m : Int) * (-3 : Int) ^ (m + 1) := by
          rw [Int.pow_succ]; grind
        rw [hpow_m, add_scale]
        congr 1
        have hch : (choose (k + 1) (m + 1) : Int) = (choose k m : Int) + (choose k (m + 1) : Int) := by
          simp [choose, Int.natCast_add]
        rw [hch]; grind
    have hfinal := hshift k
    have hlast : scale (-3) theta * binomTerm k k = binomTerm (k + 1) (k + 1) := by
      unfold binomTerm
      rw [scale_mul_left, scale_mul_right, scale_scale, mul_comm theta (theta ^ k), ← pow_succ]
      congr 1
      rw [choose_self k, choose_self (k + 1), Int.pow_succ]; grind
    have hsplit2 : sum_range (fun j => scale (-3) theta * binomTerm k j) (k + 1) =
                   sum_range (fun j => scale (-3) theta * binomTerm k j) k +
                   scale (-3) theta * binomTerm k k := rfl
    rw [hsplit2, ← add_assoc, hfinal, hlast]
    rfl

/-- 3-adic valuation helper for `Nat` (`n > 0`): returns `(e, m)` with `n = 3^e * m` and `3 ∤ m`. -/
theorem exists_three_val : ∀ n : Nat, 0 < n → ∃ e m : Nat, n = 3 ^ e * m ∧ m % 3 ≠ 0 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos
    by_cases h3 : n % 3 = 0
    · have hlt : n / 3 < n := by omega
      have hpos' : 0 < n / 3 := by omega
      rcases ih (n / 3) hlt hpos' with ⟨e, m, heq, hm⟩
      refine ⟨e + 1, m, ?_, hm⟩
      have : n = 3 * (n / 3) := by omega
      rw [this, heq, Nat.pow_succ, Nat.mul_comm (3 ^ e) 3, Nat.mul_assoc]
    · exact ⟨0, n, by simp, h3⟩

/-- `3 ^ v ≤ n` implies `v + 2 ≤ n` for `n ≥ 4`, and `v + 1 ≤ n` for `n ≥ 2`. -/
theorem three_pow_le_imp_add1_le (v : Nat) : ∀ n : Nat, 2 ≤ n → 3 ^ v ≤ n → v + 1 ≤ n := by
  induction v with
  | zero => intro n hn _; omega
  | succ v ih =>
    intro n hn hle
    have h3v : 3 ^ v ≥ 1 := Nat.one_le_pow v 3 (by decide)
    have hv_le : 3 ^ v ≤ n / 3 := by rw [Nat.pow_succ] at hle; omega
    by_cases h2 : 2 ≤ n / 3
    · have := ih (n / 3) h2 hv_le; omega
    · have : 3 ^ v = 1 := by omega
      have : v = 0 := by
        cases v with
        | zero => rfl
        | succ v' => rw [Nat.pow_succ] at this; have := Nat.one_le_pow v' 3 (by decide); omega
      rw [this] at hle; omega

theorem three_pow_le_imp_add2_le (v : Nat) : ∀ n : Nat, 3 ≤ n → 3 ^ v ≤ n → v + 2 ≤ n := by
  induction v with
  | zero => intro n hn _; omega
  | succ v ih =>
    intro n hn hle
    have hv_le : 3 ^ v ≤ n / 3 := by rw [Nat.pow_succ] at hle; omega
    by_cases h3 : 3 ≤ n / 3
    · have := ih (n / 3) h3 hv_le; omega
    · have h1 : 3 ^ v ≤ 2 := by omega
      have hv0 : v = 0 := by
        cases v with
        | zero => rfl
        | succ v' => rw [Nat.pow_succ] at h1; have := Nat.one_le_pow v' 3 (by decide); omega
      subst hv0; rw [Nat.pow_one] at hle; omega

/-- Key 3-adic divisibility 1: for all `k ≥ 1`, `j ≥ 2`, if `3^e ∣ k` then `3^(e+2) ∣ choose k j * 3^j`. -/
theorem three_val_choose_ge2 {k e j : Nat} (hk : 3 ^ e ∣ k) (hj : 2 ≤ j) :
    3 ^ (e + 2) ∣ choose k j * 3 ^ j := by
  cases k with
  | zero => simp [choose_gt 0 j (by omega)]
  | succ k' =>
    cases j with
    | zero => omega
    | succ j' =>
      have hmul := mul_choose_succ k' j'
      rcases exists_three_val (j' + 1) (by omega) with ⟨v, m, hjm, hm3⟩
      have h3v_le : 3 ^ v ≤ j' + 1 := by
        have hm1 : 1 ≤ m := by omega
        have := Nat.mul_le_mul_left (3 ^ v) hm1
        rw [Nat.mul_one, ← hjm] at this; exact this
      have hv_bound : v + 1 ≤ j' + 1 := three_pow_le_imp_add1_le v (j' + 1) hj h3v_le
      -- Multiply hmul by 3^(j'+1): (3^v * m) * (choose (k'+1) (j'+1) * 3^(j'+1)) = (k'+1) * choose k' j' * 3^(j'+1)
      have hdiv_rhs : 3 ^ (e + (j' + 1)) ∣ (k' + 1) * choose k' j' * 3 ^ (j' + 1) := by
        rcases hk with ⟨q, hq⟩
        refine ⟨q * choose k' j', ?_⟩
        rw [hq, Nat.pow_add]; grind
      have hdiv_lhs : 3 ^ (e + (j' + 1)) ∣ (3 ^ v * m) * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) := by
        rw [← hjm, ← Nat.mul_assoc, hmul]; exact hdiv_rhs
      have hcancel_v : 3 ^ (e + (j' + 1) - v) ∣ m * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) := by
        rcases hdiv_lhs with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hpow : 3 ^ (e + (j' + 1)) = 3 ^ v * 3 ^ (e + (j' + 1) - v) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, Nat.mul_assoc, Nat.mul_assoc] at hq
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by have := Nat.one_le_pow v 3 (by decide); omega)) hq
      -- Since gcd(3^d, m) = 1, 3^(e + (j'+1) - v) ∣ choose * 3^(j'+1)
      have hcop : ∀ d : Nat, Nat.gcd (3 ^ d) m = 1 := by
        have h3_dvd_g : ∀ n g : Nat, g ∣ 3 ^ n → 1 < g → 3 ∣ g := by
          intro n; induction n with
          | zero => intro g hd hgt; have := Nat.le_of_dvd (by decide) hd; omega
          | succ n ihn =>
            intro g hd hgt
            by_cases h3g : 3 ∣ g
            · exact h3g
            · exfalso
              have hcop_g : Nat.gcd 3 g = 1 := by
                have hle : Nat.gcd 3 g ≤ 3 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 3 g)
                have hpos : 0 < Nat.gcd 3 g := Nat.gcd_pos_of_pos_left g (by decide)
                have : Nat.gcd 3 g = 1 ∨ Nat.gcd 3 g = 2 ∨ Nat.gcd 3 g = 3 := by omega
                rcases this with h1 | h2 | h3
                · exact h1
                · have := Nat.gcd_dvd_left 3 g; rw [h2] at this; exact absurd this (by decide)
                · have := Nat.gcd_dvd_right 3 g; rw [h3] at this; exact absurd this h3g
              have hd' : g ∣ 3 ^ n := by
                rw [Nat.pow_succ] at hd
                have h1 : g ∣ g * 3 ^ n := Nat.dvd_mul_right g _
                have h2 : g ∣ Nat.gcd (g * 3 ^ n) (3 * 3 ^ n) := Nat.dvd_gcd h1 (by rwa [Nat.mul_comm])
                rw [Nat.gcd_mul_right, Nat.gcd_comm g 3, hcop_g, Nat.one_mul] at h2; exact h2
              exact h3g (ihn g hd' hgt)
        intro d
        by_cases hg : Nat.gcd (3 ^ d) m = 1
        · exact hg
        · exfalso
          have hg_pos : 0 < Nat.gcd (3 ^ d) m :=
            Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero (by have := Nat.one_le_pow d 3 (by decide); omega))
          have h3m := Nat.dvd_trans (h3_dvd_g d (Nat.gcd (3 ^ d) m) (Nat.gcd_dvd_left _ _) (by omega)) (Nat.gcd_dvd_right _ _)
          rcases h3m with ⟨c, hc⟩; omega
      have hdiv_fin : 3 ^ (e + (j' + 1) - v) ∣ choose (k' + 1) (j' + 1) * 3 ^ (j' + 1) := by
        have h1 : 3 ^ (e + (j' + 1) - v) ∣ 3 ^ (e + (j' + 1) - v) * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) :=
          Nat.dvd_mul_right _ _
        have h2 := Nat.dvd_gcd h1 hcancel_v
        rw [Nat.gcd_mul_right, hcop _, Nat.one_mul] at h2; exact h2
      have hge : e + 2 ≤ e + (j' + 1) - v := by
        -- For j' + 1 = 2: v = 0, e + 2 ≤ e + 2. For j' + 1 ≥ 3: v + 2 ≤ j' + 1!
        by_cases h2 : j' + 1 = 2
        · have hv0 : v = 0 := by
            rw [h2] at h3v_le
            cases v with | zero => rfl | succ v' => rw [Nat.pow_succ] at h3v_le; have := Nat.one_le_pow v' 3 (by decide); omega
          omega
        · have := three_pow_le_imp_add2_le v (j' + 1) (by omega) h3v_le; omega
      exact Nat.dvd_trans (Nat.pow_dvd_pow 3 hge) hdiv_fin

/-- Key 3-adic divisibility 2: for all `k ≥ 2`, `j ≥ 4`, if `3^e ∣ k * (k - 1)` then
    `3^(e+3) ∣ choose k j * 3^j`. -/
theorem three_val_choose_ge4 {k e j : Nat} (hk : 3 ^ e ∣ k * (k - 1)) (hj : 4 ≤ j) :
    3 ^ (e + 3) ∣ choose k j * 3 ^ j := by
  cases k with
  | zero => simp [choose_gt 0 j (by omega)]
  | succ k' =>
    cases k' with
    | zero => simp [choose_gt 1 j (by omega)]
    | succ k'' =>
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero => omega
        | succ j'' =>
          have hmul1 := mul_choose_succ (k'' + 1) (j'' + 1)
          have hmul2 := mul_choose_succ k'' j''
          have hmul : ((j'' + 2) * (j'' + 1)) * choose (k'' + 2) (j'' + 2) =
                      ((k'' + 2) * (k'' + 1)) * choose k'' j'' := by
            calc ((j'' + 2) * (j'' + 1)) * choose (k'' + 2) (j'' + 2)
                = (j'' + 1) * ((j'' + 2) * choose (k'' + 2) (j'' + 2)) := by grind
              _ = (j'' + 1) * ((k'' + 2) * choose (k'' + 1) (j'' + 1)) := by rw [hmul1]
              _ = (k'' + 2) * ((j'' + 1) * choose (k'' + 1) (j'' + 1)) := by grind
              _ = (k'' + 2) * ((k'' + 1) * choose k'' j'') := by rw [hmul2]
              _ = ((k'' + 2) * (k'' + 1)) * choose k'' j'' := by grind
          rcases exists_three_val ((j'' + 2) * (j'' + 1)) (Nat.mul_pos (by omega) (by omega)) with ⟨v, m, hjm, hm3⟩
          -- Helper: if 3 ∤ x then gcd(3^d, x) = 1
          have hcop_three_pow : ∀ (d x : Nat), ¬ 3 ∣ x → Nat.gcd (3 ^ d) x = 1 := by
            have h3_dvd_g : ∀ n g : Nat, g ∣ 3 ^ n → 1 < g → 3 ∣ g := by
              intro n; induction n with
              | zero => intro g hd hgt; have := Nat.le_of_dvd (by decide) hd; omega
              | succ n ihn =>
                intro g hd hgt
                by_cases h3g' : 3 ∣ g
                · exact h3g'
                · exfalso
                  have hcg : Nat.gcd 3 g = 1 := by
                    have hle : Nat.gcd 3 g ≤ 3 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 3 g)
                    have hpos : 0 < Nat.gcd 3 g := Nat.gcd_pos_of_pos_left g (by decide)
                    have : Nat.gcd 3 g = 1 ∨ Nat.gcd 3 g = 2 ∨ Nat.gcd 3 g = 3 := by omega
                    rcases this with h1 | h2 | h3
                    · exact h1
                    · have := Nat.gcd_dvd_left 3 g; rw [h2] at this; exact absurd this (by decide)
                    · have := Nat.gcd_dvd_right 3 g; rw [h3] at this; exact absurd this h3g'
                  have hd' : g ∣ 3 ^ n := by
                    rw [Nat.pow_succ] at hd
                    have h1 := Nat.dvd_mul_right g (3 ^ n)
                    have h2 := Nat.dvd_gcd h1 (by rwa [Nat.mul_comm] : g ∣ 3 * 3 ^ n)
                    rw [Nat.gcd_mul_right, Nat.gcd_comm g 3, hcg, Nat.one_mul] at h2; exact h2
                  exact h3g' (ihn g hd' hgt)
            intro d x hnx
            by_cases hg : Nat.gcd (3 ^ d) x = 1
            · exact hg
            · exfalso
              have hg_pos : 0 < Nat.gcd (3 ^ d) x :=
                Nat.gcd_pos_of_pos_left x (Nat.pos_of_ne_zero (by have := Nat.one_le_pow d 3 (by decide); omega))
              exact hnx (Nat.dvd_trans (h3_dvd_g d _ (Nat.gcd_dvd_left _ _) (by omega)) (Nat.gcd_dvd_right _ _))
          -- Since gcd(j''+2, j''+1) = 1, 3^v divides either (j''+2) or (j''+1), so 3^v ≤ j'' + 2!
          have h3v_le : 3 ^ v ≤ j'' + 2 := by
            have h3v_dvd : 3 ^ v ∣ (j'' + 2) * (j'' + 1) := ⟨m, hjm⟩
            have hcop_adj : Nat.gcd (j'' + 2) (j'' + 1) = 1 := by
              have h1 := Nat.gcd_dvd_left (j'' + 2) (j'' + 1)
              have h2 := Nat.gcd_dvd_right (j'' + 2) (j'' + 1)
              have h3 : Nat.gcd (j'' + 2) (j'' + 1) ∣ ((j'' + 2) - (j'' + 1)) := Nat.dvd_sub h1 h2
              have h4 : (j'' + 2) - (j'' + 1) = 1 := by omega
              rw [h4] at h3; exact Nat.eq_one_of_dvd_one h3
            have hor : 3 ^ v ∣ (j'' + 2) ∨ 3 ^ v ∣ (j'' + 1) := by
              by_cases h3a : 3 ∣ (j'' + 2)
              · left
                have hnd : ¬ 3 ∣ (j'' + 1) := by
                  intro h3b
                  have : 3 ∣ Nat.gcd (j'' + 2) (j'' + 1) := Nat.dvd_gcd h3a h3b
                  rw [hcop_adj] at this; exact absurd this (by decide)
                have hcop_b : Nat.gcd (3 ^ v) (j'' + 1) = 1 := hcop_three_pow v (j'' + 1) hnd
                have h1 := Nat.dvd_mul_right (3 ^ v) (j'' + 2)
                have h2 := Nat.dvd_gcd h1 (by rwa [Nat.mul_comm] : 3 ^ v ∣ (j'' + 1) * (j'' + 2))
                rw [Nat.gcd_mul_right, hcop_b, Nat.one_mul] at h2; exact h2
              · right
                have hcop_a : Nat.gcd (3 ^ v) (j'' + 2) = 1 := hcop_three_pow v (j'' + 2) h3a
                have h1 := Nat.dvd_mul_right (3 ^ v) (j'' + 1)
                have h2 := Nat.dvd_gcd h1 h3v_dvd
                rw [Nat.gcd_mul_right, hcop_a, Nat.one_mul] at h2; exact h2
            rcases hor with ha | hb
            · exact Nat.le_of_dvd (by omega) ha
            · exact Nat.le_trans (Nat.le_of_dvd (by omega) hb) (by omega)
          have hv_bound : v + 3 ≤ j'' + 2 := by
            have := three_pow_le_imp_add2_le v (j'' + 2) (by omega) h3v_le
            by_cases h4 : j'' + 2 = 4
            · have : v ≤ 1 := by
                rw [h4] at h3v_le
                cases v with
                | zero => omega
                | succ v' =>
                  cases v' with
                  | zero => omega
                  | succ v'' =>
                    rw [Nat.pow_succ, Nat.pow_succ] at h3v_le
                    have := Nat.one_le_pow v'' 3 (by decide)
                    omega
              omega
            · have h5 : 5 ≤ j'' + 2 := by omega
              cases v with
              | zero => omega
              | succ v' =>
                rw [Nat.pow_succ] at h3v_le
                have hv_le2 : 3 ^ v' ≤ (j'' + 2) / 3 := by omega
                by_cases h3d : 3 ≤ (j'' + 2) / 3
                · have := three_pow_le_imp_add2_le v' ((j'' + 2) / 3) h3d hv_le2
                  omega
                · have h1 : 3 ^ v' ≤ 2 := by omega
                  have : v' = 0 := by
                    cases v' with
                    | zero => rfl
                    | succ v'' => rw [Nat.pow_succ] at h1; have := Nat.one_le_pow v'' 3 (by decide); omega
                  omega
          -- Now cancel 3^v * m identically to three_val_choose_ge2:
          have hk_eq : (k'' + 2) - 1 = k'' + 1 := by omega
          rw [hk_eq] at hk
          have hdiv_rhs : 3 ^ (e + (j'' + 2)) ∣ ((k'' + 2) * (k'' + 1)) * choose k'' j'' * 3 ^ (j'' + 2) := by
            rcases hk with ⟨q, hq⟩
            refine ⟨q * choose k'' j'', ?_⟩
            rw [hq, Nat.pow_add]; grind
          have hdiv_lhs : 3 ^ (e + (j'' + 2)) ∣ (3 ^ v * m) * (choose (k'' + 2) (j'' + 2) * 3 ^ (j'' + 2)) := by
            rw [← hjm, ← Nat.mul_assoc, hmul]; exact hdiv_rhs
          have hcancel_v : 3 ^ (e + (j'' + 2) - v) ∣ m * (choose (k'' + 2) (j'' + 2) * 3 ^ (j'' + 2)) := by
            rcases hdiv_lhs with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            have hpow : 3 ^ (e + (j'' + 2)) = 3 ^ v * 3 ^ (e + (j'' + 2) - v) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [hpow, Nat.mul_assoc, Nat.mul_assoc] at hq
            exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by have := Nat.one_le_pow v 3 (by decide); omega)) hq
          have hcop : Nat.gcd (3 ^ (e + (j'' + 2) - v)) m = 1 :=
            hcop_three_pow (e + (j'' + 2) - v) m (by intro ⟨c, hc⟩; omega)
          have hdiv_fin : 3 ^ (e + (j'' + 2) - v) ∣ choose (k'' + 2) (j'' + 2) * 3 ^ (j'' + 2) := by
            have h1 := Nat.dvd_mul_right (3 ^ (e + (j'' + 2) - v)) (choose (k'' + 2) (j'' + 2) * 3 ^ (j'' + 2))
            have h2 := Nat.dvd_gcd h1 hcancel_v
            rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h2; exact h2
          exact Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : e + 3 ≤ e + (j'' + 2) - v)) hdiv_fin

/-- Helper: if `d ∣ (f j).c` for all `j ∈ [s, n)`, then `d ∣ (sum_range f n).c - (sum_range f s).c`. -/
theorem dvd_sum_range_c_tail {d : Int} {f : Nat → ZTheta} {s : Nat}
    (h : ∀ j : Nat, s ≤ j → d ∣ (f j).c) :
    ∀ n : Nat, s ≤ n → d ∣ ((sum_range f n).c - (sum_range f s).c) := by
  intro n; induction n with
  | zero =>
    intro hle; have hs0 : s = 0 := by omega
    subst hs0; exact ⟨0, by omega⟩
  | succ n ih =>
    intro hle
    by_cases hsn : s ≤ n
    · rcases ih hsn with ⟨q1, hq1⟩
      rcases h n hsn with ⟨q2, hq2⟩
      refine ⟨q1 + q2, ?_⟩
      show (sum_range f n).c + (f n).c - (sum_range f s).c = d * (q1 + q2)
      grind
    · have hseq : s = n + 1 := by omega
      subst hseq; exact ⟨0, by omega⟩

theorem dvd_scale_c {d k : Int} {x : ZTheta} (h : d ∣ k) : d ∣ (scale k x).c := by
  rcases h with ⟨q, hq⟩
  refine ⟨q * x.c, ?_⟩
  show k * x.c = d * (q * x.c); rw [hq]; grind

theorem three_pow_nat_dvd_int {d a b : Nat} (h : 3 ^ d ∣ a * 3 ^ b) :
    ((3 ^ d : Nat) : Int) ∣ ((a : Int) * (-3 : Int) ^ b) := by
  have habs : ((a * 3 ^ b : Nat) : Int) ∣ ((a : Int) * (-3 : Int) ^ b) := by
    refine ⟨(-1 : Int) ^ b, ?_⟩
    have hneg : (-3 : Int) ^ b = (3 ^ b : Nat) * (-1 : Int) ^ b := by
      clear h
      induction b with
      | zero => simp
      | succ n ih => rw [Int.pow_succ, Nat.pow_succ, Int.natCast_mul, Int.pow_succ, ih]; grind
    rw [hneg, Int.natCast_mul]; grind
  exact Int.dvd_trans (Int.ofNat_dvd.mpr h) habs

/-- **Skolem's 3-Adic Theorem for `θ^n`**:
    for all `n : Nat`, `(θ^n).c = 0 ↔ n = 0 ∨ n = 1 ∨ n = 3`. -/
theorem theta_pow_c_eq_zero_iff (n : Nat) :
    (theta ^ n).c = 0 ↔ n = 0 ∨ n = 1 ∨ n = 3 := by
  constructor
  · intro hc0
    let k := n / 3
    let r := n % 3
    have hn : n = 3 * k + r := by omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with hr0 | hr1 | hr2
    · -- Case r = 0: n = 3k
      rw [hn, hr0, Nat.add_zero, theta_three_mul_pow k] at hc0
      by_cases hk2 : 2 ≤ k
      · exfalso
        rcases exists_three_val (k * (k - 1)) (by
          have : 1 ≤ k - 1 := by omega
          exact Nat.mul_pos (by omega) this) with ⟨e, m, hkm, hm3⟩
        have htail : ((3 ^ (e + 3) : Nat) : Int) ∣
            ((sum_range (binomTerm k) (k + 1)).c - (sum_range (binomTerm k) 3).c) := by
          apply dvd_sum_range_c_tail _ (k + 1) (by omega)
          intro j hj
          by_cases hj3 : j = 3
          · subst hj3
            have hc3 : (binomTerm k 3).c = 0 := by
              unfold binomTerm; rw [theta_cube]; show _ * 0 = 0; grind
            rw [hc3]; exact ⟨0, by grind⟩
          · have hj4 : 4 ≤ j := by omega
            apply dvd_scale_c
            exact three_pow_nat_dvd_int (three_val_choose_ge4 ⟨m, hkm⟩ hj4)
        -- (sum_range (binomTerm k) 3).c = 9 * choose k 2
        have hhead : (sum_range (binomTerm k) 3).c = 9 * (choose k 2 : Int) := by
          have hadd_c : ∀ x y : ZTheta, (x + y).c = x.c + y.c := fun _ _ => rfl
          have hscale_c : ∀ s : Int, ∀ x : ZTheta, (scale s x).c = s * x.c := fun _ _ => rfl
          simp only [sum_range, binomTerm, hadd_c, hscale_c]
          have h0 : (theta ^ 0).c = 0 := rfl
          have h1 : (theta ^ 1).c = 0 := rfl
          have h2 : (theta ^ 2).c = 1 := rfl
          have hz : (0 : ZTheta).c = 0 := rfl
          have hneg9 : (-3 : Int) ^ 2 = 9 := by decide
          rw [hz, h0, h1, h2, hneg9]; grind
        rw [hc0, hhead] at htail
        have hdiv : ((3 ^ (e + 3) : Nat) : Int) ∣ (9 * (choose k 2 : Int)) := by
          rcases htail with ⟨q, hq⟩; exact ⟨-q, by grind⟩
        have hdiv_nat : 3 ^ (e + 3) ∣ 9 * choose k 2 := Int.ofNat_dvd.mp hdiv
        have hdiv2 : 3 ^ (e + 3) ∣ 9 * (2 * choose k 2) := by
          rcases hdiv_nat with ⟨q, hq⟩; exact ⟨2 * q, by grind⟩
        rw [choose_two k, hkm] at hdiv2
        have h9 : 9 * (3 ^ e * m) = 3 ^ (e + 2) * m := by
          rw [Nat.pow_succ, Nat.pow_succ]; grind
        rw [h9] at hdiv2
        rcases hdiv2 with ⟨q, hq⟩
        have hpow_split : 3 ^ (e + 3) = 3 ^ (e + 2) * 3 := Nat.pow_succ 3 (e + 2)
        rw [hpow_split, Nat.mul_assoc] at hq
        have h3m : m = 3 * q :=
          Nat.eq_of_mul_eq_mul_left
            (Nat.pos_of_ne_zero (by have := Nat.one_le_pow (e + 2) 3 (by decide); omega)) hq
        omega
      · have : k = 0 ∨ k = 1 := by omega
        rcases this with hk | hk
        · left; omega
        · right; right; omega
    · -- Case r = 1: n = 3k + 1
      rw [hn, hr1, pow_add, pow_one, mul_comm, theta_three_mul_pow k, mul_sum_range] at hc0
      by_cases hk1 : 1 ≤ k
      · exfalso
        rcases exists_three_val k hk1 with ⟨e, m, hkm, hm3⟩
        have htail : ((3 ^ (e + 2) : Nat) : Int) ∣
            ((sum_range (fun j => theta * binomTerm k j) (k + 1)).c -
             (sum_range (fun j => theta * binomTerm k j) 2).c) := by
          apply dvd_sum_range_c_tail _ (k + 1) (by omega)
          intro j hj
          have hscale : theta * binomTerm k j =
              scale ((choose k j : Int) * (-3 : Int) ^ j) (theta * theta ^ j) := by
            unfold binomTerm; exact scale_mul_right _ _ _
          rw [hscale]
          apply dvd_scale_c
          exact three_pow_nat_dvd_int (three_val_choose_ge2 ⟨m, hkm⟩ hj)
        have hhead : (sum_range (fun j => theta * binomTerm k j) 2).c = -3 * (k : Int) := by
          simp only [sum_range, binomTerm]
          have h0 : (theta * scale ((choose k 0 : Int) * (-3 : Int) ^ 0) (theta ^ 0)).c = 0 := by
            rw [scale_mul_right]; show _ * 0 = 0; grind
          have h1 : (theta * scale ((choose k 1 : Int) * (-3 : Int) ^ 1) (theta ^ 1)).c = -3 * (k : Int) := by
            rw [scale_mul_right, choose_one k]
            have ht2 : (theta * theta ^ 1).c = 1 := by decide
            show ((k : Int) * (-3 : Int) ^ 1) * (theta * theta ^ 1).c = -3 * (k : Int)
            rw [ht2, Int.pow_one]; grind
          show (0 + (theta * scale _ (theta ^ 0))).c + (theta * scale _ (theta ^ 1)).c = _
          rw [zero_add, h0, h1]; omega
        rw [hc0, hhead] at htail
        have hdiv : ((3 ^ (e + 2) : Nat) : Int) ∣ (3 * (k : Int)) := by
          rcases htail with ⟨q, hq⟩; exact ⟨q, by omega⟩
        have hdiv_nat : 3 ^ (e + 2) ∣ 3 * k := Int.ofNat_dvd.mp hdiv
        rw [hkm] at hdiv_nat
        have h3 : 3 * (3 ^ e * m) = 3 ^ (e + 1) * m := by rw [Nat.pow_succ]; grind
        rw [h3] at hdiv_nat
        rcases hdiv_nat with ⟨q, hq⟩
        have hpow_split : 3 ^ (e + 2) = 3 ^ (e + 1) * 3 := Nat.pow_succ 3 (e + 1)
        rw [hpow_split, Nat.mul_assoc] at hq
        have h3m : m = 3 * q :=
          Nat.eq_of_mul_eq_mul_left
            (Nat.pos_of_ne_zero (by have := Nat.one_le_pow (e + 1) 3 (by decide); omega)) hq
        omega
      · right; left; omega
    · -- Case r = 2: n = 3k + 2 → c ≡ 1 (mod 3), impossible!
      exfalso
      rw [hn, hr2, pow_add, mul_comm, theta_three_mul_pow k, mul_sum_range] at hc0
      have htail : (3 : Int) ∣
          ((sum_range (fun j => theta ^ 2 * binomTerm k j) (k + 1)).c -
           (sum_range (fun j => theta ^ 2 * binomTerm k j) 1).c) := by
        apply dvd_sum_range_c_tail _ (k + 1) (by omega)
        intro j hj
        have hscale : theta ^ 2 * binomTerm k j =
            scale ((choose k j : Int) * (-3 : Int) ^ j) (theta ^ 2 * theta ^ j) := by
          unfold binomTerm; exact scale_mul_right _ _ _
        rw [hscale]
        apply dvd_scale_c
        cases j with
        | zero => omega
        | succ j' =>
          refine ⟨-(choose k (j' + 1) : Int) * (-3 : Int) ^ j', ?_⟩
          rw [Int.pow_succ]; grind
      have hhead : (sum_range (fun j => theta ^ 2 * binomTerm k j) 1).c = 1 := by
        simp only [sum_range, binomTerm, zero_add]
        rw [scale_mul_right]
        show ((choose k 0 : Int) * (-3 : Int) ^ 0) * (theta ^ 2 * theta ^ 0).c = 1
        have h1 : (theta ^ 2 * theta ^ 0).c = 1 := by decide
        rw [h1]; simp [choose]
      rw [hc0, hhead] at htail
      rcases htail with ⟨q, hq⟩; omega
  · rintro (rfl | rfl | rfl) <;> decide

/-! ### 5. Complete Solution of the Cubic Thue Equation & Exclusion of Even `W_5(y) = v^3` -/

/-- **Complete Solution of the Entry 035 Cubic Thue Equation**:
    `A^3 + 3 A^2 B + 6 A B^2 + 3 B^3 = -1 ↔ (A, B) ∈ {(-1, 0), (-1, 1), (2, -3)}`. -/
theorem thue_W5_all_solutions (A B : Int) :
    A ^ 3 + 3 * A ^ 2 * B + 6 * A * B ^ 2 + 3 * B ^ 3 = -1 ↔
    (A = -1 ∧ B = 0) ∨ (A = -1 ∧ B = 1) ∨ (A = 2 ∧ B = -3) := by
  constructor
  · intro heq
    let v : ZTheta := ⟨-(A + B), B, 0⟩
    have hn : norm v = 1 := by
      dsimp only [v]; unfold norm
      simp only [Int.pow_succ, Int.pow_zero] at heq
      grind
    rcases ztheta_unit_is_pow v hn with ⟨n, hvn⟩ | ⟨n, hvn⟩
    · have hc0 : (theta ^ n).c = 0 := by rw [← hvn]
      rcases (theta_pow_c_eq_zero_iff n).mp hc0 with rfl | rfl | rfl
      · have ha : -(A + B) = 1 := congrArg ZTheta.a hvn
        have hb : B = 0 := congrArg ZTheta.b hvn
        left; omega
      · have ha : -(A + B) = 0 := congrArg ZTheta.a hvn
        have hb : B = 1 := congrArg ZTheta.b hvn
        right; left; omega
      · have ha : -(A + B) = 1 := by rw [theta_cube] at hvn; exact congrArg ZTheta.a hvn
        have hb : B = -3 := by rw [theta_cube] at hvn; exact congrArg ZTheta.b hvn
        right; right; omega
    · exfalso
      have hc0 : (thetaInv ^ (n + 1)).c = 0 := by rw [← hvn]
      exact thetaInv_pow_c_ne_zero n hc0
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- **Complete Characterization of `W_5(y) = v^3` Solutions from Entry 035's Thue System**:
    the ONLY integer `y` satisfying the Entry 035 Thue system is `y = 1 ∨ y = -1`. -/
theorem W5_thue_implies_y_pm_one {y A B : Int}
    (hthue : A ^ 3 + 3 * A ^ 2 * B + 6 * A * B ^ 2 + 3 * B ^ 3 = -1)
    (hy : 4 * y ^ 2 - 2 = 3 * A ^ 2 * B + 3 * A * B ^ 2 + 2 * B ^ 3) :
    y = 1 ∨ y = -1 := by
  rcases (thue_W5_all_solutions A B).mp hthue with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- (A, B) = (-1, 0) → 4 y^2 - 2 = 0, impossible!
    have h4 : 4 * y ^ 2 = 2 := by omega
    have : (4 * y ^ 2) % 4 = 0 := by
      have : 4 * y ^ 2 = 4 * (y ^ 2) := rfl
      exact Int.mul_emod_right 4 _
    omega
  · -- (A, B) = (-1, 1) → 4 y^2 - 2 = 2 → y^2 = 1 → y = ±1
    have hsq : y ^ 2 = 1 := by omega
    have h1 : (y.natAbs * y.natAbs : Nat) = 1 := by
      have : ((y.natAbs * y.natAbs : Nat) : Int) = y ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
    have := Nat.eq_one_of_mul_eq_one_right h1
    omega
  · -- (A, B) = (2, -3) → 4 y^2 - 2 = -36 → 4 y^2 = -34 < 0, impossible!
    have := int_pow2_nonneg y
    omega

/-- **Unconditional Exclusion for Even `y`**:
    no even integer `y` can satisfy Entry 035's Thue system (hence for EVERY even `y` with
    `5 ∤ y`, `W_5(y) = 16 y^4 - 20 y^2 + 5` is NEVER a cube!). -/
theorem W5_thue_no_even_y {y A B : Int} (hy_even : 2 ∣ y)
    (hthue : A ^ 3 + 3 * A ^ 2 * B + 6 * A * B ^ 2 + 3 * B ^ 3 = -1)
    (hy : 4 * y ^ 2 - 2 = 3 * A ^ 2 * B + 3 * A * B ^ 2 + 2 * B ^ 3) : False := by
  rcases W5_thue_implies_y_pm_one hthue hy with rfl | rfl <;>
    (rcases hy_even with ⟨k, hk⟩; omega)

end ZTheta

#print axioms ZTheta.ztheta_unit_is_pow
#print axioms ZTheta.thetaInv_pow_c_ne_zero
#print axioms ZTheta.theta_pow_c_eq_zero_iff
#print axioms ZTheta.thue_W5_all_solutions
#print axioms ZTheta.W5_thue_implies_y_pm_one
#print axioms ZTheta.W5_thue_no_even_y

end W5CubicThueComplete
