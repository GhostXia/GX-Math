/-
  ChebyshevOddSquareRunge.lean
  ----------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Entry 046: Runge-type consecutive-square squeezes for odd Chebyshev quotients
    `W_n(y) = T_n(y) / y`  (n >= 3 odd),
  showing that `W_n(y)` is never a perfect square for `|y| >= 2`.

  Definitions (self-contained):
    * `chebT n y` is Chebyshev's `T_n(y)`, defined by
      `T_0 = 1`, `T_1 = y`, `T_{n+2} = 2 y T_{n+1} - T_n`;
    * `chebWk k y` is the odd quotient indexed by `k`, with `W_{2k+1}(y) = chebWk k y`,
      defined by `W_1 = 1`, `W_3 = 4 y^2 - 3`,
      `W_{2k+5} = (4 y^2 - 2) W_{2k+3} - W_{2k+1}`;
    * `chebW n y = chebWk (n / 2) y`; for odd `n`, `chebT n y = y * chebW n y`.

  Main results (all over the standard axioms [propext, Classical.choice, Quot.sound]):
    1. `chebT_eq_y_mul_chebW`: for every odd `n`, `T_n(y) = y * W_n(y)`.
    2. `no_square_of_between`: if `0 <= a` and `a^2 < N < (a+1)^2` in `Int`,
       then `N` is not a square.
    3. Explicit squeezes and non-square theorems for:
       - n = 3:  `(2y-1)^2 < W_3(y) < (2y)^2`;
       - n = 5:  `(4y^2-3)^2 < W_5(y) < (4y^2-2)^2`;
       - n = 7:  `(8y^3-7y)^2 < W_7(y) < (8y^3-7y+1)^2`;
       - n = 9:  `(P(y)-1)^2 < W_9(y) < P(y)^2`, `P(y) = 16y^4-18y^2+4`;
       - n = 11 (scaled by 4): `(Q(y)-1)^2 < 16 W_11(y) < Q(y)^2`,
         `Q(y) = 128y^5-176y^3+55y`;
       - n = 13 (scaled by 16): `(Q(y)-1)^2 < 256 W_13(y) < Q(y)^2`,
         `Q(y) = 1024y^6-1664y^4+728y^2-65`.
       In every case the same statement holds for `y <= -2` by the evenness of `W_n`.

  Runge-method context.  For odd n = 2k+1 the square root of W_n(y) has a power-series
  expansion in 1/y whose polynomial part P_n(y) has rational coefficients with power-of-two
  denominators (for n = 11, 4 P_11 = 128y^5-176y^3+55y; for n = 13, 16 P_13 is the
  polynomial used above).  Multiplying by a square m^2 clears the denominators, and
  the two consecutive squares `(m P_n - 1)^2` and `(m P_n)^2` squeeze `m^2 W_n(y)` for
  `|y| >= 2` in the degrees verified here.  The general all-odd-n version requires a
  uniform proof that these denominators are powers of two, a uniform sign/size estimate
  for the first omitted term, and handling of the finitely many small `|y|` exceptions
  when the scaled polynomial is shifted; those general estimates are not formalized here.
-/

namespace ChebyshevOddSquareRunge

/-! ### 1. Chebyshev `T_n` and the odd quotient `W_n` -/

/-- Chebyshev polynomials of the first kind: `T_0 = 1`, `T_1 = x`,
    `T_{n+2} = 2 x T_{n+1} - T_n`. -/
def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

/-- The odd Chebyshev quotient indexed by `k`: `chebWk k y = W_{2k+1}(y) = T_{2k+1}(y)/y`.
    Recurrence: `W_1 = 1`, `W_3 = 4y^2-3`, `W_{2k+5} = (4y^2-2) W_{2k+3} - W_{2k+1}`. -/
def chebWk : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 4 * x * x - 3
  | k + 2, x => (4 * x * x - 2) * chebWk (k + 1) x - chebWk k x

/-- The quotient `W_n(y)` for all indices `n`; for odd `n` it equals `T_n(y)/y`. -/
def chebW (n : Nat) (y : Int) : Int := chebWk (n / 2) y

/-- The step-two recurrence for `T_n`:
    `T_{n+4}(y) = (4y^2 - 2) T_{n+2}(y) - T_n(y)`. -/
theorem chebT_step_two (y : Int) (n : Nat) :
    chebT (n + 4) y = (4 * y * y - 2) * chebT (n + 2) y - chebT n y := by
  have h1 : chebT (n + 4) y = 2 * y * chebT (n + 3) y - chebT (n + 2) y := rfl
  have h2 : chebT (n + 3) y = 2 * y * chebT (n + 2) y - chebT (n + 1) y := rfl
  have h3 : chebT (n + 2) y = 2 * y * chebT (n + 1) y - chebT n y := rfl
  rw [h1, h2, h3]
  grind

/-- `T_{2k+1}(y) = y * W_{2k+1}(y)`. -/
theorem chebT_odd_eq_mul_chebWk (y : Int) :
    ∀ k : Nat, chebT (2 * k + 1) y = y * chebWk k y
  | 0 => by simp [chebT, chebWk]
  | 1 => by
      show chebT 3 y = y * chebWk 1 y
      simp [chebT, chebWk]
      grind
  | k + 2 => by
      have ih1 := chebT_odd_eq_mul_chebWk y (k + 1)
      have ih0 := chebT_odd_eq_mul_chebWk y k
      have hstep := chebT_step_two y (2 * k + 1)
      have heq4 : 2 * (k + 2) + 1 = 2 * k + 1 + 4 := by omega
      have heq2 : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
      rw [heq4, hstep, ← heq2, ih1, ih0]
      simp only [chebWk]
      grind

/-- For every odd `n`, `T_n(y) = y * W_n(y)`. -/
theorem chebT_eq_y_mul_chebW {n : Nat} (hn : n % 2 = 1) (y : Int) :
    chebT n y = y * chebW n y := by
  have hdiv : n = 2 * (n / 2) + 1 := by
    have h := Nat.div_add_mod n 2
    omega
  rw [hdiv, chebT_odd_eq_mul_chebWk]
  have hd2 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
  simp [chebW, hd2]

/-- `W_{2k+1}` is even: `W_{2k+1}(-y) = W_{2k+1}(y)`. -/
theorem chebWk_neg : ∀ (k : Nat) (y : Int), chebWk k (-y) = chebWk k y
  | 0, _ => rfl
  | 1, y => by simp [chebWk]; grind
  | k + 2, y => by
      rw [chebWk, chebWk, chebWk_neg (k + 1) y, chebWk_neg k y]
      have h : 4 * (-y) * (-y) - 2 = 4 * y * y - 2 := by grind
      rw [h]

theorem chebW_odd_neg (k : Nat) (y : Int) :
    chebW (2 * k + 1) (-y) = chebW (2 * k + 1) y := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [chebW, hdiv, chebWk_neg]

/-! ### 2. A square-gap criterion -/

theorem sq_lt_sq_iff_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 < b ^ 2 ↔ a < b := by
  constructor
  · intro h
    by_cases hab : a < b
    · exact hab
    · exfalso
      have hbale : b ≤ a := by omega
      have hsq : b * b ≤ a * a := Int.mul_le_mul hbale hbale hb ha
      have h1 : b ^ 2 = b * b := by simp [Int.pow_succ, Int.pow_zero]
      have h2 : a ^ 2 = a * a := by simp [Int.pow_succ, Int.pow_zero]
      rw [h1, h2] at h
      omega
  · intro h
    have hdiff : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by
      simp [Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < (b - a) * (b + a) := Int.mul_pos (by omega) (by omega)
    omega

/-- If `0 <= a` and `a^2 < N < (a+1)^2`, then `N` is not an integer square. -/
theorem no_square_of_between {N a : Int} (ha : 0 ≤ a)
    (h1 : a ^ 2 < N) (h2 : N < (a + 1) ^ 2) :
    ∀ v : Int, N ≠ v ^ 2 := by
  intro v hv
  let w : Int := (v.natAbs : Int)
  have hw0 : 0 ≤ w := by
    dsimp [w]
    exact Int.natCast_nonneg v.natAbs
  have hw2 : w ^ 2 = v ^ 2 := by
    dsimp [w]
    have hnat : ((v.natAbs * v.natAbs : Nat) : Int) = v * v := Int.natAbs_mul_self
    calc
      ((v.natAbs : Int)) ^ 2 = ((v.natAbs * v.natAbs : Nat) : Int) := by
        rw [Int.pow_succ, Int.pow_one, Int.natCast_mul]
      _ = v * v := hnat
      _ = v ^ 2 := by rw [Int.pow_succ, Int.pow_one]
  have h1' : a ^ 2 < w ^ 2 := by
    have h := h1
    rw [hv, ← hw2] at h
    exact h
  have h2' : w ^ 2 < (a + 1) ^ 2 := by
    have h := h2
    rw [hv, ← hw2] at h
    exact h
  have haw : a < w := (sq_lt_sq_iff_of_nonneg ha hw0).mp h1'
  have ha1 : 0 ≤ a + 1 := by omega
  have hwa : w < a + 1 := (sq_lt_sq_iff_of_nonneg hw0 ha1).mp h2'
  omega

/-! ### 3. Elementary bounds for `y >= 2` -/

theorem y2_ge_four {y : Int} (hy : 2 ≤ y) : 4 ≤ y ^ 2 := by
  have h : y ^ 2 = y * y := by simp [Int.pow_succ, Int.pow_zero]
  rw [h]
  have hle : 2 * 2 ≤ y * y := Int.mul_le_mul hy hy (by decide) (by omega)
  simpa using hle

theorem y4_ge_four_y2 {y : Int} (hy : 2 ≤ y) : 4 * y ^ 2 ≤ y ^ 4 := by
  have h2 : 4 ≤ y ^ 2 := y2_ge_four hy
  have h0 : 0 ≤ y ^ 2 := by omega
  have h : 4 * y ^ 2 ≤ y ^ 2 * y ^ 2 :=
    Int.mul_le_mul h2 (by omega) h0 h0
  have heq : y ^ 2 * y ^ 2 = y ^ 4 := by
    simp [Int.pow_succ, Int.pow_zero]
    grind
  rwa [heq] at h

/-- `|y| >= 2` written without absolute values. -/
def AbsGeTwo (y : Int) : Prop := 2 ≤ y ∨ y ≤ -2

/-! ### 4. Degree 3 -/

/-- Squeeze for `W_3(y) = 4y^2 - 3`: `(2y-1)^2 < W_3(y) < (2y)^2` for `y >= 2`. -/
theorem chebW3_between (y : Int) (hy : 2 ≤ y) :
    (2 * y - 1) ^ 2 < chebW 3 y ∧ chebW 3 y < (2 * y) ^ 2 := by
  constructor
  · have hdiff : chebW 3 y - (2 * y - 1) ^ 2 = 4 * (y - 1) := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < 4 * (y - 1) := Int.mul_pos (by decide) (by omega)
    omega
  · have hdiff : (2 * y) ^ 2 - chebW 3 y = 3 := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    omega

theorem chebW3_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 3 y ≠ v ^ 2 := by
  have h := chebW3_between y hy
  have h2 : chebW 3 y < (2 * y - 1 + 1) ^ 2 := by
    have hrec : 2 * y - 1 + 1 = 2 * y := by omega
    rw [hrec]
    exact h.2
  exact no_square_of_between (by omega) h.1 h2 v

theorem chebW3_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 3 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW3_not_square_pos hy
  · have hsymm : chebW 3 (-y) = chebW 3 y := by
      have h := chebW_odd_neg 1 y
      simpa using h
    rw [← hsymm]
    exact chebW3_not_square_pos (y := -y) (by omega)

/-! ### 5. Degree 5 -/

theorem chebW5_between (y : Int) (hy : 2 ≤ y) :
    (4 * y ^ 2 - 3) ^ 2 < chebW 5 y ∧ chebW 5 y < (4 * y ^ 2 - 2) ^ 2 := by
  have hu : 4 ≤ y ^ 2 := y2_ge_four hy
  constructor
  · have hdiff : chebW 5 y - (4 * y ^ 2 - 3) ^ 2 = 4 * (y ^ 2 - 1) := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < 4 * (y ^ 2 - 1) := Int.mul_pos (by decide) (by omega)
    omega
  · have hdiff : (4 * y ^ 2 - 2) ^ 2 - chebW 5 y = 4 * y ^ 2 - 1 := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    omega

theorem chebW5_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 5 y ≠ v ^ 2 := by
  have h := chebW5_between y hy
  have h2 : chebW 5 y < (4 * y ^ 2 - 3 + 1) ^ 2 := by
    have hrec : 4 * y ^ 2 - 3 + 1 = 4 * y ^ 2 - 2 := by omega
    rw [hrec]
    exact h.2
  have h0 : 0 ≤ 4 * y ^ 2 - 3 := by
    have hu : 4 ≤ y ^ 2 := y2_ge_four hy
    omega
  exact no_square_of_between h0 h.1 h2 v

theorem chebW5_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 5 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW5_not_square_pos hy
  · have hsymm : chebW 5 (-y) = chebW 5 y := by
      have h := chebW_odd_neg 2 y
      simpa using h
    rw [← hsymm]
    exact chebW5_not_square_pos (y := -y) (by omega)

/-! ### 6. Degree 7 -/

theorem chebW7_between (y : Int) (hy : 2 ≤ y) :
    (8 * y ^ 3 - 7 * y) ^ 2 < chebW 7 y ∧
      chebW 7 y < (8 * y ^ 3 - 7 * y + 1) ^ 2 := by
  have hu : 4 ≤ y ^ 2 := y2_ge_four hy
  constructor
  · have hdiff : chebW 7 y - (8 * y ^ 3 - 7 * y) ^ 2 = 7 * (y ^ 2 - 1) := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < 7 * (y ^ 2 - 1) := Int.mul_pos (by decide) (by omega)
    omega
  · have hdiff : (8 * y ^ 3 - 7 * y + 1) ^ 2 - chebW 7 y =
        16 * y ^ 3 - 7 * y ^ 2 - 14 * y + 8 := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hdecomp : 16 * y ^ 3 - 7 * y ^ 2 - 14 * y + 8 =
        (y - 2) * (16 * y ^ 2 + 25 * y + 36) + 80 := by
      simp [Int.pow_succ, Int.pow_zero]
      grind
    have hquad : 0 ≤ 16 * y ^ 2 + 25 * y + 36 := by
      have hsq : 0 ≤ y ^ 2 := Int.sq_nonneg y
      omega
    have hmul : 0 ≤ (y - 2) * (16 * y ^ 2 + 25 * y + 36) :=
      Int.mul_nonneg (by omega) hquad
    omega

theorem chebW7_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 7 y ≠ v ^ 2 := by
  have h := chebW7_between y hy
  have h2 : chebW 7 y < (8 * y ^ 3 - 7 * y + 1) ^ 2 := h.2
  have h0 : 0 ≤ 8 * y ^ 3 - 7 * y := by
    have hu : 4 ≤ y ^ 2 := y2_ge_four hy
    have hlin : 0 ≤ 8 * y ^ 2 - 7 := by omega
    have heq : y * (8 * y ^ 2 - 7) = 8 * y ^ 3 - 7 * y := by
      simp [Int.pow_succ, Int.pow_zero]
      grind
    rw [← heq]
    exact Int.mul_nonneg (by omega) hlin
  exact no_square_of_between h0 h.1 h2 v

theorem chebW7_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 7 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW7_not_square_pos hy
  · have hsymm : chebW 7 (-y) = chebW 7 y := by
      have h := chebW_odd_neg 3 y
      simpa using h
    rw [← hsymm]
    exact chebW7_not_square_pos (y := -y) (by omega)

/-! ### 7. Degree 9 -/

theorem chebW9_between (y : Int) (hy : 2 ≤ y) :
    (16 * y ^ 4 - 18 * y ^ 2 + 4 - 1) ^ 2 < chebW 9 y ∧
      chebW 9 y < (16 * y ^ 4 - 18 * y ^ 2 + 4) ^ 2 := by
  have hu : 4 ≤ y ^ 2 := y2_ge_four hy
  constructor
  · have hdiff : chebW 9 y - (16 * y ^ 4 - 18 * y ^ 2 + 4 - 1) ^ 2 =
        12 * y ^ 2 * (y ^ 2 - 1) := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < 12 * y ^ 2 * (y ^ 2 - 1) :=
      Int.mul_pos (Int.mul_pos (by decide) (by omega)) (by omega)
    omega
  · have hdiff : (16 * y ^ 4 - 18 * y ^ 2 + 4) ^ 2 - chebW 9 y =
        20 * y ^ 4 - 24 * y ^ 2 + 7 := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < 20 * y ^ 4 - 24 * y ^ 2 + 7 := by
      have hlin : 0 < 20 * y ^ 2 - 24 := by omega
      have hmul : 0 < y ^ 2 * (20 * y ^ 2 - 24) := Int.mul_pos (by omega) hlin
      have heq : y ^ 2 * (20 * y ^ 2 - 24) = 20 * y ^ 4 - 24 * y ^ 2 := by
        simp [Int.pow_succ, Int.pow_zero]
        grind
      omega
    omega

theorem chebW9_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 9 y ≠ v ^ 2 := by
  have h := chebW9_between y hy
  have h2 : chebW 9 y < (16 * y ^ 4 - 18 * y ^ 2 + 4 - 1 + 1) ^ 2 := by
    have hrec : 16 * y ^ 4 - 18 * y ^ 2 + 4 - 1 + 1 = 16 * y ^ 4 - 18 * y ^ 2 + 4 := by omega
    rw [hrec]
    exact h.2
  have h0 : 0 ≤ 16 * y ^ 4 - 18 * y ^ 2 + 4 - 1 := by
    have hu : 4 ≤ y ^ 2 := y2_ge_four hy
    have hlin : 0 < 16 * y ^ 2 - 18 := by omega
    have hmul : 0 < y ^ 2 * (16 * y ^ 2 - 18) := Int.mul_pos (by omega) hlin
    have heq : y ^ 2 * (16 * y ^ 2 - 18) = 16 * y ^ 4 - 18 * y ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero]
      grind
    omega
  exact no_square_of_between h0 h.1 h2 v

theorem chebW9_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 9 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW9_not_square_pos hy
  · have hsymm : chebW 9 (-y) = chebW 9 y := by
      have h := chebW_odd_neg 4 y
      simpa using h
    rw [← hsymm]
    exact chebW9_not_square_pos (y := -y) (by omega)

/-! ### 8. Degree 11 (scaled by 4) -/

theorem chebW11_between_scaled (y : Int) (hy : 2 ≤ y) :
    (128 * y ^ 5 - 176 * y ^ 3 + 55 * y - 1) ^ 2 < 16 * chebW 11 y ∧
      16 * chebW 11 y < (128 * y ^ 5 - 176 * y ^ 3 + 55 * y) ^ 2 := by
  have hu : 4 ≤ y ^ 2 := y2_ge_four hy
  constructor
  · have hdiff : 16 * chebW 11 y - (128 * y ^ 5 - 176 * y ^ 3 + 55 * y - 1) ^ 2 =
        256 * y ^ 5 - 352 * y ^ 4 - 352 * y ^ 3 + 495 * y ^ 2 + 110 * y - 177 := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hdecomp : 256 * y ^ 5 - 352 * y ^ 4 - 352 * y ^ 3 + 495 * y ^ 2 + 110 * y - 177 =
        (160 * y ^ 4 - 209 * y ^ 2 + 43) +
          (y - 2) * (256 * y ^ 4 - 352 * y ^ 2 + 110) := by
      simp [Int.pow_succ, Int.pow_zero]
      grind
    have hA : 0 < 160 * y ^ 4 - 209 * y ^ 2 + 43 := by
      have hlin : 0 < 160 * y ^ 2 - 209 := by omega
      have hmul : 0 < y ^ 2 * (160 * y ^ 2 - 209) := Int.mul_pos (by omega) hlin
      have heq : y ^ 2 * (160 * y ^ 2 - 209) = 160 * y ^ 4 - 209 * y ^ 2 := by
        simp [Int.pow_succ, Int.pow_zero]
        grind
      omega
    have hB : 0 ≤ (y - 2) * (256 * y ^ 4 - 352 * y ^ 2 + 110) := by
      have hlin : 0 < 256 * y ^ 2 - 352 := by omega
      have hmul : 0 < y ^ 2 * (256 * y ^ 2 - 352) := Int.mul_pos (by omega) hlin
      have heq : y ^ 2 * (256 * y ^ 2 - 352) = 256 * y ^ 4 - 352 * y ^ 2 := by
        simp [Int.pow_succ, Int.pow_zero]
        grind
      have hq : 0 < 256 * y ^ 4 - 352 * y ^ 2 + 110 := by omega
      exact Int.mul_nonneg (by omega) (by omega)
    omega
  · have hdiff : (128 * y ^ 5 - 176 * y ^ 3 + 55 * y) ^ 2 - 16 * chebW 11 y =
        352 * y ^ 4 - 495 * y ^ 2 + 176 := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < 352 * y ^ 4 - 495 * y ^ 2 + 176 := by
      have h4 : 4 * y ^ 2 ≤ y ^ 4 := y4_ge_four_y2 hy
      have hmul : 352 * (4 * y ^ 2) ≤ 352 * y ^ 4 :=
        Int.mul_le_mul_of_nonneg_left h4 (by decide)
      omega
    omega

theorem chebW11_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 11 y ≠ v ^ 2 := by
  intro hv
  let Q : Int := 128 * y ^ 5 - 176 * y ^ 3 + 55 * y
  have hbetween := chebW11_between_scaled y hy
  have hQpos : 0 < Q := by
    have hy0 : 0 < y := by omega
    have hinner : 0 < 128 * y ^ 4 - 176 * y ^ 2 + 55 := by
      have hlin : 0 < 128 * y ^ 2 - 176 := by
        have hu : 4 ≤ y ^ 2 := y2_ge_four hy
        omega
      have hmul : 0 < y ^ 2 * (128 * y ^ 2 - 176) := Int.mul_pos (by omega) hlin
      have heq : y ^ 2 * (128 * y ^ 2 - 176) = 128 * y ^ 4 - 176 * y ^ 2 := by
        simp [Int.pow_succ, Int.pow_zero]
        grind
      omega
    have hQ : Q = y * (128 * y ^ 4 - 176 * y ^ 2 + 55) := by
      dsimp [Q]
      simp [Int.pow_succ, Int.pow_zero]
      grind
    rw [hQ]
    exact Int.mul_pos hy0 hinner
  have hQ0 : 0 ≤ Q - 1 := by omega
  have hlow : (Q - 1) ^ 2 < 16 * chebW 11 y := by
    dsimp [Q]
    exact hbetween.1
  have hup : 16 * chebW 11 y < (Q - 1 + 1) ^ 2 := by
    have hrec : Q - 1 + 1 = Q := by omega
    rw [hrec]
    dsimp [Q]
    exact hbetween.2
  have hs : 16 * chebW 11 y = (4 * v) ^ 2 := by
    rw [hv]
    simp [Int.pow_succ, Int.pow_zero]
    grind
  have hno := no_square_of_between hQ0 hlow hup (4 * v)
  exact hno hs

theorem chebW11_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 11 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW11_not_square_pos hy
  · have hsymm : chebW 11 (-y) = chebW 11 y := by
      have h := chebW_odd_neg 5 y
      simpa using h
    rw [← hsymm]
    exact chebW11_not_square_pos (y := -y) (by omega)

/-! ### 9. Degree 13 (scaled by 16) -/

theorem chebW13_between_scaled (y : Int) (hy : 2 ≤ y) :
    (1024 * y ^ 6 - 1664 * y ^ 4 + 728 * y ^ 2 - 65 - 1) ^ 2 < 256 * chebW 13 y ∧
      256 * chebW 13 y < (1024 * y ^ 6 - 1664 * y ^ 4 + 728 * y ^ 2 - 65) ^ 2 := by
  have hu : 4 ≤ y ^ 2 := y2_ge_four hy
  constructor
  · have hdiff : 256 * chebW 13 y -
        (1024 * y ^ 6 - 1664 * y ^ 4 + 728 * y ^ 2 - 65 - 1) ^ 2 =
        2048 * y ^ 6 - 4160 * y ^ 4 + 2912 * y ^ 2 - 1028 := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < 2048 * y ^ 6 - 4160 * y ^ 4 + 2912 * y ^ 2 - 1028 := by
      have hlin : 0 < 2048 * y ^ 2 - 4160 := by omega
      have hmul : 0 ≤ (y ^ 2) ^ 2 * (2048 * y ^ 2 - 4160) :=
        Int.mul_nonneg (Int.sq_nonneg (y ^ 2)) (by omega)
      have hlin2 : 0 < 2912 * y ^ 2 - 1028 := by omega
      have heq : (y ^ 2) ^ 2 * (2048 * y ^ 2 - 4160) + (2912 * y ^ 2 - 1028) =
          2048 * y ^ 6 - 4160 * y ^ 4 + 2912 * y ^ 2 - 1028 := by
        simp [Int.pow_succ, Int.pow_zero]
        grind
      omega
    omega
  · have hdiff : (1024 * y ^ 6 - 1664 * y ^ 4 + 728 * y ^ 2 - 65) ^ 2 - 256 * chebW 13 y =
        832 * y ^ 4 - 1456 * y ^ 2 + 897 := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < 832 * y ^ 4 - 1456 * y ^ 2 + 897 := by
      have h4 : 4 * y ^ 2 ≤ y ^ 4 := y4_ge_four_y2 hy
      have hmul : 832 * (4 * y ^ 2) ≤ 832 * y ^ 4 :=
        Int.mul_le_mul_of_nonneg_left h4 (by decide)
      omega
    omega

theorem chebW13_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 13 y ≠ v ^ 2 := by
  intro hv
  let Q : Int := 1024 * y ^ 6 - 1664 * y ^ 4 + 728 * y ^ 2 - 65
  have hbetween := chebW13_between_scaled y hy
  have hQpos : 0 < Q := by
    have hu : 4 ≤ y ^ 2 := y2_ge_four hy
    have hlin : 0 ≤ 1024 * y ^ 2 - 1664 := by omega
    have hprod : 0 ≤ y ^ 2 * (1024 * y ^ 2 - 1664) :=
      Int.mul_nonneg (by omega) hlin
    have hinner_ge : 728 ≤ 1024 * y ^ 4 - 1664 * y ^ 2 + 728 := by
      have heq : y ^ 2 * (1024 * y ^ 2 - 1664) = 1024 * y ^ 4 - 1664 * y ^ 2 := by
        simp [Int.pow_succ, Int.pow_zero]
        grind
      omega
    have hinner_pos : 0 < 1024 * y ^ 4 - 1664 * y ^ 2 + 728 := by omega
    have hprod2 : 65 < y ^ 2 * (1024 * y ^ 4 - 1664 * y ^ 2 + 728) := by
      have hle : 4 * (1024 * y ^ 4 - 1664 * y ^ 2 + 728) ≤
          y ^ 2 * (1024 * y ^ 4 - 1664 * y ^ 2 + 728) :=
        Int.mul_le_mul_of_nonneg_right hu (by omega)
      omega
    have hQ : Q = y ^ 2 * (1024 * y ^ 4 - 1664 * y ^ 2 + 728) - 65 := by
      dsimp [Q]
      simp [Int.pow_succ, Int.pow_zero]
      grind
    omega
  have hQ0 : 0 ≤ Q - 1 := by omega
  have hlow : (Q - 1) ^ 2 < 256 * chebW 13 y := by
    dsimp [Q]
    exact hbetween.1
  have hup : 256 * chebW 13 y < (Q - 1 + 1) ^ 2 := by
    have hrec : Q - 1 + 1 = Q := by omega
    rw [hrec]
    dsimp [Q]
    exact hbetween.2
  have hs : 256 * chebW 13 y = (16 * v) ^ 2 := by
    rw [hv]
    simp [Int.pow_succ, Int.pow_zero]
    grind
  have hno := no_square_of_between hQ0 hlow hup (16 * v)
  exact hno hs

theorem chebW13_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 13 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW13_not_square_pos hy
  · have hsymm : chebW 13 (-y) = chebW 13 y := by
      have h := chebW_odd_neg 6 y
      simpa using h
    rw [← hsymm]
    exact chebW13_not_square_pos (y := -y) (by omega)

#print axioms chebT_eq_y_mul_chebW
#print axioms chebT_odd_eq_mul_chebWk
#print axioms chebW_odd_neg
#print axioms no_square_of_between
#print axioms chebW3_between
#print axioms chebW3_not_square_pos
#print axioms chebW3_not_square
#print axioms chebW5_between
#print axioms chebW5_not_square_pos
#print axioms chebW5_not_square
#print axioms chebW7_between
#print axioms chebW7_not_square_pos
#print axioms chebW7_not_square
#print axioms chebW9_between
#print axioms chebW9_not_square_pos
#print axioms chebW9_not_square
#print axioms chebW11_between_scaled
#print axioms chebW11_not_square_pos
#print axioms chebW11_not_square
#print axioms chebW13_between_scaled
#print axioms chebW13_not_square_pos
#print axioms chebW13_not_square

end ChebyshevOddSquareRunge
