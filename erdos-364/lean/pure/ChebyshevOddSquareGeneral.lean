/-
  ChebyshevOddSquareGeneral.lean
  ------------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Entry 052: continuation of Entry 046's Runge-type square squeezes to higher odd
  Chebyshev quotients.  For odd `n`, `W_n(y) = T_n(y) / y` is the even polynomial defined
  here by the recurrence `W_1 = 1`, `W_3 = 4y^2 - 3`,
  `W_{2k+5} = (4y^2 - 2) W_{2k+3} - W_{2k+1}`.

  New results in this file: for `n = 15, 17, 19, 21` and every integer `y` with `|y| >= 2`,
  `W_n(y)` is not a perfect square.  Together with the results of Entry 046
  (`n = 3, 5, 7, 9, 11, 13`) this covers every odd `3 <= n <= 21`.
  The general all-odd-`n` statement remains open; this file does not claim it.

  Method.  For each `n` we use the polynomial part `A_n` of `m_n * sqrt(W_n(y))` (a
  Runge approximation), with `m_n = 8, 128, 64, 256` for `n = 15,17,19,21`; the scaled
  squares `(A_n(y))^2` and `(A_n(y)+1)^2` squeeze `m_n^2 W_n(y)` for all `y` above a
  small threshold.  The difference polynomials are verified explicitly and are positive
  because, after the substitution `t = y - y0`, all their coefficients are nonnegative.
  Small exceptional `y` values (`y = 2` for `n = 15`, `2 <= y <= 19` for `n = 19`) are
  checked by explicit integer brackets via kernel `decide` on the evaluated inequality.
-/

namespace ChebyshevOddSquareGeneral

/-! ### 1. Odd Chebyshev quotients and parity symmetry -/

def chebWk : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 4 * x * x - 3
  | k + 2, x => (4 * x * x - 2) * chebWk (k + 1) x - chebWk k x

def chebW (n : Nat) (y : Int) : Int := chebWk (n / 2) y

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

/-! ### 2. Square-gap criterion and nonnegative polynomial evaluation -/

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

/-- Nonnegative coefficient list evaluated by Horner's rule in `t`. -/
def evalNatPoly (t : Int) : List Nat → Int
  | [] => 0
  | c :: cs => (c : Int) + t * evalNatPoly t cs

theorem evalNatPoly_nonneg (t : Int) (ht : 0 ≤ t) : ∀ (cs : List Nat), 0 ≤ evalNatPoly t cs
  | [] => by simp [evalNatPoly]
  | c :: cs => by
      have ih := evalNatPoly_nonneg t ht cs
      unfold evalNatPoly
      have hc : (0 : Int) ≤ (c : Int) := Int.natCast_nonneg c
      have hm := Int.mul_nonneg ht ih
      omega

theorem evalNatPoly_pos (t : Int) (ht : 0 ≤ t) (c : Nat) (cs : List Nat) (hc : 0 < c) :
    0 < evalNatPoly t (c :: cs) := by
  have ih := evalNatPoly_nonneg t ht cs
  unfold evalNatPoly
  have hc' : (0 : Int) < (c : Int) := by exact_mod_cast hc
  have hm := Int.mul_nonneg ht ih
  omega

/-- Scaled square-gap helper: `a^2 < m^2 W < (a+1)^2` implies `W` is not a square. -/
theorem chebW_not_square_of_scaled_bracket {n : Nat} {y v m a : Int}
    (ha : 0 ≤ a) (h1 : a ^ 2 < m ^ 2 * chebW n y)
    (h2 : m ^ 2 * chebW n y < (a + 1) ^ 2) : chebW n y ≠ v ^ 2 := by
  intro hv
  have hs : m ^ 2 * chebW n y = (m * v) ^ 2 := by
    rw [hv]
    simp [Int.pow_succ, Int.pow_zero]
    grind
  exact (no_square_of_between ha h1 h2 (m * v)) hs

/-- `|y| >= 2`, written without absolute values. -/
def AbsGeTwo (y : Int) : Prop := 2 ≤ y ∨ y ≤ -2

/-! ### 3. Explicit Runge approximants and positivity certificates -/

/-! #### `n = 15` (scaling `m = 8`, threshold `y >= 3`) -/

def A15 (y : Int) : Int := -175 * y + 1080 * y ^ 3 - 1920 * y ^ 5 + 1024 * y ^ 7

def coeffsA15 : List Nat := 1801563 :: [4476857, 4716792, 2731320, 938880, 191616, 21504, 1024]
def coeffsD15 : List Nat := 2810343 :: [6049914, 5347327, 2483136, 638928, 86400, 4800]
def coeffsE15 : List Nat := 792784 :: [2903800, 4086257, 2979504, 1238832, 296832, 38208, 2048]

theorem A15_eq (y : Int) :
    A15 y = evalNatPoly (y - 3) coeffsA15 := by
  simp [A15, coeffsA15, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D15_eq (y : Int) :
    64 * chebW 15 y - A15 y ^ 2 = evalNatPoly (y - 3) coeffsD15 := by
  simp [chebW, chebWk, A15, coeffsD15, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E15_eq (y : Int) :
    (A15 y + 1) ^ 2 - 64 * chebW 15 y = evalNatPoly (y - 3) coeffsE15 := by
  simp [chebW, chebWk, A15, coeffsE15, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A15_nonneg (y : Int) (hy : 3 ≤ y) : 0 ≤ A15 y := by
  rw [A15_eq]
  have ht : 0 ≤ y - 3 := by omega
  exact evalNatPoly_nonneg (y - 3) ht coeffsA15

theorem D15_pos (y : Int) (hy : 3 ≤ y) : 0 < 64 * chebW 15 y - A15 y ^ 2 := by
  rw [D15_eq]
  have ht : 0 ≤ y - 3 := by omega
  dsimp only [coeffsD15]
  exact evalNatPoly_pos (y - 3) ht 2810343 [6049914, 5347327, 2483136, 638928, 86400, 4800] (by decide)

theorem E15_pos (y : Int) (hy : 3 ≤ y) : 0 < (A15 y + 1) ^ 2 - 64 * chebW 15 y := by
  rw [E15_eq]
  have ht : 0 ≤ y - 3 := by omega
  dsimp only [coeffsE15]
  exact evalNatPoly_pos (y - 3) ht 792784 [2903800, 4086257, 2979504, 1238832, 296832, 38208, 2048] (by decide)

theorem chebW15_between (y : Int) (hy : 3 ≤ y) :
    A15 y ^ 2 < 64 * chebW 15 y ∧ 64 * chebW 15 y < (A15 y + 1) ^ 2 := by
  have hD := D15_pos y hy
  have hE := E15_pos y hy
  constructor <;> omega

theorem chebW15_not_square_ge_three {y v : Int} (hy : 3 ≤ y) :
    chebW 15 y ≠ v ^ 2 := by
  have hA := A15_nonneg y hy
  have hb := chebW15_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 15) (y := y) (v := v) (m := 8) (a := A15 y)
    hA hb.1 hb.2

theorem chebW15_not_square_at_two {v : Int} : chebW 15 2 ≠ v ^ 2 := by
  have hb : (77923 : Int) ^ 2 < 8 ^ 2 * chebW 15 2 ∧
      8 ^ 2 * chebW 15 2 < ((77923 : Int) + 1) ^ 2 := by decide
  exact chebW_not_square_of_scaled_bracket (n := 15) (y := 2) (v := v) (m := 8) (a := 77923)
    (by decide) hb.1 hb.2

theorem chebW15_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 15 y ≠ v ^ 2 := by
  by_cases h3 : 3 ≤ y
  · exact chebW15_not_square_ge_three h3
  · have hy2 : y = 2 := by omega
    subst y
    exact chebW15_not_square_at_two

theorem chebW15_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 15 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW15_not_square_pos hy
  · have hsymm : chebW 15 (-y) = chebW 15 y := by
      have h := chebW_odd_neg 7 y
      simpa using h
    rw [← hsymm]
    exact chebW15_not_square_pos (y := -y) (by omega)

/-! #### `n = 17` (scaling `m = 128`, threshold `y >= 2`) -/

def A17 (y : Int) : Int := 595 - 11424 * y ^ 2 + 47872 * y ^ 4 - 69632 * y ^ 6 + 32768 * y ^ 8

def coeffsA17 : List Nat := 4653011 :: [21671296, 43146080, 47962112, 32570112, 13844480, 3600384, 524288, 32768]
def coeffsD17 : List Nat := 4864023 :: [17891072, 26337216, 19845120, 8051200, 1671168, 139264]
def coeffsE17 : List Nat := 4442000 :: [25451520, 59954944, 76079104, 57089024, 26017792, 7061504, 1048576, 65536]

theorem A17_eq (y : Int) :
    A17 y = evalNatPoly (y - 2) coeffsA17 := by
  simp [A17, coeffsA17, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D17_eq (y : Int) :
    16384 * chebW 17 y - A17 y ^ 2 = evalNatPoly (y - 2) coeffsD17 := by
  simp [chebW, chebWk, A17, coeffsD17, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E17_eq (y : Int) :
    (A17 y + 1) ^ 2 - 16384 * chebW 17 y = evalNatPoly (y - 2) coeffsE17 := by
  simp [chebW, chebWk, A17, coeffsE17, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A17_nonneg (y : Int) (hy : 2 ≤ y) : 0 ≤ A17 y := by
  rw [A17_eq]
  have ht : 0 ≤ y - 2 := by omega
  exact evalNatPoly_nonneg (y - 2) ht coeffsA17

theorem D17_pos (y : Int) (hy : 2 ≤ y) : 0 < 16384 * chebW 17 y - A17 y ^ 2 := by
  rw [D17_eq]
  have ht : 0 ≤ y - 2 := by omega
  dsimp only [coeffsD17]
  exact evalNatPoly_pos (y - 2) ht 4864023 [17891072, 26337216, 19845120, 8051200, 1671168, 139264] (by decide)

theorem E17_pos (y : Int) (hy : 2 ≤ y) : 0 < (A17 y + 1) ^ 2 - 16384 * chebW 17 y := by
  rw [E17_eq]
  have ht : 0 ≤ y - 2 := by omega
  dsimp only [coeffsE17]
  exact evalNatPoly_pos (y - 2) ht 4442000 [25451520, 59954944, 76079104, 57089024, 26017792, 7061504, 1048576, 65536] (by decide)

theorem chebW17_between (y : Int) (hy : 2 ≤ y) :
    A17 y ^ 2 < 16384 * chebW 17 y ∧ 16384 * chebW 17 y < (A17 y + 1) ^ 2 := by
  have hD := D17_pos y hy
  have hE := E17_pos y hy
  constructor <;> omega

theorem chebW17_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 17 y ≠ v ^ 2 := by
  have hA := A17_nonneg y hy
  have hb := chebW17_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 17) (y := y) (v := v) (m := 128) (a := A17 y)
    hA hb.1 hb.2

theorem chebW17_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 17 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW17_not_square_pos hy
  · have hsymm : chebW 17 (-y) = chebW 17 y := by
      have h := chebW_odd_neg 8 y
      simpa using h
    rw [← hsymm]
    exact chebW17_not_square_pos (y := -y) (by omega)

/-! #### `n = 19` (scaling `m = 64`, threshold `y >= 20`) -/

def A19 (y : Int) : Int := -1 + 1995 * y - 20064 * y ^ 3 + 63232 * y ^ 5 - 77824 * y ^ 7 + 32768 * y ^ 9

def coeffsA19 : List Nat := 16677803461927899 :: [7514932609525195, 1504724724556160, 175725206507936, 13190273203200, 659949221632, 22009200640, 471781376, 5898240, 32768]
def coeffsD19 : List Nat := 5629377378103975 :: [3922818168738990, 1063229535920135, 156620971833152, 14193325335616, 832098000384, 31818195456, 769236992, 10706944, 65536]
def coeffsE19 : List Nat := 27726229545751824 :: [11107047050311400, 1946219913192185, 194829441182720, 12187221070784, 487800442880, 12200205824, 174325760, 1089536]

theorem A19_eq (y : Int) :
    A19 y = evalNatPoly (y - 20) coeffsA19 := by
  simp [A19, coeffsA19, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D19_eq (y : Int) :
    4096 * chebW 19 y - A19 y ^ 2 = evalNatPoly (y - 20) coeffsD19 := by
  simp [chebW, chebWk, A19, coeffsD19, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E19_eq (y : Int) :
    (A19 y + 1) ^ 2 - 4096 * chebW 19 y = evalNatPoly (y - 20) coeffsE19 := by
  simp [chebW, chebWk, A19, coeffsE19, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A19_nonneg (y : Int) (hy : 20 ≤ y) : 0 ≤ A19 y := by
  rw [A19_eq]
  have ht : 0 ≤ y - 20 := by omega
  exact evalNatPoly_nonneg (y - 20) ht coeffsA19

theorem D19_pos (y : Int) (hy : 20 ≤ y) : 0 < 4096 * chebW 19 y - A19 y ^ 2 := by
  rw [D19_eq]
  have ht : 0 ≤ y - 20 := by omega
  dsimp only [coeffsD19]
  exact evalNatPoly_pos (y - 20) ht 5629377378103975 [3922818168738990, 1063229535920135, 156620971833152, 14193325335616, 832098000384, 31818195456, 769236992, 10706944, 65536] (by decide)

theorem E19_pos (y : Int) (hy : 20 ≤ y) : 0 < (A19 y + 1) ^ 2 - 4096 * chebW 19 y := by
  rw [E19_eq]
  have ht : 0 ≤ y - 20 := by omega
  dsimp only [coeffsE19]
  exact evalNatPoly_pos (y - 20) ht 27726229545751824 [11107047050311400, 1946219913192185, 194829441182720, 12187221070784, 487800442880, 12200205824, 174325760, 1089536] (by decide)

theorem chebW19_between (y : Int) (hy : 20 ≤ y) :
    A19 y ^ 2 < 4096 * chebW 19 y ∧ 4096 * chebW 19 y < (A19 y + 1) ^ 2 := by
  have hD := D19_pos y hy
  have hE := E19_pos y hy
  constructor <;> omega

theorem chebW19_not_square_of_bracket {y v : Int} {a : Int} (ha : 0 ≤ a)
    (h1 : a ^ 2 < 64 ^ 2 * chebW 19 y) (h2 : 64 ^ 2 * chebW 19 y < (a + 1) ^ 2) :
    chebW 19 y ≠ v ^ 2 :=
  chebW_not_square_of_scaled_bracket (n := 19) (y := y) (v := v) (m := 64) (a := a) ha h1 h2

theorem chebW19_not_square_small {y v : Int} (hy2 : 2 ≤ y) (hy20 : y < 20) :
    chebW 19 y ≠ v ^ 2 := by
  have hcases : y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13 ∨ y = 14 ∨ y = 15 ∨ y = 16 ∨ y = 17 ∨ y = 18 ∨ y = 19 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chebW19_not_square_of_bracket (y := 2) (a := 8682637)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 3) (a := 489601083)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 4) (a := 7378339623)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 5) (a := 58115101971)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 6) (a := 308927573439)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 7) (a := 1259271455978)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 8) (a := 4236899483221)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 9) (a := 12326483981761)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 10) (a := 31996063155948)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 11) (a := 75758817236375)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 12) (a := 166302807446914)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 13) (a := 342628328411757)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 14) (a := 668851433142296)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 15) (a := 1246462989113923)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 16) (a := 2230975314164910)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 17) (a := 3854043022023450)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 18) (a := 6452311179194693)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 19) (a := 10504422237717232)
      (by decide) (by decide) (by decide)

theorem chebW19_not_square_ge_twenty {y v : Int} (hy : 20 ≤ y) : chebW 19 y ≠ v ^ 2 := by
  have hA := A19_nonneg y hy
  have hb := chebW19_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 19) (y := y) (v := v) (m := 64) (a := A19 y)
    hA hb.1 hb.2

theorem chebW19_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 19 y ≠ v ^ 2 := by
  by_cases h20 : y < 20
  · exact chebW19_not_square_small hy h20
  · exact chebW19_not_square_ge_twenty (by omega)

theorem chebW19_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 19 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW19_not_square_pos hy
  · have hsymm : chebW 19 (-y) = chebW 19 y := by
      have h := chebW_odd_neg 9 y
      simpa using h
    rw [← hsymm]
    exact chebW19_not_square_pos (y := -y) (by omega)

/-! #### `n = 21` (scaling `m = 256`, threshold `y >= 2`) -/

def A21 (y : Int) : Int := -1324 + 38808 * y ^ 2 - 256256 * y ^ 4 + 645120 * y ^ 6 - 688128 * y ^ 8 + 262144 * y ^ 10

def coeffsA21 : List Nat := 129616180 :: [753352288, 1935490968, 2894575616, 2790962944, 1813389312, 804378624, 240648192, 46497792, 5242880, 262144]
def coeffsD21 : List Nat := 62541168 :: [558622976, 1922750016, 3563056640, 4036066752, 2958770176, 1433202688, 455606272, 91389952, 10485760, 524288]
def coeffsE21 : List Nat := 196691193 :: [948081600, 1948231920, 2226094592, 1545859136, 668008448, 175554560, 25690112, 1605632]

theorem A21_eq (y : Int) :
    A21 y = evalNatPoly (y - 2) coeffsA21 := by
  simp [A21, coeffsA21, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D21_eq (y : Int) :
    65536 * chebW 21 y - A21 y ^ 2 = evalNatPoly (y - 2) coeffsD21 := by
  simp [chebW, chebWk, A21, coeffsD21, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E21_eq (y : Int) :
    (A21 y + 1) ^ 2 - 65536 * chebW 21 y = evalNatPoly (y - 2) coeffsE21 := by
  simp [chebW, chebWk, A21, coeffsE21, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A21_nonneg (y : Int) (hy : 2 ≤ y) : 0 ≤ A21 y := by
  rw [A21_eq]
  have ht : 0 ≤ y - 2 := by omega
  exact evalNatPoly_nonneg (y - 2) ht coeffsA21

theorem D21_pos (y : Int) (hy : 2 ≤ y) : 0 < 65536 * chebW 21 y - A21 y ^ 2 := by
  rw [D21_eq]
  have ht : 0 ≤ y - 2 := by omega
  dsimp only [coeffsD21]
  exact evalNatPoly_pos (y - 2) ht 62541168 [558622976, 1922750016, 3563056640, 4036066752, 2958770176, 1433202688, 455606272, 91389952, 10485760, 524288] (by decide)

theorem E21_pos (y : Int) (hy : 2 ≤ y) : 0 < (A21 y + 1) ^ 2 - 65536 * chebW 21 y := by
  rw [E21_eq]
  have ht : 0 ≤ y - 2 := by omega
  dsimp only [coeffsE21]
  exact evalNatPoly_pos (y - 2) ht 196691193 [948081600, 1948231920, 2226094592, 1545859136, 668008448, 175554560, 25690112, 1605632] (by decide)

theorem chebW21_between (y : Int) (hy : 2 ≤ y) :
    A21 y ^ 2 < 65536 * chebW 21 y ∧ 65536 * chebW 21 y < (A21 y + 1) ^ 2 := by
  have hD := D21_pos y hy
  have hE := E21_pos y hy
  constructor <;> omega

theorem chebW21_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 21 y ≠ v ^ 2 := by
  have hA := A21_nonneg y hy
  have hb := chebW21_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 21) (y := y) (v := v) (m := 256) (a := A21 y)
    hA hb.1 hb.2

theorem chebW21_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 21 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW21_not_square_pos hy
  · have hsymm : chebW 21 (-y) = chebW 21 y := by
      have h := chebW_odd_neg 10 y
      simpa using h
    rw [← hsymm]
    exact chebW21_not_square_pos (y := -y) (by omega)


#print axioms chebWk_neg
#print axioms chebW_odd_neg
#print axioms sq_lt_sq_iff_of_nonneg
#print axioms no_square_of_between
#print axioms evalNatPoly_nonneg
#print axioms evalNatPoly_pos
#print axioms chebW_not_square_of_scaled_bracket
#print axioms A15_eq
#print axioms D15_eq
#print axioms E15_eq
#print axioms A15_nonneg
#print axioms D15_pos
#print axioms E15_pos
#print axioms chebW15_between
#print axioms chebW15_not_square_ge_three
#print axioms chebW15_not_square_at_two
#print axioms chebW15_not_square_pos
#print axioms chebW15_not_square
#print axioms A17_eq
#print axioms D17_eq
#print axioms E17_eq
#print axioms A17_nonneg
#print axioms D17_pos
#print axioms E17_pos
#print axioms chebW17_between
#print axioms chebW17_not_square_pos
#print axioms chebW17_not_square
#print axioms A19_eq
#print axioms D19_eq
#print axioms E19_eq
#print axioms A19_nonneg
#print axioms D19_pos
#print axioms E19_pos
#print axioms chebW19_between
#print axioms chebW19_not_square_of_bracket
#print axioms chebW19_not_square_small
#print axioms chebW19_not_square_ge_twenty
#print axioms chebW19_not_square_pos
#print axioms chebW19_not_square
#print axioms A21_eq
#print axioms D21_eq
#print axioms E21_eq
#print axioms A21_nonneg
#print axioms D21_pos
#print axioms E21_pos
#print axioms chebW21_between
#print axioms chebW21_not_square_pos
#print axioms chebW21_not_square

end ChebyshevOddSquareGeneral
