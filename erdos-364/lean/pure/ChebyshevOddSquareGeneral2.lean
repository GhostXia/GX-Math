/-
  ChebyshevOddSquareGeneral2.lean
  ------------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Entry 057: continuation of the Runge-type square squeezes for odd Chebyshev quotients
  `W_n(y) = T_n(y) / y`.  Entry 046 proved non-squareness for n = 3,5,7,9,11,13 and
  Entry 052 for n = 15,17,19,21.  This file extends the verified range through n = 33:
  for every odd n with 3 <= n <= 33 and every integer y with |y| >= 2, W_n(y) is not a
  perfect square (the new degrees are n = 23,25,27,29,31,33).

  Method.  For n = 23,25,27,29,31,33 we take the polynomial part A_n of m_n * sqrt(W_n(y)),
  with m_n = 128,1024,512,2048,1024,32768 respectively, and verify the two scaled-square
  squeeze inequalities
      A_n(y)^2 < m_n^2 W_n(y) < (A_n(y)+1)^2
  above small thresholds y0 = 31,4,112,4,208,15.  The difference polynomials are certified by
  explicit nonnegative coefficient lists after the substitution t = y - y0.  Small y
  values are handled by explicit integer square brackets for n = 23,25,29,33, and by a
  reflected `List.all`/`decide` certificate for n = 27 (110 values) and n = 31 (206 values).  Negative y are reduced by `W_n(-y) = W_n(y)`.

  The general all-odd-n theorem remains open; this file only extends the finite range.
-/

set_option maxRecDepth 200000

namespace ChebyshevOddSquareGeneral2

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


/-! #### `n = 23` (scaling `m = 128`, threshold `y >= 31`) -/

def A23 (y : Int) : Int := -5313 * y + 78936 * y ^ 3 - 382720 * y ^ 5 + 800768 * y ^ 7 - 753664 * y ^ 9 + 262144 * y ^ 11

def coeffsA23 : List Nat := 6640775196401427253321 :: [2357686847872479836999, 380458368855391900152, 36834584235122488920, 2377330178531207936, 107398356476870912, 3465405765613568, 79865438418944, 1288362491904, 13854867456, 89391104, 262144]

def coeffsD23 : List Nat := 12933365138843337792303 :: [4174556673740867617154, 606307232399104045791, 52179799243563907648, 2946811959397278960, 114108156649085312, 3068241314837440, 56568750669824, 684390596608, 4906352640, 15826944]

def coeffsE23 : List Nat := 348185253959516714340 :: [540817022004092056844, 154609505311679754513, 21489369226681070192, 1807848397665136912, 100688556304656512, 3862570216389696, 103162126168064, 1892334387200, 22803382272, 162955264, 524288]

theorem A23_eq (y : Int) :
    A23 y = evalNatPoly (y - 31) coeffsA23 := by
  simp [A23, coeffsA23, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D23_eq (y : Int) :
    16384 * chebW 23 y - A23 y ^ 2 = evalNatPoly (y - 31) coeffsD23 := by
  simp [chebW, chebWk, A23, coeffsD23, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E23_eq (y : Int) :
    (A23 y + 1) ^ 2 - 16384 * chebW 23 y = evalNatPoly (y - 31) coeffsE23 := by
  simp [chebW, chebWk, A23, coeffsE23, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A23_nonneg (y : Int) (hy : 31 ≤ y) : 0 ≤ A23 y := by
  rw [A23_eq]
  have ht : 0 ≤ y - 31 := by omega
  exact evalNatPoly_nonneg (y - 31) ht coeffsA23

theorem D23_pos (y : Int) (hy : 31 ≤ y) : 0 < 16384 * chebW 23 y - A23 y ^ 2 := by
  rw [D23_eq]
  have ht : 0 ≤ y - 31 := by omega
  dsimp only [coeffsD23]
  exact evalNatPoly_pos (y - 31) ht 12933365138843337792303 [4174556673740867617154, 606307232399104045791, 52179799243563907648, 2946811959397278960, 114108156649085312, 3068241314837440, 56568750669824, 684390596608, 4906352640, 15826944] (by decide)

theorem E23_pos (y : Int) (hy : 31 ≤ y) : 0 < (A23 y + 1) ^ 2 - 16384 * chebW 23 y := by
  rw [E23_eq]
  have ht : 0 ≤ y - 31 := by omega
  dsimp only [coeffsE23]
  exact evalNatPoly_pos (y - 31) ht 348185253959516714340 [540817022004092056844, 154609505311679754513, 21489369226681070192, 1807848397665136912, 100688556304656512, 3862570216389696, 103162126168064, 1892334387200, 22803382272, 162955264, 524288] (by decide)

theorem chebW23_between (y : Int) (hy : 31 ≤ y) :
    A23 y ^ 2 < 16384 * chebW 23 y ∧ 16384 * chebW 23 y < (A23 y + 1) ^ 2 := by
  have hD := D23_pos y hy
  have hE := E23_pos y hy
  constructor <;> omega

theorem chebW23_not_square_pos {y v : Int} (hy : 31 ≤ y) : chebW 23 y ≠ v ^ 2 := by
  have hA := A23_nonneg y hy
  have hb := chebW23_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 23) (y := y) (v := v) (m := 128) (a := A23 y) hA hb.1 hb.2

theorem chebW23_not_square_of_bracket {y v : Int} {a : Int} (ha : 0 ≤ a)
    (h1 : a ^ 2 < 16384 * chebW 23 y) (h2 : 16384 * chebW 23 y < (a + 1) ^ 2) :
    chebW 23 y ≠ v ^ 2 :=
  chebW_not_square_of_scaled_bracket (n := 23) (y := y) (v := v) (m := 128) (a := a) ha h1 h2

theorem chebW23_not_square_small {y v : Int} (hy2 : 2 ≤ y) (hylt : y < 31) :
    chebW 23 y ≠ v ^ 2 := by
  have hcases : y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13 ∨ y = 14 ∨ y = 15 ∨ y = 16 ∨ y = 17 ∨ y = 18 ∨ y = 19 ∨ y = 20 ∨ y = 21 ∨ y = 22 ∨ y = 23 ∨ y = 24 ∨ y = 25 ∨ y = 26 ∨ y = 27 ∨ y = 28 ∨ y = 29 ∨ y = 30 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · exact chebW23_not_square_of_bracket (y := 2) (a := 241867085)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 3) (a := 33264048655)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 4) (a := 914676040451)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 5) (a := 11389373840441)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 6) (a := 87731079548351)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 7) (a := 488584342394789)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 8) (a := 2152311575546363)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 9) (a := 7938179121503442)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 10) (a := 25468705486882873)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 11) (a := 73031185462574143)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 12) (a := 190915043495008502)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 13) (a := 461861969995540077)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 14) (a := 1046081930814278836)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 15) (a := 2238644752358329307)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 16) (a := 4560109176248087537)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 17) (a := 8895124615374462216)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 18) (a := 16698571359089663791)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 19) (a := 30294739164329216630)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 20) (a := 53302238990967381741)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 21) (a := 91225965516846138532)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 22) (a := 152267656887832789931)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 23) (a := 248418621272046271506)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 24) (a := 396912216010090126825)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 25) (a := 622129883763733242176)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 26) (a := 958073190806929817127)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 27) (a := 1451535605682259305646)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 28) (a := 2166131942533636437221)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 29) (a := 3187370723657281779420)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 30) (a := 4628985451786195112611)
      (by decide) (by decide) (by decide)

theorem chebW23_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 23 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · by_cases hlt : y < 31
    · exact chebW23_not_square_small (by omega) hlt
    · exact chebW23_not_square_pos (by omega)
  · have hsymm : chebW 23 (-y) = chebW 23 y := by
      have h := chebW_odd_neg 11 y
      simpa using h
    rw [← hsymm]
    by_cases hlt : -y < 31
    · exact chebW23_not_square_small (by omega) hlt
    · exact chebW23_not_square_pos (by omega)

/-! #### `n = 25` (scaling `m = 1024`, threshold `y >= 4`) -/

def A25 (y : Int) : Int := 5775 - 240240 * y ^ 2 + 2288000 * y ^ 4 - 8704000 * y ^ 6 + 15564800 * y ^ 8 - 13107200 * y ^ 10 + 4194304 * y ^ 12

def coeffsA25 : List Nat := 57609833869199 :: [178733710060672, 253368255899024, 217004197713920, 125067109329280, 51099114176512, 15176520380416, 3301448876032, 522080583680, 58531512320, 4416077824, 201326592, 4194304]

def coeffsD25 : List Nat := 67402482036255 :: [175468134222080, 204637420808480, 140787848519680, 63276482900480, 19412740505600, 4117138944000, 596049920000, 56375296000, 3145728000, 78643200]

def coeffsE25 : List Nat := 47817185702144 :: [181999285899264, 302099090989568, 293220546908160, 186857735758080, 82785487847424, 26235901816832, 6006847832064, 987785871360, 113917296640, 8753512448, 402653184, 8388608]

theorem A25_eq (y : Int) :
    A25 y = evalNatPoly (y - 4) coeffsA25 := by
  simp [A25, coeffsA25, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D25_eq (y : Int) :
    1048576 * chebW 25 y - A25 y ^ 2 = evalNatPoly (y - 4) coeffsD25 := by
  simp [chebW, chebWk, A25, coeffsD25, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E25_eq (y : Int) :
    (A25 y + 1) ^ 2 - 1048576 * chebW 25 y = evalNatPoly (y - 4) coeffsE25 := by
  simp [chebW, chebWk, A25, coeffsE25, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A25_nonneg (y : Int) (hy : 4 ≤ y) : 0 ≤ A25 y := by
  rw [A25_eq]
  have ht : 0 ≤ y - 4 := by omega
  exact evalNatPoly_nonneg (y - 4) ht coeffsA25

theorem D25_pos (y : Int) (hy : 4 ≤ y) : 0 < 1048576 * chebW 25 y - A25 y ^ 2 := by
  rw [D25_eq]
  have ht : 0 ≤ y - 4 := by omega
  dsimp only [coeffsD25]
  exact evalNatPoly_pos (y - 4) ht 67402482036255 [175468134222080, 204637420808480, 140787848519680, 63276482900480, 19412740505600, 4117138944000, 596049920000, 56375296000, 3145728000, 78643200] (by decide)

theorem E25_pos (y : Int) (hy : 4 ≤ y) : 0 < (A25 y + 1) ^ 2 - 1048576 * chebW 25 y := by
  rw [E25_eq]
  have ht : 0 ≤ y - 4 := by omega
  dsimp only [coeffsE25]
  exact evalNatPoly_pos (y - 4) ht 47817185702144 [181999285899264, 302099090989568, 293220546908160, 186857735758080, 82785487847424, 26235901816832, 6006847832064, 987785871360, 113917296640, 8753512448, 402653184, 8388608] (by decide)

theorem chebW25_between (y : Int) (hy : 4 ≤ y) :
    A25 y ^ 2 < 1048576 * chebW 25 y ∧ 1048576 * chebW 25 y < (A25 y + 1) ^ 2 := by
  have hD := D25_pos y hy
  have hE := E25_pos y hy
  constructor <;> omega

theorem chebW25_not_square_pos {y v : Int} (hy : 4 ≤ y) : chebW 25 y ≠ v ^ 2 := by
  have hA := A25_nonneg y hy
  have hb := chebW25_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 25) (y := y) (v := v) (m := 1024) (a := A25 y) hA hb.1 hb.2

theorem chebW25_not_square_of_bracket {y v : Int} {a : Int} (ha : 0 ≤ a)
    (h1 : a ^ 2 < 1048576 * chebW 25 y) (h2 : 1048576 * chebW 25 y < (a + 1) ^ 2) :
    chebW 25 y ≠ v ^ 2 :=
  chebW_not_square_of_scaled_bracket (n := 25) (y := y) (v := v) (m := 1024) (a := a) ha h1 h2

theorem chebW25_not_square_small {y v : Int} (hy2 : 2 ≤ y) (hylt : y < 4) :
    chebW 25 y ≠ v ^ 2 := by
  have hcases : y = 2 ∨ y = 3 := by omega
  rcases hcases with rfl | rfl

  · exact chebW25_not_square_of_bracket (y := 2) (a := 7221282001)
      (by decide) (by decide) (by decide)

  · exact chebW25_not_square_of_bracket (y := 3) (a := 1551016667680)
      (by decide) (by decide) (by decide)

theorem chebW25_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 25 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · by_cases hlt : y < 4
    · exact chebW25_not_square_small (by omega) hlt
    · exact chebW25_not_square_pos (by omega)
  · have hsymm : chebW 25 (-y) = chebW 25 y := by
      have h := chebW_odd_neg 12 y
      simpa using h
    rw [← hsymm]
    by_cases hlt : -y < 4
    · exact chebW25_not_square_small (by omega) hlt
    · exact chebW25_not_square_pos (by omega)

/-! #### `n = 27` (scaling `m = 512`, threshold `y >= 112`) -/

def A27 (y : Int) : Int := -1 + 27027 * y - 555984 * y ^ 3 + 3818880 * y ^ 5 - 11907072 * y ^ 7 + 18579456 * y ^ 9 - 14155776 * y ^ 11 + 4194304 * y ^ 13

def coeffsA27 : List Nat := 1829689296992256715044467734949967 :: [212383441842108601609576872671635, 11378116116370146452946641846016, 372510698653667937609874048048, 8315229099351454115222259712, 133641298441524316383888768, 1591006255260686548795392, 14205707004128357142528, 95129142969632292864, 471877259684970496, 1685293367296000, 4103827095552, 6106906624, 4194304]

def coeffsD27 : List Nat := 20421875672452829271843648849823 :: [34861157316594710075465966212934, 3608294452066864357295496778647, 175121360863725421669120643168, 5181199671732995555585482976, 103717087324408711525976832, 1478163391000186906584576, 15371486250038763233280, 117489643837826666496, 654986530560868352, 2597094735921152, 6951980236800, 11279532032, 8388608]

def coeffsE27 : List Nat := 3638956718312060600817091821050112 :: [389905726367622493143687779130336, 19147937780673428548597786913385, 569900036443610453550627452928, 11449258526969912674859036448, 163565509558639921241800704, 1703849119521186191006208, 13039927758217951051776, 72768642101437919232, 288767988809072640, 773491998670848, 1255673954304, 934281216]

theorem A27_eq (y : Int) :
    A27 y = evalNatPoly (y - 112) coeffsA27 := by
  simp [A27, coeffsA27, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D27_eq (y : Int) :
    262144 * chebW 27 y - A27 y ^ 2 = evalNatPoly (y - 112) coeffsD27 := by
  simp [chebW, chebWk, A27, coeffsD27, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E27_eq (y : Int) :
    (A27 y + 1) ^ 2 - 262144 * chebW 27 y = evalNatPoly (y - 112) coeffsE27 := by
  simp [chebW, chebWk, A27, coeffsE27, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A27_nonneg (y : Int) (hy : 112 ≤ y) : 0 ≤ A27 y := by
  rw [A27_eq]
  have ht : 0 ≤ y - 112 := by omega
  exact evalNatPoly_nonneg (y - 112) ht coeffsA27

theorem D27_pos (y : Int) (hy : 112 ≤ y) : 0 < 262144 * chebW 27 y - A27 y ^ 2 := by
  rw [D27_eq]
  have ht : 0 ≤ y - 112 := by omega
  dsimp only [coeffsD27]
  exact evalNatPoly_pos (y - 112) ht 20421875672452829271843648849823 [34861157316594710075465966212934, 3608294452066864357295496778647, 175121360863725421669120643168, 5181199671732995555585482976, 103717087324408711525976832, 1478163391000186906584576, 15371486250038763233280, 117489643837826666496, 654986530560868352, 2597094735921152, 6951980236800, 11279532032, 8388608] (by decide)

theorem E27_pos (y : Int) (hy : 112 ≤ y) : 0 < (A27 y + 1) ^ 2 - 262144 * chebW 27 y := by
  rw [E27_eq]
  have ht : 0 ≤ y - 112 := by omega
  dsimp only [coeffsE27]
  exact evalNatPoly_pos (y - 112) ht 3638956718312060600817091821050112 [389905726367622493143687779130336, 19147937780673428548597786913385, 569900036443610453550627452928, 11449258526969912674859036448, 163565509558639921241800704, 1703849119521186191006208, 13039927758217951051776, 72768642101437919232, 288767988809072640, 773491998670848, 1255673954304, 934281216] (by decide)

theorem chebW27_between (y : Int) (hy : 112 ≤ y) :
    A27 y ^ 2 < 262144 * chebW 27 y ∧ 262144 * chebW 27 y < (A27 y + 1) ^ 2 := by
  have hD := D27_pos y hy
  have hE := E27_pos y hy
  constructor <;> omega

theorem chebW27_not_square_pos {y v : Int} (hy : 112 ≤ y) : chebW 27 y ≠ v ^ 2 := by
  have hA := A27_nonneg y hy
  have hb := chebW27_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 27) (y := y) (v := v) (m := 512) (a := A27 y) hA hb.1 hb.2

def smallBracket27 : Nat → Int

  | 2 => 13475095662

  | 3 => 4519993808419

  | 4 => 226780631314992

  | 5 => 4464169624637112

  | 6 => 49828781762875871

  | 7 => 379131375526708677

  | 8 => 2186714665559239818

  | 9 => 10224276096624579662

  | 10 => 40545923166612286258

  | 11 => 140803519501305058134

  | 12 => 438339609442079946458

  | 13 => 1245177130081348754398

  | 14 => 3272138928775599061122

  | 15 => 8041201978767205959397

  | 16 => 18641708464699668535593

  | 17 => 41059864392224341405036

  | 18 => 86431753736158666228175

  | 19 => 174739971464473019787379

  | 20 => 340707778207835808668534

  | 21 => 642960397866261889536249

  | 22 => 1177942278756254613360412

  | 23 => 2100627391431623159857152

  | 24 => 3654766995338388757546435

  | 25 => 6216320802362285063425670

  | 26 => 10354853627924018358528105

  | 27 => 16919097027333064261768588

  | 28 => 27154627266914795830157328

  | 29 => 42863757699511113888886291

  | 30 => 66620353475930367133242806

  | 31 => 102055426304423478340219161

  | 32 => 154233142628019968244265564

  | 33 => 230141375970581480277964703

  | 34 => 339326259771318814136114946

  | 35 => 494706468624877126581131941

  | 36 => 713610303470077550053557416

  | 37 => 1019087222894374218598167339

  | 38 => 1441555405117389874592435279

  | 39 => 2020858414826755852347300402

  | 40 => 2808817272859019605250105077

  | 41 => 3872379388212733325711730872

  | 42 => 5297483131924409477288469915

  | 43 => 7193776550180869378279045054

  | 44 => 9700351088301787488416270657

  | 45 => 12992676506908839589543174212

  | 46 => 17290951717139135873922167527

  | 47 => 22870118366099182486815849290

  | 48 => 30071820013429330676627590029

  | 49 => 39318630026117720471042613712

  | 50 => 51130916278698793330503351347

  | 51 => 66146760803873042485846535382

  | 52 => 85145408146818545784984661465

  | 53 => 109074777816933534036920186204

  | 54 => 139083644416084798151731677567

  | 55 => 176559164297280383747093648482

  | 56 => 223170510549993158965520742438

  | 57 => 280919469330738029318230942441

  | 58 => 352198950708558671342879269580

  | 59 => 439860476960808078207434570223

  | 60 => 547291831359809296143077077618

  | 61 => 678506181700693240338734936693

  | 62 => 838244135941663199855910408216

  | 63 => 1032090343210052115025755596155

  | 64 => 1266606422965443079154228159678

  | 65 => 1549482189245683483427896650753

  | 66 => 1889707336641517137778873506148

  | 67 => 2297765970988868752195946454791

  | 68 => 2785856601823646703722456241930

  | 69 => 3368140466554056990570435073933

  | 70 => 4061021329265957781231955379888

  | 71 => 4883460191339881917612115078803

  | 72 => 5857328667933927650280238158166

  | 73 => 7007805125244190810203112602905

  | 74 => 8363818039724497135323583700988

  | 75 => 9958541433623693837146696277023

  | 76 => 11829947662840394922968392522658

  | 77 => 14021423284827337819506228274341

  | 78 => 16582454217794544831862488395080

  | 79 => 19569386919526996714111608188843

  | 80 => 23046272866585714091599882354158

  | 81 => 27085804204412653649988512945713

  | 82 => 31770349067897743873729031239316

  | 83 => 37193095742357240737861627654455

  | 84 => 43459315548763392477284688445498

  | 85 => 50687755096685727330596476623293

  | 86 => 59012169356068318984481837695968

  | 87 => 68583007857076093941696521169091

  | 88 => 79569267238286470099838142737030

  | 89 => 92160524330061265440210130138953

  | 90 => 106569164984682054862715522096428

  | 91 => 123032824950539622867552922361423

  | 92 => 141817060237202223157947779859666

  | 93 => 163218265634515370944975542318805

  | 94 => 187566861335077510230378684697208

  | 95 => 215230768968665384414353421785563

  | 96 => 246619199792731529965979516770078

  | 97 => 282186779298354590042533304787041

  | 98 => 322438034089493435841133999395780

  | 99 => 367932268578694892631026709308263

  | 100 => 419288860818265330988244018702698

  | 101 => 477193008656190750711028324989933

  | 102 => 542401959374752124372283377107216

  | 103 => 615751758040930702213696959283955

  | 104 => 698164551975556446031264566920118

  | 105 => 790656491037075791630765875859833

  | 106 => 894346265820288482793938925328988

  | 107 => 1010464328395047768523758989656191

  | 108 => 1140362842859491516282779987619330

  | 109 => 1285526415761771376430557666240773

  | 110 => 1447583659358513265583467156268968

  | 111 => 1628319643732560709083490250335243

  | _ => 0

def smallCheck27 : Bool :=
  (List.range 110).all fun i =>
    decide (0 ≤ smallBracket27 (i + 2) ∧
      (smallBracket27 (i + 2)) ^ 2 < 262144 * chebW 27 ((i + 2 : Nat) : Int) ∧
      262144 * chebW 27 ((i + 2 : Nat) : Int) < (smallBracket27 (i + 2) + 1) ^ 2)

theorem smallCheck27_true : smallCheck27 = true := rfl

theorem chebW27_not_square_small {y v : Int} (hy2 : 2 ≤ y) (hylt : y < 112) :
    chebW 27 y ≠ v ^ 2 := by
  have hy0 : 0 ≤ y := by omega
  let i : Nat := y.toNat - 2
  have hi : i < 110 := by
    have h1 : 2 ≤ y.toNat := (Int.le_toNat hy0).mpr hy2
    have h2 : y.toNat < 112 := (Int.toNat_lt hy0).mpr hylt
    dsimp [i]
    omega
  have hall : ∀ x : Nat, x < 110 → 0 ≤ smallBracket27 (x + 2) ∧
      (smallBracket27 (x + 2)) ^ 2 < 262144 * chebW 27 ((x + 2 : Nat) : Int) ∧
      262144 * chebW 27 ((x + 2 : Nat) : Int) < (smallBracket27 (x + 2) + 1) ^ 2 := by
    simpa [smallCheck27] using smallCheck27_true
  have hprops := hall i hi
  have hval : ((i + 2 : Nat) : Int) = y := by
    have hyn : (y.toNat : Int) = y := Int.toNat_of_nonneg hy0
    have h2 : 2 ≤ y.toNat := (Int.le_toNat hy0).mpr hy2
    dsimp [i]
    omega
  rw [hval] at hprops
  exact chebW_not_square_of_scaled_bracket (n := 27) (y := y) (v := v) (m := 512)
    (a := smallBracket27 (i + 2)) hprops.1 hprops.2.1 hprops.2.2

theorem chebW27_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 27 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · by_cases hlt : y < 112
    · exact chebW27_not_square_small (by omega) hlt
    · exact chebW27_not_square_pos (by omega)
  · have hsymm : chebW 27 (-y) = chebW 27 y := by
      have h := chebW_odd_neg 13 y
      simpa using h
    rw [← hsymm]
    by_cases hlt : -y < 112
    · exact chebW27_not_square_small (by omega) hlt
    · exact chebW27_not_square_pos (by omega)

/-! #### `n = 29` (scaling `m = 2048`, threshold `y >= 4`) -/

def A29 (y : Int) : Int := -12442 + 696696 * y ^ 2 - 9023872 * y ^ 4 + 47959040 * y ^ 6 - 126386176 * y ^ 8 + 174850048 * y ^ 10 - 121634816 * y ^ 12 + 33554432 * y ^ 14

def coeffsA29 : List Nat := 7141760534341350 :: [25845202224909248, 43311926832009592, 44550144512813056, 31421829784899200, 16076097176936448, 6152658427300864, 1789453948420096, 397441379041280, 67082572005376, 8470253010944, 775845576704, 48733618176, 1879048192, 33554432]

def coeffsD29 : List Nat := 950282439879004 :: [10097765090845440, 27367355690183776, 38117799035182080, 33341474732558784, 20055505179525120, 8701625672325120, 2792985180766208, 670348341968896, 120182309650432, 15884480151552, 1503523766272, 96463749120, 3758096384, 67108864]

def coeffsE29 : List Nat := 13333238628803697 :: [41592639358973056, 59256497973835408, 50982489990444032, 29502184837239616, 12096689174347776, 3603691182276608, 785922716073984, 124534416113664, 13982834360320, 1056025870336, 48167387136, 1003487232]

theorem A29_eq (y : Int) :
    A29 y = evalNatPoly (y - 4) coeffsA29 := by
  simp [A29, coeffsA29, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D29_eq (y : Int) :
    4194304 * chebW 29 y - A29 y ^ 2 = evalNatPoly (y - 4) coeffsD29 := by
  simp [chebW, chebWk, A29, coeffsD29, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E29_eq (y : Int) :
    (A29 y + 1) ^ 2 - 4194304 * chebW 29 y = evalNatPoly (y - 4) coeffsE29 := by
  simp [chebW, chebWk, A29, coeffsE29, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A29_nonneg (y : Int) (hy : 4 ≤ y) : 0 ≤ A29 y := by
  rw [A29_eq]
  have ht : 0 ≤ y - 4 := by omega
  exact evalNatPoly_nonneg (y - 4) ht coeffsA29

theorem D29_pos (y : Int) (hy : 4 ≤ y) : 0 < 4194304 * chebW 29 y - A29 y ^ 2 := by
  rw [D29_eq]
  have ht : 0 ≤ y - 4 := by omega
  dsimp only [coeffsD29]
  exact evalNatPoly_pos (y - 4) ht 950282439879004 [10097765090845440, 27367355690183776, 38117799035182080, 33341474732558784, 20055505179525120, 8701625672325120, 2792985180766208, 670348341968896, 120182309650432, 15884480151552, 1503523766272, 96463749120, 3758096384, 67108864] (by decide)

theorem E29_pos (y : Int) (hy : 4 ≤ y) : 0 < (A29 y + 1) ^ 2 - 4194304 * chebW 29 y := by
  rw [E29_eq]
  have ht : 0 ≤ y - 4 := by omega
  dsimp only [coeffsE29]
  exact evalNatPoly_pos (y - 4) ht 13333238628803697 [41592639358973056, 59256497973835408, 50982489990444032, 29502184837239616, 12096689174347776, 3603691182276608, 785922716073984, 124534416113664, 13982834360320, 1056025870336, 48167387136, 1003487232] (by decide)

theorem chebW29_between (y : Int) (hy : 4 ≤ y) :
    A29 y ^ 2 < 4194304 * chebW 29 y ∧ 4194304 * chebW 29 y < (A29 y + 1) ^ 2 := by
  have hD := D29_pos y hy
  have hE := E29_pos y hy
  constructor <;> omega

theorem chebW29_not_square_pos {y v : Int} (hy : 4 ≤ y) : chebW 29 y ≠ v ^ 2 := by
  have hA := A29_nonneg y hy
  have hb := chebW29_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 29) (y := y) (v := v) (m := 2048) (a := A29 y) hA hb.1 hb.2

theorem chebW29_not_square_of_bracket {y v : Int} {a : Int} (ha : 0 ≤ a)
    (h1 : a ^ 2 < 4194304 * chebW 29 y) (h2 : 4194304 * chebW 29 y < (a + 1) ^ 2) :
    chebW 29 y ≠ v ^ 2 :=
  chebW_not_square_of_scaled_bracket (n := 29) (y := y) (v := v) (m := 2048) (a := a) ha h1 h2

theorem chebW29_not_square_small {y v : Int} (hy2 : 2 ≤ y) (hylt : y < 4) :
    chebW 29 y ≠ v ^ 2 := by
  have hcases : y = 2 ∨ y = 3 := by omega
  rcases hcases with rfl | rfl

  · exact chebW29_not_square_of_bracket (y := 2) (a := 201158966595)
      (by decide) (by decide) (by decide)

  · exact chebW29_not_square_of_bracket (y := 3) (a := 105377818066717)
      (by decide) (by decide) (by decide)

theorem chebW29_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 29 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · by_cases hlt : y < 4
    · exact chebW29_not_square_small (by omega) hlt
    · exact chebW29_not_square_pos (by omega)
  · have hsymm : chebW 29 (-y) = chebW 29 y := by
      have h := chebW_odd_neg 14 y
      simpa using h
    rw [← hsymm]
    by_cases hlt : -y < 4
    · exact chebW29_not_square_small (by omega) hlt
    · exact chebW29_not_square_pos (by omega)

/-! #### `n = 31` (scaling `m = 1024`, threshold `y >= 208`) -/

def A31 (y : Int) : Int := -66495 * y + 1808664 * y ^ 3 - 16661632 * y ^ 5 + 71773184 * y ^ 7 - 163545088 * y ^ 9 + 203161600 * y ^ 11 - 130023424 * y ^ 13 + 33554432 * y ^ 15

def coeffsA31 : List Nat := 1979980976058456617376840545499298909680848 :: [142788794838917769767982103608735409734721, 4805445422697884577679208697794798103168, 100114471099257341986154344814705285400, 1443972266849813512396689723936618496, 15272913872305599354829191115555712, 122380057097248748951278419853312, 756475295446113554420770221056, 3636922175360571655095582720, 13599671755896083997294592, 39229989691764621967360, 85730165094681935872, 137388436670644224, 152428259311616, 104689827840, 33554432]

def coeffsD31 : List Nat := 3956094508693829045332475932882626475644672 :: [266279001857258426757607060980572074946144, 8321317172473319832021883327782676715391, 160027064247292121606292107034321347584, 2115763277602678227959853289738879440, 20344058031191408521723752493410304, 146713113130824902335256491263680, 806121564784088649149477552128, 3391156433350925302128705536, 10869144666512302097301504, 26127854552487781629952, 45678202387024576512, 54901793724563456, 40607875596288, 13945012224]

def coeffsE31 : List Nat := 3867443423084189421205158115971343717025 :: [19298587820577112778357146236898744523298, 1289573672922449323336534067806919490945, 40201877951222562366016582595089223216, 772181256096948796833526158134357552, 10201769713419790187934629737701120, 98047001063672595567300348442944, 706829026108138459692062889984, 3882687917370218008062459904, 16330198845279865897287680, 52332124831041462304768, 125782127802339295232, 219875079616724992, 264248643026944, 195434643456, 67108864]

theorem A31_eq (y : Int) :
    A31 y = evalNatPoly (y - 208) coeffsA31 := by
  simp [A31, coeffsA31, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D31_eq (y : Int) :
    1048576 * chebW 31 y - A31 y ^ 2 = evalNatPoly (y - 208) coeffsD31 := by
  simp [chebW, chebWk, A31, coeffsD31, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E31_eq (y : Int) :
    (A31 y + 1) ^ 2 - 1048576 * chebW 31 y = evalNatPoly (y - 208) coeffsE31 := by
  simp [chebW, chebWk, A31, coeffsE31, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A31_nonneg (y : Int) (hy : 208 ≤ y) : 0 ≤ A31 y := by
  rw [A31_eq]
  have ht : 0 ≤ y - 208 := by omega
  exact evalNatPoly_nonneg (y - 208) ht coeffsA31

theorem D31_pos (y : Int) (hy : 208 ≤ y) : 0 < 1048576 * chebW 31 y - A31 y ^ 2 := by
  rw [D31_eq]
  have ht : 0 ≤ y - 208 := by omega
  dsimp only [coeffsD31]
  exact evalNatPoly_pos (y - 208) ht 3956094508693829045332475932882626475644672 [266279001857258426757607060980572074946144, 8321317172473319832021883327782676715391, 160027064247292121606292107034321347584, 2115763277602678227959853289738879440, 20344058031191408521723752493410304, 146713113130824902335256491263680, 806121564784088649149477552128, 3391156433350925302128705536, 10869144666512302097301504, 26127854552487781629952, 45678202387024576512, 54901793724563456, 40607875596288, 13945012224] (by decide)

theorem E31_pos (y : Int) (hy : 208 ≤ y) : 0 < (A31 y + 1) ^ 2 - 1048576 * chebW 31 y := by
  rw [E31_eq]
  have ht : 0 ≤ y - 208 := by omega
  dsimp only [coeffsE31]
  exact evalNatPoly_pos (y - 208) ht 3867443423084189421205158115971343717025 [19298587820577112778357146236898744523298, 1289573672922449323336534067806919490945, 40201877951222562366016582595089223216, 772181256096948796833526158134357552, 10201769713419790187934629737701120, 98047001063672595567300348442944, 706829026108138459692062889984, 3882687917370218008062459904, 16330198845279865897287680, 52332124831041462304768, 125782127802339295232, 219875079616724992, 264248643026944, 195434643456, 67108864] (by decide)

theorem chebW31_between (y : Int) (hy : 208 ≤ y) :
    A31 y ^ 2 < 1048576 * chebW 31 y ∧ 1048576 * chebW 31 y < (A31 y + 1) ^ 2 := by
  have hD := D31_pos y hy
  have hE := E31_pos y hy
  constructor <;> omega

theorem chebW31_not_square_pos {y v : Int} (hy : 208 ≤ y) : chebW 31 y ≠ v ^ 2 := by
  have hA := A31_nonneg y hy
  have hb := chebW31_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 31) (y := y) (v := v) (m := 1024) (a := A31 y) hA hb.1 hb.2

def smallBracket31 : Nat → Int

  | 2 => 375367741865

  | 3 => 307093466583312

  | 4 => 28113480874735415

  | 5 => 874886131438150566

  | 6 => 14150672172020360680

  | 7 => 147099065029623808396

  | 8 => 1110833831611489456673

  | 9 => 6584370300793257275192

  | 10 => 32274351090979484799070

  | 11 => 135734008549774375448869

  | 12 => 503212344319159818466589

  | 13 => 1678495076453898156608468

  | 14 => 5117616915949590417364188

  | 15 => 14441980844707883036443588

  | 16 => 38103615620972712502051868

  | 17 => 94766095856256856967126389

  | 18 => 223685245080607755481208669

  | 19 => 503949835345626874433068389

  | 20 => 1088901632734331316765582110

  | 21 => 2265791712272982763956635670

  | 22 => 4556279516087937741815757791

  | 23 => 8881450623623932543505867272

  | 24 => 16826544071240213759022773792

  | 25 => 31056733751562906067008712633

  | 26 => 55957621340715868754047346273

  | 27 => 98604485863012253059512890794

  | 28 => 170205186379966399994334634275

  | 29 => 288215881272546940530617186396

  | 30 => 479400026580911307601254333156

  | 31 => 784193842596988436354826009677

  | 32 => 1262860896492281320200521615398

  | 33 => 2004070996236900190545524999679

  | 34 => 3136731798495142664721271332200

  | 35 => 4846144364645829918802430941680

  | 36 => 7395856909744999110981040131881

  | 37 => 11156966543910284537468571581602

  | 38 => 16647081318969172703173639893483

  | 39 => 24581721093415180562747016557204

  | 40 => 35941624945474211343759195036205

  | 41 => 52060267342980997865456644898886

  | 42 => 74736890523209631738756450999406

  | 43 => 106381565678233018853588759685687

  | 44 => 150200233745361687044385252527408

  | 45 => 210429385497034932493703419114729

  | 46 => 292632062774133366914205475176690

  | 47 => 404069246114491055937710438638811

  | 48 => 554163492680056481128610754186292

  | 49 => 755074962831889541964964779228813

  | 50 => 1022413791680632067593466079675254

  | 51 => 1376117199045689520116679677511295

  | 52 => 1841524871652136306662964175829815

  | 53 => 2450692088572173185519588114645296

  | 54 => 3243986898508310204798622068967417

  | 55 => 4272025510148838535188982745215778

  | 56 => 5598009051048321180748579502128699

  | 57 => 7300535125728883597700102778462420

  | 58 => 9476969313309875819574840145752701

  | 59 => 12247475057307474330123337378369222

  | 60 => 15759815499813754975987419864234303

  | 61 => 20195057900954621783874138054934904

  | 62 => 25774330582887279519132177988986625

  | 63 => 32766804086197412977230303317638506

  | 64 => 41499092687405858392610704300380227

  | 65 => 52366299884354741840331413053228828

  | 66 => 65844962221003566270410344609515909

  | 67 => 82508180230306844534588835168412430

  | 68 => 103043263686981647070758842577872711

  | 69 => 128272261174485597528246506356266432

  | 70 => 159175791607476259554297708584697352

  | 71 => 196920648271167197934618460079137713

  | 72 => 242891704636886650476574432928309834

  | 73 => 298728716221331704163602048423465315

  | 74 => 366368684648342620651948174227613836

  | 75 => 448094529462049351391818179275137877

  | 76 => 546590900789728383143573538248746318

  | 77 => 665008062370247053859567936202808839

  | 78 => 807034880508720802855413780532866320

  | 79 => 976982071002531567872188077228328441

  | 80 => 1179876983877091473906847745973048402

  | 81 => 1421571345800084267954212906366967723

  | 82 => 1708863533301449125101711843560599444

  | 83 => 2049637117470171534831072238757965725

  | 84 => 2453017603754582655316853362616636246

  | 85 => 2929549490060002400378449175846926927

  | 86 => 3491395983792691089403393678698107928

  | 87 => 4152563955199424287827893969556931649

  | 88 => 4929156961739560001070146942276093530

  | 89 => 5839659457832154386090829696347083251

  | 90 => 6905255607768708807388729048673271452

  | 91 => 8150186448594476970904821376634152933

  | 92 => 9602149506162331313329154542925615454

  | 93 => 11292745353284631310060898677702019735

  | 94 => 13257976015994230102868623778862535456

  | 95 => 15538800584536963104988842382324579977

  | 96 => 18181753872138665451925650608966768738

  | 97 => 21239634489232178755097221801411020859

  | 98 => 24772269266240074521207424236959954340

  | 99 => 28847361566872897539328353909526178861

  | 100 => 33541431689052462089151785488657350502

  | 101 => 38940858254989122458509788525919301343

  | 102 => 45143030248773625481406112064040077864

  | 103 => 52257620172396084627672033605715547345

  | 104 => 60407989662856935153339135153293519465

  | 105 => 69732739847646873003602417591000081026

  | 106 => 80387419717190789237902916400538776747

  | 107 => 92546406864914773824406165141634276468

  | 108 => 106404976092647472066533685183167888749

  | 109 => 122181572605559428585266841823224383270

  | 110 => 140120307831446671544879091574441269551

  | 111 => 160493697298774394465342928211047900952

  | 112 => 183605661501645214425725782906361666673

  | 113 => 209794812273120423823878344614001508554

  | 114 => 239438048886731693006357301032434916275

  | 115 => 272954489915467565608433432960117414076

  | 116 => 310809768804169253626013091497757059957

  | 117 => 353520723161571818939889377881128858478

  | 118 => 401660509958920930338568634893298376759

  | 119 => 455864181140226646758185492989089584480

  | 120 => 516834756612143100811355183794701012601

  | 121 => 585349834196871034318648069048136319762

  | 122 => 662268778907390269720823819829613021883

  | 123 => 748540536849111410938095789565209903364

  | 124 => 845212122174421018282934322508033173885

  | 125 => 953437828825685825239237624626288563126

  | 126 => 1074489222307568497570116184123647426367

  | 127 => 1209765970440877779111281111527733886888

  | 128 => 1360807575977929272030674307076188938369

  | 129 => 1529306078114254668255691877892662790490

  | 130 => 1717119794324631492687255903097888563651

  | 131 => 1926288178594430536699583830981935805772

  | 132 => 2159047877022280672196904770177365743493

  | 133 => 2417850066949600465662032752663581771774

  | 134 => 2705379171239711424524174783900639860295

  | 135 => 3024573045097611615530459631929709512176

  | 136 => 3378644738905164021268481070367982563977

  | 137 => 3771105946960101428260797198283089441698

  | 138 => 4205792258766092629464863504560380133579

  | 139 => 4686890336640957924264985540947042129300

  | 140 => 5218967150907368444990318372181447906701

  | 141 => 5807001411822033347326393830447816486982

  | 142 => 6456417345703125869753529677252784391503

  | 143 => 7173120971449831879060121653776933193784

  | 144 => 7963539042831403869553498359018555663505

  | 145 => 8834660831575643120121784089685776245226

  | 146 => 9794082936428699105821824461338386040787

  | 147 => 10850057314010587705015028308502860562908

  | 148 => 12011542738475761703233590021280419562389

  | 149 => 13288259908728067490956097357972306848910

  | 150 => 14690750434257936900037948363424231025751

  | 151 => 16230439943590958631919996249947191371392

  | 152 => 17919705572886157864953722980448930485913

  | 153 => 19771948106425359142203956553032879289394

  | 154 => 21801669055618779588335570411972934391515

  | 155 => 24024552978744273431846094034376700746276

  | 156 => 26457555359967139442628228155275276304797

  | 157 => 29118996383283788320407076495442721250518

  | 158 => 32028660954926514418106333712068605864799

  | 159 => 35207905346489807827570212740781501317320

  | 160 => 38679770850623803118448035112015713904801

  | 161 => 42469104861621383418951529216657180347002

  | 162 => 46602689814637033530164932708476026506723

  | 163 => 51109380439653779104216897147591698218604

  | 164 => 56020249809696630429820879250449846972325

  | 165 => 61368744687215222403138561103136726999326

  | 166 => 67190850698064373629685198842611450684007

  | 167 => 73525267889139888104321977989312498464528

  | 168 => 80413597253520178434731796243954572720809

  | 169 => 87900538835965592750225038736693979022530

  | 170 => 96034102061881409931852472494115612527851

  | 171 => 104865828964403433144302088610055314181812

  | 172 => 114451031017164468706261877921628079893933

  | 173 => 124849040314594674357590687017338235181414

  | 174 => 136123475877349220294235709201820105453935

  | 175 => 148342525897694859644823592902964546988376

  | 176 => 161579246778476329362245537276597109386417

  | 177 => 175911879859679056682306939216740876124938

  | 178 => 191424186768663108335193947034995112850419

  | 179 => 208205804373923024520853781396556906572540

  | 180 => 226352620367789157703254030421717498878901

  | 181 => 245967170550890152654918243096460078523822

  | 182 => 267159058940506798566152371185591267047543

  | 183 => 290045401876230011213260681701035246417824

  | 184 => 314751297349657374310864647057507647004345

  | 185 => 341410320840292593719605219892716516697426

  | 186 => 370165048997421446570288636377311119500027

  | 187 => 401167612567599374359316766740793059111748

  | 188 => 434580280029574837851576121223936642013629

  | 189 => 470576073463066058624327356225175727695350

  | 190 => 509339418244886072532984885304290016941951

  | 191 => 551066828235553534623780499944868097901032

  | 192 => 595967628191818075581095689470816477327553

  | 193 => 644264715215555109201245722814240583207834

  | 194 => 696195361127334029749575200032637277911555

  | 195 => 752012057733726276477428177152114272110476

  | 196 => 811983407041188747281303397298639318992837

  | 197 => 876395058556228940807973384840683797264958

  | 198 => 945550695901628933439442501636252703010439

  | 199 => 1019773075071876355164457540666934387238960

  | 200 => 1099405116747725033833635423492229298701001

  | 201 => 1184811055190091719247998428129508759721442

  | 202 => 1276377646337396791628740231947958417053963

  | 203 => 1374515437838087399995507951155010615871444

  | 204 => 1479660103861555200401594740920142577583565

  | 205 => 1592273847646094803856889985510240345211526

  | 206 => 1712846874862063186100989178592120660712847

  | 207 => 1841898940992117657515915174939288169384568

  | _ => 0

def smallCheck31 : Bool :=
  (List.range 206).all fun i =>
    decide (0 ≤ smallBracket31 (i + 2) ∧
      (smallBracket31 (i + 2)) ^ 2 < 1048576 * chebW 31 ((i + 2 : Nat) : Int) ∧
      1048576 * chebW 31 ((i + 2 : Nat) : Int) < (smallBracket31 (i + 2) + 1) ^ 2)

theorem smallCheck31_true : smallCheck31 = true := rfl

theorem chebW31_not_square_small {y v : Int} (hy2 : 2 ≤ y) (hylt : y < 208) :
    chebW 31 y ≠ v ^ 2 := by
  have hy0 : 0 ≤ y := by omega
  let i : Nat := y.toNat - 2
  have hi : i < 206 := by
    have h1 : 2 ≤ y.toNat := (Int.le_toNat hy0).mpr hy2
    have h2 : y.toNat < 208 := (Int.toNat_lt hy0).mpr hylt
    dsimp [i]
    omega
  have hall : ∀ x : Nat, x < 206 → 0 ≤ smallBracket31 (x + 2) ∧
      (smallBracket31 (x + 2)) ^ 2 < 1048576 * chebW 31 ((x + 2 : Nat) : Int) ∧
      1048576 * chebW 31 ((x + 2 : Nat) : Int) < (smallBracket31 (x + 2) + 1) ^ 2 := by
    simpa [smallCheck31] using smallCheck31_true
  have hprops := hall i hi
  have hval : ((i + 2 : Nat) : Int) = y := by
    have hyn : (y.toNat : Int) = y := Int.toNat_of_nonneg hy0
    have h2 : 2 ≤ y.toNat := (Int.le_toNat hy0).mpr hy2
    dsimp [i]
    omega
  rw [hval] at hprops
  exact chebW_not_square_of_scaled_bracket (n := 31) (y := y) (v := v) (m := 1024)
    (a := smallBracket31 (i + 2)) hprops.1 hprops.2.1 hprops.2.2

theorem chebW31_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 31 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · by_cases hlt : y < 208
    · exact chebW31_not_square_small (by omega) hlt
    · exact chebW31_not_square_pos (by omega)
  · have hsymm : chebW 31 (-y) = chebW 31 y := by
      have h := chebW_odd_neg 15 y
      simpa using h
    rw [← hsymm]
    by_cases hlt : -y < 208
    · exact chebW31_not_square_small (by omega) hlt
    · exact chebW31_not_square_pos (by omega)

/-! #### `n = 33` (scaling `m = 32768`, threshold `y >= 15`) -/

def A33 (y : Int) : Int := 212355 - 15402816 * y ^ 2 + 260136448 * y ^ 4 - 1833689088 * y ^ 6 + 6615662592 * y ^ 8 - 13264486400 * y ^ 10 + 14948499456 * y ^ 12 - 8858370048 * y ^ 14 + 2147483648 * y ^ 16

def coeffsA33 : List Nat := 13848879676787657936374258755 :: [14806104401185677370912763520, 7418937111681546941453601984, 2312711846788358653319546880, 502008854685614833869864448, 80456762284873250557870080, 9848665035414892584640512, 939260726584076772311040, 70530829316915262062592, 4184082641356062720000, 195436455404712755200, 7112216069359534080, 197682414439366656, 4056883837009920, 57973200125952, 515396075520, 2147483648]

def coeffsD33 : List Nat := 24203213007239150154557736567 :: [22649233586402210355012184320, 9838555197819282024594281344, 2629467219488118643141447680, 483046418148690551793712128, 64523695365982217822699520, 6462831282675969527267328, 493104600743856596582400, 28799395393004409323520, 1281269141305137561600, 42743555428077010944, 1036836492741181440, 17287599680913408, 177344568360960, 844497944576]

def coeffsE33 : List Nat := 3494546346336165718190780944 :: [6962975215969144386813342720, 4999319025543811858312922624, 1995956474088598663497646080, 520971291222539115946016768, 96389829203764283293040640, 13234498788153815642013696, 1385416852424296948039680, 112262263240826114801664, 7086896141406987878400, 348129355381348499456, 13187595645977886720, 378077229197819904, 7936423105658880, 115101902307328, 1030792151040, 4294967296]

theorem A33_eq (y : Int) :
    A33 y = evalNatPoly (y - 15) coeffsA33 := by
  simp [A33, coeffsA33, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D33_eq (y : Int) :
    1073741824 * chebW 33 y - A33 y ^ 2 = evalNatPoly (y - 15) coeffsD33 := by
  simp [chebW, chebWk, A33, coeffsD33, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E33_eq (y : Int) :
    (A33 y + 1) ^ 2 - 1073741824 * chebW 33 y = evalNatPoly (y - 15) coeffsE33 := by
  simp [chebW, chebWk, A33, coeffsE33, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A33_nonneg (y : Int) (hy : 15 ≤ y) : 0 ≤ A33 y := by
  rw [A33_eq]
  have ht : 0 ≤ y - 15 := by omega
  exact evalNatPoly_nonneg (y - 15) ht coeffsA33

theorem D33_pos (y : Int) (hy : 15 ≤ y) : 0 < 1073741824 * chebW 33 y - A33 y ^ 2 := by
  rw [D33_eq]
  have ht : 0 ≤ y - 15 := by omega
  dsimp only [coeffsD33]
  exact evalNatPoly_pos (y - 15) ht 24203213007239150154557736567 [22649233586402210355012184320, 9838555197819282024594281344, 2629467219488118643141447680, 483046418148690551793712128, 64523695365982217822699520, 6462831282675969527267328, 493104600743856596582400, 28799395393004409323520, 1281269141305137561600, 42743555428077010944, 1036836492741181440, 17287599680913408, 177344568360960, 844497944576] (by decide)

theorem E33_pos (y : Int) (hy : 15 ≤ y) : 0 < (A33 y + 1) ^ 2 - 1073741824 * chebW 33 y := by
  rw [E33_eq]
  have ht : 0 ≤ y - 15 := by omega
  dsimp only [coeffsE33]
  exact evalNatPoly_pos (y - 15) ht 3494546346336165718190780944 [6962975215969144386813342720, 4999319025543811858312922624, 1995956474088598663497646080, 520971291222539115946016768, 96389829203764283293040640, 13234498788153815642013696, 1385416852424296948039680, 112262263240826114801664, 7086896141406987878400, 348129355381348499456, 13187595645977886720, 378077229197819904, 7936423105658880, 115101902307328, 1030792151040, 4294967296] (by decide)

theorem chebW33_between (y : Int) (hy : 15 ≤ y) :
    A33 y ^ 2 < 1073741824 * chebW 33 y ∧ 1073741824 * chebW 33 y < (A33 y + 1) ^ 2 := by
  have hD := D33_pos y hy
  have hE := E33_pos y hy
  constructor <;> omega

theorem chebW33_not_square_pos {y v : Int} (hy : 15 ≤ y) : chebW 33 y ≠ v ^ 2 := by
  have hA := A33_nonneg y hy
  have hb := chebW33_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 33) (y := y) (v := v) (m := 32768) (a := A33 y) hA hb.1 hb.2

theorem chebW33_not_square_of_bracket {y v : Int} {a : Int} (ha : 0 ≤ a)
    (h1 : a ^ 2 < 1073741824 * chebW 33 y) (h2 : 1073741824 * chebW 33 y < (a + 1) ^ 2) :
    chebW 33 y ≠ v ^ 2 :=
  chebW_not_square_of_scaled_bracket (n := 33) (y := y) (v := v) (m := 32768) (a := a) ha h1 h2

theorem chebW33_not_square_small {y v : Int} (hy2 : 2 ≤ y) (hylt : y < 15) :
    chebW 33 y ≠ v ^ 2 := by
  have hcases : y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13 ∨ y = 14 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · exact chebW33_not_square_of_bracket (y := 2) (a := 44828527493299)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 3) (a := 57275900494928472)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 4) (a := 7082782935382804879)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 5) (a := 277135355754008421962)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 6) (a := 5395857234761028868232)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 7) (a := 65562421526915632502855)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 8) (a := 566516507263197385944454)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 9) (a := 3780855393073829067960389)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 10) (a := 20603815989527169936410756)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 11) (a := 95358901123639302882455108)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 12) (a := 385794961739064015277861252)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 13) (a := 1394438998464149037554717252)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 14) (a := 4579528572469339137826328708)
      (by decide) (by decide) (by decide)

theorem chebW33_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 33 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · by_cases hlt : y < 15
    · exact chebW33_not_square_small (by omega) hlt
    · exact chebW33_not_square_pos (by omega)
  · have hsymm : chebW 33 (-y) = chebW 33 y := by
      have h := chebW_odd_neg 16 y
      simpa using h
    rw [← hsymm]
    by_cases hlt : -y < 15
    · exact chebW33_not_square_small (by omega) hlt
    · exact chebW33_not_square_pos (by omega)


#print axioms chebW_not_square_of_scaled_bracket
#print axioms no_square_of_between
#print axioms evalNatPoly_pos
#print axioms A23_eq
#print axioms D23_eq
#print axioms E23_eq
#print axioms A23_nonneg
#print axioms D23_pos
#print axioms E23_pos
#print axioms chebW23_between
#print axioms chebW23_not_square_pos
#print axioms chebW23_not_square_small
#print axioms chebW23_not_square
#print axioms A25_eq
#print axioms D25_eq
#print axioms E25_eq
#print axioms A25_nonneg
#print axioms D25_pos
#print axioms E25_pos
#print axioms chebW25_between
#print axioms chebW25_not_square_pos
#print axioms chebW25_not_square_small
#print axioms chebW25_not_square
#print axioms A27_eq
#print axioms D27_eq
#print axioms E27_eq
#print axioms A27_nonneg
#print axioms D27_pos
#print axioms E27_pos
#print axioms chebW27_between
#print axioms chebW27_not_square_pos
#print axioms chebW27_not_square_small
#print axioms chebW27_not_square
#print axioms A29_eq
#print axioms D29_eq
#print axioms E29_eq
#print axioms A29_nonneg
#print axioms D29_pos
#print axioms E29_pos
#print axioms chebW29_between
#print axioms chebW29_not_square_pos
#print axioms chebW29_not_square_small
#print axioms chebW29_not_square
#print axioms A31_eq
#print axioms D31_eq
#print axioms E31_eq
#print axioms A31_nonneg
#print axioms D31_pos
#print axioms E31_pos
#print axioms chebW31_between
#print axioms chebW31_not_square_pos
#print axioms chebW31_not_square_small
#print axioms chebW31_not_square
#print axioms A33_eq
#print axioms D33_eq
#print axioms E33_eq
#print axioms A33_nonneg
#print axioms D33_pos
#print axioms E33_pos
#print axioms chebW33_between
#print axioms chebW33_not_square_pos
#print axioms chebW33_not_square_small
#print axioms chebW33_not_square

end ChebyshevOddSquareGeneral2
