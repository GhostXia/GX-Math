/-
  parity-tools/ConePhaseIdentity.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry).

  Exact integer algebraic formalization of the 3D cone `x^2 + y^2 = n` Hecke phase identities
  discovered in the Parity-Lab 1218 Route-3A probe:
  1. `C4 x y = Re((x + i y)^4)` and `C8 x y = Re((x + i y)^8)` satisfy `2 * C4^2 - n^4 = C8`.
  2. Prime vanishing (`prime_cone_vanishing`): for a single orbit of 8 lattice points on
     `x^2 + y^2 = p` (`p ≡ 1 mod 4` prime), the cleared-denominator Rankin-Selberg cone kernel
     `P_cone(p) = (8 n^2)^2 - 2 * (8 C4)^2 + 8 * (8 C8)` vanishes identically (`= 0`).
  3. Semiprime Brahmagupta-Fibonacci multiplicativity (`brahmagupta_C4_sum`, `brahmagupta_C8_sum`)
     and exact semiprime defect formula (`semiprime_cone_defect`):
     `P_cone(p1 * p2) = 128 * (n1^4 * n2^4 - n1^4 * C8(x2,y2) - n2^4 * C8(x1,y1))`.
  4. Gate-3 sign-indefiniteness obstruction (`semiprime_cone_neg_witness`):
     explicit kernel-verified witness `(10, 1)` (`p1 = 101`) and `(14, 1)` (`p2 = 197`)
     where `P_cone(101 * 197) < 0`, proving `P_cone` cannot be directly bounded by a
     nonnegative upper-bound sieve without further modification.
-/

namespace ParityTools.ConePhase

/-- Unnormalized weight-5 CM Hecke polynomial `Re((x + i y)^4) = x^4 - 6 x^2 y^2 + y^4`. -/
def C4 (x y : Int) : Int :=
  x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4

/-- Unnormalized weight-9 CM Hecke polynomial `Re((x + i y)^8)`. -/
def C8 (x y : Int) : Int :=
  x ^ 8 - 28 * x ^ 6 * y ^ 2 + 70 * x ^ 4 * y ^ 4 - 28 * x ^ 2 * y ^ 6 + y ^ 8

/-- Norm on the 3D cone `x^2 + y^2 = n`. -/
def norm2 (x y : Int) : Int :=
  x ^ 2 + y ^ 2

/-- Exact algebraic double-angle law `2 cos^2(4θ) - 1 = cos(8θ)` in cleared-denominator form. -/
theorem double_angle_C4_C8 (x y : Int) :
    2 * C4 x y ^ 2 - norm2 x y ^ 4 = C8 x y := by
  unfold C4 C8 norm2
  grind

/-- Exact prime vanishing theorem:
    On any single 8-point orbit `(±x, ±y), (±y, ±x)` with `n = x^2 + y^2`,
    setting `R = 8 n^2`, `H1 = 8 C4(x, y)`, `H2 = 8 C8(x, y)`,
    the Rankin-Selberg cone kernel `R^2 - 2 H1^2 + 8 H2` vanishes identically. -/
theorem prime_cone_vanishing (x y : Int) :
    let n := norm2 x y
    let R := 8 * n ^ 2
    let H1 := 8 * C4 x y
    let H2 := 8 * C8 x y
    R ^ 2 - 2 * H1 ^ 2 + 8 * H2 = 0 := by
  dsimp only
  have h := double_angle_C4_C8 x y
  grind

/-! ### Brahmagupta-Fibonacci Semiprime Composition on the 3D Cone -/

/-- First Brahmagupta-Fibonacci composite point `(x1 x2 - y1 y2, x1 y2 + y1 x2)`. -/
def compPlus (x1 y1 x2 y2 : Int) : Int × Int :=
  (x1 * x2 - y1 * y2, x1 * y2 + y1 * x2)

/-- Second Brahmagupta-Fibonacci composite point `(x1 x2 + y1 y2, x1 y2 - y1 x2)`. -/
def compMinus (x1 y1 x2 y2 : Int) : Int × Int :=
  (x1 * x2 + y1 * y2, x1 * y2 - y1 * x2)

theorem norm2_compPlus (x1 y1 x2 y2 : Int) :
    let p := compPlus x1 y1 x2 y2
    norm2 p.1 p.2 = norm2 x1 y1 * norm2 x2 y2 := by
  unfold compPlus norm2
  grind

theorem norm2_compMinus (x1 y1 x2 y2 : Int) :
    let p := compMinus x1 y1 x2 y2
    norm2 p.1 p.2 = norm2 x1 y1 * norm2 x2 y2 := by
  unfold compMinus norm2
  grind

/-- Exact Hecke multiplicativity for `C4`:
    `C4(u+, v+) + C4(u-, v-) = 2 * C4(x1, y1) * C4(x2, y2)`. -/
theorem brahmagupta_C4_sum (x1 y1 x2 y2 : Int) :
    let p := compPlus x1 y1 x2 y2
    let m := compMinus x1 y1 x2 y2
    C4 p.1 p.2 + C4 m.1 m.2 = 2 * C4 x1 y1 * C4 x2 y2 := by
  unfold compPlus compMinus C4
  grind

/-- Exact Hecke multiplicativity for `C8`:
    `C8(u+, v+) + C8(u-, v-) = 2 * C8(x1, y1) * C8(x2, y2)`. -/
theorem brahmagupta_C8_sum (x1 y1 x2 y2 : Int) :
    let p := compPlus x1 y1 x2 y2
    let m := compMinus x1 y1 x2 y2
    C8 p.1 p.2 + C8 m.1 m.2 = 2 * C8 x1 y1 * C8 x2 y2 := by
  unfold compPlus compMinus C8
  grind

/-- Exact Semiprime Cone Defect Identity:
    For two distinct `1 mod 4` prime orbits `(x1, y1)` and `(x2, y2)` with norms `n1, n2`,
    the two composite orbits give `R = 16 (n1 n2)^2`, `H1 = 8 (C4(p) + C4(m))`,
    `H2 = 8 (C8(p) + C8(m))`, and:
    `R^2 - 2 H1^2 + 8 H2 = 128 * (n1^4 * n2^4 - n1^4 * C8(x2, y2) - n2^4 * C8(x1, y1))`. -/
theorem semiprime_cone_defect (x1 y1 x2 y2 : Int) :
    let n1 := norm2 x1 y1
    let n2 := norm2 x2 y2
    let p := compPlus x1 y1 x2 y2
    let m := compMinus x1 y1 x2 y2
    let R := 16 * (n1 * n2) ^ 2
    let H1 := 8 * (C4 p.1 p.2 + C4 m.1 m.2)
    let H2 := 8 * (C8 p.1 p.2 + C8 m.1 m.2)
    R ^ 2 - 2 * H1 ^ 2 + 8 * H2 =
      128 * (n1 ^ 4 * n2 ^ 4 - n1 ^ 4 * C8 x2 y2 - n2 ^ 4 * C8 x1 y1) := by
  dsimp only
  have h1 := double_angle_C4_C8 x1 y1
  have h2 := double_angle_C4_C8 x2 y2
  have hc4 := brahmagupta_C4_sum x1 y1 x2 y2
  have hc8 := brahmagupta_C8_sum x1 y1 x2 y2
  dsimp only at hc4 hc8
  rw [hc4, hc8]
  grind

/-- Explicit Gate-3 Sign-Indefiniteness Witness:
    At `p1 = 101 = 10^2 + 1^2` and `p2 = 197 = 14^2 + 1^2`, the semiprime cone defect
    `P_cone(101 * 197)` is strictly negative (`cos(8θ₁) + cos(8θ₂) > 1`). -/
theorem semiprime_cone_neg_witness :
    let x1 : Int := 10
    let y1 : Int := 1
    let x2 : Int := 14
    let y2 : Int := 1
    let n1 := norm2 x1 y1
    let n2 := norm2 x2 y2
    let p := compPlus x1 y1 x2 y2
    let m := compMinus x1 y1 x2 y2
    let R := 16 * (n1 * n2) ^ 2
    let H1 := 8 * (C4 p.1 p.2 + C4 m.1 m.2)
    let H2 := 8 * (C8 p.1 p.2 + C8 m.1 m.2)
    n1 = 101 ∧ n2 = 197 ∧ R ^ 2 - 2 * H1 ^ 2 + 8 * H2 < 0 := by
  decide

end ParityTools.ConePhase

#print axioms ParityTools.ConePhase.prime_cone_vanishing
#print axioms ParityTools.ConePhase.semiprime_cone_defect
#print axioms ParityTools.ConePhase.semiprime_cone_neg_witness
