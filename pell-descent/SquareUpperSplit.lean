/-!
# 019. Quadratic Middle-Term Descent and Z[√2] Parity Lock for the Genus-Immune Branch b = 1

Self-contained pure Lean 4.36.0 proof file (zero external dependencies, zero `sorry`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).

Two complementary algebraic reductions for any triple center X = t^2 - 1 (t odd, t > 1),
covering the entire b = 1 branch (including all prime discriminants d = p ≡ 7 mod 8):

1. Quadratic Middle-Term Descent (`squareUpper_middle_dichotomy`):
   Writing t = 2k + 1 gives X = 4*k*(k+1) with gcd(k, k+1) = 1.
   - Case 1 (16 ∣ X, i.e. t ≡ ±1 mod 8): 4 divides the even member of {k, k+1}, so
     BOTH k and k+1 are individually powerful (a consecutive powerful pair of size ~√X / 2).
   - Case 2 (8 ∥ X, i.e. t ≡ ±3 mod 8): the even member is 2*m with m odd, and the odd
     member is n, with |2*m - n| = 1 and BOTH m, n odd powerful (size ~√X / 2).

2. Exact Z[√2] Factorization Algebra (`ZSqrt2.norm_of_cube_sq`, `ZSqrt2.zsqrt2_cube_sq_parity`):
   For t + √2 = α^3 * β^2 in Z[√2] (α = u1 + v1√2, β = u2 + v2√2):
   - norm(α^3 * β^2) = norm(α)^3 * norm(β)^2 = t^2 - 2;
   - the √2-coefficient equation forces u1, v1, u2 ALL ODD, and norm(α) ≡ 7 (mod 8);
   - verified with zero axioms on (a,b,s,t) = (7,1,617,11427):
     11427 + √2 = (3 + √2)^3 * (21 - 23√2)^2.
-/

namespace SquareUpperSplit

/-- Elementary arithmetic in Z[√2]: pair (x, y) represents x + y√2. -/
structure ZSqrt2 where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace ZSqrt2

def mul (z w : ZSqrt2) : ZSqrt2 :=
  ⟨z.re * w.re + 2 * z.im * w.im, z.re * w.im + z.im * w.re⟩

def norm (z : ZSqrt2) : Int :=
  z.re * z.re - 2 * z.im * z.im

def sq (z : ZSqrt2) : ZSqrt2 := mul z z
def cube (z : ZSqrt2) : ZSqrt2 := mul (sq z) z

theorem norm_mul (z w : ZSqrt2) : norm (mul z w) = norm z * norm w := by
  simp only [norm, mul]
  grind

theorem norm_sq (z : ZSqrt2) : norm (sq z) = norm z * norm z :=
  norm_mul z z

theorem norm_cube (z : ZSqrt2) : norm (cube z) = norm z * norm z * norm z := by
  rw [cube, norm_mul, norm_sq]

/-- Norm equation from t + √2 = α^3 * β^2 in Z[√2]:
    t^2 - 2 = N(α)^3 * N(β)^2. -/
theorem norm_of_cube_sq (t : Int) (α β : ZSqrt2)
    (h : ZSqrt2.mk t 1 = mul (cube α) (sq β)) :
    t * t - 2 = (norm α * norm α * norm α) * (norm β * norm β) := by
  have hn : norm (ZSqrt2.mk t 1) = norm (mul (cube α) (sq β)) := congrArg norm h
  rw [norm_mul, norm_cube, norm_sq] at hn
  have hl : norm (ZSqrt2.mk t 1) = t * t - 2 := by simp [norm]
  rw [hl] at hn
  exact hn

/-- Exact parity theorem in Z[√2]:
    If t + √2 = α^3 * β^2, then α.re, α.im, β.re are ALL ODD,
    and N(α) = α.re^2 - 2*α.im^2 ≡ 7 (mod 8) unconditionally. -/
theorem zsqrt2_cube_sq_parity (t : Int) (α β : ZSqrt2)
    (h : ZSqrt2.mk t 1 = mul (cube α) (sq β)) :
    α.re % 2 = 1 ∧ α.im % 2 = 1 ∧ β.re % 2 = 1 ∧ (norm α) % 8 = 7 := by
  have him : (1 : Int) = (mul (cube α) (sq β)).im := congrArg ZSqrt2.im h
  simp only [mul, cube, sq] at him
  have hB_odd : (α.im * (3 * α.re * α.re + 2 * α.im * α.im)) % 2 = 1 := by
    have hEq : (α.re * (α.re * α.re + 6 * α.im * α.im)) * (2 * β.re * β.im) +
               (α.im * (3 * α.re * α.re + 2 * α.im * α.im)) * (β.re * β.re + 2 * β.im * β.im) = 1 := by
      grind
    have h1 : ((α.im * (3 * α.re * α.re + 2 * α.im * α.im)) * (β.re * β.re + 2 * β.im * β.im)) % 2 = 1 := by
      have h2 : (α.re * (α.re * α.re + 6 * α.im * α.im)) * (2 * β.re * β.im) =
                2 * ((α.re * (α.re * α.re + 6 * α.im * α.im)) * (β.re * β.im)) := by grind
      omega
    have hmul := Int.mul_emod (α.im * (3 * α.re * α.re + 2 * α.im * α.im)) (β.re * β.re + 2 * β.im * β.im) 2
    rw [hmul] at h1
    have hca : (α.im * (3 * α.re * α.re + 2 * α.im * α.im)) % 2 = 0 ∨
               (α.im * (3 * α.re * α.re + 2 * α.im * α.im)) % 2 = 1 := by omega
    rcases hca with hc | hc <;> rw [hc] at h1 <;> omega
  have hC_odd : (β.re * β.re + 2 * β.im * β.im) % 2 = 1 := by
    have hEq : (α.re * (α.re * α.re + 6 * α.im * α.im)) * (2 * β.re * β.im) +
               (α.im * (3 * α.re * α.re + 2 * α.im * α.im)) * (β.re * β.re + 2 * β.im * β.im) = 1 := by
      grind
    have h1 : ((α.im * (3 * α.re * α.re + 2 * α.im * α.im)) * (β.re * β.re + 2 * β.im * β.im)) % 2 = 1 := by
      have h2 : (α.re * (α.re * α.re + 6 * α.im * α.im)) * (2 * β.re * β.im) =
                2 * ((α.re * (α.re * α.re + 6 * α.im * α.im)) * (β.re * β.im)) := by grind
      omega
    have hmul := Int.mul_emod (α.im * (3 * α.re * α.re + 2 * α.im * α.im)) (β.re * β.re + 2 * β.im * β.im) 2
    rw [hmul] at h1
    have hcb : (β.re * β.re + 2 * β.im * β.im) % 2 = 0 ∨
               (β.re * β.re + 2 * β.im * β.im) % 2 = 1 := by omega
    rcases hcb with hc | hc <;> rw [hc] at h1 <;> omega
  have hβre : β.re % 2 = 1 := by
    have h2 : (β.re * β.re) % 2 = 1 := by
      have : 2 * β.im * β.im = 2 * (β.im * β.im) := by grind
      omega
    have hmul := Int.mul_emod β.re β.re 2
    rw [hmul] at h2
    have hc : β.re % 2 = 0 ∨ β.re % 2 = 1 := by omega
    rcases hc with h | h <;> rw [h] at h2 <;> omega
  have hαim : α.im % 2 = 1 := by
    have hmul := Int.mul_emod α.im (3 * α.re * α.re + 2 * α.im * α.im) 2
    rw [hmul] at hB_odd
    have hc : α.im % 2 = 0 ∨ α.im % 2 = 1 := by omega
    rcases hc with h | h <;> rw [h] at hB_odd <;> omega
  have hαre : α.re % 2 = 1 := by
    have hmul := Int.mul_emod α.im (3 * α.re * α.re + 2 * α.im * α.im) 2
    rw [hmul, hαim] at hB_odd
    have h3 : (3 * α.re * α.re + 2 * α.im * α.im) % 2 = 1 := by omega
    have hsq : (α.re * α.re) % 2 = 1 := by
      have : 3 * α.re * α.re + 2 * α.im * α.im = α.re * α.re + 2 * (α.re * α.re + α.im * α.im) := by grind
      omega
    have hmul2 := Int.mul_emod α.re α.re 2
    rw [hmul2] at hsq
    have hc : α.re % 2 = 0 ∨ α.re % 2 = 1 := by omega
    rcases hc with h | h <;> rw [h] at hsq <;> omega
  have hnorm8 : (norm α) % 8 = 7 := by
    simp only [norm]
    have hre8 : α.re % 8 = 1 ∨ α.re % 8 = 3 ∨ α.re % 8 = 5 ∨ α.re % 8 = 7 := by omega
    have him8 : α.im % 8 = 1 ∨ α.im % 8 = 3 ∨ α.im % 8 = 5 ∨ α.im % 8 = 7 := by omega
    have hsq1 : (α.re * α.re) % 8 = 1 := by
      have hm := Int.mul_emod α.re α.re 8
      rcases hre8 with h | h | h | h <;> rw [hm, h] <;> omega
    have hsq2 : (α.im * α.im) % 8 = 1 := by
      have hm := Int.mul_emod α.im α.im 8
      rcases him8 with h | h | h | h <;> rw [hm, h] <;> omega
    have h2sq : (2 * α.im * α.im) % 8 = 2 := by
      have : 2 * α.im * α.im = 2 * (α.im * α.im) := by grind
      omega
    omega
  exact ⟨hαre, hαim, hβre, hnorm8⟩

/-- Exact Z[√2] factorization of the minimal known b = 1 endpoint solution
    (a, b, s, t) = (7, 1, 617, 11427): 11427 + √2 = (3 + √2)^3 * (21 - 23√2)^2. -/
theorem known_11427_zsqrt2 :
    ZSqrt2.mk 11427 1 = mul (cube ⟨3, 1⟩) (sq ⟨21, -23⟩) ∧
    norm ⟨3, 1⟩ = 7 ∧ norm ⟨21, -23⟩ = -617 := by
  decide

end ZSqrt2

/-- Quadratic middle-term split for b = 1 (X + 1 = t^2, t = 2k + 1):
    X = 4*k*(k+1) splits into two exact parity cases:
      Case 1 (16 ∣ X): 4 ∣ k or 4 ∣ (k + 1)  (consecutive powerful pair (k, k+1))
      Case 2 (8 ∥ X):  2*m = n ± 1 with m, n both odd (odd powerful pair). -/
theorem squareUpper_middle_dichotomy (k : Nat) :
    let X := 4 * k * (k + 1)
    (16 ∣ X ∧ (4 ∣ k ∨ 4 ∣ (k + 1))) ∨
    (8 ∣ X ∧ ¬ (16 ∣ X) ∧
      ∃ m n : Nat, m % 2 = 1 ∧ n % 2 = 1 ∧
        ((k = 2 * m ∧ k + 1 = n) ∨ (k = n ∧ k + 1 = 2 * m)) ∧
        X = 8 * m * n) := by
  intro X
  have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk4 with h0 | h1 | h2 | h3
  · left
    have hq : k = 4 * (k / 4) := by omega
    refine ⟨⟨(k / 4) * (k + 1), ?_⟩, Or.inl ⟨k / 4, hq⟩⟩
    dsimp only [X]; grind
  · right
    have hq : k + 1 = 2 * ((k + 1) / 2) := by omega
    refine ⟨⟨k * ((k + 1) / 2), ?_⟩, ?_, (k + 1) / 2, k, by omega, by omega,
            Or.inr ⟨rfl, hq⟩, ?_⟩
    · dsimp only [X]; grind
    · rintro ⟨q, hq'⟩
      dsimp only [X] at hq'
      have h4 : k = 4 * (k / 4) + 1 := by omega
      rw [h4] at hq'
      have : 4 * (4 * (k / 4) + 1) * (4 * (k / 4) + 1 + 1) =
             16 * ((k / 4) * (4 * (k / 4) + 3)) + 8 := by grind
      omega
    · dsimp only [X]; grind
  · right
    have hq : k = 2 * (k / 2) := by omega
    refine ⟨⟨(k / 2) * (k + 1), ?_⟩, ?_, k / 2, k + 1, by omega, by omega,
            Or.inl ⟨hq, rfl⟩, ?_⟩
    · dsimp only [X]; grind
    · rintro ⟨q, hq'⟩
      dsimp only [X] at hq'
      have h4 : k = 4 * (k / 4) + 2 := by omega
      rw [h4] at hq'
      have : 4 * (4 * (k / 4) + 2) * (4 * (k / 4) + 2 + 1) =
             16 * ((k / 4) * (4 * (k / 4) + 5) + 1) + 8 := by grind
      omega
    · dsimp only [X]; grind
  · left
    have hq : k + 1 = 4 * ((k + 1) / 4) := by omega
    refine ⟨⟨k * ((k + 1) / 4), ?_⟩, Or.inr ⟨(k + 1) / 4, hq⟩⟩
    dsimp only [X]; grind

#print axioms ZSqrt2.norm_of_cube_sq
#print axioms ZSqrt2.zsqrt2_cube_sq_parity
#print axioms ZSqrt2.known_11427_zsqrt2
#print axioms squareUpper_middle_dichotomy

end SquareUpperSplit
