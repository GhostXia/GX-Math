/-
  SmallKernelLocalSieve.lean
  --------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Entry 041: Local-obstruction sieve for the squarefree kernels `(b, s)` of the
  Erdős 364 endpoint equation `b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2`.

  A pair of kernels `(b, s)` is locally obstructed at a modulus `m` when the congruence
  `b ^ 3 * t ^ 2 ≡ a ^ 3 * s ^ 2 + 2 (mod m)` has no solution `(a, t)`. The boolean
  predicate `residueSolvable b s m` decides this by bounded residue enumeration, and
  `checkBatch` certifies a list of `(b, s, m)` triples by kernel reduction.

  Main results:
  1. `not_solvable_of_residueSolvable_false`: soundness of one modular obstruction.
  2. `no_solution_of_checkBatch`: soundness of a certified list of obstructions.
  3. `b1_no_sol_of_three_dvd_s`, `b1_no_sol_of_five_dvd_s`: the `b = 1` branches
     with `3 ∣ s` and `5 ∣ s` are impossible (mod 3 and mod 5 respectively).
  4. `s1_no_sol_of_three_dvd_b`: the `s = 1` branch with `3 ∣ b` is impossible (mod 9).
  5. `odd_b_even_s_no_sol`: when `b` is odd and `s` is even, there is no solution (mod 4).
  6. `killedKernelsLe30`: a kernel-certified list of 338 locally obstructed coprime
     pairs with `b` squarefree, `b ≤ 30`, `s ≤ 30` (a modulus `m ≤ 29` witnesses each).
     In particular it contains `(1, 3, 3)`, `(3, 1, 9)`, `(1, 5, 5)` — the three branches
     flagged as next targets in the Entry 040 handoff are killed by local obstructions.
  7. `small_kernel_batch_338`: every listed pair admits no endpoint solution for ANY
     positive integers `a, t` (no height bound).
  8. `remainingKernelsLe30`: the complementary list of the 53 locally unobstructed
     coprime pairs in the box. It is a local-sieve remainder only: Entry 013's
     residue condition `b ≡ 1 or 5 (mod 8)` is not imposed here (see notes/041).
-/

set_option maxRecDepth 200000

namespace SmallKernelLocalSieve

/-! ### 1. Congruence helpers -/

theorem mod_congr_mul {a b c d m : Nat} (h1 : a % m = c % m) (h2 : b % m = d % m) :
    (a * b) % m = (c * d) % m := by
  rw [Nat.mul_mod, Nat.mul_mod, h1, h2, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem mod_congr_add {a b c d m : Nat} (h1 : a % m = c % m) (h2 : b % m = d % m) :
    (a + b) % m = (c + d) % m := by
  rw [Nat.add_mod, Nat.add_mod, h1, h2, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

/-! ### 2. The bounded residue sieve -/

/-- For fixed `a`, does some `t ∈ {0, …, m - 1}` satisfy the endpoint congruence? -/
def solvableForA (b s m a : Nat) : Bool :=
  (List.range m).any fun t =>
    ((b ^ 3 * t ^ 2) % m == (a ^ 3 * s ^ 2 + 2) % m)

/-- Is the endpoint congruence `b^3 t^2 ≡ a^3 s^2 + 2 (mod m)` solvable in residues? -/
def residueSolvable (b s m : Nat) : Bool :=
  (List.range m).any (solvableForA b s m)

/-- If no residue pair `(a, t)` solves the congruence mod `m > 0`, then there is no
    natural-number solution of the endpoint equation. -/
theorem not_solvable_of_residueSolvable_false {b s m : Nat} (hm : 0 < m)
    (h : residueSolvable b s m = false) :
    ∀ a t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  intro a t heq
  have hany := List.any_eq_false.mp h
  have hat : a % m ∈ List.range m := List.mem_range.mpr (Nat.mod_lt a hm)
  have hnoT : solvableForA b s m (a % m) = false := by
    have h' := hany (a % m) hat
    cases h : solvableForA b s m (a % m) <;> simp [h] at h' ⊢
  have hnoT' := List.any_eq_false.mp hnoT
  have htt : t % m ∈ List.range m := List.mem_range.mpr (Nat.mod_lt t hm)
  have hbeq := hnoT' (t % m) htt
  have hA : (b ^ 3 * (t % m) ^ 2) % m = (b ^ 3 * t ^ 2) % m := by
    apply mod_congr_mul rfl
    exact (Nat.pow_mod t 2 m).symm
  have hB : ((a % m) ^ 3 * s ^ 2 + 2) % m = (a ^ 3 * s ^ 2 + 2) % m := by
    apply mod_congr_add
    · apply mod_congr_mul
      · exact (Nat.pow_mod a 3 m).symm
      · rfl
    · rfl
  have hEq : (b ^ 3 * (t % m) ^ 2) % m = ((a % m) ^ 3 * s ^ 2 + 2) % m := by
    rw [hA, heq]
    exact hB.symm
  exact hbeq (beq_iff_eq.mpr hEq)

/-! ### 3. Certified batch soundness -/

/-- Check a list of `(b, s, m)` obstruction certificates: `m ≥ 2` and no residue solution. -/
def checkBatch : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (b, s, m) :: rest =>
      decide (2 ≤ m) && (!residueSolvable b s m) && checkBatch rest

/-- Soundness of a certified batch: every listed triple excludes all endpoint solutions. -/
theorem no_solution_of_checkBatch :
    ∀ (L : List (Nat × Nat × Nat)), checkBatch L = true →
      ∀ (b s m : Nat), (b, s, m) ∈ L →
        ∀ (a t : Nat), b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2
  | [], _, _, _, _, hmem, _, _, _ => by cases hmem
  | (b0, s0, m0) :: rest, hchk, b, s, m, hmem, a, t, heq => by
      unfold checkBatch at hchk
      rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
      rcases Bool.and_eq_true_iff.mp hhead with ⟨hm2, hnot⟩
      have hm0 : 0 < m0 := by
        have h2 : 2 ≤ m0 := of_decide_eq_true hm2
        omega
      have hfalse : residueSolvable b0 s0 m0 = false := by
        cases h : residueSolvable b0 s0 m0 <;> simp [h] at hnot ⊢
      cases hmem with
      | head => exact not_solvable_of_residueSolvable_false hm0 hfalse a t heq
      | tail _ hm => exact no_solution_of_checkBatch rest htail b s m hm a t heq

/-! ### 4. Elementary general families -/

/-- Squares modulo 3 are `0` or `1`. -/
theorem sq_mod3 (x : Nat) : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hpow : x ^ 2 % 3 = (x % 3) ^ 2 % 3 := Nat.pow_mod x 2 3
  rcases h with h | h | h <;> rw [hpow, h] <;> decide

/-- Cubes modulo 9 are `0`, `1` or `8`. -/
theorem cube_mod9 (x : Nat) : x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have h : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨
      x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  have hpow : x ^ 3 % 9 = (x % 9) ^ 3 % 9 := Nat.pow_mod x 3 9
  rcases h with h | h | h | h | h | h | h | h | h <;> rw [hpow, h] <;> decide

/-- **`b = 1`, `3 ∣ s`**: impossible modulo 3. -/
theorem b1_no_sol_of_three_dvd_s {s : Nat} (h3 : 3 ∣ s) :
    ∀ a t : Nat, t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  intro a t heq
  rcases h3 with ⟨k, rfl⟩
  have hsq : (a ^ 3 * (3 * k) ^ 2 + 2) % 3 = 2 := by
    have : a ^ 3 * (3 * k) ^ 2 + 2 = 3 * (a ^ 3 * (3 * k * k)) + 2 := by
      simp [Nat.pow_succ, Nat.pow_zero]; grind
    rw [this, Nat.mul_add_mod]
  have hmod : t ^ 2 % 3 = 2 := by rw [heq]; exact hsq
  rcases sq_mod3 t with h | h <;> omega

/-- **`b = 1`, `5 ∣ s`**: impossible modulo 5. -/
theorem b1_no_sol_of_five_dvd_s {s : Nat} (h5 : 5 ∣ s) :
    ∀ a t : Nat, t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  intro a t heq
  rcases h5 with ⟨k, rfl⟩
  have hsqmod : ∀ x : Nat, x ^ 2 % 5 = 0 ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4 := by
    intro x
    have h : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
    have hpow : x ^ 2 % 5 = (x % 5) ^ 2 % 5 := Nat.pow_mod x 2 5
    rcases h with h | h | h | h | h <;> rw [hpow, h] <;> decide
  have hre : (a ^ 3 * (5 * k) ^ 2 + 2) % 5 = 2 := by
    have : a ^ 3 * (5 * k) ^ 2 + 2 = 5 * (a ^ 3 * (5 * k * k)) + 2 := by
      simp [Nat.pow_succ, Nat.pow_zero]; grind
    rw [this, Nat.mul_add_mod]
  have hmod : t ^ 2 % 5 = 2 := by rw [heq]; exact hre
  rcases hsqmod t with h | h | h <;> omega

/-- **`s = 1`, `3 ∣ b`**: impossible modulo 9. -/
theorem s1_no_sol_of_three_dvd_b {b : Nat} (h3 : 3 ∣ b) :
    ∀ a t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 + 2 := by
  intro a t heq
  rcases h3 with ⟨k, rfl⟩
  have hdiv : 27 ∣ a ^ 3 + 2 := by
    refine ⟨k ^ 3 * t ^ 2, ?_⟩
    rw [← heq]
    simp [Nat.pow_succ, Nat.pow_zero]
    grind
  have h9 : (a ^ 3 + 2) % 9 = 0 := by
    rcases hdiv with ⟨m, hm⟩
    rw [hm, show 27 * m = 9 * (3 * m) by grind]
    exact Nat.mul_mod_right 9 (3 * m)
  have hadd := Nat.add_mod (a ^ 3) 2 9
  rcases cube_mod9 a with h | h | h <;> omega

/-- **Odd `b`, even `s`**: impossible modulo 4. -/
theorem odd_b_even_s_no_sol {b s : Nat} (hb : b % 2 = 1) (hs : s % 2 = 0) :
    ∀ a t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  intro a t heq
  have hs2 : s ^ 2 % 4 = 0 := by
    rcases Nat.dvd_of_mod_eq_zero hs with ⟨k, rfl⟩
    have : (2 * k) ^ 2 = 4 * (k * k) := by simp [Nat.pow_succ, Nat.pow_zero]; grind
    rw [this, Nat.mul_mod_right]
  have hb3 : b ^ 3 % 4 = b % 4 := by
    have hpow : b ^ 3 % 4 = (b % 4) ^ 3 % 4 := Nat.pow_mod b 3 4
    have hb4' : b % 4 = 1 ∨ b % 4 = 3 := by omega
    rcases hb4' with h | h <;> rw [hpow, h] <;> decide
  have hR : (a ^ 3 * s ^ 2 + 2) % 4 = 2 := by
    rw [Nat.add_mod, Nat.mul_mod, hs2]
    simp
  have ht : t ^ 2 % 4 = 0 ∨ t ^ 2 % 4 = 1 := by
    have h : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    have hpow : t ^ 2 % 4 = (t % 4) ^ 2 % 4 := Nat.pow_mod t 2 4
    rcases h with h | h | h | h <;> rw [hpow, h] <;> decide
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by omega
  have hprod : ((b % 4) * (t ^ 2 % 4)) % 4 = 2 := by
    have hL : (b ^ 3 * t ^ 2) % 4 = ((b % 4) * (t ^ 2 % 4)) % 4 := by
      rw [Nat.mul_mod, hb3]
    rw [← hL, heq, hR]
  rcases hb4 with hb' | hb' <;> rcases ht with ht' | ht' <;> rw [hb', ht'] at hprod <;> omega

/-! ### 5. Certified batch: locally obstructed kernels in the box `b, s ≤ 30` -/

/-! The list below enumerates the 338 coprime pairs `(b, s)` with `b` squarefree,
    `1 ≤ b ≤ 30`, `1 ≤ s ≤ 30` for which some modulus `m ≤ 29` kills the endpoint
    congruence. For every `(b, s)` the least such modulus `m` is recorded. -/


def killedKernelsLe30 : List (Nat × Nat × Nat) := [
  (1, 2, 4),
  (1, 3, 3),
  (1, 4, 4),
  (1, 5, 5),
  (1, 6, 3),
  (1, 8, 4),
  (1, 9, 3),
  (1, 10, 4),
  (1, 11, 11),
  (1, 12, 3),
  (1, 13, 13),
  (1, 14, 4),
  (1, 15, 3),
  (1, 16, 4),
  (1, 18, 3),
  (1, 19, 19),
  (1, 20, 4),
  (1, 21, 3),
  (1, 22, 4),
  (1, 24, 3),
  (1, 25, 5),
  (1, 26, 4),
  (1, 27, 3),
  (1, 28, 4),
  (1, 29, 29),
  (1, 30, 3),
  (2, 1, 4),
  (2, 3, 4),
  (2, 5, 4),
  (2, 7, 4),
  (2, 9, 4),
  (2, 11, 4),
  (2, 13, 4),
  (2, 15, 4),
  (2, 17, 4),
  (2, 19, 4),
  (2, 21, 4),
  (2, 23, 4),
  (2, 25, 4),
  (2, 27, 4),
  (2, 29, 4),
  (3, 1, 9),
  (3, 2, 4),
  (3, 4, 4),
  (3, 7, 7),
  (3, 8, 4),
  (3, 10, 4),
  (3, 11, 9),
  (3, 13, 13),
  (3, 14, 4),
  (3, 16, 4),
  (3, 17, 9),
  (3, 19, 9),
  (3, 20, 4),
  (3, 22, 4),
  (3, 25, 9),
  (3, 26, 4),
  (3, 28, 4),
  (3, 29, 9),
  (5, 2, 4),
  (5, 4, 4),
  (5, 6, 4),
  (5, 7, 7),
  (5, 8, 4),
  (5, 11, 11),
  (5, 12, 4),
  (5, 14, 4),
  (5, 16, 4),
  (5, 17, 17),
  (5, 18, 4),
  (5, 19, 19),
  (5, 21, 7),
  (5, 22, 4),
  (5, 23, 23),
  (5, 24, 4),
  (5, 26, 4),
  (5, 28, 4),
  (5, 29, 29),
  (6, 1, 4),
  (6, 5, 4),
  (6, 7, 4),
  (6, 11, 4),
  (6, 13, 4),
  (6, 17, 4),
  (6, 19, 4),
  (6, 23, 4),
  (6, 25, 4),
  (6, 29, 4),
  (7, 1, 7),
  (7, 2, 4),
  (7, 3, 3),
  (7, 4, 4),
  (7, 5, 7),
  (7, 6, 3),
  (7, 8, 4),
  (7, 9, 3),
  (7, 10, 4),
  (7, 12, 3),
  (7, 13, 7),
  (7, 15, 3),
  (7, 16, 4),
  (7, 17, 17),
  (7, 18, 3),
  (7, 19, 7),
  (7, 20, 4),
  (7, 22, 4),
  (7, 23, 7),
  (7, 24, 3),
  (7, 26, 4),
  (7, 27, 3),
  (7, 29, 7),
  (7, 30, 3),
  (10, 1, 4),
  (10, 3, 3),
  (10, 7, 4),
  (10, 9, 3),
  (10, 11, 4),
  (10, 13, 4),
  (10, 17, 4),
  (10, 19, 4),
  (10, 21, 3),
  (10, 23, 4),
  (10, 27, 3),
  (10, 29, 4),
  (11, 2, 4),
  (11, 4, 4),
  (11, 5, 5),
  (11, 6, 4),
  (11, 8, 4),
  (11, 10, 4),
  (11, 12, 4),
  (11, 14, 4),
  (11, 15, 5),
  (11, 16, 4),
  (11, 17, 17),
  (11, 18, 4),
  (11, 19, 19),
  (11, 20, 4),
  (11, 23, 23),
  (11, 24, 4),
  (11, 25, 5),
  (11, 26, 4),
  (11, 28, 4),
  (11, 30, 4),
  (13, 1, 13),
  (13, 2, 4),
  (13, 3, 3),
  (13, 4, 4),
  (13, 5, 13),
  (13, 6, 3),
  (13, 7, 7),
  (13, 8, 4),
  (13, 9, 3),
  (13, 10, 4),
  (13, 11, 13),
  (13, 12, 3),
  (13, 14, 4),
  (13, 15, 3),
  (13, 16, 4),
  (13, 18, 3),
  (13, 20, 4),
  (13, 21, 3),
  (13, 22, 4),
  (13, 23, 13),
  (13, 24, 3),
  (13, 25, 13),
  (13, 27, 3),
  (13, 28, 4),
  (13, 29, 13),
  (13, 30, 3),
  (14, 1, 4),
  (14, 3, 4),
  (14, 5, 4),
  (14, 9, 4),
  (14, 11, 4),
  (14, 13, 4),
  (14, 15, 4),
  (14, 17, 4),
  (14, 19, 4),
  (14, 23, 4),
  (14, 25, 4),
  (14, 27, 4),
  (14, 29, 4),
  (15, 1, 9),
  (15, 2, 4),
  (15, 4, 4),
  (15, 7, 9),
  (15, 8, 4),
  (15, 11, 9),
  (15, 14, 4),
  (15, 16, 4),
  (15, 17, 9),
  (15, 19, 9),
  (15, 22, 4),
  (15, 23, 23),
  (15, 26, 4),
  (15, 28, 4),
  (15, 29, 9),
  (17, 2, 4),
  (17, 4, 4),
  (17, 6, 4),
  (17, 7, 7),
  (17, 8, 4),
  (17, 10, 4),
  (17, 12, 4),
  (17, 13, 13),
  (17, 14, 4),
  (17, 16, 4),
  (17, 18, 4),
  (17, 19, 19),
  (17, 20, 4),
  (17, 21, 7),
  (17, 22, 4),
  (17, 23, 23),
  (17, 24, 4),
  (17, 26, 4),
  (17, 28, 4),
  (17, 30, 4),
  (19, 1, 19),
  (19, 2, 4),
  (19, 3, 3),
  (19, 4, 4),
  (19, 5, 5),
  (19, 6, 3),
  (19, 7, 7),
  (19, 8, 4),
  (19, 9, 3),
  (19, 10, 4),
  (19, 11, 19),
  (19, 12, 3),
  (19, 14, 4),
  (19, 15, 3),
  (19, 16, 4),
  (19, 17, 19),
  (19, 18, 3),
  (19, 20, 4),
  (19, 21, 3),
  (19, 22, 4),
  (19, 23, 23),
  (19, 24, 3),
  (19, 25, 5),
  (19, 26, 4),
  (19, 27, 3),
  (19, 28, 4),
  (19, 30, 3),
  (21, 1, 7),
  (21, 2, 4),
  (21, 4, 4),
  (21, 5, 5),
  (21, 8, 4),
  (21, 10, 4),
  (21, 11, 9),
  (21, 13, 7),
  (21, 16, 4),
  (21, 17, 9),
  (21, 19, 7),
  (21, 20, 4),
  (21, 22, 4),
  (21, 23, 7),
  (21, 25, 5),
  (21, 26, 4),
  (21, 29, 7),
  (22, 1, 4),
  (22, 3, 3),
  (22, 5, 4),
  (22, 7, 4),
  (22, 9, 3),
  (22, 13, 4),
  (22, 15, 3),
  (22, 17, 4),
  (22, 19, 4),
  (22, 21, 3),
  (22, 23, 4),
  (22, 25, 4),
  (22, 27, 3),
  (22, 29, 4),
  (23, 2, 4),
  (23, 4, 4),
  (23, 6, 4),
  (23, 8, 4),
  (23, 10, 4),
  (23, 11, 11),
  (23, 12, 4),
  (23, 13, 13),
  (23, 14, 4),
  (23, 16, 4),
  (23, 17, 17),
  (23, 18, 4),
  (23, 19, 19),
  (23, 20, 4),
  (23, 22, 4),
  (23, 24, 4),
  (23, 26, 4),
  (23, 28, 4),
  (23, 29, 29),
  (23, 30, 4),
  (26, 1, 4),
  (26, 3, 4),
  (26, 5, 4),
  (26, 7, 4),
  (26, 9, 4),
  (26, 11, 4),
  (26, 15, 4),
  (26, 17, 4),
  (26, 19, 4),
  (26, 21, 4),
  (26, 23, 4),
  (26, 25, 4),
  (26, 27, 4),
  (26, 29, 4),
  (29, 2, 4),
  (29, 4, 4),
  (29, 5, 5),
  (29, 6, 4),
  (29, 8, 4),
  (29, 10, 4),
  (29, 12, 4),
  (29, 13, 13),
  (29, 14, 4),
  (29, 15, 5),
  (29, 16, 4),
  (29, 17, 17),
  (29, 18, 4),
  (29, 20, 4),
  (29, 22, 4),
  (29, 24, 4),
  (29, 25, 5),
  (29, 26, 4),
  (29, 28, 4),
  (29, 30, 4),
  (30, 1, 4),
  (30, 7, 4),
  (30, 11, 4),
  (30, 13, 4),
  (30, 17, 4),
  (30, 19, 4),
  (30, 23, 4),
  (30, 29, 4)
]

def remainingKernelsLe30 : List (Nat × Nat) := [
  (1, 1),
  (1, 7),
  (1, 17),
  (1, 23),
  (3, 5),
  (3, 23),
  (5, 1),
  (5, 3),
  (5, 9),
  (5, 13),
  (5, 27),
  (7, 11),
  (7, 25),
  (11, 1),
  (11, 3),
  (11, 7),
  (11, 9),
  (11, 13),
  (11, 21),
  (11, 27),
  (11, 29),
  (13, 17),
  (13, 19),
  (15, 13),
  (17, 1),
  (17, 3),
  (17, 5),
  (17, 9),
  (17, 11),
  (17, 15),
  (17, 25),
  (17, 27),
  (17, 29),
  (19, 13),
  (19, 29),
  (23, 1),
  (23, 3),
  (23, 5),
  (23, 7),
  (23, 9),
  (23, 15),
  (23, 21),
  (23, 25),
  (23, 27),
  (29, 1),
  (29, 3),
  (29, 7),
  (29, 9),
  (29, 11),
  (29, 19),
  (29, 21),
  (29, 23),
  (29, 27)
]

/-- The 338-entry list is certified by kernel reduction. -/
theorem killedKernelsLe30_check : checkBatch killedKernelsLe30 = true := rfl

/-- **Main batch theorem (Entry 041)**: every one of the 338 listed `(b, s)` pairs admits
    no natural-number solution `(a, t)` of the endpoint equation
    `b^3 * t^2 = a^3 * s^2 + 2` — with no height bound on `a, t`. -/
theorem small_kernel_batch_338 :
    ∀ (b s m : Nat), (b, s, m) ∈ killedKernelsLe30 →
      ∀ (a t : Nat), b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 :=
  no_solution_of_checkBatch killedKernelsLe30 killedKernelsLe30_check

theorem killedKernelsLe30_length : killedKernelsLe30.length = 338 := rfl
theorem remainingKernelsLe30_length : remainingKernelsLe30.length = 53 := rfl

/-- The named next targets of the Entry 040 handoff are all certified members:
    `b = 1, s = 3` (killed mod 3), `b = 3, s = 1` (killed mod 9), and
    `b = 1, s = 5` (killed mod 5). -/
theorem mem_b1_s3 : (1, 3, 3) ∈ killedKernelsLe30 := by decide
theorem mem_b3_s1 : (3, 1, 9) ∈ killedKernelsLe30 := by decide
theorem mem_b1_s5 : (1, 5, 5) ∈ killedKernelsLe30 := by decide

/-- **Named special cases in the simplified shape used in the notes**:
    - `b = 1, s = 3`: `t^2 = 9 a^3 + 2` has no natural-number solution;
    - `b = 3, s = 1`: `27 t^2 = a^3 + 2` has no natural-number solution;
    - `b = 1, s = 5`: `t^2 = 25 a^3 + 2` has no natural-number solution. -/
theorem no_sol_b1_s3 : ∀ a t : Nat, t ^ 2 ≠ a ^ 3 * 9 + 2 :=
  b1_no_sol_of_three_dvd_s (s := 3) (by decide)

theorem no_sol_b3_s1 : ∀ a t : Nat, 27 * t ^ 2 ≠ a ^ 3 + 2 :=
  s1_no_sol_of_three_dvd_b (b := 3) (by decide)

theorem no_sol_b1_s5 : ∀ a t : Nat, t ^ 2 ≠ a ^ 3 * 25 + 2 :=
  b1_no_sol_of_five_dvd_s (s := 5) (by decide)

#print axioms not_solvable_of_residueSolvable_false
#print axioms no_solution_of_checkBatch
#print axioms small_kernel_batch_338
#print axioms b1_no_sol_of_three_dvd_s
#print axioms b1_no_sol_of_five_dvd_s
#print axioms s1_no_sol_of_three_dvd_b
#print axioms odd_b_even_s_no_sol
#print axioms no_sol_b1_s3
#print axioms no_sol_b3_s1
#print axioms no_sol_b1_s5

end SmallKernelLocalSieve
