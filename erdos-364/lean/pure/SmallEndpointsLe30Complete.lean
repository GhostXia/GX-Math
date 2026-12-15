/-
  SmallEndpointsLe30Complete.lean
  -------------------------------
  Zero-dependency pure Lean 4.36.0 module (no imports, no Mathlib, no Real, no sorry,
  no admit, no axiom, no native_decide).

  Entry 065: Unified classification of the small endpoint kernels of Erdős #364.

  This module embeds the complete proof bodies of the endpoint branches needed by the
  classification:
    * `lean/pure/SmallKernelLocalSieve.lean`  (Entry 041: 338-pair local sieve,
      `killedKernelsLe30`, `remainingKernelsLe30`, `small_kernel_batch_338`);
    * `lean/pure/MordellB1S1Complete.lean`    (Entry 040: `(b, s) = (1, 1)`);
    * `lean/pure/B1S7Complete.lean`           (Entry 043: `(b, s) = (1, 7)`);
    * `lean/pure/B5S1Unconditional.lean`      (Entry 059: `(b, s) = (5, 1)`);
    * `lean/pure/B29DescentBranches.lean`     (Entry 060: `(29, 3), (29, 9),
      (29, 19), (29, 21)`);
    * `lean/pure/B1InfiniteFamily.lean`       (Entry 062: `(17, 1)`).

  The final namespace `SmallEndpointsLe30Complete` states Entry 013's legal endpoint
  faithfully (`LegalEndpoint`: positivity, squarefree coprime kernels, forced residue
  classes, and `b^3 * t^2 = a^3 * s^2 + 2`), proves that every legal endpoint with
  `b ≤ 30` and `s ≤ 30` has its kernel pair in the explicit 21-element open list
  `openKernelsLe30`, and proves unconditionally that all eight pairs in
  `closedKernelsLe30` admit no endpoint solution.

  The theorem is a classification of small endpoint kernels, not a solution of
  Erdős #364: the 21 kernel pairs in `openKernelsLe30` remain open.

  Compile with:
    lean -DwarningAsError=true lean\pure\SmallEndpointsLe30Complete.lean
-/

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


end SmallKernelLocalSieve
/-
  Entry 040: Complete Unconditional Solution of Mordell's Equation `t^2 - 2 = a^3`
  (The `b = 1, s = 1` Branch of the Erdős 364 Endpoint Equation `b^3 t^2 = a^3 s^2 + 2`)

  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Mathematical architecture:
  1. Part 1 (`ZSqrt2`): Norm-Euclidean UFD + coprime cubic splitting + unit descent modulo cubes
     (`ε_0 ∈ {1, 1 + √2, -1 + √2}`). Parity mod 4 forces `t` odd, making `t + √2` and `t - √2`
     coprime in `Z[√2]`. Eliminating `ε_0 = 1` and unifying `ε_0 = ±1 + √2` reduces
     `t^2 - 2 = a^3` to the single cubic Thue equation `x^3 + 3 x v^2 - 2 v^3 = 1`.
  2. Part 2 (`ZAlpha`, `α^3 + 3α - 2 = 0`, discriminant `-216`, unit rank 1):
     Pure-integer Cholesky sum-of-squares fundamental unit theorem (`zalpha_unit_is_pow`)
     at `t_0 = 31/52` (`S = 5408`, `D = 35331`), proving every norm-1 unit is `u^n` or
     `(u⁻¹)^(n+1)` for `u = 1 - α - α^2`, `u⁻¹ = 17 + 3α + 5α^2`.
  3. Part 3 (Negative powers & Skolem 3-adic):
     All negative powers `(u⁻¹)^(n+1)` have strictly positive coordinates (`c > 0`), and
     for positive powers `u^3 = 1 + 3 γ` (`γ = 8 - 11α - 5α^2`), Skolem's 3-adic method
     proves `(u^n).c = 0 ↔ n = 0`, yielding `x = 1, v = 0`, hence `a = -1, t = ±1`.

  Main theorems (all verified over standard axioms `[propext, Classical.choice, Quot.sound]`):
  - `mordell_t2_sub_2_eq_a3_iff (a t : Int) : t ^ 2 - 2 = a ^ 3 ↔ a = -1 ∧ (t = 1 ∨ t = -1)`
  - `b1_s1_no_pos_solution {a t : Int} (ha : 0 < a) : t ^ 2 ≠ a ^ 3 + 2`
-/

namespace MordellB1S1Complete

/-! ============================================================================
    PART 1: Norm-Euclidean UFD & Cubic Reduction in `Z[√2]`
    ============================================================================ -/

@[ext]
structure ZSqrt2 where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace ZSqrt2

def zero : ZSqrt2 := ⟨0, 0⟩
def one : ZSqrt2 := ⟨1, 0⟩
def eps : ZSqrt2 := ⟨1, 1⟩
def epsInv : ZSqrt2 := ⟨-1, 1⟩
def ofInt (n : Int) : ZSqrt2 := ⟨n, 0⟩
def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : ZSqrt2) : ZSqrt2 := ⟨-x.re, -x.im⟩
def sub (x y : ZSqrt2) : ZSqrt2 := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : ZSqrt2) : ZSqrt2 :=
  ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : ZSqrt2) : ZSqrt2 := ⟨x.re, -x.im⟩
def norm (x : ZSqrt2) : Int := x.re * x.re - 2 * x.im * x.im
def natNorm (x : ZSqrt2) : Nat := Int.natAbs (norm x)

def pow (x : ZSqrt2) : Nat → ZSqrt2
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero ZSqrt2 := ⟨zero⟩
instance : One ZSqrt2 := ⟨one⟩
instance : Add ZSqrt2 := ⟨add⟩
instance : Neg ZSqrt2 := ⟨neg⟩
instance : Sub ZSqrt2 := ⟨sub⟩
instance : Mul ZSqrt2 := ⟨mul⟩
instance : HPow ZSqrt2 Nat ZSqrt2 := ⟨pow⟩

local macro "zs2_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    Neg.neg, OfNat.ofNat, Zero.zero, One.one, mul, add, sub, neg, zero, one, conj, ofInt,
    eps, epsInv, norm] <;> grind))

theorem mul_comm (x y : ZSqrt2) : x * y = y * x := by zs2_ring
theorem mul_assoc (x y z : ZSqrt2) : (x * y) * z = x * (y * z) := by zs2_ring
theorem one_mul (x : ZSqrt2) : (1 : ZSqrt2) * x = x := by zs2_ring
theorem mul_one (x : ZSqrt2) : x * (1 : ZSqrt2) = x := by rw [mul_comm, one_mul]
theorem zero_mul (x : ZSqrt2) : (0 : ZSqrt2) * x = 0 := by zs2_ring
theorem mul_zero (x : ZSqrt2) : x * (0 : ZSqrt2) = 0 := by rw [mul_comm, zero_mul]
theorem mul_add (x y z : ZSqrt2) : x * (y + z) = x * y + x * z := by zs2_ring
theorem add_mul (x y z : ZSqrt2) : (x + y) * z = x * z + y * z := by zs2_ring
theorem mul_sub (x y z : ZSqrt2) : x * (y - z) = x * y - x * z := by zs2_ring
theorem sub_mul (x y z : ZSqrt2) : (x - y) * z = x * z - y * z := by zs2_ring
theorem add_comm (x y : ZSqrt2) : x + y = y + x := by zs2_ring
theorem sub_add_cancel (x y : ZSqrt2) : (x - y) + y = x := by zs2_ring
theorem ofInt_mul (a b : Int) : ofInt a * ofInt b = ofInt (a * b) := by zs2_ring

theorem ofInt_pow (a : Int) : ∀ n : Nat, (ofInt a) ^ n = ofInt (a ^ n)
  | 0 => by rw [Int.pow_zero]; rfl
  | n + 1 => by
    show pow (ofInt a) n * ofInt a = ofInt (a ^ (n + 1))
    have ih : pow (ofInt a) n = ofInt (a ^ n) := ofInt_pow a n
    rw [ih, ofInt_mul, Int.pow_succ]

theorem pow_zero (x : ZSqrt2) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZSqrt2) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZSqrt2) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]
theorem pow_two (x : ZSqrt2) : x ^ 2 = x * x := by rw [pow_succ, pow_one]
theorem pow_three (x : ZSqrt2) : x ^ 3 = x * x * x := by rw [pow_succ, pow_two]

theorem mul_pow (x y : ZSqrt2) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by rw [pow_zero, pow_zero, pow_zero, one_mul]
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow x y n]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc (y ^ n) x y, mul_comm (y ^ n) x, mul_assoc]

theorem norm_mul (x y : ZSqrt2) : norm (x * y) = norm x * norm y := by
  simp only [norm, HMul.hMul, Mul.mul, mul]
  grind

theorem natNorm_mul (x y : ZSqrt2) : natNorm (x * y) = natNorm x * natNorm y := by
  simp only [natNorm, norm_mul, Int.natAbs_mul]

theorem natNorm_one : natNorm 1 = 1 := rfl
theorem natNorm_zero : natNorm 0 = 0 := rfl

theorem mul_conj (x : ZSqrt2) : x * conj x = ofInt (norm x) := by zs2_ring

/-- Irrationality of `√2`: `a^2 = 2 b^2 → a = 0 ∧ b = 0`. -/
theorem sq_eq_two_sq_zero : ∀ (n : Nat) (a b : Int), Int.natAbs a = n →
    a * a = 2 * b * b → a = 0 ∧ b = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hna h
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by
        by_cases hb : b = 0
        · exact hb
        · exfalso
          have hpos : 0 < Int.natAbs b := Int.natAbs_pos.mpr hb
          have hbb : b * b = ((Int.natAbs b * Int.natAbs b : Nat) : Int) :=
            (Int.natAbs_mul_self (a := b)).symm
          have hgt : 0 < Int.natAbs b * Int.natAbs b := Nat.mul_pos hpos hpos
          have h2bb : 2 * b * b = 2 * (b * b) := by grind
          omega
      exact ⟨rfl, hb0⟩
    · have ha_even : a % 2 = 0 := by
        have hmod : (a * a) % 2 = 0 := by
          rw [h]; have : 2 * b * b = 2 * (b * b) := by grind
          rw [this, Int.mul_emod_right]
        rw [Int.mul_emod] at hmod
        have hr : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rcases hr with h0 | h1
        · exact h0
        · rw [h1] at hmod; simp at hmod
      let a' := a / 2
      have ha_eq : a = 2 * a' := by omega
      have hb_eq : b * b = 2 * a' * a' := by rw [ha_eq] at h; grind
      have hb_even : b % 2 = 0 := by
        have hmod : (b * b) % 2 = 0 := by
          rw [hb_eq]; have : 2 * a' * a' = 2 * (a' * a') := by grind
          rw [this, Int.mul_emod_right]
        rw [Int.mul_emod] at hmod
        have hr : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases hr with h0 | h1
        · exact h0
        · rw [h1] at hmod; simp at hmod
      let b' := b / 2
      have hb_eq2 : b = 2 * b' := by omega
      have hnew : a' * a' = 2 * b' * b' := by rw [hb_eq2] at hb_eq; grind
      have hlt : Int.natAbs a' < n := by
        have hpos : 0 < Int.natAbs a := Int.natAbs_pos.mpr ha0
        omega
      have ⟨ha'0, hb'0⟩ := ih (Int.natAbs a') hlt a' b' rfl hnew
      omega

theorem natNorm_eq_zero_iff (x : ZSqrt2) : natNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : norm x = 0 := Int.natAbs_eq_zero.mp h
    unfold norm at h0
    have ⟨hre, him⟩ := sq_eq_two_sq_zero (Int.natAbs x.re) x.re x.im rfl (by omega)
    ext <;> assumption
  · rintro rfl; rfl

theorem mul_eq_zero_iff (x y : ZSqrt2) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have hn : natNorm (x * y) = 0 := by rw [h]; rfl
    rw [natNorm_mul] at hn
    rcases Nat.mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((natNorm_eq_zero_iff x).mp hx)
    · exact Or.inr ((natNorm_eq_zero_iff y).mp hy)
  · rintro (rfl | rfl)
    · exact zero_mul y
    · exact mul_zero x

theorem mul_left_cancel {a b c : ZSqrt2} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h0 : a * (b - c) = 0 := by
    rw [mul_sub, h]
    ext <;> show _ - _ = 0 <;> omega
  rcases (mul_eq_zero_iff a (b - c)).mp h0 with ha0 | hbc
  · exact absurd ha0 ha
  · have h1 := sub_add_cancel b c
    rw [hbc] at h1
    ext
    · have := congrArg ZSqrt2.re h1; show b.re = c.re; exact this.symm.trans (Int.zero_add c.re)
    · have := congrArg ZSqrt2.im h1; show b.im = c.im; exact this.symm.trans (Int.zero_add c.im)

/-! ### 1.2 Divisibility, Units, and Norm-Euclidean Division -/

def Dvd (a b : ZSqrt2) : Prop := ∃ c : ZSqrt2, b = a * c
def IsUnit (u : ZSqrt2) : Prop := ∃ v : ZSqrt2, u * v = 1
def Coprime (a b : ZSqrt2) : Prop := ∀ d : ZSqrt2, Dvd d a → Dvd d b → IsUnit d
def Irred (p : ZSqrt2) : Prop :=
  1 < natNorm p ∧ ∀ a b : ZSqrt2, p = a * b → IsUnit a ∨ IsUnit b

theorem isUnit_iff_natNorm_eq_one (u : ZSqrt2) : IsUnit u ↔ natNorm u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have h : natNorm u * natNorm v = 1 := by rw [← natNorm_mul, hv]; rfl
    exact Nat.eq_one_of_mul_eq_one_right h
  · intro h
    have hnorm : norm u = 1 ∨ norm u = -1 := by unfold natNorm at h; omega
    rcases hnorm with h1 | hm1
    · refine ⟨conj u, ?_⟩; rw [mul_conj, h1]; rfl
    · refine ⟨neg (conj u), ?_⟩
      have hmul : u * neg (conj u) = neg (u * conj u) := by zs2_ring
      rw [hmul, mul_conj, hm1]; ext <;> decide

theorem isUnit_mul {u v : ZSqrt2} (hu : IsUnit u) (hv : IsUnit v) : IsUnit (u * v) := by
  rw [isUnit_iff_natNorm_eq_one] at hu hv ⊢
  rw [natNorm_mul, hu, hv]

theorem dvd_refl (a : ZSqrt2) : Dvd a a := ⟨1, (mul_one a).symm⟩
theorem dvd_trans {a b c : ZSqrt2} (h1 : Dvd a b) (h2 : Dvd b c) : Dvd a c := by
  rcases h1 with ⟨x, rfl⟩; rcases h2 with ⟨y, rfl⟩; exact ⟨x * y, mul_assoc a x y⟩
theorem dvd_mul_right (a b : ZSqrt2) : Dvd a (a * b) := ⟨b, rfl⟩
theorem dvd_mul_left (a b : ZSqrt2) : Dvd b (a * b) := ⟨a, mul_comm a b⟩
theorem dvd_add {d a b : ZSqrt2} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a + b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x + y, (mul_add d x y).symm⟩
theorem dvd_sub {d a b : ZSqrt2} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a - b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x - y, (mul_sub d x y).symm⟩
theorem natNorm_dvd_of_dvd {a b : ZSqrt2} (h : Dvd a b) : natNorm a ∣ natNorm b := by
  rcases h with ⟨c, rfl⟩; exact ⟨natNorm c, natNorm_mul a c⟩

def nearestDiv (n d : Int) : Int :=
  if 0 < d then (2 * n + d) / (2 * d)
  else (2 * (-n) + (-d)) / (2 * (-d))

theorem nearestDiv_spec (n d : Int) (hd : d ≠ 0) :
    Int.natAbs (2 * (n - nearestDiv n d * d)) ≤ Int.natAbs d := by
  unfold nearestDiv
  by_cases hpos : 0 < d
  · simp only [hpos, ite_true]
    have hrem_nn : 0 ≤ (2 * n + d) % (2 * d) := Int.emod_nonneg _ (by omega)
    have hrem_lt : (2 * n + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ (by omega)
    have hdiv : (2 * n + d) % (2 * d) + (2 * d) * ((2 * n + d) / (2 * d)) = 2 * n + d :=
      Int.emod_add_mul_ediv (2 * n + d) (2 * d)
    have hdiff : 2 * (n - (2 * n + d) / (2 * d) * d) = (2 * n + d) % (2 * d) - d := by grind
    omega
  · simp only [hpos, ite_false]
    have hrem_nn : 0 ≤ (2 * (-n) + (-d)) % (2 * (-d)) := Int.emod_nonneg _ (by omega)
    have hrem_lt : (2 * (-n) + (-d)) % (2 * (-d)) < 2 * (-d) := Int.emod_lt_of_pos _ (by omega)
    have hdiv : (2 * (-n) + (-d)) % (2 * (-d)) + (2 * (-d)) * ((2 * (-n) + (-d)) / (2 * (-d))) =
                2 * (-n) + (-d) :=
      Int.emod_add_mul_ediv (2 * (-n) + (-d)) (2 * (-d))
    have hdiff : 2 * (n - (2 * (-n) + (-d)) / (2 * (-d)) * d) =
                 (-d) - (2 * (-n) + (-d)) % (2 * (-d)) := by grind
    omega

/-- Norm-Euclidean division in `Z[√2]`. -/
theorem zsqrt2_euclid_div (α β : ZSqrt2) (hβ : β ≠ 0) :
    ∃ q r : ZSqrt2, α = β * q + r ∧ natNorm r < natNorm β := by
  let d := norm β
  have hd_ne : d ≠ 0 := by
    intro h0
    have : natNorm β = 0 := by unfold natNorm; change Int.natAbs d = 0; rw [h0]; rfl
    exact hβ ((natNorm_eq_zero_iff β).mp this)
  let prod := α * conj β
  let q1 := nearestDiv prod.re d
  let q2 := nearestDiv prod.im d
  let q : ZSqrt2 := ⟨q1, q2⟩
  let r : ZSqrt2 := α - β * q
  refine ⟨q, r, ?_, ?_⟩
  · rw [add_comm, sub_add_cancel]
  · have hr_conj : r * conj β = ⟨prod.re - q1 * d, prod.im - q2 * d⟩ := by
      have h1 : r * conj β = α * conj β - (β * q) * conj β := sub_mul α (β * q) (conj β)
      rw [h1]
      have h2 : (β * q) * conj β = q * ofInt d := by
        rw [mul_assoc, mul_comm q (conj β), ← mul_assoc, mul_conj, mul_comm]
      rw [h2]
      ext <;> simp only [HSub.hSub, Sub.sub, sub, HMul.hMul, Mul.mul, mul, ofInt, prod, q, d] <;> grind
    have h1 := nearestDiv_spec prod.re d hd_ne
    have h2 := nearestDiv_spec prod.im d hd_ne
    let u := 2 * (prod.re - q1 * d)
    let v := 2 * (prod.im - q2 * d)
    have h4norm : 4 * norm (r * conj β) = u * u - 2 * v * v := by
      rw [hr_conj]; simp only [norm, u, v]; grind
    have hu_sq : u * u ≤ d * d := by
      have hu_le : Int.natAbs u ≤ Int.natAbs d := h1
      have hnat := Nat.mul_le_mul hu_le hu_le
      have e1 : u * u = ((Int.natAbs u * Int.natAbs u : Nat) : Int) := (Int.natAbs_mul_self (a := u)).symm
      have e2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
      omega
    have hv_sq : v * v ≤ d * d := by
      have hv_le : Int.natAbs v ≤ Int.natAbs d := h2
      have hnat := Nat.mul_le_mul hv_le hv_le
      have e1 : v * v = ((Int.natAbs v * Int.natAbs v : Nat) : Int) := (Int.natAbs_mul_self (a := v)).symm
      have e2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
      omega
    have hu_nn : 0 ≤ u * u := by have := (Int.natAbs_mul_self (a := u)).symm; omega
    have hv_nn : 0 ≤ v * v := by have := (Int.natAbs_mul_self (a := v)).symm; omega
    have hbound : Int.natAbs (4 * norm (r * conj β)) ≤ 2 * (Int.natAbs d * Int.natAbs d) := by
      have ed2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
      have hv2 : 2 * v * v = 2 * (v * v) := by grind
      omega
    have h4eq : Int.natAbs (4 * norm (r * conj β)) = 4 * (natNorm r * Int.natAbs d) := by
      rw [Int.natAbs_mul]
      have hrc : Int.natAbs (norm (r * conj β)) = natNorm r * Int.natAbs d := by
        show natNorm (r * conj β) = natNorm r * Int.natAbs d
        rw [natNorm_mul]
        have hconj : natNorm (conj β) = Int.natAbs d := by
          unfold natNorm norm conj d
          have h1 : β.re * β.re - 2 * (-β.im) * (-β.im) = β.re * β.re - 2 * β.im * β.im := by grind
          rw [h1]; rfl
        rw [hconj]
      rw [hrc]; rfl
    have hd_pos : 0 < Int.natAbs d := Int.natAbs_pos.mpr hd_ne
    have hmul_lt : 4 * (natNorm r * Int.natAbs d) < 4 * (Int.natAbs d * Int.natAbs d) := by
      have : 0 < Int.natAbs d * Int.natAbs d := Nat.mul_pos hd_pos hd_pos
      omega
    have hlt1 : natNorm r * Int.natAbs d < Int.natAbs d * Int.natAbs d := by omega
    exact Nat.lt_of_mul_lt_mul_right hlt1

/-! ### 1.3 Bézout, Irreducible = Prime, and Coprime Cubic Splitting -/

theorem zsqrt2_bezout : ∀ (n : Nat) (a b : ZSqrt2), natNorm b = n →
    ∃ g u v : ZSqrt2, g = u * a + v * b ∧ Dvd g a ∧ Dvd g b := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hnb
    by_cases hb0 : b = 0
    · subst hb0
      refine ⟨a, 1, 0, ?_, dvd_refl a, ⟨0, (mul_zero a).symm⟩⟩
      rw [one_mul, zero_mul]; zs2_ring
    · rcases zsqrt2_euclid_div a b hb0 with ⟨q, r, heq, hlt⟩
      rw [hnb] at hlt
      rcases ih (natNorm r) hlt b r rfl with ⟨g, u, v, hguv, hgb, hgr⟩
      refine ⟨g, v, u - v * q, ?_, ?_, hgb⟩
      · have hr_eq : r = a - b * q := by rw [heq, add_comm]; zs2_ring
        rw [hguv, hr_eq, mul_sub, sub_mul]; zs2_ring
      · rw [heq]; exact dvd_add (dvd_trans hgb (dvd_mul_right b q)) hgr

theorem zsqrt2_coprime_bezout {a b : ZSqrt2} (hcop : Coprime a b) :
    ∃ u v : ZSqrt2, u * a + v * b = 1 := by
  rcases zsqrt2_bezout (natNorm b) a b rfl with ⟨g, u, v, hguv, hga, hgb⟩
  rcases hcop g hga hgb with ⟨w, hw⟩
  refine ⟨w * u, w * v, ?_⟩
  calc (w * u) * a + (w * v) * b
      = w * (u * a + v * b) := by rw [mul_add, mul_assoc, mul_assoc]
    _ = w * g := by rw [← hguv]
    _ = 1 := by rw [mul_comm, hw]

theorem zsqrt2_euclid_lemma {a b c : ZSqrt2} (hcop : Coprime a b) (h : Dvd a (b * c)) :
    Dvd a c := by
  rcases zsqrt2_coprime_bezout hcop with ⟨u, v, huv⟩
  rcases h with ⟨k, hk⟩
  refine ⟨u * c + v * k, ?_⟩
  calc c = 1 * c := (one_mul c).symm
    _ = (u * a + v * b) * c := by rw [huv]
    _ = u * a * c + v * (b * c) := by rw [add_mul]; congr 1; rw [mul_assoc]
    _ = u * a * c + v * (a * k) := by rw [hk]
    _ = a * (u * c + v * k) := by zs2_ring

theorem zsqrt2_coprime_of_irred_not_dvd {p a : ZSqrt2} (hp : Irred p) (hndvd : ¬ Dvd p a) :
    Coprime p a := by
  intro d hdp hda
  rcases hdp with ⟨c, hc⟩
  rcases hp.2 d c hc with hdu | hcu
  · exact hdu
  · exfalso
    rcases hcu with ⟨cInv, hcInv⟩
    have hpd : Dvd p d := ⟨cInv, by rw [hc, mul_assoc, hcInv, mul_one]⟩
    exact hndvd (dvd_trans hpd hda)

theorem zsqrt2_irred_dvd_mul {p a b : ZSqrt2} (hp : Irred p) (h : Dvd p (a * b)) :
    Dvd p a ∨ Dvd p b := by
  by_cases ha : Dvd p a
  · exact Or.inl ha
  · exact Or.inr (zsqrt2_euclid_lemma (zsqrt2_coprime_of_irred_not_dvd hp ha) h)

theorem zsqrt2_coprime_mul_left {a b c : ZSqrt2} (hab : Coprime a c) (hbc : Coprime b c) :
    Coprime (a * b) c := by
  intro d hdab hdc
  rcases zsqrt2_coprime_bezout hab with ⟨s1, t1, h1⟩
  rcases zsqrt2_coprime_bezout hbc with ⟨s2, t2, h2⟩
  have hprod : (s1 * s2) * (a * b) + (s1 * a * t2 + t1 * s2 * b + t1 * t2 * c) * c = 1 := by
    have : (s1 * a + t1 * c) * (s2 * b + t2 * c) = 1 := by rw [h1, h2, one_mul]
    rw [← this]; zs2_ring
  have hd1 : Dvd d 1 := by
    rw [← hprod]
    exact dvd_add (dvd_trans hdab (dvd_mul_left _ _)) (dvd_trans hdc (dvd_mul_left _ _))
  rcases hd1 with ⟨inv, hinv⟩
  exact ⟨inv, hinv.symm⟩

theorem zsqrt2_coprime_cube_left {a c : ZSqrt2} (hac : Coprime a c) : Coprime (a ^ 3) c := by
  rw [pow_three]
  exact zsqrt2_coprime_mul_left (zsqrt2_coprime_mul_left hac hac) hac

theorem zsqrt2_exists_irred_factor : ∀ (n : Nat) (z : ZSqrt2), natNorm z = n → 1 < n →
    ∃ p : ZSqrt2, Irred p ∧ Dvd p z := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hzn h1
    by_cases hirr : Irred z
    · exact ⟨z, hirr, dvd_refl z⟩
    · have hdecomp : ∃ a b : ZSqrt2, z = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
        apply Classical.byContradiction
        intro hno
        apply hirr
        refine ⟨by rw [hzn]; exact h1, fun a b hab => ?_⟩
        apply Classical.byContradiction
        intro hneither
        apply hno
        exact ⟨a, b, hab, fun ha => hneither (Or.inl ha), fun hb => hneither (Or.inr hb)⟩
      rcases hdecomp with ⟨a, b, hab, hna, hnb⟩
      have hna1 : natNorm a ≠ 1 := fun h => hna ((isUnit_iff_natNorm_eq_one a).mpr h)
      have hnb1 : natNorm b ≠ 1 := fun h => hnb ((isUnit_iff_natNorm_eq_one b).mpr h)
      have hmul : natNorm a * natNorm b = n := by rw [← natNorm_mul, ← hab, hzn]
      have hna0 : natNorm a ≠ 0 := by intro h0; rw [h0, Nat.zero_mul] at hmul; omega
      have hnb0 : natNorm b ≠ 0 := by intro h0; rw [h0, Nat.mul_zero] at hmul; omega
      have ha_gt1 : 1 < natNorm a := by omega
      have ha_lt : natNorm a < n := by
        have hb_ge2 : 2 ≤ natNorm b := by omega
        have := Nat.mul_le_mul_left (natNorm a) hb_ge2
        omega
      rcases ih (natNorm a) ha_lt a rfl ha_gt1 with ⟨p, hp, hpa⟩
      exact ⟨p, hp, dvd_trans hpa ⟨b, hab⟩⟩

theorem zsqrt2_coprime_of_dvd_left {a a' b : ZSqrt2} (hd : Dvd a' a) (hcop : Coprime a b) :
    Coprime a' b :=
  fun d hda' hdb => hcop d (dvd_trans hda' hd) hdb

/-- UFD coprime cubic splitting in `Z[√2]`. -/
theorem zsqrt2_coprime_mul_eq_cube :
    ∀ (n : Nat) (a b c : ZSqrt2), natNorm a = n → c ≠ 0 → Coprime a b → a * b = c ^ 3 →
      ∃ u α : ZSqrt2, IsUnit u ∧ a = u * α ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b c han hc0 hcop heq
    have ha0 : a ≠ 0 := by
      intro h; subst h; rw [zero_mul] at heq
      have : natNorm (c ^ 3) = 0 := by rw [← heq, natNorm_zero]
      rw [pow_three, natNorm_mul, natNorm_mul] at this
      have hc_n0 : natNorm c ≠ 0 := fun h0 => hc0 ((natNorm_eq_zero_iff c).mp h0)
      rcases Nat.mul_eq_zero.mp this with h1 | h2
      · rcases Nat.mul_eq_zero.mp h1 with h3 | h4 <;> exact hc_n0 (by assumption)
      · exact hc_n0 h2
    have han_pos : 0 < natNorm a := Nat.pos_of_ne_zero (fun h0 => ha0 ((natNorm_eq_zero_iff a).mp h0))
    by_cases ha1 : n = 1
    · refine ⟨a, 1, (isUnit_iff_natNorm_eq_one a).mpr (by omega), ?_⟩
      rw [pow_three, one_mul, one_mul, mul_one]
    · have hgt1 : 1 < n := by omega
      rcases zsqrt2_exists_irred_factor n a han hgt1 with ⟨p, hp, hpa⟩
      have hp0 : p ≠ 0 := by
        intro h; subst h; have := hp.1; rw [natNorm_zero] at this; omega
      have hpc3 : Dvd p (c ^ 3) := dvd_trans hpa ⟨b, heq.symm⟩
      have hpc : Dvd p c := by
        rw [pow_three] at hpc3
        rcases zsqrt2_irred_dvd_mul hp hpc3 with h2 | h1
        · rcases zsqrt2_irred_dvd_mul hp h2 with h1' | h1' <;> exact h1'
        · exact h1
      rcases hpc with ⟨c', hc'⟩
      have hp3_ab : Dvd (p ^ 3) (a * b) := ⟨c' ^ 3, by rw [heq, hc', mul_pow]⟩
      have hp_ndvd_b : ¬ Dvd p b := by
        intro hpb
        have hpu : IsUnit p := hcop p hpa hpb
        have h1 := (isUnit_iff_natNorm_eq_one p).mp hpu
        have := hp.1; omega
      have hp3_cop_b : Coprime (p ^ 3) b :=
        zsqrt2_coprime_cube_left (zsqrt2_coprime_of_irred_not_dvd hp hp_ndvd_b)
      have hp3_a : Dvd (p ^ 3) a := by
        rw [mul_comm] at hp3_ab
        exact zsqrt2_euclid_lemma hp3_cop_b hp3_ab
      rcases hp3_a with ⟨a', ha'⟩
      have hc'0 : c' ≠ 0 := by
        intro h0; subst h0; rw [mul_zero] at hc'; exact hc0 hc'
      have heq' : a' * b = c' ^ 3 := by
        have hp3_ne0 : p ^ 3 ≠ 0 := by
          rw [pow_three]
          intro h0
          rcases (mul_eq_zero_iff _ _).mp h0 with h2 | h1
          · rcases (mul_eq_zero_iff _ _).mp h2 with h | h <;> exact hp0 h
          · exact hp0 h1
        apply mul_left_cancel hp3_ne0
        calc p ^ 3 * (a' * b) = (p ^ 3 * a') * b := (mul_assoc _ _ _).symm
          _ = a * b := by rw [← ha']
          _ = c ^ 3 := heq
          _ = (p * c') ^ 3 := by rw [hc']
          _ = p ^ 3 * c' ^ 3 := mul_pow p c' 3
      have ha'_cop : Coprime a' b := zsqrt2_coprime_of_dvd_left ⟨p ^ 3, by rw [ha', mul_comm]⟩ hcop
      have ha'_lt : natNorm a' < n := by
        have hnm : natNorm a = natNorm (p ^ 3) * natNorm a' := by rw [ha', natNorm_mul]
        have hp3_gt1 : 1 < natNorm (p ^ 3) := by
          rw [pow_three, natNorm_mul, natNorm_mul]
          have := hp.1
          have h2 : 2 * 2 ≤ natNorm p * natNorm p := Nat.mul_le_mul (by omega) (by omega)
          have h3 : 4 * 2 ≤ (natNorm p * natNorm p) * natNorm p := Nat.mul_le_mul h2 (by omega)
          omega
        have ha'_pos : 0 < natNorm a' := by
          by_cases h0 : natNorm a' = 0
          · rw [h0, Nat.mul_zero] at hnm; omega
          · omega
        have := Nat.mul_le_mul_right (natNorm a') (by omega : 2 ≤ natNorm (p ^ 3))
        omega
      rcases ih (natNorm a') ha'_lt a' b c' rfl hc'0 ha'_cop heq' with ⟨u, α, hu, ha'_eq⟩
      refine ⟨u, p * α, hu, ?_⟩
      rw [ha', ha'_eq, mul_pow]
      rw [← mul_assoc, mul_comm (p ^ 3) u, mul_assoc]

/-! ### 1.4 Complete Unit Descent Modulo Cubes in `Z[√2]` -/

theorem eps_mul_inv : eps * epsInv = 1 := by ext <;> decide
theorem epsInv_mul : epsInv * eps = 1 := by ext <;> decide

theorem unit_step_eps_mod_cubes {ε0 c : ZSqrt2} (hε : ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) :
    ∃ ε1 c1 : ZSqrt2, (ε1 = 1 ∨ ε1 = eps ∨ ε1 = epsInv) ∧ (ε0 * c ^ 3) * eps = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * eps = (ε0 * eps) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) eps, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨eps, c, Or.inr (Or.inl rfl), by rw [one_mul]⟩
  · refine ⟨epsInv, eps * c, Or.inr (Or.inr rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1
  · exact ⟨1, c, Or.inl rfl, by rw [epsInv_mul]⟩

theorem unit_step_epsInv_mod_cubes {ε0 c : ZSqrt2} (hε : ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) :
    ∃ ε1 c1 : ZSqrt2, (ε1 = 1 ∨ ε1 = eps ∨ ε1 = epsInv) ∧ (ε0 * c ^ 3) * epsInv = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * epsInv = (ε0 * epsInv) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) epsInv, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨epsInv, c, Or.inr (Or.inr rfl), by rw [one_mul]⟩
  · exact ⟨1, c, Or.inl rfl, by rw [eps_mul_inv]⟩
  · refine ⟨eps, epsInv * c, Or.inr (Or.inl rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Helper: if `x > 0`, `y > 0`, `x^2 - 2 y^2 = ±1`, then either `(x, y) = (1, 1)` or `y < x < 2 y`. -/
private theorem pell2_pos_bounds {x y : Int} (hx : 0 < x) (hy : 0 < y)
    (hn : x * x - 2 * y * y = 1 ∨ x * x - 2 * y * y = -1) :
    (x = 1 ∧ y = 1) ∨ (y < x ∧ x < 2 * y) := by
  by_cases h1 : x = 1 ∧ y = 1
  · exact Or.inl h1
  · right
    have hgt : y < x := by
      by_cases hle : x ≤ y
      · exfalso
        have hsq : x * x ≤ y * y := Int.mul_le_mul hle hle (by omega) (by omega)
        have hyy : 1 ≤ y * y := Int.mul_le_mul (by omega : (1 : Int) ≤ y) (by omega : (1 : Int) ≤ y) (by decide) (by omega)
        have h2yy : 2 * y * y = 2 * (y * y) := by grind
        have hyy1 : y * y = 1 := by omega
        have hy1 : y = 1 := by
          have h1' : (y * y).natAbs = y.natAbs * y.natAbs := Int.natAbs_mul y y
          rw [hyy1] at h1'
          have := Nat.eq_one_of_mul_eq_one_right h1'.symm
          omega
        have hx1 : x = 1 := by omega
        exact h1 ⟨hx1, hy1⟩
      · omega
    have hlt : x < 2 * y := by
      by_cases hge : 2 * y ≤ x
      · exfalso
        have hsq : (2 * y) * (2 * y) ≤ x * x := Int.mul_le_mul hge hge (by omega) (by omega)
        have h4 : (2 * y) * (2 * y) = 4 * (y * y) := by grind
        have hyy : 1 ≤ y * y := Int.mul_le_mul (by omega : (1 : Int) ≤ y) (by omega : (1 : Int) ≤ y) (by decide) (by omega)
        have h2yy : 2 * y * y = 2 * (y * y) := by grind
        omega
      · omega
    exact ⟨hgt, hlt⟩

/-- Complete unit descent modulo cubes in `Z[√2]`:
    every unit `u` of `Z[√2]` has the form `u = ε_0 * c^3` with `ε_0 ∈ {1, 1 + √2, -1 + √2}`. -/
theorem zsqrt2_unit_mod_cubes_aux : ∀ (n : Nat) (u : ZSqrt2),
    Int.natAbs u.re + Int.natAbs u.im = n → IsUnit u →
    ∃ ε0 c : ZSqrt2, (ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) ∧ u = ε0 * c ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hsz hu
    have hn1 : u.re * u.re - 2 * u.im * u.im = 1 ∨ u.re * u.re - 2 * u.im * u.im = -1 := by
      have : Int.natAbs (norm u) = 1 := (isUnit_iff_natNorm_eq_one u).mp hu
      unfold norm at this; omega
    by_cases him0 : u.im = 0
    · have hre1 : u.re = 1 ∨ u.re = -1 := by
        rw [him0] at hn1
        have hsq : u.re * u.re = 1 := by have := int_sq_nonneg u.re; omega
        have h1 : (u.re * u.re).natAbs = u.re.natAbs * u.re.natAbs := Int.natAbs_mul u.re u.re
        rw [hsq] at h1
        have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
      rcases hre1 with hre | hre
      · exact ⟨1, 1, Or.inl rfl, by ext; exact hre; exact him0⟩
      · refine ⟨1, neg 1, Or.inl rfl, ?_⟩
        ext
        · rw [hre]; decide
        · rw [him0]; decide
    · by_cases hre0 : u.re = 0
      · exfalso
        rw [hre0] at hn1
        have hsq := int_sq_nonneg u.im
        have h2 : 2 * u.im * u.im = 2 * (u.im * u.im) := by grind
        omega
      · -- Both u.re ≠ 0 and u.im ≠ 0; handle the 4 sign quadrants cleanly
        by_cases hre_pos : 0 < u.re
        · by_cases him_pos : 0 < u.im
          · -- Quadrant (+, +): base (1, 1) = eps, else multiply by epsInv
            rcases pell2_pos_bounds hre_pos him_pos hn1 with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · exact ⟨eps, 1, Or.inr (Or.inl rfl), by ext; exact h1; exact h2⟩
            · let u' := u * epsInv
              have hu'_re : u'.re = 2 * u.im - u.re := by show u.re * (-1) + 2 * u.im * 1 = 2 * u.im - u.re; grind
              have hu'_im : u'.im = u.re - u.im := by show u.re * 1 + u.im * (-1) = u.re - u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨eps, epsInv_mul⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_eps_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (epsInv * eps) := by rw [epsInv_mul]
                _ = u' * eps := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * eps := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
          · -- Quadrant (+, -): base (1, -1) = epsInv * (-1)^3, else multiply by eps
            have him_neg : 0 < -u.im := by omega
            have hn' : u.re * u.re - 2 * (-u.im) * (-u.im) = 1 ∨ u.re * u.re - 2 * (-u.im) * (-u.im) = -1 := by
              have : 2 * (-u.im) * (-u.im) = 2 * u.im * u.im := by grind
              rw [this]; exact hn1
            rcases pell2_pos_bounds hre_pos him_neg hn' with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · refine ⟨epsInv, neg 1, Or.inr (Or.inr rfl), ?_⟩
              ext
              · rw [h1]; decide
              · have : u.im = -1 := by omega
                rw [this]; decide
            · let u' := u * eps
              have hu'_re : u'.re = u.re + 2 * u.im := by show u.re * 1 + 2 * u.im * 1 = u.re + 2 * u.im; grind
              have hu'_im : u'.im = u.re + u.im := by show u.re * 1 + u.im * 1 = u.re + u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨epsInv, eps_mul_inv⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_epsInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (eps * epsInv) := by rw [eps_mul_inv]
                _ = u' * epsInv := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * epsInv := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
        · have hre_neg : 0 < -u.re := by omega
          by_cases him_pos : 0 < u.im
          · -- Quadrant (-, +): base (-1, 1) = epsInv, else multiply by eps
            have hn' : (-u.re) * (-u.re) - 2 * u.im * u.im = 1 ∨ (-u.re) * (-u.re) - 2 * u.im * u.im = -1 := by
              have : (-u.re) * (-u.re) = u.re * u.re := by grind
              rw [this]; exact hn1
            rcases pell2_pos_bounds hre_neg him_pos hn' with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · exact ⟨epsInv, 1, Or.inr (Or.inr rfl), by ext; (show u.re = -1; omega); exact h2⟩
            · let u' := u * eps
              have hu'_re : u'.re = u.re + 2 * u.im := by show u.re * 1 + 2 * u.im * 1 = u.re + 2 * u.im; grind
              have hu'_im : u'.im = u.re + u.im := by show u.re * 1 + u.im * 1 = u.re + u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨epsInv, eps_mul_inv⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_epsInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (eps * epsInv) := by rw [eps_mul_inv]
                _ = u' * epsInv := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * epsInv := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
          · -- Quadrant (-, -): base (-1, -1) = eps * (-1)^3, else multiply by epsInv
            have him_neg : 0 < -u.im := by omega
            have hn' : (-u.re) * (-u.re) - 2 * (-u.im) * (-u.im) = 1 ∨
                       (-u.re) * (-u.re) - 2 * (-u.im) * (-u.im) = -1 := by
              have h1 : (-u.re) * (-u.re) = u.re * u.re := by grind
              have h2 : 2 * (-u.im) * (-u.im) = 2 * u.im * u.im := by grind
              rw [h1, h2]; exact hn1
            rcases pell2_pos_bounds hre_neg him_neg hn' with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · refine ⟨eps, neg 1, Or.inr (Or.inl rfl), ?_⟩
              ext
              · have : u.re = -1 := by omega
                rw [this]; decide
              · have : u.im = -1 := by omega
                rw [this]; decide
            · let u' := u * epsInv
              have hu'_re : u'.re = 2 * u.im - u.re := by show u.re * (-1) + 2 * u.im * 1 = 2 * u.im - u.re; grind
              have hu'_im : u'.im = u.re - u.im := by show u.re * 1 + u.im * (-1) = u.re - u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨eps, epsInv_mul⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_eps_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (epsInv * eps) := by rw [epsInv_mul]
                _ = u' * eps := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * eps := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep

theorem zsqrt2_unit_mod_cubes (u : ZSqrt2) (hu : IsUnit u) :
    ∃ ε0 c : ZSqrt2, (ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) ∧ u = ε0 * c ^ 3 :=
  zsqrt2_unit_mod_cubes_aux (Int.natAbs u.re + Int.natAbs u.im) u rfl hu

/-! ### 1.5 Exact Reduction of `t^2 - 2 = a^3` to `x^3 + 3 x v^2 - 2 v^3 = 1` -/

/-- If `t^2 - 2 = a^3`, then `t` must be odd (since cubes mod 4 are `0, 1, 3`, never `2`). -/
theorem mordell_t_odd {a t : Int} (h : t ^ 2 - 2 = a ^ 3) : t % 2 = 1 := by
  by_cases he : t % 2 = 0
  · exfalso
    let qt := t / 2
    have ht : t = 2 * qt := by omega
    have hlhs : (t ^ 2 - 2) % 4 = 2 := by
      have : t ^ 2 - 2 = 4 * (qt * qt - 1) + 2 := by
        rw [ht]; simp [Int.pow_succ, Int.pow_zero]; grind
      rw [this, Int.mul_add_emod_self_left]; decide
    let qa := a / 4; let ra := a % 4
    have ha : a = 4 * qa + ra := by have := Int.emod_add_mul_ediv a 4; omega
    have hra : 0 ≤ ra ∧ ra < 4 := ⟨Int.emod_nonneg a (by decide), Int.emod_lt_of_pos a (by decide)⟩
    have hrhs : (a ^ 3) % 4 = (ra * ra * ra) % 4 := by
      have : a ^ 3 = 4 * (16 * qa * qa * qa + 12 * qa * qa * ra + 3 * qa * ra * ra) + ra * ra * ra := by
        rw [ha]; simp [Int.pow_succ, Int.pow_zero]; grind
      rw [this, Int.mul_add_emod_self_left]
    rw [h] at hlhs
    rw [hrhs] at hlhs
    have hcases : ra = 0 ∨ ra = 1 ∨ ra = 2 ∨ ra = 3 := by omega
    rcases hcases with r | r | r | r <;> rw [r] at hlhs <;> omega
  · omega

/-- For odd `t`, `⟨t, 1⟩` and `⟨t, -1⟩` are coprime in `Z[√2]`. -/
theorem coprime_t_sqrt2 {t : Int} (ht : t % 2 = 1) :
    Coprime ⟨t, 1⟩ (conj ⟨t, 1⟩) := by
  let α : ZSqrt2 := ⟨t, 1⟩
  intro d hd1 hd2
  have hd_diff : Dvd d ⟨0, 2⟩ := by
    have heq : α - conj α = ⟨0, 2⟩ := by zs2_ring
    rw [← heq]
    exact dvd_sub hd1 hd2
  have hdvd8 : natNorm d ∣ 8 := by
    have h := natNorm_dvd_of_dvd hd_diff
    have hn8 : natNorm ⟨0, 2⟩ = 8 := by decide
    rwa [hn8] at h
  have hdvd_α : natNorm d ∣ natNorm α := natNorm_dvd_of_dvd hd1
  have hα_odd : natNorm α % 2 = 1 := by
    have h1 : norm α % 2 = 1 := by
      unfold norm α
      let q := t / 2
      have htq : t = 2 * q + 1 := by omega
      have : t * t - 2 * 1 * 1 = 2 * (2 * q * q + 2 * q - 1) + 1 := by rw [htq]; grind
      rw [this, Int.mul_add_emod_self_left]; decide
    unfold natNorm
    have h2 : ((norm α).natAbs : Int) = norm α ∨ ((norm α).natAbs : Int) = -norm α := by omega
    rcases h2 with heq | heq <;> omega
  have hd_eq1 : natNorm d = 1 := by
    have hle := Nat.le_of_dvd (by decide) hdvd8
    have hpos : 0 < natNorm d := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0] at hdvd8; rcases hdvd8 with ⟨k, hk⟩; simp at hk)
    have hcases : natNorm d = 1 ∨ natNorm d = 2 ∨ natNorm d = 3 ∨ natNorm d = 4 ∨
                  natNorm d = 5 ∨ natNorm d = 6 ∨ natNorm d = 7 ∨ natNorm d = 8 := by omega
    rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact h1
    · rw [h2] at hdvd_α; rcases hdvd_α with ⟨k, hk⟩; omega
    · rw [h3] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h4] at hdvd_α; rcases hdvd_α with ⟨k, hk⟩; omega
    · rw [h5] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h6] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h7] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h8] at hdvd_α; rcases hdvd_α with ⟨k, hk⟩; omega
  exact (isUnit_iff_natNorm_eq_one d).mpr hd_eq1

/-- Exact reduction of `t^2 - 2 = a^3` to the cubic Thue equation `x^3 + 3 x v^2 - 2 v^3 = 1`
    with explicit reconstruction of `t` (up to sign). -/
theorem mordell_implies_cubic_thue {a t : Int} (heq : t ^ 2 - 2 = a ^ 3) :
    ∃ x v : Int, x ^ 3 + 3 * x * v ^ 2 - 2 * v ^ 3 = 1 ∧
      (t = (x - v) ^ 3 + 6 * (x - v) ^ 2 * v + 6 * (x - v) * v ^ 2 + 4 * v ^ 3 ∨
       t = -((x - v) ^ 3 + 6 * (x - v) ^ 2 * v + 6 * (x - v) * v ^ 2 + 4 * v ^ 3)) := by
  have ht_odd : t % 2 = 1 := mordell_t_odd heq
  let α : ZSqrt2 := ⟨t, 1⟩
  have hprod : α * conj α = (ofInt a) ^ 3 := by
    rw [mul_conj, ofInt_pow]
    congr 1
    have hn : norm α = t ^ 2 - 2 := by
      unfold α norm; simp [Int.pow_succ, Int.pow_zero]
    rw [hn, heq]
  have ha_ne0 : ofInt a ≠ 0 := by
    intro h0
    have ha0 : a = 0 := congrArg ZSqrt2.re h0
    rw [ha0] at heq
    let q := t / 2
    have htq : t = 2 * q + 1 := by omega
    have hodd : (t ^ 2 - 2) % 2 = 1 := by
      have : t ^ 2 - 2 = 2 * (2 * q * q + 2 * q - 1) + 1 := by
        rw [htq]; simp [Int.pow_succ, Int.pow_zero]; grind
      rw [this, Int.mul_add_emod_self_left]; decide
    rw [heq] at hodd; simp at hodd
  have hcop : Coprime α (conj α) := coprime_t_sqrt2 ht_odd
  rcases zsqrt2_coprime_mul_eq_cube (natNorm α) α (conj α) (ofInt a) rfl ha_ne0 hcop hprod with
    ⟨u, γ, hu, hα_eq⟩
  rcases zsqrt2_unit_mod_cubes u hu with ⟨ε0, c, hε0, hu_eq⟩
  let δ : ZSqrt2 := c * γ
  have hmain : α = ε0 * δ ^ 3 := by rw [hα_eq, hu_eq, mul_assoc, ← mul_pow]
  let U : Int := δ.re
  let V : Int := δ.im
  have hcube_re : (δ ^ 3).re = U * U * U + 6 * U * V * V := by
    rw [pow_three]; dsimp only [U, V, HMul.hMul, Mul.mul, mul]; grind
  have hcube_im : (δ ^ 3).im = 3 * U * U * V + 2 * V * V * V := by
    rw [pow_three]; dsimp only [U, V, HMul.hMul, Mul.mul, mul]; grind
  rcases hε0 with rfl | rfl | rfl
  · -- Case ε0 = 1: Im part gives V * (3 U^2 + 2 V^2) = 1, impossible!
    exfalso
    rw [one_mul] at hmain
    have him : (1 : Int) = 3 * U * U * V + 2 * V * V * V := by
      have h0 : (1 : Int) = (δ ^ 3).im := congrArg ZSqrt2.im hmain
      exact h0.trans hcube_im
    have hU2 : 0 ≤ U * U := int_sq_nonneg U
    have hV2 : 0 ≤ V * V := int_sq_nonneg V
    have hfac : V * (3 * (U * U) + 2 * (V * V)) = 1 := by grind
    have hpos : 0 < V := by
      by_cases hv : V ≤ 0
      · have hle : V * (3 * (U * U) + 2 * (V * V)) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg hv (by omega)
        omega
      · omega
    have hV1 : V = 1 := by
      have h1 : (V * (3 * (U * U) + 2 * (V * V))).natAbs =
                V.natAbs * (3 * (U * U) + 2 * (V * V)).natAbs := Int.natAbs_mul _ _
      rw [hfac] at h1
      have := Nat.eq_one_of_mul_eq_one_right h1.symm
      omega
    rw [hV1] at hfac; omega
  · -- Case ε0 = 1 + √2: substitute x = U + V, v = V
    have hre : t = (δ ^ 3).re + 2 * (δ ^ 3).im := by
      have h0 : t = (eps * δ ^ 3).re := congrArg ZSqrt2.re hmain
      have h1 : (eps * δ ^ 3).re = (δ ^ 3).re + 2 * (δ ^ 3).im := by
        show 1 * (δ ^ 3).re + 2 * 1 * (δ ^ 3).im = _; grind
      exact h0.trans h1
    have him : (1 : Int) = (δ ^ 3).re + (δ ^ 3).im := by
      have h0 : (1 : Int) = (eps * δ ^ 3).im := congrArg ZSqrt2.im hmain
      have h1 : (eps * δ ^ 3).im = (δ ^ 3).re + (δ ^ 3).im := by
        show 1 * (δ ^ 3).im + 1 * (δ ^ 3).re = _; grind
      exact h0.trans h1
    rw [hcube_re, hcube_im] at hre him
    refine ⟨U + V, V, ?_, Or.inl ?_⟩
    · simp [Int.pow_succ, Int.pow_zero]; grind
    · simp [Int.pow_succ, Int.pow_zero]; grind
  · -- Case ε0 = -1 + √2: substitute x = U - V, v = -V
    have hre : t = -(δ ^ 3).re + 2 * (δ ^ 3).im := by
      have h0 : t = (epsInv * δ ^ 3).re := congrArg ZSqrt2.re hmain
      have h1 : (epsInv * δ ^ 3).re = -(δ ^ 3).re + 2 * (δ ^ 3).im := by
        show (-1) * (δ ^ 3).re + 2 * 1 * (δ ^ 3).im = _; grind
      exact h0.trans h1
    have him : (1 : Int) = (δ ^ 3).re - (δ ^ 3).im := by
      have h0 : (1 : Int) = (epsInv * δ ^ 3).im := congrArg ZSqrt2.im hmain
      have h1 : (epsInv * δ ^ 3).im = (δ ^ 3).re - (δ ^ 3).im := by
        show (-1) * (δ ^ 3).im + 1 * (δ ^ 3).re = _; grind
      exact h0.trans h1
    rw [hcube_re, hcube_im] at hre him
    refine ⟨U - V, -V, ?_, Or.inr ?_⟩
    · simp [Int.pow_succ, Int.pow_zero]; grind
    · simp [Int.pow_succ, Int.pow_zero]; grind

end ZSqrt2

/-! ============================================================================
    PART 2: Cubic Ring `Z[α]` (`α^3 = 2 - 3α`, Discriminant `-216`)
            & Pure-Integer Fundamental Unit Theorem
    ============================================================================ -/

@[ext]
structure ZAlpha where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr

namespace ZAlpha

def zero : ZAlpha := ⟨0, 0, 0⟩
def one  : ZAlpha := ⟨1, 0, 0⟩
def fundU : ZAlpha := ⟨1, -1, -1⟩
def fundUInv : ZAlpha := ⟨17, 3, 5⟩
def gamma : ZAlpha := ⟨8, -11, -5⟩
def add (x y : ZAlpha) : ZAlpha := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def sub (x y : ZAlpha) : ZAlpha := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
def scale (k : Int) (x : ZAlpha) : ZAlpha := ⟨k * x.a, k * x.b, k * x.c⟩

/-- Multiplication in `Z[α]` using `α^3 = 2 - 3α` and `α^4 = 2α - 3α^2`. -/
def mul (x y : ZAlpha) : ZAlpha :=
  ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a - 3 * (x.b * y.c + x.c * y.b) + 2 * x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - 3 * x.c * y.c⟩

def pow (x : ZAlpha) : Nat → ZAlpha
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- Norm in `Z[α]`: determinant of multiplication by `a + bα + cα^2`. -/
def norm (x : ZAlpha) : Int :=
  let a := x.a; let b := x.b; let c := x.c
  a * ((a - 3 * c) * (a - 3 * c) - (2 * c - 3 * b) * b) -
  (2 * c) * (b * (a - 3 * c) - (2 * c - 3 * b) * c) +
  (2 * b) * (b * b - (a - 3 * c) * c)

instance : Zero ZAlpha := ⟨zero⟩
instance : One ZAlpha := ⟨one⟩
instance : Add ZAlpha := ⟨add⟩
instance : Sub ZAlpha := ⟨sub⟩
instance : Mul ZAlpha := ⟨mul⟩
instance : HPow ZAlpha Nat ZAlpha := ⟨pow⟩

local macro "za_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    OfNat.ofNat, Zero.zero, One.one, mul, add, sub, zero, one, scale, fundU, fundUInv, gamma] <;> grind))

theorem mul_comm (x y : ZAlpha) : x * y = y * x := by za_ring
theorem mul_assoc (x y z : ZAlpha) : (x * y) * z = x * (y * z) := by za_ring
theorem one_mul (x : ZAlpha) : (1 : ZAlpha) * x = x := by za_ring
theorem mul_one (x : ZAlpha) : x * (1 : ZAlpha) = x := by rw [mul_comm, one_mul]
theorem add_zero (x : ZAlpha) : x + 0 = x := by za_ring
theorem zero_add (x : ZAlpha) : 0 + x = x := by za_ring
theorem add_comm (x y : ZAlpha) : x + y = y + x := by za_ring
theorem add_assoc (x y z : ZAlpha) : (x + y) + z = x + (y + z) := by za_ring
theorem mul_add (x y z : ZAlpha) : x * (y + z) = x * y + x * z := by za_ring
theorem add_mul (x y z : ZAlpha) : (x + y) * z = x * z + y * z := by za_ring
theorem scale_mul_left (k : Int) (x y : ZAlpha) : scale k x * y = scale k (x * y) := by za_ring
theorem scale_mul_right (k : Int) (x y : ZAlpha) : x * scale k y = scale k (x * y) := by za_ring
theorem scale_add (k : Int) (x y : ZAlpha) : scale k (x + y) = scale k x + scale k y := by za_ring
theorem scale_scale (j k : Int) (x : ZAlpha) : scale j (scale k x) = scale (j * k) x := by za_ring
theorem add_scale (j k : Int) (x : ZAlpha) : scale j x + scale k x = scale (j + k) x := by za_ring

theorem fundU_mul_inv : fundU * fundUInv = 1 := by ext <;> decide
theorem fundUInv_mul : fundUInv * fundU = 1 := by ext <;> decide
theorem fundU_sq : fundU ^ 2 = ⟨5, -6, -4⟩ := by ext <;> decide
theorem fundU_cube : fundU ^ 3 = ⟨25, -33, -15⟩ := by ext <;> decide
theorem fundU_cube_eq : fundU ^ 3 = 1 + scale 3 gamma := by ext <;> decide

theorem pow_zero (x : ZAlpha) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZAlpha) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZAlpha) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]

theorem pow_add (x : ZAlpha) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by rw [Nat.add_zero, pow_zero, mul_one]
  | n + 1 => by rw [Nat.add_succ, pow_succ, pow_add x m n, pow_succ, mul_assoc]

theorem mul_fundU_coords (v : ZAlpha) :
    v * fundU = ⟨v.a - 2 * v.b - 2 * v.c, -v.a + 4 * v.b + v.c, -v.a - v.b + 4 * v.c⟩ := by
  za_ring

theorem mul_fundUInv_coords (v : ZAlpha) :
    v * fundUInv = ⟨17 * v.a + 10 * v.b + 6 * v.c, 3 * v.a + 2 * v.b + v.c, 5 * v.a + 3 * v.b + 2 * v.c⟩ := by
  za_ring

theorem norm_mul_fundU (v : ZAlpha) : norm (v * fundU) = norm v := by
  rw [mul_fundU_coords]; unfold norm; grind

theorem norm_mul_fundUInv (v : ZAlpha) : norm (v * fundUInv) = norm v := by
  rw [mul_fundUInv_coords]; unfold norm; grind

/-! ### 2.1 Pure-Integer Cholesky SOS Fundamental Unit Descent (`t_0 = 31/52`, `S = 5408`, `D = 35331`) -/

def Lz (a b c : Int) : Int := 5408 * a + 3224 * b + 1922 * c
def Mz (a b c : Int) : Int := (5408 * a - 1612 * b - 17185 * c) ^ 2 + 35331 * (52 * b - 31 * c) ^ 2
def Qz (a b c : Int) : Int := Lz a b c ^ 2 + 2 * Mz a b c
def QzV (v : ZAlpha) : Int := Qz v.a v.b v.c

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem int_pow2_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  have : x ^ 2 = x * x := by simp [Int.pow_succ, Int.pow_zero]
  rw [this]; exact int_sq_nonneg x

theorem Mz_nonneg (a b c : Int) : 0 ≤ Mz a b c := by
  unfold Mz
  have h1 := int_pow2_nonneg (5408 * a - 1612 * b - 17185 * c)
  have h2 := int_pow2_nonneg (52 * b - 31 * c)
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
    `Qz(v * u) ≥ Qz(v) → Lz^2 ≤ 44 * Mz`. -/
theorem F1_sos (a b c : Int) :
    0 ≤ 10 * (44 * Mz a b c - Lz a b c ^ 2) -
        11 * (Qz (a - 2 * b - 2 * c) (-a + 4 * b + c) (-a - b + 4 * c) - Qz a b c) := by
  have hL :
      10 * (44 * Mz a b c - Lz a b c ^ 2) -
      11 * (Qz (a - 2 * b - 2 * c) (-a + 4 * b + c) (-a - b + 4 * c) - Qz a b c) =
      308171836 * a ^ 2 + 948565564 * b ^ 2 + 3158909884 * c ^ 2 +
      (-134697736) * (a * b) + (-1758029920) * (a * c) + (-547392544) * (b * c) := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  rw [hL]
  exact quad_sos_nonneg
    (K := 55069594060614455) (c1 := 2859162980) (c2 := 4136) (c3 := 23091230451580673440134076)
    (p1 := 77042959) (q1 := -16837217) (r1 := -219753740)
    (p2 := 0) (q2 := 111507356220) (r2 := -55619414723)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a b c

/-- Exact integer Cholesky SOS certificate 2:
    `Qz(v * u⁻¹) ≥ Qz(v) → Mz ≤ 260 * Lz^2`. -/
theorem F2_sos (a b c : Int) :
    0 ≤ 10 * (260 * Lz a b c ^ 2 - Mz a b c) -
        6 * (Qz (17 * a + 10 * b + 6 * c) (3 * a + 2 * b + c) (5 * a + 3 * b + 2 * c) - Qz a b c) := by
  have hL :
      10 * (260 * Lz a b c ^ 2 - Mz a b c) -
      6 * (Qz (17 * a + 10 * b + 6 * c) (3 * a + 2 * b + c) (5 * a + 3 * b + 2 * c) - Qz a b c) =
      2041125496 * a ^ 2 + 856959352 * b ^ 2 + 723984928 * c ^ 2 +
      2371743632 * (a * b) + 1172151776 * (a * c) + 777201536 * (b * c) := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  rw [hL]
  exact quad_sos_nonneg
    (K := 168500350551325004849) (c1 := 5283370599416) (c2 := 6) (c3 := 91315635933495941780789002986)
    (p1 := 255140687) (q1 := 148233977) (r1 := 73259486)
    (p2 := 0) (q2 := 68683817792408) (r2 := 19665876945835)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a b c

/-- Exact integer Cholesky SOS certificate 3 (Box lower bound):
    `5408^2 * (2*(a - 2c)^2 + 5*b^2 + 6*c^2) ≤ Qz(a, b, c)`. -/
theorem Qbox_sos (a b c : Int) :
    29246464 * (2 * (a - 2 * c) ^ 2 + 5 * b ^ 2 + 6 * c ^ 2) ≤ Qz a b c := by
  have hid :
      5587 * (Qz a b c - 29246464 * (2 * (a - 2 * c) ^ 2 + 5 * b ^ 2 + 6 * c ^ 2)) =
      163399994368 * (a - 2 * c) ^ 2 + 10816 * (5587 * b - 4836 * c) ^ 2 + 505831010532 * c ^ 2 := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  have h1 := int_pow2_nonneg (a - 2 * c)
  have h2 := int_pow2_nonneg (5587 * b - 4836 * c)
  have h3 := int_pow2_nonneg c
  omega

/-- Exact algebraic remainder bound:
    `5000000 * (5408^3 * norm ⟨a, b, c⟩ - Lz * Mz)^2 ≤ Qz^3`. -/
theorem norm_remainder_bound (a b c : Int) :
    5000000 * (158164877312 * norm ⟨a, b, c⟩ - Lz a b c * Mz a b c) ^ 2 ≤ Qz a b c ^ 3 := by
  let x := a - 2 * c
  let R := 2 * x ^ 2 + 5 * b ^ 2 + 6 * c ^ 2
  have hx2 : 0 ≤ x ^ 2 := int_pow2_nonneg x
  have hb2 : 0 ≤ b ^ 2 := int_pow2_nonneg b
  have hc2 : 0 ≤ c ^ 2 := int_pow2_nonneg c
  have hR_nonneg : 0 ≤ R := by dsimp only [R]; omega
  have hbox : 29246464 * R ≤ Qz a b c := Qbox_sos a b c
  have hQ3 : (29246464 * R) ^ 3 ≤ Qz a b c ^ 3 := by
    have hsq : (29246464 * R) * (29246464 * R) ≤ Qz a b c * Qz a b c :=
      Int.mul_le_mul hbox hbox (by omega) (Qz_nonneg a b c)
    have hcu : (29246464 * R) * (29246464 * R) * (29246464 * R) ≤ Qz a b c * Qz a b c * Qz a b c :=
      Int.mul_le_mul hsq hbox (by omega) (Int.mul_nonneg (Qz_nonneg a b c) (Qz_nonneg a b c))
    simpa [Int.pow_succ, Int.pow_zero] using hcu
  have herr_eq :
      158164877312 * norm ⟨a, b, c⟩ - Lz a b c * Mz a b c =
      158605824 * x * b * c - 52868608 * b ^ 3 + 158605824 * b * c ^ 2 - 211492104 * c ^ 3 := by
    dsimp only [x]; unfold norm Lz Mz; simp [Int.pow_succ, Int.pow_zero]; grind
  let u1 := 158605824 * x * b * c
  let u2 := -52868608 * b ^ 3
  let u3 := 158605824 * b * c ^ 2
  let u4 := -211492104 * c ^ 3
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
  have hR_x : 2 * x ^ 2 ≤ R := by dsimp only [R]; omega
  have hR_b : 5 * b ^ 2 ≤ R := by dsimp only [R]; omega
  have hR_c : 6 * c ^ 2 ≤ R := by dsimp only [R]; omega
  have hxb_c : 60 * (x ^ 2 * b ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (2 * x ^ 2) * (5 * b ^ 2) ≤ R * R := Int.mul_le_mul hR_x hR_b (by omega) hR_nonneg
    have h2 : ((2 * x ^ 2) * (5 * b ^ 2)) * (6 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((2 * x ^ 2) * (5 * b ^ 2)) * (6 * c ^ 2) = 60 * (x ^ 2 * b ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hb6 : 125 * (b ^ 2 * b ^ 2 * b ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * b ^ 2) * (5 * b ^ 2) ≤ R * R := Int.mul_le_mul hR_b hR_b (by omega) hR_nonneg
    have h2 : ((5 * b ^ 2) * (5 * b ^ 2)) * (5 * b ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_b (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * b ^ 2) * (5 * b ^ 2)) * (5 * b ^ 2) = 125 * (b ^ 2 * b ^ 2 * b ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hb2c4 : 180 * (b ^ 2 * c ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * b ^ 2) * (6 * c ^ 2) ≤ R * R := Int.mul_le_mul hR_b hR_c (by omega) hR_nonneg
    have h2 : ((5 * b ^ 2) * (6 * c ^ 2)) * (6 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * b ^ 2) * (6 * c ^ 2)) * (6 * c ^ 2) = 180 * (b ^ 2 * c ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hc6 : 216 * (c ^ 2 * c ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (6 * c ^ 2) * (6 * c ^ 2) ≤ R * R := Int.mul_le_mul hR_c hR_c (by omega) hR_nonneg
    have h2 : ((6 * c ^ 2) * (6 * c ^ 2)) * (6 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((6 * c ^ 2) * (6 * c ^ 2)) * (6 * c ^ 2) = 216 * (c ^ 2 * c ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hu1 : u1 ^ 2 = 25155807406718976 * (x ^ 2 * b ^ 2 * c ^ 2) := by
    dsimp only [u1]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu2 : u2 ^ 2 = 2795089711857664 * (b ^ 2 * b ^ 2 * b ^ 2) := by
    dsimp only [u2]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu3 : u3 ^ 2 = 25155807406718976 * (b ^ 2 * c ^ 2 * c ^ 2) := by
    dsimp only [u3]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu4 : u4 ^ 2 = 44728910054346816 * (c ^ 2 * c ^ 2 * c ^ 2) := by
    dsimp only [u4]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hcomb : 5000000 * (u1 + u2 + u3 + u4) ^ 2 ≤ (29246464 * R) ^ 3 := by
    have hpow : (29246464 * R) ^ 3 = 25016128415120012345344 * R ^ 3 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    rw [hpow]
    have h1 : 27000 * u1 ^ 2 ≤ 450 * 25155807406718976 * R ^ 3 := by rw [hu1]; omega
    have h2 : 27000 * u2 ^ 2 ≤ 216 * 2795089711857664 * R ^ 3 := by rw [hu2]; omega
    have h3 : 27000 * u3 ^ 2 ≤ 150 * 25155807406718976 * R ^ 3 := by rw [hu3]; omega
    have h4 : 27000 * u4 ^ 2 ≤ 125 * 44728910054346816 * R ^ 3 := by rw [hu4]; omega
    have hR3_nn : 0 ≤ R ^ 3 := by
      have : R ^ 3 = (R * R) * R := by simp [Int.pow_succ, Int.pow_zero]
      rw [this]; exact Int.mul_nonneg (Int.mul_nonneg hR_nonneg hR_nonneg) hR_nonneg
    omega
  rw [herr_eq]
  have hcomb' : 5000000 * (158605824 * x * b * c - 52868608 * b ^ 3 + 158605824 * b * c ^ 2 - 211492104 * c ^ 3) ^ 2 ≤
      (29246464 * R) ^ 3 := by
    have hequ : u1 + u2 + u3 + u4 =
        158605824 * x * b * c - 52868608 * b ^ 3 + 158605824 * b * c ^ 2 - 211492104 * c ^ 3 := by
      dsimp only [u1, u2, u3, u4]; grind
    rwa [hequ] at hcomb
  exact Int.le_trans hcomb' hQ3

/-- If `v` is a local minimum of `QzV` under multiplication by `u` and `u⁻¹` and `norm v = 1`,
    then `QzV v ≤ 17 * 5408^2` (forcing `|v.c| ≤ 1`, `|v.b| ≤ 1`, `|v.a - 2*v.c| ≤ 2`). -/
theorem local_min_unit_bounded {v : ZAlpha} (hn : norm v = 1)
    (h1 : QzV v ≤ QzV (v * fundU)) (h2 : QzV v ≤ QzV (v * fundUInv)) :
    QzV v ≤ 17 * 29246464 := by
  let a := v.a; let b := v.b; let c := v.c
  have h1' : Qz a b c ≤ Qz (a - 2 * b - 2 * c) (-a + 4 * b + c) (-a - b + 4 * c) := by
    unfold QzV at h1; rw [mul_fundU_coords] at h1; exact h1
  have h2' : Qz a b c ≤ Qz (17 * a + 10 * b + 6 * c) (3 * a + 2 * b + c) (5 * a + 3 * b + 2 * c) := by
    unfold QzV at h2; rw [mul_fundUInv_coords] at h2; exact h2
  have hF1 := F1_sos a b c
  have hF2 := F2_sos a b c
  have hL2_le : Lz a b c ^ 2 ≤ 44 * Mz a b c := by omega
  have hM_le : Mz a b c ≤ 260 * Lz a b c ^ 2 := by omega
  let S := Lz a b c ^ 2
  let W := Mz a b c
  have hS_nn : 0 ≤ S := int_pow2_nonneg (Lz a b c)
  have hW_nn : 0 ≤ W := Mz_nonneg a b c
  -- (S + 2W)^3 ≤ 4292 * S * W^2
  have hQ3_le : Qz a b c ^ 3 ≤ 4292 * (Lz a b c * Mz a b c) ^ 2 := by
    have hSW2 : (Lz a b c * Mz a b c) ^ 2 = S * W ^ 2 := by
      dsimp only [S, W]; simp [Int.pow_succ, Int.pow_zero]; grind
    have hQ_eq : Qz a b c ^ 3 = S ^ 3 + 6 * (S ^ 2 * W) + 12 * (S * W ^ 2) + 8 * W ^ 3 := by
      dsimp only [S, W]; unfold Qz; simp [Int.pow_succ, Int.pow_zero]; grind
    have hS3 : S ^ 3 ≤ 1936 * (S * W ^ 2) := by
      have hsq : S * S ≤ (44 * W) * (44 * W) := Int.mul_le_mul hL2_le hL2_le hS_nn (by omega)
      have hcu : S * (S * S) ≤ S * ((44 * W) * (44 * W)) := Int.mul_le_mul_of_nonneg_left hsq hS_nn
      have hL : S * (S * S) = S ^ 3 := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : S * ((44 * W) * (44 * W)) = 1936 * (S * W ^ 2) := by simp [Int.pow_succ, Int.pow_zero]; grind
      rw [hL, hR] at hcu; exact hcu
    have hS2W : S ^ 2 * W ≤ 44 * (S * W ^ 2) := by
      have h1 : S * (S * W) ≤ (44 * W) * (S * W) :=
        Int.mul_le_mul_of_nonneg_right hL2_le (Int.mul_nonneg hS_nn hW_nn)
      have hL : S * (S * W) = S ^ 2 * W := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : (44 * W) * (S * W) = 44 * (S * W ^ 2) := by simp [Int.pow_succ, Int.pow_zero]; grind
      rw [hL, hR] at h1; exact h1
    have hW3 : W ^ 3 ≤ 260 * (S * W ^ 2) := by
      have h1 : W * W ^ 2 ≤ (260 * S) * W ^ 2 :=
        Int.mul_le_mul_of_nonneg_right hM_le (int_pow2_nonneg W)
      have hL : W * W ^ 2 = W ^ 3 := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : (260 * S) * W ^ 2 = 260 * (S * W ^ 2) := by grind
      rw [hL, hR] at h1; exact h1
    rw [hSW2, hQ_eq]; omega
  have hrem := norm_remainder_bound a b c
  have hn_eq : norm ⟨a, b, c⟩ = 1 := hn
  rw [hn_eq, Int.mul_one] at hrem
  -- 10 * (LM)^2 ≤ 11 * (5408^3)^2 + 110 * (5408^3 - LM)^2
  have hLM_sq : 10 * (Lz a b c * Mz a b c) ^ 2 ≤
      11 * (158164877312 : Int) ^ 2 + 110 * (158164877312 - Lz a b c * Mz a b c) ^ 2 := by
    have hsq : 0 ≤ (11 * (158164877312 : Int) - 10 * (Lz a b c * Mz a b c)) ^ 2 := int_pow2_nonneg _
    have h2 : 11 * (158164877312 : Int) ^ 2 + 110 * (158164877312 - Lz a b c * Mz a b c) ^ 2 -
              10 * (Lz a b c * Mz a b c) ^ 2 =
              (11 * 158164877312 - 10 * (Lz a b c * Mz a b c)) ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    omega
  have hQ3_num : Qz a b c ^ 3 ≤ (17 * 29246464 : Int) ^ 3 := by omega
  by_cases hle : Qz a b c ≤ 17 * 29246464
  · exact hle
  · exfalso
    have hgt : 17 * 29246464 + 1 ≤ Qz a b c := by omega
    have hsq : (17 * 29246464 + 1 : Int) * (17 * 29246464 + 1) ≤ Qz a b c * Qz a b c :=
      Int.mul_le_mul hgt hgt (by decide) (Qz_nonneg a b c)
    have hcu : (17 * 29246464 + 1 : Int) * (17 * 29246464 + 1) * (17 * 29246464 + 1) ≤
               Qz a b c * Qz a b c * Qz a b c :=
      Int.mul_le_mul hsq hgt (by decide) (Int.mul_nonneg (Qz_nonneg a b c) (Qz_nonneg a b c))
    have hQ_pow : Qz a b c ^ 3 = Qz a b c * Qz a b c * Qz a b c := by simp [Int.pow_succ, Int.pow_zero]
    rw [hQ_pow] at hQ3_num
    omega

/-- Finite 45-point box classification: the ONLY unit `v ∈ Z[α]` with `QzV v ≤ 17 * 5408^2` is `1`. -/
theorem small_unit_classification {v : ZAlpha} (hn : norm v = 1) (hQ : QzV v ≤ 17 * 29246464) :
    v = 1 := by
  have hbox := Qbox_sos v.a v.b v.c
  have hR : 2 * (v.a - 2 * v.c) ^ 2 + 5 * v.b ^ 2 + 6 * v.c ^ 2 ≤ 17 := by
    unfold QzV at hQ; omega
  have hx2 : (v.a - 2 * v.c) ^ 2 ≤ 8 := by
    have := int_pow2_nonneg v.b; have := int_pow2_nonneg v.c; omega
  have hb2 : v.b ^ 2 ≤ 3 := by
    have := int_pow2_nonneg (v.a - 2 * v.c); have := int_pow2_nonneg v.c; omega
  have hc2 : v.c ^ 2 ≤ 2 := by
    have := int_pow2_nonneg (v.a - 2 * v.c); have := int_pow2_nonneg v.b; omega
  have hbound1 : ∀ z : Int, z ^ 2 ≤ 3 → z = -1 ∨ z = 0 ∨ z = 1 := by
    intro z hz
    by_cases hle : -1 ≤ z ∧ z ≤ 1
    · omega
    · exfalso
      have h2 : 2 ≤ z.natAbs := by omega
      have hsq : 4 ≤ z.natAbs * z.natAbs := Nat.mul_le_mul h2 h2
      have hcast : ((z.natAbs * z.natAbs : Nat) : Int) = z ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
  have hbound2 : ∀ z : Int, z ^ 2 ≤ 8 → z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by
    intro z hz
    by_cases hle : -2 ≤ z ∧ z ≤ 2
    · omega
    · exfalso
      have h3 : 3 ≤ z.natAbs := by omega
      have hsq : 9 ≤ z.natAbs * z.natAbs := Nat.mul_le_mul h3 h3
      have hcast : ((z.natAbs * z.natAbs : Nat) : Int) = z ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
  rcases hbound1 v.c (by omega) with hc | hc | hc <;>
  rcases hbound1 v.b hb2 with hb | hb | hb <;>
  rcases hbound2 (v.a - 2 * v.c) hx2 with hx | hx | hx | hx | hx
  all_goals
    have ha : v.a = 2 * v.c + (v.a - 2 * v.c) := by omega
    rw [hx, hc] at ha
    have hv_eq : v = ⟨v.a, v.b, v.c⟩ := rfl
    rw [ha, hb, hc] at hv_eq
    rw [hv_eq] at hn ⊢
    first
    | rfl
    | exact absurd hn (by decide)

/-- **Fundamental Unit Theorem in `Z[α]` (100% Pure `Int`, Zero `Real`!)**:
    every `v ∈ Z[α]` with `norm v = 1` is either `u^n` (`n : Nat`) or `(u⁻¹)^(n + 1)` (`n : Nat`). -/
theorem zalpha_unit_is_pow_aux : ∀ (M : Nat) (v : ZAlpha), (QzV v).natAbs = M → norm v = 1 →
    (∃ n : Nat, v = fundU ^ n) ∨ (∃ n : Nat, v = fundUInv ^ (n + 1)) := by
  intro M; induction M using Nat.strongRecOn with
  | ind M ih =>
    intro v hM hn
    have hQ_nn : 0 ≤ QzV v := Qz_nonneg v.a v.b v.c
    by_cases h1 : QzV (v * fundU) < QzV v
    · have hQ1_nn : 0 ≤ QzV (v * fundU) := Qz_nonneg _ _ _
      have hlt : (QzV (v * fundU)).natAbs < M := by omega
      rcases ih (QzV (v * fundU)).natAbs hlt (v * fundU) rfl (by rw [norm_mul_fundU]; exact hn) with
        ⟨n, hvn⟩ | ⟨n, hvn⟩
      · cases n with
        | zero =>
          right; refine ⟨0, ?_⟩
          rw [pow_zero] at hvn
          calc v = v * 1 := (mul_one v).symm
            _ = v * (fundU * fundUInv) := by rw [fundU_mul_inv]
            _ = (v * fundU) * fundUInv := (mul_assoc _ _ _).symm
            _ = 1 * fundUInv := by rw [hvn]
            _ = fundUInv ^ 1 := by rw [one_mul, pow_one]
        | succ n' =>
          left; refine ⟨n', ?_⟩
          calc v = v * 1 := (mul_one v).symm
            _ = v * (fundU * fundUInv) := by rw [fundU_mul_inv]
            _ = (v * fundU) * fundUInv := (mul_assoc _ _ _).symm
            _ = (fundU ^ n' * fundU) * fundUInv := by rw [hvn, pow_succ]
            _ = fundU ^ n' * (fundU * fundUInv) := mul_assoc _ _ _
            _ = fundU ^ n' := by rw [fundU_mul_inv, mul_one]
      · right; refine ⟨n + 1, ?_⟩
        calc v = v * 1 := (mul_one v).symm
          _ = v * (fundU * fundUInv) := by rw [fundU_mul_inv]
          _ = (v * fundU) * fundUInv := (mul_assoc _ _ _).symm
          _ = fundUInv ^ (n + 1) * fundUInv := by rw [hvn]
          _ = fundUInv ^ (n + 2) := rfl
    · by_cases h2 : QzV (v * fundUInv) < QzV v
      · have hQ2_nn : 0 ≤ QzV (v * fundUInv) := Qz_nonneg _ _ _
        have hlt : (QzV (v * fundUInv)).natAbs < M := by omega
        rcases ih (QzV (v * fundUInv)).natAbs hlt (v * fundUInv) rfl
          (by rw [norm_mul_fundUInv]; exact hn) with ⟨n, hvn⟩ | ⟨n, hvn⟩
        · left; refine ⟨n + 1, ?_⟩
          calc v = v * 1 := (mul_one v).symm
            _ = v * (fundUInv * fundU) := by rw [fundUInv_mul]
            _ = (v * fundUInv) * fundU := (mul_assoc _ _ _).symm
            _ = fundU ^ n * fundU := by rw [hvn]
            _ = fundU ^ (n + 1) := rfl
        · cases n with
          | zero =>
            left; refine ⟨0, ?_⟩
            calc v = v * 1 := (mul_one v).symm
              _ = v * (fundUInv * fundU) := by rw [fundUInv_mul]
              _ = (v * fundUInv) * fundU := (mul_assoc _ _ _).symm
              _ = fundUInv * fundU := by rw [hvn, pow_one]
              _ = fundU ^ 0 := fundUInv_mul
          | succ n' =>
            right; refine ⟨n', ?_⟩
            calc v = v * 1 := (mul_one v).symm
              _ = v * (fundUInv * fundU) := by rw [fundUInv_mul]
              _ = (v * fundUInv) * fundU := (mul_assoc _ _ _).symm
              _ = (fundUInv ^ (n' + 1) * fundUInv) * fundU := by rw [hvn, pow_succ]
              _ = fundUInv ^ (n' + 1) * (fundUInv * fundU) := mul_assoc _ _ _
              _ = fundUInv ^ (n' + 1) := by rw [fundUInv_mul, mul_one]
      · have hle : QzV v ≤ 17 * 29246464 :=
          local_min_unit_bounded hn (by omega) (by omega)
        have hv1 : v = 1 := small_unit_classification hn hle
        exact Or.inl ⟨0, hv1⟩

theorem zalpha_unit_is_pow (v : ZAlpha) (hn : norm v = 1) :
    (∃ n : Nat, v = fundU ^ n) ∨ (∃ n : Nat, v = fundUInv ^ (n + 1)) :=
  zalpha_unit_is_pow_aux (QzV v).natAbs v rfl hn

/-! ============================================================================
    PART 3: Negative Powers Positivity & Skolem's 3-Adic Method
    ============================================================================ -/

/-- Every negative power `(u⁻¹)^(n + 1)` has strictly positive coordinates. -/
theorem fundUInv_pow_pos : ∀ n : Nat,
    0 < (fundUInv ^ (n + 1)).a ∧ 0 < (fundUInv ^ (n + 1)).b ∧ 0 < (fundUInv ^ (n + 1)).c
  | 0 => by refine ⟨by decide, by decide, by decide⟩
  | n + 1 => by
    rcases fundUInv_pow_pos n with ⟨ha, hb, hc⟩
    rw [pow_succ, mul_fundUInv_coords]
    dsimp only
    exact ⟨by omega, by omega, by omega⟩

theorem fundUInv_pow_c_ne_zero (n : Nat) : (fundUInv ^ (n + 1)).c ≠ 0 := by
  have := (fundUInv_pow_pos n).2.2; omega

/-! ### 3.1 Skolem's 3-Adic Method on `u^n` (`(u^n).c = 0 ↔ n = 0`) -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_gt : ∀ a b : Nat, a < b → choose a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    simp only [choose, choose_gt a b (by omega), choose_gt a (b + 1) (by omega)]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by simp only [choose, choose_self n, choose_gt n (n + 1) (by omega)]

theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by simp only [choose, choose_one n]; omega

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

def sum_range (f : Nat → ZAlpha) : Nat → ZAlpha
  | 0 => 0
  | n + 1 => sum_range f n + f n

theorem mul_sum_range (x : ZAlpha) (f : Nat → ZAlpha) :
    ∀ n : Nat, x * sum_range f n = sum_range (fun j => x * f j) n
  | 0 => by simp only [sum_range]; za_ring
  | n + 1 => by simp only [sum_range, mul_add, mul_sum_range x f n]

/-- Exact binomial expansion of `u^(3k) = (1 + 3 γ)^k` in `Z[α]`. -/
def binomTerm (k j : Nat) : ZAlpha :=
  scale ((choose k j : Int) * (3 : Int) ^ j) (gamma ^ j)

theorem fundU_three_mul_pow (k : Nat) :
    fundU ^ (3 * k) = sum_range (binomTerm k) (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : fundU ^ (3 * (k + 1)) = (1 + scale 3 gamma) * fundU ^ (3 * k) := by
      rw [Nat.mul_succ, pow_add, mul_comm, fundU_cube_eq]
    rw [hstep, ih, add_mul, one_mul, mul_sum_range]
    have hshift : ∀ m : Nat,
        sum_range (binomTerm k) (m + 1) + sum_range (fun j => scale 3 gamma * binomTerm k j) m =
        sum_range (binomTerm (k + 1)) (m + 1) := by
      intro m; induction m with
      | zero => simp only [sum_range, zero_add, add_zero, binomTerm, choose]
      | succ m ihm =>
        have hstep_m :
            sum_range (binomTerm k) (m + 2) +
            sum_range (fun j => scale 3 gamma * binomTerm k j) (m + 1) =
            (sum_range (binomTerm k) (m + 1) +
             sum_range (fun j => scale 3 gamma * binomTerm k j) m) +
            (binomTerm k (m + 1) + scale 3 gamma * binomTerm k m) := by
          simp only [sum_range]; za_ring
        rw [hstep_m, ihm]
        simp only [sum_range]
        congr 1
        unfold binomTerm
        rw [scale_mul_left, scale_mul_right, scale_scale, mul_comm gamma (gamma ^ m), ← pow_succ]
        have hpow_m : (3 : Int) * ((choose k m : Int) * (3 : Int) ^ m) =
                      (choose k m : Int) * (3 : Int) ^ (m + 1) := by
          rw [Int.pow_succ]; grind
        rw [hpow_m, add_scale]
        congr 1
        have hch : (choose (k + 1) (m + 1) : Int) = (choose k m : Int) + (choose k (m + 1) : Int) := by
          simp [choose, Int.natCast_add]
        rw [hch]; grind
    have hfinal := hshift k
    have hlast : scale 3 gamma * binomTerm k k = binomTerm (k + 1) (k + 1) := by
      unfold binomTerm
      rw [scale_mul_left, scale_mul_right, scale_scale, mul_comm gamma (gamma ^ k), ← pow_succ]
      congr 1
      rw [choose_self k, choose_self (k + 1), Int.pow_succ]; grind
    have hsplit2 : sum_range (fun j => scale 3 gamma * binomTerm k j) (k + 1) =
                   sum_range (fun j => scale 3 gamma * binomTerm k j) k +
                   scale 3 gamma * binomTerm k k := rfl
    rw [hsplit2, ← add_assoc, hfinal, hlast]
    rfl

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

/-- Key 3-adic divisibility: for all `k ≥ 1`, `j ≥ 2`, if `3^e ∣ k` then `3^(e+2) ∣ choose k j * 3^j`. -/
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
      have hdiv_rhs : 3 ^ (e + (j' + 1)) ∣ (k' + 1) * choose k' j' * 3 ^ (j' + 1) := by
        rcases hk with ⟨q, hq⟩
        refine ⟨q * choose k' j', ?_⟩
        rw [hq, Nat.pow_add]; grind
      have hdiv_lhs : 3 ^ (e + (j' + 1)) ∣ (3 ^ v * m) * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) := by
        rw [← hjm, ← Nat.mul_assoc, hmul]; exact hdiv_rhs
      have hge : e + 2 ≤ e + (j' + 1) - v := by
        by_cases h2 : j' + 1 = 2
        · have hv0 : v = 0 := by
            rw [h2] at h3v_le
            cases v with
            | zero => rfl
            | succ v' => rw [Nat.pow_succ] at h3v_le; have := Nat.one_le_pow v' 3 (by decide); omega
          omega
        · have := three_pow_le_imp_add2_le v (j' + 1) (by omega) h3v_le; omega
      have hv_le_j : v ≤ j' + 1 := by omega
      have hcancel_v : 3 ^ (e + (j' + 1) - v) ∣ m * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) := by
        rcases hdiv_lhs with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hpow : 3 ^ (e + (j' + 1)) = 3 ^ v * 3 ^ (e + (j' + 1) - v) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, Nat.mul_assoc, Nat.mul_assoc] at hq
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by have := Nat.one_le_pow v 3 (by decide); omega)) hq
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
      exact Nat.dvd_trans (Nat.pow_dvd_pow 3 hge) hdiv_fin

theorem dvd_sum_range_c_tail {d : Int} {f : Nat → ZAlpha} {s : Nat}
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

theorem dvd_scale_c {d k : Int} {x : ZAlpha} (h : d ∣ k) : d ∣ (scale k x).c := by
  rcases h with ⟨q, hq⟩
  refine ⟨q * x.c, ?_⟩
  show k * x.c = d * (q * x.c); rw [hq]; grind

theorem three_pow_nat_dvd_int {d a b : Nat} (h : 3 ^ d ∣ a * 3 ^ b) :
    ((3 ^ d : Nat) : Int) ∣ ((a : Int) * (3 : Int) ^ b) := by
  have heq : ((a * 3 ^ b : Nat) : Int) = (a : Int) * (3 : Int) ^ b := by
    rw [Int.natCast_mul]
    congr 1
  rw [← heq]
  exact Int.ofNat_dvd.mpr h

/-- **Skolem's 3-Adic Theorem for `u^n`**: for all `n : Nat`, `(u^n).c = 0 ↔ n = 0`. -/
theorem fundU_pow_c_eq_zero_iff (n : Nat) : (fundU ^ n).c = 0 ↔ n = 0 := by
  constructor
  · intro hc0
    let k := n / 3
    let r := n % 3
    have hn : n = 3 * k + r := by omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with hr0 | hr1 | hr2
    · -- Case r = 0: n = 3k
      rw [hn, hr0, Nat.add_zero, fundU_three_mul_pow k] at hc0
      by_cases hk1 : 1 ≤ k
      · exfalso
        rcases exists_three_val k hk1 with ⟨e, m, hkm, hm3⟩
        have htail : ((3 ^ (e + 2) : Nat) : Int) ∣
            ((sum_range (binomTerm k) (k + 1)).c - (sum_range (binomTerm k) 2).c) := by
          apply dvd_sum_range_c_tail _ (k + 1) (by omega)
          intro j hj
          apply dvd_scale_c
          exact three_pow_nat_dvd_int (three_val_choose_ge2 ⟨m, hkm⟩ hj)
        have hhead : (sum_range (binomTerm k) 2).c = -15 * (k : Int) := by
          have hadd_c : ∀ x y : ZAlpha, (x + y).c = x.c + y.c := fun _ _ => rfl
          have hscale_c : ∀ s : Int, ∀ x : ZAlpha, (scale s x).c = s * x.c := fun _ _ => rfl
          simp only [sum_range, binomTerm, hadd_c, hscale_c, choose_one]
          have h0 : (gamma ^ 0).c = 0 := rfl
          have h1 : (gamma ^ 1).c = -5 := rfl
          have hz : (0 : ZAlpha).c = 0 := rfl
          rw [hz, h0, h1, Int.pow_one]; grind
        rw [hc0, hhead] at htail
        have hdiv : ((3 ^ (e + 2) : Nat) : Int) ∣ (15 * (k : Int)) := by
          rcases htail with ⟨q, hq⟩; exact ⟨q, by omega⟩
        have hdiv_nat : 3 ^ (e + 2) ∣ 15 * k := Int.ofNat_dvd.mp hdiv
        rw [hkm] at hdiv_nat
        have h15 : 15 * (3 ^ e * m) = 3 ^ (e + 1) * (5 * m) := by rw [Nat.pow_succ]; grind
        rw [h15] at hdiv_nat
        rcases hdiv_nat with ⟨q, hq⟩
        have hpow_split : 3 ^ (e + 2) = 3 ^ (e + 1) * 3 := Nat.pow_succ 3 (e + 1)
        rw [hpow_split, Nat.mul_assoc] at hq
        have h3m : 5 * m = 3 * q :=
          Nat.eq_of_mul_eq_mul_left
            (Nat.pos_of_ne_zero (by have := Nat.one_le_pow (e + 1) 3 (by decide); omega)) hq
        omega
      · omega
    · -- Case r = 1: n = 3k + 1 → c ≡ -1 (mod 3), impossible!
      exfalso
      rw [hn, hr1, pow_add, pow_one, mul_comm, fundU_three_mul_pow k, mul_sum_range] at hc0
      have htail : (3 : Int) ∣
          ((sum_range (fun j => fundU * binomTerm k j) (k + 1)).c -
           (sum_range (fun j => fundU * binomTerm k j) 1).c) := by
        apply dvd_sum_range_c_tail _ (k + 1) (by omega)
        intro j hj
        have hscale : fundU * binomTerm k j =
            scale ((choose k j : Int) * (3 : Int) ^ j) (fundU * gamma ^ j) := by
          unfold binomTerm; exact scale_mul_right _ _ _
        rw [hscale]
        apply dvd_scale_c
        cases j with
        | zero => omega
        | succ j' =>
          refine ⟨(choose k (j' + 1) : Int) * (3 : Int) ^ j', ?_⟩
          rw [Int.pow_succ]; grind
      have hhead : (sum_range (fun j => fundU * binomTerm k j) 1).c = -1 := by
        simp only [sum_range, binomTerm, zero_add]
        rw [scale_mul_right]
        show ((choose k 0 : Int) * (3 : Int) ^ 0) * (fundU * gamma ^ 0).c = -1
        have h1 : (fundU * gamma ^ 0).c = -1 := by decide
        rw [h1]; simp [choose]
      rw [hc0, hhead] at htail
      rcases htail with ⟨q, hq⟩; omega
    · -- Case r = 2: n = 3k + 2 → c ≡ -4 ≡ 2 (mod 3), impossible!
      exfalso
      rw [hn, hr2, pow_add, mul_comm, fundU_three_mul_pow k, mul_sum_range] at hc0
      have htail : (3 : Int) ∣
          ((sum_range (fun j => fundU ^ 2 * binomTerm k j) (k + 1)).c -
           (sum_range (fun j => fundU ^ 2 * binomTerm k j) 1).c) := by
        apply dvd_sum_range_c_tail _ (k + 1) (by omega)
        intro j hj
        have hscale : fundU ^ 2 * binomTerm k j =
            scale ((choose k j : Int) * (3 : Int) ^ j) (fundU ^ 2 * gamma ^ j) := by
          unfold binomTerm; exact scale_mul_right _ _ _
        rw [hscale]
        apply dvd_scale_c
        cases j with
        | zero => omega
        | succ j' =>
          refine ⟨(choose k (j' + 1) : Int) * (3 : Int) ^ j', ?_⟩
          rw [Int.pow_succ]; grind
      have hhead : (sum_range (fun j => fundU ^ 2 * binomTerm k j) 1).c = -4 := by
        simp only [sum_range, binomTerm, zero_add]
        rw [scale_mul_right]
        show ((choose k 0 : Int) * (3 : Int) ^ 0) * (fundU ^ 2 * gamma ^ 0).c = -4
        have h1 : (fundU ^ 2 * gamma ^ 0).c = -4 := by decide
        rw [h1]; simp [choose]
      rw [hc0, hhead] at htail
      rcases htail with ⟨q, hq⟩; omega
  · rintro rfl; decide

/-! ============================================================================
    PART 4: Complete Solution of the Cubic Thue Equation & Mordell `t^2 - 2 = a^3`
    ============================================================================ -/

/-- **Complete Solution of the Cubic Thue Equation `x^3 + 3 x v^2 - 2 v^3 = 1`**:
    the ONLY integer solution is `(x, v) = (1, 0)`. -/
theorem thue_mordell_all_solutions (x v : Int) :
    x ^ 3 + 3 * x * v ^ 2 - 2 * v ^ 3 = 1 ↔ x = 1 ∧ v = 0 := by
  constructor
  · intro heq
    let w : ZAlpha := ⟨x, -v, 0⟩
    have hn : norm w = 1 := by
      dsimp only [w]; unfold norm
      simp only [Int.pow_succ, Int.pow_zero] at heq
      grind
    rcases zalpha_unit_is_pow w hn with ⟨n, hwn⟩ | ⟨n, hwn⟩
    · have hc0 : (fundU ^ n).c = 0 := by rw [← hwn]
      have hn0 : n = 0 := (fundU_pow_c_eq_zero_iff n).mp hc0
      rw [hn0, pow_zero] at hwn
      have ha : x = 1 := congrArg ZAlpha.a hwn
      have hb : -v = 0 := congrArg ZAlpha.b hwn
      exact ⟨ha, by omega⟩
    · exfalso
      have hc0 : (fundUInv ^ (n + 1)).c = 0 := by rw [← hwn]
      exact fundUInv_pow_c_ne_zero n hc0
  · rintro ⟨rfl, rfl⟩; decide

end ZAlpha

/-- Helper: `a^3 = -1 → a = -1`. -/
private theorem int_cube_eq_neg_one {a : Int} (h : a ^ 3 = -1) : a = -1 := by
  have hpow : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
  rw [hpow] at h
  by_cases hge : 0 ≤ a
  · have h2 : 0 ≤ a * a := Int.mul_nonneg hge hge
    have h3 : 0 ≤ a * a * a := Int.mul_nonneg h2 hge
    omega
  · by_cases hle : a ≤ -2
    · have h2 : 4 ≤ a * a := by
        have := Int.mul_le_mul (by omega : (2 : Int) ≤ -a) (by omega : (2 : Int) ≤ -a) (by decide) (by omega)
        have heq : (-a) * (-a) = a * a := by grind
        omega
      have h3 : 8 ≤ (-a) * (a * a) := by
        have := Int.mul_le_mul (by omega : (2 : Int) ≤ -a) h2 (by decide) (by omega)
        omega
      have heq : (-a) * (a * a) = -(a * a * a) := by grind
      omega
    · omega

/-- **Main Theorem 1 (Entry 040)**:
    Complete unconditional solution of Mordell's equation `t^2 - 2 = a^3` in `Int`:
    `t^2 - 2 = a^3 ↔ a = -1 ∧ (t = 1 ∨ t = -1)`. -/
theorem mordell_t2_sub_2_eq_a3_iff (a t : Int) :
    t ^ 2 - 2 = a ^ 3 ↔ a = -1 ∧ (t = 1 ∨ t = -1) := by
  constructor
  · intro heq
    rcases ZSqrt2.mordell_implies_cubic_thue heq with ⟨x, v, hthue, ht_cases⟩
    have ⟨hx, hv⟩ := (ZAlpha.thue_mordell_all_solutions x v).mp hthue
    subst hx; subst hv
    have ht : t = 1 ∨ t = -1 := by
      rcases ht_cases with ht1 | ht2
      · left; simpa [Int.pow_succ, Int.pow_zero] using ht1
      · right; simpa [Int.pow_succ, Int.pow_zero] using ht2
    have ha3 : a ^ 3 = -1 := by
      rcases ht with rfl | rfl
      · have h1 : (1 : Int) ^ 2 - 2 = -1 := by decide
        omega
      · have h1 : (-1 : Int) ^ 2 - 2 = -1 := by decide
        omega
    exact ⟨int_cube_eq_neg_one ha3, ht⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> decide

/-- **Main Theorem 2 (Erdős 364, `b = 1, s = 1` Branch)**:
    There is NO positive integer `a > 0` and integer `t` with `t^2 = a^3 + 2`. -/
theorem b1_s1_no_pos_solution {a t : Int} (ha : 0 < a) : t ^ 2 ≠ a ^ 3 + 2 := by
  intro heq
  have hsub : t ^ 2 - 2 = a ^ 3 := by omega
  have ⟨ha1, _⟩ := (mordell_t2_sub_2_eq_a3_iff a t).mp hsub
  omega


end MordellB1S1Complete
/-
  B1S7Complete.lean
  ----------------
  Entry 043: Complete solution of the `(b, s) = (1, 7)` branch of the
  Erdős 364 endpoint equation:
    `t^2 - 2 = 49 * a^3`.

  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  The file reuses the norm-Euclidean UFD structure of `Z[√2]` (Entry 026),
  unit reduction modulo cubes, and coprime perfect-power splitting. It proves:
  1. `t` is odd and `t^2 - 2 = 49 a^3` has `a ≠ 0`, `t % 7 = 3 ∨ t % 7 = 4`.
  2. Exactly one of the primes `3 + √2`, `3 - √2` over `7` divides `t + √2`,
     and in fact its square divides `t + √2`:
       `t + √2 = (3 + δ√2)^2 * γ`,  δ ∈ {1, -1}.
  3. `γ = ε * η^3` for a unit coset `ε ∈ {1, 1 + √2, -1 + √2}` and `η ∈ Z[√2]`.
  4. Writing `η = x + y√2` yields one of six explicit cubic Thue equations.
     Every one of them has no integer solution by a congruence modulo 9 or 7.
  5. Consequently the `(b, s) = (1, 7)` branch has no integer solution at all.

  Main theorems:
  - `b1_s7_no_solution`, `b1_s7_no_pos_solution`
  - `ZSqrt2.P_one_sq_dvd_of_mod_three`, `P_neg_one_sq_dvd_of_mod_four`
  - `ZSqrt2.gamma_cube_of_mod_three`, `gamma_cube_of_mod_four`
-/

namespace B1S7Complete

@[ext]
structure ZSqrt2 where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace ZSqrt2

def zero : ZSqrt2 := ⟨0, 0⟩
def one : ZSqrt2 := ⟨1, 0⟩
def eps : ZSqrt2 := ⟨1, 1⟩
def epsInv : ZSqrt2 := ⟨-1, 1⟩
def ofInt (n : Int) : ZSqrt2 := ⟨n, 0⟩
def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : ZSqrt2) : ZSqrt2 := ⟨-x.re, -x.im⟩
def sub (x y : ZSqrt2) : ZSqrt2 := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : ZSqrt2) : ZSqrt2 :=
  ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : ZSqrt2) : ZSqrt2 := ⟨x.re, -x.im⟩
def norm (x : ZSqrt2) : Int := x.re * x.re - 2 * x.im * x.im
def natNorm (x : ZSqrt2) : Nat := Int.natAbs (norm x)

def pow (x : ZSqrt2) : Nat → ZSqrt2
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero ZSqrt2 := ⟨zero⟩
instance : One ZSqrt2 := ⟨one⟩
instance : Add ZSqrt2 := ⟨add⟩
instance : Neg ZSqrt2 := ⟨neg⟩
instance : Sub ZSqrt2 := ⟨sub⟩
instance : Mul ZSqrt2 := ⟨mul⟩
instance : HPow ZSqrt2 Nat ZSqrt2 := ⟨pow⟩

local macro "zs2_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    Neg.neg, OfNat.ofNat, Zero.zero, One.one, mul, add, sub, neg, zero, one, conj, ofInt,
    eps, epsInv, norm] <;> grind))

theorem mul_comm (x y : ZSqrt2) : x * y = y * x := by zs2_ring
theorem mul_assoc (x y z : ZSqrt2) : (x * y) * z = x * (y * z) := by zs2_ring
theorem one_mul (x : ZSqrt2) : (1 : ZSqrt2) * x = x := by zs2_ring
theorem mul_one (x : ZSqrt2) : x * (1 : ZSqrt2) = x := by rw [mul_comm, one_mul]
theorem zero_mul (x : ZSqrt2) : (0 : ZSqrt2) * x = 0 := by zs2_ring
theorem mul_zero (x : ZSqrt2) : x * (0 : ZSqrt2) = 0 := by rw [mul_comm, zero_mul]
theorem mul_add (x y z : ZSqrt2) : x * (y + z) = x * y + x * z := by zs2_ring
theorem add_mul (x y z : ZSqrt2) : (x + y) * z = x * z + y * z := by zs2_ring
theorem mul_sub (x y z : ZSqrt2) : x * (y - z) = x * y - x * z := by zs2_ring
theorem sub_mul (x y z : ZSqrt2) : (x - y) * z = x * z - y * z := by zs2_ring
theorem add_comm (x y : ZSqrt2) : x + y = y + x := by zs2_ring
theorem sub_add_cancel (x y : ZSqrt2) : (x - y) + y = x := by zs2_ring
theorem ofInt_mul (a b : Int) : ofInt a * ofInt b = ofInt (a * b) := by zs2_ring

theorem ofInt_pow (a : Int) : ∀ n : Nat, (ofInt a) ^ n = ofInt (a ^ n)
  | 0 => by rw [Int.pow_zero]; rfl
  | n + 1 => by
    show pow (ofInt a) n * ofInt a = ofInt (a ^ (n + 1))
    have ih : pow (ofInt a) n = ofInt (a ^ n) := ofInt_pow a n
    rw [ih, ofInt_mul, Int.pow_succ]

theorem pow_zero (x : ZSqrt2) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZSqrt2) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZSqrt2) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]
theorem pow_two (x : ZSqrt2) : x ^ 2 = x * x := by rw [pow_succ, pow_one]
theorem pow_three (x : ZSqrt2) : x ^ 3 = x * x * x := by rw [pow_succ, pow_two]

theorem mul_pow (x y : ZSqrt2) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by rw [pow_zero, pow_zero, pow_zero, one_mul]
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow x y n]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc (y ^ n) x y, mul_comm (y ^ n) x, mul_assoc]

theorem norm_mul (x y : ZSqrt2) : norm (x * y) = norm x * norm y := by
  simp only [norm, HMul.hMul, Mul.mul, mul]
  grind

theorem natNorm_mul (x y : ZSqrt2) : natNorm (x * y) = natNorm x * natNorm y := by
  simp only [natNorm, norm_mul, Int.natAbs_mul]

theorem natNorm_one : natNorm 1 = 1 := rfl
theorem natNorm_zero : natNorm 0 = 0 := rfl

theorem mul_conj (x : ZSqrt2) : x * conj x = ofInt (norm x) := by zs2_ring

/-- Irrationality of `√2`: `a^2 = 2 b^2 → a = 0 ∧ b = 0`. -/
theorem sq_eq_two_sq_zero : ∀ (n : Nat) (a b : Int), Int.natAbs a = n →
    a * a = 2 * b * b → a = 0 ∧ b = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hna h
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by
        by_cases hb : b = 0
        · exact hb
        · exfalso
          have hpos : 0 < Int.natAbs b := Int.natAbs_pos.mpr hb
          have hbb : b * b = ((Int.natAbs b * Int.natAbs b : Nat) : Int) :=
            (Int.natAbs_mul_self (a := b)).symm
          have hgt : 0 < Int.natAbs b * Int.natAbs b := Nat.mul_pos hpos hpos
          have h2bb : 2 * b * b = 2 * (b * b) := by grind
          omega
      exact ⟨rfl, hb0⟩
    · have ha_even : a % 2 = 0 := by
        have hmod : (a * a) % 2 = 0 := by
          rw [h]; have : 2 * b * b = 2 * (b * b) := by grind
          rw [this, Int.mul_emod_right]
        rw [Int.mul_emod] at hmod
        have hr : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rcases hr with h0 | h1
        · exact h0
        · rw [h1] at hmod; simp at hmod
      let a' := a / 2
      have ha_eq : a = 2 * a' := by omega
      have hb_eq : b * b = 2 * a' * a' := by rw [ha_eq] at h; grind
      have hb_even : b % 2 = 0 := by
        have hmod : (b * b) % 2 = 0 := by
          rw [hb_eq]; have : 2 * a' * a' = 2 * (a' * a') := by grind
          rw [this, Int.mul_emod_right]
        rw [Int.mul_emod] at hmod
        have hr : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases hr with h0 | h1
        · exact h0
        · rw [h1] at hmod; simp at hmod
      let b' := b / 2
      have hb_eq2 : b = 2 * b' := by omega
      have hnew : a' * a' = 2 * b' * b' := by rw [hb_eq2] at hb_eq; grind
      have hlt : Int.natAbs a' < n := by
        have hpos : 0 < Int.natAbs a := Int.natAbs_pos.mpr ha0
        omega
      have ⟨ha'0, hb'0⟩ := ih (Int.natAbs a') hlt a' b' rfl hnew
      omega

theorem natNorm_eq_zero_iff (x : ZSqrt2) : natNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : norm x = 0 := Int.natAbs_eq_zero.mp h
    unfold norm at h0
    have ⟨hre, him⟩ := sq_eq_two_sq_zero (Int.natAbs x.re) x.re x.im rfl (by omega)
    ext <;> assumption
  · rintro rfl; rfl

theorem mul_eq_zero_iff (x y : ZSqrt2) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have hn : natNorm (x * y) = 0 := by rw [h]; rfl
    rw [natNorm_mul] at hn
    rcases Nat.mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((natNorm_eq_zero_iff x).mp hx)
    · exact Or.inr ((natNorm_eq_zero_iff y).mp hy)
  · rintro (rfl | rfl)
    · exact zero_mul y
    · exact mul_zero x

theorem mul_left_cancel {a b c : ZSqrt2} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h0 : a * (b - c) = 0 := by
    rw [mul_sub, h]
    ext <;> show _ - _ = 0 <;> omega
  rcases (mul_eq_zero_iff a (b - c)).mp h0 with ha0 | hbc
  · exact absurd ha0 ha
  · have h1 := sub_add_cancel b c
    rw [hbc] at h1
    ext
    · have := congrArg ZSqrt2.re h1; show b.re = c.re; exact this.symm.trans (Int.zero_add c.re)
    · have := congrArg ZSqrt2.im h1; show b.im = c.im; exact this.symm.trans (Int.zero_add c.im)

/-! ### 1.2 Divisibility, Units, and Norm-Euclidean Division -/

def Dvd (a b : ZSqrt2) : Prop := ∃ c : ZSqrt2, b = a * c
def IsUnit (u : ZSqrt2) : Prop := ∃ v : ZSqrt2, u * v = 1
def Coprime (a b : ZSqrt2) : Prop := ∀ d : ZSqrt2, Dvd d a → Dvd d b → IsUnit d
def Irred (p : ZSqrt2) : Prop :=
  1 < natNorm p ∧ ∀ a b : ZSqrt2, p = a * b → IsUnit a ∨ IsUnit b

theorem isUnit_iff_natNorm_eq_one (u : ZSqrt2) : IsUnit u ↔ natNorm u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have h : natNorm u * natNorm v = 1 := by rw [← natNorm_mul, hv]; rfl
    exact Nat.eq_one_of_mul_eq_one_right h
  · intro h
    have hnorm : norm u = 1 ∨ norm u = -1 := by unfold natNorm at h; omega
    rcases hnorm with h1 | hm1
    · refine ⟨conj u, ?_⟩; rw [mul_conj, h1]; rfl
    · refine ⟨neg (conj u), ?_⟩
      have hmul : u * neg (conj u) = neg (u * conj u) := by zs2_ring
      rw [hmul, mul_conj, hm1]; ext <;> decide

theorem isUnit_mul {u v : ZSqrt2} (hu : IsUnit u) (hv : IsUnit v) : IsUnit (u * v) := by
  rw [isUnit_iff_natNorm_eq_one] at hu hv ⊢
  rw [natNorm_mul, hu, hv]

theorem dvd_refl (a : ZSqrt2) : Dvd a a := ⟨1, (mul_one a).symm⟩
theorem dvd_trans {a b c : ZSqrt2} (h1 : Dvd a b) (h2 : Dvd b c) : Dvd a c := by
  rcases h1 with ⟨x, rfl⟩; rcases h2 with ⟨y, rfl⟩; exact ⟨x * y, mul_assoc a x y⟩
theorem dvd_mul_right (a b : ZSqrt2) : Dvd a (a * b) := ⟨b, rfl⟩
theorem dvd_mul_left (a b : ZSqrt2) : Dvd b (a * b) := ⟨a, mul_comm a b⟩
theorem dvd_add {d a b : ZSqrt2} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a + b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x + y, (mul_add d x y).symm⟩
theorem dvd_sub {d a b : ZSqrt2} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a - b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x - y, (mul_sub d x y).symm⟩
theorem natNorm_dvd_of_dvd {a b : ZSqrt2} (h : Dvd a b) : natNorm a ∣ natNorm b := by
  rcases h with ⟨c, rfl⟩; exact ⟨natNorm c, natNorm_mul a c⟩

def nearestDiv (n d : Int) : Int :=
  if 0 < d then (2 * n + d) / (2 * d)
  else (2 * (-n) + (-d)) / (2 * (-d))

theorem nearestDiv_spec (n d : Int) (hd : d ≠ 0) :
    Int.natAbs (2 * (n - nearestDiv n d * d)) ≤ Int.natAbs d := by
  unfold nearestDiv
  by_cases hpos : 0 < d
  · simp only [hpos, ite_true]
    have hrem_nn : 0 ≤ (2 * n + d) % (2 * d) := Int.emod_nonneg _ (by omega)
    have hrem_lt : (2 * n + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ (by omega)
    have hdiv : (2 * n + d) % (2 * d) + (2 * d) * ((2 * n + d) / (2 * d)) = 2 * n + d :=
      Int.emod_add_mul_ediv (2 * n + d) (2 * d)
    have hdiff : 2 * (n - (2 * n + d) / (2 * d) * d) = (2 * n + d) % (2 * d) - d := by grind
    omega
  · simp only [hpos, ite_false]
    have hrem_nn : 0 ≤ (2 * (-n) + (-d)) % (2 * (-d)) := Int.emod_nonneg _ (by omega)
    have hrem_lt : (2 * (-n) + (-d)) % (2 * (-d)) < 2 * (-d) := Int.emod_lt_of_pos _ (by omega)
    have hdiv : (2 * (-n) + (-d)) % (2 * (-d)) + (2 * (-d)) * ((2 * (-n) + (-d)) / (2 * (-d))) =
                2 * (-n) + (-d) :=
      Int.emod_add_mul_ediv (2 * (-n) + (-d)) (2 * (-d))
    have hdiff : 2 * (n - (2 * (-n) + (-d)) / (2 * (-d)) * d) =
                 (-d) - (2 * (-n) + (-d)) % (2 * (-d)) := by grind
    omega

/-- Norm-Euclidean division in `Z[√2]`. -/
theorem zsqrt2_euclid_div (α β : ZSqrt2) (hβ : β ≠ 0) :
    ∃ q r : ZSqrt2, α = β * q + r ∧ natNorm r < natNorm β := by
  let d := norm β
  have hd_ne : d ≠ 0 := by
    intro h0
    have : natNorm β = 0 := by unfold natNorm; change Int.natAbs d = 0; rw [h0]; rfl
    exact hβ ((natNorm_eq_zero_iff β).mp this)
  let prod := α * conj β
  let q1 := nearestDiv prod.re d
  let q2 := nearestDiv prod.im d
  let q : ZSqrt2 := ⟨q1, q2⟩
  let r : ZSqrt2 := α - β * q
  refine ⟨q, r, ?_, ?_⟩
  · rw [add_comm, sub_add_cancel]
  · have hr_conj : r * conj β = ⟨prod.re - q1 * d, prod.im - q2 * d⟩ := by
      have h1 : r * conj β = α * conj β - (β * q) * conj β := sub_mul α (β * q) (conj β)
      rw [h1]
      have h2 : (β * q) * conj β = q * ofInt d := by
        rw [mul_assoc, mul_comm q (conj β), ← mul_assoc, mul_conj, mul_comm]
      rw [h2]
      ext <;> simp only [HSub.hSub, Sub.sub, sub, HMul.hMul, Mul.mul, mul, ofInt, prod, q, d] <;> grind
    have h1 := nearestDiv_spec prod.re d hd_ne
    have h2 := nearestDiv_spec prod.im d hd_ne
    let u := 2 * (prod.re - q1 * d)
    let v := 2 * (prod.im - q2 * d)
    have h4norm : 4 * norm (r * conj β) = u * u - 2 * v * v := by
      rw [hr_conj]; simp only [norm, u, v]; grind
    have hu_sq : u * u ≤ d * d := by
      have hu_le : Int.natAbs u ≤ Int.natAbs d := h1
      have hnat := Nat.mul_le_mul hu_le hu_le
      have e1 : u * u = ((Int.natAbs u * Int.natAbs u : Nat) : Int) := (Int.natAbs_mul_self (a := u)).symm
      have e2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
      omega
    have hv_sq : v * v ≤ d * d := by
      have hv_le : Int.natAbs v ≤ Int.natAbs d := h2
      have hnat := Nat.mul_le_mul hv_le hv_le
      have e1 : v * v = ((Int.natAbs v * Int.natAbs v : Nat) : Int) := (Int.natAbs_mul_self (a := v)).symm
      have e2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
      omega
    have hu_nn : 0 ≤ u * u := by have := (Int.natAbs_mul_self (a := u)).symm; omega
    have hv_nn : 0 ≤ v * v := by have := (Int.natAbs_mul_self (a := v)).symm; omega
    have hbound : Int.natAbs (4 * norm (r * conj β)) ≤ 2 * (Int.natAbs d * Int.natAbs d) := by
      have ed2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
      have hv2 : 2 * v * v = 2 * (v * v) := by grind
      omega
    have h4eq : Int.natAbs (4 * norm (r * conj β)) = 4 * (natNorm r * Int.natAbs d) := by
      rw [Int.natAbs_mul]
      have hrc : Int.natAbs (norm (r * conj β)) = natNorm r * Int.natAbs d := by
        show natNorm (r * conj β) = natNorm r * Int.natAbs d
        rw [natNorm_mul]
        have hconj : natNorm (conj β) = Int.natAbs d := by
          unfold natNorm norm conj d
          have h1 : β.re * β.re - 2 * (-β.im) * (-β.im) = β.re * β.re - 2 * β.im * β.im := by grind
          rw [h1]; rfl
        rw [hconj]
      rw [hrc]; rfl
    have hd_pos : 0 < Int.natAbs d := Int.natAbs_pos.mpr hd_ne
    have hmul_lt : 4 * (natNorm r * Int.natAbs d) < 4 * (Int.natAbs d * Int.natAbs d) := by
      have : 0 < Int.natAbs d * Int.natAbs d := Nat.mul_pos hd_pos hd_pos
      omega
    have hlt1 : natNorm r * Int.natAbs d < Int.natAbs d * Int.natAbs d := by omega
    exact Nat.lt_of_mul_lt_mul_right hlt1

/-! ### 1.3 Bézout, Irreducible = Prime, and Coprime Cubic Splitting -/

theorem zsqrt2_bezout : ∀ (n : Nat) (a b : ZSqrt2), natNorm b = n →
    ∃ g u v : ZSqrt2, g = u * a + v * b ∧ Dvd g a ∧ Dvd g b := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hnb
    by_cases hb0 : b = 0
    · subst hb0
      refine ⟨a, 1, 0, ?_, dvd_refl a, ⟨0, (mul_zero a).symm⟩⟩
      rw [one_mul, zero_mul]; zs2_ring
    · rcases zsqrt2_euclid_div a b hb0 with ⟨q, r, heq, hlt⟩
      rw [hnb] at hlt
      rcases ih (natNorm r) hlt b r rfl with ⟨g, u, v, hguv, hgb, hgr⟩
      refine ⟨g, v, u - v * q, ?_, ?_, hgb⟩
      · have hr_eq : r = a - b * q := by rw [heq, add_comm]; zs2_ring
        rw [hguv, hr_eq, mul_sub, sub_mul]; zs2_ring
      · rw [heq]; exact dvd_add (dvd_trans hgb (dvd_mul_right b q)) hgr

theorem zsqrt2_coprime_bezout {a b : ZSqrt2} (hcop : Coprime a b) :
    ∃ u v : ZSqrt2, u * a + v * b = 1 := by
  rcases zsqrt2_bezout (natNorm b) a b rfl with ⟨g, u, v, hguv, hga, hgb⟩
  rcases hcop g hga hgb with ⟨w, hw⟩
  refine ⟨w * u, w * v, ?_⟩
  calc (w * u) * a + (w * v) * b
      = w * (u * a + v * b) := by rw [mul_add, mul_assoc, mul_assoc]
    _ = w * g := by rw [← hguv]
    _ = 1 := by rw [mul_comm, hw]

theorem zsqrt2_euclid_lemma {a b c : ZSqrt2} (hcop : Coprime a b) (h : Dvd a (b * c)) :
    Dvd a c := by
  rcases zsqrt2_coprime_bezout hcop with ⟨u, v, huv⟩
  rcases h with ⟨k, hk⟩
  refine ⟨u * c + v * k, ?_⟩
  calc c = 1 * c := (one_mul c).symm
    _ = (u * a + v * b) * c := by rw [huv]
    _ = u * a * c + v * (b * c) := by rw [add_mul]; congr 1; rw [mul_assoc]
    _ = u * a * c + v * (a * k) := by rw [hk]
    _ = a * (u * c + v * k) := by zs2_ring

theorem zsqrt2_coprime_of_irred_not_dvd {p a : ZSqrt2} (hp : Irred p) (hndvd : ¬ Dvd p a) :
    Coprime p a := by
  intro d hdp hda
  rcases hdp with ⟨c, hc⟩
  rcases hp.2 d c hc with hdu | hcu
  · exact hdu
  · exfalso
    rcases hcu with ⟨cInv, hcInv⟩
    have hpd : Dvd p d := ⟨cInv, by rw [hc, mul_assoc, hcInv, mul_one]⟩
    exact hndvd (dvd_trans hpd hda)

theorem zsqrt2_irred_dvd_mul {p a b : ZSqrt2} (hp : Irred p) (h : Dvd p (a * b)) :
    Dvd p a ∨ Dvd p b := by
  by_cases ha : Dvd p a
  · exact Or.inl ha
  · exact Or.inr (zsqrt2_euclid_lemma (zsqrt2_coprime_of_irred_not_dvd hp ha) h)

theorem zsqrt2_coprime_mul_left {a b c : ZSqrt2} (hab : Coprime a c) (hbc : Coprime b c) :
    Coprime (a * b) c := by
  intro d hdab hdc
  rcases zsqrt2_coprime_bezout hab with ⟨s1, t1, h1⟩
  rcases zsqrt2_coprime_bezout hbc with ⟨s2, t2, h2⟩
  have hprod : (s1 * s2) * (a * b) + (s1 * a * t2 + t1 * s2 * b + t1 * t2 * c) * c = 1 := by
    have : (s1 * a + t1 * c) * (s2 * b + t2 * c) = 1 := by rw [h1, h2, one_mul]
    rw [← this]; zs2_ring
  have hd1 : Dvd d 1 := by
    rw [← hprod]
    exact dvd_add (dvd_trans hdab (dvd_mul_left _ _)) (dvd_trans hdc (dvd_mul_left _ _))
  rcases hd1 with ⟨inv, hinv⟩
  exact ⟨inv, hinv.symm⟩

theorem zsqrt2_coprime_cube_left {a c : ZSqrt2} (hac : Coprime a c) : Coprime (a ^ 3) c := by
  rw [pow_three]
  exact zsqrt2_coprime_mul_left (zsqrt2_coprime_mul_left hac hac) hac

theorem zsqrt2_exists_irred_factor : ∀ (n : Nat) (z : ZSqrt2), natNorm z = n → 1 < n →
    ∃ p : ZSqrt2, Irred p ∧ Dvd p z := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hzn h1
    by_cases hirr : Irred z
    · exact ⟨z, hirr, dvd_refl z⟩
    · have hdecomp : ∃ a b : ZSqrt2, z = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
        apply Classical.byContradiction
        intro hno
        apply hirr
        refine ⟨by rw [hzn]; exact h1, fun a b hab => ?_⟩
        apply Classical.byContradiction
        intro hneither
        apply hno
        exact ⟨a, b, hab, fun ha => hneither (Or.inl ha), fun hb => hneither (Or.inr hb)⟩
      rcases hdecomp with ⟨a, b, hab, hna, hnb⟩
      have hna1 : natNorm a ≠ 1 := fun h => hna ((isUnit_iff_natNorm_eq_one a).mpr h)
      have hnb1 : natNorm b ≠ 1 := fun h => hnb ((isUnit_iff_natNorm_eq_one b).mpr h)
      have hmul : natNorm a * natNorm b = n := by rw [← natNorm_mul, ← hab, hzn]
      have hna0 : natNorm a ≠ 0 := by intro h0; rw [h0, Nat.zero_mul] at hmul; omega
      have hnb0 : natNorm b ≠ 0 := by intro h0; rw [h0, Nat.mul_zero] at hmul; omega
      have ha_gt1 : 1 < natNorm a := by omega
      have ha_lt : natNorm a < n := by
        have hb_ge2 : 2 ≤ natNorm b := by omega
        have := Nat.mul_le_mul_left (natNorm a) hb_ge2
        omega
      rcases ih (natNorm a) ha_lt a rfl ha_gt1 with ⟨p, hp, hpa⟩
      exact ⟨p, hp, dvd_trans hpa ⟨b, hab⟩⟩

theorem zsqrt2_coprime_of_dvd_left {a a' b : ZSqrt2} (hd : Dvd a' a) (hcop : Coprime a b) :
    Coprime a' b :=
  fun d hda' hdb => hcop d (dvd_trans hda' hd) hdb

/-- UFD coprime cubic splitting in `Z[√2]`. -/
theorem zsqrt2_coprime_mul_eq_cube :
    ∀ (n : Nat) (a b c : ZSqrt2), natNorm a = n → c ≠ 0 → Coprime a b → a * b = c ^ 3 →
      ∃ u α : ZSqrt2, IsUnit u ∧ a = u * α ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b c han hc0 hcop heq
    have ha0 : a ≠ 0 := by
      intro h; subst h; rw [zero_mul] at heq
      have : natNorm (c ^ 3) = 0 := by rw [← heq, natNorm_zero]
      rw [pow_three, natNorm_mul, natNorm_mul] at this
      have hc_n0 : natNorm c ≠ 0 := fun h0 => hc0 ((natNorm_eq_zero_iff c).mp h0)
      rcases Nat.mul_eq_zero.mp this with h1 | h2
      · rcases Nat.mul_eq_zero.mp h1 with h3 | h4 <;> exact hc_n0 (by assumption)
      · exact hc_n0 h2
    have han_pos : 0 < natNorm a := Nat.pos_of_ne_zero (fun h0 => ha0 ((natNorm_eq_zero_iff a).mp h0))
    by_cases ha1 : n = 1
    · refine ⟨a, 1, (isUnit_iff_natNorm_eq_one a).mpr (by omega), ?_⟩
      rw [pow_three, one_mul, one_mul, mul_one]
    · have hgt1 : 1 < n := by omega
      rcases zsqrt2_exists_irred_factor n a han hgt1 with ⟨p, hp, hpa⟩
      have hp0 : p ≠ 0 := by
        intro h; subst h; have := hp.1; rw [natNorm_zero] at this; omega
      have hpc3 : Dvd p (c ^ 3) := dvd_trans hpa ⟨b, heq.symm⟩
      have hpc : Dvd p c := by
        rw [pow_three] at hpc3
        rcases zsqrt2_irred_dvd_mul hp hpc3 with h2 | h1
        · rcases zsqrt2_irred_dvd_mul hp h2 with h1' | h1' <;> exact h1'
        · exact h1
      rcases hpc with ⟨c', hc'⟩
      have hp3_ab : Dvd (p ^ 3) (a * b) := ⟨c' ^ 3, by rw [heq, hc', mul_pow]⟩
      have hp_ndvd_b : ¬ Dvd p b := by
        intro hpb
        have hpu : IsUnit p := hcop p hpa hpb
        have h1 := (isUnit_iff_natNorm_eq_one p).mp hpu
        have := hp.1; omega
      have hp3_cop_b : Coprime (p ^ 3) b :=
        zsqrt2_coprime_cube_left (zsqrt2_coprime_of_irred_not_dvd hp hp_ndvd_b)
      have hp3_a : Dvd (p ^ 3) a := by
        rw [mul_comm] at hp3_ab
        exact zsqrt2_euclid_lemma hp3_cop_b hp3_ab
      rcases hp3_a with ⟨a', ha'⟩
      have hc'0 : c' ≠ 0 := by
        intro h0; subst h0; rw [mul_zero] at hc'; exact hc0 hc'
      have heq' : a' * b = c' ^ 3 := by
        have hp3_ne0 : p ^ 3 ≠ 0 := by
          rw [pow_three]
          intro h0
          rcases (mul_eq_zero_iff _ _).mp h0 with h2 | h1
          · rcases (mul_eq_zero_iff _ _).mp h2 with h | h <;> exact hp0 h
          · exact hp0 h1
        apply mul_left_cancel hp3_ne0
        calc p ^ 3 * (a' * b) = (p ^ 3 * a') * b := (mul_assoc _ _ _).symm
          _ = a * b := by rw [← ha']
          _ = c ^ 3 := heq
          _ = (p * c') ^ 3 := by rw [hc']
          _ = p ^ 3 * c' ^ 3 := mul_pow p c' 3
      have ha'_cop : Coprime a' b := zsqrt2_coprime_of_dvd_left ⟨p ^ 3, by rw [ha', mul_comm]⟩ hcop
      have ha'_lt : natNorm a' < n := by
        have hnm : natNorm a = natNorm (p ^ 3) * natNorm a' := by rw [ha', natNorm_mul]
        have hp3_gt1 : 1 < natNorm (p ^ 3) := by
          rw [pow_three, natNorm_mul, natNorm_mul]
          have := hp.1
          have h2 : 2 * 2 ≤ natNorm p * natNorm p := Nat.mul_le_mul (by omega) (by omega)
          have h3 : 4 * 2 ≤ (natNorm p * natNorm p) * natNorm p := Nat.mul_le_mul h2 (by omega)
          omega
        have ha'_pos : 0 < natNorm a' := by
          by_cases h0 : natNorm a' = 0
          · rw [h0, Nat.mul_zero] at hnm; omega
          · omega
        have := Nat.mul_le_mul_right (natNorm a') (by omega : 2 ≤ natNorm (p ^ 3))
        omega
      rcases ih (natNorm a') ha'_lt a' b c' rfl hc'0 ha'_cop heq' with ⟨u, α, hu, ha'_eq⟩
      refine ⟨u, p * α, hu, ?_⟩
      rw [ha', ha'_eq, mul_pow]
      rw [← mul_assoc, mul_comm (p ^ 3) u, mul_assoc]

/-! ### 1.4 Complete Unit Descent Modulo Cubes in `Z[√2]` -/

theorem eps_mul_inv : eps * epsInv = 1 := by ext <;> decide
theorem epsInv_mul : epsInv * eps = 1 := by ext <;> decide

theorem unit_step_eps_mod_cubes {ε0 c : ZSqrt2} (hε : ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) :
    ∃ ε1 c1 : ZSqrt2, (ε1 = 1 ∨ ε1 = eps ∨ ε1 = epsInv) ∧ (ε0 * c ^ 3) * eps = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * eps = (ε0 * eps) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) eps, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨eps, c, Or.inr (Or.inl rfl), by rw [one_mul]⟩
  · refine ⟨epsInv, eps * c, Or.inr (Or.inr rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1
  · exact ⟨1, c, Or.inl rfl, by rw [epsInv_mul]⟩

theorem unit_step_epsInv_mod_cubes {ε0 c : ZSqrt2} (hε : ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) :
    ∃ ε1 c1 : ZSqrt2, (ε1 = 1 ∨ ε1 = eps ∨ ε1 = epsInv) ∧ (ε0 * c ^ 3) * epsInv = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * epsInv = (ε0 * epsInv) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) epsInv, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨epsInv, c, Or.inr (Or.inr rfl), by rw [one_mul]⟩
  · exact ⟨1, c, Or.inl rfl, by rw [eps_mul_inv]⟩
  · refine ⟨eps, epsInv * c, Or.inr (Or.inl rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Helper: if `x > 0`, `y > 0`, `x^2 - 2 y^2 = ±1`, then either `(x, y) = (1, 1)` or `y < x < 2 y`. -/
private theorem pell2_pos_bounds {x y : Int} (hx : 0 < x) (hy : 0 < y)
    (hn : x * x - 2 * y * y = 1 ∨ x * x - 2 * y * y = -1) :
    (x = 1 ∧ y = 1) ∨ (y < x ∧ x < 2 * y) := by
  by_cases h1 : x = 1 ∧ y = 1
  · exact Or.inl h1
  · right
    have hgt : y < x := by
      by_cases hle : x ≤ y
      · exfalso
        have hsq : x * x ≤ y * y := Int.mul_le_mul hle hle (by omega) (by omega)
        have hyy : 1 ≤ y * y := Int.mul_le_mul (by omega : (1 : Int) ≤ y) (by omega : (1 : Int) ≤ y) (by decide) (by omega)
        have h2yy : 2 * y * y = 2 * (y * y) := by grind
        have hyy1 : y * y = 1 := by omega
        have hy1 : y = 1 := by
          have h1' : (y * y).natAbs = y.natAbs * y.natAbs := Int.natAbs_mul y y
          rw [hyy1] at h1'
          have := Nat.eq_one_of_mul_eq_one_right h1'.symm
          omega
        have hx1 : x = 1 := by omega
        exact h1 ⟨hx1, hy1⟩
      · omega
    have hlt : x < 2 * y := by
      by_cases hge : 2 * y ≤ x
      · exfalso
        have hsq : (2 * y) * (2 * y) ≤ x * x := Int.mul_le_mul hge hge (by omega) (by omega)
        have h4 : (2 * y) * (2 * y) = 4 * (y * y) := by grind
        have hyy : 1 ≤ y * y := Int.mul_le_mul (by omega : (1 : Int) ≤ y) (by omega : (1 : Int) ≤ y) (by decide) (by omega)
        have h2yy : 2 * y * y = 2 * (y * y) := by grind
        omega
      · omega
    exact ⟨hgt, hlt⟩

/-- Complete unit descent modulo cubes in `Z[√2]`:
    every unit `u` of `Z[√2]` has the form `u = ε_0 * c^3` with `ε_0 ∈ {1, 1 + √2, -1 + √2}`. -/
theorem zsqrt2_unit_mod_cubes_aux : ∀ (n : Nat) (u : ZSqrt2),
    Int.natAbs u.re + Int.natAbs u.im = n → IsUnit u →
    ∃ ε0 c : ZSqrt2, (ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) ∧ u = ε0 * c ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hsz hu
    have hn1 : u.re * u.re - 2 * u.im * u.im = 1 ∨ u.re * u.re - 2 * u.im * u.im = -1 := by
      have : Int.natAbs (norm u) = 1 := (isUnit_iff_natNorm_eq_one u).mp hu
      unfold norm at this; omega
    by_cases him0 : u.im = 0
    · have hre1 : u.re = 1 ∨ u.re = -1 := by
        rw [him0] at hn1
        have hsq : u.re * u.re = 1 := by have := int_sq_nonneg u.re; omega
        have h1 : (u.re * u.re).natAbs = u.re.natAbs * u.re.natAbs := Int.natAbs_mul u.re u.re
        rw [hsq] at h1
        have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
      rcases hre1 with hre | hre
      · exact ⟨1, 1, Or.inl rfl, by ext; exact hre; exact him0⟩
      · refine ⟨1, neg 1, Or.inl rfl, ?_⟩
        ext
        · rw [hre]; decide
        · rw [him0]; decide
    · by_cases hre0 : u.re = 0
      · exfalso
        rw [hre0] at hn1
        have hsq := int_sq_nonneg u.im
        have h2 : 2 * u.im * u.im = 2 * (u.im * u.im) := by grind
        omega
      · -- Both u.re ≠ 0 and u.im ≠ 0; handle the 4 sign quadrants cleanly
        by_cases hre_pos : 0 < u.re
        · by_cases him_pos : 0 < u.im
          · -- Quadrant (+, +): base (1, 1) = eps, else multiply by epsInv
            rcases pell2_pos_bounds hre_pos him_pos hn1 with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · exact ⟨eps, 1, Or.inr (Or.inl rfl), by ext; exact h1; exact h2⟩
            · let u' := u * epsInv
              have hu'_re : u'.re = 2 * u.im - u.re := by show u.re * (-1) + 2 * u.im * 1 = 2 * u.im - u.re; grind
              have hu'_im : u'.im = u.re - u.im := by show u.re * 1 + u.im * (-1) = u.re - u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨eps, epsInv_mul⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_eps_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (epsInv * eps) := by rw [epsInv_mul]
                _ = u' * eps := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * eps := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
          · -- Quadrant (+, -): base (1, -1) = epsInv * (-1)^3, else multiply by eps
            have him_neg : 0 < -u.im := by omega
            have hn' : u.re * u.re - 2 * (-u.im) * (-u.im) = 1 ∨ u.re * u.re - 2 * (-u.im) * (-u.im) = -1 := by
              have : 2 * (-u.im) * (-u.im) = 2 * u.im * u.im := by grind
              rw [this]; exact hn1
            rcases pell2_pos_bounds hre_pos him_neg hn' with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · refine ⟨epsInv, neg 1, Or.inr (Or.inr rfl), ?_⟩
              ext
              · rw [h1]; decide
              · have : u.im = -1 := by omega
                rw [this]; decide
            · let u' := u * eps
              have hu'_re : u'.re = u.re + 2 * u.im := by show u.re * 1 + 2 * u.im * 1 = u.re + 2 * u.im; grind
              have hu'_im : u'.im = u.re + u.im := by show u.re * 1 + u.im * 1 = u.re + u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨epsInv, eps_mul_inv⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_epsInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (eps * epsInv) := by rw [eps_mul_inv]
                _ = u' * epsInv := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * epsInv := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
        · have hre_neg : 0 < -u.re := by omega
          by_cases him_pos : 0 < u.im
          · -- Quadrant (-, +): base (-1, 1) = epsInv, else multiply by eps
            have hn' : (-u.re) * (-u.re) - 2 * u.im * u.im = 1 ∨ (-u.re) * (-u.re) - 2 * u.im * u.im = -1 := by
              have : (-u.re) * (-u.re) = u.re * u.re := by grind
              rw [this]; exact hn1
            rcases pell2_pos_bounds hre_neg him_pos hn' with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · exact ⟨epsInv, 1, Or.inr (Or.inr rfl), by ext; (show u.re = -1; omega); exact h2⟩
            · let u' := u * eps
              have hu'_re : u'.re = u.re + 2 * u.im := by show u.re * 1 + 2 * u.im * 1 = u.re + 2 * u.im; grind
              have hu'_im : u'.im = u.re + u.im := by show u.re * 1 + u.im * 1 = u.re + u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨epsInv, eps_mul_inv⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_epsInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (eps * epsInv) := by rw [eps_mul_inv]
                _ = u' * epsInv := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * epsInv := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
          · -- Quadrant (-, -): base (-1, -1) = eps * (-1)^3, else multiply by epsInv
            have him_neg : 0 < -u.im := by omega
            have hn' : (-u.re) * (-u.re) - 2 * (-u.im) * (-u.im) = 1 ∨
                       (-u.re) * (-u.re) - 2 * (-u.im) * (-u.im) = -1 := by
              have h1 : (-u.re) * (-u.re) = u.re * u.re := by grind
              have h2 : 2 * (-u.im) * (-u.im) = 2 * u.im * u.im := by grind
              rw [h1, h2]; exact hn1
            rcases pell2_pos_bounds hre_neg him_neg hn' with ⟨h1, h2⟩ | ⟨hgt, hlt⟩
            · refine ⟨eps, neg 1, Or.inr (Or.inl rfl), ?_⟩
              ext
              · have : u.re = -1 := by omega
                rw [this]; decide
              · have : u.im = -1 := by omega
                rw [this]; decide
            · let u' := u * epsInv
              have hu'_re : u'.re = 2 * u.im - u.re := by show u.re * (-1) + 2 * u.im * 1 = 2 * u.im - u.re; grind
              have hu'_im : u'.im = u.re - u.im := by show u.re * 1 + u.im * (-1) = u.re - u.im; grind
              have hsz' : Int.natAbs u'.re + Int.natAbs u'.im < n := by rw [hu'_re, hu'_im]; omega
              rcases ih _ hsz' u' rfl (isUnit_mul hu ⟨eps, epsInv_mul⟩) with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_eps_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (epsInv * eps) := by rw [epsInv_mul]
                _ = u' * eps := (mul_assoc _ _ _).symm
                _ = (ε0 * c ^ 3) * eps := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep

theorem zsqrt2_unit_mod_cubes (u : ZSqrt2) (hu : IsUnit u) :
    ∃ ε0 c : ZSqrt2, (ε0 = 1 ∨ ε0 = eps ∨ ε0 = epsInv) ∧ u = ε0 * c ^ 3 :=
  zsqrt2_unit_mod_cubes_aux (Int.natAbs u.re + Int.natAbs u.im) u rfl hu

theorem zsqrt2_coprime_pow_left {a c : ZSqrt2} (hac : Coprime a c) :
    ∀ k : Nat, Coprime (a ^ k) c
  | 0 => by
    intro d hd _
    rcases hd with ⟨x, hx⟩
    exact ⟨x, hx.symm⟩
  | k + 1 => by
    rw [pow_succ]
    exact zsqrt2_coprime_mul_left (zsqrt2_coprime_pow_left hac k) hac

theorem zsqrt2_coprime_comm {a b : ZSqrt2} (h : Coprime a b) : Coprime b a :=
  fun d hdb hda => h d hda hdb

theorem zsqrt2_coprime_mul_eq_pow (k : Nat) :
    ∀ (n : Nat) (x y u z : ZSqrt2), natNorm z = n → 0 < n →
      IsUnit u → Coprime x y → x * y = u * z ^ (k + 1) →
      ∃ u1 w : ZSqrt2, IsUnit u1 ∧ x = u1 * w ^ (k + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y u z hnz hn0 hu hcop hxy
    by_cases hn1 : n = 1
    · have hzu : IsUnit z := (isUnit_iff_natNorm_eq_one z).mpr (by omega)
      have hzk : IsUnit (z ^ (k + 1)) := by
        have hall : ∀ m : Nat, IsUnit (z ^ m) := by
          intro m; induction m with
          | zero => exact ⟨1, one_mul 1⟩
          | succ m' ihm => rw [pow_succ]; exact isUnit_mul ihm hzu
        exact hall (k + 1)
      have hxyu : IsUnit (x * y) := by rw [hxy]; exact isUnit_mul hu hzk
      rcases hxyu with ⟨w, hw⟩
      have hxu : IsUnit x := ⟨y * w, by rw [← mul_assoc, hw]⟩
      refine ⟨x, 1, hxu, ?_⟩
      have h1k : ∀ m : Nat, (1 : ZSqrt2) ^ m = 1 := by
        intro m; induction m with
        | zero => rfl
        | succ m' ihm => rw [pow_succ, ihm, one_mul]
      rw [h1k (k + 1), mul_one]
    · have hgt1 : 1 < n := by omega
      rcases zsqrt2_exists_irred_factor n z hnz hgt1 with ⟨p, hp, ⟨z', hz'⟩⟩
      have hpk_ne0 : p ^ (k + 1) ≠ 0 := by
        intro h0
        have hnp : natNorm (p ^ (k + 1)) = 0 := by rw [h0]; rfl
        have hpos : ∀ m : Nat, 0 < natNorm (p ^ m) := by
          intro m; induction m with
          | zero => simp [pow_zero, natNorm_one]
          | succ m' ihm => rw [pow_succ, natNorm_mul]; exact Nat.mul_pos ihm (by have := hp.1; omega)
        have := hpos (k + 1); omega
      have hprod : natNorm p * natNorm z' = n := by rw [← natNorm_mul, ← hz', hnz]
      have hz'_pos : 0 < natNorm z' := by
        by_cases h0 : natNorm z' = 0
        · rw [h0, Nat.mul_zero] at hprod; omega
        · omega
      have hz'_lt : natNorm z' < n := by
        have : 2 * natNorm z' ≤ natNorm p * natNorm z' := Nat.mul_le_mul_right _ hp.1
        omega
      have hpk_dvd : Dvd (p ^ (k + 1)) (x * y) := by
        refine ⟨u * z' ^ (k + 1), ?_⟩
        rw [hxy, hz', mul_pow]
        rw [← mul_assoc u (p ^ (k + 1)) (z' ^ (k + 1)), mul_comm u (p ^ (k + 1)),
            mul_assoc (p ^ (k + 1)) u (z' ^ (k + 1))]
      have hp_dvd_xy : Dvd p (x * y) := dvd_trans (dvd_mul_left (p ^ k) p) hpk_dvd
      rcases zsqrt2_irred_dvd_mul hp hp_dvd_xy with hpx | hpy
      · -- p ∣ x, so ¬ p ∣ y (since Coprime x y), hence Coprime (p^(k+1)) y, hence p^(k+1) ∣ x
        have hnp_y : ¬ Dvd p y := by
          intro hpy'
          have hpu : IsUnit p := hcop p hpx hpy'
          have : natNorm p = 1 := (isUnit_iff_natNorm_eq_one p).mp hpu
          have := hp.1; omega
        have hcop_pk_y : Coprime (p ^ (k + 1)) y :=
          zsqrt2_coprime_pow_left (zsqrt2_coprime_of_irred_not_dvd hp hnp_y) (k + 1)
        have hpk_dvd_x : Dvd (p ^ (k + 1)) x := by
          rw [mul_comm] at hpk_dvd
          exact zsqrt2_euclid_lemma hcop_pk_y hpk_dvd
        rcases hpk_dvd_x with ⟨x', hx'⟩
        have hxy' : x' * y = u * z' ^ (k + 1) := by
          apply mul_left_cancel hpk_ne0
          calc p ^ (k + 1) * (x' * y) = (p ^ (k + 1) * x') * y := (mul_assoc _ _ _).symm
            _ = x * y := by rw [← hx']
            _ = u * (p * z') ^ (k + 1) := by rw [hxy, hz']
            _ = u * (p ^ (k + 1) * z' ^ (k + 1)) := by rw [mul_pow]
            _ = p ^ (k + 1) * (u * z' ^ (k + 1)) := by
                rw [← mul_assoc, mul_comm u (p ^ (k + 1)), mul_assoc]
        have hcop' : Coprime x' y :=
          zsqrt2_coprime_of_dvd_left ⟨p ^ (k + 1), by rw [hx', mul_comm]⟩ hcop
        rcases ih (natNorm z') hz'_lt x' y u z' rfl hz'_pos hu hcop' hxy' with ⟨u1, w, hu1, hw⟩
        refine ⟨u1, p * w, hu1, ?_⟩
        rw [hx', hw, mul_pow]
        rw [← mul_assoc (p ^ (k + 1)) u1 (w ^ (k + 1)), mul_comm (p ^ (k + 1)) u1,
            mul_assoc u1 (p ^ (k + 1)) (w ^ (k + 1))]
      · -- p ∣ y, so ¬ p ∣ x, hence Coprime (p^(k+1)) x, hence p^(k+1) ∣ y
        have hnp_x : ¬ Dvd p x := by
          intro hpx'
          have hpu : IsUnit p := hcop p hpx' hpy
          have : natNorm p = 1 := (isUnit_iff_natNorm_eq_one p).mp hpu
          have := hp.1; omega
        have hcop_pk_x : Coprime (p ^ (k + 1)) x :=
          zsqrt2_coprime_pow_left (zsqrt2_coprime_of_irred_not_dvd hp hnp_x) (k + 1)
        have hpk_dvd_y : Dvd (p ^ (k + 1)) y := zsqrt2_euclid_lemma hcop_pk_x hpk_dvd
        rcases hpk_dvd_y with ⟨y', hy'⟩
        have hxy' : x * y' = u * z' ^ (k + 1) := by
          apply mul_left_cancel hpk_ne0
          calc p ^ (k + 1) * (x * y') = x * (p ^ (k + 1) * y') := by
                rw [← mul_assoc, mul_comm (p ^ (k + 1)) x, mul_assoc]
            _ = x * y := by rw [← hy']
            _ = u * (p * z') ^ (k + 1) := by rw [hxy, hz']
            _ = u * (p ^ (k + 1) * z' ^ (k + 1)) := by rw [mul_pow]
            _ = p ^ (k + 1) * (u * z' ^ (k + 1)) := by
                rw [← mul_assoc, mul_comm u (p ^ (k + 1)), mul_assoc]
        have hcop' : Coprime x y' :=
          zsqrt2_coprime_comm (zsqrt2_coprime_of_dvd_left ⟨p ^ (k + 1), by rw [hy', mul_comm]⟩
            (zsqrt2_coprime_comm hcop))
        exact ih (natNorm z') hz'_lt x y' u z' rfl hz'_pos hu hcop' hxy'

/-- For odd `t`, `⟨t, 1⟩` and `⟨t, -1⟩` are coprime in `Z[√2]`. -/
theorem coprime_t_sqrt2 {t : Int} (ht : t % 2 = 1) :
    Coprime ⟨t, 1⟩ (conj ⟨t, 1⟩) := by
  let α : ZSqrt2 := ⟨t, 1⟩
  intro d hd1 hd2
  have hd_diff : Dvd d ⟨0, 2⟩ := by
    have heq : α - conj α = ⟨0, 2⟩ := by zs2_ring
    rw [← heq]
    exact dvd_sub hd1 hd2
  have hdvd8 : natNorm d ∣ 8 := by
    have h := natNorm_dvd_of_dvd hd_diff
    have hn8 : natNorm ⟨0, 2⟩ = 8 := by decide
    rwa [hn8] at h
  have hdvd_α : natNorm d ∣ natNorm α := natNorm_dvd_of_dvd hd1
  have hα_odd : natNorm α % 2 = 1 := by
    have h1 : norm α % 2 = 1 := by
      unfold norm α
      let q := t / 2
      have htq : t = 2 * q + 1 := by omega
      have : t * t - 2 * 1 * 1 = 2 * (2 * q * q + 2 * q - 1) + 1 := by rw [htq]; grind
      rw [this, Int.mul_add_emod_self_left]; decide
    unfold natNorm
    have h2 : ((norm α).natAbs : Int) = norm α ∨ ((norm α).natAbs : Int) = -norm α := by omega
    rcases h2 with heq | heq <;> omega
  have hd_eq1 : natNorm d = 1 := by
    have hle := Nat.le_of_dvd (by decide) hdvd8
    have hpos : 0 < natNorm d := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0] at hdvd8; rcases hdvd8 with ⟨k, hk⟩; simp at hk)
    have hcases : natNorm d = 1 ∨ natNorm d = 2 ∨ natNorm d = 3 ∨ natNorm d = 4 ∨
                  natNorm d = 5 ∨ natNorm d = 6 ∨ natNorm d = 7 ∨ natNorm d = 8 := by omega
    rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact h1
    · rw [h2] at hdvd_α; rcases hdvd_α with ⟨k, hk⟩; omega
    · rw [h3] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h4] at hdvd_α; rcases hdvd_α with ⟨k, hk⟩; omega
    · rw [h5] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h6] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h7] at hdvd8; exact absurd hdvd8 (by decide)
    · rw [h8] at hdvd_α; rcases hdvd_α with ⟨k, hk⟩; omega
  exact (isUnit_iff_natNorm_eq_one d).mpr hd_eq1


/-! ### 2. Prime 7 arithmetic and the two primes over 7 -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem dvd_mul_of_coprime_nat {a b c : Nat} (hcop : Nat.gcd a b = 1) (h : a ∣ b * c) : a ∣ c := by
  have h1 : a ∣ a * c := Nat.dvd_mul_right a c
  have h2 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd h1 h
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h2
  exact h2

theorem prime_dvd_mul_nat {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | heq
      · exact h1
      · exfalso; exact ha (by rw [← heq]; exact Nat.gcd_dvd_right p a)
    exact dvd_mul_of_coprime_nat hcop h

theorem prime_dvd_mul_int {p : Nat} (hp : IsPrime p) {x y : Int}
    (h : (p : Int) ∣ x * y) : (p : Int) ∣ x ∨ (p : Int) ∣ y := by
  have hnat : p ∣ (x * y).natAbs := Int.ofNat_dvd_left.mp h
  rw [Int.natAbs_mul] at hnat
  rcases prime_dvd_mul_nat hp hnat with hx | hy
  · exact Or.inl (Int.ofNat_dvd_left.mpr hx)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hy)

theorem isPrime7 : IsPrime 7 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 7 := Nat.le_of_dvd (by decide) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hd (by decide)
  · exact Or.inl rfl
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact Or.inr rfl

/-- The two prime elements `3 + δ√2` over `7`. -/
def P (δ : Int) : ZSqrt2 := ⟨3, δ⟩

@[simp] theorem norm_P_one : norm (P 1) = 7 := by decide
@[simp] theorem natNorm_P_one : natNorm (P 1) = 7 := by decide
@[simp] theorem norm_P_neg_one : norm (P (-1)) = 7 := by decide
@[simp] theorem natNorm_P_neg_one : natNorm (P (-1)) = 7 := by decide

theorem P_one_mul_P_neg_one : P 1 * P (-1) = ofInt 7 := by decide
theorem P_neg_one_mul_P_one : P (-1) * P 1 = ofInt 7 := by decide

theorem P_sub_P_neg_one : P 1 - P (-1) = (⟨0, 2⟩ : ZSqrt2) := by decide

/-- The two prime elements over `7` are coprime. -/
theorem coprime_P_one_P_neg_one : Coprime (P 1) (P (-1)) := by
  intro d hd1 hd2
  have hdiff : Dvd d (⟨0, 2⟩ : ZSqrt2) := by
    rw [← P_sub_P_neg_one]
    exact dvd_sub hd1 hd2
  have h8 : natNorm d ∣ 8 := by
    have := natNorm_dvd_of_dvd hdiff
    have hnd : natNorm (⟨0, 2⟩ : ZSqrt2) = 8 := by decide
    rwa [hnd] at this
  have h7 : natNorm d ∣ 7 := by
    have := natNorm_dvd_of_dvd hd1
    rwa [natNorm_P_one] at this
  have hg : natNorm d ∣ Nat.gcd 7 8 := Nat.dvd_gcd h7 h8
  have hg1 : Nat.gcd 7 8 = 1 := by decide
  rw [hg1] at hg
  exact (isUnit_iff_natNorm_eq_one d).mpr (Nat.dvd_one.mp hg)

/-- `7` is prime in `Int`. -/
theorem seven_dvd_mul_int {x y : Int} (h : (7 : Int) ∣ x * y) : (7 : Int) ∣ x ∨ (7 : Int) ∣ y :=
  prime_dvd_mul_int isPrime7 h

/-- If `7` divides the norm of `q ∈ Z[√2]`, then one of the two primes over `7`
    divides `q`. This is an explicit mod-7 computation. -/
theorem P_dvd_or_P_neg_dvd_of_norm_dvd_seven (q : ZSqrt2)
    (h7 : (7 : Int) ∣ norm q) : Dvd (P 1) q ∨ Dvd (P (-1)) q := by
  rcases q with ⟨u, v⟩
  unfold norm at h7
  have hprod : (7 : Int) ∣ (u - 3 * v) * (u + 3 * v) := by
    have he : (u - 3 * v) * (u + 3 * v) = (u * u - 2 * v * v) - 7 * (v * v) := by grind
    rw [he]
    exact Int.dvd_sub h7 (Int.dvd_mul_right 7 (v * v))
  rcases seven_dvd_mul_int hprod with h | h
  · rcases h with ⟨k, hk⟩
    refine Or.inl ⟨⟨v + 3 * k, -k⟩, ?_⟩
    unfold P
    zs2_ring
  · rcases h with ⟨k, hk⟩
    refine Or.inr ⟨⟨3 * k - v, k⟩, ?_⟩
    unfold P
    zs2_ring

/-- No integer `t` makes `7` divide `t + √2` (coefficient `1` obstructs it). -/
theorem not_seven_dvd_t_sqrt2 (t : Int) : ¬ Dvd (ofInt 7) (⟨t, 1⟩ : ZSqrt2) := by
  intro h
  rcases h with ⟨w, hw⟩
  have h := congrArg im hw
  have him2 : (1 : Int) = (mul (ofInt 7) w).im := h
  simp only [ofInt, mul] at him2
  have him3 : (1 : Int) = 7 * w.im + 0 * w.re := him2
  rw [Int.zero_mul, Int.add_zero] at him3
  omega

/-- If both primes over `7` divide `x`, then `7` itself divides `x`. -/
theorem dvd_ofInt_seven_of_dvd_P_both {x : ZSqrt2}
    (h1 : Dvd (P 1) x) (h2 : Dvd (P (-1)) x) : Dvd (ofInt 7) x := by
  rcases h2 with ⟨w, hw⟩
  have h1w : Dvd (P 1) w := by
    have h1' : Dvd (P 1) (P (-1) * w) := by
      rw [← hw]
      exact h1
    exact zsqrt2_euclid_lemma coprime_P_one_P_neg_one h1'
  rcases h1w with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  rw [hw, hv]
  rw [← mul_assoc, P_neg_one_mul_P_one]


/-! ### 3. Parity, nonzero `a`, and `t` modulo `7` -/

theorem pow_emod_int (x : Int) (n : Nat) (m : Int) : x ^ n % m = (x % m) ^ n % m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, Int.mul_emod, ih, Int.emod_emod, ← Int.mul_emod]

theorem sq_ne_two (t : Int) : t ^ 2 ≠ 2 := by
  intro h
  have h4 : t ^ 2 % 4 = 2 := by rw [h]; decide
  rw [pow_emod_int t 2 4] at h4
  have ht : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases ht with h0 | h1 | h2 | h3
  · rw [h0] at h4; exact absurd h4 (by decide)
  · rw [h1] at h4; exact absurd h4 (by decide)
  · rw [h2] at h4; exact absurd h4 (by decide)
  · rw [h3] at h4; exact absurd h4 (by decide)

/-- Any solution of `t^2 - 2 = 49 a^3` has `t` odd. -/
theorem b1s7_t_odd {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3) : t % 2 = 1 := by
  rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with ht | ht
  · exfalso
    let q := t / 2
    have htq : t = 2 * q := by
      have := Int.emod_add_mul_ediv t 2
      rw [ht] at this
      omega
    have hL : (t ^ 2 - 2) % 4 = 2 := by
      have h : t ^ 2 - 2 = 4 * (q * q - 1) + 2 := by
        rw [htq]; simp [Int.pow_succ, Int.pow_zero]; grind
      rw [h, Int.mul_add_emod_self_left]
      decide
    have hR : (49 * a ^ 3) % 4 = 2 := by rw [← heq]; exact hL
    have hRred : (49 * a ^ 3) % 4 = (a % 4) ^ 3 % 4 := by
      rw [Int.mul_emod, pow_emod_int a 3 4, show (49 : Int) % 4 = 1 by decide,
        Int.one_mul, Int.emod_emod]
    rw [hRred] at hR
    have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases ha with h0 | h1 | h2 | h3
    · rw [h0] at hR; exact absurd hR (by decide)
    · rw [h1] at hR; exact absurd hR (by decide)
    · rw [h2] at hR; exact absurd hR (by decide)
    · rw [h3] at hR; exact absurd hR (by decide)
  · exact ht

/-- Any solution of `t^2 - 2 = 49 a^3` has `a ≠ 0`. -/
theorem b1s7_a_ne_zero {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3) : a ≠ 0 := by
  intro ha
  have ht2 : t ^ 2 = 2 := by
    rw [ha] at heq
    simp at heq
    omega
  exact sq_ne_two t ht2

/-- Any solution of `t^2 - 2 = 49 a^3` has `t ≡ 3` or `4` modulo `7`. -/
theorem b1s7_t_mod7 {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3) :
    t % 7 = 3 ∨ t % 7 = 4 := by
  have h7 : (7 : Int) ∣ t ^ 2 - 2 := by
    rw [heq]
    refine ⟨7 * a ^ 3, ?_⟩
    grind
  have h0 : (t ^ 2 - 2) % 7 = 0 := Int.emod_eq_zero_of_dvd h7
  have hred : (t ^ 2 - 2) % 7 = ((t % 7) ^ 2 - 2) % 7 := by
    rw [Int.sub_emod, Int.sub_emod, pow_emod_int t 2 7, Int.emod_emod, Int.emod_emod, ← Int.sub_emod]
  rw [hred] at h0
  have ht : t % 7 = 0 ∨ t % 7 = 1 ∨ t % 7 = 2 ∨ t % 7 = 3 ∨ t % 7 = 4 ∨
      t % 7 = 5 ∨ t % 7 = 6 := by omega
  rcases ht with h | h | h | h | h | h | h
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · left; exact h
  · right; exact h
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)
  · exfalso; rw [h] at h0; exact absurd h0 (by decide)

/-! ### 4. Which prime over `7` divides `t ± √2` -/

theorem P_one_dvd_add_of_mod_three {t : Int} (ht : t % 7 = 3) :
    Dvd (P 1) (⟨t, 1⟩ : ZSqrt2) := by
  let k := t / 7
  have htk : t = 7 * k + 3 := by
    have := Int.emod_add_mul_ediv t 7
    rw [ht] at this
    omega
  refine ⟨⟨3 * k + 1, -k⟩, ?_⟩
  unfold P
  zs2_ring

theorem P_neg_one_dvd_sub_of_mod_three {t : Int} (ht : t % 7 = 3) :
    Dvd (P (-1)) (⟨t, -1⟩ : ZSqrt2) := by
  let k := t / 7
  have htk : t = 7 * k + 3 := by
    have := Int.emod_add_mul_ediv t 7
    rw [ht] at this
    omega
  refine ⟨⟨3 * k + 1, k⟩, ?_⟩
  unfold P
  zs2_ring

theorem P_neg_one_dvd_add_of_mod_four {t : Int} (ht : t % 7 = 4) :
    Dvd (P (-1)) (⟨t, 1⟩ : ZSqrt2) := by
  let k := t / 7
  have htk : t = 7 * k + 4 := by
    have := Int.emod_add_mul_ediv t 7
    rw [ht] at this
    omega
  refine ⟨⟨3 * k + 2, k + 1⟩, ?_⟩
  unfold P
  zs2_ring

theorem P_one_dvd_sub_of_mod_four {t : Int} (ht : t % 7 = 4) :
    Dvd (P 1) (⟨t, -1⟩ : ZSqrt2) := by
  let k := t / 7
  have htk : t = 7 * k + 4 := by
    have := Int.emod_add_mul_ediv t 7
    rw [ht] at this
    omega
  refine ⟨⟨3 * k + 2, -(k + 1)⟩, ?_⟩
  unfold P
  zs2_ring

/-! ### 5. The square of the prime over `7` divides `t + √2` -/

/-- For `t ≡ 3 (mod 7)`, `(3 + √2)^2` divides `t + √2`. -/
theorem P_one_sq_dvd_of_mod_three {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3)
    (ht7 : t % 7 = 3) :
    ∃ γ : ZSqrt2, (⟨t, 1⟩ : ZSqrt2) = (P 1) ^ 2 * γ := by
  obtain ⟨q, hq⟩ := P_one_dvd_add_of_mod_three ht7
  have hnorm : norm q = 7 * a ^ 3 := by
    have hn := congrArg norm hq
    have hL : norm (⟨t, 1⟩ : ZSqrt2) = t ^ 2 - 2 := by
      simp [norm, Int.pow_succ, Int.pow_zero]
    have hR : norm (P 1 * q) = 7 * norm q := by rw [norm_mul, norm_P_one]
    rw [hL, heq, hR] at hn
    omega
  have h7dvd : (7 : Int) ∣ norm q := ⟨a ^ 3, hnorm⟩
  rcases P_dvd_or_P_neg_dvd_of_norm_dvd_seven q h7dvd with hq1 | hq2
  · rcases hq1 with ⟨γ, hγ⟩
    refine ⟨γ, ?_⟩
    rw [hq, hγ, ← mul_assoc, ← pow_two]
  · exfalso
    rcases hq2 with ⟨w, hw⟩
    have h7x : Dvd (ofInt 7) (⟨t, 1⟩ : ZSqrt2) := by
      refine ⟨w, ?_⟩
      rw [hq, hw, ← mul_assoc, P_one_mul_P_neg_one]
    exact not_seven_dvd_t_sqrt2 t h7x

/-- For `t ≡ 4 (mod 7)`, `(3 - √2)^2` divides `t + √2`. -/
theorem P_neg_one_sq_dvd_of_mod_four {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3)
    (ht7 : t % 7 = 4) :
    ∃ γ : ZSqrt2, (⟨t, 1⟩ : ZSqrt2) = (P (-1)) ^ 2 * γ := by
  obtain ⟨q, hq⟩ := P_neg_one_dvd_add_of_mod_four ht7
  have hnorm : norm q = 7 * a ^ 3 := by
    have hn := congrArg norm hq
    have hL : norm (⟨t, 1⟩ : ZSqrt2) = t ^ 2 - 2 := by
      simp [norm, Int.pow_succ, Int.pow_zero]
    have hR : norm (P (-1) * q) = 7 * norm q := by rw [norm_mul, norm_P_neg_one]
    rw [hL, heq, hR] at hn
    omega
  have h7dvd : (7 : Int) ∣ norm q := ⟨a ^ 3, hnorm⟩
  rcases P_dvd_or_P_neg_dvd_of_norm_dvd_seven q h7dvd with hq1 | hq2
  · exfalso
    rcases hq1 with ⟨w, hw⟩
    have h7x : Dvd (ofInt 7) (⟨t, 1⟩ : ZSqrt2) := by
      refine ⟨w, ?_⟩
      rw [hq, hw, ← mul_assoc, P_neg_one_mul_P_one]
    exact not_seven_dvd_t_sqrt2 t h7x
  · rcases hq2 with ⟨γ, hγ⟩
    refine ⟨γ, ?_⟩
    rw [hq, hγ, ← mul_assoc, ← pow_two]


/-! ### 6. Removing the square of the prime over `7`: the residual is a cube -/

theorem P_one_sq_mul_P_neg_one_sq : (P 1) ^ 2 * (P (-1)) ^ 2 = ofInt 49 := by decide

theorem P_one_sq_ne_zero : (P 1) ^ 2 ≠ 0 := by
  intro h
  have hn : natNorm ((P 1) ^ 2) = 49 := by
    rw [pow_two, natNorm_mul, natNorm_P_one]
  have h0 : natNorm ((P 1) ^ 2) = 0 := by rw [h]; rfl
  omega

theorem P_neg_one_sq_ne_zero : (P (-1)) ^ 2 ≠ 0 := by
  intro h
  have hn : natNorm ((P (-1)) ^ 2) = 49 := by
    rw [pow_two, natNorm_mul, natNorm_P_neg_one]
  have h0 : natNorm ((P (-1)) ^ 2) = 0 := by rw [h]; rfl
  omega

/-- For `t ≡ 3 (mod 7)` and `t + √2 = (3 + √2)^2 γ`, the residual `γ` is a unit
    times a cube. -/
theorem gamma_cube_of_mod_three {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3)
    (ht7 : t % 7 = 3) (γ : ZSqrt2)
    (hγ : (⟨t, 1⟩ : ZSqrt2) = (P 1) ^ 2 * γ) :
    ∃ ε η : ZSqrt2, (ε = 1 ∨ ε = eps ∨ ε = epsInv) ∧ γ = ε * η ^ 3 := by
  have ht_odd : t % 2 = 1 := b1s7_t_odd heq
  have ha_ne : a ≠ 0 := b1s7_a_ne_zero heq
  let y0 : ZSqrt2 := ⟨t, -1⟩
  have hP2_dvd : Dvd (P (-1)) y0 := P_neg_one_dvd_sub_of_mod_three ht7
  have hcop_t : Coprime (⟨t, 1⟩ : ZSqrt2) y0 := coprime_t_sqrt2 ht_odd
  have hcop_γ_y0 : Coprime γ y0 := by
    intro d hdγ hdy0
    apply hcop_t d
    · rcases hdγ with ⟨c, hc⟩
      refine ⟨(P 1) ^ 2 * c, ?_⟩
      rw [hγ, hc]
      zs2_ring
    · exact hdy0
  have hcop_γ_P2 : Coprime γ (P (-1)) := by
    intro d hdγ hdP2
    exact hcop_γ_y0 d hdγ (dvd_trans hdP2 hP2_dvd)
  have hcop_γ_y0_comm : Coprime y0 γ := zsqrt2_coprime_comm hcop_γ_y0
  have hcop_γ_P2_comm : Coprime (P (-1)) γ := zsqrt2_coprime_comm hcop_γ_P2
  have hcop_prod0 : Coprime (P (-1) * y0) γ :=
    zsqrt2_coprime_mul_left hcop_γ_P2_comm hcop_γ_y0_comm
  have hcop_prod : Coprime γ (P (-1) * y0) := zsqrt2_coprime_comm hcop_prod0
  have hconj : (⟨t, 1⟩ : ZSqrt2) * y0 = ofInt (49 * a ^ 3) := by
    have hm := mul_conj (⟨t, 1⟩ : ZSqrt2)
    have hnorm : norm (⟨t, 1⟩ : ZSqrt2) = 49 * a ^ 3 := by
      rw [show norm (⟨t, 1⟩ : ZSqrt2) = t ^ 2 - 2 by simp [norm, Int.pow_succ, Int.pow_zero]]
      exact heq
    rw [hnorm] at hm
    simpa [conj, y0] using hm
  have hprod : (P 1) ^ 2 * (γ * y0) = (P 1) ^ 2 * ((P (-1)) ^ 2 * ofInt (a ^ 3)) := by
    rw [← mul_assoc, ← hγ, hconj, ← ofInt_mul, ← mul_assoc, P_one_sq_mul_P_neg_one_sq]
  have hγy : γ * y0 = (P (-1)) ^ 2 * ofInt (a ^ 3) :=
    mul_left_cancel P_one_sq_ne_zero hprod
  let z : ZSqrt2 := P (-1) * ofInt a
  have hz_ne : z ≠ 0 := by
    intro hz
    have hzero := (mul_eq_zero_iff (P (-1)) (ofInt a)).mp hz
    rcases hzero with hP | ha0
    · exact absurd hP (by decide)
    · have : a = 0 := by
        have hre := congrArg re ha0
        have h0 : (0 : ZSqrt2).re = 0 := by decide
        rw [h0] at hre
        exact hre
      exact ha_ne this
  have hz_pos : 0 < natNorm z := by
    by_cases h0 : natNorm z = 0
    · exact absurd ((natNorm_eq_zero_iff z).mp h0) hz_ne
    · omega
  have hcube : γ * (P (-1) * y0) = (1 : ZSqrt2) * z ^ 3 := by
    have hmain : γ * (P (-1) * y0) = (P (-1) * ofInt a) ^ 3 := by
      calc γ * (P (-1) * y0) = (γ * y0) * P (-1) := by zs2_ring
        _ = ((P (-1)) ^ 2 * ofInt (a ^ 3)) * P (-1) := by rw [hγy]
        _ = ((P (-1)) ^ 2 * (ofInt a) ^ 3) * P (-1) := by rw [ofInt_pow]
        _ = (P (-1)) ^ 3 * (ofInt a) ^ 3 := by
          rw [show (P (-1)) ^ 2 = P (-1) * P (-1) from pow_two _,
            show (P (-1)) ^ 3 = P (-1) * P (-1) * P (-1) from pow_three _]
          calc ((P (-1) * P (-1)) * (ofInt a) ^ 3) * P (-1)
              = (P (-1) * P (-1)) * ((ofInt a) ^ 3 * P (-1)) := mul_assoc _ _ _
            _ = (P (-1) * P (-1)) * (P (-1) * (ofInt a) ^ 3) := by
                rw [mul_comm ((ofInt a) ^ 3) (P (-1))]
            _ = ((P (-1) * P (-1)) * P (-1)) * (ofInt a) ^ 3 := by rw [← mul_assoc]
        _ = (P (-1) * ofInt a) ^ 3 := by rw [mul_pow]
    rw [one_mul]
    exact hmain
  have h1u : IsUnit (1 : ZSqrt2) := ⟨1, one_mul 1⟩
  rcases zsqrt2_coprime_mul_eq_pow 2 (natNorm z) γ (P (-1) * y0) 1 z
      rfl hz_pos h1u hcop_prod hcube with ⟨u1, w, hu1, hγu⟩
  rcases zsqrt2_unit_mod_cubes u1 hu1 with ⟨ε, c, hε, hu1eq⟩
  refine ⟨ε, c * w, hε, ?_⟩
  rw [hγu, hu1eq, mul_pow]
  zs2_ring

/-- For `t ≡ 4 (mod 7)` and `t + √2 = (3 - √2)^2 γ`, the residual `γ` is a unit
    times a cube. -/
theorem gamma_cube_of_mod_four {a t : Int} (heq : t ^ 2 - 2 = 49 * a ^ 3)
    (ht7 : t % 7 = 4) (γ : ZSqrt2)
    (hγ : (⟨t, 1⟩ : ZSqrt2) = (P (-1)) ^ 2 * γ) :
    ∃ ε η : ZSqrt2, (ε = 1 ∨ ε = eps ∨ ε = epsInv) ∧ γ = ε * η ^ 3 := by
  have ht_odd : t % 2 = 1 := b1s7_t_odd heq
  have ha_ne : a ≠ 0 := b1s7_a_ne_zero heq
  let y0 : ZSqrt2 := ⟨t, -1⟩
  have hP1_dvd : Dvd (P 1) y0 := P_one_dvd_sub_of_mod_four ht7
  have hcop_t : Coprime (⟨t, 1⟩ : ZSqrt2) y0 := coprime_t_sqrt2 ht_odd
  have hcop_γ_y0 : Coprime γ y0 := by
    intro d hdγ hdy0
    apply hcop_t d
    · rcases hdγ with ⟨c, hc⟩
      refine ⟨(P (-1)) ^ 2 * c, ?_⟩
      rw [hγ, hc]
      zs2_ring
    · exact hdy0
  have hcop_γ_P1 : Coprime γ (P 1) := by
    intro d hdγ hdP1
    exact hcop_γ_y0 d hdγ (dvd_trans hdP1 hP1_dvd)
  have hcop_γ_y0_comm : Coprime y0 γ := zsqrt2_coprime_comm hcop_γ_y0
  have hcop_γ_P1_comm : Coprime (P 1) γ := zsqrt2_coprime_comm hcop_γ_P1
  have hcop_prod0 : Coprime (P 1 * y0) γ :=
    zsqrt2_coprime_mul_left hcop_γ_P1_comm hcop_γ_y0_comm
  have hcop_prod : Coprime γ (P 1 * y0) := zsqrt2_coprime_comm hcop_prod0
  have hconj : (⟨t, 1⟩ : ZSqrt2) * y0 = ofInt (49 * a ^ 3) := by
    have hm := mul_conj (⟨t, 1⟩ : ZSqrt2)
    have hnorm : norm (⟨t, 1⟩ : ZSqrt2) = 49 * a ^ 3 := by
      rw [show norm (⟨t, 1⟩ : ZSqrt2) = t ^ 2 - 2 by simp [norm, Int.pow_succ, Int.pow_zero]]
      exact heq
    rw [hnorm] at hm
    simpa [conj, y0] using hm
  have hprod : (P (-1)) ^ 2 * (γ * y0) =
      (P (-1)) ^ 2 * ((P 1) ^ 2 * ofInt (a ^ 3)) := by
    rw [← mul_assoc, ← hγ, hconj, ← ofInt_mul, ← mul_assoc]
    rw [show (P (-1)) ^ 2 * (P 1) ^ 2 = ofInt 49 by decide]
  have hγy : γ * y0 = (P 1) ^ 2 * ofInt (a ^ 3) :=
    mul_left_cancel P_neg_one_sq_ne_zero hprod
  let z : ZSqrt2 := P 1 * ofInt a
  have hz_ne : z ≠ 0 := by
    intro hz
    have hzero := (mul_eq_zero_iff (P 1) (ofInt a)).mp hz
    rcases hzero with hP | ha0
    · exact absurd hP (by decide)
    · have : a = 0 := by
        have hre := congrArg re ha0
        have h0 : (0 : ZSqrt2).re = 0 := by decide
        rw [h0] at hre
        exact hre
      exact ha_ne this
  have hz_pos : 0 < natNorm z := by
    by_cases h0 : natNorm z = 0
    · exact absurd ((natNorm_eq_zero_iff z).mp h0) hz_ne
    · omega
  have hcube : γ * (P 1 * y0) = (1 : ZSqrt2) * z ^ 3 := by
    have hmain : γ * (P 1 * y0) = (P 1 * ofInt a) ^ 3 := by
      calc γ * (P 1 * y0) = (γ * y0) * P 1 := by zs2_ring
        _ = ((P 1) ^ 2 * ofInt (a ^ 3)) * P 1 := by rw [hγy]
        _ = ((P 1) ^ 2 * (ofInt a) ^ 3) * P 1 := by rw [ofInt_pow]
        _ = (P 1) ^ 3 * (ofInt a) ^ 3 := by
          rw [show (P 1) ^ 2 = P 1 * P 1 from pow_two _,
            show (P 1) ^ 3 = P 1 * P 1 * P 1 from pow_three _]
          calc ((P 1 * P 1) * (ofInt a) ^ 3) * P 1
              = (P 1 * P 1) * ((ofInt a) ^ 3 * P 1) := mul_assoc _ _ _
            _ = (P 1 * P 1) * (P 1 * (ofInt a) ^ 3) := by
                rw [mul_comm ((ofInt a) ^ 3) (P 1)]
            _ = ((P 1 * P 1) * P 1) * (ofInt a) ^ 3 := by rw [← mul_assoc]
        _ = (P 1 * ofInt a) ^ 3 := by rw [mul_pow]
    rw [one_mul]
    exact hmain
  have h1u : IsUnit (1 : ZSqrt2) := ⟨1, one_mul 1⟩
  rcases zsqrt2_coprime_mul_eq_pow 2 (natNorm z) γ (P 1 * y0) 1 z
      rfl hz_pos h1u hcop_prod hcube with ⟨u1, w, hu1, hγu⟩
  rcases zsqrt2_unit_mod_cubes u1 hu1 with ⟨ε, c, hε, hu1eq⟩
  refine ⟨ε, c * w, hε, ?_⟩
  rw [hγu, hu1eq, mul_pow]
  zs2_ring



/-! ### 7. Expanding the cube: six cubic Thue forms -/

def formA (x y : Int) : Int := 6 * x ^ 3 + 33 * x ^ 2 * y + 36 * x * y ^ 2 + 22 * y ^ 3
def formB (x y : Int) : Int := 17 * x ^ 3 + 69 * x ^ 2 * y + 102 * x * y ^ 2 + 46 * y ^ 3
def formC (x y : Int) : Int := 5 * x ^ 3 + 3 * x ^ 2 * y + 30 * x * y ^ 2 + 2 * y ^ 3

theorem cube_coords (x y : Int) :
    (⟨x, y⟩ : ZSqrt2) ^ 3 = ⟨x ^ 3 + 6 * x * y ^ 2, 3 * x ^ 2 * y + 2 * y ^ 3⟩ := by
  rw [pow_three]
  ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul] <;> grind

theorem P_one_sq : (P 1) ^ 2 = (⟨11, 6⟩ : ZSqrt2) := by decide
theorem P_neg_one_sq : (P (-1)) ^ 2 = (⟨11, -6⟩ : ZSqrt2) := by decide

theorem im_P1_sq_eps1 (x y : Int) :
    ((P 1) ^ 2 * (1 : ZSqrt2) * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formA x y := by
  rw [P_one_sq, cube_coords, mul_one]
  unfold formA
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_P1_sq_eps (x y : Int) :
    ((P 1) ^ 2 * eps * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formB x y := by
  rw [P_one_sq, cube_coords]
  unfold eps formB
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_P1_sq_epsInv (x y : Int) :
    ((P 1) ^ 2 * epsInv * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formC x y := by
  rw [P_one_sq, cube_coords]
  unfold epsInv formC
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_Pm1_sq_eps1 (x y : Int) :
    ((P (-1)) ^ 2 * (1 : ZSqrt2) * (⟨x, y⟩ : ZSqrt2) ^ 3).im = -(formA x (-y)) := by
  rw [P_neg_one_sq, cube_coords, mul_one]
  unfold formA
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_Pm1_sq_eps (x y : Int) :
    ((P (-1)) ^ 2 * eps * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formC x (-y) := by
  rw [P_neg_one_sq, cube_coords]
  unfold eps formC
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind

theorem im_Pm1_sq_epsInv (x y : Int) :
    ((P (-1)) ^ 2 * epsInv * (⟨x, y⟩ : ZSqrt2) ^ 3).im = formB x (-y) := by
  rw [P_neg_one_sq, cube_coords]
  unfold epsInv formB
  simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul]
  grind


/-! ### 8. Local obstructions on the six cubic Thue forms -/

/-- `formA x y` is never `1` or `-1` modulo `9`. -/
theorem formA_mod9_ne (x y : Int) : formA x y % 9 ≠ 1 ∧ formA x y % 9 ≠ 8 := by
  have hred : formA x y % 9 = formA (x % 9) (y % 9) % 9 := by
    unfold formA
    simp only [Int.pow_succ, Int.pow_zero, Int.mul_emod, Int.add_emod, Int.emod_emod]
  rw [hred]
  have hxr : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨
      x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  have hyr : y % 9 = 0 ∨ y % 9 = 1 ∨ y % 9 = 2 ∨ y % 9 = 3 ∨ y % 9 = 4 ∨
      y % 9 = 5 ∨ y % 9 = 6 ∨ y % 9 = 7 ∨ y % 9 = 8 := by omega
  rcases hxr with hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
    rw [hx] <;>
    rcases hyr with hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
    rw [hy] <;> decide

/-- `formB x y` is never `1` modulo `7`. -/
theorem formB_mod7_ne (x y : Int) : formB x y % 7 ≠ 1 := by
  have hred : formB x y % 7 = formB (x % 7) (y % 7) % 7 := by
    unfold formB
    simp only [Int.pow_succ, Int.pow_zero, Int.mul_emod, Int.add_emod, Int.emod_emod]
  rw [hred]
  have hxr : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨
      x % 7 = 5 ∨ x % 7 = 6 := by omega
  have hyr : y % 7 = 0 ∨ y % 7 = 1 ∨ y % 7 = 2 ∨ y % 7 = 3 ∨ y % 7 = 4 ∨
      y % 7 = 5 ∨ y % 7 = 6 := by omega
  rcases hxr with hx | hx | hx | hx | hx | hx | hx <;>
    rw [hx] <;>
    rcases hyr with hy | hy | hy | hy | hy | hy | hy <;>
    rw [hy] <;> decide

/-- `formC x y` is never `1` modulo `7`. -/
theorem formC_mod7_ne (x y : Int) : formC x y % 7 ≠ 1 := by
  have hred : formC x y % 7 = formC (x % 7) (y % 7) % 7 := by
    unfold formC
    simp only [Int.pow_succ, Int.pow_zero, Int.mul_emod, Int.add_emod, Int.emod_emod]
  rw [hred]
  have hxr : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨
      x % 7 = 5 ∨ x % 7 = 6 := by omega
  have hyr : y % 7 = 0 ∨ y % 7 = 1 ∨ y % 7 = 2 ∨ y % 7 = 3 ∨ y % 7 = 4 ∨
      y % 7 = 5 ∨ y % 7 = 6 := by omega
  rcases hxr with hx | hx | hx | hx | hx | hx | hx <;>
    rw [hx] <;>
    rcases hyr with hy | hy | hy | hy | hy | hy | hy <;>
    rw [hy] <;> decide

/-! ### 9. Complete solution of the `(b, s) = (1, 7)` branch -/

/-- **Main Theorem (Entry 043)**: the equation `t^2 - 2 = 49 a^3` has no integer solution
    `(a, t)` whatsoever. In particular the `(b, s) = (1, 7)` branch of the Erdős 364
    endpoint equation is empty. -/
theorem b1_s7_no_solution (a t : Int) : t ^ 2 - 2 ≠ 49 * a ^ 3 := by
  intro heq
  have ht7 := b1s7_t_mod7 heq
  rcases ht7 with ht7 | ht7
  · obtain ⟨γ, hγ⟩ := P_one_sq_dvd_of_mod_three heq ht7
    obtain ⟨ε, η, hε, hγε⟩ := gamma_cube_of_mod_three heq ht7 γ hγ
    rcases η with ⟨x, y⟩
    have hEq : (⟨t, 1⟩ : ZSqrt2) = (P 1) ^ 2 * ε * (⟨x, y⟩ : ZSqrt2) ^ 3 := by
      rw [hγ, hγε, ← mul_assoc]
    have him : ((P 1) ^ 2 * ε * (⟨x, y⟩ : ZSqrt2) ^ 3).im = 1 := by
      rw [← hEq]
    rcases hε with hε | hε | hε
    · rw [hε] at him
      have hA : formA x y = 1 := by
        rw [← im_P1_sq_eps1 x y]
        exact him
      have hmod : formA x y % 9 = 1 := by rw [hA]; decide
      exact (formA_mod9_ne x y).1 hmod
    · rw [hε] at him
      have hB : formB x y = 1 := by
        rw [← im_P1_sq_eps x y]
        exact him
      have hmod : formB x y % 7 = 1 := by rw [hB]; decide
      exact formB_mod7_ne x y hmod
    · rw [hε] at him
      have hC : formC x y = 1 := by
        rw [← im_P1_sq_epsInv x y]
        exact him
      have hmod : formC x y % 7 = 1 := by rw [hC]; decide
      exact formC_mod7_ne x y hmod
  · obtain ⟨γ, hγ⟩ := P_neg_one_sq_dvd_of_mod_four heq ht7
    obtain ⟨ε, η, hε, hγε⟩ := gamma_cube_of_mod_four heq ht7 γ hγ
    rcases η with ⟨x, y⟩
    have hEq : (⟨t, 1⟩ : ZSqrt2) = (P (-1)) ^ 2 * ε * (⟨x, y⟩ : ZSqrt2) ^ 3 := by
      rw [hγ, hγε, ← mul_assoc]
    have him : ((P (-1)) ^ 2 * ε * (⟨x, y⟩ : ZSqrt2) ^ 3).im = 1 := by
      rw [← hEq]
    rcases hε with hε | hε | hε
    · rw [hε] at him
      have hA : -(formA x (-y)) = 1 := by
        rw [← im_Pm1_sq_eps1 x y]
        exact him
      have hA' : formA x (-y) = -1 := by omega
      have hmod : formA x (-y) % 9 = 8 := by rw [hA']; decide
      exact (formA_mod9_ne x (-y)).2 hmod
    · rw [hε] at him
      have hC : formC x (-y) = 1 := by
        rw [← im_Pm1_sq_eps x y]
        exact him
      have hmod : formC x (-y) % 7 = 1 := by rw [hC]; decide
      exact formC_mod7_ne x (-y) hmod
    · rw [hε] at him
      have hB : formB x (-y) = 1 := by
        rw [← im_Pm1_sq_epsInv x y]
        exact him
      have hmod : formB x (-y) % 7 = 1 := by rw [hB]; decide
      exact formB_mod7_ne x (-y) hmod

end ZSqrt2

/-- Root-level alias of the main theorem: `t^2 - 2 = 49 a^3` has no integer solution. -/
theorem b1_s7_no_solution (a t : Int) : t ^ 2 - 2 ≠ 49 * a ^ 3 :=
  ZSqrt2.b1_s7_no_solution a t

/-- No positive `a` and integer `t` satisfy `t^2 = 49 a^3 + 2`. -/
theorem b1_s7_no_pos_solution {a t : Int} (_ha : 0 < a) : t ^ 2 ≠ 49 * a ^ 3 + 2 := by
  intro h
  exact ZSqrt2.b1_s7_no_solution a t (by omega)


end B1S7Complete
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


end B5S1Unconditional
/-
  B29DescentBranches.lean
  -----------------------
  Zero-dependency pure Lean 4.36.0 module (no imports, no Mathlib, no Real,
  no sorry, no admit, no axiom, no native_decide).

  Entry 060: **Unconditional closure of the four endpoint branches with `b = 29`**:
      (b, s) = (29, 3), (29, 9), (29, 19), (29, 21),
  i.e. for each `s ∈ {3, 9, 19, 21}` and all integers `a, t`:
      `29 ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2`.

  Equivalently `X ^ 2 - 58 ≠ 29 * s ^ 2 * a ^ 3` for `X = 29 ^ 2 * t`.

  Proof route (pure integer arithmetic, no ideal multiplication):
  1. Generic `Z[√D]` ring `QR.Zs D`, norm, conjugation, and the generic
     class-number-2 ideal reduction `QR.inIdeal_gen` (strong induction on the
     norm with centered residues; bases `a < 8`).
  2. Instantiation `D = 58`, `A0 = 8`: bases `a = 1, 2, 3, 6, 7`; `a = 4, 5`
     are impossible since `58 ≡ 2 (mod 4)` and `58 ≡ 3 (mod 5)` is a
     non-residue. Smallness for `a ≥ 8`: centered `|r| ≤ a/2` gives
     `|r² - 58| < a²`.
  3. Peeling of the split prime factors `s`: for each branch and each
     `δ ∈ D_s` with `N(δ) = ±s²`, a residue computation shows that one
     `δ` divides `β = X + √58`; the quotient `β' = β/δ` has
     `N(β') = ±29 a³`, lies in `I(a, X)`, and has coprime coordinates.
  4. Extraction (`extract29`): applying `inIdeal_gen` to `(a, X)` and `β'`:
     - `|Nπ| = a` would give `β' = π³ β₃` with `N(β₃) = ±29`, impossible
       since `x² - 58 y² = ±29` has no integer solution (mod 29: `2` is a
       non-residue);
     - `|Nπ| = 2a` gives `4 β' = π³ √58 u` with `|N(u)| = 1`.
     Hence `4 β = π³ √58 u δ`; unit descent mod cubes `u = c w³`
     (`c ∈ {1, ε, ε²}`, `ε = 99 + 13√58`) yields
     `4 β = (√58 c δ) (π w)³`.
  5. Comparing `√58`-coefficients gives `V_{√58 c δ}(x, y) = 4`. For every
     branch, every `δ ∈ D_s` and every `c ∈ {1, ε, ε²}`, the value
     `V_{√58 c δ}(x, y) mod 9` never equals `4` (a finite check over the
     ten residue classes of the coefficient pair and `x, y mod 9`).
  6. `Entry060Kills`, `entry060Kills_sound` and the aggregate theorem.

  All main theorems are proved unconditionally; `#print axioms` at the end
  shows only standard axioms (`propext`, `Classical.choice` if any, or none).
-/

set_option maxHeartbeats 1600000

namespace B29DescentBranches

/-! ## Part 1: Generic quadratic ring `Z[√D]` and `inIdeal_gen` -/


/- Generic pure-Int quadratic ring Z[sqrt D] engine: part 1 (ring, ideals, inIdeal_gen). -/
namespace QR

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
def ofInt (D : Int) (k : Int) : Zs D := ⟨k, 0⟩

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
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, add, sub, neg, mul, conj, scale, ofInt,
    zero, one, pow] <;> grind))

theorem mul_comm {D : Int} (x y : Zs D) : x * y = y * x := by z_ring
theorem mul_assoc {D : Int} (x y z : Zs D) : (x * y) * z = x * (y * z) := by z_ring
theorem one_mul {D : Int} (x : Zs D) : (1 : Zs D) * x = x := by z_ring
theorem mul_one {D : Int} (x : Zs D) : x * (1 : Zs D) = x := by z_ring
theorem scale_mul_left {D : Int} (k : Int) (x y : Zs D) : scale k x * y = scale k (x * y) := by z_ring
theorem scale_mul_right {D : Int} (k : Int) (x y : Zs D) : x * scale k y = scale k (x * y) := by z_ring
theorem scale_scale {D : Int} (j k : Int) (x : Zs D) : scale j (scale k x) = scale (j * k) x := by z_ring
theorem scale_one {D : Int} (x : Zs D) : scale 1 x = x := by z_ring
theorem scale_neg_one {D : Int} (x : Zs D) : scale (-1) x = -x := by z_ring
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
theorem pow_one {D : Int} (x : Zs D) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]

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

theorem scale_cancel {D : Int} {k : Int} (hk : k ≠ 0) {x y : Zs D} (h : scale k x = scale k y) : x = y := by
  ext
  · have ha : k * x.a = k * y.a := congrArg Zs.a h
    exact Int.eq_of_mul_eq_mul_left hk ha
  · have hb : k * x.b = k * y.b := congrArg Zs.b h
    exact Int.eq_of_mul_eq_mul_left hk hb

theorem mul_left_cancel_of_norm_ne_zero {D : Int} {x y z : Zs D} (hx : norm x ≠ 0) (h : x * y = x * z) :
    y = z := by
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
    rw [mul_assoc, conj_mul_self, scale_mul_right, mul_one, scale_mul_left] at h1
    rw [mul_comm q x] at h1
    exact scale_cancel hx h1

end Zs

/-! ### Ideals and even-norm parity -/

/-- Membership in the primitive 2-generator ideal `(a, b + sqrt D)` of `Z[sqrt D]`. -/
def InIdeal (D : Int) (a : Nat) (b : Int) (z : Zs D) : Prop :=
  (a : Int) ∣ (z.a - b * z.b)

theorem inIdeal_add {D : Int} {a : Nat} {b : Int} {z w : Zs D}
    (hz : InIdeal D a b z) (hw : InIdeal D a b w) : InIdeal D a b (z + w) := by
  rcases hz with ⟨k, hk⟩; rcases hw with ⟨m, hm⟩
  refine ⟨k + m, ?_⟩
  simp only [HAdd.hAdd, Add.add, Zs.add] at *
  grind

theorem inIdeal_neg {D : Int} {a : Nat} {b : Int} {z : Zs D}
    (hz : InIdeal D a b z) : InIdeal D a b (-z) := by
  rcases hz with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  simp only [Neg.neg, Zs.neg] at *
  grind

theorem inIdeal_scale {D : Int} {a : Nat} {b : Int} (k : Int) {z : Zs D}
    (hz : InIdeal D a b z) : InIdeal D a b (Zs.scale k z) := by
  rcases hz with ⟨m, hm⟩
  refine ⟨k * m, ?_⟩
  simp only [Zs.scale] at *
  grind

theorem inIdeal_mul {D : Int} {a : Nat} {b : Int} (hD : (a : Int) ∣ (b * b - D))
    {z w : Zs D} (hz : InIdeal D a b z) : InIdeal D a b (z * w) := by
  rcases hz with ⟨k, hk⟩
  rcases hD with ⟨m, hm⟩
  refine ⟨(w.a - b * w.b) * k - w.b * z.b * m, ?_⟩
  simp only [HMul.hMul, Mul.mul, Zs.mul] at *
  grind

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

theorem two_dvd_mul_of_even_norm {D : Int} (hD : (2 : Int) ∣ D) {x y : Zs D}
    (hx : (2 : Int) ∣ Zs.norm x) (hy : (2 : Int) ∣ Zs.norm y) :
    ∃ z : Zs D, x * y = Zs.scale 2 z := by
  rcases hD with ⟨d, rfl⟩
  rcases (two_dvd_norm_iff ⟨d, rfl⟩ x).mp hx with ⟨xa, hxa⟩
  rcases (two_dvd_norm_iff ⟨d, rfl⟩ y).mp hy with ⟨ya, hya⟩
  refine ⟨⟨2 * xa * ya + d * x.b * y.b, xa * y.b + x.b * ya⟩, ?_⟩
  ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.scale] <;> rw [hxa, hya] <;> grind

end QR



namespace QR

local macro "z_ring" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, Zs.add, Zs.sub, Zs.neg, Zs.mul, Zs.conj, Zs.scale, Zs.ofInt,
    Zs.zero, Zs.one] <;> grind))

/-! ### Generic class-number-2 ideal reduction (Entry 059 pattern) -/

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

/-- **Core Elementary Class-Number-2 Theorem** in a generalized `Z[sqrt D]`:
    if the induction has base instances for `a < A0` and the centered-residue
    descent strictly decreases for `a ≥ A0`, then every primitive ideal
    `(a, b + sqrt D)` with `a ∣ b^2 - D` is generated up to a factor `2` by an
    element `π` with `|N π| = a` or `|N π| = 2a`. -/
theorem inIdeal_gen (D : Int) (A0 : Nat)
    (hbase : ∀ a : Nat, 0 < a → a < A0 → ∀ b : Int, (a : Int) ∣ (b * b - D) →
      (∃ π : Zs D, (Zs.norm π).natAbs = a ∧ ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π z) ∨
      (∃ π : Zs D, (Zs.norm π).natAbs = 2 * a ∧ ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π (Zs.scale 2 z)))
    (hsmall : ∀ a : Nat, A0 ≤ a → ∀ b : Int, (a : Int) ∣ (b * b - D) → ∀ r : Int,
      (a : Int) ∣ (b - r) → 2 * r.natAbs ≤ a →
      ∀ q : Int, r * r - D = (a : Int) * q → 0 < q.natAbs ∧ q.natAbs < a) :
    ∀ (a : Nat), 0 < a → ∀ b : Int, (a : Int) ∣ (b * b - D) →
      (∃ π : Zs D, (Zs.norm π).natAbs = a ∧ ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π z) ∨
      (∃ π : Zs D, (Zs.norm π).natAbs = 2 * a ∧ ∀ z : Zs D, InIdeal D a b z → Zs.Dvd π (Zs.scale 2 z)) := by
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
        simp only [Zs.norm, μ]
        simpa using hq
      have hpull : ∀ z : Zs D, InIdeal D a b z →
          ∃ w : Zs D, z * Zs.conj μ = Zs.scale (a : Int) w ∧ InIdeal D a' (-r) w := by
        intro z hz
        have hzr : (a : Int) ∣ (z.a - r * z.b) := by
          rcases hz with ⟨k, hk⟩; rcases hbr with ⟨m, hm⟩
          refine ⟨k + m * z.b, ?_⟩; grind
        rcases hzr with ⟨k, hk⟩
        let w : Zs D := ⟨r * k + q * z.b, -k⟩
        refine ⟨w, ?_, ?_⟩
        · ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj, Zs.scale, μ, w]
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
      have hμ_in : InIdeal D a' (-r) (Zs.conj μ) := by
        unfold InIdeal
        refine ⟨0, ?_⟩
        simp only [Zs.conj, μ]
        grind
      -- Apply IH to (a', -r):
      rcases ih a' ha'_lt ha'_pos (-r) ha'_dvd with hres
      rcases hres with h1 | h2
      · rcases h1 with ⟨π', hnp', hdiv'⟩
        -- Subcase 1: |N π'| = a'
        rcases hdiv' (Zs.conj μ) hμ_in with ⟨τ, hτ⟩
        have hnp'_ne0 : Zs.norm π' ≠ 0 := by intro h0; rw [h0] at hnp'; omega
        have hnτ : (Zs.norm τ).natAbs = a := by
          have h1 := congrArg (fun x => (Zs.norm x).natAbs) hτ
          rw [Zs.norm_conj, hnorm_μ, Zs.norm_mul, Int.natAbs_mul, Int.natAbs_mul,
              Int.natAbs_natCast, hnp'] at h1
          exact Nat.eq_of_mul_eq_mul_left ha'_pos (by rw [Nat.mul_comm] at h1; exact h1.symm)
        have hnτ_ne0 : Zs.norm τ ≠ 0 := by intro h0; rw [h0] at hnτ; omega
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
        -- Subcase 2: |N π'| = 2 a'
        rcases hdiv' (Zs.conj μ) hμ_in with ⟨τ, hτ⟩
        have hnp'_ne0 : Zs.norm π' ≠ 0 := by intro h0; rw [h0] at hnp'; omega
        have hnτ : (Zs.norm τ).natAbs = 2 * a := by
          have h1 := congrArg (fun x => (Zs.norm x).natAbs) hτ
          rw [Zs.norm_scale, Zs.norm_conj, hnorm_μ, Zs.norm_mul,
              Int.natAbs_mul (2 * 2), Int.natAbs_mul (a : Int),
              Int.natAbs_mul (Zs.norm π'), Int.natAbs_natCast, hnp'] at h1
          have h4 : ((2 * 2 : Int).natAbs) = 4 := by decide
          rw [h4] at h1
          have hmul : (2 * a') * (2 * a) = (2 * a') * (Zs.norm τ).natAbs := by
            have : 4 * (a * a') = (2 * a') * (2 * a) := by grind
            rw [← this]; exact h1
          exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * a') hmul).symm
        refine Or.inr ⟨Zs.conj τ, by rw [Zs.norm_conj]; exact hnτ, fun z hz => ?_⟩
        rcases hpull z hz with ⟨w, hw, hwin⟩
        rcases hdiv' w hwin with ⟨w', hw'⟩
        have hzt : z * τ = Zs.scale (a : Int) w' := by
          apply Zs.mul_left_cancel_of_norm_ne_zero hnp'_ne0
          calc π' * (z * τ) = z * (π' * τ) := by z_ring
            _ = z * Zs.scale 2 (Zs.conj μ) := by rw [← hτ]
            _ = Zs.scale 2 (z * Zs.conj μ) := by rw [Zs.scale_mul_right]
            _ = Zs.scale (a : Int) (Zs.scale 2 w) := by rw [hw, Zs.scale_scale, Zs.scale_scale]; congr 1; omega
            _ = Zs.scale (a : Int) (π' * w') := by rw [hw']
            _ = π' * Zs.scale (a : Int) w' := by rw [Zs.scale_mul_right]
        have hsign_τ : Zs.norm τ = 2 * (a : Int) ∨ Zs.norm τ = -(2 * (a : Int)) := by
          rcases Int.natAbs_eq (Zs.norm τ) with hpos | hneg
          · left; omega
          · right; omega
        rcases hsign_τ with hpos | hneg
        · refine ⟨w', ?_⟩
          apply Zs.scale_cancel (by omega : (a : Int) ≠ 0)
          calc Zs.scale (a : Int) (Zs.scale 2 z) = z * Zs.scale (Zs.norm τ) 1 := by
                rw [hpos, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one]; congr 1; omega
            _ = (z * τ) * Zs.conj τ := by rw [← Zs.mul_conj, Zs.mul_assoc]
            _ = Zs.scale (a : Int) w' * Zs.conj τ := by rw [hzt]
            _ = Zs.scale (a : Int) (Zs.conj τ * w') := by rw [Zs.scale_mul_left, Zs.mul_comm]
        · refine ⟨-w', ?_⟩
          apply Zs.scale_cancel (by omega : (a : Int) ≠ 0)
          calc Zs.scale (a : Int) (Zs.scale 2 z) = Zs.scale (-1) (z * Zs.scale (Zs.norm τ) 1) := by
                rw [hneg, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one, Zs.scale_scale]; congr 1; omega
            _ = Zs.scale (-1) ((z * τ) * Zs.conj τ) := by rw [← Zs.mul_conj, Zs.mul_assoc]
            _ = Zs.scale (-1) (Zs.scale (a : Int) w' * Zs.conj τ) := by rw [hzt]
            _ = Zs.scale (a : Int) (Zs.conj τ * (-w')) := by z_ring








end QR


open QR

/-! ## Part 2: The ring `Z[√58]`, base cases and norm lemmas -/

abbrev Z58 := QR.Zs 58

/-- `√58` as an element of `Z[√58]`. -/
def sqrt58 : Z58 := ⟨0, 1⟩

/-- Fundamental unit `ε = 99 + 13√58` of norm `-1`. -/
def eps58 : Z58 := ⟨99, 13⟩

/-- `ε⁻¹ = -99 + 13√58`. -/
def epsInv58 : Z58 := ⟨-99, 13⟩

local macro "zring" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, QR.Zs.add, QR.Zs.sub, QR.Zs.neg, QR.Zs.mul, QR.Zs.conj, QR.Zs.scale, QR.Zs.zero, QR.Zs.one] <;> grind))

local macro "z58" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, QR.Zs.add, QR.Zs.sub, QR.Zs.neg, QR.Zs.mul, QR.Zs.conj, QR.Zs.scale, QR.Zs.zero, QR.Zs.one, sqrt58, eps58, epsInv58] <;> grind))

theorem eps58_mul_inv : eps58 * epsInv58 = 1 := by decide
theorem epsInv58_mul : epsInv58 * eps58 = 1 := by decide
theorem norm_eps58 : Zs.norm eps58 = -1 := by decide
theorem norm_epsInv58 : Zs.norm epsInv58 = -1 := by decide
theorem conj_eps58 : Zs.conj eps58 = -epsInv58 := by decide

/-! ### Finite residue checks -/

private theorem roots29_check : ∀ r : Fin 29, (((r.val : Int) * r.val) % 29 = 0) →
    r.val = 0 := by decide

private theorem two_sq_fin : ∀ u : Fin 29,
    (2 * ((u.val : Int) * u.val)) % 29 ≠ 1 ∧ (2 * ((u.val : Int) * u.val)) % 29 ≠ 28 := by decide

/-! ### Elementary residue facts -/

/-- From `n ∣ x - y` one gets `x % n = y % n`. -/
theorem emod_eq_of_dvd_sub {n x y : Int} (h : n ∣ x - y) : x % n = y % n := by
  rcases h with ⟨k, hk⟩
  have hx : x = y + n * k := by omega
  rw [hx, Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]

/-- `58` is not an integer square. -/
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

theorem sq_mod4 (b : Int) : (b * b) % 4 = 0 ∨ (b * b) % 4 = 1 := by
  have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> (rw [Int.mul_emod, h]; decide)

theorem sq_mod5 (b : Int) : (b * b) % 5 = 0 ∨ (b * b) % 5 = 1 ∨ (b * b) % 5 = 4 := by
  have hr : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  rcases hr with h | h | h | h | h <;> (rw [Int.mul_emod, h]; decide)

/-! ### Base cases `a = 1, 2, 3, 6, 7` for the ideal reduction at `D = 58` -/

/-- `29` is prime for the purpose of squares: `29 ∣ x² → 29 ∣ x`. -/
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

/-- `2` is a non-residue modulo `29`: `2 r² ≢ 1, -1 (mod 29)`. -/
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

/-! ### `x² - 58 y² = ±29` is impossible -/

theorem norm_ne_pm_29 (x : Z58) : Zs.norm x ≠ 29 ∧ Zs.norm x ≠ -29 := by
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

/-! ### Splitting lemmas for norms `±232` and `±58` -/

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
    · simp only [QR.Zs.scale]; exact hxa
    · simp only [QR.Zs.scale]; exact hxb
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
    · simp only [sqrt58, HMul.hMul, Mul.mul, QR.Zs.mul]; grind
    · simp only [sqrt58, HMul.hMul, Mul.mul, QR.Zs.mul]; grind
  · rcases h with h | h <;> unfold Zs.norm at h ⊢ <;> rw [hxa] at h
    · right; grind
    · left; grind


/-! ## Part 3: Divisibility helpers, base cases and `inIdeal_gen` at `D = 58` -/

/-- If `π, z ∈ I(a,b)` and `a ∣ b² - D`, then `a` divides both coordinates of
    `z * conj π`. -/
theorem mem_conj_mul_scale {D : Int} {A : Nat} {b : Int} (hD : (A : Int) ∣ (b * b - D))
    {π z : QR.Zs D} (hπ : InIdeal D A b π) (hz : InIdeal D A b z) :
    ∃ q : QR.Zs D, z * Zs.conj π = Zs.scale (A : Int) q := by
  rcases hD with ⟨t, ht⟩
  rcases hπ with ⟨k, hk⟩
  rcases hz with ⟨m, hm⟩
  have hpa : π.a = b * π.b + (A : Int) * k := by omega
  have hza : z.a = b * z.b + (A : Int) * m := by omega
  have hb2 : b * b = D + (A : Int) * t := by omega
  refine ⟨⟨t * z.b * π.b + b * z.b * k + b * π.b * m + (A : Int) * m * k,
    z.b * k - m * π.b⟩, ?_⟩
  ext <;> simp only [HMul.hMul, Mul.mul, Zs.mul, Zs.conj, Zs.scale] <;> rw [hza, hpa] <;> grind

/-- If `π, z ∈ I(a,b)`, `a ∣ b² - D` and `N(π) = ±a`, then `π ∣ z`. -/
theorem dvd_of_inIdeal_norm {D : Int} {A : Nat} {b : Int} (hD : (A : Int) ∣ (b * b - D))
    (hA : 0 < A) {π z : QR.Zs D} (hπ : InIdeal D A b π) (hz : InIdeal D A b z)
    (hn : Zs.norm π = (A : Int) ∨ Zs.norm π = -(A : Int)) : Zs.Dvd π z := by
  rcases mem_conj_mul_scale hD hπ hz with ⟨q, hq⟩
  have hn0 : Zs.norm π ≠ 0 := by rcases hn with h | h <;> omega
  rw [Zs.dvd_iff_scale_dvd hn0]
  rcases hn with h | h
  · exact ⟨q, by rw [h]; exact hq⟩
  · refine ⟨-q, ?_⟩
    have hsc : Zs.scale (-(A : Int)) (-q) = Zs.scale (A : Int) q := by zring
    rw [h, hsc]
    exact hq

/-- If `π, z ∈ I(a,b)`, `a ∣ b² - D` and `N(π) = ±2a`, then `π ∣ 2z`. -/
theorem dvd_scale_two_of_inIdeal_norm {D : Int} {A : Nat} {b : Int} (hD : (A : Int) ∣ (b * b - D))
    (hA : 0 < A) {π z : QR.Zs D} (hπ : InIdeal D A b π) (hz : InIdeal D A b z)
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
    have hsc : Zs.scale (-(2 * (A : Int))) (-q) = Zs.scale (2 * (A : Int)) q := by zring
    rw [h, hsc]
    exact h2

/-! ### Base cases `a = 1, 2, 3, 6, 7`; `a = 4, 5` are impossible -/

theorem inIdeal_base58 : ∀ a : Nat, 0 < a → a < 8 → ∀ b : Int, (a : Int) ∣ (b * b - 58) →
    (∃ π : Z58, (Zs.norm π).natAbs = a ∧ ∀ z : Z58, InIdeal 58 a b z → Zs.Dvd π z) ∨
    (∃ π : Z58, (Zs.norm π).natAbs = 2 * a ∧
      ∀ z : Z58, InIdeal 58 a b z → Zs.Dvd π (Zs.scale 2 z)) := by
  intro a ha ha8 b hb
  have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- a = 1
    refine Or.inl ⟨(1 : Z58), ?_, ?_⟩
    · decide
    · intro z _
      exact ⟨z, (Zs.one_mul z).symm⟩
  · -- a = 2
    have hπin : InIdeal 58 2 b (⟨2, 0⟩ : Z58) := by
      apply Int.dvd_of_emod_eq_zero
      show (2 - b * 0) % 2 = 0
      rw [show 2 - b * 0 = 2 by omega]; decide
    refine Or.inr ⟨(⟨2, 0⟩ : Z58), ?_, ?_⟩
    · decide
    · intro z hz
      exact dvd_scale_two_of_inIdeal_norm hb (by omega) hπin hz (Or.inl (by decide))
  · -- a = 3
    have hsq0 : (b * b) % 3 = 58 % 3 := emod_eq_of_dvd_sub hb
    have hsq : (b * b) % 3 = 1 := by rw [hsq0]; decide
    have hb3 : b % 3 = 1 ∨ b % 3 = 2 := by
      have hr : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hr with h | h | h
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exact Or.inl h
      · exact Or.inr h
    rcases hb3 with hb1 | hb2
    · refine Or.inr ⟨(⟨8, -1⟩ : Z58), ?_, ?_⟩
      · decide
      · intro z hz
        refine dvd_scale_two_of_inIdeal_norm hb (by omega) ?_ hz (Or.inl (by decide))
        apply Int.dvd_of_emod_eq_zero
        show (8 - b * (-1)) % 3 = 0
        rw [show 8 - b * (-1) = 8 + b by grind, Int.add_emod, hb1]; decide
    · refine Or.inr ⟨(⟨8, 1⟩ : Z58), ?_, ?_⟩
      · decide
      · intro z hz
        refine dvd_scale_two_of_inIdeal_norm hb (by omega) ?_ hz (Or.inl (by decide))
        apply Int.dvd_of_emod_eq_zero
        show (8 - b * 1) % 3 = 0
        rw [show 8 - b * 1 = 8 - b by omega, Int.sub_emod, hb2]; decide
  · -- a = 4 : 4 ∣ b² - 58, but b² ≡ 0,1 (mod 4) and 58 ≡ 2 (mod 4)
    exfalso
    have hsq0 : (b * b) % 4 = 58 % 4 := emod_eq_of_dvd_sub hb
    have hsq : (b * b) % 4 = 2 := by rw [hsq0]; decide
    have h4 := sq_mod4 b
    omega
  · -- a = 5 : 5 ∣ b² - 58, but b² ≡ 0,1,4 (mod 5) and 58 ≡ 3 (mod 5)
    exfalso
    have hsq0 : (b * b) % 5 = 58 % 5 := emod_eq_of_dvd_sub hb
    have hsq : (b * b) % 5 = 3 := by rw [hsq0]; decide
    have h5 := sq_mod5 b
    omega
  · -- a = 6
    have hsq0 : (b * b) % 6 = 58 % 6 := emod_eq_of_dvd_sub hb
    have hsq : (b * b) % 6 = 4 := by rw [hsq0]; decide
    have hb6 : b % 6 = 2 ∨ b % 6 = 4 := by
      have hr : b % 6 = 0 ∨ b % 6 = 1 ∨ b % 6 = 2 ∨ b % 6 = 3 ∨ b % 6 = 4 ∨ b % 6 = 5 := by omega
      rcases hr with h | h | h | h | h | h
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exact Or.inl h
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exact Or.inr h
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
    rcases hb6 with hb2 | hb4
    · refine Or.inl ⟨(⟨8, 1⟩ : Z58), ?_, ?_⟩
      · decide
      · intro z hz
        refine dvd_of_inIdeal_norm hb (by omega) ?_ hz (Or.inl (by decide))
        apply Int.dvd_of_emod_eq_zero
        show (8 - b * 1) % 6 = 0
        rw [show 8 - b * 1 = 8 - b by omega, Int.sub_emod, hb2]; decide
    · refine Or.inl ⟨(⟨8, -1⟩ : Z58), ?_, ?_⟩
      · decide
      · intro z hz
        refine dvd_of_inIdeal_norm hb (by omega) ?_ hz (Or.inl (by decide))
        apply Int.dvd_of_emod_eq_zero
        show (8 - b * (-1)) % 6 = 0
        rw [show 8 - b * (-1) = 8 + b by grind, Int.add_emod, hb4]; decide
  · -- a = 7
    have hsq0 : (b * b) % 7 = 58 % 7 := emod_eq_of_dvd_sub hb
    have hsq : (b * b) % 7 = 2 := by rw [hsq0]; decide
    have hb7 : b % 7 = 3 ∨ b % 7 = 4 := by
      have hr : b % 7 = 0 ∨ b % 7 = 1 ∨ b % 7 = 2 ∨ b % 7 = 3 ∨ b % 7 = 4 ∨ b % 7 = 5 ∨ b % 7 = 6 := by omega
      rcases hr with h | h | h | h | h | h | h
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
      · exfalso; rw [Int.mul_emod, h] at hsq; exact absurd hsq (by decide)
    rcases hb7 with hb3 | hb4
    · refine Or.inl ⟨(⟨15, -2⟩ : Z58), ?_, ?_⟩
      · decide
      · intro z hz
        refine dvd_of_inIdeal_norm hb (by omega) ?_ hz (Or.inr (by decide))
        apply Int.dvd_of_emod_eq_zero
        show (15 - b * (-2)) % 7 = 0
        rw [show 15 - b * (-2) = 15 + 2 * b by grind, Int.add_emod, Int.mul_emod, hb3]; decide
    · refine Or.inl ⟨(⟨15, 2⟩ : Z58), ?_, ?_⟩
      · decide
      · intro z hz
        refine dvd_of_inIdeal_norm hb (by omega) ?_ hz (Or.inr (by decide))
        apply Int.dvd_of_emod_eq_zero
        show (15 - b * 2) % 7 = 0
        rw [show 15 - b * 2 = 15 - 2 * b by omega, Int.sub_emod, Int.mul_emod, hb4]; decide

/-! ### Smallness for `a ≥ 8` -/

theorem inIdeal_small58 : ∀ a : Nat, 8 ≤ a → ∀ b : Int, (a : Int) ∣ (b * b - 58) → ∀ r : Int,
    (a : Int) ∣ (b - r) → 2 * r.natAbs ≤ a → ∀ q : Int, r * r - 58 = (a : Int) * q →
      0 < q.natAbs ∧ q.natAbs < a := by
  intro a ha b _hb r _hbr hrle q hq
  have hr_lt : r.natAbs < a := by omega
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, Int.mul_zero] at hq; exact sq_ne_58 r (by omega)
  have hqpos : 0 < q.natAbs := Nat.pos_of_ne_zero (by intro h; exact hq_ne (Int.natAbs_eq_zero.mp h))
  refine ⟨hqpos, ?_⟩
  have h1 : a * q.natAbs = (r * r - 58).natAbs := by
    have h := congrArg Int.natAbs hq
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    exact h.symm
  have h64 : 64 ≤ a * a := by
    have h := Nat.mul_le_mul ha ha
    omega
  have hlt : a * q.natAbs < a * a := by
    rw [h1]
    by_cases hcase : r * r ≤ 58
    · have hna : ((r * r - 58).natAbs : Int) = 58 - r * r := by
        rw [Int.ofNat_natAbs_of_nonpos (by omega : r * r - 58 ≤ 0)]; omega
      have hr2 : 0 ≤ r * r := by
        have h := Int.natAbs_mul_self (a := r); omega
      have h : ((r * r - 58).natAbs : Int) < ((a * a : Nat) : Int) := by omega
      exact Int.ofNat_lt.mp h
    · have hna : ((r * r - 58).natAbs : Int) = r * r - 58 := by
        rw [Int.natAbs_of_nonneg (by omega : 0 ≤ r * r - 58)]
      have hr2lt : r * r < ((a * a : Nat) : Int) := by
        have h := Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt hr_lt) hr_lt (by omega : 0 < a)
        have h2 : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := Int.natAbs_mul_self
        have h3 : ((a * a : Nat) : Int) = (a : Int) * (a : Int) := by simp
        omega
      have h : ((r * r - 58).natAbs : Int) < ((a * a : Nat) : Int) := by omega
      exact Int.ofNat_lt.mp h
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- **Class-number-2 ideal reduction at `D = 58`**: for every `a ≥ 1` and
    `X` with `a ∣ X² - 58`, there is `π ∈ Z[√58]` with `|N π| = a` dividing
    every `z ∈ I(a, X)`, or `|N π| = 2a` dividing `2z` for every `z ∈ I(a, X)`. -/
theorem inIdeal_gen58 : ∀ (a : Nat), 0 < a → ∀ b : Int, (a : Int) ∣ (b * b - 58) →
    (∃ π : Z58, (Zs.norm π).natAbs = a ∧ ∀ z : Z58, InIdeal 58 a b z → Zs.Dvd π z) ∨
    (∃ π : Z58, (Zs.norm π).natAbs = 2 * a ∧
      ∀ z : Z58, InIdeal 58 a b z → Zs.Dvd π (Zs.scale 2 z)) :=
  inIdeal_gen 58 8 inIdeal_base58 inIdeal_small58


/-! ## Part 4: Extraction of the descent relation for norm `±29 a³` -/

/-- `(A·d) ∣ g` gives `A ∣ e` from `n q = d e` and `(A·d) ∣ n`. -/
private theorem dvd_of_scaled {A d e n q : Int} (hd : 0 < d)
    (h : n * q = d * e) (hn : (A * d) ∣ n) : (A : Int) ∣ e := by
  rcases hn with ⟨t, ht⟩
  have h1 : d * (A * t * q) = d * e := by rw [← h, ht]; grind
  have h2 : A * t * q = e := Int.eq_of_mul_eq_mul_left (by omega : d ≠ 0) h1
  refine ⟨t * q, ?_⟩
  rw [← h2]; grind

/-- Norm bookkeeping for the factorization `scale m β = ρ γ`:
    `m · N(β) · (conj ρ).b = N(ρ) · (γ conj β).b`. -/
private theorem factor_scale_b {m : Int} {ρ γ β : Z58} (h : Zs.scale m β = ρ * γ) :
    m * Zs.norm β * (Zs.conj ρ).b = Zs.norm ρ * (γ * Zs.conj β).b := by
  have h1 : Zs.conj ρ * (Zs.scale m β * Zs.conj β) = Zs.conj ρ * ((ρ * γ) * Zs.conj β) := by
    rw [h]
  have h2 : Zs.conj ρ * (Zs.scale m β * Zs.conj β) = Zs.scale (m * Zs.norm β) (Zs.conj ρ) := by
    rw [Zs.scale_mul_left, Zs.mul_conj, Zs.scale_scale, Zs.scale_mul_right, Zs.mul_one]
  have h3 : Zs.conj ρ * ((ρ * γ) * Zs.conj β) = Zs.scale (Zs.norm ρ) (γ * Zs.conj β) := by
    calc Zs.conj ρ * ((ρ * γ) * Zs.conj β)
        = (Zs.conj ρ * ρ) * (γ * Zs.conj β) := by zring
      _ = Zs.scale (Zs.norm ρ) 1 * (γ * Zs.conj β) := by rw [Zs.conj_mul_self]
      _ = Zs.scale (Zs.norm ρ) (γ * Zs.conj β) := by rw [Zs.scale_mul_left, Zs.one_mul]
  have hb := congrArg Zs.b h1
  rw [h2, h3] at hb
  simpa only [Zs.scale] using hb

/-- One extraction step: if `scale m β = ρ γ` with `N(ρ) = ±m d` and `(A d) ∣ N(β)`,
    then `γ ∈ I(A, X)` (using `A | β.b k → A | k`). -/
private theorem inIdeal_of_scaled_factor {A : Nat} {X : Int} {m d : Int} {ρ γ β : Z58}
    (hd : 0 < d) (hm : m ≠ 0)
    (hβin : InIdeal 58 A X β)
    (hρ : Zs.scale m β = ρ * γ)
    (hρnorm : Zs.norm ρ = m * d ∨ Zs.norm ρ = -(m * d))
    (hAd : (A : Int) * d ∣ Zs.norm β)
    (hcancel : ∀ k : Int, (A : Int) ∣ β.b * k → (A : Int) ∣ k) :
    InIdeal 58 A X γ := by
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

/-- `A²` and `A³` both divide `N(β) = ±29 A³`. -/
private theorem normβ_div (A : Nat) (β : Z58)
    (hβnorm : Zs.norm β = 29 * (A : Int) ^ 3 ∨ Zs.norm β = -(29 * (A : Int) ^ 3)) :
    ((A : Int) * (A : Int)) ∣ Zs.norm β ∧
      ((A : Int) * ((A : Int) * (A : Int))) ∣ Zs.norm β := by
  constructor
  · rcases hβnorm with h | h
    · refine ⟨29 * (A : Int), ?_⟩; rw [h]; grind
    · refine ⟨-29 * (A : Int), ?_⟩; rw [h]; grind
  · rcases hβnorm with h | h
    · refine ⟨29, ?_⟩; rw [h]; grind
    · refine ⟨-29, ?_⟩; rw [h]; grind

/-- **Extraction lemma**: if `β ∈ I(A, X)`, `N(β) = ±29 A³` and the coordinates of
    `β` are coprime, then `4 β = π³ √58 u` for some `π ∈ Z[√58]` and unit
    `u` (`N(u) = ±1`). -/
theorem extract29 (A : Nat) (hA : 0 < A) (X : Int) (hI : (A : Int) ∣ (X * X - 58))
    (β : Z58) (hβin : InIdeal 58 A X β)
    (hβnorm : Zs.norm β = 29 * (A : Int) ^ 3 ∨ Zs.norm β = -(29 * (A : Int) ^ 3))
    (hcop : ∃ u v : Int, u * β.b + v * β.a = 1) :
    ∃ (u π : Z58), (Zs.norm u = 1 ∨ Zs.norm u = -1) ∧
      Zs.scale 4 β = π ^ 3 * sqrt58 * u := by
  have hA_ne0 : (A : Int) ≠ 0 := by omega
  have hdvd_cancel : ∀ k : Int, (A : Int) ∣ β.b * k → (A : Int) ∣ k := by
    intro k hk
    rcases hcop with ⟨u0, v0, huv⟩
    rcases hβin with ⟨m, hm⟩
    have hpa : β.a = X * β.b + (A : Int) * m := by omega
    rcases hk with ⟨t, ht⟩
    refine ⟨(u0 + v0 * X) * t + v0 * m * k, ?_⟩
    grind
  rcases inIdeal_gen58 A hA X hI with ⟨π, hπabs, hdiv⟩ | ⟨π, hπabs, hdiv⟩
  · -- Case 1: `|N π| = A`
    exfalso
    have hπsign : Zs.norm π = (A : Int) ∨ Zs.norm π = -(A : Int) := by
      rcases Int.natAbs_eq (Zs.norm π) with h | h
      · left; rw [h, hπabs]
      · right; rw [h, hπabs]
    rcases hdiv β hβin with ⟨β1, hβ1⟩
    have hβ1in : InIdeal 58 A X β1 :=
      inIdeal_of_scaled_factor (A := A) (X := X) (m := 1) (d := (A : Int)) (ρ := π) (γ := β1)
        (β := β) (by omega) (by decide) hβin
        (by rw [Zs.scale_one]; exact hβ1)
        (by rcases hπsign with h | h
            · left; simpa using h
            · right; simpa using h)
        (normβ_div A β hβnorm).1 hdvd_cancel
    rcases hdiv β1 hβ1in with ⟨β2, hβ2⟩
    have hπsqnorm : Zs.norm (π * π) = (A : Int) * (A : Int) := by
      rw [Zs.norm_mul]
      rcases hπsign with h | h <;> rw [h] <;> grind
    have hβ2in : InIdeal 58 A X β2 :=
      inIdeal_of_scaled_factor (A := A) (X := X) (m := 1) (d := (A : Int) * (A : Int))
        (ρ := π * π) (γ := β2) (β := β) (by
          have h := Nat.mul_pos hA hA
          have h' : ((A * A : Nat) : Int) = (A : Int) * (A : Int) := by push_cast; rfl
          rw [← h']; exact_mod_cast h)
        (by decide) hβin
        (by rw [Zs.scale_one, hβ1, hβ2]; zring)
        (by left; rw [hπsqnorm, Int.one_mul])
        (normβ_div A β hβnorm).2 hdvd_cancel
    rcases hdiv β2 hβ2in with ⟨β3, hβ3⟩
    have hβeq : β = π * (π * (π * β3)) := by rw [hβ1, hβ2, hβ3]
    have hnorm3 : Zs.norm β3 = 29 ∨ Zs.norm β3 = -29 := by
      have h1 := congrArg Zs.norm hβeq
      rw [Zs.norm_mul, Zs.norm_mul, Zs.norm_mul] at h1
      have hA3ne0 : (A : Int) * (A : Int) * (A : Int) ≠ 0 := by
        exact Int.mul_ne_zero (Int.mul_ne_zero hA_ne0 hA_ne0) hA_ne0
      rcases hβnorm with hbn | hbn <;> rw [hbn] at h1
      · rcases hπsign with hp | hn
        · rw [hp] at h1
          left
          refine Int.eq_of_mul_eq_mul_left hA3ne0 ?_
          grind
        · rw [hn] at h1
          right
          refine Int.eq_of_mul_eq_mul_left hA3ne0 ?_
          grind
      · rcases hπsign with hp | hn
        · rw [hp] at h1
          right
          refine Int.eq_of_mul_eq_mul_left hA3ne0 ?_
          grind
        · rw [hn] at h1
          left
          refine Int.eq_of_mul_eq_mul_left hA3ne0 ?_
          grind
    rcases hnorm3 with h3 | h3
    · exact (norm_ne_pm_29 β3).1 h3
    · exact (norm_ne_pm_29 β3).2 h3
  · -- Case 2: `|N π| = 2A`
    have hπsign : Zs.norm π = 2 * (A : Int) ∨ Zs.norm π = -(2 * (A : Int)) := by
      rcases Int.natAbs_eq (Zs.norm π) with h | h
      · left; rw [h, hπabs]; omega
      · right; rw [h, hπabs]; omega
    rcases hdiv β hβin with ⟨β1, hβ1⟩
    have hβ1in : InIdeal 58 A X β1 :=
      inIdeal_of_scaled_factor (A := A) (X := X) (m := 2) (d := (A : Int)) (ρ := π) (γ := β1)
        (β := β) (by omega) (by decide) hβin hβ1
        (by rcases hπsign with h | h
            · left; simpa using h
            · right; simpa using h)
        (normβ_div A β hβnorm).1 hdvd_cancel
    rcases hdiv β1 hβ1in with ⟨β2, hβ2⟩
    have hπsqnorm : Zs.norm (π * π) = 4 * ((A : Int) * (A : Int)) := by
      rw [Zs.norm_mul]
      rcases hπsign with h | h <;> rw [h] <;> grind
    have h4β : Zs.scale 4 β = (π * π) * β2 := by
      calc Zs.scale 4 β = Zs.scale 2 (Zs.scale 2 β) := by rw [Zs.scale_scale]; congr 1
        _ = Zs.scale 2 (π * β1) := by rw [hβ1]
        _ = π * Zs.scale 2 β1 := by rw [Zs.scale_mul_right]
        _ = π * (π * β2) := by rw [hβ2]
        _ = (π * π) * β2 := by zring
    have hβ2in : InIdeal 58 A X β2 :=
      inIdeal_of_scaled_factor (A := A) (X := X) (m := 4) (d := (A : Int) * (A : Int))
        (ρ := π * π) (γ := β2) (β := β) (by
          have h := Nat.mul_pos hA hA
          have h' : ((A * A : Nat) : Int) = (A : Int) * (A : Int) := by push_cast; rfl
          rw [← h']; exact_mod_cast h)
        (by decide) hβin h4β
        (by left; exact hπsqnorm)
        (normβ_div A β hβnorm).2 hdvd_cancel
    rcases hdiv β2 hβ2in with ⟨β3, hβ3⟩
    have h8β : Zs.scale 8 β = π ^ 3 * β3 := by
      calc Zs.scale 8 β = Zs.scale 2 (Zs.scale 4 β) := by rw [Zs.scale_scale]; congr 1
        _ = Zs.scale 2 ((π * π) * β2) := by rw [h4β]
        _ = (π * π) * Zs.scale 2 β2 := by rw [Zs.scale_mul_right]
        _ = (π * π) * (π * β3) := by rw [hβ3]
        _ = π ^ 3 * β3 := by rw [Zs.cube_eq]; zring
    have hfac8 : (8 : Int) * (A : Int) * (A : Int) * (A : Int) ≠ 0 := by
      exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (by decide) hA_ne0) hA_ne0) hA_ne0
    have hnorm3 : Zs.norm β3 = 232 ∨ Zs.norm β3 = -232 := by
      have h1 := congrArg Zs.norm h8β
      rw [Zs.norm_scale, Zs.norm_mul, Zs.norm_cube] at h1
      rcases hβnorm with hbn | hbn <;> rw [hbn] at h1
      · rcases hπsign with hp | hn
        · rw [hp] at h1
          left
          refine Int.eq_of_mul_eq_mul_left hfac8 ?_
          grind
        · rw [hn] at h1
          right
          refine Int.eq_of_mul_eq_mul_left hfac8 ?_
          grind
      · rcases hπsign with hp | hn
        · rw [hp] at h1
          right
          refine Int.eq_of_mul_eq_mul_left hfac8 ?_
          grind
        · rw [hn] at h1
          left
          refine Int.eq_of_mul_eq_mul_left hfac8 ?_
          grind
    rcases split_232 β3 hnorm3 with ⟨β4, hβ3eq, hnorm4⟩
    rcases split_58 β4 hnorm4 with ⟨u, hβ4eq, hnormu⟩
    have h4β' : Zs.scale 4 β = π ^ 3 * β4 := by
      apply Zs.scale_cancel (by decide : (2 : Int) ≠ 0)
      calc Zs.scale 2 (Zs.scale 4 β) = Zs.scale 8 β := by rw [Zs.scale_scale]; congr 1
        _ = π ^ 3 * β3 := h8β
        _ = π ^ 3 * Zs.scale 2 β4 := by rw [hβ3eq]
        _ = Zs.scale 2 (π ^ 3 * β4) := by rw [Zs.scale_mul_right]
    refine ⟨u, π, hnormu, ?_⟩
    rw [h4β', hβ4eq]
    zring


/-! ## Part 5: Unit descent modulo cubes in `Z[√58]` -/

open QR.Zs

inductive UnitCoset where
  | one
  | eps
  | eps2
  deriving DecidableEq

/-- The three coset representatives `1, ε, ε²`. -/
def UnitCoset.toZ58 : UnitCoset → Z58
  | .one => 1
  | .eps => eps58
  | .eps2 => eps58 * eps58

private theorem unit_abs_eq {u : Z58} (hu : norm u = 1 ∨ norm u = -1) :
    u.a * u.a = 58 * (u.b * u.b) + 1 ∨ u.a * u.a = 58 * (u.b * u.b) - 1 := by
  unfold norm at hu
  rcases hu with h | h
  · left; omega
  · right; omega

private theorem unit_b_zero {u : Z58} (hu : norm u = 1 ∨ norm u = -1) (hb : u.b = 0) :
    u = 1 ∨ u = -1 := by
  have h := unit_abs_eq hu
  rw [hb] at h
  have hsq : u.a * u.a = 1 := by
    rcases h with h | h
    · simpa using h
    · have : 0 ≤ u.a * u.a := by
        have := Int.natAbs_mul_self (a := u.a); omega
      omega
  have ha1 : u.a.natAbs * u.a.natAbs = 1 := by
    have : ((u.a.natAbs * u.a.natAbs : Nat) : Int) = u.a * u.a := Int.natAbs_mul_self
    omega
  have ha : u.a.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right ha1
  have hcases : u.a = 1 ∨ u.a = -1 := by omega
  rcases hcases with h1 | h1
  · left; ext <;> simp only [OfNat.ofNat, Zs.one, h1, hb]
  · right; ext <;> simp only [Neg.neg, Zs.neg, OfNat.ofNat, Zs.one, h1, hb]; rfl

/-- Descent inequality for the fundamental unit `ε = 99 + 13√58`:
    `|13 u.a - 99 u.b| < u.b` for `u.a, u.b > 0` and `N(u) = ±1`. -/
private theorem unit_pos_descent {u : Z58} (hu : norm u = 1 ∨ norm u = -1)
    (ha : 0 < u.a) (hb : 0 < u.b) :
    ((u * epsInv58).b).natAbs < u.b.natAbs := by
  have hsq := unit_abs_eq hu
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

private theorem unit_mod_cubes_aux : ∀ (B : Nat) (u : Z58), u.b.natAbs = B →
    (norm u = 1 ∨ norm u = -1) →
    ∃ (c : UnitCoset) (w : Z58), u = c.toZ58 * w ^ 3 := by
  intro B; induction B using Nat.strongRecOn with
  | ind B ih =>
    intro u hB hu
    by_cases hb0 : u.b = 0
    · rcases unit_b_zero hu hb0 with rfl | rfl
      · exact ⟨.one, 1, by simp only [UnitCoset.toZ58, cube_eq]; z58⟩
      · exact ⟨.one, -1, by simp only [UnitCoset.toZ58, cube_eq]; z58⟩
    · by_cases ha_neg : u.a < 0
      · have hneg_u : norm (-u) = 1 ∨ norm (-u) = -1 := by rwa [norm_neg]
        have hneg_b : (-u).b.natAbs = B := by
          have : (-u).b = -u.b := rfl
          rw [this, Int.natAbs_neg, hB]
        by_cases hb_pos : 0 < (-u).b
        · have hlt : ((-u) * epsInv58).b.natAbs < B := by
            rw [← hneg_b]; exact unit_pos_descent hneg_u (by show 0 < -u.a; omega) hb_pos
          have hn' : norm ((-u) * epsInv58) = 1 ∨ norm ((-u) * epsInv58) = -1 := by
            rw [norm_mul, norm_epsInv58]
            rcases hneg_u with h | h <;> rw [h] <;> decide
          rcases ih _ hlt ((-u) * epsInv58) rfl hn' with ⟨c, w, hw⟩
          have hu_eq : u = -(eps58 * ((-u) * epsInv58)) := by
            calc u = -(-u) := by z58
              _ = -((-u) * (epsInv58 * eps58)) := by rw [epsInv58_mul, mul_one]
              _ = -(eps58 * ((-u) * epsInv58)) := by z58
          rw [hu_eq, hw]
          cases c with
          | one => exact ⟨.eps, -w, by simp [UnitCoset.toZ58, neg_cube]; z58⟩
          | eps => exact ⟨.eps2, -w, by simp [UnitCoset.toZ58, neg_cube]; z58⟩
          | eps2 =>
            refine ⟨.one, -(eps58 * w), ?_⟩
            simp only [UnitCoset.toZ58, cube_eq]; z58
        · have hb_neg : 0 < u.b := by show 0 < u.b; have : (-u).b = -u.b := rfl; omega
          have hconj_u : norm (conj (-u)) = 1 ∨ norm (conj (-u)) = -1 := by rwa [norm_conj]
          have hcb_eq : (conj (-u)).b = u.b := by
            change -(-u.b) = u.b; omega
          have hlt : (conj (-u) * epsInv58).b.natAbs < B := by
            have hcb : (conj (-u)).b.natAbs = B := by rw [hcb_eq, hB]
            rw [← hcb]
            exact unit_pos_descent hconj_u (by show 0 < -u.a; omega) (by rw [hcb_eq]; exact hb_neg)
          have hn' : norm (conj (-u) * epsInv58) = 1 ∨ norm (conj (-u) * epsInv58) = -1 := by
            rw [norm_mul, norm_epsInv58]
            rcases hconj_u with h | h <;> rw [h] <;> decide
          rcases ih _ hlt (conj (-u) * epsInv58) rfl hn' with ⟨c, w, hw⟩
          have hcu : conj (-u) = eps58 * (c.toZ58 * w ^ 3) := by
            calc conj (-u) = conj (-u) * (epsInv58 * eps58) := by rw [epsInv58_mul, mul_one]
              _ = eps58 * (conj (-u) * epsInv58) := by z58
              _ = eps58 * (c.toZ58 * w ^ 3) := by rw [hw]
          have hu_eq : u = -(conj (eps58 * (c.toZ58 * w ^ 3))) := by
            have h1 := congrArg conj hcu
            rw [conj_conj] at h1
            calc u = -(-u) := by z58
              _ = -(conj (eps58 * (c.toZ58 * w ^ 3))) := by rw [h1]
          rw [hu_eq]
          cases c with
          | one =>
            refine ⟨.eps2, epsInv58 * conj w, ?_⟩
            simp only [UnitCoset.toZ58, cube_eq, conj_mul, conj_eps58]
            z58
          | eps =>
            refine ⟨.eps, -(epsInv58 * conj w), ?_⟩
            simp only [UnitCoset.toZ58, cube_eq, conj_mul, conj_eps58]
            z58
          | eps2 =>
            refine ⟨.one, epsInv58 * conj w, ?_⟩
            simp only [UnitCoset.toZ58, cube_eq, conj_mul, conj_eps58]
            z58
      · have ha_pos : 0 < u.a := by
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
        · have hlt : (u * epsInv58).b.natAbs < B := by
            rw [← hB]; exact unit_pos_descent hu ha_pos hb_pos
          have hn' : norm (u * epsInv58) = 1 ∨ norm (u * epsInv58) = -1 := by
            rw [norm_mul, norm_epsInv58]
            rcases hu with h | h <;> rw [h] <;> decide
          rcases ih _ hlt (u * epsInv58) rfl hn' with ⟨c, w, hw⟩
          have hu_eq : u = eps58 * (u * epsInv58) := by
            calc u = u * (epsInv58 * eps58) := by rw [epsInv58_mul, mul_one]
              _ = eps58 * (u * epsInv58) := by z58
          rw [hu_eq, hw]
          cases c with
          | one => exact ⟨.eps, w, by simp [UnitCoset.toZ58]; z58⟩
          | eps => exact ⟨.eps2, w, by simp [UnitCoset.toZ58]; z58⟩
          | eps2 =>
            refine ⟨.one, eps58 * w, ?_⟩
            simp only [UnitCoset.toZ58, cube_eq]; z58
        · have hb_neg : 0 < (conj u).b := by show 0 < -u.b; omega
          have hconj_u : norm (conj u) = 1 ∨ norm (conj u) = -1 := by rwa [norm_conj]
          have hcb : (conj u).b.natAbs = B := by
            show (-u.b).natAbs = B; rw [Int.natAbs_neg, hB]
          have hlt : (conj u * epsInv58).b.natAbs < B := by
            rw [← hcb]; exact unit_pos_descent hconj_u ha_pos hb_neg
          have hn' : norm (conj u * epsInv58) = 1 ∨ norm (conj u * epsInv58) = -1 := by
            rw [norm_mul, norm_epsInv58]
            rcases hconj_u with h | h <;> rw [h] <;> decide
          rcases ih _ hlt (conj u * epsInv58) rfl hn' with ⟨c, w, hw⟩
          have hcu : conj u = eps58 * (c.toZ58 * w ^ 3) := by
            calc conj u = conj u * (epsInv58 * eps58) := by rw [epsInv58_mul, mul_one]
              _ = eps58 * (conj u * epsInv58) := by z58
              _ = eps58 * (c.toZ58 * w ^ 3) := by rw [hw]
          have hu_eq : u = conj (eps58 * (c.toZ58 * w ^ 3)) := by
            have h1 := congrArg conj hcu; rw [conj_conj] at h1; exact h1
          rw [hu_eq]
          cases c with
          | one =>
            refine ⟨.eps2, -(epsInv58 * conj w), ?_⟩
            simp only [UnitCoset.toZ58, cube_eq, conj_mul, conj_eps58]
            z58
          | eps =>
            refine ⟨.eps, epsInv58 * conj w, ?_⟩
            simp only [UnitCoset.toZ58, cube_eq, conj_mul, conj_eps58]
            z58
          | eps2 =>
            refine ⟨.one, -(epsInv58 * conj w), ?_⟩
            simp only [UnitCoset.toZ58, cube_eq, conj_mul, conj_eps58]
            z58

/-- Every unit of `Z[√58]` is a cube times one of `1, ε, ε²`. -/
theorem unit_mod_cubes58 (u : Z58) (hu : norm u = 1 ∨ norm u = -1) :
    ∃ (c : UnitCoset) (w : Z58), u = c.toZ58 * w ^ 3 :=
  unit_mod_cubes_aux u.b.natAbs u rfl hu


/-! ## Part 6: The mod-9 obstruction, peeling and the branch-killing lemma -/

/-! ### The direct-form coefficient `V` modulo 9 -/

/-- The `√58`-coefficient of `K · (x + y√58)³` for `K = C + E√58`. -/
private def V58 (C E x y : Int) : Int :=
  E * (x * x * x + 174 * (x * (y * y))) + C * (3 * ((x * x) * y) + 58 * (y * y * y))

private theorem v58_dep (C E x y : Int) :
    V58 C E x y % 9 = V58 (C % 9) (E % 9) (x % 9) (y % 9) % 9 := by
  unfold V58
  simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]

/-- The ten residue classes `(C mod 9, E mod 9)` arising from `√58 · c · δ_s`. -/
private def Good58 (C E : Int) : Prop :=
  (C % 9 = 4 ∧ E % 9 = 2) ∨ (C % 9 = 4 ∧ E % 9 = 7) ∨ (C % 9 = 5 ∧ E % 9 = 7) ∨
  (C % 9 = 2 ∧ E % 9 = 1) ∨ (C % 9 = 2 ∧ E % 9 = 8) ∨ (C % 9 = 7 ∧ E % 9 = 8) ∨
  (C % 9 = 2 ∧ E % 9 = 6) ∨ (C % 9 = 6 ∧ E % 9 = 1) ∨ (C % 9 = 6 ∧ E % 9 = 8) ∨
  (C % 9 = 7 ∧ E % 9 = 6)

private theorem v58_class_ok (c e : Int)
    (h : (c = 4 ∧ e = 2) ∨ (c = 4 ∧ e = 7) ∨ (c = 5 ∧ e = 7) ∨
      (c = 2 ∧ e = 1) ∨ (c = 2 ∧ e = 8) ∨ (c = 7 ∧ e = 8) ∨
      (c = 2 ∧ e = 6) ∨ (c = 6 ∧ e = 1) ∨ (c = 6 ∧ e = 8) ∨ (c = 7 ∧ e = 6)) :
    ∀ u v : Fin 9, V58 c e (u.val : Int) (v.val : Int) % 9 ≠ 4 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Every direct-form coefficient in the ten classes avoids `4` modulo `9`. -/
private theorem v58_not_four (C E x y : Int) (h : Good58 C E) :
    V58 C E x y % 9 ≠ 4 := by
  unfold Good58 at h
  rw [v58_dep]
  have hx0 : 0 ≤ x % 9 := Int.emod_nonneg x (by decide)
  have hx1 : x % 9 < 9 := Int.emod_lt_of_pos x (by decide)
  have hy0 : 0 ≤ y % 9 := Int.emod_nonneg y (by decide)
  have hy1 : y % 9 < 9 := Int.emod_lt_of_pos y (by decide)
  let u : Fin 9 := ⟨(x % 9).toNat, by omega⟩
  let v : Fin 9 := ⟨(y % 9).toNat, by omega⟩
  have hu : (u.val : Int) = x % 9 := by simp [u]; omega
  have hv : (v.val : Int) = y % 9 := by simp [v]; omega
  have h' := v58_class_ok (C % 9) (E % 9) h u v
  rw [hu, hv] at h'
  exact h'

/-- The `b`-coordinate of `K · γ³` is `V58 K.a K.b γ.a γ.b`. -/
private theorem b_coord_mul_cube (K γ : Z58) :
    (K * γ ^ 3).b = V58 K.a K.b γ.a γ.b := by
  rw [Zs.cube_eq]
  simp only [HMul.hMul, Mul.mul, Zs.mul, V58]
  grind

/-! ### Roots of `X² ≡ 58 (mod s²)` -/

private theorem root_sq_mod {n x : Int} (h : (x * x - 58) % n = 0) :
    ((x % n) * (x % n) - 58) % n = 0 := by
  have hx2 : (x * x) % n = (x % n * (x % n)) % n := Int.mul_emod x x n
  have h1 : (x * x - 58) % n = ((x % n) * (x % n) - 58) % n := by
    calc (x * x - 58) % n = ((x * x) % n - 58 % n) % n := Int.sub_emod (x * x) 58 n
      _ = (((x % n) * (x % n)) % n - 58 % n) % n := by rw [hx2]
      _ = ((x % n) * (x % n) - 58) % n := (Int.sub_emod ((x % n) * (x % n)) 58 n).symm
  rwa [h1] at h

private theorem roots9_check : ∀ r : Fin 9, (((r.val : Int) * r.val - 58) % 9 = 0) →
    r.val = 2 ∨ r.val = 7 := by decide

set_option maxRecDepth 10000 in
private theorem roots81_check : ∀ r : Fin 81, (((r.val : Int) * r.val - 58) % 81 = 0) →
    r.val = 25 ∨ r.val = 56 := by decide

set_option maxRecDepth 10000 in
private theorem roots361_check : ∀ r : Fin 361, (((r.val : Int) * r.val - 58) % 361 = 0) →
    r.val = 151 ∨ r.val = 210 := by decide

set_option maxRecDepth 10000 in
private theorem roots441_check : ∀ r : Fin 441, (((r.val : Int) * r.val - 58) % 441 = 0) →
    r.val = 52 ∨ r.val = 340 ∨ r.val = 101 ∨ r.val = 389 := by decide

private theorem root_mod9 {x : Int} (h : (x * x - 58) % 9 = 0) :
    x % 9 = 2 ∨ x % 9 = 7 := by
  have hrs := root_sq_mod (n := 9) h
  have hx0 : 0 ≤ x % 9 := Int.emod_nonneg x (by decide)
  have hx1 : x % 9 < 9 := Int.emod_lt_of_pos x (by decide)
  let u : Fin 9 := ⟨(x % 9).toNat, by omega⟩
  have hu : (u.val : Int) = x % 9 := by simp [u]; omega
  have hc := roots9_check u (by rw [hu]; exact hrs)
  have hc' : (u.val : Int) = 2 ∨ (u.val : Int) = 7 := by
    rcases hc with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  rw [hu] at hc'
  exact hc'

private theorem root_mod81 {x : Int} (h : (x * x - 58) % 81 = 0) :
    x % 81 = 25 ∨ x % 81 = 56 := by
  have hrs := root_sq_mod (n := 81) h
  have hx0 : 0 ≤ x % 81 := Int.emod_nonneg x (by decide)
  have hx1 : x % 81 < 81 := Int.emod_lt_of_pos x (by decide)
  let u : Fin 81 := ⟨(x % 81).toNat, by omega⟩
  have hu : (u.val : Int) = x % 81 := by simp [u]; omega
  have hc := roots81_check u (by rw [hu]; exact hrs)
  have hc' : (u.val : Int) = 25 ∨ (u.val : Int) = 56 := by
    rcases hc with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  rw [hu] at hc'
  exact hc'

private theorem root_mod361 {x : Int} (h : (x * x - 58) % 361 = 0) :
    x % 361 = 151 ∨ x % 361 = 210 := by
  have hrs := root_sq_mod (n := 361) h
  have hx0 : 0 ≤ x % 361 := Int.emod_nonneg x (by decide)
  have hx1 : x % 361 < 361 := Int.emod_lt_of_pos x (by decide)
  let u : Fin 361 := ⟨(x % 361).toNat, by omega⟩
  have hu : (u.val : Int) = x % 361 := by simp [u]; omega
  have hc := roots361_check u (by rw [hu]; exact hrs)
  have hc' : (u.val : Int) = 151 ∨ (u.val : Int) = 210 := by
    rcases hc with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  rw [hu] at hc'
  exact hc'

private theorem root_mod441 {x : Int} (h : (x * x - 58) % 441 = 0) :
    x % 441 = 52 ∨ x % 441 = 340 ∨ x % 441 = 101 ∨ x % 441 = 389 := by
  have hrs := root_sq_mod (n := 441) h
  have hx0 : 0 ≤ x % 441 := Int.emod_nonneg x (by decide)
  have hx1 : x % 441 < 441 := Int.emod_lt_of_pos x (by decide)
  let u : Fin 441 := ⟨(x % 441).toNat, by omega⟩
  have hu : (u.val : Int) = x % 441 := by simp [u]; omega
  have hc := roots441_check u (by rw [hu]; exact hrs)
  have hc' : (u.val : Int) = 52 ∨ (u.val : Int) = 340 ∨ (u.val : Int) = 101 ∨
      (u.val : Int) = 389 := by
    rcases hc with h | h | h | h
    · left; rw [h]; rfl
    · right; left; rw [h]; rfl
    · right; right; left; rw [h]; rfl
    · right; right; right; rw [h]; rfl
  rw [hu] at hc'
  exact hc'

/-! ### Positivity of `a` -/

private theorem a_pos_of_eq {a c t : Int} (hc : 3 ≤ c)
    (h : 29 ^ 3 * t ^ 2 = a ^ 3 * c + 2) : 0 < a := by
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
      have hc0 : 0 ≤ c := by omega
      have hm := Int.mul_le_mul_of_nonneg_right hneg hc0
      -- a³ * c ≤ (-1) * c
      have hle : a ^ 3 * c + 2 ≤ 0 := by
        have h5 : a ^ 3 * c ≤ -1 * c := hm
        have h6 : -1 * c = -c := by grind
        omega
      omega
    · omega

/-! ### Peeling one split-prime factor `δ` from `β = X + √58` -/

private theorem peel_generic (a : Nat) (X : Int) (s2 : Int) (hs2 : 0 < s2)
    (hXeq : X * X - 58 = 29 * s2 * (a : Int) ^ 3)
    (δ : Z58) (hδnorm : Zs.norm δ = s2 ∨ Zs.norm δ = -s2)
    (hq1 : s2 ∣ (δ.a * X - 58 * δ.b))
    (hq2 : s2 ∣ (δ.a - δ.b * X)) :
    ∃ β' : Z58, (⟨X, 1⟩ : Z58) = δ * β' ∧ InIdeal 58 a X β' ∧
      (Zs.norm β' = 29 * (a : Int) ^ 3 ∨ Zs.norm β' = -(29 * (a : Int) ^ 3)) ∧
      (∃ u v : Int, u * β'.b + v * β'.a = 1) := by
  have hNne : Zs.norm δ ≠ 0 := by rcases hδnorm with h | h <;> rw [h] <;> omega
  have hNdef : Zs.norm δ = δ.a * δ.a - 58 * (δ.b * δ.b) := rfl
  rcases hq1 with ⟨q1, hq1eq⟩
  rcases hq2 with ⟨q2, hq2eq⟩
  have hmain : ∃ p1 p2 : Int, Zs.norm δ * p1 = δ.a * X - 58 * δ.b ∧
      Zs.norm δ * p2 = δ.a - δ.b * X := by
    rcases hδnorm with hN | hN
    · exact ⟨q1, q2, by rw [hN, hq1eq], by rw [hN, hq2eq]⟩
    · refine ⟨-q1, -q2, ?_, ?_⟩
      · rw [hN]; rw [hq1eq]; grind
      · rw [hN]; rw [hq2eq]; grind
  rcases hmain with ⟨p1, p2, hp1, hp2⟩
  have hβeq : (⟨X, 1⟩ : Z58) = δ * (⟨p1, p2⟩ : Z58) := by
    ext
    · apply Int.eq_of_mul_eq_mul_left hNne
      simp only [QR.Zs.mul, HMul.hMul, Mul.mul]
      have h1 : Zs.norm δ * X = Zs.norm δ * (δ.a * p1 + 58 * δ.b * p2) := by
        have h2 : Zs.norm δ * (δ.a * p1 + 58 * δ.b * p2)
            = δ.a * (Zs.norm δ * p1) + 58 * δ.b * (Zs.norm δ * p2) := by grind
        rw [h2, hp1, hp2, hNdef]; grind
      exact h1
    · apply Int.eq_of_mul_eq_mul_left hNne
      simp only [QR.Zs.mul, HMul.hMul, Mul.mul]
      have h1 : Zs.norm δ * 1 = Zs.norm δ * (δ.a * p2 + δ.b * p1) := by
        have h2 : Zs.norm δ * (δ.a * p2 + δ.b * p1)
            = δ.a * (Zs.norm δ * p2) + δ.b * (Zs.norm δ * p1) := by grind
        rw [h2, hp1, hp2, hNdef]; grind
      exact h1
  have hqdiff : Zs.norm δ * (p1 - X * p2) = δ.b * (X * X - 58) := by
    have h1 : Zs.norm δ * (p1 - X * p2) = Zs.norm δ * p1 - X * (Zs.norm δ * p2) := by grind
    rw [h1, hp1, hp2]; grind
  have hI : InIdeal 58 a X (⟨p1, p2⟩ : Z58) := by
    change (a : Int) ∣ (p1 - X * p2)
    rcases hδnorm with hN | hN
    · have hq' : s2 * (p1 - X * p2) = δ.b * (X * X - 58) := by
        have h := hqdiff; rw [hN] at h; exact h
      have hd : p1 - X * p2 = 29 * δ.b * (a : Int) ^ 3 := by
        have h2 : s2 * (p1 - X * p2) = s2 * (29 * δ.b * (a : Int) ^ 3) := by
          rw [hq', hXeq]; grind
        exact Int.eq_of_mul_eq_mul_left (by omega : s2 ≠ 0) h2
      refine ⟨29 * δ.b * (a : Int) * (a : Int), ?_⟩
      rw [hd]; grind
    · have hq' : s2 * (p1 - X * p2) = -(δ.b * (X * X - 58)) := by
        have h := hqdiff; rw [hN] at h; grind
      have hd : p1 - X * p2 = -(29 * δ.b * (a : Int) ^ 3) := by
        have h2 : s2 * (p1 - X * p2) = s2 * (-(29 * δ.b * (a : Int) ^ 3)) := by
          rw [hq', hXeq]; grind
        exact Int.eq_of_mul_eq_mul_left (by omega : s2 ≠ 0) h2
      refine ⟨-(29 * δ.b * (a : Int) * (a : Int)), ?_⟩
      rw [hd]; grind
  have hβnorm : Zs.norm (⟨p1, p2⟩ : Z58) = 29 * (a : Int) ^ 3 ∨
      Zs.norm (⟨p1, p2⟩ : Z58) = -(29 * (a : Int) ^ 3) := by
    have hβnorm0 : Zs.norm (⟨X, 1⟩ : Z58) = X * X - 58 := by unfold Zs.norm; grind
    have hn := congrArg Zs.norm hβeq
    rw [hβnorm0, hXeq, Zs.norm_mul] at hn
    rcases hδnorm with hN | hN
    · left
      rw [hN] at hn
      have h2 : s2 * (29 * (a : Int) ^ 3) = s2 * Zs.norm (⟨p1, p2⟩ : Z58) := by grind
      exact (Int.eq_of_mul_eq_mul_left (by omega : s2 ≠ 0) h2).symm
    · right
      rw [hN] at hn
      have h2 : s2 * (29 * (a : Int) ^ 3) = s2 * (-(Zs.norm (⟨p1, p2⟩ : Z58))) := by grind
      have h3 := Int.eq_of_mul_eq_mul_left (by omega : s2 ≠ 0) h2
      omega
  have hcop : ∃ u v : Int, u * (⟨p1, p2⟩ : Z58).b + v * (⟨p1, p2⟩ : Z58).a = 1 := by
    refine ⟨δ.a, δ.b, ?_⟩
    have hb := congrArg Zs.b hβeq
    simp only [QR.Zs.mul, HMul.hMul, Mul.mul] at hb
    change δ.a * p2 + δ.b * p1 = 1
    exact hb.symm
  exact ⟨(⟨p1, p2⟩ : Z58), hβeq, hI, hβnorm, hcop⟩

/-! ### One branch killed: from one peeled root to the mod-9 contradiction -/

private theorem kill_branch (a : Nat) (ha : 0 < a) (X : Int) (δ β' : Z58)
    (hI : (a : Int) ∣ (X * X - 58))
    (hβeq : (⟨X, 1⟩ : Z58) = δ * β')
    (hβ'in : InIdeal 58 a X β')
    (hβ'norm : Zs.norm β' = 29 * (a : Int) ^ 3 ∨ Zs.norm β' = -(29 * (a : Int) ^ 3))
    (hcop : ∃ u v : Int, u * β'.b + v * β'.a = 1)
    (hgood : ∀ c : UnitCoset,
      Good58 (sqrt58 * c.toZ58 * δ).a (sqrt58 * c.toZ58 * δ).b) : False := by
  rcases extract29 a ha X hI β' hβ'in hβ'norm hcop with ⟨u, π, hnormu, h4⟩
  rcases unit_mod_cubes58 u hnormu with ⟨c, w, hu⟩
  have hK : Zs.scale 4 (⟨X, 1⟩ : Z58) = (sqrt58 * c.toZ58 * δ) * (π * w) ^ 3 := by
    calc Zs.scale 4 (⟨X, 1⟩ : Z58) = Zs.scale 4 (δ * β') := by rw [hβeq]
      _ = δ * Zs.scale 4 β' := by rw [Zs.scale_mul_right]
      _ = δ * (π ^ 3 * sqrt58 * u) := by rw [h4]
      _ = (sqrt58 * c.toZ58 * δ) * (π * w) ^ 3 := by rw [hu, Zs.mul_cube]; z58
  have hb := congrArg Zs.b hK
  have hb4 : (Zs.scale 4 (⟨X, 1⟩ : Z58)).b = 4 := by
    simp only [QR.Zs.scale]; decide
  rw [hb4, b_coord_mul_cube] at hb
  exact (v58_not_four _ _ _ _ (hgood c)) (by rw [← hb]; decide)


/-! ## Part 7: The four endpoint branches and Entry 060 -/

/-- Common setup for a branch `29³ t² = a³ c + 2` with `c = s²`:
    `a > 0`, `X = 841 t` satisfies `X² - 58 = 29 c a³`, `a ∣ X² - 58`, and
    `c ∣ X² - 58`. -/
private theorem branch_setup {a t c : Int} (hc : 3 ≤ c)
    (h : 29 ^ 3 * t ^ 2 = a ^ 3 * c + 2) :
    0 < a ∧ (841 * t) * (841 * t) - 58 = 29 * c * a ^ 3 ∧
      (a : Int) ∣ ((841 * t) * (841 * t) - 58) ∧
      ((841 * t) * (841 * t) - 58) % c = 0 := by
  have ha := a_pos_of_eq hc h
  have htp : t ^ 2 = t * t := by simp [Int.pow_succ, Int.pow_zero]
  have h1 : 24389 * (t * t) = a ^ 3 * c + 2 := by
    have h29 : (29 : Int) ^ 3 = 24389 := by decide
    rw [htp, h29] at h; exact h
  have hXeq : (841 * t) * (841 * t) - 58 = 29 * c * a ^ 3 := by
    have h2 : (841 * t) * (841 * t) = 841 * 841 * (t * t) := by grind
    have h841 : (841 : Int) * 841 = 707281 := by decide
    have h3 : 707281 * (t * t) = 29 * (a ^ 3 * c + 2) := by
      have h4 : (29 : Int) * 24389 = 707281 := by decide
      rw [← h4, ← h1]; grind
    rw [h2, h841, h3]; grind
  refine ⟨ha, hXeq, ?_, ?_⟩
  · refine ⟨29 * c * (a * a), ?_⟩
    rw [hXeq]; grind
  · have : (841 * t) * (841 * t) - 58 = c * (29 * a ^ 3) := by rw [hXeq]; grind
    rw [this]; exact Int.mul_emod_right c _

/-- **Entry 060, branch `(b, s) = (29, 3)`**: `29³ t² = a³ · 3² + 2` has no integer solutions. -/
theorem b29_s3_no_solution (a t : Int) : 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 3 ^ 2 + 2 := by
  intro h
  have h' : 29 ^ 3 * t ^ 2 = a ^ 3 * 9 + 2 := by
    rw [h, show (3 : Int) ^ 2 = 9 by decide]
  rcases branch_setup (c := 9) (by decide) h' with ⟨ha, hXeq, hI, hmod⟩
  let A : Nat := a.natAbs
  have hAint : (A : Int) = a := by dsimp [A]; exact Int.natAbs_of_nonneg (by omega)
  have haA : 0 < A := by dsimp [A]; exact Int.natAbs_pos.mpr (by omega)
  have hXeqA : (841 * t) * (841 * t) - 58 = 29 * 9 * (A : Int) ^ 3 := by rw [hAint]; exact hXeq
  have hIA : (A : Int) ∣ ((841 * t) * (841 * t) - 58) := by rw [hAint]; exact hI
  rcases root_mod9 hmod with hX2 | hX7
  · -- X ≡ 2 (mod 9): δ = 7 - √58
    have hq1 : (9 : Int) ∣ ((⟨7, -1⟩ : Z58).a * (841 * t) - 58 * (⟨7, -1⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (7 * (841 * t) - 58 * (-1)) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX2]; decide
    have hq2 : (9 : Int) ∣ ((⟨7, -1⟩ : Z58).a - (⟨7, -1⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (7 - (-1) * (841 * t)) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX2]; decide
    have hδnorm : Zs.norm (⟨7, -1⟩ : Z58) = 9 ∨ Zs.norm (⟨7, -1⟩ : Z58) = -9 := by decide
    rcases peel_generic A (841 * t) 9 (by decide) hXeqA (⟨7, -1⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨7, -1⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)
  · -- X ≡ 7 (mod 9): δ = 7 + √58
    have hq1 : (9 : Int) ∣ ((⟨7, 1⟩ : Z58).a * (841 * t) - 58 * (⟨7, 1⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (7 * (841 * t) - 58 * 1) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX7]; decide
    have hq2 : (9 : Int) ∣ ((⟨7, 1⟩ : Z58).a - (⟨7, 1⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (7 - 1 * (841 * t)) % 9 = 0
      rw [Int.sub_emod, Int.mul_emod, hX7]; decide
    have hδnorm : Zs.norm (⟨7, 1⟩ : Z58) = 9 ∨ Zs.norm (⟨7, 1⟩ : Z58) = -9 := by decide
    rcases peel_generic A (841 * t) 9 (by decide) hXeqA (⟨7, 1⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨7, 1⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)

/-- **Entry 060, branch `(b, s) = (29, 9)`**: `29³ t² = a³ · 9² + 2` has no integer solutions. -/
theorem b29_s9_no_solution (a t : Int) : 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 9 ^ 2 + 2 := by
  intro h
  have h' : 29 ^ 3 * t ^ 2 = a ^ 3 * 81 + 2 := by
    rw [h, show (9 : Int) ^ 2 = 81 by decide]
  rcases branch_setup (c := 81) (by decide) h' with ⟨ha, hXeq, hI, hmod⟩
  let A : Nat := a.natAbs
  have hAint : (A : Int) = a := by dsimp [A]; exact Int.natAbs_of_nonneg (by omega)
  have haA : 0 < A := by dsimp [A]; exact Int.natAbs_pos.mpr (by omega)
  have hXeqA : (841 * t) * (841 * t) - 58 = 29 * 81 * (A : Int) ^ 3 := by rw [hAint]; exact hXeq
  have hIA : (A : Int) ∣ ((841 * t) * (841 * t) - 58) := by rw [hAint]; exact hI
  rcases root_mod81 hmod with hX25 | hX56
  · -- X ≡ 25 (mod 81): δ = 107 + 14√58
    have hq1 : (81 : Int) ∣ ((⟨107, 14⟩ : Z58).a * (841 * t) - 58 * (⟨107, 14⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (107 * (841 * t) - 58 * 14) % 81 = 0
      rw [Int.sub_emod, Int.mul_emod, hX25]; decide
    have hq2 : (81 : Int) ∣ ((⟨107, 14⟩ : Z58).a - (⟨107, 14⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (107 - 14 * (841 * t)) % 81 = 0
      rw [Int.sub_emod, Int.mul_emod, hX25]; decide
    have hδnorm : Zs.norm (⟨107, 14⟩ : Z58) = 81 ∨ Zs.norm (⟨107, 14⟩ : Z58) = -81 := by decide
    rcases peel_generic A (841 * t) 81 (by decide) hXeqA (⟨107, 14⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨107, 14⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)
  · -- X ≡ 56 (mod 81): δ = 107 - 14√58
    have hq1 : (81 : Int) ∣ ((⟨107, -14⟩ : Z58).a * (841 * t) - 58 * (⟨107, -14⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (107 * (841 * t) - 58 * (-14)) % 81 = 0
      rw [Int.sub_emod, Int.mul_emod, hX56]; decide
    have hq2 : (81 : Int) ∣ ((⟨107, -14⟩ : Z58).a - (⟨107, -14⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (107 - (-14) * (841 * t)) % 81 = 0
      rw [Int.sub_emod, Int.mul_emod, hX56]; decide
    have hδnorm : Zs.norm (⟨107, -14⟩ : Z58) = 81 ∨ Zs.norm (⟨107, -14⟩ : Z58) = -81 := by decide
    rcases peel_generic A (841 * t) 81 (by decide) hXeqA (⟨107, -14⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨107, -14⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)

/-- **Entry 060, branch `(b, s) = (29, 19)`**: `29³ t² = a³ · 19² + 2` has no integer solutions. -/
theorem b29_s19_no_solution (a t : Int) : 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 19 ^ 2 + 2 := by
  intro h
  have h' : 29 ^ 3 * t ^ 2 = a ^ 3 * 361 + 2 := by
    rw [h, show (19 : Int) ^ 2 = 361 by decide]
  rcases branch_setup (c := 361) (by decide) h' with ⟨ha, hXeq, hI, hmod⟩
  let A : Nat := a.natAbs
  have hAint : (A : Int) = a := by dsimp [A]; exact Int.natAbs_of_nonneg (by omega)
  have haA : 0 < A := by dsimp [A]; exact Int.natAbs_pos.mpr (by omega)
  have hXeqA : (841 * t) * (841 * t) - 58 = 29 * 361 * (A : Int) ^ 3 := by rw [hAint]; exact hXeq
  have hIA : (A : Int) ∣ ((841 * t) * (841 * t) - 58) := by rw [hAint]; exact hI
  rcases root_mod361 hmod with hX151 | hX210
  · -- X ≡ 151 (mod 361): δ = 33 + 5√58
    have hq1 : (361 : Int) ∣ ((⟨33, 5⟩ : Z58).a * (841 * t) - 58 * (⟨33, 5⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (33 * (841 * t) - 58 * 5) % 361 = 0
      rw [Int.sub_emod, Int.mul_emod, hX151]; decide
    have hq2 : (361 : Int) ∣ ((⟨33, 5⟩ : Z58).a - (⟨33, 5⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (33 - 5 * (841 * t)) % 361 = 0
      rw [Int.sub_emod, Int.mul_emod, hX151]; decide
    have hδnorm : Zs.norm (⟨33, 5⟩ : Z58) = 361 ∨ Zs.norm (⟨33, 5⟩ : Z58) = -361 := by decide
    rcases peel_generic A (841 * t) 361 (by decide) hXeqA (⟨33, 5⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨33, 5⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)
  · -- X ≡ 210 (mod 361): δ = 33 - 5√58
    have hq1 : (361 : Int) ∣ ((⟨33, -5⟩ : Z58).a * (841 * t) - 58 * (⟨33, -5⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (33 * (841 * t) - 58 * (-5)) % 361 = 0
      rw [Int.sub_emod, Int.mul_emod, hX210]; decide
    have hq2 : (361 : Int) ∣ ((⟨33, -5⟩ : Z58).a - (⟨33, -5⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (33 - (-5) * (841 * t)) % 361 = 0
      rw [Int.sub_emod, Int.mul_emod, hX210]; decide
    have hδnorm : Zs.norm (⟨33, -5⟩ : Z58) = 361 ∨ Zs.norm (⟨33, -5⟩ : Z58) = -361 := by decide
    rcases peel_generic A (841 * t) 361 (by decide) hXeqA (⟨33, -5⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨33, -5⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)

/-- **Entry 060, branch `(b, s) = (29, 21)`**: `29³ t² = a³ · 21² + 2` has no integer solutions. -/
theorem b29_s21_no_solution (a t : Int) : 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 21 ^ 2 + 2 := by
  intro h
  have h' : 29 ^ 3 * t ^ 2 = a ^ 3 * 441 + 2 := by
    rw [h, show (21 : Int) ^ 2 = 441 by decide]
  rcases branch_setup (c := 441) (by decide) h' with ⟨ha, hXeq, hI, hmod⟩
  let A : Nat := a.natAbs
  have hAint : (A : Int) = a := by dsimp [A]; exact Int.natAbs_of_nonneg (by omega)
  have haA : 0 < A := by dsimp [A]; exact Int.natAbs_pos.mpr (by omega)
  have hXeqA : (841 * t) * (841 * t) - 58 = 29 * 441 * (A : Int) ^ 3 := by rw [hAint]; exact hXeq
  have hIA : (A : Int) ∣ ((841 * t) * (841 * t) - 58) := by rw [hAint]; exact hI
  rcases root_mod441 hmod with hX52 | hX340 | hX101 | hX389
  · -- X ≡ 52 (mod 441): δ = 79 + 10√58
    have hq1 : (441 : Int) ∣ ((⟨79, 10⟩ : Z58).a * (841 * t) - 58 * (⟨79, 10⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (79 * (841 * t) - 58 * 10) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX52]; decide
    have hq2 : (441 : Int) ∣ ((⟨79, 10⟩ : Z58).a - (⟨79, 10⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (79 - 10 * (841 * t)) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX52]; decide
    have hδnorm : Zs.norm (⟨79, 10⟩ : Z58) = 441 ∨ Zs.norm (⟨79, 10⟩ : Z58) = -441 := by decide
    rcases peel_generic A (841 * t) 441 (by decide) hXeqA (⟨79, 10⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨79, 10⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)
  · -- X ≡ 340 (mod 441): δ = -37 - 4√58
    have hq1 : (441 : Int) ∣ ((⟨-37, -4⟩ : Z58).a * (841 * t) - 58 * (⟨-37, -4⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (-37 * (841 * t) - 58 * (-4)) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX340]; decide
    have hq2 : (441 : Int) ∣ ((⟨-37, -4⟩ : Z58).a - (⟨-37, -4⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (-37 - (-4) * (841 * t)) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX340]; decide
    have hδnorm : Zs.norm (⟨-37, -4⟩ : Z58) = 441 ∨ Zs.norm (⟨-37, -4⟩ : Z58) = -441 := by decide
    rcases peel_generic A (841 * t) 441 (by decide) hXeqA (⟨-37, -4⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨-37, -4⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)
  · -- X ≡ 101 (mod 441): δ = -37 + 4√58
    have hq1 : (441 : Int) ∣ ((⟨-37, 4⟩ : Z58).a * (841 * t) - 58 * (⟨-37, 4⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (-37 * (841 * t) - 58 * 4) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX101]; decide
    have hq2 : (441 : Int) ∣ ((⟨-37, 4⟩ : Z58).a - (⟨-37, 4⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (-37 - 4 * (841 * t)) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX101]; decide
    have hδnorm : Zs.norm (⟨-37, 4⟩ : Z58) = 441 ∨ Zs.norm (⟨-37, 4⟩ : Z58) = -441 := by decide
    rcases peel_generic A (841 * t) 441 (by decide) hXeqA (⟨-37, 4⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨-37, 4⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)
  · -- X ≡ 389 (mod 441): δ = 79 - 10√58
    have hq1 : (441 : Int) ∣ ((⟨79, -10⟩ : Z58).a * (841 * t) - 58 * (⟨79, -10⟩ : Z58).b) := by
      apply Int.dvd_of_emod_eq_zero
      show (79 * (841 * t) - 58 * (-10)) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX389]; decide
    have hq2 : (441 : Int) ∣ ((⟨79, -10⟩ : Z58).a - (⟨79, -10⟩ : Z58).b * (841 * t)) := by
      apply Int.dvd_of_emod_eq_zero
      show (79 - (-10) * (841 * t)) % 441 = 0
      rw [Int.sub_emod, Int.mul_emod, hX389]; decide
    have hδnorm : Zs.norm (⟨79, -10⟩ : Z58) = 441 ∨ Zs.norm (⟨79, -10⟩ : Z58) = -441 := by decide
    rcases peel_generic A (841 * t) 441 (by decide) hXeqA (⟨79, -10⟩ : Z58) hδnorm hq1 hq2 with
      ⟨β', hβeq, hβ'in, hβ'norm, hcop⟩
    exact kill_branch A haA (841 * t) (⟨79, -10⟩ : Z58) β' hIA hβeq hβ'in hβ'norm hcop
      (by intro c; cases c <;> unfold Good58 <;> decide)

/-! ### Combined theorem and Entry 060 interface -/

/-- The four branches combined: for `s ∈ {3, 9, 19, 21}` there are no integer solutions. -/
theorem b29_small_branches_no_solution (a t : Int) (s : Int)
    (hs : s = 3 ∨ s = 9 ∨ s = 19 ∨ s = 21) :
    29 ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  rcases hs with rfl | rfl | rfl | rfl
  · exact b29_s3_no_solution a t
  · exact b29_s9_no_solution a t
  · exact b29_s19_no_solution a t
  · exact b29_s21_no_solution a t

/-- The set of `(b, s)` pairs killed by Entry 060. -/
def Entry060Kills (b s : Nat) : Prop := b = 29 ∧ (s = 3 ∨ s = 9 ∨ s = 19 ∨ s = 21)

/-- Soundness of `Entry060Kills`: every killed pair has no integer solution of
    `b³ t² = a³ s² + 2`. -/
theorem entry060Kills_sound {b s : Nat} (h : Entry060Kills b s) :
    ∀ a t : Int, (b : Int) ^ 3 * t ^ 2 ≠ a ^ 3 * (s : Int) ^ 2 + 2 := by
  rcases h with ⟨rfl, hs⟩
  intro a t
  rcases hs with rfl | rfl | rfl | rfl
  · simpa using b29_s3_no_solution a t
  · simpa using b29_s9_no_solution a t
  · simpa using b29_s19_no_solution a t
  · simpa using b29_s21_no_solution a t

/-- **Entry 060 aggregate theorem**: all four `b = 29` endpoint branches are empty. -/
theorem entry060_aggregate :
    (∀ a t : Int, 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 3 ^ 2 + 2) ∧
    (∀ a t : Int, 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 9 ^ 2 + 2) ∧
    (∀ a t : Int, 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 19 ^ 2 + 2) ∧
    (∀ a t : Int, 29 ^ 3 * t ^ 2 ≠ a ^ 3 * 21 ^ 2 + 2) :=
  ⟨b29_s3_no_solution, b29_s9_no_solution, b29_s19_no_solution, b29_s21_no_solution⟩

/-- Entry 060 aggregate in the `Entry060Kills` form. -/
theorem entry060_no_solution {b s : Nat} (h : Entry060Kills b s) :
    ∀ a t : Int, (b : Int) ^ 3 * t ^ 2 ≠ a ^ 3 * (s : Int) ^ 2 + 2 :=
  entry060Kills_sound h



end B29DescentBranches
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

namespace SmallEndpointsLe30Complete

/-! ## Legal endpoints and explicit kernel lists -/

/-- Pure-`Nat` squarefree predicate: no divisor square is nontrivial.  For positive
    numbers this is equivalent to Entry 013's prime-square-free condition. -/
def Squarefree (n : Nat) : Prop := ∀ d : Nat, d * d ∣ n → d = 1

/-- The two forced residue classes of Entry 013 for `(a, b)`. -/
def ForcedResidue (a b : Nat) : Prop :=
  (a % 8 = 3 ∧ b % 8 = 5) ∨ (a % 8 = 7 ∧ b % 8 = 1)

/-- The endpoint equation with positive data (the weaker `CubePairData` interface). -/
def CubePairData (a b s t : Nat) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < s ∧ 0 < t ∧ b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2

/-- Entry 013's `CubePairSolution`, restated with zero imports: positive data,
    squarefree coprime kernels, the forced residue classes, and the endpoint equation. -/
def LegalEndpoint (a b s t : Nat) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < s ∧ 0 < t ∧
  Squarefree a ∧ Squarefree b ∧ Nat.gcd a b = 1 ∧
  ForcedResidue a b ∧ b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2

theorem legalEndpoint_to_data {a b s t : Nat} (h : LegalEndpoint a b s t) :
    CubePairData a b s t := by
  rcases h with ⟨ha, hb, hs, ht, _ha_sf, _hb_sf, _hcop, _hres, heq⟩
  exact ⟨ha, hb, hs, ht, heq⟩

/-- The 21 open endpoint kernel pairs left after the four recent closures. -/
def openKernelsLe30 : List (Nat × Nat) :=
  [(1,17),(1,23),(5,3),(5,9),(5,13),(5,27),(13,17),(13,19),
   (17,3),(17,5),(17,9),(17,11),(17,15),(17,25),(17,27),(17,29),
   (29,1),(29,7),(29,11),(29,23),(29,27)]

/-- The eight endpoint kernel pairs closed unconditionally in Entries 040, 043, 059, 060, 062. -/
def closedKernelsLe30 : List (Nat × Nat) :=
  [(1,1),(1,7),(5,1),(17,1),(29,3),(29,9),(29,19),(29,21)]

theorem openKernelsLe30_length : openKernelsLe30.length = 21 := by decide
theorem closedKernelsLe30_length : closedKernelsLe30.length = 8 := by decide

/-! ## From a legal endpoint to the finite coprime squarefree box -/

theorem forcedResidue_b_mod8 {a b : Nat} (h : ForcedResidue a b) :
    b % 8 = 1 ∨ b % 8 = 5 := by
  rcases h with ⟨_, hb⟩ | ⟨_, hb⟩
  · exact Or.inr hb
  · exact Or.inl hb

theorem squarefree_ne_nine {b : Nat} (h : Squarefree b) : b ≠ 9 := by
  intro hb
  subst b
  have h3 : 3 * 3 ∣ 9 := by decide
  have h31 : (3 : Nat) = 1 := h 3 h3
  omega

theorem squarefree_ne_twentyfive {b : Nat} (h : Squarefree b) : b ≠ 25 := by
  intro hb
  subst b
  have h5 : 5 * 5 ∣ 25 := by decide
  have h51 : (5 : Nat) = 1 := h 5 h5
  omega

/-- The squarefree integers `b ≤ 30` in the forced residue classes. -/
def bChoicesLe30 : List Nat := [1, 5, 13, 17, 21, 29]

theorem forced_squarefree_mem_bChoices {b : Nat} (hb1 : 1 ≤ b) (hb30 : b ≤ 30)
    (hforced : b % 8 = 1 ∨ b % 8 = 5) (hsf : Squarefree b) :
    b ∈ bChoicesLe30 := by
  have h9 : b ≠ 9 := squarefree_ne_nine hsf
  have h25 : b ≠ 25 := squarefree_ne_twentyfive hsf
  have hcase : b = 1 ∨ b = 5 ∨ b = 13 ∨ b = 17 ∨ b = 21 ∨ b = 29 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem cube_mul_sq_eq (g u t : Nat) :
    (g * u) ^ 3 * t ^ 2 = g * (g ^ 2 * u ^ 3 * t ^ 2) := by
  rw [Nat.mul_pow]
  have hg : g ^ 3 = g * g ^ 2 := by
    rw [show (3 : Nat) = 2 + 1 by rfl, Nat.pow_succ]
    exact Nat.mul_comm _ _
  rw [hg]
  ac_rfl

private theorem sq_mul_eq (g v : Nat) : (g * v) ^ 2 = g * (g * v ^ 2) := by
  rw [Nat.mul_pow]
  have hg : g ^ 2 = g * g := by
    rw [show (2 : Nat) = 1 + 1 by rfl, Nat.pow_succ, Nat.pow_one]
  rw [hg]
  ac_rfl

private theorem dvd_cube_mul_sq_of_dvd_left {d b t : Nat} (h : d ∣ b) :
    d ∣ b ^ 3 * t ^ 2 := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨d ^ 2 * u ^ 3 * t ^ 2, cube_mul_sq_eq d u t⟩

private theorem dvd_cube_mul_sq_of_dvd_right {d a s : Nat} (h : d ∣ s) :
    d ∣ a ^ 3 * s ^ 2 := by
  obtain ⟨v, rfl⟩ := h
  exact ⟨a ^ 3 * (d * v ^ 2), by
    rw [sq_mul_eq]
    ac_rfl⟩

/-- The endpoint equation and the forced residue class force the two kernels to be coprime,
    even though `LegalEndpoint` only mentions `Nat.gcd a b = 1`. -/
theorem coprime_kernels_of_forced_residue {a b s t : Nat}
    (hmod : b % 8 = 1 ∨ b % 8 = 5)
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2) : Nat.Coprime b s := by
  have hbodd : b % 2 = 1 := by omega
  have hbpos : 0 < b := by omega
  have hgb : Nat.gcd b s ∣ b := Nat.gcd_dvd_left b s
  have hgs : Nat.gcd b s ∣ s := Nat.gcd_dvd_right b s
  have hg_dvd_lhs : Nat.gcd b s ∣ b ^ 3 * t ^ 2 := dvd_cube_mul_sq_of_dvd_left hgb
  have hg_dvd_rhs : Nat.gcd b s ∣ a ^ 3 * s ^ 2 + 2 := by
    rw [← heq]
    exact hg_dvd_lhs
  have hg_dvd_term : Nat.gcd b s ∣ a ^ 3 * s ^ 2 := dvd_cube_mul_sq_of_dvd_right hgs
  have hg2 : Nat.gcd b s ∣ 2 :=
    (Nat.dvd_add_iff_right (k := Nat.gcd b s) (m := a ^ 3 * s ^ 2) (n := 2)
      hg_dvd_term).mpr hg_dvd_rhs
  have hgpos : 0 < Nat.gcd b s := Nat.gcd_pos_of_pos_left s hbpos
  have hgle : Nat.gcd b s ≤ 2 := Nat.le_of_dvd (by decide) hg2
  have hg12 : Nat.gcd b s = 1 ∨ Nat.gcd b s = 2 := by omega
  rcases hg12 with h1 | h2
  · exact Nat.coprime_iff_gcd_eq_one.mpr h1
  · exfalso
    have h2b : 2 ∣ b := by
      rw [← h2]
      exact Nat.gcd_dvd_left b s
    have hmod0 : b % 2 = 0 := Nat.mod_eq_zero_of_dvd h2b
    omega

/-! ## Entry 041's finite local-sieve box -/

/-- `1, …, 30`, the `s`-range of Entry 041's certified local sieve. -/
def smallNatsLe30 : List Nat := (List.range 30).map (fun n => n + 1)

theorem mem_smallNatsLe30 {n : Nat} (h1 : 1 ≤ n) (h30 : n ≤ 30) :
    n ∈ smallNatsLe30 := by
  unfold smallNatsLe30
  rw [List.mem_map]
  refine ⟨n - 1, ?_, ?_⟩
  · rw [List.mem_range]
    omega
  · omega

/-- Boolean membership in the 338-pair local obstruction list of Entry 041. -/
def pairInKilled (b s : Nat) : Bool :=
  SmallKernelLocalSieve.killedKernelsLe30.any (fun p => p.1 == b && p.2.1 == s)

theorem pairInKilled_eq_true_iff (b s : Nat) :
    pairInKilled b s = true ↔
      ∃ m : Nat, (b, s, m) ∈ SmallKernelLocalSieve.killedKernelsLe30 := by
  unfold pairInKilled
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hcond⟩
    rcases p with ⟨b', s', m⟩
    simp only [beq_iff_eq, Bool.and_eq_true] at hcond
    rcases hcond with ⟨hb, hs⟩
    subst hb
    subst hs
    exact ⟨m, hp⟩
  · rintro ⟨m, hm⟩
    refine ⟨(b, s, m), hm, ?_⟩
    simp

/-- Entry 041's `small_kernel_batch_338`, transported to the local Boolean predicate. -/
theorem no_solution_of_pairInKilled {b s : Nat}
    (h : pairInKilled b s = true) :
    ∀ a t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  rw [pairInKilled_eq_true_iff] at h
  rcases h with ⟨m, hm⟩
  exact SmallKernelLocalSieve.small_kernel_batch_338 b s m hm

/-- Finite box check: every coprime squarefree `(b, s)` in the forced classes and box is
    either in Entry 041's 53-pair local remainder or locally obstructed. -/
theorem small_box_remaining_or_killed_check :
    bChoicesLe30.all (fun b =>
      smallNatsLe30.all (fun s =>
        (!(decide (Nat.Coprime b s))) ||
        decide ((b, s) ∈ SmallKernelLocalSieve.remainingKernelsLe30) ||
        pairInKilled b s)) = true := by
  decide

theorem small_box_remaining_or_killed {b s : Nat}
    (hb : b ∈ bChoicesLe30)
    (hs1 : 1 ≤ s) (hs30 : s ≤ 30)
    (hcop : Nat.Coprime b s) :
    (b, s) ∈ SmallKernelLocalSieve.remainingKernelsLe30 ∨ pairInKilled b s = true := by
  have hbAll := (List.all_eq_true.mp small_box_remaining_or_killed_check) b hb
  have hsAll := (List.all_eq_true.mp hbAll) s (mem_smallNatsLe30 hs1 hs30)
  have hcopDecide : decide (Nat.Coprime b s) = true := decide_eq_true_eq.mpr hcop
  rw [hcopDecide] at hsAll
  simp only [Bool.not_true, Bool.false_or] at hsAll
  rw [Bool.or_eq_true] at hsAll
  rcases hsAll with hrem | hkill
  · exact Or.inl (of_decide_eq_true hrem)
  · exact Or.inr hkill

/-- Among the 53-pair local remainder, the forced residue classes reduce exactly to the
    21 open and 8 closed kernel pairs. -/
theorem remaining_forced_split_check :
    SmallKernelLocalSieve.remainingKernelsLe30.all (fun p =>
      (!((p.1 % 8 == 1) || (p.1 % 8 == 5))) ||
      decide (p ∈ closedKernelsLe30) ||
      decide (p ∈ openKernelsLe30)) = true := by
  decide

theorem remaining_forced_mem_closed_or_open {b s : Nat}
    (hrem : (b, s) ∈ SmallKernelLocalSieve.remainingKernelsLe30)
    (hforced : b % 8 = 1 ∨ b % 8 = 5) :
    (b, s) ∈ closedKernelsLe30 ∨ (b, s) ∈ openKernelsLe30 := by
  have h := (List.all_eq_true.mp remaining_forced_split_check) (b, s) hrem
  have hfalse : (!((b % 8 == 1) || (b % 8 == 5))) = false := by
    cases hforced with
    | inl h1 => simp [h1]
    | inr h5 => simp [h5]
  rw [hfalse] at h
  simp only [Bool.false_or] at h
  rw [Bool.or_eq_true] at h
  rcases h with hc | ho
  · exact Or.inl (of_decide_eq_true hc)
  · exact Or.inr (of_decide_eq_true ho)

/-- Exact finite audit of the forced-residue part of Entry 041's local remainder:
    it has 29 pairs; every one is open or closed; every open and every closed pair is
    in that forced remainder; and the open/closed lists are disjoint. -/
theorem forced_remaining_partition_check :
    (SmallKernelLocalSieve.remainingKernelsLe30.filter
      (fun p => p.1 % 8 == 1 || p.1 % 8 == 5)).length = 29 ∧
    (SmallKernelLocalSieve.remainingKernelsLe30.filter
      (fun p => p.1 % 8 == 1 || p.1 % 8 == 5)).all
      (fun p => decide (p ∈ openKernelsLe30) || decide (p ∈ closedKernelsLe30)) = true ∧
    openKernelsLe30.all (fun p =>
      decide (p ∈ SmallKernelLocalSieve.remainingKernelsLe30) &&
       (p.1 % 8 == 1 || p.1 % 8 == 5)) = true ∧
    closedKernelsLe30.all (fun p =>
      decide (p ∈ SmallKernelLocalSieve.remainingKernelsLe30) &&
       (p.1 % 8 == 1 || p.1 % 8 == 5)) = true ∧
    openKernelsLe30.all (fun p => !(closedKernelsLe30.contains p)) = true := by
  decide

/-! ## All eight closed kernel branches, unconditionally -/

/-- Every kernel pair in `closedKernelsLe30` has no positive solution of the endpoint
    equation, using Entries 040, 043, 059, 060 and 062. -/
theorem closedKernelsLe30_no_solution {a b s t : Nat} (ha : 0 < a)
    (hclosed : (b, s) ∈ closedKernelsLe30)
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2) : False := by
  have hcases :
      (b = 1 ∧ s = 1) ∨ (b = 1 ∧ s = 7) ∨ (b = 5 ∧ s = 1) ∨ (b = 17 ∧ s = 1) ∨
      (b = 29 ∧ s = 3) ∨ (b = 29 ∧ s = 9) ∨ (b = 29 ∧ s = 19) ∨
      (b = 29 ∧ s = 21) := by
    simpa [closedKernelsLe30] using hclosed
  rcases hcases with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hNat : t ^ 2 = a ^ 3 + 2 := by simpa using heq
    have hInt : (t : Int) ^ 2 = (a : Int) ^ 3 + 2 := by exact_mod_cast hNat
    exact MordellB1S1Complete.b1_s1_no_pos_solution (a := (a : Int)) (t := (t : Int))
      (by exact_mod_cast ha) hInt
  · have hNat : t ^ 2 = 49 * a ^ 3 + 2 := by simpa [Nat.mul_comm] using heq
    have hInt : (t : Int) ^ 2 = 49 * (a : Int) ^ 3 + 2 := by exact_mod_cast hNat
    exact B1S7Complete.b1_s7_no_pos_solution (a := (a : Int)) (t := (t : Int))
      (by exact_mod_cast ha) hInt
  · have hNat : 125 * t ^ 2 = a ^ 3 + 2 := by simpa using heq
    have hInt : (125 : Int) * (t : Int) ^ 2 = (a : Int) ^ 3 + 2 := by exact_mod_cast hNat
    exact B5S1Unconditional.b5_s1_no_solution (a : Int) (t : Int) hInt
  · have hNat : 17 ^ 3 * t ^ 2 = a ^ 3 + 2 := by simpa using heq
    have hInt : (17 : Int) ^ 3 * (t : Int) ^ 2 = (a : Int) ^ 3 + 2 := by exact_mod_cast hNat
    exact B1Inf.b17_s1_no_solution (a : Int) (t : Int) hInt
  · have hInt : (29 : Int) ^ 3 * (t : Int) ^ 2 = (a : Int) ^ 3 * (3 : Int) ^ 2 + 2 := by
      exact_mod_cast heq
    exact B29DescentBranches.b29_s3_no_solution (a : Int) (t : Int) hInt
  · have hInt : (29 : Int) ^ 3 * (t : Int) ^ 2 = (a : Int) ^ 3 * (9 : Int) ^ 2 + 2 := by
      exact_mod_cast heq
    exact B29DescentBranches.b29_s9_no_solution (a : Int) (t : Int) hInt
  · have hInt : (29 : Int) ^ 3 * (t : Int) ^ 2 = (a : Int) ^ 3 * (19 : Int) ^ 2 + 2 := by
      exact_mod_cast heq
    exact B29DescentBranches.b29_s19_no_solution (a : Int) (t : Int) hInt
  · have hInt : (29 : Int) ^ 3 * (t : Int) ^ 2 = (a : Int) ^ 3 * (21 : Int) ^ 2 + 2 := by
      exact_mod_cast heq
    exact B29DescentBranches.b29_s21_no_solution (a : Int) (t : Int) hInt

/-! ## The unified small-endpoint classification -/

/-- **Entry 065 main theorem.** Every legal endpoint solution `(a, b, s, t)` whose two
    kernels satisfy `b ≤ 30` and `s ≤ 30` has its kernel pair in the explicit 21-element
    open list; in particular none of the eight unconditionally closed pairs can occur. -/
theorem legal_small_endpoint_mem_openKernelsLe30 {a b s t : Nat}
    (h : LegalEndpoint a b s t) (hb30 : b ≤ 30) (hs30 : s ≤ 30) :
    (b, s) ∈ openKernelsLe30 ∧ (b, s) ∉ closedKernelsLe30 := by
  rcases h with ⟨ha, hbpos, hspos, _htpos, _ha_sf, hb_sf, _hcop, hforced, heq⟩
  have hforcedMod : b % 8 = 1 ∨ b % 8 = 5 := forcedResidue_b_mod8 hforced
  have hb1 : 1 ≤ b := by omega
  have hs1 : 1 ≤ s := by omega
  have hbChoice : b ∈ bChoicesLe30 :=
    forced_squarefree_mem_bChoices hb1 hb30 hforcedMod hb_sf
  have hcopBS : Nat.Coprime b s := coprime_kernels_of_forced_residue hforcedMod heq
  have hcover := small_box_remaining_or_killed hbChoice hs1 hs30 hcopBS
  rcases hcover with hrem | hkill
  · have hsplit := remaining_forced_mem_closed_or_open hrem hforcedMod
    rcases hsplit with hclosed | hopen
    · exact False.elim (closedKernelsLe30_no_solution ha hclosed heq)
    · refine ⟨hopen, ?_⟩
      intro hclosed
      exact closedKernelsLe30_no_solution ha hclosed heq
  · exact False.elim (no_solution_of_pairInKilled hkill a t heq)

/-! ## Axiom and shape audits -/

#print axioms openKernelsLe30_length
#print axioms forcedResidue_b_mod8
#print axioms coprime_kernels_of_forced_residue
#print axioms closedKernelsLe30_no_solution
#print axioms legal_small_endpoint_mem_openKernelsLe30

end SmallEndpointsLe30Complete



