/-
  ChebyshevW5Structure.lean
  -------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no sorry, no native_decide).

  Exact coprime splitting, discriminant-5 quadratic identity, from-scratch
  Quadratic Reciprocity for `5` (via Gauss's Lemma for `a = 5`), prime-factor
  classification (`p ≡ ±1 mod 5`), and sharp cube-kernel lower bound (`v ≥ 29`)
  for the degree-5 Chebyshev middle quotient `W_5(y) = 16 y^4 - 20 y^2 + 5`
  in Erdős Problem 364.

  Main theorems (all verified over standard axioms [propext, Classical.choice, Quot.sound]):
  1. `chebT5_eq_mul_W5` & `common_dvd_y_W5_dvd_five`:
     `T_5(y) = y * W_5(y)` and `gcd(y, W_5(y)) ∣ 5`.
  2. `powerful_mul_W5_not_dvd5` & `powerful_mul_W5_dvd5`:
     Exact coprime powerful splitting into Branch 1 (`5 ∤ y`: both `y` and
     `16 y^4 - 20 y^2 + 5` powerful) and Branch 2 (`y = 5z`: both `25z` and
     `2000 z^4 - 100 z^2 + 1` powerful).
  3. `four_mul_W5_eq` & `four_mul_W5_div5_eq`:
     `4 * W_5(y) = (8 y^2 - 5)^2 - 5` and `4 * (2000 z^4 - 100 z^2 + 1) = 5 * (40 z^2 - 1)^2 - 1`.
  4. `five_qr_mod_five` & `W5_prime_factor_mod5` & `W5_div5_prime_factor_mod5`:
     From-scratch proof via Gauss's Lemma for `a = 5` that every prime `p ≥ 7`
     with `p ∣ a^2 - 5` satisfies `p % 5 = 1 ∨ p % 5 = 4`; hence every prime
     `p ≠ 5` dividing `W_5(y)` or `W_5(5z)/5` satisfies `p % 5 = 1 ∨ p % 5 = 4`.
  5. `W5_even_cube_kernel_mod8`, `W5_even_not_square`, `W5_even_cube_kernel_ge_29`,
     and `W5_div5_even_cube_kernel_mod8`:
     For even `y` with `5 ∤ y`, any representation `W_5(y) = u^2 * v^3` forces
     `v % 8 = 5`, `5 ∤ v`, every prime factor of `v` is `≡ ±1 (mod 5)`, and
     for positive `v`, **`29 ≤ v`** (eliminating all `v ∈ {1, 5, 13, 21}`).
-/

namespace ChebyshevW5Structure

/-! ### 1. Core Definitions -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsPowerfulInt (x : Int) : Prop :=
  ∀ p : Nat, IsPrime p → (p : Int) ∣ x → ((p * p : Nat) : Int) ∣ x

def chebT5 (y : Int) : Int := 16 * y ^ 5 - 20 * y ^ 3 + 5 * y

def chebW5 (y : Int) : Int := 16 * y ^ 4 - 20 * y ^ 2 + 5

def chebW5Div5 (z : Int) : Int := 2000 * z ^ 4 - 100 * z ^ 2 + 1

/-! ### 2. Basic Prime & Divisibility Helpers -/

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

theorem prime_sq_dvd_mul_of_not_dvd {p : Nat} (hp : IsPrime p) {x y : Int}
    (h : ((p * p : Nat) : Int) ∣ x * y) (hny : ¬ (p : Int) ∣ y) :
    ((p * p : Nat) : Int) ∣ x := by
  have hnat : p * p ∣ x.natAbs * y.natAbs := by
    have := Int.ofNat_dvd_left.mp h
    rwa [Int.natAbs_mul] at this
  have hny_nat : ¬ p ∣ y.natAbs := fun hd => hny (Int.ofNat_dvd_left.mpr hd)
  have hcop : Nat.gcd p y.natAbs = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p y.natAbs) with h1 | heq
    · exact h1
    · exfalso; exact hny_nat (by rw [← heq]; exact Nat.gcd_dvd_right p y.natAbs)
  have hp_dvd_x : p ∣ x.natAbs := by
    have h1 : p ∣ y.natAbs * x.natAbs := by
      rw [Nat.mul_comm]
      exact Nat.dvd_trans (Nat.dvd_mul_right p p) hnat
    exact dvd_mul_of_coprime_nat hcop h1
  rcases hp_dvd_x with ⟨x', hx'⟩
  rw [hx'] at hnat
  have hp_pos : 0 < p := by have := hp.1; omega
  have hnat2 : p ∣ y.natAbs * x' := by
    rcases hnat with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : p * (y.natAbs * x') = p * (p * k) := by
      have : p * x' * y.natAbs = p * (y.natAbs * x') := by rw [Nat.mul_assoc, Nat.mul_comm x' y.natAbs]
      rw [← this, hk, Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left hp_pos h1
  have hp_dvd_x' : p ∣ x' := dvd_mul_of_coprime_nat hcop hnat2
  rcases hp_dvd_x' with ⟨x'', hx''⟩
  exact Int.ofNat_dvd_left.mpr ⟨x'', by rw [hx', hx'', Nat.mul_assoc]⟩

/-! ### 3. Algebraic Identities & Exact Coprime Splitting of `T_5(y) = y * W_5(y)` -/

theorem chebT5_eq_mul_W5 (y : Int) : chebT5 y = y * chebW5 y := by
  unfold chebT5 chebW5
  simp [Int.pow_succ, Int.pow_zero]; grind

/-- Discriminant-5 quadratic identity: `4 * W_5(y) = (8 y^2 - 5)^2 - 5`. -/
theorem four_mul_W5_eq (y : Int) : 4 * chebW5 y = (8 * y ^ 2 - 5) ^ 2 - 5 := by
  unfold chebW5
  simp [Int.pow_succ, Int.pow_zero]; grind

/-- Discriminant-5 identity for the `5 ∣ y` branch:
    `4 * (2000 z^4 - 100 z^2 + 1) = 5 * (40 z^2 - 1)^2 - 1`. -/
theorem four_mul_W5_div5_eq (z : Int) :
    4 * chebW5Div5 z = 5 * (40 * z ^ 2 - 1) ^ 2 - 1 := by
  unfold chebW5Div5
  simp [Int.pow_succ, Int.pow_zero]; grind

/-- Any common divisor of `y` and `W_5(y)` divides `5`. -/
theorem common_dvd_y_W5_dvd_five {d y : Int} (h1 : d ∣ y) (h2 : d ∣ chebW5 y) : d ∣ 5 := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k2 - 16 * k1 * y ^ 3 + 20 * k1 * y, ?_⟩
  unfold chebW5 at hk2
  have h4 : y ^ 4 = y * y ^ 3 := by simp [Int.pow_succ, Int.pow_zero]; grind
  have h2' : y ^ 2 = y * y := by simp [Int.pow_succ, Int.pow_zero]
  rw [h4, h2', hk1] at hk2
  grind

/-- **Branch 1 (`5 ∤ y`)**: if `y * W_5(y)` is powerful and `5 ∤ y`, then BOTH `y` and
    `W_5(y) = 16 y^4 - 20 y^2 + 5` are powerful. -/
theorem powerful_mul_W5_not_dvd5 {y : Int} (hnd5 : ¬ (5 : Int) ∣ y)
    (hpow : IsPowerfulInt (y * chebW5 y)) :
    IsPowerfulInt y ∧ IsPowerfulInt (chebW5 y) := by
  have hnot_common : ∀ p : Nat, IsPrime p → (p : Int) ∣ y → (p : Int) ∣ chebW5 y → False := by
    intro p hp hpy hpw
    have hd5 : p ∣ 5 := Int.ofNat_dvd.mp (common_dvd_y_W5_dvd_five hpy hpw)
    have hle := Nat.le_of_dvd (by decide) hd5
    have hp2 := hp.1
    have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact absurd hd5 (by decide)
    · exact absurd hd5 (by decide)
    · exact absurd hd5 (by decide)
    · exact hnd5 hpy
  constructor
  · intro p hp hpy
    exact prime_sq_dvd_mul_of_not_dvd hp (hpow p hp (Int.dvd_mul_of_dvd_left hpy)) (hnot_common p hp hpy)
  · intro p hp hpw
    have hmul : ((p * p : Nat) : Int) ∣ chebW5 y * y := by
      rw [Int.mul_comm]
      exact hpow p hp (Int.dvd_mul_of_dvd_right hpw)
    exact prime_sq_dvd_mul_of_not_dvd hp hmul (fun hpy => hnot_common p hp hpy hpw)

/-- **Branch 2 (`y = 5 z`)**: `y * W_5(y) = (25 z) * (2000 z^4 - 100 z^2 + 1)` with coprime
    factors; if `y * W_5(y)` is powerful, then BOTH `25 z` and `2000 z^4 - 100 z^2 + 1` are powerful. -/
theorem powerful_mul_W5_dvd5 {z : Int} (hpow : IsPowerfulInt ((5 * z) * chebW5 (5 * z))) :
    IsPowerfulInt (25 * z) ∧ IsPowerfulInt (chebW5Div5 z) := by
  have hsplit : (5 * z) * chebW5 (5 * z) = (25 * z) * chebW5Div5 z := by
    unfold chebW5 chebW5Div5
    simp [Int.pow_succ, Int.pow_zero]; grind
  rw [hsplit] at hpow
  have hcop : ∀ p : Nat, IsPrime p → (p : Int) ∣ (25 * z) → (p : Int) ∣ chebW5Div5 z → False := by
    intro p hp h1 h2
    have h5z : (p : Int) ∣ 5 ∨ (p : Int) ∣ z := by
      have : 25 * z = (5 * 5) * z := by grind
      rw [this] at h1
      rcases prime_dvd_mul_int hp h1 with h25 | hz
      · rcases prime_dvd_mul_int hp h25 with h5 | h5 <;> exact Or.inl h5
      · exact Or.inr hz
    have hdiv1 : (p : Int) ∣ 1 := by
      unfold chebW5Div5 at h2
      rcases h2 with ⟨m, hm⟩
      rcases h5z with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨m - 400 * k * z ^ 4 + 20 * k * z ^ 2, ?_⟩
        have : 2000 * z ^ 4 - 100 * z ^ 2 = 5 * (400 * z ^ 4 - 20 * z ^ 2) := by grind
        rw [show 2000 * z ^ 4 - 100 * z ^ 2 + 1 = 5 * (400 * z ^ 4 - 20 * z ^ 2) + 1 by grind, hk] at hm
        grind
      · refine ⟨m - 2000 * k * z ^ 3 + 100 * k * z, ?_⟩
        have h4 : z ^ 4 = z * z ^ 3 := by simp [Int.pow_succ, Int.pow_zero]; grind
        have h2' : z ^ 2 = z * z := by simp [Int.pow_succ, Int.pow_zero]
        rw [h4, h2', hk] at hm
        grind
    have hnat : p ∣ 1 := Int.ofNat_dvd.mp hdiv1
    have := Nat.le_of_dvd (by decide) hnat
    have := hp.1
    omega
  constructor
  · intro p hp h1
    exact prime_sq_dvd_mul_of_not_dvd hp (hpow p hp (Int.dvd_mul_of_dvd_left h1)) (hcop p hp h1)
  · intro p hp h2
    have hmul : ((p * p : Nat) : Int) ∣ chebW5Div5 z * (25 * z) := by
      rw [Int.mul_comm]
      exact hpow p hp (Int.dvd_mul_of_dvd_right h2)
    exact prime_sq_dvd_mul_of_not_dvd hp hmul (fun h1 => hcop p hp h1 h2)

/-! ### 4. From-Scratch Quadratic Reciprocity for `5` (Gauss's Lemma for `a = 5`) -/

def prod1 (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prod1 f k * f (k + 1)

theorem prod1_mul_const (a : Nat) :
    ∀ k : Nat, prod1 (fun i => a * i) k = a ^ k * prod1 id k
  | 0 => by simp [prod1]
  | k + 1 => by
    simp only [prod1, id, prod1_mul_const a k, Nat.pow_succ]
    ac_rfl

theorem prod1_mod_congr (f g : Nat → Nat) (p : Nat) :
    ∀ k : Nat, (∀ i, 1 ≤ i → i ≤ k → f i % p = g i % p) →
      prod1 f k % p = prod1 g k % p
  | 0, _ => rfl
  | k + 1, h => by
    simp only [prod1]
    rw [Nat.mul_mod, prod1_mod_congr f g p k (fun i h1 h2 => h i h1 (by omega)),
        h (k + 1) (by omega) (Nat.le_refl _), ← Nat.mul_mod]

theorem prod1_id_coprime {p : Nat} (hp : IsPrime p) :
    ∀ k : Nat, k < p → Nat.gcd p (prod1 id k) = 1
  | 0, _ => Nat.gcd_one_right p
  | k + 1, hk => by
    have ih := prod1_id_coprime hp k (by omega)
    simp only [prod1, id]
    rcases hp.2 _ (Nat.gcd_dvd_left p (prod1 id k * (k + 1))) with h1 | heq
    · exact h1
    · exfalso
      have hdvd : p ∣ prod1 id k * (k + 1) := by rw [← heq]; exact Nat.gcd_dvd_right _ _
      rcases prime_dvd_mul_nat hp hdvd with hleft | hright
      · have : p ∣ Nat.gcd p (prod1 id k) := Nat.dvd_gcd (Nat.dvd_refl p) hleft
        rw [ih] at this
        have := Nat.le_of_dvd (by decide) this; have := hp.1; omega
      · have := Nat.le_of_dvd (by omega) hright; omega

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

theorem listProd_append (l1 l2 : List Nat) :
    listProd (l1 ++ l2) = listProd l1 * listProd l2 := by
  induction l1 with
  | nil => simp [listProd]
  | cons x xs ih => simp [listProd, ih, Nat.mul_assoc]

theorem listProd_erase {x : Nat} : ∀ l : List Nat, x ∈ l →
    listProd l = x * listProd (l.erase x)
  | [], h => by cases h
  | y :: ys, h => by
    by_cases hxy : y = x
    · subst hxy; simp [listProd, List.erase]
    · have hmem : x ∈ ys := by
        cases h with
        | head => exact absurd rfl hxy
        | tail _ hm => exact hm
      have hne : (y == x) = false := beq_false_of_ne hxy
      simp only [List.erase, hne, listProd]
      rw [listProd_erase ys hmem, Nat.mul_left_comm]

theorem length_erase_of_mem {α : Type} [BEq α] [LawfulBEq α] {x : α} :
    ∀ l : List α, x ∈ l → (l.erase x).length + 1 = l.length
  | [], h => by cases h
  | y :: ys, h => by
    by_cases hxy : y = x
    · subst hxy; simp [List.erase]
    · have hmem : x ∈ ys := by
        cases h with
        | head => exact absurd rfl hxy
        | tail _ hm => exact hm
      have hne : (y == x) = false := beq_false_of_ne hxy
      simp only [List.erase, hne, List.length]
      have ih := length_erase_of_mem ys hmem
      omega

theorem mem_of_mem_erase {α : Type} [BEq α] [LawfulBEq α] {x y : α} :
    ∀ l : List α, y ∈ l.erase x → y ∈ l
  | [], h => by simp [List.erase] at h
  | z :: zs, h => by
    by_cases hzx : z = x
    · subst hzx; simp [List.erase] at h; exact List.Mem.tail _ h
    · have hne : (z == x) = false := beq_false_of_ne hzx
      simp only [List.erase, hne] at h
      cases h with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (mem_of_mem_erase zs hm)

theorem mem_erase_of_ne {α : Type} [BEq α] [LawfulBEq α] {x y : α} (hne : y ≠ x) :
    ∀ l : List α, y ∈ l → y ∈ l.erase x
  | [], h => by cases h
  | z :: zs, h => by
    by_cases hzx : z = x
    · subst hzx
      simp only [List.erase, beq_self_eq_true]
      cases h with
      | head => exact absurd rfl hne
      | tail _ hm => exact hm
    · have hzf : (z == x) = false := beq_false_of_ne hzx
      simp only [List.erase, hzf]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (mem_erase_of_ne hne zs hm)

inductive NoDup : List Nat → Prop
  | nil : NoDup []
  | cons {x : Nat} {xs : List Nat} : x ∉ xs → NoDup xs → NoDup (x :: xs)

theorem noDup_erase {x : Nat} : ∀ {l : List Nat}, NoDup l → NoDup (l.erase x)
  | [], .nil => .nil
  | y :: ys, .cons hny hnd => by
    by_cases hyx : y = x
    · subst hyx; simp [List.erase]; exact hnd
    · have hne : (y == x) = false := beq_false_of_ne hyx
      simp only [List.erase, hne]
      exact .cons (fun hm => hny (mem_of_mem_erase ys hm)) (noDup_erase hnd)

theorem listProd_eq_of_perm : ∀ (l1 l2 : List Nat),
    NoDup l1 → NoDup l2 → (∀ x, x ∈ l1 → x ∈ l2) → l1.length = l2.length →
    listProd l1 = listProd l2
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | x :: xs, l2, .cons hnx hnd1, hnd2, hsub, hlen => by
    have hx2 : x ∈ l2 := hsub x (List.Mem.head _)
    rw [listProd_erase l2 hx2]
    simp only [listProd]
    congr 1
    apply listProd_eq_of_perm xs (l2.erase x) hnd1 (noDup_erase hnd2)
    · intro y hy
      have hyne : y ≠ x := fun heq => hnx (heq ▸ hy)
      exact mem_erase_of_ne hyne l2 (hsub y (List.Mem.tail _ hy))
    · have hl := length_erase_of_mem l2 hx2
      simp only [List.length] at hlen
      omega

def range1 : Nat → List Nat
  | 0 => []
  | k + 1 => range1 k ++ [k + 1]

theorem listProd_range1 : ∀ k : Nat, listProd (range1 k) = prod1 id k
  | 0 => rfl
  | k + 1 => by
    simp only [range1, prod1, id, listProd_append, listProd, Nat.mul_one]
    rw [listProd_range1 k]

theorem length_range1 : ∀ k : Nat, (range1 k).length = k
  | 0 => rfl
  | k + 1 => by simp [range1, length_range1 k]

theorem mem_range1_iff {x : Nat} : ∀ k : Nat, x ∈ range1 k ↔ 1 ≤ x ∧ x ≤ k
  | 0 => by simp only [range1, List.not_mem_nil, false_iff]; omega
  | k + 1 => by
    simp only [range1, List.mem_append, List.mem_singleton, mem_range1_iff k]
    constructor
    · rintro (⟨h1, h2⟩ | rfl) <;> omega
    · intro ⟨h1, h2⟩
      by_cases h : x = k + 1
      · exact Or.inr h
      · exact Or.inl ⟨h1, by omega⟩

theorem noDup_append_singleton {x : Nat} {l : List Nat} (hnd : NoDup l) (hx : x ∉ l) :
    NoDup (l ++ [x]) := by
  induction l with
  | nil => exact .cons List.not_mem_nil .nil
  | cons y ys ih =>
    cases hnd with
    | cons hny hnd' =>
      apply NoDup.cons
      · intro hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact hny h1
        · exact hx (List.mem_singleton.mp h2 ▸ List.Mem.head _)
      · exact ih hnd' (fun hm => hx (List.Mem.tail _ hm))

theorem noDup_range1 : ∀ k : Nat, NoDup (range1 k)
  | 0 => .nil
  | k + 1 => noDup_append_singleton (noDup_range1 k) (by rw [mem_range1_iff k]; omega)

theorem listProd_map_range1 (f : Nat → Nat) :
    ∀ k : Nat, listProd ((range1 k).map f) = prod1 f k
  | 0 => rfl
  | k + 1 => by
    simp only [range1, List.map_append, List.map, listProd_append, listProd, Nat.mul_one, prod1]
    rw [listProd_map_range1 f k]

theorem noDup_map_of_inj {f : Nat → Nat} :
    ∀ {l : List Nat}, NoDup l → (∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) → NoDup (l.map f)
  | [], .nil, _ => .nil
  | x :: xs, .cons hnx hnd, hinj => by
    apply NoDup.cons
    · intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨y, hy, hfy⟩
      have heq := hinj y x (List.Mem.tail _ hy) (List.Mem.head _) hfy
      exact hnx (heq ▸ hy)
    · exact noDup_map_of_inj hnd (fun a b ha hb => hinj a b (List.Mem.tail _ ha) (List.Mem.tail _ hb))

theorem cancel_coprime_mod {p c A B : Nat} (hcop : Nat.gcd p c = 1)
    (h : (A * c) % p = (B * c) % p) : A % p = B % p := by
  have hmod : ((A % p) * c) % p = ((B % p) * c) % p := by
    have hA : ((A % p) * c) % p = (A * c) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hB : ((B % p) * c) % p = (B * c) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hA, hB, h]
  by_cases hle : B % p ≤ A % p
  · have hd : p ∣ ((A % p - B % p) * c) := by
      rw [Nat.sub_mul]
      have hle2 : (B % p) * c ≤ (A % p) * c := Nat.mul_le_mul_right c hle
      have : ((A % p) * c - (B % p) * c) % p = 0 := by
        have h1 := Nat.div_add_mod ((A % p) * c) p
        have h2 := Nat.div_add_mod ((B % p) * c) p
        rw [hmod] at h1
        have hdiff : (A % p) * c - (B % p) * c = p * (((A % p) * c) / p - ((B % p) * c) / p) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    have hd2 : p ∣ (A % p - B % p) := by rw [Nat.mul_comm] at hd; exact dvd_mul_of_coprime_nat hcop hd
    by_cases hp0 : p = 0
    · subst hp0; simp at hmod; omega
    · have hlt : A % p - B % p < p := by have := Nat.mod_lt A (Nat.pos_of_ne_zero hp0); omega
      rcases hd2 with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' =>
        have hge : p ≤ p * (k' + 1) := Nat.le_mul_of_pos_right p (by omega)
        omega
  · have hle' : A % p ≤ B % p := by omega
    have hd : p ∣ ((B % p - A % p) * c) := by
      rw [Nat.sub_mul]
      have hle2 : (A % p) * c ≤ (B % p) * c := Nat.mul_le_mul_right c hle'
      have : ((B % p) * c - (A % p) * c) % p = 0 := by
        have h1 := Nat.div_add_mod ((A % p) * c) p
        have h2 := Nat.div_add_mod ((B % p) * c) p
        rw [hmod] at h1
        have hdiff : (B % p) * c - (A % p) * c = p * (((B % p) * c) / p - ((A % p) * c) / p) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    have hd2 : p ∣ (B % p - A % p) := by rw [Nat.mul_comm] at hd; exact dvd_mul_of_coprime_nat hcop hd
    by_cases hp0 : p = 0
    · subst hp0; simp at hmod; omega
    · have hlt : B % p - A % p < p := by have := Nat.mod_lt B (Nat.pos_of_ne_zero hp0); omega
      rcases hd2 with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' =>
        have hge : p ≤ p * (k' + 1) := Nat.le_mul_of_pos_right p (by omega)
        omega

theorem fermat_little_nat {p a : Nat} (hp : IsPrime p) (hndvd : ¬ p ∣ a) :
    a ^ (p - 1) % p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hcop_a : Nat.gcd p a = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | heq
    · exact h1
    · exfalso; exact hndvd (by rw [← heq]; exact Nat.gcd_dvd_right p a)
  let f : Nat → Nat := fun i => (a * i) % p
  have hperm : listProd ((range1 (p - 1)).map f) = listProd (range1 (p - 1)) := by
    apply listProd_eq_of_perm
    · apply noDup_map_of_inj (noDup_range1 (p - 1))
      intro x y hx hy hfx
      rw [mem_range1_iff] at hx hy
      have hmul : (x * a) % p = (y * a) % p := by
        simp only [f] at hfx; rwa [Nat.mul_comm x a, Nat.mul_comm y a]
      have hxy := cancel_coprime_mod hcop_a hmul
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hxy
      exact hxy
    · exact noDup_range1 (p - 1)
    · intro z hz
      rw [List.mem_map] at hz
      rcases hz with ⟨i, hi, rfl⟩
      rw [mem_range1_iff] at hi ⊢
      have hlt : f i < p := Nat.mod_lt _ (by omega)
      have hpos : 0 < f i := by
        by_cases h0 : (a * i) % p = 0
        · exfalso
          rcases prime_dvd_mul_nat hp (Nat.dvd_of_mod_eq_zero h0) with ha | hi'
          · exact hndvd ha
          · have := Nat.le_of_dvd (by omega) hi'; omega
        · show 0 < (a * i) % p; omega
      omega
    · simp [length_range1]
  rw [listProd_map_range1, listProd_range1] at hperm
  have hcongr : prod1 (fun i => a * i) (p - 1) % p = prod1 f (p - 1) % p := by
    apply prod1_mod_congr; intro i _ _; simp [f]
  rw [hperm, prod1_mul_const] at hcongr
  have h1 : (a ^ (p - 1) * prod1 id (p - 1)) % p = (1 * prod1 id (p - 1)) % p := by
    rw [Nat.one_mul]; exact hcongr
  have hres := cancel_coprime_mod (prod1_id_coprime hp (p - 1) (by omega)) h1
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1mod] at hres
  exact hres

/-- Gauss's map for `a = 5` on `{1, ..., (p - 1) / 2}` for primes `p ≥ 7`. -/
def gauss5Map (p : Nat) (i : Nat) : Nat :=
  let r := (5 * i) % p
  if r ≤ p / 2 then r else p - r

theorem gauss5_perm_prod {p : Nat} (hp : IsPrime p) (hp7 : 7 ≤ p) (hodd : p % 2 = 1) (_hnd5 : p % 5 ≠ 0) :
    prod1 (gauss5Map p) ((p - 1) / 2) = prod1 id ((p - 1) / 2) := by
  let h := (p - 1) / 2
  have hh : 2 * h + 1 = p := by omega
  have hcop5 : Nat.gcd p 5 = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p 5) with h1 | heq
    · exact h1
    · exfalso
      have : p ∣ 5 := by rw [← heq]; exact Nat.gcd_dvd_right p 5
      have := Nat.le_of_dvd (by decide) this; omega
  have hperm : listProd ((range1 h).map (gauss5Map p)) = listProd (range1 h) := by
    apply listProd_eq_of_perm
    · apply noDup_map_of_inj (noDup_range1 h)
      intro x y hx hy hxy
      rw [mem_range1_iff] at hx hy
      unfold gauss5Map at hxy
      have hrx_lt : (5 * x) % p < p := Nat.mod_lt _ (by omega)
      have hry_lt : (5 * y) % p < p := Nat.mod_lt _ (by omega)
      have hrx_pos : 0 < (5 * x) % p := by
        by_cases h0 : (5 * x) % p = 0
        · exfalso
          rcases prime_dvd_mul_nat hp (Nat.dvd_of_mod_eq_zero h0) with h5 | hx'
          · have := Nat.le_of_dvd (by decide) h5; omega
          · have := Nat.le_of_dvd (by omega) hx'; omega
        · omega
      have hry_pos : 0 < (5 * y) % p := by
        by_cases h0 : (5 * y) % p = 0
        · exfalso
          rcases prime_dvd_mul_nat hp (Nat.dvd_of_mod_eq_zero h0) with h5 | hy'
          · have := Nat.le_of_dvd (by decide) h5; omega
          · have := Nat.le_of_dvd (by omega) hy'; omega
        · omega
      by_cases h1 : (5 * x) % p ≤ p / 2 <;> by_cases h2 : (5 * y) % p ≤ p / 2
      · simp only [h1, h2, ite_true] at hxy
        have hmul : (x * 5) % p = (y * 5) % p := by rwa [Nat.mul_comm x 5, Nat.mul_comm y 5]
        have := cancel_coprime_mod hcop5 hmul
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact this
      · simp only [h1, h2, ite_true, ite_false] at hxy
        exfalso
        have hsum : ((5 * x) % p + (5 * y) % p) % p = 0 := by
          have : (5 * x) % p + (5 * y) % p = p := by omega
          rw [this, Nat.mod_self]
        rw [← Nat.add_mod, ← Nat.mul_add] at hsum
        rcases prime_dvd_mul_nat hp (Nat.dvd_of_mod_eq_zero hsum) with h5 | hxy'
        · have := Nat.le_of_dvd (by decide) h5; omega
        · have := Nat.le_of_dvd (by omega) hxy'; omega
      · simp only [h1, h2, ite_true, ite_false] at hxy
        exfalso
        have hsum : ((5 * x) % p + (5 * y) % p) % p = 0 := by
          have : (5 * x) % p + (5 * y) % p = p := by omega
          rw [this, Nat.mod_self]
        rw [← Nat.add_mod, ← Nat.mul_add] at hsum
        rcases prime_dvd_mul_nat hp (Nat.dvd_of_mod_eq_zero hsum) with h5 | hxy'
        · have := Nat.le_of_dvd (by decide) h5; omega
        · have := Nat.le_of_dvd (by omega) hxy'; omega
      · simp only [h1, h2, ite_false] at hxy
        have hreq : (5 * x) % p = (5 * y) % p := by omega
        have hmul : (x * 5) % p = (y * 5) % p := by rwa [Nat.mul_comm x 5, Nat.mul_comm y 5]
        have := cancel_coprime_mod hcop5 hmul
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact this
    · exact noDup_range1 h
    · intro z hz
      rw [List.mem_map] at hz
      rcases hz with ⟨i, hi, rfl⟩
      rw [mem_range1_iff] at hi ⊢
      unfold gauss5Map
      have hr_lt : (5 * i) % p < p := Nat.mod_lt _ (by omega)
      have hr_pos : 0 < (5 * i) % p := by
        by_cases h0 : (5 * i) % p = 0
        · exfalso
          rcases prime_dvd_mul_nat hp (Nat.dvd_of_mod_eq_zero h0) with h5 | hi'
          · have := Nat.le_of_dvd (by decide) h5; omega
          · have := Nat.le_of_dvd (by omega) hi'; omega
        · omega
      dsimp only
      split <;> omega
    · simp [length_range1]
  rw [listProd_map_range1, listProd_range1] at hperm
  exact hperm

def prod1Int (f : Nat → Int) : Nat → Int
  | 0 => 1
  | k + 1 => prod1Int f k * f (k + 1)

theorem prod1Int_ofNat (f : Nat → Nat) :
    ∀ k : Nat, prod1Int (fun i => (f i : Int)) k = (prod1 f k : Int)
  | 0 => rfl
  | k + 1 => by
    simp only [prod1Int, prod1, Int.natCast_mul]
    rw [prod1Int_ofNat f k]

/-- Count of `i ∈ {1, ..., k}` for which `(5 * i) % p > p / 2`. -/
def gauss5Count (p : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => gauss5Count p k + (if (5 * (k + 1)) % p ≤ p / 2 then 0 else 1)

theorem prod1Int_gauss5_neg_count {p : Nat} (hp7 : 7 ≤ p) :
    ∀ k : Nat,
      (p : Int) ∣ (prod1Int (fun i => ((5 * i : Nat) : Int)) k -
                   ((-1 : Int) ^ gauss5Count p k) * prod1Int (fun i => (gauss5Map p i : Int)) k) := by
  intro k
  induction k with
  | zero => simp [prod1Int, gauss5Count]
  | succ k ih =>
    simp only [prod1Int, gauss5Count]
    let A := prod1Int (fun i => ((5 * i : Nat) : Int)) k
    let B := prod1Int (fun i => (gauss5Map p i : Int)) k
    let t := ((5 * (k + 1) : Nat) : Int)
    let r := (5 * (k + 1)) % p
    let q := (5 * (k + 1)) / p
    let c0 := gauss5Count p k
    have hdiv : (5 * (k + 1) : Nat) = p * q + r := (Nat.div_add_mod (5 * (k + 1)) p).symm
    have ht_eq : t = (p : Int) * (q : Int) + (r : Int) := by
      change ((5 * (k + 1) : Nat) : Int) = (p : Int) * (q : Int) + (r : Int)
      omega
    rcases ih with ⟨m, hm⟩
    have hm' : A - (-1 : Int) ^ c0 * B = (p : Int) * m := hm
    by_cases hle : r ≤ p / 2
    · have hg : gauss5Map p (k + 1) = r := by unfold gauss5Map; simp [r, hle]
      have hif : (if (5 * (k + 1)) % p ≤ p / 2 then 0 else 1) = 0 := by simp [r, hle]
      rw [hif, Nat.add_zero, hg]
      refine ⟨m * t + (-1 : Int) ^ c0 * B * (q : Int), ?_⟩
      change A * t - (-1 : Int) ^ c0 * (B * (r : Int)) =
             (p : Int) * (m * t + (-1 : Int) ^ c0 * B * (q : Int))
      have hr_eq : (r : Int) = t - (p : Int) * (q : Int) := by omega
      rw [hr_eq]
      have : A * t - (-1 : Int) ^ c0 * (B * (t - (p : Int) * (q : Int))) =
             (A - (-1 : Int) ^ c0 * B) * t + (p : Int) * ((-1 : Int) ^ c0 * B * (q : Int)) := by grind
      rw [this, hm']; grind
    · have hg : gauss5Map p (k + 1) = p - r := by unfold gauss5Map; simp [r, hle]
      have hif : (if (5 * (k + 1)) % p ≤ p / 2 then 0 else 1) = 1 := by simp [r, hle]
      rw [hif, hg]
      have hr_lt : r < p := Nat.mod_lt _ (by omega)
      have hcast : ((p - r : Nat) : Int) = (p : Int) - (r : Int) := by omega
      have hsub : ((p - r : Nat) : Int) = (p : Int) * ((q : Int) + 1) - t := by
        rw [hcast, ht_eq]; grind
      rw [hsub]
      have hpow : (-1 : Int) ^ (c0 + 1) = -((-1 : Int) ^ c0) := by rw [Int.pow_succ]; omega
      refine ⟨m * t + (-1 : Int) ^ c0 * B * ((q : Int) + 1), ?_⟩
      change A * t - (-1 : Int) ^ (c0 + 1) * (B * ((p : Int) * ((q : Int) + 1) - t)) =
             (p : Int) * (m * t + (-1 : Int) ^ c0 * B * ((q : Int) + 1))
      rw [hpow]
      have : A * t - -((-1 : Int) ^ c0) * (B * ((p : Int) * ((q : Int) + 1) - t)) =
             (A - (-1 : Int) ^ c0 * B) * t + (p : Int) * ((-1 : Int) ^ c0 * B * ((q : Int) + 1)) := by grind
      rw [this, hm']; grind

/-- Closed-form count for `gauss5Count p k` when `k ≤ (p - 1) / 2`. -/
def gauss5Closed (p k : Nat) : Nat :=
  let c1 := if k ≤ p / 10 then 0 else if k ≤ p / 5 then k - p / 10 else p / 5 - p / 10
  let c2 := if k ≤ (3 * p) / 10 then 0 else if k ≤ (2 * p) / 5 then k - (3 * p) / 10 else (2 * p) / 5 - (3 * p) / 10
  c1 + c2

theorem gauss5Count_eq_closed {p : Nat} (hp7 : 7 ≤ p) (hodd : p % 2 = 1) (hnd5 : p % 5 ≠ 0) :
    ∀ k : Nat, k ≤ (p - 1) / 2 → gauss5Count p k = gauss5Closed p k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [gauss5Count, gauss5Closed]
  | succ k ih =>
    intro hk_le
    have ih' := ih (by omega)
    simp only [gauss5Count, ih']
    have hrem : (5 * (k + 1)) % p =
        if 5 * (k + 1) < p then 5 * (k + 1)
        else if 5 * (k + 1) < 2 * p then 5 * (k + 1) - p
        else 5 * (k + 1) - 2 * p := by
      by_cases h1 : 5 * (k + 1) < p
      · simp [h1, Nat.mod_eq_of_lt h1]
      · by_cases h2 : 5 * (k + 1) < 2 * p
        · have : (5 * (k + 1)) % p = 5 * (k + 1) - p := by
            calc (5 * (k + 1)) % p
                = (p + (5 * (k + 1) - p)) % p := by congr 1; omega
              _ = (5 * (k + 1) - p) % p := Nat.add_mod_left _ _
              _ = 5 * (k + 1) - p := Nat.mod_eq_of_lt (by omega)
          simp [h1, h2, this]
        · have : (5 * (k + 1)) % p = 5 * (k + 1) - 2 * p := by
            calc (5 * (k + 1)) % p
                = (p * 2 + (5 * (k + 1) - 2 * p)) % p := by congr 1; omega
              _ = (5 * (k + 1) - 2 * p) % p := Nat.mul_add_mod _ _ _
              _ = 5 * (k + 1) - 2 * p := Nat.mod_eq_of_lt (by omega)
          simp [h1, h2, this]
    rw [hrem]
    unfold gauss5Closed
    by_cases ha : k + 1 ≤ p / 10
    · have ha' : k ≤ p / 10 := by omega
      have hb1 : k + 1 ≤ (3 * p) / 10 := by omega
      have hb2 : k ≤ (3 * p) / 10 := by omega
      have hlt : 5 * (k + 1) < p := by omega
      have hle : 5 * (k + 1) ≤ p / 2 := by omega
      simp [ha, ha', hb1, hb2, hlt, hle]
    · by_cases hb : k + 1 ≤ p / 5
      · have hb' : k ≤ p / 5 := by omega
        have hc1 : k + 1 ≤ (3 * p) / 10 := by omega
        have hc2 : k ≤ (3 * p) / 10 := by omega
        have hlt : 5 * (k + 1) < p := by omega
        have hgt : ¬ (5 * (k + 1) ≤ p / 2) := by omega
        by_cases hak : k ≤ p / 10 <;> simp [ha, hb, hb', hc1, hc2, hlt, hgt, hak] <;> omega
      · by_cases hc : k + 1 ≤ (3 * p) / 10
        · have hc' : k ≤ (3 * p) / 10 := by omega
          have hlt1 : ¬ (5 * (k + 1) < p) := by omega
          have hlt2 : 5 * (k + 1) < 2 * p := by omega
          have hle : 5 * (k + 1) - p ≤ p / 2 := by omega
          have hak : ¬ (k ≤ p / 10) := by omega
          by_cases hbk : k ≤ p / 5 <;> simp [ha, hb, hc, hc', hlt1, hlt2, hle, hak, hbk] <;> omega
        · by_cases hd : k + 1 ≤ (2 * p) / 5
          · have hd' : k ≤ (2 * p) / 5 := by omega
            have hlt1 : ¬ (5 * (k + 1) < p) := by omega
            have hlt2 : 5 * (k + 1) < 2 * p := by omega
            have hgt : ¬ (5 * (k + 1) - p ≤ p / 2) := by omega
            have hak : ¬ (k ≤ p / 10) := by omega
            have hbk : ¬ (k ≤ p / 5) := by omega
            by_cases hck : k ≤ (3 * p) / 10 <;> simp [ha, hb, hc, hd, hd', hlt1, hlt2, hgt, hak, hbk, hck] <;> omega
          · have hlt1 : ¬ (5 * (k + 1) < p) := by omega
            have hlt2 : ¬ (5 * (k + 1) < 2 * p) := by omega
            have hle : 5 * (k + 1) - 2 * p ≤ p / 2 := by omega
            have hak : ¬ (k ≤ p / 10) := by omega
            have hbk : ¬ (k ≤ p / 5) := by omega
            by_cases hck : k ≤ (3 * p) / 10 <;> by_cases hdk : k ≤ (2 * p) / 5 <;>
              simp [ha, hb, hc, hd, hlt1, hlt2, hle, hak, hbk, hck, hdk] <;> omega

/-- **Quadratic Reciprocity for `5` (from scratch via Gauss's Lemma)**:
    if `p ≥ 7` is prime and `p ∣ a^2 - 5`, then `p % 5 = 1 ∨ p % 5 = 4`. -/
theorem five_qr_mod_five {p : Nat} (hp : IsPrime p) (hp7 : 7 ≤ p)
    {a : Int} (hqr : (p : Int) ∣ (a * a - 5)) :
    p % 5 = 1 ∨ p % 5 = 4 := by
  have hodd : p % 2 = 1 := by
    rcases (by omega : p % 2 = 0 ∨ p % 2 = 1) with h0 | h1
    · exfalso; rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    · exact h1
  have hnd5 : p % 5 ≠ 0 := by
    intro h0; rcases hp.2 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  let h := (p - 1) / 2
  have hh : 2 * h = p - 1 := by omega
  have ha_ndvd : ¬ p ∣ a.natAbs := by
    intro hd
    have h5 : (p : Int) ∣ 5 := by
      rcases Int.ofNat_dvd_left.mpr hd with ⟨k, rfl⟩
      rcases hqr with ⟨m, hm⟩
      refine ⟨(p : Int) * k * k - m, ?_⟩; grind
    have h5_nat : p ∣ 5 := Int.ofNat_dvd.mp h5
    have := Nat.le_of_dvd (by decide) h5_nat; omega
  have hflt : a.natAbs ^ (p - 1) % p = 1 := fermat_little_nat hp ha_ndvd
  have hsq_eq : (p : Int) ∣ ((a.natAbs : Int) ^ 2 - 5) := by
    have : (a.natAbs : Int) ^ 2 = a * a := by
      rw [Int.pow_succ, Int.pow_one, Int.natAbs_mul_self']
    rw [this]; exact hqr
  have hpow_congr : ∀ k : Nat, (p : Int) ∣ ((a.natAbs : Int) ^ (2 * k) - (5 : Int) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨m1, hm1⟩
      rcases hsq_eq with ⟨m2, hm2⟩
      refine ⟨m1 * (a.natAbs : Int) ^ 2 + (5 : Int) ^ k * m2, ?_⟩
      have h1 : (a.natAbs : Int) ^ (2 * (k + 1)) = (a.natAbs : Int) ^ (2 * k) * (a.natAbs : Int) ^ 2 := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, Int.pow_add]
      have h2 : (5 : Int) ^ (k + 1) = (5 : Int) ^ k * 5 := Int.pow_succ 5 k
      rw [h1, h2]
      have : (a.natAbs : Int) ^ (2 * k) * (a.natAbs : Int) ^ 2 - (5 : Int) ^ k * 5 =
             ((a.natAbs : Int) ^ (2 * k) - (5 : Int) ^ k) * (a.natAbs : Int) ^ 2 +
             (5 : Int) ^ k * ((a.natAbs : Int) ^ 2 - 5) := by grind
      rw [this, hm1, hm2]; grind
  have h5h_eq1 : (p : Int) ∣ ((5 : Int) ^ h - 1) := by
    have h1 := hpow_congr h
    rw [hh] at h1
    have h2 : (p : Int) ∣ ((a.natAbs : Int) ^ (p - 1) - 1) := by
      have hcast : ((a.natAbs ^ (p - 1) : Nat) : Int) = (a.natAbs : Int) ^ (p - 1) := by
        clear h1 hflt
        induction (p - 1) with
        | zero => rfl
        | succ n ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
      rw [← hcast]
      have hdiv := Nat.div_add_mod (a.natAbs ^ (p - 1)) p
      rw [hflt] at hdiv
      refine ⟨(a.natAbs ^ (p - 1) / p : Nat), ?_⟩
      omega
    rcases h1 with ⟨m1, hm1⟩
    rcases h2 with ⟨m2, hm2⟩
    refine ⟨m2 - m1, ?_⟩; grind
  have hgauss := prod1Int_gauss5_neg_count hp7 h
  have hperm := gauss5_perm_prod hp hp7 hodd hnd5
  have hlhs : prod1Int (fun i => ((5 * i : Nat) : Int)) h = (5 : Int) ^ h * (prod1 id h : Int) := by
    rw [prod1Int_ofNat (fun i => 5 * i) h, prod1_mul_const 5 h, Int.natCast_mul]
    congr 1
  have hrhs : prod1Int (fun i => (gauss5Map p i : Int)) h = (prod1 id h : Int) := by
    rw [prod1Int_ofNat (gauss5Map p) h, hperm]
  rw [hlhs, hrhs] at hgauss
  have hfac : (5 : Int) ^ h * (prod1 id h : Int) -
              (-1 : Int) ^ gauss5Count p h * (prod1 id h : Int) =
              ((5 : Int) ^ h - (-1 : Int) ^ gauss5Count p h) * (prod1 id h : Int) := by grind
  rw [hfac] at hgauss
  have hcop_fact : Nat.gcd p (prod1 id h) = 1 := prod1_id_coprime hp h (by omega)
  have hndvd_fact : ¬ (p : Int) ∣ (prod1 id h : Int) := by
    intro hd
    have : p ∣ Nat.gcd p (prod1 id h) := Nat.dvd_gcd (Nat.dvd_refl p) (Int.ofNat_dvd.mp hd)
    rw [hcop_fact] at this
    have := Nat.le_of_dvd (by decide) this; omega
  have h5h_sgn : (p : Int) ∣ ((5 : Int) ^ h - (-1 : Int) ^ gauss5Count p h) := by
    rcases prime_dvd_mul_int hp hgauss with hleft | hright
    · exact hleft
    · exact absurd hright hndvd_fact
  have hdiff : (p : Int) ∣ (1 - (-1 : Int) ^ gauss5Count p h) := by
    rcases h5h_eq1 with ⟨m1, hm1⟩
    rcases h5h_sgn with ⟨m2, hm2⟩
    refine ⟨m2 - m1, ?_⟩; grind
  have hc_even : gauss5Count p h % 2 = 0 := by
    by_cases hpar : gauss5Count p h % 2 = 0
    · exact hpar
    · exfalso
      have hneg1 : (-1 : Int) ^ gauss5Count p h = -1 := by
        have hq : gauss5Count p h = 2 * (gauss5Count p h / 2) + 1 := by omega
        rw [hq, Int.pow_add, Int.pow_mul]
        have hsq1 : ((-1 : Int) ^ 2) = 1 := by decide
        rw [hsq1, Int.one_pow, Int.one_mul, Int.pow_one]
      rw [hneg1] at hdiff
      have h2 : (p : Int) ∣ 2 := by
        have : (1 : Int) - -1 = 2 := by decide
        rwa [this] at hdiff
      have h2_nat : p ∣ 2 := Int.ofNat_dvd.mp h2
      have := Nat.le_of_dvd (by decide) h2_nat; omega
  rw [gauss5Count_eq_closed hp7 hodd hnd5 h (Nat.le_refl h)] at hc_even
  unfold gauss5Closed at hc_even
  have hc1 : ¬ (h ≤ p / 10) := by omega
  have hc2 : ¬ (h ≤ p / 5) := by omega
  have hc3 : ¬ (h ≤ (3 * p) / 10) := by omega
  have hc4 : ¬ (h ≤ (2 * p) / 5) := by omega
  simp only [hc1, hc2, hc3, hc4, ite_false] at hc_even
  have hp10 : p = 10 * (p / 10) + p % 10 := (Nat.div_add_mod p 10).symm
  have hr : p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by omega
  rcases hr with hr | hr | hr | hr
  · left; omega
  · exfalso; omega
  · exfalso; omega
  · right; omega

/-- Every prime `p ≠ 5` dividing `W_5(y) = 16 y^4 - 20 y^2 + 5` satisfies `p % 5 = 1 ∨ p % 5 = 4`. -/
theorem W5_prime_factor_mod5 {p : Nat} (hp : IsPrime p) (hp5 : p ≠ 5)
    {y : Int} (hdvd : (p : Int) ∣ chebW5 y) :
    p % 5 = 1 ∨ p % 5 = 4 := by
  have hneq2 : p ≠ 2 := by
    intro h2; subst h2
    have hodd : chebW5 y % 2 = 1 := by
      unfold chebW5
      have : 16 * y ^ 4 - 20 * y ^ 2 + 5 = 2 * (8 * y ^ 4 - 10 * y ^ 2 + 2) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; decide
    rcases hdvd with ⟨k, hk⟩
    have : chebW5 y % 2 = 0 := by rw [hk]; exact Int.mul_emod_right 2 k
    omega
  have hneq3 : p ≠ 3 := by
    intro h3; subst h3
    have h4w := four_mul_W5_eq y
    have hdiv3 : (3 : Int) ∣ ((8 * y ^ 2 - 5) * (8 * y ^ 2 - 5) - 5) := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨4 * k, ?_⟩
      have : (8 * y ^ 2 - 5) ^ 2 = (8 * y ^ 2 - 5) * (8 * y ^ 2 - 5) := by simp [Int.pow_succ, Int.pow_zero]
      rw [← this, ← h4w, hk]; grind
    let a := 8 * y ^ 2 - 5
    let r := a % 3
    have hq : a = 3 * (a / 3) + r := by have := Int.emod_add_mul_ediv a 3; omega
    have hr : 0 ≤ r ∧ r < 3 := ⟨Int.emod_nonneg a (by decide), Int.emod_lt_of_pos a (by decide)⟩
    rcases hdiv3 with ⟨m, hm⟩
    have hmod3 : (r * r - 5) % 3 = 0 := by
      have : a * a - 5 = 3 * (3 * (a / 3) * (a / 3) + 2 * (a / 3) * r) + (r * r - 5) := by rw [hq]; grind
      have h0 : (a * a - 5) % 3 = 0 := by rw [hm]; exact Int.mul_emod_right 3 m
      rw [this, Int.mul_add_emod_self_left] at h0; exact h0
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with h | h | h <;> rw [h] at hmod3 <;> omega
  have hp7 : 7 ≤ p := by
    have hp2 := hp.1
    have hneq4 : p ≠ 4 := fun h4 => by
      subst h4; rcases hp.2 2 (by decide) with h | h <;> omega
    have hneq6 : p ≠ 6 := fun h6 => by
      subst h6; rcases hp.2 2 (by decide) with h | h <;> omega
    omega
  apply five_qr_mod_five hp hp7 (a := 8 * y ^ 2 - 5)
  rcases hdvd with ⟨k, hk⟩
  refine ⟨4 * k, ?_⟩
  have h4w := four_mul_W5_eq y
  have hsq : (8 * y ^ 2 - 5) ^ 2 = (8 * y ^ 2 - 5) * (8 * y ^ 2 - 5) := by simp [Int.pow_succ, Int.pow_zero]
  rw [← hsq, ← h4w, hk]; grind

/-- Every prime `p` dividing `W_5(5z)/5 = 2000 z^4 - 100 z^2 + 1` satisfies `p % 5 = 1 ∨ p % 5 = 4`. -/
theorem W5_div5_prime_factor_mod5 {p : Nat} (hp : IsPrime p)
    {z : Int} (hdvd : (p : Int) ∣ chebW5Div5 z) :
    p % 5 = 1 ∨ p % 5 = 4 := by
  have hneq5 : p ≠ 5 := by
    intro h5; subst h5
    have hmod : chebW5Div5 z % 5 = 1 := by
      unfold chebW5Div5
      have : 2000 * z ^ 4 - 100 * z ^ 2 + 1 = 5 * (400 * z ^ 4 - 20 * z ^ 2) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; decide
    rcases hdvd with ⟨k, hk⟩
    have : chebW5Div5 z % 5 = 0 := by rw [hk]; exact Int.mul_emod_right 5 k
    omega
  have hdvd_W5 : (p : Int) ∣ chebW5 (5 * z) := by
    have heq : chebW5 (5 * z) = 5 * chebW5Div5 z := by
      unfold chebW5 chebW5Div5
      simp [Int.pow_succ, Int.pow_zero]; grind
    rw [heq]
    exact Int.dvd_mul_of_dvd_right hdvd
  exact W5_prime_factor_mod5 hp hneq5 hdvd_W5

/-! ### 5. Cube-Kernel Mod-8 Locks & Sharp Lower Bound `v ≥ 29` -/

private theorem odd_sq_mod8 (u : Int) (hu : u % 2 = 1) : (u * u) % 8 = 1 := by
  let q := u / 8
  let r := u % 8
  have hq : u = 8 * q + r := by have := Int.emod_add_mul_ediv u 8; omega
  have hr_range : 0 ≤ r ∧ r < 8 := ⟨Int.emod_nonneg u (by decide), Int.emod_lt_of_pos u (by decide)⟩
  have hr_odd : r % 2 = 1 := by
    have : u % 2 = r % 2 := by
      rw [hq]; have : 8 * q + r = 2 * (4 * q) + r := by grind
      rw [this, Int.mul_add_emod_self_left]
    omega
  have hmod : (u * u) % 8 = (r * r) % 8 := by
    have : u * u = 8 * (8 * q * q + 2 * q * r) + r * r := by rw [hq]; grind
    rw [this, Int.mul_add_emod_self_left]
  rw [hmod]
  have : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

private theorem cube_mod8_of_odd (v : Int) (hv : v % 2 = 1) : (v ^ 3) % 8 = v % 8 := by
  have hsq := odd_sq_mod8 v hv
  have hv3 : v ^ 3 = (v * v) * v := by simp [Int.pow_succ, Int.pow_zero]
  rw [hv3]
  have h1 := Int.emod_add_mul_ediv (v * v) 8
  rw [hsq] at h1
  let q := (v * v) / 8
  have hvv : v * v = 8 * q + 1 := by omega
  have : (v * v) * v = 8 * (q * v) + v := by rw [hvv]; grind
  rw [this, Int.mul_add_emod_self_left]

/-- **Mod-8 Cube-Kernel Lock (Branch 1, `2 ∣ y`)**:
    For any even `y`, if `W_5(y) = u^2 * v^3`, then `v % 8 = 5`. -/
theorem W5_even_cube_kernel_mod8 {y u v : Int} (hy : 2 ∣ y)
    (heq : chebW5 y = u ^ 2 * v ^ 3) : v % 8 = 5 := by
  rcases hy with ⟨w, rfl⟩
  have hlhs8 : chebW5 (2 * w) % 8 = 5 := by
    unfold chebW5
    have : 16 * (2 * w) ^ 4 - 20 * (2 * w) ^ 2 + 5 =
           8 * (32 * w ^ 4 - 10 * w ^ 2) + 5 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    rw [this, Int.mul_add_emod_self_left]; decide
  have hlhs2 : (u ^ 2 * v ^ 3) % 2 = 1 := by
    have h2 : chebW5 (2 * w) % 2 = 1 := by
      have : chebW5 (2 * w) = 8 * (chebW5 (2 * w) / 8) + 5 := by
        have := Int.emod_add_mul_ediv (chebW5 (2 * w)) 8; omega
      rw [this]
      have : 8 * (chebW5 (2 * w) / 8) + 5 = 2 * (4 * (chebW5 (2 * w) / 8) + 2) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; decide
    rw [← heq]; exact h2
  have hu_odd : u % 2 = 1 := by
    rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with h0 | h1
    · exfalso
      rcases Int.dvd_of_emod_eq_zero h0 with ⟨k, rfl⟩
      have : ((2 * k) ^ 2 * v ^ 3) % 2 = 0 := by
        have : (2 * k) ^ 2 * v ^ 3 = 2 * (2 * k * k * v ^ 3) := by
          simp [Int.pow_succ, Int.pow_zero]; grind
        rw [this]; exact Int.mul_emod_right 2 _
      omega
    · exact h1
  have hv_odd : v % 2 = 1 := by
    rcases (by omega : v % 2 = 0 ∨ v % 2 = 1) with h0 | h1
    · exfalso
      rcases Int.dvd_of_emod_eq_zero h0 with ⟨k, rfl⟩
      have : (u ^ 2 * (2 * k) ^ 3) % 2 = 0 := by
        have : u ^ 2 * (2 * k) ^ 3 = 2 * (u ^ 2 * (4 * k * k * k)) := by
          simp [Int.pow_succ, Int.pow_zero]; grind
        rw [this]; exact Int.mul_emod_right 2 _
      omega
    · exact h1
  have hu8 : (u ^ 2) % 8 = 1 := by
    have : u ^ 2 = u * u := by simp [Int.pow_succ, Int.pow_zero]
    rw [this]; exact odd_sq_mod8 u hu_odd
  have hv38 : (v ^ 3) % 8 = v % 8 := cube_mod8_of_odd v hv_odd
  have hprod8 : (u ^ 2 * v ^ 3) % 8 = v % 8 := by
    rw [Int.mul_emod, hu8, hv38, Int.one_mul, Int.emod_emod]
  rw [← heq, hlhs8] at hprod8
  exact hprod8.symm

/-- For every even `y`, `W_5(y) = 16 y^4 - 20 y^2 + 5` is never a square. -/
theorem W5_even_not_square {y u : Int} (hy : 2 ∣ y) : chebW5 y ≠ u ^ 2 := by
  intro heq
  have h5 := W5_even_cube_kernel_mod8 hy (u := u) (v := 1) (by rw [heq]; simp)
  omega

/-- **Mod-8 Cube-Kernel Lock (Branch 2, `y = 5 z`, `2 ∣ z`)**:
    For any even `z`, if `2000 z^4 - 100 z^2 + 1 = u^2 * v^3`, then `v % 8 = 1`. -/
theorem W5_div5_even_cube_kernel_mod8 {z u v : Int} (hz : 2 ∣ z)
    (heq : chebW5Div5 z = u ^ 2 * v ^ 3) : v % 8 = 1 := by
  rcases hz with ⟨w, rfl⟩
  have hlhs8 : chebW5Div5 (2 * w) % 8 = 1 := by
    unfold chebW5Div5
    have : 2000 * (2 * w) ^ 4 - 100 * (2 * w) ^ 2 + 1 =
           8 * (4000 * w ^ 4 - 50 * w ^ 2) + 1 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    rw [this, Int.mul_add_emod_self_left]; decide
  have hlhs2 : (u ^ 2 * v ^ 3) % 2 = 1 := by
    have h2 : chebW5Div5 (2 * w) % 2 = 1 := by
      have : chebW5Div5 (2 * w) = 8 * (chebW5Div5 (2 * w) / 8) + 1 := by
        have := Int.emod_add_mul_ediv (chebW5Div5 (2 * w)) 8; omega
      rw [this]
      have : 8 * (chebW5Div5 (2 * w) / 8) + 1 = 2 * (4 * (chebW5Div5 (2 * w) / 8)) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; decide
    rw [← heq]; exact h2
  have hu_odd : u % 2 = 1 := by
    rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with h0 | h1
    · exfalso
      rcases Int.dvd_of_emod_eq_zero h0 with ⟨k, rfl⟩
      have : ((2 * k) ^ 2 * v ^ 3) % 2 = 0 := by
        have : (2 * k) ^ 2 * v ^ 3 = 2 * (2 * k * k * v ^ 3) := by
          simp [Int.pow_succ, Int.pow_zero]; grind
        rw [this]; exact Int.mul_emod_right 2 _
      omega
    · exact h1
  have hv_odd : v % 2 = 1 := by
    rcases (by omega : v % 2 = 0 ∨ v % 2 = 1) with h0 | h1
    · exfalso
      rcases Int.dvd_of_emod_eq_zero h0 with ⟨k, rfl⟩
      have : (u ^ 2 * (2 * k) ^ 3) % 2 = 0 := by
        have : u ^ 2 * (2 * k) ^ 3 = 2 * (u ^ 2 * (4 * k * k * k)) := by
          simp [Int.pow_succ, Int.pow_zero]; grind
        rw [this]; exact Int.mul_emod_right 2 _
      omega
    · exact h1
  have hu8 : (u ^ 2) % 8 = 1 := by
    have : u ^ 2 = u * u := by simp [Int.pow_succ, Int.pow_zero]
    rw [this]; exact odd_sq_mod8 u hu_odd
  have hv38 : (v ^ 3) % 8 = v % 8 := cube_mod8_of_odd v hv_odd
  have hprod8 : (u ^ 2 * v ^ 3) % 8 = v % 8 := by
    rw [Int.mul_emod, hu8, hv38, Int.one_mul, Int.emod_emod]
  rw [← heq, hlhs8] at hprod8
  exact hprod8.symm

/-- **Unbounded Cube-Kernel Lower Bound `29 ≤ v` (Branch 1, `2 ∣ y`, `5 ∤ y`)**:
    Combining `v % 8 = 5`, `5 ∤ v`, and `W5_prime_factor_mod5` eliminates `v ∈ {1, 5, 13, 21}`,
    forcing every positive cube-kernel `v` of `W_5(y) = u^2 * v^3` to satisfy `29 ≤ v`. -/
theorem W5_even_cube_kernel_ge_29 {y u v : Int} (hy : 2 ∣ y) (hnd5 : ¬ (5 : Int) ∣ y)
    (hv_pos : 0 < v) (heq : chebW5 y = u ^ 2 * v ^ 3) : 29 ≤ v := by
  have hv8 := W5_even_cube_kernel_mod8 hy heq
  have hv_dvd_W5 : v ∣ chebW5 y := ⟨u ^ 2 * v ^ 2, by rw [heq]; simp [Int.pow_succ, Int.pow_zero]; grind⟩
  have h5_ndvd_W5 : ¬ (5 : Int) ∣ chebW5 y := by
    intro h5w
    unfold chebW5 at h5w
    have h5y4 : (5 : Int) ∣ (16 * y ^ 4) := by
      rcases h5w with ⟨k, hk⟩
      refine ⟨k + 4 * y ^ 2 - 1, ?_⟩; grind
    have hp5 : IsPrime 5 := ⟨by decide, fun d hd => by
      have hle := Nat.le_of_dvd (by decide) hd
      have hpos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hd; rcases hd with ⟨k, hk⟩; simp at hk)
      have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hd (by decide)
      · exact absurd hd (by decide)
      · exact absurd hd (by decide)
      · exact Or.inr rfl⟩
    have h5y : (5 : Int) ∣ y := by
      rcases prime_dvd_mul_int hp5 h5y4 with h16 | hy4
      · exact absurd (Int.ofNat_dvd.mp h16) (by decide)
      · rw [show y ^ 4 = y * (y * (y * y)) by simp [Int.pow_succ, Int.pow_zero]; grind] at hy4
        rcases prime_dvd_mul_int hp5 hy4 with h | hy3
        · exact h
        · rcases prime_dvd_mul_int hp5 hy3 with h | hy2
          · exact h
          · rcases prime_dvd_mul_int hp5 hy2 with h | h <;> exact h
    exact hnd5 h5y
  have h5_ndvd_v : ¬ (5 : Int) ∣ v := fun h5v => h5_ndvd_W5 (Int.dvd_trans h5v hv_dvd_W5)
  have h13_ndvd_v : ¬ (13 : Int) ∣ v := by
    intro h13v
    have hp13 : IsPrime 13 := ⟨by decide, fun d hd => by
      have hle := Nat.le_of_dvd (by decide) hd
      have hpos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hd; rcases hd with ⟨k, hk⟩; simp at hk)
      have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨
                    d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      all_goals try exact absurd hd (by decide)
      exact Or.inr rfl⟩
    have hmod := W5_prime_factor_mod5 hp13 (by decide) (Int.dvd_trans h13v hv_dvd_W5)
    omega
  have h3_ndvd_v : ¬ (3 : Int) ∣ v := by
    intro h3v
    have hp3 : IsPrime 3 := ⟨by decide, fun d hd => by
      have hle := Nat.le_of_dvd (by decide) hd
      have hpos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hd; rcases hd with ⟨k, hk⟩; simp at hk)
      have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hd (by decide)
      · exact Or.inr rfl⟩
    have hmod := W5_prime_factor_mod5 hp3 (by decide) (Int.dvd_trans h3v hv_dvd_W5)
    omega
  by_cases hlt : v < 29
  · exfalso
    have : v = 5 ∨ v = 13 ∨ v = 21 := by omega
    rcases this with rfl | rfl | rfl
    · exact h5_ndvd_v (Int.dvd_refl 5)
    · exact h13_ndvd_v (Int.dvd_refl 13)
    · exact h3_ndvd_v ⟨7, by decide⟩
  · omega

#print axioms chebT5_eq_mul_W5
#print axioms four_mul_W5_eq
#print axioms four_mul_W5_div5_eq
#print axioms powerful_mul_W5_not_dvd5
#print axioms powerful_mul_W5_dvd5
#print axioms five_qr_mod_five
#print axioms W5_prime_factor_mod5
#print axioms W5_div5_prime_factor_mod5
#print axioms W5_even_cube_kernel_mod8
#print axioms W5_even_not_square
#print axioms W5_div5_even_cube_kernel_mod8
#print axioms W5_even_cube_kernel_ge_29

end ChebyshevW5Structure
