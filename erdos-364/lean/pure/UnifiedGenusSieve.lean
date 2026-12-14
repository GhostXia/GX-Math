/-
  Entry 030: Unified Computable Genus Sieve for b^3 t^2 = a^3 s^2 + 2
  & Unbounded Kernel-Certified Elimination of All 93 Genus-Obstructed Pairs (d = a b ≤ 1000)
  Zero-dependency pure Lean 4 (no Mathlib, no sorry, no native_decide, standard axioms only).

  Packages the mod-8 endpoint obstruction and the bidirectional Euler-Legendre obstructions
  (Entry 029) into a single fast kernel-reducible boolean sieve `genusKilled a b w : Bool`
  using fuel-based binary modular exponentiation `modPow`.

  Main theorems:
  1. `cubePair_mod8_obstruction`: Any `s t : Nat` with `b^3 * t^2 = a^3 * s^2 + 2` forces
       `a % 2 = 1`, `b % 2 = 1`, and `b % 8 = (a + 2) % 8`.
  2. `b1_killed_by_prime_3_or_5_mod8`: For `b = 1`, if `a` has ANY prime divisor
       `q % 8 = 3 ∨ q % 8 = 5`, then `∀ s t : Nat, t^2 ≠ a^3 * s^2 + 2`.
  3. `no_cubePair_of_genusKilled`: Soundness of the unified computable sieve `genusKilled a b w`:
       `genusKilled a b w = true → ∀ s t : Nat, b^3 * t^2 ≠ a^3 * s^2 + 2`.
  4. `certified_93_genus_eliminations`: Pure kernel `rfl` certificate eliminating ALL 93
       genus-obstructed admissible coprime squarefree pairs `(a, b)` with `d = a * b ≤ 1000`
       unconditionally for ALL `s t : Nat` (no upper bound on `X`!).
-/

namespace UnifiedGenusSieve

/-! ### 1. Mod-8 Endpoint Obstruction (`a, b` odd and `b ≡ a + 2 mod 8`) -/

theorem cubePair_mod8_obstruction {a b s t : Nat}
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2) :
    a % 2 = 1 ∧ b % 2 = 1 ∧ b % 8 = (a + 2) % 8 := by
  -- Helper: x^2 % 8 ∈ {0, 1, 4} and x^3 % 8
  have hsq8 : ∀ x : Nat, (x % 2 = 0 → x ^ 2 % 4 = 0) ∧ (x % 2 = 1 → x ^ 2 % 8 = 1) := by
    intro x
    constructor
    · intro h0
      have hx : x = 2 * (x / 2) := by omega
      have : x ^ 2 = 4 * ((x / 2) * (x / 2)) := by
        rw [hx]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
      rw [this, Nat.mul_mod_right]
    · intro h1
      have hmod : x ^ 2 % 8 = ((x % 8) ^ 2) % 8 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; rw [Nat.mul_mod]
      rw [hmod]
      have hc : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
      rcases hc with h | h | h | h <;> rw [h] <;> decide
  have hcube_even : ∀ x : Nat, x % 2 = 0 → x ^ 3 % 8 = 0 := by
    intro x h0
    have hx : x = 2 * (x / 2) := by omega
    have : x ^ 3 = 8 * ((x / 2) * (x / 2) * (x / 2)) := by
      rw [hx]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
    rw [this, Nat.mul_mod_right]
  have hcube_odd : ∀ x : Nat, x % 2 = 1 → x ^ 3 % 8 = x % 8 := by
    intro x h1
    have hmod : x ^ 3 % 8 = ((x % 8) ^ 3) % 8 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [Nat.mul_mod, Nat.mul_mod x x, Nat.mul_mod ((x % 8 * (x % 8)) % 8), Nat.mod_mod, ← Nat.mul_mod]
    rw [hmod]
    have hc : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    rcases hc with h | h | h | h <;> rw [h] <;> decide
  -- Rule out any of a, b, s, t being even via mod 4
  have h4_eq : (b ^ 3 * t ^ 2) % 4 = (a ^ 3 * s ^ 2 + 2) % 4 := congrArg (· % 4) heq
  have ha_odd : a % 2 = 1 := by
    by_cases h0 : a % 2 = 0
    · exfalso
      have ha4_0 : a ^ 3 % 4 = 0 := by have := hcube_even a h0; omega
      have ha4 : (a ^ 3 * s ^ 2) % 4 = 0 := by rw [Nat.mul_mod, ha4_0]; simp
      have hrhs : (a ^ 3 * s ^ 2 + 2) % 4 = 2 := by rw [Nat.add_mod, ha4]
      rw [hrhs] at h4_eq
      by_cases hb0 : b % 2 = 0
      · have hb4_0 : b ^ 3 % 4 = 0 := by have := hcube_even b hb0; omega
        rw [Nat.mul_mod, hb4_0] at h4_eq; simp at h4_eq
      · by_cases ht0 : t % 2 = 0
        · have ht4_0 : t ^ 2 % 4 = 0 := (hsq8 t).1 ht0
          rw [Nat.mul_mod, ht4_0] at h4_eq; simp at h4_eq
        · have hbc := hcube_odd b (by omega); have hts := (hsq8 t).2 (by omega)
          have h8 : (b ^ 3 * t ^ 2) % 8 = b % 8 := by rw [Nat.mul_mod, hbc, hts, Nat.mul_one, Nat.mod_mod]
          omega
    · omega
  have hb_odd : b % 2 = 1 := by
    by_cases h0 : b % 2 = 0
    · exfalso
      have hb4_0 : b ^ 3 % 4 = 0 := by have := hcube_even b h0; omega
      have hlhs : (b ^ 3 * t ^ 2) % 4 = 0 := by rw [Nat.mul_mod, hb4_0]; simp
      rw [hlhs] at h4_eq
      by_cases hs0 : s % 2 = 0
      · have := (hsq8 s).1 hs0
        have : (a ^ 3 * s ^ 2) % 4 = 0 := by rw [Nat.mul_mod, this]; simp
        rw [Nat.add_mod, this] at h4_eq; omega
      · have hs1 : s % 2 = 1 := by omega
        have hac := hcube_odd a ha_odd
        have hss := (hsq8 s).2 hs1
        have hmod4 : (a ^ 3 * s ^ 2) % 4 = a % 4 := by
          have : (a ^ 3 * s ^ 2) % 8 = a % 8 := by rw [Nat.mul_mod, hac, hss, Nat.mul_one, Nat.mod_mod]
          omega
        rw [Nat.add_mod, hmod4] at h4_eq; omega
    · omega
  have hs_odd : s % 2 = 1 := by
    by_cases h0 : s % 2 = 0
    · exfalso
      have hss := (hsq8 s).1 h0
      have hrhs : (a ^ 3 * s ^ 2 + 2) % 4 = 2 := by rw [Nat.add_mod, Nat.mul_mod, hss]; simp
      rw [hrhs] at h4_eq
      by_cases ht0 : t % 2 = 0
      · have := (hsq8 t).1 ht0; rw [Nat.mul_mod, this] at h4_eq; simp at h4_eq
      · have hbc := hcube_odd b hb_odd; have hts := (hsq8 t).2 (by omega)
        have : (b ^ 3 * t ^ 2) % 8 = b % 8 := by rw [Nat.mul_mod, hbc, hts, Nat.mul_one, Nat.mod_mod]
        omega
    · omega
  have ht_odd : t % 2 = 1 := by
    by_cases h0 : t % 2 = 0
    · exfalso
      have hts := (hsq8 t).1 h0
      have hlhs : (b ^ 3 * t ^ 2) % 4 = 0 := by rw [Nat.mul_mod, hts]; simp
      rw [hlhs] at h4_eq
      have hac := hcube_odd a ha_odd; have hss := (hsq8 s).2 hs_odd
      have : (a ^ 3 * s ^ 2) % 8 = a % 8 := by rw [Nat.mul_mod, hac, hss, Nat.mul_one, Nat.mod_mod]
      have hmod4 : (a ^ 3 * s ^ 2) % 4 = a % 4 := by omega
      rw [Nat.add_mod, hmod4] at h4_eq; omega
    · omega
  refine ⟨ha_odd, hb_odd, ?_⟩
  have h8 := congrArg (· % 8) heq
  have hlhs8 : (b ^ 3 * t ^ 2) % 8 = b % 8 := by
    rw [Nat.mul_mod, hcube_odd b hb_odd, (hsq8 t).2 ht_odd, Nat.mul_one, Nat.mod_mod]
  have hrhs8 : (a ^ 3 * s ^ 2 + 2) % 8 = (a + 2) % 8 := by
    have : (a ^ 3 * s ^ 2) % 8 = a % 8 := by
      rw [Nat.mul_mod, hcube_odd a ha_odd, (hsq8 s).2 hs_odd, Nat.mul_one, Nat.mod_mod]
    rw [Nat.add_mod, this, ← Nat.add_mod]
  rw [hlhs8, hrhs8] at h8
  exact h8

/-! ### 2. Self-Contained Primality, Fermat's Little Theorem, and Euler-Legendre Obstructions -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem dvd_mul_of_coprime_aux {a b c : Nat} (hcop : Nat.gcd a b = 1) (h : a ∣ b * c) : a ∣ c := by
  have hg : Nat.gcd (a * c) (b * c) = Nat.gcd a b * c := Nat.gcd_mul_right a c b
  rw [hcop, Nat.one_mul] at hg
  have h1 : a ∣ a * c := Nat.dvd_mul_right a c
  have h2 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd h1 h
  rwa [hg] at h2

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | hp_eq
    · exact dvd_mul_of_coprime_aux h1 h
    · exfalso; exact ha (by rw [← hp_eq]; exact Nat.gcd_dvd_right p a)

theorem prime_coprime_of_lt {p a : Nat} (hp : IsPrime p) (ha0 : 0 < a) (hap : a < p) :
    Nat.gcd p a = 1 := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | hp_eq
  · exact h1
  · exfalso; have hpa : p ∣ a := by rw [← hp_eq]; exact Nat.gcd_dvd_right p a
    have := Nat.le_of_dvd ha0 hpa; omega

def prod1 (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prod1 f k * f (k + 1)

theorem prod1_mod_congr (p : Nat) (f g : Nat → Nat) :
    ∀ k : Nat, (∀ i, 1 ≤ i → i ≤ k → f i % p = g i % p) →
      prod1 f k % p = prod1 g k % p
  | 0, _ => rfl
  | k + 1, h => by
    simp only [prod1]
    rw [Nat.mul_mod, prod1_mod_congr p f g k (fun i hi1 hik => h i hi1 (by omega)),
        h (k + 1) (by omega) (Nat.le_refl _), ← Nat.mul_mod]

theorem prod1_mul_const (a : Nat) :
    ∀ k : Nat, prod1 (fun i => a * i) k = a ^ k * prod1 id k
  | 0 => by simp [prod1]
  | k + 1 => by
    simp only [prod1, id]
    rw [prod1_mul_const a k, Nat.pow_succ]
    rw [Nat.mul_assoc (a ^ k) (prod1 id k) (a * (k + 1)),
        Nat.mul_left_comm (prod1 id k) a (k + 1), ← Nat.mul_assoc (a ^ k) a]

theorem prod1_id_coprime {p : Nat} (hp : IsPrime p) :
    ∀ k : Nat, k < p → Nat.gcd p (prod1 id k) = 1
  | 0, _ => by simp [prod1]
  | k + 1, hk => by
    simp only [prod1, id]
    have ih := prod1_id_coprime hp k (by omega)
    have hcop_k1 := prime_coprime_of_lt hp (Nat.succ_pos k) hk
    rcases hp.2 _ (Nat.gcd_dvd_left p (prod1 id k * (k + 1))) with h1 | hp_eq
    · exact h1
    · exfalso
      rcases prime_dvd_mul hp (by rw [← hp_eq]; exact Nat.gcd_dvd_right _ _) with hA | hB
      · have : p ∣ Nat.gcd p (prod1 id k) := Nat.dvd_gcd (Nat.dvd_refl p) hA
        rw [ih] at this; have := Nat.le_of_dvd (by omega) this; have := hp.1; omega
      · have : p ∣ Nat.gcd p (k + 1) := Nat.dvd_gcd (Nat.dvd_refl p) hB
        rw [hcop_k1] at this; have := Nat.le_of_dvd (by omega) this; have := hp.1; omega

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
    · have hmem : x ∈ ys := by cases h with | head => exact absurd rfl hxy | tail _ hm => exact hm
      have hne : (y == x) = false := beq_false_of_ne hxy
      simp only [List.erase, hne, listProd]; rw [listProd_erase ys hmem, Nat.mul_left_comm]

theorem length_erase_of_mem {α : Type} [BEq α] [LawfulBEq α] {x : α} :
    ∀ l : List α, x ∈ l → (l.erase x).length + 1 = l.length
  | [], h => by cases h
  | y :: ys, h => by
    by_cases hxy : y = x
    · subst hxy; simp [List.erase]
    · have hmem : x ∈ ys := by cases h with | head => exact absurd rfl hxy | tail _ hm => exact hm
      have hne : (y == x) = false := beq_false_of_ne hxy
      simp only [List.erase, hne, List.length]; have := length_erase_of_mem ys hmem; omega

theorem mem_of_mem_erase {α : Type} [BEq α] [LawfulBEq α] {x y : α} :
    ∀ l : List α, y ∈ l.erase x → y ∈ l
  | [], h => by simp [List.erase] at h
  | z :: zs, h => by
    by_cases hzx : z = x
    · subst hzx; simp [List.erase] at h; exact List.Mem.tail _ h
    · have hne : (z == x) = false := beq_false_of_ne hzx
      simp only [List.erase, hne] at h
      cases h with | head => exact List.Mem.head _ | tail _ hm => exact List.Mem.tail _ (mem_of_mem_erase zs hm)

theorem mem_erase_of_ne {α : Type} [BEq α] [LawfulBEq α] {x y : α} (hne : y ≠ x) :
    ∀ l : List α, y ∈ l → y ∈ l.erase x
  | [], h => by cases h
  | z :: zs, h => by
    by_cases hzx : z = x
    · subst hzx; simp only [List.erase, beq_self_eq_true]
      cases h with | head => exact absurd rfl hne | tail _ hm => exact hm
    · have hzf : (z == x) = false := beq_false_of_ne hzx
      simp only [List.erase, hzf]
      cases h with | head => exact List.Mem.head _ | tail _ hm => exact List.Mem.tail _ (mem_erase_of_ne hne zs hm)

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
    rw [listProd_erase l2 hx2]; simp only [listProd]; congr 1
    apply listProd_eq_of_perm xs (l2.erase x) hnd1 (noDup_erase hnd2)
    · intro y hy
      have hyne : y ≠ x := fun heq => hnx (heq ▸ hy)
      exact mem_erase_of_ne hyne l2 (hsub y (List.Mem.tail _ hy))
    · have hl := length_erase_of_mem l2 hx2; simp only [List.length] at hlen; omega

def range1 : Nat → List Nat
  | 0 => []
  | k + 1 => range1 k ++ [k + 1]

theorem listProd_range1 : ∀ k : Nat, listProd (range1 k) = prod1 id k
  | 0 => rfl
  | k + 1 => by simp only [range1, prod1, id, listProd_append, listProd, Nat.mul_one]; rw [listProd_range1 k]

theorem length_range1 : ∀ k : Nat, (range1 k).length = k
  | 0 => rfl
  | k + 1 => by simp [range1, length_range1 k]

theorem mem_range1_iff {x : Nat} : ∀ k : Nat, x ∈ range1 k ↔ 1 ≤ x ∧ x ≤ k
  | 0 => by simp only [range1, List.not_mem_nil, false_iff]; omega
  | k + 1 => by
    simp only [range1, List.mem_append, List.mem_singleton, mem_range1_iff k]
    constructor
    · rintro (⟨h1, h2⟩ | rfl) <;> omega
    · intro ⟨h1, h2⟩; by_cases h : x = k + 1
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
      · intro hm; rcases List.mem_append.mp hm with h1 | h2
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
    · intro hm; rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hfy⟩
      exact hnx (hinj y x (List.Mem.tail _ hy) (List.Mem.head _) hfy ▸ hy)
    · exact noDup_map_of_inj hnd (fun a b ha hb => hinj a b (List.Mem.tail _ ha) (List.Mem.tail _ hb))

theorem cancel_coprime_mod {p c A B : Nat} (hcop : Nat.gcd p c = 1)
    (h : (A * c) % p = (B * c) % p) : A % p = B % p := by
  have hmod : ((A % p) * c) % p = ((B % p) * c) % p := by
    have hA : ((A % p) * c) % p = (A * c) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hB : ((B % p) * c) % p = (B * c) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hA, hB, h]
  by_cases hle : B % p ≤ A % p
  · have hd : p ∣ ((A % p - B % p) * c) := by
      rw [Nat.sub_mul]
      have hle2 : (B % p) * c ≤ (A % p) * c := Nat.mul_le_mul_right c hle
      have : ((A % p) * c - (B % p) * c) % p = 0 := by
        have h1 := Nat.div_add_mod ((A % p) * c) p; have h2 := Nat.div_add_mod ((B % p) * c) p
        rw [hmod] at h1
        have hdiff : (A % p) * c - (B % p) * c = p * (((A % p) * c) / p - ((B % p) * c) / p) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    have hd2 : p ∣ (A % p - B % p) := by rw [Nat.mul_comm] at hd; exact dvd_mul_of_coprime_aux hcop hd
    by_cases hp0 : p = 0
    · subst hp0; simp at hmod; omega
    · have hlt : A % p - B % p < p := by have := Nat.mod_lt A (Nat.pos_of_ne_zero hp0); omega
      rcases hd2 with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' => have : p * (k' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos k'); omega
  · have hle' : A % p ≤ B % p := by omega
    have hd : p ∣ ((B % p - A % p) * c) := by
      rw [Nat.sub_mul]
      have hle2 : (A % p) * c ≤ (B % p) * c := Nat.mul_le_mul_right c hle'
      have : ((B % p) * c - (A % p) * c) % p = 0 := by
        have h1 := Nat.div_add_mod ((A % p) * c) p; have h2 := Nat.div_add_mod ((B % p) * c) p
        rw [hmod] at h1
        have hdiff : (B % p) * c - (A % p) * c = p * (((B % p) * c) / p - ((A % p) * c) / p) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    have hd2 : p ∣ (B % p - A % p) := by rw [Nat.mul_comm] at hd; exact dvd_mul_of_coprime_aux hcop hd
    by_cases hp0 : p = 0
    · subst hp0; simp at hmod; omega
    · have hlt : B % p - A % p < p := by have := Nat.mod_lt B (Nat.pos_of_ne_zero hp0); omega
      rcases hd2 with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' => have : p * (k' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos k'); omega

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
      intro x y hx hy hfx; rw [mem_range1_iff] at hx hy
      have hmul : (x * a) % p = (y * a) % p := by simp only [f] at hfx; rwa [Nat.mul_comm x a, Nat.mul_comm y a]
      have hxy := cancel_coprime_mod hcop_a hmul
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hxy; exact hxy
    · exact noDup_range1 (p - 1)
    · intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨i, hi, rfl⟩; rw [mem_range1_iff] at hi ⊢
      have hlt : f i < p := Nat.mod_lt _ (by omega)
      have hpos : 0 < f i := by
        by_cases h0 : (a * i) % p = 0
        · exfalso; rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with ha | hi'
          · exact hndvd ha
          · have := Nat.le_of_dvd (by omega) hi'; omega
        · show 0 < (a * i) % p; omega
      omega
    · simp [length_range1]
  rw [listProd_map_range1, listProd_range1] at hperm
  have hcongr : prod1 (fun i => a * i) (p - 1) % p = prod1 f (p - 1) % p :=
    prod1_mod_congr p _ _ (p - 1) (fun i _ _ => by simp [f])
  rw [hperm, prod1_mul_const] at hcongr
  have h1 : (a ^ (p - 1) * prod1 id (p - 1)) % p = (1 * prod1 id (p - 1)) % p := by
    rw [Nat.one_mul]; exact hcongr
  have hres := cancel_coprime_mod (prod1_id_coprime hp (p - 1) (by omega)) h1
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1mod] at hres; exact hres

def gauss2Map (p : Nat) (i : Nat) : Nat :=
  if 2 * i ≤ p / 2 then 2 * i else p - 2 * i

theorem gauss2_perm_prod {p : Nat} (hp2 : 3 ≤ p) (hodd : p % 2 = 1) :
    prod1 (gauss2Map p) ((p - 1) / 2) = prod1 id ((p - 1) / 2) := by
  let h := (p - 1) / 2
  have hh : 2 * h + 1 = p := by omega
  have hperm : listProd ((range1 h).map (gauss2Map p)) = listProd (range1 h) := by
    apply listProd_eq_of_perm
    · apply noDup_map_of_inj (noDup_range1 h)
      intro x y hx hy hxy; rw [mem_range1_iff] at hx hy; unfold gauss2Map at hxy
      split at hxy <;> split at hxy <;> omega
    · exact noDup_range1 h
    · intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨i, hi, rfl⟩
      rw [mem_range1_iff] at hi ⊢; unfold gauss2Map; split <;> omega
    · simp [length_range1]
  rw [listProd_map_range1, listProd_range1] at hperm; exact hperm

def prod1Int (f : Nat → Int) : Nat → Int
  | 0 => 1
  | k + 1 => prod1Int f k * f (k + 1)

theorem prod1Int_ofNat (f : Nat → Nat) :
    ∀ k : Nat, prod1Int (fun i => (f i : Int)) k = (prod1 f k : Int)
  | 0 => rfl
  | k + 1 => by simp only [prod1Int, prod1, Int.natCast_mul]; rw [prod1Int_ofNat f k]

theorem prod1Int_neg_count (p : Nat) :
    ∀ k : Nat, 2 * k ≤ p →
      let c := if k ≤ p / 4 then 0 else k - p / 4
      (p : Int) ∣ (prod1Int (fun i => ((2 * i : Nat) : Int)) k -
                   ((-1 : Int) ^ c) * prod1Int (fun i => (gauss2Map p i : Int)) k) := by
  intro k; induction k with
  | zero => intro _; simp [prod1Int]
  | succ k ih =>
    intro h2k_le; have ih' := ih (by omega); dsimp only at ih' ⊢; simp only [prod1Int]
    by_cases hle : k + 1 ≤ p / 4
    · have hle_k : k ≤ p / 4 := by omega
      simp only [hle, hle_k, ite_true] at ih' ⊢
      have hg : gauss2Map p (k + 1) = 2 * (k + 1) := by unfold gauss2Map; split <;> omega
      rw [hg]; simp only [Int.pow_zero, Int.one_mul] at ih' ⊢
      rcases ih' with ⟨m, hm⟩
      refine ⟨m * ((2 * (k + 1) : Nat) : Int), ?_⟩
      rw [← Int.sub_mul, hm, Int.mul_assoc]
    · have h2k_gt : ¬ (2 * (k + 1) ≤ p / 2) := by omega
      have hg : gauss2Map p (k + 1) = p - 2 * (k + 1) := by unfold gauss2Map; simp [h2k_gt]
      have hc_eq : (if k + 1 ≤ p / 4 then 0 else k + 1 - p / 4) =
                   (if k ≤ p / 4 then 0 else k - p / 4) + 1 := by
        by_cases hk : k ≤ p / 4 <;> simp [hle, hk] <;> omega
      rw [hc_eq, hg]
      have hsub_cast : ((p - 2 * (k + 1) : Nat) : Int) = (p : Int) - ((2 * (k + 1) : Nat) : Int) := by omega
      rw [hsub_cast]; rcases ih' with ⟨m, hm⟩
      let c0 := if k ≤ p / 4 then 0 else k - p / 4
      let A := prod1Int (fun i => ((2 * i : Nat) : Int)) k
      let B := prod1Int (fun i => (gauss2Map p i : Int)) k
      let t := ((2 * (k + 1) : Nat) : Int)
      have hpow : (-1 : Int) ^ (c0 + 1) = -((-1 : Int) ^ c0) := by rw [Int.pow_succ]; omega
      refine ⟨m * t + (-1 : Int) ^ c0 * B, ?_⟩
      change A * t - (-1 : Int) ^ (c0 + 1) * (B * ((p : Int) - t)) = (p : Int) * (m * t + (-1 : Int) ^ c0 * B)
      have hm' : A - (-1 : Int) ^ c0 * B = (p : Int) * m := hm
      have hA : A = (p : Int) * m + (-1 : Int) ^ c0 * B := by omega
      rw [hpow, hA]; grind

theorem two_euler_mod_eight {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    ((p % 8 = 1 ∨ p % 8 = 7) → 2 ^ ((p - 1) / 2) % p = 1) ∧
    ((p % 8 = 3 ∨ p % 8 = 5) → 2 ^ ((p - 1) / 2) % p = p - 1) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  let h := (p - 1) / 2
  have hgauss := prod1Int_neg_count p h (by omega)
  dsimp only at hgauss
  rw [prod1Int_ofNat (fun i => 2 * i) h, prod1Int_ofNat (gauss2Map p) h] at hgauss
  rw [prod1_mul_const 2 h, gauss2_perm_prod hp3 hodd] at hgauss
  let c := if h ≤ p / 4 then 0 else h - p / 4
  have hc_val : c = h - p / 4 := by
    show (if h ≤ p / 4 then 0 else h - p / 4) = h - p / 4
    by_cases hle : h ≤ p / 4 <;> simp [hle] <;> omega
  have hcop_fact : Nat.gcd p (prod1 id h) = 1 := prod1_id_coprime hp h (by omega)
  constructor
  · intro hp17
    have hc_even : c % 2 = 0 := by omega
    have hpos1 : (-1 : Int) ^ c = 1 := by
      have hc2 : c = 2 * (c / 2) := by omega
      rw [hc2, Int.pow_mul]; have : (-1 : Int) ^ 2 = 1 := rfl; rw [this, Int.one_pow]
    change (p : Int) ∣ (((2 ^ h * prod1 id h : Nat) : Int) - (-1 : Int) ^ c * (prod1 id h : Int)) at hgauss
    rw [hpos1, Int.one_mul] at hgauss
    have hmod_eq : (2 ^ h * prod1 id h) % p = (1 * prod1 id h) % p := by
      rcases hgauss with ⟨m, hm⟩
      have hge : 1 * prod1 id h ≤ 2 ^ h * prod1 id h := Nat.mul_le_mul_right _ (Nat.one_le_pow h 2 (by omega))
      have hdiff_cast : ((2 ^ h * prod1 id h - 1 * prod1 id h : Nat) : Int) = (p : Int) * m := by
        rw [Nat.one_mul]; omega
      have hm_nn : 0 ≤ m := by
        by_cases hlt : m < 0
        · exfalso
          have hle : m ≤ -1 := by omega
          have := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) ≤ (p : Int))
          have : (p : Int) * (-1) = -(p : Int) := by omega
          omega
        · omega
      have hnat_dvd : p ∣ (2 ^ h * prod1 id h - 1 * prod1 id h) := by
        refine ⟨Int.toNat m, ?_⟩
        have hmn : (Int.toNat m : Int) = m := Int.toNat_of_nonneg hm_nn
        have : ((2 ^ h * prod1 id h - 1 * prod1 id h : Nat) : Int) = ((p * Int.toNat m : Nat) : Int) := by
          rw [Int.natCast_mul p (Int.toNat m), hmn]; exact hdiff_cast
        exact Int.ofNat.inj this
      rcases hnat_dvd with ⟨q, hq⟩
      have heq : 2 ^ h * prod1 id h = p * q + 1 * prod1 id h := by omega
      rw [heq, Nat.mul_add_mod]
    have hres := cancel_coprime_mod hcop_fact hmod_eq
    have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1p] at hres; exact hres
  · intro hp35
    have hc_odd : c % 2 = 1 := by omega
    have hneg1 : (-1 : Int) ^ c = -1 := by
      have hc2 : c = 2 * (c / 2) + 1 := by omega
      rw [hc2, Int.pow_succ, Int.pow_mul]; have : (-1 : Int) ^ 2 = 1 := rfl; rw [this, Int.one_pow]; rfl
    change (p : Int) ∣ (((2 ^ h * prod1 id h : Nat) : Int) - (-1 : Int) ^ c * (prod1 id h : Int)) at hgauss
    rw [hneg1] at hgauss
    rcases hgauss with ⟨m, hm⟩
    have hcast2 : (((2 ^ h + 1) * prod1 id h : Nat) : Int) = (p : Int) * m := by
      rw [Nat.add_mul, Nat.one_mul, Int.natCast_add]; omega
    have hm_nn : 0 ≤ m := by
      by_cases hlt : m < 0
      · exfalso
        have hle : m ≤ -1 := by omega
        have := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) ≤ (p : Int))
        have : (p : Int) * (-1) = -(p : Int) := by omega
        omega
      · omega
    have hnat_dvd : p ∣ (2 ^ h + 1) * prod1 id h := by
      refine ⟨Int.toNat m, ?_⟩
      have hmn : (Int.toNat m : Int) = m := Int.toNat_of_nonneg hm_nn
      have : (((2 ^ h + 1) * prod1 id h : Nat) : Int) = ((p * Int.toNat m : Nat) : Int) := by
        rw [Int.natCast_mul p (Int.toNat m), hmn]; exact hcast2
      exact Int.ofNat.inj this
    rw [Nat.mul_comm] at hnat_dvd
    have hmod0 : (2 ^ h + 1) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_coprime_aux hcop_fact hnat_dvd)
    have hlt : 2 ^ h % p < p := Nat.mod_lt _ (by omega)
    rw [Nat.add_mod] at hmod0
    have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1p] at hmod0
    change 2 ^ h % p = p - 1
    by_cases hlt' : 2 ^ h % p + 1 < p
    · rw [Nat.mod_eq_of_lt hlt'] at hmod0; omega
    · omega

theorem pow_mod_congr {a b m : Nat} (h : a % m = b % m) : ∀ n : Nat, a ^ n % m = b ^ n % m
  | 0 => rfl
  | n + 1 => by rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, pow_mod_congr h n, h, ← Nat.mul_mod]

theorem cubePair_euler_lower_prime {a b s t q : Nat}
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2)
    (hq : IsPrime q) (hq_odd : q % 2 = 1) (hqa : q ∣ a) :
    ((q % 8 = 1 ∨ q % 8 = 7) → b ^ ((q - 1) / 2) % q = 1) ∧
    ((q % 8 = 3 ∨ q % 8 = 5) → b ^ ((q - 1) / 2) % q = q - 1) := by
  have hq3 : 3 ≤ q := by have := hq.1; omega
  let h := (q - 1) / 2
  have h2h : 2 * h = q - 1 := by omega
  have hmod2 : (b * (b * t) ^ 2) % q = 2 % q := by
    have hbt : b * (b * t) ^ 2 = b ^ 3 * t ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
    rw [hbt, heq]; rcases hqa with ⟨k, rfl⟩
    have hdiv : q ∣ (q * k) ^ 3 * s ^ 2 := ⟨q ^ 2 * k ^ 3 * s ^ 2, by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind⟩
    rcases hdiv with ⟨m, hm⟩; rw [hm, Nat.mul_add_mod]
  have hndvd_bt : ¬ q ∣ (b * t) := by
    intro hd; rcases hd with ⟨m, hm⟩
    have h0 : (b * (b * t) ^ 2) % q = 0 := by
      have : b * (b * t) ^ 2 = q * (b * q * m ^ 2) := by rw [hm]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
      rw [this, Nat.mul_mod_right]
    have h2q : 2 % q = 2 := Nat.mod_eq_of_lt (by omega)
    omega
  have hpow_eq : (b * (b * t) ^ 2) ^ h % q = 2 ^ h % q := pow_mod_congr hmod2 h
  rw [Nat.mul_pow, ← Nat.pow_mul, h2h] at hpow_eq
  have hbh : b ^ h % q = 2 ^ h % q := by
    rw [Nat.mul_mod, fermat_little_nat hq hndvd_bt, Nat.mul_one, Nat.mod_mod] at hpow_eq; exact hpow_eq
  have h2e := two_euler_mod_eight hq hq_odd
  exact ⟨fun h17 => by rw [hbh]; exact h2e.1 h17, fun h35 => by rw [hbh]; exact h2e.2 h35⟩

theorem cubePair_euler_upper_prime {a b s t p : Nat}
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2)
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hpb : p ∣ b) :
    ((p % 8 = 1 ∨ p % 8 = 3) → a ^ ((p - 1) / 2) % p = 1) ∧
    ((p % 8 = 5 ∨ p % 8 = 7) → a ^ ((p - 1) / 2) % p = p - 1) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  let h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by omega
  have hdiv_sum : p ∣ (a * (a * s) ^ 2 + 2) := by
    have has : a * (a * s) ^ 2 = a ^ 3 * s ^ 2 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
    rw [has, ← heq]; rcases hpb with ⟨k, rfl⟩
    exact ⟨p ^ 2 * k ^ 3 * t ^ 2, by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind⟩
  have hmod_neg2 : (a * (a * s) ^ 2) % p = ((p - 1) * 2) % p := by
    rcases hdiv_sum with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by cases m with | zero => omega | succ _ => omega
    have h1 : a * (a * s) ^ 2 = p * (m - 1) + (p - 2) := by
      have hp_le : p ≤ p * m := Nat.le_mul_of_pos_right p hm1
      have : p * (m - 1) + p = p * m := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
      omega
    have h2 : (p - 1) * 2 = p * 1 + (p - 2) := by omega
    rw [h1, h2, Nat.mul_add_mod, Nat.mul_add_mod]
  have hndvd_as : ¬ p ∣ (a * s) := by
    intro hd; rcases hd with ⟨m, hm⟩
    have h0 : p ∣ a * (a * s) ^ 2 := ⟨a * p * m ^ 2, by rw [hm]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind⟩
    rcases hdiv_sum with ⟨m1, hm1⟩; rcases h0 with ⟨m2, hm2⟩
    have h2 : p ∣ 2 := ⟨m1 - m2, by rw [Nat.mul_sub_left_distrib]; omega⟩
    have := Nat.le_of_dvd (by omega) h2; omega
  have hpow_eq : (a * (a * s) ^ 2) ^ h % p = ((p - 1) * 2) ^ h % p := pow_mod_congr hmod_neg2 h
  rw [Nat.mul_pow, ← Nat.pow_mul, h2h] at hpow_eq
  have hah : a ^ h % p = ((p - 1) ^ h * 2 ^ h) % p := by
    rw [Nat.mul_mod, fermat_little_nat hp hndvd_as, Nat.mul_one, Nat.mod_mod] at hpow_eq
    rw [Nat.mul_pow] at hpow_eq; exact hpow_eq
  have hm1_sq : (p - 1) ^ 2 % p = 1 := by
    have : (p - 1) ^ 2 = p * (p - 2) + 1 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      have h1 : (p - 1) * (p - 1) = (p - 1) * p - (p - 1) := by simpa [Nat.mul_one] using Nat.mul_sub_left_distrib (p - 1) p 1
      have h2 : (p - 1) * p = p * p - p := by simpa [Nat.one_mul] using Nat.sub_mul p 1 p
      have h3 : p * (p - 2) = p * p - 2 * p := by simpa [Nat.mul_comm p 2] using Nat.mul_sub_left_distrib p p 2
      have h4 : 2 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
      omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hm1_even : ∀ k : Nat, (p - 1) ^ (2 * k) % p = 1 := by
    intro k; induction k with
    | zero => rw [Nat.mul_zero, Nat.pow_zero]; exact Nat.mod_eq_of_lt (by omega)
    | succ k ih =>
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, Nat.pow_add, Nat.mul_mod, ih, hm1_sq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have hm1_odd : ∀ k : Nat, (p - 1) ^ (2 * k + 1) % p = p - 1 := by
    intro k; rw [Nat.pow_succ, Nat.mul_mod, hm1_even k, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have h2e := two_euler_mod_eight hp hp_odd
  constructor
  · rintro (hp1 | hp3)
    · have hh_even : h = 2 * (h / 2) := by omega
      rw [hah, Nat.mul_mod, hh_even, hm1_even, ← hh_even, h2e.1 (Or.inl hp1)]; exact Nat.mod_eq_of_lt (by omega)
    · have hh_odd : h = 2 * (h / 2) + 1 := by omega
      rw [hah, Nat.mul_mod, hh_odd, hm1_odd, ← hh_odd, h2e.2 (Or.inl hp3)]
      have : (p - 1) * (p - 1) = (p - 1) ^ 2 := by simp [Nat.pow_succ, Nat.pow_zero]
      rw [this]; exact hm1_sq
  · rintro (hp5 | hp7)
    · have hh_even : h = 2 * (h / 2) := by omega
      rw [hah, Nat.mul_mod, hh_even, hm1_even, ← hh_even, h2e.2 (Or.inr hp5)]
      rw [Nat.one_mul]; exact Nat.mod_eq_of_lt (by omega)
    · have hh_odd : h = 2 * (h / 2) + 1 := by omega
      rw [hah, Nat.mul_mod, hh_odd, hm1_odd, ← hh_odd, h2e.1 (Or.inr hp7)]
      rw [Nat.mul_one]; exact Nat.mod_eq_of_lt (by omega)

/-- **Whole-family `b = 1` killer**:
    if `a` has ANY prime factor `q ≡ 3 or 5 (mod 8)`, then `t^2 = a^3 * s^2 + 2` has NO solutions. -/
theorem b1_killed_by_prime_3_or_5_mod8 {a q : Nat}
    (hq : IsPrime q) (hq35 : q % 8 = 3 ∨ q % 8 = 5) (hqa : q ∣ a) :
    ∀ s t : Nat, t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  intro s t heq
  have heq1 : 1 ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2 := by simpa using heq
  have h1 := (cubePair_euler_lower_prime heq1 hq (by omega) hqa).2 hq35
  rw [Nat.one_pow, Nat.mod_eq_of_lt (by have := hq.1; omega)] at h1
  have := hq.1; omega

/-! ### 3. Fast Kernel-Reducible `modPow`, Primality Checker, and Unified Genus Sieve -/

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false
  else
    let rec loop (d fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | fuel' + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else loop (d + 1) fuel'
    loop 2 n

theorem isPrimeBool_loop_sound (n : Nat) :
    ∀ (fuel d : Nat), 2 ≤ d → n < d + fuel →
      isPrimeBool.loop n d fuel = true →
      ∀ k : Nat, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  intro fuel; induction fuel with
  | zero => intro d hd hlt _ k hdk hk2; have := Nat.le_mul_of_pos_right k (by omega : 0 < k); omega
  | succ fuel ih =>
    intro d hd hlt hloop k hdk hk2; unfold isPrimeBool.loop at hloop
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk; omega
    · simp only [hgt, ite_false] at hloop
      by_cases hmod : (n % d == 0) = true
      · simp [hmod] at hloop
      · simp only [hmod] at hloop
        by_cases hkeq : k = d
        · subst hkeq; intro hdn; exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdn))
        · exact ih (d + 1) (by omega) (by omega) hloop k (by omega) hk2

theorem isPrime_of_bool {p : Nat} (h : isPrimeBool p = true) : IsPrime p := by
  unfold isPrimeBool at h
  by_cases hlt : p < 2
  · simp [hlt] at h
  · simp only [hlt, ite_false] at h
    refine ⟨by omega, ?_⟩
    intro d hd
    have hloop := isPrimeBool_loop_sound p p 2 (by omega) (by omega) h
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdp : d = p
      · exact Or.inr hdp
      · exfalso
        have hd0 : 0 < d := by cases d with | zero => rcases hd with ⟨q, hq⟩; omega | succ _ => exact Nat.succ_pos _
        have hdle : d ≤ p := Nat.le_of_dvd (by omega) hd
        rcases hd with ⟨q, hq⟩
        have hq2 : 2 ≤ q := by cases q with | zero => omega | succ q' => cases q' with | zero => omega | succ _ => omega
        by_cases hdq : d ≤ q
        · exact hloop d (by omega) (by have := Nat.mul_le_mul_left d hdq; omega) ⟨q, hq⟩
        · exact hloop q hq2 (by have := Nat.mul_le_mul_left q (by omega : q ≤ d); rw [Nat.mul_comm] at hq; omega)
            ⟨d, by rw [Nat.mul_comm]; exact hq⟩

/-- Fuel-based binary modular exponentiation (structurally recursive for fast kernel `rfl`). -/
def modPowAux (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % m
  | fuel + 1, base, exp =>
    if exp == 0 then 1 % m
    else
      let half := modPowAux m fuel ((base * base) % m) (exp / 2)
      if exp % 2 == 1 then (base * half) % m else half

theorem modPowAux_sound (m : Nat) :
    ∀ (fuel base exp : Nat), exp < 2 ^ fuel →
      modPowAux m fuel base exp = base ^ exp % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro base exp hexp
    have he0 : exp = 0 := by omega
    subst he0; simp [modPowAux, Nat.pow_zero]
  | succ fuel ih =>
    intro base exp hexp
    unfold modPowAux
    by_cases he0 : exp = 0
    · subst he0; simp [Nat.pow_zero]
    · have hne : (exp == 0) = false := beq_false_of_ne he0
      simp only [hne, Bool.false_eq_true, ite_false]
      have hhalf_lt : exp / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hexp; omega
      have ih' := ih ((base * base) % m) (exp / 2) hhalf_lt
      have hsq_pow : ((base * base) % m) ^ (exp / 2) % m = base ^ (2 * (exp / 2)) % m := by
        have h1 : ((base * base) % m) ^ (exp / 2) % m = (base * base) ^ (exp / 2) % m :=
          pow_mod_congr (Nat.mod_mod _ _) (exp / 2)
        rw [h1]
        have h2 : base * base = base ^ 2 := by simp [Nat.pow_succ, Nat.pow_zero]
        rw [h2, ← Nat.pow_mul]
      rw [hsq_pow] at ih'
      by_cases hodd : exp % 2 = 1
      · have hbt : (exp % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hbt, ite_true, ih']
        let q := exp / 2
        have hexp_eq : exp = 2 * q + 1 := by omega
        have hpow_rhs : base ^ exp = base * base ^ (2 * q) := by
          rw [hexp_eq, Nat.pow_succ, Nat.mul_comm]
        rw [hpow_rhs, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      · have hbf : (exp % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbf, Bool.false_eq_true, ite_false, ih']
        have hexp_eq : exp = 2 * (exp / 2) := by omega
        rw [← hexp_eq]

def modPow (base exp m : Nat) : Nat :=
  modPowAux m 20 (base % m) exp

theorem modPow_sound {base exp m : Nat} (hexp : exp < 2 ^ 20) :
    modPow base exp m = base ^ exp % m := by
  unfold modPow
  rw [modPowAux_sound m 20 (base % m) exp hexp]
  exact pow_mod_congr (Nat.mod_mod _ _) exp

/-- Unified computable genus sieve for `b^3 * t^2 = a^3 * s^2 + 2` using witness prime `w`. -/
def genusKilled (a b w : Nat) : Bool :=
  if (a % 2 == 0) || (b % 2 == 0) || (b % 8 != (a + 2) % 8) then true
  else if w < 3 || w % 2 == 0 || w ≥ 2 ^ 20 || !isPrimeBool w then false
  else
    let e := (w - 1) / 2
    let lowerKill :=
      (a % w == 0) &&
      (if w % 8 == 1 || w % 8 == 7 then modPow b e w != 1
       else modPow b e w != w - 1)
    let upperKill :=
      (b % w == 0) &&
      (if w % 8 == 1 || w % 8 == 3 then modPow a e w != 1
       else modPow a e w != w - 1)
    lowerKill || upperKill

/-- **Soundness of the Unified Genus Sieve**:
    if `genusKilled a b w = true`, then `b^3 * t^2 = a^3 * s^2 + 2` has NO natural number solutions. -/
theorem no_cubePair_of_genusKilled {a b w : Nat} (hk : genusKilled a b w = true) :
    ∀ s t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 := by
  intro s t heq
  have ⟨ha_odd, hb_odd, hmod8⟩ := cubePair_mod8_obstruction heq
  unfold genusKilled at hk
  have h1 : ((a % 2 == 0) || (b % 2 == 0) || (b % 8 != (a + 2) % 8)) = false := by
    have c1 : (a % 2 == 0) = false := beq_false_of_ne (by omega)
    have c2 : (b % 2 == 0) = false := beq_false_of_ne (by omega)
    have c3 : (b % 8 != (a + 2) % 8) = false := by simp [bne, hmod8]
    simp [c1, c2, c3]
  simp only [h1, Bool.false_eq_true, ite_false] at hk
  by_cases hbad : (w < 3 || w % 2 == 0 || w ≥ 2 ^ 20 || !isPrimeBool w) = true
  · simp [hbad] at hk
  · have hw_ge3 : 3 ≤ w := by
      by_cases h : w < 3
      · exfalso; apply hbad; simp [h]
      · omega
    have hw_odd : w % 2 = 1 := by
      by_cases h : w % 2 = 0
      · exfalso; apply hbad; simp [h]
      · omega
    have hw_lt : w < 2 ^ 20 := by
      by_cases h : w ≥ 2 ^ 20
      · exfalso; apply hbad; simp [h]
      · omega
    have hw_prime_b : isPrimeBool w = true := by
      cases hp : isPrimeBool w
      · exfalso; apply hbad; simp [hp]
      · rfl
    have hw_prime : IsPrime w := isPrime_of_bool hw_prime_b
    have hbad_f : (w < 3 || w % 2 == 0 || w ≥ 2 ^ 20 || !isPrimeBool w) = false :=
      Bool.eq_false_iff.mpr hbad
    simp only [hbad_f, Bool.false_eq_true, ite_false] at hk
    rcases Bool.or_eq_true_iff.mp hk with hlow | hup
    · -- Lower witness w ∣ a
      rcases Bool.and_eq_true_iff.mp hlow with ⟨hdiv_b, hres_b⟩
      have hwa : w ∣ a := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv_b)
      have heul := cubePair_euler_lower_prime heq hw_prime hw_odd hwa
      have hmp : modPow b ((w - 1) / 2) w = b ^ ((w - 1) / 2) % w :=
        modPow_sound (by omega)
      rw [hmp] at hres_b
      by_cases h17 : w % 8 = 1 ∨ w % 8 = 7
      · have hcond : (w % 8 == 1 || w % 8 == 7) = true := by
          rcases h17 with h | h <;> simp [h]
        simp only [hcond, ite_true] at hres_b
        have hneq : b ^ ((w - 1) / 2) % w ≠ 1 := by simpa [bne] using hres_b
        exact hneq (heul.1 h17)
      · have h35 : w % 8 = 3 ∨ w % 8 = 5 := by omega
        have hcond : (w % 8 == 1 || w % 8 == 7) = false := by
          rcases h35 with h | h <;> simp [h]
        simp only [hcond, Bool.false_eq_true, ite_false] at hres_b
        have hneq : b ^ ((w - 1) / 2) % w ≠ w - 1 := by simpa [bne] using hres_b
        exact hneq (heul.2 h35)
    · -- Upper witness w ∣ b
      rcases Bool.and_eq_true_iff.mp hup with ⟨hdiv_b, hres_b⟩
      have hwb : w ∣ b := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv_b)
      have heul := cubePair_euler_upper_prime heq hw_prime hw_odd hwb
      have hmp : modPow a ((w - 1) / 2) w = a ^ ((w - 1) / 2) % w :=
        modPow_sound (by omega)
      rw [hmp] at hres_b
      by_cases h13 : w % 8 = 1 ∨ w % 8 = 3
      · have hcond : (w % 8 == 1 || w % 8 == 3) = true := by
          rcases h13 with h | h <;> simp [h]
        simp only [hcond, ite_true] at hres_b
        have hneq : a ^ ((w - 1) / 2) % w ≠ 1 := by simpa [bne] using hres_b
        exact hneq (heul.1 h13)
      · have h57 : w % 8 = 5 ∨ w % 8 = 7 := by omega
        have hcond : (w % 8 == 1 || w % 8 == 3) = false := by
          rcases h57 with h | h <;> simp [h]
        simp only [hcond, Bool.false_eq_true, ite_false] at hres_b
        have hneq : a ^ ((w - 1) / 2) % w ≠ w - 1 := by simpa [bne] using hres_b
        exact hneq (heul.2 h57)

/-! ### 4. Batch Kernel Certification of All 93 Genus-Obstructed Pairs (`d = a b ≤ 1000`) -/

def checkSieveList : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (a, b, w) :: rest => genusKilled a b w && checkSieveList rest

theorem no_cubePair_of_sieveList :
    ∀ L : List (Nat × Nat × Nat), checkSieveList L = true →
      ∀ a b w : Nat, (a, b, w) ∈ L → ∀ s t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2
  | [], _, _, _, _, hmem => by cases hmem
  | (a0, b0, w0) :: rest, hchk, a, b, w, hmem => by
    unfold checkSieveList at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    cases hmem with
    | head => exact no_cubePair_of_genusKilled hhead
    | tail _ hm => exact no_cubePair_of_sieveList rest htail a b w hm

/-- All 93 genus-obstructed admissible coprime squarefree pairs `(a, b)` with `a * b ≤ 1000`,
    each paired with its single prime witness `w`. -/
def killedPairsLe1000 : List (Nat × Nat × Nat) := [
  (15, 1, 3), (3, 13, 3), (39, 1, 3), (11, 5, 11), (55, 1, 5), (87, 1, 3), (19, 5, 19), (95, 1, 5),
  (3, 37, 3), (111, 1, 3), (7, 17, 7), (143, 1, 11), (159, 1, 3), (3, 61, 3), (183, 1, 3), (215, 1, 5),
  (7, 33, 7), (11, 21, 3), (231, 1, 3), (247, 1, 13), (3, 85, 3), (51, 5, 17), (255, 1, 3), (7, 41, 7),
  (59, 5, 59), (295, 1, 5), (303, 1, 3), (319, 1, 11), (3, 109, 3), (327, 1, 3), (335, 1, 5), (23, 17, 23),
  (3, 133, 3), (399, 1, 3), (11, 37, 11), (407, 1, 11), (415, 1, 5), (447, 1, 3), (35, 13, 7), (91, 5, 7),
  (455, 1, 5), (3, 157, 3), (471, 1, 3), (7, 73, 7), (519, 1, 3), (31, 17, 31), (535, 1, 5), (3, 181, 3),
  (543, 1, 3), (551, 1, 19), (43, 13, 43), (559, 1, 13), (11, 53, 11), (583, 1, 11), (591, 1, 3), (3, 205, 3),
  (15, 41, 5), (615, 1, 3), (7, 89, 7), (131, 5, 131), (655, 1, 5), (3, 221, 13), (39, 17, 13), (51, 13, 3),
  (663, 1, 3), (671, 1, 11), (7, 97, 7), (3, 229, 3), (687, 1, 3), (139, 5, 139), (695, 1, 5), (703, 1, 19),
  (3, 253, 3), (11, 69, 11), (23, 33, 23), (759, 1, 3), (767, 1, 13), (807, 1, 3), (815, 1, 5), (3, 277, 3),
  (831, 1, 3), (871, 1, 13), (879, 1, 3), (179, 5, 179), (895, 1, 5), (3, 301, 3), (7, 129, 7), (43, 21, 43),
  (903, 1, 3), (11, 85, 5), (187, 5, 11), (935, 1, 5), (951, 1, 3)
]

theorem killedPairsLe1000_check : checkSieveList killedPairsLe1000 = true := rfl

/-- **Unbounded Kernel-Certified Elimination**:
    every `(a, b, w) ∈ killedPairsLe1000` (all 93 genus-obstructed admissible pairs with `d = ab ≤ 1000`)
    has NO natural number solutions `(s, t)` to `b^3 * t^2 = a^3 * s^2 + 2` (for ANY `X ∈ ℕ`). -/
theorem certified_93_genus_eliminations :
    ∀ a b w : Nat, (a, b, w) ∈ killedPairsLe1000 →
      ∀ s t : Nat, b ^ 3 * t ^ 2 ≠ a ^ 3 * s ^ 2 + 2 :=
  no_cubePair_of_sieveList killedPairsLe1000 killedPairsLe1000_check

#print axioms cubePair_mod8_obstruction
#print axioms b1_killed_by_prime_3_or_5_mod8
#print axioms no_cubePair_of_genusKilled
#print axioms certified_93_genus_eliminations

end UnifiedGenusSieve
