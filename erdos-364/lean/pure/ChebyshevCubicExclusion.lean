/-
  Entry 024: Second Supplement to Quadratic Reciprocity, Cubic Exclusion for
  W_3(a_0) = 4 a_0^2 - 3 (Even a_0), and Chebyshev Composition Law
  Zero-dependency pure Lean 4 (no Mathlib, no sorry, standard axioms only).

  Independently formalizes and extends the cubic trace obstruction
  (cf. ProofMesh `L-erdos-p364` node `p364_third_trace_cube_exclusion`)
  using a completely self-contained proof of Fermat's Little Theorem and
  Gauss's Lemma for `a = 2` from Lean 4 Core alone.

  Main theorems:
  1. `fermat_little_nat`: For prime `p` and `¬ p ∣ a`, `a^(p - 1) % p = 1`.
  2. `two_qr_mod_eight`: For odd prime `p` and `x : Int` with `(p : Int) ∣ 2 * x^2 - 1`,
       `p % 8 = 1 ∨ p % 8 = 7`.
  3. `odd_dvd_two_sq_sub_one_mod8`: Every odd positive `m : Nat` dividing `2 * x^2 - 1`
       satisfies `m % 8 = 1 ∨ m % 8 = 7`.
  4. `four_sq_ne_cube_add_three`: For all `x y : Int` with `2 ∣ x`,
       `4 * x^2 ≠ y^3 + 3`.
  5. `chebW_three_not_square_even`, `chebW_three_not_cube_even`,
     `chebW_three_not_pow_two_or_three_even`:
       For even `a_0`, `W_3(a_0) = 4 * a_0^2 - 3` is never a square or a cube
       (nor any `n`-th power with `2 ∣ n` or `3 ∣ n`).
  6. `chebT_mul_compose`: `chebT (m * n) a = chebT n (chebT m a)` for all `m n : Nat`.
-/

namespace ChebyshevCubicExclusion

theorem int_sq (z : Int) : z ^ 2 = z * z := by
  simp [Int.pow_succ, Int.pow_zero]

theorem int_cube (z : Int) : z ^ 3 = z * z * z := by
  simp [Int.pow_succ, Int.pow_zero]

/-! ### 1. Elementary Primality and Coprimality -/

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
    have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    rcases hp.2 _ hg with h1 | hp_eq
    · exact dvd_mul_of_coprime_aux h1 h
    · exfalso
      have : p ∣ a := by rw [← hp_eq]; exact Nat.gcd_dvd_right p a
      exact ha this

theorem prime_coprime_of_lt {p a : Nat} (hp : IsPrime p) (ha0 : 0 < a) (hap : a < p) :
    Nat.gcd p a = 1 := by
  have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hg with h1 | hp_eq
  · exact h1
  · exfalso
    have hpa : p ∣ a := by rw [← hp_eq]; exact Nat.gcd_dvd_right p a
    have hle : p ≤ a := Nat.le_of_dvd ha0 hpa
    omega

theorem exists_prime_factor : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · unfold IsPrime at hp
      have hnot : ¬ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n := by
        intro hall; exact hp ⟨hn, hall⟩
      have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        by_cases h : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
        · exact h
        · exfalso
          apply hnot
          intro d hd
          by_cases h1 : d = 1
          · exact Or.inl h1
          · by_cases h2 : d = n
            · exact Or.inr h2
            · exact False.elim (h ⟨d, hd, h1, h2⟩)
      rcases hex with ⟨d, hd, hd1, hdn⟩
      have hd0 : 0 < d := by
        cases d with
        | zero =>
          rcases hd with ⟨k, hk⟩
          omega
        | succ _ => exact Nat.succ_pos _
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hd
      have hd2 : 2 ≤ d := by omega
      have hdlt : d < n := by omega
      rcases ih d hdlt hd2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hd⟩

/-! ### 2. Modular Products and Fermat's Little Theorem -/

/-- Product of `f 1 * f 2 * ... * f k`. -/
def prod1 (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prod1 f k * f (k + 1)

theorem prod1_mod_congr (p : Nat) (f g : Nat → Nat) :
    ∀ k : Nat, (∀ i, 1 ≤ i → i ≤ k → f i % p = g i % p) →
      prod1 f k % p = prod1 g k % p
  | 0, _ => rfl
  | k + 1, h => by
    simp only [prod1]
    have ih := prod1_mod_congr p f g k (fun i hi1 hik => h i hi1 (by omega))
    have hk := h (k + 1) (by omega) (Nat.le_refl _)
    rw [Nat.mul_mod, ih, hk, ← Nat.mul_mod]

theorem prod1_mul_const (a : Nat) :
    ∀ k : Nat, prod1 (fun i => a * i) k = a ^ k * prod1 id k
  | 0 => by simp [prod1]
  | k + 1 => by
    simp only [prod1, id]
    rw [prod1_mul_const a k]
    have hpow : a ^ (k + 1) = a ^ k * a := Nat.pow_succ a k
    rw [hpow]
    rw [Nat.mul_assoc (a ^ k) (prod1 id k) (a * (k + 1))]
    rw [Nat.mul_left_comm (prod1 id k) a (k + 1)]
    rw [← Nat.mul_assoc (a ^ k) a (prod1 id k * (k + 1))]

theorem prod1_id_coprime {p : Nat} (hp : IsPrime p) :
    ∀ k : Nat, k < p → Nat.gcd p (prod1 id k) = 1
  | 0, _ => by simp [prod1]
  | k + 1, hk => by
    simp only [prod1, id]
    have ih := prod1_id_coprime hp k (by omega)
    have hcop_k1 : Nat.gcd p (k + 1) = 1 := prime_coprime_of_lt hp (Nat.succ_pos k) hk
    have hdvd : Nat.gcd p (prod1 id k * (k + 1)) ∣ p := Nat.gcd_dvd_left _ _
    rcases hp.2 _ hdvd with h1 | hp_eq
    · exact h1
    · exfalso
      have hp_mul : p ∣ prod1 id k * (k + 1) := by
        rw [← hp_eq]; exact Nat.gcd_dvd_right _ _
      rcases prime_dvd_mul hp hp_mul with hA | hB
      · have : p ∣ Nat.gcd p (prod1 id k) := Nat.dvd_gcd (Nat.dvd_refl p) hA
        rw [ih] at this
        have := Nat.le_of_dvd (by omega) this
        have := hp.1; omega
      · have : p ∣ Nat.gcd p (k + 1) := Nat.dvd_gcd (Nat.dvd_refl p) hB
        rw [hcop_k1] at this
        have := Nat.le_of_dvd (by omega) this
        have := hp.1; omega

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
    · subst hxy
      simp [listProd, List.erase]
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
    · subst hzx
      simp [List.erase] at h
      exact List.Mem.tail _ h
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
  | 0 => by
    simp only [range1, List.not_mem_nil, false_iff]
    omega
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
  | k + 1 =>
    noDup_append_singleton (noDup_range1 k) (by
      rw [mem_range1_iff k]; omega)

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
      have hsub : (A % p - B % p) * c = (A % p) * c - (B % p) * c := Nat.sub_mul _ _ _
      rw [hsub]
      have hle2 : (B % p) * c ≤ (A % p) * c := Nat.mul_le_mul_right c hle
      have : ((A % p) * c - (B % p) * c) % p = 0 := by
        have h1 := Nat.div_add_mod ((A % p) * c) p
        have h2 := Nat.div_add_mod ((B % p) * c) p
        rw [hmod] at h1
        have hdiff : (A % p) * c - (B % p) * c = p * (((A % p) * c) / p - ((B % p) * c) / p) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    have hd2 : p ∣ (A % p - B % p) := by
      rw [Nat.mul_comm] at hd
      exact dvd_mul_of_coprime_aux hcop hd
    by_cases hp0 : p = 0
    · subst hp0; simp at hmod; omega
    · have hlt : A % p - B % p < p := by
        have := Nat.mod_lt A (Nat.pos_of_ne_zero hp0); omega
      rcases hd2 with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' =>
        have : p * (k' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos k')
        omega
  · have hle' : A % p ≤ B % p := by omega
    have hd : p ∣ ((B % p - A % p) * c) := by
      have hsub : (B % p - A % p) * c = (B % p) * c - (A % p) * c := Nat.sub_mul _ _ _
      rw [hsub]
      have hle2 : (A % p) * c ≤ (B % p) * c := Nat.mul_le_mul_right c hle'
      have : ((B % p) * c - (A % p) * c) % p = 0 := by
        have h1 := Nat.div_add_mod ((A % p) * c) p
        have h2 := Nat.div_add_mod ((B % p) * c) p
        rw [hmod] at h1
        have hdiff : (B % p) * c - (A % p) * c = p * (((B % p) * c) / p - ((A % p) * c) / p) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    have hd2 : p ∣ (B % p - A % p) := by
      rw [Nat.mul_comm] at hd
      exact dvd_mul_of_coprime_aux hcop hd
    by_cases hp0 : p = 0
    · subst hp0; simp at hmod; omega
    · have hlt : B % p - A % p < p := by
        have := Nat.mod_lt B (Nat.pos_of_ne_zero hp0); omega
      rcases hd2 with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' =>
        have : p * (k' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos k')
        omega

/-- Fermat's Little Theorem from scratch. -/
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
          have hpd : p ∣ a * i := Nat.dvd_of_mod_eq_zero h0
          rcases prime_dvd_mul hp hpd with ha | hi'
          · exact hndvd ha
          · have := Nat.le_of_dvd (by omega) hi'; omega
        · show 0 < (a * i) % p; omega
      omega
    · simp [length_range1]
  rw [listProd_map_range1, listProd_range1] at hperm
  have hcongr : prod1 (fun i => a * i) (p - 1) % p = prod1 f (p - 1) % p := by
    apply prod1_mod_congr
    intro i _ _
    simp [f]
  rw [hperm, prod1_mul_const] at hcongr
  have h1 : (a ^ (p - 1) * prod1 id (p - 1)) % p = (1 * prod1 id (p - 1)) % p := by
    rw [Nat.one_mul]; exact hcongr
  have hcop_fact : Nat.gcd p (prod1 id (p - 1)) = 1 :=
    prod1_id_coprime hp (p - 1) (by omega)
  have hres := cancel_coprime_mod hcop_fact h1
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1mod] at hres
  exact hres

/-! ### 3. Gauss's Lemma for `a = 2` and Second Supplement to Quadratic Reciprocity -/

def gauss2Map (p : Nat) (i : Nat) : Nat :=
  if 2 * i ≤ p / 2 then 2 * i else p - 2 * i

theorem gauss2_perm_prod {p : Nat} (hp2 : 3 ≤ p) (hodd : p % 2 = 1) :
    prod1 (gauss2Map p) ((p - 1) / 2) = prod1 id ((p - 1) / 2) := by
  let h := (p - 1) / 2
  have hh : 2 * h + 1 = p := by omega
  have hperm : listProd ((range1 h).map (gauss2Map p)) = listProd (range1 h) := by
    apply listProd_eq_of_perm
    · apply noDup_map_of_inj (noDup_range1 h)
      intro x y hx hy hxy
      rw [mem_range1_iff] at hx hy
      unfold gauss2Map at hxy
      split at hxy <;> split at hxy <;> omega
    · exact noDup_range1 h
    · intro z hz
      rw [List.mem_map] at hz
      rcases hz with ⟨i, hi, rfl⟩
      rw [mem_range1_iff] at hi ⊢
      unfold gauss2Map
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

theorem prod1Int_neg_count (p : Nat) :
    ∀ k : Nat, 2 * k ≤ p →
      let c := if k ≤ p / 4 then 0 else k - p / 4
      (p : Int) ∣ (prod1Int (fun i => ((2 * i : Nat) : Int)) k -
                   ((-1 : Int) ^ c) * prod1Int (fun i => (gauss2Map p i : Int)) k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [prod1Int]
  | succ k ih =>
    intro h2k_le
    have ih' := ih (by omega)
    dsimp only at ih' ⊢
    simp only [prod1Int]
    by_cases hle : k + 1 ≤ p / 4
    · have hle_k : k ≤ p / 4 := by omega
      simp only [hle, hle_k, ite_true] at ih' ⊢
      have hg : gauss2Map p (k + 1) = 2 * (k + 1) := by
        unfold gauss2Map; split <;> omega
      rw [hg]
      simp only [Int.pow_zero, Int.one_mul] at ih' ⊢
      rcases ih' with ⟨m, hm⟩
      refine ⟨m * ((2 * (k + 1) : Nat) : Int), ?_⟩
      have hfactor :
          prod1Int (fun i => ((2 * i : Nat) : Int)) k * ((2 * (k + 1) : Nat) : Int) -
          prod1Int (fun i => (gauss2Map p i : Int)) k * ((2 * (k + 1) : Nat) : Int) =
          (prod1Int (fun i => ((2 * i : Nat) : Int)) k -
           prod1Int (fun i => (gauss2Map p i : Int)) k) * ((2 * (k + 1) : Nat) : Int) := by
        rw [Int.sub_mul]
      rw [hfactor, hm, Int.mul_assoc]
    · have h2k_gt : ¬ (2 * (k + 1) ≤ p / 2) := by omega
      have hg : gauss2Map p (k + 1) = p - 2 * (k + 1) := by
        unfold gauss2Map; simp [h2k_gt]
      have hc_eq : (if k + 1 ≤ p / 4 then 0 else k + 1 - p / 4) =
                   (if k ≤ p / 4 then 0 else k - p / 4) + 1 := by
        by_cases hk : k ≤ p / 4 <;> simp [hle, hk] <;> omega
      rw [hc_eq, hg]
      have hsub_cast : ((p - 2 * (k + 1) : Nat) : Int) = (p : Int) - ((2 * (k + 1) : Nat) : Int) := by
        omega
      rw [hsub_cast]
      rcases ih' with ⟨m, hm⟩
      let c0 := if k ≤ p / 4 then 0 else k - p / 4
      let A := prod1Int (fun i => ((2 * i : Nat) : Int)) k
      let B := prod1Int (fun i => (gauss2Map p i : Int)) k
      let t := ((2 * (k + 1) : Nat) : Int)
      have hpow : (-1 : Int) ^ (c0 + 1) = -((-1 : Int) ^ c0) := by
        rw [Int.pow_succ]; omega
      refine ⟨m * t + (-1 : Int) ^ c0 * B, ?_⟩
      change A * t - (-1 : Int) ^ (c0 + 1) * (B * ((p : Int) - t)) =
             (p : Int) * (m * t + (-1 : Int) ^ c0 * B)
      have hm' : A - (-1 : Int) ^ c0 * B = (p : Int) * m := hm
      have hA : A = (p : Int) * m + (-1 : Int) ^ c0 * B := by omega
      rw [hpow, hA]
      rw [Int.add_mul, Int.neg_mul, Int.sub_neg, Int.mul_sub, Int.mul_sub, Int.mul_add]
      have he1 : (-1 : Int) ^ c0 * (B * (p : Int)) = (p : Int) * ((-1 : Int) ^ c0 * B) := by
        rw [Int.mul_comm B (p : Int), ← Int.mul_assoc, Int.mul_comm ((-1 : Int) ^ c0) (p : Int), Int.mul_assoc]
      have he2 : (-1 : Int) ^ c0 * (B * t) = (-1 : Int) ^ c0 * B * t := by
        rw [Int.mul_assoc]
      rw [he1, he2, Int.mul_assoc (p : Int) m t]
      omega

/-- Second supplement to quadratic reciprocity:
    if `p` is an odd prime and `(p : Int) ∣ 2 * x^2 - 1`, then `p % 8 = 1 ∨ p % 8 = 7`. -/
theorem two_qr_mod_eight {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    {x : Int} (hdvd : (p : Int) ∣ 2 * x ^ 2 - 1) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  let h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by omega
  -- Step 1: Gauss's lemma for a = 2 gives (p : Int) ∣ (2^h - (-1)^c) * h!
  have hgauss := prod1Int_neg_count p h (by omega)
  dsimp only at hgauss
  rw [prod1Int_ofNat (fun i => 2 * i) h, prod1Int_ofNat (gauss2Map p) h] at hgauss
  rw [prod1_mul_const 2 h, gauss2_perm_prod hp3 hodd] at hgauss
  let c := if h ≤ p / 4 then 0 else h - p / 4
  have hc_val : c = h - p / 4 := by
    show (if h ≤ p / 4 then 0 else h - p / 4) = h - p / 4
    by_cases hle : h ≤ p / 4 <;> simp [hle] <;> omega
  -- Step 2: From (p : Int) ∣ 2 * x^2 - 1, get a : Nat with (2 * a^2) % p = 1 and ¬ p ∣ a
  let a : Nat := Int.toNat (x % (p : Int))
  have ha_cast : (a : Int) = x % (p : Int) := by
    have hnn : 0 ≤ x % (p : Int) := Int.emod_nonneg x (by omega)
    exact Int.toNat_of_nonneg hnn
  have hax : (p : Int) ∣ (2 * (a : Int) ^ 2 - 1) := by
    rcases hdvd with ⟨k, hk⟩
    let q := x / (p : Int)
    have hxmod : x = (p : Int) * q + (a : Int) := by
      have h1 : (p : Int) * (x / (p : Int)) + x % (p : Int) = x := by
        have := Int.emod_add_mul_ediv x (p : Int)
        omega
      rw [← ha_cast] at h1
      exact h1.symm
    have hsq : x ^ 2 = (p : Int) * ((p : Int) * q ^ 2 + 2 * q * (a : Int)) + (a : Int) ^ 2 := by
      rw [hxmod, int_sq, int_sq, int_sq]
      grind
    refine ⟨k - 2 * ((p : Int) * q ^ 2 + 2 * q * (a : Int)), ?_⟩
    grind
  have h2a_mod : (2 * a ^ 2) % p = 1 := by
    rcases hax with ⟨k, hk⟩
    have hsq : (a : Int) ^ 2 = ((a ^ 2 : Nat) : Int) := by
      rw [int_sq, Nat.pow_two, Int.natCast_mul]
    rw [hsq] at hk
    have hcast : ((2 * a ^ 2 : Nat) : Int) = (p : Int) * k + 1 := by
      rw [Int.natCast_mul]
      omega
    have hk_nn : 0 ≤ k := by
      by_cases hlt : k < 0
      · exfalso
        have hle : k ≤ -1 := by omega
        have hpk : (p : Int) * k ≤ (p : Int) * (-1) :=
          Int.mul_le_mul_of_nonneg_left hle (by omega)
        have : (p : Int) * (-1) = -(p : Int) := by omega
        omega
      · omega
    have hkn : (Int.toNat k : Int) = k := Int.toNat_of_nonneg hk_nn
    have hnat : 2 * a ^ 2 = p * Int.toNat k + 1 := by
      have : ((2 * a ^ 2 : Nat) : Int) = ((p * Int.toNat k + 1 : Nat) : Int) := by
        rw [Int.natCast_add, Int.natCast_mul p (Int.toNat k), hkn]
        exact hcast
      exact Int.ofNat.inj this
    rw [hnat, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hndvd_a : ¬ p ∣ a := by
    intro hpa
    rcases hpa with ⟨m, hm⟩
    have : (2 * a ^ 2) % p = 0 := by
      have : 2 * a ^ 2 = p * (2 * p * m ^ 2) := by
        rw [hm, Nat.pow_two, Nat.pow_two]; grind
      rw [this, Nat.mul_mod_right]
    omega
  -- Step 3: Raise (2 * a^2) % p = 1 to power h, use Fermat's Little Theorem: a^(2h) % p = 1
  have hpow_mod : ∀ n : Nat, ((2 * a ^ 2) ^ n) % p = 1 := by
    intro n
    induction n with
    | zero =>
      rw [Nat.pow_zero]
      exact Nat.mod_eq_of_lt (by omega)
    | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, h2a_mod, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have h2ah : (2 ^ h * a ^ (p - 1)) % p = 1 := by
    have h1 := hpow_mod h
    rw [Nat.mul_pow, ← Nat.pow_mul, h2h] at h1
    exact h1
  have hfermat : a ^ (p - 1) % p = 1 := fermat_little_nat hp hndvd_a
  have h2h_mod : (2 ^ h) % p = 1 := by
    rw [Nat.mul_mod, hfermat, Nat.mul_one, Nat.mod_mod] at h2ah
    exact h2ah
  -- Step 4: Combine (2^h) % p = 1 with Gauss's lemma
  have hc_even : c % 2 = 0 := by
    by_cases hce : c % 2 = 0
    · exact hce
    · exfalso
      have hneg : (-1 : Int) ^ c = -1 := by
        have hodd_c : c = 2 * (c / 2) + 1 := by omega
        rw [hodd_c, Int.pow_succ, Int.pow_mul]
        have : (-1 : Int) ^ 2 = 1 := rfl
        rw [this, Int.one_pow]
        rfl
      change (p : Int) ∣ (((2 ^ h * prod1 id h : Nat) : Int) -
             (-1 : Int) ^ c * (prod1 id h : Int)) at hgauss
      rw [hneg] at hgauss
      have hdvd_nat : p ∣ (2 ^ h + 1) * prod1 id h := by
        rcases hgauss with ⟨m, hm⟩
        have hcast1 : ((2 ^ h * prod1 id h : Nat) : Int) = ((2 ^ h : Nat) : Int) * (prod1 id h : Int) :=
          Int.natCast_mul _ _
        have hcast2 : (((2 ^ h + 1) * prod1 id h : Nat) : Int) =
            ((2 ^ h : Nat) : Int) * (prod1 id h : Int) + (prod1 id h : Int) := by
          rw [Nat.add_mul, Nat.one_mul, Int.natCast_add, Int.natCast_mul]
        have heq : (((2 ^ h + 1) * prod1 id h : Nat) : Int) = (p : Int) * m := by
          omega
        have hm_nn : 0 ≤ m := by
          by_cases hlt : m < 0
          · exfalso
            have hle : m ≤ -1 := by omega
            have hpm : (p : Int) * m ≤ (p : Int) * (-1) :=
              Int.mul_le_mul_of_nonneg_left hle (by omega)
            have : (p : Int) * (-1) = -(p : Int) := by omega
            omega
          · omega
        refine ⟨Int.toNat m, ?_⟩
        have hmn : (Int.toNat m : Int) = m := Int.toNat_of_nonneg hm_nn
        have : (((2 ^ h + 1) * prod1 id h : Nat) : Int) = ((p * Int.toNat m : Nat) : Int) := by
          rw [Int.natCast_mul (p) (Int.toNat m), hmn]; exact heq
        exact Int.ofNat.inj this
      have hcop_fact : Nat.gcd p (prod1 id h) = 1 := prod1_id_coprime hp h (by omega)
      rw [Nat.mul_comm] at hdvd_nat
      have hp_dvd : p ∣ (2 ^ h + 1) := dvd_mul_of_coprime_aux hcop_fact hdvd_nat
      have hmod0 : (2 ^ h + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
      have hmod2 : (2 ^ h + 1) % p = 2 := by
        have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
        have h2p : 2 % p = 2 := Nat.mod_eq_of_lt (by omega)
        rw [Nat.add_mod, h2h_mod, h1p]
        exact h2p
      omega
  -- Step 5: c = (p - 1) / 2 - p / 4 is even ↔ p % 8 ∈ {1, 7}
  omega

/-- Every odd positive integer `m` dividing `2 * x^2 - 1` satisfies `m % 8 = 1 ∨ m % 8 = 7`. -/
theorem odd_dvd_two_sq_sub_one_mod8 :
    ∀ m : Nat, 0 < m → m % 2 = 1 → ∀ x : Int, (m : Int) ∣ (2 * x ^ 2 - 1) →
      m % 8 = 1 ∨ m % 8 = 7 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm0 hmodd x hdvd
    by_cases hm1 : m = 1
    · left; omega
    · have hm2 : 2 ≤ m := by omega
      rcases exists_prime_factor m hm2 with ⟨p, hpp, hpm⟩
      rcases hpm with ⟨q, hmq⟩
      have hp_odd : p % 2 = 1 := by
        have hmul2 : (p % 2 * (q % 2)) % 2 = 1 := by
          rw [← Nat.mul_mod, ← hmq]; exact hmodd
        rcases (by omega : p % 2 = 0 ∨ p % 2 = 1) with h0 | h1
        · rw [h0] at hmul2; simp at hmul2
        · exact h1
      have hq_odd : q % 2 = 1 := by
        have hmul2 : (p % 2 * (q % 2)) % 2 = 1 := by
          rw [← Nat.mul_mod, ← hmq]; exact hmodd
        rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with h0 | h1
        · rw [h0] at hmul2; simp at hmul2
        · exact h1
      have hq_pos : 0 < q := by
        cases q with
        | zero => omega
        | succ _ => exact Nat.succ_pos _
      have hp_ge2 : 2 ≤ p := hpp.1
      have hq_lt : q < m := by
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp_ge2
        omega
      have hp_dvd : (p : Int) ∣ (2 * x ^ 2 - 1) := by
        rcases hdvd with ⟨k, hk⟩
        refine ⟨(q : Int) * k, ?_⟩
        rw [hmq, Int.natCast_mul] at hk
        grind
      have hq_dvd : (q : Int) ∣ (2 * x ^ 2 - 1) := by
        rcases hdvd with ⟨k, hk⟩
        refine ⟨(p : Int) * k, ?_⟩
        rw [hmq, Int.natCast_mul] at hk
        grind
      have hp8 : p % 8 = 1 ∨ p % 8 = 7 := two_qr_mod_eight hpp hp_odd hp_dvd
      have hq8 : q % 8 = 1 ∨ q % 8 = 7 := ih q hq_lt hq_pos hq_odd x hq_dvd
      rw [hmq, Nat.mul_mod]
      rcases hp8 with hp1 | hp7
      · rcases hq8 with hq1 | hq7
        · rw [hp1, hq1]; left; rfl
        · rw [hp1, hq7]; right; rfl
      · rcases hq8 with hq1 | hq7
        · rw [hp7, hq1]; right; rfl
        · rw [hp7, hq7]; left; rfl

/-! ### 4. Cubic Exclusion for `W_3(a_0) = 4 a_0^2 - 3` (Even `a_0`) -/

/-- For all integers `x, y` with `2 ∣ x`, `4 * x^2 ≠ y^3 + 3`. -/
theorem four_sq_ne_cube_add_three (x y : Int) (hx : 2 ∣ x) :
    4 * x ^ 2 ≠ y ^ 3 + 3 := by
  intro heq
  rcases hx with ⟨u, rfl⟩
  -- Step 1: y % 8 = 5
  have hy8 : y % 8 = 5 := by
    have h16 : (16 : Int) * u ^ 2 = y ^ 3 + 3 := by
      have : 4 * (2 * u) ^ 2 = 16 * u ^ 2 := by rw [int_sq, int_sq]; grind
      omega
    have hmod8 : (y ^ 3 + 3) % 8 = 0 := by
      rw [← h16]
      have : (16 : Int) * u ^ 2 = 8 * (2 * u ^ 2) := by grind
      rw [this, Int.mul_emod_right]
    have hpow : y ^ 3 % 8 = ((y % 8) ^ 3) % 8 := by
      rw [int_cube, int_cube]
      have h1 : (y * y * y) % 8 = ((y * y) % 8 * (y % 8)) % 8 := Int.mul_emod _ _ _
      have h2 : (y * y) % 8 = ((y % 8) * (y % 8)) % 8 := Int.mul_emod _ _ _
      have h3 : ((y % 8 * (y % 8)) % 8 * (y % 8)) % 8 = (y % 8 * (y % 8) * (y % 8)) % 8 := by
        rw [Int.mul_emod ((y % 8 * (y % 8)) % 8), Int.emod_emod, ← Int.mul_emod]
      rw [h1, h2, h3]
    have hr_ge : 0 ≤ y % 8 := Int.emod_nonneg y (by omega)
    have hr_lt : y % 8 < 8 := Int.emod_lt_of_pos y (by omega)
    have hsum : (y ^ 3 % 8 + 3) % 8 = 0 := by
      rw [Int.add_emod] at hmod8
      simpa using hmod8
    rw [hpow] at hsum
    have hr_cases : y % 8 = 0 ∨ y % 8 = 1 ∨ y % 8 = 2 ∨ y % 8 = 3 ∨
                    y % 8 = 4 ∨ y % 8 = 5 ∨ y % 8 = 6 ∨ y % 8 = 7 := by omega
    rcases hr_cases with h | h | h | h | h | h | h | h <;> rw [h] at hsum <;> first | exact h | (exfalso; omega)
  -- Step 2: mInt = y^2 - y + 1 > 0 and mInt % 8 = 5
  let mInt : Int := y ^ 2 - y + 1
  have hm_pos : 0 < mInt := by
    show 0 < y ^ 2 - y + 1
    have h4 : 4 * (y ^ 2 - y + 1) = (2 * y - 1) ^ 2 + 3 := by
      rw [int_sq, int_sq]; grind
    have hsq : 0 ≤ (2 * y - 1) ^ 2 := by
      rw [int_sq]
      by_cases h0 : 0 ≤ 2 * y - 1
      · exact Int.mul_nonneg h0 h0
      · have hneg : 0 ≤ -(2 * y - 1) := by omega
        have := Int.mul_nonneg hneg hneg
        grind
    omega
  have hm_mod8 : mInt % 8 = 5 := by
    show (y ^ 2 - y + 1) % 8 = 5
    have hsq : y ^ 2 % 8 = ((y % 8) ^ 2) % 8 := by
      rw [int_sq, int_sq, Int.mul_emod]
    rw [Int.add_emod, Int.sub_emod, hsq, hy8]
    rfl
  -- Step 3: 2 * (2 * (2*u)^2 - 1) = (y + 1) * mInt, and 2 ∣ (y + 1), so mInt ∣ 2 * (2*u)^2 - 1
  have hfact : (y + 1) * mInt = 2 * (2 * (2 * u) ^ 2 - 1) := by
    show (y + 1) * (y ^ 2 - y + 1) = 2 * (2 * (2 * u) ^ 2 - 1)
    have hcube : (y + 1) * (y ^ 2 - y + 1) = y ^ 3 + 1 := by
      rw [int_sq, int_cube]; grind
    omega
  have hy1_even : (2 : Int) ∣ (y + 1) := by
    refine ⟨(y + 1) / 2, ?_⟩
    omega
  rcases hy1_even with ⟨k, hk⟩
  have hm_dvd : mInt ∣ (2 * (2 * u) ^ 2 - 1) := by
    refine ⟨k, ?_⟩
    rw [hk, Int.mul_assoc] at hfact
    have hcancel : k * mInt = 2 * (2 * u) ^ 2 - 1 := by omega
    grind
  -- Step 4: Convert mInt to Nat and apply odd_dvd_two_sq_sub_one_mod8
  let m : Nat := Int.toNat mInt
  have hm_cast : (m : Int) = mInt := Int.toNat_of_nonneg (by omega)
  have hm_nat_pos : 0 < m := by omega
  have hm_nat_mod8 : m % 8 = 5 := by omega
  have hm_nat_odd : m % 2 = 1 := by omega
  rw [← hm_cast] at hm_dvd
  have h17 := odd_dvd_two_sq_sub_one_mod8 m hm_nat_pos hm_nat_odd (2 * u) hm_dvd
  omega

/-! ### 5. Connection to Chebyshev Middle-Term Quotient `W_3(a_0) = 4 a_0^2 - 3` -/

def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, a => a
  | n + 2, a => 2 * a * chebT (n + 1) a - chebT n a

def chebW3 (a0 : Int) : Int := 4 * a0 ^ 2 - 3

theorem chebT_three_eq_mul_W3 (a0 : Int) :
    chebT 3 a0 = a0 * chebW3 a0 := by
  simp only [chebT, chebW3]
  rw [int_sq]; grind

/-- For every even integer `a_0`, `W_3(a_0) = 4 a_0^2 - 3` is never a perfect square `y^2`. -/
theorem chebW_three_not_square_even (a0 y : Int) (ha : 2 ∣ a0) :
    chebW3 a0 ≠ y ^ 2 := by
  intro h
  unfold chebW3 at h
  rcases ha with ⟨u, rfl⟩
  let ua : Nat := Int.natAbs u
  let ya : Nat := Int.natAbs y
  have hu2 : (2 * u) ^ 2 = ((4 * ua ^ 2 : Nat) : Int) := by
    rw [int_sq, Nat.pow_two, Int.natCast_mul, Int.natCast_mul]
    have h1' : (ua : Int) * (ua : Int) = u * u := by
      have := Int.natAbs_mul_self (a := u)
      rw [← Int.natCast_mul]; exact this
    rw [h1']; grind
  have hy2 : y ^ 2 = ((ya ^ 2 : Nat) : Int) := by
    rw [int_sq, Nat.pow_two]
    exact (Int.natAbs_mul_self (a := y)).symm
  rw [hu2, hy2] at h
  cases h_ua : ua with
  | zero =>
    rw [h_ua] at h
    have : ((4 * 0 ^ 2 : Nat) : Int) = 0 := rfl
    rw [this] at h
    omega
  | succ k =>
    rw [h_ua] at h
    have hnat : 16 * (k + 1) ^ 2 - 3 = ya ^ 2 := by
      have hge3 : 3 ≤ 16 * (k + 1) ^ 2 := by
        have : 1 ≤ (k + 1) ^ 2 := by
          simp only [Nat.pow_two]; exact Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
        omega
      have h16 : (4 : Int) * ((4 * (k + 1) ^ 2 : Nat) : Int) = ((16 * (k + 1) ^ 2 : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul]; grind
      have hsub : ((16 * (k + 1) ^ 2 - 3 : Nat) : Int) = ((16 * (k + 1) ^ 2 : Nat) : Int) - 3 := by
        omega
      have heq : ((16 * (k + 1) ^ 2 - 3 : Nat) : Int) = ((ya ^ 2 : Nat) : Int) := by
        omega
      exact Int.ofNat.inj heq
    have hlt1 : (4 * k + 3) ^ 2 < 16 * (k + 1) ^ 2 - 3 := by
      simp only [Nat.pow_two]; grind
    have hlt2 : 16 * (k + 1) ^ 2 - 3 < (4 * k + 4) ^ 2 := by
      simp only [Nat.pow_two]; grind
    rw [hnat] at hlt1 hlt2
    have hbound1 : 4 * k + 3 < ya := by
      by_cases hle : ya ≤ 4 * k + 3
      · have : ya ^ 2 ≤ (4 * k + 3) ^ 2 := by
          simp only [Nat.pow_two]; exact Nat.mul_le_mul hle hle
        omega
      · omega
    have hbound2 : ya < 4 * k + 4 := by
      by_cases hle : 4 * k + 4 ≤ ya
      · have : (4 * k + 4) ^ 2 ≤ ya ^ 2 := by
          simp only [Nat.pow_two]; exact Nat.mul_le_mul hle hle
        omega
      · omega
    omega

/-- For every even integer `a_0`, `W_3(a_0) = 4 a_0^2 - 3` is never a perfect cube `y^3`. -/
theorem chebW_three_not_cube_even (a0 y : Int) (ha : 2 ∣ a0) :
    chebW3 a0 ≠ y ^ 3 := by
  intro h
  unfold chebW3 at h
  exact four_sq_ne_cube_add_three a0 y ha (by omega)

/-- Combined power obstruction: for even `a_0`, `W_3(a_0) = 4 a_0^2 - 3` is never
    an `n`-th power `y^n` for any exponent `n` divisible by `2` or `3`. -/
theorem chebW_three_not_pow_two_or_three_even (a0 y : Int) (n : Nat)
    (ha : 2 ∣ a0) (hn : 2 ∣ n ∨ 3 ∣ n) :
    chebW3 a0 ≠ y ^ n := by
  rcases hn with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [Nat.mul_comm, Int.pow_mul]
    exact chebW_three_not_square_even a0 (y ^ k) ha
  · rw [Nat.mul_comm, Int.pow_mul]
    exact chebW_three_not_cube_even a0 (y ^ k) ha

/-! ### 6. Chebyshev Composition Law `T_{m * n}(a) = T_n(T_m(a))` -/

/-- Product-to-sum identity for Chebyshev polynomials:
    `T_{k + m}(a) + T_{k - m}(a) = 2 * T_m(a) * T_k(a)` for `m ≤ k`. -/
theorem chebT_add_sub (a : Int) :
    ∀ m k : Nat, m ≤ k →
      chebT (k + m) a + chebT (k - m) a = 2 * chebT m a * chebT k a := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k hmk
    match m with
    | 0 =>
      simp only [Nat.add_zero, Nat.sub_zero, chebT]
      omega
    | 1 =>
      cases k with
      | zero => omega
      | succ k' =>
        have hk1 : k' + 1 + 1 = k' + 2 := rfl
        have hk2 : k' + 1 - 1 = k' := by omega
        rw [hk1, hk2]
        simp only [chebT]
        omega
    | m' + 2 =>
      have ih1 := ih (m' + 1) (by omega) k (by omega)
      have ih0 := ih m' (by omega) k (by omega)
      have hstep_hi : chebT (k + (m' + 2)) a = 2 * a * chebT (k + (m' + 1)) a - chebT (k + m') a := by
        have e1 : k + (m' + 2) = (k + m') + 2 := by omega
        have e2 : k + (m' + 1) = (k + m') + 1 := by omega
        rw [e1, e2]; rfl
      have hstep_lo : chebT (k - m') a = 2 * a * chebT (k - (m' + 1)) a - chebT (k - (m' + 2)) a := by
        have e1 : k - m' = (k - (m' + 2)) + 2 := by omega
        have e2 : k - (m' + 1) = (k - (m' + 2)) + 1 := by omega
        rw [e1, e2]; rfl
      have hT : chebT (m' + 2) a = 2 * a * chebT (m' + 1) a - chebT m' a := rfl
      rw [hT, hstep_hi]
      have hexp : 2 * (2 * a * chebT (m' + 1) a - chebT m' a) * chebT k a =
          2 * a * (2 * chebT (m' + 1) a * chebT k a) - 2 * chebT m' a * chebT k a := by grind
      rw [hexp, ← ih1, ← ih0, Int.mul_add]
      omega

/-- Chebyshev composition law: `T_{m * n}(a) = T_n(T_m(a))` for all `m n : Nat`. -/
theorem chebT_mul_compose (a : Int) (m : Nat) :
    ∀ n : Nat, chebT (m * n) a = chebT n (chebT m a) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [chebT]
    | 1 => simp [chebT]
    | n' + 2 =>
      have ih1 := ih (n' + 1) (by omega)
      have ih0 := ih n' (by omega)
      have hadd := chebT_add_sub a m (m * (n' + 1)) (Nat.le_mul_of_pos_right m (Nat.succ_pos n'))
      have e1 : m * (n' + 1) + m = m * (n' + 2) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      have e2 : m * (n' + 1) - m = m * n' := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [e1, e2, ih1, ih0] at hadd
      simp only [chebT]
      omega

#print axioms fermat_little_nat
#print axioms two_qr_mod_eight
#print axioms odd_dvd_two_sq_sub_one_mod8
#print axioms four_sq_ne_cube_add_three
#print axioms chebW_three_not_square_even
#print axioms chebW_three_not_cube_even
#print axioms chebW_three_not_pow_two_or_three_even
#print axioms chebT_mul_compose

end ChebyshevCubicExclusion
