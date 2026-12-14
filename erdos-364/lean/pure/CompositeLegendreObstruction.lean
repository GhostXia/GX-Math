/-
  Entry 029: Complete Euler-Legendre Genus Obstructions for b^3 t^2 = a^3 s^2 + 2
  and Composite d = p * q Splitting Elimination
  Zero-dependency pure Lean 4 (no Mathlib, no sorry, standard axioms only).

  Builds on our self-contained Fermat's Little Theorem and Gauss's Lemma for `a = 2`
  (Entry 024) to prove the exact Euler-Legendre congruences for EVERY odd prime dividing
  `a` or `b` in the endpoint equation `b^3 * t^2 = a^3 * s^2 + 2` (Entry 013):

  Main theorems:
  1. `two_euler_mod_eight`: For every odd prime `p`,
       - `p % 8 = 1 ∨ p % 8 = 7 → 2 ^ ((p - 1) / 2) % p = 1`
       - `p % 8 = 3 ∨ p % 8 = 5 → 2 ^ ((p - 1) / 2) % p = p - 1`
  2. `cubePair_euler_lower_prime`: If `b^3 * t^2 = a^3 * s^2 + 2` (`a, b : Nat`) and
       `q` is an odd prime dividing `a`, then:
       - `q % 8 = 1 ∨ q % 8 = 7 → b ^ ((q - 1) / 2) % q = 1`
       - `q % 8 = 3 ∨ q % 8 = 5 → b ^ ((q - 1) / 2) % q = q - 1`
  3. `cubePair_euler_upper_prime`: If `b^3 * t^2 = a^3 * s^2 + 2` (`a, b : Nat`) and
       `p` is an odd prime dividing `b`, then:
       - `p % 8 = 1 ∨ p % 8 = 3 → a ^ ((p - 1) / 2) % p = 1`
       - `p % 8 = 5 ∨ p % 8 = 7 → a ^ ((p - 1) / 2) % p = p - 1`
  4. `cubePair_pq_composite_elim`: For any primes `p % 8 = 1`, `q % 8 = 7` with
       `p ^ ((q - 1) / 2) % q ≠ 1` and `q ^ ((p - 1) / 2) % p ≠ 1`, BOTH composite
       splittings `(a, b) = (q, p)` and `(a, b) = (p, q)` are unconditionally impossible,
       forcing any `d = p * q` solution into the `b = 1` branch (`(a, b) = (p * q, 1)`).
-/

namespace CompositeLegendreObstruction

/-! ### 1. Primality, Fermat's Little Theorem, and Gauss's Lemma for `a = 2` -/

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
    rw [prod1_mul_const a k, Nat.pow_succ]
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
      have ih := length_erase_of_mem ys hmem; omega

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
    · subst hzx; simp only [List.erase, beq_self_eq_true]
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
    · intro hm; rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hfy⟩
      have heq := hinj y x (List.Mem.tail _ hy) (List.Mem.head _) hfy
      exact hnx (heq ▸ hy)
    · exact noDup_map_of_inj hnd (fun a b ha hb => hinj a b (List.Mem.tail _ ha) (List.Mem.tail _ hb))

theorem cancel_coprime_mod {p c A B : Nat} (hcop : Nat.gcd p c = 1)
    (h : (A * c) % p = (B * c) % p) : A % p = B % p := by
  have hmod : ((A % p) * c) % p = ((B % p) * c) % p := by
    have hA : ((A % p) * c) % p = (A * c) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hB : ((B % p) * c) % p = (B * c) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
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
      intro x y hx hy hfx
      rw [mem_range1_iff] at hx hy
      have hmul : (x * a) % p = (y * a) % p := by
        simp only [f] at hfx; rwa [Nat.mul_comm x a, Nat.mul_comm y a]
      have hxy := cancel_coprime_mod hcop_a hmul
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hxy
      exact hxy
    · exact noDup_range1 (p - 1)
    · intro z hz
      rw [List.mem_map] at hz; rcases hz with ⟨i, hi, rfl⟩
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
  have hcongr : prod1 (fun i => a * i) (p - 1) % p = prod1 f (p - 1) % p :=
    prod1_mod_congr p _ _ (p - 1) (fun i _ _ => by simp [f])
  rw [hperm, prod1_mul_const] at hcongr
  have h1 : (a ^ (p - 1) * prod1 id (p - 1)) % p = (1 * prod1 id (p - 1)) % p := by
    rw [Nat.one_mul]; exact hcongr
  have hcop_fact : Nat.gcd p (prod1 id (p - 1)) = 1 := prod1_id_coprime hp (p - 1) (by omega)
  have hres := cancel_coprime_mod hcop_fact h1
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1mod] at hres; exact hres

/-! ### 2. Exact Value of `2 ^ ((p - 1) / 2) % p` via Gauss's Lemma -/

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
      rw [mem_range1_iff] at hx hy; unfold gauss2Map at hxy
      split at hxy <;> split at hxy <;> omega
    · exact noDup_range1 h
    · intro z hz
      rw [List.mem_map] at hz; rcases hz with ⟨i, hi, rfl⟩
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
  intro k
  induction k with
  | zero => intro _; simp [prod1Int]
  | succ k ih =>
    intro h2k_le
    have ih' := ih (by omega)
    dsimp only at ih' ⊢
    simp only [prod1Int]
    by_cases hle : k + 1 ≤ p / 4
    · have hle_k : k ≤ p / 4 := by omega
      simp only [hle, hle_k, ite_true] at ih' ⊢
      have hg : gauss2Map p (k + 1) = 2 * (k + 1) := by unfold gauss2Map; split <;> omega
      rw [hg]; simp only [Int.pow_zero, Int.one_mul] at ih' ⊢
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
      have hg : gauss2Map p (k + 1) = p - 2 * (k + 1) := by unfold gauss2Map; simp [h2k_gt]
      have hc_eq : (if k + 1 ≤ p / 4 then 0 else k + 1 - p / 4) =
                   (if k ≤ p / 4 then 0 else k - p / 4) + 1 := by
        by_cases hk : k ≤ p / 4 <;> simp [hle, hk] <;> omega
      rw [hc_eq, hg]
      have hsub_cast : ((p - 2 * (k + 1) : Nat) : Int) = (p : Int) - ((2 * (k + 1) : Nat) : Int) := by omega
      rw [hsub_cast]
      rcases ih' with ⟨m, hm⟩
      let c0 := if k ≤ p / 4 then 0 else k - p / 4
      let A := prod1Int (fun i => ((2 * i : Nat) : Int)) k
      let B := prod1Int (fun i => (gauss2Map p i : Int)) k
      let t := ((2 * (k + 1) : Nat) : Int)
      have hpow : (-1 : Int) ^ (c0 + 1) = -((-1 : Int) ^ c0) := by rw [Int.pow_succ]; omega
      refine ⟨m * t + (-1 : Int) ^ c0 * B, ?_⟩
      change A * t - (-1 : Int) ^ (c0 + 1) * (B * ((p : Int) - t)) =
             (p : Int) * (m * t + (-1 : Int) ^ c0 * B)
      have hm' : A - (-1 : Int) ^ c0 * B = (p : Int) * m := hm
      have hA : A = (p : Int) * m + (-1 : Int) ^ c0 * B := by omega
      rw [hpow, hA]; grind

/-- **Complete Second Supplement to Quadratic Reciprocity (Euler-criterion form)**:
    for every odd prime `p`:
    - if `p % 8 = 1 ∨ p % 8 = 7`, then `2 ^ ((p - 1) / 2) % p = 1`;
    - if `p % 8 = 3 ∨ p % 8 = 5`, then `2 ^ ((p - 1) / 2) % p = p - 1`. -/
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
    -- Hence (2^h * h!) % p = (1 * h!) % p
    have hmod_eq : (2 ^ h * prod1 id h) % p = (1 * prod1 id h) % p := by
      rcases hgauss with ⟨m, hm⟩
      have hge : 1 * prod1 id h ≤ 2 ^ h * prod1 id h := by
        have h2ge : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by omega)
        exact Nat.mul_le_mul_right _ h2ge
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
          rw [Int.natCast_mul, hmn]; exact hdiff_cast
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
      rw [Nat.add_mul, Nat.one_mul, Int.natCast_add]
      omega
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
    have hp_dvd : p ∣ (2 ^ h + 1) := dvd_mul_of_coprime_aux hcop_fact hnat_dvd
    have hmod0 : (2 ^ h + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
    have hlt : 2 ^ h % p < p := Nat.mod_lt _ (by omega)
    rw [Nat.add_mod] at hmod0
    have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1p] at hmod0
    change 2 ^ h % p = p - 1
    by_cases hlt' : 2 ^ h % p + 1 < p
    · rw [Nat.mod_eq_of_lt hlt'] at hmod0; omega
    · omega

/-! ### 3. Complete Euler-Legendre Obstructions for `b^3 * t^2 = a^3 * s^2 + 2` -/

theorem pow_mod_congr {a b m : Nat} (h : a % m = b % m) : ∀ n : Nat, a ^ n % m = b ^ n % m
  | 0 => rfl
  | n + 1 => by rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, pow_mod_congr h n, h, ← Nat.mul_mod]

/-- **Lower-endpoint Euler-Legendre Obstruction**:
    if `b^3 * t^2 = a^3 * s^2 + 2` and `q` is an odd prime dividing `a`, then:
    - `q % 8 = 1 ∨ q % 8 = 7 → b ^ ((q - 1) / 2) % q = 1`
    - `q % 8 = 3 ∨ q % 8 = 5 → b ^ ((q - 1) / 2) % q = q - 1`. -/
theorem cubePair_euler_lower_prime {a b s t q : Nat}
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2)
    (hq : IsPrime q) (hq_odd : q % 2 = 1) (hqa : q ∣ a) :
    ((q % 8 = 1 ∨ q % 8 = 7) → b ^ ((q - 1) / 2) % q = 1) ∧
    ((q % 8 = 3 ∨ q % 8 = 5) → b ^ ((q - 1) / 2) % q = q - 1) := by
  have hq3 : 3 ≤ q := by have := hq.1; omega
  let h := (q - 1) / 2
  have h2h : 2 * h = q - 1 := by omega
  -- b * (b * t)^2 ≡ 2 (mod q)
  have hmod2 : (b * (b * t) ^ 2) % q = 2 % q := by
    have hbt : b * (b * t) ^ 2 = b ^ 3 * t ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
    rw [hbt, heq]
    rcases hqa with ⟨k, rfl⟩
    have hdiv : q ∣ (q * k) ^ 3 * s ^ 2 := by
      refine ⟨q ^ 2 * k ^ 3 * s ^ 2, ?_⟩
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
    rcases hdiv with ⟨m, hm⟩
    rw [hm, Nat.mul_add_mod]
  -- Neither b nor (b * t) is divisible by q (otherwise q ∣ 2)
  have hndvd_bt : ¬ q ∣ (b * t) := by
    intro hd
    have h0 : (b * (b * t) ^ 2) % q = 0 := by
      rcases hd with ⟨m, hm⟩
      have : b * (b * t) ^ 2 = q * (b * q * m ^ 2) := by
        rw [hm]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
      rw [this, Nat.mul_mod_right]
    have h2q : 2 % q = 2 := Nat.mod_eq_of_lt (by omega)
    omega
  -- Raise b * (b * t)^2 ≡ 2 (mod q) to power h:
  -- b^h * (b*t)^(q-1) ≡ 2^h (mod q), and by Fermat (b*t)^(q-1) ≡ 1 (mod q)!
  have hpow_eq : (b * (b * t) ^ 2) ^ h % q = 2 ^ h % q := pow_mod_congr hmod2 h
  rw [Nat.mul_pow, ← Nat.pow_mul, h2h] at hpow_eq
  have hferm : (b * t) ^ (q - 1) % q = 1 := fermat_little_nat hq hndvd_bt
  have hbh : b ^ h % q = 2 ^ h % q := by
    rw [Nat.mul_mod, hferm, Nat.mul_one, Nat.mod_mod] at hpow_eq
    exact hpow_eq
  have h2e := two_euler_mod_eight hq hq_odd
  exact ⟨fun h17 => by rw [hbh]; exact h2e.1 h17,
         fun h35 => by rw [hbh]; exact h2e.2 h35⟩

/-- **Upper-endpoint Euler-Legendre Obstruction**:
    if `b^3 * t^2 = a^3 * s^2 + 2` and `p` is an odd prime dividing `b`, then:
    - `p % 8 = 1 ∨ p % 8 = 3 → a ^ ((p - 1) / 2) % p = 1`
    - `p % 8 = 5 ∨ p % 8 = 7 → a ^ ((p - 1) / 2) % p = p - 1`. -/
theorem cubePair_euler_upper_prime {a b s t p : Nat}
    (heq : b ^ 3 * t ^ 2 = a ^ 3 * s ^ 2 + 2)
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hpb : p ∣ b) :
    ((p % 8 = 1 ∨ p % 8 = 3) → a ^ ((p - 1) / 2) % p = 1) ∧
    ((p % 8 = 5 ∨ p % 8 = 7) → a ^ ((p - 1) / 2) % p = p - 1) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  let h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by omega
  -- a * (a * s)^2 + 2 ≡ 0 (mod p), so a * (a * s)^2 ≡ (p - 1) * 2 (mod p)
  have hdiv_sum : p ∣ (a * (a * s) ^ 2 + 2) := by
    have has : a * (a * s) ^ 2 = a ^ 3 * s ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
    rw [has, ← heq]
    rcases hpb with ⟨k, rfl⟩
    refine ⟨p ^ 2 * k ^ 3 * t ^ 2, ?_⟩
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
  have hmod_neg2 : (a * (a * s) ^ 2) % p = ((p - 1) * 2) % p := by
    rcases hdiv_sum with ⟨m, hm⟩
    -- a*(a*s)^2 + 2 = p*m → (p-1)*2 + (a*(a*s)^2 + 2) = p*(m + 2) → a*(a*s)^2 + 2p = ...
    -- Even simpler: m ≥ 1 since a*(a*s)^2 + 2 ≥ 2, so a*(a*s)^2 = p*(m - 1) + (p - 2)
    -- and (p - 1) * 2 = p * 1 + (p - 2)!
    have hm1 : 1 ≤ m := by
      cases m with
      | zero => omega
      | succ _ => omega
    have h1 : a * (a * s) ^ 2 = p * (m - 1) + (p - 2) := by
      have hp_le : p ≤ p * m := Nat.le_mul_of_pos_right p hm1
      have : p * (m - 1) + p = p * m := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
      omega
    have h2 : (p - 1) * 2 = p * 1 + (p - 2) := by omega
    rw [h1, h2, Nat.mul_add_mod, Nat.mul_add_mod]
  have hndvd_as : ¬ p ∣ (a * s) := by
    intro hd
    have h0 : p ∣ a * (a * s) ^ 2 := by
      rcases hd with ⟨m, hm⟩
      refine ⟨a * p * m ^ 2, ?_⟩
      rw [hm]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
    have h2 : p ∣ 2 := by
      rcases hdiv_sum with ⟨m1, hm1⟩
      rcases h0 with ⟨m2, hm2⟩
      refine ⟨m1 - m2, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    have := Nat.le_of_dvd (by omega) h2; omega
  have hpow_eq : (a * (a * s) ^ 2) ^ h % p = ((p - 1) * 2) ^ h % p := pow_mod_congr hmod_neg2 h
  rw [Nat.mul_pow, ← Nat.pow_mul, h2h] at hpow_eq
  have hferm : (a * s) ^ (p - 1) % p = 1 := fermat_little_nat hp hndvd_as
  have hah : a ^ h % p = ((p - 1) ^ h * 2 ^ h) % p := by
    rw [Nat.mul_mod, hferm, Nat.mul_one, Nat.mod_mod] at hpow_eq
    rw [Nat.mul_pow] at hpow_eq
    exact hpow_eq
  -- Evaluate (p - 1)^h % p: 1 if h even (p % 4 = 1), p - 1 if h odd (p % 4 = 3)
  have hm1_sq : (p - 1) ^ 2 % p = 1 := by
    have : (p - 1) ^ 2 = p * (p - 2) + 1 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      have h1 : (p - 1) * (p - 1) = (p - 1) * p - (p - 1) := by
        simpa [Nat.mul_one] using Nat.mul_sub_left_distrib (p - 1) p 1
      have h2 : (p - 1) * p = p * p - p := by
        simpa [Nat.one_mul] using Nat.sub_mul p 1 p
      have h3 : p * (p - 2) = p * p - 2 * p := by
        simpa [Nat.mul_comm p 2] using Nat.mul_sub_left_distrib p p 2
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
    intro k
    rw [Nat.pow_succ, Nat.mul_mod, hm1_even k, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have h2e := two_euler_mod_eight hp hp_odd
  constructor
  · rintro (hp1 | hp3)
    · have hh_even : h = 2 * (h / 2) := by omega
      rw [hah, Nat.mul_mod, hh_even, hm1_even, ← hh_even, h2e.1 (Or.inl hp1)]
      exact Nat.mod_eq_of_lt (by omega)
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

/-! ### 4. Composite `d = p * q` Splitting Elimination (`p ≡ 1`, `q ≡ 7 mod 8`, `(p/q) = -1`) -/

/-- **Composite `d = p * q` Non-Residue Collapse**:
    for any primes `p % 8 = 1` and `q % 8 = 7` with `p^((q-1)/2) % q ≠ 1` and
    `q^((p-1)/2) % p ≠ 1`, BOTH composite splittings `(a, b) = (q, p)` and `(a, b) = (p, q)`
    have NO solutions to `b^3 * t^2 = a^3 * s^2 + 2`! -/
theorem cubePair_pq_composite_elim {p q : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 1) (hq8 : q % 8 = 7)
    (hleg_pq : p ^ ((q - 1) / 2) % q ≠ 1)
    (hleg_qp : q ^ ((p - 1) / 2) % p ≠ 1) :
    (∀ s t : Nat, p ^ 3 * t ^ 2 ≠ q ^ 3 * s ^ 2 + 2) ∧
    (∀ s t : Nat, q ^ 3 * t ^ 2 ≠ p ^ 3 * s ^ 2 + 2) := by
  constructor
  · intro s t heq
    have h1 := (cubePair_euler_lower_prime heq hq (by omega) (Nat.dvd_refl q)).1 (Or.inr hq8)
    exact hleg_pq h1
  · intro s t heq
    have h1 := (cubePair_euler_lower_prime heq hp (by omega) (Nat.dvd_refl p)).1 (Or.inl hp8)
    exact hleg_qp h1

/-! ### 5. Concrete Verified Instances (`d = 17*7, 17*23, 17*31, 41*7`) -/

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
  intro fuel
  induction fuel with
  | zero =>
    intro d hd hlt _ k hdk hk2
    have hkk : k ≤ k * k := Nat.le_mul_of_pos_right k (by omega)
    omega
  | succ fuel ih =>
    intro d hd hlt hloop k hdk hk2
    unfold isPrimeBool.loop at hloop
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk; omega
    · simp only [hgt, ite_false] at hloop
      by_cases hmod : (n % d == 0) = true
      · simp [hmod] at hloop
      · simp only [hmod] at hloop
        by_cases hkeq : k = d
        · subst hkeq; intro hdn
          exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdn))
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
        have hd0 : 0 < d := by
          cases d with
          | zero => rcases hd with ⟨q, hq⟩; omega
          | succ _ => exact Nat.succ_pos _
        have hdle : d ≤ p := Nat.le_of_dvd (by omega) hd
        rcases hd with ⟨q, hq⟩
        have hq2 : 2 ≤ q := by
          cases q with | zero => omega | succ q' => cases q' with | zero => omega | succ _ => omega
        by_cases hdq : d ≤ q
        · exact hloop d (by omega) (by have := Nat.mul_le_mul_left d hdq; omega) ⟨q, hq⟩
        · exact hloop q hq2 (by have := Nat.mul_le_mul_left q (by omega : q ≤ d); rw [Nat.mul_comm] at hq; omega)
            ⟨d, by rw [Nat.mul_comm]; exact hq⟩

/-- `d = 119 = 17 * 7`: both composite splittings `(7, 17)` and `(17, 7)` are impossible. -/
theorem elim_17_7 :
    (∀ s t : Nat, 17 ^ 3 * t ^ 2 ≠ 7 ^ 3 * s ^ 2 + 2) ∧
    (∀ s t : Nat, 7 ^ 3 * t ^ 2 ≠ 17 ^ 3 * s ^ 2 + 2) :=
  cubePair_pq_composite_elim (isPrime_of_bool (by decide)) (isPrime_of_bool (by decide))
    (by decide) (by decide) (by decide) (by decide)

/-- `d = 391 = 17 * 23`: both composite splittings `(23, 17)` and `(17, 23)` are impossible. -/
theorem elim_17_23 :
    (∀ s t : Nat, 17 ^ 3 * t ^ 2 ≠ 23 ^ 3 * s ^ 2 + 2) ∧
    (∀ s t : Nat, 23 ^ 3 * t ^ 2 ≠ 17 ^ 3 * s ^ 2 + 2) :=
  cubePair_pq_composite_elim (isPrime_of_bool (by decide)) (isPrime_of_bool (by decide))
    (by decide) (by decide) (by decide) (by decide)

/-- `d = 527 = 17 * 31`: both composite splittings `(31, 17)` and `(17, 31)` are impossible. -/
theorem elim_17_31 :
    (∀ s t : Nat, 17 ^ 3 * t ^ 2 ≠ 31 ^ 3 * s ^ 2 + 2) ∧
    (∀ s t : Nat, 31 ^ 3 * t ^ 2 ≠ 17 ^ 3 * s ^ 2 + 2) :=
  cubePair_pq_composite_elim (isPrime_of_bool (by decide)) (isPrime_of_bool (by decide))
    (by decide) (by decide) (by decide) (by decide)

/-- `d = 287 = 41 * 7`: both composite splittings `(7, 41)` and `(41, 7)` are impossible. -/
theorem elim_41_7 :
    (∀ s t : Nat, 41 ^ 3 * t ^ 2 ≠ 7 ^ 3 * s ^ 2 + 2) ∧
    (∀ s t : Nat, 7 ^ 3 * t ^ 2 ≠ 41 ^ 3 * s ^ 2 + 2) :=
  cubePair_pq_composite_elim (isPrime_of_bool (by decide)) (isPrime_of_bool (by decide))
    (by decide) (by decide) (by decide) (by decide)

#print axioms two_euler_mod_eight
#print axioms cubePair_euler_lower_prime
#print axioms cubePair_euler_upper_prime
#print axioms cubePair_pq_composite_elim
#print axioms elim_17_7
#print axioms elim_17_23
#print axioms elim_17_31
#print axioms elim_41_7

end CompositeLegendreObstruction
