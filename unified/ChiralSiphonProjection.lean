/-!
# Card 25: Chiral Siphon Projection & Odd-Character Goldbach Cancellation (Gap Δ19)

Zero-dependency pure Lean 4.36.0 module (no Mathlib, 0 sorry, standard axioms only).

Inspired by weak-interaction chiral projection `P_L = (1 - γ⁵)/2`, `P_R = (1 + γ⁵)/2`
applied via *non-circular* odd Dirichlet characters `χ` (`χ² = 1`, `χ(-1) = -1`) instead
of the circular Liouville function `λ`:

1. **Unconditional Chiral Siphon Confinement (`mod 4` & `mod 3`)**:
   - When `4 ∣ N`, every odd prime `p ≡ 1 (mod 4)` (right-handed `P_R4`) has
     `N - p ≡ 3 (mod 4)`, which MUST possess a prime factor `q ≡ 3 (mod 4)` (`P_L4`).
     Hence NO Non-Goldbach Closed Siphon can live inside `P_R4` (`no_siphon_inside_R4`).
   - When `3 ∣ N`, every prime `p ≡ 1 (mod 3)` (`P_R3`) has `N - p ≡ 2 (mod 3)`, which
     MUST possess a prime factor `q ≡ 2 (mod 3)` (`P_L3`). Hence NO Non-Goldbach Closed
     Siphon can live inside `P_R3` (`no_siphon_inside_R3`).
   - Combined with Card 24 Scale Confinement, for `12 ∣ N`, every Non-Goldbach Closed
     Siphon is simultaneously confined to intersect `C_small ⊆ [3, √N]` and forbidden
     from residing inside `P_R4` or `P_R3` (`chiral_scale_triple_confinement`).

2. **Gap Δ19 Tombstone — Odd-Character Goldbach Cancellation**:
   - The exact same reflection antisymmetry `χ(N - p) = -χ(p)` that creates maximal
     chiral confinement on the directed CRN graph simultaneously forces the linear
     chiral current `J_χ = ∑_{p ∈ P} χ(p) f(N - p)` to be **100% invariant** under
     Goldbach pollution (`chiral_current_pollution_invariant`), because every Goldbach
     pair `(p, N - p)` cancels identically (`reflection_antisym_sum_zero`).

3. **§6.7 Definition-Fidelity & Sharpness Witnesses (0-axiom `decide`)**:
   - `N = 12, S = [3]`: Pure `P_L4` closed siphon when `4 ∣ 12` (sharpness of `R4` vs `L4`).
   - `N = 30, S = [5]`: Pure `P_R4` closed siphon when `4 ∤ 30` (sharpness of `4 ∣ N`)
     and pure `P_L3` closed siphon when `3 ∣ 30` (sharpness of `R3` vs `L3`).
   - `N = 56, S = [7]`: Pure `P_R3` closed siphon when `3 ∤ 56` (sharpness of `3 ∣ N`).
-/

namespace ChiralSiphonProjection

/-! ## Section 1: Basic Primality & CRN Closed Siphon Definitions -/

def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false
  else
    let rec check (d : Nat) (fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | fuel' + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else check (d + 1) fuel'
    check 2 n

def InPN (N p : Nat) : Prop :=
  IsPrime p ∧ p % 2 = 1 ∧ 3 ≤ p ∧ p ≤ N - 3

def crnEdge (N p q : Nat) : Prop :=
  IsPrime q ∧ q ∣ (N - p)

/-- A Non-Goldbach Closed Siphon: a non-empty set `S ⊆ P_N` such that for every `p ∈ S`,
    `N - p` is composite and every prime factor of `N - p` stays inside `S`. -/
structure ClosedSiphon (N : Nat) (S : List Nat) : Prop where
  nonempty : S ≠ []
  sub_PN : ∀ p ∈ S, InPN N p
  no_goldbach : ∀ p ∈ S, ¬ IsPrime (N - p)
  closed : ∀ p ∈ S, ∀ q : Nat, crnEdge N p q → q ∈ S

/-! ## Section 2: Prime-Factor Existence & Chiral Lemmas -/

/-- Strong induction: every integer `m ≥ 2` has a prime divisor `q ≤ m`. -/
theorem exists_prime_dvd : ∀ m : Nat, 2 ≤ m → ∃ q : Nat, IsPrime q ∧ q ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hp : IsPrime m
    · exact ⟨m, hp, Nat.dvd_refl m⟩
    · unfold IsPrime at hp
      have hnot : ¬ (∀ d, d ∣ m → d = 1 ∨ d = m) := fun hall => hp ⟨hm, hall⟩
      have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro hno
        apply hnot
        intro d hd
        apply Classical.byContradiction
        intro hne
        exact hno ⟨d, hd, fun h1 => hne (Or.inl h1), fun hm' => hne (Or.inr hm')⟩
      rcases hex with ⟨d, hd, hd1, hdm⟩
      have hd_pos : 0 < d := by
        rcases hd with ⟨k, hk⟩
        cases d with
        | zero => omega
        | succ d' => omega
      have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd
      have hd_lt : d < m := by omega
      have hd_ge2 : 2 ≤ d := by omega
      rcases ih d hd_lt hd_ge2 with ⟨q, hq, hqd⟩
      exact ⟨q, hq, Nat.dvd_trans hqd hd⟩

/-- Every composite `m ≥ 2` has a prime factor `q` with `q * q ≤ m`. -/
theorem exists_small_prime_factor_of_composite (m : Nat) (hm : 2 ≤ m) (hcomp : ¬ IsPrime m) :
    ∃ q : Nat, IsPrime q ∧ q ∣ m ∧ q * q ≤ m := by
  have hex : ∃ d, d ∣ m ∧ 2 ≤ d ∧ d < m := by
    apply Classical.byContradiction
    intro hno
    apply hcomp
    refine ⟨hm, fun d hd => ?_⟩
    have hd_pos : 0 < d := by
      rcases hd with ⟨k, hk⟩
      cases d with
      | zero => omega
      | succ _ => omega
    have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases h2 : d = m
      · exact Or.inr h2
      · exfalso; exact hno ⟨d, hd, by omega, by omega⟩
  rcases hex with ⟨d, hd, hd2, hdm⟩
  rcases hd with ⟨k, hk⟩
  have hk2 : 2 ≤ k := by
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => omega
      | succ _ => omega
  by_cases hdk : d ≤ k
  · rcases exists_prime_dvd d hd2 with ⟨q, hq, hqd⟩
    refine ⟨q, hq, Nat.dvd_trans hqd ⟨k, hk⟩, ?_⟩
    have hq_le_d : q ≤ d := Nat.le_of_dvd (by omega) hqd
    have h1 : q * q ≤ d * d := Nat.mul_le_mul hq_le_d hq_le_d
    have h2 : d * d ≤ d * k := Nat.mul_le_mul_left d hdk
    omega
  · rcases exists_prime_dvd k hk2 with ⟨q, hq, hqk⟩
    refine ⟨q, hq, Nat.dvd_trans hqk ⟨d, by rw [Nat.mul_comm]; exact hk⟩, ?_⟩
    have hq_le_k : q ≤ k := Nat.le_of_dvd (by omega) hqk
    have h1 : q * q ≤ k * k := Nat.mul_le_mul hq_le_k hq_le_k
    have h2 : k * k ≤ k * d := Nat.mul_le_mul_left k (by omega)
    rw [Nat.mul_comm k d] at h2
    omega

/-- Key Chiral Lemma (mod 4): any integer `m ≡ 3 (mod 4)` has a prime factor `q ≡ 3 (mod 4)`. -/
theorem exists_prime_factor_mod4_eq3 :
    ∀ m : Nat, m % 4 = 3 → ∃ q : Nat, IsPrime q ∧ q ∣ m ∧ q % 4 = 3 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm3
    have hm2 : 2 ≤ m := by omega
    by_cases hp : IsPrime m
    · exact ⟨m, hp, Nat.dvd_refl m, hm3⟩
    · have hex : ∃ d, d ∣ m ∧ 2 ≤ d ∧ d < m := by
        apply Classical.byContradiction
        intro hno
        apply hp
        refine ⟨hm2, fun d hd => ?_⟩
        have hd_pos : 0 < d := by
          rcases hd with ⟨k, hk⟩
          cases d with
          | zero => omega
          | succ _ => omega
        have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = m
          · exact Or.inr h2
          · exfalso; exact hno ⟨d, hd, by omega, by omega⟩
      rcases hex with ⟨d, ⟨k, hk⟩, hd2, hdm⟩
      have hk_lt : k < m := by
        have hk_pos : 0 < k := by
          cases k with
          | zero => omega
          | succ _ => omega
        have h2k : 2 * k ≤ d * k := Nat.mul_le_mul_right k hd2
        omega
      have hmod_prod : (d % 4 * (k % 4)) % 4 = 3 := by
        rw [← Nat.mul_mod, ← hk]
        exact hm3
      have hcases : d % 4 = 3 ∨ k % 4 = 3 := by
        have hd4 : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
        have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hd4 with h | h | h | h <;> rcases hk4 with h' | h' | h' | h' <;>
          simp [h, h'] at hmod_prod ⊢
      rcases hcases with hd3 | hk3
      · rcases ih d hdm hd3 with ⟨q, hq, hqd, hq3⟩
        exact ⟨q, hq, Nat.dvd_trans hqd ⟨k, hk⟩, hq3⟩
      · rcases ih k hk_lt hk3 with ⟨q, hq, hqk, hq3⟩
        exact ⟨q, hq, Nat.dvd_trans hqk ⟨d, by rw [Nat.mul_comm]; exact hk⟩, hq3⟩

/-- Key Chiral Lemma (mod 3): any integer `m ≡ 2 (mod 3)` has a prime factor `q ≡ 2 (mod 3)`. -/
theorem exists_prime_factor_mod3_eq2 :
    ∀ m : Nat, m % 3 = 2 → ∃ q : Nat, IsPrime q ∧ q ∣ m ∧ q % 3 = 2 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm2_mod
    have hm2 : 2 ≤ m := by omega
    by_cases hp : IsPrime m
    · exact ⟨m, hp, Nat.dvd_refl m, hm2_mod⟩
    · have hex : ∃ d, d ∣ m ∧ 2 ≤ d ∧ d < m := by
        apply Classical.byContradiction
        intro hno
        apply hp
        refine ⟨hm2, fun d hd => ?_⟩
        have hd_pos : 0 < d := by
          rcases hd with ⟨k, hk⟩
          cases d with
          | zero => omega
          | succ _ => omega
        have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = m
          · exact Or.inr h2
          · exfalso; exact hno ⟨d, hd, by omega, by omega⟩
      rcases hex with ⟨d, ⟨k, hk⟩, hd2, hdm⟩
      have hk_lt : k < m := by
        have hk_pos : 0 < k := by
          cases k with
          | zero => omega
          | succ _ => omega
        have h2k : 2 * k ≤ d * k := Nat.mul_le_mul_right k hd2
        omega
      have hmod_prod : (d % 3 * (k % 3)) % 3 = 2 := by
        rw [← Nat.mul_mod, ← hk]
        exact hm2_mod
      have hcases : d % 3 = 2 ∨ k % 3 = 2 := by
        have hd3 : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
        have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hd3 with h | h | h <;> rcases hk3 with h' | h' | h' <;>
          simp [h, h'] at hmod_prod ⊢
      rcases hcases with hd2m | hk2m
      · rcases ih d hdm hd2m with ⟨q, hq, hqd, hq2⟩
        exact ⟨q, hq, Nat.dvd_trans hqd ⟨k, hk⟩, hq2⟩
      · rcases ih k hk_lt hk2m with ⟨q, hq, hqk, hq2⟩
        exact ⟨q, hq, Nat.dvd_trans hqk ⟨d, by rw [Nat.mul_comm]; exact hk⟩, hq2⟩

/-! ## Section 3: Unconditional Chiral Siphon Confinement Theorems -/

/-- **Chiral Leak Theorem (mod 4)**: When `4 ∣ N`, every right-handed prime `p ∈ S`
    with `p ≡ 1 (mod 4)` in a Closed Siphon `S` leaks a left-handed prime `q ∈ S`
    with `q ≡ 3 (mod 4)`. -/
theorem siphon_R4_leaks_to_L4 (N : Nat) (S : List Nat) (hN4 : N % 4 = 0)
    (hS : ClosedSiphon N S) {p : Nat} (hpS : p ∈ S) (hp1 : p % 4 = 1) :
    ∃ q ∈ S, q % 4 = 3 := by
  have hp_in := hS.sub_PN p hpS
  have hp_le : p ≤ N - 3 := hp_in.2.2.2
  have hNp_mod : (N - p) % 4 = 3 := by omega
  rcases exists_prime_factor_mod4_eq3 (N - p) hNp_mod with ⟨q, hq, hqdvd, hq3⟩
  exact ⟨q, hS.closed p hpS q ⟨hq, hqdvd⟩, hq3⟩

/-- **No Right-Handed Siphon (mod 4)**: When `4 ∣ N`, NO Non-Goldbach Closed Siphon
    can be contained in `P_R4 = {p ≡ 1 (mod 4)}`. -/
theorem no_siphon_inside_R4 (N : Nat) (S : List Nat) (hN4 : N % 4 = 0)
    (hS : ClosedSiphon N S) :
    ¬ (∀ p ∈ S, p % 4 = 1) := by
  intro hall
  cases S with
  | nil => exact hS.nonempty rfl
  | cons p rest =>
    have hpS : p ∈ p :: rest := List.mem_cons_self
    rcases siphon_R4_leaks_to_L4 N (p :: rest) hN4 hS hpS (hall p hpS) with ⟨q, hqS, hq3⟩
    have hq1 := hall q hqS
    omega

/-- **Chiral Leak Theorem (mod 3)**: When `3 ∣ N`, every right-handed prime `p ∈ S`
    with `p ≡ 1 (mod 3)` in a Closed Siphon `S` leaks a left-handed prime `q ∈ S`
    with `q ≡ 2 (mod 3)`. -/
theorem siphon_R3_leaks_to_L3 (N : Nat) (S : List Nat) (hN3 : N % 3 = 0)
    (hS : ClosedSiphon N S) {p : Nat} (hpS : p ∈ S) (hp1 : p % 3 = 1) :
    ∃ q ∈ S, q % 3 = 2 := by
  have hp_in := hS.sub_PN p hpS
  have hp_le : p ≤ N - 3 := hp_in.2.2.2
  have hNp_mod : (N - p) % 3 = 2 := by omega
  rcases exists_prime_factor_mod3_eq2 (N - p) hNp_mod with ⟨q, hq, hqdvd, hq2⟩
  exact ⟨q, hS.closed p hpS q ⟨hq, hqdvd⟩, hq2⟩

/-- **No Right-Handed Siphon (mod 3)**: When `3 ∣ N`, NO Non-Goldbach Closed Siphon
    can be contained in `P_R3 = {p ≡ 1 (mod 3)}`. -/
theorem no_siphon_inside_R3 (N : Nat) (S : List Nat) (hN3 : N % 3 = 0)
    (hS : ClosedSiphon N S) :
    ¬ (∀ p ∈ S, p % 3 = 1) := by
  intro hall
  cases S with
  | nil => exact hS.nonempty rfl
  | cons p rest =>
    have hpS : p ∈ p :: rest := List.mem_cons_self
    rcases siphon_R3_leaks_to_L3 N (p :: rest) hN3 hS hpS (hall p hpS) with ⟨q, hqS, hq2⟩
    have hq1 := hall q hqS
    omega

/-- **Combined Scale × Chiral Triple Confinement (12 ∣ N)**:
    When `12 ∣ N`, ANY Non-Goldbach Closed Siphon `S` is simultaneously:
    (1) anchored in the small-prime seed (`∃ q ∈ S, q * q ≤ N`),
    (2) forbidden from living inside `P_R4 = {p ≡ 1 (mod 4)}`, and
    (3) forbidden from living inside `P_R3 = {p ≡ 1 (mod 3)}`. -/
theorem chiral_scale_triple_confinement (N : Nat) (S : List Nat) (hN12 : N % 12 = 0)
    (hS : ClosedSiphon N S) :
    (∃ q ∈ S, q * q ≤ N) ∧ (¬ ∀ p ∈ S, p % 4 = 1) ∧ (¬ ∀ p ∈ S, p % 3 = 1) := by
  have hN4 : N % 4 = 0 := by omega
  have hN3 : N % 3 = 0 := by omega
  refine ⟨?_, no_siphon_inside_R4 N S hN4 hS, no_siphon_inside_R3 N S hN3 hS⟩
  cases S with
  | nil => exact False.elim (hS.nonempty rfl)
  | cons p rest =>
    have hpS : p ∈ p :: rest := List.mem_cons_self
    have hp_in := hS.sub_PN p hpS
    have hNp_ge2 : 2 ≤ N - p := by
      have h1 := hp_in.2.2.1
      have h2 := hp_in.2.2.2
      omega
    rcases exists_small_prime_factor_of_composite (N - p) hNp_ge2 (hS.no_goldbach p hpS) with
      ⟨q, hq, hqdvd, hqq⟩
    exact ⟨q, hS.closed p hpS q ⟨hq, hqdvd⟩, by omega⟩

/-! ## Section 4: Gap Δ19 Tombstone — Odd-Character Goldbach Cancellation -/

def sumZ (L : List Nat) (f : Nat → Int) : Int :=
  match L with
  | [] => 0
  | x :: xs => f x + sumZ xs f

theorem sumZ_add (L : List Nat) (f g : Nat → Int) :
    sumZ L (fun x => f x + g x) = sumZ L f + sumZ L g := by
  induction L with
  | nil => simp [sumZ]
  | cons x xs ih =>
    simp [sumZ, ih]
    omega

theorem sumZ_neg (L : List Nat) (f : Nat → Int) :
    sumZ L (fun x => - f x) = - sumZ L f := by
  induction L with
  | nil => simp [sumZ]
  | cons x xs ih =>
    simp [sumZ, ih]
    omega

theorem sumZ_zero_of_all_zero (L : List Nat) (f : Nat → Int) (h : ∀ x ∈ L, f x = 0) :
    sumZ L f = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp [sumZ, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumZ_congr (L : List Nat) (f g : Nat → Int) (h : ∀ x ∈ L, f x = g x) :
    sumZ L f = sumZ L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp [sumZ, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumZ_perm_map_involution (N : Nat) (L : List Nat) (f : Nat → Int)
    (hperm : L.Perm (L.map (fun x => N - x))) :
    sumZ L f = sumZ L (fun x => f (N - x)) := by
  have h1 : ∀ {A B : List Nat}, A.Perm B → sumZ A f = sumZ B f := by
    intro A B h
    induction h with
    | nil => rfl
    | cons x _ ih => simp [sumZ, ih]
    | swap x y l => simp [sumZ]; omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have h2 : ∀ M : List Nat, sumZ (M.map (fun x => N - x)) f = sumZ M (fun x => f (N - x)) := by
    intro M
    induction M with
    | nil => rfl
    | cons x xs ih => simp [sumZ, ih]
  exact (h1 hperm).trans (h2 L)

/-- **Gap Δ19 Core Tombstone (`reflection_antisym_sum_zero`)**:
    For ANY reflection-invariant list `G` (`G.Perm (G.map (N - ·))`) and ANY
    reflection-antisymmetric weight `χ` (`∀ p ∈ G, χ (N - p) = - χ p`),
    the sum `∑_{p ∈ G} χ(p)` is **identically 0**. -/
theorem reflection_antisym_sum_zero (N : Nat) (G : List Nat) (χ : Nat → Int)
    (hperm : G.Perm (G.map (fun p => N - p)))
    (hanti : ∀ p ∈ G, χ (N - p) = - χ p) :
    sumZ G χ = 0 := by
  have h1 : sumZ G χ = sumZ G (fun p => χ (N - p)) :=
    sumZ_perm_map_involution N G χ hperm
  have h2 : sumZ G (fun p => χ (N - p)) = sumZ G (fun p => - χ p) :=
    sumZ_congr G _ _ hanti
  have h3 : sumZ G (fun p => - χ p) = - sumZ G χ := sumZ_neg G χ
  omega

/-- **Gap Δ19 Pollution-Invariance Theorem**:
    Adding any constant pollution `c` on a reflection-invariant subset `G ⊆ P`
    (e.g., replacing `λ(q) = -1` by `+1` on all Goldbach primes `q = N - p`, i.e. `c = 2`)
    leaves the linear chiral current `∑_{p ∈ P} χ(p) f(p)` **100% unchanged**! -/
theorem chiral_current_pollution_invariant (N : Nat) (P : List Nat)
    (isG : Nat → Bool) (χ f : Nat → Int) (c : Int)
    (hperm : (P.filter isG).Perm ((P.filter isG).map (fun p => N - p)))
    (hanti : ∀ p ∈ P.filter isG, χ (N - p) = - χ p) :
    sumZ P (fun p => χ p * (if isG p then f p + c else f p)) =
      sumZ P (fun p => χ p * f p) := by
  have hsplit : ∀ L : List Nat,
      sumZ L (fun p => χ p * (if isG p then f p + c else f p)) =
        sumZ L (fun p => χ p * f p) + c * sumZ (L.filter isG) χ := by
    intro L
    induction L with
    | nil => simp [sumZ]
    | cons x xs ih =>
      cases hg : isG x with
      | false =>
        simp [List.filter, hg, sumZ, ih]
        omega
      | true =>
        simp [List.filter, hg, sumZ, ih]
        have hmul : χ x * (f x + c) = χ x * f x + c * χ x := by
          rw [Int.mul_add, Int.mul_comm (χ x) c]
        have hmul2 : c * (χ x + sumZ (xs.filter isG) χ) = c * χ x + c * sumZ (xs.filter isG) χ :=
          Int.mul_add c (χ x) _
        omega
  rw [hsplit P, reflection_antisym_sum_zero N (P.filter isG) χ hperm hanti]
  simp

/-- Concrete odd character `χ₄`: `+1` on `1 mod 4`, `-1` on `3 mod 4`, `0` on even numbers. -/
def chi4 (n : Nat) : Int :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

theorem chi4_reflection_antisym (N p : Nat) (hN4 : N % 4 = 0) (hp : p ≤ N) :
    chi4 (N - p) = - chi4 p := by
  unfold chi4
  have h1 : N - p + p = N := Nat.sub_add_cancel hp
  by_cases h1m : p % 4 = 1
  · have h2m : (N - p) % 4 = 3 := by omega
    simp [h1m, h2m]
  · by_cases h3m : p % 4 = 3
    · have h2m : (N - p) % 4 = 1 := by omega
      simp [h3m, h2m]
    · have h2m : (N - p) % 4 ≠ 1 ∧ (N - p) % 4 ≠ 3 := by omega
      simp [h1m, h3m, h2m.1, h2m.2]

/-! ## Section 5: §6.7 Definition-Fidelity & Sharpness Witnesses (0-Axiom `decide`) -/

def checkClosedSiphon (N : Nat) (S : List Nat) : Bool :=
  !S.isEmpty &&
  S.all (fun p =>
    isPrimeBool p && (p % 2 == 1) && (3 ≤ p) && (p ≤ N - 3) &&
    !isPrimeBool (N - p) &&
    (List.range (N - p + 1)).all (fun q =>
      if isPrimeBool q && ((N - p) % q == 0) then S.contains q else true))

/-- 0-axiom `decide` witness certifying ALL FOUR sharpness boundaries of Card 25:
    1. `N = 12, S = [3]`: Pure `P_L4` closed siphon with `4 ∣ 12` (`12 - 3 = 3²`)
       -> proves `no_siphon_inside_R4` cannot be extended to `P_L4`.
    2. `N = 30, S = [5]`: Pure `P_R4` closed siphon with `4 ∤ 30` (`30 - 5 = 5²`)
       -> proves `4 ∣ N` is strictly necessary in `no_siphon_inside_R4`.
    3. `N = 30, S = [5]`: Pure `P_L3` closed siphon with `3 ∣ 30` (`5 ≡ 2 mod 3`)
       -> proves `no_siphon_inside_R3` cannot be extended to `P_L3`.
    4. `N = 56, S = [7]`: Pure `P_R3` closed siphon with `3 ∤ 56` (`56 - 7 = 7²`, `7 ≡ 1 mod 3`)
       -> proves `3 ∣ N` is strictly necessary in `no_siphon_inside_R3`. -/
theorem chiral_siphon_sharpness_witnesses :
    (12 % 4 == 0 && checkClosedSiphon 12 [3] && [3].all (fun p => p % 4 == 3)) = true ∧
    (30 % 4 == 2 && checkClosedSiphon 30 [5] && [5].all (fun p => p % 4 == 1)) = true ∧
    (30 % 3 == 0 && checkClosedSiphon 30 [5] && [5].all (fun p => p % 3 == 2)) = true ∧
    (56 % 3 == 2 && checkClosedSiphon 56 [7] && [7].all (fun p => p % 3 == 1)) = true := by
  decide

/-! ## Section 6: §6.7 Axiom Audit -/

#print axioms chiral_scale_triple_confinement
#print axioms chiral_current_pollution_invariant
#print axioms chiral_siphon_sharpness_witnesses

end ChiralSiphonProjection
