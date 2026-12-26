/-!
# Three Form-I mother theorems and seven chained sufficient conditions

1. **Form I — Mother Theorem A (`universal_siphon_exclusion_mother`)**:
   The topological rank-descent argument on finite closed sets yields the scale (Card 24),
   chiral (Card 25) and knockout (Card 30) confinement corollaries.
2. **Form I — Mother Theorem B (`bipartite_second_moment_cherry_mother`)**:
   The exact bipartite degree-square / off-diagonal cherry identity `∑ deg_B² = R + Cherry`
   simultaneously derives BOTH dual extremes:
   - **Card 34 Reiman `K_{2,t+1}`-Free Upper Bound** (`cor_reiman_k2t_upper_bound`), and
   - **Card 32 Chiral Polarized Cherry Amplification** (`cor_chiral_polarized_cherry_bound`).
3. **Form I — Mother Theorem C (`f2_syndrome_avoidance_hyperplane_mother`, Card 39)**:
   Dimension-independent `𝔽₂ʳ` CSS syndrome separating-hyperplane theorem (`¬ InF2Span G t ↔
   ∃ h < 2^r, ⟨h, t⟩₂ = 1 ∧ ∀ g ∈ G, ⟨h, g⟩₂ = 0`), directly deriving BOTH:
   - **Card 25 Chiral Mod-4 Confinement** (`cor_chiral_mod4_from_f2_mother`, `r = 1`), and
   - **Card 38 Mod-24 Four-Subgroup Confinement** (`cor_mod24_four_subgroup_from_f2_mother`, `r = 3`).
4. **Form II — Seven Chained Sufficient Conditions (`nonergodic_grand_covering_master`)**:
   Tests global flux, tiny-band linear flux, a Collatz–Wielandt graph potential, Legendre
   power mismatch, raw composite overflow, **Reiman factor–cofactor bipartite overflow
   (`Regime6_ReimanFactorCofactorOverflow`, Card 29 + Card 34)**, or **Euler–Betti / 2-Core
   linear cavity overflow (`Regime7_EulerBettiLinearCavity`, Card 37 × Card 40)** on one shared
   context (supporting BOTH manual `RootedForestOrientation` and zero-witness computable
   `twoCoreIter k E_forest = []` evaporation certificates).
   - `seven_conditions_at_14` realizes all seven jointly at `N = 14`;
   - `regime6_beats_regime5_at_140` proves `¬ Regime5 ∧ Regime6` at `N = 140`;
   - `regime7_beats_regime5_and_regime6_at_110` proves `¬ Regime5 ∧ ¬ Regime6 ∧ Regime7` at
     `N = 110` using ONLY the zero-witness `twoCoreIter 2 E = []` certificate.
   Universal coverage of all even targets remains open.
-/

namespace NonErgodicCoveringGrandMaster

/-! ## Section 1: Self-Contained Core Arithmetic & List Primitives -/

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

def sumN (L : List Nat) (f : Nat → Nat) : Nat :=
  match L with
  | [] => 0
  | x :: xs => f x + sumN xs f

theorem sumN_le_sumN (L : List Nat) (f g : Nat → Nat) (h : ∀ x ∈ L, f x ≤ g x) :
    sumN L f ≤ sumN L g := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp [sumN]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sumN_const (L : List Nat) (c : Nat) :
    sumN L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [sumN]
  | cons x xs ih =>
    simp [sumN, ih, Nat.succ_mul]
    omega

theorem sumN_pos_of_mem {L : List Nat} {f : Nat → Nat} {x : Nat}
    (hx : x ∈ L) (hpos : 1 ≤ f x) : 1 ≤ sumN L f := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    simp [sumN]
    cases hx with
    | head => omega
    | tail _ hmem =>
      have h1 := ih hmem
      omega

theorem sumN_swap (A B : List Nat) (f : Nat → Nat → Nat) :
    sumN A (fun a => sumN B (fun b => f a b)) =
      sumN B (fun b => sumN A (fun a => f a b)) := by
  have hadd : ∀ (L : List Nat) (g h : Nat → Nat),
      sumN L (fun x => g x + h x) = sumN L g + sumN L h := by
    intro L g h
    induction L with
    | nil => rfl
    | cons x xs ih =>
      change (g x + h x) + sumN xs (fun y => g y + h y) = (g x + sumN xs g) + (h x + sumN xs h)
      rw [ih]; omega
  induction A with
  | nil =>
    change 0 = sumN B (fun _ => 0)
    induction B with
    | nil => rfl
    | cons b bs ihb =>
      change 0 = 0 + sumN bs (fun _ => 0)
      rw [← ihb]
  | cons a as iha =>
    change sumN B (fun b => f a b) + sumN as (fun x => sumN B (fun b => f x b)) =
      sumN B (fun b => f a b + sumN as (fun x => f x b))
    rw [iha, hadd]

theorem exists_min_on_list (L : List Nat) (v : Nat → Nat) (hne : L ≠ []) :
    ∃ x ∈ L, ∀ y ∈ L, v x ≤ v y := by
  induction L with
  | nil => exact False.elim (hne rfl)
  | cons a as ih =>
    cases as with
    | nil =>
      refine ⟨a, List.mem_cons_self, ?_⟩
      intro y hy
      simp at hy
      rw [hy]
      exact Nat.le_refl _
    | cons b bs =>
      rcases ih (by simp) with ⟨m, hm_mem, hm_min⟩
      by_cases hcmp : v a ≤ v m
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro y hy
        cases hy with
        | head => exact Nat.le_refl _
        | tail _ hy' => exact Nat.le_trans hcmp (hm_min y hy')
      · refine ⟨m, List.mem_cons_of_mem a hm_mem, ?_⟩
        intro y hy
        cases hy with
        | head => omega
        | tail _ hy' => exact hm_min y hy'

theorem sumN_ge_mul_min (L : List Nat) (v : Nat → Nat) (m : Nat)
    (hmin : ∀ q ∈ L, m ≤ v q) :
    L.length * m ≤ sumN L v := by
  induction L with
  | nil => simp [sumN]
  | cons x xs ih =>
    have hx : m ≤ v x := hmin x List.mem_cons_self
    have hxs : xs.length * m ≤ sumN xs v :=
      ih (fun q hq => hmin q (List.mem_cons_of_mem x hq))
    change (xs.length + 1) * m ≤ v x + sumN xs v
    rw [Nat.succ_mul]
    omega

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
        | succ _ => omega
      have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd
      have hd_lt : d < m := by omega
      have hd_ge2 : 2 ≤ d := by omega
      rcases ih d hd_lt hd_ge2 with ⟨q, hq, hqd⟩
      exact ⟨q, hq, Nat.dvd_trans hqd hd⟩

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
        rw [← Nat.mul_mod, ← hk]; exact hm3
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

theorem pow_mod_congr (q a b : Nat) (h : a % q = b % q) :
    ∀ e : Nat, a ^ e % q = b ^ e % q := by
  intro e
  induction e with
  | zero => rfl
  | succ e' ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, h, ← Nat.mul_mod]

theorem legendre_isotope_match (N p q : Nat) (hp_le : p ≤ N) (hdvd : q ∣ (N - p)) :
    p ^ ((q - 1) / 2) % q = N ^ ((q - 1) / 2) % q := by
  apply pow_mod_congr
  rcases hdvd with ⟨k, hk⟩
  have hsum : N = p + q * k := by omega
  rw [hsum, Nat.add_mul_mod_self_left]

theorem exists_mem_not_mem_of_lt_length :
    ∀ (A C : List Nat), A.Nodup → C.length < A.length → ∃ a ∈ A, a ∉ C := by
  intro A
  induction A with
  | nil => intro C _ hlt; simp at hlt
  | cons x xs ih =>
    intro C hnod hlt
    by_cases hxC : x ∈ C
    · have hnod_xs : xs.Nodup := (List.nodup_cons.mp hnod).2
      have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hnod).1
      let C' := C.erase x
      have hlen_C' : C'.length + 1 = C.length := by
        dsimp only [C']
        have h := List.length_erase_of_mem hxC
        have hpos : 0 < C.length := by
          cases C with
          | nil => cases hxC
          | cons _ _ => simp
        omega
      have hlt' : C'.length < xs.length := by simp at hlt; omega
      rcases ih C' hnod_xs hlt' with ⟨a, ha_xs, ha_not_C'⟩
      refine ⟨a, List.mem_cons_of_mem x ha_xs, ?_⟩
      intro haC
      have hne : a ≠ x := fun h => hx_not_xs (h ▸ ha_xs)
      exact ha_not_C' ((List.mem_erase_of_ne hne).mpr haC)
    · exact ⟨x, List.mem_cons_self, hxC⟩

/-! ## Section 2: Morphology I — Universal Siphon Exclusion Mother Theorem (One Rules All) -/

/-- **Universal Siphon Exclusion Mother Theorem (`universal_siphon_exclusion_mother`)**:
    For ANY non-empty set `S`, transition relation `Step : Nat → Nat → Prop` closed on `S`,
    and hub predicate `Hub : Nat → Prop`:
    if EVERY `p ∈ S` outside `Hub` has a `Step`-successor `q ∈ S` that EITHER enters `Hub`
    OR strictly decreases a `Nat`-valued topological rank `rank`, then
    **`S` MUST intersect `Hub`** (`∃ q ∈ S, Hub q`)! -/
theorem universal_siphon_exclusion_mother (S : List Nat)
    (Step : Nat → Nat → Prop) (Hub : Nat → Prop) (rank : Nat → Nat)
    (hne : S ≠ [])
    (hclosed : ∀ p ∈ S, ∀ q, Step p q → q ∈ S)
    (hprogress : ∀ p ∈ S, ¬ Hub p → ∃ q, Step p q ∧ (Hub q ∨ rank q < rank p)) :
    ∃ q ∈ S, Hub q := by
  apply Classical.byContradiction
  intro hno
  have hnoHub : ∀ p ∈ S, ¬ Hub p := fun p hp hh => hno ⟨p, hp, hh⟩
  rcases exists_min_on_list S rank hne with ⟨pmin, hpmin_mem, hpmin_le⟩
  rcases hprogress pmin hpmin_mem (hnoHub pmin hpmin_mem) with ⟨q, hstep, hhub | hlt⟩
  · exact hnoHub q (hclosed pmin hpmin_mem q hstep) hhub
  · have hle := hpmin_le q (hclosed pmin hpmin_mem q hstep)
    omega

/-- **Corollary 1 (Card 24 Scale Confinement)**: Every Non-Goldbach Closed Siphon hits `q * q ≤ N`. -/
theorem cor_scale_confinement (N : Nat) (S : List Nat) (hne : S ≠ [])
    (hsub : ∀ p ∈ S, InPN N p) (hNoGB : ∀ p ∈ S, ¬ IsPrime (N - p))
    (hclosed : ∀ p ∈ S, ∀ q, IsPrime q ∧ q ∣ (N - p) → q ∈ S) :
    ∃ q ∈ S, q * q ≤ N := by
  apply universal_siphon_exclusion_mother S (fun p q => IsPrime q ∧ q ∣ (N - p))
    (fun q => q * q ≤ N) (fun _ => 0) hne hclosed
  intro p hpS _
  have hp_in := hsub p hpS
  have hNp2 : 2 ≤ N - p := by have h1 := hp_in.2.2.1; have h2 := hp_in.2.2.2; omega
  rcases exists_small_prime_factor_of_composite (N - p) hNp2 (hNoGB p hpS) with
    ⟨q, hq, hqdvd, hqq⟩
  exact ⟨q, ⟨hq, hqdvd⟩, Or.inl (by omega)⟩

/-- **Corollary 2 (Card 25 Chiral Confinement)**: When `4 ∣ N`, no Closed Siphon lives inside `P_R4`. -/
theorem cor_chiral_R4_confinement (N : Nat) (S : List Nat) (hN4 : N % 4 = 0) (hne : S ≠ [])
    (hsub : ∀ p ∈ S, InPN N p)
    (hclosed : ∀ p ∈ S, ∀ q, IsPrime q ∧ q ∣ (N - p) → q ∈ S) :
    ∃ q ∈ S, q % 4 ≠ 1 := by
  apply universal_siphon_exclusion_mother S (fun p q => IsPrime q ∧ q ∣ (N - p))
    (fun q => q % 4 ≠ 1) (fun _ => 0) hne hclosed
  intro p hpS hnot
  have hp1 : p % 4 = 1 := by omega
  have hp_le := (hsub p hpS).2.2.2
  have hNp3 : (N - p) % 4 = 3 := by omega
  rcases exists_prime_factor_mod4_eq3 (N - p) hNp3 with ⟨q, hq, hqdvd, hq3⟩
  exact ⟨q, ⟨hq, hqdvd⟩, Or.inl (by omega)⟩

/-- **Corollary 3 (Card 30 Genetic Knockout)**: Any acyclic-complement knockout hub `K` is hit by `S`. -/
theorem cor_genetic_knockout (S K : List Nat) (Step : Nat → Nat → Prop) (rank : Nat → Nat)
    (hne : S ≠ [])
    (hclosed : ∀ p ∈ S, ∀ q, Step p q → q ∈ S)
    (hstep_ex : ∀ p ∈ S, ∃ q, Step p q)
    (hAcyclic : ∀ p ∈ S, p ∉ K → ∀ q, Step p q → q ∉ K → rank q < rank p) :
    ∃ q ∈ S, q ∈ K := by
  apply universal_siphon_exclusion_mother S Step (fun q => q ∈ K) rank hne hclosed
  intro p hpS hpNotK
  rcases hstep_ex p hpS with ⟨q, hstep⟩
  by_cases hqK : q ∈ K
  · exact ⟨q, hstep, Or.inl hqK⟩
  · exact ⟨q, hstep, Or.inr (hAcyclic p hpS hpNotK q hstep hqK)⟩

/-! ## Section 2B: Morphology I (Second Mother) — Bipartite Second-Moment Duality (Cards 32 & 34) -/

def adj01 (adj : Nat → Nat → Bool) (b c : Nat) : Nat :=
  if adj b c then 1 else 0

def degB (adj : Nat → Nat → Bool) (C : List Nat) (b : Nat) : Nat :=
  sumN C (fun c => adj01 adj b c)

def codegC (adj : Nat → Nat → Bool) (B : List Nat) (c1 c2 : Nat) : Nat :=
  sumN B (fun b => adj01 adj b c1 * adj01 adj b c2)

def totalEdges (adj : Nat → Nat → Bool) (B C : List Nat) : Nat :=
  sumN B (fun b => degB adj C b)

def offDiagCherry (adj : Nat → Nat → Bool) (B C : List Nat) : Nat :=
  sumN C (fun c1 => sumN C (fun c2 => if c1 == c2 then 0 else codegC adj B c1 c2))

private theorem beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hbeq : (a == b) with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true hbeq))

private theorem beq_true_of_eq {a b : Nat} (h : a = b) : (a == b) = true := by
  subst h; exact Nat.beq_refl a

theorem cauchy_schwarz_sumN (L : List Nat) (f : Nat → Nat) :
    sumN L f * sumN L f ≤ L.length * sumN L (fun x => f x * f x) := by
  have hpair : ∀ x y : Nat, 2 * (y * x) ≤ x * x + y * y := by
    intro x y
    cases Nat.le_total x y with
    | inl hxy =>
      have hd : y = x + (y - x) := by omega
      have hexp : x * x + y * y = 2 * (y * x) + (y - x) * (y - x) := by
        calc x * x + y * y
            = x * x + (x + (y - x)) * (x + (y - x)) := by rw [← hd]
          _ = x * x + (x * x + x * (y - x) + ((y - x) * x + (y - x) * (y - x))) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          _ = 2 * (y * x) + (y - x) * (y - x) := by
              have h1 : x * (y - x) + x * x = y * x := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hxy, Nat.mul_comm]
              have h2 : (y - x) * x + x * x = y * x := by
                rw [Nat.mul_comm (y - x) x, h1]
              omega
      omega
    | inr hyx =>
      have hd : x = y + (x - y) := by omega
      have hexp : x * x + y * y = 2 * (y * x) + (x - y) * (x - y) := by
        calc x * x + y * y
            = (y + (x - y)) * (y + (x - y)) + y * y := by rw [← hd]
          _ = y * y + y * (x - y) + ((x - y) * y + (x - y) * (x - y)) + y * y := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          _ = 2 * (y * x) + (x - y) * (x - y) := by
              have h1 : y * (x - y) + y * y = y * x := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hyx]
              have h2 : (x - y) * y + y * y = y * x := by
                rw [Nat.mul_comm (x - y) y, h1]
              omega
      omega
  have hcross : ∀ (M : List Nat) (a : Nat),
      2 * (a * sumN M f) ≤ M.length * (a * a) + sumN M (fun x => f x * f x) := by
    intro M a
    induction M with
    | nil => simp [sumN]
    | cons y ys ih =>
      change 2 * (a * (f y + sumN ys f)) ≤
        (ys.length + 1) * (a * a) + (f y * f y + sumN ys (fun x => f x * f x))
      have hp := hpair a (f y)
      rw [Nat.mul_comm (f y) a] at hp
      have hm1 : 2 * (a * (f y + sumN ys f)) = 2 * (a * f y) + 2 * (a * sumN ys f) := by
        rw [Nat.mul_add, Nat.mul_add]
      have hm2 : (ys.length + 1) * (a * a) = ys.length * (a * a) + a * a := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  induction L with
  | nil => simp [sumN]
  | cons x xs ih =>
    let S := sumN xs f
    let Q := sumN xs (fun y => f y * f y)
    let a := f x
    change (a + S) * (a + S) ≤ (xs.length + 1) * (a * a + Q)
    have hc : 2 * (a * S) ≤ xs.length * (a * a) + Q := hcross xs a
    have hexp1 : (a + S) * (a + S) = a * a + 2 * (a * S) + S * S := by
      calc (a + S) * (a + S)
          = a * a + a * S + (S * a + S * S) := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        _ = a * a + 2 * (a * S) + S * S := by rw [Nat.mul_comm S a]; omega
    have hexp2 : (xs.length + 1) * (a * a + Q) =
        xs.length * (a * a) + a * a + xs.length * Q + Q := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]; omega
    have hih : S * S ≤ xs.length * Q := ih
    omega

private theorem sumN_split_diag (C : List Nat) (f : Nat → Nat → Nat) (hnod : C.Nodup) :
    sumN C (fun c1 => sumN C (fun c2 => f c1 c2)) =
      sumN C (fun c => f c c) +
        sumN C (fun c1 => sumN C (fun c2 => if c1 == c2 then 0 else f c1 c2)) := by
  have hrow : ∀ (c1 : Nat) (L : List Nat), L.Nodup → c1 ∈ L →
      sumN L (fun c2 => f c1 c2) =
        f c1 c1 + sumN L (fun c2 => if c1 == c2 then 0 else f c1 c2) := by
    intro c1 L hL hmem
    induction L with
    | nil => cases hmem
    | cons x xs ih =>
      have hx_not : x ∉ xs := (List.nodup_cons.mp hL).1
      have hxs_nod : xs.Nodup := (List.nodup_cons.mp hL).2
      change f c1 x + sumN xs (fun c2 => f c1 c2) =
        f c1 c1 + ((if c1 == x then 0 else f c1 x) +
          sumN xs (fun c2 => if c1 == c2 then 0 else f c1 c2))
      cases Nat.decEq c1 x with
      | isTrue hcx =>
        subst hcx
        have hnone : sumN xs (fun c2 => if c1 == c2 then 0 else f c1 c2) =
            sumN xs (fun c2 => f c1 c2) := by
          clear ih hL hmem hxs_nod
          induction xs with
          | nil => rfl
          | cons y ys ihy =>
            have hne : c1 ≠ y := fun h => hx_not (h ▸ List.mem_cons_self)
            have hnot_ys : c1 ∉ ys := fun h => hx_not (List.mem_cons_of_mem y h)
            change (if c1 == y then 0 else f c1 y) +
                sumN ys (fun c2 => if c1 == c2 then 0 else f c1 c2) =
              f c1 y + sumN ys (fun c2 => f c1 c2)
            rw [beq_false_of_ne hne]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [ihy hnot_ys]
        simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add, hnone]
      | isFalse hcx =>
        have hmem_xs : c1 ∈ xs := by
          cases hmem with
          | head => exact False.elim (hcx rfl)
          | tail _ h => exact h
        rw [beq_false_of_ne hcx]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hrec := ih hxs_nod hmem_xs
        omega
  have hsum : ∀ (L : List Nat), (∀ c1 ∈ L, c1 ∈ C) →
      sumN L (fun c1 => sumN C (fun c2 => f c1 c2)) =
        sumN L (fun c1 => f c1 c1) +
          sumN L (fun c1 => sumN C (fun c2 => if c1 == c2 then 0 else f c1 c2)) := by
    intro L hsub
    induction L with
    | nil => simp [sumN]
    | cons x xs ih =>
      change sumN C (fun c2 => f x c2) + sumN xs (fun c1 => sumN C (fun c2 => f c1 c2)) =
        (f x x + sumN xs (fun c1 => f c1 c1)) +
          (sumN C (fun c2 => if x == c2 then 0 else f x c2) +
            sumN xs (fun c1 => sumN C (fun c2 => if c1 == c2 then 0 else f c1 c2)))
      rw [hrow x C hnod (hsub x List.mem_cons_self),
          ih (fun c1 hc => hsub c1 (List.mem_cons_of_mem x hc))]
      omega
  exact hsum C (fun _ h => h)

/-- **Bipartite Second-Moment Cherry Mother Theorem (`bipartite_second_moment_cherry_mother`)**:
    For ANY bipartite graph `(adj, B, C)` with `C.Nodup`:
      `∑_{b ∈ B} deg_B(b)² = totalEdges(B, C) + offDiagCherry(B, C)`.
    This single identity generates BOTH Card 34 (upper-bound direction) and Card 32 (chiral
    lower-bound direction). -/
theorem bipartite_second_moment_cherry_mother (adj : Nat → Nat → Bool) (B C : List Nat)
    (hnodC : C.Nodup) :
    sumN B (fun b => degB adj C b * degB adj C b) =
      totalEdges adj B C + offDiagCherry adj B C := by
  have hdeg_sq : ∀ b : Nat,
      degB adj C b * degB adj C b =
        sumN C (fun c1 => sumN C (fun c2 => adj01 adj b c1 * adj01 adj b c2)) := by
    intro b
    have hmul : ∀ (M : List Nat) (k : Nat),
        k * sumN M (fun c => adj01 adj b c) = sumN M (fun c => k * adj01 adj b c) := by
      intro M k
      induction M with
      | nil => simp [sumN]
      | cons x xs ih =>
        change k * (adj01 adj b x + sumN xs (fun c => adj01 adj b c)) =
          k * adj01 adj b x + sumN xs (fun c => k * adj01 adj b c)
        rw [Nat.mul_add, ih]
    unfold degB
    have hrec : ∀ (L : List Nat),
        sumN L (fun c1 => adj01 adj b c1) * sumN C (fun c => adj01 adj b c) =
          sumN L (fun c1 => adj01 adj b c1 * sumN C (fun c => adj01 adj b c)) := by
      intro L
      induction L with
      | nil => simp [sumN]
      | cons x xs ih =>
        change (adj01 adj b x + sumN xs (fun c1 => adj01 adj b c1)) * sumN C (fun c => adj01 adj b c) =
          adj01 adj b x * sumN C (fun c => adj01 adj b c) +
            sumN xs (fun c1 => adj01 adj b c1 * sumN C (fun c => adj01 adj b c))
        rw [Nat.add_mul, ih]
    rw [hrec C]
    have hcongr : ∀ (L : List Nat),
        sumN L (fun c1 => adj01 adj b c1 * sumN C (fun c => adj01 adj b c)) =
          sumN L (fun c1 => sumN C (fun c2 => adj01 adj b c1 * adj01 adj b c2)) := by
      intro L
      induction L with
      | nil => rfl
      | cons x xs ih =>
        change adj01 adj b x * sumN C (fun c => adj01 adj b c) + _ = _ + _
        rw [hmul C (adj01 adj b x), ih]
    exact hcongr C
  have h1 : sumN B (fun b => degB adj C b * degB adj C b) =
      sumN B (fun b => sumN C (fun c1 => sumN C (fun c2 => adj01 adj b c1 * adj01 adj b c2))) := by
    clear hnodC
    induction B with
    | nil => rfl
    | cons b bs ih =>
      change degB adj C b * degB adj C b + _ = _ + _
      rw [hdeg_sq b, ih]
  rw [h1, sumN_swap B C]
  have h2 : ∀ c1 : Nat,
      sumN B (fun b => sumN C (fun c2 => adj01 adj b c1 * adj01 adj b c2)) =
        sumN C (fun c2 => codegC adj B c1 c2) := by
    intro c1; rw [sumN_swap B C]; rfl
  have hmap : ∀ L : List Nat,
      sumN L (fun c1 => sumN B (fun b => sumN C (fun c2 => adj01 adj b c1 * adj01 adj b c2))) =
        sumN L (fun c1 => sumN C (fun c2 => codegC adj B c1 c2)) := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih =>
      change sumN B (fun b => sumN C (fun c2 => adj01 adj b x * adj01 adj b c2)) + _ = _ + _
      rw [h2 x, ih]
  rw [hmap C, sumN_split_diag C (codegC adj B) hnodC]
  have hdiag : sumN C (fun c => codegC adj B c c) = totalEdges adj B C := by
    unfold codegC totalEdges degB
    rw [sumN_swap C B]
    have h01 : ∀ b c, adj01 adj b c * adj01 adj b c = adj01 adj b c := by
      intro b c; unfold adj01; cases adj b c <;> rfl
    clear hnodC h1 h2 hmap hdeg_sq
    have hinner : ∀ b, sumN C (fun c => adj01 adj b c * adj01 adj b c) =
        sumN C (fun c => adj01 adj b c) := by
      intro b
      induction C with
      | nil => rfl
      | cons x xs ihc =>
        change adj01 adj b x * adj01 adj b x + _ = adj01 adj b x + _
        rw [h01 b x, ihc]
    induction B with
    | nil => rfl
    | cons b bs ih =>
      change sumN C (fun c => adj01 adj b c * adj01 adj b c) + _ = _ + _
      rw [hinner b, ih]
  rw [hdiag]; rfl

/-- **Corollary 4 (Card 34 Reiman `K_{2,t+1}`-Free Upper Bound)**:
    Direct upper-bound specialization of `bipartite_second_moment_cherry_mother`. -/
theorem cor_reiman_k2t_upper_bound (adj : Nat → Nat → Bool) (B C : List Nat) (t : Nat)
    (hnodC : C.Nodup)
    (hk2t : ∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 → codegC adj B c1 c2 ≤ t) :
    let R := totalEdges adj B C
    R * R ≤ B.length * (R + t * (C.length * (C.length - 1))) := by
  dsimp only
  have hcs := cauchy_schwarz_sumN B (fun b => degB adj C b)
  rw [bipartite_second_moment_cherry_mother adj B C hnodC] at hcs
  have hoff_const : sumN C (fun c1 => sumN C (fun c2 => if c1 == c2 then 0 else t)) =
      t * (C.length * (C.length - 1)) := by
    have hsplit := sumN_split_diag C (fun _ _ => t) hnodC
    have htot : sumN C (fun _ => sumN C (fun _ => t)) = C.length * (C.length * t) := by
      have hsub : ∀ M : List Nat, sumN M (fun _ => sumN C (fun _ => t)) =
          sumN M (fun _ => C.length * t) := by
        intro M
        induction M with
        | nil => rfl
        | cons _ zs _ =>
          change sumN C (fun _ => t) + sumN zs (fun _ => sumN C (fun _ => t)) =
            C.length * t + sumN zs (fun _ => C.length * t)
          rw [sumN_const C t]
      rw [hsub C, sumN_const]
    have hdiag : sumN C (fun _ => t) = C.length * t := sumN_const C t
    rw [htot, hdiag] at hsplit
    cases hlen : C.length with
    | zero => rw [hlen] at hsplit; simp at hsplit ⊢; exact hsplit.symm
    | succ k =>
      rw [hlen] at hsplit
      have h1 : k + 1 - 1 = k := by omega
      rw [h1]
      have hkt : (k + 1) * t = k * t + t := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : (k + 1) * ((k + 1) * t) = (k + 1) * t + t * ((k + 1) * k) := by
        calc (k + 1) * ((k + 1) * t)
            = (k + 1) * (k * t + t) := by rw [hkt]
          _ = (k + 1) * (k * t) + (k + 1) * t := by rw [Nat.mul_add]
          _ = (k + 1) * t + (k + 1) * (k * t) := by rw [Nat.add_comm]
          _ = (k + 1) * t + t * ((k + 1) * k) := by
              rw [← Nat.mul_assoc, Nat.mul_comm ((k + 1) * k) t]
      omega
  have hoff_le : offDiagCherry adj B C ≤ t * (C.length * (C.length - 1)) := by
    rw [← hoff_const]
    unfold offDiagCherry
    apply sumN_le_sumN; intro c1 hc1
    apply sumN_le_sumN; intro c2 hc2
    cases Nat.decEq c1 c2 with
    | isTrue hceq => subst hceq; simp
    | isFalse hceq =>
      rw [beq_false_of_ne hceq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hk2t c1 hc1 c2 hc2 hceq
  exact Nat.le_trans hcs (Nat.mul_le_mul_left _ (Nat.add_le_add_left hoff_le _))

/-- Same-chirality cherry sum (for Card 32 polarization corollary). -/
def sameChiralCherry (adj : Nat → Nat → Bool) (B C : List Nat) (chi : Nat → Bool) : Nat :=
  sumN C (fun c1 => sumN C (fun c2 =>
    if (c1 == c2) || (chi c1 != chi c2) then 0 else codegC adj B c1 c2))

/-- **Corollary 5 (Card 32 Chiral Polarized Cherry Lower Bound)**:
    Direct lower-bound specialization of `bipartite_second_moment_cherry_mother`:
    when opposite-chirality pairs have zero common neighbors (`chi c1 ≠ chi c2 → codegC = 0`,
    as proved for `3 ∤ N` bi-rough semiprimes in Card 32), ALL cherry energy concentrates on
    same-chirality pair slots and satisfies `R² ≤ |B| * (R + sameChiralCherry)`. -/
theorem cor_chiral_polarized_cherry_bound (adj : Nat → Nat → Bool) (B C : List Nat)
    (chi : Nat → Bool) (hnodC : C.Nodup)
    (hpol : ∀ c1 ∈ C, ∀ c2 ∈ C, chi c1 ≠ chi c2 → codegC adj B c1 c2 = 0) :
    let R := totalEdges adj B C
    offDiagCherry adj B C = sameChiralCherry adj B C chi ∧
    R * R ≤ B.length * (R + sameChiralCherry adj B C chi) := by
  dsimp only
  have heq : offDiagCherry adj B C = sameChiralCherry adj B C chi := by
    unfold offDiagCherry sameChiralCherry
    apply Nat.le_antisymm
    · apply sumN_le_sumN; intro c1 hc1
      apply sumN_le_sumN; intro c2 hc2
      cases hceq : (c1 == c2) with
      | true => simp
      | false =>
        cases hchi : (chi c1 != chi c2) with
        | false => simp
        | true =>
          have hne_chi : chi c1 ≠ chi c2 := by
            intro h; rw [h] at hchi; simp at hchi
          rw [hpol c1 hc1 c2 hc2 hne_chi]; simp
    · apply sumN_le_sumN; intro c1 _
      apply sumN_le_sumN; intro c2 _
      cases (c1 == c2) <;> cases (chi c1 != chi c2) <;> simp
  refine ⟨heq, ?_⟩
  have hcs := cauchy_schwarz_sumN B (fun b => degB adj C b)
  rw [bipartite_second_moment_cherry_mother adj B C hnodC, heq] at hcs
  exact hcs

/-! ## Section 2C: Card 37 Euler–Forest & Cyclomatic Betti Linear Edge Cap -/

def chargedB (E : List (Nat × Nat)) (owner : Nat × Nat → Bool) (q : Nat) : Nat :=
  match E with
  | [] => 0
  | e :: es => (if !owner e && (e.1 == q) then 1 else 0) + chargedB es owner q

def chargedR (E : List (Nat × Nat)) (owner : Nat × Nat → Bool) (r : Nat) : Nat :=
  match E with
  | [] => 0
  | e :: es => (if owner e && (e.2 == r) then 1 else 0) + chargedR es owner r

private theorem sumN_add (L : List Nat) (f g : Nat → Nat) :
    sumN L (fun x => f x + g x) = sumN L f + sumN L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change (f x + g x) + sumN xs (fun y => f y + g y) = (f x + sumN xs f) + (g x + sumN xs g)
    rw [ih]; omega

private theorem sumN_congr (L : List Nat) (f g : Nat → Nat) (h : ∀ x ∈ L, f x = g x) :
    sumN L f = sumN L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change f x + sumN xs f = g x + sumN xs g
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem sumN_extract_mem (L : List Nat) (f : Nat → Nat) (x0 : Nat)
    (hnod : L.Nodup) (hx0 : x0 ∈ L) :
    sumN L f = f x0 + sumN L (fun x => if x == x0 then 0 else f x) := by
  induction L with
  | nil => cases hx0
  | cons z zs ih =>
    have hz_not : z ∉ zs := (List.nodup_cons.mp hnod).1
    have hzs_nod : zs.Nodup := (List.nodup_cons.mp hnod).2
    change f z + sumN zs f =
      f x0 + ((if z == x0 then 0 else f z) + sumN zs (fun x => if x == x0 then 0 else f x))
    cases Nat.decEq z x0 with
    | isTrue hzx =>
      subst hzx
      have htail : sumN zs (fun x => if x == z then 0 else f x) = sumN zs f :=
        sumN_congr zs _ _ (fun y hy => by
          have hne : y ≠ z := fun h => hz_not (h ▸ hy)
          rw [beq_false_of_ne hne]; rfl)
      rw [beq_true_of_eq rfl, htail]; simp
    | isFalse hzx =>
      have hx_zs : x0 ∈ zs := by
        cases hx0 with
        | head => exact False.elim (hzx rfl)
        | tail _ h => exact h
      rw [beq_false_of_ne hzx]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec := ih hzs_nod hx_zs
      omega

private theorem sumN_eq_ind_of_mem (L : List Nat) (x : Nat) (hnod : L.Nodup) (hx : x ∈ L) :
    sumN L (fun y => if x == y then 1 else 0) = 1 := by
  induction L with
  | nil => cases hx
  | cons z zs ih =>
    have hz_not : z ∉ zs := (List.nodup_cons.mp hnod).1
    have hzs_nod : zs.Nodup := (List.nodup_cons.mp hnod).2
    change (if x == z then 1 else 0) + sumN zs (fun y => if x == y then 1 else 0) = 1
    cases Nat.decEq x z with
    | isTrue hxz =>
      subst hxz
      have h0 : sumN zs (fun y => if x == y then 1 else 0) = 0 := by
        have hz : sumN zs (fun y => if x == y then 1 else 0) = sumN zs (fun _ => 0) :=
          sumN_congr zs _ _ (fun y hy => by
            have hne : x ≠ y := fun h => hz_not (h ▸ hy)
            rw [beq_false_of_ne hne]; rfl)
        rw [hz, sumN_const]; simp
      rw [beq_true_of_eq rfl, h0]; rfl
    | isFalse hxz =>
      have hx_zs : x ∈ zs := by
        cases hx with
        | head => exact False.elim (hxz rfl)
        | tail _ h => exact h
      rw [beq_false_of_ne hxz]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih hzs_nod hx_zs

theorem total_charged_eq_edges (B R : List Nat) (E : List (Nat × Nat))
    (owner : Nat × Nat → Bool)
    (hnodB : B.Nodup) (hnodR : R.Nodup)
    (hvalid : ∀ e ∈ E, e.1 ∈ B ∧ e.2 ∈ R) :
    sumN B (chargedB E owner) + sumN R (chargedR E owner) = E.length := by
  induction E with
  | nil =>
    have hB0 : sumN B (chargedB [] owner) = 0 := by
      change sumN B (fun _ => 0) = 0; rw [sumN_const]; simp
    have hR0 : sumN R (chargedR [] owner) = 0 := by
      change sumN R (fun _ => 0) = 0; rw [sumN_const]; simp
    rw [hB0, hR0]; rfl
  | cons e es ih =>
    have he := hvalid e List.mem_cons_self
    have hes := ih (fun e' he' => hvalid e' (List.mem_cons_of_mem e he'))
    have hB_step : sumN B (chargedB (e :: es) owner) =
        sumN B (fun q => if !owner e && (e.1 == q) then 1 else 0) + sumN B (chargedB es owner) :=
      sumN_add B (fun q => if !owner e && (e.1 == q) then 1 else 0) (chargedB es owner)
    have hR_step : sumN R (chargedR (e :: es) owner) =
        sumN R (fun r => if owner e && (e.2 == r) then 1 else 0) + sumN R (chargedR es owner) :=
      sumN_add R (fun r => if owner e && (e.2 == r) then 1 else 0) (chargedR es owner)
    rw [hB_step, hR_step]
    cases hown : owner e with
    | false =>
      have hB1 : sumN B (fun q => if !false && (e.1 == q) then 1 else 0) = 1 := by
        simpa using sumN_eq_ind_of_mem B e.1 hnodB he.1
      have hR0 : sumN R (fun r => if false && (e.2 == r) then 1 else 0) = 0 := by
        have hz : sumN R (fun r => if false && (e.2 == r) then 1 else 0) = sumN R (fun _ => 0) :=
          sumN_congr R _ _ (fun _ _ => rfl)
        rw [hz, sumN_const]; simp
      rw [hB1, hR0]
      change 1 + sumN B (chargedB es owner) + (0 + sumN R (chargedR es owner)) = es.length + 1
      omega
    | true =>
      have hB0 : sumN B (fun q => if !true && (e.1 == q) then 1 else 0) = 0 := by
        have hz : sumN B (fun q => if !true && (e.1 == q) then 1 else 0) = sumN B (fun _ => 0) :=
          sumN_congr B _ _ (fun _ _ => rfl)
        rw [hz, sumN_const]; simp
      have hR1 : sumN R (fun r => if true && (e.2 == r) then 1 else 0) = 1 := by
        simpa using sumN_eq_ind_of_mem R e.2 hnodR he.2
      rw [hB0, hR1]
      change 0 + sumN B (chargedB es owner) + (1 + sumN R (chargedR es owner)) = es.length + 1
      omega

/-- A rooted acyclic forest orientation on bipartite `(B, R, E)` (Card 37):
    every edge is charged to one endpoint (`≤ 1` edge per vertex) and descends a rank. -/
structure RootedForestOrientation (B R : List Nat) (E : List (Nat × Nat)) where
  owner : Nat × Nat → Bool
  rankB : Nat → Nat
  rankR : Nat → Nat
  hvalid : ∀ e ∈ E, e.1 ∈ B ∧ e.2 ∈ R
  hcapB : ∀ q ∈ B, chargedB E owner q ≤ 1
  hcapR : ∀ r ∈ R, chargedR E owner r ≤ 1
  hdescB : ∀ e ∈ E, owner e = false → rankR e.2 < rankB e.1
  hdescR : ∀ e ∈ E, owner e = true → rankB e.1 < rankR e.2

private theorem sumN_le_len_sub_one (L : List Nat) (f : Nat → Nat) (x0 : Nat)
    (hnod : L.Nodup) (hx0 : x0 ∈ L) (hcap : ∀ x ∈ L, f x ≤ 1) (hz : f x0 = 0) :
    sumN L f + 1 ≤ L.length := by
  have hex := sumN_extract_mem L f x0 hnod hx0
  have h1 : L.length = 1 + sumN L (fun x => if x == x0 then 0 else 1) := by
    have hl : L.length = sumN L (fun _ => 1) := by rw [sumN_const]; omega
    rw [hl]
    exact sumN_extract_mem L (fun _ => 1) x0 hnod hx0
  have hle : sumN L (fun x => if x == x0 then 0 else f x) ≤
      sumN L (fun x => if x == x0 then 0 else 1) := by
    apply sumN_le_sumN
    intro x hx
    cases (x == x0) with
    | true => exact Nat.le_refl 0
    | false => exact hcap x hx
  omega

/-- **Card 37 Euler–Forest Linear Edge Cap (`rooted_forest_edge_cap`)**:
    Every rooted forest on nonempty bipartite `(B, R)` satisfies `|E| + 1 ≤ |B| + |R|`. -/
theorem rooted_forest_edge_cap (B R : List Nat) (E : List (Nat × Nat))
    (hnodB : B.Nodup) (hnodR : R.Nodup)
    (hne : B ≠ [] ∨ R ≠ [])
    (ori : RootedForestOrientation B R E) :
    E.length + 1 ≤ B.length + R.length := by
  have htot := total_charged_eq_edges B R E ori.owner hnodB hnodR ori.hvalid
  have hleB : sumN B (chargedB E ori.owner) ≤ B.length := by
    have h1 : B.length = sumN B (fun _ => 1) := by rw [sumN_const]; omega
    rw [h1]; exact sumN_le_sumN B _ _ ori.hcapB
  have hleR : sumN R (chargedR E ori.owner) ≤ R.length := by
    have h1 : R.length = sumN R (fun _ => 1) := by rw [sumN_const]; omega
    rw [h1]; exact sumN_le_sumN R _ _ ori.hcapR
  have hzeroB : ∀ (L : List (Nat × Nat)) (q0 : Nat),
      (∀ e ∈ L, ori.owner e = false → e.1 ≠ q0) → chargedB L ori.owner q0 = 0 := by
    intro L q0 hno
    induction L with
    | nil => rfl
    | cons e es ih =>
      change (if !ori.owner e && (e.1 == q0) then 1 else 0) + chargedB es ori.owner q0 = 0
      have htail := ih (fun e' he' => hno e' (List.mem_cons_of_mem e he'))
      cases ho : ori.owner e with
      | true => simp [htail]
      | false =>
        have hne_q := hno e List.mem_cons_self ho
        rw [beq_false_of_ne hne_q]; simp [htail]
  have hzeroR : ∀ (L : List (Nat × Nat)) (r0 : Nat),
      (∀ e ∈ L, ori.owner e = true → e.2 ≠ r0) → chargedR L ori.owner r0 = 0 := by
    intro L r0 hno
    induction L with
    | nil => rfl
    | cons e es ih =>
      change (if ori.owner e && (e.2 == r0) then 1 else 0) + chargedR es ori.owner r0 = 0
      have htail := ih (fun e' he' => hno e' (List.mem_cons_of_mem e he'))
      cases ho : ori.owner e with
      | false => simp [htail]
      | true =>
        have hne_r := hno e List.mem_cons_self ho
        rw [beq_false_of_ne hne_r]; simp [htail]
  cases B with
  | nil =>
    have hRne : R ≠ [] := by cases hne with | inl h => exact False.elim (h rfl) | inr h => exact h
    rcases exists_min_on_list R ori.rankR hRne with ⟨r0, hr0, _⟩
    have hzR : chargedR E ori.owner r0 = 0 :=
      hzeroR E r0 (fun e he _ => False.elim (List.not_mem_nil (ori.hvalid e he).1))
    have hR1 := sumN_le_len_sub_one R (chargedR E ori.owner) r0 hnodR hr0 ori.hcapR hzR
    omega
  | cons b bs =>
    cases R with
    | nil =>
      rcases exists_min_on_list (b :: bs) ori.rankB (by simp) with ⟨q0, hq0, _⟩
      have hzB : chargedB E ori.owner q0 = 0 :=
        hzeroB E q0 (fun e he _ => False.elim (List.not_mem_nil (ori.hvalid e he).2))
      have hB1 := sumN_le_len_sub_one (b :: bs) (chargedB E ori.owner) q0 hnodB hq0 ori.hcapB hzB
      omega
    | cons r rs =>
      rcases exists_min_on_list (b :: bs) ori.rankB (by simp) with ⟨q0, hq0, hminB⟩
      rcases exists_min_on_list (r :: rs) ori.rankR (by simp) with ⟨r0, hr0, hminR⟩
      cases Nat.le_total (ori.rankB q0) (ori.rankR r0) with
      | inl hBR =>
        have hzB : chargedB E ori.owner q0 = 0 := by
          apply hzeroB E q0
          intro e he hown heq
          have hlt := ori.hdescB e he hown
          have hr_ge := hminR e.2 (ori.hvalid e he).2
          rw [heq] at hlt
          omega
        have hB1 := sumN_le_len_sub_one (b :: bs) (chargedB E ori.owner) q0 hnodB hq0 ori.hcapB hzB
        omega
      | inr hRB =>
        have hzR : chargedR E ori.owner r0 = 0 := by
          apply hzeroR E r0
          intro e he hown heq
          have hlt := ori.hdescR e he hown
          have hq_ge := hminB e.1 (ori.hvalid e he).1
          rw [heq] at hlt
          omega
        have hR1 := sumN_le_len_sub_one (r :: rs) (chargedR E ori.owner) r0 hnodR hr0 ori.hcapR hzR
        omega

/-- Factor-cofactor incidence indicator defined purely from `(N, W)` (zero mention of primality):
    `q` and `r` are adjacent iff `q * r = N - p` for some `p ∈ W`. -/
def windowFactorAdj (N : Nat) (W : List Nat) (q r : Nat) : Bool :=
  W.any (fun p => q * r == N - p)

/-- Observable bipartite edge list of `windowFactorAdj N W` on `B × R`. -/
def windowFactorEdges (N : Nat) (W B R : List Nat) : List (Nat × Nat) :=
  B.flatMap (fun b => (R.filter (fun r => windowFactorAdj N W b r)).map (fun r => (b, r)))

private theorem windowFactorEdges_length (N : Nat) (W B R : List Nat) :
    (windowFactorEdges N W B R).length = totalEdges (windowFactorAdj N W) B R := by
  induction B with
  | nil => rfl
  | cons b bs ih =>
    unfold windowFactorEdges totalEdges degB
    simp only [List.flatMap_cons, List.length_append, List.length_map]
    change (R.filter (fun r => windowFactorAdj N W b r)).length +
        (windowFactorEdges N W bs R).length =
      sumN R (fun r => adj01 (windowFactorAdj N W) b r) +
        totalEdges (windowFactorAdj N W) bs R
    rw [ih]
    have hflt : ∀ L : List Nat,
        (L.filter (fun r => windowFactorAdj N W b r)).length =
          sumN L (fun r => adj01 (windowFactorAdj N W) b r) := by
      intro L
      induction L with
      | nil => rfl
      | cons r rs ihr =>
        simp only [List.filter_cons]
        change (if windowFactorAdj N W b r = true then r :: _ else _).length =
          (if windowFactorAdj N W b r = true then 1 else 0) +
            sumN rs (fun r => adj01 (windowFactorAdj N W) b r)
        cases windowFactorAdj N W b r <;> simp [ihr]; omega
    rw [hflt R]

private theorem windowFactorEdges_nodup (N : Nat) (W B R : List Nat)
    (hnodB : B.Nodup) (hnodR : R.Nodup) :
    (windowFactorEdges N W B R).Nodup := by
  induction B with
  | nil => simp [windowFactorEdges]
  | cons b bs ih =>
    have hb_not : b ∉ bs := (List.nodup_cons.mp hnodB).1
    have hbs_nod : bs.Nodup := (List.nodup_cons.mp hnodB).2
    unfold windowFactorEdges
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih hbs_nod, ?_⟩
    · have hmap_nod : ∀ M : List Nat, M.Nodup → (M.map (fun r => (b, r))).Nodup := by
        intro M hM
        induction M with
        | nil => simp
        | cons r rs ihr =>
          have hr_not : r ∉ rs := (List.nodup_cons.mp hM).1
          have hrs_nod : rs.Nodup := (List.nodup_cons.mp hM).2
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ihr hrs_nod⟩
          intro hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨r', hr', heq⟩
          have hrr' : r' = r := congrArg Prod.snd heq
          exact hr_not (hrr' ▸ hr')
      exact hmap_nod _ (hnodR.filter _)
    · intro e1 he1 e2 he2 heq
      subst heq
      rw [List.mem_map] at he1
      rcases he1 with ⟨r1, _, rfl⟩
      rw [List.mem_flatMap] at he2
      rcases he2 with ⟨b2, hb2_bs, he2_map⟩
      rw [List.mem_map] at he2_map
      rcases he2_map with ⟨r2, _, heq2⟩
      have hbb2 : b2 = b := congrArg Prod.fst heq2
      exact hb_not (hbb2 ▸ hb2_bs)

private theorem nodup_subset_len_le {α : Type} [DecidableEq α] :
    ∀ (A C : List α), A.Nodup → (∀ a ∈ A, a ∈ C) → A.length ≤ C.length := by
  intro A
  induction A with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons x xs ih =>
    intro C hnod hsub
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnod).1
    have hxs_nod : xs.Nodup := (List.nodup_cons.mp hnod).2
    have hxC : x ∈ C := hsub x List.mem_cons_self
    let C' := C.erase x
    have hlen_C' : C'.length + 1 = C.length := by
      dsimp only [C']
      have h := List.length_erase_of_mem hxC
      have hpos : 0 < C.length := by
        cases C with
        | nil => cases hxC
        | cons _ _ => simp
      omega
    have hsub' : ∀ y ∈ xs, y ∈ C' := by
      intro y hy
      have hne : y ≠ x := fun h => hx_not (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy))
    have hle := ih C' hxs_nod hsub'
    simp; omega

/-! ## Section 2D: Card 40 Automatic 2-Core Evaporation Acyclicity Certificate -/

def edgeDegB (E : List (Nat × Nat)) (q : Nat) : Nat :=
  match E with
  | [] => 0
  | e :: es => (if e.1 == q then 1 else 0) + edgeDegB es q

def edgeDegR (E : List (Nat × Nat)) (r : Nat) : Nat :=
  match E with
  | [] => 0
  | e :: es => (if e.2 == r then 1 else 0) + edgeDegR es r

def IsTwoCoreSubgraph (C : List (Nat × Nat)) : Prop :=
  ∀ e ∈ C, 2 ≤ edgeDegB C e.1 ∧ 2 ≤ edgeDegR C e.2

def leafPeelStep (E : List (Nat × Nat)) : List (Nat × Nat) :=
  E.filter (fun e => Nat.ble 2 (edgeDegB E e.1) && Nat.ble 2 (edgeDegR E e.2))

def twoCoreIter : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, E => E
  | k + 1, E => twoCoreIter k (leafPeelStep E)

private theorem edgeDegB_mono :
    ∀ (C E : List (Nat × Nat)) (q : Nat), C.Nodup → (∀ e ∈ C, e ∈ E) → edgeDegB C q ≤ edgeDegB E q := by
  intro C
  induction C with
  | nil => intro _ _ _ _; exact Nat.zero_le _
  | cons x xs ih =>
    intro E q hnod hsub
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnod).1
    have hxs_nod : xs.Nodup := (List.nodup_cons.mp hnod).2
    have hxE : x ∈ E := hsub x List.mem_cons_self
    let E' := E.erase x
    have hsub' : ∀ y ∈ xs, y ∈ E' := by
      intro y hy
      have hne : y ≠ x := fun h => hx_not (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy))
    have hdeg_erase : ∀ (L : List (Nat × Nat)), x ∈ L →
        edgeDegB L q = (if x.1 == q then 1 else 0) + edgeDegB (L.erase x) q := by
      intro L hxL
      induction L with
      | nil => cases hxL
      | cons z zs ihL =>
        cases hxL with
        | head => rw [List.erase_cons_head]; rfl
        | tail _ hmem =>
          cases hzx : (z == x) with
          | true => have heq : z = x := eq_of_beq hzx; subst heq; rw [List.erase_cons_head]; rfl
          | false =>
            rw [List.erase_cons_tail (by simp [hzx])]
            change (if z.1 == q then 1 else 0) + edgeDegB zs q =
              (if x.1 == q then 1 else 0) + ((if z.1 == q then 1 else 0) + edgeDegB (zs.erase x) q)
            rw [ihL hmem]; omega
    have hih := ih E' q hxs_nod hsub'
    rw [hdeg_erase E hxE]
    change (if x.1 == q then 1 else 0) + edgeDegB xs q ≤ (if x.1 == q then 1 else 0) + edgeDegB E' q
    omega

private theorem edgeDegR_mono :
    ∀ (C E : List (Nat × Nat)) (r : Nat), C.Nodup → (∀ e ∈ C, e ∈ E) → edgeDegR C r ≤ edgeDegR E r := by
  intro C
  induction C with
  | nil => intro _ _ _ _; exact Nat.zero_le _
  | cons x xs ih =>
    intro E r hnod hsub
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnod).1
    have hxs_nod : xs.Nodup := (List.nodup_cons.mp hnod).2
    have hxE : x ∈ E := hsub x List.mem_cons_self
    let E' := E.erase x
    have hsub' : ∀ y ∈ xs, y ∈ E' := by
      intro y hy
      have hne : y ≠ x := fun h => hx_not (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy))
    have hdeg_erase : ∀ (L : List (Nat × Nat)), x ∈ L →
        edgeDegR L r = (if x.2 == r then 1 else 0) + edgeDegR (L.erase x) r := by
      intro L hxL
      induction L with
      | nil => cases hxL
      | cons z zs ihL =>
        cases hxL with
        | head => rw [List.erase_cons_head]; rfl
        | tail _ hmem =>
          cases hzx : (z == x) with
          | true => have heq : z = x := eq_of_beq hzx; subst heq; rw [List.erase_cons_head]; rfl
          | false =>
            rw [List.erase_cons_tail (by simp [hzx])]
            change (if z.2 == r then 1 else 0) + edgeDegR zs r =
              (if x.2 == r then 1 else 0) + ((if z.2 == r then 1 else 0) + edgeDegR (zs.erase x) r)
            rw [ihL hmem]; omega
    have hih := ih E' r hxs_nod hsub'
    rw [hdeg_erase E hxE]
    change (if x.2 == r then 1 else 0) + edgeDegR xs r ≤ (if x.2 == r then 1 else 0) + edgeDegR E' r
    omega

private theorem twoCore_preserves_subgraph :
    ∀ (k : Nat) (C E : List (Nat × Nat)),
      C.Nodup → (∀ e ∈ C, e ∈ E) → IsTwoCoreSubgraph C →
      ∀ e ∈ C, e ∈ twoCoreIter k E := by
  intro k
  induction k with
  | zero => intro C E _ hsub _; exact hsub
  | succ k' ih =>
    intro C E hnodC hsub h2c
    apply ih C (leafPeelStep E) hnodC ?_ h2c
    intro e heC
    unfold leafPeelStep
    rw [List.mem_filter]
    refine ⟨hsub e heC, ?_⟩
    have hdegC := h2c e heC
    have hB := Nat.le_trans hdegC.1 (edgeDegB_mono C E e.1 hnodC hsub)
    have hR := Nat.le_trans hdegC.2 (edgeDegR_mono C E e.2 hnodC hsub)
    rw [Nat.ble_eq.mpr hB, Nat.ble_eq.mpr hR]; rfl

private theorem edgeDegB_pos_of_mem {E : List (Nat × Nat)} {e : Nat × Nat} (he : e ∈ E) :
    1 ≤ edgeDegB E e.1 := by
  induction E with
  | nil => cases he
  | cons x xs ih =>
    cases he with
    | head => change (if e.1 == e.1 then 1 else 0) + edgeDegB xs e.1 ≥ 1; simp
    | tail _ h => have h1 := ih h; change (if x.1 == e.1 then 1 else 0) + edgeDegB xs e.1 ≥ 1; omega

private theorem edgeDegR_pos_of_mem {E : List (Nat × Nat)} {e : Nat × Nat} (he : e ∈ E) :
    1 ≤ edgeDegR E e.2 := by
  induction E with
  | nil => cases he
  | cons x xs ih =>
    cases he with
    | head => change (if e.2 == e.2 then 1 else 0) + edgeDegR xs e.2 ≥ 1; simp
    | tail _ h => have h1 := ih h; change (if x.2 == e.2 then 1 else 0) + edgeDegR xs e.2 ≥ 1; omega

private theorem edgeDegB_le_one_unique {E : List (Nat × Nat)} {e e' : Nat × Nat}
    (hnod : E.Nodup) (he : e ∈ E) (he' : e' ∈ E) (hdeg : edgeDegB E e.1 ≤ 1) (hsame : e'.1 = e.1) :
    e' = e := by
  induction E with
  | nil => cases he
  | cons x xs ih =>
    have hxs_nod : xs.Nodup := (List.nodup_cons.mp hnod).2
    cases he with
    | head =>
      cases he' with
      | head => rfl
      | tail _ he'_xs =>
        have hpos : 1 ≤ edgeDegB xs e'.1 := edgeDegB_pos_of_mem he'_xs
        rw [hsame] at hpos; change (if e.1 == e.1 then 1 else 0) + edgeDegB xs e.1 ≤ 1 at hdeg
        simp at hdeg; omega
    | tail _ he_xs =>
      cases he' with
      | head =>
        have hpos : 1 ≤ edgeDegB xs e.1 := edgeDegB_pos_of_mem he_xs
        change (if e'.1 == e.1 then 1 else 0) + edgeDegB xs e.1 ≤ 1 at hdeg
        rw [hsame] at hdeg; simp at hdeg; omega
      | tail _ he'_xs =>
        change (if x.1 == e.1 then 1 else 0) + edgeDegB xs e.1 ≤ 1 at hdeg
        exact ih hxs_nod he_xs he'_xs (by omega)

private theorem edgeDegR_le_one_unique {E : List (Nat × Nat)} {e e' : Nat × Nat}
    (hnod : E.Nodup) (he : e ∈ E) (he' : e' ∈ E) (hdeg : edgeDegR E e.2 ≤ 1) (hsame : e'.2 = e.2) :
    e' = e := by
  induction E with
  | nil => cases he
  | cons x xs ih =>
    have hxs_nod : xs.Nodup := (List.nodup_cons.mp hnod).2
    cases he with
    | head =>
      cases he' with
      | head => rfl
      | tail _ he'_xs =>
        have hpos : 1 ≤ edgeDegR xs e'.2 := edgeDegR_pos_of_mem he'_xs
        rw [hsame] at hpos; change (if e.2 == e.2 then 1 else 0) + edgeDegR xs e.2 ≤ 1 at hdeg
        simp at hdeg; omega
    | tail _ he_xs =>
      cases he' with
      | head =>
        have hpos : 1 ≤ edgeDegR xs e.2 := edgeDegR_pos_of_mem he_xs
        change (if e'.2 == e.2 then 1 else 0) + edgeDegR xs e.2 ≤ 1 at hdeg
        rw [hsame] at hdeg; simp at hdeg; omega
      | tail _ he'_xs =>
        change (if x.2 == e.2 then 1 else 0) + edgeDegR xs e.2 ≤ 1 at hdeg
        exact ih hxs_nod he_xs he'_xs (by omega)

private theorem not_mem_erase_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {L : List α} {x : α}, L.Nodup → x ∉ L.erase x := by
  intro L
  induction L with
  | nil => intro _ _ h; cases h
  | cons y ys ih =>
    intro x hnod hmem
    have hy_not : y ∉ ys := (List.nodup_cons.mp hnod).1
    have hys_nod : ys.Nodup := (List.nodup_cons.mp hnod).2
    cases hyx : (y == x) with
    | true =>
      have heq : y = x := eq_of_beq hyx; subst heq
      rw [List.erase_cons_head] at hmem; exact hy_not hmem
    | false =>
      rw [List.erase_cons_tail (by simp [hyx])] at hmem
      cases hmem with
      | head => simp at hyx
      | tail _ h => exact ih hys_nod h

private theorem edges_ge_vertices_forces_twoCore :
    ∀ (n : Nat) (B R : List Nat) (E : List (Nat × Nat)),
      E.length = n → B.Nodup → R.Nodup → E.Nodup →
      (∀ e ∈ E, e.1 ∈ B ∧ e.2 ∈ R) →
      0 < E.length → B.length + R.length ≤ E.length →
      ∃ K : List (Nat × Nat), K.Nodup ∧ K ≠ [] ∧ (∀ e ∈ K, e ∈ E) ∧ IsTwoCoreSubgraph K := by
  intro n
  induction n with
  | zero => intro _ _ E hlen _ _ _ _ hpos _; omega
  | succ n' ih =>
    intro B R E hlen hnodB hnodR hnodE hvalid hpos hge
    by_cases h2c : IsTwoCoreSubgraph E
    · exact ⟨E, hnodE, by cases E with | nil => simp at hpos | cons _ _ => simp,
        fun _ h => h, h2c⟩
    · have hex : ∃ e0 ∈ E, edgeDegB E e0.1 ≤ 1 ∨ edgeDegR E e0.2 ≤ 1 := by
        apply Classical.byContradiction
        intro hno
        apply h2c
        intro e he
        apply Classical.byContradiction
        intro hlt
        have hor : edgeDegB E e.1 ≤ 1 ∨ edgeDegR E e.2 ≤ 1 := by omega
        exact hno ⟨e, he, hor⟩
      rcases hex with ⟨e0, he0, hleafB | hleafR⟩
      · let E' := E.erase e0
        let B' := B.erase e0.1
        have hlenE' : E'.length = n' := by dsimp only [E']; rw [List.length_erase_of_mem he0]; omega
        have hlenB' : B'.length + 1 = B.length := by
          dsimp only [B']; have hmemB := (hvalid e0 he0).1; rw [List.length_erase_of_mem hmemB]
          have hBpos : 0 < B.length := by cases B with | nil => cases hmemB | cons _ _ => simp
          omega
        have hvalid' : ∀ e ∈ E', e.1 ∈ B' ∧ e.2 ∈ R := by
          intro e he'
          have hne : e ≠ e0 := fun heq => by subst heq; exact not_mem_erase_of_nodup hnodE he'
          have heE : e ∈ E := List.mem_of_mem_erase he'
          have hne1 : e.1 ≠ e0.1 := fun h1 => hne (edgeDegB_le_one_unique hnodE he0 heE hleafB h1)
          exact ⟨(List.mem_erase_of_ne hne1).mpr (hvalid e heE).1, (hvalid e heE).2⟩
        have hRpos : 1 ≤ R.length := by
          have hmemR := (hvalid e0 he0).2; cases R with | nil => cases hmemR | cons _ _ => simp
        rcases ih B' R E' hlenE' (hnodB.erase e0.1) hnodR (hnodE.erase e0) hvalid' (by omega) (by omega) with
          ⟨K, hnodK, hneK, hsubK, h2cK⟩
        exact ⟨K, hnodK, hneK, fun e he => List.mem_of_mem_erase (hsubK e he), h2cK⟩
      · let E' := E.erase e0
        let R' := R.erase e0.2
        have hlenE' : E'.length = n' := by dsimp only [E']; rw [List.length_erase_of_mem he0]; omega
        have hlenR' : R'.length + 1 = R.length := by
          dsimp only [R']; have hmemR := (hvalid e0 he0).2; rw [List.length_erase_of_mem hmemR]
          have hRpos : 0 < R.length := by cases R with | nil => cases hmemR | cons _ _ => simp
          omega
        have hvalid' : ∀ e ∈ E', e.1 ∈ B ∧ e.2 ∈ R' := by
          intro e he'
          have hne : e ≠ e0 := fun heq => by subst heq; exact not_mem_erase_of_nodup hnodE he'
          have heE : e ∈ E := List.mem_of_mem_erase he'
          have hne2 : e.2 ≠ e0.2 := fun h2 => hne (edgeDegR_le_one_unique hnodE he0 heE hleafR h2)
          exact ⟨(hvalid e heE).1, (List.mem_erase_of_ne hne2).mpr (hvalid e heE).2⟩
        have hBpos : 1 ≤ B.length := by
          have hmemB := (hvalid e0 he0).1; cases B with | nil => cases hmemB | cons _ _ => simp
        rcases ih B R' E' hlenE' hnodB (hnodR.erase e0.2) (hnodE.erase e0) hvalid' (by omega) (by omega) with
          ⟨K, hnodK, hneK, hsubK, h2cK⟩
        exact ⟨K, hnodK, hneK, fun e he => List.mem_of_mem_erase (hsubK e he), h2cK⟩

/-- **Card 40 Zero-Witness Automatic Acyclicity Certificate (`twoCore_empty_implies_edges_lt_vertices`)**:
    `twoCoreIter k E = []` automatically certifies `|E| + 1 ≤ |B| + |R|` without any manual
    `RootedForestOrientation` witness! -/
theorem twoCore_empty_implies_edges_lt_vertices (k : Nat) (B R : List Nat) (E : List (Nat × Nat))
    (hnodB : B.Nodup) (hnodR : R.Nodup) (hnodE : E.Nodup)
    (hne : B ≠ [] ∨ R ≠ [])
    (hvalid : ∀ e ∈ E, e.1 ∈ B ∧ e.2 ∈ R)
    (hempty : twoCoreIter k E = []) :
    E.length + 1 ≤ B.length + R.length := by
  cases Nat.eq_zero_or_pos E.length with
  | inl h0 =>
    rw [h0]
    cases hne with
    | inl hB => cases B with | nil => exact False.elim (hB rfl) | cons _ _ => simp; omega
    | inr hR => cases R with | nil => exact False.elim (hR rfl) | cons _ _ => simp; omega
  | inr hpos =>
    apply Nat.lt_of_not_ge
    intro hge
    rcases edges_ge_vertices_forces_twoCore E.length B R E rfl hnodB hnodR hnodE
        hvalid hpos hge with ⟨K, hnodK, hneK, hsubK, h2cK⟩
    cases K with
    | nil => exact hneK rfl
    | cons e0 es =>
      have hmem := twoCore_preserves_subgraph k (e0 :: es) E hnodK hsubK h2cK e0 List.mem_cons_self
      rw [hempty] at hmem; cases hmem

/-! ## Section 2E: Morphology I (Third Mother, Card 39) — `𝔽₂ʳ` Syndrome Hyperplane Unification -/

def f2DotAux (fuel a b : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if a == 0 then false
    else xor ((a % 2 == 1) && (b % 2 == 1)) (f2DotAux fuel' (a / 2) (b / 2))

def f2Dot (a b : Nat) : Bool := f2DotAux a a b

private theorem f2DotAux_zero_left (fuel b : Nat) : f2DotAux fuel 0 b = false := by
  cases fuel <;> rfl

private theorem f2DotAux_indep : ∀ (f1 f2 a b : Nat), a ≤ f1 → a ≤ f2 →
    f2DotAux f1 a b = f2DotAux f2 a b := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 a b h1 _
    have ha0 : a = 0 := by omega
    subst ha0; rw [f2DotAux_zero_left, f2DotAux_zero_left]
  | succ f1' ih =>
    intro f2 a b h1 h2
    cases f2 with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; rw [f2DotAux_zero_left, f2DotAux_zero_left]
    | succ f2' =>
      cases a with
      | zero => rw [f2DotAux_zero_left, f2DotAux_zero_left]
      | succ a' =>
        simp only [f2DotAux, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
        rw [ih f2' ((a' + 1) / 2) (b / 2) (by omega) (by omega)]

private theorem f2Dot_zero_right : ∀ a : Nat, f2Dot a 0 = false := by
  have haux : ∀ fuel a : Nat, f2DotAux fuel a 0 = false := by
    intro fuel
    induction fuel with
    | zero => intro _; rfl
    | succ f ih =>
      intro a
      cases a with
      | zero => rfl
      | succ a' =>
        simp only [f2DotAux, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.zero_mod,
          Nat.zero_div, ih ((a' + 1) / 2)]
        have h01 : ((0 : Nat) == 1) = false := rfl
        rw [h01, Bool.and_false]; rfl
  intro a; exact haux a a

private theorem f2Dot_step (a b : Nat) :
    f2Dot a b = xor ((a % 2 == 1) && (b % 2 == 1)) (f2Dot (a / 2) (b / 2)) := by
  cases a with
  | zero => rfl
  | succ a' =>
    unfold f2Dot
    simp only [f2DotAux, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
    rw [f2DotAux_indep a' ((a' + 1) / 2) ((a' + 1) / 2) (b / 2) (by omega) (Nat.le_refl _)]

private theorem f2Dot_comm : ∀ a b : Nat, f2Dot a b = f2Dot b a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    cases a with
    | zero => rw [f2Dot_zero_right]; rfl
    | succ a' =>
      rw [f2Dot_step (a' + 1) b, f2Dot_step b (a' + 1)]
      rw [ih ((a' + 1) / 2) (Nat.div_lt_self (Nat.succ_pos _) (by omega)) (b / 2)]
      cases ((a' + 1) % 2 == 1) <;> cases (b % 2 == 1) <;> rfl

private theorem f2Dot_xor_left : ∀ a b c : Nat, f2Dot (a ^^^ b) c = xor (f2Dot a c) (f2Dot b c) := by
  have hmod2 : ∀ x y : Nat, (x ^^^ y) % 2 = (x % 2 + y % 2) % 2 := by
    intro x y
    have h1 : (x ^^^ y).testBit 0 = xor (x.testBit 0) (y.testBit 0) := Nat.testBit_xor x y 0
    simp only [Nat.testBit_zero] at h1
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    have hxy : (x ^^^ y) % 2 = 0 ∨ (x ^^^ y) % 2 = 1 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hxy with hxy | hxy <;>
      simp [hx, hy, hxy] at h1 ⊢
  have hdiv2 : ∀ x y : Nat, (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
    intro x y; apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two, Nat.testBit_div_two]
  have hswap4 : ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
    intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b c
    cases a with
    | zero => simp [Nat.zero_xor, f2Dot, f2DotAux]
    | succ a' =>
      rw [f2Dot_step (a' + 1 ^^^ b) c, f2Dot_step (a' + 1) c, f2Dot_step b c]
      rw [hdiv2, ih ((a' + 1) / 2) (Nat.div_lt_self (Nat.succ_pos _) (by omega)) (b / 2) (c / 2)]
      rw [hswap4]; congr 1
      have hm := hmod2 (a' + 1) b
      have ha : (a' + 1) % 2 = 0 ∨ (a' + 1) % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
        simp [hm, ha, hb, hc]

private theorem f2Dot_xor_right (a b c : Nat) : f2Dot a (b ^^^ c) = xor (f2Dot a b) (f2Dot a c) := by
  rw [f2Dot_comm, f2Dot_xor_left, f2Dot_comm b a, f2Dot_comm c a]

private theorem f2Dot_two_pow : ∀ (r v : Nat), f2Dot (2 ^ r) v = v.testBit r := by
  intro r
  induction r with
  | zero =>
    intro v; rw [Nat.pow_zero, f2Dot_step 1 v]
    have h0 : (1 : Nat) / 2 = 0 := rfl; rw [h0]; simp only [f2Dot, f2DotAux, Bool.xor_false, Nat.testBit_zero]
    have hv : v % 2 = 0 ∨ v % 2 = 1 := by omega
    rcases hv with hv | hv <;> simp [hv]
  | succ r' ih =>
    intro v; rw [Nat.pow_succ, f2Dot_step (2 ^ r' * 2) v]
    have hm : (2 ^ r' * 2) % 2 = 0 := by omega
    have hd : (2 ^ r' * 2) / 2 = 2 ^ r' := Nat.mul_div_cancel (2 ^ r') (by omega)
    rw [hm, hd]; have h01 : ((0 : Nat) == 1) = false := rfl
    rw [h01, Bool.false_and, Bool.false_xor, ih (v / 2), Nat.testBit_div_two]

private theorem testBit_top_of_lt_succ {r v : Nat} (hv : v < 2 ^ (r + 1)) :
    v.testBit r = decide (2 ^ r ≤ v) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := Nat.pow_succ 2 r
  have hpos : 0 < 2 ^ r := Nat.pow_pos (by omega)
  cases Nat.lt_or_ge v (2 ^ r) with
  | inl hlt => rw [Nat.div_eq_of_lt hlt]; simp [Nat.not_le_of_lt hlt]
  | inr hge =>
    have hd1 : 1 ≤ v / 2 ^ r := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hge)
    have hd2 : v / 2 ^ r < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.mul_comm]; omega)
    have hdeq : v / 2 ^ r = 1 := by omega
    rw [hdeq]; simp [hge]

inductive InF2Span : List Nat → Nat → Prop
  | zero {G} : InF2Span G 0
  | cons_skip {g G v} : InF2Span G v → InF2Span (g :: G) v
  | cons_take {g G v} : InF2Span G v → InF2Span (g :: G) (g ^^^ v)

private theorem inF2Span_mem {G : List Nat} {g : Nat} (hg : g ∈ G) : InF2Span G g := by
  induction G with
  | nil => cases hg
  | cons x xs ih =>
    cases hg with
    | head => simpa [Nat.xor_zero] using InF2Span.cons_take (g := g) (G := xs) InF2Span.zero
    | tail _ h => exact InF2Span.cons_skip (ih h)

private theorem inF2Span_xor {G : List Nat} {u v : Nat}
    (hu : InF2Span G u) (hv : InF2Span G v) : InF2Span G (u ^^^ v) := by
  induction hu generalizing v with
  | zero => simpa [Nat.zero_xor] using hv
  | @cons_skip g G' u' _ ih =>
    cases hv with
    | zero => simpa [Nat.xor_zero] using InF2Span.cons_skip ‹InF2Span G' u'›
    | cons_skip hv' => exact InF2Span.cons_skip (ih hv')
    | @cons_take _ _ v' hv' =>
      have h := InF2Span.cons_take (g := g) (ih hv')
      have heq : g ^^^ (u' ^^^ v') = u' ^^^ (g ^^^ v') := by
        rw [Nat.xor_comm u' (g ^^^ v'), Nat.xor_assoc, Nat.xor_comm v' u']
      rw [heq] at h; exact h
  | @cons_take g G' u' _ ih =>
    cases hv with
    | zero => simpa [Nat.xor_zero] using InF2Span.cons_take ‹InF2Span G' u'›
    | cons_skip hv' =>
      have h := InF2Span.cons_take (g := g) (ih hv'); rw [← Nat.xor_assoc] at h; exact h
    | @cons_take _ _ v' hv' =>
      have h := InF2Span.cons_skip (g := g) (ih hv')
      have heq : (g ^^^ u') ^^^ (g ^^^ v') = u' ^^^ v' := by
        rw [Nat.xor_assoc, ← Nat.xor_assoc u' g v', Nat.xor_comm u' g,
            Nat.xor_assoc g u' v', ← Nat.xor_assoc g g, Nat.xor_self, Nat.zero_xor]
      rw [heq]; exact h

private theorem inF2Span_of_subset {G1 G2 : List Nat} {v : Nat}
    (hsub : ∀ x ∈ G1, InF2Span G2 x) (hv : InF2Span G1 v) : InF2Span G2 v := by
  induction hv with
  | zero => exact InF2Span.zero
  | @cons_skip g G' v' _ ih => exact ih (fun x hx => hsub x (List.mem_cons_of_mem g hx))
  | @cons_take g G' v' _ ih =>
    exact inF2Span_xor (hsub g List.mem_cons_self) (ih (fun x hx => hsub x (List.mem_cons_of_mem g hx)))

private theorem f2Dot_eq_false_of_inF2Span {G : List Nat} {h v : Nat}
    (horth : ∀ g ∈ G, f2Dot h g = false) (hv : InF2Span G v) : f2Dot h v = false := by
  induction hv with
  | zero => exact f2Dot_zero_right h
  | @cons_skip g G' v' _ ih => exact ih (fun x hx => horth x (List.mem_cons_of_mem g hx))
  | @cons_take g G' v' _ ih =>
    rw [f2Dot_xor_right, horth g List.mem_cons_self, ih (fun x hx => horth x (List.mem_cons_of_mem g hx))]; rfl

/-- **Form-I Mother Theorem C (`f2_syndrome_avoidance_hyperplane_mother`, Card 39)**:
    In ANY finite dimension `r : Nat`, a target syndrome `t < 2^r` lies outside `Span_{𝔽₂}(G)`
    iff there exists a parity-check vector `h < 2^r` with `⟨h, t⟩₂ = 1` and `∀ g ∈ G, ⟨h, g⟩₂ = 0`. -/
theorem f2_syndrome_avoidance_hyperplane_mother :
    ∀ (r : Nat) (G : List Nat) (t : Nat),
      (∀ g ∈ G, g < 2 ^ r) → t < 2 ^ r →
      (¬ InF2Span G t ↔ ∃ h : Nat, h < 2 ^ r ∧ f2Dot h t = true ∧ ∀ g ∈ G, f2Dot h g = false) := by
  intro r
  induction r with
  | zero =>
    intro G t _ ht
    have ht0 : t = 0 := by simp at ht; omega
    subst ht0
    exact ⟨fun hnot => False.elim (hnot InF2Span.zero),
      fun ⟨h, _, htrue, _⟩ => by rw [f2Dot_zero_right] at htrue; cases htrue⟩
  | succ r' ih =>
    intro G t hG ht
    constructor
    · intro hnot
      by_cases hpiv : ∃ p ∈ G, 2 ^ r' ≤ p
      · rcases hpiv with ⟨p, hpG, hp_ge⟩
        have hp_lt : p < 2 ^ (r' + 1) := hG p hpG
        have hclr : ∀ u v : Nat, u < 2 ^ (r' + 1) → v < 2 ^ (r' + 1) → 2 ^ r' ≤ u → 2 ^ r' ≤ v →
            (u ^^^ v) < 2 ^ r' := by
          intro u v hu hv huge hvge
          apply Nat.lt_pow_two_of_testBit; intro i hi; rw [Nat.testBit_xor]
          cases Nat.eq_or_lt_of_le hi with
          | inl heq => subst heq; rw [testBit_top_of_lt_succ hu, testBit_top_of_lt_succ hv]; simp [huge, hvge]
          | inr hgt =>
            have hpow : 2 ^ (r' + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hgt
            rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu hpow),
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv hpow)]; rfl
        let elim := fun v => if 2 ^ r' ≤ v then v ^^^ p else v
        let G' := G.map elim
        let t' := elim t
        have hG'_lt : ∀ g' ∈ G', g' < 2 ^ r' := by
          intro g' hg'; rw [List.mem_map] at hg'; rcases hg' with ⟨g, hgG, rfl⟩
          dsimp only [elim]; by_cases hge : 2 ^ r' ≤ g
          · simp only [hge, ↓reduceIte]; exact hclr g p (hG g hgG) hp_lt hge hp_ge
          · simp only [hge, ↓reduceIte]; omega
        have ht'_lt : t' < 2 ^ r' := by
          dsimp only [t', elim]; by_cases hge : 2 ^ r' ≤ t
          · simp only [hge, ↓reduceIte]; exact hclr t p ht hp_lt hge hp_ge
          · simp only [hge, ↓reduceIte]; omega
        have hG'_sub : ∀ g' ∈ G', InF2Span G g' := by
          intro g' hg'; rw [List.mem_map] at hg'; rcases hg' with ⟨g, hgG, rfl⟩
          dsimp only [elim]; by_cases hge : 2 ^ r' ≤ g
          · simp only [hge, ↓reduceIte]; exact inF2Span_xor (inF2Span_mem hgG) (inF2Span_mem hpG)
          · simp only [hge, ↓reduceIte]; exact inF2Span_mem hgG
        have ht'_not : ¬ InF2Span G' t' := by
          intro hsp; have hspG := inF2Span_of_subset hG'_sub hsp
          dsimp only [t', elim] at hspG; by_cases hge : 2 ^ r' ≤ t
          · simp only [hge, ↓reduceIte] at hspG
            have htG := inF2Span_xor hspG (inF2Span_mem hpG)
            rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at htG; exact hnot htG
          · simp only [hge, ↓reduceIte] at hspG; exact hnot hspG
        rcases (ih G' t' hG'_lt ht'_lt).mp ht'_not with ⟨h0, hh0_lt, hh0_t', hh0_G'⟩
        let h := if f2Dot h0 p then h0 ^^^ (2 ^ r') else h0
        have hh_lt : h < 2 ^ (r' + 1) := by
          dsimp only [h]; cases f2Dot h0 p with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hpow : 2 ^ r' < 2 ^ (r' + 1) := Nat.pow_lt_pow_right (by omega) (by omega); omega
          | true =>
            simp only [↓reduceIte]; apply Nat.lt_pow_two_of_testBit; intro i hi; rw [Nat.testBit_xor]
            have hpow1 : 2 ^ r' ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
            rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hh0_lt hpow1), Nat.testBit_two_pow]
            have hne : r' ≠ i := by omega
            simp [hne]
        have hf2_2p : f2Dot (2 ^ r') p = true := by
          rw [f2Dot_two_pow, testBit_top_of_lt_succ hp_lt]; simp [hp_ge]
        have hh_p : f2Dot h p = false := by
          dsimp only [h]; cases hbp : f2Dot h0 p with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hbp
          | true => simp only [↓reduceIte]; rw [f2Dot_xor_left, hbp, hf2_2p]; rfl
        have hh_low : ∀ v : Nat, v < 2 ^ r' → f2Dot h v = f2Dot h0 v := by
          intro v hv; dsimp only [h]; cases f2Dot h0 p with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            rw [f2Dot_xor_left, f2Dot_two_pow, Nat.testBit_lt_two_pow hv, Bool.xor_false]
        refine ⟨h, hh_lt, ?_, ?_⟩
        · have ht'_eq : f2Dot h t' = true := by rw [hh_low t' ht'_lt]; exact hh0_t'
          dsimp only [t', elim] at ht'_eq; by_cases hge : 2 ^ r' ≤ t
          · simp only [hge, ↓reduceIte] at ht'_eq; rw [f2Dot_xor_right, hh_p, Bool.xor_false] at ht'_eq; exact ht'_eq
          · simp only [hge, ↓reduceIte] at ht'_eq; exact ht'_eq
        · intro g hgG
          have hg'_mem : elim g ∈ G' := List.mem_map_of_mem hgG
          have hg'_eq : f2Dot h (elim g) = false := by rw [hh_low (elim g) (hG'_lt _ hg'_mem)]; exact hh0_G' _ hg'_mem
          dsimp only [elim] at hg'_eq; by_cases hge : 2 ^ r' ≤ g
          · simp only [hge, ↓reduceIte] at hg'_eq; rw [f2Dot_xor_right, hh_p, Bool.xor_false] at hg'_eq; exact hg'_eq
          · simp only [hge, ↓reduceIte] at hg'_eq; exact hg'_eq
      · have hG_low : ∀ g ∈ G, g < 2 ^ r' := fun g hg => Nat.lt_of_not_ge (fun hge => hpiv ⟨g, hg, hge⟩)
        by_cases ht_ge : 2 ^ r' ≤ t
        · refine ⟨2 ^ r', Nat.pow_lt_pow_right (by omega) (by omega), ?_, ?_⟩
          · rw [f2Dot_two_pow, testBit_top_of_lt_succ ht]; simp [ht_ge]
          · intro g hg; rw [f2Dot_two_pow]; exact Nat.testBit_lt_two_pow (hG_low g hg)
        · have ht_low : t < 2 ^ r' := by omega
          rcases (ih G t hG_low ht_low).mp hnot with ⟨h0, hh0_lt, hh0_t, hh0_G⟩
          have hpow : 2 ^ r' < 2 ^ (r' + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
          exact ⟨h0, by omega, hh0_t, hh0_G⟩
    · rintro ⟨h, _, ht_true, hG_false⟩ hsp
      have hf := f2Dot_eq_false_of_inF2Span hG_false hsp; rw [hf] at ht_true; cases ht_true

/-- **Corollary 6 (Card 25 Chiral Mod-4 Confinement from Mother C at `r = 1`)**:
    Mapping odd residues mod 4 into `𝔽₂¹` (`1 ↦ 0, 3 ↦ 1`), avoiding `3 (mod 4)` forces every
    generator into the unique `r = 1` hyperplane `{1 (mod 4)}`! -/
theorem cor_chiral_mod4_from_f2_mother (L : List Nat)
    (hodd : ∀ r ∈ L, r % 2 = 1)
    (hnot3 : ¬ InF2Span (L.map (fun r => if r % 4 == 3 then 1 else 0)) 1) :
    ∀ r ∈ L, r % 4 = 1 := by
  let f := fun r => if r % 4 == 3 then 1 else 0
  have hlt : ∀ g ∈ L.map f, g < 2 ^ 1 := by
    intro g hg; rw [List.mem_map] at hg; rcases hg with ⟨r, _, rfl⟩
    dsimp only [f]; split <;> omega
  rcases (f2_syndrome_avoidance_hyperplane_mother 1 (L.map f) 1 hlt (by decide)).mp hnot3
    with ⟨h, hh_lt, hh1, horth⟩
  have hh_eq : h = 1 := by
    cases h with
    | zero => simp [f2Dot, f2DotAux] at hh1
    | succ h' => simp at hh_lt; omega
  subst hh_eq
  intro r hr
  have h0 := horth (f r) (List.mem_map_of_mem hr)
  dsimp only [f] at h0
  have hrodd := hodd r hr
  cases h3 : (r % 4 == 3) with
  | true => simp [h3, f2Dot, f2DotAux] at h0
  | false =>
    have hne3 : r % 4 ≠ 3 := fun heq => by simp [heq] at h3
    omega

def mod24ToF2 (r : Nat) : Nat :=
  match r % 24 with
  | 1 => 0 | 5 => 1 | 7 => 2 | 11 => 3 | 13 => 4 | 17 => 5 | 19 => 6 | 23 => 7 | _ => 0

def isUnitMod24 (r : Nat) : Bool :=
  let m := r % 24
  m == 1 || m == 5 || m == 7 || m == 11 || m == 13 || m == 17 || m == 19 || m == 23

def inSubgroupH1 (r : Nat) : Bool := let m := r % 24; m == 1 || m == 5 || m == 7 || m == 11
def inSubgroupH2 (r : Nat) : Bool := let m := r % 24; m == 1 || m == 5 || m == 13 || m == 17
def inSubgroupH3 (r : Nat) : Bool := let m := r % 24; m == 1 || m == 7 || m == 13 || m == 19
def inSubgroupH4 (r : Nat) : Bool := let m := r % 24; m == 1 || m == 11 || m == 17 || m == 19

/-- **Corollary 7 (Card 38 Mod-24 Four-Subgroup Confinement from Mother C at `r = 3`)**:
    Instantiating `f2_syndrome_avoidance_hyperplane_mother` at `r = 3, target = 7` (`23 mod 24`)
    directly derives Card 38's four-subgroup confinement! -/
theorem cor_mod24_four_subgroup_from_f2_mother (L : List Nat)
    (hunits : ∀ r ∈ L, isUnitMod24 r = true)
    (hnot7 : ¬ InF2Span (L.map mod24ToF2) 7) :
    (∀ r ∈ L, inSubgroupH1 r = true) ∨ (∀ r ∈ L, inSubgroupH2 r = true) ∨
    (∀ r ∈ L, inSubgroupH3 r = true) ∨ (∀ r ∈ L, inSubgroupH4 r = true) := by
  have hlt : ∀ g ∈ L.map mod24ToF2, g < 2 ^ 3 := by
    intro g hg; rw [List.mem_map] at hg; rcases hg with ⟨r, _, rfl⟩
    unfold mod24ToF2; split <;> omega
  rcases (f2_syndrome_avoidance_hyperplane_mother 3 (L.map mod24ToF2) 7 hlt (by decide)).mp hnot7
    with ⟨h, hh_lt, hh7, horth⟩
  have hmem_check : ∀ m : Nat, m < 24 → isUnitMod24 m = true →
      (f2Dot 4 (mod24ToF2 m) = false → inSubgroupH1 m = true) ∧
      (f2Dot 2 (mod24ToF2 m) = false → inSubgroupH2 m = true) ∧
      (f2Dot 1 (mod24ToF2 m) = false → inSubgroupH3 m = true) ∧
      (f2Dot 7 (mod24ToF2 m) = false → inSubgroupH4 m = true) := by decide
  have hcases : h = 1 ∨ h = 2 ∨ h = 4 ∨ h = 7 := by
    have : ∀ k < 8, f2Dot k 7 = true → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 7 := by decide
    exact this h hh_lt hh7
  have hmod_inv : ∀ r, mod24ToF2 (r % 24) = mod24ToF2 r := fun r => by unfold mod24ToF2; rw [Nat.mod_mod]
  have hu_mod : ∀ r, isUnitMod24 (r % 24) = isUnitMod24 r := fun r => by unfold isUnitMod24; rw [Nat.mod_mod]
  rcases hcases with rfl | rfl | rfl | rfl
  · right; right; left; intro r hr
    have h0 := horth (mod24ToF2 r) (List.mem_map_of_mem hr); rw [← hmod_inv r] at h0
    have h1 := (hmem_check (r % 24) (Nat.mod_lt r (by omega)) (by rw [hu_mod]; exact hunits r hr)).2.2.1 h0
    unfold inSubgroupH3 at h1 ⊢; rw [Nat.mod_mod] at h1; exact h1
  · right; left; intro r hr
    have h0 := horth (mod24ToF2 r) (List.mem_map_of_mem hr); rw [← hmod_inv r] at h0
    have h1 := (hmem_check (r % 24) (Nat.mod_lt r (by omega)) (by rw [hu_mod]; exact hunits r hr)).2.1 h0
    unfold inSubgroupH2 at h1 ⊢; rw [Nat.mod_mod] at h1; exact h1
  · left; intro r hr
    have h0 := horth (mod24ToF2 r) (List.mem_map_of_mem hr); rw [← hmod_inv r] at h0
    have h1 := (hmem_check (r % 24) (Nat.mod_lt r (by omega)) (by rw [hu_mod]; exact hunits r hr)).1 h0
    unfold inSubgroupH1 at h1 ⊢; rw [Nat.mod_mod] at h1; exact h1
  · right; right; right; intro r hr
    have h0 := horth (mod24ToF2 r) (List.mem_map_of_mem hr); rw [← hmod_inv r] at h0
    have h1 := (hmem_check (r % 24) (Nat.mod_lt r (by omega)) (by rw [hu_mod]; exact hunits r hr)).2.2.2 h0
    unfold inSubgroupH4 at h1 ⊢; rw [Nat.mod_mod] at h1; exact h1

/-! ## Section 3: Seven sufficient conditions on a shared context -/

def edgeInd (N p q : Nat) : Nat :=
  if (N - p) % q == 0 then 1 else 0

def inFlux (N : Nat) (A : List Nat) (q : Nat) : Nat :=
  sumN A (fun p => edgeInd N p q)

def totalFlux (N : Nat) (A B : List Nat) : Nat :=
  sumN B (fun q => inFlux N A q)

/-- Shared arithmetic context for a SINGLE even target `N`. -/
structure SharedTargetContext (N : Nat) where
  hNeven : N % 2 = 0
  P_N : List Nat
  H_shell : List Nat
  W_win : List Nat
  C_small : List Nat
  B_tiny : List Nat
  C_rough : List Nat
  R_cof : List Nat
  out_ngb : Nat → List Nat
  d_lo : Nat
  H_bound : Nat
  hP_ne : P_N ≠ []
  hP_in : ∀ p ∈ P_N, InPN N p
  hH_sub : ∀ p ∈ H_shell, p ∈ P_N
  hW_sub : ∀ p ∈ W_win, p ∈ P_N
  hW_nodup : W_win.Nodup
  hW_range : ∀ p ∈ W_win, 2 ≤ N - p ∧ N - p ≤ H_bound
  hW_rough : ∀ p ∈ W_win, ∀ q : Nat, IsPrime q → q ∣ (N - p) → d_lo < q
  hSmall_complete : ∀ q : Nat, IsPrime q → q % 2 = 1 → q * q ≤ N → q ∈ C_small
  hTiny_complete : ∀ q : Nat, IsPrime q → d_lo < q → q * q ≤ H_bound → q ∈ B_tiny
  hRough_sub : ∀ p ∈ W_win, ¬ IsPrime (N - p) → (N - p) ∈ C_rough
  hCof_nodup : R_cof.Nodup
  hCof_complete : ∀ p ∈ W_win, ¬ IsPrime (N - p) →
    ∃ q ∈ B_tiny, q ∣ (N - p) ∧ (N - p) / q ∈ R_cof
  hOut_closed : ∀ p ∈ P_N, ∀ q ∈ out_ngb p, q ∈ P_N

def Regime1_HighEnergyFlux {N : Nat} (ctx : SharedTargetContext N) : Prop :=
  totalFlux N ctx.H_shell ctx.C_small < ctx.H_shell.length

def Regime2_TinyBandLinearFlux {N : Nat} (ctx : SharedTargetContext N) : Prop :=
  totalFlux N ctx.W_win ctx.B_tiny < ctx.W_win.length

def Regime3_SpectralGap {N : Nat} (ctx : SharedTargetContext N) : Prop :=
  ∃ v : Nat → Nat, ∀ p ∈ ctx.P_N, ¬ IsPrime (N - p) →
    sumN (ctx.out_ngb p) v < (ctx.out_ngb p).length * v p

def Regime4_LegendreTomography {N : Nat} (ctx : SharedTargetContext N) : Prop :=
  ∃ p ∈ ctx.W_win, ∀ q ∈ ctx.B_tiny,
    p ^ ((q - 1) / 2) % q ≠ N ^ ((q - 1) / 2) % q

def Regime5_RoughCompositeOverflow {N : Nat} (ctx : SharedTargetContext N) : Prop :=
  ctx.C_rough.length < ctx.W_win.length

/-- **Regime 6 (Fusing Card 29 + Card 34 Reiman Bipartite Incidence Bound)**:
    If the observable factor–cofactor bipartite graph `windowFactorAdj N W_win` on `B_tiny × R_cof`
    has cofactor pair-codegree `≤ t` (`t = 1` when `C₄`-free) and
      `|B_tiny| ≤ |W_win|` with `|B_tiny| * (|W_win| + t * |R_cof| * (|R_cof| - 1)) < |W_win|²`,
    then composite factorizations cannot cover `W_win` even when `|C_rough| ≥ |W_win|`! -/
def Regime6_ReimanFactorCofactorOverflow {N : Nat} (ctx : SharedTargetContext N) : Prop :=
  ∃ t : Nat,
    (∀ r1 ∈ ctx.R_cof, ∀ r2 ∈ ctx.R_cof, r1 ≠ r2 →
      codegC (windowFactorAdj N ctx.W_win) ctx.B_tiny r1 r2 ≤ t) ∧
    ctx.B_tiny.length ≤ ctx.W_win.length ∧
    ctx.B_tiny.length * (ctx.W_win.length + t * (ctx.R_cof.length * (ctx.R_cof.length - 1))) <
      ctx.W_win.length * ctx.W_win.length

/-- **Regime 7 (Fusing Card 37 Euler–Betti Linear Cavity × Card 40 Automatic 2-Core Evaporation)**:
    If the observable bipartite edge set `windowFactorEdges N W_win B_tiny R_cof` decomposes
    into an acyclic spanning forest `E_forest` (certified EITHER by a `RootedForestOrientation`
    from Card 37 OR by zero-witness computable 2-core evaporation `twoCoreIter k E_forest = []`
    from Card 40!) plus feedback edges `E_cycle` (cyclomatic rank `β₁`), and
      `|B_tiny| + |R_cof| + |E_cycle| ≤ |W_win|`,
    then composite factorizations cannot cover `W_win` — strictly beating Regime 6 (`O(|B|^{1/2}|R|)`)
    in the sparse acyclic / low-`β₁` hydrogen-bond lattice regime! -/
def Regime7_EulerBettiLinearCavity {N : Nat} (ctx : SharedTargetContext N) : Prop :=
  ctx.B_tiny.Nodup ∧
  (ctx.B_tiny ≠ [] ∨ ctx.R_cof ≠ []) ∧
  ∃ (E_forest E_cycle : List (Nat × Nat)),
    (∀ e ∈ windowFactorEdges N ctx.W_win ctx.B_tiny ctx.R_cof, e ∈ E_forest ∨ e ∈ E_cycle) ∧
    (Nonempty (RootedForestOrientation ctx.B_tiny ctx.R_cof E_forest) ∨
     (E_forest.Nodup ∧ (∀ e ∈ E_forest, e.1 ∈ ctx.B_tiny ∧ e.2 ∈ ctx.R_cof) ∧
      ∃ k : Nat, twoCoreIter k E_forest = [])) ∧
    ctx.B_tiny.length + ctx.R_cof.length + E_cycle.length ≤ ctx.W_win.length

theorem map_sub_nodup (N : Nat) :
    ∀ (W : List Nat), W.Nodup → (∀ p ∈ W, p ≤ N) → (W.map (fun p => N - p)).Nodup := by
  intro W hnod hle
  induction W with
  | nil => simp
  | cons x xs ih =>
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnod).1
    have hxs_nod : xs.Nodup := (List.nodup_cons.mp hnod).2
    have hx_le : x ≤ N := hle x List.mem_cons_self
    have hxs_le : ∀ p ∈ xs, p ≤ N := fun p hp => hle p (List.mem_cons_of_mem x hp)
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs_nod hxs_le⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy_xs, hy_eq⟩
    have hy_le : y ≤ N := hxs_le y hy_xs
    have hxy : x = y := by omega
    exact hx_not (hxy ▸ hy_xs)

/-- Shared injection lemma for Regimes 6 & 7: under `hNoGB`, every `p ∈ W_win` maps to a
    distinct product `q * r = N - p` in `B_tiny × R_cof`, forcing `|W_win| ≤ totalEdges`. -/
private theorem window_len_le_totalEdges_of_noGB (N : Nat) (ctx : SharedTargetContext N)
    (hNoGB : ∀ p ∈ ctx.P_N, ¬ IsPrime (N - p)) :
    ctx.W_win.length ≤ totalEdges (windowFactorAdj N ctx.W_win) ctx.B_tiny ctx.R_cof := by
  let adj := windowFactorAdj N ctx.W_win
  have hpt_le : ∀ q r : Nat,
      sumN ctx.W_win (fun p => if q * r == N - p then 1 else 0) ≤ adj01 adj q r := by
    intro q r
    have hle_any : ∀ (L : List Nat), L.Nodup → (∀ p ∈ L, p ≤ N) →
        sumN L (fun p => if q * r == N - p then 1 else 0) ≤
          (if L.any (fun p => q * r == N - p) then 1 else 0) := by
      intro L hnodL hleN
      induction L with
      | nil => simp [sumN]
      | cons x xs ih =>
        have hx_not : x ∉ xs := (List.nodup_cons.mp hnodL).1
        have hxs_nod : xs.Nodup := (List.nodup_cons.mp hnodL).2
        have hx_le : x ≤ N := hleN x List.mem_cons_self
        have hxs_le : ∀ p ∈ xs, p ≤ N := fun p hp => hleN p (List.mem_cons_of_mem x hp)
        change (if q * r == N - x then 1 else 0) +
            sumN xs (fun p => if q * r == N - p then 1 else 0) ≤
          (if ((q * r == N - x) || xs.any (fun p => q * r == N - p)) then 1 else 0)
        cases hqx : (q * r == N - x) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, Nat.zero_add]
          exact ih hxs_nod hxs_le
        | true =>
          have hqr_eq : q * r = N - x := Nat.eq_of_beq_eq_true hqx
          have htail0 : sumN xs (fun p => if q * r == N - p then 1 else 0) = 0 := by
            clear ih hxs_nod hnodL hleN
            induction xs with
            | nil => rfl
            | cons y ys ihy =>
              have hy_le : y ≤ N := hxs_le y List.mem_cons_self
              have hne_qr : q * r ≠ N - y := by
                intro heq
                have hxy : x = y := by omega
                exact hx_not (hxy ▸ List.mem_cons_self)
              change (if q * r == N - y then 1 else 0) + _ = 0
              rw [beq_false_of_ne hne_qr]
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact ihy (fun hm => hx_not (List.mem_cons_of_mem y hm))
                (fun p hp => hxs_le p (List.mem_cons_of_mem y hp))
          rw [htail0]; simp
    exact hle_any ctx.W_win ctx.hW_nodup
      (fun p hp => by have h := (ctx.hP_in p (ctx.hW_sub p hp)).2.2.2; omega)
  have h1 : ctx.W_win.length = sumN ctx.W_win (fun _ => 1) := by rw [sumN_const]; omega
  have h2 : sumN ctx.W_win (fun _ => 1) ≤
      sumN ctx.W_win (fun p => sumN ctx.B_tiny (fun q =>
        sumN ctx.R_cof (fun r => if q * r == N - p then 1 else 0))) := by
    apply sumN_le_sumN
    intro p hpW
    rcases ctx.hCof_complete p hpW (hNoGB p (ctx.hW_sub p hpW)) with
      ⟨q, hqB, hqdvd, hrCof⟩
    apply sumN_pos_of_mem hqB
    apply sumN_pos_of_mem hrCof
    have hmul_eq : q * ((N - p) / q) = N - p := Nat.mul_div_cancel' hqdvd
    rw [beq_true_of_eq hmul_eq]; simp
  have hswap : sumN ctx.W_win (fun p => sumN ctx.B_tiny (fun q =>
        sumN ctx.R_cof (fun r => if q * r == N - p then 1 else 0))) =
      sumN ctx.B_tiny (fun q => sumN ctx.R_cof (fun r =>
        sumN ctx.W_win (fun p => if q * r == N - p then 1 else 0))) := by
    rw [sumN_swap ctx.W_win ctx.B_tiny]
    have haux : ∀ L : List Nat,
        sumN L (fun q => sumN ctx.W_win (fun p => sumN ctx.R_cof (fun r => if q * r == N - p then 1 else 0))) =
          sumN L (fun q => sumN ctx.R_cof (fun r => sumN ctx.W_win (fun p => if q * r == N - p then 1 else 0))) := by
      intro L; induction L with
      | nil => rfl
      | cons q qs ih =>
        change sumN ctx.W_win _ + _ = sumN ctx.R_cof _ + _
        rw [sumN_swap ctx.W_win ctx.R_cof, ih]
    exact haux ctx.B_tiny
  have h3 : sumN ctx.B_tiny (fun q => sumN ctx.R_cof (fun r =>
        sumN ctx.W_win (fun p => if q * r == N - p then 1 else 0))) ≤
      totalEdges adj ctx.B_tiny ctx.R_cof := by
    unfold totalEdges degB
    apply sumN_le_sumN; intro q _
    apply sumN_le_sumN; intro r _
    exact hpt_le q r
  dsimp only [adj] at h3
  omega

/-- Each listed condition suffices under the hypotheses of the shared context. -/
theorem nonergodic_grand_covering_master (N : Nat) (ctx : SharedTargetContext N)
    (hCover : Regime1_HighEnergyFlux ctx ∨
              Regime2_TinyBandLinearFlux ctx ∨
              Regime3_SpectralGap ctx ∨
              Regime4_LegendreTomography ctx ∨
              Regime5_RoughCompositeOverflow ctx ∨
              Regime6_ReimanFactorCofactorOverflow ctx ∨
              Regime7_EulerBettiLinearCavity ctx) :
    ∃ p ∈ ctx.P_N, IsPrime (N - p) := by
  apply Classical.byContradiction
  intro hno
  have hNoGB : ∀ p ∈ ctx.P_N, ¬ IsPrime (N - p) := fun p hp hpr => hno ⟨p, hp, hpr⟩
  rcases hCover with hR1 | hR2 | hR3 | hR4 | hR5 | hR6 | hR7
  · -- Regime 1: High-Energy Flux Deficit
    have hlb : ctx.H_shell.length ≤ totalFlux N ctx.H_shell ctx.C_small := by
      unfold totalFlux inFlux
      rw [← sumN_swap ctx.H_shell ctx.C_small (fun p q => edgeInd N p q)]
      have h1 : ctx.H_shell.length = sumN ctx.H_shell (fun _ => 1) := by rw [sumN_const]; omega
      rw [h1]
      apply sumN_le_sumN
      intro p hpH
      have hpP := ctx.hH_sub p hpH
      have hp_in := ctx.hP_in p hpP
      have hNp2 : 2 ≤ N - p := by have h1 := hp_in.2.2.1; have h2 := hp_in.2.2.2; omega
      have hNp_odd : (N - p) % 2 = 1 := by
        have hNe := ctx.hNeven; have hpo := hp_in.2.1; have hle := hp_in.2.2.2; omega
      rcases exists_small_prime_factor_of_composite (N - p) hNp2 (hNoGB p hpP) with
        ⟨q, hq, hqdvd, hqq⟩
      have hq_odd : q % 2 = 1 := by
        rcases hqdvd with ⟨k, hk⟩
        have hmod : (N - p) % 2 = (q % 2 * (k % 2)) % 2 := by rw [hk, Nat.mul_mod]
        have hq2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
        rcases hq2 with h0 | h1'
        · rw [h0] at hmod; simp at hmod; omega
        · exact h1'
      have hq_mem := ctx.hSmall_complete q hq hq_odd (by omega)
      apply sumN_pos_of_mem hq_mem
      simp [edgeInd, Nat.mod_eq_zero_of_dvd hqdvd]
    unfold Regime1_HighEnergyFlux at hR1
    omega
  · -- Regime 2: Tiny-Band Purely Linear Flux
    have hlb : ctx.W_win.length ≤ totalFlux N ctx.W_win ctx.B_tiny := by
      unfold totalFlux inFlux
      rw [← sumN_swap ctx.W_win ctx.B_tiny (fun p q => edgeInd N p q)]
      have h1 : ctx.W_win.length = sumN ctx.W_win (fun _ => 1) := by rw [sumN_const]; omega
      rw [h1]
      apply sumN_le_sumN
      intro p hpW
      have hrange := ctx.hW_range p hpW
      rcases exists_small_prime_factor_of_composite (N - p) hrange.1
          (hNoGB p (ctx.hW_sub p hpW)) with ⟨q, hq, hqdvd, hqq⟩
      have hq_gt := ctx.hW_rough p hpW q hq hqdvd
      have hq_mem := ctx.hTiny_complete q hq hq_gt (by omega)
      apply sumN_pos_of_mem hq_mem
      simp [edgeInd, Nat.mod_eq_zero_of_dvd hqdvd]
    unfold Regime2_TinyBandLinearFlux at hR2
    omega
  · -- Regime 3: Collatz-Wielandt Spectral Gap
    rcases hR3 with ⟨v, hv⟩
    rcases exists_min_on_list ctx.P_N v ctx.hP_ne with ⟨pmin, hpmin, hmin_le⟩
    have hpin : (ctx.out_ngb pmin).length * v pmin ≤ sumN (ctx.out_ngb pmin) v :=
      sumN_ge_mul_min (ctx.out_ngb pmin) v (v pmin)
        (fun q hq => hmin_le q (ctx.hOut_closed pmin hpmin q hq))
    have hlt := hv pmin hpmin (hNoGB pmin hpmin)
    omega
  · -- Regime 4: Legendre-Isotope Zero-Division Tomography
    rcases hR4 with ⟨p, hpW, hmismatch⟩
    have hpP := ctx.hW_sub p hpW
    have hp_le : p ≤ N := by have h := (ctx.hP_in p hpP).2.2.2; omega
    have hrange := ctx.hW_range p hpW
    rcases exists_small_prime_factor_of_composite (N - p) hrange.1 (hNoGB p hpP) with
      ⟨q, hq, hqdvd, hqq⟩
    have hq_gt := ctx.hW_rough p hpW q hq hqdvd
    have hq_mem := ctx.hTiny_complete q hq hq_gt (by omega)
    exact hmismatch q hq_mem (legendre_isotope_match N p q hp_le hqdvd)
  · -- Regime 5: Sum-Product Rough-Composite Overflow
    unfold Regime5_RoughCompositeOverflow at hR5
    let A := ctx.W_win.map (fun p => N - p)
    have hA_nodup : A.Nodup := map_sub_nodup N ctx.W_win ctx.hW_nodup
      (fun p hp => by have h := (ctx.hP_in p (ctx.hW_sub p hp)).2.2.2; omega)
    have hA_len : A.length = ctx.W_win.length := List.length_map _
    rcases exists_mem_not_mem_of_lt_length A ctx.C_rough hA_nodup (by omega) with
      ⟨a, haA, haNotC⟩
    rw [List.mem_map] at haA
    rcases haA with ⟨p, hpW, rfl⟩
    exact haNotC (ctx.hRough_sub p hpW (hNoGB p (ctx.hW_sub p hpW)))
  · -- Regime 6: Reiman Factor–Cofactor Bipartite Incidence Overflow (Card 29 × Card 34)
    rcases hR6 with ⟨t, hk2t, hBW, hstrict⟩
    let adj := windowFactorAdj N ctx.W_win
    let R := totalEdges adj ctx.B_tiny ctx.R_cof
    have hW_le_R : ctx.W_win.length ≤ R := window_len_le_totalEdges_of_noGB N ctx hNoGB
    have hreiman : R * R ≤
        ctx.B_tiny.length * (R + t * (ctx.R_cof.length * (ctx.R_cof.length - 1))) :=
      cor_reiman_k2t_upper_bound adj ctx.B_tiny ctx.R_cof t ctx.hCof_nodup hk2t
    let B := ctx.B_tiny.length
    let W := ctx.W_win.length
    let K := t * (ctx.R_cof.length * (ctx.R_cof.length - 1))
    change B * (W + K) < W * W at hstrict
    change R * R ≤ B * (R + K) at hreiman
    have hBR : B ≤ R := Nat.le_trans hBW hW_le_R
    have hmono : W * (W - B) ≤ R * (R - B) :=
      Nat.mul_le_mul hW_le_R (by omega)
    have hW_split : W * W = W * B + W * (W - B) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hBW]
    have hR_split : R * R = R * B + R * (R - B) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hBR]
    have hBW_add : B * (W + K) = W * B + B * K := by
      rw [Nat.mul_add, Nat.mul_comm B W]
    have hBR_add : B * (R + K) = R * B + B * K := by
      rw [Nat.mul_add, Nat.mul_comm B R]
    omega
  · -- Regime 7: Euler–Betti / 2-Core Linear Cavity Overflow (Card 37 × Card 40)
    rcases hR7 with ⟨hnodB, hneBR, E_forest, E_cycle, hcov, hacyc, hlin⟩
    have hW_le_R : ctx.W_win.length ≤ totalEdges (windowFactorAdj N ctx.W_win) ctx.B_tiny ctx.R_cof :=
      window_len_le_totalEdges_of_noGB N ctx hNoGB
    let E := windowFactorEdges N ctx.W_win ctx.B_tiny ctx.R_cof
    have hE_len : E.length = totalEdges (windowFactorAdj N ctx.W_win) ctx.B_tiny ctx.R_cof :=
      windowFactorEdges_length N ctx.W_win ctx.B_tiny ctx.R_cof
    have hE_nod : E.Nodup :=
      windowFactorEdges_nodup N ctx.W_win ctx.B_tiny ctx.R_cof hnodB ctx.hCof_nodup
    have hE_sub : E.length ≤ (E_forest ++ E_cycle).length := by
      apply nodup_subset_len_le E (E_forest ++ E_cycle) hE_nod
      intro e he
      exact List.mem_append.mpr (hcov e he)
    rw [List.length_append] at hE_sub
    have hfor_cap : E_forest.length + 1 ≤ ctx.B_tiny.length + ctx.R_cof.length := by
      rcases hacyc with ⟨ori⟩ | ⟨hnodF, hvalF, k, hempty⟩
      · rcases ori with ⟨ori'⟩
        exact rooted_forest_edge_cap ctx.B_tiny ctx.R_cof E_forest hnodB ctx.hCof_nodup hneBR ori'
      · exact twoCore_empty_implies_edges_lt_vertices k ctx.B_tiny ctx.R_cof E_forest
          hnodB ctx.hCof_nodup hnodF hneBR hvalF hempty
    omega

/-- Necessary conditions for the absence of a prime complement in this list. -/
theorem grand_joint_uncovered_sliver (N : Nat) (ctx : SharedTargetContext N)
    (hCounter : ∀ p ∈ ctx.P_N, ¬ IsPrime (N - p)) :
    ¬ Regime1_HighEnergyFlux ctx ∧
    ¬ Regime2_TinyBandLinearFlux ctx ∧
    ¬ Regime3_SpectralGap ctx ∧
    ¬ Regime4_LegendreTomography ctx ∧
    ¬ Regime5_RoughCompositeOverflow ctx ∧
    ¬ Regime6_ReimanFactorCofactorOverflow ctx ∧
    ¬ Regime7_EulerBettiLinearCavity ctx := by
  have hno : ¬ ∃ p ∈ ctx.P_N, IsPrime (N - p) := fun ⟨p, hp, hpr⟩ => hCounter p hp hpr
  simpa only [not_or] using mt (nonergodic_grand_covering_master N ctx) hno

/-! ## Section 4: Examples -/

def powMod (base exp m : Nat) : Nat :=
  match exp with
  | 0 => 1 % m
  | e + 1 => (base * powMod base e m) % m

def isRough5 (m : Nat) : Bool :=
  (m % 2 != 0) && (m % 3 != 0) && (m % 5 != 0)

def oddPrimesUpTo (M : Nat) : List Nat :=
  (List.range (M + 1)).filter (fun p => isPrimeBool p && (p % 2 == 1) && (3 ≤ p))

/-- Numerical checks for R1 at 100 and R2, R4 and R5 at 1000 on separate lists. -/
theorem grand_master_multi_regime_witness :
    let H100 := (oddPrimesUpTo 97).filter (fun p => 3 * p > 100)
    let W1000 := (List.range 201).map (fun i => 785 + i) |>.filter
      (fun p => isPrimeBool p && isRough5 (1000 - p))
    let Cbi1000 := (List.range 201).map (fun i => 15 + i) |>.filter
      (fun m => !isPrimeBool m && isRough5 m && isRough5 (1000 - m))
    let B1000 := [7, 11, 13]
    (H100.length == 14 && W1000.length == 17 && W1000.contains 863 &&
     totalFlux 100 H100 [3, 5, 7] == 9 && totalFlux 100 H100 [3, 5, 7] < H100.length &&
     totalFlux 1000 W1000 B1000 == 5 && totalFlux 1000 W1000 B1000 < W1000.length &&
     B1000.all (fun q => powMod 863 ((q - 1) / 2) q != powMod 1000 ((q - 1) / 2) q) &&
     isPrimeBool (1000 - 863) &&
     Cbi1000.length == 6 && Cbi1000.length < W1000.length) = true := by
  decide

-- Check actual context fields as well as the individual numerical tests.
private theorem prime_of_divisor_check (n : Nat) (hn : 2 ≤ n)
    (h : ∀ d ∈ List.range (n + 1), d ∣ n → d = 1 ∨ d = n) : IsPrime n := by
  refine ⟨hn, fun d hd => h d (List.mem_range.mpr ?_) hd⟩
  exact Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd)

/-- All seven conditions can hold simultaneously on one `SharedTargetContext 14`
    (`P_N = [3, 5, 7, 11]`, `W_win = [3, 7, 11]`, `H_shell = [7, 11]`, `B_tiny = [3]`). -/
theorem seven_conditions_at_14 : ∃ ctx : SharedTargetContext 14,
    Regime1_HighEnergyFlux ctx ∧ Regime2_TinyBandLinearFlux ctx ∧
    Regime3_SpectralGap ctx ∧ Regime4_LegendreTomography ctx ∧
    Regime5_RoughCompositeOverflow ctx ∧
    Regime6_ReimanFactorCofactorOverflow ctx ∧
    Regime7_EulerBettiLinearCavity ctx := by
  have h3 := prime_of_divisor_check 3 (by decide) (by decide)
  have h5 := prime_of_divisor_check 5 (by decide) (by decide)
  have h7 := prime_of_divisor_check 7 (by decide) (by decide)
  have h11 := prime_of_divisor_check 11 (by decide) (by decide)
  have small (q : Nat) (hq : q * q ≤ 14) : q < 4 := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul h h
    omega
  let ctx : SharedTargetContext 14 := {
    hNeven := rfl, P_N := [3, 5, 7, 11], H_shell := [7, 11], W_win := [3, 7, 11]
    C_small := [3], B_tiny := [3], C_rough := [], R_cof := []
    out_ngb := fun p => if p = 5 then [3] else []
    d_lo := 2, H_bound := 11
    hP_ne := by decide
    hP_in := by
      intro p hp
      simp at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨h3, by decide⟩
      · exact ⟨h5, by decide⟩
      · exact ⟨h7, by decide⟩
      · exact ⟨h11, by decide⟩
    hH_sub := by decide
    hW_sub := by decide
    hW_nodup := by decide
    hW_range := by decide
    hW_rough := by
      intro p hp q hq hd
      simp at hp
      rcases hp with rfl | rfl | rfl
      · have := h11.2 q hd; have := hq.1; omega
      · have := h7.2 q hd; have := hq.1; omega
      · have := h3.2 q hd; have := hq.1; omega
    hSmall_complete := by
      intro q hq _ hsq
      have := small q hsq
      have := hq.1
      simp; omega
    hTiny_complete := by
      intro q _ hlo hsq
      have := small q (by omega)
      simp; omega
    hRough_sub := by
      intro p hp hcomp
      simp at hp
      rcases hp with rfl | rfl | rfl
      · exact (hcomp h11).elim
      · exact (hcomp h7).elim
      · exact (hcomp h3).elim
    hCof_nodup := by decide
    hCof_complete := by
      intro p hp hcomp
      simp at hp
      rcases hp with rfl | rfl | rfl
      · exact (hcomp h11).elim
      · exact (hcomp h7).elim
      · exact (hcomp h3).elim
    hOut_closed := by decide }
  refine ⟨ctx, ?_, ?_, ⟨id, ?_⟩, ⟨7, ?_, ?_⟩, ?_, ⟨1, ?_, ?_, ?_⟩, ?_⟩
  · exact (by decide : totalFlux 14 [7, 11] [3] < [7, 11].length)
  · exact (by decide : totalFlux 14 [3, 7, 11] [3] < [3, 7, 11].length)
  · intro p hp hc
    change p ∈ [3, 5, 7, 11] at hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (hc h11).elim
    · exact (by decide : sumN [3] id < [3].length * id 5)
    · exact (hc h7).elim
    · exact (hc h3).elim
  · exact List.mem_cons_of_mem 3 List.mem_cons_self
  · exact (by decide : ∀ q ∈ [3], 7 ^ ((q - 1) / 2) % q ≠ 14 ^ ((q - 1) / 2) % q)
  · exact (by decide : ([] : List Nat).length < [3, 7, 11].length)
  · intro r1 hr1; cases hr1
  · exact (by decide : [3].length ≤ [3, 7, 11].length)
  · exact (by decide : [3].length * ([3, 7, 11].length + 1 * (0 * (0 - 1))) <
      [3, 7, 11].length * [3, 7, 11].length)
  · refine ⟨(by decide : [3].Nodup), Or.inl (by decide : [3] ≠ []), [], [], ?_,
      Or.inr ⟨(by decide : ([] : List (Nat × Nat)).Nodup),
        (by intro e he; cases he), ⟨0, rfl⟩⟩,
      (by decide : [3].length + ([] : List Nat).length + ([] : List (Nat × Nat)).length ≤
        [3, 7, 11].length)⟩
    intro e he
    have hedge : windowFactorEdges 14 [3, 7, 11] [3] [] = [] := by decide
    change e ∈ windowFactorEdges 14 [3, 7, 11] [3] [] at he
    rw [hedge] at he; cases he

/-- **Strict Regime Separation Certificate (`regime6_beats_regime5_at_140`)**:
    Constructs a complete `SharedTargetContext 140` (`d_lo = 2, H_bound = 25`,
    `W_win = [127, 131, 137]` containing composite complement `140 - 131 = 9 = 3 * 3`,
    `C_rough = [9, 15, 21, 25]` of length `4 > 3 = |W_win|`) where **`Regime5` provably fails**,
    yet **`Regime6` (`2 * (3 + 0) = 6 < 9 = 3²`) provably succeeds** and forces a prime complement! -/
private theorem prime_of_sqrt_check (n s : Nat) (hn : 2 ≤ n) (hs : n < (s + 1) * (s + 1))
    (h : ∀ d ∈ List.range (s + 1), 2 ≤ d → n % d ≠ 0) : IsPrime n := by
  apply Classical.byContradiction
  intro hcomp
  rcases exists_small_prime_factor_of_composite n hn hcomp with ⟨q, hq, hqd, hqq⟩
  have hq_le : q ≤ s := by
    apply Classical.byContradiction
    intro hgt
    have hmul : (s + 1) * (s + 1) ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
    omega
  exact h q (List.mem_range.mpr (by omega)) hq.1 (Nat.mod_eq_zero_of_dvd hqd)

theorem regime6_beats_regime5_at_140 : ∃ ctx : SharedTargetContext 140,
    ¬ Regime5_RoughCompositeOverflow ctx ∧
    Regime6_ReimanFactorCofactorOverflow ctx ∧
    (∃ p ∈ ctx.P_N, IsPrime (140 - p)) := by
  have h3 := prime_of_divisor_check 3 (by decide) (by decide)
  have h13 := prime_of_divisor_check 13 (by decide) (by decide)
  have h127 := prime_of_sqrt_check 127 11 (by decide) (by decide) (by decide)
  have h131 := prime_of_sqrt_check 131 11 (by decide) (by decide) (by decide)
  have h137 := prime_of_sqrt_check 137 11 (by decide) (by decide) (by decide)
  have small140 (q : Nat) (hq : q * q ≤ 140) : q < 12 := by
    apply Nat.lt_of_not_ge; intro h; have := Nat.mul_le_mul h h; omega
  have small25 (q : Nat) (hq : q * q ≤ 25) : q < 6 := by
    apply Nat.lt_of_not_ge; intro h; have := Nat.mul_le_mul h h; omega
  let ctx : SharedTargetContext 140 := {
    hNeven := rfl
    P_N := [3, 127, 131, 137]
    H_shell := [127, 131, 137]
    W_win := [127, 131, 137]
    C_small := [3, 5, 7, 11]
    B_tiny := [3, 5]
    C_rough := [9, 15, 21, 25]
    R_cof := [3, 5, 7]
    out_ngb := fun p => if p = 131 then [3] else []
    d_lo := 2, H_bound := 25
    hP_ne := by decide
    hP_in := by
      intro p hp; simp at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨h3, by decide⟩
      · exact ⟨h127, by decide⟩
      · exact ⟨h131, by decide⟩
      · exact ⟨h137, by decide⟩
    hH_sub := by decide
    hW_sub := by decide
    hW_nodup := by decide
    hW_range := by decide
    hW_rough := by
      intro p hp q hq hd; simp at hp
      rcases hp with rfl | rfl | rfl
      · have := h13.2 q hd; have := hq.1; omega
      · have hle : q ≤ 9 := Nat.le_of_dvd (by omega) hd
        have hne2 : q ≠ 2 := by intro h2; rw [h2] at hd; rcases hd with ⟨k, hk⟩; omega
        have := hq.1; omega
      · have := h3.2 q hd; have := hq.1; omega
    hSmall_complete := by
      intro q hq hodd hsq
      have hlt := small140 q hsq
      have hge := hq.1
      have hne9 : q ≠ 9 := by
        intro h9; rw [h9] at hq
        rcases hq.2 3 ⟨3, rfl⟩ with h | h <;> omega
      simp; omega
    hTiny_complete := by
      intro q hq hlo hsq
      have hlt := small25 q hsq
      have hne4 : q ≠ 4 := by
        intro h4; rw [h4] at hq
        rcases hq.2 2 ⟨2, rfl⟩ with h | h <;> omega
      simp; omega
    hRough_sub := by
      intro p hp hcomp; simp at hp
      rcases hp with rfl | rfl | rfl
      · exact (hcomp h13).elim
      · simp
      · exact (hcomp h3).elim
    hCof_nodup := by decide
    hCof_complete := by
      intro p hp hcomp; simp at hp
      rcases hp with rfl | rfl | rfl
      · exact (hcomp h13).elim
      · refine ⟨3, by simp, ⟨3, rfl⟩, by simp⟩
      · exact (hcomp h3).elim
    hOut_closed := by decide }
  have hnot5 : ¬ Regime5_RoughCompositeOverflow ctx :=
    (by decide : ¬ ([9, 15, 21, 25].length < [127, 131, 137].length))
  have hreg6 : Regime6_ReimanFactorCofactorOverflow ctx := by
    refine ⟨0, ?_,
      (by decide : [3, 5].length ≤ [127, 131, 137].length),
      (by decide : [3, 5].length * ([127, 131, 137].length + 0 * ([3, 5, 7].length * ([3, 5, 7].length - 1))) <
        [127, 131, 137].length * [127, 131, 137].length)⟩
    intro r1 hr1 r2 hr2 hne
    exact (by decide : ∀ a ∈ [3, 5, 7], ∀ b ∈ [3, 5, 7], a ≠ b →
      codegC (windowFactorAdj 140 [127, 131, 137]) [3, 5] a b ≤ 0) r1 hr1 r2 hr2 hne
  exact ⟨ctx, hnot5, hreg6,
    nonergodic_grand_covering_master 140 ctx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hreg6))))))⟩

/-- **Strict Regime-7 Separation Certificate (`regime7_beats_regime5_and_regime6_at_110`)**:
    Constructs a complete `SharedTargetContext 110` (`d_lo = 2, H_bound = 35`,
    `W_win = [79, 89, 97, 101, 103, 107]` containing composite complements `110 - 101 = 9 = 3 * 3`
    and `110 - 89 = 21 = 3 * 7`, `B_tiny = [3, 5]`, `R_cof = [3, 5, 7, 11]`,
    `C_rough = [9, 15, 21, 25, 27, 33]`) where:
    - **`Regime5` provably fails** (`|C_rough| = 6 ≥ 6 = |W_win|`),
    - **`Regime6` provably fails** (`codegC(3, 7) = 1` forces `t ≥ 1`, so
      `2 * (6 + t * 12) ≥ 36 = 6²`),
    - **`Regime7` provably succeeds** (the observable bipartite edge list `[(3, 3), (3, 7)]` is
      an acyclic rooted forest with `β₁ = 0`, and `|B_tiny| + |R_cof| + 0 = 6 ≤ 6 = |W_win|`)
      and extracts a Goldbach prime complement! -/
theorem regime7_beats_regime5_and_regime6_at_110 : ∃ ctx : SharedTargetContext 110,
    ¬ Regime5_RoughCompositeOverflow ctx ∧
    ¬ Regime6_ReimanFactorCofactorOverflow ctx ∧
    Regime7_EulerBettiLinearCavity ctx ∧
    (∃ p ∈ ctx.P_N, IsPrime (110 - p)) := by
  have h3 := prime_of_divisor_check 3 (by decide) (by decide)
  have h7 := prime_of_divisor_check 7 (by decide) (by decide)
  have h13 := prime_of_divisor_check 13 (by decide) (by decide)
  have h31 := prime_of_sqrt_check 31 6 (by decide) (by decide) (by decide)
  have h79 := prime_of_sqrt_check 79 9 (by decide) (by decide) (by decide)
  have h89 := prime_of_sqrt_check 89 9 (by decide) (by decide) (by decide)
  have h97 := prime_of_sqrt_check 97 10 (by decide) (by decide) (by decide)
  have h101 := prime_of_sqrt_check 101 10 (by decide) (by decide) (by decide)
  have h103 := prime_of_sqrt_check 103 10 (by decide) (by decide) (by decide)
  have h107 := prime_of_sqrt_check 107 10 (by decide) (by decide) (by decide)
  have small110 (q : Nat) (hq : q * q ≤ 110) : q < 11 := by
    apply Nat.lt_of_not_ge; intro h; have := Nat.mul_le_mul h h; omega
  have small35 (q : Nat) (hq : q * q ≤ 35) : q < 6 := by
    apply Nat.lt_of_not_ge; intro h; have := Nat.mul_le_mul h h; omega
  let ctx : SharedTargetContext 110 := {
    hNeven := rfl
    P_N := [3, 79, 89, 97, 101, 103, 107]
    H_shell := [79, 89, 97, 101, 103, 107]
    W_win := [79, 89, 97, 101, 103, 107]
    C_small := [3, 5, 7]
    B_tiny := [3, 5]
    C_rough := [9, 15, 21, 25, 27, 33]
    R_cof := [3, 5, 7, 11]
    out_ngb := fun p => if p = 89 ∨ p = 101 then [3] else []
    d_lo := 2, H_bound := 35
    hP_ne := by decide
    hP_in := by
      intro p hp; simp at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨h3, by decide⟩
      · exact ⟨h79, by decide⟩
      · exact ⟨h89, by decide⟩
      · exact ⟨h97, by decide⟩
      · exact ⟨h101, by decide⟩
      · exact ⟨h103, by decide⟩
      · exact ⟨h107, by decide⟩
    hH_sub := by decide
    hW_sub := by decide
    hW_nodup := by decide
    hW_range := by decide
    hW_rough := by
      intro p hp q hq hd; simp at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · have := h31.2 q hd; have := hq.1; omega
      · have hne2 : q ≠ 2 := by intro h2; rw [h2] at hd; rcases hd with ⟨k, hk⟩; omega
        have := hq.1; omega
      · have := h13.2 q hd; have := hq.1; omega
      · have hne2 : q ≠ 2 := by intro h2; rw [h2] at hd; rcases hd with ⟨k, hk⟩; omega
        have := hq.1; omega
      · have := h7.2 q hd; have := hq.1; omega
      · have := h3.2 q hd; have := hq.1; omega
    hSmall_complete := by
      intro q hq hodd hsq
      have hlt := small110 q hsq
      have hge := hq.1
      have hne9 : q ≠ 9 := by
        intro h9; rw [h9] at hq
        rcases hq.2 3 ⟨3, rfl⟩ with h | h <;> omega
      simp; omega
    hTiny_complete := by
      intro q hq hlo hsq
      have hlt := small35 q hsq
      have hne4 : q ≠ 4 := by
        intro h4; rw [h4] at hq
        rcases hq.2 2 ⟨2, rfl⟩ with h | h <;> omega
      simp; omega
    hRough_sub := by
      intro p hp hcomp; simp at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hcomp h31).elim
      · simp
      · exact (hcomp h13).elim
      · simp
      · exact (hcomp h7).elim
      · exact (hcomp h3).elim
    hCof_nodup := by decide
    hCof_complete := by
      intro p hp hcomp; simp at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hcomp h31).elim
      · refine ⟨3, by simp, ⟨7, rfl⟩, by simp⟩
      · exact (hcomp h13).elim
      · refine ⟨3, by simp, ⟨3, rfl⟩, by simp⟩
      · exact (hcomp h7).elim
      · exact (hcomp h3).elim
    hOut_closed := by decide }
  have hnot5 : ¬ Regime5_RoughCompositeOverflow ctx :=
    (by decide : ¬ ([9, 15, 21, 25, 27, 33].length < [79, 89, 97, 101, 103, 107].length))
  have hnot6 : ¬ Regime6_ReimanFactorCofactorOverflow ctx := by
    intro hreg6
    rcases hreg6 with ⟨t, hk2t, _, hstrict⟩
    have hcodeg : codegC (windowFactorAdj 110 [79, 89, 97, 101, 103, 107]) [3, 5] 3 7 = 1 := by
      decide
    have htle : 1 ≤ t := by
      have h1 := hk2t 3 (by simp [ctx]) 7 (by simp [ctx]) (by decide)
      change codegC (windowFactorAdj 110 [79, 89, 97, 101, 103, 107]) [3, 5] 3 7 ≤ t at h1
      omega
    change 2 * (6 + t * (4 * (4 - 1))) < 6 * 6 at hstrict
    omega
  have hreg7 : Regime7_EulerBettiLinearCavity ctx := by
    refine ⟨(by decide : [3, 5].Nodup), Or.inl (by decide : [3, 5] ≠ []),
      [(3, 3), (3, 7)], [], ?_,
      Or.inr ⟨(by decide : [(3, 3), (3, 7)].Nodup),
        (by decide : ∀ e ∈ [(3, 3), (3, 7)], e.1 ∈ [3, 5] ∧ e.2 ∈ [3, 5, 7, 11]),
        ⟨2, by decide⟩⟩,
      (by decide : [3, 5].length + [3, 5, 7, 11].length + ([] : List (Nat × Nat)).length ≤
        [79, 89, 97, 101, 103, 107].length)⟩
    intro e he
    have hedge : windowFactorEdges 110 [79, 89, 97, 101, 103, 107] [3, 5] [3, 5, 7, 11] =
        [(3, 3), (3, 7)] := by decide
    change e ∈ windowFactorEdges 110 [79, 89, 97, 101, 103, 107] [3, 5] [3, 5, 7, 11] at he
    rw [hedge] at he
    exact Or.inl he
  exact ⟨ctx, hnot5, hnot6, hreg7,
    nonergodic_grand_covering_master 110 ctx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hreg7))))))⟩

/-! ## Section 5: §6.7 Axiom Audit -/

#print axioms seven_conditions_at_14
#print axioms regime6_beats_regime5_at_140
#print axioms regime7_beats_regime5_and_regime6_at_110
#print axioms rooted_forest_edge_cap
#print axioms twoCore_empty_implies_edges_lt_vertices
#print axioms f2_syndrome_avoidance_hyperplane_mother
#print axioms cor_chiral_mod4_from_f2_mother
#print axioms cor_mod24_four_subgroup_from_f2_mother
#print axioms bipartite_second_moment_cherry_mother
#print axioms cor_reiman_k2t_upper_bound
#print axioms cor_chiral_polarized_cherry_bound
#print axioms universal_siphon_exclusion_mother
#print axioms nonergodic_grand_covering_master
#print axioms grand_joint_uncovered_sliver
#print axioms grand_master_multi_regime_witness

end NonErgodicCoveringGrandMaster
