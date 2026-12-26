/-!
# Siphon exclusion, bipartite second-moment duality, and six sufficient conditions

1. **Form I — Mother Theorem A (`universal_siphon_exclusion_mother`)**:
   The topological rank-descent argument on finite closed sets yields the scale (Card 24),
   chiral (Card 25) and knockout (Card 30) confinement corollaries.
2. **Form I — Mother Theorem B (`bipartite_second_moment_cherry_mother`)**:
   The exact bipartite degree-square / off-diagonal cherry identity `∑ deg_B² = R + Cherry`
   simultaneously derives BOTH dual extremes:
   - **Card 34 Reiman `K_{2,t+1}`-Free Upper Bound** (`cor_reiman_k2t_upper_bound`), and
   - **Card 32 Chiral Polarized Cherry Amplification** (`cor_chiral_polarized_cherry_bound`).
3. **Form II — Six Chained Sufficient Conditions (`nonergodic_grand_covering_master`)**:
   Tests global flux, tiny-band linear flux, a Collatz–Wielandt graph potential, Legendre
   power mismatch, raw composite overflow, or **Reiman factor–cofactor bipartite overflow
   (`Regime6_ReimanFactorCofactorOverflow`, chaining Card 29 + Card 34)** on one shared context.
   `six_conditions_at_14` realizes all six jointly at `N = 14`, and `regime6_beats_regime5_at_140`
   constructs a complete context at `N = 140` (`|C_rough| = 4 > 3 = |W_win|`) where `Regime5`
   provably fails while `Regime6` succeeds. Universal coverage of all even targets remains open.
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

/-! ## Section 3: Six sufficient conditions on a shared context -/

def edgeInd (N p q : Nat) : Nat :=
  if (N - p) % q == 0 then 1 else 0

def inFlux (N : Nat) (A : List Nat) (q : Nat) : Nat :=
  sumN A (fun p => edgeInd N p q)

def totalFlux (N : Nat) (A B : List Nat) : Nat :=
  sumN B (fun q => inFlux N A q)

/-- Factor-cofactor incidence indicator defined purely from `(N, W)` (zero mention of primality):
    `q` and `r` are adjacent iff `q * r = N - p` for some `p ∈ W`. -/
def windowFactorAdj (N : Nat) (W : List Nat) (q r : Nat) : Bool :=
  W.any (fun p => q * r == N - p)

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

/-- Each listed condition suffices under the hypotheses of the shared context. -/
theorem nonergodic_grand_covering_master (N : Nat) (ctx : SharedTargetContext N)
    (hCover : Regime1_HighEnergyFlux ctx ∨
              Regime2_TinyBandLinearFlux ctx ∨
              Regime3_SpectralGap ctx ∨
              Regime4_LegendreTomography ctx ∨
              Regime5_RoughCompositeOverflow ctx ∨
              Regime6_ReimanFactorCofactorOverflow ctx) :
    ∃ p ∈ ctx.P_N, IsPrime (N - p) := by
  apply Classical.byContradiction
  intro hno
  have hNoGB : ∀ p ∈ ctx.P_N, ¬ IsPrime (N - p) := fun p hp hpr => hno ⟨p, hp, hpr⟩
  rcases hCover with hR1 | hR2 | hR3 | hR4 | hR5 | hR6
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
    -- Step 1: Under `hNoGB`, every `p ∈ W_win` injects a distinct product `q * r = N - p`
    -- into `B_tiny × R_cof`, forcing `|W_win| ≤ R`!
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
    have hW_le_R : ctx.W_win.length ≤ R := by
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
            sumN ctx.W_win (fun p => if q * r == N - p then 1 else 0))) ≤ R := by
        dsimp only [R]
        unfold totalEdges degB
        apply sumN_le_sumN; intro q _
        apply sumN_le_sumN; intro r _
        exact hpt_le q r
      omega
    -- Step 2: Reiman upper bound `R * R ≤ |B_tiny| * (R + K)` contradicts `|B_tiny| ≤ |W_win| ≤ R`
    -- and `|B_tiny| * (|W_win| + K) < |W_win| * |W_win|`!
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

/-- Necessary conditions for the absence of a prime complement in this list. -/
theorem grand_joint_uncovered_sliver (N : Nat) (ctx : SharedTargetContext N)
    (hCounter : ∀ p ∈ ctx.P_N, ¬ IsPrime (N - p)) :
    ¬ Regime1_HighEnergyFlux ctx ∧
    ¬ Regime2_TinyBandLinearFlux ctx ∧
    ¬ Regime3_SpectralGap ctx ∧
    ¬ Regime4_LegendreTomography ctx ∧
    ¬ Regime5_RoughCompositeOverflow ctx ∧
    ¬ Regime6_ReimanFactorCofactorOverflow ctx := by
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

/-- All six conditions can hold simultaneously on one `SharedTargetContext 14`
    (`P_N = [3, 5, 7, 11]`, `W_win = [3, 7, 11]`, `H_shell = [7, 11]`, `B_tiny = [3]`). -/
theorem six_conditions_at_14 : ∃ ctx : SharedTargetContext 14,
    Regime1_HighEnergyFlux ctx ∧ Regime2_TinyBandLinearFlux ctx ∧
    Regime3_SpectralGap ctx ∧ Regime4_LegendreTomography ctx ∧
    Regime5_RoughCompositeOverflow ctx ∧
    Regime6_ReimanFactorCofactorOverflow ctx := by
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
  refine ⟨ctx, ?_, ?_, ⟨id, ?_⟩, ⟨7, ?_, ?_⟩, ?_, ⟨1, ?_, ?_, ?_⟩⟩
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
    nonergodic_grand_covering_master 140 ctx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hreg6)))))⟩

/-! ## Section 5: §6.7 Axiom Audit -/

#print axioms six_conditions_at_14
#print axioms regime6_beats_regime5_at_140
#print axioms bipartite_second_moment_cherry_mother
#print axioms cor_reiman_k2t_upper_bound
#print axioms cor_chiral_polarized_cherry_bound
#print axioms universal_siphon_exclusion_mother
#print axioms nonergodic_grand_covering_master
#print axioms grand_joint_uncovered_sliver
#print axioms grand_master_multi_regime_witness

end NonErgodicCoveringGrandMaster
