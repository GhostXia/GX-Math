/-!
# Card 27: Multi-Regime Covering Master Theorem & Global High-Energy Flux Pigeonhole

Zero-dependency pure Lean 4.36.0 module (no Mathlib, 0 sorry, standard axioms only).

Two sufficient conditions for a prime complement in a given list of odd primes:
a deficit of small-prime divisors on H, or a window score below twice the size
of W when each composite complement contributes at least two. Neither condition
is asserted to hold at every even N. The former mod-4 test is impossible and
the former free binary score required the goal itself once B was nonzero.
-/

namespace MultiRegimeCoveringMaster

/-! ## Section 1: Self-Contained Primality & Arithmetic Helpers -/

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

/-- Pigeonhole on `sumN`: if `L ≠ []` and `M ≤ sumN L f`, then `∃ x ∈ L, M ≤ L.length * f x`. -/
theorem exists_ge_avg_of_sumN (L : List Nat) (f : Nat → Nat) (M : Nat)
    (hne : L ≠ []) (hM : M ≤ sumN L f) :
    ∃ x ∈ L, M ≤ L.length * f x := by
  have hmax : ∀ (A : List Nat), A ≠ [] → ∃ x ∈ A, sumN A f ≤ A.length * f x := by
    intro A hA
    induction A with
    | nil => exact False.elim (hA rfl)
    | cons a as ih =>
      cases as with
      | nil =>
        refine ⟨a, List.mem_cons_self, ?_⟩
        simp [sumN]
      | cons b bs =>
        rcases ih (by simp) with ⟨m, hm_mem, hm_le⟩
        by_cases hcmp : f a ≤ f m
        · refine ⟨m, List.mem_cons_of_mem a hm_mem, ?_⟩
          change f a + sumN (b :: bs) f ≤ ((b :: bs).length + 1) * f m
          rw [Nat.succ_mul]
          omega
        · refine ⟨a, List.mem_cons_self, ?_⟩
          have hfm_le : f m ≤ f a := by omega
          have hmul : (b :: bs).length * f m ≤ (b :: bs).length * f a :=
            Nat.mul_le_mul_left _ hfm_le
          change f a + sumN (b :: bs) f ≤ ((b :: bs).length + 1) * f a
          rw [Nat.succ_mul]
          omega
  rcases hmax L hne with ⟨x, hx, hle⟩
  exact ⟨x, hx, Nat.le_trans hM hle⟩

/-! ## Section 2: Small-Prime Divisor & High-Energy Flux Pigeonhole (New in Card 27) -/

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

/-- Edge indicator `1` if `q ∣ (N - p)` else `0`. -/
def edgeInd (N p q : Nat) : Nat :=
  if (N - p) % q == 0 then 1 else 0

/-- Incoming flux to `q` from a source set `H` (e.g. high-energy shell `H_N`). -/
def inFlux (N : Nat) (H : List Nat) (q : Nat) : Nat :=
  sumN H (fun p => edgeInd N p q)

/-- **Global High-Energy Flux Conservation Inequality**:
    Suppose `N` is even, `H ⊆ P_N` is any subset (e.g., high-energy shell `H_N`),
    and `C_small` contains ALL odd primes `q` with `q * q ≤ N`.
    If NO `p ∈ H` is Goldbach (`∀ p ∈ H, ¬ IsPrime (N - p)`), then every `p ∈ H`
    emits at least one edge into `C_small`, hence:
      `H.length ≤ ∑_{q ∈ C_small} inFlux N H q`. -/
theorem high_energy_flux_lower_bound (N : Nat) (hNeven : N % 2 = 0)
    (H C_small : List Nat)
    (hH_PN : ∀ p ∈ H, InPN N p)
    (hSmall_complete : ∀ q : Nat, IsPrime q → q % 2 = 1 → q * q ≤ N → q ∈ C_small)
    (hNoGB : ∀ p ∈ H, ¬ IsPrime (N - p)) :
    H.length ≤ sumN C_small (fun q => inFlux N H q) := by
  unfold inFlux
  rw [← sumN_swap H C_small (fun p q => edgeInd N p q)]
  have h1 : H.length = sumN H (fun _ => 1) := by
    rw [sumN_const]
    omega
  rw [h1]
  apply sumN_le_sumN
  intro p hpH
  have hp_in := hH_PN p hpH
  have hNp_ge2 : 2 ≤ N - p := by
    have h1 := hp_in.2.2.1; have h2 := hp_in.2.2.2; omega
  have hNp_odd : (N - p) % 2 = 1 := by
    have hodd := hp_in.2.1; have hle := hp_in.2.2.2; omega
  rcases exists_small_prime_factor_of_composite (N - p) hNp_ge2 (hNoGB p hpH) with
    ⟨q, hq, hqdvd, hqq⟩
  have hq_odd : q % 2 = 1 := by
    rcases hqdvd with ⟨k, hk⟩
    have hmod : (N - p) % 2 = (q % 2 * (k % 2)) % 2 := by
      rw [hk, Nat.mul_mod]
    have hq2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
    rcases hq2 with h0 | h1'
    · rw [h0] at hmod; simp at hmod; omega
    · exact h1'
  have hq_mem : q ∈ C_small := hSmall_complete q hq hq_odd (by omega)
  have hmod0 : (N - p) % q = 0 := Nat.mod_eq_zero_of_dvd hqdvd
  apply sumN_pos_of_mem hq_mem
  simp [edgeInd, hmod0]

/-- **Global High-Energy Flux Pigeonhole Theorem**:
    Under the same hypotheses with `C_small ≠ []`, there exists a small prime `q ∈ C_small`
    absorbing at least `|H| / |C_small|` incoming edges from `H`:
      `H.length ≤ C_small.length * inFlux N H q`. -/
theorem high_energy_flux_pigeonhole (N : Nat) (hNeven : N % 2 = 0)
    (H C_small : List Nat) (hSmall_ne : C_small ≠ [])
    (hH_PN : ∀ p ∈ H, InPN N p)
    (hSmall_complete : ∀ q : Nat, IsPrime q → q % 2 = 1 → q * q ≤ N → q ∈ C_small)
    (hNoGB : ∀ p ∈ H, ¬ IsPrime (N - p)) :
    ∃ q ∈ C_small, H.length ≤ C_small.length * inFlux N H q :=
  exists_ge_avg_of_sumN C_small (fun q => inFlux N H q) H.length hSmall_ne
    (high_energy_flux_lower_bound N hNeven H C_small hH_PN hSmall_complete hNoGB)

/-! ## Section 3: Disjunctive Multi-Regime Covering Master Theorem -/

/-- **Regime 1 (Global Flux Deficit)**: Total high-energy flux into `C_small` falls short of `|H|`. -/
def Regime1_FluxDeficit (N : Nat) (H C_small : List Nat) : Prop :=
  sumN C_small (fun q => inFlux N H q) < H.length

/-- The score must be at least two on each composite complement in the window. -/
def Regime2_WindowQuadraticEscape (W : List Nat) (val : Nat → Nat) : Prop :=
  sumN W val < 2 * W.length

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

/-- The former chiral branch contradicts factorization even for prime complements. -/
theorem chiral_violation_impossible {N p : Nat} (hle : p ≤ N)
    (hN : N % 4 = 0) (hp : p % 4 = 1) :
    ¬ ∀ q, IsPrime q → q ∣ (N - p) → q % 4 = 1 := by
  intro hall
  obtain ⟨q, hq, hd, h3⟩ := exists_prime_factor_mod4_eq3 (N - p) (by omega)
  have := hall q hq hd
  omega

/-- With a nonzero score, the former zero-under-failure premise is circular. -/
theorem zero_under_failure_iff {G : Prop} {B : Int} (hb : B ≠ 0) :
    (¬ G → B = 0) ↔ G :=
  ⟨fun h => Classical.byContradiction (fun hn => hb (h hn)), fun h hn => (hn h).elim⟩

/-- Either of the two sufficient conditions yields a prime complement. -/
theorem multi_regime_goldbach_covering_master
    (N : Nat) (hNeven : N % 2 = 0)
    (P_N H W C_small : List Nat)
    (val : Nat → Nat)
    (hP_in : ∀ p ∈ P_N, InPN N p)
    (hH_sub : ∀ p ∈ H, p ∈ P_N)
    (hW_sub : ∀ p ∈ W, p ∈ P_N)
    (hSmall_complete : ∀ q : Nat, IsPrime q → q % 2 = 1 → q * q ≤ N → q ∈ C_small)
    (hW_comp_val : ∀ p ∈ W, ¬ IsPrime (N - p) → 2 ≤ val p)
    (hCover : Regime1_FluxDeficit N H C_small ∨
              Regime2_WindowQuadraticEscape W val) :
    ∃ p ∈ P_N, IsPrime (N - p) := by
  apply Classical.byContradiction
  intro hno
  have hNoGB : ∀ p ∈ P_N, ¬ IsPrime (N - p) := fun p hp hpr => hno ⟨p, hp, hpr⟩
  rcases hCover with hR1 | hR2
  · -- Regime 1: High-Energy Flux Deficit contradicted by global flux lower bound
    have hflux := high_energy_flux_lower_bound N hNeven H C_small
      (fun p hp => hP_in p (hH_sub p hp)) hSmall_complete
      (fun p hp => hNoGB p (hH_sub p hp))
    unfold Regime1_FluxDeficit at hR1
    omega
  · -- Regime 2: Asymmetric Window Quadratic Escape contradicted by `val p ≥ 2` on composites
    have hsum_ge : 2 * W.length ≤ sumN W val := by
      have hconst : 2 * W.length = sumN W (fun _ => 2) := by
        rw [sumN_const, Nat.mul_comm]
      rw [hconst]
      exact sumN_le_sumN W (fun _ => 2) val (fun p hp => hW_comp_val p hp (hNoGB p (hW_sub p hp)))
    unfold Regime2_WindowQuadraticEscape at hR2
    omega

/-- If the given list has no prime complement, both lower bounds hold. -/
theorem joint_uncovered_sliver_characterization
    (N : Nat) (hNeven : N % 2 = 0)
    (P_N H W C_small : List Nat)
    (val : Nat → Nat)
    (hP_in : ∀ p ∈ P_N, InPN N p)
    (hH_sub : ∀ p ∈ H, p ∈ P_N)
    (hW_sub : ∀ p ∈ W, p ∈ P_N)
    (hSmall_complete : ∀ q : Nat, IsPrime q → q % 2 = 1 → q * q ≤ N → q ∈ C_small)
    (hW_comp_val : ∀ p ∈ W, ¬ IsPrime (N - p) → 2 ≤ val p)
    (hCounterexample : ∀ p ∈ P_N, ¬ IsPrime (N - p)) :
    (H.length ≤ sumN C_small (fun q => inFlux N H q)) ∧
    (2 * W.length ≤ sumN W val) := by
  have hno : ¬ ∃ p ∈ P_N, IsPrime (N - p) := fun ⟨p, hp, hpr⟩ => hCounterexample p hp hpr
  have h := mt (multi_regime_goldbach_covering_master N hNeven P_N H W C_small
    val hP_in hH_sub hW_sub hSmall_complete hW_comp_val) hno
  exact ⟨Nat.le_of_not_gt (fun h1 => h (Or.inl h1)), Nat.le_of_not_gt (fun h2 => h (Or.inr h2))⟩

/-! ## Section 4: §6.7 Definition-Fidelity Witness (0-Axiom `decide`) -/

def oddPrimesUpTo (M : Nat) : List Nat :=
  (List.range (M + 1)).filter (fun p => isPrimeBool p && (p % 2 == 1) && (3 ≤ p))

/-- Concrete 0-axiom `decide` witness at `N = 100`:
    - `P_100` has 24 odd primes (`3..97`),
    - High-energy shell `H_100 = {p ∈ P_100 | 3 * p > 100}` has 14 primes (`37..97`),
    - Small-prime seed `C_small = [3, 5, 7]` has 3 primes,
    - Total incoming flux from `H_100` into `C_small` is ONLY `9 < 14 = |H_100|`!
      This checks the numerical flux inequality for the displayed lists. -/
theorem multi_regime_covering_demo_N100 :
    let P100 := oddPrimesUpTo 97
    let H100 := P100.filter (fun p => 3 * p > 100)
    let Csmall := [3, 5, 7]
    (P100.length == 24 &&
     H100.length == 14 &&
     sumN Csmall (fun q => inFlux 100 H100 q) == 9 &&
     sumN Csmall (fun q => inFlux 100 H100 q) < H100.length) = true := by
  decide

/-! ## Section 5: §6.7 Axiom Audit -/

#print axioms chiral_violation_impossible
#print axioms zero_under_failure_iff
#print axioms high_energy_flux_pigeonhole
#print axioms multi_regime_goldbach_covering_master
#print axioms joint_uncovered_sliver_characterization
#print axioms multi_regime_covering_demo_N100

end MultiRegimeCoveringMaster
