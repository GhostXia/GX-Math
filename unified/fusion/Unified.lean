import fusion.Reseeding
import GlobalValuationTowerObstruction
import RobustObservability
import ArithmeticFiberEnergyTheorem
import NonErgodicCoveringGrandMaster
import HorizonAndPrecipitationGrandMaster

/- Exact certification from partial observations. A world may change the target,
   the admissible paths and all their seeds. No enumeration of worlds is assumed. -/
namespace Unified

open MultiOrbitSiphonDynamics (InOddPrimes crnEdge crnEdge_preserves_oddPrimes)
open NonErgodicParityDynamics (IsPrime)
open CycleReflection (Reflects)
open FiniteSwitching (Route Blocked Landing finite_switching reachable_iff)
open GlobalValuationTowerObstruction (reflectionResultant reflection_resultant_zero_iff_goldbach)
open GXMath.Unified.Robust (innerD normSqD robust_dual_error_separation)
open HorizonAndPrecipitationGrandMaster (universal_energy_precipitation_mother)

structure Problem where
  N : Nat
  seed : Nat → Prop
  even : N % 2 = 0
  valid : ∀ p, seed p → InOddPrimes N p

variable (X : Problem)

def Wins : Prop :=
  ∃ p, X.seed p ∧ ∀ B : List Nat, (∀ q, Landing X.N q → q ≠ p → q ∈ B) →
    ∃ k ≤ B.length, Route X.N (Reflects X.N) p k

structure Encloses (P : List Nat) : Prop where
  seeds : ∀ p, X.seed p → p ∈ P
  valid : ∀ p ∈ P, InOddPrimes X.N p
  closed : ∀ p ∈ P, ∀ q, crnEdge X.N p q → q ∈ P

variable {X} {P : List Nat}

theorem Encloses.zero (h : Encloses X P) :
    reflectionResultant X.N P = 0 ↔ ∃ p ∈ P, IsPrime (X.N-p) := by
  rw [reflection_resultant_zero_iff_goldbach]
  constructor
  · rintro ⟨p, hp, q, hq, eq⟩
    exact ⟨p, hp, by rw [show X.N-p = q by omega]; exact (h.valid q hq).1⟩
  · rintro ⟨p, hp, prime⟩
    have := (h.valid p hp).2.2
    exact ⟨p, hp, _, h.closed p hp _ ⟨prime, Nat.dvd_refl _⟩, by omega⟩

theorem wins_iff (X : Problem) :
    Wins X ↔ ∃ p, X.seed p ∧ ¬ Blocked X.N (Reflects X.N) p := by
  constructor
  · rintro ⟨p, hp, solve⟩
    obtain ⟨k, _, r⟩ := solve (List.range X.N) (by
      intro q hq _
      have := hq.2.2
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at this
      exact List.mem_range.mpr (by omega))
    exact ⟨p, hp, reachable_iff.mp ⟨k, r⟩⟩
  · rintro ⟨p, hp, free⟩
    exact ⟨p, hp, fun B cover => (finite_switching X.even (X.valid p hp) B cover).mpr free⟩

-- The finite bad set is canonical. It includes all seeds simultaneously,
-- even when seeds arise from an unbounded family of reconstructions.
theorem closure_duality (X : Problem) :
    Wins X ↔ ∀ P, Encloses X P → reflectionResultant X.N P = 0 := by
  rw [wins_iff]
  constructor
  · rintro ⟨p, hp, free⟩ P h
    apply Classical.byContradiction
    intro nz
    refine free ⟨(· ∈ P), h.seeds p hp, ?_, fun a b ha => h.closed a ha b⟩
    rintro a ha ⟨b, _, prime, eq, _⟩
    exact nz (h.zero.mpr ⟨a, ha, by rw [show X.N-a = b by omega]; exact prime⟩)
  · intro allZero
    classical
    apply Classical.byContradiction
    intro no
    let bad := fun p => InOddPrimes X.N p ∧ ¬ ∃ k, Route X.N (Reflects X.N) p k
    let S := (List.range X.N).filter (fun p => decide (bad p))
    have mem (p) : p ∈ S ↔ bad p := by
      simp only [S, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨And.right, fun h => ⟨by have := h.1.2.2; omega, h⟩⟩
    have h : Encloses X S := by
      refine ⟨fun p hp => (mem p).mpr ⟨X.valid p hp, fun r =>
        no ⟨p, hp, reachable_iff.mp r⟩⟩, fun p hp => ((mem p).mp hp).1, ?_⟩
      intro p hp q edge
      obtain ⟨v, miss⟩ := (mem p).mp hp
      exact (mem q).mpr ⟨crnEdge_preserves_oddPrimes X.even v edge,
        fun ⟨_, tail⟩ => miss ⟨_, .step edge tail⟩⟩
    obtain ⟨p, hp, prime⟩ := h.zero.mp (allZero S h)
    obtain ⟨v, miss⟩ := (mem p).mp hp
    have := v.2.2
    exact miss ⟨0, .stop ⟨X.N-p, v.1, prime, by omega,
      ReflectionDescentDynamics.gpf_eq_self_of_prime prime, by
        unfold ReflectionDescentDynamics.psiN
        rw [show X.N-(X.N-p) = p by omega]
        exact ReflectionDescentDynamics.gpf_eq_self_of_prime v.1⟩⟩

#print axioms closure_duality

-- Only windows inside this enclosure may discharge its obligation.
open NonErgodicCoveringGrandMaster in
def Seven (N : Nat) (P : List Nat) : Prop :=
  ∃ c : SharedTargetContext N, (∀ p ∈ c.P_N, p ∈ P) ∧
    (Regime1_HighEnergyFlux c ∨ Regime2_TinyBandLinearFlux c ∨ Regime3_SpectralGap c ∨
     Regime4_LegendreTomography c ∨ Regime5_RoughCompositeOverflow c ∨
     Regime6_ReimanFactorCofactorOverflow c ∨ Regime7_EulerBettiLinearCavity c)

open ArithmeticFiberEnergyTheorem in
def Window (N : Nat) (P : List Nat) : Prop :=
  ∃ (S : List Nat) (a b : Nat) (Y G L : Nat → Int) (E : Int),
    (∀ x ∈ S, x ∈ P) ∧
    (∀ x ∈ S, 2 ≤ x ∧ IsRough a x ∧ x < (b+1)*(b+1) ∧
      2 ≤ N-x ∧ IsRough a (N-x) ∧ N-x < (b+1)*(b+1)) ∧
    (∀ x ∈ S, Y x = pairDefect N a b x + G x + L x) ∧
    sumL S G = 0 ∧ sumL S (fun x => L x * L x) ≤ E ∧ sumL S Y < S.length ∧
    (S.length : Int) * E < (S.length - sumL S Y) * (S.length - sumL S Y)

-- A natural-number signal. Only incoming edges above N/3 count.
open ReflectionDescentDynamics (psiN gpf_isPrime gpf_dvd psiN_eq_sub_iff_goldbach)
open TinyBandLinearFluxDetector (sumN sumN_pos_of_mem)

def mass (N : Nat) (P : List Nat) := sumN P (fun p => 3 * psiN N p - N)

theorem Encloses.mass_iff (h : Encloses X P) :
    0 < mass X.N P ↔ reflectionResultant X.N P = 0 := by
  constructor
  · intro positive
    have find (S : List Nat) (pos : 0 < mass X.N S) : ∃ p ∈ S, X.N < 3 * psiN X.N p := by
      induction S with
      | nil => exact False.elim (Nat.lt_irrefl 0 pos)
      | cons a S ih =>
        by_cases high : X.N < 3 * psiN X.N a
        · exact ⟨a, List.mem_cons_self, high⟩
        · change 0 < 3 * psiN X.N a - X.N + mass X.N S at pos
          obtain ⟨p, hp, he⟩ := ih (by omega)
          exact ⟨p, List.mem_cons_of_mem a hp, he⟩
    obtain ⟨p, hp, high⟩ := find P positive
    have v := h.valid p hp
    have lo : 2 ≤ X.N-p := by have := v.2.2; omega
    have edge : crnEdge X.N p (psiN X.N p) := ⟨gpf_isPrime lo, gpf_dvd lo⟩
    have eq := (IrreversibleCollapseCore.upper_two_thirds_crnEdge_iff_goldbach
      X.even v ⟨h.valid _ (h.closed p hp _ edge), high⟩).mp edge
    exact h.zero.mpr ⟨p, hp, (psiN_eq_sub_iff_goldbach lo).mp eq⟩
  · intro zero
    obtain ⟨p, hp, q, hq, eq⟩ := (reflection_resultant_zero_iff_goldbach _ _).mp zero
    have vp := h.valid p hp
    have vq := h.valid q hq
    have pos := vp.2.2
    by_cases high : X.N < 3*q
    · apply sumN_pos_of_mem hp
      have hit := (psiN_eq_sub_iff_goldbach (N := X.N) (p := p) (by have := vq.2.2; omega)).mpr
        (by rw [show X.N-p = q by omega]; exact vq.1)
      omega
    · apply sumN_pos_of_mem hq
      have hit := (psiN_eq_sub_iff_goldbach (N := X.N) (p := q) (by omega)).mpr
        (by rw [show X.N-q = p by omega]; exact vp.1)
      omega

-- The cells need not be graph vertices. A separate quantitative comparison
-- with this enclosure's mass is required for each possible output of Card 54.
open HorizonAndPrecipitationGrandMaster in
def Four (N : Nat) (P : List Nat) : Prop :=
  ∃ (c : SharedHorizonEscapeContext) (scale : Nat),
    (Pathway1_TrilinearLift c ∨ Pathway2_ParallelOsmosis c ∨
      Pathway3_GUERepulsion c ∨ Pathway4_HeavyCoreImmunity c) ∧
    (∀ i ∈ c.B, c.R_2 i ≤ (scale * mass N P : Nat)) ∧
    c.S * c.R_min + sumI c.m (fun a => c.F a * (c.F a * c.F a)) ≤ (scale * mass N P : Nat) ∧
    c.A ≤ (scale * mass N P : Nat)

def Local (N : Nat) (P : List Nat) := Seven N P ∨ Window N P ∨ Four N P

theorem Encloses.local_mass (h : Encloses X P) (proof : Local X.N P) :
    0 < mass X.N P := by
  rcases proof with ⟨c, sub, regime⟩ | ⟨S, a, b, Y, G, L, E, sub, w, d, g, l, y, m⟩ |
      ⟨c, scale, subcase, cells, cubic, tax⟩
  · obtain ⟨p, hp, pr⟩ := NonErgodicCoveringGrandMaster.nonergodic_grand_covering_master X.N c regime
    exact h.mass_iff.mpr (h.zero.mpr ⟨p, sub p hp, CycleReflection.prime_iff.mpr pr⟩)
  · obtain ⟨p, hp, _, pr⟩ :=
      ArithmeticFiberEnergyTheorem.end_to_end_dedup_cost_sharing_goldbach_pair
        X.N a b S w Y G L E d g l y m
    exact h.mass_iff.mpr (h.zero.mpr ⟨p, sub p hp, pr⟩)
  · suffices 0 < ((scale * mass X.N P : Nat) : Int) by
      by_cases z : mass X.N P = 0
      · simp [z] at this
      · omega
    rcases (HorizonAndPrecipitationGrandMaster.horizon_escape_four_pathway_master c subcase).2 with
      h | ⟨p, hp, h⟩ | h
    · exact Int.lt_of_lt_of_le h cubic
    · exact Int.lt_of_lt_of_le h (cells p hp)
    · exact Int.lt_of_lt_of_le h tax

-- Completeness, not a search procedure: for a prime complement q use a
-- one-point window of height q, roughness q-1 and an empty tiny band.
open NonErgodicCoveringGrandMaster in
theorem Encloses.local_iff (h : Encloses X P) :
    Local X.N P ↔ reflectionResultant X.N P = 0 := by
  refine ⟨fun l => h.mass_iff.mp (h.local_mass l), fun zero => ?_⟩
  obtain ⟨p, hp, pr⟩ := h.zero.mp zero
  have pq : NonErgodicCoveringGrandMaster.IsPrime (X.N-p) := CycleReflection.prime_iff.mp pr
  have lo := pq.1
  have vp := h.valid p hp
  let c : SharedTargetContext X.N := {
    hNeven := X.even, P_N := [p], H_shell := [], W_win := [p]
    C_small := List.range (X.N+1), B_tiny := [], C_rough := [], R_cof := []
    out_ngb := fun _ => [], d_lo := X.N-p-1, H_bound := X.N-p
    hP_ne := by simp
    hP_in := by
      simp only [List.mem_singleton, forall_eq]
      exact ⟨CycleReflection.prime_iff.mp vp.1, vp.2⟩
    hH_sub := by simp
    hW_sub := fun _ v => v
    hW_nodup := by simp
    hW_range := by simp only [List.mem_singleton, forall_eq]; exact ⟨lo, Nat.le_refl _⟩
    hW_rough := by
      simp only [List.mem_singleton, forall_eq]
      intro d prime dvd
      have := pq.2 d dvd
      have := prime.1
      omega
    hSmall_complete := by
      intro d prime _ sq
      have := Nat.mul_le_mul_left d (show 1 ≤ d by have := prime.1; omega)
      rw [Nat.mul_one] at this
      exact List.mem_range.mpr (by omega)
    hTiny_complete := by
      intro d prime large small
      have := Nat.mul_le_mul_left d prime.1
      omega
    hRough_sub := by simp [pq]
    hCof_nodup := by simp
    hCof_complete := by simp [pq]
    hOut_closed := by simp }
  exact .inl ⟨c, by simpa [c] using hp, .inr (.inl (show 0 < 1 by decide))⟩

-- Integer lower bounds may share a signed detector, a kernel error and an L² budget.
def Margin (gap : Int) : Prop :=
  ∃ (D : List Nat) (Y Z G L y : Nat → Int) (E M Q debt : Int),
    (∀ i ∈ D, Y i = Z i + G i + L i) ∧ innerD D y G = 0 ∧ normSqD D L ≤ E ∧
    M < innerD D y Y ∧ normSqD D y * E < (innerD D y Y - M) * (innerD D y Y - M) ∧
    0 < Q ∧ Q * innerD D y Z ≤ Q * gap + debt ∧ debt ≤ Q * M

theorem margin_iff (gap : Int) : Margin gap ↔ 0 < gap := by
  constructor
  · rintro ⟨D, Y, Z, G, L, y, E, M, Q, debt, de, ker, cap, pos, slack, q, ledger, limit⟩
    have h := robust_dual_error_separation D Y Z G L y E M de ker cap pos slack
    exact (universal_energy_precipitation_mother q ledger
      (Int.lt_of_le_of_lt limit (Int.mul_lt_mul_of_pos_left h q))).2
  · intro pos
    refine ⟨[0], fun _ => gap, fun _ => gap, fun _ => 0, fun _ => 0, fun _ => 1,
      0, 0, 1, 0, ?_⟩
    simp [innerD, normSqD, GXMath.Unified.Robust.sumL, pos, Int.mul_pos pos pos]

-- Repeated coordinates count as repeated measurements.
def distance {ι α : Type} [DecidableEq α] (D : List ι) (u v : ι → α) : Nat :=
  (D.filter (fun i => decide (u i ≠ v i))).length

variable {W ι α : Type} [DecidableEq α]

def Certified (problem : W → Problem) (D : List ι) (read : W → ι → α)
    (reference : ι → α) (t : Nat) : Prop :=
  ∀ w P, Encloses (problem w) P →
    Margin ((distance D (read w) reference : Int) +
      ↑((t+1) * mass (problem w).N P) - t)

-- t+1 is the smallest uniform integer reward that makes one unit
-- sufficient even at distance zero. The subtraction is in Int.
theorem Encloses.pay (h : Encloses X P) (d t : Nat) :
    Margin ((d : Int) + ↑((t+1) * mass X.N P) - t) ↔ Local X.N P ∨ t < d := by
  rw [margin_iff]
  constructor
  · intro score
    by_cases zero : mass X.N P = 0
    · rw [zero, Nat.mul_zero] at score
      exact .inr (by omega)
    · exact .inl (h.local_iff.mpr (h.mass_iff.mp (by omega)))
  · rintro (localProof | far)
    · have lower := Nat.mul_le_mul_left (t+1) (h.local_mass localProof)
      rw [Nat.mul_one] at lower
      omega
    · omega

-- The same scalar inequality must hold for every world and every enclosure.
theorem unified_master (problem : W → Problem) (D : List ι) (read : W → ι → α)
    (reference : ι → α) (t : Nat) :
    (∀ w, distance D (read w) reference ≤ t → Wins (problem w)) ↔
    Certified problem D read reference t := by
  constructor
  · intro allWins w P h
    apply (h.pay _ _).mpr
    by_cases near : distance D (read w) reference ≤ t
    · exact .inl (h.local_iff.mpr ((closure_duality _).mp (allWins w near) P h))
    · exact .inr (by omega)
  · intro cert w near
    apply (closure_duality _).mpr
    intro P h
    exact h.local_iff.mp (((h.pay _ _).mp (cert w P h)).resolve_right (Nat.not_lt.mpr near))

#print axioms unified_master

-- Two actual seed selections. The observation below sees the selected prime,
-- not the whole path, and never uses primality of its complement.
namespace Example6142
open ArithmeticFiberEnergyTheorem (fiberSum fiberInvolutionEnergy fiberDiffEnergy fiber_two_lift_master)
open CycleReflection (sources signed)
open FiniteSwitching (Row6142 closed_at_6142 forced_failure_at_6142 paths_at_6142)
open Reseeding (Repair repair_at_6142)

def chosen (b : Bool) : Nat := if b then 11 else 5

def task (b : Bool) : Problem where
  N := 6142
  seed p := p = chosen b ∧ ∃ x y : Int, (if b then Repair x y else Row6142 false x y) ∧
    signed x = -1 ∧ signed y = -1 ∧ p ∈ sources (max x y).natAbs
  even := by decide
  valid p h := by
    rw [h.1]
    cases b <;> exact ⟨NonErgodicParityDynamics.isPrimeB_eq_true_iff.mp (by decide),
      by decide, by decide, by decide⟩

theorem admissible (b : Bool) : (task b).seed (chosen b) := by
  refine ⟨rfl, ?_⟩
  cases b
  · obtain ⟨x, y, row, hx, hy, _⟩ := forced_failure_at_6142.2.2
    refine ⟨x, y, row, hx, hy, ?_⟩
    obtain ⟨rfl, rfl⟩ := (paths_at_6142 false).2.2.2 x y row hx hy
    decide
  · obtain ⟨_, _, ⟨x, y, row, hx, hy⟩, src⟩ := repair_at_6142.2.2
    exact ⟨x, y, row, hx, hy, src x y row hx hy⟩

theorem wins (b : Bool) : Wins (task b) ↔ b = true := by
  rw [wins_iff]
  constructor
  · rintro ⟨p, hp, free⟩
    rw [hp.1] at free
    cases b
    · exact False.elim (free (closed_at_6142 5 (by decide)).2)
    · rfl
  · rintro rfl
    exact ⟨11, admissible true, reachable_iff.mp ⟨0, .stop repair_at_6142.2.2.2.1⟩⟩

def weight (b : Bool) (p : Nat) : Int := if p = chosen b then 1 else 0

-- Two coarse energies, optionally followed by the two individual lift masses.
def readout (p m : Nat) (σ : Nat → Nat) (b : Bool) : Nat → Int
  | 0 => fiberInvolutionEnergy [5,11] (· % 6) σ p m (weight b)
  | 1 => fiberDiffEnergy [5,11] (· % 6) p m (weight b)
  | i+2 => fiberSum [5,11] id (weight b) (5+6*i)

theorem sharp (p m : Nat) (hm : 0 < m) (size : p*m = 6) (σ : Nat → Nat)
    (hc : ∀ r, r < p*m → σ r < p*m) (hi : ∀ r, r < p*m → σ (σ r) = r)
    (n t : Nat) (hn : n ≤ 2) :
    let f := readout p m σ
    Certified task (List.range (2+n)) f (f true) t ↔ t < n := by
  have h := fiber_two_lift_master [5,11] id σ p m hm hc hi
    (by rw [size]; simp) (weight false) (weight true) (by
      rw [size]
      intro r _
      simp [fiberSum, ArithmeticFiberEnergyTheorem.sumL, weight, chosen])
  simp only [size, id_eq] at h
  let f := readout p m σ
  have e0 : f false 0 = f true 0 := h.1
  have e1 : f false 1 = f true 1 := h.2.1
  have e2 : f false 2 ≠ f true 2 := by
    change fiberSum [5,11] id (weight false) 5 ≠ fiberSum [5,11] id (weight true) 5
    decide
  have e3 : f false 3 ≠ f true 3 := by
    have balance : f false 2 - f true 2 = f true 3 - f false 3 := h.2.2 5 (by decide)
    omega
  have dist : distance (List.range (2+n)) (f false) (f true) = n := by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;>
      simp [distance, List.range_succ, e0, e1, e2, e3]
  change Certified task _ f (f true) t ↔ _
  rw [← unified_master]
  constructor
  · intro cert
    exact Nat.lt_of_not_le (fun near => Bool.false_ne_true ((wins false).mp
      (cert false (dist.symm ▸ near))))
  · intro bound b near
    apply (wins b).mpr
    cases b
    · omega
    · rfl

#print axioms sharp
end Example6142
end Unified
