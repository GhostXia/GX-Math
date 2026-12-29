import fusion.SignedEnergy
import fusion.Choice
import fusion.Unified
import RobustObservability
import HorizonAndPrecipitationGrandMaster

/- Acceptance witnesses, end-to-end `D → E → C` chain, and ProofMesh-inspired
   cross-domain instantiations for Round 3 (`D → E`). -/
namespace Unified.SignedEnergy.Examples

open GXMath.Unified.Robust (sumL innerD normSqD sumL_cons sumL_nil
  box_periodic_cancellation_bound)
open HorizonAndPrecipitationGrandMaster (SharedHorizonEscapeContext
  Pathway1_TrilinearLift Pathway2_ParallelOsmosis Pathway3_GUERepulsion
  Pathway4_HeavyCoreImmunity horizon_escape_four_pathway_master sumI)

section PartDWitnesses

def dom4 : List Nat := [0, 1, 2, 3]

/-- Public zero-mean contrast vector chosen before observing `Z`. -/
def vContrast : Nat → Int
  | 0 => 1
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | _ => 0

def gConst100 : Nat → Int := fun _ => 100

def zPos : Nat → Int
  | 0 => 1
  | 2 => -1
  | _ => 0

def lPos : Nat → Int
  | 0 => 1
  | 3 => -1
  | _ => 0

def yPos : Nat → Int := fun i => zPos i + gConst100 i + lPos i

/-- Part D positive witness: BOTH kernel error `G` (nonzero, `100` everywhere) and
    controlled error `L` (nonzero, `‖L‖² = 2 ≤ E = 2`) are active, yet public contrast
    `v = [1, 1, -1, -1]` certifies `1 < ⟨v, Z⟩` (`‖v‖² * E = 8 < 9 = (4 - 1)²`). -/
theorem pos_dual_error_example :
    gConst100 0 ≠ 0 ∧ lPos 0 ≠ 0 ∧
    innerD dom4 vContrast gConst100 = 0 ∧
    normSqD dom4 lPos = 2 ∧
    1 < innerD dom4 vContrast zPos := by
  have hker : innerD dom4 vContrast gConst100 = 0 :=
    constant_kernel_annihilated dom4 vContrast gConst100 100
      (fun _ _ => rfl) (by decide)
  have hsep : 1 < innerD dom4 vContrast zPos :=
    signed_separation_from_robust dom4 yPos zPos gConst100 lPos vContrast 2 1
      (fun _ _ => rfl) hker (by decide) (by decide) (by decide)
  exact ⟨by decide, by decide, hker, by decide, hsep⟩

def zNeg : Nat → Int
  | 0 => 1
  | _ => 0

/-- Opposite-direction error achieving exact Cauchy–Schwarz equality (`c = -1`). -/
def lOpp : Nat → Int := fun i => -((-1) * vContrast i)

def yNeg : Nat → Int := fun i => zNeg i + gConst100 i + lOpp i

/-- Part D negative & boundary-sharpness witness: at exact equality
    `‖v‖² * E = 16 = (⟨v, Y⟩ - m)²`, equal-energy opposite-direction noise yields
    `⟨v, Z⟩ = 1 = m`, so strict `<` in `signed_separation_from_robust` cannot be weakened to `≤`. -/
theorem neg_equal_energy_opposite_direction :
    normSqD dom4 vContrast = 4 ∧
    normSqD dom4 lOpp = 4 ∧
    innerD dom4 vContrast yNeg = 5 ∧
    normSqD dom4 vContrast * normSqD dom4 lOpp =
      (innerD dom4 vContrast yNeg - 1) * (innerD dom4 vContrast yNeg - 1) ∧
    innerD dom4 vContrast zNeg = 1 ∧
    ¬ (1 < innerD dom4 vContrast zNeg) := by
  have htight := signed_separation_tight_boundary dom4 vContrast (-1)
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide⟩
  decide

/- Note (honest naming per `GX-Genesis §6.6`): choosing `v` or `m` from the unknown target
   label reduces `signed_separation_from_robust` to an equivalence rewrite (like
   `Unified.margin_iff`). Here `vContrast = [1, 1, -1, -1]` is fixed publicly before
   observing `zPos` or `zNeg`. -/

end PartDWitnesses

section PartEWitnesses

/-- Part E boundary counterexample: global total `T = 10 > 0` does NOT force a positive
    witness inside target subset `P = [0, 1]` when all mass lies outside `P`. -/
theorem global_pos_local_zero_counterexample :
    let w : Nat → Int := fun i => if i < 2 then 0 else 5
    0 < sumL dom4 w ∧ sumL [0, 1] w = 0 ∧ ¬ ∃ x ∈ [0, 1], 0 < w x := by
  intro w
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨x, hx, hpos⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [w] at hpos

/-- Zero-mean period-3 kernel bounded by `1`. -/
def per3 (n : Nat) : Int :=
  match n % 3 with
  | 0 => 1
  | 1 => -1
  | _ => 0

/-- Part E analytic leakage channel: derive `|T_out| ≤ 1` directly from
    `RobustObservability.box_periodic_cancellation_bound` (`q = 3, B = 1, S = 0, H = 7`),
    then force `0 < T_P` and extract a local witness when global `T ≥ 3`. -/
theorem short_box_periodic_leakage_channel (P : List Nat) (f : Nat → Int)
    (Witness : Nat → Prop) (hwit : ∀ x ∈ P, 0 < f x → Witness x)
    (hlow : 3 ≤ sumL P f + sumL (List.range 7) (fun i => per3 (0 + i))) :
    sumL (List.range 7) (fun i => per3 (0 + i)) ≤ 1 ∧
    ∃ x ∈ P, 0 < f x ∧ Witness x := by
  have hper : ∀ n, per3 (n + 3) = per3 n := by
    intro n; unfold per3; simp [Nat.add_mod_right]
  have hbound : ∀ n, -1 ≤ per3 n ∧ per3 n ≤ 1 := by
    intro n; unfold per3
    have hmod : n % 3 < 3 := Nat.mod_lt n (by decide)
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h <;>
      rw [h] <;> decide
  have hzero : sumL (List.range 3) (fun i => per3 (0 + i)) = 0 := by decide
  have hbox := box_periodic_cancellation_bound per3 3 1 (by decide) hper hbound 0 7
  have hleak : sumL (List.range 7) (fun i => per3 (0 + i)) ≤ 1 := by
    have hr := hbox.2
    rw [hzero] at hr
    omega
  have hpos : 0 < sumL P f := (local_pos_of_leakage_bound rfl hlow hleak (by decide)).2
  exact ⟨hleak, exists_local_witness_of_sum_pos P f Witness hwit hpos⟩

/-- Part E pre-chosen scale control for `Unified.Four`: fix `scale = 1` BEFORE knowing
    which of the four pathways in `horizon_escape_four_pathway_master` fires. -/
theorem four_prechosen_scale_control (c : SharedHorizonEscapeContext) (massVal : Nat)
    (subcase : Pathway1_TrilinearLift c ∨ Pathway2_ParallelOsmosis c ∨
      Pathway3_GUERepulsion c ∨ Pathway4_HeavyCoreImmunity c)
    (cells : ∀ i ∈ c.B, c.R_2 i ≤ (1 * massVal : Nat))
    (cubic : c.S * c.R_min + sumI c.m (fun a => c.F a * (c.F a * c.F a)) ≤ (1 * massVal : Nat))
    (tax : c.A ≤ (1 * massVal : Nat)) :
    0 < massVal := by
  have hpos : 0 < ((1 * massVal : Nat) : Int) := by
    rcases (horizon_escape_four_pathway_master c subcase).2 with h | ⟨p, hp, h⟩ | h
    · exact Int.lt_of_lt_of_le h cubic
    · exact Int.lt_of_lt_of_le h (cells p hp)
    · exact Int.lt_of_lt_of_le h tax
  omega

end PartEWitnesses

section EndToEndDEC

/-- Shared two-world input linking Part D (signed separation), Part E (local witness),
    and Round 1 Part C (conflict elimination). -/
def zWorld (w : Bool) : Nat → Int := if w then zPos else fun _ => 0
def yWorld (w : Bool) : Nat → Int := fun i => zWorld w i + gConst100 i + lPos i

def worldActOK (w a : Bool) : Prop := w = a

/-- Blind observation: no common action exists on `{false, true}` (certified by `Conflict.refute`). -/
theorem dec_blind_conflict :
    ¬ Unified.Choice.Common [false, true] worldActOK (fun _ => True) := by
  have hconf : Unified.Choice.Conflict [false, true] worldActOK [false, true] := by
    intro a ha
    cases a
    · exact ⟨true, by decide, by simp [worldActOK]⟩
    · exact ⟨false, by decide, by simp [worldActOK]⟩
  exact hconf.refute (fun _ _ => trivial)

/-- End-to-end `D → E → C` chain on the same input:
    1. Step D: public zero-mean `vContrast` separates `true` from `false` despite nonzero `G, L`;
    2. Step E: subtracting leakage `T_out ≤ 1` extracts a local witness in `P = [0, 2]`;
    3. Step C: querying the certified bit `1 < ⟨v, Z⟩` gives a common action on every fiber. -/
theorem dec_chain_eliminates_conflict :
    (1 < innerD dom4 vContrast (zWorld true) ∧ ∃ x ∈ dom4, zWorld true x ≠ zWorld false x) ∧
    (∃ x ∈ [0, 2], 0 < vContrast x * zWorld true x) ∧
    (∀ y : Bool, Unified.Choice.Common [false, true] worldActOK
      (fun w => decide (1 < innerD dom4 vContrast (zWorld w)) = y)) := by
  have hker : innerD dom4 vContrast gConst100 = 0 :=
    constant_kernel_annihilated dom4 vContrast gConst100 100 (fun _ _ => rfl) (by decide)
  have hD := robust_separates_worlds dom4 (yWorld true) (zWorld true) gConst100 lPos
    (zWorld false) vContrast 2 1 (fun _ _ => rfl) hker (by decide) (by decide) (by decide)
    (by decide)
  have hE := robust_signed_to_local_witness dom4 [0, 2]
    (yWorld true) (zWorld true) gConst100 lPos vContrast
    (fun x => vContrast x * zWorld true x) (fun x => 0 < vContrast x * zWorld true x)
    2 1 0 (fun _ _ => rfl) hker (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun _ _ h => h)
  refine ⟨hD, ?_, ?_⟩
  · obtain ⟨x, hx, hpos, _⟩ := hE.2
    exact ⟨x, hx, hpos⟩
  · intro y
    cases y
    · refine ⟨false, by decide, fun w hw => ?_⟩
      cases w
      · rfl
      · have htrue : decide (1 < innerD dom4 vContrast (zWorld true)) = true := by decide
        rw [htrue] at hw; cases hw
    · refine ⟨true, by decide, fun w hw => ?_⟩
      cases w
      · have hfalse : decide (1 < innerD dom4 vContrast (zWorld false)) = false := by decide
        rw [hfalse] at hw; cases hw
      · rfl

end EndToEndDEC

section ProofMeshCrossDomain

/-- Non-arithmetic graph-pricing witness inspired by ProofMesh `L-erdos-p583 :: qdz583_priced_residual_cycles`:
    when total root demand exceeds total non-negative path-neighbor prices `∑ b y < ∑ demand a`,
    Part E forces at least one root `a ∈ W` with strictly positive unpaid demand. -/
theorem p583_signed_pricing_violation :
    let W : List Nat := [0, 1]
    let demand : Nat → Int := fun _ => 1
    let paid : Nat → Int := fun y => if y = 0 then 1 else 0
    sumL W paid < sumL W demand ∧
    ∃ a ∈ W, 0 < demand a - paid a := by
  intro W demand paid
  have hlt : sumL W paid < sumL W demand := by decide
  have hsplit : sumL W demand = sumL W (fun a => demand a - paid a) + sumL W paid := by
    change (2 : Int) = 1 + 1; decide
  have hpos := (local_pos_of_leakage_bound hsplit (Int.le_refl _) (Int.le_refl _) hlt).2
  obtain ⟨a, ha, hp, _⟩ :=
    exists_local_witness_of_sum_pos W (fun a => demand a - paid a) (fun a => 0 < demand a - paid a)
      (fun _ _ h => h) hpos
  exact ⟨hlt, a, ha, hp⟩

/-- Non-arithmetic divisor-bucket witness inspired by ProofMesh `L-erdos-p375 :: p375_qdz_divisor_packing`:
    when global divisor count `T ≥ 4` splits into non-overflow primes `A_hit` plus bounded
    overflow leakage `B_overflow ≤ 1 < 4`, Part E forces a local non-overflow prime witness. -/
theorem p375_local_prime_bucket_witness :
    let P : List Nat := [2, 3, 5, 7]
    let nonOverflow : Nat → Int := fun p => if p = 7 then 0 else 1
    let B_overflow : Int := 1
    4 ≤ sumL P nonOverflow + B_overflow ∧
    B_overflow ≤ 1 ∧
    ∃ p ∈ P, 0 < nonOverflow p := by
  intro P nonOverflow B_overflow
  have hlow : 4 ≤ sumL P nonOverflow + B_overflow := by decide
  have hpos := (local_pos_of_leakage_bound rfl hlow (Int.le_refl B_overflow) (by decide : B_overflow < 4)).2
  obtain ⟨p, hp, hnp, _⟩ :=
    exists_local_witness_of_sum_pos P nonOverflow (fun p => 0 < nonOverflow p) (fun _ _ h => h) hpos
  exact ⟨hlow, Int.le_refl _, p, hp, hnp⟩

end ProofMeshCrossDomain

end Unified.SignedEnergy.Examples
