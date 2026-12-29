import RobustObservability

/- Signed energy separation (Part D) and global-statistics-to-local-witness extraction (Part E).
   Built on `RobustObservability` with no primes, moduli, or Goldbach-specific assumptions. -/
namespace Unified.SignedEnergy

open GXMath.Unified.Robust (sumL innerD normSqD robust_dual_error_separation sumL_const
  sumL_mul_left sumL_congr sumL_add sumL_nil sumL_cons)

section PartD

variable {ι : Type}

/-- Part D core: from `Y = Z + G + L`, kernel annihilation `⟨v, G⟩ = 0`, controlled
    energy `‖L‖² ≤ E`, and strict margin `‖v‖² * E < (⟨v, Y⟩ - m)²` with `m < ⟨v, Y⟩`,
    deduce strict separation `m < ⟨v, Z⟩`. -/
theorem signed_separation_from_robust (D : List ι)
    (Y Z G L v : ι → Int) (E m : Int)
    (hdecomp : ∀ x ∈ D, Y x = Z x + G x + L x)
    (hker : innerD D v G = 0)
    (hL2 : normSqD D L ≤ E)
    (hM : m < innerD D v Y)
    (hmargin : normSqD D v * E < (innerD D v Y - m) * (innerD D v Y - m)) :
    m < innerD D v Z :=
  robust_dual_error_separation D Y Z G L v E m hdecomp hker hL2 hM hmargin

/-- Integer slack form of `signed_separation_from_robust`. -/
theorem signed_margin_lower_bound (D : List ι)
    (Y Z G L v : ι → Int) (E m : Int)
    (hdecomp : ∀ x ∈ D, Y x = Z x + G x + L x)
    (hker : innerD D v G = 0)
    (hL2 : normSqD D L ≤ E)
    (hM : m < innerD D v Y)
    (hmargin : normSqD D v * E < (innerD D v Y - m) * (innerD D v Y - m)) :
    m + 1 ≤ innerD D v Z := by
  have h := signed_separation_from_robust D Y Z G L v E m hdecomp hker hL2 hM hmargin
  omega

/-- Symmetric upper-margin separation: `⟨v, Y⟩ < m` with `‖v‖² * E < (m - ⟨v, Y⟩)²`
    forces `⟨v, Z⟩ < m`. -/
theorem signed_upper_separation (D : List ι)
    (Y Z G L v : ι → Int) (E m : Int)
    (hdecomp : ∀ x ∈ D, Y x = Z x + G x + L x)
    (hker : innerD D v G = 0)
    (hL2 : normSqD D L ≤ E)
    (hM : innerD D v Y < m)
    (hmargin : normSqD D v * E < (m - innerD D v Y) * (m - innerD D v Y)) :
    innerD D v Z < m := by
  have hnegY : innerD D (fun x => -v x) Y = -innerD D v Y := by
    unfold innerD
    have hrew : sumL D (fun x => -v x * Y x) = sumL D (fun x => (-1) * (v x * Y x)) := by
      apply sumL_congr; intro x _; grind
    rw [hrew, sumL_mul_left]; omega
  have hnegZ : innerD D (fun x => -v x) Z = -innerD D v Z := by
    unfold innerD
    have hrew : sumL D (fun x => -v x * Z x) = sumL D (fun x => (-1) * (v x * Z x)) := by
      apply sumL_congr; intro x _; grind
    rw [hrew, sumL_mul_left]; omega
  have hnegG : innerD D (fun x => -v x) G = 0 := by
    unfold innerD
    have hrew : sumL D (fun x => -v x * G x) = sumL D (fun x => (-1) * (v x * G x)) := by
      apply sumL_congr; intro x _; grind
    rw [hrew, sumL_mul_left]
    change (-1) * innerD D v G = 0
    rw [hker]; omega
  have hnorm : normSqD D (fun x => -v x) = normSqD D v := by
    unfold normSqD
    apply sumL_congr; intro x _; exact Int.neg_mul_neg (v x) (v x)
  have hres := signed_separation_from_robust D Y Z G L (fun x => -v x) E (-m)
    hdecomp hnegG hL2 (by rw [hnegY]; omega)
    (by
      rw [hnorm, hnegY]
      have heq : (-innerD D v Y - -m) = m - innerD D v Y := by omega
      rw [heq]; exact hmargin)
  rw [hnegZ] at hres
  omega

/-- Sharpness at the Cauchy–Schwarz equality boundary: when `L = -c * v`, the error
    energy hits exact equality `‖v‖² * ‖L‖² = ⟨v, L⟩²`, and `⟨v, L⟩ = -(c * ‖v‖²)`.
    So replacing strict `<` with `≤` allows `⟨v, Z⟩ = m` (strict separation fails). -/
theorem signed_separation_tight_boundary (D : List ι) (v : ι → Int) (c : Int) :
    let L : ι → Int := fun x => -(c * v x)
    innerD D v L = -(c * normSqD D v) ∧
    normSqD D L = c * c * normSqD D v ∧
    normSqD D v * normSqD D L = innerD D v L * innerD D v L := by
  intro L
  have hinner : innerD D v L = -(c * normSqD D v) := by
    unfold innerD normSqD
    have hrew : sumL D (fun x => v x * L x) = sumL D (fun x => (-c) * (v x * v x)) := by
      apply sumL_congr; intro x _; dsimp [L]; grind
    rw [hrew, sumL_mul_left]; grind
  have hnorm : normSqD D L = c * c * normSqD D v := by
    unfold normSqD
    have hrew : sumL D (fun x => L x * L x) = sumL D (fun x => (c * c) * (v x * v x)) := by
      apply sumL_congr; intro x _; dsimp [L]; grind
    rw [hrew, sumL_mul_left]
  refine ⟨hinner, hnorm, ?_⟩
  rw [hnorm, hinner]; grind

/-- Non-circular public contrast vector: any zero-mean vector `v` annihilates every
    constant kernel drift `G x = c` without looking at `Z`. -/
theorem constant_kernel_annihilated (D : List ι) (v G : ι → Int) (c : Int)
    (hconst : ∀ x ∈ D, G x = c) (hzero : sumL D v = 0) :
    innerD D v G = 0 := by
  unfold innerD
  have hrew : sumL D (fun x => v x * G x) = sumL D (fun x => c * v x) := by
    apply sumL_congr; intro x hx; rw [hconst x hx]; grind
  rw [hrew, sumL_mul_left, hzero]; omega

/-- Two-world separation: if world 1 clears `m` from below and world 2 stays at or below
    `m`, then their true signals must differ at some coordinate of `D`. -/
theorem robust_separates_worlds (D : List ι)
    (Y₁ Z₁ G₁ L₁ Z₂ v : ι → Int) (E₁ m : Int)
    (hdecomp₁ : ∀ x ∈ D, Y₁ x = Z₁ x + G₁ x + L₁ x)
    (hker₁ : innerD D v G₁ = 0)
    (hL₁ : normSqD D L₁ ≤ E₁)
    (hM₁ : m < innerD D v Y₁)
    (hmargin₁ : normSqD D v * E₁ < (innerD D v Y₁ - m) * (innerD D v Y₁ - m))
    (hupper₂ : innerD D v Z₂ ≤ m) :
    m < innerD D v Z₁ ∧ ∃ x ∈ D, Z₁ x ≠ Z₂ x := by
  have hpos := signed_separation_from_robust D Y₁ Z₁ G₁ L₁ v E₁ m
    hdecomp₁ hker₁ hL₁ hM₁ hmargin₁
  refine ⟨hpos, ?_⟩
  apply Classical.byContradiction
  intro hnone
  have heq : innerD D v Z₁ = innerD D v Z₂ := by
    unfold innerD
    apply sumL_congr
    intro x hx
    have hx_eq : Z₁ x = Z₂ x := by
      apply Classical.byContradiction
      intro hne
      exact hnone ⟨x, hx, hne⟩
    rw [hx_eq]
  omega

end PartD

section PartE

variable {α ι : Type}

/-- Part E core: global lower bound `L ≤ T` minus leakage upper bound `T_out ≤ U < L`
    forces positive local mass `0 < L - U ≤ T_P`. -/
theorem local_pos_of_leakage_bound {T T_P T_out L U : Int}
    (hsplit : T = T_P + T_out) (hlow : L ≤ T) (hleak : T_out ≤ U) (hgap : U < L) :
    L - U ≤ T_P ∧ 0 < T_P := by
  omega

/-- Scaled defect-ledger variant matching `universal_energy_precipitation_mother`. -/
theorem scaled_local_pos_of_leakage_bound {Q T_P Main D_leak : Int}
    (hQ : 0 < Q) (hledger : Q * Main ≤ Q * T_P + D_leak) (hbeat : D_leak < Q * Main) :
    Q * Main - D_leak ≤ Q * T_P ∧ 0 < T_P := by
  refine ⟨by omega, ?_⟩
  by_cases hpos : 0 < T_P
  · exact hpos
  · have hmul := Int.mul_nonneg (by omega : 0 ≤ Q) (by omega : 0 ≤ -T_P)
    rw [Int.mul_neg] at hmul
    omega

/-- Local positivity-to-witness extraction: if `0 < sumL P w` on a finite target subset
    `P`, then some element of `P` has strictly positive weight `0 < w x`. -/
theorem exists_local_witness_of_sum_pos (P : List α) (w : α → Int) (Witness : α → Prop)
    (hwit : ∀ x ∈ P, 0 < w x → Witness x) (hpos : 0 < sumL P w) :
    ∃ x ∈ P, 0 < w x ∧ Witness x := by
  induction P with
  | nil =>
    change 0 < (0 : Int) at hpos
    omega
  | cons a xs ih =>
    rw [sumL_cons] at hpos
    by_cases ha : 0 < w a
    · exact ⟨a, List.mem_cons_self, ha, hwit a List.mem_cons_self ha⟩
    · obtain ⟨x, hx, hwx, hw⟩ := ih (fun y hy => hwit y (List.mem_cons_of_mem a hy)) (by omega)
      exact ⟨x, List.mem_cons_of_mem a hx, hwx, hw⟩

/-- End-to-end `D → E` chain: robust signed separation certifies `m < ⟨v, Z⟩`;
    subtracting an independent leakage cap `T_out ≤ m` extracts a genuine existential
    witness `∃ x ∈ P, 0 < f x ∧ Witness x` inside the target subset `P`. -/
theorem robust_signed_to_local_witness (D : List ι) (P : List α)
    (Y Z G L v : ι → Int) (f : α → Int) (Witness : α → Prop)
    (E m T_out : Int)
    (hdecomp : ∀ x ∈ D, Y x = Z x + G x + L x)
    (hker : innerD D v G = 0)
    (hL2 : normSqD D L ≤ E)
    (hM : m < innerD D v Y)
    (hmargin : normSqD D v * E < (innerD D v Y - m) * (innerD D v Y - m))
    (hsplit : innerD D v Z = sumL P f + T_out)
    (hleak : T_out ≤ m)
    (hwit : ∀ x ∈ P, 0 < f x → Witness x) :
    m < innerD D v Z ∧ ∃ x ∈ P, 0 < f x ∧ Witness x := by
  have hsep := signed_separation_from_robust D Y Z G L v E m hdecomp hker hL2 hM hmargin
  have hloc := (local_pos_of_leakage_bound hsplit (by omega : m + 1 ≤ innerD D v Z)
    hleak (by omega : m < m + 1)).2
  exact ⟨hsep, exists_local_witness_of_sum_pos P f Witness hwit hloc⟩

end PartE

end Unified.SignedEnergy
