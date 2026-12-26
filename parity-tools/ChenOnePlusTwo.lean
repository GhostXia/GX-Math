/-
  parity-tools/ChenOnePlusTwo.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  The Buchstab identity and chen_count_witness apply to abstract flags.
  The arithmetic corollary chen_one_plus_two_witness uses the actual shift N - p
  and requires soundness of each selected candidate. The sieve estimates
  and coverage remain inputs. The numerical margin alone supplies none of them.
-/

namespace ParityTools.ChenOnePlusTwo

/-! ### 0. Self-Contained List Sum Primitives -/

def sumL {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun x acc => f x + acc) 0

theorem sumL_nil {α : Type} (f : α → Int) : sumL ([] : List α) f = 0 := rfl
theorem sumL_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumL (x :: xs) f = f x + sumL xs f := rfl

theorem sumL_add {α : Type} (l : List α) (f g : α → Int) :
    sumL l (fun x => f x + g x) = sumL l f + sumL l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumL_cons, ih]; omega

theorem sumL_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumL l (fun x => c * f x) = c * sumL l f := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih => simp only [sumL_cons, ih, Int.mul_add]

theorem sumL_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) : sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumL_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumL_le_sumL {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) : sumL l f ≤ sumL l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumL_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-! ### 1. Exact Buchstab Sifting & Chen P₂ Partition -/

def dividesB (d n : Nat) : Bool :=
  if d = 0 then n == 0 else n % d == 0

/-- Indicator `1` if `shiftVal p` has no divisor in `ps`, else `0`. -/
def siftedShiftInd (shiftVal : Nat → Nat) (ps : List Nat) (p : Nat) : Int :=
  if ps.all (fun q => !dividesB q (shiftVal p)) then 1 else 0

/-- Count of `p ∈ dom` whose shifted value `shiftVal p` (e.g., `N - p`) is sifted by `ps`. -/
def siftedShiftCount (dom ps : List Nat) (shiftVal : Nat → Nat) : Int :=
  sumL dom (fun p => siftedShiftInd shiftVal ps p)

/-- Single-prime Buchstab step on shifted values `shiftVal p`. -/
theorem buchstab_shift_step (dom base : List Nat) (q : Nat) (shiftVal : Nat → Nat) :
    siftedShiftCount dom base shiftVal =
    siftedShiftCount dom (q :: base) shiftVal +
    sumL dom (fun p => if dividesB q (shiftVal p) then siftedShiftInd shiftVal base p else 0) := by
  unfold siftedShiftCount
  rw [← sumL_add]
  apply sumL_congr; intro p _
  unfold siftedShiftInd
  simp only [List.all_cons]
  by_cases hq : dividesB q (shiftVal p) = true <;>
  by_cases hb : base.all (fun r => !dividesB r (shiftVal p)) = true <;>
    simp [hq, hb]

/-- Recursive Buchstab subtraction sum over a list of intermediate primes `ps`. -/
def buchstabShiftSub (dom base : List Nat) (shiftVal : Nat → Nat) : List Nat → Int
  | [] => 0
  | q :: rest =>
      sumL dom (fun p => if dividesB q (shiftVal p) then siftedShiftInd shiftVal base p else 0) +
      buchstabShiftSub dom (q :: base) shiftVal rest

/-- **Exact Buchstab Identity for Shifted Prime Candidates (`N - p`)**:
    `S(dom, base) = S(dom, ps.reverse ++ base) + buchstabShiftSub dom base ps`. -/
theorem buchstab_shift_identity (dom : List Nat) (shiftVal : Nat → Nat) :
    ∀ (ps base : List Nat),
    siftedShiftCount dom base shiftVal =
    siftedShiftCount dom (ps.reverse ++ base) shiftVal +
    buchstabShiftSub dom base shiftVal ps := by
  intro ps
  induction ps with
  | nil => intro base; simp [buchstabShiftSub]
  | cons q rest ih =>
    intro base
    have h1 := buchstab_shift_step dom base q shiftVal
    have h2 := ih (q :: base)
    have hrev : (q :: rest).reverse ++ base = rest.reverse ++ (q :: base) := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev]
    unfold buchstabShiftSub
    omega

/-- Covering the survivors by two flags bounds their count by the sum of flag counts. -/
theorem chen_p2_partition_bound (dom fullPs : List Nat) (shiftVal : Nat → Nat)
    (isP2 isTriple : Nat → Bool)
    (hcover : ∀ p ∈ dom,
      fullPs.all (fun q => !dividesB q (shiftVal p)) = true →
      isP2 p = true ∨ isTriple p = true) :
    siftedShiftCount dom fullPs shiftVal ≤
    sumL dom (fun p => if isP2 p then (1 : Int) else 0) +
    sumL dom (fun p => if isTriple p then (1 : Int) else 0) := by
  unfold siftedShiftCount
  rw [← sumL_add]
  apply sumL_le_sumL; intro p hp
  unfold siftedShiftInd
  cases hs : fullPs.all (fun q => !dividesB q (shiftVal p)) with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases isP2 p <;> cases isTriple p <;> simp
  | true =>
    simp only [ite_true]
    rcases hcover p hp hs with h2 | h3
    · cases isTriple p <;> simp [h2]
    · cases isP2 p <;> simp [h3]

/-- Witness extraction from a positive `0/1` count over a list `dom`. -/
theorem exists_mem_of_count_pos (dom : List Nat) (pred : Nat → Bool)
    (hpos : 0 < sumL dom (fun p => if pred p then (1 : Int) else 0)) :
    ∃ p ∈ dom, pred p = true := by
  induction dom with
  | nil => simp [sumL_nil] at hpos
  | cons x xs ih =>
    simp only [sumL_cons] at hpos
    cases hx : pred x with
    | true => exact ⟨x, List.mem_cons_self .., hx⟩
    | false =>
      simp only [hx, Bool.false_eq_true, ite_false] at hpos
      have ⟨p, hp, hpt⟩ := ih (by omega)
      exact ⟨p, List.mem_cons_of_mem _ hp, hpt⟩

/-! ### 2. Counting and arithmetic witnesses -/

/-- A positive margin forces the first flag on some candidate. -/
theorem chen_count_witness
    (dom base ps : List Nat) (shiftVal : Nat → Nat)
    (isP2 isTriple : Nat → Bool)
    (D L_main U_buch U_triple : Int)
    (hD : 0 < D)
    (hcover : ∀ p ∈ dom,
      (ps.reverse ++ base).all (fun q => !dividesB q (shiftVal p)) = true →
      isP2 p = true ∨ isTriple p = true)
    (hMain : L_main ≤ D * siftedShiftCount dom base shiftVal)
    (hBuch : D * buchstabShiftSub dom base shiftVal ps ≤ U_buch)
    (hTrip : D * sumL dom (fun p => if isTriple p then (1 : Int) else 0) ≤ U_triple)
    (hMargin : U_buch + U_triple < L_main) :
    ∃ p ∈ dom, isP2 p = true := by
  have hbuch_id := buchstab_shift_identity dom shiftVal ps base
  have hpart := chen_p2_partition_bound dom (ps.reverse ++ base) shiftVal isP2 isTriple hcover
  have hD_nonneg : 0 ≤ D := by omega
  have hmul :
      D * siftedShiftCount dom (ps.reverse ++ base) shiftVal ≤
      D * (sumL dom (fun p => if isP2 p then (1 : Int) else 0) +
           sumL dom (fun p => if isTriple p then (1 : Int) else 0)) :=
    Int.mul_le_mul_of_nonneg_left hpart hD_nonneg
  have hdist1 :
      D * (sumL dom (fun p => if isP2 p then (1 : Int) else 0) +
           sumL dom (fun p => if isTriple p then (1 : Int) else 0)) =
      D * sumL dom (fun p => if isP2 p then (1 : Int) else 0) +
      D * sumL dom (fun p => if isTriple p then (1 : Int) else 0) :=
    Int.mul_add D _ _
  have hdist2 :
      D * siftedShiftCount dom base shiftVal =
      D * siftedShiftCount dom (ps.reverse ++ base) shiftVal +
      D * buchstabShiftSub dom base shiftVal ps := by
    rw [hbuch_id, Int.mul_add]
  have hDp2_pos : 0 < D * sumL dom (fun p => if isP2 p then (1 : Int) else 0) := by omega
  have hp2_pos : 0 < sumL dom (fun p => if isP2 p then (1 : Int) else 0) := by
    by_cases h : 0 < sumL dom (fun p => if isP2 p then (1 : Int) else 0)
    · exact h
    · have hle : sumL dom (fun p => if isP2 p then (1 : Int) else 0) ≤ 0 := by omega
      have hneg : 0 ≤ D * (-sumL dom (fun p => if isP2 p then (1 : Int) else 0)) :=
        Int.mul_nonneg hD_nonneg (by omega)
      have heq : D * (-sumL dom (fun p => if isP2 p then (1 : Int) else 0)) =
          -(D * sumL dom (fun p => if isP2 p then (1 : Int) else 0)) := Int.mul_neg D _
      omega
  exact exists_mem_of_count_pos dom isP2 hp2_pos

def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-- A prime or a product of two primes, allowing repeated factors. -/
def IsP2 (n : Nat) : Prop :=
  IsPrime n ∨ ∃ a b, IsPrime a ∧ IsPrime b ∧ n = a * b

/-- Conditional 1+2 criterion for the actual complement of a prime. -/
theorem chen_one_plus_two_witness
    (N : Nat) (dom base ps : List Nat) (isP2 isTriple : Nat → Bool)
    (D L_main U_buch U_triple : Int)
    (hSound : ∀ p ∈ dom, isP2 p = true → IsPrime p ∧ IsP2 (N - p))
    (hD : 0 < D)
    (hcover : ∀ p ∈ dom,
      (ps.reverse ++ base).all (fun q => !dividesB q (N - p)) = true →
      isP2 p = true ∨ isTriple p = true)
    (hMain : L_main ≤ D * siftedShiftCount dom base (fun p => N - p))
    (hBuch : D * buchstabShiftSub dom base (fun p => N - p) ps ≤ U_buch)
    (hTrip : D * sumL dom (fun p => if isTriple p then (1 : Int) else 0) ≤ U_triple)
    (hMargin : U_buch + U_triple < L_main) :
    ∃ p ∈ dom, IsPrime p ∧ IsP2 (N - p) := by
  obtain ⟨p, hp, h⟩ := chen_count_witness dom base ps (fun p => N - p) isP2 isTriple
    D L_main U_buch U_triple hD hcover hMain hBuch hTrip hMargin
  exact ⟨p, hp, hSound p hp h⟩

example : ∃ p ∈ [2], IsPrime p ∧ IsP2 (6 - p) := by
  have h2 : IsPrime 2 := by
    refine ⟨by decide, fun d hd => ?_⟩
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd
    omega
  apply chen_one_plus_two_witness 6 [2] [] [] (fun _ => true) (fun _ => false) 1 1 0 0
  · intro p hp _
    have : p = 2 := by simpa using hp
    subst p
    exact ⟨h2, Or.inr ⟨2, 2, h2, h2, rfl⟩⟩
  · decide
  · exact fun _ _ _ => Or.inl rfl
  all_goals decide

example : ¬ (IsPrime 4 ∧ IsP2 (12 - 4)) := by
  intro h
  have := h.1.2 2 (by decide)
  omega

/-- Arithmetic check of a sample margin only. -/
theorem chen_1973_margin_positive : 2100 + 1132 < (6931 : Int) := by decide

end ParityTools.ChenOnePlusTwo

#print axioms ParityTools.ChenOnePlusTwo.buchstab_shift_identity
#print axioms ParityTools.ChenOnePlusTwo.chen_p2_partition_bound
#print axioms ParityTools.ChenOnePlusTwo.chen_count_witness
#print axioms ParityTools.ChenOnePlusTwo.chen_one_plus_two_witness
#print axioms ParityTools.ChenOnePlusTwo.chen_1973_margin_positive
