/- Fixed queries. W is the type of possible worlds. Only the action menu needs
   a finite enumeration. S includes legality and the action budget. -/
namespace Unified

-- Repeated coordinates count as repeated measurements.
def distance {ι α : Type} [DecidableEq α] (D : List ι) (u v : ι → α) : Nat :=
  (D.filter (fun i => decide (u i ≠ v i))).length

namespace Choice
variable {W A ι α β Y : Type} {acts : List A} {S : W → A → Prop} {F : W → Prop}

def Common (acts : List A) (S : W → A → Prop) (F : W → Prop) :=
  ∃ a ∈ acts, ∀ w, F w → S w a

def Conflict (acts : List A) (S : W → A → Prop) (U : List W) :=
  ∀ a ∈ acts, ∃ w ∈ U, ¬ S w a

def Minimal (acts : List A) (S : W → A → Prop) (U : List W) :=
  Conflict acts S U ∧ ∀ V, V ⊆ U → Conflict acts S V → U ⊆ V

theorem Conflict.refute {U : List W} (bad : Conflict acts S U) (sub : ∀ w ∈ U, F w) :
    ¬ Common acts S F := by
  rintro ⟨a, ha, ok⟩
  obtain ⟨w, hw, fail⟩ := bad a ha
  exact fail (ok w (sub w hw))

theorem singleton (u : W) :
    Common acts S (fun w => w = u) ↔ ∃ a ∈ acts, S u a := by simp [Common]

theorem dead {u : W} (hu : F u) (none : ∀ a ∈ acts, ¬ S u a) : ¬ Common acts S F := by
  rintro ⟨a, ha, ok⟩
  exact none a ha (ok u hu)

theorem empty (ne : acts ≠ []) (void : ¬ ∃ w, F w) : Common acts S F := by
  obtain ⟨a, ha⟩ := acts.exists_mem_of_ne_nil ne
  exact ⟨a, ha, fun w hw => False.elim (void ⟨w, hw⟩)⟩

-- Pick a counterexample per action, keeping each world only once.
theorem small (fail : ¬ Common acts S F) :
    ∃ U : List W, U.Nodup ∧ U.length ≤ acts.length ∧ (∀ w ∈ U, F w) ∧ Conflict acts S U := by
  induction acts with
  | nil => exact ⟨[], by simp [Conflict]⟩
  | cons a acts ih =>
    obtain ⟨U, nd, bound, sub, bad⟩ := ih fun ⟨b, hb, ok⟩ =>
      fail ⟨b, List.mem_cons_of_mem a hb, ok⟩
    have h : ¬ ∀ w, F w → S w a := fun ok => fail ⟨a, by simp, ok⟩
    obtain ⟨w, hw⟩ := Classical.not_forall.mp h
    obtain ⟨fw, miss⟩ := Classical.not_imp.mp hw
    by_cases mem : w ∈ U
    · refine ⟨U, nd, by simp; omega, sub, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨w, mem, miss⟩
      · exact bad b hb
    · refine ⟨w :: U, List.nodup_cons.mpr ⟨mem, nd⟩, by simpa, ?_, ?_⟩
      · simpa using And.intro fw sub
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨w, by simp, miss⟩
      obtain ⟨v, hv, hv'⟩ := bad b hb
      exact ⟨v, List.mem_cons_of_mem w hv, hv'⟩

private theorem shrink (U : List W) (nd : U.Nodup) (bad : Conflict acts S U) :
    ∃ V : List W, V.Nodup ∧ V ⊆ U ∧ Minimal acts S V := by
  classical
  by_cases h : Minimal acts S U
  · exact ⟨U, nd, List.Subset.refl _, h⟩
  simp only [Minimal, bad, true_and, Classical.not_forall] at h
  obtain ⟨V, hv, bv, strict⟩ := h
  let T := U.filter (fun w => decide (w ∈ V))
  have sub : T ⊆ U := List.filter_sublist.subset
  have lt : T.length < U.length := by
    apply Nat.lt_of_not_ge
    intro ge
    exact strict fun w hw => of_decide_eq_true
      (List.length_filter_eq_length_iff.mp (Nat.le_antisymm (List.length_filter_le _ _) ge) w hw)
  have b : Conflict acts S T := by
    intro a ha
    obtain ⟨w, hw, miss⟩ := bv a ha
    exact ⟨w, List.mem_filter.mpr ⟨hv hw, by simp [hw]⟩, miss⟩
  obtain ⟨R, nr, sr, mr⟩ := shrink T (nd.sublist List.filter_sublist) b
  exact ⟨R, nr, List.Subset.trans sr sub, mr⟩
termination_by U.length
decreasing_by exact lt

theorem failure_iff :
    ¬ Common acts S F ↔ ∃ U : List W, U.Nodup ∧ U.length ≤ acts.length ∧
      (∀ w ∈ U, F w) ∧ Minimal acts S U := by
  constructor
  · intro fail
    obtain ⟨U, nd, len, sub, bad⟩ := small fail
    obtain ⟨V, nv, sv, mv⟩ := shrink U nd bad
    exact ⟨V, nv, Nat.le_trans (nv.length_le_of_subset sv) len, fun w h => sub w (sv h), mv⟩
  · rintro ⟨_, _, _, sub, bad, _⟩
    exact bad.refute sub

-- The same obstruction works for overlapping fibers (including noisy readings).
theorem all_iff (R : Y → W → Prop) :
    (∀ y, Common acts S (R y)) ↔
      ∀ U, Minimal acts S U → ¬ ∃ y, ∀ w ∈ U, R y w := by
  constructor
  · rintro all _ h ⟨y, sub⟩
    exact h.1.refute sub (all y)
  · intro no y
    apply Classical.byContradiction
    intro fail
    obtain ⟨U, _, _, sub, h⟩ := failure_iff.mp fail
    exact no U h ⟨y, sub⟩

variable {D E : List ι} {read : W → ι → α}

def Varies (read : W → ι → α) (U : List W) (i : ι) :=
  ∃ u ∈ U, ∃ v ∈ U, read u i ≠ read v i

theorem label_iff [Nonempty W] (label : W → β) :
    (∀ u v, (∀ i ∈ D, read u i = read v i) → label u = label v) ↔
    ∃ g : List α → β, ∀ w, g (D.map (read w)) = label w := by
  classical
  constructor
  · intro h
    have pick (y : List α) : ∃ u, ∀ v, D.map (read v) = y → label u = label v := by
      by_cases hit : ∃ u, D.map (read u) = y
      · obtain ⟨u, hu⟩ := hit
        exact ⟨u, fun v hv => h u v (List.map_inj_left.mp (hu.trans hv.symm))⟩
      · exact ⟨Classical.ofNonempty, fun v hv => False.elim (hit ⟨v, hv⟩)⟩
    exact ⟨fun y => label (pick y).choose, fun w => (pick _).choose_spec w rfl⟩
  · rintro ⟨g, hg⟩ u v same
    rw [← hg u, ← hg v, List.map_congr_left same]

variable [DecidableEq α] {y : ι → α} {t : Nat}

def Fiber (D : List ι) (read : W → ι → α) (t : Nat) (y : ι → α) (w : W) :=
  distance D (read w) y ≤ t

theorem exact_iff {w : W} : Fiber D read 0 y w ↔ ∀ i ∈ D, read w i = y i := by
  simp [Fiber, distance, List.filter_eq_nil_iff]

theorem refine_fiber {w : W} (sub : D.Sublist E) (h : Fiber E read t y w) :
    Fiber D read t y w :=
  Nat.le_trans (sub.filter (fun i => decide (read w i ≠ y i))).length_le h

theorem refine_exact {w : W} (sub : D ⊆ E) (h : Fiber E read 0 y w) :
    Fiber D read 0 y w := exact_iff.mpr fun i hi => exact_iff.mp h i (sub hi)

theorem noisy_iff :
    (∀ y, Common acts S (Fiber D read t y)) ↔
      ∀ U, Minimal acts S U → ¬ ∃ y, ∀ w ∈ U, distance D (read w) y ≤ t :=
  all_iff _

theorem Conflict.hit {U : List W} (bad : Conflict acts S U) (ne : acts ≠ [])
    (ok : ∀ y, Common acts S (Fiber D read 0 y)) : ∃ i ∈ D, Varies read U i := by
  obtain ⟨a, ha⟩ := acts.exists_mem_of_ne_nil ne
  obtain ⟨u, hu, _⟩ := bad a ha
  apply Classical.byContradiction
  intro miss
  apply bad.refute _ (ok (read u))
  intro v hv
  exact exact_iff.mpr fun i hi => Classical.byContradiction fun diff =>
    miss ⟨i, hi, v, hv, u, hu, diff⟩

theorem hitting_iff (ne : acts ≠ []) :
    (∀ y, Common acts S (Fiber D read 0 y)) ↔
      ∀ U, Minimal acts S U → ∃ i ∈ D, Varies read U i := by
  constructor
  · exact fun ok _ h => h.1.hit ne ok
  · intro hit
    apply (all_iff _).mpr
    rintro U h ⟨y, sub⟩
    obtain ⟨i, hi, u, hu, v, hv, diff⟩ := hit U h
    exact diff ((exact_iff.mp (sub u hu) i hi).trans (exact_iff.mp (sub v hv) i hi).symm)

-- When each world has a unique required answer, conflicts reduce to pairs.
theorem unique_iff (ne : acts ≠ []) (answer : W → A)
    (spec : ∀ w, answer w ∈ acts ∧ ∀ a ∈ acts, S w a ↔ a = answer w) :
    (∀ y, Common acts S (Fiber D read 0 y)) ↔
      ∀ u v, (∀ i ∈ D, read u i = read v i) → answer u = answer v := by
  constructor
  · intro ok u v same
    obtain ⟨a, ha, good⟩ := ok (read v)
    have hu := ((spec u).2 a ha).mp (good u (exact_iff.mpr same))
    exact hu.symm.trans (((spec v).2 a ha).mp (good v (exact_iff.mpr fun _ _ => rfl)))
  · intro sep y
    by_cases hit : ∃ u, Fiber D read 0 y u
    · obtain ⟨u, hu⟩ := hit
      refine ⟨answer u, (spec u).1, fun v hv => ((spec v).2 _ (spec u).1).mpr ?_⟩
      exact sep u v fun i hi => (exact_iff.mp hu i hi).trans (exact_iff.mp hv i hi).symm
    · exact empty ne hit

-- A coordinate can distinguish at most one of the listed obstructions.
-- The charge is only needed on varying coordinates. No minimality search.
theorem query_bound {J : Type} {ids : List J} (nd : ids.Nodup) (U : J → List W)
    (bad : ∀ j ∈ ids, Conflict acts S (U j)) (charge : ι → J)
    (unique : ∀ j ∈ ids, ∀ i, Varies read (U j) i → charge i = j)
    (ne : acts ≠ []) (ok : ∀ y, Common acts S (Fiber D read 0 y)) :
    ids.length ≤ D.length := by
  have sub : ids ⊆ D.map charge := by
    intro j hj
    obtain ⟨i, hi, varies⟩ := (bad j hj).hit ne ok
    exact List.mem_map.mpr ⟨i, hi, unique j hj i varies⟩
  simpa using nd.length_le_of_subset sub

-- A compatible world with few successful actions can shorten a certificate.
theorem anchored {u : W} (hu : F u) (menu : List A)
    (covers : ∀ a ∈ acts, S u a → a ∈ menu) (sub : menu ⊆ acts)
    (fail : ¬ Common acts S F) :
    ∃ U : List W, U.length ≤ menu.length + 1 ∧ (∀ w ∈ U, F w) ∧ Conflict acts S U := by
  obtain ⟨U, _, len, inF, bad⟩ := small (acts := menu) (S := S) (F := F)
    fun ⟨a, ha, ok⟩ => fail ⟨a, sub ha, ok⟩
  refine ⟨u :: U, by simpa, by simpa using And.intro hu inF, ?_⟩
  intro a ha
  by_cases h : S u a
  · obtain ⟨v, hv, miss⟩ := bad a (covers a ha h)
    exact ⟨v, List.mem_cons_of_mem u hv, miss⟩
  · exact ⟨u, by simp, h⟩

-- Every action is disabled by exactly its namesake. All m worlds are necessary.
theorem tight {U : List A} :
    Conflict acts (fun w a => w ≠ a) U ↔ acts ⊆ U := by
  simp [Conflict, List.subset_def]

#print axioms label_iff
#print axioms unique_iff
#print axioms refine_fiber
#print axioms failure_iff
#print axioms noisy_iff
#print axioms hitting_iff
#print axioms query_bound
#print axioms anchored
#print axioms tight
end Choice
end Unified
