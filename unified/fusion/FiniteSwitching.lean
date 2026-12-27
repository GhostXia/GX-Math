import fusion.CycleReflection
import MultiOrbitSiphonDynamics
import UnifiedObservabilityDynamics

/- A switch costs one exactly when the chosen prime divisor differs from
   the greatest one. The budget does not count ordinary iteration steps. -/
namespace FiniteSwitching

open MultiOrbitSiphonDynamics (InOddPrimes crnEdge crnEdge_preserves_oddPrimes)
open ReflectionDescentDynamics (psiN iterPsi gpf gpfAux spf spf_isPrime spf_dvd)
open NonErgodicParityDynamics (IsPrime isPrimeB isPrimeB_eq_true_iff)
open GXMath.Unified (prime_eq_of_dvd prime_dvd_mul prime_dvd_of_dvd_pow)
open CycleReflection (Reflects sources signed)

def cost (N p q : Nat) := if q = psiN N p then 0 else 1

inductive Route (N : Nat) (goal : Nat → Prop) : Nat → Nat → Prop where
  | stop {p} : goal p → Route N goal p 0
  | step {p q k} : crnEdge N p q → Route N goal q k → Route N goal p (k + cost N p q)

def Blocked (N : Nat) (goal : Nat → Prop) (p : Nat) : Prop :=
  ∃ S : Nat → Prop, S p ∧ (∀ a, S a → ¬ goal a) ∧
    ∀ a b, S a → crnEdge N a b → S b

variable {N p q k : Nat} {goal : Nat → Prop}

theorem reachable_iff : (∃ k, Route N goal p k) ↔ ¬ Blocked N goal p := by
  constructor
  · rintro ⟨k, route⟩ ⟨S, init, miss, closed⟩
    induction route with
    | stop hit => exact miss _ init hit
    | step edge _ ih => exact ih (closed _ _ init edge)
  · intro h
    apply Classical.byContradiction
    intro none
    exact h ⟨fun a => ¬ ∃ j, Route N goal a j, none, fun _ h₀ hit => h₀ ⟨_, .stop hit⟩,
      fun _ _ h₀ edge ⟨_, tail⟩ => h₀ ⟨_, .step edge tail⟩⟩

-- Card 17 establishes primality and divisibility. Maximality is also needed here.
theorem le_gpf {n : Nat} (hn : 2 ≤ n) (hq : IsPrime q) (hd : q ∣ n) : q ≤ gpf n := by
  suffices ∀ fuel m, 2 ≤ m → q ∣ m → q ≤ gpfAux fuel m from this n n hn hd
  intro fuel
  induction fuel with
  | zero => intro m hm h; exact Nat.le_of_dvd (by omega : 0 < m) h
  | succ f ih =>
    intro m hm h
    have hp := spf_isPrime hm
    have he := Nat.mul_div_cancel' (spf_dvd hm)
    have hle := Nat.le_of_dvd (by omega : 0 < m) h
    simp only [gpfAux, ite_eq_right (by omega : ¬ m ≤ 1)]
    by_cases e : spf m = m
    · simp only [ite_eq_left e]; exact hle
    simp only [ite_eq_right e, ite_eq_right (by have := hp.1; omega : ¬ spf m ≤ 1)]
    rcases prime_dvd_mul hq (he.symm ▸ h : q ∣ spf m * (m / spf m)) with hl | hr
    · exact Nat.le_trans (Nat.le_of_dvd (by have := hp.1; omega : 0 < spf m) hl)
        (Nat.le_max_left _ _)
    · have hm' : 2 ≤ m / spf m := by
        have pos := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < m) (spf_dvd hm))
          (by have := hp.1; omega)
        by_cases one : m / spf m = 1
        · rw [one, Nat.mul_one] at he; contradiction
        · omega
      exact Nat.le_trans (ih _ hm' hr) (Nat.le_max_right _ _)

def Landing (N q : Nat) : Prop :=
  IsPrime q ∧ q % 2 = 1 ∧ (q+1)^2 + 2 ≤ N

theorem switch_landing (even : N % 2 = 0) (hp : InOddPrimes N p)
    (edge : crnEdge N p q) (diff : q ≠ psiN N p) : Landing N q := by
  have hq := crnEdge_preserves_oddPrimes even hp edge
  have hr : 2 ≤ N-p := by have := hp.2.2; omega
  have r := ReflectionDescentDynamics.gpf_isPrime hr
  have dr := ReflectionDescentDynamics.gpf_dvd hr
  have hodd := crnEdge_preserves_oddPrimes even hp ⟨r, dr⟩
  have le := le_gpf hr edge.1 edge.2
  unfold psiN at diff
  have gap : q + 2 ≤ gpf (N-p) := by have := hodd.2.1; have := hq.2.1; omega
  obtain ⟨m, eq⟩ := dr
  have dm : q ∣ m := (prime_dvd_mul edge.1 (eq ▸ edge.2 : q ∣ gpf (N-p) * m)).resolve_left
    (fun h => diff (prime_eq_of_dvd edge.1 r h))
  have pos : 0 < m := by
    by_cases empty : m = 0
    · rw [empty, Nat.mul_zero] at eq; omega
    · omega
  have bound := Nat.mul_le_mul gap (Nat.le_of_dvd pos dm)
  refine ⟨edge.1, hq.2.1, ?_⟩
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  rw [Nat.add_mul, Nat.two_mul] at bound
  have := hp.2.2.1
  omega

-- Every smaller remaining cost occurs at a switch landing on a cheapest route.
private theorem layers (even : N % 2 = 0) (hp : InOddPrimes N p)
    (route : Route N goal p k) (best : ∀ j, Route N goal p j → k ≤ j) :
    ∀ i < k, ∃ q, Landing N q ∧ Route N goal q i ∧ ∀ j, Route N goal q j → i ≤ j := by
  induction route with
  | stop => intro i hi; omega
  | @step a b l edge tail ih =>
    have opt (j) (r : Route N goal b j) : l ≤ j := Nat.le_of_add_le_add_right
      (best _ (.step edge r))
    intro i hi
    by_cases small : i < l
    · exact ih (crnEdge_preserves_oddPrimes even hp edge) opt i small
    unfold cost at hi
    split at hi
    · omega
    · next diff =>
      have : i = l := by omega
      subst i
      exact ⟨b, switch_landing even hp edge diff, tail, opt⟩

private theorem count_layers (B : List Nat)
    (h : ∀ i < k, ∃ q ∈ B, Route N goal q i ∧ ∀ j, Route N goal q j → i ≤ j) :
    k ≤ B.length := by
  induction k generalizing B with
  | zero => omega
  | succ l ih =>
    obtain ⟨a, ha, _, best⟩ := h l (by omega)
    have sub : l ≤ (B.erase a).length := by
      apply ih
      intro i hi
      obtain ⟨b, hb, route, opt⟩ := h i (by omega)
      have ne : b ≠ a := by intro e; subst b; exact Nat.not_le.mpr hi (best i route)
      exact ⟨b, (List.mem_erase_of_ne ne).mpr hb, route, opt⟩
    have := List.length_erase_of_mem ha
    have := List.length_pos_of_mem ha
    omega

-- A list covering the small odd primes other than the initial vertex suffices.
theorem finite_switching (even : N % 2 = 0) (hp : InOddPrimes N p)
    (B : List Nat) (cover : ∀ q, Landing N q → q ≠ p → q ∈ B) :
    (∃ k ≤ B.length, Route N goal p k) ↔ ¬ Blocked N goal p := by
  constructor
  · rintro ⟨_, _, r⟩; exact reachable_iff.mp ⟨_, r⟩
  · intro free
    obtain ⟨k, r⟩ := reachable_iff.mpr free
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases shorter : ∃ i < k, Route N goal p i
      · obtain ⟨i, hi, ri⟩ := shorter; exact ih i hi ri
      have best (j) (rj : Route N goal p j) : k ≤ j :=
        Nat.le_of_not_lt (fun h => shorter ⟨j, h, rj⟩)
      refine ⟨k, count_layers (N := N) (goal := goal) B ?_, r⟩
      intro i hi
      obtain ⟨a, ha, ri, opt⟩ := layers even hp r best i hi
      have ne : a ≠ p := by intro e; subst a; exact shorter ⟨i, hi, ri⟩
      exact ⟨a, cover a ha ne, ri, opt⟩

#print axioms finite_switching

-- Only outgoing edges of positive-height vertices need to be checked.
theorem cost_floor (height : Nat → Nat)
    (zero : ∀ a, goal a → height a = 0)
    (drop : ∀ a b, 0 < height a → crnEdge N a b → height a ≤ height b + cost N a b)
    (r : Route N goal p k) : height p ≤ k := by
  induction r with
  | stop h => exact Nat.le_of_eq (zero _ h)
  | @step a b _ e _ ih =>
    by_cases pos : 0 < height a
    · exact Nat.le_trans (drop a b pos e) (Nat.add_le_add_right ih _)
    · omega

theorem drift (even : N % 2 = 0) (hp : InOddPrimes N p) (t : Nat)
    (tail : Route N goal (iterPsi N t p) k) : Route N goal p k := by
  induction t generalizing p with
  | zero => exact tail
  | succ t ih =>
    have hr : 2 ≤ N-p := by have := hp.2.2; omega
    have e : crnEdge N p (psiN N p) :=
      ⟨ReflectionDescentDynamics.gpf_isPrime hr, ReflectionDescentDynamics.gpf_dvd hr⟩
    have r := Route.step e (ih (crnEdge_preserves_oddPrimes even hp e) tail)
    simpa only [cost, ite_true, Nat.add_zero] using r

theorem zero_route (r : Route N goal p k) (hz : k = 0) :
    ∃ t, goal (iterPsi N t p) := by
  induction r with
  | stop h => exact ⟨0, h⟩
  | @step a b j _ _ ih =>
    have : b = psiN N a := by unfold cost at hz; split at hz <;> omega
    subst b
    obtain ⟨t, ht⟩ := ih (by omega)
    exact ⟨t+1, ht⟩

private theorem valid (even : N % 2 = 0) (t a : Nat) (ha : InOddPrimes N a) :
    InOddPrimes N (iterPsi N t a) := by
  induction t generalizing a with
  | zero => exact ha
  | succ t ih =>
    have hr : 2 ≤ N-a := by have := ha.2.2; omega
    exact ih _ (ReflectionDescentDynamics.psiN_odd_prime even ha.2.1 ha.2.2.1 hr)

-- Check only the designated starting points of segments. Intermediate default
-- vertices need no rank bound, so even a default cycle is admissible.
theorem ranked_switching (even : N % 2 = 0) (hp : InOddPrimes N p)
    (A : Nat → Prop) (rank : Nat → Nat) (L : Nat) (init : A p)
    (rule : ∀ a, A a → InOddPrimes N a → (∃ u ≤ L, goal (iterPsi N u a)) ∨
      ∃ u ≤ L, ∃ b, crnEdge N (iterPsi N u a) b ∧ A b ∧ rank b < rank a) :
    ∃ k ≤ rank p, Route N goal p k := by
  suffices ∀ h a, rank a ≤ h → A a → InOddPrimes N a → ∃ k ≤ h, Route N goal a k from
    this _ p (Nat.le_refl _) init hp
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro a limit ha good
    rcases rule a ha good with ⟨u, _, hit⟩ | ⟨u, _, b, edge, hb, lt⟩
    · exact ⟨0, Nat.zero_le _, drift even good u (.stop hit)⟩
    · have next := crnEdge_preserves_oddPrimes even (valid even u a good) edge
      obtain ⟨k, le, tail⟩ := ih (rank b) (by omega) b (Nat.le_refl _) hb next
      refine ⟨_, ?_, drift even good u (.step edge tail)⟩
      unfold cost; split <;> omega

-- A known default tail at q is reusable wherever q divides a complement.
theorem one_switch (even : N % 2 = 0) (hp : InOddPrimes N p) (hq : IsPrime q)
    (u v : Nat) (div : q ∣ N - iterPsi N u p) (diff : q ≠ psiN N (iterPsi N u p))
    (hit : goal (iterPsi N v q)) : Route N goal p 1 := by
  have edge : crnEdge N (iterPsi N u p) q := ⟨hq, div⟩
  have tail := drift even (crnEdge_preserves_oddPrimes even (valid even u p hp) edge) v
    (Route.stop (goal := goal) hit)
  apply drift even hp u
  simpa only [cost, ite_eq_right diff, Nat.zero_add] using Route.step edge tail

private theorem mem_prod {L : List Nat} (prime : ∀ a ∈ L, isPrimeB a = true)
    (hq : IsPrime q) (h : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil =>
    have := Nat.le_of_dvd (by decide : 0 < ([] : List Nat).prod) h
    simp at this
    have := hq.1; omega
  | cons a L ih =>
    rw [List.prod_cons] at h
    rcases prime_dvd_mul hq h with ha | hl
    · exact List.mem_cons.mpr (.inl (prime_eq_of_dvd hq
        (isPrimeB_eq_true_iff.mp (prime a List.mem_cons_self)) ha))
    · exact List.mem_cons.mpr (.inr (ih (fun b hb => prime b (List.mem_cons_of_mem _ hb)) hl))

private theorem covered {L : List Nat} (prime : ∀ a ∈ L, isPrimeB a = true)
    (div : N-p ∣ L.prod ^ 4) (edge : crnEdge N p q) : q ∈ L :=
  mem_prod prime edge.1 (prime_dvd_of_dvd_pow edge.1 4 (Nat.dvd_trans edge.2 div))

-- Repeated gcd removes all powers of primes already in the set. Each
-- nontrivial division at least halves m. No full list of factors of m is needed.
def outsidePart (D : Nat) : Nat → Nat → Nat
  | 0, m => m
  | t+1, m =>
    let d := Nat.gcd m D
    if d ≤ 1 then m else outsidePart D t (m / d)

theorem outside_factors (D t m : Nat) (pos : 0 < m) (bound : m < 2^(t+1)) :
    0 < outsidePart D t m ∧ ∀ q, IsPrime q →
      (q ∣ outsidePart D t m ↔ q ∣ m ∧ ¬ q ∣ D) := by
  induction t generalizing m with
  | zero =>
    refine ⟨pos, fun q hq => ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩⟩
    have := Nat.le_of_dvd pos (show q ∣ m from h)
    have := hq.1; omega
  | succ t ih =>
    rw [outsidePart]
    have hd := Nat.gcd_dvd_left m D
    have hp := Nat.pos_of_dvd_of_pos hd pos
    split
    · refine ⟨pos, fun q hq => ⟨fun h => ⟨h, fun hD => ?_⟩, fun h => h.1⟩⟩
      have := Nat.le_of_dvd hp (Nat.dvd_gcd h hD)
      have := hq.1; omega
    · next large =>
      have he := Nat.mul_div_cancel' hd
      have small : m / Nat.gcd m D < 2^(t+1) := by
        rw [Nat.pow_succ] at bound
        have := Nat.mul_le_mul_right (m / Nat.gcd m D) (show 2 ≤ Nat.gcd m D by omega)
        omega
      obtain ⟨p', rest⟩ := ih _ (Nat.div_pos (Nat.le_of_dvd pos hd) hp) small
      refine ⟨p', fun q hq => (rest q hq).trans ?_⟩
      constructor
      · rintro ⟨div, absent⟩
        exact ⟨Nat.dvd_trans div ⟨_, he.symm.trans (Nat.mul_comm _ _)⟩, absent⟩
      · rintro ⟨div, absent⟩
        have h : q ∣ Nat.gcd m D * (m / Nat.gcd m D) := by rw [he]; exact div
        exact ⟨(prime_dvd_mul hq h).resolve_left
          (fun hqg => absent (Nat.dvd_trans hqg (Nat.gcd_dvd_right m D))), absent⟩

theorem select_exit (L : List Nat) (prime : ∀ a ∈ L, isPrimeB a = true)
    (t : Nat) (pos : 0 < N-p) (bound : N-p < 2^(t+1)) :
    let r := outsidePart L.prod t (N-p)
    ((∃ q, crnEdge N p q ∧ q ∉ L) ↔ 2 ≤ r) ∧
      (2 ≤ r → crnEdge N p (spf r) ∧ spf r ∉ L) := by
  let r := outsidePart L.prod t (N-p)
  obtain ⟨hr, spec⟩ := outside_factors L.prod t (N-p) pos bound
  have choose (le : 2 ≤ r) : crnEdge N p (spf r) ∧ spf r ∉ L := by
    have hq := spf_isPrime le
    obtain ⟨div, outside⟩ := (spec _ hq).mp (spf_dvd le)
    refine ⟨⟨hq, div⟩, fun h => outside ?_⟩
    obtain ⟨xs, ys, eq⟩ := List.append_of_mem h
    change spf r ∣ L.prod
    conv => rhs; rw [eq, List.prod_append, List.prod_cons]
    exact ⟨xs.prod * ys.prod, by ac_rfl⟩
  refine ⟨⟨?_, fun h => ⟨_, choose h⟩⟩, choose⟩
  rintro ⟨q, edge, out⟩
  exact Nat.le_trans edge.1.1 (Nat.le_of_dvd hr ((spec _ edge.1).mpr
    ⟨edge.2, fun h => out (mem_prod prime edge.1 h)⟩))

#print axioms select_exit

private theorem no_hit (h : isPrimeB (N-p) = false) : ¬ Reflects N p := by
  rintro ⟨a, _, ha, eq, _⟩
  rw [show N-p = a by omega, isPrimeB_eq_true_iff.mpr ha] at h
  contradiction

-- 94: the first deviation leaves {3,13} but the default then returns via 29.
private def height94 (a : Nat) :=
  if a = 3 ∨ a = 13 then 2 else if a = 7 ∨ a = 29 then 1 else 0

theorem exact_two_at_94 :
    Route 94 (Reflects 94) 3 2 ∧ ∀ j, Route 94 (Reflects 94) 3 j → 2 ≤ j := by
  constructor
  · have hit : Reflects 94 5 := by
      exact ⟨89, isPrimeB_eq_true_iff.mp (by decide), isPrimeB_eq_true_iff.mp (by decide),
        by decide, by decide, by decide⟩
    exact Route.step (p := 3) (q := 7) (k := 1) ⟨isPrimeB_eq_true_iff.mp (by decide), by decide⟩
      (Route.step (q := 29) (k := 1) ⟨isPrimeB_eq_true_iff.mp (by decide), by decide⟩
        (Route.step (q := 5) ⟨isPrimeB_eq_true_iff.mp (by decide), by decide⟩ (.stop hit)))
  · intro j route
    have supp (a) (h : 0 < height94 a) : a = 3 ∨ a = 13 ∨ a = 7 ∨ a = 29 := by
      unfold height94 at h
      split at h
      · omega
      · split at h <;> omega
    refine cost_floor height94 ?_ ?_ route
    · intro a hit
      by_cases pos : 0 < height94 a
      · exact False.elim (no_hit (N := 94) (p := a)
          (by rcases supp a pos with rfl | rfl | rfl | rfl <;> decide) hit)
      · omega
    · intro a b pos edge
      rcases supp a pos with rfl | rfl | rfl | rfl
      · have := covered (L := [7,13]) (by decide) (by decide) edge
        simp at this; rcases this with rfl | rfl <;> decide
      · have := covered (L := [3]) (by decide) (by decide) edge
        simp at this; subst b; decide
      · have := covered (L := [3,29]) (by decide) (by decide) edge
        simp at this; rcases this with rfl | rfl <;> decide
      · have := covered (L := [5,13]) (by decide) (by decide) edge
        simp at this; rcases this with rfl | rfl <;> decide

-- 47156: wait at most two default edges for a multiple of 3, then switch once.
set_option maxRecDepth 4096 in
theorem escape_at_47156 (p : Nat) (hp : p ∈ [263,29,683,2213,211,229,281,5,31]) :
    Route 47156 (Reflects 47156) p 1 := by
  have cert : ∀ a ∈ [263,29,683,2213,211,229,281,5,31],
      (isPrimeB a = true ∧ a % 2 = 1 ∧ 3 ≤ a ∧ a ≤ 47156-3) ∧
      ∃ t ∈ [0,1,2], 3 ∣ 47156 - iterPsi 47156 t a ∧ 3 ≠ psiN 47156 (iterPsi 47156 t a) := by
    decide
  obtain ⟨⟨ha, odd, h3, le⟩, t, _, div, diff⟩ := cert p hp
  refine one_switch (q := 3) (by decide) ⟨isPrimeB_eq_true_iff.mp ha, odd, h3, le⟩
    (isPrimeB_eq_true_iff.mp (by decide)) t 5 div diff ?_
  rw [show iterPsi 47156 5 3 = 6529 by decide]
  exact ⟨40627, isPrimeB_eq_true_iff.mp (by decide), isPrimeB_eq_true_iff.mp (by decide),
    by decide, by decide, by decide⟩

theorem optimal_at_47156 (p : Nat) (hp : p ∈ sources 40765) :
    Route 47156 (Reflects 47156) p 1 ∧ ¬ Route 47156 (Reflects 47156) p 0 := by
  have init : ∀ a ∈ sources 40765, a ∈ [263,29,683,2213,211,229,281,5,31] := by decide
  refine ⟨escape_at_47156 p (init p hp), fun r => ?_⟩
  obtain ⟨t, hit⟩ := zero_route r rfl
  exact (CycleReflection.trapped_at_47156 t).1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩) hit

#print axioms ranked_switching
#print axioms exact_two_at_94
#print axioms optimal_at_47156

-- Bożek, arXiv:1909.09900, Fig. 7(b). Our edges point from p to factors of N-p.
def closed6142 : List Nat := [3,5,7,13,17,19,157,227,409,877]

theorem alternatives_at_6142 (p : Nat) (hp : p ∈ closed6142) :
    ∃ q ∈ closed6142, crnEdge 6142 p q ∧ q ≠ psiN 6142 p := by
  have h : ∀ a ∈ closed6142, ∃ b ∈ closed6142,
      isPrimeB b = true ∧ b ∣ 6142-a ∧ b ≠ psiN 6142 a := by decide
  obtain ⟨b, hb, pr, hd, ne⟩ := h p hp
  exact ⟨b, hb, ⟨isPrimeB_eq_true_iff.mp pr, hd⟩, ne⟩

theorem closed_at_6142 (p : Nat) (hp : p ∈ closed6142) :
    Blocked 6142 (fun q => q ∉ closed6142) p ∧ Blocked 6142 (Reflects 6142) p := by
  have data : ∀ a ∈ closed6142, isPrimeB a = true ∧ isPrimeB (6142-a) = false ∧
      6142-a ∣ closed6142.prod ^ 4 := by decide
  have closed (a b : Nat) (ha : a ∈ closed6142) (e : crnEdge 6142 a b) : b ∈ closed6142 :=
    covered (fun c hc => (data c hc).1) (data a ha).2.2 e
  exact ⟨⟨(· ∈ closed6142), hp, fun _ ha outside => outside ha, closed⟩,
    ⟨(· ∈ closed6142), hp, fun a ha => no_hit (data a ha).2.1, closed⟩⟩

inductive Row6142 : Bool → Int → Int → Prop where
  | first : Row6142 false 4245 1897
  | second : Row6142 false 7 6135
  | altFirst : Row6142 true 645 5497
  | altSecond : Row6142 true 2737 3405
  | third {alt} : Row6142 alt 1995 4147
  | fourth {alt} : Row6142 alt 1027 5115

-- Both paths use the same root. Every possible negative row has the same seeds.
theorem paths_at_6142 (alt : Bool) :
    (∃ A B, ParityCycles.Path 6142 409 signed (Row6142 alt) 15 1 15 (-1) 2 A B) ∧
    (∃ C D, ParityCycles.Path 6142 409 signed (Row6142 alt) 15 (-1) 15 1 2 C D) ∧
    (∀ x y, Row6142 alt x y → 2 ≤ x ∧ 2 ≤ y ∧
      ParityHorizonObstructionMaster.IsRough 2 (max x y).natAbs) ∧
    (∀ x y, Row6142 alt x y → signed x = -1 → signed y = -1 →
      if alt then x = 2737 ∧ y = 3405 else x = 7 ∧ y = 6135) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases alt
    · refine ⟨_, _,
        .step (a := -283) (b := 271) (t := 7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .first
        (.step (a := -1) (b := 409) (t := 15) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .second (.stop _ _))⟩
      all_goals decide
    · refine ⟨_, _,
        .step (a := -43) (b := 239) (t := 23) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .altFirst
        (.step (a := -119) (b := 227) (t := 15) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .altSecond (.stop _ _))⟩
      all_goals decide
  · refine ⟨_, _,
      .step (a := -133) (b := 319) (t := 13) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .third
      (.step (a := -79) (b := 341) (t := 15) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .fourth (.stop _ _))⟩
    all_goals decide
  · have odd {n : Nat} (h : ¬ 2 ∣ n) : ParityHorizonObstructionMaster.IsRough 2 n := by
      intro d hd he
      have : d ≠ 2 := by intro eq; subst d; contradiction
      omega
    intro x y row
    cases row <;> exact ⟨by decide, by decide, odd (by decide)⟩
  · intro x y row
    cases alt <;> cases row <;> decide

-- A pair exists elsewhere. Even taking the smaller summand as an extra seed fails.
theorem forced_failure_at_6142 :
    Reflects 6142 11 ∧ sources 6135 = [409,5,3] ∧
    (∃ x y : Int, Row6142 false x y ∧ signed x = -1 ∧ signed y = -1 ∧
      ∀ p ∈ x.natAbs :: sources (max x y).natAbs, ∀ k,
        ¬ Route 6142 (fun q => q ∉ closed6142) p k ∧ ¬ Route 6142 (Reflects 6142) p k) := by
  obtain ⟨⟨_, _, fwd⟩, ⟨_, _, bwd⟩, window, identify⟩ := paths_at_6142 false
  obtain ⟨x, y, _, row, _, hx, hy, _⟩ :=
    CycleReflection.cycle_reflection_pair (N := 6142) (z := 2) (r := 15)
      (by decide) (by decide) fwd bwd window
  refine ⟨⟨6131, isPrimeB_eq_true_iff.mp (by decide), isPrimeB_eq_true_iff.mp (by decide),
    by decide, by decide, by decide⟩, by decide, x, y, row, hx, hy, ?_⟩
  have eq : x = 7 ∧ y = 6135 := identify x y row hx hy
  obtain ⟨rfl, rfl⟩ := eq
  have init : ∀ a ∈ 7 :: sources 6135, a ∈ closed6142 := by decide
  intro a ha k
  have block := closed_at_6142 a (init a ha)
  exact ⟨fun r => reachable_iff.mp ⟨k, r⟩ block.1, fun r => reachable_iff.mp ⟨k, r⟩ block.2⟩

-- Changing the forward path changes the starting set. This is not a graph edge.
theorem reseed_at_6142 :
    ∃ x y : Int, Row6142 true x y ∧ signed x = -1 ∧ signed y = -1 ∧
      (∀ a ∈ sources (max x y).natAbs, Blocked 6142 (Reflects 6142) a) ∧
      (let p := spf (outsidePart closed6142.prod 12 (min x y).natAbs)
       p ∈ sources (min x y).natAbs ∧ p ∉ closed6142 ∧ Route 6142 (Reflects 6142) p 1) := by
  obtain ⟨⟨_, _, fwd⟩, ⟨_, _, bwd⟩, window, identify⟩ := paths_at_6142 true
  obtain ⟨x, y, _, row, _, hx, hy, _⟩ :=
    CycleReflection.cycle_reflection_pair (N := 6142) (z := 2) (r := 15)
      (by decide) (by decide) fwd bwd window
  refine ⟨x, y, row, hx, hy, ?_⟩
  have eq : x = 2737 ∧ y = 3405 := identify x y row hx hy
  obtain ⟨rfl, rfl⟩ := eq
  have init : ∀ a ∈ sources 3405, a ∈ closed6142 := by decide
  refine ⟨fun a ha => (closed_at_6142 a (init a ha)).2, by decide, by decide, ?_⟩
  change Route 6142 (Reflects 6142) 23 1
  have hit : Reflects 6142 29 :=
    ⟨6113, isPrimeB_eq_true_iff.mp (by decide), isPrimeB_eq_true_iff.mp (by decide),
      by decide, by decide, by decide⟩
  exact .step (q := 29) ⟨isPrimeB_eq_true_iff.mp (by decide), by decide⟩ (.stop hit)

#print axioms alternatives_at_6142
#print axioms forced_failure_at_6142
#print axioms reseed_at_6142

end FiniteSwitching
