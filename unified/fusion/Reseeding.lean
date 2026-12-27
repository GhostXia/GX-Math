import fusion.FiniteSwitching

/- Seeds are prime divisors of either summand of a forced negative row.
   The forbidden set is fixed before choosing the row or either path. -/
namespace Reseeding

open NonErgodicParityDynamics (IsPrime liouville liouville_prime_mul isPrimeB isPrimeB_eq_true_iff)
open ParityHorizonObstructionMaster (IsRough)
open MultiOrbitSiphonDynamics (crnEdge)
open CycleReflection (Reflects signed)
open FiniteSwitching (outsidePart closed6142)
open ReflectionDescentDynamics (spf)

-- A negative composite leaves a composite cofactor after removing ANY one prime.
theorem factor_bound {n z p : Nat} (hn : 2 ≤ n) (rough : IsRough z n)
    (composite : ¬ IsPrime n) (neg : liouville n = -1) (hp : IsPrime p) (hd : p ∣ n) :
    p * (z+1)^2 ≤ n := by
  obtain ⟨m, eq⟩ := hd
  have dm : m ∣ n := ⟨p, eq.trans (Nat.mul_comm _ _)⟩
  have pos := Nat.pos_of_dvd_of_pos dm (by omega : 0 < n)
  have ne : m ≠ 1 := by
    intro e
    rw [e, Nat.mul_one] at eq
    exact composite (eq.symm ▸ hp)
  have cm : ¬ IsPrime m := by
    intro prime
    have h := liouville_prime_mul prime (show 0 < 1 by decide)
    rw [Nat.mul_one, show liouville 1 = 1 by decide] at h
    rw [eq, liouville_prime_mul hp pos, h] at neg
    contradiction
  have split : ∃ d, 1 < d ∧ d < m ∧ d ∣ m := by
    apply Classical.byContradiction
    intro h
    exact cm ⟨by omega, fun d lo hi dvd => h ⟨d, lo, hi, dvd⟩⟩
  obtain ⟨d, lo, hi, hd⟩ := split
  have left := rough d lo (Nat.dvd_trans hd dm)
  obtain ⟨e, he⟩ := hd
  have de : e ∣ m := ⟨d, he.trans (Nat.mul_comm _ _)⟩
  have ep := Nat.pos_of_dvd_of_pos de pos
  have ene : e ≠ 1 := by intro h; rw [h, Nat.mul_one] at he; omega
  have right := rough e (by omega) (Nat.dvd_trans de dm)
  rw [eq, he, Nat.pow_two]
  exact Nat.mul_le_mul_left p (Nat.mul_le_mul left right)

-- Add the dead predecessors of C. If C is closed and misses all pairs, so is this set.
def extended (N : Nat) (C : Nat → Prop) (a : Nat) : Prop :=
  C a ∨ (IsPrime a ∧ ¬ IsPrime (N-a) ∧ ∀ b, crnEdge N a b → C b)

theorem extended_closed {N : Nat} {C : Nat → Prop}
    (closed : ∀ a b, C a → crnEdge N a b → C b)
    (miss : ∀ a, C a → ¬ Reflects N a) :
    (∀ a b, extended N C a → crnEdge N a b → extended N C b) ∧
    (∀ a, extended N C a → ¬ Reflects N a) := by
  constructor
  · intro a b ha edge
    exact .inl (ha.elim (fun h => closed _ _ h edge) (fun h => h.2.2 _ edge))
  · intro a ha
    rcases ha with h | ⟨_, h, _⟩
    · exact miss a h
    · rintro ⟨b, _, prime, eq, _⟩
      exact h (by rw [show N-a = b by omega]; exact prime)

-- No restriction on the root, coefficient cap, path lengths or number of rebuilds.
-- Orient the row so y is the composite side. x may itself be prime.
theorem seed_obstruction {N z x y : Nat} {C : Nat → Prop}
    (cover : ∀ p, IsPrime p → z < p → p * (z+1)^2 + 2 ≤ N → C p)
    (sum : x+y = N) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (rx : IsRough z x) (ry : IsRough z y) (nx : liouville x = -1)
    (ny : liouville y = -1) (cy : ¬ IsPrime y) :
    ∀ p, IsPrime p → p ∣ x ∨ p ∣ y → extended N C p := by
  have right (p) (hp : IsPrime p) (d : p ∣ y) : C p :=
    cover p hp (ry p hp.1 d) (by have := factor_bound hy ry cy ny hp d; omega)
  intro p hp d
  rcases d with dx | dy
  · by_cases px : IsPrime x
    · have eq := GXMath.Unified.prime_eq_of_dvd hp px dx
      subst p
      right
      unfold crnEdge
      rw [show N-x = y by omega]
      exact ⟨px, cy, fun b h => right b h.1 h.2⟩
    · exact .inl (cover p hp (rx p hp.1 dx) (by have := factor_bound hx rx px nx hp dx; omega))
  · exact .inl (right p hp dy)

def core128 : List Nat := [3,5,7,11,13,23,29,41]

theorem all_rebuilds_at_128 :
    ∃ S : Nat → Prop, (∀ a b, S a → crnEdge 128 a b → S b) ∧
      (∀ a, S a → ¬ Reflects 128 a) ∧
      ∀ x y : Nat, x+y = 128 → 2 ≤ x → 2 ≤ y → IsRough 2 x → IsRough 2 y →
        liouville x = -1 → liouville y = -1 → ¬ IsPrime y →
        ∀ p, IsPrime p → p ∣ x ∨ p ∣ y → S p := by
  have data : ∀ a ∈ core128, isPrimeB a = true ∧ isPrimeB (128-a) = false ∧
      128-a ∣ core128.prod ^ 4 := by decide
  have closed (a b) (ha : a ∈ core128) (e : crnEdge 128 a b) : b ∈ core128 :=
    FiniteSwitching.covered (fun c hc => (data c hc).1) (data a ha).2.2 e
  have miss (a) (ha : a ∈ core128) : ¬ Reflects 128 a := by
    rintro ⟨b, _, pr, eq, _⟩
    have h := (data a ha).2.1
    rw [show 128-a = b by omega, isPrimeB_eq_true_iff.mpr pr] at h
    contradiction
  obtain ⟨hc, hm⟩ := extended_closed (C := (· ∈ core128)) closed miss
  refine ⟨_, hc, hm, fun x y => seed_obstruction (z := 2) ?_⟩
  intro p hp lo hi
  have sieve : ∀ q ∈ List.range 15, 2 < q → isPrimeB q = true → q ∈ core128 := by decide
  exact sieve p (List.mem_range.mpr (by omega)) lo (isPrimeB_eq_true_iff.mpr hp)

#print axioms all_rebuilds_at_128

-- The obstruction is nonvacuous for Liouville paths. Some auxiliary rows
-- have repeated factors. The unique double-negative row is squarefree.
inductive Row128 : Int → Int → Prop where
  | a : Row128 9 119
  | b : Row128 17 111
  | c : Row128 63 65
  | d : Row128 13 115
  | e : Row128 23 105

theorem example_at_128 :
    (∃ A B, ParityCycles.Path 128 37 signed Row128 3 1 3 (-1) 2 A B) ∧
    (∃ A B, ParityCycles.Path 128 37 signed Row128 3 (-1) 3 1 3 A B) ∧
    (∀ x y, Row128 x y → 2 ≤ x ∧ 2 ≤ y ∧ ¬ 2 ∣ x ∧ ¬ 2 ∣ y ∧
      (signed x = -1 ∧ signed y = -1 ↔ x = 23 ∧ y = 105)) ∧
    Reflects 128 19 := by
  refine ⟨?_, ?_, ?_, ⟨109, isPrimeB_eq_true_iff.mp (by decide),
    isPrimeB_eq_true_iff.mp (by decide), by decide, by decide, by decide⟩⟩
  · refine ⟨_, _,
      .step (a := -3) (b := 7) (t := 17) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .a
      (.step (a := -1) (b := 37) (t := 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .b (.stop _ _))⟩
    all_goals decide
  · refine ⟨_, _,
      .step (a := -21) (b := 5) (t := 13) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .c
      (.step (a := -1) (b := 5) (t := 23) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .d
      (.step (a := -1) (b := 35) (t := 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .e (.stop _ _)))⟩
    all_goals decide
  · intro x y row
    cases row <;> decide

-- The shared cofactor s occurs on opposite sides of two new rows.
-- The sign of s and primality of N-p are not inputs.
theorem pivot_seed {N x y b d s : Nat} (C : List Nat) (k : Nat)
    (prime : ∀ a ∈ C, isPrimeB a = true)
    (hs : 1 < s) (bound : s < 2^(k+1)) (fresh : 2 ≤ outsidePart C.prod k s)
    (hb : 0 < b) (hd : 0 < d)
    (left : x + b*s = N) (right : d*s + y = N)
    (hx : liouville x = -1) (hy : liouville y = -1) (opposite : liouville b = -liouville d) :
    let p := spf (outsidePart C.prod k s)
    IsPrime p ∧ p ∉ C ∧
      ∃ u v : Nat, ((u = x ∧ v = b*s) ∨ (u = d*s ∧ v = y)) ∧
        u+v = N ∧ liouville u = -1 ∧ liouville v = -1 ∧ (p ∣ u ∨ p ∣ v) := by
  obtain ⟨⟨hp, div⟩, out⟩ := (FiniteSwitching.select_exit (N := s) (p := 0)
    C prime k (by omega) bound).2 fresh
  refine ⟨hp, out, ?_⟩
  have sign : liouville (d*s) = 1 ∨ liouville (d*s) = -1 := by
    unfold liouville; split <;> simp
  rcases sign with pos | neg
  · refine ⟨x, b*s, .inl ⟨rfl, rfl⟩, left, hx, ?_, .inr (Nat.dvd_mul_left_of_dvd div _)⟩
    rw [CycleReflection.liouville_mul _ _ hb (by omega), opposite, Int.neg_mul,
      ← CycleReflection.liouville_mul _ _ hd (by omega), pos]
  · exact ⟨d*s, y, .inr ⟨rfl, rfl⟩, right, neg, hy, .inl (Nat.dvd_mul_left_of_dvd div _)⟩

-- Keep three rows of the original 6142 certificate. Split only 7 + 6135.
inductive Repair : Int → Int → Prop where
  | first : Repair 4245 1897
  | enter : Repair 2765 3377
  | leave : Repair 3157 2985
  | third : Repair 1995 4147
  | fourth : Repair 1027 5115

theorem repair_at_6142 :
    (∃ A B, ParityCycles.Path 6142 409 signed Repair 15 1 15 (-1) 3 A B) ∧
    (∃ A B, ParityCycles.Path 6142 409 signed Repair 15 (-1) 15 1 2 A B) ∧
    (let p := spf (outsidePart closed6142.prod 3 (Nat.gcd 319 341))
     p ∉ closed6142 ∧ Reflects 6142 p ∧
     (∃ x y, Repair x y ∧ signed x = -1 ∧ signed y = -1) ∧
     ∀ x y, Repair x y → signed x = -1 → signed y = -1 →
       p ∈ CycleReflection.sources (max x y).natAbs) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨_, _,
      .step (a := -283) (b := 271) (t := 7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .first
      (.step (a := -395) (b := 307) (t := 11) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .enter
      (.step (a := -287) (b := 199) (t := 15) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .leave (.stop _ _)))⟩
    all_goals decide
  · refine ⟨_, _,
      .step (a := -133) (b := 319) (t := 13) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .third
      (.step (a := -79) (b := 341) (t := 15) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .fourth (.stop _ _))⟩
    all_goals decide
  · have h := pivot_seed (N := 6142) (s := Nat.gcd 319 341) (x := 2765) (y := 2985)
      (b := 307) (d := 287) closed6142 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    refine ⟨h.2.1, FiniteSwitching.forced_failure_at_6142.1, ?_, ?_⟩
    · obtain ⟨u, v, row, _, hu, hv, _⟩ := h.2.2
      rcases row with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, _, .enter, hu, hv⟩
      · exact ⟨_, _, .leave, hu, hv⟩
    intro x y row
    cases row <;> decide

#print axioms example_at_128
#print axioms pivot_seed
#print axioms repair_at_6142

end Reseeding
