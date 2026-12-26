import ParityCycles
import NonErgodicParityDynamics
import ReflectionDescentDynamics
import IrreversibleCollapseCore
import TinyBandLinearFluxDetector
import ParityHorizonObstructionMaster

/- Proof chain for one fixed target. Only the original modules define the
   arithmetic functions. Run via python unified/check_unified.py. -/
namespace CycleReflection

open NonErgodicParityDynamics (IsPrime isPrimeB liouville liouville_prime_mul)
open ReflectionDescentDynamics (gpf gpf_isPrime gpf_dvd psiN iterPsi)
open IrreversibleCollapseCore (InOddPrimes upper_two_thirds_crnEdge_iff_goldbach)
open ParityHorizonObstructionMaster (IsRough thin_shell_rough_all_semiprimes)
open TinyBandLinearFluxDetector (totalTinyFlux)
open ParityCycles (Path Composite)

-- Cards 12 and 17 use proper divisors, 28 and 48 use all divisors.
theorem prime_iff {n : Nat} : IsPrime n ↔ TinyBandLinearFluxDetector.IsPrime n := by
  constructor
  · intro h
    refine ⟨h.1, fun d hd => ?_⟩
    have hn := h.1
    have := Nat.le_of_dvd (by omega : 0 < n) hd
    have := Nat.pos_of_dvd_of_pos hd (by omega : 0 < n)
    by_cases h1 : d = 1
    · exact .inl h1
    exact .inr (by
      by_cases e : d = n
      · exact e
      exact False.elim (h.2 d (by omega) (by omega) hd))
  · intro h
    exact ⟨h.1, fun d h1 h2 hd => by have := h.2 d hd; omega⟩

private theorem strip {n : Nat} (h : 2 ≤ n) :
    n = gpf n * (n / gpf n) ∧ 0 < n / gpf n := by
  have hd := gpf_dvd h
  exact ⟨(Nat.mul_div_cancel' hd).symm, Nat.div_pos (Nat.le_of_dvd (by omega) hd)
    (by have := (gpf_isPrime h).1; omega)⟩

theorem liouville_mul (n m : Nat) (hn : 0 < n) (hm : 0 < m) :
    liouville (n*m) = liouville n * liouville m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n = 1
    · rw [he, Nat.one_mul, show liouville 1 = 1 by decide, Int.one_mul]
    have h : 2 ≤ n := by omega
    obtain ⟨eq, pos⟩ := strip h
    have hp := gpf_isPrime h
    have lt : n / gpf n < n := Nat.div_lt_self hn hp.1
    conv => lhs; rw [eq, Nat.mul_assoc]
    conv => rhs; lhs; rw [eq]
    rw [liouville_prime_mul hp (Nat.mul_pos pos hm), liouville_prime_mul hp pos,
        ih _ lt pos, Int.neg_mul]

def signed (x : Int) : Int := x.sign * liouville x.natAbs

theorem signed_mul (x y : Int) : signed (x*y) = signed x * signed y := by
  by_cases hx : x = 0
  · simp [signed, hx]
  by_cases hy : y = 0
  · simp [signed, hy]
  unfold signed
  rw [Int.sign_mul, Int.natAbs_mul, liouville_mul _ _ (by omega) (by omega)]
  ac_rfl

private theorem prime_sign {p : Nat} (hp : IsPrime p) : liouville p = -1 := by
  have h := liouville_prime_mul hp (show 0 < 1 by decide)
  rw [Nat.mul_one, show liouville 1 = 1 by decide] at h
  exact h

-- The slots count multiplicity. No squarefreeness assumption is needed.
def sources (n : Nat) : List Nat :=
  let m := n / gpf n
  [gpf n, gpf m, gpf (m / gpf m)]

theorem three_sources {z n : Nat} (hz : 1 ≤ z) (hn : 2 ≤ n)
    (hr : IsRough z n) (hc : ¬ IsPrime n) (hs : liouville n = -1) :
    (z+1)^3 ≤ n ∧ ∀ p ∈ sources n, IsPrime p ∧ p ∣ n := by
  have cube : (z+1)^3 ≤ n := by
    by_cases h : n < (z+1)^3
    · rw [Nat.pow_succ, Nat.pow_two, Nat.mul_assoc] at h
      obtain ⟨p, q, hp, hq, _, _, eq⟩ := thin_shell_rough_all_semiprimes hz hn hr
        (fun h => hc (prime_iff.mpr h)) h
      rw [eq, liouville_prime_mul (prime_iff.mpr hp) (by have := hq.1; omega),
          prime_sign (prime_iff.mpr hq)] at hs
      contradiction
    · omega
  obtain ⟨e, pos⟩ := strip hn
  have hm : 2 ≤ n / gpf n := by
    by_cases h : n / gpf n = 1
    · rw [h, Nat.mul_one] at e
      exact False.elim (hc (e.symm ▸ gpf_isPrime hn))
    · omega
  obtain ⟨e', pos'⟩ := strip hm
  have ht : 2 ≤ (n / gpf n) / gpf (n / gpf n) := by
    by_cases h : (n / gpf n) / gpf (n / gpf n) = 1
    · rw [h, Nat.mul_one] at e'
      rw [e, liouville_prime_mul (gpf_isPrime hn) pos, e', prime_sign (gpf_isPrime hm)] at hs
      contradiction
    · omega
  refine ⟨cube, fun p hp => ?_⟩
  have dm : n / gpf n ∣ n := ⟨_, e.trans (Nat.mul_comm _ _)⟩
  have dt : (n / gpf n) / gpf (n / gpf n) ∣ n / gpf n := ⟨_, e'.trans (Nat.mul_comm _ _)⟩
  simp only [sources, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨gpf_isPrime hn, gpf_dvd hn⟩
  · exact ⟨gpf_isPrime hm, Nat.dvd_trans (gpf_dvd hm) dm⟩
  · exact ⟨gpf_isPrime ht, Nat.dvd_trans (gpf_dvd ht) (Nat.dvd_trans dt dm)⟩

def orbitSources (N n t : Nat) : List Nat := (sources n).map (iterPsi N t)

def Reflects (N p : Nat) : Prop :=
  ∃ q, IsPrime p ∧ IsPrime q ∧ p + q = N ∧ psiN N p = q ∧ psiN N q = p

private theorem reflects_of_prime {N p : Nat} (hp : IsPrime p) (hr : 2 ≤ N-p)
    (hq : IsPrime (N-p)) : Reflects N p := by
  refine ⟨N-p, hp, hq, by omega, ReflectionDescentDynamics.gpf_eq_self_of_prime hq, ?_⟩
  unfold psiN
  rw [show N-(N-p) = p by omega, ReflectionDescentDynamics.gpf_eq_self_of_prime hp]

private theorem orbit_prime {N p : Nat} (hp : IsPrime p) (hr : 2 ≤ N-p) (t : Nat) :
    IsPrime (iterPsi N t p) ∧ 2 ≤ N - iterPsi N t p := by
  induction t generalizing p with
  | zero => exact ⟨hp, hr⟩
  | succ t ih =>
    have := Nat.le_of_dvd (by omega : 0 < N-p) (gpf_dvd hr)
    exact ih (p := gpf (N-p)) (gpf_isPrime hr) (by have := hp.1; omega)

-- An odd proper factor of the forced rough composite starts in the lower third.
private theorem seed_bound {N n z p : Nat} (hz : 2 ≤ z) (hn : 2 ≤ n) (hnN : n + 2 ≤ N)
    (rough : IsRough z n) (hc : ¬ IsPrime n) (hp : IsPrime p) (hd : p ∣ n) :
    InOddPrimes N p ∧ 3*p ≤ N := by
  have h3 := rough p hp.1 hd
  have odd : ¬ 2 ∣ p := fun h => by have := rough 2 (by decide) (Nat.dvd_trans h hd); omega
  obtain ⟨m, eq⟩ := hd
  have dm : m ∣ n := ⟨p, eq.trans (Nat.mul_comm _ _)⟩
  have pos := Nat.pos_of_dvd_of_pos dm (by omega : 0 < n)
  have ne : m ≠ 1 := by
    intro h
    rw [h, Nat.mul_one] at eq
    exact hc (eq.symm ▸ hp)
  have hm := rough m (by omega) dm
  have := Nat.mul_le_mul_left p (show 3 ≤ m by omega)
  exact ⟨⟨hp, by omega, by omega, by omega⟩, by omega⟩

private theorem step_high {N p : Nat} (even : N % 2 = 0) (hp : InOddPrimes N p) :
    InOddPrimes N (psiN N p) ∧ (N < 3 * psiN N p → p + psiN N p = N) := by
  obtain ⟨odd, h3, le⟩ := hp.2
  have hr : 2 ≤ N-p := by omega
  have hq := ReflectionDescentDynamics.psiN_odd_prime even odd h3 hr
  exact ⟨hq, fun high => (upper_two_thirds_crnEdge_iff_goldbach even hp ⟨hq, high⟩).mp
    ⟨hq.1, gpf_dvd hr⟩⟩

-- At time zero there is no preceding step to invoke. The seed bound handles it.
theorem two_step_iff {N p : Nat} (even : N % 2 = 0) (hp : InOddPrimes N p)
    (low : 3*p ≤ N) (t : Nat) :
    let a := iterPsi N t p
    Reflects N a ↔ N < 3*a ∨ N < 3 * psiN N a := by
  have invariant (k a : Nat) (ha : InOddPrimes N a) (start : N < 3*a → IsPrime (N-a)) :
      InOddPrimes N (iterPsi N k a) ∧
      (N < 3 * iterPsi N k a → IsPrime (N - iterPsi N k a)) := by
    induction k generalizing a with
    | zero => exact ⟨ha, start⟩
    | succ k ih =>
      obtain ⟨hb, edge⟩ := step_high even ha
      refine ih _ hb ?_
      intro high
      have := edge high
      rw [show N - psiN N a = a by omega]
      exact ha.1
  obtain ⟨ha, hit⟩ := invariant t p hp (by omega)
  have hr : 2 ≤ N - iterPsi N t p := by have := ha.2.2; omega
  constructor
  · rintro ⟨q, _, _, eq, e, _⟩
    omega
  · intro high
    apply reflects_of_prime ha.1 hr
    rcases high with h | h
    · exact hit h
    · exact (ReflectionDescentDynamics.psiN_eq_sub_iff_goldbach hr).mp ((step_high even ha).2 h)

-- The row is forced before the time or the divisor band is chosen.
theorem cycle_reflection_pair {N z H k l : Nat} {r A B C D : Int}
    {ok : Int → Int → Prop} (hz : 1 ≤ z) (hr : 0 < r)
    (forward : Path N H signed ok r 1 r (-1) k A B)
    (backward : Path N H signed ok r (-1) r 1 l C D)
    (window : ∀ x y, ok x y → 2 ≤ x ∧ 2 ≤ y ∧ IsRough z (max x y).natAbs) :
    ∃ x y : Int, x + y = N ∧ ok x y ∧ Composite (max x y) ∧
      signed x = -1 ∧ signed y = -1 ∧ (z+1)^3 ≤ (max x y).natAbs ∧
      ∀ t : Nat,
        let w := orbitSources N (max x y).natAbs t
        (∀ band : List Nat,
          (∀ q, TinyBandLinearFluxDetector.IsPrime q → 1 < q → q*q ≤ N → q ∈ band) →
          totalTinyFlux N w band < 3 → ∃ p ∈ w, Reflects N p) ∧
        (N % 2 = 0 → 2 ≤ z → ∀ p ∈ w, Reflects N p ↔ N < 3*p ∨ N < 3 * psiN N p) := by
  have neg (x : Int) : signed (-x) = -signed x := by simp [signed, Int.neg_mul]
  have sign (x : Int) (hx : 0 < x) : signed x = 1 ∨ signed x = -1 := by
    simp only [signed, Int.sign_eq_one_of_pos hx, Int.one_mul, liouville]
    split <;> simp
  obtain ⟨x, y, hsum, hw, ⟨d, u, hd, hu, he⟩, hx, hy⟩ :=
    ParityCycles.opposite_paths_force_composite_pair forward backward hr signed_mul neg sign
  obtain ⟨hx2, hy2, rough⟩ := window x y hw
  let n := (max x y).natAbs
  have hn : 2 ≤ n := by unfold n; omega
  have hnN : n + 2 ≤ N := by unfold n; omega
  have hc : ¬ IsPrime n := by
    have e : n = d.natAbs * u.natAbs := by unfold n; rw [he, Int.natAbs_mul]
    have lt : d.natAbs < n := by
      have := Nat.mul_le_mul_left d.natAbs (show 2 ≤ u.natAbs by omega)
      omega
    exact fun h => h.2 _ (by omega : 1 < d.natAbs) lt ⟨_, e⟩
  have hs : liouville n = -1 := by
    have h : signed (max x y) = -1 := by
      cases Int.le_total x y with
      | inl e => rwa [Int.max_eq_right e]
      | inr e => rwa [Int.max_eq_left e]
    rwa [signed, Int.sign_eq_one_of_pos (by omega : 0 < max x y), Int.one_mul] at h
  obtain ⟨cube, src⟩ := three_sources hz hn rough hc hs
  refine ⟨x, y, hsum, hw, ⟨d, u, hd, hu, he⟩, hx, hy, cube, ?_⟩
  intro t
  constructor
  case right =>
    intro even hz2 p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    obtain ⟨ha', low⟩ := seed_bound hz2 hn hnN rough hc (src a ha).1 (src a ha).2
    exact two_step_iff even ha' low t
  intro band complete budget
  have valid (p) (hp : p ∈ orbitSources N n t) : IsPrime p ∧ 2 ≤ N-p := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    have := Nat.le_of_dvd (by omega : 0 < n) (src a ha).2
    exact orbit_prime (src a ha).1 (by omega) t
  have range (p) (hp : p ∈ orbitSources N n t) : 2 ≤ N-p ∧ N-p ≤ N :=
    ⟨(valid p hp).2, Nat.sub_le _ _⟩
  obtain ⟨p, hp, hq⟩ := TinyBandLinearFluxDetector.tiny_band_linear_flux_goldbach
    N 1 N (orbitSources N n t) band range (fun _ _ _ h _ => h.1) complete budget
  exact ⟨p, hp, reflects_of_prime (valid p hp).1 (valid p hp).2 (prime_iff.mpr hq)⟩

#print axioms two_step_iff
#print axioms cycle_reflection_pair

-- The first index is the common root of the two paths in each certificate.
private inductive Sample : Int → Int → Int → Prop where
  | a : Sample 307 27323 38213
  | b : Sample 307 53795 11741
  | c : Sample 307 30845 34691
  | d : Sample 307 10745 54791
  | e : Sample 307 17873 47663
  | f : Sample 307 17951 47585
  | g : Sample 269 19637 45899
  | h : Sample 269 49385 16151
  | i : Sample 269 44285 21251
  | j : Sample 269 22865 42671
  | k : Sample 269 39065 26471
  | l : Sample 269 23387 42149
  | m : Sample 269 13055 52481
  | n : Sample 269 8441 57095
  | o : Sample 269 42671 22865
  | p : Sample 263 6049 41107
  | q : Sample 263 26455 20701
  | r : Sample 263 23749 23407
  | s : Sample 263 17095 30061
  | u : Sample 263 45745 1411
  | v : Sample 263 6391 40765

private theorem forward_sample : ∃ A B, Path 65536 187 signed (Sample 307) 307 1 307 (-1) 3 A B := by
  refine ⟨_, _,
    .step (a := -89) (b := 103) (t := 371) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .a
    (.step (a := -145) (b := 59) (t := 199) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .b
    (.step (a := -155) (b := 113) (t := 307) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .c (.stop _ _)))⟩
  all_goals decide

private theorem backward_sample : ∃ A B, Path 65536 187 signed (Sample 307) 307 (-1) 307 1 3 A B := by
  refine ⟨_, _,
    .step (a := -35) (b := 187) (t := 293) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .d
    (.step (a := -61) (b := 77) (t := 619) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .e
    (.step (a := -29) (b := 155) (t := 307) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .f (.stop _ _)))⟩
  all_goals decide

private theorem forward_delayed : ∃ A B, Path 65536 187 signed (Sample 269) 269 1 269 (-1) 3 A B := by
  refine ⟨_, _,
    .step (a := -73) (b := 79) (t := 581) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .g
    (.step (a := -85) (b := 31) (t := 521) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .h
    (.step (a := -85) (b := 79) (t := 269) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .i (.stop _ _)))⟩
  all_goals decide

private theorem backward_delayed : ∃ A B, Path 65536 187 signed (Sample 269) 269 (-1) 269 1 6 A B := by
  refine ⟨_, _,
    .step (a := -85) (b := 71) (t := 601) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .j
    (.step (a := -65) (b := 103) (t := 257) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .k
    (.step (a := -91) (b := 113) (t := 373) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .l
    (.step (a := -35) (b := 143) (t := 367) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .m
    (.step (a := -23) (b := 95) (t := 601) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .n
    (.step (a := -71) (b := 85) (t := 269) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .o (.stop _ _))))))⟩
  all_goals decide

private theorem rough3 {n : Nat} (h₂ : ¬2 ∣ n) (h₃ : ¬3 ∣ n) : IsRough 3 n := by
  intro d hd h
  by_cases e : d = 2
  · exact False.elim (h₂ (e ▸ h))
  by_cases e : d = 3
  · exact False.elim (h₃ (e ▸ h))
  omega

private theorem sample_window {root : Int} (x y : Int) (row : Sample root x y) :
    2 ≤ x ∧ 2 ≤ y ∧ IsRough 3 (max x y).natAbs := by
  cases row <;> exact ⟨by decide, by decide, rough3 (by decide) (by decide)⟩

private def band256 := (List.range 257).filter isPrimeB

private theorem complete256 (q : Nat) (hq : TinyBandLinearFluxDetector.IsPrime q)
    (_ : 1 < q) (hsq : q*q ≤ 65536) : q ∈ band256 := by
  have bound : q < 257 := by
    by_cases h : 257 ≤ q
    · have := Nat.mul_le_mul h h; omega
    · omega
  exact List.mem_filter.mpr ⟨List.mem_range.mpr bound,
    NonErgodicParityDynamics.isPrimeB_eq_true_iff.mpr (prime_iff.mpr hq)⟩

private theorem sample_result {r : Int} {k l n t : Nat} (hr : 0 < r)
    (f : ∃ A B, Path 65536 187 signed (Sample r) r 1 r (-1) k A B)
    (b : ∃ A B, Path 65536 187 signed (Sample r) r (-1) r 1 l A B)
    (identify : ∀ x y, Sample r x y → signed x = -1 → signed y = -1 → (max x y).natAbs = n)
    (test : totalTinyFlux 65536 (orbitSources 65536 n t) band256 < 3 ∨
      ∃ p ∈ orbitSources 65536 n t, 65536 < 3*p ∨ 65536 < 3 * psiN 65536 p) :
    ∃ p ∈ orbitSources 65536 n t, Reflects 65536 p := by
  obtain ⟨_, _, forward⟩ := f
  obtain ⟨_, _, backward⟩ := b
  obtain ⟨x, y, _, row, _, hx, hy, _, reflect⟩ :=
    cycle_reflection_pair (N := 65536) (z := 3) (by decide) hr forward backward sample_window
  rw [identify x y row hx hy] at reflect
  rcases test with budget | ⟨p, hp, high⟩
  · exact (reflect t).1 band256 complete256 budget
  · exact ⟨p, hp, ((reflect t).2 (by decide) (by decide) p hp).mpr high⟩

-- The finite checks reduce trial division and the list of primes through 256.
set_option maxRecDepth 4096

theorem cycle_reflection_at_65536 :
    ∃ p ∈ orbitSources 65536 54791 0, Reflects 65536 p :=
  sample_result (r := 307) (by decide) forward_sample backward_sample
    (by intro x y row; cases row <;> decide) (.inl (by decide))

-- Even using both sides at time zero fails. A hit at t = 8 precedes detection.
theorem delayed_trace :
    (∀ p ∈ sources 13055 ++ sources 52481, ¬ IsPrime (65536 - p)) ∧
    (List.range 10).map (fun t =>
      let w := orbitSources 65536 52481 t
      (totalTinyFlux 65536 w band256, w.filter (fun p => isPrimeB (65536 - p)))) =
      [(4, []), (4, []), (5, []), (6, []), (5, []), (4, []), (7, []), (3, []),
       (6, [5039]), (2, [60497])] := by
  simp only [← NonErgodicParityDynamics.isPrimeB_eq_true_iff]
  decide

theorem delayed_reflection_at_65536 :
    ∃ p ∈ orbitSources 65536 52481 8, Reflects 65536 p :=
  sample_result (r := 269) (by decide) forward_delayed backward_delayed
    (by intro x y row; cases row <;> decide) (.inr (by decide))

#print axioms cycle_reflection_at_65536
#print axioms delayed_trace
#print axioms delayed_reflection_at_65536

-- A transient 263 and one closed eight-cycle. All three sources stay here forever.
private def trap : List Nat := [263, 29, 683, 2213, 211, 229, 281, 5, 31]

theorem trapped_at_47156 (t : Nat) :
    (∀ p ∈ orbitSources 47156 40765 t, ¬ Reflects 47156 p) ∧
    (∀ band : List Nat,
      (∀ q, TinyBandLinearFluxDetector.IsPrime q → 1 < q → q*q ≤ 47156 → q ∈ band) →
      3 ≤ totalTinyFlux 47156 (orbitSources 47156 40765 t) band) := by
  have forward : ∃ A B, Path 47156 187 signed (Sample 263) 263 1 263 (-1) 3 A B := by
    refine ⟨_, _,
      .step (a := -23) (b := 101) (t := 407) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .p
      (.step (a := -65) (b := 163) (t := 127) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .q
      (.step (a := -187) (b := 89) (t := 263) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .r (.stop _ _)))⟩
    all_goals decide
  have backward : ∃ A B, Path 47156 187 signed (Sample 263) 263 (-1) 263 1 3 A B := by
    refine ⟨_, _,
      .step (a := -65) (b := 23) (t := 1307) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .s
      (.step (a := -35) (b := 17) (t := 83) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .u
      (.step (a := -77) (b := 155) (t := 263) ?_ ?_ ?_ ?_ ?_ ?_ ?_ .v (.stop _ _)))⟩
    all_goals decide
  obtain ⟨_, _, fwd⟩ := forward
  obtain ⟨_, _, bwd⟩ := backward
  obtain ⟨x, y, _, row, _, hx, hy, _, reflect⟩ :=
    cycle_reflection_pair (N := 47156) (z := 3) (r := 263)
      (by decide) (by decide) fwd bwd sample_window
  have identify : signed x = -1 → signed y = -1 → (max x y).natAbs = 40765 := by
    cases row <;> decide
  rw [identify hx hy] at reflect
  have closed : ∀ a ∈ trap, psiN 47156 a ∈ trap := by decide
  have small : ∀ a ∈ trap, 3*a ≤ 47156 := by decide
  have stays (k a : Nat) (ha : a ∈ trap) : iterPsi 47156 k a ∈ trap := by
    induction k generalizing a with
    | zero => exact ha
    | succ k ih => exact ih _ (closed a ha)
  have miss (p) (hp : p ∈ orbitSources 47156 40765 t) : ¬ Reflects 47156 p := by
    rw [(reflect t).2 (by decide) (by decide) p hp]
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    have init : ∀ a ∈ sources 40765, a ∈ trap := by decide
    have here := stays t a (init a ha)
    exact not_or.mpr ⟨Nat.not_lt.mpr (small _ here), Nat.not_lt.mpr (small _ (closed _ here))⟩
  refine ⟨miss, fun band complete => Nat.le_of_not_lt fun budget => ?_⟩
  obtain ⟨p, hp, hit⟩ := (reflect t).1 band complete budget
  exact miss p hp hit

-- Keeping a different prime factor of 47156 - 263 escapes in one step.
theorem alternate_edge_at_47156 :
    263 ∈ sources 40765 ∧ IrreversibleCollapseCore.crnEdge 47156 263 7 ∧
    7 ≠ psiN 47156 263 ∧ Reflects 47156 7 := by
  have prime : IsPrime 7 := NonErgodicParityDynamics.isPrimeB_eq_true_iff.mp (by decide)
  exact ⟨by decide, ⟨prime, by decide⟩, by decide, reflects_of_prime prime (by decide)
    (NonErgodicParityDynamics.isPrimeB_eq_true_iff.mp (by decide))⟩

#print axioms trapped_at_47156
#print axioms alternate_edge_at_47156

end CycleReflection
