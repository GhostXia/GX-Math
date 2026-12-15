/-
  ChebyshevBarrierUnified.lean
  ----------------------------
  Entry 066: zero-import pure Lean 4.36.0 module (no Mathlib, no sorry, no native_decide).

  Synthesis plan B: a unified unconditional Chebyshev barrier for three consecutive
  powerful numbers and strong-power middle terms T_n(y) in Erdős Problem 364.

  This file is self-contained. It embeds, with their full proofs, the following
  zero-import modules (all definitions and theorems copied verbatim, except that
  `#print axioms` commands are omitted):
    * Entry 034, ChebyshevOddPrimeSplitting.lean
    * Entry 036, ChebyshevPrimeTreeDescent.lean
    * Entry 061/064, ChebyshevCompositeWpTheory.lean
    * Entry 056, ChebyshevCompositeSquareReduction.lean
    * Entry 046, ChebyshevOddSquareRunge.lean
    * Entry 052, ChebyshevOddSquareGeneral.lean
    * Entry 057, ChebyshevOddSquareGeneral2.lean
    * Entry 045, W5EndToEnd.lean
    * Entry 024, ChebyshevCubicExclusion.lean
    * Entry 031, ChebyshevCubicComplete.lean

  New results in namespace `ChebyshevBarrierUnified` (at the end):
    1. `chebW_square_descent_mod8_three`: for an odd prime p = 3 (mod 8), odd m,
       even y with |y| >= 2, W_{p*m}(y) is never a square.  This removes Entry 056's
       restriction on the inner index in the p = 3 (mod 8) branch (both gcd branches
       are excluded by the mod-8 obstruction P = 5 (mod 8)).
    2. `chebW_square_descent_mod8_seven`: for an odd prime p = 7 (mod 8), odd m,
       even y with |y| >= 2, non-squareness of W_m(y) descends to non-squareness of
       W_{p*m}(y).  The case p = 5 (mod 8) is not covered by this square descent; in
       the gcd = p branch the outer factor can be p times a square.
    3. `chebW_not_square_of_runge_range`: non-squareness of odd W_n(y) for
       3 <= n <= 33 and |y| >= 2, bridged across the Runge entry namespaces.
    4. `chebW_square_barrier_infinite`: an infinite family of non-square outer
       Chebyshev quotients W_{q*b}(y), where b in [3,33] odd and every prime divisor
       of q is 3 (mod 4).  Along the descent, primes 3 (mod 8) exclude squares
       directly and primes 7 (mod 8) are peeled off until the base range is reached.
       Example: W_171 = W_{9*19} and W_51 = W_{3*17}, new relative to the finite
       index range 3..33 of Entry 057 and to Entry 056.
    5. `chebT_powerful_composite_barrier`: the strong-power barrier for composite
       n = p*b (p odd prime, b odd, y even, |y| >= 2): if T_{p*b}(y) is powerful,
       then either p does not divide T_b(y), all factors T_b(y), W_p(T_b(y)) are
       powerful, and the outer quotient W_p(T_b(y)) satisfies the Entry 061 mod-8
       lock and cube-kernel valuation lower bound for p = 3,5 (mod 8) (resp. mod-8
       and 8p congruence locks for p = 1,7 (mod 8)); or p divides T_b(y), with
       T_{p*b}(y) = p^2 z Q, W_p(T_b(y)) = p Q, p^2 not dividing W_p(T_b(y)), both
       p*T_b(y) and Q powerful, and exact v_p(T_{p*b}(y)) carried by the descent law.
    6. `chebW_small_index_cube_barriers`: for n = 3,5 the complete square and cube
       cofactor exclusions: W_3(y) != v^2, W_5(y) != v^2, W_3(y) != v^3,
       W_3(y) != 3 v^3, and W_5(y) != v^3 for every even nonzero y; when 5 | y,
       the cofactor W_5(y)/5 = Q_5(y/5) is also excluded from cubes (Entry 045).
    7. `chebyshevBarrierUnified`: a packaged statement of the square and strong-power
       barriers together.
    8. `chebT_prime_power_tower_strong_barrier`: for an odd prime q = 2k+1, odd r,
       even a, if T_{q^e r}(a) is powerful, then every level T_{q^j r}(a), j <= e,
       is powerful away from q, and at every level j < e the complete prime/composite
       dichotomy `StrongPowerCompositeBarrier` holds for the step
       T_{q^j r}(a) -> W_q(T_{q^j r}(a)) -> T_{q^{j+1} r}(a), with the exact
       valuation coupling `q^(n+1) | T_{q^{j+1}r}(a) <-> q^n | T_{q^j r}(a)`
       for all n >= 1.  This is the tower unification of Entries 036 and 064.

  Scope warning: Erdős Problem 364 remains open.  No statement here excludes all
  powerful T_n(y); the results are exact finite-range, residue-class and valuation
  barriers for the indicated families and small indices.

  All keystones below are proved from Lean 4 core axioms only; no `sorry`,
  no `native_decide`, no Mathlib.
-/

/- ==================== embedded: lean\pure\ChebyshevOddPrimeSplitting.lean ==================== -/
/-
  ChebyshevOddPrimeSplitting.lean
  -------------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no sorry, no native_decide).

  Unified coprime powerful splitting and recursive descent for ALL odd-prime
  Chebyshev quotients `T_q(y) = y * W_{(q-1)/2}(y)` in Erdős Problem 364.

  Generalizes Entries 032 (`q = 3`) and 033 (`q = 5`) to every odd prime `q = 2k + 1`
  simultaneously, and combines with `chebT_mul_compose` to give an unconditional
  recursive step-down for every composite odd index `m = q * r`.

  Main theorems (all verified over standard axioms [propext, Classical.choice, Quot.sound]):
  1. `chebT_odd_eq_mul_W` & `chebW_mod_sq`:
     For every `k : Nat`, `T_{2k+1}(y) = y * W_k(y)` and
     `y^2 ∣ (W_k(y) - (-1)^k * (2k + 1))`.
  2. `common_dvd_y_chebW_dvd_odd`:
     Any common divisor `d` of `y` and `W_k(y)` divides `2k + 1`.
  3. `powerful_chebT_prime_not_dvd`:
     For ANY odd prime `q = 2k + 1`, if `q ∤ y` and `T_q(y)` is powerful,
     then **both** `y` and `W_k(y)` are powerful.
  4. `chebW_div_odd_of_dvd` & `powerful_chebT_prime_dvd`:
     For ANY odd prime `q = 2k + 1` and `y = q * z`, `W_k(q * z) = q * Q` with
     `gcd(q^2 * z, Q) = 1`; if `T_q(q * z)` is powerful, then **both**
     `q^2 * z` (i.e. `q * y`) and `Q = W_k(q * z) / q` are powerful.
  5. `chebT_mul_compose` & `powerful_chebT_composite_step_down`:
     For ANY odd prime `q = 2k + 1` dividing `m = q * r` (`r` arbitrary),
     if `T_m(a)` is powerful, then setting `y = T_r(a)`:
     - either `q ∤ y` and BOTH `y` and `W_k(y)` are powerful,
     - or `q ∣ y` (`y = q * z`) and BOTH `q * y` and `W_k(y) / q` are powerful.
-/

namespace ChebyshevOddPrimeSplitting

/-! ### 1. Core Definitions -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsPowerfulInt (x : Int) : Prop :=
  ∀ p : Nat, IsPrime p → (p : Int) ∣ x → ((p * p : Nat) : Int) ∣ x

def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, a => a
  | n + 2, a => 2 * a * chebT (n + 1) a - chebT n a

def chebW : Nat → Int → Int
  | 0, _ => 1
  | 1, a => 4 * a * a - 3
  | k + 2, a => (4 * a * a - 2) * chebW (k + 1) a - chebW k a

/-! ### 2. Basic Prime & Coprime Cancellation Helpers -/

theorem dvd_mul_of_coprime_nat {a b c : Nat} (hcop : Nat.gcd a b = 1) (h : a ∣ b * c) : a ∣ c := by
  have h1 : a ∣ a * c := Nat.dvd_mul_right a c
  have h2 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd h1 h
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h2
  exact h2

theorem prime_dvd_mul_nat {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | heq
      · exact h1
      · exfalso; exact ha (by rw [← heq]; exact Nat.gcd_dvd_right p a)
    exact dvd_mul_of_coprime_nat hcop h

theorem prime_dvd_mul_int {p : Nat} (hp : IsPrime p) {x y : Int}
    (h : (p : Int) ∣ x * y) : (p : Int) ∣ x ∨ (p : Int) ∣ y := by
  have hnat : p ∣ (x * y).natAbs := Int.ofNat_dvd_left.mp h
  rw [Int.natAbs_mul] at hnat
  rcases prime_dvd_mul_nat hp hnat with hx | hy
  · exact Or.inl (Int.ofNat_dvd_left.mpr hx)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hy)

theorem prime_sq_dvd_mul_of_not_dvd {p : Nat} (hp : IsPrime p) {x y : Int}
    (h : ((p * p : Nat) : Int) ∣ x * y) (hny : ¬ (p : Int) ∣ y) :
    ((p * p : Nat) : Int) ∣ x := by
  have hnat : p * p ∣ x.natAbs * y.natAbs := by
    have := Int.ofNat_dvd_left.mp h
    rwa [Int.natAbs_mul] at this
  have hny_nat : ¬ p ∣ y.natAbs := fun hd => hny (Int.ofNat_dvd_left.mpr hd)
  have hcop : Nat.gcd p y.natAbs = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p y.natAbs) with h1 | heq
    · exact h1
    · exfalso; exact hny_nat (by rw [← heq]; exact Nat.gcd_dvd_right p y.natAbs)
  have hp_dvd_x : p ∣ x.natAbs := by
    have h1 : p ∣ y.natAbs * x.natAbs := by
      rw [Nat.mul_comm]
      exact Nat.dvd_trans (Nat.dvd_mul_right p p) hnat
    exact dvd_mul_of_coprime_nat hcop h1
  rcases hp_dvd_x with ⟨x', hx'⟩
  rw [hx'] at hnat
  have hp_pos : 0 < p := by have := hp.1; omega
  have hnat2 : p ∣ y.natAbs * x' := by
    rcases hnat with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : p * (y.natAbs * x') = p * (p * k) := by
      have : p * x' * y.natAbs = p * (y.natAbs * x') := by rw [Nat.mul_assoc, Nat.mul_comm x' y.natAbs]
      rw [← this, hk, Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left hp_pos h1
  have hp_dvd_x' : p ∣ x' := dvd_mul_of_coprime_nat hcop hnat2
  rcases hp_dvd_x' with ⟨x'', hx''⟩
  exact Int.ofNat_dvd_left.mpr ⟨x'', by rw [hx', hx'', Nat.mul_assoc]⟩

/-! ### 3. Chebyshev Recurrence Identities & Composition -/

theorem chebT_step_two (a : Int) (n : Nat) :
    chebT (n + 4) a = (4 * a * a - 2) * chebT (n + 2) a - chebT n a := by
  have h1 : chebT (n + 4) a = 2 * a * chebT (n + 3) a - chebT (n + 2) a := rfl
  have h2 : chebT (n + 3) a = 2 * a * chebT (n + 2) a - chebT (n + 1) a := rfl
  have h3 : chebT (n + 2) a = 2 * a * chebT (n + 1) a - chebT n a := rfl
  grind

theorem chebT_odd_eq_mul_W (a : Int) :
    ∀ k : Nat, chebT (2 * k + 1) a = a * chebW k a
  | 0 => by simp [chebT, chebW]
  | 1 => by
    show chebT 3 a = a * chebW 1 a
    simp only [chebT, chebW]; grind
  | k + 2 => by
    have ih1 := chebT_odd_eq_mul_W a (k + 1)
    have ih0 := chebT_odd_eq_mul_W a k
    have hstep := chebT_step_two a (2 * k + 1)
    have heq4 : 2 * (k + 2) + 1 = (2 * k + 1) + 4 := by omega
    have heq2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [heq4, hstep, ← heq2, ih1, ih0]
    simp only [chebW]; grind

theorem chebW_mod_sq (a : Int) :
    ∀ k : Nat, (a * a) ∣ (chebW k a - (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int))
  | 0 => by
    refine ⟨0, ?_⟩
    simp [chebW]
  | 1 => by
    refine ⟨4, ?_⟩
    simp only [chebW, Int.pow_one]
    grind
  | k + 2 => by
    rcases chebW_mod_sq a (k + 1) with ⟨q1, hq1⟩
    rcases chebW_mod_sq a k with ⟨q0, hq0⟩
    have hw1 : chebW (k + 1) a = a * a * q1 + (-1 : Int) ^ (k + 1) * ((2 * (k + 1) + 1 : Nat) : Int) := by omega
    have hw0 : chebW k a = a * a * q0 + (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int) := by omega
    have hs1 : (-1 : Int) ^ (k + 1) = -((-1 : Int) ^ k) := by rw [Int.pow_succ]; omega
    have hs2 : (-1 : Int) ^ (k + 2) = (-1 : Int) ^ k := by rw [Int.pow_succ, hs1]; omega
    refine ⟨4 * chebW (k + 1) a - 2 * q1 - q0, ?_⟩
    simp only [chebW]
    rw [hs2]
    have hsub : (4 * a * a - 2) * chebW (k + 1) a - chebW k a =
                4 * a * a * chebW (k + 1) a - 2 * chebW (k + 1) a - chebW k a := by grind
    rw [hsub]
    have hlin : 2 * chebW (k + 1) a + chebW k a =
                a * a * (2 * q1 + q0) - (-1 : Int) ^ k * ((2 * (k + 2) + 1 : Nat) : Int) := by
      rw [hw1, hw0, hs1]; grind
    grind

theorem chebT_add_sub (a : Int) :
    ∀ n m : Nat, m ≤ n →
      chebT (n + m) a + chebT (n - m) a = 2 * chebT n a * chebT m a := by
  intro n m
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    intro hle
    match m with
    | 0 => simp [chebT]; omega
    | 1 =>
      cases n with
      | zero => omega
      | succ n' =>
        have h1 : chebT (n' + 2) a = 2 * a * chebT (n' + 1) a - chebT n' a := rfl
        have h2 : n' + 1 + 1 = n' + 2 := by omega
        have h3 : n' + 1 - 1 = n' := by omega
        rw [h2, h3]; simp only [chebT]; grind
    | m' + 2 =>
      have hrec : chebT (m' + 2) a = 2 * a * chebT (m' + 1) a - chebT m' a := rfl
      have h1 := ih (m' + 1) (by omega) (n + 1) (by omega)
      have h2 := ih (m' + 1) (by omega) (n - 1) (by omega)
      have h3 := ih m' (by omega) n (by omega)
      have hn1 : chebT (n + 1) a + chebT (n - 1) a = 2 * chebT n a * chebT 1 a :=
        ih 1 (by omega) n (by omega)
      have he1 : (n + 1) + (m' + 1) = n + (m' + 2) := by omega
      have he2 : (n + 1) - (m' + 1) = n - m' := by omega
      have he3 : (n - 1) + (m' + 1) = n + m' := by omega
      have he4 : (n - 1) - (m' + 1) = n - (m' + 2) := by omega
      rw [he1, he2] at h1
      rw [he3, he4] at h2
      have hT1 : chebT 1 a = a := rfl
      rw [hT1] at hn1
      rw [hrec]; grind

theorem chebT_mul_compose (a : Int) (r : Nat) :
    ∀ q : Nat, chebT (q * r) a = chebT q (chebT r a)
  | 0 => by simp [chebT]
  | 1 => by simp [chebT]
  | q + 2 => by
    have ih1 := chebT_mul_compose a r (q + 1)
    have ih0 := chebT_mul_compose a r q
    have hadd := chebT_add_sub a ((q + 1) * r) r (by
      have : (q + 1) * r = q * r + r := Nat.succ_mul q r
      omega)
    have h1 : (q + 1) * r + r = (q + 2) * r := by
      rw [Nat.succ_mul (q + 1) r]
    have h2 : (q + 1) * r - r = q * r := by
      rw [Nat.succ_mul q r, Nat.add_sub_cancel]
    rw [h1, h2] at hadd
    simp only [chebT]
    rw [← ih1, ← ih0]
    grind

/-! ### 4. Universal Odd-Prime Coprime Splitting of `T_q(y) = y * W_{(q-1)/2}(y)` -/

/-- Any common divisor `d` of `y` and `W_k(y)` divides `2k + 1`. -/
theorem common_dvd_y_chebW_dvd_odd {d y : Int} {k : Nat}
    (h1 : d ∣ y) (h2 : d ∣ chebW k y) : d ∣ ((2 * k + 1 : Nat) : Int) := by
  rcases h1 with ⟨c1, hc1⟩
  rcases h2 with ⟨c2, hc2⟩
  rcases chebW_mod_sq y k with ⟨q, hq⟩
  have hsign : (-1 : Int) ^ k * (-1 : Int) ^ k = 1 := by
    clear hq hc2 hc1 c2 c1 d y
    induction k with
    | zero => decide
    | succ n ih =>
      rw [Int.pow_succ]
      have : (-1 : Int) ^ n * -1 * ((-1 : Int) ^ n * -1) = (-1 : Int) ^ n * (-1 : Int) ^ n := by grind
      rw [this, ih]
  have hval : (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int) = chebW k y - y * y * q := by omega
  have hdiv_signed : d ∣ ((-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := by
    refine ⟨c2 - c1 * y * q, ?_⟩
    rw [hval, hc2, hc1]; grind
  rcases hdiv_signed with ⟨m, hm⟩
  refine ⟨(-1 : Int) ^ k * m, ?_⟩
  have : ((2 * k + 1 : Nat) : Int) = (-1 : Int) ^ k * ((-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := by
    rw [← Int.mul_assoc, hsign, Int.one_mul]
  rw [this, hm]; grind

/-- **Universal Branch 1 (`q ∤ y`)**:
    For ANY odd prime `q = 2k + 1`, if `q ∤ y` and `T_q(y)` is powerful, then
    **both** `y` and `W_k(y)` are powerful. -/
theorem powerful_chebT_prime_not_dvd {k : Nat} (hq : IsPrime (2 * k + 1)) {y : Int}
    (hnd : ¬ ((2 * k + 1 : Nat) : Int) ∣ y)
    (hpow : IsPowerfulInt (chebT (2 * k + 1) y)) :
    IsPowerfulInt y ∧ IsPowerfulInt (chebW k y) := by
  rw [chebT_odd_eq_mul_W y k] at hpow
  have hnot_common : ∀ p : Nat, IsPrime p → (p : Int) ∣ y → (p : Int) ∣ chebW k y → False := by
    intro p hp hpy hpw
    have hd : p ∣ (2 * k + 1) := Int.ofNat_dvd.mp (common_dvd_y_chebW_dvd_odd hpy hpw)
    rcases hq.2 p hd with h1 | heq
    · have := hp.1; omega
    · rw [heq] at hpy; exact hnd hpy
  constructor
  · intro p hp hpy
    exact prime_sq_dvd_mul_of_not_dvd hp (hpow p hp (Int.dvd_mul_of_dvd_left hpy)) (hnot_common p hp hpy)
  · intro p hp hpw
    have hmul : ((p * p : Nat) : Int) ∣ chebW k y * y := by
      rw [Int.mul_comm]
      exact hpow p hp (Int.dvd_mul_of_dvd_right hpw)
    exact prime_sq_dvd_mul_of_not_dvd hp hmul (fun hpy => hnot_common p hp hpy hpw)

/-- When `y = (2k + 1) * z`, `W_k(y)` is divisible by `2k + 1`, and the quotient
    `Q = W_k(y) / (2k + 1)` satisfies `Q ≡ (-1)^k (mod (2k + 1) * z^2)`. -/
theorem chebW_div_odd_of_dvd (k : Nat) (z : Int) :
    ∃ Q : Int,
      chebW k (((2 * k + 1 : Nat) : Int) * z) = ((2 * k + 1 : Nat) : Int) * Q ∧
      (((2 * k + 1 : Nat) : Int) * z * z) ∣ (Q - (-1 : Int) ^ k) := by
  let q : Int := ((2 * k + 1 : Nat) : Int)
  rcases chebW_mod_sq (q * z) k with ⟨m, hm⟩
  refine ⟨q * z * z * m + (-1 : Int) ^ k, ?_, ⟨m, by grind⟩⟩
  have h1 : chebW k (q * z) = (q * z) * (q * z) * m + (-1 : Int) ^ k * q := by
    dsimp only [q] at hm ⊢; omega
  rw [h1]; grind

/-- **Universal Branch 2 (`y = q * z`, for ANY odd `q = 2k + 1`)**:
    For ANY odd `q = 2k + 1` (prime or composite) and `y = q * z`, writing `W_k(q * z) = q * Q`,
    we have `T_q(q * z) = (q * y) * Q` with coprime factors; if `T_q(q * z)` is powerful,
    then **both** `q * y` (`= q^2 * z`) and `Q` are powerful. -/
theorem powerful_chebT_odd_dvd {k : Nat} {z : Int}
    (hpow : IsPowerfulInt (chebT (2 * k + 1) (((2 * k + 1 : Nat) : Int) * z))) :
    ∃ Q : Int,
      chebW k (((2 * k + 1 : Nat) : Int) * z) = ((2 * k + 1 : Nat) : Int) * Q ∧
      IsPowerfulInt (((2 * k + 1 : Nat) : Int) * (((2 * k + 1 : Nat) : Int) * z)) ∧
      IsPowerfulInt Q := by
  let q : Int := ((2 * k + 1 : Nat) : Int)
  rcases chebW_div_odd_of_dvd k z with ⟨Q, hQ_eq, ⟨m, hm⟩⟩
  refine ⟨Q, hQ_eq, ?_⟩
  have hsplit : chebT (2 * k + 1) (q * z) = (q * (q * z)) * Q := by
    rw [chebT_odd_eq_mul_W (q * z) k, hQ_eq]; grind
  rw [hsplit] at hpow
  have hcop : ∀ p : Nat, IsPrime p → (p : Int) ∣ (q * (q * z)) → (p : Int) ∣ Q → False := by
    intro p hp h1 h2
    have hp_qz : (p : Int) ∣ q ∨ (p : Int) ∣ z := by
      rcases prime_dvd_mul_int hp h1 with hq1 | hqz
      · exact Or.inl hq1
      · exact prime_dvd_mul_int hp hqz
    have hdiv_sgn : (p : Int) ∣ ((-1 : Int) ^ k) := by
      have hQ : (-1 : Int) ^ k = Q - q * z * z * m := by
        dsimp only [q] at hm ⊢; omega
      rcases h2 with ⟨c2, hc2⟩
      rcases hp_qz with ⟨c1, hc1⟩ | ⟨c1, hc1⟩
      · refine ⟨c2 - c1 * z * z * m, ?_⟩
        rw [hQ, hc2, hc1]; grind
      · refine ⟨c2 - q * c1 * z * m, ?_⟩
        rw [hQ, hc2, hc1]; grind
    have hdiv1 : (p : Int) ∣ 1 := by
      rcases hdiv_sgn with ⟨c, hc⟩
      have hsign : (-1 : Int) ^ k * (-1 : Int) ^ k = 1 := by
        clear hpow hsplit hm hQ_eq hc c h1 h2 hp_qz q
        induction k with
        | zero => decide
        | succ n ih =>
          rw [Int.pow_succ]
          have : (-1 : Int) ^ n * -1 * ((-1 : Int) ^ n * -1) = (-1 : Int) ^ n * (-1 : Int) ^ n := by grind
          rw [this, ih]
      refine ⟨(-1 : Int) ^ k * c, ?_⟩
      calc (1 : Int) = (-1 : Int) ^ k * (-1 : Int) ^ k := hsign.symm
        _ = (-1 : Int) ^ k * ((p : Int) * c) := by rw [hc]
        _ = (p : Int) * ((-1 : Int) ^ k * c) := Int.mul_left_comm _ _ _
    have hnat : p ∣ 1 := Int.ofNat_dvd.mp hdiv1
    have := Nat.le_of_dvd (by decide) hnat
    have := hp.1
    omega
  constructor
  · intro p hp h1
    exact prime_sq_dvd_mul_of_not_dvd hp (hpow p hp (Int.dvd_mul_of_dvd_left h1)) (hcop p hp h1)
  · intro p hp h2
    have hmul : ((p * p : Nat) : Int) ∣ Q * (q * (q * z)) := by
      rw [Int.mul_comm]
      exact hpow p hp (Int.dvd_mul_of_dvd_right h2)
    exact prime_sq_dvd_mul_of_not_dvd hp hmul (fun h1 => hcop p hp h1 h2)

/-! ### 5. Composite Odd-Index Recursive Step-Down Theorem -/

/-- **Composite Odd-Index Step-Down Theorem**:
    For ANY odd prime `q = 2k + 1`, ANY `r : Nat`, and ANY `a : Int`,
    if `T_{q * r}(a)` is powerful, then setting `y = T_r(a)`:
    - **Case 1 (`q ∤ y`)**: BOTH `y` and `W_k(y)` are powerful;
    - **Case 2 (`q ∣ y`)**: `W_k(y) = q * Q` and BOTH `q * y` and `Q` are powerful. -/
theorem powerful_chebT_composite_step_down {k r : Nat} (hq : IsPrime (2 * k + 1)) {a : Int}
    (hpow : IsPowerfulInt (chebT ((2 * k + 1) * r) a)) :
    let y := chebT r a
    (¬ ((2 * k + 1 : Nat) : Int) ∣ y ∧ IsPowerfulInt y ∧ IsPowerfulInt (chebW k y)) ∨
    (∃ z Q : Int, y = ((2 * k + 1 : Nat) : Int) * z ∧
                  chebW k y = ((2 * k + 1 : Nat) : Int) * Q ∧
                  IsPowerfulInt (((2 * k + 1 : Nat) : Int) * y) ∧
                  IsPowerfulInt Q) := by
  rw [chebT_mul_compose a r (2 * k + 1)] at hpow
  by_cases hdvd : ((2 * k + 1 : Nat) : Int) ∣ chebT r a
  · right
    rcases hdvd with ⟨z, hz⟩
    rw [hz] at hpow
    rcases powerful_chebT_odd_dvd hpow with ⟨Q, hQ_eq, hpy, hpQ⟩
    exact ⟨z, Q, hz, by rw [hz]; exact hQ_eq, by rw [hz]; exact hpy, hpQ⟩
  · left
    rcases powerful_chebT_prime_not_dvd hq hdvd hpow with ⟨hpy, hpW⟩
    exact ⟨hdvd, hpy, hpW⟩


end ChebyshevOddPrimeSplitting

/- ==================== embedded: lean\pure\ChebyshevCompositeWpTheory.lean ==================== -/
/-
  ChebyshevCompositeWpTheory.lean
  ------------------------
  Entry 064: Composite-index extension of the prime-index Chebyshev quotient law,
  together with the Entry 061 prime-factor law, exact p-adic valuation, mod-8
  dichotomy, and cube-kernel locks reproduced in full.

  Entry 064 additions (at the end of the file):
  - `chebW_mul_odd`: W_{pm}(y) = W_p(T_m(y)) * W_m(y) for odd p, m.
  - `chebW_composite_outer_prime_factor_mod4p`,
    `chebW_composite_outer_exact_vp_one`,
    `chebW_composite_even_mod8`,
    `chebW_composite_cube_kernel_lower_bound`: the Entry 061 laws applied to the
    outer factor W_p(T_m(y)) for odd m, including the even-y, p = 3, 5 (mod 8) case.
  - `chebT_powerful_implies_chebW_powerful`,
    `chebT_powerful_chebW_cube_kernel_mod8p`,
    `chebT_powerful_chebW_cube_kernel_lower_bound`,
    `chebT_p_dvd_power_iff`: strong-power middle-term coupling, including
    `v_p(T_p(y)) = v_p(y) + 1` when `p | y`.

  For an odd prime p and integer y, write T_p(y) for the Chebyshev polynomial
  of the first kind and W_p(y) = T_p(y) / y.  This file defines T_p and W_p by
  integer recurrences (no division), and proves:

  1. p-adic structure.
     - `chebW_mod_p`: p ∤ y => W_p(y) ≡ 1 (mod p).
     - `chebW_mod_p_all`: W_p(y) ≡ y^(p-1) (mod p) for all y.
     - `chebW_p_dvd_iff`: p ∣ W_p(y) ↔ p ∣ y.
     - `chebW_exact_vp_one`: p ∣ y => p ∣ W_p(y) and p^2 ∤ W_p(y).
     - `chebW_gcd_y`: gcd(W_p(y), y) ∣ p.
     - `chebW_not_square_of_p_dvd`, `chebW_not_cube_of_p_dvd`,
       `chebW_not_powerful_of_p_dvd`: in the p ∣ y branch, W_p(y) is neither a
       square, a cube, nor a powerful number.

  2. Mod-8 dichotomy and the even-y non-square theorem.
     - `chebW_mod8_of_mod8_17`: p ≡ 1, 7 (mod 8) => W_p(y) ≡ 1 (mod 8)
       for all integers y.
     - `chebW_even_mod8_of_mod8_35`: p ≡ 3, 5 (mod 8) and y even =>
       W_p(y) ≡ 5 (mod 8).
     - `chebW_even_not_square_of_mod8_35`: p ≡ 3, 5 (mod 8) and y even =>
       W_p(y) ≠ u^2 for every integer u.

  3. Prime-factor law (`chebW_prime_factor_mod4p`).  If p and q are distinct
     primes and q ∣ W_p(y), then q ≡ ±1 (mod 4p).  At p = 7 this recovers
     Entry 044's q ≡ ±1 (mod 28).

  4. Cube-kernel consequences.  If W_p(y) = u^2 * v^3 with v > 0 and p ∤ y:
     - `chebW_cube_kernel_prime_law`: every prime divisor of v is ±1 (mod 4p);
     - `chebW_cube_kernel_mod8p_of_mod8_17`: for p ≡ 1, 7 (mod 8),
       v ≡ 1 (mod 8p), hence v = 1 or v >= 8p + 1 (at p = 7: v = 1 or v >= 113);
     - `chebW_even_cube_kernel_lower_bound_of_mod8_35`: for p ≡ 3, 5 (mod 8)
       and y even, v ≡ 5 (mod 8) and v >= 4p - 1.

  Proof architecture (all self-contained, zero imports):
  - The quadratic ring R = (Z/qZ)[W]/(W^2 - d), d = y^2 - 1, is represented by
    integer pairs; all ring arithmetic is proved directly.
  - A self-contained binomial theorem in R, specialized at a prime q, yields
    Frobenius `(a + b)^q ≡ a^q + b^q` and Fermat for integers.  These give
    `chebT q y ≡ y^q (mod q)` and `chebW q y ≡ y^(q-1) (mod q)`.
  - Order argument: if q ∣ W_p(y) with q ≠ p, put z = (y, 1), z^(-1) = (y, -1).
    Binomial expansion and T_p(y) ≡ 0 (mod q) give z^p ≡ (0, V), z^(2p) ≡ -1,
    z^(4p) ≡ 1; z^4 ≠ 1 and p odd force ord(z) = 4p.  Frobenius gives
    z^q ≡ z or z^(-1), hence 4p ∣ q - 1 or 4p ∣ q + 1.
  - The mod-8 and cube-kernel statements reduce to finite residue checks mod 8
    and to prime factorization of v with all prime factors ±1 (mod 4p).

  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no `Real`, no `sorry`,
  no `native_decide`, no imports).  All main theorems depend only on
  `[propext, Classical.choice, Quot.sound]`.
-/
namespace ChebyshevCompositeWpTheory


def RMul (d : Int) (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 + x.2 * y.2 * d, x.1 * y.2 + x.2 * y.1)

def RAdd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)

def RZero : Int × Int := (0, 0)
def ROne : Int × Int := (1, 0)

def RSmul (c : Int) (x : Int × Int) : Int × Int := (c * x.1, c * x.2)

theorem RMul_comm (d : Int) (x y : Int × Int) : RMul d x y = RMul d y x := by
  simp [RMul]; grind

theorem RMul_assoc (d : Int) (x y z : Int × Int) :
    RMul d (RMul d x y) z = RMul d x (RMul d y z) := by
  simp [RMul]; grind

theorem RMul_add_left (d : Int) (x y z : Int × Int) :
    RMul d x (RAdd y z) = RAdd (RMul d x y) (RMul d x z) := by
  simp [RMul, RAdd]; grind

theorem RMul_add_right (d : Int) (x y z : Int × Int) :
    RMul d (RAdd x y) z = RAdd (RMul d x z) (RMul d y z) := by
  simp [RMul, RAdd]; grind

theorem RMul_one_left (d : Int) (x : Int × Int) : RMul d ROne x = x := by
  ext <;> simp [RMul, ROne]

theorem RMul_one_right (d : Int) (x : Int × Int) : RMul d x ROne = x := by
  ext <;> simp [RMul, ROne]

theorem RMul_zero_left (d : Int) (x : Int × Int) : RMul d RZero x = RZero := by
  ext <;> simp [RMul, RZero]

theorem RMul_zero_right (d : Int) (x : Int × Int) : RMul d x RZero = RZero := by
  ext <;> simp [RMul, RZero]

theorem RAdd_comm (x y : Int × Int) : RAdd x y = RAdd y x := by
  ext <;> simp [RAdd] <;> grind

theorem RAdd_assoc (x y z : Int × Int) : RAdd (RAdd x y) z = RAdd x (RAdd y z) := by
  ext <;> simp [RAdd] <;> grind

theorem RAdd_zero (x : Int × Int) : RAdd x RZero = x := by
  ext <;> simp [RAdd, RZero]

theorem RAdd_comm_assoc (x y z : Int × Int) : RAdd x (RAdd y z) = RAdd y (RAdd x z) := by
  ext <;> simp [RAdd] <;> grind

theorem RSmul_add (c : Int) (x y : Int × Int) :
    RSmul c (RAdd x y) = RAdd (RSmul c x) (RSmul c y) := by
  ext <;> simp [RSmul, RAdd] <;> grind

theorem RSmul_smul (c e : Int) (x : Int × Int) : RSmul c (RSmul e x) = RSmul (c * e) x := by
  ext <;> simp [RSmul] <;> grind

theorem RSmul_zero (c : Int) : RSmul c RZero = RZero := by
  ext <;> simp [RSmul, RZero]

theorem RSmul_mul_left (d : Int) (c : Int) (x y : Int × Int) :
    RMul d (RSmul c x) y = RSmul c (RMul d x y) := by
  ext <;> simp [RMul, RSmul] <;> grind

theorem RSmul_mul_right (d : Int) (c : Int) (x y : Int × Int) :
    RMul d x (RSmul c y) = RSmul c (RMul d x y) := by
  ext <;> simp [RMul, RSmul] <;> grind

def RPow (d : Int) (x : Int × Int) : Nat → Int × Int
  | 0 => ROne
  | n + 1 => RMul d (RPow d x n) x

theorem RPow_zero (d : Int) (x : Int × Int) : RPow d x 0 = ROne := rfl

theorem RPow_succ (d : Int) (x : Int × Int) (n : Nat) :
    RPow d x (n + 1) = RMul d (RPow d x n) x := rfl

theorem RPow_add (d : Int) (x : Int × Int) (m n : Nat) :
    RPow d x (m + n) = RMul d (RPow d x m) (RPow d x n) := by
  induction n with
  | zero => simp [RPow, RMul_one_right]
  | succ n ih =>
      rw [show m + (n + 1) = (m + n) + 1 by omega, RPow_succ, ih, RPow_succ,
        RMul_assoc]

def sumR (f : Nat → Int × Int) : Nat → Int × Int
  | 0 => RZero
  | n + 1 => RAdd (sumR f n) (f n)

theorem sumR_succ (f : Nat → Int × Int) (n : Nat) :
    sumR f (n + 1) = RAdd (sumR f n) (f n) := rfl

theorem sumR_congr (f g : Nat → Int × Int) (n : Nat)
    (h : ∀ k, k < n → f k = g k) : sumR f n = sumR g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumR_succ, sumR_succ, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem sumR_add (f g : Nat → Int × Int) (n : Nat) :
    sumR (fun k => RAdd (f k) (g k)) n = RAdd (sumR f n) (sumR g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumR_succ, sumR_succ, ih, sumR_succ]
      -- (F + G) + (f n + g n) = (F + f n) + (G + g n)
      simp only [RAdd]
      grind

theorem sumR_mul_right (d : Int) (f : Nat → Int × Int) (x : Int × Int) (n : Nat) :
    RMul d (sumR f n) x = sumR (fun k => RMul d (f k) x) n := by
  induction n with
  | zero => exact RMul_zero_left d x
  | succ n ih =>
      rw [sumR_succ, RMul_add_right, ih, sumR_succ]

theorem sumR_shift_zero (f : Nat → Int × Int) (n : Nat) (h0 : f 0 = RZero) :
    sumR f (n + 1) = sumR (fun k => f (k + 1)) n := by
  induction n with
  | zero => simp [sumR, h0, RAdd, RZero]
  | succ n ih =>
      rw [show n + 1 + 1 = (n + 1) + 1 by omega, sumR_succ, ih, sumR_succ]

theorem sumR_RSmul (c : Int) (f : Nat → Int × Int) (n : Nat) :
    RSmul c (sumR f n) = sumR (fun k => RSmul c (f k)) n := by
  induction n with
  | zero => ext <;> simp [RSmul, RZero, sumR]
  | succ n ih =>
      rw [sumR_succ, RSmul_add, ih, sumR_succ]

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_gt : ∀ a b : Nat, a < b → choose a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    simp only [choose, choose_gt a b (by omega), choose_gt a (b + 1) (by omega)]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by simp only [choose, choose_self n, choose_gt n (n + 1) (by omega)]

theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by simp only [choose, choose_one n]; omega

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem mul_choose_succ : ∀ n j : Nat, (j + 1) * choose (n + 1) (j + 1) = (n + 1) * choose n j
  | 0, 0 => rfl
  | 0, j + 1 => by simp [choose]
  | n + 1, 0 => by simp [choose, choose_one]; omega
  | n + 1, j + 1 => by
    have ih1 := mul_choose_succ n j
    have ih2 := mul_choose_succ n (j + 1)
    have hdef : choose (n + 2) (j + 2) = choose (n + 1) (j + 1) + choose (n + 1) (j + 2) := rfl
    rw [hdef, Nat.mul_add]
    have h1 : (j + 2) * choose (n + 1) (j + 1) =
              choose (n + 1) (j + 1) + (j + 1) * choose (n + 1) (j + 1) := by grind
    have h2 : (j + 2) * choose (n + 1) (j + 2) = (n + 1) * choose n (j + 1) := ih2
    have h3 : (n + 2) * choose (n + 1) (j + 1) =
              choose (n + 1) (j + 1) + (n + 1) * choose (n + 1) (j + 1) := by grind
    have h4 : choose (n + 1) (j + 1) = choose n j + choose n (j + 1) := rfl
    rw [h1, ih1, h2, h3, h4, Nat.mul_add]; grind

def RScalar (c : Int) : Int × Int := (c, 0)

theorem RMul_RScalar_left (d : Int) (c : Int) (x : Int × Int) :
    RMul d (RScalar c) x = RSmul c x := by
  ext <;> simp [RMul, RScalar, RSmul] <;> grind

theorem RMul_RScalar_right (d : Int) (c : Int) (x : Int × Int) :
    RMul d x (RScalar c) = RSmul c x := by
  ext <;> simp [RMul, RScalar, RSmul] <;> grind

theorem RSmul_RSmul_comm (c e : Int) (x : Int × Int) :
    RSmul c (RSmul e x) = RSmul e (RSmul c x) := by
  ext <;> simp [RSmul] <;> grind

theorem RAdd_RSmul_same (c e : Int) (x : Int × Int) :
    RAdd (RSmul c x) (RSmul e x) = RSmul (c + e) x := by
  ext <;> simp [RAdd, RSmul] <;> grind

theorem RSmul_one (x : Int × Int) : RSmul 1 x = x := by
  ext <;> simp [RSmul]

def term (d : Int) (a : Int) (w : Int × Int) (n k : Nat) : Int × Int :=
  RSmul ((choose n k : Nat) : Int) (RSmul (a ^ (n - k)) (RPow d w k))

def termA (d : Int) (a : Int) (w : Int × Int) (n k : Nat) : Int × Int :=
  RSmul ((choose n k : Nat) : Int) (RSmul (a ^ (n + 1 - k)) (RPow d w k))

def termW (d : Int) (a : Int) (w : Int × Int) (n k : Nat) : Int × Int :=
  RSmul ((choose n k : Nat) : Int) (RSmul (a ^ (n - k)) (RPow d w (k + 1)))

theorem term_mul_scalar (d : Int) (a : Int) (w : Int × Int) (n k : Nat) (hk : k ≤ n) :
    RMul d (term d a w n k) (RScalar a) = termA d a w n k := by
  unfold term termA
  rw [RSmul_mul_left, RSmul_mul_left, RMul_RScalar_right]
  have hpow : a ^ (n - k) * a = a ^ (n + 1 - k) := by
    rw [show a ^ (n + 1 - k) = a ^ ((n - k) + 1) by congr 1; omega, Int.pow_succ]
  have hinner : RSmul (a ^ (n - k)) (RSmul a (RPow d w k)) =
      RSmul (a ^ (n - k) * a) (RPow d w k) := RSmul_smul _ _ _
  rw [hinner, hpow]

theorem term_mul_w (d : Int) (a : Int) (w : Int × Int) (n k : Nat) :
    RMul d (term d a w n k) w = termW d a w n k := by
  unfold term termW
  rw [RSmul_mul_left, RSmul_mul_left, RPow_succ]

theorem termA_add_termW (d : Int) (a : Int) (w : Int × Int) (n j : Nat) (hj : j + 1 ≤ n + 1) :
    RAdd (termA d a w n (j + 1)) (termW d a w n j) = term d a w (n + 1) (j + 1) := by
  have hcoeff : choose (n + 1) (j + 1) = choose n j + choose n (j + 1) := rfl
  have hcast : ((choose (n + 1) (j + 1) : Nat) : Int) =
      ((choose n j : Nat) : Int) + ((choose n (j + 1) : Nat) : Int) := by
    rw [hcoeff, Int.natCast_add]
  have hexp : n + 1 - (j + 1) = n - j := by omega
  have hA : termA d a w n (j + 1) =
      RSmul ((choose n (j + 1) : Nat) : Int) (RSmul (a ^ (n - j)) (RPow d w (j + 1))) := by
    unfold termA; rw [hexp]
  have hW : termW d a w n j =
      RSmul ((choose n j : Nat) : Int) (RSmul (a ^ (n - j)) (RPow d w (j + 1))) := rfl
  rw [hA, hW, RAdd_RSmul_same]
  unfold term
  rw [hcast, hexp, Int.add_comm]

theorem termA_zero (d : Int) (a : Int) (w : Int × Int) (n : Nat) :
    termA d a w n 0 = term d a w (n + 1) 0 := by
  unfold termA term
  simp [choose_zero, RSmul_one, RPow, ROne]

theorem termW_self (d : Int) (a : Int) (w : Int × Int) (n : Nat) :
    termW d a w n n = term d a w (n + 1) (n + 1) := by
  unfold termW term
  simp [choose_self, RSmul_one]

theorem hshift_le (d : Int) (a : Int) (w : Int × Int) (n : Nat) :
    ∀ m : Nat, m ≤ n + 1 →
      RAdd (sumR (termA d a w n) (m + 1)) (sumR (termW d a w n) m) =
        sumR (term d a w (n + 1)) (m + 1) := by
  intro m hm
  induction m with
  | zero => simp [sumR, termA_zero, RAdd_zero]
  | succ m ih =>
      have hm' : m ≤ n + 1 := by omega
      have ih' := ih hm'
      have hstep : m + 1 ≤ n + 1 := by omega
      rw [sumR_succ (termA d a w n) (m + 1), sumR_succ (termW d a w n) m,
        sumR_succ (term d a w (n + 1)) (m + 1)]
      -- LHS = ((sumA m+1 + A) + (sumW m + W))
      -- rearrange
      have hassoc : RAdd (RAdd (sumR (termA d a w n) (m + 1)) (termA d a w n (m + 1)))
          (RAdd (sumR (termW d a w n) m) (termW d a w n m)) =
          RAdd (RAdd (sumR (termA d a w n) (m + 1)) (sumR (termW d a w n) m))
            (RAdd (termA d a w n (m + 1)) (termW d a w n m)) := by
        ext <;> simp [RAdd] <;> grind
      rw [hassoc, ih', termA_add_termW d a w n m hstep]

theorem scalar_add_pow_binomial (d : Int) (a : Int) (w : Int × Int) :
    ∀ n : Nat, RPow d (RAdd (RScalar a) w) n =
      sumR (term d a w n) (n + 1) := by
  intro n
  induction n with
  | zero =>
      simp [RPow, ROne, sumR, term, choose, RSmul, RAdd, RZero]
  | succ n ih =>
      rw [RPow_succ, ih]
      rw [RMul_add_left d (sumR (term d a w n) (n + 1)) (RScalar a) w]
      rw [sumR_mul_right d (term d a w n) (RScalar a) (n + 1)]
      rw [sumR_mul_right d (term d a w n) w (n + 1)]
      have hA : sumR (fun k => RMul d (term d a w n k) (RScalar a)) (n + 1) =
          sumR (termA d a w n) (n + 1) := by
        apply sumR_congr
        intro k hk
        exact term_mul_scalar d a w n k (by omega)
      have hW : sumR (fun k => RMul d (term d a w n k) w) (n + 1) =
          sumR (termW d a w n) (n + 1) := by
        apply sumR_congr
        intro k hk
        exact term_mul_w d a w n k
      rw [hA, hW]
      -- split sum W
      rw [sumR_succ (termW d a w n) n]
      have hsh := hshift_le d a w n n (by omega)
      rw [← RAdd_assoc, hsh, termW_self, sumR_succ (term d a w (n + 1)) (n + 1)]

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem dvd_mul_of_coprime_nat {a b c : Nat} (hcop : Nat.gcd a b = 1) (h : a ∣ b * c) : a ∣ c := by
  have h1 : a ∣ a * c := Nat.dvd_mul_right a c
  have h2 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd h1 h
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h2
  exact h2

theorem prime_dvd_mul_nat {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | heq
      · exact h1
      · exfalso; exact ha (by rw [← heq]; exact Nat.gcd_dvd_right p a)
    exact dvd_mul_of_coprime_nat hcop h

theorem prime_dvd_mul_int {p : Nat} (hp : IsPrime p) {x y : Int}
    (h : (p : Int) ∣ x * y) : (p : Int) ∣ x ∨ (p : Int) ∣ y := by
  have hnat : p ∣ (x * y).natAbs := Int.ofNat_dvd_left.mp h
  rw [Int.natAbs_mul] at hnat
  rcases prime_dvd_mul_nat hp hnat with hx | hy
  · exact Or.inl (Int.ofNat_dvd_left.mpr hx)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hy)

theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ choose p k := by
  have hp2 : 2 ≤ p := hp.1
  have hmul : k * choose p k = p * choose (p - 1) (k - 1) := by
    have h := mul_choose_succ (p - 1) (k - 1)
    have hk : k - 1 + 1 = k := by omega
    have hp' : p - 1 + 1 = p := by omega
    simpa [hk, hp'] using h
  have hdvd : p ∣ k * choose p k := ⟨choose (p - 1) (k - 1), by rw [hmul]⟩
  rcases prime_dvd_mul_nat hp hdvd with hk' | hc
  · have hle : p ≤ k := Nat.le_of_dvd hk0 hk'
    omega
  · exact hc

def ZEq (p : Nat) (x y : Int × Int) : Prop :=
  x.1 % (p : Int) = y.1 % (p : Int) ∧ x.2 % (p : Int) = y.2 % (p : Int)

theorem ZEq_refl (p : Nat) (x : Int × Int) : ZEq p x x := ⟨rfl, rfl⟩

theorem ZEq_symm {p : Nat} {x y : Int × Int} (h : ZEq p x y) : ZEq p y x := ⟨h.1.symm, h.2.symm⟩

theorem ZEq_trans {p : Nat} {x y z : Int × Int} (h1 : ZEq p x y) (h2 : ZEq p y z) : ZEq p x z :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

instance zEqDecidable (p : Nat) (x y : Int × Int) : Decidable (ZEq p x y) :=
  inferInstanceAs (Decidable (x.1 % (p : Int) = y.1 % (p : Int) ∧ x.2 % (p : Int) = y.2 % (p : Int)))

theorem int_add_mod_congr {p : Nat} {a b c d : Int}
    (h1 : a % (p : Int) = c % (p : Int)) (h2 : b % (p : Int) = d % (p : Int)) :
    (a + b) % (p : Int) = (c + d) % (p : Int) := by
  rw [Int.add_emod a b (p : Int), Int.add_emod c d (p : Int), h1, h2]

theorem int_mul_mod_congr {p : Nat} {a b c d : Int}
    (h1 : a % (p : Int) = c % (p : Int)) (h2 : b % (p : Int) = d % (p : Int)) :
    (a * b) % (p : Int) = (c * d) % (p : Int) := by
  rw [Int.mul_emod a b (p : Int), Int.mul_emod c d (p : Int), h1, h2]

theorem RAdd_eq {p : Nat} {x x' y y' : Int × Int} (hx : ZEq p x x') (hy : ZEq p y y') :
    ZEq p (RAdd x y) (RAdd x' y') := by
  constructor
  · exact int_add_mod_congr hx.1 hy.1
  · exact int_add_mod_congr hx.2 hy.2

theorem RMul_eq {p : Nat} {d : Int} {x x' y y' : Int × Int}
    (hx : ZEq p x x') (hy : ZEq p y y') :
    ZEq p (RMul d x y) (RMul d x' y') := by
  constructor
  · exact int_add_mod_congr (int_mul_mod_congr hx.1 hy.1)
      (int_mul_mod_congr (int_mul_mod_congr hx.2 hy.2) rfl)
  · exact int_add_mod_congr (int_mul_mod_congr hx.1 hy.2)
      (int_mul_mod_congr hx.2 hy.1)

theorem RSmul_eq {p : Nat} (c : Int) {x x' : Int × Int} (hx : ZEq p x x') :
    ZEq p (RSmul c x) (RSmul c x') := by
  constructor
  · exact int_mul_mod_congr rfl hx.1
  · exact int_mul_mod_congr rfl hx.2

theorem RAdd_zero_left (x : Int × Int) : RAdd RZero x = x := by
  rw [RAdd_comm, RAdd_zero]

theorem sumR_shift_right (f : Nat → Int × Int) (n : Nat) :
    sumR f (n + 1) = RAdd (f 0) (sumR (fun k => f (k + 1)) n) := by
  induction n with
  | zero => simp [sumR, RAdd_zero, RAdd_zero_left]
  | succ n ih =>
      rw [sumR_succ, ih, RAdd_assoc, sumR_succ]

theorem sumR_ZEq_congr {p : Nat} (f g : Nat → Int × Int) (n : Nat)
    (h : ∀ k, k < n → ZEq p (f k) (g k)) : ZEq p (sumR f n) (sumR g n) := by
  induction n with
  | zero => exact ZEq_refl p RZero
  | succ n ih =>
      rw [sumR_succ, sumR_succ]
      exact RAdd_eq (ih (fun k hk => h k (by omega))) (h n (by omega))

theorem sumR_prefix_zero (f : Nat → Int × Int) (n : Nat)
    (h : ∀ k, k < n → f k = RZero) : sumR f n = RZero := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumR_succ, ih (fun k hk => h k (by omega)), h n (by omega), RAdd_zero]

theorem sumR_last (f : Nat → Int × Int) (n : Nat)
    (h : ∀ k, k < n → f k = RZero) : sumR f (n + 1) = f n := by
  rw [sumR_succ, sumR_prefix_zero f n h, RAdd_zero_left]

theorem sumR_middle_zero (g : Nat → Int × Int) (p : Nat) (hp : 1 ≤ p)
    (hzero : ∀ k, 0 < k → k < p → g k = RZero) :
    sumR g (p + 1) = RAdd (g 0) (g p) := by
  rw [sumR_shift_right]
  have hshift : sumR (fun k => g (k + 1)) p = g p := by
    cases p with
    | zero => omega
    | succ n =>
        have := sumR_last (fun k => g (k + 1)) n (fun k hk => by
          apply hzero (k + 1)
          · omega
          · omega)
        simpa using this
  rw [hshift]

theorem RSmul_dvd_zero {p : Nat} {c : Nat} (hc : p ∣ c) (x : Int × Int) :
    ZEq p (RSmul (c : Int) x) RZero := by
  constructor
  · have hd : (p : Int) ∣ (c : Int) := Int.ofNat_dvd.mpr hc
    have hd1 : (p : Int) ∣ (c : Int) * x.1 := Int.dvd_mul_of_dvd_left (c := x.1) hd
    have h0 : (c : Int) * x.1 % (p : Int) = 0 := Int.emod_eq_zero_of_dvd hd1
    show (c : Int) * x.1 % (p : Int) = RZero.1 % (p : Int)
    rw [h0]; simp [RZero]
  · have hd : (p : Int) ∣ (c : Int) := Int.ofNat_dvd.mpr hc
    have hd1 : (p : Int) ∣ (c : Int) * x.2 := Int.dvd_mul_of_dvd_left (c := x.2) hd
    have h0 : (c : Int) * x.2 % (p : Int) = 0 := Int.emod_eq_zero_of_dvd hd1
    show (c : Int) * x.2 % (p : Int) = RZero.2 % (p : Int)
    rw [h0]; simp [RZero]

theorem term_mid_zero {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p)
    (d : Int) (a : Int) (w : Int × Int) :
    ZEq p (term d a w p k) RZero := by
  unfold term
  exact RSmul_dvd_zero (prime_dvd_choose hp hk0 hkp) _

theorem sumR_binomial_prime_mod (d : Int) (a : Int) (w : Int × Int) {p : Nat}
    (hp : IsPrime p) :
    ZEq p (sumR (term d a w p) (p + 1))
      (RAdd (term d a w p 0) (term d a w p p)) := by
  let g : Nat → Int × Int := fun k =>
    if k = 0 then term d a w p 0
    else if k = p then term d a w p p
    else RZero
  have hcongr : ZEq p (sumR (term d a w p) (p + 1)) (sumR g (p + 1)) := by
    apply sumR_ZEq_congr
    intro k hk
    by_cases hk0 : k = 0
    · rw [hk0]
      have hg0 : g 0 = term d a w p 0 := by simp [g]
      rw [hg0]
      exact ZEq_refl p _
    · by_cases hkp : k = p
      · rw [hkp]
        have hgp : g p = term d a w p p := by
          simp [g, Nat.ne_of_gt (show 0 < p by have := hp.1; omega)]
        rw [hgp]
        exact ZEq_refl p _
      · have hpos : 0 < k := by omega
        have hlt : k < p := by omega
        have hz := term_mid_zero hp hpos hlt d a w
        have hgk : g k = RZero := by simp [g, hk0, hkp]
        rw [hgk]
        exact hz
  have hg : sumR g (p + 1) = RAdd (g 0) (g p) := by
    apply sumR_middle_zero g p (by have := hp.1; omega)
    intro k hk0 hkp
    simp [g, Nat.ne_of_gt hk0, Nat.ne_of_lt hkp]
  have hg0 : g 0 = term d a w p 0 := by simp [g]
  have hgp : g p = term d a w p p := by
    simp [g, Nat.ne_of_gt (show 0 < p by have := hp.1; omega)]
  have hgeq : sumR g (p + 1) = RAdd (term d a w p 0) (term d a w p p) := by
    rw [hg, hg0, hgp]
  rw [hgeq] at hcongr
  exact hcongr

theorem RPow_scalar (d a : Int) (n : Nat) : RPow d (RScalar a) n = RScalar (a ^ n) := by
  induction n with
  | zero => simp [RPow, ROne, RScalar]
  | succ n ih =>
      rw [RPow_succ, ih]
      ext <;> simp [RMul, RScalar, Int.pow_succ] <;> grind

theorem RAdd_scalar (a b : Int) : RAdd (RScalar a) (RScalar b) = RScalar (a + b) := by
  ext <;> simp [RAdd, RScalar]

theorem rpow_W_two (d : Int) : RPow d (0, 1) 2 = (d, 0) := by
  simp [RPow, RMul, ROne]

theorem rpow_W_even (d : Int) (k : Nat) : RPow d (0, 1) (2 * k) = (d ^ k, 0) := by
  induction k with
  | zero => simp [RPow, ROne]
  | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, RPow_add, rpow_W_two, ih]
      ext <;> simp [RMul, Int.pow_succ]

theorem rpow_W_odd (d : Int) (k : Nat) : RPow d (0, 1) (2 * k + 1) = (0, d ^ k) := by
  rw [RPow_succ, rpow_W_even]
  ext <;> simp [RMul]

theorem term_zero (d : Int) (a : Int) (w : Int × Int) (n : Nat) :
    term d a w n 0 = RScalar (a ^ n) := by
  unfold term RScalar
  simp [choose_zero, RPow, ROne, RSmul]

theorem term_last (d : Int) (a : Int) (w : Int × Int) (n : Nat) :
    term d a w n n = RPow d w n := by
  unfold term
  simp [choose_self, RSmul]

theorem nat_pow_prime_mod {p : Nat} (hp : IsPrime p) : ∀ r : Nat, r ^ p % p = r % p := by
  intro r
  induction r with
  | zero =>
      have hp_pos : 0 < p := by have := hp.1; omega
      rw [Nat.zero_pow hp_pos]
  | succ r ih =>
      have hbin := scalar_add_pow_binomial 0 r (RScalar 1) p
      have hcol := sumR_binomial_prime_mod 0 r (RScalar 1) hp
      rw [← hbin] at hcol
      have hL : RPow 0 (RAdd (RScalar r) (RScalar 1)) p = RScalar ((r + 1) ^ p) := by
        rw [RAdd_scalar, RPow_scalar]
      have hR : RAdd (term 0 r (RScalar 1) p 0) (term 0 r (RScalar 1) p p) =
          RScalar (r ^ p + 1) := by
        rw [term_zero, term_last, RPow_scalar]
        have h1 : (1 : Int) ^ p = 1 := Int.one_pow
        rw [RAdd_scalar]
        congr 1
        rw [h1]
      rw [hL, hR] at hcol
      have hmod : (r + 1) ^ p % p = (r ^ p + 1) % p := by
        apply Int.natCast_inj.mp
        rw [Int.natCast_emod, Int.natCast_emod]
        have h' : ((↑r + 1 : Int)) ^ p % (p : Int) = ((↑r) ^ p + 1) % (p : Int) := by
          have h := hcol.1
          simpa [RScalar] using h
        simpa [Int.natCast_pow, Int.natCast_add, Int.natCast_one] using h'
      rw [hmod, Nat.add_mod, ih, ← Nat.add_mod]

theorem int_pow_mod_congr {p : Nat} {a b : Int} (h : a % (p : Int) = b % (p : Int)) :
    ∀ n : Nat, a ^ n % (p : Int) = b ^ n % (p : Int) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Int.pow_succ, Int.pow_succ]
      exact int_mul_mod_congr ih h

theorem int_pow_prime_mod {p : Nat} (hp : IsPrime p) (a : Int) :
    a ^ p % (p : Int) = a % (p : Int) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  let n : Nat := (a % (p : Int)).toNat
  have hn0 : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  have hn_cast : (n : Int) = a % (p : Int) := Int.toNat_of_nonneg hn0
  have hmod : a % (p : Int) = (n : Int) % (p : Int) := by
    rw [hn_cast, Int.emod_emod]
  have h1 : a ^ p % (p : Int) = (n : Int) ^ p % (p : Int) := int_pow_mod_congr hmod p
  rw [h1]
  rw [← Int.natCast_pow n p]
  rw [← Int.natCast_emod (n ^ p) p]
  rw [nat_pow_prime_mod hp n]
  rw [Int.natCast_emod n p, hn_cast, Int.emod_emod]

theorem neg_one_emod (p : Nat) (hp : 2 ≤ p) : (-1 : Int) % (p : Int) = (p : Int) - 1 := by
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp
  have h : (-1 : Int) = ((p : Int) - 1) + (p : Int) * (-1) := by grind
  rw [h, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem emod_eq_one_of_dvd_sub_one {p : Nat} (hp : 2 ≤ p) {r : Int}
    (h : (p : Int) ∣ r - 1) : r % (p : Int) = 1 := by
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp
  have h0 : (r - 1) % (p : Int) = 0 := Int.emod_eq_zero_of_dvd h
  have hr : r = (r - 1) + 1 := by grind
  rw [hr, Int.add_emod, h0]
  have h1 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1]
  have h1' : (0 : Int) ≤ 0 + 1 := by omega
  have h2' : 0 + 1 < (p : Int) := by omega
  simpa using Int.emod_eq_of_lt h1' h2'

theorem emod_eq_neg_one_of_dvd_add_one {p : Nat} (hp : 2 ≤ p) {r : Int}
    (h : (p : Int) ∣ r + 1) : r % (p : Int) = (p : Int) - 1 := by
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp
  have h0 : (r + 1) % (p : Int) = 0 := Int.emod_eq_zero_of_dvd h
  have hr : r = (r + 1) + (-1) := by grind
  rw [hr, Int.add_emod, h0, neg_one_emod p hp]
  have h1 : (0 : Int) ≤ 0 + ((p : Int) - 1) := by omega
  have h2 : 0 + ((p : Int) - 1) < (p : Int) := by omega
  simpa using Int.emod_eq_of_lt h1 h2

theorem sq_eq_one_emod {p : Nat} (hp : IsPrime p) (r : Int)
    (h : (r ^ 2) % (p : Int) = 1 % (p : Int)) :
    r % (p : Int) = 1 % (p : Int) ∨ r % (p : Int) = (p : Int) - 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp2
  have h1p : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  have hsub : (r ^ 2 - 1) % (p : Int) = 0 := by
    have h1 : (r ^ 2 - 1) = r ^ 2 + (-1) := by grind
    rw [h1, Int.add_emod, h, h1p, neg_one_emod p hp2]
    have h2 : (1 : Int) + ((p : Int) - 1) = (p : Int) := by omega
    rw [h2, Int.emod_self]
  have hfac : r ^ 2 - 1 = (r - 1) * (r + 1) := by grind
  rw [hfac] at hsub
  rcases prime_dvd_mul_int hp (Int.dvd_of_emod_eq_zero hsub) with hd | hd
  · left
    rw [h1p]
    exact emod_eq_one_of_dvd_sub_one hp2 hd
  · right
    exact emod_eq_neg_one_of_dvd_add_one hp2 hd

theorem isPrime7 : IsPrime 7 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 7 := Nat.le_of_dvd (by decide) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hd (by decide)
  · exact Or.inl rfl
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact Or.inr rfl

theorem eq_of_dvd_prime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q) : p = q := by
  rcases hq.2 p h with h1 | h2
  · have := hp.1; omega
  · exact h2

theorem neg_one_not_ZEq_one {p : Nat} (hp2 : 2 < p) : ¬ ZEq p (-1, 0) ROne := by
  intro h
  have h1 : (-1 : Int) % (p : Int) = (1 : Int) % (p : Int) := by simpa [ROne] using h.1
  have hp2le : 2 ≤ p := by omega
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp2le
  have h1p : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1p, neg_one_emod p hp2le] at h1
  have hp_eq2 : (p : Int) = 2 := by omega
  have hp_eq2n : p = 2 := by exact_mod_cast hp_eq2
  omega

theorem RPow_inv_mul {d : Int} {z zi : Int × Int} (hinv : RMul d z zi = ROne) :
    ∀ n : Nat, RMul d (RPow d z n) (RPow d zi n) = ROne := by
  intro n
  induction n with
  | zero => simp [RPow, RMul, ROne]
  | succ n ih =>
      rw [RPow_succ, RPow_succ]
      have hring : RMul d (RMul d (RPow d z n) z) (RMul d (RPow d zi n) zi) =
          RMul d (RMul d (RPow d z n) (RPow d zi n)) (RMul d z zi) := by
        ext <;> simp [RMul] <;> grind
      rw [hring, ih, hinv, RMul_one_left]

theorem zinv_pow_eq {p : Nat} {d : Int} {z zi : Int × Int}
    (hinv : RMul d z zi = ROne) {m : Nat} (hm : ZEq p (RPow d z m) ROne) :
    ZEq p (RPow d zi m) ROne := by
  have hprod := RPow_inv_mul hinv m
  have h := RMul_eq (p := p) (d := d) hm (ZEq_refl p (RPow d zi m))
  rw [hprod, RMul_one_left d (RPow d zi m)] at h
  exact ZEq_symm h

theorem RPow_mul_zinv {d : Int} {z zi : Int × Int}
    (hinv : RMul d z zi = ROne) {N m : Nat} (hm : m ≤ N) :
    RMul d (RPow d z N) (RPow d zi m) = RPow d z (N - m) := by
  have hN : RPow d z N = RMul d (RPow d z (N - m)) (RPow d z m) := by
    have h := RPow_add d z (N - m) m
    rwa [show N - m + m = N by omega] at h
  rw [hN, RMul_assoc, RPow_inv_mul hinv m, RMul_one_right]

theorem minimal_order_dvd {p : Nat} {d : Int} {z zi : Int × Int}
    (hinv : RMul d z zi = ROne) {m : Nat}
    (hmpos : 0 < m) (hm : ZEq p (RPow d z m) ROne)
    (hmin : ∀ k, k < m → ¬ (0 < k ∧ ZEq p (RPow d z k) ROne)) :
    ∀ N, ZEq p (RPow d z N) ROne → m ∣ N := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro hN
    by_cases hlt : N < m
    · by_cases hN0 : N = 0
      · subst hN0
        exact Nat.dvd_zero m
      · exfalso
        exact hmin N hlt ⟨Nat.pos_of_ne_zero hN0, hN⟩
    · have hNm : m ≤ N := Nat.le_of_not_lt hlt
      by_cases heq : N = m
      · rw [heq]
        exact Nat.dvd_refl m
      · have hgt : m < N := by omega
        have hzi_m : ZEq p (RPow d zi m) ROne := zinv_pow_eq hinv hm
        have hNmul := RPow_mul_zinv hinv hNm
        have hcongr : ZEq p (RMul d (RPow d z N) (RPow d zi m)) (RMul d ROne ROne) :=
          RMul_eq (p := p) (d := d) hN hzi_m
        have hone : RMul d ROne ROne = ROne := by ext <;> simp [RMul, ROne]
        rw [hone, hNmul] at hcongr
        have hsub := ih (N - m) (by omega) hcongr
        have hNm' : N = (N - m) + m := by omega
        rw [hNm']
        exact Nat.dvd_add hsub (Nat.dvd_refl m)

theorem int_pow_sub_one_mod_eq_one {p : Nat} (hp : IsPrime p) {d : Int}
    (hnd : d % (p : Int) ≠ 0) : (d ^ (p - 1)) % (p : Int) = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp2
  have hp_pos : 0 < p := by omega
  have hp_eq : p = (p - 1) + 1 := by omega
  have hmul : d ^ p = d * d ^ (p - 1) := by
    rw [hp_eq, Int.pow_succ]; grind
  have hF := int_pow_prime_mod hp d
  rw [hmul] at hF
  have hzero : (d * d ^ (p - 1) - d) % (p : Int) = 0 := by
    rw [Int.sub_emod, hF, Int.sub_self]; simp
  have heq : d * d ^ (p - 1) - d = d * (d ^ (p - 1) - 1) := by grind
  rw [heq] at hzero
  have hdvd : (p : Int) ∣ d * (d ^ (p - 1) - 1) := Int.dvd_of_emod_eq_zero hzero
  rcases prime_dvd_mul_int hp hdvd with hd | hdm
  · exact absurd (Int.emod_eq_zero_of_dvd hd) hnd
  · exact emod_eq_one_of_dvd_sub_one hp2 hdm

def orderVal (p : Nat) (d : Int) (z : Int × Int) : Nat → Nat → Nat
  | 0, best => best
  | n + 1, best =>
      if (0 < n + 1 ∧ ZEq p (RPow d z (n + 1)) ROne) then
        orderVal p d z n (n + 1)
      else
        orderVal p d z n best

theorem orderVal_spec (p : Nat) (d : Int) (z : Int × Int) :
    ∀ (n best : Nat), n + 1 ≤ best → 0 < best →
      ZEq p (RPow d z best) ROne →
      (let r := orderVal p d z n best
       0 < r ∧ ZEq p (RPow d z r) ROne ∧ r ≤ best ∧
         (∀ k, 0 < k → k ≤ n → ZEq p (RPow d z k) ROne → r ≤ k)) := by
  intro n
  induction n with
  | zero =>
      intro best hle hpos hP
      simp only [orderVal]
      exact ⟨hpos, hP, Nat.le_refl best, fun k hk0 hk _ => by omega⟩
  | succ n ih =>
      intro best hle hpos hP
      simp only [orderVal]
      by_cases h : 0 < n + 1 ∧ ZEq p (RPow d z (n + 1)) ROne
      · rw [ite_eq_left h]
        have hle' : n + 1 ≤ n + 1 := Nat.le_refl _
        have ih' := ih (n + 1) hle' h.1 h.2
        rcases ih' with ⟨hr0, hrP, hrle, hrmin⟩
        refine ⟨hr0, hrP, by omega, ?_⟩
        intro k hk0 hkP hkZ
        by_cases hk : k ≤ n
        · exact hrmin k hk0 hk hkZ
        · have hk_eq : k = n + 1 := by omega
          subst hk_eq
          exact hrle
      · rw [ite_eq_right h]
        have hle' : n + 1 ≤ best := by omega
        have ih' := ih best hle' hpos hP
        rcases ih' with ⟨hr0, hrP, hrle, hrmin⟩
        refine ⟨hr0, hrP, hrle, ?_⟩
        intro k hk0 hkP hkZ
        by_cases hk : k ≤ n
        · exact hrmin k hk0 hk hkZ
        · have hk_eq : k = n + 1 := by omega
          subst hk_eq
          exact absurd ⟨hk0, hkZ⟩ h


theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) :
    ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        by_cases hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
        · exact hex
        · exfalso
          apply hp
          refine ⟨hn, fun d hd => ?_⟩
          by_cases h1 : d = 1
          · left; exact h1
          · right
            by_cases hdn : d = n
            · exact hdn
            · exfalso; exact hex ⟨d, hd, h1, hdn⟩
      rcases hex with ⟨d, hd, hd1, hdn⟩
      have hdpos : 0 < d := by
        by_cases h0 : d = 0
        · subst h0
          rcases hd with ⟨k, hk⟩
          simp at hk
          omega
        · omega
      have hd2 : 2 ≤ d := by omega
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hd
      have hdlt : d < n := by omega
      rcases ih d hdlt hd2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hd⟩

/-- Chebyshev polynomial of the first kind `T_n` (integer recurrence, `T_0 = 1`, `T_1 = y`). -/
def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, y => y
  | n + 2, y => 2 * y * chebT (n + 1) y - chebT n y

/-- Chebyshev polynomial of the second kind `V_n` with `V_0 = 0`, `V_1 = 1`. -/
def chebV : Nat → Int → Int
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, y => 2 * y * chebV (n + 1) y - chebV n y

/-- The odd Chebyshev quotient `W_k`, with `T_{2k+1}(y) = y * W_k(y)`. -/
def chebWk : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 4 * x ^ 2 - 3
  | k + 2, x => (4 * x ^ 2 - 2) * chebWk (k + 1) x - chebWk k x

/-- `W_p(y)` for an odd `p = 2k+1`; for arbitrary `p` this is `chebWk ((p-1)/2) y`. -/
def chebW (p : Nat) (y : Int) : Int := chebWk ((p - 1) / 2) y

theorem rpow_two_step (y : Int) (n : Nat) :
    RPow (y ^ 2 - 1) (y, 1) (n + 2) =
      RAdd (RSmul (2 * y) (RPow (y ^ 2 - 1) (y, 1) (n + 1)))
        (RSmul (-1) (RPow (y ^ 2 - 1) (y, 1) n)) := by
  rw [RPow_add]
  have h2 : RPow (y ^ 2 - 1) (y, 1) 2 = (2 * y ^ 2 - 1, 2 * y) := by
    ext <;> simp [RPow, RMul, ROne] <;> grind
  rw [h2, RPow_succ]
  cases h : RPow (y ^ 2 - 1) (y, 1) n with
  | mk a b =>
      ext <;> simp [RMul, RAdd, RSmul] <;> grind

theorem rpow_eq_cheb (y : Int) : ∀ n : Nat,
    RPow (y ^ 2 - 1) (y, 1) n = (chebT n y, chebV n y)
  | 0 => by simp [RPow, ROne, chebT, chebV]
  | 1 => by simp [RPow, RMul, ROne, chebT, chebV]
  | n + 2 => by
      rw [rpow_two_step y n]
      rw [rpow_eq_cheb y (n + 1), rpow_eq_cheb y n]
      ext <;> simp [RAdd, RSmul, chebT, chebV] <;> grind

theorem chebT_add_four (y : Int) (n : Nat) :
    chebT (n + 4) y = (4 * y ^ 2 - 2) * chebT (n + 2) y - chebT n y := by
  have h1 : chebT (n + 2) y = 2 * y * chebT (n + 1) y - chebT n y := rfl
  have h2 : chebT (n + 3) y = 2 * y * chebT (n + 2) y - chebT (n + 1) y := rfl
  have h3 : chebT (n + 4) y = 2 * y * chebT (n + 3) y - chebT (n + 2) y := rfl
  rw [h3, h2]
  have h1' : 2 * y * chebT (n + 1) y = chebT (n + 2) y + chebT n y := by omega
  rw [show 2 * y * (2 * y * chebT (n + 2) y - chebT (n + 1) y) =
      4 * y ^ 2 * chebT (n + 2) y - 2 * y * chebT (n + 1) y by grind, h1']
  grind

theorem chebT_odd : ∀ (k : Nat) (y : Int),
    chebT (2 * k + 1) y = y * chebWk k y
  | 0, y => by simp [chebT, chebWk]
  | 1, y => by simp [chebT, chebWk]; grind
  | k + 2, y => by
      have h2 := chebT_odd (k + 1) y
      have h0 := chebT_odd k y
      have hT := chebT_add_four y (2 * k + 1)
      have hidx : 2 * (k + 2) + 1 = 2 * k + 1 + 4 := by omega
      rw [hidx, hT]
      have hidx2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
      rw [hidx2, h2, h0]
      simp [chebWk]
      grind

theorem chebT_mul_chebW {p : Nat} (hp : p % 2 = 1) (y : Int) :
    chebT p y = y * chebW p y := by
  have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by omega
  have hk : (2 * ((p - 1) / 2) + 1 - 1) / 2 = (p - 1) / 2 := by omega
  rw [hp_eq, chebT_odd]
  simp only [chebW]
  rw [hk]

-- ==== centre congruence, parity, mod-8 structure ====

/-- Sign of the constant term `W_k(0) = (-1)^k (2k+1)`. -/
def altSign (k : Nat) : Int := if k % 2 = 0 then 1 else -1

theorem altSign_cases (k : Nat) : altSign k = 1 ∨ altSign k = -1 := by
  unfold altSign
  by_cases h : k % 2 = 0 <;> simp [h]

theorem altSign_zero : altSign 0 = 1 := by simp [altSign]

theorem altSign_succ (k : Nat) : altSign (k + 1) = -altSign k := by
  unfold altSign
  by_cases h : k % 2 = 0
  · have h' : (k + 1) % 2 = 1 := by omega
    rw [ite_eq_left h, ite_eq_right (by omega : ¬ (k + 1) % 2 = 0)]
  · have h' : (k + 1) % 2 = 0 := by omega
    rw [ite_eq_right h, ite_eq_left h']
    omega

theorem altSign_add_two (k : Nat) : altSign (k + 2) = altSign k := by
  have h : (k + 2) % 2 = k % 2 := by omega
  unfold altSign
  rw [h]

theorem chebWk_zero : ∀ k : Nat, chebWk k 0 = altSign k * (2 * k + 1)
  | 0 => by simp [chebWk, altSign]
  | 1 => by simp [chebWk, altSign]
  | k + 2 => by
      have h1 := chebWk_zero (k + 1)
      have h0 := chebWk_zero k
      have hs1 : altSign (k + 1) = -altSign k := altSign_succ k
      have hs2 : altSign (k + 2) = altSign k := altSign_add_two k
      rw [chebWk, h1, h0, hs1, hs2]
      grind

theorem chebWk_center : ∀ (k : Nat) (y : Int),
    ∃ R : Int, chebWk k y = altSign k * (2 * k + 1) + 2 * y ^ 2 * R
  | 0, y => ⟨0, by simp [chebWk, altSign]⟩
  | 1, y => ⟨2, by simp [chebWk, altSign]; grind⟩
  | k + 2, y => by
      rcases chebWk_center (k + 1) y with ⟨R1, h1⟩
      rcases chebWk_center k y with ⟨R0, h0⟩
      have hs1 : altSign (k + 1) = -altSign k := altSign_succ k
      have hs2 : altSign (k + 2) = altSign k := altSign_add_two k
      refine ⟨(4 * y ^ 2 - 2) * R1 - R0 - 2 * altSign k * (2 * k + 3), ?_⟩
      rw [chebWk, h1, h0, hs1, hs2]
      grind

theorem chebWk_center_dvd (k : Nat) (y : Int) :
    (2 * y ^ 2 : Int) ∣ chebWk k y - altSign k * (2 * k + 1) := by
  rcases chebWk_center k y with ⟨R, hR⟩
  refine ⟨R, ?_⟩
  rw [hR]
  grind

theorem emod_eq_of_dvd_sub {m : Int} (_hm : 0 < m) {a b : Int} (h : m ∣ a - b) :
    a % m = b % m := by
  have h0 : (a - b) % m = 0 := Int.emod_eq_zero_of_dvd h
  have ha : a = (a - b) + b := by omega
  rw [ha, Int.add_emod, h0, Int.zero_add, Int.emod_emod]

theorem chebWk_mod8_even {k : Nat} {y : Int} (hy : y % 2 = 0) :
    chebWk k y % 8 = chebWk k 0 % 8 := by
  apply emod_eq_of_dvd_sub (by decide : (0 : Int) < 8)
  have hy2 : y = 2 * (y / 2) := by omega
  have h8 : (8 : Int) ∣ 2 * y ^ 2 := by
    refine ⟨(y / 2) * (y / 2), ?_⟩
    rw [hy2]
    grind
  have h := chebWk_center_dvd k y
  rw [chebWk_zero k]
  exact Int.dvd_trans h8 h

private theorem odd_sq_mod8 (u : Int) (hu : u % 2 = 1) : (u * u) % 8 = 1 := by
  let q := u / 8
  let r := u % 8
  have hq : u = 8 * q + r := by have := Int.emod_add_mul_ediv u 8; omega
  have hr_range : 0 ≤ r ∧ r < 8 := ⟨Int.emod_nonneg u (by decide), Int.emod_lt_of_pos u (by decide)⟩
  have hr_odd : r % 2 = 1 := by
    have : u % 2 = r % 2 := by
      rw [hq]; have : 8 * q + r = 2 * (4 * q) + r := by grind
      rw [this, Int.mul_add_emod_self_left]
    omega
  have hmod : (u * u) % 8 = (r * r) % 8 := by
    have : u * u = 8 * (8 * q * q + 2 * q * r) + r * r := by rw [hq]; grind
    rw [this, Int.mul_add_emod_self_left]
  rw [hmod]
  have : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

private theorem cube_mod8_of_odd (v : Int) (hv : v % 2 = 1) : (v ^ 3) % 8 = v % 8 := by
  have hsq := odd_sq_mod8 v hv
  have hv3 : v ^ 3 = (v * v) * v := by simp [Int.pow_succ, Int.pow_zero]
  rw [hv3]
  have h1 := Int.emod_add_mul_ediv (v * v) 8
  rw [hsq] at h1
  let q := (v * v) / 8
  have hvv : v * v = 8 * q + 1 := by omega
  have : (v * v) * v = 8 * (q * v) + v := by rw [hvv]; grind
  rw [this, Int.mul_add_emod_self_left]

theorem chebWk_mod8_odd : ∀ (k : Nat) (y : Int), y % 2 = 1 → chebWk k y % 8 = 1
  | 0, y, _ => by simp [chebWk]
  | 1, y, hy => by
      have hy2 : (y * y) % 8 = 1 := odd_sq_mod8 y hy
      have hsq : y ^ 2 = y * y := by simp [Int.pow_succ, Int.pow_zero]
      show (4 * y ^ 2 - 3) % 8 = 1
      rw [hsq, Int.sub_emod, Int.mul_emod, hy2]
      decide
  | k + 2, y, hy => by
      have h1 := chebWk_mod8_odd (k + 1) y hy
      have h0 := chebWk_mod8_odd k y hy
      have hy2 : (y * y) % 8 = 1 := odd_sq_mod8 y hy
      have hsq : y ^ 2 = y * y := by simp [Int.pow_succ, Int.pow_zero]
      have hcoef : (4 * y ^ 2 - 2) % 8 = 2 := by
        rw [hsq, Int.sub_emod, Int.mul_emod, hy2]
        decide
      show ((4 * y ^ 2 - 2) * chebWk (k + 1) y - chebWk k y) % 8 = 1
      rw [Int.sub_emod, Int.mul_emod, hcoef, h1, h0]
      decide

theorem chebWk_mod8_zero_cases (k : Nat) :
    (k % 4 = 0 ∨ k % 4 = 3 → chebWk k 0 % 8 = 1) ∧
    (k % 4 = 1 ∨ k % 4 = 2 → chebWk k 0 % 8 = 5) := by
  have hk : chebWk k 0 = altSign k * (2 * k + 1) := chebWk_zero k
  constructor
  · intro h
    rw [hk]
    rcases h with h | h
    · have h2k : 2 * k + 1 = 8 * (k / 4) + 1 := by omega
      have h2kI : (2 : Int) * (k : Int) + 1 = 8 * ((k / 4 : Nat) : Int) + 1 := by exact_mod_cast h2k
      have hs : altSign k = 1 := by unfold altSign; rw [ite_eq_left (by omega : k % 2 = 0)]
      rw [hs, Int.one_mul, h2kI, Int.mul_add_emod_self_left]
      decide
    · have h2k : 2 * k + 1 = 8 * (k / 4) + 7 := by omega
      have h2kI : (2 : Int) * (k : Int) + 1 = 8 * ((k / 4 : Nat) : Int) + 7 := by exact_mod_cast h2k
      have hs : altSign k = -1 := by unfold altSign; rw [ite_eq_right (by omega : ¬ k % 2 = 0)]
      have hneg : (-1 : Int) * (8 * ((k / 4 : Nat) : Int) + 7) = 8 * (-((k / 4 : Nat) : Int) - 1) + 1 := by grind
      rw [hs, h2kI, hneg, Int.mul_add_emod_self_left]
      decide
  · intro h
    rw [hk]
    rcases h with h | h
    · have h2k : 2 * k + 1 = 8 * (k / 4) + 3 := by omega
      have h2kI : (2 : Int) * (k : Int) + 1 = 8 * ((k / 4 : Nat) : Int) + 3 := by exact_mod_cast h2k
      have hs : altSign k = -1 := by unfold altSign; rw [ite_eq_right (by omega : ¬ k % 2 = 0)]
      have hneg : (-1 : Int) * (8 * ((k / 4 : Nat) : Int) + 3) = 8 * (-((k / 4 : Nat) : Int) - 1) + 5 := by grind
      rw [hs, h2kI, hneg, Int.mul_add_emod_self_left]
      decide
    · have h2k : 2 * k + 1 = 8 * (k / 4) + 5 := by omega
      have h2kI : (2 : Int) * (k : Int) + 1 = 8 * ((k / 4 : Nat) : Int) + 5 := by exact_mod_cast h2k
      have hs : altSign k = 1 := by unfold altSign; rw [ite_eq_left (by omega : k % 2 = 0)]
      rw [hs, Int.one_mul, h2kI, Int.mul_add_emod_self_left]
      decide

-- ==== norm identity and mod-8 laws for W_p ====

def RNorm (d : Int) (x : Int × Int) : Int := x.1 ^ 2 - d * x.2 ^ 2

theorem RNorm_mul (d : Int) (x y : Int × Int) :
    RNorm d (RMul d x y) = RNorm d x * RNorm d y := by
  cases x with
  | mk a b =>
    cases y with
    | mk c e =>
      simp [RNorm, RMul]
      grind

theorem RNorm_rpow (d : Int) (z : Int × Int) (n : Nat) :
    RNorm d (RPow d z n) = (RNorm d z) ^ n := by
  induction n with
  | zero => simp [RNorm, RPow, ROne]
  | succ n ih =>
      rw [RPow_succ, RNorm_mul, ih, Int.pow_succ]

theorem cheb_norm (y : Int) (n : Nat) :
    chebT n y ^ 2 - (y ^ 2 - 1) * chebV n y ^ 2 = 1 := by
  have h := RNorm_rpow (y ^ 2 - 1) (y, 1) n
  have hz : RNorm (y ^ 2 - 1) (y, 1) = 1 := by simp [RNorm]; grind
  rw [hz, Int.one_pow, rpow_eq_cheb] at h
  simpa [RNorm] using h

theorem chebWk_odd (k : Nat) (y : Int) : chebWk k y % 2 = 1 := by
  rcases chebWk_center k y with ⟨R, h⟩
  rw [h]
  have hc : (altSign k * (2 * (k : Int) + 1)) % 2 = 1 := by
    unfold altSign
    by_cases hk : k % 2 = 0
    · rw [ite_eq_left hk]
      omega
    · rw [ite_eq_right hk]
      omega
  have h2 : (2 * y ^ 2 * R) % 2 = 0 := by
    have hEq : 2 * y ^ 2 * R = 2 * (y ^ 2 * R) := by grind
    rw [hEq, Int.mul_emod]
    simp
  rw [Int.add_emod, hc, h2, Int.add_zero]
  decide

theorem chebW_odd (p : Nat) (y : Int) : chebW p y % 2 = 1 :=
  chebWk_odd ((p - 1) / 2) y

theorem chebW_mod8_of_mod8_17 {p : Nat} (hp : IsPrime p)
    (hp8 : p % 8 = 1 ∨ p % 8 = 7) (y : Int) : chebW p y % 8 = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by
    rcases hp8 with h | h <;> omega
  have hk : ((p - 1) / 2) % 4 = 0 ∨ ((p - 1) / 2) % 4 = 3 := by
    rcases hp8 with h | h
    · left; omega
    · right; omega
  by_cases hy : y % 2 = 1
  · have h := chebWk_mod8_odd ((p - 1) / 2) y hy
    simpa [chebW] using h
  · have hy0 : y % 2 = 0 := by omega
    have h := chebWk_mod8_even (k := (p - 1) / 2) hy0
    have hz := (chebWk_mod8_zero_cases ((p - 1) / 2)).1 hk
    have h' : chebWk ((p - 1) / 2) y % 8 = 1 := h.trans hz
    simpa [chebW] using h'

theorem chebW_even_mod8_of_mod8_35 {p : Nat} (hp : IsPrime p)
    (hp8 : p % 8 = 3 ∨ p % 8 = 5) {y : Int} (hy : y % 2 = 0) :
    chebW p y % 8 = 5 := by
  have hp2 : 2 ≤ p := hp.1
  have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by
    rcases hp8 with h | h <;> omega
  have hk : ((p - 1) / 2) % 4 = 1 ∨ ((p - 1) / 2) % 4 = 2 := by
    rcases hp8 with h | h
    · left; omega
    · right; omega
  have h := chebWk_mod8_even (k := (p - 1) / 2) hy
  have hz := (chebWk_mod8_zero_cases ((p - 1) / 2)).2 hk
  have h' : chebWk ((p - 1) / 2) y % 8 = 5 := h.trans hz
  simpa [chebW] using h'

private theorem sq_mod8_cases (u : Int) :
    u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 1 ∨ u ^ 2 % 8 = 4 := by
  let r := u % 8
  have hq : u = 8 * (u / 8) + r := by have := Int.emod_add_mul_ediv u 8; omega
  have hr_range : 0 ≤ r ∧ r < 8 := ⟨Int.emod_nonneg u (by decide), Int.emod_lt_of_pos u (by decide)⟩
  have hmod : u ^ 2 % 8 = r ^ 2 % 8 := by
    have : u ^ 2 = 8 * (8 * (u / 8) * (u / 8) + 2 * (u / 8) * r) + r ^ 2 := by rw [hq]; grind
    rw [this, Int.mul_add_emod_self_left]
  rw [hmod]
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

theorem chebW_even_not_square_of_mod8_35 {p : Nat} (hp : IsPrime p)
    (hp8 : p % 8 = 3 ∨ p % 8 = 5) {y : Int} (hy : y % 2 = 0) :
    ∀ u : Int, chebW p y ≠ u ^ 2 := by
  intro u heq
  have h5 : chebW p y % 8 = 5 := chebW_even_mod8_of_mod8_35 hp hp8 hy
  have hu := sq_mod8_cases u
  rw [← heq] at hu
  rcases hu with h | h | h <;> omega

-- ==== Frobenius congruence for T_p and p-adic structure ====

theorem chebT_mod_p {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) (y : Int) :
    chebT p y % (p : Int) = (y ^ p) % (p : Int) := by
  have hp2 : 2 ≤ p := hp.1
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp2
  have hp_pos : 0 < p := by omega
  let d : Int := y ^ 2 - 1
  let z : Int × Int := (y, 1)
  have hbin := scalar_add_pow_binomial d y (0, 1) p
  have hz : RAdd (RScalar y) (0, 1) = z := by ext <;> simp [RAdd, RScalar, z]
  rw [hz] at hbin
  have hcol := sumR_binomial_prime_mod d y (0, 1) hp
  have hterm0 : term d y (0, 1) p 0 = (y ^ p, 0) := by
    rw [term_zero]; rfl
  have hp_eq_odd : p = 2 * ((p - 1) / 2) + 1 := by omega
  have htermP : term d y (0, 1) p p = (0, d ^ ((p - 1) / 2)) := by
    rw [term_last]
    calc
      RPow d (0, 1) p = RPow d (0, 1) (2 * ((p - 1) / 2) + 1) :=
        congrArg (fun n : Nat => RPow d (0, 1) n) hp_eq_odd
      _ = (0, d ^ ((p - 1) / 2)) := rpow_W_odd d ((p - 1) / 2)
  have hend : RAdd (term d y (0, 1) p 0) (term d y (0, 1) p p) =
      (y ^ p, d ^ ((p - 1) / 2)) := by
    rw [hterm0, htermP]; ext <;> simp [RAdd]
  rw [hend] at hcol
  have hbase : ZEq p (RPow d z p) (y ^ p, d ^ ((p - 1) / 2)) := by
    rw [hbin]
    exact hcol
  have hT := hbase.1
  rw [rpow_eq_cheb] at hT
  simpa [d] using hT

theorem chebW_mod_p {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) {y : Int}
    (hy : ¬ (p : Int) ∣ y) : chebW p y % (p : Int) = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp2
  have hT := chebT_mod_p hp hpodd y
  have hTY : chebT p y = y * chebW p y := chebT_mul_chebW hpodd y
  rw [hTY] at hT
  have hF : y ^ p % (p : Int) = y % (p : Int) := int_pow_prime_mod hp y
  have hdiv : (p : Int) ∣ y * chebW p y - y := by
    have h0 : (y * chebW p y - y) % (p : Int) = 0 := by
      rw [Int.sub_emod, hT, hF, Int.sub_self]; simp
    exact Int.dvd_of_emod_eq_zero h0
  have hfac : y * chebW p y - y = y * (chebW p y - 1) := by grind
  rw [hfac] at hdiv
  have hnot : y % (p : Int) ≠ 0 := by
    intro h0
    exact hy (Int.dvd_of_emod_eq_zero h0)
  rcases prime_dvd_mul_int hp hdiv with hyd | hW
  · exact absurd (Int.emod_eq_zero_of_dvd hyd) hnot
  · exact emod_eq_one_of_dvd_sub_one hp2 hW

theorem chebW_mod_p_all {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) (y : Int) :
    chebW p y % (p : Int) = (y ^ (p - 1)) % (p : Int) := by
  have hp2 : 2 ≤ p := hp.1
  have hp_int : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp2
  have hp_pos : 0 < p := by omega
  by_cases hy : (p : Int) ∣ y
  · rcases hy with ⟨z, hyz⟩
    subst hyz
    have hk_eq : (2 : Int) * (((p - 1) / 2 : Nat) : Int) + 1 = (p : Int) := by
      have h : p = 2 * ((p - 1) / 2) + 1 := by omega
      exact_mod_cast h.symm
    have hW0 : chebW p ((p : Int) * z) % (p : Int) = 0 := by
      rcases chebWk_center ((p - 1) / 2) ((p : Int) * z) with ⟨R, hR⟩
      have hW : chebW p ((p : Int) * z) =
          altSign ((p - 1) / 2) * (p : Int) + 2 * ((p : Int) * z) ^ 2 * R := by
        simp only [chebW]
        rw [hR]
        rw [hk_eq]
      rw [hW]
      have hdiv : (p : Int) ∣
          altSign ((p - 1) / 2) * (p : Int) + 2 * ((p : Int) * z) ^ 2 * R := by
        refine ⟨altSign ((p - 1) / 2) + 2 * (p : Int) * z ^ 2 * R, ?_⟩
        grind
      exact Int.emod_eq_zero_of_dvd hdiv
    have hpow0 : (((p : Int) * z) ^ (p - 1)) % (p : Int) = 0 := by
      have hdvd : (p : Int) ∣ ((p : Int) * z) ^ (p - 1) := by
        have hpow : ((p : Int) * z) ^ (p - 1) =
            (p : Int) ^ (p - 1) * z ^ (p - 1) := by
          rw [Int.mul_pow]
        rw [hpow]
        have hp_pow : (p : Int) ∣ (p : Int) ^ (p - 1) := by
          have hsucc : p - 1 = (p - 2) + 1 := by omega
          rw [hsucc, Int.pow_succ]
          simp [Int.mul_comm]
        exact Int.dvd_mul_of_dvd_left hp_pow
      exact Int.emod_eq_zero_of_dvd hdvd
    rw [hW0, hpow0]
  · have h1 := chebW_mod_p hp hpodd hy
    have hnot : y % (p : Int) ≠ 0 := by
      intro h0; exact hy (Int.dvd_of_emod_eq_zero h0)
    have hF := int_pow_sub_one_mod_eq_one hp hnot
    rw [h1, hF]

-- ==== p-adic structure: p | y branch ====

theorem chebW_p_dvd_iff {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) (y : Int) :
    (p : Int) ∣ chebW p y ↔ (p : Int) ∣ y := by
  constructor
  · intro hW
    by_cases hy : (p : Int) ∣ y
    · exact hy
    · exfalso
      have h1 := chebW_mod_p hp hpodd hy
      have hW0 : chebW p y % (p : Int) = 0 := Int.emod_eq_zero_of_dvd hW
      rw [h1] at hW0
      omega
  · intro hy
    rcases hy with ⟨z, hyz⟩
    subst hyz
    have hk_eq : (2 : Int) * (((p - 1) / 2 : Nat) : Int) + 1 = (p : Int) := by
      have h : p = 2 * ((p - 1) / 2) + 1 := by omega
      exact_mod_cast h.symm
    rcases chebWk_center ((p - 1) / 2) ((p : Int) * z) with ⟨R, hR⟩
    have hW : chebW p ((p : Int) * z) =
        altSign ((p - 1) / 2) * (p : Int) + 2 * ((p : Int) * z) ^ 2 * R := by
      simp only [chebW]
      rw [hR, hk_eq]
    rw [hW]
    exact ⟨altSign ((p - 1) / 2) + 2 * (p : Int) * z ^ 2 * R, by grind⟩

theorem chebW_exact_vp_one {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) {y : Int}
    (hy : (p : Int) ∣ y) :
    (p : Int) ∣ chebW p y ∧ ¬ (p : Int) ^ 2 ∣ chebW p y := by
  have hp2 : 2 ≤ p := hp.1
  have hp2i : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp2
  rcases hy with ⟨z, hyz⟩
  subst hyz
  have hk_eq : (2 : Int) * (((p - 1) / 2 : Nat) : Int) + 1 = (p : Int) := by
    have h : p = 2 * ((p - 1) / 2) + 1 := by omega
    exact_mod_cast h.symm
  rcases chebWk_center ((p - 1) / 2) ((p : Int) * z) with ⟨R, hR⟩
  let A : Int := altSign ((p - 1) / 2) + (p : Int) * (2 * z ^ 2 * R)
  have hW : chebW p ((p : Int) * z) = (p : Int) * A := by
    simp only [chebW]
    rw [hR, hk_eq]
    simp only [A]
    grind
  have hAmod : A % (p : Int) = altSign ((p - 1) / 2) % (p : Int) := by
    simp only [A]
    rw [Int.add_mul_emod_self_left]
  have hAne : A % (p : Int) ≠ 0 := by
    rw [hAmod]
    rcases altSign_cases ((p - 1) / 2) with hs | hs
    · rw [hs]
      have h1p : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [h1p]; omega
    · rw [hs]
      have hneg : (-1 : Int) % (p : Int) = (p : Int) - 1 := by
        rw [show (-1 : Int) = -(1 : Int) by rfl, Int.neg_emod]
        have hnd : ¬ (p : Int) ∣ 1 := by
          intro h
          have := Int.le_of_dvd (by decide) h
          omega
        rw [ite_eq_right hnd]
        have h1p : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
        rw [h1p]
        simp
      rw [hneg]
      omega
  constructor
  · rw [hW]
    exact ⟨A, rfl⟩
  · intro h2
    rcases h2 with ⟨m, hm⟩
    have hmul : (p : Int) * A = (p : Int) * ((p : Int) * m) := by
      rw [← hW, hm]
      grind
    have hpne : (p : Int) ≠ 0 := by omega
    have hAeq : A = (p : Int) * m := Int.eq_of_mul_eq_mul_left hpne hmul
    have hWA : (p : Int) ∣ A := ⟨m, hAeq⟩
    have hmod0 : A % (p : Int) = 0 := Int.emod_eq_zero_of_dvd hWA
    exact hAne hmod0

theorem chebWk_gcd_y (k : Nat) (y : Int) :
    (chebWk k y).gcd y ∣ 2 * k + 1 := by
  have hInt : ((chebWk k y).gcd y : Int) ∣ ((2 * k + 1 : Nat) : Int) := by
    rcases chebWk_center k y with ⟨R, hR⟩
    let g : Int := ((chebWk k y).gcd y : Int)
    change g ∣ ((2 * k + 1 : Nat) : Int)
    have hgW : g ∣ chebWk k y := Int.gcd_dvd_left (chebWk k y) y
    have hgy : g ∣ y := Int.gcd_dvd_right (chebWk k y) y
    have hgy2 : g ∣ y ^ 2 := by
      have h2 : y ^ 2 = y * y := by
        rw [Int.pow_succ, Int.pow_one]
      rw [h2]
      exact Int.dvd_mul_of_dvd_left hgy
    have hg2y : g ∣ 2 * y ^ 2 := Int.dvd_mul_of_dvd_right hgy2
    have hg2yR : g ∣ 2 * y ^ 2 * R := Int.dvd_mul_of_dvd_left hg2y
    have hAlt : g ∣ altSign k * ((2 * k + 1 : Nat) : Int) := by
      have hsub := Int.dvd_sub hgW hg2yR
      have hEq : chebWk k y - 2 * y ^ 2 * R =
          altSign k * ((2 * k + 1 : Nat) : Int) := by
        rw [hR]
        grind
      rw [hEq] at hsub
      exact hsub
    rcases altSign_cases k with hs | hs
    · rw [hs] at hAlt
      simpa using hAlt
    · rw [hs] at hAlt
      have hneg : g ∣ -((2 * k + 1 : Nat) : Int) := by
        simpa using hAlt
      exact Int.dvd_neg.mp hneg
  exact Int.ofNat_dvd.mp hInt

theorem chebW_gcd_y {p : Nat} (hpodd : p % 2 = 1) (y : Int) :
    (chebW p y).gcd y ∣ p := by
  have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by omega
  have h := chebWk_gcd_y ((p - 1) / 2) y
  show (chebWk ((p - 1) / 2) y).gcd y ∣ p
  rw [← hp_eq] at h
  exact h

theorem prime_dvd_pow_int {p : Nat} (hp : IsPrime p) {a : Int} :
    ∀ {n : Nat}, 0 < n → (p : Int) ∣ a ^ n → (p : Int) ∣ a := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
      intro _ h
      rw [Int.pow_succ] at h
      rcases prime_dvd_mul_int hp h with hm | ha
      · cases m with
        | zero =>
            rw [Int.pow_zero] at hm
            exfalso
            have hle := Int.le_of_dvd (by decide) hm
            have := hp.1
            omega
        | succ k => exact ih (by omega) hm
      · exact ha

theorem chebW_not_square_of_p_dvd {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1)
    {y : Int} (hy : (p : Int) ∣ y) : ∀ u : Int, chebW p y ≠ u ^ 2 := by
  intro u heq
  have hW := (chebW_exact_vp_one hp hpodd hy).1
  have hW2 := (chebW_exact_vp_one hp hpodd hy).2
  have hpu2 : (p : Int) ∣ u ^ 2 := by rw [← heq]; exact hW
  have hpu : (p : Int) ∣ u := prime_dvd_pow_int hp (n := 2) (by decide) hpu2
  rcases hpu with ⟨t, ht⟩
  apply hW2
  refine ⟨t ^ 2, ?_⟩
  rw [heq, ht, Int.mul_pow]

theorem chebW_not_cube_of_p_dvd {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1)
    {y : Int} (hy : (p : Int) ∣ y) : ∀ c : Int, chebW p y ≠ c ^ 3 := by
  intro c heq
  have hW := (chebW_exact_vp_one hp hpodd hy).1
  have hW2 := (chebW_exact_vp_one hp hpodd hy).2
  have hpc3 : (p : Int) ∣ c ^ 3 := by rw [← heq]; exact hW
  have hpc : (p : Int) ∣ c := prime_dvd_pow_int hp (n := 3) (by decide) hpc3
  rcases hpc with ⟨t, ht⟩
  apply hW2
  refine ⟨p * t ^ 3, ?_⟩
  rw [heq, ht, Int.mul_pow]
  grind

/-- A (positive) integer is *powerful* if every prime divisor divides it squared. -/
def Powerful (n : Int) : Prop :=
  ∀ q : Nat, IsPrime q → (q : Int) ∣ n → (q : Int) ^ 2 ∣ n

/-- In the `p ∣ y` branch, `v_p(chebW p y) = 1`, so `chebW p y` is not powerful. -/
theorem chebW_not_powerful_of_p_dvd {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1)
    {y : Int} (hy : (p : Int) ∣ y) : ¬ Powerful (chebW p y) := by
  intro h
  have hW : (p : Int) ∣ chebW p y := (chebW_p_dvd_iff hp hpodd y).mpr hy
  have hp2 : (p : Int) ^ 2 ∣ chebW p y := h p hp hW
  exact (chebW_exact_vp_one hp hpodd hy).2 hp2

-- ==== prime factor law for W_p ====

theorem rpow_two_step_neg (y : Int) (n : Nat) :
    RPow (y ^ 2 - 1) (y, -1) (n + 2) =
      RAdd (RSmul (2 * y) (RPow (y ^ 2 - 1) (y, -1) (n + 1)))
        (RSmul (-1) (RPow (y ^ 2 - 1) (y, -1) n)) := by
  rw [RPow_add]
  have h2 : RPow (y ^ 2 - 1) (y, -1) 2 = (2 * y ^ 2 - 1, -2 * y) := by
    ext <;> simp [RPow, RMul, ROne] <;> grind
  rw [h2, RPow_succ]
  cases h : RPow (y ^ 2 - 1) (y, -1) n with
  | mk a b =>
      ext <;> simp [RMul, RAdd, RSmul] <;> grind

theorem rpow_eq_cheb_neg (y : Int) : ∀ n : Nat,
    RPow (y ^ 2 - 1) (y, -1) n = (chebT n y, -chebV n y)
  | 0 => by simp [RPow, ROne, chebT, chebV]
  | 1 => by simp [RPow, RMul, ROne, chebT, chebV]
  | n + 2 => by
      rw [rpow_two_step_neg y n]
      rw [rpow_eq_cheb_neg y (n + 1), rpow_eq_cheb_neg y n]
      ext <;> simp [RAdd, RSmul, chebT, chebV] <;> grind

theorem chebT_two (y : Int) : chebT 2 y = 2 * y ^ 2 - 1 := by
  simp [chebT]; grind

theorem chebT_four (y : Int) : chebT 4 y = 8 * y ^ 4 - 8 * y ^ 2 + 1 := by
  simp [chebT]; grind

theorem ZEq_RPow_mul {q : Nat} {d : Int} {z : Int × Int} {m : Nat}
    (hm : ZEq q (RPow d z m) ROne) (k : Nat) :
    ZEq q (RPow d z (m * k)) ROne := by
  induction k with
  | zero =>
      have h : m * 0 = 0 := by omega
      rw [h, RPow_zero]
      exact ZEq_refl q ROne
  | succ k ih =>
      rw [Nat.mul_succ, show m * k + m = m + m * k by omega, RPow_add]
      have h := RMul_eq (d := d) hm ih
      have hone : RMul d ROne ROne = ROne := by ext <;> simp [RMul, ROne]
      rw [hone] at h
      exact h


theorem chebW_prime_factor_mod4p {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1)
    {q : Nat} (hq : IsPrime q) (hqp : q ≠ p) {y : Int}
    (hdvd : (q : Int) ∣ chebW p y) :
    q % (4 * p) = 1 ∨ q % (4 * p) = 4 * p - 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hq2 : 2 ≤ q := hq.1
  have hq_not_even : ¬ q % 2 = 0 := by
    intro he
    have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero he
    rcases hq.2 2 h2q with h21 | h2qeq
    · omega
    · have hqeq2 : q = 2 := by omega
      have h2dvdW : (2 : Int) ∣ chebW p y := by
        have hh := hdvd
        rw [hqeq2] at hh
        exact hh
      have h0 := Int.emod_eq_zero_of_dvd h2dvdW
      have h1 := chebW_odd p y
      rw [h1] at h0
      omega
  have hqodd : q % 2 = 1 := by
    have hlt : q % 2 < 2 := Nat.mod_lt q (by decide)
    omega
  have hqgt2 : 2 < q := by omega
  have hqy : ¬ (q : Int) ∣ y := by
    intro hqyd
    have hqg : q ∣ (chebW p y).gcd y := Int.dvd_gcd hdvd hqyd
    have hqpn : q ∣ p := Nat.dvd_trans hqg (chebW_gcd_y hpodd y)
    have hqeqp : q = p := eq_of_dvd_prime hq hp hqpn
    exact hqp hqeqp
  have hqT : (q : Int) ∣ chebT p y := by
    rw [chebT_mul_chebW hpodd y]
    exact Int.dvd_mul_of_dvd_right hdvd
  have hTzero : (chebT p y) % (q : Int) = 0 := Int.emod_eq_zero_of_dvd hqT
  have hqd0 : ¬ (q : Int) ∣ y ^ 2 - 1 := by
    intro hd
    have hT2 : (q : Int) ∣ chebT p y ^ 2 := by
      rw [show chebT p y ^ 2 = chebT p y * chebT p y by rw [Int.pow_succ, Int.pow_one]]
      exact Int.dvd_mul_of_dvd_left hqT
    have hdV2 : (q : Int) ∣ (y ^ 2 - 1) * chebV p y ^ 2 := Int.dvd_mul_of_dvd_left hd
    have hone : (q : Int) ∣ (1 : Int) := by
      have hsub := Int.dvd_sub hT2 hdV2
      have hnorm := cheb_norm y p
      rw [hnorm] at hsub
      exact hsub
    have hle := Int.le_of_dvd (by decide : (0 : Int) < 1) hone
    have hq2i : (2 : Int) ≤ (q : Int) := by exact_mod_cast hq2
    omega
  let d : Int := y ^ 2 - 1
  let z : Int × Int := (y, 1)
  let zi : Int × Int := (y, -1)
  have hzinv : RMul d z zi = ROne := by
    ext <;> simp [d, z, zi, RMul, ROne] <;> grind
  have hbeta : ZEq q (RPow d z p) (0, chebV p y) := by
    have h := rpow_eq_cheb y p
    have hc : chebT p y % (q : Int) = (0 : Int) % (q : Int) := by
      rw [hTzero]
      simp
    rw [show RPow d z p = (chebT p y, chebV p y) by simpa [d, z] using h]
    exact ⟨hc, rfl⟩
  have hgamma : ZEq q (RPow d zi p) (0, -chebV p y) := by
    have h := rpow_eq_cheb_neg y p
    have hc : chebT p y % (q : Int) = (0 : Int) % (q : Int) := by
      rw [hTzero]
      simp
    rw [show RPow d zi p = (chebT p y, -chebV p y) by simpa [d, zi] using h]
    exact ⟨hc, rfl⟩
  have h2p : ZEq q (RPow d z (2 * p)) (-1, 0) := by
    have hbeta_beta : ZEq q (RPow d z (2 * p)) (RMul d (0, chebV p y) (0, chebV p y)) := by
      rw [show 2 * p = p + p by omega, RPow_add]
      exact RMul_eq (d := d) hbeta hbeta
    have hcoord : ZEq q (RMul d (0, chebV p y) (0, chebV p y)) (-1, 0) := by
      have hRM : RMul d (0, chebV p y) (0, chebV p y) = (d * chebV p y ^ 2, 0) := by
        ext <;> simp [RMul] <;> grind
      rw [hRM]
      have hdV : d * chebV p y ^ 2 = chebT p y ^ 2 - 1 := by
        have hnorm := cheb_norm y p
        simp only [d] at hnorm ⊢
        grind
      have hT2 : (chebT p y ^ 2) % (q : Int) = 0 := by
        rw [show chebT p y ^ 2 = chebT p y * chebT p y by rw [Int.pow_succ, Int.pow_one]]
        rw [Int.mul_emod, hTzero]
        simp
      have hmod : (d * chebV p y ^ 2) % (q : Int) = (-1 : Int) % (q : Int) := by
        rw [hdV, Int.sub_emod, hT2]
        have h1mod : (1 : Int) % (q : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
        rw [h1mod, show (0 : Int) - 1 = -1 by omega]
      exact ⟨hmod, rfl⟩
    exact ZEq_trans hbeta_beta hcoord
  have h4p : ZEq q (RPow d z (4 * p)) ROne := by
    rw [show 4 * p = 2 * p + 2 * p by omega, RPow_add]
    have h := RMul_eq (d := d) h2p h2p
    have hneg : RMul d (-1, 0) (-1, 0) = ROne := by
      ext <;> simp [RMul, ROne] <;> grind
    rw [hneg] at h
    exact h
  have h2p_ne_one : ¬ ZEq q (RPow d z (2 * p)) ROne := by
    intro h
    have hneg : ZEq q (-1, 0) ROne := ZEq_trans (ZEq_symm h2p) h
    exact neg_one_not_ZEq_one hqgt2 hneg
  have hq_not_dvd_8 : ¬ (q : Int) ∣ 8 := by
    intro h8
    have h8nat : q ∣ 8 := Int.ofNat_dvd.mp h8
    have h24 : q ∣ 2 * 4 := by
      rw [show (2 : Nat) * 4 = 8 by decide]
      exact h8nat
    rcases prime_dvd_mul_nat hq h24 with h2 | h4
    · have hle := Nat.le_of_dvd (by decide : 0 < 2) h2
      omega
    · have h22 : q ∣ 2 * 2 := by
        rw [show (2 : Nat) * 2 = 4 by decide]
        exact h4
      rcases prime_dvd_mul_nat hq h22 with h2 | h2
      · have hle := Nat.le_of_dvd (by decide : 0 < 2) h2
        omega
      · have hle := Nat.le_of_dvd (by decide : 0 < 2) h2
        omega
  have hqy2 : ¬ (q : Int) ∣ y ^ 2 := by
    intro hy2
    have h2eq : y ^ 2 = y * y := by rw [Int.pow_succ, Int.pow_one]
    rw [h2eq] at hy2
    rcases prime_dvd_mul_int hq hy2 with hy | hy
    · exact hqy hy
    · exact hqy hy
  have hz4 : ¬ ZEq q (RPow d z 4) ROne := by
    intro h4
    have hfirst : (chebT 4 y) % (q : Int) = (1 : Int) % (q : Int) := by
      have h4' : RPow d z 4 = (chebT 4 y, chebV 4 y) := by
        simpa [d, z] using rpow_eq_cheb (y := y) 4
      have hcoord := h4.1
      rw [h4'] at hcoord
      simpa [ROne] using hcoord
    have hdiff : (chebT 4 y - 1) % (q : Int) = 0 := by
      rw [Int.sub_emod, hfirst]
      have h1mod : (1 : Int) % (q : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [h1mod, Int.sub_self]
      exact Int.zero_emod _
    have hfac : chebT 4 y - 1 = 8 * y ^ 2 * d := by
      rw [chebT_four]
      simp only [d]
      grind
    rw [hfac] at hdiff
    have hdvd8 : (q : Int) ∣ 8 * y ^ 2 * d := Int.dvd_of_emod_eq_zero hdiff
    rcases prime_dvd_mul_int hq hdvd8 with h8y | hd
    · rcases prime_dvd_mul_int hq h8y with h8 | hy2
      · exact hq_not_dvd_8 h8
      · exact hqy2 hy2
    · exact hqd0 hd
  let m : Nat := orderVal q d z (4 * p - 1) (4 * p)
  have hspec := orderVal_spec q d z (4 * p - 1) (4 * p) (by omega) (by omega) h4p
  have hmpos : 0 < m := hspec.1
  have hmpow : ZEq q (RPow d z m) ROne := hspec.2.1
  have hmle : m ≤ 4 * p := hspec.2.2.1
  have hmin : ∀ k, k < m → ¬ (0 < k ∧ ZEq q (RPow d z k) ROne) := by
    intro k hk h
    have hk_le : k ≤ 4 * p - 1 := by omega
    have := hspec.2.2.2 k h.1 hk_le h.2
    omega
  have hmdvd : m ∣ 4 * p := minimal_order_dvd hzinv hmpos hmpow hmin (4 * p) h4p
  have hm_not_dvd_2p : ¬ m ∣ 2 * p := by
    intro hdiv
    rcases hdiv with ⟨k, hk⟩
    have h2pm : ZEq q (RPow d z (2 * p)) ROne := by
      rw [hk]
      exact ZEq_RPow_mul (q := q) (d := d) (z := z) hmpow k
    exact h2p_ne_one h2pm
  have hm_cases : m = 4 ∨ m = 4 * p := by
    rcases hmdvd with ⟨k, hk⟩
    have hk_dvd : k ∣ 4 * p := by
      refine ⟨m, ?_⟩
      rw [Nat.mul_comm k m]
      exact hk
    have hk_odd : k % 2 = 1 := by
      have hlt : k % 2 < 2 := Nat.mod_lt k (by decide)
      rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
      · exfalso
        have hke : k = 2 * (k / 2) := by
          have h := Nat.mod_add_div k 2
          rw [h0] at h
          omega
        apply hm_not_dvd_2p
        refine ⟨k / 2, ?_⟩
        have h2 : 4 * p = 2 * (m * (k / 2)) := by
          rw [hke] at hk
          rw [hk]
          rw [Nat.mul_left_comm m 2 (k / 2)]
        omega
      · exact h1
    by_cases hk1 : k = 1
    · right
      rw [hk1, Nat.mul_one] at hk
      omega
    · left
      have hk2 : 2 ≤ k := by omega
      rcases exists_prime_dvd hk2 with ⟨r, hr, hrdvdk⟩
      have hrdvd4p : r ∣ 4 * p := Nat.dvd_trans hrdvdk hk_dvd
      have hr_odd : r % 2 = 1 := by
        have h2r : ¬ 2 ∣ r := by
          intro h2r
          have h2k : 2 ∣ k := Nat.dvd_trans h2r hrdvdk
          have hk0 : k % 2 = 0 := Nat.mod_eq_zero_of_dvd h2k
          omega
        have hlt : r % 2 < 2 := Nat.mod_lt r (by decide)
        rcases (by omega : r % 2 = 0 ∨ r % 2 = 1) with h0 | h1
        · exfalso
          exact h2r (Nat.dvd_of_mod_eq_zero h0)
        · exact h1
      rcases prime_dvd_mul_nat hr hrdvd4p with hr4 | hrp
      · exfalso
        have hle : r ≤ 4 := Nat.le_of_dvd (by decide : 0 < 4) hr4
        have hr2le : 2 ≤ r := hr.1
        have hr3 : r ≠ 3 := by
          intro h3
          rw [h3] at hr4
          exact absurd hr4 (by decide)
        by_cases h2 : r = 2
        · rw [h2] at hr_odd
          exact absurd hr_odd (by decide)
        · by_cases h3 : r = 3
          · exact absurd h3 hr3
          · have hgt : 3 < r := by omega
            have h4 : r = 4 := by omega
            have h2r : 2 ∣ r := by rw [h4]; decide
            rcases hr.2 2 h2r with h21 | h24
            · omega
            · omega
      · have hreq : r = p := eq_of_dvd_prime hr hp hrp
        have hpk : p ∣ k := by
          rw [← hreq]
          exact hrdvdk
        rcases hpk with ⟨s, hs⟩
        have hp_pos : 0 < p := by omega
        have hms : 4 = m * s := by
          have h1 : p * 4 = p * (m * s) := by
            rw [Nat.mul_comm p 4, hk, hs]
            rw [Nat.mul_left_comm m p s]
          exact Nat.mul_left_cancel hp_pos h1
        have hs_dvd : s ∣ 4 := by
          refine ⟨m, ?_⟩
          rw [Nat.mul_comm s m]
          exact hms
        have hs_odd : s % 2 = 1 := by
          have h2s : ¬ 2 ∣ s := by
            intro h2s
            rcases h2s with ⟨t, ht⟩
            have h2k : 2 ∣ k := by
              refine ⟨p * t, ?_⟩
              rw [hs, ht, Nat.mul_left_comm p 2 t]
            have hk0 : k % 2 = 0 := Nat.mod_eq_zero_of_dvd h2k
            omega
          have hlt : s % 2 < 2 := Nat.mod_lt s (by decide)
          rcases (by omega : s % 2 = 0 ∨ s % 2 = 1) with h0 | h1
          · exfalso
            exact h2s (Nat.dvd_of_mod_eq_zero h0)
          · exact h1
        have hs1 : s = 1 := by
          have hle : s ≤ 4 := Nat.le_of_dvd (by decide : 0 < 4) hs_dvd
          by_cases h0 : s = 0
          · rw [h0] at hs_odd
            exact absurd hs_odd (by decide)
          · by_cases h1 : s = 1
            · exact h1
            · by_cases h2 : s = 2
              · rw [h2] at hs_odd
                exact absurd hs_odd (by decide)
              · by_cases h3 : s = 3
                · rw [h3] at hs_dvd
                  exact absurd hs_dvd (by decide)
                · have h4 : s = 4 := by omega
                  rw [h4] at hs_odd
                  exact absurd hs_odd (by decide)
        have hkp : k = p := by
          rw [hs, hs1, Nat.mul_one]
        have hk' : 4 * p = m * p := by
          rw [hkp] at hk
          exact hk
        have hm4 : 4 = m := Nat.mul_right_cancel hp_pos hk'
        omega
  rcases hm_cases with hm4 | hm4p
  · exfalso
    rw [hm4] at hmpow
    exact hz4 hmpow
  · have hm_gt1 : 1 < m := by omega
    have hFrob : ZEq q (RPow d z q) z ∨ ZEq q (RPow d z q) zi := by
      have hTq : (chebT q y) % (q : Int) = y % (q : Int) := by
        have h1 := chebT_mod_p hq hqodd y
        have h2 := int_pow_prime_mod hq y
        rw [h1, h2]
      have hT2mod : (chebT q y ^ 2) % (q : Int) = (y ^ 2) % (q : Int) := by
        have hsq : chebT q y ^ 2 = chebT q y * chebT q y := by
          rw [Int.pow_succ, Int.pow_one]
        have hy2 : y ^ 2 = y * y := by
          rw [Int.pow_succ, Int.pow_one]
        rw [hsq, hy2]
        exact int_mul_mod_congr hTq hTq
      have hq_T2y2 : (q : Int) ∣ chebT q y ^ 2 - y ^ 2 := by
        have hdiff : (chebT q y ^ 2 - y ^ 2) % (q : Int) = 0 := by
          rw [Int.sub_emod, hT2mod, Int.sub_self]
          exact Int.zero_emod _
        exact Int.dvd_of_emod_eq_zero hdiff
      have hfac : d * (chebV q y ^ 2 - 1) = chebT q y ^ 2 - y ^ 2 := by
        have hnorm := cheb_norm y q
        simp only [d] at hnorm ⊢
        grind
      have hqV : (q : Int) ∣ chebV q y ^ 2 - 1 := by
        have h := hq_T2y2
        rw [← hfac] at h
        rcases prime_dvd_mul_int hq h with hd | hV
        · exact absurd hd hqd0
        · exact hV
      have hVmod : chebV q y ^ 2 % (q : Int) = 1 := emod_eq_one_of_dvd_sub_one hq.1 hqV
      have hV2 : chebV q y ^ 2 % (q : Int) = 1 % (q : Int) := by
        rw [hVmod]
        have h1 : (1 : Int) % (q : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
        rw [h1]
      have hVsq := sq_eq_one_emod hq (chebV q y) hV2
      have hTV : RPow d z q = (chebT q y, chebV q y) := by
        simpa [d, z] using rpow_eq_cheb y q
      rw [hTV]
      rcases hVsq with hV1 | hVneg
      · left
        exact ⟨hTq, hV1⟩
      · right
        have hneg : (-1 : Int) % (q : Int) = (q : Int) - 1 := neg_one_emod q hq.1
        have hVneg' : chebV q y % (q : Int) = (-1 : Int) % (q : Int) := by
          rw [hneg]
          exact hVneg
        exact ⟨hTq, hVneg'⟩
    rcases hFrob with hFz | hFzi
    · have hqminus : ZEq q (RPow d z (q - 1)) ROne := by
        have hzi1 : RPow d zi 1 = zi := by rw [RPow_succ, RPow_zero, RMul_one_left]
        have hmul := RMul_eq (d := d) hFz (ZEq_refl q (RPow d zi 1))
        have hL : RMul d (RPow d z q) (RPow d zi 1) = RPow d z (q - 1) :=
          RPow_mul_zinv (d := d) (z := z) (zi := zi) hzinv (N := q) (m := 1) (by omega)
        have hR : RMul d z (RPow d zi 1) = ROne := by
          rw [hzi1]
          exact hzinv
        rw [hL, hR] at hmul
        exact hmul
      have hmdvd_qm1 : m ∣ q - 1 := minimal_order_dvd hzinv hmpos hmpow hmin (q - 1) hqminus
      rcases hmdvd_qm1 with ⟨t, ht⟩
      have hqeq : q = m * t + 1 := by omega
      have hqmod : q % m = 1 := by
        rw [hqeq, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt hm_gt1
      left
      rw [← hm4p]
      exact hqmod
    · have hqplus : ZEq q (RPow d z (q + 1)) ROne := by
        have hmul := RMul_eq (d := d) hFzi (ZEq_refl q z)
        have hL : RMul d (RPow d z q) z = RPow d z (q + 1) := by
          rw [RPow_succ]
        have hR : RMul d zi z = ROne := by
          rw [RMul_comm]
          exact hzinv
        rw [hL, hR] at hmul
        exact hmul
      have hmdvd_qp1 : m ∣ q + 1 := minimal_order_dvd hzinv hmpos hmpow hmin (q + 1) hqplus
      rcases hmdvd_qp1 with ⟨t, ht⟩
      have htpos : 0 < t := by
        by_cases h0 : t = 0
        · rw [h0, Nat.mul_zero] at ht
          omega
        · omega
      have hqeq : q = m * (t - 1) + (m - 1) := by
        have htm : t = (t - 1) + 1 := by omega
        rw [htm] at ht
        have hmul : m * ((t - 1) + 1) = m * (t - 1) + m := by rw [Nat.mul_add, Nat.mul_one]
        rw [hmul] at ht
        omega
      right
      rw [← hm4p]
      rw [hqeq, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega : m - 1 < m)




-- ==== cube-kernel consequences of the prime-factor law ====
--
-- These results are conditional on a prime-factor law for `chebW p y`:
-- every prime divisor `q ≠ p` of `chebW p y` is `±1 mod 4p`.
-- They are designed to be appended inside the `ChebyshevCompositeWpTheory` namespace.

/-- Product of two residues `±1 mod m` is again `±1 mod m` (`m ≥ 2`). -/
theorem cube_mul_mod_residue_neg_one {m a b : Nat} (hm : 2 ≤ m)
    (ha : a % m = 1 ∨ a % m = m - 1)
    (hb : b % m = 1 ∨ b % m = m - 1) :
    (a * b) % m = 1 ∨ (a * b) % m = m - 1 := by
  rw [Nat.mul_mod]
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [ha, hb, Nat.one_mul]
    exact Or.inl (Nat.mod_eq_of_lt (by omega))
  · rw [ha, hb, Nat.one_mul]
    exact Or.inr (Nat.mod_eq_of_lt (by omega))
  · rw [ha, hb, Nat.mul_one]
    exact Or.inr (Nat.mod_eq_of_lt (by omega))
  · rw [ha, hb]
    left
    have hs : m = (m - 1) + 1 := by omega
    have hmul : m * (m - 1) = (m - 1) * (m - 1) + (m - 1) := by
      have h2 := congrArg (fun x => x * (m - 1)) hs
      rw [Nat.add_mul, Nat.one_mul] at h2
      exact h2
    have hcalc : (m - 1) * (m - 1) + m = m * (m - 1) + 1 := by
      rw [hmul]
      omega
    have h1 : ((m - 1) * (m - 1) + m) % m = (m - 1) * (m - 1) % m := by
      rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
    have h2 : (m * (m - 1) + 1) % m = 1 := by
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [← h1, hcalc, h2]

/-- If every prime factor of `n` is `±1 mod m` (`m ≥ 2`), then so is `n`. -/
theorem cube_prime_factors_mod {m n : Nat} (hm : 2 ≤ m) (hn : 0 < n)
    (h : ∀ q : Nat, IsPrime q → q ∣ n → q % m = 1 ∨ q % m = m - 1) :
    n % m = 1 ∨ n % m = m - 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      left
      exact Nat.mod_eq_of_lt (by omega)
    · have hn2 : 2 ≤ n := by omega
      rcases exists_prime_dvd hn2 with ⟨p, hp, hpd⟩
      have hp2 : 2 ≤ p := hp.1
      have hpgt1 : 1 < p := Nat.lt_of_succ_le hp2
      have hdecomp : n = p * (n / p) := (Nat.mul_div_cancel' hpd).symm
      have hrest_pos : 0 < n / p := by
        by_cases h0 : n / p = 0
        · rw [hdecomp, h0] at hn
          omega
        · exact Nat.pos_of_ne_zero h0
      have hrest_lt : n / p < n := by
        calc
          n / p = (n / p) * 1 := (Nat.mul_one (n / p)).symm
          _ < (n / p) * p := Nat.mul_lt_mul_of_pos_left hpgt1 hrest_pos
          _ = p * (n / p) := Nat.mul_comm (n / p) p
          _ = n := hdecomp.symm
      have hrest_prop : ∀ q : Nat, IsPrime q → q ∣ n / p → q % m = 1 ∨ q % m = m - 1 := by
        intro q hq hqd
        apply h q hq
        rw [hdecomp]
        rcases hqd with ⟨k, hk⟩
        refine ⟨p * k, ?_⟩
        rw [hk]
        exact Nat.mul_left_comm p q k
      have hrest := ih (n / p) hrest_lt hrest_pos hrest_prop
      have hpmod := h p hp hpd
      have hmulres : (p * (n / p)) % m = 1 ∨ (p * (n / p)) % m = m - 1 :=
        cube_mul_mod_residue_neg_one hm hpmod hrest
      rw [hdecomp]
      exact hmulres

/-- Integer squares are `0`, `1` or `4` modulo `8`. -/
theorem cube_sq_mod8_cases (u : Int) : u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 1 ∨ u ^ 2 % 8 = 4 := by
  have hsq : u ^ 2 = u * u := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hsq' : (u % 8) ^ 2 = (u % 8) * (u % 8) := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hmod : u ^ 2 % 8 = (u % 8) ^ 2 % 8 := by
    calc
      u ^ 2 % 8 = (u * u) % 8 := by rw [hsq]
      _ = (u % 8) * (u % 8) % 8 := Int.mul_emod u u 8
      _ = (u % 8) ^ 2 % 8 := by rw [hsq']
  have h0 : 0 ≤ u % 8 := Int.emod_nonneg u (by decide)
  have hlt : u % 8 < 8 := Int.emod_lt_of_pos u (by decide)
  have hcases : u % 8 = 0 ∨ u % 8 = 1 ∨ u % 8 = 2 ∨ u % 8 = 3 ∨
      u % 8 = 4 ∨ u % 8 = 5 ∨ u % 8 = 6 ∨ u % 8 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;> rw [hmod, h] <;> decide

/-- For odd `u`, `u * u ≡ 1 (mod 8)`. -/
theorem cube_odd_sq_mod8 (u : Int) (hu : u % 2 = 1) : (u * u) % 8 = 1 := by
  let q := u / 8
  let r := u % 8
  have hq : u = 8 * q + r := by have := Int.emod_add_mul_ediv u 8; omega
  have hr_range : 0 ≤ r ∧ r < 8 := ⟨Int.emod_nonneg u (by decide), Int.emod_lt_of_pos u (by decide)⟩
  have hr_odd : r % 2 = 1 := by
    have : u % 2 = r % 2 := by
      rw [hq]; have : 8 * q + r = 2 * (4 * q) + r := by grind
      rw [this, Int.mul_add_emod_self_left]
    omega
  have hmod : (u * u) % 8 = (r * r) % 8 := by
    have : u * u = 8 * (8 * q * q + 2 * q * r) + r * r := by rw [hq]; grind
    rw [this, Int.mul_add_emod_self_left]
  rw [hmod]
  have : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

/-- For odd `v`, `v ^ 3 ≡ v (mod 8)`. -/
theorem cube_cube_mod8_of_odd (v : Int) (hv : v % 2 = 1) : (v ^ 3) % 8 = v % 8 := by
  have hsq := cube_odd_sq_mod8 v hv
  have hv3 : v ^ 3 = (v * v) * v := by simp [Int.pow_succ, Int.pow_zero]
  rw [hv3]
  have h1 := Int.emod_add_mul_ediv (v * v) 8
  rw [hsq] at h1
  let q := (v * v) / 8
  have hvv : v * v = 8 * q + 1 := by omega
  have : (v * v) * v = 8 * (q * v) + v := by rw [hvv]; grind
  rw [this, Int.mul_add_emod_self_left]

/-- If `u ^ 2 * v ^ 3 ≡ r (mod 8)` with `r ∈ {1, 5}`, then `v ≡ r (mod 8)`. -/
theorem cube_v_mod8_of_prod {u v r : Int} (hr : r = 1 ∨ r = 5)
    (h : (u ^ 2 * v ^ 3) % 8 = r) : v % 8 = r := by
  have hvodd : v % 2 = 1 := by
    have h0 : 0 ≤ v % 2 := Int.emod_nonneg v (by decide)
    have hlt : v % 2 < 2 := Int.emod_lt_of_pos v (by decide)
    by_cases heven : v % 2 = 0
    · exfalso
      have hv2 : v = 2 * (v / 2) := by
        have hh := Int.emod_add_mul_ediv v 2
        rw [heven] at hh
        omega
      have hv3 : v ^ 3 = 8 * (v / 2) ^ 3 := by
        rw [hv2, Int.mul_pow]
        simp [Int.pow_succ]
      have hzero : (u ^ 2 * v ^ 3) % 8 = 0 := by
        rw [hv3]
        have hre : u ^ 2 * (8 * (v / 2) ^ 3) = 8 * (u ^ 2 * (v / 2) ^ 3) := by grind
        rw [hre]
        exact Int.mul_emod_right 8 _
      rw [h] at hzero
      rcases hr with rfl | rfl <;> omega
    · omega
  have hprod' : (u ^ 2 % 8 * (v % 8)) % 8 = r := by
    have h1 := h
    rw [Int.mul_emod, cube_cube_mod8_of_odd v hvodd] at h1
    exact h1
  have h0 : 0 ≤ v % 8 := Int.emod_nonneg v (by decide)
  have hlt : v % 8 < 8 := Int.emod_lt_of_pos v (by decide)
  rcases cube_sq_mod8_cases u with hu | hu | hu
  · rw [hu, Int.zero_mul, Int.zero_emod] at hprod'
    rcases hr with rfl | rfl <;> omega
  · rw [hu, Int.one_mul, Int.emod_eq_of_lt h0 hlt] at hprod'
    exact hprod'
  · rw [hu] at hprod'
    rcases hr with rfl | rfl <;> omega

/-- Integer form of `mod_8p_of_mod8_mod4p_odd`: if `n ≡ 1 (mod 8)` and
`n ≡ 1 (mod 4p)` with `p` odd, then `n ≡ 1 (mod 8p)`. -/
theorem mod_8p_int_of_mod8_mod4p_odd {p : Nat} (hp : p % 2 = 1) {n : Int}
    (h8 : n % 8 = 1) (h4p : n % (4 * p) = 1) : n % (8 * p) = 1 := by
  have hm8 : (0 : Int) < 8 * (p : Int) := by omega
  let r := n % (8 * (p : Int))
  have hrlt : r < 8 * (p : Int) := Int.emod_lt_of_pos n hm8
  have hr8 : r % 8 = 1 := by
    have hd : (8 : Int) ∣ 8 * (p : Int) := ⟨(p : Int), by grind⟩
    have h := Int.emod_emod_of_dvd n hd
    rw [h8] at h
    exact h
  have hr4p : r % (4 * (p : Int)) = 1 := by
    have hd : (4 * (p : Int)) ∣ 8 * (p : Int) := ⟨2, by grind⟩
    have h := Int.emod_emod_of_dvd n hd
    rw [h4p] at h
    exact h
  let t := r / (4 * (p : Int))
  have hdecomp : r = 4 * (p : Int) * t + 1 := by
    have h := Int.emod_add_mul_ediv r (4 * (p : Int))
    rw [hr4p] at h
    change 1 + 4 * (p : Int) * t = r at h
    omega
  have ht0 : 0 ≤ t := by
    have hr0 : 0 ≤ r := Int.emod_nonneg n (by omega)
    have h4p0 : (0 : Int) ≤ 4 * (p : Int) := by omega
    exact Int.ediv_nonneg hr0 h4p0
  have htlt : t < 2 := by
    have hlt : 4 * (p : Int) * t + 1 < 8 * (p : Int) := by
      rw [← hdecomp]
      exact hrlt
    have h2 : 8 * (p : Int) = 4 * (p : Int) * 2 := by grind
    rw [h2] at hlt
    have hlt3 : 4 * (p : Int) * t < 4 * (p : Int) * 2 := by omega
    exact Int.lt_of_mul_lt_mul_left hlt3 (by omega : (0 : Int) ≤ 4 * (p : Int))
  have ht : t = 0 ∨ t = 1 := by omega
  rcases ht with ht | ht
  · have hr1 : r = 1 := by rw [hdecomp, ht]; grind
    show n % (8 * (p : Int)) = 1
    exact hr1
  · have hr5 : r % 8 = 5 := by
      rw [hdecomp, ht]
      omega
    omega

/-- If every prime divisor of `v` is `±1 mod 4p`, then `v ≡ ±1 (mod 4p)`. -/
theorem int_mod4p_of_prime_factors {p : Nat} (hp : IsPrime p) {v : Int} (hv : 0 < v)
    (hfac : ∀ q : Nat, IsPrime q → (q : Int) ∣ v → q % (4 * p) = 1 ∨ q % (4 * p) = 4 * p - 1) :
    v % (4 * p) = 1 ∨ v % (4 * p) = 4 * p - 1 := by
  have hvcast : (v.toNat : Int) = v := Int.toNat_of_nonneg (by omega)
  have hfac_nat : ∀ q : Nat, IsPrime q → q ∣ v.toNat →
      q % (4 * p) = 1 ∨ q % (4 * p) = 4 * p - 1 := by
    intro q hq hqv
    apply hfac q hq
    have h1 : (q : Int) ∣ (v.toNat : Int) := Int.ofNat_dvd.mpr hqv
    rwa [hvcast] at h1
  have hm : 2 ≤ 4 * p := by have := hp.1; omega
  have hn : 0 < v.toNat := by omega
  have hres := cube_prime_factors_mod hm hn hfac_nat
  have h4 : ((4 * p : Nat) : Int) = 4 * (p : Int) := by rw [Int.natCast_mul]; rfl
  have h4m : ((4 * p - 1 : Nat) : Int) = 4 * (p : Int) - 1 := by
    have hle : (1 : Nat) ≤ 4 * p := by have := hp.1; omega
    rw [Int.natCast_sub hle, h4]
    rfl
  rcases hres with h | h
  · left
    have hm' : ((v.toNat % (4 * p) : Nat) : Int) = (1 : Int) := by rw [h]; rfl
    rw [Int.natCast_emod, hvcast, h4] at hm'
    exact hm'
  · right
    have hm' : ((v.toNat % (4 * p) : Nat) : Int) = ((4 * p - 1 : Nat) : Int) := by rw [h]
    rw [Int.natCast_emod, hvcast, h4, h4m] at hm'
    exact hm'

/-- Conditional cube kernel, prime-factor form:
if `W_p(y) = u² v³` and every prime divisor `q ≠ p` of `W_p(y)` is `±1 mod 4p`,
then every prime divisor of `v` is `±1 mod 4p`. -/
theorem chebW_cube_kernel_prime_law_of_factor_law {p : Nat} (hp : IsPrime p)
    (hpodd : p % 2 = 1) {y u v : Int} (hv : 0 < v) (hpy : ¬ (p : Int) ∣ y)
    (hprime : ∀ q : Nat, IsPrime q → q ≠ p → (q : Int) ∣ chebW p y →
      q % (4 * p) = 1 ∨ q % (4 * p) = 4 * p - 1)
    (heq : chebW p y = u ^ 2 * v ^ 3) :
    ∀ q : Nat, IsPrime q → (q : Int) ∣ v → q % (4 * p) = 1 ∨ q % (4 * p) = 4 * p - 1 := by
  -- `hv` is part of the public kernel statement; the divisor conclusion does not need it.
  have _ : 0 < v := hv
  intro q hq hqv
  have hqv2 : (q : Int) ∣ v ^ 2 := by
    have h : v ^ 2 = v * v := by rw [Int.pow_succ, Int.pow_one]
    rw [h]
    exact Int.dvd_mul_of_dvd_left hqv
  have hqv3 : (q : Int) ∣ v ^ 3 := by
    have h : v ^ 3 = v ^ 2 * v := by rw [Int.pow_succ]
    rw [h]
    exact Int.dvd_mul_of_dvd_left hqv2
  have hqu2v3 : (q : Int) ∣ u ^ 2 * v ^ 3 := Int.dvd_mul_of_dvd_right hqv3
  have hqW : (q : Int) ∣ chebW p y := by rw [heq]; exact hqu2v3
  have hqp : q ≠ p := by
    intro hqp
    rw [hqp] at hqW
    exact hpy ((chebW_p_dvd_iff hp hpodd y).mp hqW)
  exact hprime q hq hqp hqW

/-- Conditional cube kernel in the `p ≡ ±1 (mod 8)` branch:
`v ≡ 1 (mod 8)`, `v ≡ 1 (mod 8p)`, and `v = 1` or `v ≥ 8p + 1`. -/
theorem chebW_cube_kernel_mod8p_of_mod8_17_of_factor_law {p : Nat} (hp : IsPrime p)
    (hpodd : p % 2 = 1) (hp8 : p % 8 = 1 ∨ p % 8 = 7) {y u v : Int}
    (hv : 0 < v) (hpy : ¬ (p : Int) ∣ y)
    (hprime : ∀ q : Nat, IsPrime q → q ≠ p → (q : Int) ∣ chebW p y →
      q % (4 * p) = 1 ∨ q % (4 * p) = 4 * p - 1)
    (heq : chebW p y = u ^ 2 * v ^ 3) :
    v % 8 = 1 ∧ v % (8 * p) = 1 ∧ (v = 1 ∨ 8 * p + 1 ≤ v) := by
  have hW8 : chebW p y % 8 = 1 := chebW_mod8_of_mod8_17 hp hp8 y
  have hprod : (u ^ 2 * v ^ 3) % 8 = 1 := by rw [← heq]; exact hW8
  have hv8 : v % 8 = 1 := cube_v_mod8_of_prod (Or.inl rfl) hprod
  have hfac := chebW_cube_kernel_prime_law_of_factor_law hp hpodd hv hpy hprime heq
  have h4p_cases := int_mod4p_of_prime_factors hp hv hfac
  have h4p : v % (4 * p) = 1 := by
    rcases h4p_cases with h | h
    · exact h
    · exfalso
      have hv4 : v % 4 = 1 := by
        have hd : (4 : Int) ∣ 8 := ⟨2, by grind⟩
        have hh := Int.emod_emod_of_dvd v hd
        rw [hv8] at hh
        omega
      have hd : (4 : Int) ∣ 4 * (p : Int) := ⟨(p : Int), by grind⟩
      have hh := Int.emod_emod_of_dvd v hd
      rw [h] at hh
      have h3 : (4 * (p : Int) - 1) % 4 = 3 := by omega
      omega
  have hv8p : v % (8 * p) = 1 := mod_8p_int_of_mod8_mod4p_odd hpodd hv8 h4p
  let t := v / (8 * (p : Int))
  have hv_eq : v = 8 * (p : Int) * t + 1 := by
    have hh := Int.emod_add_mul_ediv v (8 * (p : Int))
    rw [hv8p] at hh
    change 1 + 8 * (p : Int) * t = v at hh
    omega
  refine ⟨hv8, hv8p, ?_⟩
  by_cases ht : t = 0
  · left
    rw [hv_eq, ht]
    simp
  · right
    have ht1 : (1 : Int) ≤ t := by
      have ht0 : 0 ≤ t := Int.ediv_nonneg (by omega : (0 : Int) ≤ v)
        (by omega : (0 : Int) ≤ 8 * (p : Int))
      omega
    have hmul : 8 * (p : Int) ≤ 8 * (p : Int) * t := by
      have h1 : 8 * (p : Int) * 1 ≤ 8 * (p : Int) * t :=
        Int.mul_le_mul_of_nonneg_left ht1 (by omega : (0 : Int) ≤ 8 * (p : Int))
      simpa using h1
    omega

/-- Conditional cube kernel in the `p ≡ 3, 5 (mod 8)` even-`y` branch:
`v ≡ 5 (mod 8)` and `v ≥ 4p - 1`. -/
theorem chebW_even_cube_kernel_lower_bound_of_mod8_35_of_factor_law {p : Nat} (hp : IsPrime p)
    (hpodd : p % 2 = 1) (hp8 : p % 8 = 3 ∨ p % 8 = 5) {y u v : Int} (hy : y % 2 = 0)
    (hv : 0 < v) (hpy : ¬ (p : Int) ∣ y)
    (hprime : ∀ q : Nat, IsPrime q → q ≠ p → (q : Int) ∣ chebW p y →
      q % (4 * p) = 1 ∨ q % (4 * p) = 4 * p - 1)
    (heq : chebW p y = u ^ 2 * v ^ 3) :
    v % 8 = 5 ∧ 4 * (p : Int) - 1 ≤ v := by
  have hW8 : chebW p y % 8 = 5 := chebW_even_mod8_of_mod8_35 hp hp8 hy
  have hprod : (u ^ 2 * v ^ 3) % 8 = 5 := by rw [← heq]; exact hW8
  have hv8 : v % 8 = 5 := cube_v_mod8_of_prod (Or.inr rfl) hprod
  have hfac := chebW_cube_kernel_prime_law_of_factor_law hp hpodd hv hpy hprime heq
  have h4p_cases := int_mod4p_of_prime_factors hp hv hfac
  have h4p : v % (4 * p) = 1 := by
    rcases h4p_cases with h | h
    · exact h
    · exfalso
      have hv4 : v % 4 = 1 := by
        have hd : (4 : Int) ∣ 8 := ⟨2, by grind⟩
        have hh := Int.emod_emod_of_dvd v hd
        rw [hv8] at hh
        omega
      have hd : (4 : Int) ∣ 4 * (p : Int) := ⟨(p : Int), by grind⟩
      have hh := Int.emod_emod_of_dvd v hd
      rw [h] at hh
      have h3 : (4 * (p : Int) - 1) % 4 = 3 := by omega
      omega
  let t := v / (4 * (p : Int))
  have hv_eq : v = 4 * (p : Int) * t + 1 := by
    have hh := Int.emod_add_mul_ediv v (4 * (p : Int))
    rw [h4p] at hh
    change 1 + 4 * (p : Int) * t = v at hh
    omega
  have htne : t ≠ 0 := by
    intro ht
    have hv1 : v = 1 := by rw [hv_eq, ht]; simp
    rw [hv1] at hv8
    omega
  have ht1 : (1 : Int) ≤ t := by
    have ht0 : 0 ≤ t := Int.ediv_nonneg (by omega : (0 : Int) ≤ v)
      (by omega : (0 : Int) ≤ 4 * (p : Int))
    omega
  have hmul : 4 * (p : Int) ≤ 4 * (p : Int) * t := by
    have h1 : 4 * (p : Int) * 1 ≤ 4 * (p : Int) * t :=
      Int.mul_le_mul_of_nonneg_left ht1 (by omega : (0 : Int) ≤ 4 * (p : Int))
    simpa using h1
  refine ⟨hv8, ?_⟩
  omega

-- ==== unconditional cube-kernel consequences (using the proved prime-factor law) ====

/-- Cube-kernel prime-factor law: if `chebW p y = u² v³` with `v > 0` and `p ∤ y`,
then every prime divisor of `v` is `±1 (mod 4p)`. -/
theorem chebW_cube_kernel_prime_law {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1)
    {y u v : Int} (hv : 0 < v) (hpy : ¬ (p : Int) ∣ y)
    (heq : chebW p y = u ^ 2 * v ^ 3) :
    ∀ q : Nat, IsPrime q → (q : Int) ∣ v →
      q % (4 * p) = 1 ∨ q % (4 * p) = 4 * p - 1 :=
  chebW_cube_kernel_prime_law_of_factor_law hp hpodd hv hpy
    (fun q hq hqp hqW => chebW_prime_factor_mod4p (q := q) hp hpodd hq hqp hqW) heq

/-- In the `p ≡ 1, 7 (mod 8)` branch, `v ≡ 1 (mod 8p)`, so `v = 1` or `v ≥ 8p + 1`. -/
theorem chebW_cube_kernel_mod8p_of_mod8_17 {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1)
    (hp8 : p % 8 = 1 ∨ p % 8 = 7) {y u v : Int} (hv : 0 < v) (hpy : ¬ (p : Int) ∣ y)
    (heq : chebW p y = u ^ 2 * v ^ 3) :
    v % 8 = 1 ∧ v % (8 * p) = 1 ∧ (v = 1 ∨ 8 * p + 1 ≤ v) :=
  chebW_cube_kernel_mod8p_of_mod8_17_of_factor_law hp hpodd hp8 hv hpy
    (fun q hq hqp hqW => chebW_prime_factor_mod4p (q := q) hp hpodd hq hqp hqW) heq

/-- In the `p ≡ 3, 5 (mod 8)` even-`y` branch, `v ≡ 5 (mod 8)` and `v ≥ 4p - 1`. -/
theorem chebW_even_cube_kernel_lower_bound_of_mod8_35 {p : Nat} (hp : IsPrime p)
    (hpodd : p % 2 = 1) (hp8 : p % 8 = 3 ∨ p % 8 = 5) {y u v : Int} (hy : y % 2 = 0)
    (hv : 0 < v) (hpy : ¬ (p : Int) ∣ y) (heq : chebW p y = u ^ 2 * v ^ 3) :
    v % 8 = 5 ∧ 4 * (p : Int) - 1 ≤ v :=
  chebW_even_cube_kernel_lower_bound_of_mod8_35_of_factor_law hp hpodd hp8 hy hv hpy
    (fun q hq hqp hqW => chebW_prime_factor_mod4p (q := q) hp hpodd hq hqp hqW) heq

-- ==== Entry 062: composite outer-index theory ====

/-! ### Composition of Chebyshev polynomials (restated from Entry 056) -/

theorem chebT_add_sub (a : Int) :
    ∀ n m : Nat, m ≤ n →
      chebT (n + m) a + chebT (n - m) a = 2 * chebT n a * chebT m a := by
  intro n m
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    intro hle
    match m with
    | 0 => simp [chebT]; omega
    | 1 =>
      cases n with
      | zero => omega
      | succ n' =>
        have h1 : chebT (n' + 2) a = 2 * a * chebT (n' + 1) a - chebT n' a := rfl
        have h2 : n' + 1 + 1 = n' + 2 := by omega
        have h3 : n' + 1 - 1 = n' := by omega
        rw [h2, h3]; simp only [chebT]; grind
    | m' + 2 =>
      have hrec : chebT (m' + 2) a = 2 * a * chebT (m' + 1) a - chebT m' a := rfl
      have h1 := ih (m' + 1) (by omega) (n + 1) (by omega)
      have h2 := ih (m' + 1) (by omega) (n - 1) (by omega)
      have h3 := ih m' (by omega) n (by omega)
      have hn1 : chebT (n + 1) a + chebT (n - 1) a = 2 * chebT n a * chebT 1 a :=
        ih 1 (by omega) n (by omega)
      have he1 : (n + 1) + (m' + 1) = n + (m' + 2) := by omega
      have he2 : (n + 1) - (m' + 1) = n - m' := by omega
      have he3 : (n - 1) + (m' + 1) = n + m' := by omega
      have he4 : (n - 1) - (m' + 1) = n - (m' + 2) := by omega
      rw [he1, he2] at h1
      rw [he3, he4] at h2
      have hT1 : chebT 1 a = a := rfl
      rw [hT1] at hn1
      rw [hrec]; grind

theorem chebT_mul_compose (a : Int) (r : Nat) :
    ∀ q : Nat, chebT (q * r) a = chebT q (chebT r a)
  | 0 => by simp [chebT]
  | 1 => by simp [chebT]
  | q + 2 => by
    have ih1 := chebT_mul_compose a r (q + 1)
    have ih0 := chebT_mul_compose a r q
    have hadd := chebT_add_sub a ((q + 1) * r) r (by
      have : (q + 1) * r = q * r + r := Nat.succ_mul q r
      omega)
    have h1 : (q + 1) * r + r = (q + 2) * r := by
      rw [Nat.succ_mul (q + 1) r]
    have h2 : (q + 1) * r - r = q * r := by
      rw [Nat.succ_mul q r, Nat.add_sub_cancel]
    rw [h1, h2] at hadd
    simp only [chebT]
    rw [← ih1, ← ih0]
    grind

/-- The `k`-index composite factorization `W_{(2k+1)(2l+1)} = W_{2k+1}(T_{2l+1}) * W_{2l+1}`. -/
theorem chebWk_mul (k l : Nat) (y : Int) :
    chebWk (2 * k * l + k + l) y =
      chebWk k (chebT (2 * l + 1) y) * chebWk l y := by
  have hidx : (2 * k + 1) * (2 * l + 1) = 2 * (2 * k * l + k + l) + 1 := by
    grind
  have hTleft : chebT ((2 * k + 1) * (2 * l + 1)) y =
      y * chebWk (2 * k * l + k + l) y := by
    rw [hidx]
    exact chebT_odd (2 * k * l + k + l) y
  have hTmid : chebT ((2 * k + 1) * (2 * l + 1)) y =
      chebT (2 * k + 1) (chebT (2 * l + 1) y) :=
    chebT_mul_compose y (2 * l + 1) (2 * k + 1)
  have hTright : chebT (2 * k + 1) (chebT (2 * l + 1) y) =
      chebT (2 * l + 1) y * chebWk k (chebT (2 * l + 1) y) :=
    chebT_odd k (chebT (2 * l + 1) y)
  have hTb : chebT (2 * l + 1) y = y * chebWk l y :=
    chebT_odd l y
  have heq : y * chebWk (2 * k * l + k + l) y =
      y * (chebWk k (chebT (2 * l + 1) y) * chebWk l y) := by
    rw [← hTleft, hTmid, hTright, hTb]
    grind
  by_cases hy : y = 0
  · subst y
    have hT0 : chebT (2 * l + 1) 0 = 0 := by
      rw [chebT_odd]
      simp
    rw [hT0, chebWk_zero (2 * k * l + k + l), chebWk_zero k, chebWk_zero l]
    have hcast : 2 * ((2 * k * l + k + l : Nat) : Int) + 1 =
        ((2 * k + 1 : Nat) : Int) * ((2 * l + 1 : Nat) : Int) := by
      exact_mod_cast (show 2 * (2 * k * l + k + l) + 1 = (2 * k + 1) * (2 * l + 1) by grind)
    have hsign : altSign (2 * k * l + k + l) = altSign k * altSign l := by
      unfold altSign
      have hk := Nat.mod_lt k (by decide : 0 < 2)
      have hl := Nat.mod_lt l (by decide : 0 < 2)
      by_cases hk0 : k % 2 = 0 <;> by_cases hl0 : l % 2 = 0 <;>
        simp [hk0, hl0, Nat.add_mod, Nat.mul_mod] <;> omega
    rw [hsign, hcast]
    push_cast
    grind
  · exact Int.eq_of_mul_eq_mul_left hy heq

/-- Prime-index composite factorization for odd `p, m`. -/
theorem chebW_mul_odd (p m : Nat) (hp : p % 2 = 1) (hm : m % 2 = 1) (y : Int) :
    chebW (p * m) y = chebW p (chebT m y) * chebW m y := by
  let k : Nat := (p - 1) / 2
  let l : Nat := (m - 1) / 2
  have hp_eq : p = 2 * k + 1 := by omega
  have hm_eq : m = 2 * l + 1 := by omega
  have hpm_eq : p * m = 2 * (2 * k * l + k + l) + 1 := by
    rw [hp_eq, hm_eq]; grind
  have hhalf : (p * m - 1) / 2 = 2 * k * l + k + l := by omega
  have hhalfp : (p - 1) / 2 = k := rfl
  have hhalfm : (m - 1) / 2 = l := rfl
  simp only [chebW, hhalf, hhalfp, hhalfm]
  rw [chebWk_mul k l y, ← hm_eq]

/-- Even input and odd outer index force an even inner Chebyshev argument. -/
theorem chebT_odd_even {m : Nat} {y : Int} (hm : m % 2 = 1) (hy : y % 2 = 0) :
    chebT m y % 2 = 0 := by
  have hm_eq : m = 2 * ((m - 1) / 2) + 1 := by omega
  rw [hm_eq, chebT_odd]
  rw [Int.mul_emod, hy]
  simp

/-- Outer prime-factor law for composite odd indices. -/
theorem chebW_composite_outer_prime_factor_mod4p {p m : Nat} (hp : IsPrime p)
    (hpm : p % 2 = 1) (_hm : 0 < m) (_hmm : m % 2 = 1) (y : Int)
    {q : Nat} (hq : IsPrime q) (hqp : q ≠ p)
    (hdvd : (q : Int) ∣ chebW p (chebT m y)) :
    q % (4 * p) = 1 ∨ q % (4 * p) = 4 * p - 1 :=
  chebW_prime_factor_mod4p hp hpm hq hqp hdvd

/-- Exact `p`-adic valuation one for the outer factor at a composite argument. -/
theorem chebW_composite_outer_exact_vp_one {p m : Nat} (hp : IsPrime p)
    (hpm : p % 2 = 1) (y : Int) (hpT : (p : Int) ∣ chebT m y) :
    (p : Int) ∣ chebW p (chebT m y) ∧
      ¬ (p : Int) ^ 2 ∣ chebW p (chebT m y) :=
  chebW_exact_vp_one hp hpm hpT

/-- In the `p = 3, 5 (mod 8)` branch the composite outer factor is `5 (mod 8)`. -/
theorem chebW_composite_even_mod8 {p m : Nat} (hp : IsPrime p)
    (_hpm : p % 2 = 1) (hmm : m % 2 = 1) (hp8 : p % 8 = 3 ∨ p % 8 = 5)
    {y : Int} (hy : y % 2 = 0) :
    chebW p (chebT m y) % 8 = 5 :=
  chebW_even_mod8_of_mod8_35 hp hp8 (chebT_odd_even hmm hy)

/-- Cube-kernel lock for the composite outer factor in the even `y`, `p = 3, 5 (mod 8)` branch. -/
theorem chebW_composite_cube_kernel_lower_bound {p m : Nat} (hp : IsPrime p)
    (hpm : p % 2 = 1) (hmm : m % 2 = 1) (hp8 : p % 8 = 3 ∨ p % 8 = 5)
    {y u v : Int} (hy : y % 2 = 0) (hv : 0 < v)
    (hpT : ¬ (p : Int) ∣ chebT m y)
    (heq : chebW p (chebT m y) = u ^ 2 * v ^ 3) :
    v % 8 = 5 ∧ 4 * (p : Int) - 1 ≤ v :=
  chebW_even_cube_kernel_lower_bound_of_mod8_35 hp hpm hp8
    (chebT_odd_even hmm hy) hv hpT heq

/-- A prime power dividing `y * w` with `p ∤ y` divides `w`. -/
theorem prime_pow_dvd_of_dvd_mul_right {p : Nat} (hp : IsPrime p)
    {y w : Int} (hpy : ¬ (p : Int) ∣ y) :
    ∀ n : Nat, (p : Int) ^ n ∣ y * w → (p : Int) ^ n ∣ w := by
  intro n
  induction n generalizing w with
  | zero =>
      intro _
      exact ⟨w, by simp⟩
  | succ n ih =>
      intro h
      have hp2 : 2 ≤ p := hp.1
      have hpne : (p : Int) ≠ 0 := by omega
      have hpow : (p : Int) ^ (n + 1) = (p : Int) * (p : Int) ^ n := by
        rw [Int.pow_succ (p : Int) n, Int.mul_comm]
      have hpdiv : (p : Int) ∣ (p : Int) ^ (n + 1) := by
        rw [hpow]
        exact ⟨(p : Int) ^ n, by grind⟩
      have hpyw : (p : Int) ∣ y * w := Int.dvd_trans hpdiv h
      rcases prime_dvd_mul_int hp hpyw with hpy' | hpw
      · exact absurd hpy' hpy
      · rcases hpw with ⟨w', hw'⟩
        have h1 : (p : Int) * (p : Int) ^ n ∣ y * ((p : Int) * w') := by
          rw [← hw', ← hpow]
          exact h
        have h2 : (p : Int) * (p : Int) ^ n ∣ (p : Int) * (y * w') := by
          have heq : (p : Int) * (y * w') = y * ((p : Int) * w') := by grind
          rw [heq]
          exact h1
        have h3 : (p : Int) ^ n ∣ y * w' := (Int.mul_dvd_mul_iff_left hpne).mp h2
        have h4 : (p : Int) ^ n ∣ w' := ih h3
        rcases h4 with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [hw', hc, hpow]
        grind

/-- If `p ∤ y` and `T_p(y)` is powerful, then `W_p(y)` is powerful. -/
theorem chebT_powerful_implies_chebW_powerful {p : Nat} (hp : IsPrime p)
    (hpodd : p % 2 = 1) {y : Int} (hpy : ¬ (p : Int) ∣ y)
    (hpow : Powerful (chebT p y)) : Powerful (chebW p y) := by
  intro q hq hqW
  have hqT : (q : Int) ∣ chebT p y := by
    rw [chebT_mul_chebW hpodd y]
    exact Int.dvd_mul_of_dvd_right hqW
  have hq2T := hpow q hq hqT
  have hqy : ¬ (q : Int) ∣ y := by
    intro hqy
    have hqg : q ∣ (chebW p y).gcd y := Int.dvd_gcd hqW hqy
    have hqpn : q ∣ p := Nat.dvd_trans hqg (chebW_gcd_y hpodd y)
    have hqeqp : q = p := eq_of_dvd_prime hq hp hqpn
    apply hpy
    have hqWp : (p : Int) ∣ chebW p y := by
      simpa [hqeqp] using hqW
    exact (chebW_p_dvd_iff hp hpodd y).mp hqWp
  rw [chebT_mul_chebW hpodd y] at hq2T
  exact prime_pow_dvd_of_dvd_mul_right hq hqy 2 hq2T

/-- In the `p = 1, 7 (mod 8)` branch, a powerful middle coefficient has cube kernel
`1` modulo `8p`, hence is either `1` or at least `8p + 1`. -/
theorem chebT_powerful_chebW_cube_kernel_mod8p {p : Nat} (hp : IsPrime p)
    (hpodd : p % 2 = 1) (hp8 : p % 8 = 1 ∨ p % 8 = 7) {y u v : Int}
    (hpy : ¬ (p : Int) ∣ y) (hpow : Powerful (chebT p y))
    (hv : 0 < v) (heq : chebW p y = u ^ 2 * v ^ 3) :
    v % 8 = 1 ∧ v % (8 * p) = 1 ∧ (v = 1 ∨ 8 * p + 1 ≤ v) := by
  have _ := chebT_powerful_implies_chebW_powerful hp hpodd hpy hpow
  exact chebW_cube_kernel_mod8p_of_mod8_17 hp hpodd hp8 hv hpy heq

/-- In the `p = 3, 5 (mod 8)` branch (even `y`), the cube kernel of a powerful
middle coefficient satisfies `v = 5 (mod 8)` and `v ≥ 4p - 1`. -/
theorem chebT_powerful_chebW_cube_kernel_lower_bound {p : Nat} (hp : IsPrime p)
    (hpodd : p % 2 = 1) (hp8 : p % 8 = 3 ∨ p % 8 = 5) {y u v : Int}
    (hy : y % 2 = 0) (hpy : ¬ (p : Int) ∣ y) (hpow : Powerful (chebT p y))
    (hv : 0 < v) (heq : chebW p y = u ^ 2 * v ^ 3) :
    v % 8 = 5 ∧ 4 * (p : Int) - 1 ≤ v := by
  have _ := chebT_powerful_implies_chebW_powerful hp hpodd hpy hpow
  exact chebW_even_cube_kernel_lower_bound_of_mod8_35 hp hpodd hp8 hy hv hpy heq

/-- Exact valuation coupling in the `p ∣ y` branch: if `p ∣ y`, then
`p^(n+1) ∣ T_p(y)` iff `p^n ∣ y` (for `n ≥ 1`), i.e. `v_p(T_p(y)) = v_p(y) + 1`. -/
theorem chebT_p_dvd_power_iff {p : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1)
    {y : Int} (hy : (p : Int) ∣ y) :
    ∀ n : Nat, 1 ≤ n →
      ((p : Int) ^ (n + 1) ∣ chebT p y ↔ (p : Int) ^ n ∣ y) := by
  intro n hn
  have hp2 : 2 ≤ p := hp.1
  have hpne : (p : Int) ≠ 0 := by omega
  have hW := chebW_exact_vp_one hp hpodd hy
  rcases hW.1 with ⟨A, hA⟩
  have hAnot : ¬ (p : Int) ∣ A := by
    intro hAdiv
    apply hW.2
    rcases hAdiv with ⟨B, hB⟩
    refine ⟨B, ?_⟩
    rw [hA, hB]
    have hpp : (p : Int) ^ 2 = (p : Int) * (p : Int) := by
      rw [Int.pow_succ, Int.pow_one]
    rw [hpp]
    grind
  have hTeq : chebT p y = (p : Int) * (y * A) := by
    rw [chebT_mul_chebW hpodd y, hA]
    grind
  have hpow : (p : Int) ^ (n + 1) = (p : Int) * (p : Int) ^ n := by
    rw [Int.pow_succ, Int.mul_comm]
  constructor
  · intro h
    rw [hpow, hTeq] at h
    have h2 : (p : Int) ^ n ∣ y * A := (Int.mul_dvd_mul_iff_left hpne).mp h
    have h2' : (p : Int) ^ n ∣ A * y := by
      rwa [Int.mul_comm]
    exact prime_pow_dvd_of_dvd_mul_right hp hAnot n h2'
  · intro h
    rcases h with ⟨b, hb⟩
    refine ⟨b * A, ?_⟩
    rw [hpow, hTeq, hb]
    grind

-- The Entry 064 main theorems (including the Entry 061 base), self-reporting their axiom footprint.

end ChebyshevCompositeWpTheory

/- ==================== embedded: lean\pure\ChebyshevCompositeSquareReduction.lean ==================== -/
/-
  ChebyshevCompositeSquareReduction.lean
  --------------------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Entry 056: composite odd-index reduction for square values of odd Chebyshev quotients
    `chebW k y = W_{2k+1}(y) = T_{2k+1}(y) / y`   (repository k-index convention).

  Main new results:
  1. `chebW_mul`: for odd indices `2k+1` and `2l+1`,
       W_{(2k+1)(2l+1)}(y) = W_{2k+1}(T_{2l+1}(y)) * W_{2l+1}(y),
     i.e. `chebW (2*k*l + k + l) y = chebW k (chebT (2*l+1) y) * chebW l y`.
  2. `common_dvd_chebW_mul`: any common divisor of the two composite factors
     `W_{2k+1}(T_{2l+1}(y))` and `W_{2l+1}(y)` divides `2k+1`.
  3. `mul_eq_square_gcd_squares`: elementary gcd-square structure for positive integers:
     if `x*y = u^2`, then `x = gcd(x,y) * r^2` and `y = gcd(x,y) * s^2`.
  4. Positivity, parity and mod-8/16 structure of `chebW`.
  5. Composite square reduction: if `|y| >= 2`, `W_{2k+1}(T_{2l+1} y) * W_{2l+1}(y) = u^2`,
     then both factors are the common gcd times squares, and the common gcd divides `2k+1`.
     If additionally that gcd is coprime to `2k+1`, both factors are genuine squares;
     for an odd prime outer index `p = 2k+1` the common squarefree factor is `1` or `p`.
  6. Batch exclusions: for even `y`, `W_k(y)` is `5 mod 8` when `k = 1,2 (mod 4)` and
     is never a square; for odd `y`, `W_k(y) = 1 mod 16`.  In particular, if `p = 2k+1`
     is a prime `3 (mod 4)` and `b = 2l+1` has `b = 3,5 (mod 8)`, then no square value
     `W_{pq}(y)==v^2` exists for even `y`.

  The file is self-contained; the Chebyshev composition and the basic gcd lemma
  are restated from Entry 034 so that this module has no imports.
-/

set_option maxRecDepth 100000

namespace ChebyshevCompositeSquareReduction


def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsPowerfulInt (x : Int) : Prop :=
  ∀ p : Nat, IsPrime p → (p : Int) ∣ x → ((p * p : Nat) : Int) ∣ x

def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, a => a
  | n + 2, a => 2 * a * chebT (n + 1) a - chebT n a

def chebW : Nat → Int → Int
  | 0, _ => 1
  | 1, a => 4 * a * a - 3
  | k + 2, a => (4 * a * a - 2) * chebW (k + 1) a - chebW k a
theorem chebT_step_two (a : Int) (n : Nat) :
    chebT (n + 4) a = (4 * a * a - 2) * chebT (n + 2) a - chebT n a := by
  have h1 : chebT (n + 4) a = 2 * a * chebT (n + 3) a - chebT (n + 2) a := rfl
  have h2 : chebT (n + 3) a = 2 * a * chebT (n + 2) a - chebT (n + 1) a := rfl
  have h3 : chebT (n + 2) a = 2 * a * chebT (n + 1) a - chebT n a := rfl
  grind

theorem chebT_odd_eq_mul_W (a : Int) :
    ∀ k : Nat, chebT (2 * k + 1) a = a * chebW k a
  | 0 => by simp [chebT, chebW]
  | 1 => by
    show chebT 3 a = a * chebW 1 a
    simp only [chebT, chebW]; grind
  | k + 2 => by
    have ih1 := chebT_odd_eq_mul_W a (k + 1)
    have ih0 := chebT_odd_eq_mul_W a k
    have hstep := chebT_step_two a (2 * k + 1)
    have heq4 : 2 * (k + 2) + 1 = (2 * k + 1) + 4 := by omega
    have heq2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [heq4, hstep, ← heq2, ih1, ih0]
    simp only [chebW]; grind
theorem chebW_mod_sq (a : Int) :
    ∀ k : Nat, (a * a) ∣ (chebW k a - (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int))
  | 0 => by
    refine ⟨0, ?_⟩
    simp [chebW]
  | 1 => by
    refine ⟨4, ?_⟩
    simp only [chebW, Int.pow_one]
    grind
  | k + 2 => by
    rcases chebW_mod_sq a (k + 1) with ⟨q1, hq1⟩
    rcases chebW_mod_sq a k with ⟨q0, hq0⟩
    have hw1 : chebW (k + 1) a = a * a * q1 + (-1 : Int) ^ (k + 1) * ((2 * (k + 1) + 1 : Nat) : Int) := by omega
    have hw0 : chebW k a = a * a * q0 + (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int) := by omega
    have hs1 : (-1 : Int) ^ (k + 1) = -((-1 : Int) ^ k) := by rw [Int.pow_succ]; omega
    have hs2 : (-1 : Int) ^ (k + 2) = (-1 : Int) ^ k := by rw [Int.pow_succ, hs1]; omega
    refine ⟨4 * chebW (k + 1) a - 2 * q1 - q0, ?_⟩
    simp only [chebW]
    rw [hs2]
    have hsub : (4 * a * a - 2) * chebW (k + 1) a - chebW k a =
                4 * a * a * chebW (k + 1) a - 2 * chebW (k + 1) a - chebW k a := by grind
    rw [hsub]
    have hlin : 2 * chebW (k + 1) a + chebW k a =
                a * a * (2 * q1 + q0) - (-1 : Int) ^ k * ((2 * (k + 2) + 1 : Nat) : Int) := by
      rw [hw1, hw0, hs1]; grind
    grind
theorem chebT_add_sub (a : Int) :
    ∀ n m : Nat, m ≤ n →
      chebT (n + m) a + chebT (n - m) a = 2 * chebT n a * chebT m a := by
  intro n m
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    intro hle
    match m with
    | 0 => simp [chebT]; omega
    | 1 =>
      cases n with
      | zero => omega
      | succ n' =>
        have h1 : chebT (n' + 2) a = 2 * a * chebT (n' + 1) a - chebT n' a := rfl
        have h2 : n' + 1 + 1 = n' + 2 := by omega
        have h3 : n' + 1 - 1 = n' := by omega
        rw [h2, h3]; simp only [chebT]; grind
    | m' + 2 =>
      have hrec : chebT (m' + 2) a = 2 * a * chebT (m' + 1) a - chebT m' a := rfl
      have h1 := ih (m' + 1) (by omega) (n + 1) (by omega)
      have h2 := ih (m' + 1) (by omega) (n - 1) (by omega)
      have h3 := ih m' (by omega) n (by omega)
      have hn1 : chebT (n + 1) a + chebT (n - 1) a = 2 * chebT n a * chebT 1 a :=
        ih 1 (by omega) n (by omega)
      have he1 : (n + 1) + (m' + 1) = n + (m' + 2) := by omega
      have he2 : (n + 1) - (m' + 1) = n - m' := by omega
      have he3 : (n - 1) + (m' + 1) = n + m' := by omega
      have he4 : (n - 1) - (m' + 1) = n - (m' + 2) := by omega
      rw [he1, he2] at h1
      rw [he3, he4] at h2
      have hT1 : chebT 1 a = a := rfl
      rw [hT1] at hn1
      rw [hrec]; grind

theorem chebT_mul_compose (a : Int) (r : Nat) :
    ∀ q : Nat, chebT (q * r) a = chebT q (chebT r a)
  | 0 => by simp [chebT]
  | 1 => by simp [chebT]
  | q + 2 => by
    have ih1 := chebT_mul_compose a r (q + 1)
    have ih0 := chebT_mul_compose a r q
    have hadd := chebT_add_sub a ((q + 1) * r) r (by
      have : (q + 1) * r = q * r + r := Nat.succ_mul q r
      omega)
    have h1 : (q + 1) * r + r = (q + 2) * r := by
      rw [Nat.succ_mul (q + 1) r]
    have h2 : (q + 1) * r - r = q * r := by
      rw [Nat.succ_mul q r, Nat.add_sub_cancel]
    rw [h1, h2] at hadd
    simp only [chebT]
    rw [← ih1, ← ih0]
    grind

/-! ### 4. Universal Odd-Prime Coprime Splitting of `T_q(y) = y * W_{(q-1)/2}(y)` -/

/-- Any common divisor `d` of `y` and `W_k(y)` divides `2k + 1`. -/
theorem common_dvd_y_chebW_dvd_odd {d y : Int} {k : Nat}
    (h1 : d ∣ y) (h2 : d ∣ chebW k y) : d ∣ ((2 * k + 1 : Nat) : Int) := by
  rcases h1 with ⟨c1, hc1⟩
  rcases h2 with ⟨c2, hc2⟩
  rcases chebW_mod_sq y k with ⟨q, hq⟩
  have hsign : (-1 : Int) ^ k * (-1 : Int) ^ k = 1 := by
    clear hq hc2 hc1 c2 c1 d y
    induction k with
    | zero => decide
    | succ n ih =>
      rw [Int.pow_succ]
      have : (-1 : Int) ^ n * -1 * ((-1 : Int) ^ n * -1) = (-1 : Int) ^ n * (-1 : Int) ^ n := by grind
      rw [this, ih]
  have hval : (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int) = chebW k y - y * y * q := by omega
  have hdiv_signed : d ∣ ((-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := by
    refine ⟨c2 - c1 * y * q, ?_⟩
    rw [hval, hc2, hc1]; grind
  rcases hdiv_signed with ⟨m, hm⟩
  refine ⟨(-1 : Int) ^ k * m, ?_⟩
  have : ((2 * k + 1 : Nat) : Int) = (-1 : Int) ^ k * ((-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := by
    rw [← Int.mul_assoc, hsign, Int.one_mul]
  rw [this, hm]; grind



/-! ### 2. Zero, evenness, and the composite decomposition -/

theorem chebW_zero (k : Nat) :
    chebW k 0 = (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int) := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    match k with
    | 0 => simp [chebW]
    | 1 => simp [chebW]
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      simp only [chebW]
      rw [h1, h0]
      have hs1 : (-1 : Int) ^ (k + 1) = -((-1 : Int) ^ k) := by
        rw [Int.pow_succ]
        grind
      have hs2 : (-1 : Int) ^ (k + 2) = (-1 : Int) ^ k := by
        rw [Int.pow_succ, hs1]
        grind
      rw [hs2, hs1]
      grind

theorem chebW_neg (k : Nat) (y : Int) : chebW k (-y) = chebW k y := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    match k with
    | 0 => rfl
    | 1 => simp [chebW]; grind
    | k + 2 =>
      simp only [chebW]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have h : 4 * (-y) * (-y) - 2 = 4 * y * y - 2 := by grind
      rw [h]

theorem neg_one_pow_two_mul (n : Nat) : (-1 : Int) ^ (2 * n) = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h, Int.pow_add, ih]
    decide

theorem chebW_mul (k l : Nat) (y : Int) :
    chebW (2 * k * l + k + l) y =
      chebW k (chebT (2 * l + 1) y) * chebW l y := by
  have hidx : (2 * k + 1) * (2 * l + 1) = 2 * (2 * k * l + k + l) + 1 := by
    grind
  have hTleft : chebT ((2 * k + 1) * (2 * l + 1)) y =
      y * chebW (2 * k * l + k + l) y := by
    rw [hidx]
    exact chebT_odd_eq_mul_W y (2 * k * l + k + l)
  have hTmid : chebT ((2 * k + 1) * (2 * l + 1)) y =
      chebT (2 * k + 1) (chebT (2 * l + 1) y) :=
    chebT_mul_compose y (2 * l + 1) (2 * k + 1)
  have hTright : chebT (2 * k + 1) (chebT (2 * l + 1) y) =
      chebT (2 * l + 1) y * chebW k (chebT (2 * l + 1) y) :=
    chebT_odd_eq_mul_W (chebT (2 * l + 1) y) k
  have hTb : chebT (2 * l + 1) y = y * chebW l y :=
    chebT_odd_eq_mul_W y l
  have heq : y * chebW (2 * k * l + k + l) y =
      y * (chebW k (chebT (2 * l + 1) y) * chebW l y) := by
    rw [← hTleft, hTmid, hTright, hTb]
    grind
  by_cases hy : y = 0
  · subst y
    have hT0 : chebT (2 * l + 1) 0 = 0 := by
      rw [chebT_odd_eq_mul_W]
      simp
    rw [hT0, chebW_zero (2 * k * l + k + l), chebW_zero k, chebW_zero l]
    have hidx2 : 2 * (2 * k * l + k + l) + 1 = (2 * k + 1) * (2 * l + 1) := by
      grind
    have hexp : (-1 : Int) ^ (2 * k * l + k + l) = (-1 : Int) ^ k * (-1 : Int) ^ l := by
      have h : 2 * k * l + k + l = 2 * (k * l) + k + l := by grind
      rw [h, Int.pow_add, Int.pow_add, neg_one_pow_two_mul, Int.one_mul]
    rw [hidx2, hexp]
    rw [Int.natCast_mul]
    grind
  · exact Int.eq_of_mul_eq_mul_left hy heq



/-! ### 3. Common divisors of the two composite factors -/

theorem common_dvd_chebW_mul {d : Int} {k l : Nat} {y : Int}
    (hF : d ∣ chebW k (chebT (2 * l + 1) y))
    (hG : d ∣ chebW l y) :
    d ∣ ((2 * k + 1 : Nat) : Int) := by
  have hTb : d ∣ chebT (2 * l + 1) y := by
    rcases hG with ⟨c, hc⟩
    refine ⟨y * c, ?_⟩
    rw [chebT_odd_eq_mul_W y l, hc]
    grind
  exact common_dvd_y_chebW_dvd_odd hTb hF

/-! ### 4. Positivity for non-small arguments -/

theorem chebT_pos_succ_le {y : Int} (hy : 2 ≤ y) :
    ∀ n : Nat, 0 < chebT n y ∧ chebT n y ≤ chebT (n + 1) y := by
  intro n
  induction n with
  | zero =>
      simp only [chebT]
      omega
  | succ n ih =>
      have hTn : 0 < chebT n y := ih.1
      have hle : chebT n y ≤ chebT (n + 1) y := ih.2
      have hpos1 : 0 < chebT (n + 1) y := by omega
      have h4 : (4 : Int) * chebT (n + 1) y ≤ 2 * y * chebT (n + 1) y := by
        have hy4 : (4 : Int) ≤ 2 * y := by omega
        exact Int.mul_le_mul_of_nonneg_right hy4 (by omega)
      have hrec : chebT (n + 2) y = 2 * y * chebT (n + 1) y - chebT n y := rfl
      constructor
      · exact hpos1
      · rw [hrec]
        omega

theorem chebW_pos_of_two_le {k : Nat} {y : Int} (hy : 2 ≤ y) : 0 < chebW k y := by
  have hT : 0 < chebT (2 * k + 1) y := (chebT_pos_succ_le hy (2 * k + 1)).1
  have hTeq : chebT (2 * k + 1) y = y * chebW k y := chebT_odd_eq_mul_W y k
  rw [hTeq] at hT
  have hypos : 0 < y := by omega
  exact Int.pos_of_mul_pos_right hT hypos

theorem chebW_pos_of_abs_ge_two {k : Nat} {y : Int} (hy : 2 ≤ y.natAbs) :
    0 < chebW k y := by
  have hcast : (2 : Int) ≤ (y.natAbs : Int) := Int.ofNat_le.mpr hy
  have hcases : 2 ≤ y ∨ y ≤ -2 := by
    by_cases hnonneg : 0 ≤ y
    · left
      have h : (y.natAbs : Int) = y := Int.ofNat_natAbs_of_nonneg hnonneg
      omega
    · right
      have hle : y ≤ 0 := by omega
      have h : (y.natAbs : Int) = -y := Int.ofNat_natAbs_of_nonpos hle
      omega
  rcases hcases with hpos | hneg
  · exact chebW_pos_of_two_le (k := k) (y := y) hpos
  · have hposneg : 2 ≤ -y := by omega
    have h := chebW_pos_of_two_le (k := k) (y := -y) hposneg
    rwa [chebW_neg] at h

/-! ### 5. Elementary square/gcd structure -/

theorem dvd_mul_of_coprime_nat {a b c : Nat} (hcop : Nat.gcd a b = 1) (h : a ∣ b * c) :
    a ∣ c := by
  have h1 : a ∣ a * c := Nat.dvd_mul_right a c
  have h2 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd h1 h
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h2
  exact h2

/-- Elementary square structure: if `x * y = u^2` with `x,y > 0`, then
    `x = gcd(x,y) * r^2` and `y = gcd(x,y) * s^2`. -/
theorem mul_eq_square_gcd_squares {x y u : Nat} (hx : 0 < x) (hy : 0 < y)
    (heq : x * y = u ^ 2) :
    ∃ r s : Nat, x = Nat.gcd x y * r ^ 2 ∧ y = Nat.gcd x y * s ^ 2 := by
  have hxy_pos : 0 < x * y := Nat.mul_pos hx hy
  have hu_pos : 0 < u := by
    cases u with
    | zero => simp at heq; omega
    | succ n => omega
  let g := Nat.gcd x u
  let x1 := x / g
  let u1 := u / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left u hx
  have hx_eq : x = g * x1 := by
    have hd := Nat.gcd_dvd_left x u
    dsimp only [x1, g]
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel hd).symm
  have hu_eq : u = g * u1 := by
    have hd := Nat.gcd_dvd_right x u
    dsimp only [u1, g]
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel hd).symm
  have hcop_xu : Nat.gcd x1 u1 = 1 := by
    dsimp only [x1, u1, g]
    exact Nat.gcd_div_gcd_div_gcd_of_pos_left hx
  have hx1_pos : 0 < x1 := by
    have hx' : 0 < g * x1 := by rw [← hx_eq]; exact hx
    exact Nat.pos_of_mul_pos_left hx'
  have hdiv : x ∣ u ^ 2 := ⟨y, heq.symm⟩
  have hx1_dvd_gu : x1 ∣ g * u1 ^ 2 := by
    rcases hdiv with ⟨k, hk⟩
    have h1 : g * (x1 * k) = g * (g * u1 ^ 2) := by
      calc
        g * (x1 * k) = (g * x1) * k := by rw [Nat.mul_assoc]
        _ = x * k := by rw [hx_eq]
        _ = u ^ 2 := hk.symm
        _ = (g * u1) ^ 2 := by rw [hu_eq]
        _ = g * (g * u1 ^ 2) := by rw [Nat.mul_pow]; grind
    have h2 : x1 * k = g * u1 ^ 2 := Nat.eq_of_mul_eq_mul_left hg_pos h1
    exact ⟨k, h2.symm⟩
  have hcop_xu1 : Nat.gcd x1 (u1 ^ 2) = 1 := by
    simpa using (Nat.gcd_pow_right_of_gcd_eq_one (k := 2) (n := x1) (m := u1) hcop_xu)
  have hx1_dvd_gu' : x1 ∣ u1 ^ 2 * g := by rwa [Nat.mul_comm] at hx1_dvd_gu
  have hx1_dvd_g : x1 ∣ g := dvd_mul_of_coprime_nat hcop_xu1 hx1_dvd_gu'
  rcases hx1_dvd_g with ⟨h, hg_eq⟩
  have h_pos : 0 < h := by
    have hg' : 0 < x1 * h := by rw [← hg_eq]; exact hg_pos
    exact Nat.pos_of_mul_pos_left hg'
  have hx_eq2 : x = x1 ^ 2 * h := by
    rw [hx_eq, hg_eq]
    rw [Nat.pow_two]
    grind
  have hu_eq2 : u = x1 * h * u1 := by
    rw [hu_eq, hg_eq]
  have hy_eq : y = h * u1 ^ 2 := by
    have h1 : x1 ^ 2 * h * y = x1 ^ 2 * h * (h * u1 ^ 2) := by
      calc
        x1 ^ 2 * h * y = x * y := by rw [hx_eq2]
        _ = u ^ 2 := heq
        _ = (x1 * h * u1) ^ 2 := by rw [hu_eq2]
        _ = x1 ^ 2 * h * (h * u1 ^ 2) := by rw [Nat.mul_pow]; grind
    have hx1sqh_pos : 0 < x1 ^ 2 * h := by
      have : 0 < x1 ^ 2 := Nat.pow_pos hx1_pos
      exact Nat.mul_pos this h_pos
    exact Nat.eq_of_mul_eq_mul_left hx1sqh_pos h1
  have hcop_sq : Nat.gcd (x1 ^ 2) (u1 ^ 2) = 1 := by
    rw [Nat.pow_gcd_pow, hcop_xu, Nat.one_pow]
  have hgcd : Nat.gcd x y = h := by
    have hx' : x = h * (x1 ^ 2) := by rw [hx_eq2, Nat.mul_comm]
    rw [hx', hy_eq, Nat.gcd_mul_left, hcop_sq, Nat.mul_one]
  refine ⟨x1, u1, ?_, ?_⟩
  · calc
      x = x1 ^ 2 * h := hx_eq2
      _ = h * x1 ^ 2 := by rw [Nat.mul_comm]
      _ = Nat.gcd x y * x1 ^ 2 := by rw [hgcd]
  · calc
      y = h * u1 ^ 2 := hy_eq
      _ = Nat.gcd x y * u1 ^ 2 := by rw [hgcd]

theorem int_mul_eq_square_gcd_squares {x y u : Int} (hx : 0 < x) (hy : 0 < y)
    (heq : x * y = u ^ 2) :
    ∃ r s : Int,
      x = (Nat.gcd x.natAbs y.natAbs : Int) * r ^ 2 ∧
      y = (Nat.gcd x.natAbs y.natAbs : Int) * s ^ 2 := by
  have hnat : x.natAbs * y.natAbs = u.natAbs ^ 2 := by
    have h := congrArg Int.natAbs heq
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  have hxpos : 0 < x.natAbs := Int.natAbs_pos.mpr (by omega)
  have hypos : 0 < y.natAbs := Int.natAbs_pos.mpr (by omega)
  rcases mul_eq_square_gcd_squares hxpos hypos hnat with ⟨r0, s0, hr, hs⟩
  let h := Nat.gcd x.natAbs y.natAbs
  have hr' : x.natAbs = h * r0 ^ 2 := hr
  have hs' : y.natAbs = h * s0 ^ 2 := hs
  refine ⟨(r0 : Int), (s0 : Int), ?_, ?_⟩
  · change x = (h : Int) * (r0 : Int) ^ 2
    calc
      x = (x.natAbs : Int) := Int.eq_natAbs_of_nonneg (a := x) (by omega)
      _ = ↑(h * r0 ^ 2) := by rw [hr']
      _ = (h : Int) * (r0 : Int) ^ 2 := by rw [Int.natCast_mul, Int.natCast_pow]
  · change y = (h : Int) * (s0 : Int) ^ 2
    calc
      y = (y.natAbs : Int) := Int.eq_natAbs_of_nonneg (a := y) (by omega)
      _ = ↑(h * s0 ^ 2) := by rw [hs']
      _ = (h : Int) * (s0 : Int) ^ 2 := by rw [Int.natCast_mul, Int.natCast_pow]



/-! ### 5b. Growth of odd Chebyshev values -/

theorem chebT_odd_ge_two {l : Nat} {y : Int} (hy : 2 ≤ y) :
    2 ≤ chebT (2 * l + 1) y := by
  have hstep : ∀ n : Nat, chebT n y ≤ chebT (n + 1) y := by
    intro n
    exact (chebT_pos_succ_le hy n).2
  have hle : chebT 1 y ≤ chebT (2 * l + 1) y := by
    induction l with
    | zero => simp [chebT]
    | succ l ih =>
        have h1 := hstep (2 * l + 1)
        have h2 := hstep (2 * l + 2)
        have h3 : 2 * (l + 1) + 1 = 2 * l + 3 := by omega
        have h4 : 2 * l + 2 + 1 = 2 * l + 3 := by omega
        have h5 : 2 * l + 1 + 1 = 2 * l + 2 := by omega
        rw [h3]
        rw [h4] at h2
        rw [h5] at h1
        omega
  have h1 : chebT 1 y = y := rfl
  omega

theorem chebT_odd_natAbs_ge_two {l : Nat} {y : Int} (hy : 2 ≤ y.natAbs) :
    2 ≤ (chebT (2 * l + 1) y).natAbs := by
  have hcast : (2 : Int) ≤ (y.natAbs : Int) := Int.ofNat_le.mpr hy
  have hcases : 2 ≤ y ∨ y ≤ -2 := by
    by_cases hnonneg : 0 ≤ y
    · left
      have h : (y.natAbs : Int) = y := Int.ofNat_natAbs_of_nonneg hnonneg
      omega
    · right
      have hle : y ≤ 0 := by omega
      have h : (y.natAbs : Int) = -y := Int.ofNat_natAbs_of_nonpos hle
      omega
  rcases hcases with hpos | hneg
  · have hT : 2 ≤ chebT (2 * l + 1) y := chebT_odd_ge_two (l := l) hpos
    have hnonneg : 0 ≤ chebT (2 * l + 1) y := by omega
    have h : ((chebT (2 * l + 1) y).natAbs : Int) = chebT (2 * l + 1) y :=
      Int.ofNat_natAbs_of_nonneg hnonneg
    have h2 : (2 : Int) ≤ ((chebT (2 * l + 1) y).natAbs : Int) := by omega
    exact Int.ofNat_le.mp h2
  · have hposneg : 2 ≤ -y := by omega
    have hT : 2 ≤ chebT (2 * l + 1) (-y) := chebT_odd_ge_two (l := l) hposneg
    have hnegT : chebT (2 * l + 1) y = -chebT (2 * l + 1) (-y) := by
      rw [chebT_odd_eq_mul_W y l, chebT_odd_eq_mul_W (-y) l, chebW_neg]
      grind
    have hTneg : chebT (2 * l + 1) y ≤ -2 := by omega
    have hnonpos : chebT (2 * l + 1) y ≤ 0 := by omega
    have h : ((chebT (2 * l + 1) y).natAbs : Int) = -chebT (2 * l + 1) y :=
      Int.ofNat_natAbs_of_nonpos hnonpos
    have h2 : (2 : Int) ≤ ((chebT (2 * l + 1) y).natAbs : Int) := by omega
    exact Int.ofNat_le.mp h2

/-! ### 6. Composite square reduction theorems -/

/-- Outer factor `W_{2k+1}(T_{2l+1}(y))` in the composite decomposition. -/
def compositeOuter (k l : Nat) (y : Int) : Int :=
  chebW k (chebT (2 * l + 1) y)

/-- Inner factor `W_{2l+1}(y)` in the composite decomposition. -/
def compositeInner (l : Nat) (y : Int) : Int := chebW l y

/-- The common gcd of the two composite factors. -/
def compositeGcd (k l : Nat) (y : Int) : Nat :=
  Nat.gcd (compositeOuter k l y).natAbs (compositeInner l y).natAbs

theorem chebW_mul_factors (k l : Nat) (y : Int) :
    chebW (2 * k * l + k + l) y = compositeOuter k l y * compositeInner l y :=
  chebW_mul k l y

/-- **Composite square structure.**  If `|y| >= 2` and
    `W_{(2k+1)(2l+1)}(y) = u^2`, then the two factors are equal to the common gcd
    times integer squares, and that gcd divides the outer odd index `2k+1`. -/
theorem chebW_composite_square_structure {k l : Nat} {y u : Int}
    (hy : 2 ≤ y.natAbs)
    (heq : chebW (2 * k * l + k + l) y = u ^ 2) :
    ∃ r s : Int,
      compositeOuter k l y = (compositeGcd k l y : Int) * r ^ 2 ∧
      compositeInner l y = (compositeGcd k l y : Int) * s ^ 2 ∧
      compositeGcd k l y ∣ 2 * k + 1 := by
  let F := compositeOuter k l y
  let G := compositeInner l y
  let h := compositeGcd k l y
  have hFpos : 0 < F := chebW_pos_of_abs_ge_two (k := k)
    (chebT_odd_natAbs_ge_two (l := l) hy)
  have hGpos : 0 < G := chebW_pos_of_abs_ge_two (k := l) hy
  have hprod : F * G = u ^ 2 := by
    have hm := chebW_mul k l y
    dsimp only [F, G, compositeOuter, compositeInner]
    rw [← hm]
    exact heq
  rcases int_mul_eq_square_gcd_squares hFpos hGpos hprod with ⟨r, s, hr, hs⟩
  have hdvdF : (h : Int) ∣ F := by
    exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left F.natAbs G.natAbs)
  have hdvdG : (h : Int) ∣ G := by
    exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right F.natAbs G.natAbs)
  have hdvdInt : (h : Int) ∣ ((2 * k + 1 : Nat) : Int) := by
    exact common_dvd_chebW_mul (k := k) (l := l) (y := y) hdvdF hdvdG
  have hdvdNat : h ∣ 2 * k + 1 := Int.ofNat_dvd.mp hdvdInt
  refine ⟨r, s, ?_, ?_, ?_⟩
  · simpa [F, G, h, compositeOuter, compositeInner, compositeGcd] using hr
  · simpa [F, G, h, compositeOuter, compositeInner, compositeGcd] using hs
  · simpa [h, compositeGcd] using hdvdNat



/-! ### 7. Mod-8 structure for even arguments -/

theorem four_y_sq_mod_eight_eq_zero {y : Int} (hy : 2 ∣ y) : (4 * y * y) % 8 = 0 := by
  apply Int.emod_eq_zero_of_dvd
  rcases hy with ⟨z, rfl⟩
  refine ⟨2 * z * z, ?_⟩
  grind

theorem chebW_one_mod8_of_even {y : Int} (hy : 2 ∣ y) : chebW 1 y % 8 = 5 := by
  have h4 := four_y_sq_mod_eight_eq_zero hy
  simp only [chebW]
  rw [Int.sub_emod, h4]
  decide

theorem chebW_coeff_mod8_of_even {y : Int} (hy : 2 ∣ y) : (4 * y * y - 2) % 8 = 6 := by
  have h4 := four_y_sq_mod_eight_eq_zero hy
  rw [Int.sub_emod, h4]
  decide

theorem chebW_step_mod8_of_even {n : Nat} {y : Int} (hy : 2 ∣ y) :
    chebW (n + 2) y % 8 = (6 * chebW (n + 1) y - chebW n y) % 8 := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  have hdiff : chebW (n + 2) y - (6 * chebW (n + 1) y - chebW n y) =
      (4 * y * y - 8) * chebW (n + 1) y := by
    simp only [chebW]
    grind
  rw [hdiff]
  apply Int.emod_eq_zero_of_dvd
  rcases hy with ⟨z, rfl⟩
  refine ⟨(2 * z * z - 1) * chebW (n + 1) (2 * z), ?_⟩
  grind

/-- Residue table for `chebW k y mod 8` when `y` is even. -/
def evenMod8 (k : Nat) : Int :=
  match k % 4 with
  | 0 => 1
  | 1 => 5
  | 2 => 5
  | _ => 1

theorem emod_six_mul_sub_congr {a b c d m : Int}
    (ha : a % m = c) (hb : b % m = d) :
    (6 * a - b) % m = (6 * c - d) % m := by
  have hc : c % m = c := by rw [← ha, Int.emod_emod]
  have hd : d % m = d := by rw [← hb, Int.emod_emod]
  have h1 : (a - c) % m = 0 := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    rw [ha, hc]
  have h2 : (b - d) % m = 0 := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    rw [hb, hd]
  have h1d : m ∣ a - c := Int.dvd_of_emod_eq_zero h1
  have h2d : m ∣ b - d := Int.dvd_of_emod_eq_zero h2
  rcases h1d with ⟨u, hu⟩
  rcases h2d with ⟨v, hv⟩
  have hdiff : (6 * a - b) - (6 * c - d) = 6 * (a - c) - (b - d) := by grind
  have hdvd : m ∣ (6 * a - b) - (6 * c - d) := by
    rw [hdiff, hu, hv]
    exact ⟨6 * u - v, by grind⟩
  exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr ((Int.dvd_iff_emod_eq_zero).mp hdvd)

theorem evenMod8_mod8 (k : Nat) : evenMod8 k % 8 = evenMod8 k := by
  unfold evenMod8
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk with h | h | h | h <;> rw [h] <;> decide

theorem evenMod8_step (k : Nat) :
    (6 * evenMod8 (k + 1) - evenMod8 k) % 8 = evenMod8 (k + 2) := by
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk with h | h | h | h
  · have h1 : (k + 1) % 4 = 1 := by omega
    have h2 : (k + 2) % 4 = 2 := by omega
    simp only [evenMod8, h, h1, h2]
    decide
  · have h1 : (k + 1) % 4 = 2 := by omega
    have h2 : (k + 2) % 4 = 3 := by omega
    simp only [evenMod8, h, h1, h2]
    decide
  · have h1 : (k + 1) % 4 = 3 := by omega
    have h2 : (k + 2) % 4 = 0 := by omega
    simp only [evenMod8, h, h1, h2]
    decide
  · have h1 : (k + 1) % 4 = 0 := by omega
    have h2 : (k + 2) % 4 = 1 := by omega
    simp only [evenMod8, h, h1, h2]
    decide

theorem chebW_mod8_even (k : Nat) {y : Int} (hy : 2 ∣ y) :
    chebW k y % 8 = evenMod8 k := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    match k with
    | 0 => simp [chebW, evenMod8]
    | 1 => simpa [evenMod8] using chebW_one_mod8_of_even hy
    | k + 2 =>
        have hrec := chebW_step_mod8_of_even (n := k) hy
        have h1 := ih (k + 1) (by omega)
        have h0 := ih k (by omega)
        rw [hrec]
        rw [emod_six_mul_sub_congr (m := 8) h1 h0]
        exact evenMod8_step k

theorem sq_mod_eight_ne_five (v : Int) : v ^ 2 % 8 ≠ 5 := by
  have hmod : v ^ 2 % 8 = (v % 8) ^ 2 % 8 := by
    have hv2 : v ^ 2 = v * v := by rw [Int.pow_succ, Int.pow_one]
    have hv2' : (v % 8) ^ 2 = (v % 8) * (v % 8) := by rw [Int.pow_succ, Int.pow_one]
    rw [hv2, hv2', Int.mul_emod]
  rw [hmod]
  have hnn : 0 ≤ v % 8 := Int.emod_nonneg v (by decide)
  have hlt : v % 8 < 8 := Int.emod_lt_of_pos v (by decide)
  have hv : v % 8 = 0 ∨ v % 8 = 1 ∨ v % 8 = 2 ∨ v % 8 = 3 ∨
      v % 8 = 4 ∨ v % 8 = 5 ∨ v % 8 = 6 ∨ v % 8 = 7 := by omega
  rcases hv with h | h | h | h | h | h | h | h <;> (rw [h]; decide)

theorem chebW_not_square_of_even_y_mod4 {k : Nat} {y v : Int}
    (hy : 2 ∣ y) (hk : k % 4 = 1 ∨ k % 4 = 2) : chebW k y ≠ v ^ 2 := by
  intro heq
  have h5 : chebW k y % 8 = 5 := by
    rw [chebW_mod8_even k hy]
    unfold evenMod8
    rcases hk with h | h <;> rw [h] <;> decide
  rw [heq] at h5
  exact sq_mod_eight_ne_five v h5



theorem two_dvd_chebT_odd_of_two_dvd {l : Nat} {y : Int} (hy : 2 ∣ y) :
    2 ∣ chebT (2 * l + 1) y := by
  rw [chebT_odd_eq_mul_W y l]
  rcases hy with ⟨z, hz⟩
  refine ⟨z * chebW l y, ?_⟩
  rw [hz]
  grind

theorem sq_mod_eight_cases (v : Int) :
    v ^ 2 % 8 = 0 ∨ v ^ 2 % 8 = 1 ∨ v ^ 2 % 8 = 4 := by
  have hmod : v ^ 2 % 8 = (v % 8) ^ 2 % 8 := by
    have hv2 : v ^ 2 = v * v := by rw [Int.pow_succ, Int.pow_one]
    have hv2' : (v % 8) ^ 2 = (v % 8) * (v % 8) := by rw [Int.pow_succ, Int.pow_one]
    rw [hv2, hv2', Int.mul_emod]
  rw [hmod]
  have hnn : 0 ≤ v % 8 := Int.emod_nonneg v (by decide)
  have hlt : v % 8 < 8 := Int.emod_lt_of_pos v (by decide)
  have hv : v % 8 = 0 ∨ v % 8 = 1 ∨ v % 8 = 2 ∨ v % 8 = 3 ∨
      v % 8 = 4 ∨ v % 8 = 5 ∨ v % 8 = 6 ∨ v % 8 = 7 := by omega
  rcases hv with h | h | h | h | h | h | h | h <;> (rw [h]; decide)

theorem mul_sq_mod8_not_five_of_mod3 {p r : Int} (hp : p % 8 = 3) :
    p * r ^ 2 % 8 ≠ 5 := by
  intro h
  have hpr : p * r ^ 2 % 8 = ((p % 8) * (r ^ 2 % 8)) % 8 := by
    rw [Int.mul_emod]
  rw [hpr, hp] at h
  rcases sq_mod_eight_cases r with h0 | h1 | h4
  · rw [h0] at h
    exact absurd h (by decide)
  · rw [h1] at h
    exact absurd h (by decide)
  · rw [h4] at h
    exact absurd h (by decide)

theorem mul_sq_mod8_not_one_of_mod7 {p r : Int} (hp : p % 8 = 7) :
    p * r ^ 2 % 8 ≠ 1 := by
  intro h
  have hpr : p * r ^ 2 % 8 = ((p % 8) * (r ^ 2 % 8)) % 8 := by
    rw [Int.mul_emod]
  rw [hpr, hp] at h
  rcases sq_mod_eight_cases r with h0 | h1 | h4
  · rw [h0] at h
    exact absurd h (by decide)
  · rw [h1] at h
    exact absurd h (by decide)
  · rw [h4] at h
    exact absurd h (by decide)

theorem chebW_composite_square_factors_of_coprime {k l : Nat} {y u : Int}
    (hy : 2 ≤ y.natAbs)
    (hcop : compositeGcd k l y = 1)
    (heq : chebW (2 * k * l + k + l) y = u ^ 2) :
    (∃ r : Int, compositeOuter k l y = r ^ 2) ∧
    (∃ s : Int, compositeInner l y = s ^ 2) := by
  rcases chebW_composite_square_structure (k := k) (l := l) (y := y) (u := u) hy heq with
    ⟨r, s, hr, hs, hdvd⟩
  rw [hcop] at hr hs
  refine ⟨⟨r, ?_⟩, ⟨s, ?_⟩⟩
  · simpa using hr
  · simpa using hs

theorem chebW_composite_square_factors_of_coprime_outer {k l : Nat} {y u : Int}
    (hy : 2 ≤ y.natAbs)
    (hcop : Nat.gcd (2 * k + 1) (compositeInner l y).natAbs = 1)
    (heq : chebW (2 * k * l + k + l) y = u ^ 2) :
    (∃ r : Int, compositeOuter k l y = r ^ 2) ∧
    (∃ s : Int, compositeInner l y = s ^ 2) := by
  rcases chebW_composite_square_structure (k := k) (l := l) (y := y) (u := u) hy heq with
    ⟨r, s, hr, hs, hdvd⟩
  have hGdvd : compositeGcd k l y ∣ (compositeInner l y).natAbs :=
    Nat.gcd_dvd_right (compositeOuter k l y).natAbs (compositeInner l y).natAbs
  have hOne : compositeGcd k l y ∣ 1 := by
    have h := Nat.dvd_gcd hdvd hGdvd
    rw [hcop] at h
    exact h
  have hg1 : compositeGcd k l y = 1 := Nat.dvd_one.mp hOne
  rw [hg1] at hr hs
  refine ⟨⟨r, ?_⟩, ⟨s, ?_⟩⟩
  · simpa using hr
  · simpa using hs

theorem compositeGcd_eq_one_or_outer_of_prime {k l : Nat} {y u : Int}
    (hp : IsPrime (2 * k + 1)) (hy : 2 ≤ y.natAbs)
    (heq : chebW (2 * k * l + k + l) y = u ^ 2) :
    compositeGcd k l y = 1 ∨ compositeGcd k l y = 2 * k + 1 := by
  rcases chebW_composite_square_structure (k := k) (l := l) (y := y) (u := u) hy heq with
    ⟨r, s, hr, hs, hdvd⟩
  exact hp.2 _ hdvd

theorem chebW_odd_prime_outer_not_square_of_even_y
    {k l : Nat} {y v : Int}
    (hp : IsPrime (2 * k + 1))
    (hpmod : (2 * k + 1) % 4 = 3)
    (hy : 2 ≤ y.natAbs)
    (hy2 : 2 ∣ y)
    (hl : l % 4 = 1 ∨ l % 4 = 2) :
    chebW (2 * k * l + k + l) y ≠ v ^ 2 := by
  intro heq
  rcases chebW_composite_square_structure (k := k) (l := l) (y := y) (u := v) hy heq with
    ⟨r, s, hr, hs, hdvd⟩
  have hgcases : compositeGcd k l y = 1 ∨ compositeGcd k l y = 2 * k + 1 :=
    hp.2 _ hdvd
  have hk : k % 4 = 1 ∨ k % 4 = 3 := by omega
  rcases hgcases with hg | hg
  · have hGsq : compositeInner l y = s ^ 2 := by
      rw [hg] at hs
      simpa using hs
    have hGmod : compositeInner l y % 8 = 5 := by
      have h := chebW_mod8_even l hy2
      unfold compositeInner
      rw [h]
      unfold evenMod8
      rcases hl with h | h <;> rw [h] <;> decide
    have h5 : s ^ 2 % 8 = 5 := by
      rw [← hGsq]
      exact hGmod
    exact sq_mod_eight_ne_five s h5
  · have hFsrc : compositeOuter k l y = ((2 * k + 1 : Nat) : Int) * r ^ 2 := by
      rw [hg] at hr
      exact hr
    have hTeven : 2 ∣ chebT (2 * l + 1) y := two_dvd_chebT_odd_of_two_dvd (l := l) hy2
    have hFmod0 := chebW_mod8_even k hTeven
    rcases hk with hk1 | hk3
    · have hp8 : ((2 * k + 1 : Nat) : Int) % 8 = 3 := by omega
      have hFmod : compositeOuter k l y % 8 = 5 := by
        unfold compositeOuter
        rw [hFmod0]
        unfold evenMod8
        rw [hk1]
        decide
      have hpr : ((2 * k + 1 : Nat) : Int) * r ^ 2 % 8 = 5 := by
        rw [← hFsrc, hFmod]
      exact mul_sq_mod8_not_five_of_mod3 hp8 hpr
    · have hp8 : ((2 * k + 1 : Nat) : Int) % 8 = 7 := by omega
      have hFmod : compositeOuter k l y % 8 = 1 := by
        unfold compositeOuter
        rw [hFmod0]
        unfold evenMod8
        rw [hk3]
        decide
      have hpr : ((2 * k + 1 : Nat) : Int) * r ^ 2 % 8 = 1 := by
        rw [← hFsrc, hFmod]
      exact mul_sq_mod8_not_one_of_mod7 hp8 hpr



/-! ### 8. Mod-16 structure for odd arguments -/

theorem odd_represent {y : Int} (hy : y % 2 = 1) : ∃ z : Int, y = 2 * z + 1 := by
  refine ⟨y / 2, ?_⟩
  have h := Int.mul_ediv_add_emod y 2
  rw [hy] at h
  omega

theorem emod_const_mul_sub_congr (c : Int) {a b c' d m : Int}
    (ha : a % m = c') (hb : b % m = d) :
    (c * a - b) % m = (c * c' - d) % m := by
  have hc : c' % m = c' := by rw [← ha, Int.emod_emod]
  have hd : d % m = d := by rw [← hb, Int.emod_emod]
  have h1 : (a - c') % m = 0 := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    rw [ha, hc]
  have h2 : (b - d) % m = 0 := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    rw [hb, hd]
  have h1d : m ∣ a - c' := Int.dvd_of_emod_eq_zero h1
  have h2d : m ∣ b - d := Int.dvd_of_emod_eq_zero h2
  rcases h1d with ⟨u, hu⟩
  rcases h2d with ⟨v, hv⟩
  have hdiff : (c * a - b) - (c * c' - d) = c * (a - c') - (b - d) := by grind
  have hdvd : m ∣ (c * a - b) - (c * c' - d) := by
    rw [hdiff, hu, hv]
    exact ⟨c * u - v, by grind⟩
  exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr ((Int.dvd_iff_emod_eq_zero).mp hdvd)

theorem chebW_one_mod16_of_odd {y : Int} (hy : y % 2 = 1) : chebW 1 y % 16 = 1 := by
  rcases odd_represent hy with ⟨z, rfl⟩
  simp only [chebW]
  have h : 4 * (2 * z + 1) * (2 * z + 1) - 3 = 1 + 16 * (z * z + z) := by grind
  rw [h, Int.mul_comm 16 (z * z + z)]
  rw [Int.add_mul_emod_self_right]
  decide

theorem chebW_step_mod16_of_odd {n : Nat} {y : Int} (hy : y % 2 = 1) :
    chebW (n + 2) y % 16 = (2 * chebW (n + 1) y - chebW n y) % 16 := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  have hdiff : chebW (n + 2) y - (2 * chebW (n + 1) y - chebW n y) =
      (4 * y * y - 4) * chebW (n + 1) y := by
    simp only [chebW]
    grind
  rw [hdiff]
  apply Int.emod_eq_zero_of_dvd
  rcases odd_represent hy with ⟨z, rfl⟩
  refine ⟨z * (z + 1) * chebW (n + 1) (2 * z + 1), ?_⟩
  grind

theorem chebW_mod16_odd (k : Nat) {y : Int} (hy : y % 2 = 1) :
    chebW k y % 16 = 1 := by
  have hbase := chebW_one_mod16_of_odd hy
  induction k using Nat.strongRecOn with
  | _ k ih =>
    match k with
    | 0 => simp [chebW]
    | 1 => simpa [chebW] using hbase
    | k + 2 =>
        have hrec := chebW_step_mod16_of_odd (n := k) hy
        have h1 := ih (k + 1) (by omega)
        have h0 := ih k (by omega)
        rw [hrec]
        rw [emod_const_mul_sub_congr (c := 2) (m := 16) h1 h0]
        decide



/-- Prime outer index: the common squarefree factor is `1` or the outer odd prime. -/
theorem chebW_composite_square_prime_outer_options {k l : Nat} {y u : Int}
    (hp : IsPrime (2 * k + 1)) (hy : 2 ≤ y.natAbs)
    (heq : chebW (2 * k * l + k + l) y = u ^ 2) :
    (∃ r s : Int,
      compositeOuter k l y = r ^ 2 ∧ compositeInner l y = s ^ 2) ∨
    (∃ r s : Int,
      compositeOuter k l y = ((2 * k + 1 : Nat) : Int) * r ^ 2 ∧
      compositeInner l y = ((2 * k + 1 : Nat) : Int) * s ^ 2) := by
  rcases chebW_composite_square_structure (k := k) (l := l) (y := y) (u := u) hy heq with
    ⟨r, s, hr, hs, hdvd⟩
  have hg := hp.2 _ hdvd
  rcases hg with hg1 | hgp
  · left
    rw [hg1] at hr hs
    refine ⟨r, s, ?_, ?_⟩
    · simpa using hr
    · simpa using hs
  · right
    rw [hgp] at hr hs
    exact ⟨r, s, hr, hs⟩

/-- Batch exclusion in odd-index form: for even `y`, `W_n(y)` is not a square when
    `n = 3` or `5 (mod 8)`. -/
theorem chebW_odd_index_not_square_of_even_y {n : Nat} {y v : Int}
    (hn : n % 2 = 1) (hn8 : n % 8 = 3 ∨ n % 8 = 5) (hy : 2 ∣ y) :
    chebW (n / 2) y ≠ v ^ 2 := by
  apply chebW_not_square_of_even_y_mod4 (k := n / 2) (y := y) hy
  have hdiv : n = 2 * (n / 2) + 1 := by
    have h := Nat.div_add_mod n 2
    omega
  omega

/-- **Composite descent at a prime outer index congruent to `3 mod 4`**:
    for even `y` with `|y| >= 2` and an odd inner index `b = 3,5 (mod 8)`,
    no square `W_{p b}(y) = v^2` exists. -/
theorem chebW_odd_index_odd_prime_outer_not_square_of_even_y
    {p b : Nat} {y v : Int}
    (hp : IsPrime p) (hp4 : p % 4 = 3) (hb : b % 2 = 1)
    (hb8 : b % 8 = 3 ∨ b % 8 = 5)
    (hy : 2 ≤ y.natAbs) (hy2 : 2 ∣ y) :
    chebW ((p * b) / 2) y ≠ v ^ 2 := by
  let k := p / 2
  let l := b / 2
  have hp_eq : p = 2 * k + 1 := by dsimp only [k]; omega
  have hb_eq : b = 2 * l + 1 := by dsimp only [l]; omega
  have hprod : (2 * k + 1) * (2 * l + 1) = 2 * (2 * k * l + k + l) + 1 := by grind
  have hidx : (p * b) / 2 = 2 * k * l + k + l := by
    rw [hp_eq, hb_eq, hprod]
    omega
  have hp' : IsPrime (2 * k + 1) := by rwa [← hp_eq]
  have hpmod : (2 * k + 1) % 4 = 3 := by omega
  have hl : l % 4 = 1 ∨ l % 4 = 2 := by omega
  have hmain := chebW_odd_prime_outer_not_square_of_even_y (k := k) (l := l)
    (y := y) (v := v) hp' hpmod hy hy2 hl
  simpa [hidx] using hmain


end ChebyshevCompositeSquareReduction

/- ==================== embedded: lean\pure\ChebyshevOddSquareRunge.lean ==================== -/
/-
  ChebyshevOddSquareRunge.lean
  ----------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Entry 046: Runge-type consecutive-square squeezes for odd Chebyshev quotients
    `W_n(y) = T_n(y) / y`  (n >= 3 odd),
  showing that `W_n(y)` is never a perfect square for `|y| >= 2`.

  Definitions (self-contained):
    * `chebT n y` is Chebyshev's `T_n(y)`, defined by
      `T_0 = 1`, `T_1 = y`, `T_{n+2} = 2 y T_{n+1} - T_n`;
    * `chebWk k y` is the odd quotient indexed by `k`, with `W_{2k+1}(y) = chebWk k y`,
      defined by `W_1 = 1`, `W_3 = 4 y^2 - 3`,
      `W_{2k+5} = (4 y^2 - 2) W_{2k+3} - W_{2k+1}`;
    * `chebW n y = chebWk (n / 2) y`; for odd `n`, `chebT n y = y * chebW n y`.

  Main results (all over the standard axioms [propext, Classical.choice, Quot.sound]):
    1. `chebT_eq_y_mul_chebW`: for every odd `n`, `T_n(y) = y * W_n(y)`.
    2. `no_square_of_between`: if `0 <= a` and `a^2 < N < (a+1)^2` in `Int`,
       then `N` is not a square.
    3. Explicit squeezes and non-square theorems for:
       - n = 3:  `(2y-1)^2 < W_3(y) < (2y)^2`;
       - n = 5:  `(4y^2-3)^2 < W_5(y) < (4y^2-2)^2`;
       - n = 7:  `(8y^3-7y)^2 < W_7(y) < (8y^3-7y+1)^2`;
       - n = 9:  `(P(y)-1)^2 < W_9(y) < P(y)^2`, `P(y) = 16y^4-18y^2+4`;
       - n = 11 (scaled by 4): `(Q(y)-1)^2 < 16 W_11(y) < Q(y)^2`,
         `Q(y) = 128y^5-176y^3+55y`;
       - n = 13 (scaled by 16): `(Q(y)-1)^2 < 256 W_13(y) < Q(y)^2`,
         `Q(y) = 1024y^6-1664y^4+728y^2-65`.
       In every case the same statement holds for `y <= -2` by the evenness of `W_n`.

  Runge-method context.  For odd n = 2k+1 the square root of W_n(y) has a power-series
  expansion in 1/y whose polynomial part P_n(y) has rational coefficients with power-of-two
  denominators (for n = 11, 4 P_11 = 128y^5-176y^3+55y; for n = 13, 16 P_13 is the
  polynomial used above).  Multiplying by a square m^2 clears the denominators, and
  the two consecutive squares `(m P_n - 1)^2` and `(m P_n)^2` squeeze `m^2 W_n(y)` for
  `|y| >= 2` in the degrees verified here.  The general all-odd-n version requires a
  uniform proof that these denominators are powers of two, a uniform sign/size estimate
  for the first omitted term, and handling of the finitely many small `|y|` exceptions
  when the scaled polynomial is shifted; those general estimates are not formalized here.
-/

namespace ChebyshevOddSquareRunge

/-! ### 1. Chebyshev `T_n` and the odd quotient `W_n` -/

/-- Chebyshev polynomials of the first kind: `T_0 = 1`, `T_1 = x`,
    `T_{n+2} = 2 x T_{n+1} - T_n`. -/
def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

/-- The odd Chebyshev quotient indexed by `k`: `chebWk k y = W_{2k+1}(y) = T_{2k+1}(y)/y`.
    Recurrence: `W_1 = 1`, `W_3 = 4y^2-3`, `W_{2k+5} = (4y^2-2) W_{2k+3} - W_{2k+1}`. -/
def chebWk : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 4 * x * x - 3
  | k + 2, x => (4 * x * x - 2) * chebWk (k + 1) x - chebWk k x

/-- The quotient `W_n(y)` for all indices `n`; for odd `n` it equals `T_n(y)/y`. -/
def chebW (n : Nat) (y : Int) : Int := chebWk (n / 2) y

/-- The step-two recurrence for `T_n`:
    `T_{n+4}(y) = (4y^2 - 2) T_{n+2}(y) - T_n(y)`. -/
theorem chebT_step_two (y : Int) (n : Nat) :
    chebT (n + 4) y = (4 * y * y - 2) * chebT (n + 2) y - chebT n y := by
  have h1 : chebT (n + 4) y = 2 * y * chebT (n + 3) y - chebT (n + 2) y := rfl
  have h2 : chebT (n + 3) y = 2 * y * chebT (n + 2) y - chebT (n + 1) y := rfl
  have h3 : chebT (n + 2) y = 2 * y * chebT (n + 1) y - chebT n y := rfl
  rw [h1, h2, h3]
  grind

/-- `T_{2k+1}(y) = y * W_{2k+1}(y)`. -/
theorem chebT_odd_eq_mul_chebWk (y : Int) :
    ∀ k : Nat, chebT (2 * k + 1) y = y * chebWk k y
  | 0 => by simp [chebT, chebWk]
  | 1 => by
      show chebT 3 y = y * chebWk 1 y
      simp [chebT, chebWk]
      grind
  | k + 2 => by
      have ih1 := chebT_odd_eq_mul_chebWk y (k + 1)
      have ih0 := chebT_odd_eq_mul_chebWk y k
      have hstep := chebT_step_two y (2 * k + 1)
      have heq4 : 2 * (k + 2) + 1 = 2 * k + 1 + 4 := by omega
      have heq2 : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
      rw [heq4, hstep, ← heq2, ih1, ih0]
      simp only [chebWk]
      grind

/-- For every odd `n`, `T_n(y) = y * W_n(y)`. -/
theorem chebT_eq_y_mul_chebW {n : Nat} (hn : n % 2 = 1) (y : Int) :
    chebT n y = y * chebW n y := by
  have hdiv : n = 2 * (n / 2) + 1 := by
    have h := Nat.div_add_mod n 2
    omega
  rw [hdiv, chebT_odd_eq_mul_chebWk]
  have hd2 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
  simp [chebW, hd2]

/-- `W_{2k+1}` is even: `W_{2k+1}(-y) = W_{2k+1}(y)`. -/
theorem chebWk_neg : ∀ (k : Nat) (y : Int), chebWk k (-y) = chebWk k y
  | 0, _ => rfl
  | 1, y => by simp [chebWk]; grind
  | k + 2, y => by
      rw [chebWk, chebWk, chebWk_neg (k + 1) y, chebWk_neg k y]
      have h : 4 * (-y) * (-y) - 2 = 4 * y * y - 2 := by grind
      rw [h]

theorem chebW_odd_neg (k : Nat) (y : Int) :
    chebW (2 * k + 1) (-y) = chebW (2 * k + 1) y := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [chebW, hdiv, chebWk_neg]

/-! ### 2. A square-gap criterion -/

theorem sq_lt_sq_iff_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 < b ^ 2 ↔ a < b := by
  constructor
  · intro h
    by_cases hab : a < b
    · exact hab
    · exfalso
      have hbale : b ≤ a := by omega
      have hsq : b * b ≤ a * a := Int.mul_le_mul hbale hbale hb ha
      have h1 : b ^ 2 = b * b := by simp [Int.pow_succ, Int.pow_zero]
      have h2 : a ^ 2 = a * a := by simp [Int.pow_succ, Int.pow_zero]
      rw [h1, h2] at h
      omega
  · intro h
    have hdiff : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by
      simp [Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < (b - a) * (b + a) := Int.mul_pos (by omega) (by omega)
    omega

/-- If `0 <= a` and `a^2 < N < (a+1)^2`, then `N` is not an integer square. -/
theorem no_square_of_between {N a : Int} (ha : 0 ≤ a)
    (h1 : a ^ 2 < N) (h2 : N < (a + 1) ^ 2) :
    ∀ v : Int, N ≠ v ^ 2 := by
  intro v hv
  let w : Int := (v.natAbs : Int)
  have hw0 : 0 ≤ w := by
    dsimp [w]
    exact Int.natCast_nonneg v.natAbs
  have hw2 : w ^ 2 = v ^ 2 := by
    dsimp [w]
    have hnat : ((v.natAbs * v.natAbs : Nat) : Int) = v * v := Int.natAbs_mul_self
    calc
      ((v.natAbs : Int)) ^ 2 = ((v.natAbs * v.natAbs : Nat) : Int) := by
        rw [Int.pow_succ, Int.pow_one, Int.natCast_mul]
      _ = v * v := hnat
      _ = v ^ 2 := by rw [Int.pow_succ, Int.pow_one]
  have h1' : a ^ 2 < w ^ 2 := by
    have h := h1
    rw [hv, ← hw2] at h
    exact h
  have h2' : w ^ 2 < (a + 1) ^ 2 := by
    have h := h2
    rw [hv, ← hw2] at h
    exact h
  have haw : a < w := (sq_lt_sq_iff_of_nonneg ha hw0).mp h1'
  have ha1 : 0 ≤ a + 1 := by omega
  have hwa : w < a + 1 := (sq_lt_sq_iff_of_nonneg hw0 ha1).mp h2'
  omega

/-! ### 3. Elementary bounds for `y >= 2` -/

theorem y2_ge_four {y : Int} (hy : 2 ≤ y) : 4 ≤ y ^ 2 := by
  have h : y ^ 2 = y * y := by simp [Int.pow_succ, Int.pow_zero]
  rw [h]
  have hle : 2 * 2 ≤ y * y := Int.mul_le_mul hy hy (by decide) (by omega)
  simpa using hle

theorem y4_ge_four_y2 {y : Int} (hy : 2 ≤ y) : 4 * y ^ 2 ≤ y ^ 4 := by
  have h2 : 4 ≤ y ^ 2 := y2_ge_four hy
  have h0 : 0 ≤ y ^ 2 := by omega
  have h : 4 * y ^ 2 ≤ y ^ 2 * y ^ 2 :=
    Int.mul_le_mul h2 (by omega) h0 h0
  have heq : y ^ 2 * y ^ 2 = y ^ 4 := by
    simp [Int.pow_succ, Int.pow_zero]
    grind
  rwa [heq] at h

/-- `|y| >= 2` written without absolute values. -/
def AbsGeTwo (y : Int) : Prop := 2 ≤ y ∨ y ≤ -2

/-! ### 4. Degree 3 -/

/-- Squeeze for `W_3(y) = 4y^2 - 3`: `(2y-1)^2 < W_3(y) < (2y)^2` for `y >= 2`. -/
theorem chebW3_between (y : Int) (hy : 2 ≤ y) :
    (2 * y - 1) ^ 2 < chebW 3 y ∧ chebW 3 y < (2 * y) ^ 2 := by
  constructor
  · have hdiff : chebW 3 y - (2 * y - 1) ^ 2 = 4 * (y - 1) := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < 4 * (y - 1) := Int.mul_pos (by decide) (by omega)
    omega
  · have hdiff : (2 * y) ^ 2 - chebW 3 y = 3 := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    omega

theorem chebW3_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 3 y ≠ v ^ 2 := by
  have h := chebW3_between y hy
  have h2 : chebW 3 y < (2 * y - 1 + 1) ^ 2 := by
    have hrec : 2 * y - 1 + 1 = 2 * y := by omega
    rw [hrec]
    exact h.2
  exact no_square_of_between (by omega) h.1 h2 v

theorem chebW3_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 3 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW3_not_square_pos hy
  · have hsymm : chebW 3 (-y) = chebW 3 y := by
      have h := chebW_odd_neg 1 y
      simpa using h
    rw [← hsymm]
    exact chebW3_not_square_pos (y := -y) (by omega)

/-! ### 5. Degree 5 -/

theorem chebW5_between (y : Int) (hy : 2 ≤ y) :
    (4 * y ^ 2 - 3) ^ 2 < chebW 5 y ∧ chebW 5 y < (4 * y ^ 2 - 2) ^ 2 := by
  have hu : 4 ≤ y ^ 2 := y2_ge_four hy
  constructor
  · have hdiff : chebW 5 y - (4 * y ^ 2 - 3) ^ 2 = 4 * (y ^ 2 - 1) := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < 4 * (y ^ 2 - 1) := Int.mul_pos (by decide) (by omega)
    omega
  · have hdiff : (4 * y ^ 2 - 2) ^ 2 - chebW 5 y = 4 * y ^ 2 - 1 := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    omega

theorem chebW5_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 5 y ≠ v ^ 2 := by
  have h := chebW5_between y hy
  have h2 : chebW 5 y < (4 * y ^ 2 - 3 + 1) ^ 2 := by
    have hrec : 4 * y ^ 2 - 3 + 1 = 4 * y ^ 2 - 2 := by omega
    rw [hrec]
    exact h.2
  have h0 : 0 ≤ 4 * y ^ 2 - 3 := by
    have hu : 4 ≤ y ^ 2 := y2_ge_four hy
    omega
  exact no_square_of_between h0 h.1 h2 v

theorem chebW5_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 5 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW5_not_square_pos hy
  · have hsymm : chebW 5 (-y) = chebW 5 y := by
      have h := chebW_odd_neg 2 y
      simpa using h
    rw [← hsymm]
    exact chebW5_not_square_pos (y := -y) (by omega)

/-! ### 6. Degree 7 -/

theorem chebW7_between (y : Int) (hy : 2 ≤ y) :
    (8 * y ^ 3 - 7 * y) ^ 2 < chebW 7 y ∧
      chebW 7 y < (8 * y ^ 3 - 7 * y + 1) ^ 2 := by
  have hu : 4 ≤ y ^ 2 := y2_ge_four hy
  constructor
  · have hdiff : chebW 7 y - (8 * y ^ 3 - 7 * y) ^ 2 = 7 * (y ^ 2 - 1) := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < 7 * (y ^ 2 - 1) := Int.mul_pos (by decide) (by omega)
    omega
  · have hdiff : (8 * y ^ 3 - 7 * y + 1) ^ 2 - chebW 7 y =
        16 * y ^ 3 - 7 * y ^ 2 - 14 * y + 8 := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hdecomp : 16 * y ^ 3 - 7 * y ^ 2 - 14 * y + 8 =
        (y - 2) * (16 * y ^ 2 + 25 * y + 36) + 80 := by
      simp [Int.pow_succ, Int.pow_zero]
      grind
    have hquad : 0 ≤ 16 * y ^ 2 + 25 * y + 36 := by
      have hsq : 0 ≤ y ^ 2 := Int.sq_nonneg y
      omega
    have hmul : 0 ≤ (y - 2) * (16 * y ^ 2 + 25 * y + 36) :=
      Int.mul_nonneg (by omega) hquad
    omega

theorem chebW7_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 7 y ≠ v ^ 2 := by
  have h := chebW7_between y hy
  have h2 : chebW 7 y < (8 * y ^ 3 - 7 * y + 1) ^ 2 := h.2
  have h0 : 0 ≤ 8 * y ^ 3 - 7 * y := by
    have hu : 4 ≤ y ^ 2 := y2_ge_four hy
    have hlin : 0 ≤ 8 * y ^ 2 - 7 := by omega
    have heq : y * (8 * y ^ 2 - 7) = 8 * y ^ 3 - 7 * y := by
      simp [Int.pow_succ, Int.pow_zero]
      grind
    rw [← heq]
    exact Int.mul_nonneg (by omega) hlin
  exact no_square_of_between h0 h.1 h2 v

theorem chebW7_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 7 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW7_not_square_pos hy
  · have hsymm : chebW 7 (-y) = chebW 7 y := by
      have h := chebW_odd_neg 3 y
      simpa using h
    rw [← hsymm]
    exact chebW7_not_square_pos (y := -y) (by omega)

/-! ### 7. Degree 9 -/

theorem chebW9_between (y : Int) (hy : 2 ≤ y) :
    (16 * y ^ 4 - 18 * y ^ 2 + 4 - 1) ^ 2 < chebW 9 y ∧
      chebW 9 y < (16 * y ^ 4 - 18 * y ^ 2 + 4) ^ 2 := by
  have hu : 4 ≤ y ^ 2 := y2_ge_four hy
  constructor
  · have hdiff : chebW 9 y - (16 * y ^ 4 - 18 * y ^ 2 + 4 - 1) ^ 2 =
        12 * y ^ 2 * (y ^ 2 - 1) := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < 12 * y ^ 2 * (y ^ 2 - 1) :=
      Int.mul_pos (Int.mul_pos (by decide) (by omega)) (by omega)
    omega
  · have hdiff : (16 * y ^ 4 - 18 * y ^ 2 + 4) ^ 2 - chebW 9 y =
        20 * y ^ 4 - 24 * y ^ 2 + 7 := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < 20 * y ^ 4 - 24 * y ^ 2 + 7 := by
      have hlin : 0 < 20 * y ^ 2 - 24 := by omega
      have hmul : 0 < y ^ 2 * (20 * y ^ 2 - 24) := Int.mul_pos (by omega) hlin
      have heq : y ^ 2 * (20 * y ^ 2 - 24) = 20 * y ^ 4 - 24 * y ^ 2 := by
        simp [Int.pow_succ, Int.pow_zero]
        grind
      omega
    omega

theorem chebW9_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 9 y ≠ v ^ 2 := by
  have h := chebW9_between y hy
  have h2 : chebW 9 y < (16 * y ^ 4 - 18 * y ^ 2 + 4 - 1 + 1) ^ 2 := by
    have hrec : 16 * y ^ 4 - 18 * y ^ 2 + 4 - 1 + 1 = 16 * y ^ 4 - 18 * y ^ 2 + 4 := by omega
    rw [hrec]
    exact h.2
  have h0 : 0 ≤ 16 * y ^ 4 - 18 * y ^ 2 + 4 - 1 := by
    have hu : 4 ≤ y ^ 2 := y2_ge_four hy
    have hlin : 0 < 16 * y ^ 2 - 18 := by omega
    have hmul : 0 < y ^ 2 * (16 * y ^ 2 - 18) := Int.mul_pos (by omega) hlin
    have heq : y ^ 2 * (16 * y ^ 2 - 18) = 16 * y ^ 4 - 18 * y ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero]
      grind
    omega
  exact no_square_of_between h0 h.1 h2 v

theorem chebW9_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 9 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW9_not_square_pos hy
  · have hsymm : chebW 9 (-y) = chebW 9 y := by
      have h := chebW_odd_neg 4 y
      simpa using h
    rw [← hsymm]
    exact chebW9_not_square_pos (y := -y) (by omega)

/-! ### 8. Degree 11 (scaled by 4) -/

theorem chebW11_between_scaled (y : Int) (hy : 2 ≤ y) :
    (128 * y ^ 5 - 176 * y ^ 3 + 55 * y - 1) ^ 2 < 16 * chebW 11 y ∧
      16 * chebW 11 y < (128 * y ^ 5 - 176 * y ^ 3 + 55 * y) ^ 2 := by
  have hu : 4 ≤ y ^ 2 := y2_ge_four hy
  constructor
  · have hdiff : 16 * chebW 11 y - (128 * y ^ 5 - 176 * y ^ 3 + 55 * y - 1) ^ 2 =
        256 * y ^ 5 - 352 * y ^ 4 - 352 * y ^ 3 + 495 * y ^ 2 + 110 * y - 177 := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hdecomp : 256 * y ^ 5 - 352 * y ^ 4 - 352 * y ^ 3 + 495 * y ^ 2 + 110 * y - 177 =
        (160 * y ^ 4 - 209 * y ^ 2 + 43) +
          (y - 2) * (256 * y ^ 4 - 352 * y ^ 2 + 110) := by
      simp [Int.pow_succ, Int.pow_zero]
      grind
    have hA : 0 < 160 * y ^ 4 - 209 * y ^ 2 + 43 := by
      have hlin : 0 < 160 * y ^ 2 - 209 := by omega
      have hmul : 0 < y ^ 2 * (160 * y ^ 2 - 209) := Int.mul_pos (by omega) hlin
      have heq : y ^ 2 * (160 * y ^ 2 - 209) = 160 * y ^ 4 - 209 * y ^ 2 := by
        simp [Int.pow_succ, Int.pow_zero]
        grind
      omega
    have hB : 0 ≤ (y - 2) * (256 * y ^ 4 - 352 * y ^ 2 + 110) := by
      have hlin : 0 < 256 * y ^ 2 - 352 := by omega
      have hmul : 0 < y ^ 2 * (256 * y ^ 2 - 352) := Int.mul_pos (by omega) hlin
      have heq : y ^ 2 * (256 * y ^ 2 - 352) = 256 * y ^ 4 - 352 * y ^ 2 := by
        simp [Int.pow_succ, Int.pow_zero]
        grind
      have hq : 0 < 256 * y ^ 4 - 352 * y ^ 2 + 110 := by omega
      exact Int.mul_nonneg (by omega) (by omega)
    omega
  · have hdiff : (128 * y ^ 5 - 176 * y ^ 3 + 55 * y) ^ 2 - 16 * chebW 11 y =
        352 * y ^ 4 - 495 * y ^ 2 + 176 := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < 352 * y ^ 4 - 495 * y ^ 2 + 176 := by
      have h4 : 4 * y ^ 2 ≤ y ^ 4 := y4_ge_four_y2 hy
      have hmul : 352 * (4 * y ^ 2) ≤ 352 * y ^ 4 :=
        Int.mul_le_mul_of_nonneg_left h4 (by decide)
      omega
    omega

theorem chebW11_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 11 y ≠ v ^ 2 := by
  intro hv
  let Q : Int := 128 * y ^ 5 - 176 * y ^ 3 + 55 * y
  have hbetween := chebW11_between_scaled y hy
  have hQpos : 0 < Q := by
    have hy0 : 0 < y := by omega
    have hinner : 0 < 128 * y ^ 4 - 176 * y ^ 2 + 55 := by
      have hlin : 0 < 128 * y ^ 2 - 176 := by
        have hu : 4 ≤ y ^ 2 := y2_ge_four hy
        omega
      have hmul : 0 < y ^ 2 * (128 * y ^ 2 - 176) := Int.mul_pos (by omega) hlin
      have heq : y ^ 2 * (128 * y ^ 2 - 176) = 128 * y ^ 4 - 176 * y ^ 2 := by
        simp [Int.pow_succ, Int.pow_zero]
        grind
      omega
    have hQ : Q = y * (128 * y ^ 4 - 176 * y ^ 2 + 55) := by
      dsimp [Q]
      simp [Int.pow_succ, Int.pow_zero]
      grind
    rw [hQ]
    exact Int.mul_pos hy0 hinner
  have hQ0 : 0 ≤ Q - 1 := by omega
  have hlow : (Q - 1) ^ 2 < 16 * chebW 11 y := by
    dsimp [Q]
    exact hbetween.1
  have hup : 16 * chebW 11 y < (Q - 1 + 1) ^ 2 := by
    have hrec : Q - 1 + 1 = Q := by omega
    rw [hrec]
    dsimp [Q]
    exact hbetween.2
  have hs : 16 * chebW 11 y = (4 * v) ^ 2 := by
    rw [hv]
    simp [Int.pow_succ, Int.pow_zero]
    grind
  have hno := no_square_of_between hQ0 hlow hup (4 * v)
  exact hno hs

theorem chebW11_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 11 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW11_not_square_pos hy
  · have hsymm : chebW 11 (-y) = chebW 11 y := by
      have h := chebW_odd_neg 5 y
      simpa using h
    rw [← hsymm]
    exact chebW11_not_square_pos (y := -y) (by omega)

/-! ### 9. Degree 13 (scaled by 16) -/

theorem chebW13_between_scaled (y : Int) (hy : 2 ≤ y) :
    (1024 * y ^ 6 - 1664 * y ^ 4 + 728 * y ^ 2 - 65 - 1) ^ 2 < 256 * chebW 13 y ∧
      256 * chebW 13 y < (1024 * y ^ 6 - 1664 * y ^ 4 + 728 * y ^ 2 - 65) ^ 2 := by
  have hu : 4 ≤ y ^ 2 := y2_ge_four hy
  constructor
  · have hdiff : 256 * chebW 13 y -
        (1024 * y ^ 6 - 1664 * y ^ 4 + 728 * y ^ 2 - 65 - 1) ^ 2 =
        2048 * y ^ 6 - 4160 * y ^ 4 + 2912 * y ^ 2 - 1028 := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < 2048 * y ^ 6 - 4160 * y ^ 4 + 2912 * y ^ 2 - 1028 := by
      have hlin : 0 < 2048 * y ^ 2 - 4160 := by omega
      have hmul : 0 ≤ (y ^ 2) ^ 2 * (2048 * y ^ 2 - 4160) :=
        Int.mul_nonneg (Int.sq_nonneg (y ^ 2)) (by omega)
      have hlin2 : 0 < 2912 * y ^ 2 - 1028 := by omega
      have heq : (y ^ 2) ^ 2 * (2048 * y ^ 2 - 4160) + (2912 * y ^ 2 - 1028) =
          2048 * y ^ 6 - 4160 * y ^ 4 + 2912 * y ^ 2 - 1028 := by
        simp [Int.pow_succ, Int.pow_zero]
        grind
      omega
    omega
  · have hdiff : (1024 * y ^ 6 - 1664 * y ^ 4 + 728 * y ^ 2 - 65) ^ 2 - 256 * chebW 13 y =
        832 * y ^ 4 - 1456 * y ^ 2 + 897 := by
      simp [chebW, chebWk, Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < 832 * y ^ 4 - 1456 * y ^ 2 + 897 := by
      have h4 : 4 * y ^ 2 ≤ y ^ 4 := y4_ge_four_y2 hy
      have hmul : 832 * (4 * y ^ 2) ≤ 832 * y ^ 4 :=
        Int.mul_le_mul_of_nonneg_left h4 (by decide)
      omega
    omega

theorem chebW13_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 13 y ≠ v ^ 2 := by
  intro hv
  let Q : Int := 1024 * y ^ 6 - 1664 * y ^ 4 + 728 * y ^ 2 - 65
  have hbetween := chebW13_between_scaled y hy
  have hQpos : 0 < Q := by
    have hu : 4 ≤ y ^ 2 := y2_ge_four hy
    have hlin : 0 ≤ 1024 * y ^ 2 - 1664 := by omega
    have hprod : 0 ≤ y ^ 2 * (1024 * y ^ 2 - 1664) :=
      Int.mul_nonneg (by omega) hlin
    have hinner_ge : 728 ≤ 1024 * y ^ 4 - 1664 * y ^ 2 + 728 := by
      have heq : y ^ 2 * (1024 * y ^ 2 - 1664) = 1024 * y ^ 4 - 1664 * y ^ 2 := by
        simp [Int.pow_succ, Int.pow_zero]
        grind
      omega
    have hinner_pos : 0 < 1024 * y ^ 4 - 1664 * y ^ 2 + 728 := by omega
    have hprod2 : 65 < y ^ 2 * (1024 * y ^ 4 - 1664 * y ^ 2 + 728) := by
      have hle : 4 * (1024 * y ^ 4 - 1664 * y ^ 2 + 728) ≤
          y ^ 2 * (1024 * y ^ 4 - 1664 * y ^ 2 + 728) :=
        Int.mul_le_mul_of_nonneg_right hu (by omega)
      omega
    have hQ : Q = y ^ 2 * (1024 * y ^ 4 - 1664 * y ^ 2 + 728) - 65 := by
      dsimp [Q]
      simp [Int.pow_succ, Int.pow_zero]
      grind
    omega
  have hQ0 : 0 ≤ Q - 1 := by omega
  have hlow : (Q - 1) ^ 2 < 256 * chebW 13 y := by
    dsimp [Q]
    exact hbetween.1
  have hup : 256 * chebW 13 y < (Q - 1 + 1) ^ 2 := by
    have hrec : Q - 1 + 1 = Q := by omega
    rw [hrec]
    dsimp [Q]
    exact hbetween.2
  have hs : 256 * chebW 13 y = (16 * v) ^ 2 := by
    rw [hv]
    simp [Int.pow_succ, Int.pow_zero]
    grind
  have hno := no_square_of_between hQ0 hlow hup (16 * v)
  exact hno hs

theorem chebW13_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 13 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW13_not_square_pos hy
  · have hsymm : chebW 13 (-y) = chebW 13 y := by
      have h := chebW_odd_neg 6 y
      simpa using h
    rw [← hsymm]
    exact chebW13_not_square_pos (y := -y) (by omega)


end ChebyshevOddSquareRunge

/- ==================== embedded: lean\pure\ChebyshevOddSquareGeneral.lean ==================== -/
/-
  ChebyshevOddSquareGeneral.lean
  ------------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Entry 052: continuation of Entry 046's Runge-type square squeezes to higher odd
  Chebyshev quotients.  For odd `n`, `W_n(y) = T_n(y) / y` is the even polynomial defined
  here by the recurrence `W_1 = 1`, `W_3 = 4y^2 - 3`,
  `W_{2k+5} = (4y^2 - 2) W_{2k+3} - W_{2k+1}`.

  New results in this file: for `n = 15, 17, 19, 21` and every integer `y` with `|y| >= 2`,
  `W_n(y)` is not a perfect square.  Together with the results of Entry 046
  (`n = 3, 5, 7, 9, 11, 13`) this covers every odd `3 <= n <= 21`.
  The general all-odd-`n` statement remains open; this file does not claim it.

  Method.  For each `n` we use the polynomial part `A_n` of `m_n * sqrt(W_n(y))` (a
  Runge approximation), with `m_n = 8, 128, 64, 256` for `n = 15,17,19,21`; the scaled
  squares `(A_n(y))^2` and `(A_n(y)+1)^2` squeeze `m_n^2 W_n(y)` for all `y` above a
  small threshold.  The difference polynomials are verified explicitly and are positive
  because, after the substitution `t = y - y0`, all their coefficients are nonnegative.
  Small exceptional `y` values (`y = 2` for `n = 15`, `2 <= y <= 19` for `n = 19`) are
  checked by explicit integer brackets via kernel `decide` on the evaluated inequality.
-/

namespace ChebyshevOddSquareGeneral

/-! ### 1. Odd Chebyshev quotients and parity symmetry -/

def chebWk : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 4 * x * x - 3
  | k + 2, x => (4 * x * x - 2) * chebWk (k + 1) x - chebWk k x

def chebW (n : Nat) (y : Int) : Int := chebWk (n / 2) y

theorem chebWk_neg : ∀ (k : Nat) (y : Int), chebWk k (-y) = chebWk k y
  | 0, _ => rfl
  | 1, y => by simp [chebWk]; grind
  | k + 2, y => by
      rw [chebWk, chebWk, chebWk_neg (k + 1) y, chebWk_neg k y]
      have h : 4 * (-y) * (-y) - 2 = 4 * y * y - 2 := by grind
      rw [h]

theorem chebW_odd_neg (k : Nat) (y : Int) :
    chebW (2 * k + 1) (-y) = chebW (2 * k + 1) y := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [chebW, hdiv, chebWk_neg]

/-! ### 2. Square-gap criterion and nonnegative polynomial evaluation -/

theorem sq_lt_sq_iff_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 < b ^ 2 ↔ a < b := by
  constructor
  · intro h
    by_cases hab : a < b
    · exact hab
    · exfalso
      have hbale : b ≤ a := by omega
      have hsq : b * b ≤ a * a := Int.mul_le_mul hbale hbale hb ha
      have h1 : b ^ 2 = b * b := by simp [Int.pow_succ, Int.pow_zero]
      have h2 : a ^ 2 = a * a := by simp [Int.pow_succ, Int.pow_zero]
      rw [h1, h2] at h
      omega
  · intro h
    have hdiff : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by
      simp [Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < (b - a) * (b + a) := Int.mul_pos (by omega) (by omega)
    omega

theorem no_square_of_between {N a : Int} (ha : 0 ≤ a)
    (h1 : a ^ 2 < N) (h2 : N < (a + 1) ^ 2) :
    ∀ v : Int, N ≠ v ^ 2 := by
  intro v hv
  let w : Int := (v.natAbs : Int)
  have hw0 : 0 ≤ w := by
    dsimp [w]
    exact Int.natCast_nonneg v.natAbs
  have hw2 : w ^ 2 = v ^ 2 := by
    dsimp [w]
    have hnat : ((v.natAbs * v.natAbs : Nat) : Int) = v * v := Int.natAbs_mul_self
    calc
      ((v.natAbs : Int)) ^ 2 = ((v.natAbs * v.natAbs : Nat) : Int) := by
        rw [Int.pow_succ, Int.pow_one, Int.natCast_mul]
      _ = v * v := hnat
      _ = v ^ 2 := by rw [Int.pow_succ, Int.pow_one]
  have h1' : a ^ 2 < w ^ 2 := by
    have h := h1
    rw [hv, ← hw2] at h
    exact h
  have h2' : w ^ 2 < (a + 1) ^ 2 := by
    have h := h2
    rw [hv, ← hw2] at h
    exact h
  have haw : a < w := (sq_lt_sq_iff_of_nonneg ha hw0).mp h1'
  have ha1 : 0 ≤ a + 1 := by omega
  have hwa : w < a + 1 := (sq_lt_sq_iff_of_nonneg hw0 ha1).mp h2'
  omega

/-- Nonnegative coefficient list evaluated by Horner's rule in `t`. -/
def evalNatPoly (t : Int) : List Nat → Int
  | [] => 0
  | c :: cs => (c : Int) + t * evalNatPoly t cs

theorem evalNatPoly_nonneg (t : Int) (ht : 0 ≤ t) : ∀ (cs : List Nat), 0 ≤ evalNatPoly t cs
  | [] => by simp [evalNatPoly]
  | c :: cs => by
      have ih := evalNatPoly_nonneg t ht cs
      unfold evalNatPoly
      have hc : (0 : Int) ≤ (c : Int) := Int.natCast_nonneg c
      have hm := Int.mul_nonneg ht ih
      omega

theorem evalNatPoly_pos (t : Int) (ht : 0 ≤ t) (c : Nat) (cs : List Nat) (hc : 0 < c) :
    0 < evalNatPoly t (c :: cs) := by
  have ih := evalNatPoly_nonneg t ht cs
  unfold evalNatPoly
  have hc' : (0 : Int) < (c : Int) := by exact_mod_cast hc
  have hm := Int.mul_nonneg ht ih
  omega

/-- Scaled square-gap helper: `a^2 < m^2 W < (a+1)^2` implies `W` is not a square. -/
theorem chebW_not_square_of_scaled_bracket {n : Nat} {y v m a : Int}
    (ha : 0 ≤ a) (h1 : a ^ 2 < m ^ 2 * chebW n y)
    (h2 : m ^ 2 * chebW n y < (a + 1) ^ 2) : chebW n y ≠ v ^ 2 := by
  intro hv
  have hs : m ^ 2 * chebW n y = (m * v) ^ 2 := by
    rw [hv]
    simp [Int.pow_succ, Int.pow_zero]
    grind
  exact (no_square_of_between ha h1 h2 (m * v)) hs

/-- `|y| >= 2`, written without absolute values. -/
def AbsGeTwo (y : Int) : Prop := 2 ≤ y ∨ y ≤ -2

/-! ### 3. Explicit Runge approximants and positivity certificates -/

/-! #### `n = 15` (scaling `m = 8`, threshold `y >= 3`) -/

def A15 (y : Int) : Int := -175 * y + 1080 * y ^ 3 - 1920 * y ^ 5 + 1024 * y ^ 7

def coeffsA15 : List Nat := 1801563 :: [4476857, 4716792, 2731320, 938880, 191616, 21504, 1024]
def coeffsD15 : List Nat := 2810343 :: [6049914, 5347327, 2483136, 638928, 86400, 4800]
def coeffsE15 : List Nat := 792784 :: [2903800, 4086257, 2979504, 1238832, 296832, 38208, 2048]

theorem A15_eq (y : Int) :
    A15 y = evalNatPoly (y - 3) coeffsA15 := by
  simp [A15, coeffsA15, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D15_eq (y : Int) :
    64 * chebW 15 y - A15 y ^ 2 = evalNatPoly (y - 3) coeffsD15 := by
  simp [chebW, chebWk, A15, coeffsD15, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E15_eq (y : Int) :
    (A15 y + 1) ^ 2 - 64 * chebW 15 y = evalNatPoly (y - 3) coeffsE15 := by
  simp [chebW, chebWk, A15, coeffsE15, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A15_nonneg (y : Int) (hy : 3 ≤ y) : 0 ≤ A15 y := by
  rw [A15_eq]
  have ht : 0 ≤ y - 3 := by omega
  exact evalNatPoly_nonneg (y - 3) ht coeffsA15

theorem D15_pos (y : Int) (hy : 3 ≤ y) : 0 < 64 * chebW 15 y - A15 y ^ 2 := by
  rw [D15_eq]
  have ht : 0 ≤ y - 3 := by omega
  dsimp only [coeffsD15]
  exact evalNatPoly_pos (y - 3) ht 2810343 [6049914, 5347327, 2483136, 638928, 86400, 4800] (by decide)

theorem E15_pos (y : Int) (hy : 3 ≤ y) : 0 < (A15 y + 1) ^ 2 - 64 * chebW 15 y := by
  rw [E15_eq]
  have ht : 0 ≤ y - 3 := by omega
  dsimp only [coeffsE15]
  exact evalNatPoly_pos (y - 3) ht 792784 [2903800, 4086257, 2979504, 1238832, 296832, 38208, 2048] (by decide)

theorem chebW15_between (y : Int) (hy : 3 ≤ y) :
    A15 y ^ 2 < 64 * chebW 15 y ∧ 64 * chebW 15 y < (A15 y + 1) ^ 2 := by
  have hD := D15_pos y hy
  have hE := E15_pos y hy
  constructor <;> omega

theorem chebW15_not_square_ge_three {y v : Int} (hy : 3 ≤ y) :
    chebW 15 y ≠ v ^ 2 := by
  have hA := A15_nonneg y hy
  have hb := chebW15_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 15) (y := y) (v := v) (m := 8) (a := A15 y)
    hA hb.1 hb.2

theorem chebW15_not_square_at_two {v : Int} : chebW 15 2 ≠ v ^ 2 := by
  have hb : (77923 : Int) ^ 2 < 8 ^ 2 * chebW 15 2 ∧
      8 ^ 2 * chebW 15 2 < ((77923 : Int) + 1) ^ 2 := by decide
  exact chebW_not_square_of_scaled_bracket (n := 15) (y := 2) (v := v) (m := 8) (a := 77923)
    (by decide) hb.1 hb.2

theorem chebW15_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 15 y ≠ v ^ 2 := by
  by_cases h3 : 3 ≤ y
  · exact chebW15_not_square_ge_three h3
  · have hy2 : y = 2 := by omega
    subst y
    exact chebW15_not_square_at_two

theorem chebW15_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 15 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW15_not_square_pos hy
  · have hsymm : chebW 15 (-y) = chebW 15 y := by
      have h := chebW_odd_neg 7 y
      simpa using h
    rw [← hsymm]
    exact chebW15_not_square_pos (y := -y) (by omega)

/-! #### `n = 17` (scaling `m = 128`, threshold `y >= 2`) -/

def A17 (y : Int) : Int := 595 - 11424 * y ^ 2 + 47872 * y ^ 4 - 69632 * y ^ 6 + 32768 * y ^ 8

def coeffsA17 : List Nat := 4653011 :: [21671296, 43146080, 47962112, 32570112, 13844480, 3600384, 524288, 32768]
def coeffsD17 : List Nat := 4864023 :: [17891072, 26337216, 19845120, 8051200, 1671168, 139264]
def coeffsE17 : List Nat := 4442000 :: [25451520, 59954944, 76079104, 57089024, 26017792, 7061504, 1048576, 65536]

theorem A17_eq (y : Int) :
    A17 y = evalNatPoly (y - 2) coeffsA17 := by
  simp [A17, coeffsA17, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D17_eq (y : Int) :
    16384 * chebW 17 y - A17 y ^ 2 = evalNatPoly (y - 2) coeffsD17 := by
  simp [chebW, chebWk, A17, coeffsD17, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E17_eq (y : Int) :
    (A17 y + 1) ^ 2 - 16384 * chebW 17 y = evalNatPoly (y - 2) coeffsE17 := by
  simp [chebW, chebWk, A17, coeffsE17, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A17_nonneg (y : Int) (hy : 2 ≤ y) : 0 ≤ A17 y := by
  rw [A17_eq]
  have ht : 0 ≤ y - 2 := by omega
  exact evalNatPoly_nonneg (y - 2) ht coeffsA17

theorem D17_pos (y : Int) (hy : 2 ≤ y) : 0 < 16384 * chebW 17 y - A17 y ^ 2 := by
  rw [D17_eq]
  have ht : 0 ≤ y - 2 := by omega
  dsimp only [coeffsD17]
  exact evalNatPoly_pos (y - 2) ht 4864023 [17891072, 26337216, 19845120, 8051200, 1671168, 139264] (by decide)

theorem E17_pos (y : Int) (hy : 2 ≤ y) : 0 < (A17 y + 1) ^ 2 - 16384 * chebW 17 y := by
  rw [E17_eq]
  have ht : 0 ≤ y - 2 := by omega
  dsimp only [coeffsE17]
  exact evalNatPoly_pos (y - 2) ht 4442000 [25451520, 59954944, 76079104, 57089024, 26017792, 7061504, 1048576, 65536] (by decide)

theorem chebW17_between (y : Int) (hy : 2 ≤ y) :
    A17 y ^ 2 < 16384 * chebW 17 y ∧ 16384 * chebW 17 y < (A17 y + 1) ^ 2 := by
  have hD := D17_pos y hy
  have hE := E17_pos y hy
  constructor <;> omega

theorem chebW17_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 17 y ≠ v ^ 2 := by
  have hA := A17_nonneg y hy
  have hb := chebW17_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 17) (y := y) (v := v) (m := 128) (a := A17 y)
    hA hb.1 hb.2

theorem chebW17_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 17 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW17_not_square_pos hy
  · have hsymm : chebW 17 (-y) = chebW 17 y := by
      have h := chebW_odd_neg 8 y
      simpa using h
    rw [← hsymm]
    exact chebW17_not_square_pos (y := -y) (by omega)

/-! #### `n = 19` (scaling `m = 64`, threshold `y >= 20`) -/

def A19 (y : Int) : Int := -1 + 1995 * y - 20064 * y ^ 3 + 63232 * y ^ 5 - 77824 * y ^ 7 + 32768 * y ^ 9

def coeffsA19 : List Nat := 16677803461927899 :: [7514932609525195, 1504724724556160, 175725206507936, 13190273203200, 659949221632, 22009200640, 471781376, 5898240, 32768]
def coeffsD19 : List Nat := 5629377378103975 :: [3922818168738990, 1063229535920135, 156620971833152, 14193325335616, 832098000384, 31818195456, 769236992, 10706944, 65536]
def coeffsE19 : List Nat := 27726229545751824 :: [11107047050311400, 1946219913192185, 194829441182720, 12187221070784, 487800442880, 12200205824, 174325760, 1089536]

theorem A19_eq (y : Int) :
    A19 y = evalNatPoly (y - 20) coeffsA19 := by
  simp [A19, coeffsA19, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D19_eq (y : Int) :
    4096 * chebW 19 y - A19 y ^ 2 = evalNatPoly (y - 20) coeffsD19 := by
  simp [chebW, chebWk, A19, coeffsD19, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E19_eq (y : Int) :
    (A19 y + 1) ^ 2 - 4096 * chebW 19 y = evalNatPoly (y - 20) coeffsE19 := by
  simp [chebW, chebWk, A19, coeffsE19, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A19_nonneg (y : Int) (hy : 20 ≤ y) : 0 ≤ A19 y := by
  rw [A19_eq]
  have ht : 0 ≤ y - 20 := by omega
  exact evalNatPoly_nonneg (y - 20) ht coeffsA19

theorem D19_pos (y : Int) (hy : 20 ≤ y) : 0 < 4096 * chebW 19 y - A19 y ^ 2 := by
  rw [D19_eq]
  have ht : 0 ≤ y - 20 := by omega
  dsimp only [coeffsD19]
  exact evalNatPoly_pos (y - 20) ht 5629377378103975 [3922818168738990, 1063229535920135, 156620971833152, 14193325335616, 832098000384, 31818195456, 769236992, 10706944, 65536] (by decide)

theorem E19_pos (y : Int) (hy : 20 ≤ y) : 0 < (A19 y + 1) ^ 2 - 4096 * chebW 19 y := by
  rw [E19_eq]
  have ht : 0 ≤ y - 20 := by omega
  dsimp only [coeffsE19]
  exact evalNatPoly_pos (y - 20) ht 27726229545751824 [11107047050311400, 1946219913192185, 194829441182720, 12187221070784, 487800442880, 12200205824, 174325760, 1089536] (by decide)

theorem chebW19_between (y : Int) (hy : 20 ≤ y) :
    A19 y ^ 2 < 4096 * chebW 19 y ∧ 4096 * chebW 19 y < (A19 y + 1) ^ 2 := by
  have hD := D19_pos y hy
  have hE := E19_pos y hy
  constructor <;> omega

theorem chebW19_not_square_of_bracket {y v : Int} {a : Int} (ha : 0 ≤ a)
    (h1 : a ^ 2 < 64 ^ 2 * chebW 19 y) (h2 : 64 ^ 2 * chebW 19 y < (a + 1) ^ 2) :
    chebW 19 y ≠ v ^ 2 :=
  chebW_not_square_of_scaled_bracket (n := 19) (y := y) (v := v) (m := 64) (a := a) ha h1 h2

theorem chebW19_not_square_small {y v : Int} (hy2 : 2 ≤ y) (hy20 : y < 20) :
    chebW 19 y ≠ v ^ 2 := by
  have hcases : y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13 ∨ y = 14 ∨ y = 15 ∨ y = 16 ∨ y = 17 ∨ y = 18 ∨ y = 19 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chebW19_not_square_of_bracket (y := 2) (a := 8682637)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 3) (a := 489601083)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 4) (a := 7378339623)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 5) (a := 58115101971)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 6) (a := 308927573439)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 7) (a := 1259271455978)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 8) (a := 4236899483221)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 9) (a := 12326483981761)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 10) (a := 31996063155948)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 11) (a := 75758817236375)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 12) (a := 166302807446914)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 13) (a := 342628328411757)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 14) (a := 668851433142296)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 15) (a := 1246462989113923)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 16) (a := 2230975314164910)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 17) (a := 3854043022023450)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 18) (a := 6452311179194693)
      (by decide) (by decide) (by decide)
  · exact chebW19_not_square_of_bracket (y := 19) (a := 10504422237717232)
      (by decide) (by decide) (by decide)

theorem chebW19_not_square_ge_twenty {y v : Int} (hy : 20 ≤ y) : chebW 19 y ≠ v ^ 2 := by
  have hA := A19_nonneg y hy
  have hb := chebW19_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 19) (y := y) (v := v) (m := 64) (a := A19 y)
    hA hb.1 hb.2

theorem chebW19_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 19 y ≠ v ^ 2 := by
  by_cases h20 : y < 20
  · exact chebW19_not_square_small hy h20
  · exact chebW19_not_square_ge_twenty (by omega)

theorem chebW19_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 19 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW19_not_square_pos hy
  · have hsymm : chebW 19 (-y) = chebW 19 y := by
      have h := chebW_odd_neg 9 y
      simpa using h
    rw [← hsymm]
    exact chebW19_not_square_pos (y := -y) (by omega)

/-! #### `n = 21` (scaling `m = 256`, threshold `y >= 2`) -/

def A21 (y : Int) : Int := -1324 + 38808 * y ^ 2 - 256256 * y ^ 4 + 645120 * y ^ 6 - 688128 * y ^ 8 + 262144 * y ^ 10

def coeffsA21 : List Nat := 129616180 :: [753352288, 1935490968, 2894575616, 2790962944, 1813389312, 804378624, 240648192, 46497792, 5242880, 262144]
def coeffsD21 : List Nat := 62541168 :: [558622976, 1922750016, 3563056640, 4036066752, 2958770176, 1433202688, 455606272, 91389952, 10485760, 524288]
def coeffsE21 : List Nat := 196691193 :: [948081600, 1948231920, 2226094592, 1545859136, 668008448, 175554560, 25690112, 1605632]

theorem A21_eq (y : Int) :
    A21 y = evalNatPoly (y - 2) coeffsA21 := by
  simp [A21, coeffsA21, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D21_eq (y : Int) :
    65536 * chebW 21 y - A21 y ^ 2 = evalNatPoly (y - 2) coeffsD21 := by
  simp [chebW, chebWk, A21, coeffsD21, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E21_eq (y : Int) :
    (A21 y + 1) ^ 2 - 65536 * chebW 21 y = evalNatPoly (y - 2) coeffsE21 := by
  simp [chebW, chebWk, A21, coeffsE21, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A21_nonneg (y : Int) (hy : 2 ≤ y) : 0 ≤ A21 y := by
  rw [A21_eq]
  have ht : 0 ≤ y - 2 := by omega
  exact evalNatPoly_nonneg (y - 2) ht coeffsA21

theorem D21_pos (y : Int) (hy : 2 ≤ y) : 0 < 65536 * chebW 21 y - A21 y ^ 2 := by
  rw [D21_eq]
  have ht : 0 ≤ y - 2 := by omega
  dsimp only [coeffsD21]
  exact evalNatPoly_pos (y - 2) ht 62541168 [558622976, 1922750016, 3563056640, 4036066752, 2958770176, 1433202688, 455606272, 91389952, 10485760, 524288] (by decide)

theorem E21_pos (y : Int) (hy : 2 ≤ y) : 0 < (A21 y + 1) ^ 2 - 65536 * chebW 21 y := by
  rw [E21_eq]
  have ht : 0 ≤ y - 2 := by omega
  dsimp only [coeffsE21]
  exact evalNatPoly_pos (y - 2) ht 196691193 [948081600, 1948231920, 2226094592, 1545859136, 668008448, 175554560, 25690112, 1605632] (by decide)

theorem chebW21_between (y : Int) (hy : 2 ≤ y) :
    A21 y ^ 2 < 65536 * chebW 21 y ∧ 65536 * chebW 21 y < (A21 y + 1) ^ 2 := by
  have hD := D21_pos y hy
  have hE := E21_pos y hy
  constructor <;> omega

theorem chebW21_not_square_pos {y v : Int} (hy : 2 ≤ y) : chebW 21 y ≠ v ^ 2 := by
  have hA := A21_nonneg y hy
  have hb := chebW21_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 21) (y := y) (v := v) (m := 256) (a := A21 y)
    hA hb.1 hb.2

theorem chebW21_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 21 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · exact chebW21_not_square_pos hy
  · have hsymm : chebW 21 (-y) = chebW 21 y := by
      have h := chebW_odd_neg 10 y
      simpa using h
    rw [← hsymm]
    exact chebW21_not_square_pos (y := -y) (by omega)



end ChebyshevOddSquareGeneral

/- ==================== embedded: lean\pure\ChebyshevOddSquareGeneral2.lean ==================== -/
/-
  ChebyshevOddSquareGeneral2.lean
  ------------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Entry 057: continuation of the Runge-type square squeezes for odd Chebyshev quotients
  `W_n(y) = T_n(y) / y`.  Entry 046 proved non-squareness for n = 3,5,7,9,11,13 and
  Entry 052 for n = 15,17,19,21.  This file extends the verified range through n = 33:
  for every odd n with 3 <= n <= 33 and every integer y with |y| >= 2, W_n(y) is not a
  perfect square (the new degrees are n = 23,25,27,29,31,33).

  Method.  For n = 23,25,27,29,31,33 we take the polynomial part A_n of m_n * sqrt(W_n(y)),
  with m_n = 128,1024,512,2048,1024,32768 respectively, and verify the two scaled-square
  squeeze inequalities
      A_n(y)^2 < m_n^2 W_n(y) < (A_n(y)+1)^2
  above small thresholds y0 = 31,4,112,4,208,15.  The difference polynomials are certified by
  explicit nonnegative coefficient lists after the substitution t = y - y0.  Small y
  values are handled by explicit integer square brackets for n = 23,25,29,33, and by a
  reflected `List.all`/`decide` certificate for n = 27 (110 values) and n = 31 (206 values).  Negative y are reduced by `W_n(-y) = W_n(y)`.

  The general all-odd-n theorem remains open; this file only extends the finite range.
-/

set_option maxRecDepth 200000

namespace ChebyshevOddSquareGeneral2

/-! ### 1. Odd Chebyshev quotients and parity symmetry -/

def chebWk : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 4 * x * x - 3
  | k + 2, x => (4 * x * x - 2) * chebWk (k + 1) x - chebWk k x

def chebW (n : Nat) (y : Int) : Int := chebWk (n / 2) y

theorem chebWk_neg : ∀ (k : Nat) (y : Int), chebWk k (-y) = chebWk k y
  | 0, _ => rfl
  | 1, y => by simp [chebWk]; grind
  | k + 2, y => by
      rw [chebWk, chebWk, chebWk_neg (k + 1) y, chebWk_neg k y]
      have h : 4 * (-y) * (-y) - 2 = 4 * y * y - 2 := by grind
      rw [h]

theorem chebW_odd_neg (k : Nat) (y : Int) :
    chebW (2 * k + 1) (-y) = chebW (2 * k + 1) y := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [chebW, hdiv, chebWk_neg]

/-! ### 2. Square-gap criterion and nonnegative polynomial evaluation -/

theorem sq_lt_sq_iff_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 < b ^ 2 ↔ a < b := by
  constructor
  · intro h
    by_cases hab : a < b
    · exact hab
    · exfalso
      have hbale : b ≤ a := by omega
      have hsq : b * b ≤ a * a := Int.mul_le_mul hbale hbale hb ha
      have h1 : b ^ 2 = b * b := by simp [Int.pow_succ, Int.pow_zero]
      have h2 : a ^ 2 = a * a := by simp [Int.pow_succ, Int.pow_zero]
      rw [h1, h2] at h
      omega
  · intro h
    have hdiff : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by
      simp [Int.pow_succ, Int.pow_zero]
      grind
    have hpos : 0 < (b - a) * (b + a) := Int.mul_pos (by omega) (by omega)
    omega

theorem no_square_of_between {N a : Int} (ha : 0 ≤ a)
    (h1 : a ^ 2 < N) (h2 : N < (a + 1) ^ 2) :
    ∀ v : Int, N ≠ v ^ 2 := by
  intro v hv
  let w : Int := (v.natAbs : Int)
  have hw0 : 0 ≤ w := by
    dsimp [w]
    exact Int.natCast_nonneg v.natAbs
  have hw2 : w ^ 2 = v ^ 2 := by
    dsimp [w]
    have hnat : ((v.natAbs * v.natAbs : Nat) : Int) = v * v := Int.natAbs_mul_self
    calc
      ((v.natAbs : Int)) ^ 2 = ((v.natAbs * v.natAbs : Nat) : Int) := by
        rw [Int.pow_succ, Int.pow_one, Int.natCast_mul]
      _ = v * v := hnat
      _ = v ^ 2 := by rw [Int.pow_succ, Int.pow_one]
  have h1' : a ^ 2 < w ^ 2 := by
    have h := h1
    rw [hv, ← hw2] at h
    exact h
  have h2' : w ^ 2 < (a + 1) ^ 2 := by
    have h := h2
    rw [hv, ← hw2] at h
    exact h
  have haw : a < w := (sq_lt_sq_iff_of_nonneg ha hw0).mp h1'
  have ha1 : 0 ≤ a + 1 := by omega
  have hwa : w < a + 1 := (sq_lt_sq_iff_of_nonneg hw0 ha1).mp h2'
  omega

/-- Nonnegative coefficient list evaluated by Horner's rule in `t`. -/
def evalNatPoly (t : Int) : List Nat → Int
  | [] => 0
  | c :: cs => (c : Int) + t * evalNatPoly t cs

theorem evalNatPoly_nonneg (t : Int) (ht : 0 ≤ t) : ∀ (cs : List Nat), 0 ≤ evalNatPoly t cs
  | [] => by simp [evalNatPoly]
  | c :: cs => by
      have ih := evalNatPoly_nonneg t ht cs
      unfold evalNatPoly
      have hc : (0 : Int) ≤ (c : Int) := Int.natCast_nonneg c
      have hm := Int.mul_nonneg ht ih
      omega

theorem evalNatPoly_pos (t : Int) (ht : 0 ≤ t) (c : Nat) (cs : List Nat) (hc : 0 < c) :
    0 < evalNatPoly t (c :: cs) := by
  have ih := evalNatPoly_nonneg t ht cs
  unfold evalNatPoly
  have hc' : (0 : Int) < (c : Int) := by exact_mod_cast hc
  have hm := Int.mul_nonneg ht ih
  omega

/-- Scaled square-gap helper: `a^2 < m^2 W < (a+1)^2` implies `W` is not a square. -/
theorem chebW_not_square_of_scaled_bracket {n : Nat} {y v m a : Int}
    (ha : 0 ≤ a) (h1 : a ^ 2 < m ^ 2 * chebW n y)
    (h2 : m ^ 2 * chebW n y < (a + 1) ^ 2) : chebW n y ≠ v ^ 2 := by
  intro hv
  have hs : m ^ 2 * chebW n y = (m * v) ^ 2 := by
    rw [hv]
    simp [Int.pow_succ, Int.pow_zero]
    grind
  exact (no_square_of_between ha h1 h2 (m * v)) hs

/-- `|y| >= 2`, written without absolute values. -/
def AbsGeTwo (y : Int) : Prop := 2 ≤ y ∨ y ≤ -2


/-! #### `n = 23` (scaling `m = 128`, threshold `y >= 31`) -/

def A23 (y : Int) : Int := -5313 * y + 78936 * y ^ 3 - 382720 * y ^ 5 + 800768 * y ^ 7 - 753664 * y ^ 9 + 262144 * y ^ 11

def coeffsA23 : List Nat := 6640775196401427253321 :: [2357686847872479836999, 380458368855391900152, 36834584235122488920, 2377330178531207936, 107398356476870912, 3465405765613568, 79865438418944, 1288362491904, 13854867456, 89391104, 262144]

def coeffsD23 : List Nat := 12933365138843337792303 :: [4174556673740867617154, 606307232399104045791, 52179799243563907648, 2946811959397278960, 114108156649085312, 3068241314837440, 56568750669824, 684390596608, 4906352640, 15826944]

def coeffsE23 : List Nat := 348185253959516714340 :: [540817022004092056844, 154609505311679754513, 21489369226681070192, 1807848397665136912, 100688556304656512, 3862570216389696, 103162126168064, 1892334387200, 22803382272, 162955264, 524288]

theorem A23_eq (y : Int) :
    A23 y = evalNatPoly (y - 31) coeffsA23 := by
  simp [A23, coeffsA23, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D23_eq (y : Int) :
    16384 * chebW 23 y - A23 y ^ 2 = evalNatPoly (y - 31) coeffsD23 := by
  simp [chebW, chebWk, A23, coeffsD23, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E23_eq (y : Int) :
    (A23 y + 1) ^ 2 - 16384 * chebW 23 y = evalNatPoly (y - 31) coeffsE23 := by
  simp [chebW, chebWk, A23, coeffsE23, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A23_nonneg (y : Int) (hy : 31 ≤ y) : 0 ≤ A23 y := by
  rw [A23_eq]
  have ht : 0 ≤ y - 31 := by omega
  exact evalNatPoly_nonneg (y - 31) ht coeffsA23

theorem D23_pos (y : Int) (hy : 31 ≤ y) : 0 < 16384 * chebW 23 y - A23 y ^ 2 := by
  rw [D23_eq]
  have ht : 0 ≤ y - 31 := by omega
  dsimp only [coeffsD23]
  exact evalNatPoly_pos (y - 31) ht 12933365138843337792303 [4174556673740867617154, 606307232399104045791, 52179799243563907648, 2946811959397278960, 114108156649085312, 3068241314837440, 56568750669824, 684390596608, 4906352640, 15826944] (by decide)

theorem E23_pos (y : Int) (hy : 31 ≤ y) : 0 < (A23 y + 1) ^ 2 - 16384 * chebW 23 y := by
  rw [E23_eq]
  have ht : 0 ≤ y - 31 := by omega
  dsimp only [coeffsE23]
  exact evalNatPoly_pos (y - 31) ht 348185253959516714340 [540817022004092056844, 154609505311679754513, 21489369226681070192, 1807848397665136912, 100688556304656512, 3862570216389696, 103162126168064, 1892334387200, 22803382272, 162955264, 524288] (by decide)

theorem chebW23_between (y : Int) (hy : 31 ≤ y) :
    A23 y ^ 2 < 16384 * chebW 23 y ∧ 16384 * chebW 23 y < (A23 y + 1) ^ 2 := by
  have hD := D23_pos y hy
  have hE := E23_pos y hy
  constructor <;> omega

theorem chebW23_not_square_pos {y v : Int} (hy : 31 ≤ y) : chebW 23 y ≠ v ^ 2 := by
  have hA := A23_nonneg y hy
  have hb := chebW23_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 23) (y := y) (v := v) (m := 128) (a := A23 y) hA hb.1 hb.2

theorem chebW23_not_square_of_bracket {y v : Int} {a : Int} (ha : 0 ≤ a)
    (h1 : a ^ 2 < 16384 * chebW 23 y) (h2 : 16384 * chebW 23 y < (a + 1) ^ 2) :
    chebW 23 y ≠ v ^ 2 :=
  chebW_not_square_of_scaled_bracket (n := 23) (y := y) (v := v) (m := 128) (a := a) ha h1 h2

theorem chebW23_not_square_small {y v : Int} (hy2 : 2 ≤ y) (hylt : y < 31) :
    chebW 23 y ≠ v ^ 2 := by
  have hcases : y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13 ∨ y = 14 ∨ y = 15 ∨ y = 16 ∨ y = 17 ∨ y = 18 ∨ y = 19 ∨ y = 20 ∨ y = 21 ∨ y = 22 ∨ y = 23 ∨ y = 24 ∨ y = 25 ∨ y = 26 ∨ y = 27 ∨ y = 28 ∨ y = 29 ∨ y = 30 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · exact chebW23_not_square_of_bracket (y := 2) (a := 241867085)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 3) (a := 33264048655)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 4) (a := 914676040451)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 5) (a := 11389373840441)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 6) (a := 87731079548351)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 7) (a := 488584342394789)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 8) (a := 2152311575546363)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 9) (a := 7938179121503442)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 10) (a := 25468705486882873)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 11) (a := 73031185462574143)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 12) (a := 190915043495008502)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 13) (a := 461861969995540077)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 14) (a := 1046081930814278836)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 15) (a := 2238644752358329307)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 16) (a := 4560109176248087537)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 17) (a := 8895124615374462216)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 18) (a := 16698571359089663791)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 19) (a := 30294739164329216630)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 20) (a := 53302238990967381741)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 21) (a := 91225965516846138532)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 22) (a := 152267656887832789931)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 23) (a := 248418621272046271506)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 24) (a := 396912216010090126825)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 25) (a := 622129883763733242176)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 26) (a := 958073190806929817127)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 27) (a := 1451535605682259305646)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 28) (a := 2166131942533636437221)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 29) (a := 3187370723657281779420)
      (by decide) (by decide) (by decide)

  · exact chebW23_not_square_of_bracket (y := 30) (a := 4628985451786195112611)
      (by decide) (by decide) (by decide)

theorem chebW23_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 23 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · by_cases hlt : y < 31
    · exact chebW23_not_square_small (by omega) hlt
    · exact chebW23_not_square_pos (by omega)
  · have hsymm : chebW 23 (-y) = chebW 23 y := by
      have h := chebW_odd_neg 11 y
      simpa using h
    rw [← hsymm]
    by_cases hlt : -y < 31
    · exact chebW23_not_square_small (by omega) hlt
    · exact chebW23_not_square_pos (by omega)

/-! #### `n = 25` (scaling `m = 1024`, threshold `y >= 4`) -/

def A25 (y : Int) : Int := 5775 - 240240 * y ^ 2 + 2288000 * y ^ 4 - 8704000 * y ^ 6 + 15564800 * y ^ 8 - 13107200 * y ^ 10 + 4194304 * y ^ 12

def coeffsA25 : List Nat := 57609833869199 :: [178733710060672, 253368255899024, 217004197713920, 125067109329280, 51099114176512, 15176520380416, 3301448876032, 522080583680, 58531512320, 4416077824, 201326592, 4194304]

def coeffsD25 : List Nat := 67402482036255 :: [175468134222080, 204637420808480, 140787848519680, 63276482900480, 19412740505600, 4117138944000, 596049920000, 56375296000, 3145728000, 78643200]

def coeffsE25 : List Nat := 47817185702144 :: [181999285899264, 302099090989568, 293220546908160, 186857735758080, 82785487847424, 26235901816832, 6006847832064, 987785871360, 113917296640, 8753512448, 402653184, 8388608]

theorem A25_eq (y : Int) :
    A25 y = evalNatPoly (y - 4) coeffsA25 := by
  simp [A25, coeffsA25, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D25_eq (y : Int) :
    1048576 * chebW 25 y - A25 y ^ 2 = evalNatPoly (y - 4) coeffsD25 := by
  simp [chebW, chebWk, A25, coeffsD25, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E25_eq (y : Int) :
    (A25 y + 1) ^ 2 - 1048576 * chebW 25 y = evalNatPoly (y - 4) coeffsE25 := by
  simp [chebW, chebWk, A25, coeffsE25, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A25_nonneg (y : Int) (hy : 4 ≤ y) : 0 ≤ A25 y := by
  rw [A25_eq]
  have ht : 0 ≤ y - 4 := by omega
  exact evalNatPoly_nonneg (y - 4) ht coeffsA25

theorem D25_pos (y : Int) (hy : 4 ≤ y) : 0 < 1048576 * chebW 25 y - A25 y ^ 2 := by
  rw [D25_eq]
  have ht : 0 ≤ y - 4 := by omega
  dsimp only [coeffsD25]
  exact evalNatPoly_pos (y - 4) ht 67402482036255 [175468134222080, 204637420808480, 140787848519680, 63276482900480, 19412740505600, 4117138944000, 596049920000, 56375296000, 3145728000, 78643200] (by decide)

theorem E25_pos (y : Int) (hy : 4 ≤ y) : 0 < (A25 y + 1) ^ 2 - 1048576 * chebW 25 y := by
  rw [E25_eq]
  have ht : 0 ≤ y - 4 := by omega
  dsimp only [coeffsE25]
  exact evalNatPoly_pos (y - 4) ht 47817185702144 [181999285899264, 302099090989568, 293220546908160, 186857735758080, 82785487847424, 26235901816832, 6006847832064, 987785871360, 113917296640, 8753512448, 402653184, 8388608] (by decide)

theorem chebW25_between (y : Int) (hy : 4 ≤ y) :
    A25 y ^ 2 < 1048576 * chebW 25 y ∧ 1048576 * chebW 25 y < (A25 y + 1) ^ 2 := by
  have hD := D25_pos y hy
  have hE := E25_pos y hy
  constructor <;> omega

theorem chebW25_not_square_pos {y v : Int} (hy : 4 ≤ y) : chebW 25 y ≠ v ^ 2 := by
  have hA := A25_nonneg y hy
  have hb := chebW25_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 25) (y := y) (v := v) (m := 1024) (a := A25 y) hA hb.1 hb.2

theorem chebW25_not_square_of_bracket {y v : Int} {a : Int} (ha : 0 ≤ a)
    (h1 : a ^ 2 < 1048576 * chebW 25 y) (h2 : 1048576 * chebW 25 y < (a + 1) ^ 2) :
    chebW 25 y ≠ v ^ 2 :=
  chebW_not_square_of_scaled_bracket (n := 25) (y := y) (v := v) (m := 1024) (a := a) ha h1 h2

theorem chebW25_not_square_small {y v : Int} (hy2 : 2 ≤ y) (hylt : y < 4) :
    chebW 25 y ≠ v ^ 2 := by
  have hcases : y = 2 ∨ y = 3 := by omega
  rcases hcases with rfl | rfl

  · exact chebW25_not_square_of_bracket (y := 2) (a := 7221282001)
      (by decide) (by decide) (by decide)

  · exact chebW25_not_square_of_bracket (y := 3) (a := 1551016667680)
      (by decide) (by decide) (by decide)

theorem chebW25_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 25 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · by_cases hlt : y < 4
    · exact chebW25_not_square_small (by omega) hlt
    · exact chebW25_not_square_pos (by omega)
  · have hsymm : chebW 25 (-y) = chebW 25 y := by
      have h := chebW_odd_neg 12 y
      simpa using h
    rw [← hsymm]
    by_cases hlt : -y < 4
    · exact chebW25_not_square_small (by omega) hlt
    · exact chebW25_not_square_pos (by omega)

/-! #### `n = 27` (scaling `m = 512`, threshold `y >= 112`) -/

def A27 (y : Int) : Int := -1 + 27027 * y - 555984 * y ^ 3 + 3818880 * y ^ 5 - 11907072 * y ^ 7 + 18579456 * y ^ 9 - 14155776 * y ^ 11 + 4194304 * y ^ 13

def coeffsA27 : List Nat := 1829689296992256715044467734949967 :: [212383441842108601609576872671635, 11378116116370146452946641846016, 372510698653667937609874048048, 8315229099351454115222259712, 133641298441524316383888768, 1591006255260686548795392, 14205707004128357142528, 95129142969632292864, 471877259684970496, 1685293367296000, 4103827095552, 6106906624, 4194304]

def coeffsD27 : List Nat := 20421875672452829271843648849823 :: [34861157316594710075465966212934, 3608294452066864357295496778647, 175121360863725421669120643168, 5181199671732995555585482976, 103717087324408711525976832, 1478163391000186906584576, 15371486250038763233280, 117489643837826666496, 654986530560868352, 2597094735921152, 6951980236800, 11279532032, 8388608]

def coeffsE27 : List Nat := 3638956718312060600817091821050112 :: [389905726367622493143687779130336, 19147937780673428548597786913385, 569900036443610453550627452928, 11449258526969912674859036448, 163565509558639921241800704, 1703849119521186191006208, 13039927758217951051776, 72768642101437919232, 288767988809072640, 773491998670848, 1255673954304, 934281216]

theorem A27_eq (y : Int) :
    A27 y = evalNatPoly (y - 112) coeffsA27 := by
  simp [A27, coeffsA27, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D27_eq (y : Int) :
    262144 * chebW 27 y - A27 y ^ 2 = evalNatPoly (y - 112) coeffsD27 := by
  simp [chebW, chebWk, A27, coeffsD27, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E27_eq (y : Int) :
    (A27 y + 1) ^ 2 - 262144 * chebW 27 y = evalNatPoly (y - 112) coeffsE27 := by
  simp [chebW, chebWk, A27, coeffsE27, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A27_nonneg (y : Int) (hy : 112 ≤ y) : 0 ≤ A27 y := by
  rw [A27_eq]
  have ht : 0 ≤ y - 112 := by omega
  exact evalNatPoly_nonneg (y - 112) ht coeffsA27

theorem D27_pos (y : Int) (hy : 112 ≤ y) : 0 < 262144 * chebW 27 y - A27 y ^ 2 := by
  rw [D27_eq]
  have ht : 0 ≤ y - 112 := by omega
  dsimp only [coeffsD27]
  exact evalNatPoly_pos (y - 112) ht 20421875672452829271843648849823 [34861157316594710075465966212934, 3608294452066864357295496778647, 175121360863725421669120643168, 5181199671732995555585482976, 103717087324408711525976832, 1478163391000186906584576, 15371486250038763233280, 117489643837826666496, 654986530560868352, 2597094735921152, 6951980236800, 11279532032, 8388608] (by decide)

theorem E27_pos (y : Int) (hy : 112 ≤ y) : 0 < (A27 y + 1) ^ 2 - 262144 * chebW 27 y := by
  rw [E27_eq]
  have ht : 0 ≤ y - 112 := by omega
  dsimp only [coeffsE27]
  exact evalNatPoly_pos (y - 112) ht 3638956718312060600817091821050112 [389905726367622493143687779130336, 19147937780673428548597786913385, 569900036443610453550627452928, 11449258526969912674859036448, 163565509558639921241800704, 1703849119521186191006208, 13039927758217951051776, 72768642101437919232, 288767988809072640, 773491998670848, 1255673954304, 934281216] (by decide)

theorem chebW27_between (y : Int) (hy : 112 ≤ y) :
    A27 y ^ 2 < 262144 * chebW 27 y ∧ 262144 * chebW 27 y < (A27 y + 1) ^ 2 := by
  have hD := D27_pos y hy
  have hE := E27_pos y hy
  constructor <;> omega

theorem chebW27_not_square_pos {y v : Int} (hy : 112 ≤ y) : chebW 27 y ≠ v ^ 2 := by
  have hA := A27_nonneg y hy
  have hb := chebW27_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 27) (y := y) (v := v) (m := 512) (a := A27 y) hA hb.1 hb.2

def smallBracket27 : Nat → Int

  | 2 => 13475095662

  | 3 => 4519993808419

  | 4 => 226780631314992

  | 5 => 4464169624637112

  | 6 => 49828781762875871

  | 7 => 379131375526708677

  | 8 => 2186714665559239818

  | 9 => 10224276096624579662

  | 10 => 40545923166612286258

  | 11 => 140803519501305058134

  | 12 => 438339609442079946458

  | 13 => 1245177130081348754398

  | 14 => 3272138928775599061122

  | 15 => 8041201978767205959397

  | 16 => 18641708464699668535593

  | 17 => 41059864392224341405036

  | 18 => 86431753736158666228175

  | 19 => 174739971464473019787379

  | 20 => 340707778207835808668534

  | 21 => 642960397866261889536249

  | 22 => 1177942278756254613360412

  | 23 => 2100627391431623159857152

  | 24 => 3654766995338388757546435

  | 25 => 6216320802362285063425670

  | 26 => 10354853627924018358528105

  | 27 => 16919097027333064261768588

  | 28 => 27154627266914795830157328

  | 29 => 42863757699511113888886291

  | 30 => 66620353475930367133242806

  | 31 => 102055426304423478340219161

  | 32 => 154233142628019968244265564

  | 33 => 230141375970581480277964703

  | 34 => 339326259771318814136114946

  | 35 => 494706468624877126581131941

  | 36 => 713610303470077550053557416

  | 37 => 1019087222894374218598167339

  | 38 => 1441555405117389874592435279

  | 39 => 2020858414826755852347300402

  | 40 => 2808817272859019605250105077

  | 41 => 3872379388212733325711730872

  | 42 => 5297483131924409477288469915

  | 43 => 7193776550180869378279045054

  | 44 => 9700351088301787488416270657

  | 45 => 12992676506908839589543174212

  | 46 => 17290951717139135873922167527

  | 47 => 22870118366099182486815849290

  | 48 => 30071820013429330676627590029

  | 49 => 39318630026117720471042613712

  | 50 => 51130916278698793330503351347

  | 51 => 66146760803873042485846535382

  | 52 => 85145408146818545784984661465

  | 53 => 109074777816933534036920186204

  | 54 => 139083644416084798151731677567

  | 55 => 176559164297280383747093648482

  | 56 => 223170510549993158965520742438

  | 57 => 280919469330738029318230942441

  | 58 => 352198950708558671342879269580

  | 59 => 439860476960808078207434570223

  | 60 => 547291831359809296143077077618

  | 61 => 678506181700693240338734936693

  | 62 => 838244135941663199855910408216

  | 63 => 1032090343210052115025755596155

  | 64 => 1266606422965443079154228159678

  | 65 => 1549482189245683483427896650753

  | 66 => 1889707336641517137778873506148

  | 67 => 2297765970988868752195946454791

  | 68 => 2785856601823646703722456241930

  | 69 => 3368140466554056990570435073933

  | 70 => 4061021329265957781231955379888

  | 71 => 4883460191339881917612115078803

  | 72 => 5857328667933927650280238158166

  | 73 => 7007805125244190810203112602905

  | 74 => 8363818039724497135323583700988

  | 75 => 9958541433623693837146696277023

  | 76 => 11829947662840394922968392522658

  | 77 => 14021423284827337819506228274341

  | 78 => 16582454217794544831862488395080

  | 79 => 19569386919526996714111608188843

  | 80 => 23046272866585714091599882354158

  | 81 => 27085804204412653649988512945713

  | 82 => 31770349067897743873729031239316

  | 83 => 37193095742357240737861627654455

  | 84 => 43459315548763392477284688445498

  | 85 => 50687755096685727330596476623293

  | 86 => 59012169356068318984481837695968

  | 87 => 68583007857076093941696521169091

  | 88 => 79569267238286470099838142737030

  | 89 => 92160524330061265440210130138953

  | 90 => 106569164984682054862715522096428

  | 91 => 123032824950539622867552922361423

  | 92 => 141817060237202223157947779859666

  | 93 => 163218265634515370944975542318805

  | 94 => 187566861335077510230378684697208

  | 95 => 215230768968665384414353421785563

  | 96 => 246619199792731529965979516770078

  | 97 => 282186779298354590042533304787041

  | 98 => 322438034089493435841133999395780

  | 99 => 367932268578694892631026709308263

  | 100 => 419288860818265330988244018702698

  | 101 => 477193008656190750711028324989933

  | 102 => 542401959374752124372283377107216

  | 103 => 615751758040930702213696959283955

  | 104 => 698164551975556446031264566920118

  | 105 => 790656491037075791630765875859833

  | 106 => 894346265820288482793938925328988

  | 107 => 1010464328395047768523758989656191

  | 108 => 1140362842859491516282779987619330

  | 109 => 1285526415761771376430557666240773

  | 110 => 1447583659358513265583467156268968

  | 111 => 1628319643732560709083490250335243

  | _ => 0

def smallCheck27 : Bool :=
  (List.range 110).all fun i =>
    decide (0 ≤ smallBracket27 (i + 2) ∧
      (smallBracket27 (i + 2)) ^ 2 < 262144 * chebW 27 ((i + 2 : Nat) : Int) ∧
      262144 * chebW 27 ((i + 2 : Nat) : Int) < (smallBracket27 (i + 2) + 1) ^ 2)

theorem smallCheck27_true : smallCheck27 = true := rfl

theorem chebW27_not_square_small {y v : Int} (hy2 : 2 ≤ y) (hylt : y < 112) :
    chebW 27 y ≠ v ^ 2 := by
  have hy0 : 0 ≤ y := by omega
  let i : Nat := y.toNat - 2
  have hi : i < 110 := by
    have h1 : 2 ≤ y.toNat := (Int.le_toNat hy0).mpr hy2
    have h2 : y.toNat < 112 := (Int.toNat_lt hy0).mpr hylt
    dsimp [i]
    omega
  have hall : ∀ x : Nat, x < 110 → 0 ≤ smallBracket27 (x + 2) ∧
      (smallBracket27 (x + 2)) ^ 2 < 262144 * chebW 27 ((x + 2 : Nat) : Int) ∧
      262144 * chebW 27 ((x + 2 : Nat) : Int) < (smallBracket27 (x + 2) + 1) ^ 2 := by
    simpa [smallCheck27] using smallCheck27_true
  have hprops := hall i hi
  have hval : ((i + 2 : Nat) : Int) = y := by
    have hyn : (y.toNat : Int) = y := Int.toNat_of_nonneg hy0
    have h2 : 2 ≤ y.toNat := (Int.le_toNat hy0).mpr hy2
    dsimp [i]
    omega
  rw [hval] at hprops
  exact chebW_not_square_of_scaled_bracket (n := 27) (y := y) (v := v) (m := 512)
    (a := smallBracket27 (i + 2)) hprops.1 hprops.2.1 hprops.2.2

theorem chebW27_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 27 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · by_cases hlt : y < 112
    · exact chebW27_not_square_small (by omega) hlt
    · exact chebW27_not_square_pos (by omega)
  · have hsymm : chebW 27 (-y) = chebW 27 y := by
      have h := chebW_odd_neg 13 y
      simpa using h
    rw [← hsymm]
    by_cases hlt : -y < 112
    · exact chebW27_not_square_small (by omega) hlt
    · exact chebW27_not_square_pos (by omega)

/-! #### `n = 29` (scaling `m = 2048`, threshold `y >= 4`) -/

def A29 (y : Int) : Int := -12442 + 696696 * y ^ 2 - 9023872 * y ^ 4 + 47959040 * y ^ 6 - 126386176 * y ^ 8 + 174850048 * y ^ 10 - 121634816 * y ^ 12 + 33554432 * y ^ 14

def coeffsA29 : List Nat := 7141760534341350 :: [25845202224909248, 43311926832009592, 44550144512813056, 31421829784899200, 16076097176936448, 6152658427300864, 1789453948420096, 397441379041280, 67082572005376, 8470253010944, 775845576704, 48733618176, 1879048192, 33554432]

def coeffsD29 : List Nat := 950282439879004 :: [10097765090845440, 27367355690183776, 38117799035182080, 33341474732558784, 20055505179525120, 8701625672325120, 2792985180766208, 670348341968896, 120182309650432, 15884480151552, 1503523766272, 96463749120, 3758096384, 67108864]

def coeffsE29 : List Nat := 13333238628803697 :: [41592639358973056, 59256497973835408, 50982489990444032, 29502184837239616, 12096689174347776, 3603691182276608, 785922716073984, 124534416113664, 13982834360320, 1056025870336, 48167387136, 1003487232]

theorem A29_eq (y : Int) :
    A29 y = evalNatPoly (y - 4) coeffsA29 := by
  simp [A29, coeffsA29, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D29_eq (y : Int) :
    4194304 * chebW 29 y - A29 y ^ 2 = evalNatPoly (y - 4) coeffsD29 := by
  simp [chebW, chebWk, A29, coeffsD29, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E29_eq (y : Int) :
    (A29 y + 1) ^ 2 - 4194304 * chebW 29 y = evalNatPoly (y - 4) coeffsE29 := by
  simp [chebW, chebWk, A29, coeffsE29, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A29_nonneg (y : Int) (hy : 4 ≤ y) : 0 ≤ A29 y := by
  rw [A29_eq]
  have ht : 0 ≤ y - 4 := by omega
  exact evalNatPoly_nonneg (y - 4) ht coeffsA29

theorem D29_pos (y : Int) (hy : 4 ≤ y) : 0 < 4194304 * chebW 29 y - A29 y ^ 2 := by
  rw [D29_eq]
  have ht : 0 ≤ y - 4 := by omega
  dsimp only [coeffsD29]
  exact evalNatPoly_pos (y - 4) ht 950282439879004 [10097765090845440, 27367355690183776, 38117799035182080, 33341474732558784, 20055505179525120, 8701625672325120, 2792985180766208, 670348341968896, 120182309650432, 15884480151552, 1503523766272, 96463749120, 3758096384, 67108864] (by decide)

theorem E29_pos (y : Int) (hy : 4 ≤ y) : 0 < (A29 y + 1) ^ 2 - 4194304 * chebW 29 y := by
  rw [E29_eq]
  have ht : 0 ≤ y - 4 := by omega
  dsimp only [coeffsE29]
  exact evalNatPoly_pos (y - 4) ht 13333238628803697 [41592639358973056, 59256497973835408, 50982489990444032, 29502184837239616, 12096689174347776, 3603691182276608, 785922716073984, 124534416113664, 13982834360320, 1056025870336, 48167387136, 1003487232] (by decide)

theorem chebW29_between (y : Int) (hy : 4 ≤ y) :
    A29 y ^ 2 < 4194304 * chebW 29 y ∧ 4194304 * chebW 29 y < (A29 y + 1) ^ 2 := by
  have hD := D29_pos y hy
  have hE := E29_pos y hy
  constructor <;> omega

theorem chebW29_not_square_pos {y v : Int} (hy : 4 ≤ y) : chebW 29 y ≠ v ^ 2 := by
  have hA := A29_nonneg y hy
  have hb := chebW29_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 29) (y := y) (v := v) (m := 2048) (a := A29 y) hA hb.1 hb.2

theorem chebW29_not_square_of_bracket {y v : Int} {a : Int} (ha : 0 ≤ a)
    (h1 : a ^ 2 < 4194304 * chebW 29 y) (h2 : 4194304 * chebW 29 y < (a + 1) ^ 2) :
    chebW 29 y ≠ v ^ 2 :=
  chebW_not_square_of_scaled_bracket (n := 29) (y := y) (v := v) (m := 2048) (a := a) ha h1 h2

theorem chebW29_not_square_small {y v : Int} (hy2 : 2 ≤ y) (hylt : y < 4) :
    chebW 29 y ≠ v ^ 2 := by
  have hcases : y = 2 ∨ y = 3 := by omega
  rcases hcases with rfl | rfl

  · exact chebW29_not_square_of_bracket (y := 2) (a := 201158966595)
      (by decide) (by decide) (by decide)

  · exact chebW29_not_square_of_bracket (y := 3) (a := 105377818066717)
      (by decide) (by decide) (by decide)

theorem chebW29_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 29 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · by_cases hlt : y < 4
    · exact chebW29_not_square_small (by omega) hlt
    · exact chebW29_not_square_pos (by omega)
  · have hsymm : chebW 29 (-y) = chebW 29 y := by
      have h := chebW_odd_neg 14 y
      simpa using h
    rw [← hsymm]
    by_cases hlt : -y < 4
    · exact chebW29_not_square_small (by omega) hlt
    · exact chebW29_not_square_pos (by omega)

/-! #### `n = 31` (scaling `m = 1024`, threshold `y >= 208`) -/

def A31 (y : Int) : Int := -66495 * y + 1808664 * y ^ 3 - 16661632 * y ^ 5 + 71773184 * y ^ 7 - 163545088 * y ^ 9 + 203161600 * y ^ 11 - 130023424 * y ^ 13 + 33554432 * y ^ 15

def coeffsA31 : List Nat := 1979980976058456617376840545499298909680848 :: [142788794838917769767982103608735409734721, 4805445422697884577679208697794798103168, 100114471099257341986154344814705285400, 1443972266849813512396689723936618496, 15272913872305599354829191115555712, 122380057097248748951278419853312, 756475295446113554420770221056, 3636922175360571655095582720, 13599671755896083997294592, 39229989691764621967360, 85730165094681935872, 137388436670644224, 152428259311616, 104689827840, 33554432]

def coeffsD31 : List Nat := 3956094508693829045332475932882626475644672 :: [266279001857258426757607060980572074946144, 8321317172473319832021883327782676715391, 160027064247292121606292107034321347584, 2115763277602678227959853289738879440, 20344058031191408521723752493410304, 146713113130824902335256491263680, 806121564784088649149477552128, 3391156433350925302128705536, 10869144666512302097301504, 26127854552487781629952, 45678202387024576512, 54901793724563456, 40607875596288, 13945012224]

def coeffsE31 : List Nat := 3867443423084189421205158115971343717025 :: [19298587820577112778357146236898744523298, 1289573672922449323336534067806919490945, 40201877951222562366016582595089223216, 772181256096948796833526158134357552, 10201769713419790187934629737701120, 98047001063672595567300348442944, 706829026108138459692062889984, 3882687917370218008062459904, 16330198845279865897287680, 52332124831041462304768, 125782127802339295232, 219875079616724992, 264248643026944, 195434643456, 67108864]

theorem A31_eq (y : Int) :
    A31 y = evalNatPoly (y - 208) coeffsA31 := by
  simp [A31, coeffsA31, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D31_eq (y : Int) :
    1048576 * chebW 31 y - A31 y ^ 2 = evalNatPoly (y - 208) coeffsD31 := by
  simp [chebW, chebWk, A31, coeffsD31, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E31_eq (y : Int) :
    (A31 y + 1) ^ 2 - 1048576 * chebW 31 y = evalNatPoly (y - 208) coeffsE31 := by
  simp [chebW, chebWk, A31, coeffsE31, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A31_nonneg (y : Int) (hy : 208 ≤ y) : 0 ≤ A31 y := by
  rw [A31_eq]
  have ht : 0 ≤ y - 208 := by omega
  exact evalNatPoly_nonneg (y - 208) ht coeffsA31

theorem D31_pos (y : Int) (hy : 208 ≤ y) : 0 < 1048576 * chebW 31 y - A31 y ^ 2 := by
  rw [D31_eq]
  have ht : 0 ≤ y - 208 := by omega
  dsimp only [coeffsD31]
  exact evalNatPoly_pos (y - 208) ht 3956094508693829045332475932882626475644672 [266279001857258426757607060980572074946144, 8321317172473319832021883327782676715391, 160027064247292121606292107034321347584, 2115763277602678227959853289738879440, 20344058031191408521723752493410304, 146713113130824902335256491263680, 806121564784088649149477552128, 3391156433350925302128705536, 10869144666512302097301504, 26127854552487781629952, 45678202387024576512, 54901793724563456, 40607875596288, 13945012224] (by decide)

theorem E31_pos (y : Int) (hy : 208 ≤ y) : 0 < (A31 y + 1) ^ 2 - 1048576 * chebW 31 y := by
  rw [E31_eq]
  have ht : 0 ≤ y - 208 := by omega
  dsimp only [coeffsE31]
  exact evalNatPoly_pos (y - 208) ht 3867443423084189421205158115971343717025 [19298587820577112778357146236898744523298, 1289573672922449323336534067806919490945, 40201877951222562366016582595089223216, 772181256096948796833526158134357552, 10201769713419790187934629737701120, 98047001063672595567300348442944, 706829026108138459692062889984, 3882687917370218008062459904, 16330198845279865897287680, 52332124831041462304768, 125782127802339295232, 219875079616724992, 264248643026944, 195434643456, 67108864] (by decide)

theorem chebW31_between (y : Int) (hy : 208 ≤ y) :
    A31 y ^ 2 < 1048576 * chebW 31 y ∧ 1048576 * chebW 31 y < (A31 y + 1) ^ 2 := by
  have hD := D31_pos y hy
  have hE := E31_pos y hy
  constructor <;> omega

theorem chebW31_not_square_pos {y v : Int} (hy : 208 ≤ y) : chebW 31 y ≠ v ^ 2 := by
  have hA := A31_nonneg y hy
  have hb := chebW31_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 31) (y := y) (v := v) (m := 1024) (a := A31 y) hA hb.1 hb.2

def smallBracket31 : Nat → Int

  | 2 => 375367741865

  | 3 => 307093466583312

  | 4 => 28113480874735415

  | 5 => 874886131438150566

  | 6 => 14150672172020360680

  | 7 => 147099065029623808396

  | 8 => 1110833831611489456673

  | 9 => 6584370300793257275192

  | 10 => 32274351090979484799070

  | 11 => 135734008549774375448869

  | 12 => 503212344319159818466589

  | 13 => 1678495076453898156608468

  | 14 => 5117616915949590417364188

  | 15 => 14441980844707883036443588

  | 16 => 38103615620972712502051868

  | 17 => 94766095856256856967126389

  | 18 => 223685245080607755481208669

  | 19 => 503949835345626874433068389

  | 20 => 1088901632734331316765582110

  | 21 => 2265791712272982763956635670

  | 22 => 4556279516087937741815757791

  | 23 => 8881450623623932543505867272

  | 24 => 16826544071240213759022773792

  | 25 => 31056733751562906067008712633

  | 26 => 55957621340715868754047346273

  | 27 => 98604485863012253059512890794

  | 28 => 170205186379966399994334634275

  | 29 => 288215881272546940530617186396

  | 30 => 479400026580911307601254333156

  | 31 => 784193842596988436354826009677

  | 32 => 1262860896492281320200521615398

  | 33 => 2004070996236900190545524999679

  | 34 => 3136731798495142664721271332200

  | 35 => 4846144364645829918802430941680

  | 36 => 7395856909744999110981040131881

  | 37 => 11156966543910284537468571581602

  | 38 => 16647081318969172703173639893483

  | 39 => 24581721093415180562747016557204

  | 40 => 35941624945474211343759195036205

  | 41 => 52060267342980997865456644898886

  | 42 => 74736890523209631738756450999406

  | 43 => 106381565678233018853588759685687

  | 44 => 150200233745361687044385252527408

  | 45 => 210429385497034932493703419114729

  | 46 => 292632062774133366914205475176690

  | 47 => 404069246114491055937710438638811

  | 48 => 554163492680056481128610754186292

  | 49 => 755074962831889541964964779228813

  | 50 => 1022413791680632067593466079675254

  | 51 => 1376117199045689520116679677511295

  | 52 => 1841524871652136306662964175829815

  | 53 => 2450692088572173185519588114645296

  | 54 => 3243986898508310204798622068967417

  | 55 => 4272025510148838535188982745215778

  | 56 => 5598009051048321180748579502128699

  | 57 => 7300535125728883597700102778462420

  | 58 => 9476969313309875819574840145752701

  | 59 => 12247475057307474330123337378369222

  | 60 => 15759815499813754975987419864234303

  | 61 => 20195057900954621783874138054934904

  | 62 => 25774330582887279519132177988986625

  | 63 => 32766804086197412977230303317638506

  | 64 => 41499092687405858392610704300380227

  | 65 => 52366299884354741840331413053228828

  | 66 => 65844962221003566270410344609515909

  | 67 => 82508180230306844534588835168412430

  | 68 => 103043263686981647070758842577872711

  | 69 => 128272261174485597528246506356266432

  | 70 => 159175791607476259554297708584697352

  | 71 => 196920648271167197934618460079137713

  | 72 => 242891704636886650476574432928309834

  | 73 => 298728716221331704163602048423465315

  | 74 => 366368684648342620651948174227613836

  | 75 => 448094529462049351391818179275137877

  | 76 => 546590900789728383143573538248746318

  | 77 => 665008062370247053859567936202808839

  | 78 => 807034880508720802855413780532866320

  | 79 => 976982071002531567872188077228328441

  | 80 => 1179876983877091473906847745973048402

  | 81 => 1421571345800084267954212906366967723

  | 82 => 1708863533301449125101711843560599444

  | 83 => 2049637117470171534831072238757965725

  | 84 => 2453017603754582655316853362616636246

  | 85 => 2929549490060002400378449175846926927

  | 86 => 3491395983792691089403393678698107928

  | 87 => 4152563955199424287827893969556931649

  | 88 => 4929156961739560001070146942276093530

  | 89 => 5839659457832154386090829696347083251

  | 90 => 6905255607768708807388729048673271452

  | 91 => 8150186448594476970904821376634152933

  | 92 => 9602149506162331313329154542925615454

  | 93 => 11292745353284631310060898677702019735

  | 94 => 13257976015994230102868623778862535456

  | 95 => 15538800584536963104988842382324579977

  | 96 => 18181753872138665451925650608966768738

  | 97 => 21239634489232178755097221801411020859

  | 98 => 24772269266240074521207424236959954340

  | 99 => 28847361566872897539328353909526178861

  | 100 => 33541431689052462089151785488657350502

  | 101 => 38940858254989122458509788525919301343

  | 102 => 45143030248773625481406112064040077864

  | 103 => 52257620172396084627672033605715547345

  | 104 => 60407989662856935153339135153293519465

  | 105 => 69732739847646873003602417591000081026

  | 106 => 80387419717190789237902916400538776747

  | 107 => 92546406864914773824406165141634276468

  | 108 => 106404976092647472066533685183167888749

  | 109 => 122181572605559428585266841823224383270

  | 110 => 140120307831446671544879091574441269551

  | 111 => 160493697298774394465342928211047900952

  | 112 => 183605661501645214425725782906361666673

  | 113 => 209794812273120423823878344614001508554

  | 114 => 239438048886731693006357301032434916275

  | 115 => 272954489915467565608433432960117414076

  | 116 => 310809768804169253626013091497757059957

  | 117 => 353520723161571818939889377881128858478

  | 118 => 401660509958920930338568634893298376759

  | 119 => 455864181140226646758185492989089584480

  | 120 => 516834756612143100811355183794701012601

  | 121 => 585349834196871034318648069048136319762

  | 122 => 662268778907390269720823819829613021883

  | 123 => 748540536849111410938095789565209903364

  | 124 => 845212122174421018282934322508033173885

  | 125 => 953437828825685825239237624626288563126

  | 126 => 1074489222307568497570116184123647426367

  | 127 => 1209765970440877779111281111527733886888

  | 128 => 1360807575977929272030674307076188938369

  | 129 => 1529306078114254668255691877892662790490

  | 130 => 1717119794324631492687255903097888563651

  | 131 => 1926288178594430536699583830981935805772

  | 132 => 2159047877022280672196904770177365743493

  | 133 => 2417850066949600465662032752663581771774

  | 134 => 2705379171239711424524174783900639860295

  | 135 => 3024573045097611615530459631929709512176

  | 136 => 3378644738905164021268481070367982563977

  | 137 => 3771105946960101428260797198283089441698

  | 138 => 4205792258766092629464863504560380133579

  | 139 => 4686890336640957924264985540947042129300

  | 140 => 5218967150907368444990318372181447906701

  | 141 => 5807001411822033347326393830447816486982

  | 142 => 6456417345703125869753529677252784391503

  | 143 => 7173120971449831879060121653776933193784

  | 144 => 7963539042831403869553498359018555663505

  | 145 => 8834660831575643120121784089685776245226

  | 146 => 9794082936428699105821824461338386040787

  | 147 => 10850057314010587705015028308502860562908

  | 148 => 12011542738475761703233590021280419562389

  | 149 => 13288259908728067490956097357972306848910

  | 150 => 14690750434257936900037948363424231025751

  | 151 => 16230439943590958631919996249947191371392

  | 152 => 17919705572886157864953722980448930485913

  | 153 => 19771948106425359142203956553032879289394

  | 154 => 21801669055618779588335570411972934391515

  | 155 => 24024552978744273431846094034376700746276

  | 156 => 26457555359967139442628228155275276304797

  | 157 => 29118996383283788320407076495442721250518

  | 158 => 32028660954926514418106333712068605864799

  | 159 => 35207905346489807827570212740781501317320

  | 160 => 38679770850623803118448035112015713904801

  | 161 => 42469104861621383418951529216657180347002

  | 162 => 46602689814637033530164932708476026506723

  | 163 => 51109380439653779104216897147591698218604

  | 164 => 56020249809696630429820879250449846972325

  | 165 => 61368744687215222403138561103136726999326

  | 166 => 67190850698064373629685198842611450684007

  | 167 => 73525267889139888104321977989312498464528

  | 168 => 80413597253520178434731796243954572720809

  | 169 => 87900538835965592750225038736693979022530

  | 170 => 96034102061881409931852472494115612527851

  | 171 => 104865828964403433144302088610055314181812

  | 172 => 114451031017164468706261877921628079893933

  | 173 => 124849040314594674357590687017338235181414

  | 174 => 136123475877349220294235709201820105453935

  | 175 => 148342525897694859644823592902964546988376

  | 176 => 161579246778476329362245537276597109386417

  | 177 => 175911879859679056682306939216740876124938

  | 178 => 191424186768663108335193947034995112850419

  | 179 => 208205804373923024520853781396556906572540

  | 180 => 226352620367789157703254030421717498878901

  | 181 => 245967170550890152654918243096460078523822

  | 182 => 267159058940506798566152371185591267047543

  | 183 => 290045401876230011213260681701035246417824

  | 184 => 314751297349657374310864647057507647004345

  | 185 => 341410320840292593719605219892716516697426

  | 186 => 370165048997421446570288636377311119500027

  | 187 => 401167612567599374359316766740793059111748

  | 188 => 434580280029574837851576121223936642013629

  | 189 => 470576073463066058624327356225175727695350

  | 190 => 509339418244886072532984885304290016941951

  | 191 => 551066828235553534623780499944868097901032

  | 192 => 595967628191818075581095689470816477327553

  | 193 => 644264715215555109201245722814240583207834

  | 194 => 696195361127334029749575200032637277911555

  | 195 => 752012057733726276477428177152114272110476

  | 196 => 811983407041188747281303397298639318992837

  | 197 => 876395058556228940807973384840683797264958

  | 198 => 945550695901628933439442501636252703010439

  | 199 => 1019773075071876355164457540666934387238960

  | 200 => 1099405116747725033833635423492229298701001

  | 201 => 1184811055190091719247998428129508759721442

  | 202 => 1276377646337396791628740231947958417053963

  | 203 => 1374515437838087399995507951155010615871444

  | 204 => 1479660103861555200401594740920142577583565

  | 205 => 1592273847646094803856889985510240345211526

  | 206 => 1712846874862063186100989178592120660712847

  | 207 => 1841898940992117657515915174939288169384568

  | _ => 0

def smallCheck31 : Bool :=
  (List.range 206).all fun i =>
    decide (0 ≤ smallBracket31 (i + 2) ∧
      (smallBracket31 (i + 2)) ^ 2 < 1048576 * chebW 31 ((i + 2 : Nat) : Int) ∧
      1048576 * chebW 31 ((i + 2 : Nat) : Int) < (smallBracket31 (i + 2) + 1) ^ 2)

theorem smallCheck31_true : smallCheck31 = true := rfl

theorem chebW31_not_square_small {y v : Int} (hy2 : 2 ≤ y) (hylt : y < 208) :
    chebW 31 y ≠ v ^ 2 := by
  have hy0 : 0 ≤ y := by omega
  let i : Nat := y.toNat - 2
  have hi : i < 206 := by
    have h1 : 2 ≤ y.toNat := (Int.le_toNat hy0).mpr hy2
    have h2 : y.toNat < 208 := (Int.toNat_lt hy0).mpr hylt
    dsimp [i]
    omega
  have hall : ∀ x : Nat, x < 206 → 0 ≤ smallBracket31 (x + 2) ∧
      (smallBracket31 (x + 2)) ^ 2 < 1048576 * chebW 31 ((x + 2 : Nat) : Int) ∧
      1048576 * chebW 31 ((x + 2 : Nat) : Int) < (smallBracket31 (x + 2) + 1) ^ 2 := by
    simpa [smallCheck31] using smallCheck31_true
  have hprops := hall i hi
  have hval : ((i + 2 : Nat) : Int) = y := by
    have hyn : (y.toNat : Int) = y := Int.toNat_of_nonneg hy0
    have h2 : 2 ≤ y.toNat := (Int.le_toNat hy0).mpr hy2
    dsimp [i]
    omega
  rw [hval] at hprops
  exact chebW_not_square_of_scaled_bracket (n := 31) (y := y) (v := v) (m := 1024)
    (a := smallBracket31 (i + 2)) hprops.1 hprops.2.1 hprops.2.2

theorem chebW31_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 31 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · by_cases hlt : y < 208
    · exact chebW31_not_square_small (by omega) hlt
    · exact chebW31_not_square_pos (by omega)
  · have hsymm : chebW 31 (-y) = chebW 31 y := by
      have h := chebW_odd_neg 15 y
      simpa using h
    rw [← hsymm]
    by_cases hlt : -y < 208
    · exact chebW31_not_square_small (by omega) hlt
    · exact chebW31_not_square_pos (by omega)

/-! #### `n = 33` (scaling `m = 32768`, threshold `y >= 15`) -/

def A33 (y : Int) : Int := 212355 - 15402816 * y ^ 2 + 260136448 * y ^ 4 - 1833689088 * y ^ 6 + 6615662592 * y ^ 8 - 13264486400 * y ^ 10 + 14948499456 * y ^ 12 - 8858370048 * y ^ 14 + 2147483648 * y ^ 16

def coeffsA33 : List Nat := 13848879676787657936374258755 :: [14806104401185677370912763520, 7418937111681546941453601984, 2312711846788358653319546880, 502008854685614833869864448, 80456762284873250557870080, 9848665035414892584640512, 939260726584076772311040, 70530829316915262062592, 4184082641356062720000, 195436455404712755200, 7112216069359534080, 197682414439366656, 4056883837009920, 57973200125952, 515396075520, 2147483648]

def coeffsD33 : List Nat := 24203213007239150154557736567 :: [22649233586402210355012184320, 9838555197819282024594281344, 2629467219488118643141447680, 483046418148690551793712128, 64523695365982217822699520, 6462831282675969527267328, 493104600743856596582400, 28799395393004409323520, 1281269141305137561600, 42743555428077010944, 1036836492741181440, 17287599680913408, 177344568360960, 844497944576]

def coeffsE33 : List Nat := 3494546346336165718190780944 :: [6962975215969144386813342720, 4999319025543811858312922624, 1995956474088598663497646080, 520971291222539115946016768, 96389829203764283293040640, 13234498788153815642013696, 1385416852424296948039680, 112262263240826114801664, 7086896141406987878400, 348129355381348499456, 13187595645977886720, 378077229197819904, 7936423105658880, 115101902307328, 1030792151040, 4294967296]

theorem A33_eq (y : Int) :
    A33 y = evalNatPoly (y - 15) coeffsA33 := by
  simp [A33, coeffsA33, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem D33_eq (y : Int) :
    1073741824 * chebW 33 y - A33 y ^ 2 = evalNatPoly (y - 15) coeffsD33 := by
  simp [chebW, chebWk, A33, coeffsD33, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem E33_eq (y : Int) :
    (A33 y + 1) ^ 2 - 1073741824 * chebW 33 y = evalNatPoly (y - 15) coeffsE33 := by
  simp [chebW, chebWk, A33, coeffsE33, evalNatPoly, Int.pow_succ, Int.pow_zero]
  grind

theorem A33_nonneg (y : Int) (hy : 15 ≤ y) : 0 ≤ A33 y := by
  rw [A33_eq]
  have ht : 0 ≤ y - 15 := by omega
  exact evalNatPoly_nonneg (y - 15) ht coeffsA33

theorem D33_pos (y : Int) (hy : 15 ≤ y) : 0 < 1073741824 * chebW 33 y - A33 y ^ 2 := by
  rw [D33_eq]
  have ht : 0 ≤ y - 15 := by omega
  dsimp only [coeffsD33]
  exact evalNatPoly_pos (y - 15) ht 24203213007239150154557736567 [22649233586402210355012184320, 9838555197819282024594281344, 2629467219488118643141447680, 483046418148690551793712128, 64523695365982217822699520, 6462831282675969527267328, 493104600743856596582400, 28799395393004409323520, 1281269141305137561600, 42743555428077010944, 1036836492741181440, 17287599680913408, 177344568360960, 844497944576] (by decide)

theorem E33_pos (y : Int) (hy : 15 ≤ y) : 0 < (A33 y + 1) ^ 2 - 1073741824 * chebW 33 y := by
  rw [E33_eq]
  have ht : 0 ≤ y - 15 := by omega
  dsimp only [coeffsE33]
  exact evalNatPoly_pos (y - 15) ht 3494546346336165718190780944 [6962975215969144386813342720, 4999319025543811858312922624, 1995956474088598663497646080, 520971291222539115946016768, 96389829203764283293040640, 13234498788153815642013696, 1385416852424296948039680, 112262263240826114801664, 7086896141406987878400, 348129355381348499456, 13187595645977886720, 378077229197819904, 7936423105658880, 115101902307328, 1030792151040, 4294967296] (by decide)

theorem chebW33_between (y : Int) (hy : 15 ≤ y) :
    A33 y ^ 2 < 1073741824 * chebW 33 y ∧ 1073741824 * chebW 33 y < (A33 y + 1) ^ 2 := by
  have hD := D33_pos y hy
  have hE := E33_pos y hy
  constructor <;> omega

theorem chebW33_not_square_pos {y v : Int} (hy : 15 ≤ y) : chebW 33 y ≠ v ^ 2 := by
  have hA := A33_nonneg y hy
  have hb := chebW33_between y hy
  exact chebW_not_square_of_scaled_bracket (n := 33) (y := y) (v := v) (m := 32768) (a := A33 y) hA hb.1 hb.2

theorem chebW33_not_square_of_bracket {y v : Int} {a : Int} (ha : 0 ≤ a)
    (h1 : a ^ 2 < 1073741824 * chebW 33 y) (h2 : 1073741824 * chebW 33 y < (a + 1) ^ 2) :
    chebW 33 y ≠ v ^ 2 :=
  chebW_not_square_of_scaled_bracket (n := 33) (y := y) (v := v) (m := 32768) (a := a) ha h1 h2

theorem chebW33_not_square_small {y v : Int} (hy2 : 2 ≤ y) (hylt : y < 15) :
    chebW 33 y ≠ v ^ 2 := by
  have hcases : y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13 ∨ y = 14 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · exact chebW33_not_square_of_bracket (y := 2) (a := 44828527493299)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 3) (a := 57275900494928472)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 4) (a := 7082782935382804879)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 5) (a := 277135355754008421962)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 6) (a := 5395857234761028868232)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 7) (a := 65562421526915632502855)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 8) (a := 566516507263197385944454)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 9) (a := 3780855393073829067960389)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 10) (a := 20603815989527169936410756)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 11) (a := 95358901123639302882455108)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 12) (a := 385794961739064015277861252)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 13) (a := 1394438998464149037554717252)
      (by decide) (by decide) (by decide)

  · exact chebW33_not_square_of_bracket (y := 14) (a := 4579528572469339137826328708)
      (by decide) (by decide) (by decide)

theorem chebW33_not_square {y v : Int} (hy : AbsGeTwo y) : chebW 33 y ≠ v ^ 2 := by
  rcases hy with hy | hy
  · by_cases hlt : y < 15
    · exact chebW33_not_square_small (by omega) hlt
    · exact chebW33_not_square_pos (by omega)
  · have hsymm : chebW 33 (-y) = chebW 33 y := by
      have h := chebW_odd_neg 16 y
      simpa using h
    rw [← hsymm]
    by_cases hlt : -y < 15
    · exact chebW33_not_square_small (by omega) hlt
    · exact chebW33_not_square_pos (by omega)



end ChebyshevOddSquareGeneral2

/- ==================== embedded: lean\pure\W5EndToEnd.lean ==================== -/
/-
  W5EndToEnd.lean
  --------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Entry 045: single-file end-to-end synthesis of the degree-5 Chebyshev cube branches.

  The file contains, in one kernel file and without cross-file assumptions:
    * Entry 035 (`ZPhiW5CubicReduction`): the norm-Euclidean ring `Z[φ]`, coprime cubic
      splitting, unit descent modulo cubes, and the reduction of
      `W_5(y) = 16 y^4 - 20 y^2 + 5 = v^3` (for `5 ∤ y`) to the cubic Thue system
      `A^3 + 3 A^2 B + 6 A B^2 + 3 B^3 = -1`, `4 y^2 - 2 = 3 A^2 B + 3 A B^2 + 2 B^3`;
    * Entry 038 (`W5CubicThueComplete`): the complete solution of that cubic Thue equation
      by pure-integer `Z[θ]` unit descent (Cholesky sum-of-squares certificates) and
      Skolem's 3-adic method, giving `y = ±1` and hence excluding every even `y` with `5 ∤ y`;
    * Entry 039 (`Q5CubicThueComplete`): the complete solution of the `5 ∣ y` cofactor
      equation `Q_5(z) = 2000 z^4 - 100 z^2 + 1 = v^3`, giving `z = 0`;
    * the new glue theorems in namespace `W5EndToEnd` below.

  Top theorem (`T5_cofactor_no_cube`): for every nonzero even integer `y`, the 5-branch
  cofactor of `T_5(y) = 16 y^5 - 20 y^3 + 5 y` is never a cube:
    - if `5 ∤ y`, the cofactor `W_5(y) = 16 y^4 - 20 y^2 + 5` is not a cube
      (Entries 035 + 038);
    - if `5 ∣ y`, writing `y = 5 z` with `z ≠ 0`, the coprime cofactor
      `Q_5(z) = W_5(5 z) / 5 = 2000 z^4 - 100 z^2 + 1` is not a cube (Entry 039).
  `W5Cofactor_no_cube` states the same fact for the piecewise cofactor function
  `W5Cofactor`.  We also record `chebT5_dvd5` (the decomposition
  `T_5(5 z) = 25 z Q_5(z)`) and the direct 5-adic exclusion
  `W5_cube_no_sol_of_dvd5` (for every `y` with `5 ∣ y`, `W_5(y)` itself is not a cube).
-/



/-! ============================================================================
    Source part: ZPhiW5CubicReduction.lean
    ============================================================================ -/


/-
  ZPhiW5CubicReduction.lean
  -------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no sorry, no native_decide).

  Constructs the golden-ratio ring of integers `Z[φ]` (`φ = (1 + √5)/2`, `φ^2 = φ + 1`)
  as a norm-Euclidean domain and UFD from scratch, proves complete unit descent modulo
  cubes (`u = ε_0 * c^3`, `ε_0 ∈ {1, φ, φ⁻¹}`), eliminates `ε_0 = 1` and `ε_0 = φ⁻¹`
  unconditionally by parity, and reduces the cubic equation `W_5(y) = 16 y^4 - 20 y^2 + 5 = v^3`
  (for any even `y` with `5 ∤ y`) to the single cubic Thue equation
    `A^3 + 3 A^2 B + 6 A B^2 + 3 B^3 = -1`
  with `4 y^2 - 2 = 3 A^2 B + 3 A B^2 + 2 B^3`.

  Main theorems (all verified over standard axioms [propext, Classical.choice, Quot.sound]):
  1. `zphi_euclid_div`: `Z[φ]` is norm-Euclidean (`|N(r)| < |N(β)|`).
  2. `zphi_coprime_mul_eq_cube`: coprime cubic splitting in `Z[φ]`.
  3. `zphi_unit_mod_cubes`: every unit in `Z[φ]` has the form `ε_0 * c^3`
     with `ε_0 ∈ {1, φ, φ⁻¹}`.
  4. `W5_even_cube_implies_thue`: for any even `y` with `5 ∤ y`,
     `16 y^4 - 20 y^2 + 5 = v^3` implies `∃ A B : Int,
       A^3 + 3*A^2*B + 6*A*B^2 + 3*B^3 = -1 ∧ 4*y^2 - 2 = 3*A^2*B + 3*A*B^2 + 2*B^3`.
-/

namespace ZPhiW5CubicReduction

/-! ### 1. Ring `Z[φ]` (`a + b φ`, `φ^2 = φ + 1`) -/

@[ext]
structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZPhi

def zero : ZPhi := ⟨0, 0⟩
def one  : ZPhi := ⟨1, 0⟩
def phi  : ZPhi := ⟨0, 1⟩
def phiInv : ZPhi := ⟨-1, 1⟩
def ofInt (n : Int) : ZPhi := ⟨n, 0⟩
def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZPhi) : ZPhi := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def conj (x : ZPhi) : ZPhi := ⟨x.a + x.b, -x.b⟩
def norm (x : ZPhi) : Int := x.a * x.a + x.a * x.b - x.b * x.b
def natNorm (x : ZPhi) : Nat := (norm x).natAbs

def pow (x : ZPhi) : Nat → ZPhi
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero ZPhi := ⟨zero⟩
instance : One ZPhi := ⟨one⟩
instance : Add ZPhi := ⟨add⟩
instance : Neg ZPhi := ⟨neg⟩
instance : Sub ZPhi := ⟨sub⟩
instance : Mul ZPhi := ⟨mul⟩
instance : HPow ZPhi Nat ZPhi := ⟨pow⟩

local macro "zphi_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    Neg.neg, OfNat.ofNat, Zero.zero, One.one, mul, add, sub, neg, zero, one, conj, ofInt, norm] <;> grind))

theorem mul_comm (x y : ZPhi) : x * y = y * x := by zphi_ring
theorem mul_assoc (x y z : ZPhi) : (x * y) * z = x * (y * z) := by zphi_ring
theorem one_mul (x : ZPhi) : (1 : ZPhi) * x = x := by zphi_ring
theorem mul_one (x : ZPhi) : x * (1 : ZPhi) = x := by rw [mul_comm, one_mul]
theorem zero_mul (x : ZPhi) : (0 : ZPhi) * x = 0 := by zphi_ring
theorem mul_zero (x : ZPhi) : x * (0 : ZPhi) = 0 := by rw [mul_comm, zero_mul]
theorem mul_add (x y z : ZPhi) : x * (y + z) = x * y + x * z := by zphi_ring
theorem add_mul (x y z : ZPhi) : (x + y) * z = x * z + y * z := by zphi_ring
theorem mul_sub (x y z : ZPhi) : x * (y - z) = x * y - x * z := by zphi_ring
theorem sub_mul (x y z : ZPhi) : (x - y) * z = x * z - y * z := by zphi_ring
theorem add_comm (x y : ZPhi) : x + y = y + x := by zphi_ring
theorem sub_add_cancel (x y : ZPhi) : (x - y) + y = x := by zphi_ring
theorem ofInt_mul (m n : Int) : ofInt m * ofInt n = ofInt (m * n) := by zphi_ring

theorem ofInt_pow (m : Int) : ∀ n : Nat, (ofInt m) ^ n = ofInt (m ^ n)
  | 0 => by rw [Int.pow_zero]; rfl
  | n + 1 => by
    have ih : pow (ofInt m) n = ofInt (m ^ n) := ofInt_pow m n
    show mul (pow (ofInt m) n) (ofInt m) = ofInt (m ^ (n + 1))
    rw [ih, Int.pow_succ]; exact ofInt_mul (m ^ n) m

theorem pow_zero (x : ZPhi) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZPhi) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZPhi) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]
theorem pow_two (x : ZPhi) : x ^ 2 = x * x := by rw [pow_succ, pow_one]
theorem pow_three (x : ZPhi) : x ^ 3 = x * x * x := by rw [pow_succ, pow_two]

theorem mul_pow (x y : ZPhi) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by rw [pow_zero, pow_zero, pow_zero, one_mul]
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow x y n]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc (y ^ n) x y, mul_comm (y ^ n) x, mul_assoc]

theorem norm_mul (x y : ZPhi) : norm (x * y) = norm x * norm y := by
  show (x.a * y.a + x.b * y.b) * (x.a * y.a + x.b * y.b) +
       (x.a * y.a + x.b * y.b) * (x.a * y.b + x.b * y.a + x.b * y.b) -
       (x.a * y.b + x.b * y.a + x.b * y.b) * (x.a * y.b + x.b * y.a + x.b * y.b) =
       (x.a * x.a + x.a * x.b - x.b * x.b) * (y.a * y.a + y.a * y.b - y.b * y.b)
  grind

theorem natNorm_mul (x y : ZPhi) : natNorm (x * y) = natNorm x * natNorm y := by
  unfold natNorm; rw [norm_mul, Int.natAbs_mul]

theorem natNorm_one : natNorm 1 = 1 := rfl
theorem natNorm_zero : natNorm 0 = 0 := rfl

theorem mul_conj (x : ZPhi) : x * conj x = ofInt (norm x) := by zphi_ring

/-- `a^2 + a b - b^2 = 0 → a = 0 ∧ b = 0` (irrationality of `√5`, by descent on `|b|`). -/
theorem norm_eq_zero_imp : ∀ (n : Nat) (a b : Int), Int.natAbs b = n →
    a * a + a * b - b * b = 0 → a = 0 ∧ b = 0 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hbn h0
    by_cases hb : b = 0
    · subst hb
      have ha0 : a * a = 0 := by omega
      by_cases ha : a = 0
      · exact ⟨ha, rfl⟩
      · exfalso
        have hpos := Int.natAbs_pos.mpr ha
        have h1 : (a * a).natAbs = a.natAbs * a.natAbs := Int.natAbs_mul a a
        rw [ha0] at h1
        have := Nat.mul_pos hpos hpos
        omega
    · exfalso
      -- (2a + b)^2 = 5 b^2 ⇒ 5 ∣ (2a + b) ⇒ 5 ∣ b
      let c := 2 * a + b
      have hc_sq : c * c = 5 * (b * b) := by dsimp only [c]; grind
      have h5_c : (5 : Int) ∣ c := by
        let q := c / 5; let r := c % 5
        have hq : c = 5 * q + r := by have := Int.emod_add_mul_ediv c 5; omega
        have hr : 0 ≤ r ∧ r < 5 := ⟨Int.emod_nonneg c (by decide), Int.emod_lt_of_pos c (by decide)⟩
        have hmod : (r * r) % 5 = 0 := by
          have : c * c = 5 * (5 * q * q + 2 * q * r) + r * r := by rw [hq]; grind
          have h0' : (c * c) % 5 = 0 := by rw [hc_sq]; exact Int.mul_emod_right 5 _
          rw [this, Int.mul_add_emod_self_left] at h0'; exact h0'
        have hr0 : r = 0 := by
          have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases this with h | h | h | h | h <;> rw [h] at hmod <;> omega
        exact ⟨q, by omega⟩
      rcases h5_c with ⟨c1, hc1⟩
      have hb_sq : b * b = 5 * (c1 * c1) := by
        have : 5 * (5 * (c1 * c1)) = 5 * (b * b) := by rw [← hc_sq, hc1]; grind
        omega
      have h5_b : (5 : Int) ∣ b := by
        let q := b / 5; let r := b % 5
        have hq : b = 5 * q + r := by have := Int.emod_add_mul_ediv b 5; omega
        have hr : 0 ≤ r ∧ r < 5 := ⟨Int.emod_nonneg b (by decide), Int.emod_lt_of_pos b (by decide)⟩
        have hmod : (r * r) % 5 = 0 := by
          have : b * b = 5 * (5 * q * q + 2 * q * r) + r * r := by rw [hq]; grind
          have h0' : (b * b) % 5 = 0 := by rw [hb_sq]; exact Int.mul_emod_right 5 _
          rw [this, Int.mul_add_emod_self_left] at h0'; exact h0'
        have hr0 : r = 0 := by
          have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases this with h | h | h | h | h <;> rw [h] at hmod <;> omega
        exact ⟨q, by omega⟩
      rcases h5_b with ⟨b1, hb1⟩
      -- Since 2a + 5 b1 = 5 c1, 5 ∣ 2a ⇒ 5 ∣ a
      have h5_a : (5 : Int) ∣ a := by
        have h2a : 2 * a = 5 * (c1 - b1) := by
          have : 2 * a + b = 5 * c1 := hc1
          rw [hb1] at this; omega
        let q := a / 5; let r := a % 5
        have hq : a = 5 * q + r := by have := Int.emod_add_mul_ediv a 5; omega
        have hr : 0 ≤ r ∧ r < 5 := ⟨Int.emod_nonneg a (by decide), Int.emod_lt_of_pos a (by decide)⟩
        have : (2 * r) % 5 = 0 := by
          have h1 : (2 * a) % 5 = 0 := by rw [h2a]; exact Int.mul_emod_right 5 _
          have h2 : 2 * a = 5 * (2 * q) + 2 * r := by rw [hq]; grind
          rw [h2, Int.mul_add_emod_self_left] at h1; exact h1
        have hr0 : r = 0 := by
          have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases this with h | h | h | h | h <;> rw [h] at this <;> omega
        exact ⟨q, by omega⟩
      rcases h5_a with ⟨a1, ha1⟩
      have hlt : Int.natAbs b1 < n := by
        have hpos : 0 < Int.natAbs b := Int.natAbs_pos.mpr hb
        have heq : Int.natAbs b = 5 * Int.natAbs b1 := by rw [hb1, Int.natAbs_mul]; rfl
        omega
      have h0' : a1 * a1 + a1 * b1 - b1 * b1 = 0 := by
        have : 25 * (a1 * a1 + a1 * b1 - b1 * b1) = 0 := by rw [ha1, hb1] at h0; grind
        omega
      have ⟨_, hb1_0⟩ := ih (Int.natAbs b1) hlt a1 b1 rfl h0'
      rw [hb1_0] at hb1; exact hb (by omega)

theorem natNorm_eq_zero_iff (x : ZPhi) : natNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hn0 : norm x = 0 := Int.natAbs_eq_zero.mp h
    have ⟨ha, hb⟩ := norm_eq_zero_imp x.b.natAbs x.a x.b rfl hn0
    ext <;> assumption
  · rintro rfl; rfl

theorem mul_eq_zero_iff (x y : ZPhi) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have hn : natNorm x * natNorm y = 0 := by rw [← natNorm_mul, h, natNorm_zero]
    rcases Nat.mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((natNorm_eq_zero_iff x).mp hx)
    · exact Or.inr ((natNorm_eq_zero_iff y).mp hy)
  · rintro (rfl | rfl)
    · exact zero_mul _
    · exact mul_zero _

theorem mul_left_cancel {a b c : ZPhi} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have hsub : a * (b - c) = 0 := by
    rw [mul_sub, h]
    ext <;> show _ - _ = 0 <;> omega
  rcases (mul_eq_zero_iff a (b - c)).mp hsub with ha0 | hbc
  · exact absurd ha0 ha
  · have := sub_add_cancel b c
    rw [hbc] at this
    ext
    · have h1 := congrArg ZPhi.a this; show b.a = c.a; exact h1.symm.trans (Int.zero_add c.a)
    · have h2 := congrArg ZPhi.b this; show b.b = c.b; exact h2.symm.trans (Int.zero_add c.b)

/-! ### 2. Units, Divisibility, and Norm-Euclidean Division -/

def IsUnit (u : ZPhi) : Prop := ∃ v : ZPhi, u * v = 1
def Dvd (a b : ZPhi) : Prop := ∃ c : ZPhi, b = a * c
def Coprime (a b : ZPhi) : Prop := ∀ d : ZPhi, Dvd d a → Dvd d b → IsUnit d
def Irred (p : ZPhi) : Prop :=
  1 < natNorm p ∧ ∀ a b : ZPhi, p = a * b → IsUnit a ∨ IsUnit b

theorem isUnit_iff_natNorm_eq_one (u : ZPhi) : IsUnit u ↔ natNorm u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have h1 : natNorm u * natNorm v = 1 := by rw [← natNorm_mul, hv, natNorm_one]
    exact Nat.eq_one_of_mul_eq_one_right h1
  · intro h1
    have hnorm : norm u = 1 ∨ norm u = -1 := by
      have : Int.natAbs (norm u) = 1 := h1
      omega
    rcases hnorm with hp | hn
    · refine ⟨conj u, ?_⟩
      rw [mul_conj, hp]; rfl
    · refine ⟨neg (conj u), ?_⟩
      have hmul : u * neg (conj u) = neg (u * conj u) := by zphi_ring
      rw [hmul, mul_conj, hn]; ext <;> decide

theorem isUnit_mul {u v : ZPhi} (hu : IsUnit u) (hv : IsUnit v) : IsUnit (u * v) := by
  rw [isUnit_iff_natNorm_eq_one] at hu hv ⊢
  rw [natNorm_mul, hu, hv]

theorem dvd_refl (a : ZPhi) : Dvd a a := ⟨1, (mul_one a).symm⟩
theorem dvd_trans {a b c : ZPhi} (h1 : Dvd a b) (h2 : Dvd b c) : Dvd a c := by
  rcases h1 with ⟨k1, rfl⟩; rcases h2 with ⟨k2, rfl⟩; exact ⟨k1 * k2, mul_assoc _ _ _⟩
theorem dvd_mul_right (a b : ZPhi) : Dvd a (a * b) := ⟨b, rfl⟩
theorem dvd_mul_left (a b : ZPhi) : Dvd b (a * b) := ⟨a, mul_comm a b⟩
theorem dvd_add {d a b : ZPhi} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a + b) := by
  rcases ha with ⟨k1, rfl⟩; rcases hb with ⟨k2, rfl⟩; exact ⟨k1 + k2, (mul_add _ _ _).symm⟩
theorem dvd_sub {d a b : ZPhi} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a - b) := by
  rcases ha with ⟨k1, rfl⟩; rcases hb with ⟨k2, rfl⟩; exact ⟨k1 - k2, (mul_sub _ _ _).symm⟩
theorem natNorm_dvd_of_dvd {a b : ZPhi} (h : Dvd a b) : natNorm a ∣ natNorm b := by
  rcases h with ⟨c, rfl⟩; exact ⟨natNorm c, natNorm_mul a c⟩

/-- Nearest integer quotient `q` with `2 * |n - d * q| ≤ |d|`. -/
def nearestDiv (n d : Int) : Int :=
  if 0 < d then (n + d / 2) / d else -((n + (-d) / 2) / (-d))

theorem nearestDiv_spec (n d : Int) (hd : d ≠ 0) :
    2 * Int.natAbs (n - d * nearestDiv n d) ≤ Int.natAbs d := by
  unfold nearestDiv
  by_cases hpos : 0 < d
  · simp only [hpos, ite_true]
    have hrem := Int.emod_add_mul_ediv (n + d / 2) d
    have hlo : 0 ≤ (n + d / 2) % d := Int.emod_nonneg _ (by omega)
    have hhi : (n + d / 2) % d < d := Int.emod_lt_of_pos _ hpos
    omega
  · simp only [hpos, ite_false]
    have hpos' : 0 < -d := by omega
    have hrem := Int.emod_add_mul_ediv (n + (-d) / 2) (-d)
    have hlo : 0 ≤ (n + (-d) / 2) % (-d) := Int.emod_nonneg _ (by omega)
    have hhi : (n + (-d) / 2) % (-d) < -d := Int.emod_lt_of_pos _ hpos'
    have hmul : d * -((n + (-d) / 2) / (-d)) = (-d) * ((n + (-d) / 2) / (-d)) := by grind
    rw [hmul]; omega

/-- **Norm-Euclidean Division in `Z[φ]`**:
    for all `α, β ∈ Z[φ]` with `β ≠ 0`, `∃ q r, α = β * q + r ∧ natNorm r < natNorm β`. -/
theorem zphi_euclid_div (α β : ZPhi) (hβ : β ≠ 0) :
    ∃ q r : ZPhi, α = β * q + r ∧ natNorm r < natNorm β := by
  let d : Int := norm β
  have hd_ne : d ≠ 0 := by
    intro h0; exact hβ ((natNorm_eq_zero_iff β).mp (by unfold natNorm; dsimp only [d] at h0; rw [h0]; rfl))
  have hd_abs_pos : 0 < Int.natAbs d := Int.natAbs_pos.mpr hd_ne
  let γ : ZPhi := α * conj β
  let qa : Int := nearestDiv γ.a d
  let qb : Int := nearestDiv γ.b d
  let q : ZPhi := ⟨qa, qb⟩
  let r : ZPhi := α - β * q
  refine ⟨q, r, ?_, ?_⟩
  · rw [add_comm]; exact (sub_add_cancel α (β * q)).symm
  · let u : Int := γ.a - d * qa
    let v : Int := γ.b - d * qb
    have hu : 2 * Int.natAbs u ≤ Int.natAbs d := nearestDiv_spec γ.a d hd_ne
    have hv : 2 * Int.natAbs v ≤ Int.natAbs d := nearestDiv_spec γ.b d hd_ne
    have hr_conj : r * conj β = ⟨u, v⟩ := by
      have h1 : r * conj β = γ - (β * conj β) * q := by
        dsimp only [r, γ]
        rw [sub_mul]
        congr 1
        rw [mul_assoc, mul_comm q (conj β), ← mul_assoc]
      rw [h1, mul_conj]
      ext
      · show γ.a - (d * qa + 0 * qb) = γ.a - d * qa; grind
      · show γ.b - (d * qb + 0 * qa + 0 * qb) = γ.b - d * qb; grind
    have hnorm_eq : natNorm r * Int.natAbs d = Int.natAbs (u * u + u * v - v * v) := by
      have h1 : natNorm (r * conj β) = natNorm ⟨u, v⟩ := congrArg natNorm hr_conj
      rw [natNorm_mul] at h1
      have hconj : natNorm (conj β) = Int.natAbs d := by
        unfold natNorm norm conj
        dsimp only [d, norm]
        have : (β.a + β.b) * (β.a + β.b) + (β.a + β.b) * -β.b - -β.b * -β.b =
               β.a * β.a + β.a * β.b - β.b * β.b := by grind
        rw [this]
      rw [hconj] at h1
      exact h1
    -- Triangle inequality: |4 (u^2 + u v - v^2)| ≤ 4 u^2 + 4 |u| |v| + 4 v^2 ≤ 3 d^2 < 4 d^2
    have hbound : 4 * Int.natAbs (u * u + u * v - v * v) ≤ 3 * (Int.natAbs d * Int.natAbs d) := by
      have h2u_sq : (2 * Int.natAbs u) * (2 * Int.natAbs u) ≤ Int.natAbs d * Int.natAbs d :=
        Nat.mul_le_mul hu hu
      have h2v_sq : (2 * Int.natAbs v) * (2 * Int.natAbs v) ≤ Int.natAbs d * Int.natAbs d :=
        Nat.mul_le_mul hv hv
      have h2uv : (2 * Int.natAbs u) * (2 * Int.natAbs v) ≤ Int.natAbs d * Int.natAbs d :=
        Nat.mul_le_mul hu hv
      have h4u : 4 * (u * u) = ((2 * Int.natAbs u) * (2 * Int.natAbs u) : Nat) := by
        have h1 : ((Int.natAbs u * Int.natAbs u : Nat) : Int) = u * u := Int.natAbs_mul_self
        have h2 : (2 * Int.natAbs u) * (2 * Int.natAbs u) = 4 * (Int.natAbs u * Int.natAbs u) := by grind
        rw [h2, Int.natCast_mul, h1]; rfl
      have h4v : 4 * (v * v) = ((2 * Int.natAbs v) * (2 * Int.natAbs v) : Nat) := by
        have h1 : ((Int.natAbs v * Int.natAbs v : Nat) : Int) = v * v := Int.natAbs_mul_self
        have h2 : (2 * Int.natAbs v) * (2 * Int.natAbs v) = 4 * (Int.natAbs v * Int.natAbs v) := by grind
        rw [h2, Int.natCast_mul, h1]; rfl
      have h4uv_abs : Int.natAbs (4 * (u * v)) = (2 * Int.natAbs u) * (2 * Int.natAbs v) := by
        rw [Int.natAbs_mul, Int.natAbs_mul]
        show 4 * (Int.natAbs u * Int.natAbs v) = (2 * Int.natAbs u) * (2 * Int.natAbs v); grind
      have h4_eq : 4 * Int.natAbs (u * u + u * v - v * v) = Int.natAbs (4 * (u * u) + 4 * (u * v) - 4 * (v * v)) := by
        have : 4 * (u * u + u * v - v * v) = 4 * (u * u) + 4 * (u * v) - 4 * (v * v) := by grind
        rw [← this, Int.natAbs_mul]; rfl
      rw [h4_eq]
      omega
    have hdd_pos : 0 < Int.natAbs d * Int.natAbs d := Nat.mul_pos hd_abs_pos hd_abs_pos
    have hlt4 : 4 * (natNorm r * Int.natAbs d) < 4 * (Int.natAbs d * Int.natAbs d) := by
      rw [hnorm_eq]; omega
    have hlt : natNorm r * Int.natAbs d < Int.natAbs d * Int.natAbs d := by omega
    by_cases hlt' : natNorm r < Int.natAbs d
    · exact hlt'
    · exfalso
      have hle : Int.natAbs d ≤ natNorm r := by omega
      have := Nat.mul_le_mul_right (Int.natAbs d) hle
      omega

/-! ### 3. Bézout, Irreducible = Prime, and Coprime Cubic Splitting in `Z[φ]` -/

theorem zphi_bezout : ∀ (n : Nat) (a b : ZPhi), natNorm b = n →
    ∃ g s t : ZPhi, g = s * a + t * b ∧ Dvd g a ∧ Dvd g b := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hbn
    by_cases hb0 : b = 0
    · subst hb0
      refine ⟨a, 1, 0, ?_, dvd_refl a, ⟨0, (mul_zero a).symm⟩⟩
      rw [one_mul, zero_mul]
      ext <;> show _ = _ + 0 <;> omega
    · rcases zphi_euclid_div a b hb0 with ⟨q, r, hqr, hrlt⟩
      rw [hbn] at hrlt
      rcases ih (natNorm r) hrlt b r rfl with ⟨g, s, t, hgst, hgb, hgr⟩
      refine ⟨g, t, s - t * q, ?_, ?_, hgb⟩
      · have hr_eq : r = a - b * q := by
          rw [hqr, add_comm]
          ext <;> show _ = (_ + _) - _ <;> omega
        rw [hgst, hr_eq, mul_sub, sub_mul]; zphi_ring
      · rw [hqr]
        exact dvd_add (dvd_trans hgb (dvd_mul_right b q)) hgr

theorem zphi_coprime_bezout {a b : ZPhi} (hcop : Coprime a b) :
    ∃ s t : ZPhi, s * a + t * b = 1 := by
  rcases zphi_bezout (natNorm b) a b rfl with ⟨g, s, t, hgst, hga, hgb⟩
  have hg_unit : IsUnit g := hcop g hga hgb
  rcases hg_unit with ⟨gInv, hgInv⟩
  refine ⟨gInv * s, gInv * t, ?_⟩
  calc (gInv * s) * a + (gInv * t) * b
      = gInv * (s * a + t * b) := by rw [mul_add, mul_assoc, mul_assoc]
    _ = gInv * g := by rw [hgst]
    _ = 1 := by rw [mul_comm, hgInv]

theorem zphi_euclid_lemma {a b c : ZPhi} (hcop : Coprime a b) (h : Dvd a (b * c)) : Dvd a c := by
  rcases zphi_coprime_bezout hcop with ⟨s, t, hst⟩
  rcases h with ⟨k, hk⟩
  refine ⟨s * c + t * k, ?_⟩
  calc c = 1 * c := (one_mul c).symm
    _ = (s * a + t * b) * c := by rw [hst]
    _ = s * a * c + t * (b * c) := by rw [add_mul]; congr 1; rw [mul_assoc]
    _ = s * a * c + t * (a * k) := by rw [hk]
    _ = a * (s * c + t * k) := by zphi_ring

theorem zphi_coprime_of_irred_not_dvd {p a : ZPhi} (hp : Irred p) (hndvd : ¬ Dvd p a) :
    Coprime p a := by
  intro d hdp hda
  rcases hdp with ⟨c, hc⟩
  rcases hp.2 d c hc with hdu | hcu
  · exact hdu
  · exfalso
    rcases hcu with ⟨cInv, hcInv⟩
    have hpd : Dvd p d := ⟨cInv, by rw [hc, mul_assoc, hcInv, mul_one]⟩
    exact hndvd (dvd_trans hpd hda)

theorem zphi_irred_dvd_mul {p a b : ZPhi} (hp : Irred p) (h : Dvd p (a * b)) :
    Dvd p a ∨ Dvd p b := by
  by_cases ha : Dvd p a
  · exact Or.inl ha
  · exact Or.inr (zphi_euclid_lemma (zphi_coprime_of_irred_not_dvd hp ha) h)

theorem zphi_coprime_mul_left {a b c : ZPhi} (hab : Coprime a c) (hbc : Coprime b c) :
    Coprime (a * b) c := by
  intro d hdab hdc
  rcases zphi_coprime_bezout hab with ⟨s1, t1, h1⟩
  rcases zphi_coprime_bezout hbc with ⟨s2, t2, h2⟩
  have hprod : (s1 * s2) * (a * b) + (s1 * a * t2 + t1 * s2 * b + t1 * t2 * c) * c = 1 := by
    have : (s1 * a + t1 * c) * (s2 * b + t2 * c) = 1 := by rw [h1, h2, one_mul]
    rw [← this]; zphi_ring
  have hd1 : Dvd d 1 := by
    rw [← hprod]
    exact dvd_add (dvd_trans hdab (dvd_mul_left _ _)) (dvd_trans hdc (dvd_mul_left _ _))
  rcases hd1 with ⟨inv, hinv⟩
  exact ⟨inv, hinv.symm⟩

theorem zphi_coprime_cube_left {a c : ZPhi} (hac : Coprime a c) : Coprime (a ^ 3) c := by
  rw [pow_three]
  exact zphi_coprime_mul_left (zphi_coprime_mul_left hac hac) hac

theorem zphi_exists_irred_factor : ∀ (n : Nat) (z : ZPhi), natNorm z = n → 1 < n →
    ∃ p : ZPhi, Irred p ∧ Dvd p z := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hzn h1
    by_cases hirr : Irred z
    · exact ⟨z, hirr, dvd_refl z⟩
    · have hdecomp : ∃ a b : ZPhi, z = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
        apply Classical.byContradiction
        intro hno
        apply hirr
        refine ⟨by rw [hzn]; exact h1, fun a b hab => ?_⟩
        apply Classical.byContradiction
        intro hneither
        apply hno
        exact ⟨a, b, hab, fun ha => hneither (Or.inl ha), fun hb => hneither (Or.inr hb)⟩
      rcases hdecomp with ⟨a, b, hab, hna, hnb⟩
      have hna1 : natNorm a ≠ 1 := fun h => hna ((isUnit_iff_natNorm_eq_one a).mpr h)
      have hnb1 : natNorm b ≠ 1 := fun h => hnb ((isUnit_iff_natNorm_eq_one b).mpr h)
      have hmul : natNorm a * natNorm b = n := by rw [← natNorm_mul, ← hab, hzn]
      have hna0 : natNorm a ≠ 0 := by intro h0; rw [h0, Nat.zero_mul] at hmul; omega
      have hnb0 : natNorm b ≠ 0 := by intro h0; rw [h0, Nat.mul_zero] at hmul; omega
      have ha_gt1 : 1 < natNorm a := by omega
      have ha_lt : natNorm a < n := by
        have hb_ge2 : 2 ≤ natNorm b := by omega
        have := Nat.mul_le_mul_left (natNorm a) hb_ge2
        omega
      rcases ih (natNorm a) ha_lt a rfl ha_gt1 with ⟨p, hp, hpa⟩
      exact ⟨p, hp, dvd_trans hpa ⟨b, hab⟩⟩

theorem zphi_coprime_comm {a b : ZPhi} (h : Coprime a b) : Coprime b a :=
  fun d hdb hda => h d hda hdb

theorem zphi_coprime_of_dvd_left {a a' b : ZPhi} (hd : Dvd a' a) (hcop : Coprime a b) :
    Coprime a' b :=
  fun d hda' hdb => hcop d (dvd_trans hda' hd) hdb

/-- **UFD Coprime Cubic Splitting in `Z[φ]`**:
    if `Coprime a b` and `a * b = c ^ 3` (with `c ≠ 0`), then `∃ u α, IsUnit u ∧ a = u * α ^ 3`. -/
theorem zphi_coprime_mul_eq_cube :
    ∀ (n : Nat) (a b c : ZPhi), natNorm a = n → c ≠ 0 → Coprime a b → a * b = c ^ 3 →
      ∃ u α : ZPhi, IsUnit u ∧ a = u * α ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b c han hc0 hcop heq
    have ha0 : a ≠ 0 := by
      intro h; subst h; rw [zero_mul] at heq
      have : natNorm (c ^ 3) = 0 := by rw [← heq, natNorm_zero]
      rw [pow_three, natNorm_mul, natNorm_mul] at this
      have hc_n0 : natNorm c ≠ 0 := fun h0 => hc0 ((natNorm_eq_zero_iff c).mp h0)
      rcases Nat.mul_eq_zero.mp this with h1 | h2
      · rcases Nat.mul_eq_zero.mp h1 with h3 | h4 <;> exact hc_n0 (by assumption)
      · exact hc_n0 h2
    have han_pos : 0 < natNorm a := Nat.pos_of_ne_zero (fun h0 => ha0 ((natNorm_eq_zero_iff a).mp h0))
    by_cases ha1 : n = 1
    · refine ⟨a, 1, (isUnit_iff_natNorm_eq_one a).mpr (by omega), ?_⟩
      rw [pow_three, one_mul, one_mul, mul_one]
    · have hgt1 : 1 < n := by omega
      rcases zphi_exists_irred_factor n a han hgt1 with ⟨p, hp, hpa⟩
      have hp0 : p ≠ 0 := by
        intro h; subst h; have := hp.1; rw [natNorm_zero] at this; omega
      have hpc3 : Dvd p (c ^ 3) := dvd_trans hpa ⟨b, heq.symm⟩
      have hpc : Dvd p c := by
        rw [pow_three] at hpc3
        rcases zphi_irred_dvd_mul hp hpc3 with h2 | h1
        · rcases zphi_irred_dvd_mul hp h2 with h1' | h1' <;> exact h1'
        · exact h1
      rcases hpc with ⟨c', hc'⟩
      have hp3_ab : Dvd (p ^ 3) (a * b) := ⟨c' ^ 3, by rw [heq, hc', mul_pow]⟩
      have hp_ndvd_b : ¬ Dvd p b := by
        intro hpb
        have hpu : IsUnit p := hcop p hpa hpb
        have h1 := (isUnit_iff_natNorm_eq_one p).mp hpu
        have := hp.1; omega
      have hp3_cop_b : Coprime (p ^ 3) b :=
        zphi_coprime_cube_left (zphi_coprime_of_irred_not_dvd hp hp_ndvd_b)
      have hp3_a : Dvd (p ^ 3) a := by
        rw [mul_comm] at hp3_ab
        exact zphi_euclid_lemma hp3_cop_b hp3_ab
      rcases hp3_a with ⟨a', ha'⟩
      have hc'0 : c' ≠ 0 := by
        intro h0; subst h0; rw [mul_zero] at hc'; exact hc0 hc'
      have heq' : a' * b = c' ^ 3 := by
        have hp3_ne0 : p ^ 3 ≠ 0 := by
          rw [pow_three]
          intro h0
          rcases (mul_eq_zero_iff _ _).mp h0 with h2 | h1
          · rcases (mul_eq_zero_iff _ _).mp h2 with h | h <;> exact hp0 h
          · exact hp0 h1
        apply mul_left_cancel hp3_ne0
        calc p ^ 3 * (a' * b) = (p ^ 3 * a') * b := (mul_assoc _ _ _).symm
          _ = a * b := by rw [← ha']
          _ = c ^ 3 := heq
          _ = (p * c') ^ 3 := by rw [hc']
          _ = p ^ 3 * c' ^ 3 := mul_pow p c' 3
      have ha'_cop : Coprime a' b := zphi_coprime_of_dvd_left ⟨p ^ 3, by rw [ha', mul_comm]⟩ hcop
      have ha'_lt : natNorm a' < n := by
        have hnm : natNorm a = natNorm (p ^ 3) * natNorm a' := by rw [ha', natNorm_mul]
        have hp3_gt1 : 1 < natNorm (p ^ 3) := by
          rw [pow_three, natNorm_mul, natNorm_mul]
          have := hp.1
          have h2 : 2 * 2 ≤ natNorm p * natNorm p := Nat.mul_le_mul (by omega) (by omega)
          have h3 : 4 * 2 ≤ (natNorm p * natNorm p) * natNorm p := Nat.mul_le_mul h2 (by omega)
          omega
        have ha'_pos : 0 < natNorm a' := by
          by_cases h0 : natNorm a' = 0
          · rw [h0, Nat.mul_zero] at hnm; omega
          · omega
        have := Nat.mul_le_mul_right (natNorm a') (by omega : 2 ≤ natNorm (p ^ 3))
        omega
      rcases ih (natNorm a') ha'_lt a' b c' rfl hc'0 ha'_cop heq' with ⟨u, α, hu, ha'_eq⟩
      refine ⟨u, p * α, hu, ?_⟩
      rw [ha', ha'_eq, mul_pow]
      rw [← mul_assoc, mul_comm (p ^ 3) u, mul_assoc]

/-! ### 4. Complete Unit Descent Modulo Cubes in `Z[φ]` -/

theorem phi_mul_inv : phi * phiInv = 1 := by ext <;> decide
theorem phiInv_mul : phiInv * phi = 1 := by ext <;> decide

theorem unit_step_phi_mod_cubes {ε0 c : ZPhi} (hε : ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) :
    ∃ ε1 c1 : ZPhi, (ε1 = 1 ∨ ε1 = phi ∨ ε1 = phiInv) ∧ (ε0 * c ^ 3) * phi = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * phi = (ε0 * phi) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) phi, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨phi, c, Or.inr (Or.inl rfl), by rw [one_mul]⟩
  · refine ⟨phiInv, phi * c, Or.inr (Or.inr rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1
  · exact ⟨1, c, Or.inl rfl, by rw [phiInv_mul]⟩

theorem unit_step_phiInv_mod_cubes {ε0 c : ZPhi} (hε : ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) :
    ∃ ε1 c1 : ZPhi, (ε1 = 1 ∨ ε1 = phi ∨ ε1 = phiInv) ∧ (ε0 * c ^ 3) * phiInv = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * phiInv = (ε0 * phiInv) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) phiInv, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨phiInv, c, Or.inr (Or.inr rfl), by rw [one_mul]⟩
  · exact ⟨1, c, Or.inl rfl, by rw [phi_mul_inv]⟩
  · refine ⟨phi, phiInv * c, Or.inr (Or.inl rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1

theorem unit_neg_mod_cubes {ε0 c : ZPhi} (hε : ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) :
    ∃ ε1 c1 : ZPhi, (ε1 = 1 ∨ ε1 = phi ∨ ε1 = phiInv) ∧ neg (ε0 * c ^ 3) = ε1 * c1 ^ 3 := by
  refine ⟨ε0, neg c, hε, ?_⟩
  have hneg3 : (neg c) ^ 3 = neg (c ^ 3) := by
    rw [pow_three, pow_three]; zphi_ring
  rw [hneg3]; zphi_ring

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- **Complete Unit Descent Modulo Cubes in `Z[φ]`**:
    every unit `u` of `Z[φ]` can be written as `u = ε_0 * c^3` with `ε_0 ∈ {1, φ, φ⁻¹}`. -/
theorem zphi_unit_mod_cubes_aux : ∀ (n : Nat) (u : ZPhi), Int.natAbs u.a + Int.natAbs u.b = n →
    IsUnit u → ∃ ε0 c : ZPhi, (ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) ∧ u = ε0 * c ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hsz hu
    have hn1 : norm u = 1 ∨ norm u = -1 := by
      have : Int.natAbs (norm u) = 1 := (isUnit_iff_natNorm_eq_one u).mp hu
      omega
    have hnorm_eq : u.a * u.a + u.a * u.b - u.b * u.b = 1 ∨
                    u.a * u.a + u.a * u.b - u.b * u.b = -1 := hn1
    by_cases hb0 : u.b = 0
    · have ha1 : u.a = 1 ∨ u.a = -1 := by
        rw [hb0] at hnorm_eq
        have hsq : u.a * u.a = 1 := by
          have : 0 ≤ u.a * u.a := int_sq_nonneg u.a
          omega
        have : Int.natAbs u.a * Int.natAbs u.a = 1 := by
          have h1 : (u.a * u.a).natAbs = u.a.natAbs * u.a.natAbs := Int.natAbs_mul u.a u.a
          rw [hsq] at h1; exact h1.symm
        have := Nat.eq_one_of_mul_eq_one_right this
        omega
      rcases ha1 with ha | ha
      · exact ⟨1, 1, Or.inl rfl, by ext; exact ha; exact hb0⟩
      · refine ⟨1, neg 1, Or.inl rfl, ?_⟩
        ext
        · rw [ha]; decide
        · rw [hb0]; decide
    · by_cases hb_pos : 0 < u.b
      · by_cases ha0 : u.a = 0
        · have hb1 : u.b = 1 := by
            rw [ha0] at hnorm_eq
            have hsq : u.b * u.b = 1 := by
              have : 0 ≤ u.b * u.b := int_sq_nonneg u.b
              omega
            have : Int.natAbs u.b * Int.natAbs u.b = 1 := by
              have h1 : (u.b * u.b).natAbs = u.b.natAbs * u.b.natAbs := Int.natAbs_mul u.b u.b
              rw [hsq] at h1; exact h1.symm
            have := Nat.eq_one_of_mul_eq_one_right this
            omega
          exact ⟨phi, 1, Or.inr (Or.inl rfl), by ext; exact ha0; exact hb1⟩
        · by_cases ha_pos : 0 < u.a
          · by_cases hge : u.b ≤ u.a
            · -- u.a ≥ u.b > 0 forces u.a = 1, u.b = 1, i.e. u = φ^2 = φ⁻¹ * φ^3
              have h11 : u.a = 1 ∧ u.b = 1 := by
                have hsq : u.b * u.b ≤ u.a * u.a := Int.mul_le_mul hge hge (by omega) (by omega)
                have hab : u.b * u.b ≤ u.a * u.b := Int.mul_le_mul_of_nonneg_right hge (by omega)
                have hbb : 1 ≤ u.b * u.b := by
                  have := Int.mul_le_mul (by omega : (1 : Int) ≤ u.b) (by omega : (1 : Int) ≤ u.b) (by decide) (by omega)
                  omega
                have hbb1 : u.b * u.b = 1 := by omega
                have hb1 : u.b = 1 := by
                  have h1 : (u.b * u.b).natAbs = u.b.natAbs * u.b.natAbs := Int.natAbs_mul u.b u.b
                  rw [hbb1] at h1
                  have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
                rw [hb1] at hnorm_eq
                have haa1 : u.a * u.a + u.a = 2 := by
                  have : 0 ≤ u.a * u.a := int_sq_nonneg u.a; omega
                have : u.a = 1 := by
                  by_cases h2 : 2 ≤ u.a
                  · have := Int.mul_le_mul h2 h2 (by decide) (by omega); omega
                  · omega
                exact ⟨this, hb1⟩
              refine ⟨phiInv, phi, Or.inr (Or.inr rfl), ?_⟩
              ext
              · rw [h11.1]; decide
              · rw [h11.2]; decide
            · -- 0 < u.a < u.b: u' = u * φ⁻¹ = (u.b - u.a) + u.a * φ strictly shrinks |a| + |b|
              let u' := u * phiInv
              have hu'_a : u'.a = u.b - u.a := by show u.a * (-1) + u.b * 1 = u.b - u.a; grind
              have hu'_b : u'.b = u.a := by show u.a * 1 + u.b * (-1) + u.b * 1 = u.a; grind
              have hlt : Int.natAbs u'.a + Int.natAbs u'.b < n := by rw [hu'_a, hu'_b]; omega
              have hu'_unit : IsUnit u' := isUnit_mul hu ⟨phi, phiInv_mul⟩
              rcases ih (Int.natAbs u'.a + Int.natAbs u'.b) hlt u' rfl hu'_unit with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_phi_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (phiInv * phi) := by rw [phiInv_mul]
                _ = u' * phi := (mul_assoc u phiInv phi).symm
                _ = (ε0 * c ^ 3) * phi := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
          · -- u.a < 0, u.b > 0
            have ha_neg : u.a < 0 := by omega
            by_cases hle : -u.a ≤ u.b
            · -- 0 < -u.a ≤ u.b forces u.a = -1, u.b = 1, i.e. u = φ⁻¹
              have h11 : u.a = -1 ∧ u.b = 1 := by
                let c := -u.a
                have hc_pos : 0 < c := by omega
                have hcb : c ≤ u.b := hle
                have hnorm_c : c * c - c * u.b - u.b * u.b = 1 ∨ c * c - c * u.b - u.b * u.b = -1 := by
                  have : u.a * u.a + u.a * u.b - u.b * u.b = c * c - c * u.b - u.b * u.b := by
                    dsimp only [c]; grind
                  rwa [← this]
                have hcc : c * c ≤ c * u.b := Int.mul_le_mul_of_nonneg_left hcb (by omega)
                have hbb : 1 ≤ u.b * u.b := by
                  have := Int.mul_le_mul (by omega : (1 : Int) ≤ u.b) (by omega : (1 : Int) ≤ u.b) (by decide) (by omega)
                  omega
                have hbb1 : u.b * u.b = 1 := by omega
                have hb1 : u.b = 1 := by
                  have h1 : (u.b * u.b).natAbs = u.b.natAbs * u.b.natAbs := Int.natAbs_mul u.b u.b
                  rw [hbb1] at h1
                  have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
                exact ⟨by omega, hb1⟩
              exact ⟨phiInv, 1, Or.inr (Or.inr rfl), by ext; exact h11.1; exact h11.2⟩
            · -- u.b < -u.a: u' = u * φ = u.b + (u.a + u.b) * φ strictly shrinks |a| + |b|
              let u' := u * phi
              have hu'_a : u'.a = u.b := by show u.a * 0 + u.b * 1 = u.b; grind
              have hu'_b : u'.b = u.a + u.b := by show u.a * 1 + u.b * 0 + u.b * 1 = u.a + u.b; grind
              have hlt : Int.natAbs u'.a + Int.natAbs u'.b < n := by rw [hu'_a, hu'_b]; omega
              have hu'_unit : IsUnit u' := isUnit_mul hu ⟨phiInv, phi_mul_inv⟩
              rcases ih (Int.natAbs u'.a + Int.natAbs u'.b) hlt u' rfl hu'_unit with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_phiInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (phi * phiInv) := by rw [phi_mul_inv]
                _ = u' * phiInv := (mul_assoc u phi phiInv).symm
                _ = (ε0 * c ^ 3) * phiInv := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
      · -- u.b < 0: negate u, reducing to u.b > 0 with same size (handled directly by one more step)
        let v := neg u
        have hv_b : 0 < v.b := by show 0 < -u.b; omega
        have hv_unit : IsUnit v := by
          rw [isUnit_iff_natNorm_eq_one] at hu ⊢
          have : norm v = norm u := by unfold norm v neg; grind
          unfold natNorm; rw [this]; exact hu
        have hv_norm : v.a * v.a + v.a * v.b - v.b * v.b = 1 ∨
                       v.a * v.a + v.a * v.b - v.b * v.b = -1 := by
          have : norm v = norm u := by unfold norm v neg; grind
          change norm v = 1 ∨ norm v = -1
          rw [this]; exact hn1
        have hv_sz : Int.natAbs v.a + Int.natAbs v.b = n := by
          show Int.natAbs (-u.a) + Int.natAbs (-u.b) = n
          rw [Int.natAbs_neg, Int.natAbs_neg]; exact hsz
        -- Solve for v (which has v.b > 0) then negate back via unit_neg_mod_cubes
        have hv_res : ∃ ε0 c : ZPhi, (ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) ∧ v = ε0 * c ^ 3 := by
          by_cases ha0 : v.a = 0
          · have hb1 : v.b = 1 := by
              rw [ha0] at hv_norm
              have hsq : v.b * v.b = 1 := by have := int_sq_nonneg v.b; omega
              have h1 : (v.b * v.b).natAbs = v.b.natAbs * v.b.natAbs := Int.natAbs_mul v.b v.b
              rw [hsq] at h1; have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
            exact ⟨phi, 1, Or.inr (Or.inl rfl), by ext; exact ha0; exact hb1⟩
          · by_cases ha_pos : 0 < v.a
            · by_cases hge : v.b ≤ v.a
              · have h11 : v.a = 1 ∧ v.b = 1 := by
                  have hsq : v.b * v.b ≤ v.a * v.a := Int.mul_le_mul hge hge (by omega) (by omega)
                  have hab : v.b * v.b ≤ v.a * v.b := Int.mul_le_mul_of_nonneg_right hge (by omega)
                  have hbb : 1 ≤ v.b * v.b := by
                    have := Int.mul_le_mul (by omega : (1 : Int) ≤ v.b) (by omega : (1 : Int) ≤ v.b) (by decide) (by omega)
                    omega
                  have hbb1 : v.b * v.b = 1 := by omega
                  have hb1 : v.b = 1 := by
                    have h1 : (v.b * v.b).natAbs = v.b.natAbs * v.b.natAbs := Int.natAbs_mul v.b v.b
                    rw [hbb1] at h1; have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
                  rw [hb1] at hv_norm
                  have : v.a = 1 := by
                    by_cases h2 : 2 ≤ v.a
                    · have := Int.mul_le_mul h2 h2 (by decide) (by omega); omega
                    · omega
                  exact ⟨this, hb1⟩
                refine ⟨phiInv, phi, Or.inr (Or.inr rfl), ?_⟩
                ext
                · rw [h11.1]; decide
                · rw [h11.2]; decide
              · let v' := v * phiInv
                have hv'_a : v'.a = v.b - v.a := by show v.a * (-1) + v.b * 1 = v.b - v.a; grind
                have hv'_b : v'.b = v.a := by show v.a * 1 + v.b * (-1) + v.b * 1 = v.a; grind
                have hlt : Int.natAbs v'.a + Int.natAbs v'.b < n := by rw [hv'_a, hv'_b]; omega
                rcases ih (Int.natAbs v'.a + Int.natAbs v'.b) hlt v' rfl
                  (isUnit_mul hv_unit ⟨phi, phiInv_mul⟩) with ⟨ε0, c, hε, hv'_eq⟩
                rcases unit_step_phi_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
                refine ⟨ε1, c1, hε1, ?_⟩
                calc v = v * 1 := (mul_one v).symm
                  _ = v * (phiInv * phi) := by rw [phiInv_mul]
                  _ = v' * phi := (mul_assoc v phiInv phi).symm
                  _ = (ε0 * c ^ 3) * phi := by rw [hv'_eq]
                  _ = ε1 * c1 ^ 3 := hstep
            · have ha_neg : v.a < 0 := by omega
              by_cases hle : -v.a ≤ v.b
              · have h11 : v.a = -1 ∧ v.b = 1 := by
                  let c := -v.a
                  have hnorm_c : c * c - c * v.b - v.b * v.b = 1 ∨ c * c - c * v.b - v.b * v.b = -1 := by
                    have : v.a * v.a + v.a * v.b - v.b * v.b = c * c - c * v.b - v.b * v.b := by
                      dsimp only [c]; grind
                    rwa [← this]
                  have hcc : c * c ≤ c * v.b := Int.mul_le_mul_of_nonneg_left hle (by omega)
                  have hbb : 1 ≤ v.b * v.b := by
                    have := Int.mul_le_mul (by omega : (1 : Int) ≤ v.b) (by omega : (1 : Int) ≤ v.b) (by decide) (by omega)
                    omega
                  have hbb1 : v.b * v.b = 1 := by omega
                  have hb1 : v.b = 1 := by
                    have h1 : (v.b * v.b).natAbs = v.b.natAbs * v.b.natAbs := Int.natAbs_mul v.b v.b
                    rw [hbb1] at h1; have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
                  exact ⟨by omega, hb1⟩
                exact ⟨phiInv, 1, Or.inr (Or.inr rfl), by ext; exact h11.1; exact h11.2⟩
              · let v' := v * phi
                have hv'_a : v'.a = v.b := by show v.a * 0 + v.b * 1 = v.b; grind
                have hv'_b : v'.b = v.a + v.b := by show v.a * 1 + v.b * 0 + v.b * 1 = v.a + v.b; grind
                have hlt : Int.natAbs v'.a + Int.natAbs v'.b < n := by rw [hv'_a, hv'_b]; omega
                rcases ih (Int.natAbs v'.a + Int.natAbs v'.b) hlt v' rfl
                  (isUnit_mul hv_unit ⟨phiInv, phi_mul_inv⟩) with ⟨ε0, c, hε, hv'_eq⟩
                rcases unit_step_phiInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
                refine ⟨ε1, c1, hε1, ?_⟩
                calc v = v * 1 := (mul_one v).symm
                  _ = v * (phi * phiInv) := by rw [phi_mul_inv]
                  _ = v' * phiInv := (mul_assoc v phi phiInv).symm
                  _ = (ε0 * c ^ 3) * phiInv := by rw [hv'_eq]
                  _ = ε1 * c1 ^ 3 := hstep
        rcases hv_res with ⟨ε0, c, hε, hv_eq⟩
        rcases unit_neg_mod_cubes hε with ⟨ε1, c1, hε1, hneg⟩
        refine ⟨ε1, c1, hε1, ?_⟩
        have hu_neg : u = neg v := by ext <;> show _ = -(-_) <;> omega
        rw [hu_neg, hv_eq, hneg]

theorem zphi_unit_mod_cubes (u : ZPhi) (hu : IsUnit u) :
    ∃ ε0 c : ZPhi, (ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) ∧ u = ε0 * c ^ 3 :=
  zphi_unit_mod_cubes_aux (Int.natAbs u.a + Int.natAbs u.b) u rfl hu

/-! ### 5. Exact Reduction of `W_5(y) = v^3` (Even `y`, `5 ∤ y`) to the Cubic Thue Equation -/

/-- When `5 ∤ y`, the element `α = (4 y^2 - 2) - φ` is coprime to its conjugate `conj α`. -/
theorem coprime_W5_factor {y : Int} (hnd5 : ¬ (5 : Int) ∣ y) :
    Coprime ⟨4 * y * y - 2, -1⟩ (conj ⟨4 * y * y - 2, -1⟩) := by
  let α : ZPhi := ⟨4 * y * y - 2, -1⟩
  intro d hd1 hd2
  -- conj α - α = ⟨-1, 2⟩, whose natNorm is 5
  have hd_diff : Dvd d ⟨-1, 2⟩ := by
    have heq : conj α - α = ⟨-1, 2⟩ := by zphi_ring
    rw [← heq]
    exact dvd_sub hd2 hd1
  have hdvd5 : natNorm d ∣ 5 := by
    have h := natNorm_dvd_of_dvd hd_diff
    have hn5 : natNorm ⟨-1, 2⟩ = 5 := by decide
    rwa [hn5] at h
  have hnorm_α : norm α = 16 * y ^ 4 - 20 * y ^ 2 + 5 := by
    unfold α norm; simp [Int.pow_succ, Int.pow_zero]; grind
  have hdvd_W5 : natNorm d ∣ (16 * y ^ 4 - 20 * y ^ 2 + 5).natAbs := by
    have h := natNorm_dvd_of_dvd hd1
    unfold natNorm at h; rw [hnorm_α] at h; exact h
  have hd_eq1 : natNorm d = 1 := by
    have hle := Nat.le_of_dvd (by decide) hdvd5
    have hpos : 0 < natNorm d := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0] at hdvd5; rcases hdvd5 with ⟨k, hk⟩; simp at hk)
    have hcases : natNorm d = 1 ∨ natNorm d = 2 ∨ natNorm d = 3 ∨ natNorm d = 4 ∨ natNorm d = 5 := by omega
    rcases hcases with h1 | h2 | h3 | h4 | h5
    · exact h1
    · rw [h2] at hdvd5; exact absurd hdvd5 (by decide)
    · rw [h3] at hdvd5; exact absurd hdvd5 (by decide)
    · rw [h4] at hdvd5; exact absurd hdvd5 (by decide)
    · exfalso
      rw [h5] at hdvd_W5
      have h5_W5 : (5 : Int) ∣ (16 * y ^ 4 - 20 * y ^ 2 + 5) := Int.ofNat_dvd_left.mpr hdvd_W5
      have h5_y4 : (5 : Int) ∣ (16 * y ^ 4) := by
        rcases h5_W5 with ⟨k, hk⟩
        refine ⟨k + 4 * y ^ 2 - 1, ?_⟩; grind
      -- 5 ∣ 16 y^4 ⇒ 5 ∣ y
      let q := y / 5; let r := y % 5
      have hq : y = 5 * q + r := by have := Int.emod_add_mul_ediv y 5; omega
      have hr : 0 ≤ r ∧ r < 5 := ⟨Int.emod_nonneg y (by decide), Int.emod_lt_of_pos y (by decide)⟩
      have hmod0 : (16 * (r * r * r * r)) % 5 = 0 := by
        rcases h5_y4 with ⟨m, hm⟩
        have h1 : (16 * y ^ 4) % 5 = 0 := by rw [hm]; exact Int.mul_emod_right 5 m
        have hy4 : y ^ 4 = y * y * y * y := by simp [Int.pow_succ, Int.pow_zero]
        rw [hy4, hq] at h1
        have hexp : 16 * ((5 * q + r) * (5 * q + r) * (5 * q + r) * (5 * q + r)) =
                    5 * (16 * (125 * q * q * q * q + 100 * q * q * q * r + 30 * q * q * r * r + 4 * q * r * r * r)) +
                    16 * (r * r * r * r) := by grind
        rw [hexp, Int.mul_add_emod_self_left] at h1; exact h1
      have hr0 : r = 0 := by
        have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rcases this with h | h | h | h | h <;> rw [h] at hmod0 <;> omega
      exact hnd5 ⟨q, by omega⟩
  exact (isUnit_iff_natNorm_eq_one d).mpr hd_eq1

/-- Helper: `3 * A^2 * B + 3 * A * B^2 + 2 * B^3` is always even. -/
private theorem cube_b_coord_even (A B : Int) :
    (3 * A * A * B + 3 * A * B * B + 2 * B * B * B) % 2 = 0 := by
  have h1 : A % 2 = 0 ∨ A % 2 = 1 := by omega
  have h2 : B % 2 = 0 ∨ B % 2 = 1 := by omega
  let qA := A / 2; let rA := A % 2
  let qB := B / 2; let rB := B % 2
  have hA : A = 2 * qA + rA := by have := Int.emod_add_mul_ediv A 2; omega
  have hB : B = 2 * qB + rB := by have := Int.emod_add_mul_ediv B 2; omega
  have hmod : (3 * A * A * B + 3 * A * B * B + 2 * B * B * B) % 2 =
              (3 * rA * rA * rB + 3 * rA * rB * rB + 2 * rB * rB * rB) % 2 := by
    have : 3 * A * A * B + 3 * A * B * B + 2 * B * B * B =
           2 * (12 * qA * qA * qB + 6 * qA * qA * rB + 12 * qA * rA * qB + 6 * qA * rA * rB +
                3 * rA * rA * qB + 12 * qA * qB * qB + 12 * qA * qB * rB + 3 * qA * rB * rB +
                6 * rA * qB * qB + 6 * rA * qB * rB + 8 * qB * qB * qB + 12 * qB * qB * rB + 6 * qB * rB * rB) +
           (3 * rA * rA * rB + 3 * rA * rB * rB + 2 * rB * rB * rB) := by rw [hA, hB]; grind
    rw [this, Int.mul_add_emod_self_left]
  rw [hmod]
  rcases h1 with ha | ha <;> rcases h2 with hb | hb <;>
    (show (3 * rA * rA * rB + 3 * rA * rB * rB + 2 * rB * rB * rB) % 2 = 0;
     dsimp only [rA, rB]; rw [ha, hb]; decide)

/-- **Main Theorem (`W_5(y) = v^3` Exact Cubic Thue Reduction)**:
    for EVERY even integer `y` with `5 ∤ y`, if `16 y^4 - 20 y^2 + 5 = v^3`,
    then `ε_0 = 1` and `ε_0 = φ⁻¹` are unconditionally impossible by parity,
    forcing `ε_0 = φ` and integers `A, B` satisfying the cubic Thue equation
      `A^3 + 3 A^2 B + 6 A B^2 + 3 B^3 = -1`
    together with `4 y^2 - 2 = 3 A^2 B + 3 A B^2 + 2 B^3`. -/
theorem W5_cube_implies_thue {y v : Int} (hnd5 : ¬ (5 : Int) ∣ y)
    (heq : 16 * y ^ 4 - 20 * y ^ 2 + 5 = v ^ 3) :
    ∃ A B : Int,
      A ^ 3 + 3 * A ^ 2 * B + 6 * A * B ^ 2 + 3 * B ^ 3 = -1 ∧
      4 * y ^ 2 - 2 = 3 * A ^ 2 * B + 3 * A * B ^ 2 + 2 * B ^ 3 := by
  let α : ZPhi := ⟨4 * y * y - 2, -1⟩
  have hprod : α * conj α = (ofInt v) ^ 3 := by
    rw [mul_conj, ofInt_pow]
    congr 1
    have hn : norm α = 16 * y ^ 4 - 20 * y ^ 2 + 5 := by
      unfold α norm; simp [Int.pow_succ, Int.pow_zero]; grind
    rw [hn, heq]
  have hv_ne0 : ofInt v ≠ 0 := by
    intro h0
    have hv0 : v = 0 := congrArg ZPhi.a h0
    rw [hv0] at heq
    have hodd : (16 * y ^ 4 - 20 * y ^ 2 + 5) % 2 = 1 := by
      have : 16 * y ^ 4 - 20 * y ^ 2 + 5 = 2 * (8 * y ^ 4 - 10 * y ^ 2 + 2) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; decide
    rw [heq] at hodd; simp at hodd
  have hcop : Coprime α (conj α) := coprime_W5_factor hnd5
  rcases zphi_coprime_mul_eq_cube (natNorm α) α (conj α) (ofInt v) rfl hv_ne0 hcop hprod with
    ⟨u, γ, hu, hα_eq⟩
  rcases zphi_unit_mod_cubes u hu with ⟨ε0, c, hε0, hu_eq⟩
  let δ : ZPhi := c * γ
  have hmain : α = ε0 * δ ^ 3 := by
    rw [hα_eq, hu_eq, mul_assoc, ← mul_pow]
  let A : Int := δ.a
  let B : Int := δ.b
  have hcube_a : (δ ^ 3).a = A * A * A + 3 * A * B * B + B * B * B := by
    rw [pow_three]
    dsimp only [A, B, HMul.hMul, Mul.mul, mul]; grind
  have hcube_b : (δ ^ 3).b = 3 * A * A * B + 3 * A * B * B + 2 * B * B * B := by
    rw [pow_three]
    dsimp only [A, B, HMul.hMul, Mul.mul, mul]; grind
  have hb_even : (δ ^ 3).b % 2 = 0 := by rw [hcube_b]; exact cube_b_coord_even A B
  rcases hε0 with rfl | rfl | rfl
  · -- Case ε0 = 1: b-coord gives -1 = (δ^3).b, impossible since (δ^3).b is even!
    exfalso
    rw [one_mul] at hmain
    have hb_eq : (-1 : Int) = (δ ^ 3).b := congrArg ZPhi.b hmain
    rw [← hb_eq] at hb_even
    omega
  · -- Case ε0 = φ: yields the exact cubic Thue equation!
    have ha_eq : 4 * y * y - 2 = (δ ^ 3).b := by
      have h0 : 4 * y * y - 2 = (phi * δ ^ 3).a := congrArg ZPhi.a hmain
      have h1 : (phi * δ ^ 3).a = (δ ^ 3).b := by show 0 * (δ ^ 3).a + 1 * (δ ^ 3).b = (δ ^ 3).b; grind
      exact h0.trans h1
    have hb_eq : (-1 : Int) = (δ ^ 3).a + (δ ^ 3).b := by
      have h0 : (-1 : Int) = (phi * δ ^ 3).b := congrArg ZPhi.b hmain
      have h1 : (phi * δ ^ 3).b = (δ ^ 3).a + (δ ^ 3).b := by
        show 0 * (δ ^ 3).b + 1 * (δ ^ 3).a + 1 * (δ ^ 3).b = (δ ^ 3).a + (δ ^ 3).b; grind
      exact h0.trans h1
    rw [hcube_a, hcube_b] at hb_eq
    rw [hcube_b] at ha_eq
    refine ⟨A, B, ?_, ?_⟩
    · simp [Int.pow_succ, Int.pow_zero]; grind
    · simp [Int.pow_succ, Int.pow_zero]; grind
  · -- Case ε0 = φ⁻¹: a-coord gives 4 y^2 - 2 = (δ^3).b - (δ^3).a, b-coord gives -1 = (δ^3).a
    -- Since (δ^3).b is even and (δ^3).a = -1 is odd, RHS is odd while 4 y^2 - 2 is even!
    exfalso
    have ha_eq : 4 * y * y - 2 = (δ ^ 3).b - (δ ^ 3).a := by
      have h0 : 4 * y * y - 2 = (phiInv * δ ^ 3).a := congrArg ZPhi.a hmain
      have h1 : (phiInv * δ ^ 3).a = (δ ^ 3).b - (δ ^ 3).a := by
        show (-1) * (δ ^ 3).a + 1 * (δ ^ 3).b = (δ ^ 3).b - (δ ^ 3).a; grind
      exact h0.trans h1
    have hb_eq : (-1 : Int) = (δ ^ 3).a := by
      have h0 : (-1 : Int) = (phiInv * δ ^ 3).b := congrArg ZPhi.b hmain
      have h1 : (phiInv * δ ^ 3).b = (δ ^ 3).a := by
        show (-1) * (δ ^ 3).b + 1 * (δ ^ 3).a + 1 * (δ ^ 3).b = (δ ^ 3).a; grind
      exact h0.trans h1
    rw [← hb_eq] at ha_eq
    have hlhs_even : (4 * y * y - 2) % 2 = 0 := by
      have : 4 * y * y - 2 = 2 * (2 * y * y - 1) := by grind
      rw [this]; exact Int.mul_emod_right 2 _
    rw [ha_eq] at hlhs_even
    omega

end ZPhi


end ZPhiW5CubicReduction


/-! ============================================================================
    Source part: W5CubicThueComplete.lean
    ============================================================================ -/


/-
  W5CubicThueComplete.lean
  ------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Complete, unconditional solution of the cubic Thue equation from Entry 035:
    `A^3 + 3 A^2 B + 6 A B^2 + 3 B^3 = -1`
  via:
  1. Pure-integer fundamental-unit descent in the negative-discriminant cubic ring
     `Z[θ]` (`θ^3 + 3θ - 1 = 0`, discriminant `-135`), using exact integer Cholesky
     sum-of-squares certificates for the positive-definite quadratic form `Q_Z(a, b, c)`
     at `t_0 = 8/25` (zero Real analysis needed!);
  2. Elementary positivity induction ruling out all negative powers `θ^(-n)` (`n ≥ 1`);
  3. Skolem's 3-adic method on `θ^(3k+r) = θ^r (1 - 3θ)^k` via exact 3-adic valuations
     of binomial coefficients `C(k, j) * 3^j`, proving `c_2(θ^n) = 0 ↔ n ∈ {0, 1, 3}`.

  Combined with Entry 035 (`ZPhiW5CubicReduction.W5_cube_implies_thue`), this
  unconditionally proves that for EVERY integer `y` with `5 ∤ y`:
    `W_5(y) = 16 y^4 - 20 y^2 + 5 = v^3  ↔  y = ±1` (and `v = 1`),
  and in particular `W_5(y)` is NEVER a cube for any even integer `y` with `5 ∤ y`!

  Main theorems (all verified over standard axioms [propext, Classical.choice, Quot.sound]):
  1. `ztheta_unit_is_pow`: every `v ∈ Z[θ]` with `norm v = 1` is `θ^n` or `(θ⁻¹)^(n+1)`.
  2. `thetaInv_pow_c_pos`: `(θ⁻¹)^(n+1)` has strictly positive `θ^2`-coordinate.
  3. `theta_pow_c_eq_zero_iff`: `(θ^n).c = 0 ↔ n = 0 ∨ n = 1 ∨ n = 3`.
  4. `thue_W5_all_solutions`:
     `A^3 + 3 A^2 B + 6 A B^2 + 3 B^3 = -1 ↔ (A, B) ∈ {(-1, 0), (-1, 1), (2, -3)}`.
  5. `W5_thue_implies_y_pm_one` & `W5_thue_no_even_y`:
     the coupled system from Entry 035 forces `y = 1 ∨ y = -1`, ruling out all even `y`.
-/

namespace W5CubicThueComplete

/-! ### 1. Cubic Ring `Z[θ]` (`θ^3 = 1 - 3θ`) -/

@[ext]
structure ZTheta where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr

namespace ZTheta

def zero : ZTheta := ⟨0, 0, 0⟩
def one  : ZTheta := ⟨1, 0, 0⟩
def theta : ZTheta := ⟨0, 1, 0⟩
def thetaInv : ZTheta := ⟨3, 0, 1⟩
def ofInt (n : Int) : ZTheta := ⟨n, 0, 0⟩
def add (x y : ZTheta) : ZTheta := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def sub (x y : ZTheta) : ZTheta := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
def scale (k : Int) (x : ZTheta) : ZTheta := ⟨k * x.a, k * x.b, k * x.c⟩

/-- Multiplication in `Z[θ]` using `θ^3 = 1 - 3θ` and `θ^4 = θ - 3θ^2`. -/
def mul (x y : ZTheta) : ZTheta :=
  ⟨x.a * y.a + x.b * y.c + x.c * y.b,
   x.a * y.b + x.b * y.a - 3 * (x.b * y.c + x.c * y.b) + x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - 3 * x.c * y.c⟩

def pow (x : ZTheta) : Nat → ZTheta
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- Norm in `Z[θ]`: determinant of multiplication by `a + bθ + cθ^2`. -/
def norm (x : ZTheta) : Int :=
  let a := x.a; let b := x.b; let c := x.c
  a * ((a - 3 * c) * (a - 3 * c) - (c - 3 * b) * b) -
  c * (b * (a - 3 * c) - (c - 3 * b) * c) +
  b * (b * b - (a - 3 * c) * c)

instance : Zero ZTheta := ⟨zero⟩
instance : One ZTheta := ⟨one⟩
instance : Add ZTheta := ⟨add⟩
instance : Sub ZTheta := ⟨sub⟩
instance : Mul ZTheta := ⟨mul⟩
instance : HPow ZTheta Nat ZTheta := ⟨pow⟩

local macro "zt_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    OfNat.ofNat, Zero.zero, One.one, mul, add, sub, zero, one, scale, ofInt, theta, thetaInv] <;> grind))

theorem mul_comm (x y : ZTheta) : x * y = y * x := by zt_ring
theorem mul_assoc (x y z : ZTheta) : (x * y) * z = x * (y * z) := by zt_ring
theorem one_mul (x : ZTheta) : (1 : ZTheta) * x = x := by zt_ring
theorem mul_one (x : ZTheta) : x * (1 : ZTheta) = x := by rw [mul_comm, one_mul]
theorem add_zero (x : ZTheta) : x + 0 = x := by zt_ring
theorem zero_add (x : ZTheta) : 0 + x = x := by zt_ring
theorem add_comm (x y : ZTheta) : x + y = y + x := by zt_ring
theorem add_assoc (x y z : ZTheta) : (x + y) + z = x + (y + z) := by zt_ring
theorem mul_add (x y z : ZTheta) : x * (y + z) = x * y + x * z := by zt_ring
theorem add_mul (x y z : ZTheta) : (x + y) * z = x * z + y * z := by zt_ring
theorem scale_mul_left (k : Int) (x y : ZTheta) : scale k x * y = scale k (x * y) := by zt_ring
theorem scale_mul_right (k : Int) (x y : ZTheta) : x * scale k y = scale k (x * y) := by zt_ring
theorem scale_add (k : Int) (x y : ZTheta) : scale k (x + y) = scale k x + scale k y := by zt_ring
theorem scale_scale (j k : Int) (x : ZTheta) : scale j (scale k x) = scale (j * k) x := by zt_ring
theorem scale_one (x : ZTheta) : scale 1 x = x := by zt_ring
theorem scale_zero (x : ZTheta) : scale 0 x = 0 := by zt_ring
theorem add_scale (j k : Int) (x : ZTheta) : scale j x + scale k x = scale (j + k) x := by zt_ring

theorem theta_mul_inv : theta * thetaInv = 1 := by ext <;> decide
theorem thetaInv_mul : thetaInv * theta = 1 := by ext <;> decide
theorem theta_cube : theta ^ 3 = ⟨1, -3, 0⟩ := by ext <;> decide

theorem pow_zero (x : ZTheta) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZTheta) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZTheta) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]

theorem pow_add (x : ZTheta) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by rw [Nat.add_zero, pow_zero, mul_one]
  | n + 1 => by rw [Nat.add_succ, pow_succ, pow_add x m n, pow_succ, mul_assoc]

theorem pow_mul (x : ZTheta) (m : Nat) : ∀ n : Nat, x ^ (m * n) = (x ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, pow_zero, pow_zero]
  | n + 1 => by rw [Nat.mul_succ, pow_add, pow_mul x m n, pow_succ]

theorem mul_theta_coords (v : ZTheta) : v * theta = ⟨v.c, v.a - 3 * v.c, v.b⟩ := by zt_ring
theorem mul_thetaInv_coords (v : ZTheta) : v * thetaInv = ⟨3 * v.a + v.b, v.c, v.a⟩ := by zt_ring

theorem norm_mul_theta (v : ZTheta) : norm (v * theta) = norm v := by
  rw [mul_theta_coords]; unfold norm; grind

theorem norm_mul_thetaInv (v : ZTheta) : norm (v * thetaInv) = norm v := by
  rw [mul_thetaInv_coords]; unfold norm; grind

/-! ### 2. Pure-Integer Fundamental Unit Descent in `Z[θ]` (Zero `Real` Needed!) -/

def Lz (a b c : Int) : Int := 625 * a + 200 * b + 64 * c
def Mz (a b c : Int) : Int := (625 * a - 100 * b - 1907 * c) ^ 2 + 1923 * (25 * b - 8 * c) ^ 2
def Qz (a b c : Int) : Int := Lz a b c ^ 2 + 2 * Mz a b c
def QzV (v : ZTheta) : Int := Qz v.a v.b v.c

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem int_pow2_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  have : x ^ 2 = x * x := by simp [Int.pow_succ, Int.pow_zero]
  rw [this]; exact int_sq_nonneg x

theorem Mz_nonneg (a b c : Int) : 0 ≤ Mz a b c := by
  unfold Mz
  have h1 := int_pow2_nonneg (625 * a - 100 * b - 1907 * c)
  have h2 := int_pow2_nonneg (25 * b - 8 * c)
  omega

theorem Qz_nonneg (a b c : Int) : 0 ≤ Qz a b c := by
  unfold Qz
  have h1 := int_pow2_nonneg (Lz a b c)
  have h2 := Mz_nonneg a b c
  omega

private theorem nonneg_of_pos_mul {K X : Int} (hK : 0 < K) (h : 0 ≤ K * X) : 0 ≤ X := by
  by_cases hX : 0 ≤ X
  · exact hX
  · exfalso
    have hpos : 0 < K * (-X) := Int.mul_pos hK (by omega)
    have hneg : K * (-X) = -(K * X) := by grind
    omega

private theorem quad_expand_sq (p q r a b c : Int) :
    (p * a + q * b + r * c) ^ 2 =
    (p * p) * a ^ 2 + (q * q) * b ^ 2 + (r * r) * c ^ 2 +
    (2 * p * q) * (a * b) + (2 * p * r) * (a * c) + (2 * q * r) * (b * c) := by
  simp [Int.pow_succ, Int.pow_zero]; grind

private theorem quad_sos_nonneg
    {A B C D E F K c1 c2 c3 p1 q1 r1 p2 q2 r2 : Int}
    (hK : 0 < K) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hA : K * A = c1 * (p1 * p1) + c2 * (p2 * p2))
    (hB : K * B = c1 * (q1 * q1) + c2 * (q2 * q2))
    (hC : K * C = c1 * (r1 * r1) + c2 * (r2 * r2) + c3)
    (hD : K * D = c1 * (2 * p1 * q1) + c2 * (2 * p2 * q2))
    (hE : K * E = c1 * (2 * p1 * r1) + c2 * (2 * p2 * r2))
    (hF : K * F = c1 * (2 * q1 * r1) + c2 * (2 * q2 * r2))
    (a b c : Int) :
    0 ≤ A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * (a * b) + E * (a * c) + F * (b * c) := by
  apply nonneg_of_pos_mul hK
  have h1 : 0 ≤ c1 * (p1 * a + q1 * b + r1 * c) ^ 2 := Int.mul_nonneg hc1 (int_pow2_nonneg _)
  have h2 : 0 ≤ c2 * (p2 * a + q2 * b + r2 * c) ^ 2 := Int.mul_nonneg hc2 (int_pow2_nonneg _)
  have h3 : 0 ≤ c3 * c ^ 2 := Int.mul_nonneg hc3 (int_pow2_nonneg _)
  have hid :
      K * (A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * (a * b) + E * (a * c) + F * (b * c)) =
      c1 * (p1 * a + q1 * b + r1 * c) ^ 2 + c2 * (p2 * a + q2 * b + r2 * c) ^ 2 + c3 * c ^ 2 := by
    rw [quad_expand_sq p1 q1 r1 a b c, quad_expand_sq p2 q2 r2 a b c]
    calc
      K * (A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * (a * b) + E * (a * c) + F * (b * c))
          = (K * A) * a ^ 2 + (K * B) * b ^ 2 + (K * C) * c ^ 2 +
            (K * D) * (a * b) + (K * E) * (a * c) + (K * F) * (b * c) := by grind
      _ = (c1 * (p1 * p1) + c2 * (p2 * p2)) * a ^ 2 +
          (c1 * (q1 * q1) + c2 * (q2 * q2)) * b ^ 2 +
          (c1 * (r1 * r1) + c2 * (r2 * r2) + c3) * c ^ 2 +
          (c1 * (2 * p1 * q1) + c2 * (2 * p2 * q2)) * (a * b) +
          (c1 * (2 * p1 * r1) + c2 * (2 * p2 * r2)) * (a * c) +
          (c1 * (2 * q1 * r1) + c2 * (2 * q2 * r2)) * (b * c) := by
        rw [hA, hB, hC, hD, hE, hF]
      _ = c1 * ((p1 * p1) * a ^ 2 + (q1 * q1) * b ^ 2 + (r1 * r1) * c ^ 2 +
                (2 * p1 * q1) * (a * b) + (2 * p1 * r1) * (a * c) + (2 * q1 * r1) * (b * c)) +
          c2 * ((p2 * p2) * a ^ 2 + (q2 * q2) * b ^ 2 + (r2 * r2) * c ^ 2 +
                (2 * p2 * q2) * (a * b) + (2 * p2 * r2) * (a * c) + (2 * q2 * r2) * (b * c)) +
          c3 * c ^ 2 := by grind
  rw [hid]; omega

/-- Exact integer Cholesky SOS certificate 1:
    `Qz(v * θ) ≥ Qz(v) → Lz^2 ≤ 6 * Mz`. -/
theorem F1_sos (a b c : Int) :
    0 ≤ 5 * (6 * Mz a b c - Lz a b c ^ 2) - 6 * (Qz c (a - 3 * c) b - Qz a b c) := by
  have hL :
      5 * (6 * Mz a b c - Lz a b c ^ 2) - 6 * (Qz c (a - 3 * c) b - Qz a b c) =
      2014375 * a ^ 2 + 5797522 * b ^ 2 + 17838628 * c ^ 2 +
      (-500000) * (a * b) + (-11342500) * (a * c) + (-1637000) * (b * c) := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  rw [hL]
  exact quad_sos_nonneg
    (K := 3223 * 1032522967) (c1 := 625 * 1032522967) (c2 := 18) (c3 := 3223 * 1517760403891776)
    (p1 := 3223) (q1 := -400) (r1 := -9074)
    (p2 := 0) (q2 := 1032522967) (r2 := -272584750)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a b c

/-- Exact integer Cholesky SOS certificate 2:
    `Qz(v * θ⁻¹) ≥ Qz(v) → Mz ≤ 7 * Lz^2`. -/
theorem F2_sos (a b c : Int) :
    0 ≤ 4 * (7 * Lz a b c ^ 2 - Mz a b c) - 3 * (Qz (3 * a + b) c a - Qz a b c) := by
  have hL :
      4 * (7 * Lz a b c ^ 2 - Mz a b c) - 3 * (Qz (3 * a + b) c a - Qz a b c) =
      866886 * a ^ 2 + 148125 * b ^ 2 + 255168 * c ^ 2 +
      468750 * (a * b) + (-37500) * (a * c) + 18000 * (b * c) := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  rw [hL]
  exact quad_sos_nonneg
    (K := 288962 * 65311865) (c1 := 3 * 65311865) (c2 := 375) (c3 := 288962 * 5 * 3297296122764)
    (p1 := 288962) (q1 := 78125) (r1 := -6250)
    (p2 := 0) (q2 := 65311865) (r2 := 10841338)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a b c

/-- Exact integer Cholesky SOS certificate 3 (Box lower bound):
    `625^2 * (2*(a - 2c)^2 + 5*b^2 + 5*c^2) ≤ Qz(a, b, c)`. -/
theorem Qbox_sos (a b c : Int) :
    390625 * (2 * (a - 2 * c) ^ 2 + 5 * b ^ 2 + 5 * c ^ 2) ≤ Qz a b c := by
  have hid :
      817 * (Qz a b c - 390625 * (2 * (a - 2 * c) ^ 2 + 5 * b ^ 2 + 5 * c ^ 2)) =
      817 * 390625 * (a - 2 * c) ^ 2 + 625 * (817 * b - 600 * c) ^ 2 + 496339921 * c ^ 2 := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  have h1 := int_pow2_nonneg (a - 2 * c)
  have h2 := int_pow2_nonneg (817 * b - 600 * c)
  have h3 := int_pow2_nonneg c
  omega

/-- Exact algebraic remainder bound:
    `400 * (625^3 * norm ⟨a, b, c⟩ - Lz * Mz)^2 ≤ Qz^3`. -/
theorem norm_remainder_bound (a b c : Int) :
    400 * (244140625 * norm ⟨a, b, c⟩ - Lz a b c * Mz a b c) ^ 2 ≤ Qz a b c ^ 3 := by
  let x := a - 2 * c
  let R := 2 * x ^ 2 + 5 * b ^ 2 + 5 * c ^ 2
  have hx2 : 0 ≤ x ^ 2 := int_pow2_nonneg x
  have hb2 : 0 ≤ b ^ 2 := int_pow2_nonneg b
  have hc2 : 0 ≤ c ^ 2 := int_pow2_nonneg c
  have hR_nonneg : 0 ≤ R := by dsimp only [R]; omega
  have hbox : 390625 * R ≤ Qz a b c := Qbox_sos a b c
  have hQ3 : (390625 * R) ^ 3 ≤ Qz a b c ^ 3 := by
    have hsq : (390625 * R) * (390625 * R) ≤ Qz a b c * Qz a b c :=
      Int.mul_le_mul hbox hbox (by omega) (Qz_nonneg a b c)
    have hcu : (390625 * R) * (390625 * R) * (390625 * R) ≤ Qz a b c * Qz a b c * Qz a b c :=
      Int.mul_le_mul hsq hbox (by omega) (Int.mul_nonneg (Qz_nonneg a b c) (Qz_nonneg a b c))
    simpa [Int.pow_succ, Int.pow_zero] using hcu
  have herr_eq :
      244140625 * norm ⟨a, b, c⟩ - Lz a b c * Mz a b c =
      -5296875 * x * b * c + 1765625 * b ^ 3 - 5296875 * b * c ^ 2 + 3518481 * c ^ 3 := by
    dsimp only [x]; unfold norm Lz Mz; simp [Int.pow_succ, Int.pow_zero]; grind
  -- Cauchy-Schwarz: (u1 + u2 + u3 + u4)^2 ≤ 4*(u1^2 + u2^2 + u3^2 + u4^2)
  let u1 := -5296875 * x * b * c
  let u2 := 1765625 * b ^ 3
  let u3 := -5296875 * b * c ^ 2
  let u4 := 3518481 * c ^ 3
  have hcs : (u1 + u2 + u3 + u4) ^ 2 ≤ 4 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) := by
    have hdiff :
        4 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) - (u1 + u2 + u3 + u4) ^ 2 =
        (u1 - u2) ^ 2 + (u1 - u3) ^ 2 + (u1 - u4) ^ 2 +
        (u2 - u3) ^ 2 + (u2 - u4) ^ 2 + (u3 - u4) ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    have h1 := int_pow2_nonneg (u1 - u2); have h2 := int_pow2_nonneg (u1 - u3)
    have h3 := int_pow2_nonneg (u1 - u4); have h4 := int_pow2_nonneg (u2 - u3)
    have h5 := int_pow2_nonneg (u2 - u4); have h6 := int_pow2_nonneg (u3 - u4)
    omega
  -- Monomial bounds in terms of R^3:
  have hR_x : 2 * x ^ 2 ≤ R := by dsimp only [R]; omega
  have hR_b : 5 * b ^ 2 ≤ R := by dsimp only [R]; omega
  have hR_c : 5 * c ^ 2 ≤ R := by dsimp only [R]; omega
  have hxb_c : 50 * (x ^ 2 * b ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (2 * x ^ 2) * (5 * b ^ 2) ≤ R * R := Int.mul_le_mul hR_x hR_b (by omega) hR_nonneg
    have h2 : ((2 * x ^ 2) * (5 * b ^ 2)) * (5 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((2 * x ^ 2) * (5 * b ^ 2)) * (5 * c ^ 2) = 50 * (x ^ 2 * b ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hb6 : 125 * (b ^ 2 * b ^ 2 * b ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * b ^ 2) * (5 * b ^ 2) ≤ R * R := Int.mul_le_mul hR_b hR_b (by omega) hR_nonneg
    have h2 : ((5 * b ^ 2) * (5 * b ^ 2)) * (5 * b ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_b (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * b ^ 2) * (5 * b ^ 2)) * (5 * b ^ 2) = 125 * (b ^ 2 * b ^ 2 * b ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hb2c4 : 125 * (b ^ 2 * c ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * b ^ 2) * (5 * c ^ 2) ≤ R * R := Int.mul_le_mul hR_b hR_c (by omega) hR_nonneg
    have h2 : ((5 * b ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * b ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) = 125 * (b ^ 2 * c ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hc6 : 125 * (c ^ 2 * c ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * c ^ 2) * (5 * c ^ 2) ≤ R * R := Int.mul_le_mul hR_c hR_c (by omega) hR_nonneg
    have h2 : ((5 * c ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * c ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) = 125 * (c ^ 2 * c ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hu1 : u1 ^ 2 = 28056884765625 * (x ^ 2 * b ^ 2 * c ^ 2) := by
    dsimp only [u1]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu2 : u2 ^ 2 = 3117431640625 * (b ^ 2 * b ^ 2 * b ^ 2) := by
    dsimp only [u2]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu3 : u3 ^ 2 = 28056884765625 * (b ^ 2 * c ^ 2 * c ^ 2) := by
    dsimp only [u3]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu4 : u4 ^ 2 = 12379708547361 * (c ^ 2 * c ^ 2 * c ^ 2) := by
    dsimp only [u4]; simp [Int.pow_succ, Int.pow_zero]; grind
  -- Combine: 250 * 1600 * (u1^2 + u2^2 + u3^2 + u4^2) ≤ 250 * (390625^3) * R^3
  have hcomb : 400 * (u1 + u2 + u3 + u4) ^ 2 ≤ (390625 * R) ^ 3 := by
    have hpow390 : (390625 * R) ^ 3 = 59604644775390625 * R ^ 3 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    rw [hpow390]
    have h1 : 250 * u1 ^ 2 ≤ 5 * 28056884765625 * R ^ 3 := by rw [hu1]; omega
    have h2 : 250 * u2 ^ 2 ≤ 2 * 3117431640625 * R ^ 3 := by rw [hu2]; omega
    have h3 : 250 * u3 ^ 2 ≤ 2 * 28056884765625 * R ^ 3 := by rw [hu3]; omega
    have h4 : 250 * u4 ^ 2 ≤ 2 * 12379708547361 * R ^ 3 := by rw [hu4]; omega
    have hR3_nn : 0 ≤ R ^ 3 := by
      have : R ^ 3 = (R * R) * R := by simp [Int.pow_succ, Int.pow_zero]
      rw [this]; exact Int.mul_nonneg (Int.mul_nonneg hR_nonneg hR_nonneg) hR_nonneg
    omega
  rw [herr_eq]
  have hcomb' : 400 * (-5296875 * x * b * c + 1765625 * b ^ 3 - 5296875 * b * c ^ 2 + 3518481 * c ^ 3) ^ 2 ≤
      (390625 * R) ^ 3 := by
    have hequ : u1 + u2 + u3 + u4 =
        -5296875 * x * b * c + 1765625 * b ^ 3 - 5296875 * b * c ^ 2 + 3518481 * c ^ 3 := by
      dsimp only [u1, u2, u3, u4]; grind
    rwa [hequ] at hcomb
  exact Int.le_trans hcomb' hQ3

/-- If `v` is a local minimum of `QzV` under multiplication by `θ` and `θ⁻¹` and `norm v = 1`,
    then `QzV v ≤ 10 * 625^2` (forcing `|v.c| ≤ 1`, `|v.b| ≤ 1`, `|v.a - 2*v.c| ≤ 1`). -/
theorem local_min_unit_bounded {v : ZTheta} (hn : norm v = 1)
    (h1 : QzV v ≤ QzV (v * theta)) (h2 : QzV v ≤ QzV (v * thetaInv)) :
    QzV v ≤ 10 * 390625 := by
  let a := v.a; let b := v.b; let c := v.c
  have h1' : Qz a b c ≤ Qz c (a - 3 * c) b := by
    unfold QzV at h1; rw [mul_theta_coords] at h1; exact h1
  have h2' : Qz a b c ≤ Qz (3 * a + b) c a := by
    unfold QzV at h2; rw [mul_thetaInv_coords] at h2; exact h2
  have hF1 := F1_sos a b c
  have hF2 := F2_sos a b c
  have hL2_le : Lz a b c ^ 2 ≤ 6 * Mz a b c := by omega
  have hM_le : Mz a b c ≤ 7 * Lz a b c ^ 2 := by omega
  let S := Lz a b c ^ 2
  let W := Mz a b c
  have hS_nn : 0 ≤ S := int_pow2_nonneg (Lz a b c)
  have hW_nn : 0 ≤ W := Mz_nonneg a b c
  -- (S + 2W)^3 ≤ 140 * S * W^2
  have hQ3_le : Qz a b c ^ 3 ≤ 140 * (Lz a b c * Mz a b c) ^ 2 := by
    have hSW2 : (Lz a b c * Mz a b c) ^ 2 = S * W ^ 2 := by
      dsimp only [S, W]; simp [Int.pow_succ, Int.pow_zero]; grind
    have hQ_eq : Qz a b c ^ 3 = S ^ 3 + 6 * (S ^ 2 * W) + 12 * (S * W ^ 2) + 8 * W ^ 3 := by
      dsimp only [S, W]; unfold Qz; simp [Int.pow_succ, Int.pow_zero]; grind
    have hS3 : S ^ 3 ≤ 36 * (S * W ^ 2) := by
      have hsq : S * S ≤ (6 * W) * (6 * W) := Int.mul_le_mul hL2_le hL2_le hS_nn (by omega)
      have hcu : S * (S * S) ≤ S * ((6 * W) * (6 * W)) := Int.mul_le_mul_of_nonneg_left hsq hS_nn
      have hL : S * (S * S) = S ^ 3 := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : S * ((6 * W) * (6 * W)) = 36 * (S * W ^ 2) := by simp [Int.pow_succ, Int.pow_zero]; grind
      rw [hL, hR] at hcu; exact hcu
    have hS2W : S ^ 2 * W ≤ 6 * (S * W ^ 2) := by
      have h1 : S * (S * W) ≤ (6 * W) * (S * W) :=
        Int.mul_le_mul_of_nonneg_right hL2_le (Int.mul_nonneg hS_nn hW_nn)
      have hL : S * (S * W) = S ^ 2 * W := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : (6 * W) * (S * W) = 6 * (S * W ^ 2) := by simp [Int.pow_succ, Int.pow_zero]; grind
      rw [hL, hR] at h1; exact h1
    have hW3 : W ^ 3 ≤ 7 * (S * W ^ 2) := by
      have h1 : W * W ^ 2 ≤ (7 * S) * W ^ 2 :=
        Int.mul_le_mul_of_nonneg_right hM_le (int_pow2_nonneg W)
      have hL : W * W ^ 2 = W ^ 3 := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : (7 * S) * W ^ 2 = 7 * (S * W ^ 2) := by grind
      rw [hL, hR] at h1; exact h1
    rw [hSW2, hQ_eq]; omega
  -- Combine with norm_remainder_bound:
  have hrem := norm_remainder_bound a b c
  have hn_eq : norm ⟨a, b, c⟩ = 1 := hn
  rw [hn_eq, Int.mul_one] at hrem
  -- (LM)^2 ≤ 2 * 244140625^2 + 2 * (244140625 - LM)^2
  have hLM_sq : (Lz a b c * Mz a b c) ^ 2 ≤
      2 * (244140625 : Int) ^ 2 + 2 * (244140625 - Lz a b c * Mz a b c) ^ 2 := by
    have hsq : 0 ≤ (2 * (244140625 : Int) - Lz a b c * Mz a b c) ^ 2 := int_pow2_nonneg _
    have h2 : 2 * (244140625 : Int) ^ 2 + 2 * (244140625 - Lz a b c * Mz a b c) ^ 2 -
              (Lz a b c * Mz a b c) ^ 2 = (2 * 244140625 - Lz a b c * Mz a b c) ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    omega
  -- 3/10 * Q^3 ≤ 280 * 244140625^2 ⇒ Q^3 ≤ 1000 * 390625^3 = (10 * 390625)^3 ⇒ Q ≤ 10 * 390625
  have hQ3_num : Qz a b c ^ 3 ≤ (10 * 390625 : Int) ^ 3 := by omega
  by_cases hle : Qz a b c ≤ 10 * 390625
  · exact hle
  · exfalso
    have hgt : 10 * 390625 + 1 ≤ Qz a b c := by omega
    have hsq : (10 * 390625 + 1 : Int) * (10 * 390625 + 1) ≤ Qz a b c * Qz a b c :=
      Int.mul_le_mul hgt hgt (by decide) (Qz_nonneg a b c)
    have hcu : (10 * 390625 + 1 : Int) * (10 * 390625 + 1) * (10 * 390625 + 1) ≤
               Qz a b c * Qz a b c * Qz a b c :=
      Int.mul_le_mul hsq hgt (by decide) (Int.mul_nonneg (Qz_nonneg a b c) (Qz_nonneg a b c))
    have hQ_pow : Qz a b c ^ 3 = Qz a b c * Qz a b c * Qz a b c := by simp [Int.pow_succ, Int.pow_zero]
    rw [hQ_pow] at hQ3_num
    omega

/-- Finite box classification: the ONLY units `v ∈ Z[θ]` with `QzV v ≤ 10 * 625^2` are
    `1 = θ^0`, `θ = θ^1`, `θ^2 = ⟨0, 0, 1⟩`, and `θ⁻¹ = ⟨3, 0, 1⟩`. -/
theorem small_unit_classification {v : ZTheta} (hn : norm v = 1) (hQ : QzV v ≤ 10 * 390625) :
    v = 1 ∨ v = theta ∨ v = theta ^ 2 ∨ v = thetaInv := by
  have hbox := Qbox_sos v.a v.b v.c
  have hR : 2 * (v.a - 2 * v.c) ^ 2 + 5 * v.b ^ 2 + 5 * v.c ^ 2 ≤ 10 := by
    unfold QzV at hQ; omega
  have hx2 : (v.a - 2 * v.c) ^ 2 ≤ 5 := by
    have := int_pow2_nonneg v.b; have := int_pow2_nonneg v.c; omega
  have hb2 : v.b ^ 2 ≤ 2 := by
    have := int_pow2_nonneg (v.a - 2 * v.c); have := int_pow2_nonneg v.c; omega
  have hc2 : v.c ^ 2 ≤ 2 := by
    have := int_pow2_nonneg (v.a - 2 * v.c); have := int_pow2_nonneg v.b; omega
  have hbound1 : ∀ z : Int, z ^ 2 ≤ 2 → z = -1 ∨ z = 0 ∨ z = 1 := by
    intro z hz
    by_cases hle : -1 ≤ z ∧ z ≤ 1
    · omega
    · exfalso
      have h2 : 2 ≤ z.natAbs := by omega
      have hsq : 4 ≤ z.natAbs * z.natAbs := Nat.mul_le_mul h2 h2
      have hcast : ((z.natAbs * z.natAbs : Nat) : Int) = z ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
  have hbound2 : ∀ z : Int, z ^ 2 ≤ 5 → z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by
    intro z hz
    by_cases hle : -2 ≤ z ∧ z ≤ 2
    · omega
    · exfalso
      have h3 : 3 ≤ z.natAbs := by omega
      have hsq : 9 ≤ z.natAbs * z.natAbs := Nat.mul_le_mul h3 h3
      have hcast : ((z.natAbs * z.natAbs : Nat) : Int) = z ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
  rcases hbound1 v.c hc2 with hc | hc | hc <;>
  rcases hbound1 v.b hb2 with hb | hb | hb <;>
  rcases hbound2 (v.a - 2 * v.c) hx2 with hx | hx | hx | hx | hx
  all_goals
    have ha : v.a = 2 * v.c + (v.a - 2 * v.c) := by omega
    rw [hx, hc] at ha
    have hv_eq : v = ⟨v.a, v.b, v.c⟩ := rfl
    rw [ha, hb, hc] at hv_eq
    rw [hv_eq] at hn ⊢
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))
    | exact absurd hn (by decide)

/-- **Fundamental Unit Theorem in `Z[θ]` (100% Pure `Int`, Zero `Real`!)**:
    every `v ∈ Z[θ]` with `norm v = 1` is either `θ^n` (`n : Nat`) or `(θ⁻¹)^(n + 1)` (`n : Nat`). -/
theorem ztheta_unit_is_pow_aux : ∀ (M : Nat) (v : ZTheta), (QzV v).natAbs = M → norm v = 1 →
    (∃ n : Nat, v = theta ^ n) ∨ (∃ n : Nat, v = thetaInv ^ (n + 1)) := by
  intro M; induction M using Nat.strongRecOn with
  | ind M ih =>
    intro v hM hn
    have hQ_nn : 0 ≤ QzV v := Qz_nonneg v.a v.b v.c
    by_cases h1 : QzV (v * theta) < QzV v
    · have hQ1_nn : 0 ≤ QzV (v * theta) := Qz_nonneg _ _ _
      have hlt : (QzV (v * theta)).natAbs < M := by omega
      rcases ih (QzV (v * theta)).natAbs hlt (v * theta) rfl (by rw [norm_mul_theta]; exact hn) with
        ⟨n, hvn⟩ | ⟨n, hvn⟩
      · cases n with
        | zero =>
          right; refine ⟨0, ?_⟩
          rw [pow_zero] at hvn
          calc v = v * 1 := (mul_one v).symm
            _ = v * (theta * thetaInv) := by rw [theta_mul_inv]
            _ = (v * theta) * thetaInv := (mul_assoc _ _ _).symm
            _ = 1 * thetaInv := by rw [hvn]
            _ = thetaInv ^ 1 := by rw [one_mul, pow_one]
        | succ n' =>
          left; refine ⟨n', ?_⟩
          calc v = v * 1 := (mul_one v).symm
            _ = v * (theta * thetaInv) := by rw [theta_mul_inv]
            _ = (v * theta) * thetaInv := (mul_assoc _ _ _).symm
            _ = (theta ^ n' * theta) * thetaInv := by rw [hvn, pow_succ]
            _ = theta ^ n' * (theta * thetaInv) := mul_assoc _ _ _
            _ = theta ^ n' := by rw [theta_mul_inv, mul_one]
      · right; refine ⟨n + 1, ?_⟩
        calc v = v * 1 := (mul_one v).symm
          _ = v * (theta * thetaInv) := by rw [theta_mul_inv]
          _ = (v * theta) * thetaInv := (mul_assoc _ _ _).symm
          _ = thetaInv ^ (n + 1) * thetaInv := by rw [hvn]
          _ = thetaInv ^ (n + 2) := rfl
    · by_cases h2 : QzV (v * thetaInv) < QzV v
      · have hQ2_nn : 0 ≤ QzV (v * thetaInv) := Qz_nonneg _ _ _
        have hlt : (QzV (v * thetaInv)).natAbs < M := by omega
        rcases ih (QzV (v * thetaInv)).natAbs hlt (v * thetaInv) rfl
          (by rw [norm_mul_thetaInv]; exact hn) with ⟨n, hvn⟩ | ⟨n, hvn⟩
        · left; refine ⟨n + 1, ?_⟩
          calc v = v * 1 := (mul_one v).symm
            _ = v * (thetaInv * theta) := by rw [thetaInv_mul]
            _ = (v * thetaInv) * theta := (mul_assoc _ _ _).symm
            _ = theta ^ n * theta := by rw [hvn]
            _ = theta ^ (n + 1) := rfl
        · cases n with
          | zero =>
            left; refine ⟨0, ?_⟩
            calc v = v * 1 := (mul_one v).symm
              _ = v * (thetaInv * theta) := by rw [thetaInv_mul]
              _ = (v * thetaInv) * theta := (mul_assoc _ _ _).symm
              _ = thetaInv * theta := by rw [hvn, pow_one]
              _ = theta ^ 0 := thetaInv_mul
          | succ n' =>
            right; refine ⟨n', ?_⟩
            calc v = v * 1 := (mul_one v).symm
              _ = v * (thetaInv * theta) := by rw [thetaInv_mul]
              _ = (v * thetaInv) * theta := (mul_assoc _ _ _).symm
              _ = (thetaInv ^ (n' + 1) * thetaInv) * theta := by rw [hvn, pow_succ]
              _ = thetaInv ^ (n' + 1) * (thetaInv * theta) := mul_assoc _ _ _
              _ = thetaInv ^ (n' + 1) := by rw [thetaInv_mul, mul_one]
      · have hle : QzV v ≤ 10 * 390625 :=
          local_min_unit_bounded hn (by omega) (by omega)
        rcases small_unit_classification hn hle with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inl ⟨1, (pow_one theta).symm⟩
        · exact Or.inl ⟨2, rfl⟩
        · exact Or.inr ⟨0, (pow_one thetaInv).symm⟩

theorem ztheta_unit_is_pow (v : ZTheta) (hn : norm v = 1) :
    (∃ n : Nat, v = theta ^ n) ∨ (∃ n : Nat, v = thetaInv ^ (n + 1)) :=
  ztheta_unit_is_pow_aux (QzV v).natAbs v rfl hn

/-! ### 3. Negative Powers `(θ⁻¹)^(n + 1)` Never Have `c = 0` -/

theorem thetaInv_pow_pos : ∀ n : Nat,
    0 < (thetaInv ^ (n + 1)).a ∧ 0 ≤ (thetaInv ^ (n + 1)).b ∧ 0 < (thetaInv ^ (n + 1)).c
  | 0 => by refine ⟨by decide, by decide, by decide⟩
  | n + 1 => by
    rcases thetaInv_pow_pos n with ⟨ha, hb, hc⟩
    rw [pow_succ, mul_thetaInv_coords]
    dsimp only
    exact ⟨by omega, by omega, ha⟩

theorem thetaInv_pow_c_ne_zero (n : Nat) : (thetaInv ^ (n + 1)).c ≠ 0 := by
  have := (thetaInv_pow_pos n).2.2; omega

/-! ### 4. Skolem's 3-Adic Method on `θ^n` (`c_2(θ^n) = 0 ↔ n ∈ {0, 1, 3}`) -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    have hgt : ∀ a b : Nat, a < b → choose a b = 0 := by
      intro a; induction a with
      | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
      | succ a ih =>
        intro b hb; cases b with
        | zero => omega
        | succ b' => simp only [choose, ih b' (by omega), ih (b' + 1) (by omega)]
    simp only [choose, choose_self n, hgt n (n + 1) (by omega)]

theorem choose_gt : ∀ a b : Nat, a < b → choose a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    simp only [choose, choose_gt a b (by omega), choose_gt a (b + 1) (by omega)]

theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by simp only [choose, choose_one n]; omega

theorem choose_two : ∀ n : Nat, 2 * choose n 2 = n * (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := choose_two (n + 1)
    have hdef : choose (n + 2) 2 = choose (n + 1) 1 + choose (n + 1) 2 := rfl
    rw [hdef, choose_one]
    have : 2 * (n + 1 + choose (n + 1) 2) = 2 * (n + 1) + 2 * choose (n + 1) 2 := by omega
    rw [this, ih]
    have h1 : (n + 1) - 1 = n := by omega
    have h2 : (n + 2) - 1 = n + 1 := by omega
    rw [h1, h2]; grind

theorem mul_choose_succ : ∀ n j : Nat, (j + 1) * choose (n + 1) (j + 1) = (n + 1) * choose n j
  | 0, 0 => rfl
  | 0, j + 1 => by simp [choose]
  | n + 1, 0 => by simp [choose, choose_one]; omega
  | n + 1, j + 1 => by
    have ih1 := mul_choose_succ n j
    have ih2 := mul_choose_succ n (j + 1)
    have hdef : choose (n + 2) (j + 2) = choose (n + 1) (j + 1) + choose (n + 1) (j + 2) := rfl
    rw [hdef, Nat.mul_add]
    have h1 : (j + 2) * choose (n + 1) (j + 1) =
              choose (n + 1) (j + 1) + (j + 1) * choose (n + 1) (j + 1) := by grind
    have h2 : (j + 2) * choose (n + 1) (j + 2) = (n + 1) * choose n (j + 1) := ih2
    have h3 : (n + 2) * choose (n + 1) (j + 1) =
              choose (n + 1) (j + 1) + (n + 1) * choose (n + 1) (j + 1) := by grind
    have h4 : choose (n + 1) (j + 1) = choose n j + choose n (j + 1) := rfl
    rw [h1, ih1, h2, h3, h4, Nat.mul_add]; grind

def sum_range (f : Nat → ZTheta) : Nat → ZTheta
  | 0 => 0
  | n + 1 => sum_range f n + f n

theorem sum_range_add (f g : Nat → ZTheta) :
    ∀ n : Nat, sum_range (fun j => f j + g j) n = sum_range f n + sum_range g n
  | 0 => by simp [sum_range, add_zero]
  | n + 1 => by
    simp only [sum_range, sum_range_add f g n]
    zt_ring

theorem mul_sum_range (x : ZTheta) (f : Nat → ZTheta) :
    ∀ n : Nat, x * sum_range f n = sum_range (fun j => x * f j) n
  | 0 => by simp only [sum_range]; zt_ring
  | n + 1 => by simp only [sum_range, mul_add, mul_sum_range x f n]

theorem sum_range_c (f : Nat → ZTheta) :
    ∀ n : Nat, (sum_range f n).c = Nat.rec (0 : Int) (fun j acc => acc + (f j).c) n
  | 0 => rfl
  | n + 1 => by
    simp only [sum_range]
    show (sum_range f n).c + (f n).c = _
    rw [sum_range_c f n]

/-- Exact binomial expansion of `(1 - 3θ)^k` in `Z[θ]`. -/
def binomTerm (k j : Nat) : ZTheta :=
  scale ((choose k j : Int) * (-3 : Int) ^ j) (theta ^ j)

theorem theta_three_mul_pow (k : Nat) :
    theta ^ (3 * k) = sum_range (binomTerm k) (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : theta ^ (3 * (k + 1)) = (⟨1, -3, 0⟩ : ZTheta) * theta ^ (3 * k) := by
      rw [Nat.mul_succ, pow_add, mul_comm, theta_cube]
    rw [hstep, ih]
    have hsplit : (⟨1, -3, 0⟩ : ZTheta) = 1 + scale (-3) theta := by ext <;> decide
    rw [hsplit, add_mul, one_mul, mul_sum_range]
    -- Re-index: sum_{j=0}^k binomTerm k j + sum_{j=0}^k (-3θ) * binomTerm k j = sum_{j=0}^{k+1} binomTerm (k+1) j
    have hshift : ∀ m : Nat,
        sum_range (binomTerm k) (m + 1) + sum_range (fun j => scale (-3) theta * binomTerm k j) m =
        sum_range (binomTerm (k + 1)) (m + 1) := by
      intro m; induction m with
      | zero =>
        simp only [sum_range, zero_add, add_zero, binomTerm, choose]
      | succ m ihm =>
        have hstep_m :
            sum_range (binomTerm k) (m + 2) +
            sum_range (fun j => scale (-3) theta * binomTerm k j) (m + 1) =
            (sum_range (binomTerm k) (m + 1) +
             sum_range (fun j => scale (-3) theta * binomTerm k j) m) +
            (binomTerm k (m + 1) + scale (-3) theta * binomTerm k m) := by
          simp only [sum_range]
          zt_ring
        rw [hstep_m, ihm]
        simp only [sum_range]
        congr 1
        unfold binomTerm
        rw [scale_mul_left, scale_mul_right, scale_scale, mul_comm theta (theta ^ m), ← pow_succ]
        have hpow_m : (-3 : Int) * ((choose k m : Int) * (-3 : Int) ^ m) =
                      (choose k m : Int) * (-3 : Int) ^ (m + 1) := by
          rw [Int.pow_succ]; grind
        rw [hpow_m, add_scale]
        congr 1
        have hch : (choose (k + 1) (m + 1) : Int) = (choose k m : Int) + (choose k (m + 1) : Int) := by
          simp [choose, Int.natCast_add]
        rw [hch]; grind
    have hfinal := hshift k
    have hlast : scale (-3) theta * binomTerm k k = binomTerm (k + 1) (k + 1) := by
      unfold binomTerm
      rw [scale_mul_left, scale_mul_right, scale_scale, mul_comm theta (theta ^ k), ← pow_succ]
      congr 1
      rw [choose_self k, choose_self (k + 1), Int.pow_succ]; grind
    have hsplit2 : sum_range (fun j => scale (-3) theta * binomTerm k j) (k + 1) =
                   sum_range (fun j => scale (-3) theta * binomTerm k j) k +
                   scale (-3) theta * binomTerm k k := rfl
    rw [hsplit2, ← add_assoc, hfinal, hlast]
    rfl

/-- 3-adic valuation helper for `Nat` (`n > 0`): returns `(e, m)` with `n = 3^e * m` and `3 ∤ m`. -/
theorem exists_three_val : ∀ n : Nat, 0 < n → ∃ e m : Nat, n = 3 ^ e * m ∧ m % 3 ≠ 0 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos
    by_cases h3 : n % 3 = 0
    · have hlt : n / 3 < n := by omega
      have hpos' : 0 < n / 3 := by omega
      rcases ih (n / 3) hlt hpos' with ⟨e, m, heq, hm⟩
      refine ⟨e + 1, m, ?_, hm⟩
      have : n = 3 * (n / 3) := by omega
      rw [this, heq, Nat.pow_succ, Nat.mul_comm (3 ^ e) 3, Nat.mul_assoc]
    · exact ⟨0, n, by simp, h3⟩

/-- `3 ^ v ≤ n` implies `v + 2 ≤ n` for `n ≥ 4`, and `v + 1 ≤ n` for `n ≥ 2`. -/
theorem three_pow_le_imp_add1_le (v : Nat) : ∀ n : Nat, 2 ≤ n → 3 ^ v ≤ n → v + 1 ≤ n := by
  induction v with
  | zero => intro n hn _; omega
  | succ v ih =>
    intro n hn hle
    have h3v : 3 ^ v ≥ 1 := Nat.one_le_pow v 3 (by decide)
    have hv_le : 3 ^ v ≤ n / 3 := by rw [Nat.pow_succ] at hle; omega
    by_cases h2 : 2 ≤ n / 3
    · have := ih (n / 3) h2 hv_le; omega
    · have : 3 ^ v = 1 := by omega
      have : v = 0 := by
        cases v with
        | zero => rfl
        | succ v' => rw [Nat.pow_succ] at this; have := Nat.one_le_pow v' 3 (by decide); omega
      rw [this] at hle; omega

theorem three_pow_le_imp_add2_le (v : Nat) : ∀ n : Nat, 3 ≤ n → 3 ^ v ≤ n → v + 2 ≤ n := by
  induction v with
  | zero => intro n hn _; omega
  | succ v ih =>
    intro n hn hle
    have hv_le : 3 ^ v ≤ n / 3 := by rw [Nat.pow_succ] at hle; omega
    by_cases h3 : 3 ≤ n / 3
    · have := ih (n / 3) h3 hv_le; omega
    · have h1 : 3 ^ v ≤ 2 := by omega
      have hv0 : v = 0 := by
        cases v with
        | zero => rfl
        | succ v' => rw [Nat.pow_succ] at h1; have := Nat.one_le_pow v' 3 (by decide); omega
      subst hv0; rw [Nat.pow_one] at hle; omega

/-- Key 3-adic divisibility 1: for all `k ≥ 1`, `j ≥ 2`, if `3^e ∣ k` then `3^(e+2) ∣ choose k j * 3^j`. -/
theorem three_val_choose_ge2 {k e j : Nat} (hk : 3 ^ e ∣ k) (hj : 2 ≤ j) :
    3 ^ (e + 2) ∣ choose k j * 3 ^ j := by
  cases k with
  | zero => simp [choose_gt 0 j (by omega)]
  | succ k' =>
    cases j with
    | zero => omega
    | succ j' =>
      have hmul := mul_choose_succ k' j'
      rcases exists_three_val (j' + 1) (by omega) with ⟨v, m, hjm, hm3⟩
      have h3v_le : 3 ^ v ≤ j' + 1 := by
        have hm1 : 1 ≤ m := by omega
        have := Nat.mul_le_mul_left (3 ^ v) hm1
        rw [Nat.mul_one, ← hjm] at this; exact this
      have hv_bound : v + 1 ≤ j' + 1 := three_pow_le_imp_add1_le v (j' + 1) hj h3v_le
      -- Multiply hmul by 3^(j'+1): (3^v * m) * (choose (k'+1) (j'+1) * 3^(j'+1)) = (k'+1) * choose k' j' * 3^(j'+1)
      have hdiv_rhs : 3 ^ (e + (j' + 1)) ∣ (k' + 1) * choose k' j' * 3 ^ (j' + 1) := by
        rcases hk with ⟨q, hq⟩
        refine ⟨q * choose k' j', ?_⟩
        rw [hq, Nat.pow_add]; grind
      have hdiv_lhs : 3 ^ (e + (j' + 1)) ∣ (3 ^ v * m) * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) := by
        rw [← hjm, ← Nat.mul_assoc, hmul]; exact hdiv_rhs
      have hcancel_v : 3 ^ (e + (j' + 1) - v) ∣ m * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) := by
        rcases hdiv_lhs with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hpow : 3 ^ (e + (j' + 1)) = 3 ^ v * 3 ^ (e + (j' + 1) - v) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, Nat.mul_assoc, Nat.mul_assoc] at hq
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by have := Nat.one_le_pow v 3 (by decide); omega)) hq
      -- Since gcd(3^d, m) = 1, 3^(e + (j'+1) - v) ∣ choose * 3^(j'+1)
      have hcop : ∀ d : Nat, Nat.gcd (3 ^ d) m = 1 := by
        have h3_dvd_g : ∀ n g : Nat, g ∣ 3 ^ n → 1 < g → 3 ∣ g := by
          intro n; induction n with
          | zero => intro g hd hgt; have := Nat.le_of_dvd (by decide) hd; omega
          | succ n ihn =>
            intro g hd hgt
            by_cases h3g : 3 ∣ g
            · exact h3g
            · exfalso
              have hcop_g : Nat.gcd 3 g = 1 := by
                have hle : Nat.gcd 3 g ≤ 3 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 3 g)
                have hpos : 0 < Nat.gcd 3 g := Nat.gcd_pos_of_pos_left g (by decide)
                have : Nat.gcd 3 g = 1 ∨ Nat.gcd 3 g = 2 ∨ Nat.gcd 3 g = 3 := by omega
                rcases this with h1 | h2 | h3
                · exact h1
                · have := Nat.gcd_dvd_left 3 g; rw [h2] at this; exact absurd this (by decide)
                · have := Nat.gcd_dvd_right 3 g; rw [h3] at this; exact absurd this h3g
              have hd' : g ∣ 3 ^ n := by
                rw [Nat.pow_succ] at hd
                have h1 : g ∣ g * 3 ^ n := Nat.dvd_mul_right g _
                have h2 : g ∣ Nat.gcd (g * 3 ^ n) (3 * 3 ^ n) := Nat.dvd_gcd h1 (by rwa [Nat.mul_comm])
                rw [Nat.gcd_mul_right, Nat.gcd_comm g 3, hcop_g, Nat.one_mul] at h2; exact h2
              exact h3g (ihn g hd' hgt)
        intro d
        by_cases hg : Nat.gcd (3 ^ d) m = 1
        · exact hg
        · exfalso
          have hg_pos : 0 < Nat.gcd (3 ^ d) m :=
            Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero (by have := Nat.one_le_pow d 3 (by decide); omega))
          have h3m := Nat.dvd_trans (h3_dvd_g d (Nat.gcd (3 ^ d) m) (Nat.gcd_dvd_left _ _) (by omega)) (Nat.gcd_dvd_right _ _)
          rcases h3m with ⟨c, hc⟩; omega
      have hdiv_fin : 3 ^ (e + (j' + 1) - v) ∣ choose (k' + 1) (j' + 1) * 3 ^ (j' + 1) := by
        have h1 : 3 ^ (e + (j' + 1) - v) ∣ 3 ^ (e + (j' + 1) - v) * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) :=
          Nat.dvd_mul_right _ _
        have h2 := Nat.dvd_gcd h1 hcancel_v
        rw [Nat.gcd_mul_right, hcop _, Nat.one_mul] at h2; exact h2
      have hge : e + 2 ≤ e + (j' + 1) - v := by
        -- For j' + 1 = 2: v = 0, e + 2 ≤ e + 2. For j' + 1 ≥ 3: v + 2 ≤ j' + 1!
        by_cases h2 : j' + 1 = 2
        · have hv0 : v = 0 := by
            rw [h2] at h3v_le
            cases v with | zero => rfl | succ v' => rw [Nat.pow_succ] at h3v_le; have := Nat.one_le_pow v' 3 (by decide); omega
          omega
        · have := three_pow_le_imp_add2_le v (j' + 1) (by omega) h3v_le; omega
      exact Nat.dvd_trans (Nat.pow_dvd_pow 3 hge) hdiv_fin

/-- Key 3-adic divisibility 2: for all `k ≥ 2`, `j ≥ 4`, if `3^e ∣ k * (k - 1)` then
    `3^(e+3) ∣ choose k j * 3^j`. -/
theorem three_val_choose_ge4 {k e j : Nat} (hk : 3 ^ e ∣ k * (k - 1)) (hj : 4 ≤ j) :
    3 ^ (e + 3) ∣ choose k j * 3 ^ j := by
  cases k with
  | zero => simp [choose_gt 0 j (by omega)]
  | succ k' =>
    cases k' with
    | zero => simp [choose_gt 1 j (by omega)]
    | succ k'' =>
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero => omega
        | succ j'' =>
          have hmul1 := mul_choose_succ (k'' + 1) (j'' + 1)
          have hmul2 := mul_choose_succ k'' j''
          have hmul : ((j'' + 2) * (j'' + 1)) * choose (k'' + 2) (j'' + 2) =
                      ((k'' + 2) * (k'' + 1)) * choose k'' j'' := by
            calc ((j'' + 2) * (j'' + 1)) * choose (k'' + 2) (j'' + 2)
                = (j'' + 1) * ((j'' + 2) * choose (k'' + 2) (j'' + 2)) := by grind
              _ = (j'' + 1) * ((k'' + 2) * choose (k'' + 1) (j'' + 1)) := by rw [hmul1]
              _ = (k'' + 2) * ((j'' + 1) * choose (k'' + 1) (j'' + 1)) := by grind
              _ = (k'' + 2) * ((k'' + 1) * choose k'' j'') := by rw [hmul2]
              _ = ((k'' + 2) * (k'' + 1)) * choose k'' j'' := by grind
          rcases exists_three_val ((j'' + 2) * (j'' + 1)) (Nat.mul_pos (by omega) (by omega)) with ⟨v, m, hjm, hm3⟩
          -- Helper: if 3 ∤ x then gcd(3^d, x) = 1
          have hcop_three_pow : ∀ (d x : Nat), ¬ 3 ∣ x → Nat.gcd (3 ^ d) x = 1 := by
            have h3_dvd_g : ∀ n g : Nat, g ∣ 3 ^ n → 1 < g → 3 ∣ g := by
              intro n; induction n with
              | zero => intro g hd hgt; have := Nat.le_of_dvd (by decide) hd; omega
              | succ n ihn =>
                intro g hd hgt
                by_cases h3g' : 3 ∣ g
                · exact h3g'
                · exfalso
                  have hcg : Nat.gcd 3 g = 1 := by
                    have hle : Nat.gcd 3 g ≤ 3 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 3 g)
                    have hpos : 0 < Nat.gcd 3 g := Nat.gcd_pos_of_pos_left g (by decide)
                    have : Nat.gcd 3 g = 1 ∨ Nat.gcd 3 g = 2 ∨ Nat.gcd 3 g = 3 := by omega
                    rcases this with h1 | h2 | h3
                    · exact h1
                    · have := Nat.gcd_dvd_left 3 g; rw [h2] at this; exact absurd this (by decide)
                    · have := Nat.gcd_dvd_right 3 g; rw [h3] at this; exact absurd this h3g'
                  have hd' : g ∣ 3 ^ n := by
                    rw [Nat.pow_succ] at hd
                    have h1 := Nat.dvd_mul_right g (3 ^ n)
                    have h2 := Nat.dvd_gcd h1 (by rwa [Nat.mul_comm] : g ∣ 3 * 3 ^ n)
                    rw [Nat.gcd_mul_right, Nat.gcd_comm g 3, hcg, Nat.one_mul] at h2; exact h2
                  exact h3g' (ihn g hd' hgt)
            intro d x hnx
            by_cases hg : Nat.gcd (3 ^ d) x = 1
            · exact hg
            · exfalso
              have hg_pos : 0 < Nat.gcd (3 ^ d) x :=
                Nat.gcd_pos_of_pos_left x (Nat.pos_of_ne_zero (by have := Nat.one_le_pow d 3 (by decide); omega))
              exact hnx (Nat.dvd_trans (h3_dvd_g d _ (Nat.gcd_dvd_left _ _) (by omega)) (Nat.gcd_dvd_right _ _))
          -- Since gcd(j''+2, j''+1) = 1, 3^v divides either (j''+2) or (j''+1), so 3^v ≤ j'' + 2!
          have h3v_le : 3 ^ v ≤ j'' + 2 := by
            have h3v_dvd : 3 ^ v ∣ (j'' + 2) * (j'' + 1) := ⟨m, hjm⟩
            have hcop_adj : Nat.gcd (j'' + 2) (j'' + 1) = 1 := by
              have h1 := Nat.gcd_dvd_left (j'' + 2) (j'' + 1)
              have h2 := Nat.gcd_dvd_right (j'' + 2) (j'' + 1)
              have h3 : Nat.gcd (j'' + 2) (j'' + 1) ∣ ((j'' + 2) - (j'' + 1)) := Nat.dvd_sub h1 h2
              have h4 : (j'' + 2) - (j'' + 1) = 1 := by omega
              rw [h4] at h3; exact Nat.eq_one_of_dvd_one h3
            have hor : 3 ^ v ∣ (j'' + 2) ∨ 3 ^ v ∣ (j'' + 1) := by
              by_cases h3a : 3 ∣ (j'' + 2)
              · left
                have hnd : ¬ 3 ∣ (j'' + 1) := by
                  intro h3b
                  have : 3 ∣ Nat.gcd (j'' + 2) (j'' + 1) := Nat.dvd_gcd h3a h3b
                  rw [hcop_adj] at this; exact absurd this (by decide)
                have hcop_b : Nat.gcd (3 ^ v) (j'' + 1) = 1 := hcop_three_pow v (j'' + 1) hnd
                have h1 := Nat.dvd_mul_right (3 ^ v) (j'' + 2)
                have h2 := Nat.dvd_gcd h1 (by rwa [Nat.mul_comm] : 3 ^ v ∣ (j'' + 1) * (j'' + 2))
                rw [Nat.gcd_mul_right, hcop_b, Nat.one_mul] at h2; exact h2
              · right
                have hcop_a : Nat.gcd (3 ^ v) (j'' + 2) = 1 := hcop_three_pow v (j'' + 2) h3a
                have h1 := Nat.dvd_mul_right (3 ^ v) (j'' + 1)
                have h2 := Nat.dvd_gcd h1 h3v_dvd
                rw [Nat.gcd_mul_right, hcop_a, Nat.one_mul] at h2; exact h2
            rcases hor with ha | hb
            · exact Nat.le_of_dvd (by omega) ha
            · exact Nat.le_trans (Nat.le_of_dvd (by omega) hb) (by omega)
          have hv_bound : v + 3 ≤ j'' + 2 := by
            have := three_pow_le_imp_add2_le v (j'' + 2) (by omega) h3v_le
            by_cases h4 : j'' + 2 = 4
            · have : v ≤ 1 := by
                rw [h4] at h3v_le
                cases v with
                | zero => omega
                | succ v' =>
                  cases v' with
                  | zero => omega
                  | succ v'' =>
                    rw [Nat.pow_succ, Nat.pow_succ] at h3v_le
                    have := Nat.one_le_pow v'' 3 (by decide)
                    omega
              omega
            · have h5 : 5 ≤ j'' + 2 := by omega
              cases v with
              | zero => omega
              | succ v' =>
                rw [Nat.pow_succ] at h3v_le
                have hv_le2 : 3 ^ v' ≤ (j'' + 2) / 3 := by omega
                by_cases h3d : 3 ≤ (j'' + 2) / 3
                · have := three_pow_le_imp_add2_le v' ((j'' + 2) / 3) h3d hv_le2
                  omega
                · have h1 : 3 ^ v' ≤ 2 := by omega
                  have : v' = 0 := by
                    cases v' with
                    | zero => rfl
                    | succ v'' => rw [Nat.pow_succ] at h1; have := Nat.one_le_pow v'' 3 (by decide); omega
                  omega
          -- Now cancel 3^v * m identically to three_val_choose_ge2:
          have hk_eq : (k'' + 2) - 1 = k'' + 1 := by omega
          rw [hk_eq] at hk
          have hdiv_rhs : 3 ^ (e + (j'' + 2)) ∣ ((k'' + 2) * (k'' + 1)) * choose k'' j'' * 3 ^ (j'' + 2) := by
            rcases hk with ⟨q, hq⟩
            refine ⟨q * choose k'' j'', ?_⟩
            rw [hq, Nat.pow_add]; grind
          have hdiv_lhs : 3 ^ (e + (j'' + 2)) ∣ (3 ^ v * m) * (choose (k'' + 2) (j'' + 2) * 3 ^ (j'' + 2)) := by
            rw [← hjm, ← Nat.mul_assoc, hmul]; exact hdiv_rhs
          have hcancel_v : 3 ^ (e + (j'' + 2) - v) ∣ m * (choose (k'' + 2) (j'' + 2) * 3 ^ (j'' + 2)) := by
            rcases hdiv_lhs with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            have hpow : 3 ^ (e + (j'' + 2)) = 3 ^ v * 3 ^ (e + (j'' + 2) - v) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [hpow, Nat.mul_assoc, Nat.mul_assoc] at hq
            exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by have := Nat.one_le_pow v 3 (by decide); omega)) hq
          have hcop : Nat.gcd (3 ^ (e + (j'' + 2) - v)) m = 1 :=
            hcop_three_pow (e + (j'' + 2) - v) m (by intro ⟨c, hc⟩; omega)
          have hdiv_fin : 3 ^ (e + (j'' + 2) - v) ∣ choose (k'' + 2) (j'' + 2) * 3 ^ (j'' + 2) := by
            have h1 := Nat.dvd_mul_right (3 ^ (e + (j'' + 2) - v)) (choose (k'' + 2) (j'' + 2) * 3 ^ (j'' + 2))
            have h2 := Nat.dvd_gcd h1 hcancel_v
            rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h2; exact h2
          exact Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : e + 3 ≤ e + (j'' + 2) - v)) hdiv_fin

/-- Helper: if `d ∣ (f j).c` for all `j ∈ [s, n)`, then `d ∣ (sum_range f n).c - (sum_range f s).c`. -/
theorem dvd_sum_range_c_tail {d : Int} {f : Nat → ZTheta} {s : Nat}
    (h : ∀ j : Nat, s ≤ j → d ∣ (f j).c) :
    ∀ n : Nat, s ≤ n → d ∣ ((sum_range f n).c - (sum_range f s).c) := by
  intro n; induction n with
  | zero =>
    intro hle; have hs0 : s = 0 := by omega
    subst hs0; exact ⟨0, by omega⟩
  | succ n ih =>
    intro hle
    by_cases hsn : s ≤ n
    · rcases ih hsn with ⟨q1, hq1⟩
      rcases h n hsn with ⟨q2, hq2⟩
      refine ⟨q1 + q2, ?_⟩
      show (sum_range f n).c + (f n).c - (sum_range f s).c = d * (q1 + q2)
      grind
    · have hseq : s = n + 1 := by omega
      subst hseq; exact ⟨0, by omega⟩

theorem dvd_scale_c {d k : Int} {x : ZTheta} (h : d ∣ k) : d ∣ (scale k x).c := by
  rcases h with ⟨q, hq⟩
  refine ⟨q * x.c, ?_⟩
  show k * x.c = d * (q * x.c); rw [hq]; grind

theorem three_pow_nat_dvd_int {d a b : Nat} (h : 3 ^ d ∣ a * 3 ^ b) :
    ((3 ^ d : Nat) : Int) ∣ ((a : Int) * (-3 : Int) ^ b) := by
  have habs : ((a * 3 ^ b : Nat) : Int) ∣ ((a : Int) * (-3 : Int) ^ b) := by
    refine ⟨(-1 : Int) ^ b, ?_⟩
    have hneg : (-3 : Int) ^ b = (3 ^ b : Nat) * (-1 : Int) ^ b := by
      clear h
      induction b with
      | zero => simp
      | succ n ih => rw [Int.pow_succ, Nat.pow_succ, Int.natCast_mul, Int.pow_succ, ih]; grind
    rw [hneg, Int.natCast_mul]; grind
  exact Int.dvd_trans (Int.ofNat_dvd.mpr h) habs

/-- **Skolem's 3-Adic Theorem for `θ^n`**:
    for all `n : Nat`, `(θ^n).c = 0 ↔ n = 0 ∨ n = 1 ∨ n = 3`. -/
theorem theta_pow_c_eq_zero_iff (n : Nat) :
    (theta ^ n).c = 0 ↔ n = 0 ∨ n = 1 ∨ n = 3 := by
  constructor
  · intro hc0
    let k := n / 3
    let r := n % 3
    have hn : n = 3 * k + r := by omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with hr0 | hr1 | hr2
    · -- Case r = 0: n = 3k
      rw [hn, hr0, Nat.add_zero, theta_three_mul_pow k] at hc0
      by_cases hk2 : 2 ≤ k
      · exfalso
        rcases exists_three_val (k * (k - 1)) (by
          have : 1 ≤ k - 1 := by omega
          exact Nat.mul_pos (by omega) this) with ⟨e, m, hkm, hm3⟩
        have htail : ((3 ^ (e + 3) : Nat) : Int) ∣
            ((sum_range (binomTerm k) (k + 1)).c - (sum_range (binomTerm k) 3).c) := by
          apply dvd_sum_range_c_tail _ (k + 1) (by omega)
          intro j hj
          by_cases hj3 : j = 3
          · subst hj3
            have hc3 : (binomTerm k 3).c = 0 := by
              unfold binomTerm; rw [theta_cube]; show _ * 0 = 0; grind
            rw [hc3]; exact ⟨0, by grind⟩
          · have hj4 : 4 ≤ j := by omega
            apply dvd_scale_c
            exact three_pow_nat_dvd_int (three_val_choose_ge4 ⟨m, hkm⟩ hj4)
        -- (sum_range (binomTerm k) 3).c = 9 * choose k 2
        have hhead : (sum_range (binomTerm k) 3).c = 9 * (choose k 2 : Int) := by
          have hadd_c : ∀ x y : ZTheta, (x + y).c = x.c + y.c := fun _ _ => rfl
          have hscale_c : ∀ s : Int, ∀ x : ZTheta, (scale s x).c = s * x.c := fun _ _ => rfl
          simp only [sum_range, binomTerm, hadd_c, hscale_c]
          have h0 : (theta ^ 0).c = 0 := rfl
          have h1 : (theta ^ 1).c = 0 := rfl
          have h2 : (theta ^ 2).c = 1 := rfl
          have hz : (0 : ZTheta).c = 0 := rfl
          have hneg9 : (-3 : Int) ^ 2 = 9 := by decide
          rw [hz, h0, h1, h2, hneg9]; grind
        rw [hc0, hhead] at htail
        have hdiv : ((3 ^ (e + 3) : Nat) : Int) ∣ (9 * (choose k 2 : Int)) := by
          rcases htail with ⟨q, hq⟩; exact ⟨-q, by grind⟩
        have hdiv_nat : 3 ^ (e + 3) ∣ 9 * choose k 2 := Int.ofNat_dvd.mp hdiv
        have hdiv2 : 3 ^ (e + 3) ∣ 9 * (2 * choose k 2) := by
          rcases hdiv_nat with ⟨q, hq⟩; exact ⟨2 * q, by grind⟩
        rw [choose_two k, hkm] at hdiv2
        have h9 : 9 * (3 ^ e * m) = 3 ^ (e + 2) * m := by
          rw [Nat.pow_succ, Nat.pow_succ]; grind
        rw [h9] at hdiv2
        rcases hdiv2 with ⟨q, hq⟩
        have hpow_split : 3 ^ (e + 3) = 3 ^ (e + 2) * 3 := Nat.pow_succ 3 (e + 2)
        rw [hpow_split, Nat.mul_assoc] at hq
        have h3m : m = 3 * q :=
          Nat.eq_of_mul_eq_mul_left
            (Nat.pos_of_ne_zero (by have := Nat.one_le_pow (e + 2) 3 (by decide); omega)) hq
        omega
      · have : k = 0 ∨ k = 1 := by omega
        rcases this with hk | hk
        · left; omega
        · right; right; omega
    · -- Case r = 1: n = 3k + 1
      rw [hn, hr1, pow_add, pow_one, mul_comm, theta_three_mul_pow k, mul_sum_range] at hc0
      by_cases hk1 : 1 ≤ k
      · exfalso
        rcases exists_three_val k hk1 with ⟨e, m, hkm, hm3⟩
        have htail : ((3 ^ (e + 2) : Nat) : Int) ∣
            ((sum_range (fun j => theta * binomTerm k j) (k + 1)).c -
             (sum_range (fun j => theta * binomTerm k j) 2).c) := by
          apply dvd_sum_range_c_tail _ (k + 1) (by omega)
          intro j hj
          have hscale : theta * binomTerm k j =
              scale ((choose k j : Int) * (-3 : Int) ^ j) (theta * theta ^ j) := by
            unfold binomTerm; exact scale_mul_right _ _ _
          rw [hscale]
          apply dvd_scale_c
          exact three_pow_nat_dvd_int (three_val_choose_ge2 ⟨m, hkm⟩ hj)
        have hhead : (sum_range (fun j => theta * binomTerm k j) 2).c = -3 * (k : Int) := by
          simp only [sum_range, binomTerm]
          have h0 : (theta * scale ((choose k 0 : Int) * (-3 : Int) ^ 0) (theta ^ 0)).c = 0 := by
            rw [scale_mul_right]; show _ * 0 = 0; grind
          have h1 : (theta * scale ((choose k 1 : Int) * (-3 : Int) ^ 1) (theta ^ 1)).c = -3 * (k : Int) := by
            rw [scale_mul_right, choose_one k]
            have ht2 : (theta * theta ^ 1).c = 1 := by decide
            show ((k : Int) * (-3 : Int) ^ 1) * (theta * theta ^ 1).c = -3 * (k : Int)
            rw [ht2, Int.pow_one]; grind
          show (0 + (theta * scale _ (theta ^ 0))).c + (theta * scale _ (theta ^ 1)).c = _
          rw [zero_add, h0, h1]; omega
        rw [hc0, hhead] at htail
        have hdiv : ((3 ^ (e + 2) : Nat) : Int) ∣ (3 * (k : Int)) := by
          rcases htail with ⟨q, hq⟩; exact ⟨q, by omega⟩
        have hdiv_nat : 3 ^ (e + 2) ∣ 3 * k := Int.ofNat_dvd.mp hdiv
        rw [hkm] at hdiv_nat
        have h3 : 3 * (3 ^ e * m) = 3 ^ (e + 1) * m := by rw [Nat.pow_succ]; grind
        rw [h3] at hdiv_nat
        rcases hdiv_nat with ⟨q, hq⟩
        have hpow_split : 3 ^ (e + 2) = 3 ^ (e + 1) * 3 := Nat.pow_succ 3 (e + 1)
        rw [hpow_split, Nat.mul_assoc] at hq
        have h3m : m = 3 * q :=
          Nat.eq_of_mul_eq_mul_left
            (Nat.pos_of_ne_zero (by have := Nat.one_le_pow (e + 1) 3 (by decide); omega)) hq
        omega
      · right; left; omega
    · -- Case r = 2: n = 3k + 2 → c ≡ 1 (mod 3), impossible!
      exfalso
      rw [hn, hr2, pow_add, mul_comm, theta_three_mul_pow k, mul_sum_range] at hc0
      have htail : (3 : Int) ∣
          ((sum_range (fun j => theta ^ 2 * binomTerm k j) (k + 1)).c -
           (sum_range (fun j => theta ^ 2 * binomTerm k j) 1).c) := by
        apply dvd_sum_range_c_tail _ (k + 1) (by omega)
        intro j hj
        have hscale : theta ^ 2 * binomTerm k j =
            scale ((choose k j : Int) * (-3 : Int) ^ j) (theta ^ 2 * theta ^ j) := by
          unfold binomTerm; exact scale_mul_right _ _ _
        rw [hscale]
        apply dvd_scale_c
        cases j with
        | zero => omega
        | succ j' =>
          refine ⟨-(choose k (j' + 1) : Int) * (-3 : Int) ^ j', ?_⟩
          rw [Int.pow_succ]; grind
      have hhead : (sum_range (fun j => theta ^ 2 * binomTerm k j) 1).c = 1 := by
        simp only [sum_range, binomTerm, zero_add]
        rw [scale_mul_right]
        show ((choose k 0 : Int) * (-3 : Int) ^ 0) * (theta ^ 2 * theta ^ 0).c = 1
        have h1 : (theta ^ 2 * theta ^ 0).c = 1 := by decide
        rw [h1]; simp [choose]
      rw [hc0, hhead] at htail
      rcases htail with ⟨q, hq⟩; omega
  · rintro (rfl | rfl | rfl) <;> decide

/-! ### 5. Complete Solution of the Cubic Thue Equation & Exclusion of Even `W_5(y) = v^3` -/

/-- **Complete Solution of the Entry 035 Cubic Thue Equation**:
    `A^3 + 3 A^2 B + 6 A B^2 + 3 B^3 = -1 ↔ (A, B) ∈ {(-1, 0), (-1, 1), (2, -3)}`. -/
theorem thue_W5_all_solutions (A B : Int) :
    A ^ 3 + 3 * A ^ 2 * B + 6 * A * B ^ 2 + 3 * B ^ 3 = -1 ↔
    (A = -1 ∧ B = 0) ∨ (A = -1 ∧ B = 1) ∨ (A = 2 ∧ B = -3) := by
  constructor
  · intro heq
    let v : ZTheta := ⟨-(A + B), B, 0⟩
    have hn : norm v = 1 := by
      dsimp only [v]; unfold norm
      simp only [Int.pow_succ, Int.pow_zero] at heq
      grind
    rcases ztheta_unit_is_pow v hn with ⟨n, hvn⟩ | ⟨n, hvn⟩
    · have hc0 : (theta ^ n).c = 0 := by rw [← hvn]
      rcases (theta_pow_c_eq_zero_iff n).mp hc0 with rfl | rfl | rfl
      · have ha : -(A + B) = 1 := congrArg ZTheta.a hvn
        have hb : B = 0 := congrArg ZTheta.b hvn
        left; omega
      · have ha : -(A + B) = 0 := congrArg ZTheta.a hvn
        have hb : B = 1 := congrArg ZTheta.b hvn
        right; left; omega
      · have ha : -(A + B) = 1 := by rw [theta_cube] at hvn; exact congrArg ZTheta.a hvn
        have hb : B = -3 := by rw [theta_cube] at hvn; exact congrArg ZTheta.b hvn
        right; right; omega
    · exfalso
      have hc0 : (thetaInv ^ (n + 1)).c = 0 := by rw [← hvn]
      exact thetaInv_pow_c_ne_zero n hc0
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- **Complete Characterization of `W_5(y) = v^3` Solutions from Entry 035's Thue System**:
    the ONLY integer `y` satisfying the Entry 035 Thue system is `y = 1 ∨ y = -1`. -/
theorem W5_thue_implies_y_pm_one {y A B : Int}
    (hthue : A ^ 3 + 3 * A ^ 2 * B + 6 * A * B ^ 2 + 3 * B ^ 3 = -1)
    (hy : 4 * y ^ 2 - 2 = 3 * A ^ 2 * B + 3 * A * B ^ 2 + 2 * B ^ 3) :
    y = 1 ∨ y = -1 := by
  rcases (thue_W5_all_solutions A B).mp hthue with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- (A, B) = (-1, 0) → 4 y^2 - 2 = 0, impossible!
    have h4 : 4 * y ^ 2 = 2 := by omega
    have : (4 * y ^ 2) % 4 = 0 := by
      have : 4 * y ^ 2 = 4 * (y ^ 2) := rfl
      exact Int.mul_emod_right 4 _
    omega
  · -- (A, B) = (-1, 1) → 4 y^2 - 2 = 2 → y^2 = 1 → y = ±1
    have hsq : y ^ 2 = 1 := by omega
    have h1 : (y.natAbs * y.natAbs : Nat) = 1 := by
      have : ((y.natAbs * y.natAbs : Nat) : Int) = y ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
    have := Nat.eq_one_of_mul_eq_one_right h1
    omega
  · -- (A, B) = (2, -3) → 4 y^2 - 2 = -36 → 4 y^2 = -34 < 0, impossible!
    have := int_pow2_nonneg y
    omega

/-- **Unconditional Exclusion for Even `y`**:
    no even integer `y` can satisfy Entry 035's Thue system (hence for EVERY even `y` with
    `5 ∤ y`, `W_5(y) = 16 y^4 - 20 y^2 + 5` is NEVER a cube!). -/
theorem W5_thue_no_even_y {y A B : Int} (hy_even : 2 ∣ y)
    (hthue : A ^ 3 + 3 * A ^ 2 * B + 6 * A * B ^ 2 + 3 * B ^ 3 = -1)
    (hy : 4 * y ^ 2 - 2 = 3 * A ^ 2 * B + 3 * A * B ^ 2 + 2 * B ^ 3) : False := by
  rcases W5_thue_implies_y_pm_one hthue hy with rfl | rfl <;>
    (rcases hy_even with ⟨k, hk⟩; omega)

end ZTheta


end W5CubicThueComplete


/-! ============================================================================
    Source part: Q5CubicThueComplete.lean
    ============================================================================ -/


/-
  Q5CubicThueComplete.lean
  ------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no Real, no sorry, no native_decide).

  Complete, unconditional solution of the `5 ∣ y` branch of the degree-5 Chebyshev quotient
  cube equation (Entry 039):
    `Q_5(z) = 2000 * z ^ 4 - 100 * z ^ 2 + 1 = v ^ 3`
  proving that `z = 0` is the ONLY integer solution.

  Proof architecture (100% self-contained):
  1. Part 1 (`ZPhi`, `φ^2 = φ + 1`): Norm-Euclidean UFD, coprime cubic splitting, and complete
     unit descent modulo cubes (`u = ε_0 * c^3`, `ε_0 ∈ {1, φ, φ⁻¹}`). For
     `α = (1 - 20 z^2) + (40 z^2 - 1) φ`, we have `α + conj α = 1` (hence `Coprime α (conj α)`
     immediately) and `α * conj α = (-v)^3`. Both `ε_0 = 1` and `ε_0 = φ` are eliminated
     unconditionally by parity, leaving `ε_0 = φ⁻¹` and the cubic Thue system
       `-A^3 + 6 A^2 B + 3 A B^2 + 3 B^3 = 1`
       `40 z^2 - 1 = A^3 + 3 A B^2 + B^3`.
  2. Part 2 (`ZTheta`, `θ^3 = 1 - 3θ`): Pure-integer fundamental-unit descent via exact
     integer Cholesky sum-of-squares certificates (zero `Real` analysis), elementary positivity
     induction ruling out all negative powers `(θ⁻¹)^(n + 1)` via `2 b < c`, and Skolem's
     3-adic method on `θ^(3k + r) = θ^r (1 - 3θ)^k` proving `2 b - c = 0 ↔ n = 0`.
     Embedding `(A, B) ↦ ⟨-A + 6 B, B, 2 B⟩` yields the unique solution `(A, B) = (-1, 0)`.
  3. Part 3 (Final theorems): Substituting `(A, B) = (-1, 0)` into `40 z^2 - 1 = A^3 + 3 A B^2 + B^3`
     gives `40 z^2 = 0`, hence `z = 0`.

  Main theorems (all verified over standard axioms `[propext, Classical.choice, Quot.sound]`):
  1. `thue_Q5_unique_solution`:
     `-A ^ 3 + 6 * A ^ 2 * B + 3 * A * B ^ 2 + 3 * B ^ 3 = 1 ↔ A = -1 ∧ B = 0`.
  2. `Q5_cube_implies_z_zero`:
     `2000 * z ^ 4 - 100 * z ^ 2 + 1 = v ^ 3 → z = 0`.
  3. `Q5_cube_no_nonzero_z`:
     `z ≠ 0 → 2000 * z ^ 4 - 100 * z ^ 2 + 1 ≠ v ^ 3`.
-/

namespace Q5CubicThueComplete

/-! ============================================================================
    PART 1: Golden-Ratio Ring `Z[φ]` (`φ^2 = φ + 1`) and Cubic Thue Reduction
    ============================================================================ -/

@[ext]
structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZPhi

def zero : ZPhi := ⟨0, 0⟩
def one  : ZPhi := ⟨1, 0⟩
def phi  : ZPhi := ⟨0, 1⟩
def phiInv : ZPhi := ⟨-1, 1⟩
def ofInt (n : Int) : ZPhi := ⟨n, 0⟩
def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZPhi) : ZPhi := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def conj (x : ZPhi) : ZPhi := ⟨x.a + x.b, -x.b⟩
def norm (x : ZPhi) : Int := x.a * x.a + x.a * x.b - x.b * x.b
def natNorm (x : ZPhi) : Nat := (norm x).natAbs

def pow (x : ZPhi) : Nat → ZPhi
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero ZPhi := ⟨zero⟩
instance : One ZPhi := ⟨one⟩
instance : Add ZPhi := ⟨add⟩
instance : Neg ZPhi := ⟨neg⟩
instance : Sub ZPhi := ⟨sub⟩
instance : Mul ZPhi := ⟨mul⟩
instance : HPow ZPhi Nat ZPhi := ⟨pow⟩

local macro "zphi_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    Neg.neg, OfNat.ofNat, Zero.zero, One.one, mul, add, sub, neg, zero, one, conj, ofInt, norm] <;> grind))

theorem mul_comm (x y : ZPhi) : x * y = y * x := by zphi_ring
theorem mul_assoc (x y z : ZPhi) : (x * y) * z = x * (y * z) := by zphi_ring
theorem one_mul (x : ZPhi) : (1 : ZPhi) * x = x := by zphi_ring
theorem mul_one (x : ZPhi) : x * (1 : ZPhi) = x := by rw [mul_comm, one_mul]
theorem zero_mul (x : ZPhi) : (0 : ZPhi) * x = 0 := by zphi_ring
theorem mul_zero (x : ZPhi) : x * (0 : ZPhi) = 0 := by rw [mul_comm, zero_mul]
theorem mul_add (x y z : ZPhi) : x * (y + z) = x * y + x * z := by zphi_ring
theorem add_mul (x y z : ZPhi) : (x + y) * z = x * z + y * z := by zphi_ring
theorem mul_sub (x y z : ZPhi) : x * (y - z) = x * y - x * z := by zphi_ring
theorem sub_mul (x y z : ZPhi) : (x - y) * z = x * z - y * z := by zphi_ring
theorem add_comm (x y : ZPhi) : x + y = y + x := by zphi_ring
theorem sub_add_cancel (x y : ZPhi) : (x - y) + y = x := by zphi_ring
theorem ofInt_mul (m n : Int) : ofInt m * ofInt n = ofInt (m * n) := by zphi_ring

theorem ofInt_pow (m : Int) : ∀ n : Nat, (ofInt m) ^ n = ofInt (m ^ n)
  | 0 => by rw [Int.pow_zero]; rfl
  | n + 1 => by
    have ih : pow (ofInt m) n = ofInt (m ^ n) := ofInt_pow m n
    show mul (pow (ofInt m) n) (ofInt m) = ofInt (m ^ (n + 1))
    rw [ih, Int.pow_succ]; exact ofInt_mul (m ^ n) m

theorem pow_zero (x : ZPhi) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZPhi) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZPhi) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]
theorem pow_two (x : ZPhi) : x ^ 2 = x * x := by rw [pow_succ, pow_one]
theorem pow_three (x : ZPhi) : x ^ 3 = x * x * x := by rw [pow_succ, pow_two]

theorem mul_pow (x y : ZPhi) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by rw [pow_zero, pow_zero, pow_zero, one_mul]
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow x y n]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc (y ^ n) x y, mul_comm (y ^ n) x, mul_assoc]

theorem norm_mul (x y : ZPhi) : norm (x * y) = norm x * norm y := by
  show (x.a * y.a + x.b * y.b) * (x.a * y.a + x.b * y.b) +
       (x.a * y.a + x.b * y.b) * (x.a * y.b + x.b * y.a + x.b * y.b) -
       (x.a * y.b + x.b * y.a + x.b * y.b) * (x.a * y.b + x.b * y.a + x.b * y.b) =
       (x.a * x.a + x.a * x.b - x.b * x.b) * (y.a * y.a + y.a * y.b - y.b * y.b)
  grind

theorem natNorm_mul (x y : ZPhi) : natNorm (x * y) = natNorm x * natNorm y := by
  unfold natNorm; rw [norm_mul, Int.natAbs_mul]

theorem natNorm_one : natNorm 1 = 1 := rfl
theorem natNorm_zero : natNorm 0 = 0 := rfl

theorem mul_conj (x : ZPhi) : x * conj x = ofInt (norm x) := by zphi_ring

/-- `a^2 + a b - b^2 = 0 → a = 0 ∧ b = 0` (irrationality of `√5`, by descent on `|b|`). -/
theorem norm_eq_zero_imp : ∀ (n : Nat) (a b : Int), Int.natAbs b = n →
    a * a + a * b - b * b = 0 → a = 0 ∧ b = 0 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hbn h0
    by_cases hb : b = 0
    · subst hb
      have ha0 : a * a = 0 := by omega
      by_cases ha : a = 0
      · exact ⟨ha, rfl⟩
      · exfalso
        have hpos := Int.natAbs_pos.mpr ha
        have h1 : (a * a).natAbs = a.natAbs * a.natAbs := Int.natAbs_mul a a
        rw [ha0] at h1
        have := Nat.mul_pos hpos hpos
        omega
    · exfalso
      let c := 2 * a + b
      have hc_sq : c * c = 5 * (b * b) := by dsimp only [c]; grind
      have h5_c : (5 : Int) ∣ c := by
        let q := c / 5; let r := c % 5
        have hq : c = 5 * q + r := by have := Int.emod_add_mul_ediv c 5; omega
        have hr : 0 ≤ r ∧ r < 5 := ⟨Int.emod_nonneg c (by decide), Int.emod_lt_of_pos c (by decide)⟩
        have hmod : (r * r) % 5 = 0 := by
          have : c * c = 5 * (5 * q * q + 2 * q * r) + r * r := by rw [hq]; grind
          have h0' : (c * c) % 5 = 0 := by rw [hc_sq]; exact Int.mul_emod_right 5 _
          rw [this, Int.mul_add_emod_self_left] at h0'; exact h0'
        have hr0 : r = 0 := by
          have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases this with h | h | h | h | h <;> rw [h] at hmod <;> omega
        exact ⟨q, by omega⟩
      rcases h5_c with ⟨c1, hc1⟩
      have hb_sq : b * b = 5 * (c1 * c1) := by
        have : 5 * (5 * (c1 * c1)) = 5 * (b * b) := by rw [← hc_sq, hc1]; grind
        omega
      have h5_b : (5 : Int) ∣ b := by
        let q := b / 5; let r := b % 5
        have hq : b = 5 * q + r := by have := Int.emod_add_mul_ediv b 5; omega
        have hr : 0 ≤ r ∧ r < 5 := ⟨Int.emod_nonneg b (by decide), Int.emod_lt_of_pos b (by decide)⟩
        have hmod : (r * r) % 5 = 0 := by
          have : b * b = 5 * (5 * q * q + 2 * q * r) + r * r := by rw [hq]; grind
          have h0' : (b * b) % 5 = 0 := by rw [hb_sq]; exact Int.mul_emod_right 5 _
          rw [this, Int.mul_add_emod_self_left] at h0'; exact h0'
        have hr0 : r = 0 := by
          have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases this with h | h | h | h | h <;> rw [h] at hmod <;> omega
        exact ⟨q, by omega⟩
      rcases h5_b with ⟨b1, hb1⟩
      have h5_a : (5 : Int) ∣ a := by
        have h2a : 2 * a = 5 * (c1 - b1) := by
          have : 2 * a + b = 5 * c1 := hc1
          rw [hb1] at this; omega
        let q := a / 5; let r := a % 5
        have hq : a = 5 * q + r := by have := Int.emod_add_mul_ediv a 5; omega
        have hr : 0 ≤ r ∧ r < 5 := ⟨Int.emod_nonneg a (by decide), Int.emod_lt_of_pos a (by decide)⟩
        have : (2 * r) % 5 = 0 := by
          have h1 : (2 * a) % 5 = 0 := by rw [h2a]; exact Int.mul_emod_right 5 _
          have h2 : 2 * a = 5 * (2 * q) + 2 * r := by rw [hq]; grind
          rw [h2, Int.mul_add_emod_self_left] at h1; exact h1
        have hr0 : r = 0 := by
          have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases this with h | h | h | h | h <;> rw [h] at this <;> omega
        exact ⟨q, by omega⟩
      rcases h5_a with ⟨a1, ha1⟩
      have hlt : Int.natAbs b1 < n := by
        have hpos : 0 < Int.natAbs b := Int.natAbs_pos.mpr hb
        have heq : Int.natAbs b = 5 * Int.natAbs b1 := by rw [hb1, Int.natAbs_mul]; rfl
        omega
      have h0' : a1 * a1 + a1 * b1 - b1 * b1 = 0 := by
        have : 25 * (a1 * a1 + a1 * b1 - b1 * b1) = 0 := by rw [ha1, hb1] at h0; grind
        omega
      have ⟨_, hb1_0⟩ := ih (Int.natAbs b1) hlt a1 b1 rfl h0'
      rw [hb1_0] at hb1; exact hb (by omega)

theorem natNorm_eq_zero_iff (x : ZPhi) : natNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hn0 : norm x = 0 := Int.natAbs_eq_zero.mp h
    have ⟨ha, hb⟩ := norm_eq_zero_imp x.b.natAbs x.a x.b rfl hn0
    ext <;> assumption
  · rintro rfl; rfl

theorem mul_eq_zero_iff (x y : ZPhi) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have hn : natNorm x * natNorm y = 0 := by rw [← natNorm_mul, h, natNorm_zero]
    rcases Nat.mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((natNorm_eq_zero_iff x).mp hx)
    · exact Or.inr ((natNorm_eq_zero_iff y).mp hy)
  · rintro (rfl | rfl)
    · exact zero_mul _
    · exact mul_zero _

theorem mul_left_cancel {a b c : ZPhi} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have hsub : a * (b - c) = 0 := by
    rw [mul_sub, h]
    ext <;> show _ - _ = 0 <;> omega
  rcases (mul_eq_zero_iff a (b - c)).mp hsub with ha0 | hbc
  · exact absurd ha0 ha
  · have := sub_add_cancel b c
    rw [hbc] at this
    ext
    · have h1 := congrArg ZPhi.a this; show b.a = c.a; exact h1.symm.trans (Int.zero_add c.a)
    · have h2 := congrArg ZPhi.b this; show b.b = c.b; exact h2.symm.trans (Int.zero_add c.b)

/-! ### 1.2 Units, Divisibility, and Norm-Euclidean Division in `Z[φ]` -/

def IsUnit (u : ZPhi) : Prop := ∃ v : ZPhi, u * v = 1
def Dvd (a b : ZPhi) : Prop := ∃ c : ZPhi, b = a * c
def Coprime (a b : ZPhi) : Prop := ∀ d : ZPhi, Dvd d a → Dvd d b → IsUnit d
def Irred (p : ZPhi) : Prop :=
  1 < natNorm p ∧ ∀ a b : ZPhi, p = a * b → IsUnit a ∨ IsUnit b

theorem isUnit_iff_natNorm_eq_one (u : ZPhi) : IsUnit u ↔ natNorm u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have h1 : natNorm u * natNorm v = 1 := by rw [← natNorm_mul, hv, natNorm_one]
    exact Nat.eq_one_of_mul_eq_one_right h1
  · intro h1
    have hnorm : norm u = 1 ∨ norm u = -1 := by
      have : Int.natAbs (norm u) = 1 := h1
      omega
    rcases hnorm with hp | hn
    · refine ⟨conj u, ?_⟩
      rw [mul_conj, hp]; rfl
    · refine ⟨neg (conj u), ?_⟩
      have hmul : u * neg (conj u) = neg (u * conj u) := by zphi_ring
      rw [hmul, mul_conj, hn]; ext <;> decide

theorem isUnit_mul {u v : ZPhi} (hu : IsUnit u) (hv : IsUnit v) : IsUnit (u * v) := by
  rw [isUnit_iff_natNorm_eq_one] at hu hv ⊢
  rw [natNorm_mul, hu, hv]

theorem dvd_refl (a : ZPhi) : Dvd a a := ⟨1, (mul_one a).symm⟩
theorem dvd_trans {a b c : ZPhi} (h1 : Dvd a b) (h2 : Dvd b c) : Dvd a c := by
  rcases h1 with ⟨k1, rfl⟩; rcases h2 with ⟨k2, rfl⟩; exact ⟨k1 * k2, mul_assoc _ _ _⟩
theorem dvd_mul_right (a b : ZPhi) : Dvd a (a * b) := ⟨b, rfl⟩
theorem dvd_mul_left (a b : ZPhi) : Dvd b (a * b) := ⟨a, mul_comm a b⟩
theorem dvd_add {d a b : ZPhi} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a + b) := by
  rcases ha with ⟨k1, rfl⟩; rcases hb with ⟨k2, rfl⟩; exact ⟨k1 + k2, (mul_add _ _ _).symm⟩

def nearestDiv (n d : Int) : Int :=
  if 0 < d then (n + d / 2) / d else -((n + (-d) / 2) / (-d))

theorem nearestDiv_spec (n d : Int) (hd : d ≠ 0) :
    2 * Int.natAbs (n - d * nearestDiv n d) ≤ Int.natAbs d := by
  unfold nearestDiv
  by_cases hpos : 0 < d
  · simp only [hpos, ite_true]
    have hrem := Int.emod_add_mul_ediv (n + d / 2) d
    have hlo : 0 ≤ (n + d / 2) % d := Int.emod_nonneg _ (by omega)
    have hhi : (n + d / 2) % d < d := Int.emod_lt_of_pos _ hpos
    omega
  · simp only [hpos, ite_false]
    have hpos' : 0 < -d := by omega
    have hrem := Int.emod_add_mul_ediv (n + (-d) / 2) (-d)
    have hlo : 0 ≤ (n + (-d) / 2) % (-d) := Int.emod_nonneg _ (by omega)
    have hhi : (n + (-d) / 2) % (-d) < -d := Int.emod_lt_of_pos _ hpos'
    have hmul : d * -((n + (-d) / 2) / (-d)) = (-d) * ((n + (-d) / 2) / (-d)) := by grind
    rw [hmul]; omega

theorem zphi_euclid_div (α β : ZPhi) (hβ : β ≠ 0) :
    ∃ q r : ZPhi, α = β * q + r ∧ natNorm r < natNorm β := by
  let d : Int := norm β
  have hd_ne : d ≠ 0 := by
    intro h0; exact hβ ((natNorm_eq_zero_iff β).mp (by unfold natNorm; dsimp only [d] at h0; rw [h0]; rfl))
  have hd_abs_pos : 0 < Int.natAbs d := Int.natAbs_pos.mpr hd_ne
  let γ : ZPhi := α * conj β
  let qa : Int := nearestDiv γ.a d
  let qb : Int := nearestDiv γ.b d
  let q : ZPhi := ⟨qa, qb⟩
  let r : ZPhi := α - β * q
  refine ⟨q, r, ?_, ?_⟩
  · rw [add_comm]; exact (sub_add_cancel α (β * q)).symm
  · let u : Int := γ.a - d * qa
    let v : Int := γ.b - d * qb
    have hu : 2 * Int.natAbs u ≤ Int.natAbs d := nearestDiv_spec γ.a d hd_ne
    have hv : 2 * Int.natAbs v ≤ Int.natAbs d := nearestDiv_spec γ.b d hd_ne
    have hr_conj : r * conj β = ⟨u, v⟩ := by
      have h1 : r * conj β = γ - (β * conj β) * q := by
        dsimp only [r, γ]
        rw [sub_mul]
        congr 1
        rw [mul_assoc, mul_comm q (conj β), ← mul_assoc]
      rw [h1, mul_conj]
      ext
      · show γ.a - (d * qa + 0 * qb) = γ.a - d * qa; grind
      · show γ.b - (d * qb + 0 * qa + 0 * qb) = γ.b - d * qb; grind
    have hnorm_eq : natNorm r * Int.natAbs d = Int.natAbs (u * u + u * v - v * v) := by
      have h1 : natNorm (r * conj β) = natNorm ⟨u, v⟩ := congrArg natNorm hr_conj
      rw [natNorm_mul] at h1
      have hconj : natNorm (conj β) = Int.natAbs d := by
        unfold natNorm norm conj
        dsimp only [d, norm]
        have : (β.a + β.b) * (β.a + β.b) + (β.a + β.b) * -β.b - -β.b * -β.b =
               β.a * β.a + β.a * β.b - β.b * β.b := by grind
        rw [this]
      rw [hconj] at h1
      exact h1
    have hbound : 4 * Int.natAbs (u * u + u * v - v * v) ≤ 3 * (Int.natAbs d * Int.natAbs d) := by
      have h2u_sq : (2 * Int.natAbs u) * (2 * Int.natAbs u) ≤ Int.natAbs d * Int.natAbs d :=
        Nat.mul_le_mul hu hu
      have h2v_sq : (2 * Int.natAbs v) * (2 * Int.natAbs v) ≤ Int.natAbs d * Int.natAbs d :=
        Nat.mul_le_mul hv hv
      have h2uv : (2 * Int.natAbs u) * (2 * Int.natAbs v) ≤ Int.natAbs d * Int.natAbs d :=
        Nat.mul_le_mul hu hv
      have h4u : 4 * (u * u) = ((2 * Int.natAbs u) * (2 * Int.natAbs u) : Nat) := by
        have h1 : ((Int.natAbs u * Int.natAbs u : Nat) : Int) = u * u := Int.natAbs_mul_self
        have h2 : (2 * Int.natAbs u) * (2 * Int.natAbs u) = 4 * (Int.natAbs u * Int.natAbs u) := by grind
        rw [h2, Int.natCast_mul, h1]; rfl
      have h4v : 4 * (v * v) = ((2 * Int.natAbs v) * (2 * Int.natAbs v) : Nat) := by
        have h1 : ((Int.natAbs v * Int.natAbs v : Nat) : Int) = v * v := Int.natAbs_mul_self
        have h2 : (2 * Int.natAbs v) * (2 * Int.natAbs v) = 4 * (Int.natAbs v * Int.natAbs v) := by grind
        rw [h2, Int.natCast_mul, h1]; rfl
      have h4uv_abs : Int.natAbs (4 * (u * v)) = (2 * Int.natAbs u) * (2 * Int.natAbs v) := by
        rw [Int.natAbs_mul, Int.natAbs_mul]
        show 4 * (Int.natAbs u * Int.natAbs v) = (2 * Int.natAbs u) * (2 * Int.natAbs v); grind
      have h4_eq : 4 * Int.natAbs (u * u + u * v - v * v) = Int.natAbs (4 * (u * u) + 4 * (u * v) - 4 * (v * v)) := by
        have : 4 * (u * u + u * v - v * v) = 4 * (u * u) + 4 * (u * v) - 4 * (v * v) := by grind
        rw [← this, Int.natAbs_mul]; rfl
      rw [h4_eq]
      omega
    have hdd_pos : 0 < Int.natAbs d * Int.natAbs d := Nat.mul_pos hd_abs_pos hd_abs_pos
    have hlt4 : 4 * (natNorm r * Int.natAbs d) < 4 * (Int.natAbs d * Int.natAbs d) := by
      rw [hnorm_eq]; omega
    have hlt : natNorm r * Int.natAbs d < Int.natAbs d * Int.natAbs d := by omega
    by_cases hlt' : natNorm r < Int.natAbs d
    · exact hlt'
    · exfalso
      have hle : Int.natAbs d ≤ natNorm r := by omega
      have := Nat.mul_le_mul_right (Int.natAbs d) hle
      omega

/-! ### 1.3 Bézout, Irreducible = Prime, and Coprime Cubic Splitting in `Z[φ]` -/

theorem zphi_bezout : ∀ (n : Nat) (a b : ZPhi), natNorm b = n →
    ∃ g s t : ZPhi, g = s * a + t * b ∧ Dvd g a ∧ Dvd g b := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hbn
    by_cases hb0 : b = 0
    · subst hb0
      refine ⟨a, 1, 0, ?_, dvd_refl a, ⟨0, (mul_zero a).symm⟩⟩
      rw [one_mul, zero_mul]
      ext <;> show _ = _ + 0 <;> omega
    · rcases zphi_euclid_div a b hb0 with ⟨q, r, hqr, hrlt⟩
      rw [hbn] at hrlt
      rcases ih (natNorm r) hrlt b r rfl with ⟨g, s, t, hgst, hgb, hgr⟩
      refine ⟨g, t, s - t * q, ?_, ?_, hgb⟩
      · have hr_eq : r = a - b * q := by
          rw [hqr, add_comm]
          ext <;> show _ = (_ + _) - _ <;> omega
        rw [hgst, hr_eq, mul_sub, sub_mul]; zphi_ring
      · rw [hqr]
        exact dvd_add (dvd_trans hgb (dvd_mul_right b q)) hgr

theorem zphi_coprime_bezout {a b : ZPhi} (hcop : Coprime a b) :
    ∃ s t : ZPhi, s * a + t * b = 1 := by
  rcases zphi_bezout (natNorm b) a b rfl with ⟨g, s, t, hgst, hga, hgb⟩
  have hg_unit : IsUnit g := hcop g hga hgb
  rcases hg_unit with ⟨gInv, hgInv⟩
  refine ⟨gInv * s, gInv * t, ?_⟩
  calc (gInv * s) * a + (gInv * t) * b
      = gInv * (s * a + t * b) := by rw [mul_add, mul_assoc, mul_assoc]
    _ = gInv * g := by rw [hgst]
    _ = 1 := by rw [mul_comm, hgInv]

theorem zphi_euclid_lemma {a b c : ZPhi} (hcop : Coprime a b) (h : Dvd a (b * c)) : Dvd a c := by
  rcases zphi_coprime_bezout hcop with ⟨s, t, hst⟩
  rcases h with ⟨k, hk⟩
  refine ⟨s * c + t * k, ?_⟩
  calc c = 1 * c := (one_mul c).symm
    _ = (s * a + t * b) * c := by rw [hst]
    _ = s * a * c + t * (b * c) := by rw [add_mul]; congr 1; rw [mul_assoc]
    _ = s * a * c + t * (a * k) := by rw [hk]
    _ = a * (s * c + t * k) := by zphi_ring

theorem zphi_coprime_of_irred_not_dvd {p a : ZPhi} (hp : Irred p) (hndvd : ¬ Dvd p a) :
    Coprime p a := by
  intro d hdp hda
  rcases hdp with ⟨c, hc⟩
  rcases hp.2 d c hc with hdu | hcu
  · exact hdu
  · exfalso
    rcases hcu with ⟨cInv, hcInv⟩
    have hpd : Dvd p d := ⟨cInv, by rw [hc, mul_assoc, hcInv, mul_one]⟩
    exact hndvd (dvd_trans hpd hda)

theorem zphi_irred_dvd_mul {p a b : ZPhi} (hp : Irred p) (h : Dvd p (a * b)) :
    Dvd p a ∨ Dvd p b := by
  by_cases ha : Dvd p a
  · exact Or.inl ha
  · exact Or.inr (zphi_euclid_lemma (zphi_coprime_of_irred_not_dvd hp ha) h)

theorem zphi_coprime_mul_left {a b c : ZPhi} (hab : Coprime a c) (hbc : Coprime b c) :
    Coprime (a * b) c := by
  intro d hdab hdc
  rcases zphi_coprime_bezout hab with ⟨s1, t1, h1⟩
  rcases zphi_coprime_bezout hbc with ⟨s2, t2, h2⟩
  have hprod : (s1 * s2) * (a * b) + (s1 * a * t2 + t1 * s2 * b + t1 * t2 * c) * c = 1 := by
    have : (s1 * a + t1 * c) * (s2 * b + t2 * c) = 1 := by rw [h1, h2, one_mul]
    rw [← this]; zphi_ring
  have hd1 : Dvd d 1 := by
    rw [← hprod]
    exact dvd_add (dvd_trans hdab (dvd_mul_left _ _)) (dvd_trans hdc (dvd_mul_left _ _))
  rcases hd1 with ⟨inv, hinv⟩
  exact ⟨inv, hinv.symm⟩

theorem zphi_coprime_cube_left {a c : ZPhi} (hac : Coprime a c) : Coprime (a ^ 3) c := by
  rw [pow_three]
  exact zphi_coprime_mul_left (zphi_coprime_mul_left hac hac) hac

theorem zphi_exists_irred_factor : ∀ (n : Nat) (z : ZPhi), natNorm z = n → 1 < n →
    ∃ p : ZPhi, Irred p ∧ Dvd p z := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hzn h1
    by_cases hirr : Irred z
    · exact ⟨z, hirr, dvd_refl z⟩
    · have hdecomp : ∃ a b : ZPhi, z = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
        apply Classical.byContradiction
        intro hno
        apply hirr
        refine ⟨by rw [hzn]; exact h1, fun a b hab => ?_⟩
        apply Classical.byContradiction
        intro hneither
        apply hno
        exact ⟨a, b, hab, fun ha => hneither (Or.inl ha), fun hb => hneither (Or.inr hb)⟩
      rcases hdecomp with ⟨a, b, hab, hna, hnb⟩
      have hna1 : natNorm a ≠ 1 := fun h => hna ((isUnit_iff_natNorm_eq_one a).mpr h)
      have hnb1 : natNorm b ≠ 1 := fun h => hnb ((isUnit_iff_natNorm_eq_one b).mpr h)
      have hmul : natNorm a * natNorm b = n := by rw [← natNorm_mul, ← hab, hzn]
      have hna0 : natNorm a ≠ 0 := by intro h0; rw [h0, Nat.zero_mul] at hmul; omega
      have hnb0 : natNorm b ≠ 0 := by intro h0; rw [h0, Nat.mul_zero] at hmul; omega
      have ha_gt1 : 1 < natNorm a := by omega
      have ha_lt : natNorm a < n := by
        have hb_ge2 : 2 ≤ natNorm b := by omega
        have := Nat.mul_le_mul_left (natNorm a) hb_ge2
        omega
      rcases ih (natNorm a) ha_lt a rfl ha_gt1 with ⟨p, hp, hpa⟩
      exact ⟨p, hp, dvd_trans hpa ⟨b, hab⟩⟩

theorem zphi_coprime_of_dvd_left {a a' b : ZPhi} (hd : Dvd a' a) (hcop : Coprime a b) :
    Coprime a' b :=
  fun d hda' hdb => hcop d (dvd_trans hda' hd) hdb

theorem zphi_coprime_mul_eq_cube :
    ∀ (n : Nat) (a b c : ZPhi), natNorm a = n → c ≠ 0 → Coprime a b → a * b = c ^ 3 →
      ∃ u α : ZPhi, IsUnit u ∧ a = u * α ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b c han hc0 hcop heq
    have ha0 : a ≠ 0 := by
      intro h; subst h; rw [zero_mul] at heq
      have : natNorm (c ^ 3) = 0 := by rw [← heq, natNorm_zero]
      rw [pow_three, natNorm_mul, natNorm_mul] at this
      have hc_n0 : natNorm c ≠ 0 := fun h0 => hc0 ((natNorm_eq_zero_iff c).mp h0)
      rcases Nat.mul_eq_zero.mp this with h1 | h2
      · rcases Nat.mul_eq_zero.mp h1 with h3 | h4 <;> exact hc_n0 (by assumption)
      · exact hc_n0 h2
    have han_pos : 0 < natNorm a := Nat.pos_of_ne_zero (fun h0 => ha0 ((natNorm_eq_zero_iff a).mp h0))
    by_cases ha1 : n = 1
    · refine ⟨a, 1, (isUnit_iff_natNorm_eq_one a).mpr (by omega), ?_⟩
      rw [pow_three, one_mul, one_mul, mul_one]
    · have hgt1 : 1 < n := by omega
      rcases zphi_exists_irred_factor n a han hgt1 with ⟨p, hp, hpa⟩
      have hp0 : p ≠ 0 := by
        intro h; subst h; have := hp.1; rw [natNorm_zero] at this; omega
      have hpc3 : Dvd p (c ^ 3) := dvd_trans hpa ⟨b, heq.symm⟩
      have hpc : Dvd p c := by
        rw [pow_three] at hpc3
        rcases zphi_irred_dvd_mul hp hpc3 with h2 | h1
        · rcases zphi_irred_dvd_mul hp h2 with h1' | h1' <;> exact h1'
        · exact h1
      rcases hpc with ⟨c', hc'⟩
      have hp3_ab : Dvd (p ^ 3) (a * b) := ⟨c' ^ 3, by rw [heq, hc', mul_pow]⟩
      have hp_ndvd_b : ¬ Dvd p b := by
        intro hpb
        have hpu : IsUnit p := hcop p hpa hpb
        have h1 := (isUnit_iff_natNorm_eq_one p).mp hpu
        have := hp.1; omega
      have hp3_cop_b : Coprime (p ^ 3) b :=
        zphi_coprime_cube_left (zphi_coprime_of_irred_not_dvd hp hp_ndvd_b)
      have hp3_a : Dvd (p ^ 3) a := by
        rw [mul_comm] at hp3_ab
        exact zphi_euclid_lemma hp3_cop_b hp3_ab
      rcases hp3_a with ⟨a', ha'⟩
      have hc'0 : c' ≠ 0 := by
        intro h0; subst h0; rw [mul_zero] at hc'; exact hc0 hc'
      have heq' : a' * b = c' ^ 3 := by
        have hp3_ne0 : p ^ 3 ≠ 0 := by
          rw [pow_three]
          intro h0
          rcases (mul_eq_zero_iff _ _).mp h0 with h2 | h1
          · rcases (mul_eq_zero_iff _ _).mp h2 with h | h <;> exact hp0 h
          · exact hp0 h1
        apply mul_left_cancel hp3_ne0
        calc p ^ 3 * (a' * b) = (p ^ 3 * a') * b := (mul_assoc _ _ _).symm
          _ = a * b := by rw [← ha']
          _ = c ^ 3 := heq
          _ = (p * c') ^ 3 := by rw [hc']
          _ = p ^ 3 * c' ^ 3 := mul_pow p c' 3
      have ha'_cop : Coprime a' b := zphi_coprime_of_dvd_left ⟨p ^ 3, by rw [ha', mul_comm]⟩ hcop
      have ha'_lt : natNorm a' < n := by
        have hnm : natNorm a = natNorm (p ^ 3) * natNorm a' := by rw [ha', natNorm_mul]
        have hp3_gt1 : 1 < natNorm (p ^ 3) := by
          rw [pow_three, natNorm_mul, natNorm_mul]
          have := hp.1
          have h2 : 2 * 2 ≤ natNorm p * natNorm p := Nat.mul_le_mul (by omega) (by omega)
          have h3 : 4 * 2 ≤ (natNorm p * natNorm p) * natNorm p := Nat.mul_le_mul h2 (by omega)
          omega
        have ha'_pos : 0 < natNorm a' := by
          by_cases h0 : natNorm a' = 0
          · rw [h0, Nat.mul_zero] at hnm; omega
          · omega
        have := Nat.mul_le_mul_right (natNorm a') (by omega : 2 ≤ natNorm (p ^ 3))
        omega
      rcases ih (natNorm a') ha'_lt a' b c' rfl hc'0 ha'_cop heq' with ⟨u, α, hu, ha'_eq⟩
      refine ⟨u, p * α, hu, ?_⟩
      rw [ha', ha'_eq, mul_pow]
      rw [← mul_assoc, mul_comm (p ^ 3) u, mul_assoc]

/-! ### 1.4 Complete Unit Descent Modulo Cubes in `Z[φ]` -/

theorem phi_mul_inv : phi * phiInv = 1 := by ext <;> decide
theorem phiInv_mul : phiInv * phi = 1 := by ext <;> decide

theorem unit_step_phi_mod_cubes {ε0 c : ZPhi} (hε : ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) :
    ∃ ε1 c1 : ZPhi, (ε1 = 1 ∨ ε1 = phi ∨ ε1 = phiInv) ∧ (ε0 * c ^ 3) * phi = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * phi = (ε0 * phi) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) phi, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨phi, c, Or.inr (Or.inl rfl), by rw [one_mul]⟩
  · refine ⟨phiInv, phi * c, Or.inr (Or.inr rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1
  · exact ⟨1, c, Or.inl rfl, by rw [phiInv_mul]⟩

theorem unit_step_phiInv_mod_cubes {ε0 c : ZPhi} (hε : ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) :
    ∃ ε1 c1 : ZPhi, (ε1 = 1 ∨ ε1 = phi ∨ ε1 = phiInv) ∧ (ε0 * c ^ 3) * phiInv = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * phiInv = (ε0 * phiInv) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) phiInv, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨phiInv, c, Or.inr (Or.inr rfl), by rw [one_mul]⟩
  · exact ⟨1, c, Or.inl rfl, by rw [phi_mul_inv]⟩
  · refine ⟨phi, phiInv * c, Or.inr (Or.inl rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1

theorem unit_neg_mod_cubes {ε0 c : ZPhi} (hε : ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) :
    ∃ ε1 c1 : ZPhi, (ε1 = 1 ∨ ε1 = phi ∨ ε1 = phiInv) ∧ neg (ε0 * c ^ 3) = ε1 * c1 ^ 3 := by
  refine ⟨ε0, neg c, hε, ?_⟩
  have hneg3 : (neg c) ^ 3 = neg (c ^ 3) := by
    rw [pow_three, pow_three]; zphi_ring
  rw [hneg3]; zphi_ring

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem zphi_unit_mod_cubes_aux : ∀ (n : Nat) (u : ZPhi), Int.natAbs u.a + Int.natAbs u.b = n →
    IsUnit u → ∃ ε0 c : ZPhi, (ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) ∧ u = ε0 * c ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hsz hu
    have hn1 : norm u = 1 ∨ norm u = -1 := by
      have : Int.natAbs (norm u) = 1 := (isUnit_iff_natNorm_eq_one u).mp hu
      omega
    have hnorm_eq : u.a * u.a + u.a * u.b - u.b * u.b = 1 ∨
                    u.a * u.a + u.a * u.b - u.b * u.b = -1 := hn1
    by_cases hb0 : u.b = 0
    · have ha1 : u.a = 1 ∨ u.a = -1 := by
        rw [hb0] at hnorm_eq
        have hsq : u.a * u.a = 1 := by
          have : 0 ≤ u.a * u.a := int_sq_nonneg u.a
          omega
        have : Int.natAbs u.a * Int.natAbs u.a = 1 := by
          have h1 : (u.a * u.a).natAbs = u.a.natAbs * u.a.natAbs := Int.natAbs_mul u.a u.a
          rw [hsq] at h1; exact h1.symm
        have := Nat.eq_one_of_mul_eq_one_right this
        omega
      rcases ha1 with ha | ha
      · exact ⟨1, 1, Or.inl rfl, by ext; exact ha; exact hb0⟩
      · refine ⟨1, neg 1, Or.inl rfl, ?_⟩
        ext
        · rw [ha]; decide
        · rw [hb0]; decide
    · by_cases hb_pos : 0 < u.b
      · by_cases ha0 : u.a = 0
        · have hb1 : u.b = 1 := by
            rw [ha0] at hnorm_eq
            have hsq : u.b * u.b = 1 := by
              have : 0 ≤ u.b * u.b := int_sq_nonneg u.b
              omega
            have : Int.natAbs u.b * Int.natAbs u.b = 1 := by
              have h1 : (u.b * u.b).natAbs = u.b.natAbs * u.b.natAbs := Int.natAbs_mul u.b u.b
              rw [hsq] at h1; exact h1.symm
            have := Nat.eq_one_of_mul_eq_one_right this
            omega
          exact ⟨phi, 1, Or.inr (Or.inl rfl), by ext; exact ha0; exact hb1⟩
        · by_cases ha_pos : 0 < u.a
          · by_cases hge : u.b ≤ u.a
            · have h11 : u.a = 1 ∧ u.b = 1 := by
                have hsq : u.b * u.b ≤ u.a * u.a := Int.mul_le_mul hge hge (by omega) (by omega)
                have hab : u.b * u.b ≤ u.a * u.b := Int.mul_le_mul_of_nonneg_right hge (by omega)
                have hbb : 1 ≤ u.b * u.b := by
                  have := Int.mul_le_mul (by omega : (1 : Int) ≤ u.b) (by omega : (1 : Int) ≤ u.b) (by decide) (by omega)
                  omega
                have hbb1 : u.b * u.b = 1 := by omega
                have hb1 : u.b = 1 := by
                  have h1 : (u.b * u.b).natAbs = u.b.natAbs * u.b.natAbs := Int.natAbs_mul u.b u.b
                  rw [hbb1] at h1
                  have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
                rw [hb1] at hnorm_eq
                have haa1 : u.a * u.a + u.a = 2 := by
                  have : 0 ≤ u.a * u.a := int_sq_nonneg u.a; omega
                have : u.a = 1 := by
                  by_cases h2 : 2 ≤ u.a
                  · have := Int.mul_le_mul h2 h2 (by decide) (by omega); omega
                  · omega
                exact ⟨this, hb1⟩
              refine ⟨phiInv, phi, Or.inr (Or.inr rfl), ?_⟩
              ext
              · rw [h11.1]; decide
              · rw [h11.2]; decide
            · let u' := u * phiInv
              have hu'_a : u'.a = u.b - u.a := by show u.a * (-1) + u.b * 1 = u.b - u.a; grind
              have hu'_b : u'.b = u.a := by show u.a * 1 + u.b * (-1) + u.b * 1 = u.a; grind
              have hlt : Int.natAbs u'.a + Int.natAbs u'.b < n := by rw [hu'_a, hu'_b]; omega
              have hu'_unit : IsUnit u' := isUnit_mul hu ⟨phi, phiInv_mul⟩
              rcases ih (Int.natAbs u'.a + Int.natAbs u'.b) hlt u' rfl hu'_unit with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_phi_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (phiInv * phi) := by rw [phiInv_mul]
                _ = u' * phi := (mul_assoc u phiInv phi).symm
                _ = (ε0 * c ^ 3) * phi := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
          · have ha_neg : u.a < 0 := by omega
            by_cases hle : -u.a ≤ u.b
            · have h11 : u.a = -1 ∧ u.b = 1 := by
                let c := -u.a
                have hc_pos : 0 < c := by omega
                have hcb : c ≤ u.b := hle
                have hnorm_c : c * c - c * u.b - u.b * u.b = 1 ∨ c * c - c * u.b - u.b * u.b = -1 := by
                  have : u.a * u.a + u.a * u.b - u.b * u.b = c * c - c * u.b - u.b * u.b := by
                    dsimp only [c]; grind
                  rwa [← this]
                have hcc : c * c ≤ c * u.b := Int.mul_le_mul_of_nonneg_left hcb (by omega)
                have hbb : 1 ≤ u.b * u.b := by
                  have := Int.mul_le_mul (by omega : (1 : Int) ≤ u.b) (by omega : (1 : Int) ≤ u.b) (by decide) (by omega)
                  omega
                have hbb1 : u.b * u.b = 1 := by omega
                have hb1 : u.b = 1 := by
                  have h1 : (u.b * u.b).natAbs = u.b.natAbs * u.b.natAbs := Int.natAbs_mul u.b u.b
                  rw [hbb1] at h1
                  have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
                exact ⟨by omega, hb1⟩
              exact ⟨phiInv, 1, Or.inr (Or.inr rfl), by ext; exact h11.1; exact h11.2⟩
            · let u' := u * phi
              have hu'_a : u'.a = u.b := by show u.a * 0 + u.b * 1 = u.b; grind
              have hu'_b : u'.b = u.a + u.b := by show u.a * 1 + u.b * 0 + u.b * 1 = u.a + u.b; grind
              have hlt : Int.natAbs u'.a + Int.natAbs u'.b < n := by rw [hu'_a, hu'_b]; omega
              have hu'_unit : IsUnit u' := isUnit_mul hu ⟨phiInv, phi_mul_inv⟩
              rcases ih (Int.natAbs u'.a + Int.natAbs u'.b) hlt u' rfl hu'_unit with ⟨ε0, c, hε, hu'_eq⟩
              rcases unit_step_phiInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
              refine ⟨ε1, c1, hε1, ?_⟩
              calc u = u * 1 := (mul_one u).symm
                _ = u * (phi * phiInv) := by rw [phi_mul_inv]
                _ = u' * phiInv := (mul_assoc u phi phiInv).symm
                _ = (ε0 * c ^ 3) * phiInv := by rw [hu'_eq]
                _ = ε1 * c1 ^ 3 := hstep
      · let v := neg u
        have hv_b : 0 < v.b := by show 0 < -u.b; omega
        have hv_unit : IsUnit v := by
          rw [isUnit_iff_natNorm_eq_one] at hu ⊢
          have : norm v = norm u := by unfold norm v neg; grind
          unfold natNorm; rw [this]; exact hu
        have hv_norm : v.a * v.a + v.a * v.b - v.b * v.b = 1 ∨
                       v.a * v.a + v.a * v.b - v.b * v.b = -1 := by
          have : norm v = norm u := by unfold norm v neg; grind
          change norm v = 1 ∨ norm v = -1
          rw [this]; exact hn1
        have hv_sz : Int.natAbs v.a + Int.natAbs v.b = n := by
          show Int.natAbs (-u.a) + Int.natAbs (-u.b) = n
          rw [Int.natAbs_neg, Int.natAbs_neg]; exact hsz
        have hv_res : ∃ ε0 c : ZPhi, (ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) ∧ v = ε0 * c ^ 3 := by
          by_cases ha0 : v.a = 0
          · have hb1 : v.b = 1 := by
              rw [ha0] at hv_norm
              have hsq : v.b * v.b = 1 := by have := int_sq_nonneg v.b; omega
              have h1 : (v.b * v.b).natAbs = v.b.natAbs * v.b.natAbs := Int.natAbs_mul v.b v.b
              rw [hsq] at h1; have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
            exact ⟨phi, 1, Or.inr (Or.inl rfl), by ext; exact ha0; exact hb1⟩
          · by_cases ha_pos : 0 < v.a
            · by_cases hge : v.b ≤ v.a
              · have h11 : v.a = 1 ∧ v.b = 1 := by
                  have hsq : v.b * v.b ≤ v.a * v.a := Int.mul_le_mul hge hge (by omega) (by omega)
                  have hab : v.b * v.b ≤ v.a * v.b := Int.mul_le_mul_of_nonneg_right hge (by omega)
                  have hbb : 1 ≤ v.b * v.b := by
                    have := Int.mul_le_mul (by omega : (1 : Int) ≤ v.b) (by omega : (1 : Int) ≤ v.b) (by decide) (by omega)
                    omega
                  have hbb1 : v.b * v.b = 1 := by omega
                  have hb1 : v.b = 1 := by
                    have h1 : (v.b * v.b).natAbs = v.b.natAbs * v.b.natAbs := Int.natAbs_mul v.b v.b
                    rw [hbb1] at h1; have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
                  rw [hb1] at hv_norm
                  have : v.a = 1 := by
                    by_cases h2 : 2 ≤ v.a
                    · have := Int.mul_le_mul h2 h2 (by decide) (by omega); omega
                    · omega
                  exact ⟨this, hb1⟩
                refine ⟨phiInv, phi, Or.inr (Or.inr rfl), ?_⟩
                ext
                · rw [h11.1]; decide
                · rw [h11.2]; decide
              · let v' := v * phiInv
                have hv'_a : v'.a = v.b - v.a := by show v.a * (-1) + v.b * 1 = v.b - v.a; grind
                have hv'_b : v'.b = v.a := by show v.a * 1 + v.b * (-1) + v.b * 1 = v.a; grind
                have hlt : Int.natAbs v'.a + Int.natAbs v'.b < n := by rw [hv'_a, hv'_b]; omega
                rcases ih (Int.natAbs v'.a + Int.natAbs v'.b) hlt v' rfl
                  (isUnit_mul hv_unit ⟨phi, phiInv_mul⟩) with ⟨ε0, c, hε, hv'_eq⟩
                rcases unit_step_phi_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
                refine ⟨ε1, c1, hε1, ?_⟩
                calc v = v * 1 := (mul_one v).symm
                  _ = v * (phiInv * phi) := by rw [phiInv_mul]
                  _ = v' * phi := (mul_assoc v phiInv phi).symm
                  _ = (ε0 * c ^ 3) * phi := by rw [hv'_eq]
                  _ = ε1 * c1 ^ 3 := hstep
            · have ha_neg : v.a < 0 := by omega
              by_cases hle : -v.a ≤ v.b
              · have h11 : v.a = -1 ∧ v.b = 1 := by
                  let c := -v.a
                  have hnorm_c : c * c - c * v.b - v.b * v.b = 1 ∨ c * c - c * v.b - v.b * v.b = -1 := by
                    have : v.a * v.a + v.a * v.b - v.b * v.b = c * c - c * v.b - v.b * v.b := by
                      dsimp only [c]; grind
                    rwa [← this]
                  have hcc : c * c ≤ c * v.b := Int.mul_le_mul_of_nonneg_left hle (by omega)
                  have hbb : 1 ≤ v.b * v.b := by
                    have := Int.mul_le_mul (by omega : (1 : Int) ≤ v.b) (by omega : (1 : Int) ≤ v.b) (by decide) (by omega)
                    omega
                  have hbb1 : v.b * v.b = 1 := by omega
                  have hb1 : v.b = 1 := by
                    have h1 : (v.b * v.b).natAbs = v.b.natAbs * v.b.natAbs := Int.natAbs_mul v.b v.b
                    rw [hbb1] at h1; have := Nat.eq_one_of_mul_eq_one_right h1.symm; omega
                  exact ⟨by omega, hb1⟩
                exact ⟨phiInv, 1, Or.inr (Or.inr rfl), by ext; exact h11.1; exact h11.2⟩
              · let v' := v * phi
                have hv'_a : v'.a = v.b := by show v.a * 0 + v.b * 1 = v.b; grind
                have hv'_b : v'.b = v.a + v.b := by show v.a * 1 + v.b * 0 + v.b * 1 = v.a + v.b; grind
                have hlt : Int.natAbs v'.a + Int.natAbs v'.b < n := by rw [hv'_a, hv'_b]; omega
                rcases ih (Int.natAbs v'.a + Int.natAbs v'.b) hlt v' rfl
                  (isUnit_mul hv_unit ⟨phiInv, phi_mul_inv⟩) with ⟨ε0, c, hε, hv'_eq⟩
                rcases unit_step_phiInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
                refine ⟨ε1, c1, hε1, ?_⟩
                calc v = v * 1 := (mul_one v).symm
                  _ = v * (phi * phiInv) := by rw [phi_mul_inv]
                  _ = v' * phiInv := (mul_assoc v phi phiInv).symm
                  _ = (ε0 * c ^ 3) * phiInv := by rw [hv'_eq]
                  _ = ε1 * c1 ^ 3 := hstep
        rcases hv_res with ⟨ε0, c, hε, hv_eq⟩
        rcases unit_neg_mod_cubes hε with ⟨ε1, c1, hε1, hneg⟩
        refine ⟨ε1, c1, hε1, ?_⟩
        have hu_neg : u = neg v := by ext <;> show _ = -(-_) <;> omega
        rw [hu_neg, hv_eq, hneg]

theorem zphi_unit_mod_cubes (u : ZPhi) (hu : IsUnit u) :
    ∃ ε0 c : ZPhi, (ε0 = 1 ∨ ε0 = phi ∨ ε0 = phiInv) ∧ u = ε0 * c ^ 3 :=
  zphi_unit_mod_cubes_aux (Int.natAbs u.a + Int.natAbs u.b) u rfl hu

/-! ### 1.5 Exact Reduction of `Q_5(z) = v^3` to the Cubic Thue System -/

/-- `α = (1 - 20 z^2) + (40 z^2 - 1) φ` is coprime to `conj α` since `α + conj α = 1`. -/
theorem coprime_Q5_factor (z : Int) :
    Coprime ⟨1 - 20 * z * z, 40 * z * z - 1⟩ (conj ⟨1 - 20 * z * z, 40 * z * z - 1⟩) := by
  let α : ZPhi := ⟨1 - 20 * z * z, 40 * z * z - 1⟩
  intro d hd1 hd2
  have hsum : α + conj α = 1 := by zphi_ring
  have hd1' : Dvd d 1 := by rw [← hsum]; exact dvd_add hd1 hd2
  rcases hd1' with ⟨inv, hinv⟩
  exact ⟨inv, hinv.symm⟩

private theorem cube_b_coord_even (A B : Int) :
    (3 * A * A * B + 3 * A * B * B + 2 * B * B * B) % 2 = 0 := by
  have h1 : A % 2 = 0 ∨ A % 2 = 1 := by omega
  have h2 : B % 2 = 0 ∨ B % 2 = 1 := by omega
  let qA := A / 2; let rA := A % 2
  let qB := B / 2; let rB := B % 2
  have hA : A = 2 * qA + rA := by have := Int.emod_add_mul_ediv A 2; omega
  have hB : B = 2 * qB + rB := by have := Int.emod_add_mul_ediv B 2; omega
  have hmod : (3 * A * A * B + 3 * A * B * B + 2 * B * B * B) % 2 =
              (3 * rA * rA * rB + 3 * rA * rB * rB + 2 * rB * rB * rB) % 2 := by
    have : 3 * A * A * B + 3 * A * B * B + 2 * B * B * B =
           2 * (12 * qA * qA * qB + 6 * qA * qA * rB + 12 * qA * rA * qB + 6 * qA * rA * rB +
                3 * rA * rA * qB + 12 * qA * qB * qB + 12 * qA * qB * rB + 3 * qA * rB * rB +
                6 * rA * qB * qB + 6 * rA * qB * rB + 8 * qB * qB * qB + 12 * qB * qB * rB + 6 * qB * rB * rB) +
           (3 * rA * rA * rB + 3 * rA * rB * rB + 2 * rB * rB * rB) := by rw [hA, hB]; grind
    rw [this, Int.mul_add_emod_self_left]
  rw [hmod]
  rcases h1 with ha | ha <;> rcases h2 with hb | hb <;>
    (show (3 * rA * rA * rB + 3 * rA * rB * rB + 2 * rB * rB * rB) % 2 = 0;
     dsimp only [rA, rB]; rw [ha, hb]; decide)

/-- **Exact Cubic Thue Reduction for `Q_5(z) = v^3`**:
    if `2000 * z ^ 4 - 100 * z ^ 2 + 1 = v ^ 3`, then both `ε_0 = 1` and `ε_0 = φ` are
    eliminated unconditionally by parity, forcing `ε_0 = φ⁻¹` and integers `A, B` with
      `-A^3 + 6 A^2 B + 3 A B^2 + 3 B^3 = 1`
      `40 z^2 - 1 = A^3 + 3 A B^2 + B^3`. -/
theorem Q5_cube_implies_thue {z v : Int} (heq : 2000 * z ^ 4 - 100 * z ^ 2 + 1 = v ^ 3) :
    ∃ A B : Int,
      -A ^ 3 + 6 * A ^ 2 * B + 3 * A * B ^ 2 + 3 * B ^ 3 = 1 ∧
      40 * z ^ 2 - 1 = A ^ 3 + 3 * A * B ^ 2 + B ^ 3 := by
  let α : ZPhi := ⟨1 - 20 * z * z, 40 * z * z - 1⟩
  have hprod : α * conj α = (ofInt (-v)) ^ 3 := by
    rw [mul_conj, ofInt_pow]
    congr 1
    have hn : norm α = -(2000 * z ^ 4 - 100 * z ^ 2 + 1) := by
      unfold α norm; simp [Int.pow_succ, Int.pow_zero]; grind
    rw [hn, heq]
    simp [Int.pow_succ, Int.pow_zero]; grind
  have hv_ne0 : ofInt (-v) ≠ 0 := by
    intro h0
    have hv0 : -v = 0 := congrArg ZPhi.a h0
    have hv0' : v = 0 := by omega
    rw [hv0'] at heq
    have hodd : (2000 * z ^ 4 - 100 * z ^ 2 + 1) % 2 = 1 := by
      have : 2000 * z ^ 4 - 100 * z ^ 2 + 1 = 2 * (1000 * z ^ 4 - 50 * z ^ 2) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; decide
    rw [heq] at hodd; simp at hodd
  have hcop : Coprime α (conj α) := coprime_Q5_factor z
  rcases zphi_coprime_mul_eq_cube (natNorm α) α (conj α) (ofInt (-v)) rfl hv_ne0 hcop hprod with
    ⟨u, γ, hu, hα_eq⟩
  rcases zphi_unit_mod_cubes u hu with ⟨ε0, c, hε0, hu_eq⟩
  let δ : ZPhi := c * γ
  have hmain : α = ε0 * δ ^ 3 := by
    rw [hα_eq, hu_eq, mul_assoc, ← mul_pow]
  let A : Int := δ.a
  let B : Int := δ.b
  have hcube_a : (δ ^ 3).a = A * A * A + 3 * A * B * B + B * B * B := by
    rw [pow_three]
    dsimp only [A, B, HMul.hMul, Mul.mul, mul]; grind
  have hcube_b : (δ ^ 3).b = 3 * A * A * B + 3 * A * B * B + 2 * B * B * B := by
    rw [pow_three]
    dsimp only [A, B, HMul.hMul, Mul.mul, mul]; grind
  have hb_even : (δ ^ 3).b % 2 = 0 := by rw [hcube_b]; exact cube_b_coord_even A B
  rcases hε0 with rfl | rfl | rfl
  · -- Case ε0 = 1: b-coord gives 40 z^2 - 1 = (δ^3).b, impossible since LHS is odd and RHS is even!
    exfalso
    rw [one_mul] at hmain
    have hb_eq : 40 * z * z - 1 = (δ ^ 3).b := congrArg ZPhi.b hmain
    have hodd : (40 * z * z - 1) % 2 = 1 := by
      have : 40 * z * z - 1 = 2 * (20 * z * z - 1) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; decide
    rw [hb_eq] at hodd
    omega
  · -- Case ε0 = φ: a-coord gives 1 - 20 z^2 = (δ^3).b, impossible since LHS is odd and RHS is even!
    exfalso
    have ha_eq : 1 - 20 * z * z = (δ ^ 3).b := by
      have h0 : 1 - 20 * z * z = (phi * δ ^ 3).a := congrArg ZPhi.a hmain
      have h1 : (phi * δ ^ 3).a = (δ ^ 3).b := by show 0 * (δ ^ 3).a + 1 * (δ ^ 3).b = (δ ^ 3).b; grind
      exact h0.trans h1
    have hodd : (1 - 20 * z * z) % 2 = 1 := by
      have : 1 - 20 * z * z = 2 * (-10 * z * z) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; decide
    rw [ha_eq] at hodd
    omega
  · -- Case ε0 = φ⁻¹: yields the exact cubic Thue system!
    have ha_eq : 1 - 20 * z * z = (δ ^ 3).b - (δ ^ 3).a := by
      have h0 : 1 - 20 * z * z = (phiInv * δ ^ 3).a := congrArg ZPhi.a hmain
      have h1 : (phiInv * δ ^ 3).a = (δ ^ 3).b - (δ ^ 3).a := by
        show (-1) * (δ ^ 3).a + 1 * (δ ^ 3).b = (δ ^ 3).b - (δ ^ 3).a; grind
      exact h0.trans h1
    have hb_eq : 40 * z * z - 1 = (δ ^ 3).a := by
      have h0 : 40 * z * z - 1 = (phiInv * δ ^ 3).b := congrArg ZPhi.b hmain
      have h1 : (phiInv * δ ^ 3).b = (δ ^ 3).a := by
        show (-1) * (δ ^ 3).b + 1 * (δ ^ 3).a + 1 * (δ ^ 3).b = (δ ^ 3).a; grind
      exact h0.trans h1
    rw [hcube_a, hcube_b] at ha_eq
    rw [hcube_a] at hb_eq
    refine ⟨A, B, ?_, ?_⟩
    · simp [Int.pow_succ, Int.pow_zero]; grind
    · simp [Int.pow_succ, Int.pow_zero]; grind

end ZPhi

/-! ============================================================================
    PART 2: Cubic Ring `Z[θ]` (`θ^3 = 1 - 3θ`), Unit Descent, and Skolem 3-Adic Method
    ============================================================================ -/

@[ext]
structure ZTheta where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr

namespace ZTheta

def zero : ZTheta := ⟨0, 0, 0⟩
def one  : ZTheta := ⟨1, 0, 0⟩
def theta : ZTheta := ⟨0, 1, 0⟩
def thetaInv : ZTheta := ⟨3, 0, 1⟩
def ofInt (n : Int) : ZTheta := ⟨n, 0, 0⟩
def add (x y : ZTheta) : ZTheta := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def sub (x y : ZTheta) : ZTheta := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
def scale (k : Int) (x : ZTheta) : ZTheta := ⟨k * x.a, k * x.b, k * x.c⟩

def mul (x y : ZTheta) : ZTheta :=
  ⟨x.a * y.a + x.b * y.c + x.c * y.b,
   x.a * y.b + x.b * y.a - 3 * (x.b * y.c + x.c * y.b) + x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - 3 * x.c * y.c⟩

def pow (x : ZTheta) : Nat → ZTheta
  | 0 => one
  | n + 1 => mul (pow x n) x

def norm (x : ZTheta) : Int :=
  let a := x.a; let b := x.b; let c := x.c
  a * ((a - 3 * c) * (a - 3 * c) - (c - 3 * b) * b) -
  c * (b * (a - 3 * c) - (c - 3 * b) * c) +
  b * (b * b - (a - 3 * c) * c)

/-- Target linear functional `2 * b - c`, vanishing on the embedded solutions `⟨-A + 6 B, B, 2 B⟩`. -/
def lin (x : ZTheta) : Int := 2 * x.b - x.c

instance : Zero ZTheta := ⟨zero⟩
instance : One ZTheta := ⟨one⟩
instance : Add ZTheta := ⟨add⟩
instance : Sub ZTheta := ⟨sub⟩
instance : Mul ZTheta := ⟨mul⟩
instance : HPow ZTheta Nat ZTheta := ⟨pow⟩

local macro "zt_ring" : tactic =>
  `(tactic| (ext <;> simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    OfNat.ofNat, Zero.zero, One.one, mul, add, sub, zero, one, scale, ofInt, theta, thetaInv] <;> grind))

theorem mul_comm (x y : ZTheta) : x * y = y * x := by zt_ring
theorem mul_assoc (x y z : ZTheta) : (x * y) * z = x * (y * z) := by zt_ring
theorem one_mul (x : ZTheta) : (1 : ZTheta) * x = x := by zt_ring
theorem mul_one (x : ZTheta) : x * (1 : ZTheta) = x := by rw [mul_comm, one_mul]
theorem add_zero (x : ZTheta) : x + 0 = x := by zt_ring
theorem zero_add (x : ZTheta) : 0 + x = x := by zt_ring
theorem add_assoc (x y z : ZTheta) : (x + y) + z = x + (y + z) := by zt_ring
theorem mul_add (x y z : ZTheta) : x * (y + z) = x * y + x * z := by zt_ring
theorem add_mul (x y z : ZTheta) : (x + y) * z = x * z + y * z := by zt_ring
theorem scale_mul_left (k : Int) (x y : ZTheta) : scale k x * y = scale k (x * y) := by zt_ring
theorem scale_mul_right (k : Int) (x y : ZTheta) : x * scale k y = scale k (x * y) := by zt_ring
theorem scale_scale (j k : Int) (x : ZTheta) : scale j (scale k x) = scale (j * k) x := by zt_ring
theorem add_scale (j k : Int) (x : ZTheta) : scale j x + scale k x = scale (j + k) x := by zt_ring

theorem theta_mul_inv : theta * thetaInv = 1 := by ext <;> decide
theorem thetaInv_mul : thetaInv * theta = 1 := by ext <;> decide
theorem theta_cube : theta ^ 3 = ⟨1, -3, 0⟩ := by ext <;> decide

theorem pow_zero (x : ZTheta) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZTheta) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZTheta) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]

theorem pow_add (x : ZTheta) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by rw [Nat.add_zero, pow_zero, mul_one]
  | n + 1 => by rw [Nat.add_succ, pow_succ, pow_add x m n, pow_succ, mul_assoc]

theorem mul_theta_coords (v : ZTheta) : v * theta = ⟨v.c, v.a - 3 * v.c, v.b⟩ := by zt_ring
theorem mul_thetaInv_coords (v : ZTheta) : v * thetaInv = ⟨3 * v.a + v.b, v.c, v.a⟩ := by zt_ring

theorem norm_mul_theta (v : ZTheta) : norm (v * theta) = norm v := by
  rw [mul_theta_coords]; unfold norm; grind

theorem norm_mul_thetaInv (v : ZTheta) : norm (v * thetaInv) = norm v := by
  rw [mul_thetaInv_coords]; unfold norm; grind

theorem lin_add (x y : ZTheta) : lin (x + y) = lin x + lin y := by
  unfold lin; show 2 * (x.b + y.b) - (x.c + y.c) = (2 * x.b - x.c) + (2 * y.b - y.c); omega

theorem lin_scale (k : Int) (x : ZTheta) : lin (scale k x) = k * lin x := by
  unfold lin; show 2 * (k * x.b) - (k * x.c) = k * (2 * x.b - x.c); grind

/-! ### 2.2 Pure-Integer Fundamental Unit Descent in `Z[θ]` -/

def Lz (a b c : Int) : Int := 625 * a + 200 * b + 64 * c
def Mz (a b c : Int) : Int := (625 * a - 100 * b - 1907 * c) ^ 2 + 1923 * (25 * b - 8 * c) ^ 2
def Qz (a b c : Int) : Int := Lz a b c ^ 2 + 2 * Mz a b c
def QzV (v : ZTheta) : Int := Qz v.a v.b v.c

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem int_pow2_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  have : x ^ 2 = x * x := by simp [Int.pow_succ, Int.pow_zero]
  rw [this]; exact int_sq_nonneg x

theorem Mz_nonneg (a b c : Int) : 0 ≤ Mz a b c := by
  unfold Mz
  have h1 := int_pow2_nonneg (625 * a - 100 * b - 1907 * c)
  have h2 := int_pow2_nonneg (25 * b - 8 * c)
  omega

theorem Qz_nonneg (a b c : Int) : 0 ≤ Qz a b c := by
  unfold Qz
  have h1 := int_pow2_nonneg (Lz a b c)
  have h2 := Mz_nonneg a b c
  omega

private theorem nonneg_of_pos_mul {K X : Int} (hK : 0 < K) (h : 0 ≤ K * X) : 0 ≤ X := by
  by_cases hX : 0 ≤ X
  · exact hX
  · exfalso
    have hpos : 0 < K * (-X) := Int.mul_pos hK (by omega)
    have hneg : K * (-X) = -(K * X) := by grind
    omega

private theorem quad_expand_sq (p q r a b c : Int) :
    (p * a + q * b + r * c) ^ 2 =
    (p * p) * a ^ 2 + (q * q) * b ^ 2 + (r * r) * c ^ 2 +
    (2 * p * q) * (a * b) + (2 * p * r) * (a * c) + (2 * q * r) * (b * c) := by
  simp [Int.pow_succ, Int.pow_zero]; grind

private theorem quad_sos_nonneg
    {A B C D E F K c1 c2 c3 p1 q1 r1 p2 q2 r2 : Int}
    (hK : 0 < K) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hA : K * A = c1 * (p1 * p1) + c2 * (p2 * p2))
    (hB : K * B = c1 * (q1 * q1) + c2 * (q2 * q2))
    (hC : K * C = c1 * (r1 * r1) + c2 * (r2 * r2) + c3)
    (hD : K * D = c1 * (2 * p1 * q1) + c2 * (2 * p2 * q2))
    (hE : K * E = c1 * (2 * p1 * r1) + c2 * (2 * p2 * r2))
    (hF : K * F = c1 * (2 * q1 * r1) + c2 * (2 * q2 * r2))
    (a b c : Int) :
    0 ≤ A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * (a * b) + E * (a * c) + F * (b * c) := by
  apply nonneg_of_pos_mul hK
  have h1 : 0 ≤ c1 * (p1 * a + q1 * b + r1 * c) ^ 2 := Int.mul_nonneg hc1 (int_pow2_nonneg _)
  have h2 : 0 ≤ c2 * (p2 * a + q2 * b + r2 * c) ^ 2 := Int.mul_nonneg hc2 (int_pow2_nonneg _)
  have h3 : 0 ≤ c3 * c ^ 2 := Int.mul_nonneg hc3 (int_pow2_nonneg _)
  have hid :
      K * (A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * (a * b) + E * (a * c) + F * (b * c)) =
      c1 * (p1 * a + q1 * b + r1 * c) ^ 2 + c2 * (p2 * a + q2 * b + r2 * c) ^ 2 + c3 * c ^ 2 := by
    rw [quad_expand_sq p1 q1 r1 a b c, quad_expand_sq p2 q2 r2 a b c]
    calc
      K * (A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + D * (a * b) + E * (a * c) + F * (b * c))
          = (K * A) * a ^ 2 + (K * B) * b ^ 2 + (K * C) * c ^ 2 +
            (K * D) * (a * b) + (K * E) * (a * c) + (K * F) * (b * c) := by grind
      _ = (c1 * (p1 * p1) + c2 * (p2 * p2)) * a ^ 2 +
          (c1 * (q1 * q1) + c2 * (q2 * q2)) * b ^ 2 +
          (c1 * (r1 * r1) + c2 * (r2 * r2) + c3) * c ^ 2 +
          (c1 * (2 * p1 * q1) + c2 * (2 * p2 * q2)) * (a * b) +
          (c1 * (2 * p1 * r1) + c2 * (2 * p2 * r2)) * (a * c) +
          (c1 * (2 * q1 * r1) + c2 * (2 * q2 * r2)) * (b * c) := by
        rw [hA, hB, hC, hD, hE, hF]
      _ = c1 * ((p1 * p1) * a ^ 2 + (q1 * q1) * b ^ 2 + (r1 * r1) * c ^ 2 +
                (2 * p1 * q1) * (a * b) + (2 * p1 * r1) * (a * c) + (2 * q1 * r1) * (b * c)) +
          c2 * ((p2 * p2) * a ^ 2 + (q2 * q2) * b ^ 2 + (r2 * r2) * c ^ 2 +
                (2 * p2 * q2) * (a * b) + (2 * p2 * r2) * (a * c) + (2 * q2 * r2) * (b * c)) +
          c3 * c ^ 2 := by grind
  rw [hid]; omega

theorem F1_sos (a b c : Int) :
    0 ≤ 5 * (6 * Mz a b c - Lz a b c ^ 2) - 6 * (Qz c (a - 3 * c) b - Qz a b c) := by
  have hL :
      5 * (6 * Mz a b c - Lz a b c ^ 2) - 6 * (Qz c (a - 3 * c) b - Qz a b c) =
      2014375 * a ^ 2 + 5797522 * b ^ 2 + 17838628 * c ^ 2 +
      (-500000) * (a * b) + (-11342500) * (a * c) + (-1637000) * (b * c) := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  rw [hL]
  exact quad_sos_nonneg
    (K := 3223 * 1032522967) (c1 := 625 * 1032522967) (c2 := 18) (c3 := 3223 * 1517760403891776)
    (p1 := 3223) (q1 := -400) (r1 := -9074)
    (p2 := 0) (q2 := 1032522967) (r2 := -272584750)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a b c

theorem F2_sos (a b c : Int) :
    0 ≤ 4 * (7 * Lz a b c ^ 2 - Mz a b c) - 3 * (Qz (3 * a + b) c a - Qz a b c) := by
  have hL :
      4 * (7 * Lz a b c ^ 2 - Mz a b c) - 3 * (Qz (3 * a + b) c a - Qz a b c) =
      866886 * a ^ 2 + 148125 * b ^ 2 + 255168 * c ^ 2 +
      468750 * (a * b) + (-37500) * (a * c) + 18000 * (b * c) := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  rw [hL]
  exact quad_sos_nonneg
    (K := 288962 * 65311865) (c1 := 3 * 65311865) (c2 := 375) (c3 := 288962 * 5 * 3297296122764)
    (p1 := 288962) (q1 := 78125) (r1 := -6250)
    (p2 := 0) (q2 := 65311865) (r2 := 10841338)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a b c

theorem Qbox_sos (a b c : Int) :
    390625 * (2 * (a - 2 * c) ^ 2 + 5 * b ^ 2 + 5 * c ^ 2) ≤ Qz a b c := by
  have hid :
      817 * (Qz a b c - 390625 * (2 * (a - 2 * c) ^ 2 + 5 * b ^ 2 + 5 * c ^ 2)) =
      817 * 390625 * (a - 2 * c) ^ 2 + 625 * (817 * b - 600 * c) ^ 2 + 496339921 * c ^ 2 := by
    unfold Qz Mz Lz; simp [Int.pow_succ, Int.pow_zero]; grind
  have h1 := int_pow2_nonneg (a - 2 * c)
  have h2 := int_pow2_nonneg (817 * b - 600 * c)
  have h3 := int_pow2_nonneg c
  omega

theorem norm_remainder_bound (a b c : Int) :
    400 * (244140625 * norm ⟨a, b, c⟩ - Lz a b c * Mz a b c) ^ 2 ≤ Qz a b c ^ 3 := by
  let x := a - 2 * c
  let R := 2 * x ^ 2 + 5 * b ^ 2 + 5 * c ^ 2
  have hx2 : 0 ≤ x ^ 2 := int_pow2_nonneg x
  have hb2 : 0 ≤ b ^ 2 := int_pow2_nonneg b
  have hc2 : 0 ≤ c ^ 2 := int_pow2_nonneg c
  have hR_nonneg : 0 ≤ R := by dsimp only [R]; omega
  have hbox : 390625 * R ≤ Qz a b c := Qbox_sos a b c
  have hQ3 : (390625 * R) ^ 3 ≤ Qz a b c ^ 3 := by
    have hsq : (390625 * R) * (390625 * R) ≤ Qz a b c * Qz a b c :=
      Int.mul_le_mul hbox hbox (by omega) (Qz_nonneg a b c)
    have hcu : (390625 * R) * (390625 * R) * (390625 * R) ≤ Qz a b c * Qz a b c * Qz a b c :=
      Int.mul_le_mul hsq hbox (by omega) (Int.mul_nonneg (Qz_nonneg a b c) (Qz_nonneg a b c))
    simpa [Int.pow_succ, Int.pow_zero] using hcu
  have herr_eq :
      244140625 * norm ⟨a, b, c⟩ - Lz a b c * Mz a b c =
      -5296875 * x * b * c + 1765625 * b ^ 3 - 5296875 * b * c ^ 2 + 3518481 * c ^ 3 := by
    dsimp only [x]; unfold norm Lz Mz; simp [Int.pow_succ, Int.pow_zero]; grind
  let u1 := -5296875 * x * b * c
  let u2 := 1765625 * b ^ 3
  let u3 := -5296875 * b * c ^ 2
  let u4 := 3518481 * c ^ 3
  have hcs : (u1 + u2 + u3 + u4) ^ 2 ≤ 4 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) := by
    have hdiff :
        4 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) - (u1 + u2 + u3 + u4) ^ 2 =
        (u1 - u2) ^ 2 + (u1 - u3) ^ 2 + (u1 - u4) ^ 2 +
        (u2 - u3) ^ 2 + (u2 - u4) ^ 2 + (u3 - u4) ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    have h1 := int_pow2_nonneg (u1 - u2); have h2 := int_pow2_nonneg (u1 - u3)
    have h3 := int_pow2_nonneg (u1 - u4); have h4 := int_pow2_nonneg (u2 - u3)
    have h5 := int_pow2_nonneg (u2 - u4); have h6 := int_pow2_nonneg (u3 - u4)
    omega
  have hR_x : 2 * x ^ 2 ≤ R := by dsimp only [R]; omega
  have hR_b : 5 * b ^ 2 ≤ R := by dsimp only [R]; omega
  have hR_c : 5 * c ^ 2 ≤ R := by dsimp only [R]; omega
  have hxb_c : 50 * (x ^ 2 * b ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (2 * x ^ 2) * (5 * b ^ 2) ≤ R * R := Int.mul_le_mul hR_x hR_b (by omega) hR_nonneg
    have h2 : ((2 * x ^ 2) * (5 * b ^ 2)) * (5 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((2 * x ^ 2) * (5 * b ^ 2)) * (5 * c ^ 2) = 50 * (x ^ 2 * b ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hb6 : 125 * (b ^ 2 * b ^ 2 * b ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * b ^ 2) * (5 * b ^ 2) ≤ R * R := Int.mul_le_mul hR_b hR_b (by omega) hR_nonneg
    have h2 : ((5 * b ^ 2) * (5 * b ^ 2)) * (5 * b ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_b (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * b ^ 2) * (5 * b ^ 2)) * (5 * b ^ 2) = 125 * (b ^ 2 * b ^ 2 * b ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hb2c4 : 125 * (b ^ 2 * c ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * b ^ 2) * (5 * c ^ 2) ≤ R * R := Int.mul_le_mul hR_b hR_c (by omega) hR_nonneg
    have h2 : ((5 * b ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * b ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) = 125 * (b ^ 2 * c ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hc6 : 125 * (c ^ 2 * c ^ 2 * c ^ 2) ≤ R ^ 3 := by
    have h1 : (5 * c ^ 2) * (5 * c ^ 2) ≤ R * R := Int.mul_le_mul hR_c hR_c (by omega) hR_nonneg
    have h2 : ((5 * c ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) ≤ (R * R) * R :=
      Int.mul_le_mul h1 hR_c (by omega) (Int.mul_nonneg hR_nonneg hR_nonneg)
    have hL : ((5 * c ^ 2) * (5 * c ^ 2)) * (5 * c ^ 2) = 125 * (c ^ 2 * c ^ 2 * c ^ 2) := by grind
    have hR3 : (R * R) * R = R ^ 3 := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR3] at h2; exact h2
  have hu1 : u1 ^ 2 = 28056884765625 * (x ^ 2 * b ^ 2 * c ^ 2) := by
    dsimp only [u1]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu2 : u2 ^ 2 = 3117431640625 * (b ^ 2 * b ^ 2 * b ^ 2) := by
    dsimp only [u2]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu3 : u3 ^ 2 = 28056884765625 * (b ^ 2 * c ^ 2 * c ^ 2) := by
    dsimp only [u3]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hu4 : u4 ^ 2 = 12379708547361 * (c ^ 2 * c ^ 2 * c ^ 2) := by
    dsimp only [u4]; simp [Int.pow_succ, Int.pow_zero]; grind
  have hcomb : 400 * (u1 + u2 + u3 + u4) ^ 2 ≤ (390625 * R) ^ 3 := by
    have hpow390 : (390625 * R) ^ 3 = 59604644775390625 * R ^ 3 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    rw [hpow390]
    have h1 : 250 * u1 ^ 2 ≤ 5 * 28056884765625 * R ^ 3 := by rw [hu1]; omega
    have h2 : 250 * u2 ^ 2 ≤ 2 * 3117431640625 * R ^ 3 := by rw [hu2]; omega
    have h3 : 250 * u3 ^ 2 ≤ 2 * 28056884765625 * R ^ 3 := by rw [hu3]; omega
    have h4 : 250 * u4 ^ 2 ≤ 2 * 12379708547361 * R ^ 3 := by rw [hu4]; omega
    have hR3_nn : 0 ≤ R ^ 3 := by
      have : R ^ 3 = (R * R) * R := by simp [Int.pow_succ, Int.pow_zero]
      rw [this]; exact Int.mul_nonneg (Int.mul_nonneg hR_nonneg hR_nonneg) hR_nonneg
    omega
  rw [herr_eq]
  have hcomb' : 400 * (-5296875 * x * b * c + 1765625 * b ^ 3 - 5296875 * b * c ^ 2 + 3518481 * c ^ 3) ^ 2 ≤
      (390625 * R) ^ 3 := by
    have hequ : u1 + u2 + u3 + u4 =
        -5296875 * x * b * c + 1765625 * b ^ 3 - 5296875 * b * c ^ 2 + 3518481 * c ^ 3 := by
      dsimp only [u1, u2, u3, u4]; grind
    rwa [hequ] at hcomb
  exact Int.le_trans hcomb' hQ3

theorem local_min_unit_bounded {v : ZTheta} (hn : norm v = 1)
    (h1 : QzV v ≤ QzV (v * theta)) (h2 : QzV v ≤ QzV (v * thetaInv)) :
    QzV v ≤ 10 * 390625 := by
  let a := v.a; let b := v.b; let c := v.c
  have h1' : Qz a b c ≤ Qz c (a - 3 * c) b := by
    unfold QzV at h1; rw [mul_theta_coords] at h1; exact h1
  have h2' : Qz a b c ≤ Qz (3 * a + b) c a := by
    unfold QzV at h2; rw [mul_thetaInv_coords] at h2; exact h2
  have hF1 := F1_sos a b c
  have hF2 := F2_sos a b c
  have hL2_le : Lz a b c ^ 2 ≤ 6 * Mz a b c := by omega
  have hM_le : Mz a b c ≤ 7 * Lz a b c ^ 2 := by omega
  let S := Lz a b c ^ 2
  let W := Mz a b c
  have hS_nn : 0 ≤ S := int_pow2_nonneg (Lz a b c)
  have hW_nn : 0 ≤ W := Mz_nonneg a b c
  have hQ3_le : Qz a b c ^ 3 ≤ 140 * (Lz a b c * Mz a b c) ^ 2 := by
    have hSW2 : (Lz a b c * Mz a b c) ^ 2 = S * W ^ 2 := by
      dsimp only [S, W]; simp [Int.pow_succ, Int.pow_zero]; grind
    have hQ_eq : Qz a b c ^ 3 = S ^ 3 + 6 * (S ^ 2 * W) + 12 * (S * W ^ 2) + 8 * W ^ 3 := by
      dsimp only [S, W]; unfold Qz; simp [Int.pow_succ, Int.pow_zero]; grind
    have hS3 : S ^ 3 ≤ 36 * (S * W ^ 2) := by
      have hsq : S * S ≤ (6 * W) * (6 * W) := Int.mul_le_mul hL2_le hL2_le hS_nn (by omega)
      have hcu : S * (S * S) ≤ S * ((6 * W) * (6 * W)) := Int.mul_le_mul_of_nonneg_left hsq hS_nn
      have hL : S * (S * S) = S ^ 3 := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : S * ((6 * W) * (6 * W)) = 36 * (S * W ^ 2) := by simp [Int.pow_succ, Int.pow_zero]; grind
      rw [hL, hR] at hcu; exact hcu
    have hS2W : S ^ 2 * W ≤ 6 * (S * W ^ 2) := by
      have h1 : S * (S * W) ≤ (6 * W) * (S * W) :=
        Int.mul_le_mul_of_nonneg_right hL2_le (Int.mul_nonneg hS_nn hW_nn)
      have hL : S * (S * W) = S ^ 2 * W := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : (6 * W) * (S * W) = 6 * (S * W ^ 2) := by simp [Int.pow_succ, Int.pow_zero]; grind
      rw [hL, hR] at h1; exact h1
    have hW3 : W ^ 3 ≤ 7 * (S * W ^ 2) := by
      have h1 : W * W ^ 2 ≤ (7 * S) * W ^ 2 :=
        Int.mul_le_mul_of_nonneg_right hM_le (int_pow2_nonneg W)
      have hL : W * W ^ 2 = W ^ 3 := by simp [Int.pow_succ, Int.pow_zero]; grind
      have hR : (7 * S) * W ^ 2 = 7 * (S * W ^ 2) := by grind
      rw [hL, hR] at h1; exact h1
    rw [hSW2, hQ_eq]; omega
  have hrem := norm_remainder_bound a b c
  have hn_eq : norm ⟨a, b, c⟩ = 1 := hn
  rw [hn_eq, Int.mul_one] at hrem
  have hLM_sq : (Lz a b c * Mz a b c) ^ 2 ≤
      2 * (244140625 : Int) ^ 2 + 2 * (244140625 - Lz a b c * Mz a b c) ^ 2 := by
    have hsq : 0 ≤ (2 * (244140625 : Int) - Lz a b c * Mz a b c) ^ 2 := int_pow2_nonneg _
    have h2 : 2 * (244140625 : Int) ^ 2 + 2 * (244140625 - Lz a b c * Mz a b c) ^ 2 -
              (Lz a b c * Mz a b c) ^ 2 = (2 * 244140625 - Lz a b c * Mz a b c) ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    omega
  have hQ3_num : Qz a b c ^ 3 ≤ (10 * 390625 : Int) ^ 3 := by omega
  by_cases hle : Qz a b c ≤ 10 * 390625
  · exact hle
  · exfalso
    have hgt : 10 * 390625 + 1 ≤ Qz a b c := by omega
    have hsq : (10 * 390625 + 1 : Int) * (10 * 390625 + 1) ≤ Qz a b c * Qz a b c :=
      Int.mul_le_mul hgt hgt (by decide) (Qz_nonneg a b c)
    have hcu : (10 * 390625 + 1 : Int) * (10 * 390625 + 1) * (10 * 390625 + 1) ≤
               Qz a b c * Qz a b c * Qz a b c :=
      Int.mul_le_mul hsq hgt (by decide) (Int.mul_nonneg (Qz_nonneg a b c) (Qz_nonneg a b c))
    have hQ_pow : Qz a b c ^ 3 = Qz a b c * Qz a b c * Qz a b c := by simp [Int.pow_succ, Int.pow_zero]
    rw [hQ_pow] at hQ3_num
    omega

theorem small_unit_classification {v : ZTheta} (hn : norm v = 1) (hQ : QzV v ≤ 10 * 390625) :
    v = 1 ∨ v = theta ∨ v = theta ^ 2 ∨ v = thetaInv := by
  have hbox := Qbox_sos v.a v.b v.c
  have hR : 2 * (v.a - 2 * v.c) ^ 2 + 5 * v.b ^ 2 + 5 * v.c ^ 2 ≤ 10 := by
    unfold QzV at hQ; omega
  have hx2 : (v.a - 2 * v.c) ^ 2 ≤ 5 := by
    have := int_pow2_nonneg v.b; have := int_pow2_nonneg v.c; omega
  have hb2 : v.b ^ 2 ≤ 2 := by
    have := int_pow2_nonneg (v.a - 2 * v.c); have := int_pow2_nonneg v.c; omega
  have hc2 : v.c ^ 2 ≤ 2 := by
    have := int_pow2_nonneg (v.a - 2 * v.c); have := int_pow2_nonneg v.b; omega
  have hbound1 : ∀ z : Int, z ^ 2 ≤ 2 → z = -1 ∨ z = 0 ∨ z = 1 := by
    intro z hz
    by_cases hle : -1 ≤ z ∧ z ≤ 1
    · omega
    · exfalso
      have h2 : 2 ≤ z.natAbs := by omega
      have hsq : 4 ≤ z.natAbs * z.natAbs := Nat.mul_le_mul h2 h2
      have hcast : ((z.natAbs * z.natAbs : Nat) : Int) = z ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
  have hbound2 : ∀ z : Int, z ^ 2 ≤ 5 → z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by
    intro z hz
    by_cases hle : -2 ≤ z ∧ z ≤ 2
    · omega
    · exfalso
      have h3 : 3 ≤ z.natAbs := by omega
      have hsq : 9 ≤ z.natAbs * z.natAbs := Nat.mul_le_mul h3 h3
      have hcast : ((z.natAbs * z.natAbs : Nat) : Int) = z ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
      omega
  rcases hbound1 v.c hc2 with hc | hc | hc <;>
  rcases hbound1 v.b hb2 with hb | hb | hb <;>
  rcases hbound2 (v.a - 2 * v.c) hx2 with hx | hx | hx | hx | hx
  all_goals
    have ha : v.a = 2 * v.c + (v.a - 2 * v.c) := by omega
    rw [hx, hc] at ha
    have hv_eq : v = ⟨v.a, v.b, v.c⟩ := rfl
    rw [ha, hb, hc] at hv_eq
    rw [hv_eq] at hn ⊢
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))
    | exact absurd hn (by decide)

theorem ztheta_unit_is_pow_aux : ∀ (M : Nat) (v : ZTheta), (QzV v).natAbs = M → norm v = 1 →
    (∃ n : Nat, v = theta ^ n) ∨ (∃ n : Nat, v = thetaInv ^ (n + 1)) := by
  intro M; induction M using Nat.strongRecOn with
  | ind M ih =>
    intro v hM hn
    have hQ_nn : 0 ≤ QzV v := Qz_nonneg v.a v.b v.c
    by_cases h1 : QzV (v * theta) < QzV v
    · have hQ1_nn : 0 ≤ QzV (v * theta) := Qz_nonneg _ _ _
      have hlt : (QzV (v * theta)).natAbs < M := by omega
      rcases ih (QzV (v * theta)).natAbs hlt (v * theta) rfl (by rw [norm_mul_theta]; exact hn) with
        ⟨n, hvn⟩ | ⟨n, hvn⟩
      · cases n with
        | zero =>
          right; refine ⟨0, ?_⟩
          rw [pow_zero] at hvn
          calc v = v * 1 := (mul_one v).symm
            _ = v * (theta * thetaInv) := by rw [theta_mul_inv]
            _ = (v * theta) * thetaInv := (mul_assoc _ _ _).symm
            _ = 1 * thetaInv := by rw [hvn]
            _ = thetaInv ^ 1 := by rw [one_mul, pow_one]
        | succ n' =>
          left; refine ⟨n', ?_⟩
          calc v = v * 1 := (mul_one v).symm
            _ = v * (theta * thetaInv) := by rw [theta_mul_inv]
            _ = (v * theta) * thetaInv := (mul_assoc _ _ _).symm
            _ = (theta ^ n' * theta) * thetaInv := by rw [hvn, pow_succ]
            _ = theta ^ n' * (theta * thetaInv) := mul_assoc _ _ _
            _ = theta ^ n' := by rw [theta_mul_inv, mul_one]
      · right; refine ⟨n + 1, ?_⟩
        calc v = v * 1 := (mul_one v).symm
          _ = v * (theta * thetaInv) := by rw [theta_mul_inv]
          _ = (v * theta) * thetaInv := (mul_assoc _ _ _).symm
          _ = thetaInv ^ (n + 1) * thetaInv := by rw [hvn]
          _ = thetaInv ^ (n + 2) := rfl
    · by_cases h2 : QzV (v * thetaInv) < QzV v
      · have hQ2_nn : 0 ≤ QzV (v * thetaInv) := Qz_nonneg _ _ _
        have hlt : (QzV (v * thetaInv)).natAbs < M := by omega
        rcases ih (QzV (v * thetaInv)).natAbs hlt (v * thetaInv) rfl
          (by rw [norm_mul_thetaInv]; exact hn) with ⟨n, hvn⟩ | ⟨n, hvn⟩
        · left; refine ⟨n + 1, ?_⟩
          calc v = v * 1 := (mul_one v).symm
            _ = v * (thetaInv * theta) := by rw [thetaInv_mul]
            _ = (v * thetaInv) * theta := (mul_assoc _ _ _).symm
            _ = theta ^ n * theta := by rw [hvn]
            _ = theta ^ (n + 1) := rfl
        · cases n with
          | zero =>
            left; refine ⟨0, ?_⟩
            calc v = v * 1 := (mul_one v).symm
              _ = v * (thetaInv * theta) := by rw [thetaInv_mul]
              _ = (v * thetaInv) * theta := (mul_assoc _ _ _).symm
              _ = thetaInv * theta := by rw [hvn, pow_one]
              _ = theta ^ 0 := thetaInv_mul
          | succ n' =>
            right; refine ⟨n', ?_⟩
            calc v = v * 1 := (mul_one v).symm
              _ = v * (thetaInv * theta) := by rw [thetaInv_mul]
              _ = (v * thetaInv) * theta := (mul_assoc _ _ _).symm
              _ = (thetaInv ^ (n' + 1) * thetaInv) * theta := by rw [hvn, pow_succ]
              _ = thetaInv ^ (n' + 1) * (thetaInv * theta) := mul_assoc _ _ _
              _ = thetaInv ^ (n' + 1) := by rw [thetaInv_mul, mul_one]
      · have hle : QzV v ≤ 10 * 390625 :=
          local_min_unit_bounded hn (by omega) (by omega)
        rcases small_unit_classification hn hle with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inl ⟨1, (pow_one theta).symm⟩
        · exact Or.inl ⟨2, rfl⟩
        · exact Or.inr ⟨0, (pow_one thetaInv).symm⟩

theorem ztheta_unit_is_pow (v : ZTheta) (hn : norm v = 1) :
    (∃ n : Nat, v = theta ^ n) ∨ (∃ n : Nat, v = thetaInv ^ (n + 1)) :=
  ztheta_unit_is_pow_aux (QzV v).natAbs v rfl hn

/-! ### 2.3 Negative Powers `(θ⁻¹)^(n + 1)` Never Have `2 * b - c = 0` -/

theorem thetaInv_pow_ineq : ∀ n : Nat,
    0 ≤ (thetaInv ^ (n + 1)).b ∧
    2 * (thetaInv ^ (n + 1)).b < (thetaInv ^ (n + 1)).c ∧
    2 * (thetaInv ^ (n + 1)).c < (thetaInv ^ (n + 1)).a
  | 0 => ⟨by decide, by decide, by decide⟩
  | n + 1 => by
    rcases thetaInv_pow_ineq n with ⟨hb, hbc, hca⟩
    rw [pow_succ, mul_thetaInv_coords]
    dsimp only
    exact ⟨by omega, hca, by omega⟩

theorem thetaInv_pow_lin_ne_zero (n : Nat) : lin (thetaInv ^ (n + 1)) ≠ 0 := by
  have h := (thetaInv_pow_ineq n).2.1
  unfold lin; omega

/-! ### 2.4 Skolem's 3-Adic Method on `θ^n` (`2 * b - c = 0 ↔ n = 0`) -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_gt : ∀ a b : Nat, a < b → choose a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    simp only [choose, choose_gt a b (by omega), choose_gt a (b + 1) (by omega)]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by simp only [choose, choose_self n, choose_gt n (n + 1) (by omega)]

theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by simp only [choose, choose_one n]; omega

theorem mul_choose_succ : ∀ n j : Nat, (j + 1) * choose (n + 1) (j + 1) = (n + 1) * choose n j
  | 0, 0 => rfl
  | 0, j + 1 => by simp [choose]
  | n + 1, 0 => by simp [choose, choose_one]; omega
  | n + 1, j + 1 => by
    have ih1 := mul_choose_succ n j
    have ih2 := mul_choose_succ n (j + 1)
    have hdef : choose (n + 2) (j + 2) = choose (n + 1) (j + 1) + choose (n + 1) (j + 2) := rfl
    rw [hdef, Nat.mul_add]
    have h1 : (j + 2) * choose (n + 1) (j + 1) =
              choose (n + 1) (j + 1) + (j + 1) * choose (n + 1) (j + 1) := by grind
    have h2 : (j + 2) * choose (n + 1) (j + 2) = (n + 1) * choose n (j + 1) := ih2
    have h3 : (n + 2) * choose (n + 1) (j + 1) =
              choose (n + 1) (j + 1) + (n + 1) * choose (n + 1) (j + 1) := by grind
    have h4 : choose (n + 1) (j + 1) = choose n j + choose n (j + 1) := rfl
    rw [h1, ih1, h2, h3, h4, Nat.mul_add]; grind

def sum_range (f : Nat → ZTheta) : Nat → ZTheta
  | 0 => 0
  | n + 1 => sum_range f n + f n

theorem mul_sum_range (x : ZTheta) (f : Nat → ZTheta) :
    ∀ n : Nat, x * sum_range f n = sum_range (fun j => x * f j) n
  | 0 => by simp only [sum_range]; zt_ring
  | n + 1 => by simp only [sum_range, mul_add, mul_sum_range x f n]

def binomTerm (k j : Nat) : ZTheta :=
  scale ((choose k j : Int) * (-3 : Int) ^ j) (theta ^ j)

theorem theta_three_mul_pow (k : Nat) :
    theta ^ (3 * k) = sum_range (binomTerm k) (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : theta ^ (3 * (k + 1)) = (⟨1, -3, 0⟩ : ZTheta) * theta ^ (3 * k) := by
      rw [Nat.mul_succ, pow_add, mul_comm, theta_cube]
    rw [hstep, ih]
    have hsplit : (⟨1, -3, 0⟩ : ZTheta) = 1 + scale (-3) theta := by ext <;> decide
    rw [hsplit, add_mul, one_mul, mul_sum_range]
    have hshift : ∀ m : Nat,
        sum_range (binomTerm k) (m + 1) + sum_range (fun j => scale (-3) theta * binomTerm k j) m =
        sum_range (binomTerm (k + 1)) (m + 1) := by
      intro m; induction m with
      | zero =>
        simp only [sum_range, zero_add, add_zero, binomTerm, choose]
      | succ m ihm =>
        have hstep_m :
            sum_range (binomTerm k) (m + 2) +
            sum_range (fun j => scale (-3) theta * binomTerm k j) (m + 1) =
            (sum_range (binomTerm k) (m + 1) +
             sum_range (fun j => scale (-3) theta * binomTerm k j) m) +
            (binomTerm k (m + 1) + scale (-3) theta * binomTerm k m) := by
          simp only [sum_range]
          zt_ring
        rw [hstep_m, ihm]
        simp only [sum_range]
        congr 1
        unfold binomTerm
        rw [scale_mul_left, scale_mul_right, scale_scale, mul_comm theta (theta ^ m), ← pow_succ]
        have hpow_m : (-3 : Int) * ((choose k m : Int) * (-3 : Int) ^ m) =
                      (choose k m : Int) * (-3 : Int) ^ (m + 1) := by
          rw [Int.pow_succ]; grind
        rw [hpow_m, add_scale]
        congr 1
        have hch : (choose (k + 1) (m + 1) : Int) = (choose k m : Int) + (choose k (m + 1) : Int) := by
          simp [choose, Int.natCast_add]
        rw [hch]; grind
    have hfinal := hshift k
    have hlast : scale (-3) theta * binomTerm k k = binomTerm (k + 1) (k + 1) := by
      unfold binomTerm
      rw [scale_mul_left, scale_mul_right, scale_scale, mul_comm theta (theta ^ k), ← pow_succ]
      congr 1
      rw [choose_self k, choose_self (k + 1), Int.pow_succ]; grind
    have hsplit2 : sum_range (fun j => scale (-3) theta * binomTerm k j) (k + 1) =
                   sum_range (fun j => scale (-3) theta * binomTerm k j) k +
                   scale (-3) theta * binomTerm k k := rfl
    rw [hsplit2, ← add_assoc, hfinal, hlast]
    rfl

theorem exists_three_val : ∀ n : Nat, 0 < n → ∃ e m : Nat, n = 3 ^ e * m ∧ m % 3 ≠ 0 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos
    by_cases h3 : n % 3 = 0
    · have hlt : n / 3 < n := by omega
      have hpos' : 0 < n / 3 := by omega
      rcases ih (n / 3) hlt hpos' with ⟨e, m, heq, hm⟩
      refine ⟨e + 1, m, ?_, hm⟩
      have : n = 3 * (n / 3) := by omega
      rw [this, heq, Nat.pow_succ, Nat.mul_comm (3 ^ e) 3, Nat.mul_assoc]
    · exact ⟨0, n, by simp, h3⟩

theorem three_pow_le_imp_add1_le (v : Nat) : ∀ n : Nat, 2 ≤ n → 3 ^ v ≤ n → v + 1 ≤ n := by
  induction v with
  | zero => intro n hn _; omega
  | succ v ih =>
    intro n hn hle
    have h3v : 3 ^ v ≥ 1 := Nat.one_le_pow v 3 (by decide)
    have hv_le : 3 ^ v ≤ n / 3 := by rw [Nat.pow_succ] at hle; omega
    by_cases h2 : 2 ≤ n / 3
    · have := ih (n / 3) h2 hv_le; omega
    · have : 3 ^ v = 1 := by omega
      have : v = 0 := by
        cases v with
        | zero => rfl
        | succ v' => rw [Nat.pow_succ] at this; have := Nat.one_le_pow v' 3 (by decide); omega
      rw [this] at hle; omega

theorem three_pow_le_imp_add2_le (v : Nat) : ∀ n : Nat, 3 ≤ n → 3 ^ v ≤ n → v + 2 ≤ n := by
  induction v with
  | zero => intro n hn _; omega
  | succ v ih =>
    intro n hn hle
    have hv_le : 3 ^ v ≤ n / 3 := by rw [Nat.pow_succ] at hle; omega
    by_cases h3 : 3 ≤ n / 3
    · have := ih (n / 3) h3 hv_le; omega
    · have h1 : 3 ^ v ≤ 2 := by omega
      have hv0 : v = 0 := by
        cases v with
        | zero => rfl
        | succ v' => rw [Nat.pow_succ] at h1; have := Nat.one_le_pow v' 3 (by decide); omega
      subst hv0; rw [Nat.pow_one] at hle; omega

theorem three_val_choose_ge2 {k e j : Nat} (hk : 3 ^ e ∣ k) (hj : 2 ≤ j) :
    3 ^ (e + 2) ∣ choose k j * 3 ^ j := by
  cases k with
  | zero => simp [choose_gt 0 j (by omega)]
  | succ k' =>
    cases j with
    | zero => omega
    | succ j' =>
      have hmul := mul_choose_succ k' j'
      rcases exists_three_val (j' + 1) (by omega) with ⟨v, m, hjm, hm3⟩
      have h3v_le : 3 ^ v ≤ j' + 1 := by
        have hm1 : 1 ≤ m := by omega
        have := Nat.mul_le_mul_left (3 ^ v) hm1
        rw [Nat.mul_one, ← hjm] at this; exact this
      have hv_bound : v + 1 ≤ j' + 1 := three_pow_le_imp_add1_le v (j' + 1) hj h3v_le
      have hdiv_rhs : 3 ^ (e + (j' + 1)) ∣ (k' + 1) * choose k' j' * 3 ^ (j' + 1) := by
        rcases hk with ⟨q, hq⟩
        refine ⟨q * choose k' j', ?_⟩
        rw [hq, Nat.pow_add]; grind
      have hdiv_lhs : 3 ^ (e + (j' + 1)) ∣ (3 ^ v * m) * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) := by
        rw [← hjm, ← Nat.mul_assoc, hmul]; exact hdiv_rhs
      have hcancel_v : 3 ^ (e + (j' + 1) - v) ∣ m * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) := by
        rcases hdiv_lhs with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hpow : 3 ^ (e + (j' + 1)) = 3 ^ v * 3 ^ (e + (j' + 1) - v) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, Nat.mul_assoc, Nat.mul_assoc] at hq
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by have := Nat.one_le_pow v 3 (by decide); omega)) hq
      have hcop : ∀ d : Nat, Nat.gcd (3 ^ d) m = 1 := by
        have h3_dvd_g : ∀ n g : Nat, g ∣ 3 ^ n → 1 < g → 3 ∣ g := by
          intro n; induction n with
          | zero => intro g hd hgt; have := Nat.le_of_dvd (by decide) hd; omega
          | succ n ihn =>
            intro g hd hgt
            by_cases h3g : 3 ∣ g
            · exact h3g
            · exfalso
              have hcop_g : Nat.gcd 3 g = 1 := by
                have hle : Nat.gcd 3 g ≤ 3 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 3 g)
                have hpos : 0 < Nat.gcd 3 g := Nat.gcd_pos_of_pos_left g (by decide)
                have : Nat.gcd 3 g = 1 ∨ Nat.gcd 3 g = 2 ∨ Nat.gcd 3 g = 3 := by omega
                rcases this with h1 | h2 | h3
                · exact h1
                · have := Nat.gcd_dvd_left 3 g; rw [h2] at this; exact absurd this (by decide)
                · have := Nat.gcd_dvd_right 3 g; rw [h3] at this; exact absurd this h3g
              have hd' : g ∣ 3 ^ n := by
                rw [Nat.pow_succ] at hd
                have h1 : g ∣ g * 3 ^ n := Nat.dvd_mul_right g _
                have h2 : g ∣ Nat.gcd (g * 3 ^ n) (3 * 3 ^ n) := Nat.dvd_gcd h1 (by rwa [Nat.mul_comm])
                rw [Nat.gcd_mul_right, Nat.gcd_comm g 3, hcop_g, Nat.one_mul] at h2; exact h2
              exact h3g (ihn g hd' hgt)
        intro d
        by_cases hg : Nat.gcd (3 ^ d) m = 1
        · exact hg
        · exfalso
          have hg_pos : 0 < Nat.gcd (3 ^ d) m :=
            Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero (by have := Nat.one_le_pow d 3 (by decide); omega))
          have h3m := Nat.dvd_trans (h3_dvd_g d (Nat.gcd (3 ^ d) m) (Nat.gcd_dvd_left _ _) (by omega)) (Nat.gcd_dvd_right _ _)
          rcases h3m with ⟨c, hc⟩; omega
      have hdiv_fin : 3 ^ (e + (j' + 1) - v) ∣ choose (k' + 1) (j' + 1) * 3 ^ (j' + 1) := by
        have h1 : 3 ^ (e + (j' + 1) - v) ∣ 3 ^ (e + (j' + 1) - v) * (choose (k' + 1) (j' + 1) * 3 ^ (j' + 1)) :=
          Nat.dvd_mul_right _ _
        have h2 := Nat.dvd_gcd h1 hcancel_v
        rw [Nat.gcd_mul_right, hcop _, Nat.one_mul] at h2; exact h2
      have hge : e + 2 ≤ e + (j' + 1) - v := by
        by_cases h2 : j' + 1 = 2
        · have hv0 : v = 0 := by
            rw [h2] at h3v_le
            cases v with | zero => rfl | succ v' => rw [Nat.pow_succ] at h3v_le; have := Nat.one_le_pow v' 3 (by decide); omega
          omega
        · have := three_pow_le_imp_add2_le v (j' + 1) (by omega) h3v_le; omega
      exact Nat.dvd_trans (Nat.pow_dvd_pow 3 hge) hdiv_fin

theorem dvd_sum_range_lin_tail {d : Int} {f : Nat → ZTheta} {s : Nat}
    (h : ∀ j : Nat, s ≤ j → d ∣ lin (f j)) :
    ∀ n : Nat, s ≤ n → d ∣ (lin (sum_range f n) - lin (sum_range f s)) := by
  intro n; induction n with
  | zero =>
    intro hle; have hs0 : s = 0 := by omega
    subst hs0; exact ⟨0, by omega⟩
  | succ n ih =>
    intro hle
    by_cases hsn : s ≤ n
    · rcases ih hsn with ⟨q1, hq1⟩
      rcases h n hsn with ⟨q2, hq2⟩
      refine ⟨q1 + q2, ?_⟩
      simp only [sum_range, lin_add]
      grind
    · have hseq : s = n + 1 := by omega
      subst hseq; exact ⟨0, by omega⟩

theorem dvd_scale_lin {d k : Int} {x : ZTheta} (h : d ∣ k) : d ∣ lin (scale k x) := by
  rcases h with ⟨q, hq⟩
  refine ⟨q * lin x, ?_⟩
  rw [lin_scale, hq]; grind

theorem three_pow_nat_dvd_int {d a b : Nat} (h : 3 ^ d ∣ a * 3 ^ b) :
    ((3 ^ d : Nat) : Int) ∣ ((a : Int) * (-3 : Int) ^ b) := by
  have habs : ((a * 3 ^ b : Nat) : Int) ∣ ((a : Int) * (-3 : Int) ^ b) := by
    refine ⟨(-1 : Int) ^ b, ?_⟩
    have hneg : (-3 : Int) ^ b = (3 ^ b : Nat) * (-1 : Int) ^ b := by
      clear h
      induction b with
      | zero => simp
      | succ n ih => rw [Int.pow_succ, Nat.pow_succ, Int.natCast_mul, Int.pow_succ, ih]; grind
    rw [hneg, Int.natCast_mul]; grind
  exact Int.dvd_trans (Int.ofNat_dvd.mpr h) habs

/-- **Skolem's 3-Adic Theorem for `2 * b - c = 0` on `θ^n`**:
    for all `n : Nat`, `lin (θ^n) = 0 ↔ n = 0`. -/
theorem theta_pow_lin_eq_zero_iff (n : Nat) : lin (theta ^ n) = 0 ↔ n = 0 := by
  constructor
  · intro hlin0
    let k := n / 3
    let r := n % 3
    have hn : n = 3 * k + r := by omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with hr0 | hr1 | hr2
    · -- Case r = 0: n = 3k
      rw [hn, hr0, Nat.add_zero, theta_three_mul_pow k] at hlin0
      by_cases hk1 : 1 ≤ k
      · exfalso
        rcases exists_three_val k hk1 with ⟨e, m, hkm, hm3⟩
        have htail : ((3 ^ (e + 2) : Nat) : Int) ∣
            (lin (sum_range (binomTerm k) (k + 1)) - lin (sum_range (binomTerm k) 2)) := by
          apply dvd_sum_range_lin_tail _ (k + 1) (by omega)
          intro j hj
          unfold binomTerm
          apply dvd_scale_lin
          exact three_pow_nat_dvd_int (three_val_choose_ge2 ⟨m, hkm⟩ hj)
        have hhead : lin (sum_range (binomTerm k) 2) = -6 * (k : Int) := by
          simp only [sum_range, binomTerm, lin_add, lin_scale]
          have h0 : lin (0 : ZTheta) = 0 := by decide
          have h1 : lin (theta ^ 0) = 0 := by decide
          have h2 : lin (theta ^ 1) = 2 := by decide
          rw [h0, h1, h2, choose_one k, Int.pow_one]; grind
        rw [hlin0, hhead] at htail
        have hdiv : ((3 ^ (e + 2) : Nat) : Int) ∣ (6 * (k : Int)) := by
          rcases htail with ⟨q, hq⟩; exact ⟨q, by omega⟩
        have hdiv_nat : 3 ^ (e + 2) ∣ 6 * k := Int.ofNat_dvd.mp hdiv
        rw [hkm] at hdiv_nat
        have h6 : 6 * (3 ^ e * m) = 3 ^ (e + 1) * (2 * m) := by rw [Nat.pow_succ]; grind
        rw [h6] at hdiv_nat
        rcases hdiv_nat with ⟨q, hq⟩
        have hpow_split : 3 ^ (e + 2) = 3 ^ (e + 1) * 3 := Nat.pow_succ 3 (e + 1)
        rw [hpow_split, Nat.mul_assoc] at hq
        have h3m : 2 * m = 3 * q :=
          Nat.eq_of_mul_eq_mul_left
            (Nat.pos_of_ne_zero (by have := Nat.one_le_pow (e + 1) 3 (by decide); omega)) hq
        omega
      · omega
    · -- Case r = 1: n = 3k + 1 → lin ≡ 2 (mod 3), impossible!
      exfalso
      rw [hn, hr1, pow_add, pow_one, mul_comm, theta_three_mul_pow k, mul_sum_range] at hlin0
      have htail : (3 : Int) ∣
          (lin (sum_range (fun j => theta * binomTerm k j) (k + 1)) -
           lin (sum_range (fun j => theta * binomTerm k j) 1)) := by
        apply dvd_sum_range_lin_tail _ (k + 1) (by omega)
        intro j hj
        have hscale : theta * binomTerm k j =
            scale ((choose k j : Int) * (-3 : Int) ^ j) (theta * theta ^ j) := by
          unfold binomTerm; exact scale_mul_right _ _ _
        rw [hscale]
        apply dvd_scale_lin
        cases j with
        | zero => omega
        | succ j' =>
          refine ⟨-(choose k (j' + 1) : Int) * (-3 : Int) ^ j', ?_⟩
          rw [Int.pow_succ]; grind
      have hhead : lin (sum_range (fun j => theta * binomTerm k j) 1) = 2 := by
        simp only [sum_range, binomTerm, zero_add]
        rw [scale_mul_right, lin_scale]
        have h1 : lin (theta * theta ^ 0) = 2 := by decide
        rw [h1]; simp [choose]
      rw [hlin0, hhead] at htail
      rcases htail with ⟨q, hq⟩; omega
    · -- Case r = 2: n = 3k + 2 → lin ≡ -1 (mod 3), impossible!
      exfalso
      rw [hn, hr2, pow_add, mul_comm, theta_three_mul_pow k, mul_sum_range] at hlin0
      have htail : (3 : Int) ∣
          (lin (sum_range (fun j => theta ^ 2 * binomTerm k j) (k + 1)) -
           lin (sum_range (fun j => theta ^ 2 * binomTerm k j) 1)) := by
        apply dvd_sum_range_lin_tail _ (k + 1) (by omega)
        intro j hj
        have hscale : theta ^ 2 * binomTerm k j =
            scale ((choose k j : Int) * (-3 : Int) ^ j) (theta ^ 2 * theta ^ j) := by
          unfold binomTerm; exact scale_mul_right _ _ _
        rw [hscale]
        apply dvd_scale_lin
        cases j with
        | zero => omega
        | succ j' =>
          refine ⟨-(choose k (j' + 1) : Int) * (-3 : Int) ^ j', ?_⟩
          rw [Int.pow_succ]; grind
      have hhead : lin (sum_range (fun j => theta ^ 2 * binomTerm k j) 1) = -1 := by
        simp only [sum_range, binomTerm, zero_add]
        rw [scale_mul_right, lin_scale]
        have h1 : lin (theta ^ 2 * theta ^ 0) = -1 := by decide
        rw [h1]; simp [choose]
      rw [hlin0, hhead] at htail
      rcases htail with ⟨q, hq⟩; omega
  · rintro rfl; decide

end ZTheta

/-! ============================================================================
    PART 3: Complete Solution of the Thue Equation and `Q_5(z) = v^3`
    ============================================================================ -/

/-- **Unique Solution of the Entry 039 Cubic Thue Equation**:
    `-A^3 + 6 A^2 B + 3 A B^2 + 3 B^3 = 1 ↔ A = -1 ∧ B = 0`. -/
theorem thue_Q5_unique_solution (A B : Int) :
    -A ^ 3 + 6 * A ^ 2 * B + 3 * A * B ^ 2 + 3 * B ^ 3 = 1 ↔ A = -1 ∧ B = 0 := by
  constructor
  · intro heq
    let v : ZTheta := ⟨-A + 6 * B, B, 2 * B⟩
    have hn : ZTheta.norm v = 1 := by
      dsimp only [v]; unfold ZTheta.norm
      simp only [Int.pow_succ, Int.pow_zero] at heq
      grind
    have hlin : ZTheta.lin v = 0 := by
      show 2 * B - 2 * B = 0; omega
    rcases ZTheta.ztheta_unit_is_pow v hn with ⟨n, hvn⟩ | ⟨n, hvn⟩
    · have hlin0 : ZTheta.lin (ZTheta.theta ^ n) = 0 := by rw [← hvn]; exact hlin
      have hn0 : n = 0 := (ZTheta.theta_pow_lin_eq_zero_iff n).mp hlin0
      subst hn0
      have ha : -A + 6 * B = 1 := congrArg ZTheta.a hvn
      have hb : B = 0 := congrArg ZTheta.b hvn
      omega
    · exfalso
      have hlin0 : ZTheta.lin (ZTheta.thetaInv ^ (n + 1)) = 0 := by rw [← hvn]; exact hlin
      exact ZTheta.thetaInv_pow_lin_ne_zero n hlin0
  · rintro ⟨rfl, rfl⟩; decide

/-- **Complete Unconditional Solution of `Q_5(z) = v^3`**:
    for EVERY pair of integers `z, v`, `2000 * z ^ 4 - 100 * z ^ 2 + 1 = v ^ 3` implies `z = 0`. -/
theorem Q5_cube_implies_z_zero {z v : Int} (heq : 2000 * z ^ 4 - 100 * z ^ 2 + 1 = v ^ 3) :
    z = 0 := by
  rcases ZPhi.Q5_cube_implies_thue heq with ⟨A, B, hthue, hz⟩
  rcases (thue_Q5_unique_solution A B).mp hthue with ⟨rfl, rfl⟩
  have hz2 : z ^ 2 = 0 := by omega
  have hnat : z.natAbs * z.natAbs = 0 := by
    have hcast : ((z.natAbs * z.natAbs : Nat) : Int) = z ^ 2 := by
      rw [Int.pow_succ, Int.pow_one]; exact Int.natAbs_mul_self
    omega
  rcases Nat.mul_eq_zero.mp hnat with h0 | h0 <;> exact Int.natAbs_eq_zero.mp h0

/-- **Unconditional Non-Existence for Nonzero `z`**:
    for EVERY nonzero integer `z`, `2000 * z ^ 4 - 100 * z ^ 2 + 1 ≠ v ^ 3`. -/
theorem Q5_cube_no_nonzero_z {z v : Int} (hz : z ≠ 0) :
    2000 * z ^ 4 - 100 * z ^ 2 + 1 ≠ v ^ 3 :=
  fun heq => hz (Q5_cube_implies_z_zero heq)


end Q5CubicThueComplete


/-! ### Entry 045 glue: the unified 5-branch cofactor theorem -/

namespace W5EndToEnd

def chebT5 (y : Int) : Int := 16 * y ^ 5 - 20 * y ^ 3 + 5 * y

def chebW5 (y : Int) : Int := 16 * y ^ 4 - 20 * y ^ 2 + 5

def chebW5Div5 (z : Int) : Int := 2000 * z ^ 4 - 100 * z ^ 2 + 1

theorem chebT5_eq_mul_chebW5 (y : Int) : chebT5 y = y * chebW5 y := by
  unfold chebT5 chebW5
  simp [Int.pow_succ, Int.pow_zero]
  grind

/-- The `5 ∣ y` branch factorisation `T_5(5 z) = 25 z Q_5(z)`. -/
theorem chebT5_dvd5 (z : Int) : chebT5 (5 * z) = 25 * z * chebW5Div5 z := by
  unfold chebT5 chebW5Div5
  simp [Int.pow_succ, Int.pow_zero]
  grind

/-- **Branch `5 ∤ y` (Entries 035 + 038)**: for even `y` with `5 ∤ y`, `W_5(y)` is not a cube. -/
theorem W5_cube_no_sol_of_not_dvd5 {y v : Int} (hy_even : 2 ∣ y)
    (h5 : ¬ (5 : Int) ∣ y) (heq : chebW5 y = v ^ 3) : False := by
  have heq' : 16 * y ^ 4 - 20 * y ^ 2 + 5 = v ^ 3 := by
    simpa [chebW5] using heq
  rcases ZPhiW5CubicReduction.ZPhi.W5_cube_implies_thue h5 heq' with ⟨A, B, hthue, hsys⟩
  exact W5CubicThueComplete.ZTheta.W5_thue_no_even_y hy_even hthue hsys

/-- Powers modulo 5 only depend on the residue of the base. -/
private theorem pow_emod_five (v : Int) : ∀ n : Nat, v ^ n % 5 = (v % 5) ^ n % 5 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, Int.mul_emod, ih, Int.emod_emod,
      ← Int.mul_emod]

/-- **Direct 5-adic exclusion**: for every `y` with `5 ∣ y`, `W_5(y)` itself is not a cube. -/
theorem W5_cube_no_sol_of_dvd5 {y v : Int} (h5 : (5 : Int) ∣ y)
    (heq : chebW5 y = v ^ 3) : False := by
  rcases h5 with ⟨z, rfl⟩
  have hfactor : chebW5 (5 * z) = 5 * chebW5Div5 z := by
    unfold chebW5 chebW5Div5
    simp [Int.pow_succ, Int.pow_zero]
    grind
  have h5v3 : (5 : Int) ∣ v ^ 3 := by
    refine ⟨chebW5Div5 z, ?_⟩
    rw [← heq, hfactor]
  have hv5 : (5 : Int) ∣ v := by
    have hmod : v ^ 3 % 5 = 0 := Int.emod_eq_zero_of_dvd h5v3
    have hpow : v ^ 3 % 5 = (v % 5) ^ 3 % 5 := pow_emod_five v 3
    rw [hpow] at hmod
    have hr0 : 0 ≤ v % 5 := Int.emod_nonneg v (by decide)
    have hr5 : v % 5 < 5 := Int.emod_lt_of_pos v (by decide)
    have hr : v % 5 = 0 ∨ v % 5 = 1 ∨ v % 5 = 2 ∨ v % 5 = 3 ∨ v % 5 = 4 := by omega
    rcases hr with h | h | h | h | h
    · exact Int.dvd_of_emod_eq_zero h
    · exfalso; rw [h] at hmod; exact absurd hmod (by decide)
    · exfalso; rw [h] at hmod; exact absurd hmod (by decide)
    · exfalso; rw [h] at hmod; exact absurd hmod (by decide)
    · exfalso; rw [h] at hmod; exact absurd hmod (by decide)
  rcases hv5 with ⟨w, rfl⟩
  have hEq : 5 * chebW5Div5 z = (5 * w) ^ 3 := by
    rw [← hfactor, heq]
  have hCube : (5 * w) ^ 3 = 125 * w ^ 3 := by
    simp [Int.pow_succ, Int.pow_zero]
    grind
  have hQeq : chebW5Div5 z = 25 * w ^ 3 := by
    rw [hCube] at hEq
    omega
  have hQ25 : chebW5Div5 z % 25 = 1 := by
    unfold chebW5Div5
    have h : 2000 * z ^ 4 - 100 * z ^ 2 + 1 = 25 * (80 * z ^ 4 - 4 * z ^ 2) + 1 := by
      simp [Int.pow_succ, Int.pow_zero]
      grind
    rw [h, Int.mul_add_emod_self_left]
    decide
  have hQmod0 : chebW5Div5 z % 25 = 0 := Int.emod_eq_zero_of_dvd ⟨w ^ 3, hQeq⟩
  omega

/-- **Branch `5 ∣ y` (Entry 039)**: the coprime cofactor `Q_5(z)` is never a cube for `z ≠ 0`. -/
theorem Q5_cube_no_sol_of_ne_zero {z v : Int} (hz : z ≠ 0)
    (heq : chebW5Div5 z = v ^ 3) : False := by
  have heq' : 2000 * z ^ 4 - 100 * z ^ 2 + 1 = v ^ 3 := by
    simpa [chebW5Div5] using heq
  exact hz (Q5CubicThueComplete.Q5_cube_implies_z_zero heq')

/-- The branch-wise 5-cofactor: `W_5(y)` if `5 ∤ y`, and `Q_5(y / 5)` if `5 ∣ y`. -/
def W5Cofactor (y : Int) : Int :=
  if (5 : Int) ∣ y then chebW5Div5 (y / 5) else chebW5 y

/-- **Top theorem (Entry 045)**: for every nonzero even integer `y`, the branch-wise
    5-cofactor of `T_5(y)` is never a cube. -/
theorem T5_cofactor_no_cube {y v : Int} (hy_even : 2 ∣ y) (hy0 : y ≠ 0) :
    (¬ (5 : Int) ∣ y → chebW5 y ≠ v ^ 3) ∧
      ((5 : Int) ∣ y → chebW5Div5 (y / 5) ≠ v ^ 3) := by
  constructor
  · intro h5 heq
    exact W5_cube_no_sol_of_not_dvd5 hy_even h5 heq
  · intro h5 heq
    have hz0 : y / 5 ≠ 0 := by
      intro hz
      have hmod : y % 5 = 0 := Int.emod_eq_zero_of_dvd h5
      have hdiv := Int.emod_add_mul_ediv y 5
      rw [hmod] at hdiv
      rw [hz] at hdiv
      omega
    exact Q5_cube_no_sol_of_ne_zero hz0 heq

/-- **Top theorem (Entry 045, piecewise form)**: for every nonzero even integer `y`,
    `W5Cofactor y` is not a cube. -/
theorem W5Cofactor_no_cube {y v : Int} (hy_even : 2 ∣ y) (hy0 : y ≠ 0) :
    W5Cofactor y ≠ v ^ 3 := by
  intro heq
  unfold W5Cofactor at heq
  by_cases h5 : (5 : Int) ∣ y
  · rw [ite_eq_left h5] at heq
    have hz0 : y / 5 ≠ 0 := by
      intro hz
      have hmod : y % 5 = 0 := Int.emod_eq_zero_of_dvd h5
      have hdiv := Int.emod_add_mul_ediv y 5
      rw [hmod] at hdiv
      rw [hz] at hdiv
      omega
    exact Q5_cube_no_sol_of_ne_zero hz0 heq
  · rw [ite_eq_right h5] at heq
    exact W5_cube_no_sol_of_not_dvd5 hy_even h5 heq


end W5EndToEnd

/- ==================== embedded: lean\pure\ChebyshevCubicExclusion.lean ==================== -/
/-
  Entry 024: Second Supplement to Quadratic Reciprocity, Cubic Exclusion for
  W_3(a_0) = 4 a_0^2 - 3 (Even a_0), and Chebyshev Composition Law
  Zero-dependency pure Lean 4 (no Mathlib, no sorry, standard axioms only).

  Independently formalizes and extends the cubic trace obstruction
  (cf. ProofMesh `L-erdos-p364` node `p364_third_trace_cube_exclusion`)
  using a completely self-contained proof of Fermat's Little Theorem and
  Gauss's Lemma for `a = 2` from Lean 4 Core alone.

  Main theorems:
  1. `fermat_little_nat`: For prime `p` and `¬ p ∣ a`, `a^(p - 1) % p = 1`.
  2. `two_qr_mod_eight`: For odd prime `p` and `x : Int` with `(p : Int) ∣ 2 * x^2 - 1`,
       `p % 8 = 1 ∨ p % 8 = 7`.
  3. `odd_dvd_two_sq_sub_one_mod8`: Every odd positive `m : Nat` dividing `2 * x^2 - 1`
       satisfies `m % 8 = 1 ∨ m % 8 = 7`.
  4. `four_sq_ne_cube_add_three`: For all `x y : Int` with `2 ∣ x`,
       `4 * x^2 ≠ y^3 + 3`.
  5. `chebW_three_not_square_even`, `chebW_three_not_cube_even`,
     `chebW_three_not_pow_two_or_three_even`:
       For even `a_0`, `W_3(a_0) = 4 * a_0^2 - 3` is never a square or a cube
       (nor any `n`-th power with `2 ∣ n` or `3 ∣ n`).
  6. `chebT_mul_compose`: `chebT (m * n) a = chebT n (chebT m a)` for all `m n : Nat`.
-/

namespace ChebyshevCubicExclusion

theorem int_sq (z : Int) : z ^ 2 = z * z := by
  simp [Int.pow_succ, Int.pow_zero]

theorem int_cube (z : Int) : z ^ 3 = z * z * z := by
  simp [Int.pow_succ, Int.pow_zero]

/-! ### 1. Elementary Primality and Coprimality -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem dvd_mul_of_coprime_aux {a b c : Nat} (hcop : Nat.gcd a b = 1) (h : a ∣ b * c) : a ∣ c := by
  have hg : Nat.gcd (a * c) (b * c) = Nat.gcd a b * c := Nat.gcd_mul_right a c b
  rw [hcop, Nat.one_mul] at hg
  have h1 : a ∣ a * c := Nat.dvd_mul_right a c
  have h2 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd h1 h
  rwa [hg] at h2

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    rcases hp.2 _ hg with h1 | hp_eq
    · exact dvd_mul_of_coprime_aux h1 h
    · exfalso
      have : p ∣ a := by rw [← hp_eq]; exact Nat.gcd_dvd_right p a
      exact ha this

theorem prime_coprime_of_lt {p a : Nat} (hp : IsPrime p) (ha0 : 0 < a) (hap : a < p) :
    Nat.gcd p a = 1 := by
  have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hg with h1 | hp_eq
  · exact h1
  · exfalso
    have hpa : p ∣ a := by rw [← hp_eq]; exact Nat.gcd_dvd_right p a
    have hle : p ≤ a := Nat.le_of_dvd ha0 hpa
    omega

theorem exists_prime_factor : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · unfold IsPrime at hp
      have hnot : ¬ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n := by
        intro hall; exact hp ⟨hn, hall⟩
      have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        by_cases h : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
        · exact h
        · exfalso
          apply hnot
          intro d hd
          by_cases h1 : d = 1
          · exact Or.inl h1
          · by_cases h2 : d = n
            · exact Or.inr h2
            · exact False.elim (h ⟨d, hd, h1, h2⟩)
      rcases hex with ⟨d, hd, hd1, hdn⟩
      have hd0 : 0 < d := by
        cases d with
        | zero =>
          rcases hd with ⟨k, hk⟩
          omega
        | succ _ => exact Nat.succ_pos _
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hd
      have hd2 : 2 ≤ d := by omega
      have hdlt : d < n := by omega
      rcases ih d hdlt hd2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hd⟩

/-! ### 2. Modular Products and Fermat's Little Theorem -/

/-- Product of `f 1 * f 2 * ... * f k`. -/
def prod1 (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prod1 f k * f (k + 1)

theorem prod1_mod_congr (p : Nat) (f g : Nat → Nat) :
    ∀ k : Nat, (∀ i, 1 ≤ i → i ≤ k → f i % p = g i % p) →
      prod1 f k % p = prod1 g k % p
  | 0, _ => rfl
  | k + 1, h => by
    simp only [prod1]
    have ih := prod1_mod_congr p f g k (fun i hi1 hik => h i hi1 (by omega))
    have hk := h (k + 1) (by omega) (Nat.le_refl _)
    rw [Nat.mul_mod, ih, hk, ← Nat.mul_mod]

theorem prod1_mul_const (a : Nat) :
    ∀ k : Nat, prod1 (fun i => a * i) k = a ^ k * prod1 id k
  | 0 => by simp [prod1]
  | k + 1 => by
    simp only [prod1, id]
    rw [prod1_mul_const a k]
    have hpow : a ^ (k + 1) = a ^ k * a := Nat.pow_succ a k
    rw [hpow]
    rw [Nat.mul_assoc (a ^ k) (prod1 id k) (a * (k + 1))]
    rw [Nat.mul_left_comm (prod1 id k) a (k + 1)]
    rw [← Nat.mul_assoc (a ^ k) a (prod1 id k * (k + 1))]

theorem prod1_id_coprime {p : Nat} (hp : IsPrime p) :
    ∀ k : Nat, k < p → Nat.gcd p (prod1 id k) = 1
  | 0, _ => by simp [prod1]
  | k + 1, hk => by
    simp only [prod1, id]
    have ih := prod1_id_coprime hp k (by omega)
    have hcop_k1 : Nat.gcd p (k + 1) = 1 := prime_coprime_of_lt hp (Nat.succ_pos k) hk
    have hdvd : Nat.gcd p (prod1 id k * (k + 1)) ∣ p := Nat.gcd_dvd_left _ _
    rcases hp.2 _ hdvd with h1 | hp_eq
    · exact h1
    · exfalso
      have hp_mul : p ∣ prod1 id k * (k + 1) := by
        rw [← hp_eq]; exact Nat.gcd_dvd_right _ _
      rcases prime_dvd_mul hp hp_mul with hA | hB
      · have : p ∣ Nat.gcd p (prod1 id k) := Nat.dvd_gcd (Nat.dvd_refl p) hA
        rw [ih] at this
        have := Nat.le_of_dvd (by omega) this
        have := hp.1; omega
      · have : p ∣ Nat.gcd p (k + 1) := Nat.dvd_gcd (Nat.dvd_refl p) hB
        rw [hcop_k1] at this
        have := Nat.le_of_dvd (by omega) this
        have := hp.1; omega

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

theorem listProd_append (l1 l2 : List Nat) :
    listProd (l1 ++ l2) = listProd l1 * listProd l2 := by
  induction l1 with
  | nil => simp [listProd]
  | cons x xs ih => simp [listProd, ih, Nat.mul_assoc]

theorem listProd_erase {x : Nat} : ∀ l : List Nat, x ∈ l →
    listProd l = x * listProd (l.erase x)
  | [], h => by cases h
  | y :: ys, h => by
    by_cases hxy : y = x
    · subst hxy
      simp [listProd, List.erase]
    · have hmem : x ∈ ys := by
        cases h with
        | head => exact absurd rfl hxy
        | tail _ hm => exact hm
      have hne : (y == x) = false := beq_false_of_ne hxy
      simp only [List.erase, hne, listProd]
      rw [listProd_erase ys hmem, Nat.mul_left_comm]

theorem length_erase_of_mem {α : Type} [BEq α] [LawfulBEq α] {x : α} :
    ∀ l : List α, x ∈ l → (l.erase x).length + 1 = l.length
  | [], h => by cases h
  | y :: ys, h => by
    by_cases hxy : y = x
    · subst hxy; simp [List.erase]
    · have hmem : x ∈ ys := by
        cases h with
        | head => exact absurd rfl hxy
        | tail _ hm => exact hm
      have hne : (y == x) = false := beq_false_of_ne hxy
      simp only [List.erase, hne, List.length]
      have ih := length_erase_of_mem ys hmem
      omega

theorem mem_of_mem_erase {α : Type} [BEq α] [LawfulBEq α] {x y : α} :
    ∀ l : List α, y ∈ l.erase x → y ∈ l
  | [], h => by simp [List.erase] at h
  | z :: zs, h => by
    by_cases hzx : z = x
    · subst hzx
      simp [List.erase] at h
      exact List.Mem.tail _ h
    · have hne : (z == x) = false := beq_false_of_ne hzx
      simp only [List.erase, hne] at h
      cases h with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (mem_of_mem_erase zs hm)

theorem mem_erase_of_ne {α : Type} [BEq α] [LawfulBEq α] {x y : α} (hne : y ≠ x) :
    ∀ l : List α, y ∈ l → y ∈ l.erase x
  | [], h => by cases h
  | z :: zs, h => by
    by_cases hzx : z = x
    · subst hzx
      simp only [List.erase, beq_self_eq_true]
      cases h with
      | head => exact absurd rfl hne
      | tail _ hm => exact hm
    · have hzf : (z == x) = false := beq_false_of_ne hzx
      simp only [List.erase, hzf]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (mem_erase_of_ne hne zs hm)

inductive NoDup : List Nat → Prop
  | nil : NoDup []
  | cons {x : Nat} {xs : List Nat} : x ∉ xs → NoDup xs → NoDup (x :: xs)

theorem noDup_erase {x : Nat} : ∀ {l : List Nat}, NoDup l → NoDup (l.erase x)
  | [], .nil => .nil
  | y :: ys, .cons hny hnd => by
    by_cases hyx : y = x
    · subst hyx; simp [List.erase]; exact hnd
    · have hne : (y == x) = false := beq_false_of_ne hyx
      simp only [List.erase, hne]
      exact .cons (fun hm => hny (mem_of_mem_erase ys hm)) (noDup_erase hnd)

theorem listProd_eq_of_perm : ∀ (l1 l2 : List Nat),
    NoDup l1 → NoDup l2 → (∀ x, x ∈ l1 → x ∈ l2) → l1.length = l2.length →
    listProd l1 = listProd l2
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | x :: xs, l2, .cons hnx hnd1, hnd2, hsub, hlen => by
    have hx2 : x ∈ l2 := hsub x (List.Mem.head _)
    rw [listProd_erase l2 hx2]
    simp only [listProd]
    congr 1
    apply listProd_eq_of_perm xs (l2.erase x) hnd1 (noDup_erase hnd2)
    · intro y hy
      have hyne : y ≠ x := fun heq => hnx (heq ▸ hy)
      exact mem_erase_of_ne hyne l2 (hsub y (List.Mem.tail _ hy))
    · have hl := length_erase_of_mem l2 hx2
      simp only [List.length] at hlen
      omega

def range1 : Nat → List Nat
  | 0 => []
  | k + 1 => range1 k ++ [k + 1]

theorem listProd_range1 : ∀ k : Nat, listProd (range1 k) = prod1 id k
  | 0 => rfl
  | k + 1 => by
    simp only [range1, prod1, id, listProd_append, listProd, Nat.mul_one]
    rw [listProd_range1 k]

theorem length_range1 : ∀ k : Nat, (range1 k).length = k
  | 0 => rfl
  | k + 1 => by simp [range1, length_range1 k]

theorem mem_range1_iff {x : Nat} : ∀ k : Nat, x ∈ range1 k ↔ 1 ≤ x ∧ x ≤ k
  | 0 => by
    simp only [range1, List.not_mem_nil, false_iff]
    omega
  | k + 1 => by
    simp only [range1, List.mem_append, List.mem_singleton, mem_range1_iff k]
    constructor
    · rintro (⟨h1, h2⟩ | rfl) <;> omega
    · intro ⟨h1, h2⟩
      by_cases h : x = k + 1
      · exact Or.inr h
      · exact Or.inl ⟨h1, by omega⟩

theorem noDup_append_singleton {x : Nat} {l : List Nat} (hnd : NoDup l) (hx : x ∉ l) :
    NoDup (l ++ [x]) := by
  induction l with
  | nil => exact .cons List.not_mem_nil .nil
  | cons y ys ih =>
    cases hnd with
    | cons hny hnd' =>
      apply NoDup.cons
      · intro hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact hny h1
        · exact hx (List.mem_singleton.mp h2 ▸ List.Mem.head _)
      · exact ih hnd' (fun hm => hx (List.Mem.tail _ hm))

theorem noDup_range1 : ∀ k : Nat, NoDup (range1 k)
  | 0 => .nil
  | k + 1 =>
    noDup_append_singleton (noDup_range1 k) (by
      rw [mem_range1_iff k]; omega)

theorem listProd_map_range1 (f : Nat → Nat) :
    ∀ k : Nat, listProd ((range1 k).map f) = prod1 f k
  | 0 => rfl
  | k + 1 => by
    simp only [range1, List.map_append, List.map, listProd_append, listProd, Nat.mul_one, prod1]
    rw [listProd_map_range1 f k]

theorem noDup_map_of_inj {f : Nat → Nat} :
    ∀ {l : List Nat}, NoDup l → (∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) → NoDup (l.map f)
  | [], .nil, _ => .nil
  | x :: xs, .cons hnx hnd, hinj => by
    apply NoDup.cons
    · intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨y, hy, hfy⟩
      have heq := hinj y x (List.Mem.tail _ hy) (List.Mem.head _) hfy
      exact hnx (heq ▸ hy)
    · exact noDup_map_of_inj hnd (fun a b ha hb => hinj a b (List.Mem.tail _ ha) (List.Mem.tail _ hb))

theorem cancel_coprime_mod {p c A B : Nat} (hcop : Nat.gcd p c = 1)
    (h : (A * c) % p = (B * c) % p) : A % p = B % p := by
  have hmod : ((A % p) * c) % p = ((B % p) * c) % p := by
    have hA : ((A % p) * c) % p = (A * c) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hB : ((B % p) * c) % p = (B * c) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hA, hB, h]
  by_cases hle : B % p ≤ A % p
  · have hd : p ∣ ((A % p - B % p) * c) := by
      have hsub : (A % p - B % p) * c = (A % p) * c - (B % p) * c := Nat.sub_mul _ _ _
      rw [hsub]
      have hle2 : (B % p) * c ≤ (A % p) * c := Nat.mul_le_mul_right c hle
      have : ((A % p) * c - (B % p) * c) % p = 0 := by
        have h1 := Nat.div_add_mod ((A % p) * c) p
        have h2 := Nat.div_add_mod ((B % p) * c) p
        rw [hmod] at h1
        have hdiff : (A % p) * c - (B % p) * c = p * (((A % p) * c) / p - ((B % p) * c) / p) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    have hd2 : p ∣ (A % p - B % p) := by
      rw [Nat.mul_comm] at hd
      exact dvd_mul_of_coprime_aux hcop hd
    by_cases hp0 : p = 0
    · subst hp0; simp at hmod; omega
    · have hlt : A % p - B % p < p := by
        have := Nat.mod_lt A (Nat.pos_of_ne_zero hp0); omega
      rcases hd2 with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' =>
        have : p * (k' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos k')
        omega
  · have hle' : A % p ≤ B % p := by omega
    have hd : p ∣ ((B % p - A % p) * c) := by
      have hsub : (B % p - A % p) * c = (B % p) * c - (A % p) * c := Nat.sub_mul _ _ _
      rw [hsub]
      have hle2 : (A % p) * c ≤ (B % p) * c := Nat.mul_le_mul_right c hle'
      have : ((B % p) * c - (A % p) * c) % p = 0 := by
        have h1 := Nat.div_add_mod ((A % p) * c) p
        have h2 := Nat.div_add_mod ((B % p) * c) p
        rw [hmod] at h1
        have hdiff : (B % p) * c - (A % p) * c = p * (((B % p) * c) / p - ((A % p) * c) / p) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    have hd2 : p ∣ (B % p - A % p) := by
      rw [Nat.mul_comm] at hd
      exact dvd_mul_of_coprime_aux hcop hd
    by_cases hp0 : p = 0
    · subst hp0; simp at hmod; omega
    · have hlt : B % p - A % p < p := by
        have := Nat.mod_lt B (Nat.pos_of_ne_zero hp0); omega
      rcases hd2 with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' =>
        have : p * (k' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos k')
        omega

/-- Fermat's Little Theorem from scratch. -/
theorem fermat_little_nat {p a : Nat} (hp : IsPrime p) (hndvd : ¬ p ∣ a) :
    a ^ (p - 1) % p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hcop_a : Nat.gcd p a = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | heq
    · exact h1
    · exfalso; exact hndvd (by rw [← heq]; exact Nat.gcd_dvd_right p a)
  let f : Nat → Nat := fun i => (a * i) % p
  have hperm : listProd ((range1 (p - 1)).map f) = listProd (range1 (p - 1)) := by
    apply listProd_eq_of_perm
    · apply noDup_map_of_inj (noDup_range1 (p - 1))
      intro x y hx hy hfx
      rw [mem_range1_iff] at hx hy
      have hmul : (x * a) % p = (y * a) % p := by
        simp only [f] at hfx; rwa [Nat.mul_comm x a, Nat.mul_comm y a]
      have hxy := cancel_coprime_mod hcop_a hmul
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hxy
      exact hxy
    · exact noDup_range1 (p - 1)
    · intro z hz
      rw [List.mem_map] at hz
      rcases hz with ⟨i, hi, rfl⟩
      rw [mem_range1_iff] at hi ⊢
      have hlt : f i < p := Nat.mod_lt _ (by omega)
      have hpos : 0 < f i := by
        by_cases h0 : (a * i) % p = 0
        · exfalso
          have hpd : p ∣ a * i := Nat.dvd_of_mod_eq_zero h0
          rcases prime_dvd_mul hp hpd with ha | hi'
          · exact hndvd ha
          · have := Nat.le_of_dvd (by omega) hi'; omega
        · show 0 < (a * i) % p; omega
      omega
    · simp [length_range1]
  rw [listProd_map_range1, listProd_range1] at hperm
  have hcongr : prod1 (fun i => a * i) (p - 1) % p = prod1 f (p - 1) % p := by
    apply prod1_mod_congr
    intro i _ _
    simp [f]
  rw [hperm, prod1_mul_const] at hcongr
  have h1 : (a ^ (p - 1) * prod1 id (p - 1)) % p = (1 * prod1 id (p - 1)) % p := by
    rw [Nat.one_mul]; exact hcongr
  have hcop_fact : Nat.gcd p (prod1 id (p - 1)) = 1 :=
    prod1_id_coprime hp (p - 1) (by omega)
  have hres := cancel_coprime_mod hcop_fact h1
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1mod] at hres
  exact hres

/-! ### 3. Gauss's Lemma for `a = 2` and Second Supplement to Quadratic Reciprocity -/

def gauss2Map (p : Nat) (i : Nat) : Nat :=
  if 2 * i ≤ p / 2 then 2 * i else p - 2 * i

theorem gauss2_perm_prod {p : Nat} (hp2 : 3 ≤ p) (hodd : p % 2 = 1) :
    prod1 (gauss2Map p) ((p - 1) / 2) = prod1 id ((p - 1) / 2) := by
  let h := (p - 1) / 2
  have hh : 2 * h + 1 = p := by omega
  have hperm : listProd ((range1 h).map (gauss2Map p)) = listProd (range1 h) := by
    apply listProd_eq_of_perm
    · apply noDup_map_of_inj (noDup_range1 h)
      intro x y hx hy hxy
      rw [mem_range1_iff] at hx hy
      unfold gauss2Map at hxy
      split at hxy <;> split at hxy <;> omega
    · exact noDup_range1 h
    · intro z hz
      rw [List.mem_map] at hz
      rcases hz with ⟨i, hi, rfl⟩
      rw [mem_range1_iff] at hi ⊢
      unfold gauss2Map
      split <;> omega
    · simp [length_range1]
  rw [listProd_map_range1, listProd_range1] at hperm
  exact hperm

def prod1Int (f : Nat → Int) : Nat → Int
  | 0 => 1
  | k + 1 => prod1Int f k * f (k + 1)

theorem prod1Int_ofNat (f : Nat → Nat) :
    ∀ k : Nat, prod1Int (fun i => (f i : Int)) k = (prod1 f k : Int)
  | 0 => rfl
  | k + 1 => by
    simp only [prod1Int, prod1, Int.natCast_mul]
    rw [prod1Int_ofNat f k]

theorem prod1Int_neg_count (p : Nat) :
    ∀ k : Nat, 2 * k ≤ p →
      let c := if k ≤ p / 4 then 0 else k - p / 4
      (p : Int) ∣ (prod1Int (fun i => ((2 * i : Nat) : Int)) k -
                   ((-1 : Int) ^ c) * prod1Int (fun i => (gauss2Map p i : Int)) k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [prod1Int]
  | succ k ih =>
    intro h2k_le
    have ih' := ih (by omega)
    dsimp only at ih' ⊢
    simp only [prod1Int]
    by_cases hle : k + 1 ≤ p / 4
    · have hle_k : k ≤ p / 4 := by omega
      simp only [hle, hle_k, ite_true] at ih' ⊢
      have hg : gauss2Map p (k + 1) = 2 * (k + 1) := by
        unfold gauss2Map; split <;> omega
      rw [hg]
      simp only [Int.pow_zero, Int.one_mul] at ih' ⊢
      rcases ih' with ⟨m, hm⟩
      refine ⟨m * ((2 * (k + 1) : Nat) : Int), ?_⟩
      have hfactor :
          prod1Int (fun i => ((2 * i : Nat) : Int)) k * ((2 * (k + 1) : Nat) : Int) -
          prod1Int (fun i => (gauss2Map p i : Int)) k * ((2 * (k + 1) : Nat) : Int) =
          (prod1Int (fun i => ((2 * i : Nat) : Int)) k -
           prod1Int (fun i => (gauss2Map p i : Int)) k) * ((2 * (k + 1) : Nat) : Int) := by
        rw [Int.sub_mul]
      rw [hfactor, hm, Int.mul_assoc]
    · have h2k_gt : ¬ (2 * (k + 1) ≤ p / 2) := by omega
      have hg : gauss2Map p (k + 1) = p - 2 * (k + 1) := by
        unfold gauss2Map; simp [h2k_gt]
      have hc_eq : (if k + 1 ≤ p / 4 then 0 else k + 1 - p / 4) =
                   (if k ≤ p / 4 then 0 else k - p / 4) + 1 := by
        by_cases hk : k ≤ p / 4 <;> simp [hle, hk] <;> omega
      rw [hc_eq, hg]
      have hsub_cast : ((p - 2 * (k + 1) : Nat) : Int) = (p : Int) - ((2 * (k + 1) : Nat) : Int) := by
        omega
      rw [hsub_cast]
      rcases ih' with ⟨m, hm⟩
      let c0 := if k ≤ p / 4 then 0 else k - p / 4
      let A := prod1Int (fun i => ((2 * i : Nat) : Int)) k
      let B := prod1Int (fun i => (gauss2Map p i : Int)) k
      let t := ((2 * (k + 1) : Nat) : Int)
      have hpow : (-1 : Int) ^ (c0 + 1) = -((-1 : Int) ^ c0) := by
        rw [Int.pow_succ]; omega
      refine ⟨m * t + (-1 : Int) ^ c0 * B, ?_⟩
      change A * t - (-1 : Int) ^ (c0 + 1) * (B * ((p : Int) - t)) =
             (p : Int) * (m * t + (-1 : Int) ^ c0 * B)
      have hm' : A - (-1 : Int) ^ c0 * B = (p : Int) * m := hm
      have hA : A = (p : Int) * m + (-1 : Int) ^ c0 * B := by omega
      rw [hpow, hA]
      rw [Int.add_mul, Int.neg_mul, Int.sub_neg, Int.mul_sub, Int.mul_sub, Int.mul_add]
      have he1 : (-1 : Int) ^ c0 * (B * (p : Int)) = (p : Int) * ((-1 : Int) ^ c0 * B) := by
        rw [Int.mul_comm B (p : Int), ← Int.mul_assoc, Int.mul_comm ((-1 : Int) ^ c0) (p : Int), Int.mul_assoc]
      have he2 : (-1 : Int) ^ c0 * (B * t) = (-1 : Int) ^ c0 * B * t := by
        rw [Int.mul_assoc]
      rw [he1, he2, Int.mul_assoc (p : Int) m t]
      omega

/-- Second supplement to quadratic reciprocity:
    if `p` is an odd prime and `(p : Int) ∣ 2 * x^2 - 1`, then `p % 8 = 1 ∨ p % 8 = 7`. -/
theorem two_qr_mod_eight {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    {x : Int} (hdvd : (p : Int) ∣ 2 * x ^ 2 - 1) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  let h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by omega
  -- Step 1: Gauss's lemma for a = 2 gives (p : Int) ∣ (2^h - (-1)^c) * h!
  have hgauss := prod1Int_neg_count p h (by omega)
  dsimp only at hgauss
  rw [prod1Int_ofNat (fun i => 2 * i) h, prod1Int_ofNat (gauss2Map p) h] at hgauss
  rw [prod1_mul_const 2 h, gauss2_perm_prod hp3 hodd] at hgauss
  let c := if h ≤ p / 4 then 0 else h - p / 4
  have hc_val : c = h - p / 4 := by
    show (if h ≤ p / 4 then 0 else h - p / 4) = h - p / 4
    by_cases hle : h ≤ p / 4 <;> simp [hle] <;> omega
  -- Step 2: From (p : Int) ∣ 2 * x^2 - 1, get a : Nat with (2 * a^2) % p = 1 and ¬ p ∣ a
  let a : Nat := Int.toNat (x % (p : Int))
  have ha_cast : (a : Int) = x % (p : Int) := by
    have hnn : 0 ≤ x % (p : Int) := Int.emod_nonneg x (by omega)
    exact Int.toNat_of_nonneg hnn
  have hax : (p : Int) ∣ (2 * (a : Int) ^ 2 - 1) := by
    rcases hdvd with ⟨k, hk⟩
    let q := x / (p : Int)
    have hxmod : x = (p : Int) * q + (a : Int) := by
      have h1 : (p : Int) * (x / (p : Int)) + x % (p : Int) = x := by
        have := Int.emod_add_mul_ediv x (p : Int)
        omega
      rw [← ha_cast] at h1
      exact h1.symm
    have hsq : x ^ 2 = (p : Int) * ((p : Int) * q ^ 2 + 2 * q * (a : Int)) + (a : Int) ^ 2 := by
      rw [hxmod, int_sq, int_sq, int_sq]
      grind
    refine ⟨k - 2 * ((p : Int) * q ^ 2 + 2 * q * (a : Int)), ?_⟩
    grind
  have h2a_mod : (2 * a ^ 2) % p = 1 := by
    rcases hax with ⟨k, hk⟩
    have hsq : (a : Int) ^ 2 = ((a ^ 2 : Nat) : Int) := by
      rw [int_sq, Nat.pow_two, Int.natCast_mul]
    rw [hsq] at hk
    have hcast : ((2 * a ^ 2 : Nat) : Int) = (p : Int) * k + 1 := by
      rw [Int.natCast_mul]
      omega
    have hk_nn : 0 ≤ k := by
      by_cases hlt : k < 0
      · exfalso
        have hle : k ≤ -1 := by omega
        have hpk : (p : Int) * k ≤ (p : Int) * (-1) :=
          Int.mul_le_mul_of_nonneg_left hle (by omega)
        have : (p : Int) * (-1) = -(p : Int) := by omega
        omega
      · omega
    have hkn : (Int.toNat k : Int) = k := Int.toNat_of_nonneg hk_nn
    have hnat : 2 * a ^ 2 = p * Int.toNat k + 1 := by
      have : ((2 * a ^ 2 : Nat) : Int) = ((p * Int.toNat k + 1 : Nat) : Int) := by
        rw [Int.natCast_add, Int.natCast_mul p (Int.toNat k), hkn]
        exact hcast
      exact Int.ofNat.inj this
    rw [hnat, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hndvd_a : ¬ p ∣ a := by
    intro hpa
    rcases hpa with ⟨m, hm⟩
    have : (2 * a ^ 2) % p = 0 := by
      have : 2 * a ^ 2 = p * (2 * p * m ^ 2) := by
        rw [hm, Nat.pow_two, Nat.pow_two]; grind
      rw [this, Nat.mul_mod_right]
    omega
  -- Step 3: Raise (2 * a^2) % p = 1 to power h, use Fermat's Little Theorem: a^(2h) % p = 1
  have hpow_mod : ∀ n : Nat, ((2 * a ^ 2) ^ n) % p = 1 := by
    intro n
    induction n with
    | zero =>
      rw [Nat.pow_zero]
      exact Nat.mod_eq_of_lt (by omega)
    | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, h2a_mod, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have h2ah : (2 ^ h * a ^ (p - 1)) % p = 1 := by
    have h1 := hpow_mod h
    rw [Nat.mul_pow, ← Nat.pow_mul, h2h] at h1
    exact h1
  have hfermat : a ^ (p - 1) % p = 1 := fermat_little_nat hp hndvd_a
  have h2h_mod : (2 ^ h) % p = 1 := by
    rw [Nat.mul_mod, hfermat, Nat.mul_one, Nat.mod_mod] at h2ah
    exact h2ah
  -- Step 4: Combine (2^h) % p = 1 with Gauss's lemma
  have hc_even : c % 2 = 0 := by
    by_cases hce : c % 2 = 0
    · exact hce
    · exfalso
      have hneg : (-1 : Int) ^ c = -1 := by
        have hodd_c : c = 2 * (c / 2) + 1 := by omega
        rw [hodd_c, Int.pow_succ, Int.pow_mul]
        have : (-1 : Int) ^ 2 = 1 := rfl
        rw [this, Int.one_pow]
        rfl
      change (p : Int) ∣ (((2 ^ h * prod1 id h : Nat) : Int) -
             (-1 : Int) ^ c * (prod1 id h : Int)) at hgauss
      rw [hneg] at hgauss
      have hdvd_nat : p ∣ (2 ^ h + 1) * prod1 id h := by
        rcases hgauss with ⟨m, hm⟩
        have hcast1 : ((2 ^ h * prod1 id h : Nat) : Int) = ((2 ^ h : Nat) : Int) * (prod1 id h : Int) :=
          Int.natCast_mul _ _
        have hcast2 : (((2 ^ h + 1) * prod1 id h : Nat) : Int) =
            ((2 ^ h : Nat) : Int) * (prod1 id h : Int) + (prod1 id h : Int) := by
          rw [Nat.add_mul, Nat.one_mul, Int.natCast_add, Int.natCast_mul]
        have heq : (((2 ^ h + 1) * prod1 id h : Nat) : Int) = (p : Int) * m := by
          omega
        have hm_nn : 0 ≤ m := by
          by_cases hlt : m < 0
          · exfalso
            have hle : m ≤ -1 := by omega
            have hpm : (p : Int) * m ≤ (p : Int) * (-1) :=
              Int.mul_le_mul_of_nonneg_left hle (by omega)
            have : (p : Int) * (-1) = -(p : Int) := by omega
            omega
          · omega
        refine ⟨Int.toNat m, ?_⟩
        have hmn : (Int.toNat m : Int) = m := Int.toNat_of_nonneg hm_nn
        have : (((2 ^ h + 1) * prod1 id h : Nat) : Int) = ((p * Int.toNat m : Nat) : Int) := by
          rw [Int.natCast_mul (p) (Int.toNat m), hmn]; exact heq
        exact Int.ofNat.inj this
      have hcop_fact : Nat.gcd p (prod1 id h) = 1 := prod1_id_coprime hp h (by omega)
      rw [Nat.mul_comm] at hdvd_nat
      have hp_dvd : p ∣ (2 ^ h + 1) := dvd_mul_of_coprime_aux hcop_fact hdvd_nat
      have hmod0 : (2 ^ h + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
      have hmod2 : (2 ^ h + 1) % p = 2 := by
        have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
        have h2p : 2 % p = 2 := Nat.mod_eq_of_lt (by omega)
        rw [Nat.add_mod, h2h_mod, h1p]
        exact h2p
      omega
  -- Step 5: c = (p - 1) / 2 - p / 4 is even ↔ p % 8 ∈ {1, 7}
  omega

/-- Every odd positive integer `m` dividing `2 * x^2 - 1` satisfies `m % 8 = 1 ∨ m % 8 = 7`. -/
theorem odd_dvd_two_sq_sub_one_mod8 :
    ∀ m : Nat, 0 < m → m % 2 = 1 → ∀ x : Int, (m : Int) ∣ (2 * x ^ 2 - 1) →
      m % 8 = 1 ∨ m % 8 = 7 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm0 hmodd x hdvd
    by_cases hm1 : m = 1
    · left; omega
    · have hm2 : 2 ≤ m := by omega
      rcases exists_prime_factor m hm2 with ⟨p, hpp, hpm⟩
      rcases hpm with ⟨q, hmq⟩
      have hp_odd : p % 2 = 1 := by
        have hmul2 : (p % 2 * (q % 2)) % 2 = 1 := by
          rw [← Nat.mul_mod, ← hmq]; exact hmodd
        rcases (by omega : p % 2 = 0 ∨ p % 2 = 1) with h0 | h1
        · rw [h0] at hmul2; simp at hmul2
        · exact h1
      have hq_odd : q % 2 = 1 := by
        have hmul2 : (p % 2 * (q % 2)) % 2 = 1 := by
          rw [← Nat.mul_mod, ← hmq]; exact hmodd
        rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with h0 | h1
        · rw [h0] at hmul2; simp at hmul2
        · exact h1
      have hq_pos : 0 < q := by
        cases q with
        | zero => omega
        | succ _ => exact Nat.succ_pos _
      have hp_ge2 : 2 ≤ p := hpp.1
      have hq_lt : q < m := by
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp_ge2
        omega
      have hp_dvd : (p : Int) ∣ (2 * x ^ 2 - 1) := by
        rcases hdvd with ⟨k, hk⟩
        refine ⟨(q : Int) * k, ?_⟩
        rw [hmq, Int.natCast_mul] at hk
        grind
      have hq_dvd : (q : Int) ∣ (2 * x ^ 2 - 1) := by
        rcases hdvd with ⟨k, hk⟩
        refine ⟨(p : Int) * k, ?_⟩
        rw [hmq, Int.natCast_mul] at hk
        grind
      have hp8 : p % 8 = 1 ∨ p % 8 = 7 := two_qr_mod_eight hpp hp_odd hp_dvd
      have hq8 : q % 8 = 1 ∨ q % 8 = 7 := ih q hq_lt hq_pos hq_odd x hq_dvd
      rw [hmq, Nat.mul_mod]
      rcases hp8 with hp1 | hp7
      · rcases hq8 with hq1 | hq7
        · rw [hp1, hq1]; left; rfl
        · rw [hp1, hq7]; right; rfl
      · rcases hq8 with hq1 | hq7
        · rw [hp7, hq1]; right; rfl
        · rw [hp7, hq7]; left; rfl

/-! ### 4. Cubic Exclusion for `W_3(a_0) = 4 a_0^2 - 3` (Even `a_0`) -/

/-- For all integers `x, y` with `2 ∣ x`, `4 * x^2 ≠ y^3 + 3`. -/
theorem four_sq_ne_cube_add_three (x y : Int) (hx : 2 ∣ x) :
    4 * x ^ 2 ≠ y ^ 3 + 3 := by
  intro heq
  rcases hx with ⟨u, rfl⟩
  -- Step 1: y % 8 = 5
  have hy8 : y % 8 = 5 := by
    have h16 : (16 : Int) * u ^ 2 = y ^ 3 + 3 := by
      have : 4 * (2 * u) ^ 2 = 16 * u ^ 2 := by rw [int_sq, int_sq]; grind
      omega
    have hmod8 : (y ^ 3 + 3) % 8 = 0 := by
      rw [← h16]
      have : (16 : Int) * u ^ 2 = 8 * (2 * u ^ 2) := by grind
      rw [this, Int.mul_emod_right]
    have hpow : y ^ 3 % 8 = ((y % 8) ^ 3) % 8 := by
      rw [int_cube, int_cube]
      have h1 : (y * y * y) % 8 = ((y * y) % 8 * (y % 8)) % 8 := Int.mul_emod _ _ _
      have h2 : (y * y) % 8 = ((y % 8) * (y % 8)) % 8 := Int.mul_emod _ _ _
      have h3 : ((y % 8 * (y % 8)) % 8 * (y % 8)) % 8 = (y % 8 * (y % 8) * (y % 8)) % 8 := by
        rw [Int.mul_emod ((y % 8 * (y % 8)) % 8), Int.emod_emod, ← Int.mul_emod]
      rw [h1, h2, h3]
    have hr_ge : 0 ≤ y % 8 := Int.emod_nonneg y (by omega)
    have hr_lt : y % 8 < 8 := Int.emod_lt_of_pos y (by omega)
    have hsum : (y ^ 3 % 8 + 3) % 8 = 0 := by
      rw [Int.add_emod] at hmod8
      simpa using hmod8
    rw [hpow] at hsum
    have hr_cases : y % 8 = 0 ∨ y % 8 = 1 ∨ y % 8 = 2 ∨ y % 8 = 3 ∨
                    y % 8 = 4 ∨ y % 8 = 5 ∨ y % 8 = 6 ∨ y % 8 = 7 := by omega
    rcases hr_cases with h | h | h | h | h | h | h | h <;> rw [h] at hsum <;> first | exact h | (exfalso; omega)
  -- Step 2: mInt = y^2 - y + 1 > 0 and mInt % 8 = 5
  let mInt : Int := y ^ 2 - y + 1
  have hm_pos : 0 < mInt := by
    show 0 < y ^ 2 - y + 1
    have h4 : 4 * (y ^ 2 - y + 1) = (2 * y - 1) ^ 2 + 3 := by
      rw [int_sq, int_sq]; grind
    have hsq : 0 ≤ (2 * y - 1) ^ 2 := by
      rw [int_sq]
      by_cases h0 : 0 ≤ 2 * y - 1
      · exact Int.mul_nonneg h0 h0
      · have hneg : 0 ≤ -(2 * y - 1) := by omega
        have := Int.mul_nonneg hneg hneg
        grind
    omega
  have hm_mod8 : mInt % 8 = 5 := by
    show (y ^ 2 - y + 1) % 8 = 5
    have hsq : y ^ 2 % 8 = ((y % 8) ^ 2) % 8 := by
      rw [int_sq, int_sq, Int.mul_emod]
    rw [Int.add_emod, Int.sub_emod, hsq, hy8]
    rfl
  -- Step 3: 2 * (2 * (2*u)^2 - 1) = (y + 1) * mInt, and 2 ∣ (y + 1), so mInt ∣ 2 * (2*u)^2 - 1
  have hfact : (y + 1) * mInt = 2 * (2 * (2 * u) ^ 2 - 1) := by
    show (y + 1) * (y ^ 2 - y + 1) = 2 * (2 * (2 * u) ^ 2 - 1)
    have hcube : (y + 1) * (y ^ 2 - y + 1) = y ^ 3 + 1 := by
      rw [int_sq, int_cube]; grind
    omega
  have hy1_even : (2 : Int) ∣ (y + 1) := by
    refine ⟨(y + 1) / 2, ?_⟩
    omega
  rcases hy1_even with ⟨k, hk⟩
  have hm_dvd : mInt ∣ (2 * (2 * u) ^ 2 - 1) := by
    refine ⟨k, ?_⟩
    rw [hk, Int.mul_assoc] at hfact
    have hcancel : k * mInt = 2 * (2 * u) ^ 2 - 1 := by omega
    grind
  -- Step 4: Convert mInt to Nat and apply odd_dvd_two_sq_sub_one_mod8
  let m : Nat := Int.toNat mInt
  have hm_cast : (m : Int) = mInt := Int.toNat_of_nonneg (by omega)
  have hm_nat_pos : 0 < m := by omega
  have hm_nat_mod8 : m % 8 = 5 := by omega
  have hm_nat_odd : m % 2 = 1 := by omega
  rw [← hm_cast] at hm_dvd
  have h17 := odd_dvd_two_sq_sub_one_mod8 m hm_nat_pos hm_nat_odd (2 * u) hm_dvd
  omega

/-! ### 5. Connection to Chebyshev Middle-Term Quotient `W_3(a_0) = 4 a_0^2 - 3` -/

def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, a => a
  | n + 2, a => 2 * a * chebT (n + 1) a - chebT n a

def chebW3 (a0 : Int) : Int := 4 * a0 ^ 2 - 3

theorem chebT_three_eq_mul_W3 (a0 : Int) :
    chebT 3 a0 = a0 * chebW3 a0 := by
  simp only [chebT, chebW3]
  rw [int_sq]; grind

/-- For every even integer `a_0`, `W_3(a_0) = 4 a_0^2 - 3` is never a perfect square `y^2`. -/
theorem chebW_three_not_square_even (a0 y : Int) (ha : 2 ∣ a0) :
    chebW3 a0 ≠ y ^ 2 := by
  intro h
  unfold chebW3 at h
  rcases ha with ⟨u, rfl⟩
  let ua : Nat := Int.natAbs u
  let ya : Nat := Int.natAbs y
  have hu2 : (2 * u) ^ 2 = ((4 * ua ^ 2 : Nat) : Int) := by
    rw [int_sq, Nat.pow_two, Int.natCast_mul, Int.natCast_mul]
    have h1' : (ua : Int) * (ua : Int) = u * u := by
      have := Int.natAbs_mul_self (a := u)
      rw [← Int.natCast_mul]; exact this
    rw [h1']; grind
  have hy2 : y ^ 2 = ((ya ^ 2 : Nat) : Int) := by
    rw [int_sq, Nat.pow_two]
    exact (Int.natAbs_mul_self (a := y)).symm
  rw [hu2, hy2] at h
  cases h_ua : ua with
  | zero =>
    rw [h_ua] at h
    have : ((4 * 0 ^ 2 : Nat) : Int) = 0 := rfl
    rw [this] at h
    omega
  | succ k =>
    rw [h_ua] at h
    have hnat : 16 * (k + 1) ^ 2 - 3 = ya ^ 2 := by
      have hge3 : 3 ≤ 16 * (k + 1) ^ 2 := by
        have : 1 ≤ (k + 1) ^ 2 := by
          simp only [Nat.pow_two]; exact Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
        omega
      have h16 : (4 : Int) * ((4 * (k + 1) ^ 2 : Nat) : Int) = ((16 * (k + 1) ^ 2 : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul]; grind
      have hsub : ((16 * (k + 1) ^ 2 - 3 : Nat) : Int) = ((16 * (k + 1) ^ 2 : Nat) : Int) - 3 := by
        omega
      have heq : ((16 * (k + 1) ^ 2 - 3 : Nat) : Int) = ((ya ^ 2 : Nat) : Int) := by
        omega
      exact Int.ofNat.inj heq
    have hlt1 : (4 * k + 3) ^ 2 < 16 * (k + 1) ^ 2 - 3 := by
      simp only [Nat.pow_two]; grind
    have hlt2 : 16 * (k + 1) ^ 2 - 3 < (4 * k + 4) ^ 2 := by
      simp only [Nat.pow_two]; grind
    rw [hnat] at hlt1 hlt2
    have hbound1 : 4 * k + 3 < ya := by
      by_cases hle : ya ≤ 4 * k + 3
      · have : ya ^ 2 ≤ (4 * k + 3) ^ 2 := by
          simp only [Nat.pow_two]; exact Nat.mul_le_mul hle hle
        omega
      · omega
    have hbound2 : ya < 4 * k + 4 := by
      by_cases hle : 4 * k + 4 ≤ ya
      · have : (4 * k + 4) ^ 2 ≤ ya ^ 2 := by
          simp only [Nat.pow_two]; exact Nat.mul_le_mul hle hle
        omega
      · omega
    omega

/-- For every even integer `a_0`, `W_3(a_0) = 4 a_0^2 - 3` is never a perfect cube `y^3`. -/
theorem chebW_three_not_cube_even (a0 y : Int) (ha : 2 ∣ a0) :
    chebW3 a0 ≠ y ^ 3 := by
  intro h
  unfold chebW3 at h
  exact four_sq_ne_cube_add_three a0 y ha (by omega)

/-- Combined power obstruction: for even `a_0`, `W_3(a_0) = 4 a_0^2 - 3` is never
    an `n`-th power `y^n` for any exponent `n` divisible by `2` or `3`. -/
theorem chebW_three_not_pow_two_or_three_even (a0 y : Int) (n : Nat)
    (ha : 2 ∣ a0) (hn : 2 ∣ n ∨ 3 ∣ n) :
    chebW3 a0 ≠ y ^ n := by
  rcases hn with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [Nat.mul_comm, Int.pow_mul]
    exact chebW_three_not_square_even a0 (y ^ k) ha
  · rw [Nat.mul_comm, Int.pow_mul]
    exact chebW_three_not_cube_even a0 (y ^ k) ha

/-! ### 6. Chebyshev Composition Law `T_{m * n}(a) = T_n(T_m(a))` -/

/-- Product-to-sum identity for Chebyshev polynomials:
    `T_{k + m}(a) + T_{k - m}(a) = 2 * T_m(a) * T_k(a)` for `m ≤ k`. -/
theorem chebT_add_sub (a : Int) :
    ∀ m k : Nat, m ≤ k →
      chebT (k + m) a + chebT (k - m) a = 2 * chebT m a * chebT k a := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k hmk
    match m with
    | 0 =>
      simp only [Nat.add_zero, Nat.sub_zero, chebT]
      omega
    | 1 =>
      cases k with
      | zero => omega
      | succ k' =>
        have hk1 : k' + 1 + 1 = k' + 2 := rfl
        have hk2 : k' + 1 - 1 = k' := by omega
        rw [hk1, hk2]
        simp only [chebT]
        omega
    | m' + 2 =>
      have ih1 := ih (m' + 1) (by omega) k (by omega)
      have ih0 := ih m' (by omega) k (by omega)
      have hstep_hi : chebT (k + (m' + 2)) a = 2 * a * chebT (k + (m' + 1)) a - chebT (k + m') a := by
        have e1 : k + (m' + 2) = (k + m') + 2 := by omega
        have e2 : k + (m' + 1) = (k + m') + 1 := by omega
        rw [e1, e2]; rfl
      have hstep_lo : chebT (k - m') a = 2 * a * chebT (k - (m' + 1)) a - chebT (k - (m' + 2)) a := by
        have e1 : k - m' = (k - (m' + 2)) + 2 := by omega
        have e2 : k - (m' + 1) = (k - (m' + 2)) + 1 := by omega
        rw [e1, e2]; rfl
      have hT : chebT (m' + 2) a = 2 * a * chebT (m' + 1) a - chebT m' a := rfl
      rw [hT, hstep_hi]
      have hexp : 2 * (2 * a * chebT (m' + 1) a - chebT m' a) * chebT k a =
          2 * a * (2 * chebT (m' + 1) a * chebT k a) - 2 * chebT m' a * chebT k a := by grind
      rw [hexp, ← ih1, ← ih0, Int.mul_add]
      omega

/-- Chebyshev composition law: `T_{m * n}(a) = T_n(T_m(a))` for all `m n : Nat`. -/
theorem chebT_mul_compose (a : Int) (m : Nat) :
    ∀ n : Nat, chebT (m * n) a = chebT n (chebT m a) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [chebT]
    | 1 => simp [chebT]
    | n' + 2 =>
      have ih1 := ih (n' + 1) (by omega)
      have ih0 := ih n' (by omega)
      have hadd := chebT_add_sub a m (m * (n' + 1)) (Nat.le_mul_of_pos_right m (Nat.succ_pos n'))
      have e1 : m * (n' + 1) + m = m * (n' + 2) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      have e2 : m * (n' + 1) - m = m * n' := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [e1, e2, ih1, ih0] at hadd
      simp only [chebT]
      omega


end ChebyshevCubicExclusion

/- ==================== embedded: lean\pure\ChebyshevCubicComplete.lean ==================== -/
/-
  Entry 031: Euclidean Domain Z[sqrt(3)] & Complete Cubic Exclusion for W_3(a_0) = 4 a_0^2 - 3
  Zero-dependency pure Lean 4 (no Mathlib, no sorry, standard axioms only).

  Completes Phase 2 of our Erdős #364 roadmap by proving from Lean 4 Core alone:
    `∀ x y : Int, 2 ∣ x → x ≠ 0 → 4 * x^2 ≠ 3 * y^3 + 3`
  (equivalently, for every nonzero even `a_0`, `W_3(a_0) = 4 a_0^2 - 3 ≠ 3 * y^3`),
  and more generally:
    `∀ y v : Int, 2 ∣ v → v ≠ 0 → y^3 + 1 ≠ 3 * v^2`.

  Proof method (completely elementary, zero Mathlib):
  1. Prove `Z[√3]` is a norm-Euclidean domain (`|4 * N(r * conj β)| ≤ 3 * N(β)^2 < 4 * N(β)^2`).
  2. Derive Bézout's identity, Euclid's lemma, irreducible = prime, and coprime cube splitting
     in `Z[√3]`.
  3. Classify units of `Z[√3]` modulo cubes: every unit `u` has norm `+1` (since `a^2 - 3b^2 ≠ -1`
     mod 3), and unit descent by `2 ± √3` shows `u = ± (2 + √3)^k`, hence modulo cubes every unit
     reduces to `ε_0 ∈ {1, 2 + √3, 2 - √3}`.
  4. For even `v ≠ 0` with `3 v^2 - 1 = y^3`, `1 + v√3` and `1 - v√3` are coprime (common divisor
     norm divides both `4` and the odd number `y^3`), giving `1 + v√3 = ε_0 * (A + B√3)^3`:
     - `ε_0 = 1`: real part `1 = A (A^2 + 9 B^2)` forces `A = 1, B = 0`, hence `v = 0` (contradiction).
     - `ε_0 = 2 ± √3`: real part gives `1 ≡ 2 A^3 (mod 9)`, impossible since `2 A^3 % 9 ∈ {0, 2, 7}`!

  Combined with Entry 024 (`4 x^2 ≠ y^3 + 3` and `W_3(a_0) ≠ y^2`), this completely seals both
  `3 ∤ W_3` and `3 ∥ W_3` pure-cube obstructions for `W_3(a_0) = 4 a_0^2 - 3` (even `a_0 ≠ 0`).
-/

namespace ChebyshevCubicComplete

/-! ### 1. The Ring `Z[√3]` and Its Norm -/

structure ZSqrt3 where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace ZSqrt3

def zero : ZSqrt3 := ⟨0, 0⟩
def one : ZSqrt3 := ⟨1, 0⟩
def ofInt (n : Int) : ZSqrt3 := ⟨n, 0⟩
def add (x y : ZSqrt3) : ZSqrt3 := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : ZSqrt3) : ZSqrt3 := ⟨-x.re, -x.im⟩
def sub (x y : ZSqrt3) : ZSqrt3 := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : ZSqrt3) : ZSqrt3 :=
  ⟨x.re * y.re + 3 * x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : ZSqrt3) : ZSqrt3 := ⟨x.re, -x.im⟩
def norm (x : ZSqrt3) : Int := x.re * x.re - 3 * x.im * x.im
def natNorm (x : ZSqrt3) : Nat := Int.natAbs (norm x)

def pow (x : ZSqrt3) : Nat → ZSqrt3
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero ZSqrt3 := ⟨zero⟩
instance : One ZSqrt3 := ⟨one⟩
instance : Add ZSqrt3 := ⟨add⟩
instance : Neg ZSqrt3 := ⟨neg⟩
instance : Sub ZSqrt3 := ⟨sub⟩
instance : Mul ZSqrt3 := ⟨mul⟩
instance : HPow ZSqrt3 Nat ZSqrt3 := ⟨pow⟩

@[ext] theorem ext {x y : ZSqrt3} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

theorem mul_comm (x y : ZSqrt3) : x * y = y * x := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul] <;> grind

theorem mul_assoc (x y z : ZSqrt3) : (x * y) * z = x * (y * z) := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul] <;> grind

theorem one_mul (x : ZSqrt3) : (1 : ZSqrt3) * x = x := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, OfNat.ofNat, One.one, one] <;> grind

theorem mul_one (x : ZSqrt3) : x * (1 : ZSqrt3) = x := by rw [mul_comm, one_mul]

theorem zero_mul (x : ZSqrt3) : (0 : ZSqrt3) * x = 0 := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, OfNat.ofNat, Zero.zero, zero] <;> grind

theorem mul_zero (x : ZSqrt3) : x * (0 : ZSqrt3) = 0 := by rw [mul_comm, zero_mul]

theorem mul_add (x y z : ZSqrt3) : x * (y + z) = x * y + x * z := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add, add] <;> grind

theorem add_mul (x y z : ZSqrt3) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem mul_sub (x y z : ZSqrt3) : x * (y - z) = x * y - x * z := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, HSub.hSub, Sub.sub, sub] <;> grind

theorem sub_mul (x y z : ZSqrt3) : (x - y) * z = x * z - y * z := by
  rw [mul_comm, mul_sub, mul_comm z x, mul_comm z y]

theorem add_comm (x y : ZSqrt3) : x + y = y + x := by
  ext <;> simp only [HAdd.hAdd, Add.add, add] <;> grind

theorem sub_add_cancel (x y : ZSqrt3) : (x - y) + y = x := by
  ext <;> simp only [HAdd.hAdd, Add.add, add, HSub.hSub, Sub.sub, sub] <;> grind

theorem ofInt_mul (a b : Int) : ofInt a * ofInt b = ofInt (a * b) := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, ofInt] <;> grind

theorem ofInt_pow (a : Int) : ∀ n : Nat, (ofInt a) ^ n = ofInt (a ^ n)
  | 0 => by rw [Int.pow_zero]; rfl
  | n + 1 => by
    show pow (ofInt a) n * ofInt a = ofInt (a ^ (n + 1))
    have ih : pow (ofInt a) n = ofInt (a ^ n) := ofInt_pow a n
    rw [ih, ofInt_mul, Int.pow_succ]

theorem pow_zero (x : ZSqrt3) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZSqrt3) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : ZSqrt3) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]
theorem pow_two (x : ZSqrt3) : x ^ 2 = x * x := by rw [pow_succ, pow_one]
theorem pow_three (x : ZSqrt3) : x ^ 3 = x * x * x := by rw [pow_succ, pow_two]

theorem mul_pow (x y : ZSqrt3) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by simp [pow_zero, one_mul]
  | n + 1 => by
    rw [pow_succ, mul_pow x y n, pow_succ, pow_succ]
    rw [mul_assoc (x ^ n) (y ^ n) (x * y), ← mul_assoc (y ^ n) x y]
    rw [mul_comm (y ^ n) x, mul_assoc x (y ^ n) y, ← mul_assoc (x ^ n) x (y ^ n * y)]

theorem norm_mul (x y : ZSqrt3) : norm (x * y) = norm x * norm y := by
  simp only [norm, HMul.hMul, Mul.mul, mul]; grind

theorem natNorm_mul (x y : ZSqrt3) : natNorm (x * y) = natNorm x * natNorm y := by
  simp only [natNorm, norm_mul, Int.natAbs_mul]

theorem natNorm_one : natNorm 1 = 1 := rfl
theorem natNorm_zero : natNorm 0 = 0 := rfl

theorem mul_conj (x : ZSqrt3) : x * conj x = ofInt (norm x) := by
  ext <;> simp only [HMul.hMul, Mul.mul, mul, conj, ofInt, norm] <;> grind

/-- Irrationality of `√3`: `a^2 = 3 b^2 → a = 0 ∧ b = 0`. -/
theorem sq_eq_three_sq_zero : ∀ (n : Nat) (a b : Int), Int.natAbs a = n →
    a * a = 3 * b * b → a = 0 ∧ b = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hna h
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by
        by_cases hb : b = 0
        · exact hb
        · exfalso
          have hpos : 0 < Int.natAbs b := Int.natAbs_pos.mpr hb
          have hbb : b * b = ((Int.natAbs b * Int.natAbs b : Nat) : Int) := (Int.natAbs_mul_self (a := b)).symm
          have hgt : 0 < Int.natAbs b * Int.natAbs b := Nat.mul_pos hpos hpos
          have h3bb : 3 * b * b = 3 * (b * b) := by grind
          omega
      exact ⟨rfl, hb0⟩
    · have ha_mod3 : a % 3 = 0 := by
        have hmod : (a * a) % 3 = 0 := by
          rw [h]
          have h3 : 3 * b * b = 3 * (b * b) := by grind
          rw [h3, Int.mul_emod_right]
        rw [Int.mul_emod] at hmod
        rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h0 | h1 | h2
        · exact h0
        · rw [h1] at hmod; simp at hmod
        · rw [h2] at hmod; simp at hmod
      let a' := a / 3
      have ha_eq : a = 3 * a' := by omega
      have hb_eq : b * b = 3 * a' * a' := by rw [ha_eq] at h; grind
      have hb_mod3 : b % 3 = 0 := by
        have hmod : (b * b) % 3 = 0 := by
          rw [hb_eq]
          have h3 : 3 * a' * a' = 3 * (a' * a') := by grind
          rw [h3, Int.mul_emod_right]
        rw [Int.mul_emod] at hmod
        rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with h0 | h1 | h2
        · exact h0
        · rw [h1] at hmod; simp at hmod
        · rw [h2] at hmod; simp at hmod
      let b' := b / 3
      have hb_eq2 : b = 3 * b' := by omega
      have hnew : a' * a' = 3 * b' * b' := by rw [hb_eq2] at hb_eq; grind
      have hlt : Int.natAbs a' < n := by
        have hpos : 0 < Int.natAbs a := Int.natAbs_pos.mpr ha0
        omega
      have ⟨ha'0, hb'0⟩ := ih (Int.natAbs a') hlt a' b' rfl hnew
      omega

theorem natNorm_eq_zero_iff (x : ZSqrt3) : natNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : norm x = 0 := Int.natAbs_eq_zero.mp h
    unfold norm at h0
    have ⟨hre, him⟩ := sq_eq_three_sq_zero (Int.natAbs x.re) x.re x.im rfl (by omega)
    ext <;> assumption
  · intro h; subst h; rfl

theorem mul_eq_zero_iff (x y : ZSqrt3) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have hn : natNorm (x * y) = 0 := by rw [h]; rfl
    rw [natNorm_mul] at hn
    rcases Nat.mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((natNorm_eq_zero_iff x).mp hx)
    · exact Or.inr ((natNorm_eq_zero_iff y).mp hy)
  · rintro (rfl | rfl)
    · exact zero_mul y
    · exact mul_zero x

theorem mul_left_cancel {a b c : ZSqrt3} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h0 : a * (b - c) = 0 := by
    rw [mul_sub, h]
    ext <;> simp only [HSub.hSub, Sub.sub, sub, OfNat.ofNat, Zero.zero, zero] <;> grind
  rcases (mul_eq_zero_iff a (b - c)).mp h0 with ha0 | hbc
  · exact absurd ha0 ha
  · have h1 : (b - c) + c = 0 + c := by rw [hbc]
    rw [sub_add_cancel] at h1
    ext <;> have := congrArg re h1 <;> have := congrArg im h1 <;>
      simp only [HAdd.hAdd, Add.add, add, OfNat.ofNat, Zero.zero, zero] at * <;> grind

/-! ### 2. Divisibility, Units (Always Norm `+1`), and Norm-Euclidean Division -/

def Dvd (a b : ZSqrt3) : Prop := ∃ c : ZSqrt3, b = a * c
def IsUnit (u : ZSqrt3) : Prop := ∃ v : ZSqrt3, u * v = 1
def Coprime (a b : ZSqrt3) : Prop := ∀ d : ZSqrt3, Dvd d a → Dvd d b → IsUnit d
def Irred (p : ZSqrt3) : Prop :=
  1 < natNorm p ∧ ∀ d : ZSqrt3, Dvd d p → IsUnit d ∨ Dvd p d

/-- No element of `Z[√3]` has norm `-1` (`a^2 ≡ 2 mod 3` is impossible). -/
theorem norm_ne_neg_one (u : ZSqrt3) : norm u ≠ -1 := by
  intro h
  unfold norm at h
  have hmod : (u.re * u.re) % 3 = 2 := by
    have : u.re * u.re = 3 * (u.im * u.im - 1) + 2 := by grind
    rw [this, Int.mul_add_emod_self_left]; rfl
  rw [Int.mul_emod] at hmod
  rcases (by omega : u.re % 3 = 0 ∨ u.re % 3 = 1 ∨ u.re % 3 = 2) with h0 | h1 | h2
  · rw [h0] at hmod; simp at hmod
  · rw [h1] at hmod; simp at hmod
  · rw [h2] at hmod; simp at hmod

theorem isUnit_iff_norm_eq_one (u : ZSqrt3) : IsUnit u ↔ norm u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have h : natNorm u * natNorm v = 1 := by rw [← natNorm_mul, hv]; rfl
    have hu1 : natNorm u = 1 := Nat.eq_one_of_mul_eq_one_right h
    have hpm : norm u = 1 ∨ norm u = -1 := by unfold natNorm at hu1; omega
    rcases hpm with h1 | hm1
    · exact h1
    · exact absurd hm1 (norm_ne_neg_one u)
  · intro h
    refine ⟨conj u, ?_⟩
    rw [mul_conj, h]; rfl

theorem isUnit_iff_natNorm_eq_one (u : ZSqrt3) : IsUnit u ↔ natNorm u = 1 := by
  rw [isUnit_iff_norm_eq_one]
  constructor
  · intro h; unfold natNorm; rw [h]; rfl
  · intro h
    have hpm : norm u = 1 ∨ norm u = -1 := by unfold natNorm at h; omega
    rcases hpm with h1 | hm1
    · exact h1
    · exact absurd hm1 (norm_ne_neg_one u)

theorem isUnit_mul {u v : ZSqrt3} (hu : IsUnit u) (hv : IsUnit v) : IsUnit (u * v) := by
  rw [isUnit_iff_norm_eq_one] at hu hv ⊢; rw [norm_mul, hu, hv]; rfl

theorem dvd_refl (a : ZSqrt3) : Dvd a a := ⟨1, (mul_one a).symm⟩
theorem dvd_trans {a b c : ZSqrt3} (h1 : Dvd a b) (h2 : Dvd b c) : Dvd a c := by
  rcases h1 with ⟨x, rfl⟩; rcases h2 with ⟨y, rfl⟩; exact ⟨x * y, mul_assoc a x y⟩
theorem dvd_mul_right (a b : ZSqrt3) : Dvd a (a * b) := ⟨b, rfl⟩
theorem dvd_mul_left (a b : ZSqrt3) : Dvd b (a * b) := ⟨a, mul_comm a b⟩
theorem dvd_add {d a b : ZSqrt3} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a + b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x + y, (mul_add d x y).symm⟩
theorem dvd_sub {d a b : ZSqrt3} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a - b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x - y, (mul_sub d x y).symm⟩
theorem natNorm_dvd_of_dvd {a b : ZSqrt3} (h : Dvd a b) : natNorm a ∣ natNorm b := by
  rcases h with ⟨c, rfl⟩; exact ⟨natNorm c, natNorm_mul a c⟩

def nearestDiv (n d : Int) : Int :=
  if 0 < d then (2 * n + d) / (2 * d)
  else (2 * (-n) + (-d)) / (2 * (-d))

theorem nearestDiv_spec (n d : Int) (hd : d ≠ 0) :
    Int.natAbs (2 * (n - nearestDiv n d * d)) ≤ Int.natAbs d := by
  unfold nearestDiv
  by_cases hpos : 0 < d
  · simp only [hpos, ite_true]
    have hrem_nn : 0 ≤ (2 * n + d) % (2 * d) := Int.emod_nonneg _ (by omega)
    have hrem_lt : (2 * n + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ (by omega)
    have hdiv := Int.emod_add_mul_ediv (2 * n + d) (2 * d)
    have hdiff : 2 * (n - (2 * n + d) / (2 * d) * d) = (2 * n + d) % (2 * d) - d := by grind
    omega
  · simp only [hpos, ite_false]
    have hneg : 0 < -d := by omega
    have hrem_nn : 0 ≤ (2 * (-n) + (-d)) % (2 * (-d)) := Int.emod_nonneg _ (by omega)
    have hrem_lt : (2 * (-n) + (-d)) % (2 * (-d)) < 2 * (-d) := Int.emod_lt_of_pos _ (by omega)
    have hdiv := Int.emod_add_mul_ediv (2 * (-n) + (-d)) (2 * (-d))
    have hdiff : 2 * (n - (2 * (-n) + (-d)) / (2 * (-d)) * d) = (-d) - (2 * (-n) + (-d)) % (2 * (-d)) := by grind
    omega

/-- **Norm-Euclidean division in `Z[√3]`**:
    `|4 * N(r * conj β)| = |u^2 - 3 v^2| ≤ 3 d^2 < 4 d^2`, hence `natNorm r < natNorm β`. -/
theorem zsqrt3_euclid_div (α β : ZSqrt3) (hβ : β ≠ 0) :
    ∃ q r : ZSqrt3, α = β * q + r ∧ natNorm r < natNorm β := by
  let d := norm β
  have hd_ne : d ≠ 0 := by
    intro h0
    have : natNorm β = 0 := by unfold natNorm; change Int.natAbs d = 0; rw [h0]; rfl
    exact hβ ((natNorm_eq_zero_iff β).mp this)
  let prod := α * conj β
  let q1 := nearestDiv prod.re d
  let q2 := nearestDiv prod.im d
  let q : ZSqrt3 := ⟨q1, q2⟩
  let r : ZSqrt3 := α - β * q
  refine ⟨q, r, by rw [add_comm, sub_add_cancel], ?_⟩
  have hr_conj : r * conj β = ⟨prod.re - q1 * d, prod.im - q2 * d⟩ := by
    have h1 : r * conj β = α * conj β - (β * q) * conj β := sub_mul α (β * q) (conj β)
    rw [h1]
    have h2 : (β * q) * conj β = q * ofInt d := by
      rw [mul_assoc, mul_comm q (conj β), ← mul_assoc, mul_conj, mul_comm]
    rw [h2]
    ext <;> simp only [HSub.hSub, Sub.sub, sub, HMul.hMul, Mul.mul, mul, ofInt, prod, q, d] <;> grind
  have h1 := nearestDiv_spec prod.re d hd_ne
  have h2 := nearestDiv_spec prod.im d hd_ne
  let u := 2 * (prod.re - q1 * d)
  let v := 2 * (prod.im - q2 * d)
  have h4norm : 4 * norm (r * conj β) = u * u - 3 * v * v := by
    rw [hr_conj]; simp only [norm, u, v]; grind
  have hu_sq : u * u ≤ d * d := by
    have hle : Int.natAbs u ≤ Int.natAbs d := h1
    have hnat : Int.natAbs u * Int.natAbs u ≤ Int.natAbs d * Int.natAbs d := Nat.mul_le_mul hle hle
    have e1 : u * u = ((Int.natAbs u * Int.natAbs u : Nat) : Int) := (Int.natAbs_mul_self (a := u)).symm
    have e2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
    omega
  have hv_sq : v * v ≤ d * d := by
    have hle : Int.natAbs v ≤ Int.natAbs d := h2
    have hnat : Int.natAbs v * Int.natAbs v ≤ Int.natAbs d * Int.natAbs d := Nat.mul_le_mul hle hle
    have e1 : v * v = ((Int.natAbs v * Int.natAbs v : Nat) : Int) := (Int.natAbs_mul_self (a := v)).symm
    have e2 : d * d = ((Int.natAbs d * Int.natAbs d : Nat) : Int) := (Int.natAbs_mul_self (a := d)).symm
    omega
  have hu_nn : 0 ≤ u * u := by have := (Int.natAbs_mul_self (a := u)).symm; omega
  have hv_nn : 0 ≤ v * v := by have := (Int.natAbs_mul_self (a := v)).symm; omega
  have hbound : Int.natAbs (4 * norm (r * conj β)) ≤ 3 * (Int.natAbs d * Int.natAbs d) := by
    have ed2 := (Int.natAbs_mul_self (a := d)).symm
    have hv3 : 3 * v * v = 3 * (v * v) := by grind
    omega
  have h4eq : Int.natAbs (4 * norm (r * conj β)) = 4 * (natNorm r * Int.natAbs d) := by
    rw [Int.natAbs_mul]
    have hrc : Int.natAbs (norm (r * conj β)) = natNorm r * Int.natAbs d := by
      show natNorm (r * conj β) = natNorm r * Int.natAbs d
      rw [natNorm_mul]
      have hconj : natNorm (conj β) = Int.natAbs d := by
        unfold natNorm norm conj d
        have h1 : β.re * β.re - 3 * (-β.im) * (-β.im) = β.re * β.re - 3 * β.im * β.im := by grind
        rw [h1]; rfl
      rw [hconj]
    rw [hrc]; rfl
  have hd_pos : 0 < Int.natAbs d := Int.natAbs_pos.mpr hd_ne
  have hmul_lt : 4 * (natNorm r * Int.natAbs d) < 4 * (Int.natAbs d * Int.natAbs d) := by
    have : 0 < Int.natAbs d * Int.natAbs d := Nat.mul_pos hd_pos hd_pos
    omega
  exact Nat.lt_of_mul_lt_mul_right (by omega : natNorm r * Int.natAbs d < Int.natAbs d * Int.natAbs d)

/-! ### 3. Bézout, Irreducible = Prime, and Coprime Cube Splitting in `Z[√3]` -/

theorem zsqrt3_bezout : ∀ (n : Nat) (a b : ZSqrt3), natNorm b = n →
    ∃ g u v : ZSqrt3, g = u * a + v * b ∧ Dvd g a ∧ Dvd g b := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hnb
    by_cases hb0 : b = 0
    · subst hb0
      refine ⟨a, 1, 0, ?_, dvd_refl a, ⟨0, (mul_zero a).symm⟩⟩
      rw [one_mul, zero_mul]
      ext <;> simp only [HAdd.hAdd, Add.add, add, OfNat.ofNat, Zero.zero, zero] <;> grind
    · rcases zsqrt3_euclid_div a b hb0 with ⟨q, r, heq, hlt⟩
      rw [hnb] at hlt
      rcases ih (natNorm r) hlt b r rfl with ⟨g, u, v, hguv, hgb, hgr⟩
      refine ⟨g, v, u - v * q, ?_, ?_, hgb⟩
      · have hr_eq : r = a - b * q := by
          rw [heq, add_comm]
          ext <;> simp only [HAdd.hAdd, Add.add, add, HSub.hSub, Sub.sub, sub] <;> grind
        rw [hguv, hr_eq, mul_sub, sub_mul]
        ext <;> simp only [HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add, add, HSub.hSub, Sub.sub, sub] <;> grind
      · rw [heq]; exact dvd_add (dvd_trans hgb (dvd_mul_right b q)) hgr

theorem zsqrt3_coprime_bezout {a b : ZSqrt3} (hcop : Coprime a b) :
    ∃ u v : ZSqrt3, u * a + v * b = 1 := by
  rcases zsqrt3_bezout (natNorm b) a b rfl with ⟨g, u, v, hguv, hga, hgb⟩
  rcases hcop g hga hgb with ⟨w, hw⟩
  refine ⟨w * u, w * v, ?_⟩
  calc (w * u) * a + (w * v) * b = w * (u * a) + w * (v * b) := by rw [mul_assoc, mul_assoc]
    _ = w * (u * a + v * b) := (mul_add w _ _).symm
    _ = g * w := by rw [← hguv, mul_comm]
    _ = 1 := hw

theorem zsqrt3_euclid_lemma {a b c : ZSqrt3} (hcop : Coprime a b) (h : Dvd a (b * c)) :
    Dvd a c := by
  rcases zsqrt3_coprime_bezout hcop with ⟨u, v, huv⟩
  rcases h with ⟨k, hk⟩
  refine ⟨u * c + v * k, ?_⟩
  calc c = 1 * c := (one_mul c).symm
    _ = (u * a + v * b) * c := by rw [huv]
    _ = (u * a) * c + (v * b) * c := add_mul _ _ _
    _ = a * (u * c) + v * (b * c) := by rw [mul_comm u a, mul_assoc a u c, mul_assoc v b c]
    _ = a * (u * c) + v * (a * k) := by rw [hk]
    _ = a * (u * c) + a * (v * k) := by rw [← mul_assoc v a k, mul_comm v a, mul_assoc a v k]
    _ = a * (u * c + v * k) := (mul_add a _ _).symm

theorem zsqrt3_coprime_of_irred_not_dvd {p a : ZSqrt3} (hp : Irred p) (hndvd : ¬ Dvd p a) :
    Coprime p a := by
  intro d hdp hda
  rcases hp.2 d hdp with hu | hpd
  · exact hu
  · exact absurd (dvd_trans hpd hda) hndvd

theorem zsqrt3_irred_dvd_mul {p a b : ZSqrt3} (hp : Irred p) (h : Dvd p (a * b)) :
    Dvd p a ∨ Dvd p b := by
  by_cases ha : Dvd p a
  · exact Or.inl ha
  · exact Or.inr (zsqrt3_euclid_lemma (zsqrt3_coprime_of_irred_not_dvd hp ha) h)

theorem zsqrt3_coprime_mul_left {a b c : ZSqrt3} (hab : Coprime a c) (hbc : Coprime b c) :
    Coprime (a * b) c := by
  intro d hdab hdc
  rcases zsqrt3_coprime_bezout hab with ⟨u1, v1, h1⟩
  rcases zsqrt3_coprime_bezout hbc with ⟨u2, v2, h2⟩
  have h12 : (u1 * u2) * (a * b) + (u1 * a * v2 + v1 * u2 * b + v1 * v2 * c) * c = 1 := by
    have hm : (u1 * a + v1 * c) * (u2 * b + v2 * c) = 1 := by rw [h1, h2, one_mul]
    rw [← hm]; ext <;> simp only [HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add, add] <;> grind
  rcases hdab with ⟨k1, hk1⟩; rcases hdc with ⟨k2, hk2⟩
  refine ⟨u1 * u2 * k1 + (u1 * a * v2 + v1 * u2 * b + v1 * v2 * c) * k2, ?_⟩
  rw [← h12, hk1, hk2]; ext <;> simp only [HMul.hMul, Mul.mul, mul, HAdd.hAdd, Add.add, add] <;> grind

theorem zsqrt3_coprime_cube_left {a c : ZSqrt3} (hac : Coprime a c) :
    Coprime (a ^ 3) c := by
  rw [pow_three]
  exact zsqrt3_coprime_mul_left (zsqrt3_coprime_mul_left hac hac) hac

theorem zsqrt3_exists_irred_factor : ∀ (n : Nat) (z : ZSqrt3), natNorm z = n → 1 < n →
    ∃ p : ZSqrt3, Irred p ∧ Dvd p z := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hnz hn1
    by_cases hirr : Irred z
    · exact ⟨z, hirr, dvd_refl z⟩
    · unfold Irred at hirr
      have hnot : ¬ ∀ d : ZSqrt3, Dvd d z → IsUnit d ∨ Dvd z d := fun hall => hirr ⟨by omega, hall⟩
      have hex : ∃ d : ZSqrt3, Dvd d z ∧ ¬ IsUnit d ∧ ¬ Dvd z d := by
        by_cases h : ∃ d : ZSqrt3, Dvd d z ∧ ¬ IsUnit d ∧ ¬ Dvd z d
        · exact h
        · exfalso; apply hnot; intro d hd
          by_cases hu : IsUnit d
          · exact Or.inl hu
          · by_cases hzd : Dvd z d
            · exact Or.inr hzd
            · exact False.elim (h ⟨d, hd, hu, hzd⟩)
      rcases hex with ⟨d, ⟨c, hzc⟩, hnu, hnzd⟩
      have hprod : natNorm d * natNorm c = n := by rw [← natNorm_mul, ← hzc, hnz]
      have hd_gt1 : 1 < natNorm d := by
        have h0 : natNorm d ≠ 0 := by intro h; rw [h, Nat.zero_mul] at hprod; omega
        have h1 : natNorm d ≠ 1 := fun h => hnu ((isUnit_iff_natNorm_eq_one d).mpr h)
        omega
      have hc_gt1 : 1 < natNorm c := by
        have h0 : natNorm c ≠ 0 := by intro h; rw [h, Nat.mul_zero] at hprod; omega
        have h1 : natNorm c ≠ 1 := by
          intro h; rcases (isUnit_iff_natNorm_eq_one c).mpr h with ⟨w, hw⟩
          exact hnzd ⟨w, by rw [hzc, mul_assoc, hw, mul_one]⟩
        omega
      have hd_lt : natNorm d < n := by
        have := Nat.mul_le_mul_left (natNorm d) hc_gt1; omega
      rcases ih (natNorm d) hd_lt d rfl hd_gt1 with ⟨p, hpi, hpd⟩
      exact ⟨p, hpi, dvd_trans hpd ⟨c, hzc⟩⟩

theorem zsqrt3_coprime_comm {a b : ZSqrt3} (h : Coprime a b) : Coprime b a :=
  fun d hdb hda => h d hda hdb

theorem zsqrt3_coprime_of_dvd_left {a a' b : ZSqrt3} (hd : Dvd a' a) (hcop : Coprime a b) :
    Coprime a' b := fun d hda' hdb => hcop d (dvd_trans hda' hd) hdb

/-- **Coprime cube splitting in `Z[√3]`**:
    if `Coprime x y` and `x * y = u * z^3` (`IsUnit u`, `z ≠ 0`), then
    `∃ u1 w, IsUnit u1 ∧ x = u1 * w^3`. -/
theorem zsqrt3_coprime_mul_eq_cube :
    ∀ (n : Nat) (x y u z : ZSqrt3), natNorm z = n → 0 < n →
      IsUnit u → Coprime x y → x * y = u * z ^ 3 →
      ∃ u1 w : ZSqrt3, IsUnit u1 ∧ x = u1 * w ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y u z hnz hn0 hu hcop hxy
    by_cases hn1 : n = 1
    · have hzu : IsUnit z := (isUnit_iff_natNorm_eq_one z).mpr (by omega)
      have hz3u : IsUnit (z ^ 3) := by rw [pow_three]; exact isUnit_mul (isUnit_mul hzu hzu) hzu
      rcases isUnit_mul hu hz3u with ⟨w, hw⟩
      have hxu : IsUnit x := ⟨y * w, by rw [← mul_assoc, hxy, hw]⟩
      refine ⟨x, 1, hxu, ?_⟩
      have h13 : (1 : ZSqrt3) ^ 3 = 1 := by rw [pow_three, one_mul, one_mul]
      rw [h13, mul_one]
    · rcases zsqrt3_exists_irred_factor n z hnz (by omega) with ⟨p, hp, ⟨z', hz'⟩⟩
      have hp3_ne0 : p ^ 3 ≠ 0 := by
        intro h0; have hnp : natNorm (p ^ 3) = 0 := by rw [h0]; rfl
        rw [pow_three, natNorm_mul, natNorm_mul] at hnp
        have hp1 := hp.1
        have hpos3 : 0 < natNorm p * natNorm p * natNorm p :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        omega
      have hprod : natNorm p * natNorm z' = n := by rw [← natNorm_mul, ← hz', hnz]
      have hz'_pos : 0 < natNorm z' := by
        by_cases h0 : natNorm z' = 0
        · rw [h0, Nat.mul_zero] at hprod; omega
        · omega
      have hz'_lt : natNorm z' < n := by have := Nat.mul_le_mul_right (natNorm z') hp.1; omega
      have hp3_dvd : Dvd (p ^ 3) (x * y) := by
        refine ⟨u * z' ^ 3, ?_⟩
        rw [hxy, hz', mul_pow, ← mul_assoc u (p ^ 3), mul_comm u (p ^ 3), mul_assoc]
      have hp_dvd_xy : Dvd p (x * y) := dvd_trans (dvd_mul_left (p ^ 2) p) hp3_dvd
      rcases zsqrt3_irred_dvd_mul hp hp_dvd_xy with hpx | hpy
      · have hnp_y : ¬ Dvd p y := by
          intro hpy'; have := (isUnit_iff_natNorm_eq_one p).mp (hcop p hpx hpy'); have := hp.1; omega
        have hp3_x : Dvd (p ^ 3) x := by
          rw [mul_comm] at hp3_dvd
          exact zsqrt3_euclid_lemma (zsqrt3_coprime_cube_left (zsqrt3_coprime_of_irred_not_dvd hp hnp_y)) hp3_dvd
        rcases hp3_x with ⟨x', hx'⟩
        have hxy' : x' * y = u * z' ^ 3 := by
          apply mul_left_cancel hp3_ne0
          calc p ^ 3 * (x' * y) = x * y := by rw [← mul_assoc, ← hx']
            _ = u * (p ^ 3 * z' ^ 3) := by rw [hxy, hz', mul_pow]
            _ = p ^ 3 * (u * z' ^ 3) := by rw [← mul_assoc, mul_comm u (p ^ 3), mul_assoc]
        have hcop' := zsqrt3_coprime_of_dvd_left ⟨p ^ 3, by rw [hx', mul_comm]⟩ hcop
        rcases ih (natNorm z') hz'_lt x' y u z' rfl hz'_pos hu hcop' hxy' with ⟨u1, w, hu1, hw⟩
        refine ⟨u1, p * w, hu1, ?_⟩
        rw [hx', hw, mul_pow, ← mul_assoc (p ^ 3) u1, mul_comm (p ^ 3) u1, mul_assoc]
      · have hnp_x : ¬ Dvd p x := by
          intro hpx'; have := (isUnit_iff_natNorm_eq_one p).mp (hcop p hpx' hpy); have := hp.1; omega
        have hp3_y : Dvd (p ^ 3) y :=
          zsqrt3_euclid_lemma (zsqrt3_coprime_cube_left (zsqrt3_coprime_of_irred_not_dvd hp hnp_x)) hp3_dvd
        rcases hp3_y with ⟨y', hy'⟩
        have hxy' : x * y' = u * z' ^ 3 := by
          apply mul_left_cancel hp3_ne0
          calc p ^ 3 * (x * y') = x * y := by rw [← mul_assoc, mul_comm (p ^ 3) x, mul_assoc, ← hy']
            _ = u * (p ^ 3 * z' ^ 3) := by rw [hxy, hz', mul_pow]
            _ = p ^ 3 * (u * z' ^ 3) := by rw [← mul_assoc, mul_comm u (p ^ 3), mul_assoc]
        have hcop' := zsqrt3_coprime_comm (zsqrt3_coprime_of_dvd_left ⟨p ^ 3, by rw [hy', mul_comm]⟩ (zsqrt3_coprime_comm hcop))
        exact ih (natNorm z') hz'_lt x y' u z' rfl hz'_pos hu hcop' hxy'

/-! ### 4. Unit Classification Modulo Cubes in `Z[√3]` (`ε_0 ∈ {1, 2 + √3, 2 - √3}`) -/

def eta : ZSqrt3 := ⟨2, 1⟩
def etaInv : ZSqrt3 := ⟨2, -1⟩

theorem eta_mul_inv : eta * etaInv = 1 := by ext <;> decide
theorem etaInv_mul : etaInv * eta = 1 := by ext <;> decide

theorem unit_step_eta_mod_cubes {ε0 c : ZSqrt3} (hε : ε0 = 1 ∨ ε0 = eta ∨ ε0 = etaInv) :
    ∃ ε1 c1 : ZSqrt3, (ε1 = 1 ∨ ε1 = eta ∨ ε1 = etaInv) ∧ (ε0 * c ^ 3) * eta = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * eta = (ε0 * eta) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) eta, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨eta, c, Or.inr (Or.inl rfl), by rw [one_mul]⟩
  · refine ⟨etaInv, eta * c, Or.inr (Or.inr rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1
  · exact ⟨1, c, Or.inl rfl, by rw [etaInv_mul]⟩

theorem unit_step_etaInv_mod_cubes {ε0 c : ZSqrt3} (hε : ε0 = 1 ∨ ε0 = eta ∨ ε0 = etaInv) :
    ∃ ε1 c1 : ZSqrt3, (ε1 = 1 ∨ ε1 = eta ∨ ε1 = etaInv) ∧ (ε0 * c ^ 3) * etaInv = ε1 * c1 ^ 3 := by
  have hre : (ε0 * c ^ 3) * etaInv = (ε0 * etaInv) * c ^ 3 := by
    rw [mul_assoc, mul_comm (c ^ 3) etaInv, ← mul_assoc]
  rw [hre]
  rcases hε with rfl | rfl | rfl
  · exact ⟨etaInv, c, Or.inr (Or.inr rfl), by rw [one_mul]⟩
  · exact ⟨1, c, Or.inl rfl, by rw [eta_mul_inv]⟩
  · refine ⟨eta, etaInv * c, Or.inr (Or.inl rfl), ?_⟩
    rw [mul_pow, ← mul_assoc]
    congr 1

theorem unit_im_shrink_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) (hnorm : a * a - 3 * b * b = 1) :
    Int.natAbs (2 * b - a) < Int.natAbs b := by
  have h1 : b < a := by
    by_cases hle : a ≤ b
    · exfalso
      have hsq : a * a ≤ b * b := Int.mul_le_mul hle hle (by omega) (by omega)
      have hbb : 0 ≤ b * b := Int.mul_nonneg (by omega) (by omega)
      have h3 : 3 * b * b = 3 * (b * b) := by grind
      omega
    · omega
  have h2 : a ≤ 2 * b := by
    by_cases hle : 2 * b + 1 ≤ a
    · exfalso
      have hsq : (2 * b + 1) * (2 * b + 1) ≤ a * a := Int.mul_le_mul hle hle (by omega) (by omega)
      have h4 : (2 * b + 1) * (2 * b + 1) = 4 * (b * b) + 4 * b + 1 := by grind
      have h3 : 3 * b * b = 3 * (b * b) := by grind
      have hbb : 0 ≤ b * b := Int.mul_nonneg (by omega) (by omega)
      omega
    · omega
  omega

/-- Positive-real-part unit descent in `Z[√3]`. -/
theorem unit_pos_mod_cubes : ∀ (n : Nat) (u : ZSqrt3), Int.natAbs u.im = n → 0 < u.re → IsUnit u →
    ∃ ε0 c : ZSqrt3, (ε0 = 1 ∨ ε0 = eta ∨ ε0 = etaInv) ∧ u = ε0 * c ^ 3 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hni hre_pos hu
    have hnorm : u.re * u.re - 3 * u.im * u.im = 1 := (isUnit_iff_norm_eq_one u).mp hu
    by_cases hi0 : u.im = 0
    · have hre_1 : u.re = 1 := by
        rw [hi0] at hnorm
        have h1 : Int.natAbs u.re * Int.natAbs u.re = 1 := by
          have := Int.natAbs_mul_self (a := u.re)
          have : ((Int.natAbs u.re * Int.natAbs u.re : Nat) : Int) = 1 := by omega
          exact Int.ofNat.inj this
        have := Nat.eq_one_of_mul_eq_one_right h1; omega
      refine ⟨1, 1, Or.inl rfl, ?_⟩
      ext
      · rw [hre_1]; rfl
      · rw [hi0]; rfl
    · by_cases hipos : 0 < u.im
      · let u' := u * etaInv
        have hu'_im : u'.im = 2 * u.im - u.re := by
          show u.re * (-1) + u.im * 2 = 2 * u.im - u.re; grind
        have hu'_re : u'.re = 2 * u.re - 3 * u.im := by
          show u.re * 2 + 3 * u.im * (-1) = 2 * u.re - 3 * u.im; grind
        have hre'_pos : 0 < u'.re := by
          by_cases hle : 2 * u.re ≤ 3 * u.im
          · exfalso
            have hsq := Int.mul_le_mul hle hle (by omega) (by omega)
            have h4 : (2 * u.re) * (2 * u.re) = 4 * (u.re * u.re) := by grind
            have h9 : (3 * u.im) * (3 * u.im) = 9 * (u.im * u.im) := by grind
            have h3 : 3 * u.im * u.im = 3 * (u.im * u.im) := by grind
            have hbb : 0 ≤ u.im * u.im := Int.mul_nonneg (by omega) (by omega)
            omega
          · omega
        have hlt : Int.natAbs u'.im < n := by
          rw [hu'_im, ← hni]; exact unit_im_shrink_pos hre_pos hipos hnorm
        have hu'_u : IsUnit u' := isUnit_mul hu ⟨eta, etaInv_mul⟩
        rcases ih (Int.natAbs u'.im) hlt u' rfl hre'_pos hu'_u with ⟨ε0, c, hε, hu'eq⟩
        rcases unit_step_eta_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
        refine ⟨ε1, c1, hε1, ?_⟩
        rw [← hstep, ← hu'eq, mul_assoc, etaInv_mul, mul_one]
      · have hineg : u.im < 0 := by omega
        let u' := u * eta
        have hu'_im : u'.im = u.re + 2 * u.im := by
          show u.re * 1 + u.im * 2 = u.re + 2 * u.im; grind
        have hu'_re : u'.re = 2 * u.re + 3 * u.im := by
          show u.re * 2 + 3 * u.im * 1 = 2 * u.re + 3 * u.im; grind
        have hre'_pos : 0 < u'.re := by
          let m := -u.im
          by_cases hle : 2 * u.re ≤ 3 * m
          · exfalso
            have hsq := Int.mul_le_mul hle hle (by omega) (by omega)
            have h4 : (2 * u.re) * (2 * u.re) = 4 * (u.re * u.re) := by grind
            have h9 : (3 * m) * (3 * m) = 9 * (m * m) := by grind
            have h3 : 3 * u.im * u.im = 3 * (m * m) := by grind
            have hbb : 0 ≤ m * m := Int.mul_nonneg (by omega) (by omega)
            omega
          · omega
        have hlt : Int.natAbs u'.im < n := by
          let m := -u.im
          have hnorm' : u.re * u.re - 3 * m * m = 1 := by grind
          have hs := unit_im_shrink_pos hre_pos (by omega : 0 < m) hnorm'
          have h1 : Int.natAbs u'.im = Int.natAbs (2 * m - u.re) := by
            rw [hu'_im]; have : u.re + 2 * u.im = -(2 * m - u.re) := by omega
            rw [this, Int.natAbs_neg]
          have h2 : Int.natAbs m = n := by rw [← hni]; exact Int.natAbs_neg u.im
          omega
        have hu'_u : IsUnit u' := isUnit_mul hu ⟨etaInv, eta_mul_inv⟩
        rcases ih (Int.natAbs u'.im) hlt u' rfl hre'_pos hu'_u with ⟨ε0, c, hε, hu'eq⟩
        rcases unit_step_etaInv_mod_cubes hε with ⟨ε1, c1, hε1, hstep⟩
        refine ⟨ε1, c1, hε1, ?_⟩
        rw [← hstep, ← hu'eq, mul_assoc, eta_mul_inv, mul_one]

/-- Every unit `u` in `Z[√3]` reduces to `ε_0 * c^3` with `ε_0 ∈ {1, 2 + √3, 2 - √3}`. -/
theorem unit_mod_cubes (u : ZSqrt3) (hu : IsUnit u) :
    ∃ ε0 c : ZSqrt3, (ε0 = 1 ∨ ε0 = eta ∨ ε0 = etaInv) ∧ u = ε0 * c ^ 3 := by
  have hnorm : u.re * u.re - 3 * u.im * u.im = 1 := (isUnit_iff_norm_eq_one u).mp hu
  have hre_ne0 : u.re ≠ 0 := by
    intro h0; rw [h0] at hnorm
    have hbb : 0 ≤ u.im * u.im := by have := (Int.natAbs_mul_self (a := u.im)).symm; omega
    have h3 : 3 * u.im * u.im = 3 * (u.im * u.im) := by grind
    omega
  by_cases hre_pos : 0 < u.re
  · exact unit_pos_mod_cubes (Int.natAbs u.im) u rfl hre_pos hu
  · have hneg_u : IsUnit (neg u) := by
      rw [isUnit_iff_norm_eq_one]; unfold norm neg; grind
    rcases unit_pos_mod_cubes (Int.natAbs (neg u).im) (neg u) rfl (by show 0 < -u.re; omega) hneg_u with
      ⟨ε0, c, hε, hneg_eq⟩
    refine ⟨ε0, neg c, hε, ?_⟩
    have hneg_cube : (neg c) ^ 3 = neg (c ^ 3) := by
      rw [pow_three, pow_three]; ext <;> simp only [HMul.hMul, Mul.mul, mul, neg] <;> grind
    rw [hneg_cube]
    have h1 : ε0 * neg (c ^ 3) = neg (ε0 * c ^ 3) := by
      ext <;> simp only [HMul.hMul, Mul.mul, mul, neg] <;> grind
    rw [h1, ← hneg_eq]
    ext <;> simp only [neg] <;> omega

/-! ### 5. Main Theorems: `y^3 + 1 ≠ 3 v^2` (even `v ≠ 0`) and `4 x^2 ≠ 3 y^3 + 3` (even `x ≠ 0`) -/

/-- For even `v`, `1 + v√3` and `1 - v√3` are coprime in `Z[√3]`. -/
theorem coprime_one_pm_v_sqrt3 {v : Int} (hv : 2 ∣ v) :
    Coprime ⟨1, v⟩ ⟨1, -v⟩ := by
  intro d hd1 hd2
  have hsum : Dvd d ⟨2, 0⟩ := by
    have hadd : (⟨1, v⟩ : ZSqrt3) + ⟨1, -v⟩ = ⟨2, 0⟩ := by
      ext <;> simp only [HAdd.hAdd, Add.add, add] <;> grind
    rw [← hadd]; exact dvd_add hd1 hd2
  have hdvd4 : natNorm d ∣ 4 := by
    have := natNorm_dvd_of_dvd hsum
    have h4 : natNorm ⟨2, 0⟩ = 4 := rfl
    rwa [h4] at this
  have hdvd_odd : natNorm d ∣ natNorm ⟨1, v⟩ := natNorm_dvd_of_dvd hd1
  have hodd_norm : natNorm ⟨1, v⟩ % 2 = 1 := by
    rcases hv with ⟨w, rfl⟩
    have hnorm : norm ⟨1, 2 * w⟩ = 1 - 12 * w * w := by unfold norm; grind
    have hmod2 : (1 - 12 * w * w) % 2 = 1 := by
      have : 1 - 12 * w * w = 2 * (-6 * w * w) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; rfl
    unfold natNorm; rw [hnorm]; omega
  have hd_odd : natNorm d % 2 = 1 := by
    rcases hdvd_odd with ⟨k, hk⟩
    have : (natNorm d % 2 * (k % 2)) % 2 = 1 := by rw [← Nat.mul_mod, ← hk]; exact hodd_norm
    rcases (by omega : natNorm d % 2 = 0 ∨ natNorm d % 2 = 1) with h0 | h1
    · rw [h0] at this; simp at this
    · exact h1
  have hd_eq1 : natNorm d = 1 := by
    rcases hdvd4 with ⟨k, hk⟩
    have hle : natNorm d ≤ 4 := by
      cases k with
      | zero => simp at hk
      | succ k' =>
        have hmul := Nat.mul_le_mul_left (natNorm d) (Nat.succ_pos k')
        rw [Nat.mul_one, ← hk] at hmul
        exact hmul
    have : natNorm d = 1 ∨ natNorm d = 3 := by omega
    rcases this with h1 | h3
    · exact h1
    · rw [h3] at hk; omega
  exact (isUnit_iff_natNorm_eq_one d).mpr hd_eq1

/-- `2 * A^3 % 9` can never equal `1`. -/
theorem two_cube_mod9_ne_one (A : Int) : (2 * (A * A * A)) % 9 ≠ 1 := by
  have hmod : (2 * (A * A * A)) % 9 = (2 * ((A % 9) * (A % 9) * (A % 9))) % 9 := by
    let q := A / 9
    let r := A % 9
    have hq : A = 9 * q + r := by have := Int.emod_add_mul_ediv A 9; omega
    have hdiv : (9 : Int) ∣ (2 * (A * A * A) - 2 * (r * r * r)) := by
      refine ⟨2 * q * (81 * q * q + 27 * q * r + 3 * r * r), ?_⟩
      rw [hq]; grind
    rcases hdiv with ⟨k, hk⟩
    have : 2 * (A * A * A) = 9 * k + 2 * (r * r * r) := by omega
    rw [this, Int.mul_add_emod_self_left]
  rw [hmod]
  have hr_ge : 0 ≤ A % 9 := Int.emod_nonneg A (by omega)
  have hr_lt : A % 9 < 9 := Int.emod_lt_of_pos A (by omega)
  have hc : A % 9 = 0 ∨ A % 9 = 1 ∨ A % 9 = 2 ∨ A % 9 = 3 ∨ A % 9 = 4 ∨
            A % 9 = 5 ∨ A % 9 = 6 ∨ A % 9 = 7 ∨ A % 9 = 8 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- **Main Theorem 1**: For all integers `y, v` with `2 ∣ v` and `v ≠ 0`, `y^3 + 1 ≠ 3 * v^2`. -/
theorem cube_add_one_ne_three_sq_even (y v : Int) (hv_even : 2 ∣ v) (hv_ne0 : v ≠ 0) :
    y ^ 3 + 1 ≠ 3 * v ^ 2 := by
  intro heq
  have hy_ne0 : y ≠ 0 := by
    intro h0; rw [h0] at heq
    have h3 : (3 : Int) * v ^ 2 = 1 := by
      have : (0 : Int) ^ 3 = 0 := rfl; omega
    have : (3 * v ^ 2) % 3 = 0 := Int.mul_emod_right 3 _
    omega
  have hprod : (⟨1, v⟩ : ZSqrt3) * ⟨1, -v⟩ = (1 : ZSqrt3) * (ofInt (-y)) ^ 3 := by
    rw [one_mul, ofInt_pow]
    ext
    · simp only [HMul.hMul, Mul.mul, mul, ofInt]
      have hsq : v ^ 2 = v * v := by simp [Int.pow_succ, Int.pow_zero]
      have hcu1 : y ^ 3 = y * y * y := by simp [Int.pow_succ, Int.pow_zero]
      have hcu2 : (-y) ^ 3 = -(y * y * y) := by simp [Int.pow_succ, Int.pow_zero]; grind
      grind
    · simp only [HMul.hMul, Mul.mul, mul, ofInt]; grind
  have hz_pos : 0 < natNorm (ofInt (-y)) := by
    have hne : ofInt (-y) ≠ 0 := by
      intro h0
      have hre0 : -y = 0 := congrArg re h0
      omega
    by_cases h0 : natNorm (ofInt (-y)) = 0
    · exact absurd ((natNorm_eq_zero_iff _).mp h0) hne
    · omega
  have hcop := coprime_one_pm_v_sqrt3 hv_even
  rcases zsqrt3_coprime_mul_eq_cube (natNorm (ofInt (-y))) ⟨1, v⟩ ⟨1, -v⟩ 1 (ofInt (-y))
    rfl hz_pos ⟨1, one_mul 1⟩ hcop hprod with ⟨u, w, hu, hfac⟩
  rcases unit_mod_cubes u hu with ⟨ε0, c, hε, hueq⟩
  -- 1 + v√3 = ε0 * (c * w)^3
  let α := c * w
  have hmain : (⟨1, v⟩ : ZSqrt3) = ε0 * α ^ 3 := by
    rw [hfac, hueq, mul_assoc, ← mul_pow]
  let A := α.re
  let B := α.im
  have hcube_re : (α ^ 3).re = A * A * A + 9 * A * B * B := by
    rw [pow_three]; simp only [HMul.hMul, Mul.mul, mul, A, B]; grind
  have hcube_im : (α ^ 3).im = 3 * A * A * B + 3 * B * B * B := by
    rw [pow_three]; simp only [HMul.hMul, Mul.mul, mul, A, B]; grind
  rcases hε with rfl | rfl | rfl
  · -- Case ε0 = 1: 1 = A * (A^2 + 9 B^2) → A = 1, B = 0 → v = 0!
    rw [one_mul] at hmain
    have h1 : (1 : Int) = A * A * A + 9 * A * B * B := by
      have := congrArg re hmain; rwa [hcube_re] at this
    have hv_eq : v = 3 * A * A * B + 3 * B * B * B := by
      have := congrArg im hmain; rwa [hcube_im] at this
    have hfac1 : A * (A * A + 9 * B * B) = 1 := by grind
    have hA_dvd : Int.natAbs A * Int.natAbs (A * A + 9 * B * B) = 1 := by
      have := congrArg Int.natAbs hfac1
      rwa [Int.natAbs_mul] at this
    have hA1 : Int.natAbs A = 1 := Nat.eq_one_of_mul_eq_one_right hA_dvd
    have hB0 : B = 0 := by
      have hAA : A * A = 1 := by
        have := Int.natAbs_mul_self (a := A)
        rw [hA1] at this; exact this.symm
      have hBB_nn : 0 ≤ B * B := by have := (Int.natAbs_mul_self (a := B)).symm; omega
      have hpos_rhs : 1 ≤ A * A + 9 * B * B := by
        have h9 : 9 * B * B = 9 * (B * B) := by grind
        omega
      have hA_pos : A = 1 := by
        rcases (by omega : A = 1 ∨ A = -1) with h | h
        · exact h
        · rw [h] at hfac1; omega
      rw [hA_pos] at hfac1
      have hBB0 : B * B = 0 := by grind
      by_cases hb : B = 0
      · exact hb
      · exfalso
        have hpos := Int.natAbs_pos.mpr hb
        have := (Int.natAbs_mul_self (a := B)).symm
        have := Nat.mul_pos hpos hpos
        omega
    rw [hB0] at hv_eq
    have : v = 0 := by grind
    exact hv_ne0 this
  · -- Case ε0 = 2 + √3: real part gives 1 ≡ 2 * A^3 (mod 9), impossible!
    have hre1 : (1 : Int) = 2 * (α ^ 3).re + 3 * (α ^ 3).im := by
      have h0 : (1 : Int) = (eta * α ^ 3).re := congrArg re hmain
      have h2 : (eta * α ^ 3).re = 2 * (α ^ 3).re + 3 * (α ^ 3).im := by
        show 2 * (α ^ 3).re + 3 * 1 * (α ^ 3).im = 2 * (α ^ 3).re + 3 * (α ^ 3).im; grind
      exact h0.trans h2
    rw [hcube_re, hcube_im] at hre1
    have hmod9 : (2 * (A * A * A)) % 9 = 1 := by
      have : 2 * (A * A * A) = 9 * (-2 * A * B * B - A * A * B - B * B * B) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; rfl
    exact two_cube_mod9_ne_one A hmod9
  · -- Case ε0 = 2 - √3: real part gives 1 ≡ 2 * A^3 (mod 9), impossible!
    have hre1 : (1 : Int) = 2 * (α ^ 3).re - 3 * (α ^ 3).im := by
      have h0 : (1 : Int) = (etaInv * α ^ 3).re := congrArg re hmain
      have h2 : (etaInv * α ^ 3).re = 2 * (α ^ 3).re - 3 * (α ^ 3).im := by
        show 2 * (α ^ 3).re + 3 * (-1) * (α ^ 3).im = 2 * (α ^ 3).re - 3 * (α ^ 3).im; grind
      exact h0.trans h2
    rw [hcube_re, hcube_im] at hre1
    have hmod9 : (2 * (A * A * A)) % 9 = 1 := by
      have : 2 * (A * A * A) = 9 * (-2 * A * B * B + A * A * B + B * B * B) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; rfl
    exact two_cube_mod9_ne_one A hmod9

/-- **Main Theorem 2 (Completing `W_3(a_0) = 4 a_0^2 - 3` Cubic Exclusion)**:
    for all integers `x, y` with `2 ∣ x` and `x ≠ 0`, `4 * x^2 ≠ 3 * y^3 + 3`.
    Equivalently, `W_3(a_0) = 4 a_0^2 - 3 ≠ 3 * y^3` for every nonzero even `a_0`. -/
theorem four_sq_ne_three_cube_add_three (x y : Int) (hx_even : 2 ∣ x) (hx_ne0 : x ≠ 0) :
    4 * x ^ 2 ≠ 3 * y ^ 3 + 3 := by
  intro heq
  rcases hx_even with ⟨u, rfl⟩
  have h16 : 16 * u ^ 2 = 3 * (y ^ 3 + 1) := by
    have : 4 * (2 * u) ^ 2 = 16 * u ^ 2 := by simp [Int.pow_succ, Int.pow_zero]; grind
    omega
  -- 3 ∣ 16 * u^2 → 3 ∣ u
  have h3u : (3 : Int) ∣ u := by
    have hmod : (16 * (u * u)) % 3 = 0 := by
      have hsq : u ^ 2 = u * u := by simp [Int.pow_succ, Int.pow_zero]
      rw [← hsq, h16, Int.mul_emod_right]
    have hmod2 : (u % 3 * (u % 3)) % 3 = 0 := by
      have h1 : (16 * (u * u)) % 3 = (u * u) % 3 := by
        have : 16 * (u * u) = 3 * (5 * (u * u)) + (u * u) := by grind
        rw [this, Int.mul_add_emod_self_left]
      rw [h1, Int.mul_emod] at hmod
      exact hmod
    rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with h0 | h1 | h2
    · exact ⟨u / 3, by omega⟩
    · rw [h1] at hmod2; simp at hmod2
    · rw [h2] at hmod2; simp at hmod2
  rcases h3u with ⟨w, rfl⟩
  have hw_ne0 : w ≠ 0 := by intro h0; subst h0; exact hx_ne0 rfl
  have hv_eq : y ^ 3 + 1 = 3 * (4 * w) ^ 2 := by
    have h1 : 16 * (3 * w) ^ 2 = 3 * (3 * (4 * w) ^ 2) := by
      simp [Int.pow_succ, Int.pow_zero]; grind
    omega
  exact cube_add_one_ne_three_sq_even y (4 * w) ⟨2 * w, by omega⟩ (by omega) hv_eq


end ZSqrt3

end ChebyshevCubicComplete

/- ==================== embedded: lean\pure\ChebyshevPrimeTreeDescent.lean ==================== -/
/-
  ChebyshevPrimeTreeDescent.lean
  ------------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no sorry, no native_decide).

  Full divisor-lattice and prime-factor tree descent for powerful Chebyshev middle
  terms `T_m(a)` at arbitrary odd indices `m` in Erdős Problem 364.

  Main theorems (all verified over standard axioms [propext, Classical.choice, Quot.sound]):
  1. `powerful_chebT_divisor_away`:
     For ANY odd `m = (2k + 1) * r` and ANY `a : Int`, if `T_m(a)` is powerful,
     then BOTH `T_r(a)` and `W_k(T_r(a))` are `IsPowerfulAwayFrom (2k + 1)` —
     every prime `p ∤ (m / r)` dividing `T_r(a)` or `W_k(T_r(a))` divides it to at
     least the second power.
  2. `powerful_chebT_seed_single_prime_dvd_index`:
     For ANY odd `m` and ANY prime `p` with `p ∣ a` and `¬ p^2 ∣ a`,
     if `T_m(a)` is powerful, then `p ∣ m` (universal prime-propagation corollary).
  3. `powerful_chebT_coprime_divisor_both_powerful`:
     If `m = (2k + 1) * r` is odd, `T_m(a)` is powerful, and `gcd(T_r(a), 2k + 1) = 1`,
     then BOTH `T_r(a)` and `W_k(T_r(a))` are **completely powerful**; in particular,
     `gcd(a, m) = 1` forces `a` itself to be powerful (`powerful_chebT_coprime_seed_powerful`).
  4. `powerful_chebT_two_adic_lattice`:
     Exact 2-adic valuation invariance across the entire divisor lattice of any odd `m`:
     for every `r ∣ m`, `2^e ∣ T_m(a) ↔ 2^e ∣ T_r(a) ↔ 2^e ∣ a`, and if `2 ∣ a` and
     `T_m(a)` is powerful, then `4 ∣ T_r(a)` for EVERY divisor `r ∣ m`.
  5. `powerful_chebT_prime_power_tower`:
     For ANY odd prime `q = 2k + 1`, ANY `e, r : Nat`, and `m = q^e * r` (`m` odd),
     if `T_m(a)` is powerful, then for EVERY level `j ≤ e`, `T_{r * q^j}(a)` is
     `IsPowerfulAwayFrom q` (powerful at every prime `p ≠ q`), and for every `j < e`,
     the step quotient `W_k(T_{r * q^j}(a))` is `IsPowerfulAwayFrom q`; moreover, if
     `q ∣ T_{r * q^j}(a)`, the reduced quotient `Q_j = W_k(T_{r * q^j}(a)) / q` is
     **completely powerful** at all primes (including `q`).
-/

namespace ChebyshevPrimeTreeDescent

/-! ### 1. Core Definitions -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsPowerfulInt (x : Int) : Prop :=
  ∀ p : Nat, IsPrime p → (p : Int) ∣ x → ((p * p : Nat) : Int) ∣ x

/-- `x` is powerful at every prime `p` not dividing `S`. -/
def IsPowerfulAwayFrom (S : Nat) (x : Int) : Prop :=
  ∀ p : Nat, IsPrime p → ¬ (p ∣ S) → (p : Int) ∣ x → ((p * p : Nat) : Int) ∣ x

def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, a => a
  | n + 2, a => 2 * a * chebT (n + 1) a - chebT n a

def chebW : Nat → Int → Int
  | 0, _ => 1
  | 1, a => 4 * a * a - 3
  | k + 2, a => (4 * a * a - 2) * chebW (k + 1) a - chebW k a

/-! ### 2. Basic Prime & Divisibility Helpers -/

theorem dvd_mul_of_coprime_nat {a b c : Nat} (hcop : Nat.gcd a b = 1) (h : a ∣ b * c) : a ∣ c := by
  have h1 : a ∣ a * c := Nat.dvd_mul_right a c
  have h2 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd h1 h
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h2
  exact h2

theorem prime_dvd_mul_nat {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | heq
      · exact h1
      · exfalso; exact ha (by rw [← heq]; exact Nat.gcd_dvd_right p a)
    exact dvd_mul_of_coprime_nat hcop h

theorem prime_dvd_pow_nat {p q : Nat} (hp : IsPrime p) : ∀ e : Nat, p ∣ q ^ e → p ∣ q
  | 0, h => by
    rw [Nat.pow_zero] at h
    have := Nat.le_of_dvd (by decide) h; have := hp.1; omega
  | e + 1, h => by
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul_nat hp h with h1 | h2
    · exact prime_dvd_pow_nat hp e h1
    · exact h2

theorem prime_dvd_mul_int {p : Nat} (hp : IsPrime p) {x y : Int}
    (h : (p : Int) ∣ x * y) : (p : Int) ∣ x ∨ (p : Int) ∣ y := by
  have hnat : p ∣ (x * y).natAbs := Int.ofNat_dvd_left.mp h
  rw [Int.natAbs_mul] at hnat
  rcases prime_dvd_mul_nat hp hnat with hx | hy
  · exact Or.inl (Int.ofNat_dvd_left.mpr hx)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hy)

theorem prime_sq_dvd_mul_of_not_dvd {p : Nat} (hp : IsPrime p) {x y : Int}
    (h : ((p * p : Nat) : Int) ∣ x * y) (hny : ¬ (p : Int) ∣ y) :
    ((p * p : Nat) : Int) ∣ x := by
  have hnat : p * p ∣ x.natAbs * y.natAbs := by
    have := Int.ofNat_dvd_left.mp h
    rwa [Int.natAbs_mul] at this
  have hny_nat : ¬ p ∣ y.natAbs := fun hd => hny (Int.ofNat_dvd_left.mpr hd)
  have hcop : Nat.gcd p y.natAbs = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p y.natAbs) with h1 | heq
    · exact h1
    · exfalso; exact hny_nat (by rw [← heq]; exact Nat.gcd_dvd_right p y.natAbs)
  have hp_dvd_x : p ∣ x.natAbs := by
    have h1 : p ∣ y.natAbs * x.natAbs := by
      rw [Nat.mul_comm]
      exact Nat.dvd_trans (Nat.dvd_mul_right p p) hnat
    exact dvd_mul_of_coprime_nat hcop h1
  rcases hp_dvd_x with ⟨x', hx'⟩
  rw [hx'] at hnat
  have hp_pos : 0 < p := by have := hp.1; omega
  have hnat2 : p ∣ y.natAbs * x' := by
    rcases hnat with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : p * (y.natAbs * x') = p * (p * k) := by
      have : p * x' * y.natAbs = p * (y.natAbs * x') := by rw [Nat.mul_assoc, Nat.mul_comm x' y.natAbs]
      rw [← this, hk, Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left hp_pos h1
  have hp_dvd_x' : p ∣ x' := dvd_mul_of_coprime_nat hcop hnat2
  rcases hp_dvd_x' with ⟨x'', hx''⟩
  exact Int.ofNat_dvd_left.mpr ⟨x'', by rw [hx', hx'', Nat.mul_assoc]⟩

theorem isPowerfulAwayFrom_of_dvd {S1 S2 : Nat} {x : Int}
    (hd : S1 ∣ S2) (h : IsPowerfulAwayFrom S1 x) : IsPowerfulAwayFrom S2 x :=
  fun p hp hnd2 hpx => h p hp (fun h1 => hnd2 (Nat.dvd_trans h1 hd)) hpx

theorem isPowerfulAwayFrom_pow_iff {q e : Nat} {x : Int} (h : IsPowerfulAwayFrom (q ^ e) x) :
    IsPowerfulAwayFrom q x :=
  fun p hp hndq hpx => h p hp (fun hpe => hndq (prime_dvd_pow_nat hp e hpe)) hpx

/-! ### 3. Chebyshev Identities, Composition & 2-Adic Valuation Invariance -/

theorem chebT_step_two (a : Int) (n : Nat) :
    chebT (n + 4) a = (4 * a * a - 2) * chebT (n + 2) a - chebT n a := by
  have h1 : chebT (n + 4) a = 2 * a * chebT (n + 3) a - chebT (n + 2) a := rfl
  have h2 : chebT (n + 3) a = 2 * a * chebT (n + 2) a - chebT (n + 1) a := rfl
  have h3 : chebT (n + 2) a = 2 * a * chebT (n + 1) a - chebT n a := rfl
  grind

theorem chebT_odd_eq_mul_W (a : Int) :
    ∀ k : Nat, chebT (2 * k + 1) a = a * chebW k a
  | 0 => by simp [chebT, chebW]
  | 1 => by
    show chebT 3 a = a * chebW 1 a
    simp only [chebT, chebW]; grind
  | k + 2 => by
    have ih1 := chebT_odd_eq_mul_W a (k + 1)
    have ih0 := chebT_odd_eq_mul_W a k
    have hstep := chebT_step_two a (2 * k + 1)
    have heq4 : 2 * (k + 2) + 1 = (2 * k + 1) + 4 := by omega
    have heq2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [heq4, hstep, ← heq2, ih1, ih0]
    simp only [chebW]; grind

theorem chebW_mod_sq (a : Int) :
    ∀ k : Nat, (a * a) ∣ (chebW k a - (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int))
  | 0 => ⟨0, by simp [chebW]⟩
  | 1 => ⟨4, by simp only [chebW, Int.pow_one]; grind⟩
  | k + 2 => by
    rcases chebW_mod_sq a (k + 1) with ⟨q1, hq1⟩
    rcases chebW_mod_sq a k with ⟨q0, hq0⟩
    have hw1 : chebW (k + 1) a = a * a * q1 + (-1 : Int) ^ (k + 1) * ((2 * (k + 1) + 1 : Nat) : Int) := by omega
    have hw0 : chebW k a = a * a * q0 + (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int) := by omega
    have hs1 : (-1 : Int) ^ (k + 1) = -((-1 : Int) ^ k) := by rw [Int.pow_succ]; omega
    have hs2 : (-1 : Int) ^ (k + 2) = (-1 : Int) ^ k := by rw [Int.pow_succ, hs1]; omega
    refine ⟨4 * chebW (k + 1) a - 2 * q1 - q0, ?_⟩
    simp only [chebW]
    rw [hs2]
    have hsub : (4 * a * a - 2) * chebW (k + 1) a - chebW k a =
                4 * a * a * chebW (k + 1) a - 2 * chebW (k + 1) a - chebW k a := by grind
    rw [hsub]
    have hlin : 2 * chebW (k + 1) a + chebW k a =
                a * a * (2 * q1 + q0) - (-1 : Int) ^ k * ((2 * (k + 2) + 1 : Nat) : Int) := by
      rw [hw1, hw0, hs1]; grind
    grind

theorem chebW_is_odd (a : Int) : ∀ k : Nat, chebW k a % 2 = 1
  | 0 => by simp [chebW]
  | 1 => by
    unfold chebW
    have : 4 * a * a - 3 = 2 * (2 * a * a - 2) + 1 := by grind
    rw [this, Int.mul_add_emod_self_left]; decide
  | k + 2 => by
    have ih1 := chebW_is_odd a (k + 1)
    have ih0 := chebW_is_odd a k
    simp only [chebW]
    have h0 : chebW k a = 2 * (chebW k a / 2) + 1 := by
      have := Int.emod_add_mul_ediv (chebW k a) 2; omega
    have : (4 * a * a - 2) * chebW (k + 1) a - chebW k a =
           2 * ((2 * a * a - 1) * chebW (k + 1) a - (chebW k a / 2) - 1) + 1 := by
      rw [h0]; grind
    rw [this, Int.mul_add_emod_self_left]; decide

theorem chebT_add_sub (a : Int) :
    ∀ n m : Nat, m ≤ n →
      chebT (n + m) a + chebT (n - m) a = 2 * chebT n a * chebT m a := by
  intro n m
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    intro hle
    match m with
    | 0 => simp [chebT]; omega
    | 1 =>
      cases n with
      | zero => omega
      | succ n' =>
        have h1 : chebT (n' + 2) a = 2 * a * chebT (n' + 1) a - chebT n' a := rfl
        have h2 : n' + 1 + 1 = n' + 2 := by omega
        have h3 : n' + 1 - 1 = n' := by omega
        rw [h2, h3]; simp only [chebT]; grind
    | m' + 2 =>
      have hrec : chebT (m' + 2) a = 2 * a * chebT (m' + 1) a - chebT m' a := rfl
      have h1 := ih (m' + 1) (by omega) (n + 1) (by omega)
      have h2 := ih (m' + 1) (by omega) (n - 1) (by omega)
      have h3 := ih m' (by omega) n (by omega)
      have hn1 : chebT (n + 1) a + chebT (n - 1) a = 2 * chebT n a * chebT 1 a :=
        ih 1 (by omega) n (by omega)
      have he1 : (n + 1) + (m' + 1) = n + (m' + 2) := by omega
      have he2 : (n + 1) - (m' + 1) = n - m' := by omega
      have he3 : (n - 1) + (m' + 1) = n + m' := by omega
      have he4 : (n - 1) - (m' + 1) = n - (m' + 2) := by omega
      rw [he1, he2] at h1
      rw [he3, he4] at h2
      have hT1 : chebT 1 a = a := rfl
      rw [hT1] at hn1
      rw [hrec]; grind

theorem chebT_mul_compose (a : Int) (r : Nat) :
    ∀ q : Nat, chebT (q * r) a = chebT q (chebT r a)
  | 0 => by simp [chebT]
  | 1 => by simp [chebT]
  | q + 2 => by
    have ih1 := chebT_mul_compose a r (q + 1)
    have ih0 := chebT_mul_compose a r q
    have hadd := chebT_add_sub a ((q + 1) * r) r (by
      have : (q + 1) * r = q * r + r := Nat.succ_mul q r; omega)
    have h1 : (q + 1) * r + r = (q + 2) * r := by rw [Nat.succ_mul (q + 1) r]
    have h2 : (q + 1) * r - r = q * r := by rw [Nat.succ_mul q r, Nat.add_sub_cancel]
    rw [h1, h2] at hadd
    simp only [chebT]
    rw [← ih1, ← ih0]
    grind

private theorem neg_one_pow_sq (k : Nat) : (-1 : Int) ^ k * (-1 : Int) ^ k = 1 := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [Int.pow_succ]
    have : (-1 : Int) ^ n * -1 * ((-1 : Int) ^ n * -1) = (-1 : Int) ^ n * (-1 : Int) ^ n := by grind
    rw [this, ih]

theorem common_dvd_y_chebW_dvd_odd {d y : Int} {k : Nat}
    (h1 : d ∣ y) (h2 : d ∣ chebW k y) : d ∣ ((2 * k + 1 : Nat) : Int) := by
  rcases h1 with ⟨c1, hc1⟩
  rcases h2 with ⟨c2, hc2⟩
  rcases chebW_mod_sq y k with ⟨q, hq⟩
  have hval : (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int) = chebW k y - y * y * q := by omega
  have hdiv_signed : d ∣ ((-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := by
    refine ⟨c2 - c1 * y * q, ?_⟩
    rw [hval, hc2, hc1]; grind
  rcases hdiv_signed with ⟨m, hm⟩
  refine ⟨(-1 : Int) ^ k * m, ?_⟩
  have hsign := neg_one_pow_sq k
  calc ((2 * k + 1 : Nat) : Int)
      = ((-1 : Int) ^ k * (-1 : Int) ^ k) * ((2 * k + 1 : Nat) : Int) := by rw [hsign, Int.one_mul]
    _ = (-1 : Int) ^ k * ((-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := Int.mul_assoc _ _ _
    _ = (-1 : Int) ^ k * (d * m) := by rw [hm]
    _ = d * ((-1 : Int) ^ k * m) := Int.mul_left_comm _ _ _

theorem two_pow_dvd_of_mul_odd {a w : Int} (hw : w % 2 = 1) :
    ∀ e : Nat, ((2 ^ e : Nat) : Int) ∣ (a * w) → ((2 ^ e : Nat) : Int) ∣ a
  | 0, _ => ⟨a, by simp⟩
  | e + 1, hdvd => by
    have h2_aw : (2 : Int) ∣ (a * w) := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨((2 ^ e : Nat) : Int) * k, ?_⟩
      rw [hk, Nat.pow_succ, Int.natCast_mul]; grind
    have h2_a : (2 : Int) ∣ a := by
      have hp2 : IsPrime 2 := ⟨by decide, fun d hd => by
        have hle := Nat.le_of_dvd (by decide) hd
        have hpos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hd; rcases hd with ⟨k, hk⟩; simp at hk)
        omega⟩
      rcases prime_dvd_mul_int hp2 h2_aw with ha | hw2
      · exact ha
      · exfalso
        rcases hw2 with ⟨k, hk⟩
        have : w % 2 = 0 := by rw [hk]; exact Int.mul_emod_right 2 k
        omega
    rcases h2_a with ⟨a', ha'⟩
    have hprev : ((2 ^ e : Nat) : Int) ∣ (a' * w) := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [ha', Nat.pow_succ, Int.natCast_mul] at hk
      have hmul : (2 : Int) * (a' * w) = (2 : Int) * (((2 ^ e : Nat) : Int) * k) := by grind
      omega
    rcases two_pow_dvd_of_mul_odd hw e hprev with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [ha', hc, Nat.pow_succ, Int.natCast_mul]; grind

/-! ### 4. Divisor-Lattice Projection & Prime-Factor Tree Descent -/

/-- **Main Theorem 1 (Arbitrary Odd Divisor Projection)**:
    For ANY odd `m = (2k + 1) * r` and ANY `a : Int`, if `T_m(a)` is powerful,
    then BOTH `T_r(a)` and `W_k(T_r(a))` are powerful away from `2k + 1`
    (i.e. at every prime `p ∤ (2k + 1)`). -/
theorem powerful_chebT_divisor_away {k r : Nat} {a : Int}
    (hpow : IsPowerfulInt (chebT ((2 * k + 1) * r) a)) :
    IsPowerfulAwayFrom (2 * k + 1) (chebT r a) ∧
    IsPowerfulAwayFrom (2 * k + 1) (chebW k (chebT r a)) := by
  rw [chebT_mul_compose a r (2 * k + 1), chebT_odd_eq_mul_W (chebT r a) k] at hpow
  have hnot_common : ∀ p : Nat, IsPrime p → ¬ (p ∣ (2 * k + 1)) →
      (p : Int) ∣ chebT r a → (p : Int) ∣ chebW k (chebT r a) → False := by
    intro p _ hnd h1 h2
    exact hnd (Int.ofNat_dvd.mp (common_dvd_y_chebW_dvd_odd h1 h2))
  constructor
  · intro p hp hnd h1
    exact prime_sq_dvd_mul_of_not_dvd hp (hpow p hp (Int.dvd_mul_of_dvd_left h1))
      (hnot_common p hp hnd h1)
  · intro p hp hnd h2
    have hmul : ((p * p : Nat) : Int) ∣ chebW k (chebT r a) * chebT r a := by
      rw [Int.mul_comm]
      exact hpow p hp (Int.dvd_mul_of_dvd_right h2)
    exact prime_sq_dvd_mul_of_not_dvd hp hmul (fun h1 => hnot_common p hp hnd h1 h2)

/-- **Corollary 1 (Universal Seed Prime Propagation)**:
    For ANY odd `m = 2k + 1` and ANY prime `p` dividing `a` exactly once (`p ∣ a` and `¬ p^2 ∣ a`),
    if `T_m(a)` is powerful, then `p ∣ m`. -/
theorem powerful_chebT_seed_single_prime_dvd_index {k p : Nat} {a : Int}
    (hp : IsPrime p) (hpa : (p : Int) ∣ a) (hnp2a : ¬ ((p * p : Nat) : Int) ∣ a)
    (hpow : IsPowerfulInt (chebT (2 * k + 1) a)) :
    p ∣ (2 * k + 1) := by
  have hpow' : IsPowerfulInt (chebT ((2 * k + 1) * 1) a) := by
    rwa [Nat.mul_one]
  have ⟨haway, _⟩ := powerful_chebT_divisor_away hpow'
  have hT1 : chebT 1 a = a := rfl
  rw [hT1] at haway
  by_cases hd : p ∣ (2 * k + 1)
  · exact hd
  · exact absurd (haway p hp hd hpa) hnp2a

/-- **Corollary 2 (Coprime Divisor Powerfulness)**:
    If `m = (2k + 1) * r` is odd, `T_m(a)` is powerful, and `gcd(T_r(a).natAbs, 2k + 1) = 1`,
    then BOTH `T_r(a)` and `W_k(T_r(a))` are **completely powerful**. -/
theorem powerful_chebT_coprime_divisor_both_powerful {k r : Nat} {a : Int}
    (hcop : Nat.gcd (chebT r a).natAbs (2 * k + 1) = 1)
    (hpow : IsPowerfulInt (chebT ((2 * k + 1) * r) a)) :
    IsPowerfulInt (chebT r a) ∧ IsPowerfulInt (chebW k (chebT r a)) := by
  have ⟨hawayT, hawayW⟩ := powerful_chebT_divisor_away hpow
  constructor
  · intro p hp hpt
    have hnd : ¬ (p ∣ (2 * k + 1)) := by
      intro hd
      have h1 : p ∣ Nat.gcd (chebT r a).natAbs (2 * k + 1) :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpt) hd
      rw [hcop] at h1
      have := Nat.le_of_dvd (by decide) h1; have := hp.1; omega
    exact hawayT p hp hnd hpt
  · intro p hp hpw
    by_cases hd : p ∣ (2 * k + 1)
    · -- Even if p ∣ (2k + 1), p cannot divide T_r(a) by hcop, so p^2 ∣ W_k(T_r(a)) directly!
      have hnotT : ¬ (p : Int) ∣ chebT r a := by
        intro hpt
        have h1 : p ∣ Nat.gcd (chebT r a).natAbs (2 * k + 1) :=
          Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpt) hd
        rw [hcop] at h1
        have := Nat.le_of_dvd (by decide) h1; have := hp.1; omega
      rw [chebT_mul_compose a r (2 * k + 1), chebT_odd_eq_mul_W (chebT r a) k] at hpow
      have hmul : ((p * p : Nat) : Int) ∣ chebW k (chebT r a) * chebT r a := by
        rw [Int.mul_comm]
        exact hpow p hp (Int.dvd_mul_of_dvd_right hpw)
      exact prime_sq_dvd_mul_of_not_dvd hp hmul hnotT
    · exact hawayW p hp hd hpw

/-- Specialization to `r = 1`: if `gcd(|a|, 2k + 1) = 1` and `T_{2k+1}(a)` is powerful,
    then BOTH `a` and `W_k(a)` are completely powerful. -/
theorem powerful_chebT_coprime_seed_powerful {k : Nat} {a : Int}
    (hcop : Nat.gcd a.natAbs (2 * k + 1) = 1)
    (hpow : IsPowerfulInt (chebT (2 * k + 1) a)) :
    IsPowerfulInt a ∧ IsPowerfulInt (chebW k a) := by
  have hpow' : IsPowerfulInt (chebT ((2 * k + 1) * 1) a) := by rwa [Nat.mul_one]
  exact powerful_chebT_coprime_divisor_both_powerful (r := 1) hcop hpow'

/-- **Main Theorem 2 (Exact 2-Adic Valuation Invariance Across the Entire Divisor Lattice)**:
    For ANY odd `m = (2k + 1) * r` and ANY `e : Nat`,
    `2^e ∣ T_m(a) ↔ 2^e ∣ T_r(a)`.
    In particular, if `2 ∣ a` and `T_m(a)` is powerful, then `4 ∣ T_r(a)` for EVERY divisor `r ∣ m`. -/
theorem chebT_divisor_two_pow_dvd_iff (a : Int) (k r e : Nat) :
    ((2 ^ e : Nat) : Int) ∣ chebT ((2 * k + 1) * r) a ↔ ((2 ^ e : Nat) : Int) ∣ chebT r a := by
  rw [chebT_mul_compose a r (2 * k + 1), chebT_odd_eq_mul_W (chebT r a) k]
  constructor
  · exact two_pow_dvd_of_mul_odd (chebW_is_odd (chebT r a) k) e
  · exact Int.dvd_mul_of_dvd_left

theorem powerful_chebT_even_seed_four_dvd_all_divisors {k r : Nat} {a : Int}
    (hodd_r : r % 2 = 1) (ha_even : (2 : Int) ∣ a)
    (hpow : IsPowerfulInt (chebT ((2 * k + 1) * r) a)) :
    (4 : Int) ∣ chebT r a := by
  have ⟨hawayT, _⟩ := powerful_chebT_divisor_away hpow
  have hp2 : IsPrime 2 := ⟨by decide, fun d hd => by
    have hle := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hd; rcases hd with ⟨c, hc⟩; simp at hc)
    omega⟩
  have hnd2 : ¬ (2 ∣ (2 * k + 1)) := by omega
  have h2_Tr : (2 : Int) ∣ chebT r a := by
    let kr := r / 2
    have hr : r = (2 * kr + 1) * 1 := by omega
    rw [hr]
    exact (chebT_divisor_two_pow_dvd_iff a kr 1 1).mpr ha_even
  exact hawayT 2 hp2 hnd2 h2_Tr

/-- **Main Theorem 3 (Prime-Power Tower Descent)**:
    For ANY odd prime `q = 2k + 1`, ANY `e, r : Nat`, and `m = q^e * r`,
    if `T_m(a)` is powerful, then:
    (a) For EVERY `j ≤ e`, `T_{q^j * r}(a)` is `IsPowerfulAwayFrom q`;
    (b) For EVERY `j < e`, the step quotient `W_k(T_{q^j * r}(a))` is `IsPowerfulAwayFrom q`;
    (c) For EVERY `j < e`, if `q ∣ T_{q^j * r}(a)`, then `W_k(T_{q^j * r}(a)) = q * Q`
        where `Q` is **completely powerful** (at ALL primes, including `q`!). -/
theorem powerful_chebT_prime_power_tower {k e r : Nat} {a : Int}
    (hpow : IsPowerfulInt (chebT ((2 * k + 1) ^ e * r) a)) :
    (∀ j : Nat, j ≤ e → IsPowerfulAwayFrom (2 * k + 1) (chebT ((2 * k + 1) ^ j * r) a)) ∧
    (∀ j : Nat, j < e → IsPowerfulAwayFrom (2 * k + 1) (chebW k (chebT ((2 * k + 1) ^ j * r) a))) ∧
    (∀ j : Nat, j < e → ((2 * k + 1 : Nat) : Int) ∣ chebT ((2 * k + 1) ^ j * r) a →
      ∃ Q : Int,
        chebW k (chebT ((2 * k + 1) ^ j * r) a) = ((2 * k + 1 : Nat) : Int) * Q ∧
        IsPowerfulInt Q) := by
  let q := 2 * k + 1
  have hodd_pow : ∀ d : Nat, q ^ d % 2 = 1 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]
      have hq2 : q % 2 = 1 := by dsimp only [q]; omega
      rw [hq2]
  have haway_level : ∀ j : Nat, j ≤ e → IsPowerfulAwayFrom q (chebT (q ^ j * r) a) := by
    intro j hj
    let d := e - j
    have heq : q ^ e * r = q ^ d * (q ^ j * r) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      congr 2; omega
    have hd_odd : q ^ d % 2 = 1 := hodd_pow d
    let kd := q ^ d / 2
    have hqd : q ^ d = 2 * kd + 1 := by omega
    have hpow' : IsPowerfulInt (chebT ((2 * kd + 1) * (q ^ j * r)) a) := by
      rw [← hqd, ← heq]; exact hpow
    have ⟨haway, _⟩ := powerful_chebT_divisor_away hpow'
    rw [← hqd] at haway
    exact isPowerfulAwayFrom_pow_iff haway
  have haway_W : ∀ j : Nat, j < e → IsPowerfulAwayFrom q (chebW k (chebT (q ^ j * r) a)) := by
    intro j hj
    have hT_next : IsPowerfulAwayFrom q (chebT (q ^ (j + 1) * r) a) := haway_level (j + 1) hj
    have hstep : chebT (q ^ (j + 1) * r) a = chebT (q ^ j * r) a * chebW k (chebT (q ^ j * r) a) := by
      have hm : q ^ (j + 1) * r = (2 * k + 1) * (q ^ j * r) := by
        rw [Nat.pow_succ, Nat.mul_comm (q ^ j) q, Nat.mul_assoc]
      rw [hm, chebT_mul_compose a (q ^ j * r) (2 * k + 1), chebT_odd_eq_mul_W]
    rw [hstep] at hT_next
    intro p hp hndq hpw
    have hnotT : ¬ (p : Int) ∣ chebT (q ^ j * r) a := by
      intro hpt
      have hdiv_q : p ∣ q := Int.ofNat_dvd.mp (common_dvd_y_chebW_dvd_odd hpt hpw)
      exact hndq hdiv_q
    have hmul : ((p * p : Nat) : Int) ∣ chebW k (chebT (q ^ j * r) a) * chebT (q ^ j * r) a := by
      rw [Int.mul_comm]
      exact hT_next p hp hndq (Int.dvd_mul_of_dvd_right hpw)
    exact prime_sq_dvd_mul_of_not_dvd hp hmul hnotT
  refine ⟨haway_level, haway_W, ?_⟩
  intro j hj hq_dvd
  rcases hq_dvd with ⟨z, hz⟩
  -- W_k(q * z) = q * Q with Q ≡ (-1)^k (mod q * z^2)
  rcases chebW_mod_sq ((q : Int) * z) k with ⟨m, hm⟩
  let Q : Int := (q : Int) * z * z * m + (-1 : Int) ^ k
  have hQ_eq : chebW k (chebT (q ^ j * r) a) = (q : Int) * Q := by
    rw [hz]
    have h1 : chebW k ((q : Int) * z) = ((q : Int) * z) * ((q : Int) * z) * m + (-1 : Int) ^ k * (q : Int) := by
      dsimp only [q] at hm ⊢; omega
    dsimp only [Q]; rw [h1]; grind
  refine ⟨Q, hQ_eq, ?_⟩
  intro p hp hpQ
  have hndq : ¬ (p ∣ q) := by
    intro hpq
    have hp_sgn : (p : Int) ∣ ((-1 : Int) ^ k) := by
      rcases hpQ with ⟨cQ, hcQ⟩
      rcases hpq with ⟨cq, hcq⟩
      refine ⟨cQ - (cq : Int) * z * z * m, ?_⟩
      have : (-1 : Int) ^ k = Q - (q : Int) * z * z * m := by dsimp only [Q]; omega
      rw [this, hcQ, hcq, Int.natCast_mul]; grind
    rcases hp_sgn with ⟨c, hc⟩
    have hdiv1 : (p : Int) ∣ 1 := by
      refine ⟨(-1 : Int) ^ k * c, ?_⟩
      calc (1 : Int) = (-1 : Int) ^ k * (-1 : Int) ^ k := (neg_one_pow_sq k).symm
        _ = (-1 : Int) ^ k * ((p : Int) * c) := by rw [hc]
        _ = (p : Int) * ((-1 : Int) ^ k * c) := Int.mul_left_comm _ _ _
    have h1_nat : p ∣ 1 := Int.ofNat_dvd.mp hdiv1
    have := Nat.le_of_dvd (by decide) h1_nat; have := hp.1; omega
  have hW_pow := haway_W j hj p hp hndq (by rw [hQ_eq]; exact Int.dvd_mul_of_dvd_right hpQ)
  rw [hQ_eq, Int.mul_comm] at hW_pow
  have hndq_int : ¬ (p : Int) ∣ (q : Int) := fun h => hndq (Int.ofNat_dvd.mp h)
  exact prime_sq_dvd_mul_of_not_dvd hp hW_pow hndq_int


end ChebyshevPrimeTreeDescent

namespace ChebyshevBarrierUnified

/-! ### 1. Bridges between the embedded modules -/

private theorem chebT_S_C (n : Nat) (y : Int) :
    ChebyshevOddPrimeSplitting.chebT n y = ChebyshevCompositeWpTheory.chebT n y := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      simp only [ChebyshevOddPrimeSplitting.chebT, ChebyshevCompositeWpTheory.chebT]
      rw [ih (n + 1) (by omega), ih n (by omega)]

private theorem chebWk_S_C : ∀ (k : Nat) (y : Int),
    ChebyshevOddPrimeSplitting.chebW k y = ChebyshevCompositeWpTheory.chebWk k y := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro y
    match k with
    | 0 => rfl
    | 1 => simp [ChebyshevOddPrimeSplitting.chebW, ChebyshevCompositeWpTheory.chebWk,
        Int.pow_succ, Int.pow_zero, Int.mul_assoc]
    | k + 2 =>
      simp only [ChebyshevOddPrimeSplitting.chebW, ChebyshevCompositeWpTheory.chebWk]
      rw [ih (k + 1) (by omega) y, ih k (by omega) y]
      simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]

private theorem chebWk_Sq_C : ∀ (k : Nat) (y : Int),
    ChebyshevCompositeSquareReduction.chebW k y =
      ChebyshevCompositeWpTheory.chebWk k y := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro y
    match k with
    | 0 => rfl
    | 1 => simp [ChebyshevCompositeSquareReduction.chebW,
        ChebyshevCompositeWpTheory.chebWk, Int.pow_succ, Int.pow_zero, Int.mul_assoc]
    | k + 2 =>
      simp only [ChebyshevCompositeSquareReduction.chebW,
        ChebyshevCompositeWpTheory.chebWk]
      rw [ih (k + 1) (by omega) y, ih k (by omega) y]
      simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]

private theorem chebWk_R_C : ∀ (k : Nat) (y : Int),
    ChebyshevOddSquareRunge.chebWk k y =
      ChebyshevCompositeWpTheory.chebWk k y := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro y
    match k with
    | 0 => rfl
    | 1 => simp [ChebyshevOddSquareRunge.chebWk,
        ChebyshevCompositeWpTheory.chebWk, Int.pow_succ, Int.pow_zero, Int.mul_assoc]
    | k + 2 =>
      simp only [ChebyshevOddSquareRunge.chebWk, ChebyshevCompositeWpTheory.chebWk]
      rw [ih (k + 1) (by omega) y, ih k (by omega) y]
      simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]

private theorem chebWk_G1_C : ∀ (k : Nat) (y : Int),
    ChebyshevOddSquareGeneral.chebWk k y =
      ChebyshevCompositeWpTheory.chebWk k y := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro y
    match k with
    | 0 => rfl
    | 1 => simp [ChebyshevOddSquareGeneral.chebWk,
        ChebyshevCompositeWpTheory.chebWk, Int.pow_succ, Int.pow_zero, Int.mul_assoc]
    | k + 2 =>
      simp only [ChebyshevOddSquareGeneral.chebWk, ChebyshevCompositeWpTheory.chebWk]
      rw [ih (k + 1) (by omega) y, ih k (by omega) y]
      simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]

private theorem chebWk_G2_C : ∀ (k : Nat) (y : Int),
    ChebyshevOddSquareGeneral2.chebWk k y =
      ChebyshevCompositeWpTheory.chebWk k y := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro y
    match k with
    | 0 => rfl
    | 1 => simp [ChebyshevOddSquareGeneral2.chebWk,
        ChebyshevCompositeWpTheory.chebWk, Int.pow_succ, Int.pow_zero, Int.mul_assoc]
    | k + 2 =>
      simp only [ChebyshevOddSquareGeneral2.chebWk, ChebyshevCompositeWpTheory.chebWk]
      rw [ih (k + 1) (by omega) y, ih k (by omega) y]
      simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]

private theorem chebW_R_C {n : Nat} (hn : n % 2 = 1) (y : Int) :
    ChebyshevOddSquareRunge.chebW n y = ChebyshevCompositeWpTheory.chebW n y := by
  have hdiv : n / 2 = (n - 1) / 2 := by omega
  simp only [ChebyshevOddSquareRunge.chebW, ChebyshevCompositeWpTheory.chebW, hdiv]
  exact chebWk_R_C ((n - 1) / 2) y

private theorem chebW_G1_C {n : Nat} (hn : n % 2 = 1) (y : Int) :
    ChebyshevOddSquareGeneral.chebW n y = ChebyshevCompositeWpTheory.chebW n y := by
  have hdiv : n / 2 = (n - 1) / 2 := by omega
  simp only [ChebyshevOddSquareGeneral.chebW, ChebyshevCompositeWpTheory.chebW, hdiv]
  exact chebWk_G1_C ((n - 1) / 2) y

private theorem chebW_G2_C {n : Nat} (hn : n % 2 = 1) (y : Int) :
    ChebyshevOddSquareGeneral2.chebW n y = ChebyshevCompositeWpTheory.chebW n y := by
  have hdiv : n / 2 = (n - 1) / 2 := by omega
  simp only [ChebyshevOddSquareGeneral2.chebW, ChebyshevCompositeWpTheory.chebW, hdiv]
  exact chebWk_G2_C ((n - 1) / 2) y

private theorem isPrime_S_C {p : Nat} :
    ChebyshevOddPrimeSplitting.IsPrime p ↔ ChebyshevCompositeWpTheory.IsPrime p := by
  unfold ChebyshevOddPrimeSplitting.IsPrime ChebyshevCompositeWpTheory.IsPrime
  exact Iff.rfl

private theorem natSquareCast (q : Nat) :
    ((q * q : Nat) : Int) = (q : Int) ^ 2 := by
  push_cast
  simp [Int.pow_succ, Int.pow_zero]

private theorem isPowerful_S_C {x : Int} :
    ChebyshevOddPrimeSplitting.IsPowerfulInt x ↔ ChebyshevCompositeWpTheory.Powerful x := by
  constructor
  · intro h q hq hqd
    have hq' : ChebyshevOddPrimeSplitting.IsPrime q := isPrime_S_C.mpr hq
    have hqq := h q hq' hqd
    rw [natSquareCast q] at hqq
    exact hqq
  · intro h p hp hpd
    have hp' : ChebyshevCompositeWpTheory.IsPrime p := isPrime_S_C.mp hp
    have hpp := h p hp' hpd
    rw [natSquareCast p]
    exact hpp

private theorem chebW_S_C {k : Nat} (y : Int) :
    ChebyshevOddPrimeSplitting.chebW k y =
      ChebyshevCompositeWpTheory.chebW (2 * k + 1) y := by
  unfold ChebyshevCompositeWpTheory.chebW
  have hk : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hk]
  exact chebWk_S_C k y

private theorem chebT_T_C (n : Nat) (y : Int) :
    ChebyshevPrimeTreeDescent.chebT n y = ChebyshevCompositeWpTheory.chebT n y := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      simp only [ChebyshevPrimeTreeDescent.chebT, ChebyshevCompositeWpTheory.chebT]
      rw [ih (n + 1) (by omega), ih n (by omega)]

private theorem chebWk_T_C : ∀ (k : Nat) (y : Int),
    ChebyshevPrimeTreeDescent.chebW k y = ChebyshevCompositeWpTheory.chebWk k y := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro y
    match k with
    | 0 => rfl
    | 1 => simp [ChebyshevPrimeTreeDescent.chebW, ChebyshevCompositeWpTheory.chebWk,
        Int.pow_succ, Int.pow_zero, Int.mul_assoc]
    | k + 2 =>
      simp only [ChebyshevPrimeTreeDescent.chebW, ChebyshevCompositeWpTheory.chebWk]
      rw [ih (k + 1) (by omega) y, ih k (by omega) y]
      simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]

private theorem chebW_T_C {k : Nat} (y : Int) :
    ChebyshevPrimeTreeDescent.chebW k y =
      ChebyshevCompositeWpTheory.chebW (2 * k + 1) y := by
  unfold ChebyshevCompositeWpTheory.chebW
  have hk : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hk]
  exact chebWk_T_C k y

private theorem isPrime_T_C {p : Nat} :
    ChebyshevPrimeTreeDescent.IsPrime p ↔ ChebyshevCompositeWpTheory.IsPrime p := by
  unfold ChebyshevPrimeTreeDescent.IsPrime ChebyshevCompositeWpTheory.IsPrime
  exact Iff.rfl

private theorem isPowerful_T_C {x : Int} :
    ChebyshevPrimeTreeDescent.IsPowerfulInt x ↔ ChebyshevCompositeWpTheory.Powerful x := by
  constructor
  · intro h q hq hqd
    have hq' : ChebyshevPrimeTreeDescent.IsPrime q := isPrime_T_C.mpr hq
    have hqq := h q hq' hqd
    rw [natSquareCast q] at hqq
    exact hqq
  · intro h p hp hpd
    have hp' : ChebyshevCompositeWpTheory.IsPrime p := isPrime_T_C.mp hp
    have hpp := h p hp' hpd
    rw [natSquareCast p]
    exact hpp

private theorem chebW_five_eq_W5 (y : Int) :
    ChebyshevCompositeWpTheory.chebW 5 y = W5EndToEnd.chebW5 y := by
  simp [ChebyshevCompositeWpTheory.chebW, ChebyshevCompositeWpTheory.chebWk,
    W5EndToEnd.chebW5, Int.pow_succ, Int.pow_zero]
  grind

private theorem chebW_three_eq_Ex (y : Int) :
    ChebyshevCompositeWpTheory.chebW 3 y = ChebyshevCubicExclusion.chebW3 y := rfl

private theorem even_ne_zero_abs {y : Int} (h2 : 2 ∣ y) (h0 : y ≠ 0) :
    2 ≤ y.natAbs := by
  rcases h2 with ⟨z, rfl⟩
  have hz : z ≠ 0 := by
    intro hz
    apply h0
    rw [hz]
    rfl
  have h1 : 1 ≤ z.natAbs := by
    have : 0 < z.natAbs := Int.natAbs_pos.mpr hz
    omega
  have hm : (2 * z).natAbs = 2 * z.natAbs := by
    simpa using Int.natAbs_mul (2 : Int) z
  omega

private theorem abs_ge_two_of_natAbs {y : Int} (h : 2 ≤ y.natAbs) :
    2 ≤ y ∨ y ≤ -2 := by
  by_cases hy : 0 ≤ y
  · left
    have h1 : (y.natAbs : Int) = y := Int.natAbs_of_nonneg hy
    omega
  · right
    have hpos : 0 ≤ -y := by omega
    have h1 : ((-y).natAbs : Int) = -y := Int.natAbs_of_nonneg hpos
    have h2 : (-y).natAbs = y.natAbs := Int.natAbs_neg y
    omega

private theorem isPrime_two_C : ChebyshevCompositeWpTheory.IsPrime 2 := by
  unfold ChebyshevCompositeWpTheory.IsPrime
  refine ⟨by decide, ?_⟩
  intro d hd
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact absurd hd (by decide)
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem odd_of_mul_odd_right {p m : Nat} (hp : p % 2 = 1)
    (h : (p * m) % 2 = 1) : m % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · exfalso
    rw [Nat.mul_mod, hp, h0] at h
    simp at h
  · exact h1

/-! ### 2. Non-square range theorem (Entries 046/052/057) -/

/-- Non-squareness of `W_n(y)` for odd `3 ≤ n ≤ 33` and `|y| ≥ 2`, packaged from
    the Runge-module, General-module and General2-module case theorems. -/
theorem chebW_not_square_of_runge_range {n : Nat} {y v : Int}
    (hn : n % 2 = 1) (h3 : 3 ≤ n) (h33 : n ≤ 33) (hy : 2 ≤ y.natAbs) :
    ChebyshevCompositeWpTheory.chebW n y ≠ v ^ 2 := by
  have hcases : n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨
      n = 15 ∨ n = 17 ∨ n = 19 ∨ n = 21 ∨ n = 23 ∨ n = 25 ∨ n = 27 ∨
      n = 29 ∨ n = 31 ∨ n = 33 := by omega
  have hAbs : (2 : Int) ≤ y ∨ y ≤ -2 := abs_ge_two_of_natAbs hy
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := ChebyshevOddSquareRunge.chebW3_not_square (y := y) (v := v) hAbs
    rwa [chebW_R_C (n := 3) (by decide) y] at h
  · have h := ChebyshevOddSquareRunge.chebW5_not_square (y := y) (v := v) hAbs
    rwa [chebW_R_C (n := 5) (by decide) y] at h
  · have h := ChebyshevOddSquareRunge.chebW7_not_square (y := y) (v := v) hAbs
    rwa [chebW_R_C (n := 7) (by decide) y] at h
  · have h := ChebyshevOddSquareRunge.chebW9_not_square (y := y) (v := v) hAbs
    rwa [chebW_R_C (n := 9) (by decide) y] at h
  · have h := ChebyshevOddSquareRunge.chebW11_not_square (y := y) (v := v) hAbs
    rwa [chebW_R_C (n := 11) (by decide) y] at h
  · have h := ChebyshevOddSquareRunge.chebW13_not_square (y := y) (v := v) hAbs
    rwa [chebW_R_C (n := 13) (by decide) y] at h
  · have h := ChebyshevOddSquareGeneral.chebW15_not_square (y := y) (v := v) hAbs
    rwa [chebW_G1_C (n := 15) (by decide) y] at h
  · have h := ChebyshevOddSquareGeneral.chebW17_not_square (y := y) (v := v) hAbs
    rwa [chebW_G1_C (n := 17) (by decide) y] at h
  · have h := ChebyshevOddSquareGeneral.chebW19_not_square (y := y) (v := v) hAbs
    rwa [chebW_G1_C (n := 19) (by decide) y] at h
  · have h := ChebyshevOddSquareGeneral.chebW21_not_square (y := y) (v := v) hAbs
    rwa [chebW_G1_C (n := 21) (by decide) y] at h
  · have h := ChebyshevOddSquareGeneral2.chebW23_not_square (y := y) (v := v) hAbs
    rwa [chebW_G2_C (n := 23) (by decide) y] at h
  · have h := ChebyshevOddSquareGeneral2.chebW25_not_square (y := y) (v := v) hAbs
    rwa [chebW_G2_C (n := 25) (by decide) y] at h
  · have h := ChebyshevOddSquareGeneral2.chebW27_not_square (y := y) (v := v) hAbs
    rwa [chebW_G2_C (n := 27) (by decide) y] at h
  · have h := ChebyshevOddSquareGeneral2.chebW29_not_square (y := y) (v := v) hAbs
    rwa [chebW_G2_C (n := 29) (by decide) y] at h
  · have h := ChebyshevOddSquareGeneral2.chebW31_not_square (y := y) (v := v) hAbs
    rwa [chebW_G2_C (n := 31) (by decide) y] at h
  · have h := ChebyshevOddSquareGeneral2.chebW33_not_square (y := y) (v := v) hAbs
    rwa [chebW_G2_C (n := 33) (by decide) y] at h

/-! ### 3. Prime-to-composite square descent -/

/-- Prime outer factor `p ≡ 3 (mod 8)`: for every odd `m`, even `y` with `|y| ≥ 2`,
    and every integer `v`, `W_{p m}(y)` is not a square.  This strengthens Entry 056
    by removing the restriction on the inner index. -/
private theorem chebW_square_descent_mod8_three {p m : Nat} {y : Int}
    (hp : ChebyshevCompositeWpTheory.IsPrime p) (hp8 : p % 8 = 3)
    (hm : m % 2 = 1) (hy : 2 ≤ y.natAbs) (hy2 : 2 ∣ y) :
    ∀ v : Int, ChebyshevCompositeWpTheory.chebW (p * m) y ≠ v ^ 2 := by
  intro v heq
  let k := p / 2
  let l := m / 2
  have hp_eq : p = 2 * k + 1 := by dsimp only [k]; omega
  have hm_eq : m = 2 * l + 1 := by dsimp only [l]; omega
  have hprod : (2 * k + 1) * (2 * l + 1) = 2 * (2 * k * l + k + l) + 1 := by grind
  have hidx : (p * m - 1) / 2 = 2 * k * l + k + l := by
    rw [hp_eq, hm_eq, hprod]
    omega
  have hCSq : ChebyshevCompositeWpTheory.chebW (p * m) y =
      ChebyshevCompositeSquareReduction.chebW (2 * k * l + k + l) y := by
    unfold ChebyshevCompositeWpTheory.chebW
    rw [chebWk_Sq_C (2 * k * l + k + l) y, hidx]
  have hEqSq : ChebyshevCompositeSquareReduction.chebW (2 * k * l + k + l) y = v ^ 2 := by
    rw [← hCSq]
    exact heq
  rcases ChebyshevCompositeSquareReduction.chebW_composite_square_structure
      (k := k) (l := l) (y := y) (u := v) hy hEqSq with ⟨r, s, hr, hs, hdvd⟩
  have hpC : ChebyshevCompositeWpTheory.IsPrime (2 * k + 1) := by rwa [← hp_eq]
  have hgcases : ChebyshevCompositeSquareReduction.compositeGcd k l y = 1 ∨
      ChebyshevCompositeSquareReduction.compositeGcd k l y = 2 * k + 1 :=
    hpC.2 _ hdvd
  have hTeven : 2 ∣ ChebyshevCompositeSquareReduction.chebT (2 * l + 1) y :=
    ChebyshevCompositeSquareReduction.two_dvd_chebT_odd_of_two_dvd (l := l) hy2
  have hFmod0 := ChebyshevCompositeSquareReduction.chebW_mod8_even k hTeven
  have hk : k % 4 = 1 := by omega
  have hFmod : ChebyshevCompositeSquareReduction.compositeOuter k l y % 8 = 5 := by
    unfold ChebyshevCompositeSquareReduction.compositeOuter
    rw [hFmod0]
    unfold ChebyshevCompositeSquareReduction.evenMod8
    rw [hk]
    decide
  rcases hgcases with hg1 | hgp
  · have hPsq : ChebyshevCompositeSquareReduction.compositeOuter k l y = r ^ 2 := by
      rw [hg1] at hr
      simpa using hr
    have h5 : r ^ 2 % 8 = 5 := by
      rw [← hPsq]
      exact hFmod
    exact ChebyshevCompositeSquareReduction.sq_mod_eight_ne_five r h5
  · have hPsrc : ChebyshevCompositeSquareReduction.compositeOuter k l y =
        ((2 * k + 1 : Nat) : Int) * r ^ 2 := by
      rw [hgp] at hr
      exact hr
    have hpr : ((2 * k + 1 : Nat) : Int) * r ^ 2 % 8 = 5 := by
      rw [← hPsrc, hFmod]
    have hp8c : ((2 * k + 1 : Nat) : Int) % 8 = 3 := by omega
    exact ChebyshevCompositeSquareReduction.mul_sq_mod8_not_five_of_mod3 hp8c hpr

/-- Prime outer factor `p ≡ 7 (mod 8)`: non-squareness of `W_{p m}(y)` descends to
    non-squareness of `W_m(y)` for every odd `m` and even `y` with `|y| ≥ 2`. -/
private theorem chebW_square_descent_mod8_seven {p m : Nat} {y : Int}
    (hp : ChebyshevCompositeWpTheory.IsPrime p) (hp8 : p % 8 = 7)
    (hm : m % 2 = 1) (hy : 2 ≤ y.natAbs) (hy2 : 2 ∣ y)
    (hInner : ∀ u : Int, ChebyshevCompositeWpTheory.chebW m y ≠ u ^ 2) :
    ∀ v : Int, ChebyshevCompositeWpTheory.chebW (p * m) y ≠ v ^ 2 := by
  intro v heq
  let k := p / 2
  let l := m / 2
  have hp_eq : p = 2 * k + 1 := by dsimp only [k]; omega
  have hm_eq : m = 2 * l + 1 := by dsimp only [l]; omega
  have hprod : (2 * k + 1) * (2 * l + 1) = 2 * (2 * k * l + k + l) + 1 := by grind
  have hidx : (p * m - 1) / 2 = 2 * k * l + k + l := by
    rw [hp_eq, hm_eq, hprod]
    omega
  have hCSq : ChebyshevCompositeWpTheory.chebW (p * m) y =
      ChebyshevCompositeSquareReduction.chebW (2 * k * l + k + l) y := by
    unfold ChebyshevCompositeWpTheory.chebW
    rw [chebWk_Sq_C (2 * k * l + k + l) y, hidx]
  have hEqSq : ChebyshevCompositeSquareReduction.chebW (2 * k * l + k + l) y = v ^ 2 := by
    rw [← hCSq]
    exact heq
  rcases ChebyshevCompositeSquareReduction.chebW_composite_square_structure
      (k := k) (l := l) (y := y) (u := v) hy hEqSq with ⟨r, s, hr, hs, hdvd⟩
  have hpC : ChebyshevCompositeWpTheory.IsPrime (2 * k + 1) := by rwa [← hp_eq]
  have hgcases : ChebyshevCompositeSquareReduction.compositeGcd k l y = 1 ∨
      ChebyshevCompositeSquareReduction.compositeGcd k l y = 2 * k + 1 :=
    hpC.2 _ hdvd
  have hTeven : 2 ∣ ChebyshevCompositeSquareReduction.chebT (2 * l + 1) y :=
    ChebyshevCompositeSquareReduction.two_dvd_chebT_odd_of_two_dvd (l := l) hy2
  have hFmod0 := ChebyshevCompositeSquareReduction.chebW_mod8_even k hTeven
  have hk : k % 4 = 3 := by omega
  have hFmod : ChebyshevCompositeSquareReduction.compositeOuter k l y % 8 = 1 := by
    unfold ChebyshevCompositeSquareReduction.compositeOuter
    rw [hFmod0]
    unfold ChebyshevCompositeSquareReduction.evenMod8
    rw [hk]
    decide
  rcases hgcases with hg1 | hgp
  · have hQeq : ChebyshevCompositeSquareReduction.compositeInner l y =
        ChebyshevCompositeWpTheory.chebW m y := by
      unfold ChebyshevCompositeSquareReduction.compositeInner
      unfold ChebyshevCompositeWpTheory.chebW
      rw [show (m - 1) / 2 = l by omega]
      exact chebWk_Sq_C l y
    have hQsq : ChebyshevCompositeWpTheory.chebW m y = s ^ 2 := by
      rw [← hQeq]
      rw [hg1] at hs
      simpa using hs
    exact hInner s hQsq
  · have hPsrc : ChebyshevCompositeSquareReduction.compositeOuter k l y =
        ((2 * k + 1 : Nat) : Int) * r ^ 2 := by
      rw [hgp] at hr
      exact hr
    have hpr : ((2 * k + 1 : Nat) : Int) * r ^ 2 % 8 = 1 := by
      rw [← hPsrc, hFmod]
    have hp8c : ((2 * k + 1 : Nat) : Int) % 8 = 7 := by omega
    exact ChebyshevCompositeSquareReduction.mul_sq_mod8_not_one_of_mod7 hp8c hpr

/-- **Infinite-family square barrier.**  Let `q` be a positive integer all of whose
    prime factors are `3 (mod 4)`, let `3 ≤ b ≤ 33` be odd, and let `y` be even with
    `|y| ≥ 2`.  Then `W_{q b}(y)` is not a perfect square.

    If some prime factor of `q` is `3 (mod 8)`, the prime descent excludes the square
    directly.  If every prime factor of `q` is `7 (mod 8)`, the descent peels factors
    until the base index `b` is reached, where the Runge-range theorem excludes a
    square.  The hypothesis on `q` also excludes `q = 0`, `q = 2`, and is vacuous at
    `q = 1`, which is handled by the base range theorem. -/
theorem chebW_square_barrier_infinite {q b : Nat} {y : Int}
    (hq : ∀ p : Nat, ChebyshevCompositeWpTheory.IsPrime p → p ∣ q → p % 4 = 3)
    (hb : b % 2 = 1) (hb3 : 3 ≤ b) (hb33 : b ≤ 33)
    (hy : 2 ≤ y.natAbs) (hy2 : 2 ∣ y) :
    ∀ v : Int, ChebyshevCompositeWpTheory.chebW (q * b) y ≠ v ^ 2 := by
  let P : Nat → Prop := fun q =>
    ∀ (b : Nat) (y : Int),
      (∀ p : Nat, ChebyshevCompositeWpTheory.IsPrime p → p ∣ q → p % 4 = 3) →
      b % 2 = 1 → 3 ≤ b → b ≤ 33 → 2 ≤ y.natAbs → 2 ∣ y →
      ∀ v : Int, ChebyshevCompositeWpTheory.chebW (q * b) y ≠ v ^ 2
  have hP : ∀ q, P q := by
    intro q
    induction q using Nat.strongRecOn with
    | ind q ih =>
      intro b y hq hb hb3 hb33 hy hy2 v
      match q with
      | 0 =>
        exfalso
        have h20 : (2 : Nat) ∣ 0 := ⟨0, by decide⟩
        have h2 := hq 2 isPrime_two_C h20
        omega
      | 1 =>
        have h := chebW_not_square_of_runge_range (n := b) (y := y) (v := v)
          hb hb3 hb33 hy
        simpa using h
      | n + 2 =>
        have hn2 : 2 ≤ n + 2 := by omega
        rcases ChebyshevCompositeWpTheory.exists_prime_dvd hn2 with ⟨p, hp, hpdvd⟩
        have hp4 : p % 4 = 3 := hq p hp hpdvd
        have hp2 : 2 ≤ p := hp.1
        rcases hpdvd with ⟨r, hr⟩
        have hrpos : 0 < r := by
          rcases Nat.eq_zero_or_pos r with h0 | hpos
          · rw [h0, Nat.mul_zero] at hr
            omega
          · exact hpos
        have hpgt1 : 1 < p := by omega
        have hlt : r < n + 2 := by
          have hmul := Nat.mul_lt_mul_of_pos_right hpgt1 hrpos
          rw [Nat.one_mul] at hmul
          rw [hr]
          exact hmul
        have hrdiv : r ∣ n + 2 := by
          rw [hr]
          exact Nat.dvd_mul_left r p
        have hq' : ∀ q1 : Nat, ChebyshevCompositeWpTheory.IsPrime q1 → q1 ∣ r → q1 % 4 = 3 := by
          intro q1 hq1 hq1r
          exact hq q1 hq1 (Nat.dvd_trans hq1r hrdiv)
        have hr_odd : r % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
          · exfalso
            have h2r : 2 ∣ r := Nat.dvd_of_mod_eq_zero h0
            have h2q : 2 ∣ n + 2 := Nat.dvd_trans h2r hrdiv
            have h2 := hq 2 isPrime_two_C h2q
            omega
          · exact h1
        have hb' : (r * b) % 2 = 1 := by
          simp [Nat.mul_mod, hr_odd, hb]
        have hInner : ∀ u : Int, ChebyshevCompositeWpTheory.chebW (r * b) y ≠ u ^ 2 :=
          ih r hlt b y hq' hb hb3 hb33 hy hy2
        have hp8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
        rcases hp8 with hp8 | hp8
        · have h := chebW_square_descent_mod8_three (p := p) (m := r * b)
            hp hp8 hb' hy hy2 v
          rw [hr, Nat.mul_assoc]
          exact h
        · have h := chebW_square_descent_mod8_seven (p := p) (m := r * b)
            hp hp8 hb' hy hy2 hInner v
          rw [hr, Nat.mul_assoc]
          exact h
  exact hP q b y hq hb hb3 hb33 hy hy2

/-! ### 4. Prime/composite strong-power barrier -/

/-- Outer-factor barrier data for `W_p(T_b(y))` in the coprime branch `p ∤ T_b(y)`. -/
def StrongPowerOuterBarrier (p : Nat) (W : Int) : Prop :=
  ((p % 8 = 3 ∨ p % 8 = 5) →
    W % 8 = 5 ∧
    (∀ u : Int, W ≠ u ^ 2) ∧
    ∀ u v : Int, 0 < v → W = u ^ 2 * v ^ 3 →
      v % 8 = 5 ∧ 4 * (p : Int) - 1 ≤ v) ∧
  ((p % 8 = 1 ∨ p % 8 = 7) →
    W % 8 = 1 ∧
    ∀ u v : Int, 0 < v → W = u ^ 2 * v ^ 3 →
      v % 8 = 1 ∧ v % (8 * p) = 1 ∧ (v = 1 ∨ 8 * p + 1 ≤ v)) ∧
  (∀ q : Nat, ChebyshevCompositeWpTheory.IsPrime q → q ≠ p → (q : Int) ∣ W →
    q % (4 * p) = 1 ∨ q % (4 * p) = 4 * p - 1)

/-- Complete dichotomy for the composite middle term `T_{p b}(y) = T_p(T_b(y))`,
    with `p` an odd prime and `b` odd. -/
def StrongPowerCompositeBarrier (p : Nat) (Tb W Tn : Int) : Prop :=
  (¬ (p : Int) ∣ Tb ∧ ChebyshevCompositeWpTheory.Powerful Tb ∧
      ChebyshevCompositeWpTheory.Powerful W ∧ StrongPowerOuterBarrier p W) ∨
  ((p : Int) ∣ Tb ∧
    ∃ z Q : Int,
      Tb = (p : Int) * z ∧ W = (p : Int) * Q ∧
      ChebyshevCompositeWpTheory.Powerful ((p : Int) * Tb) ∧
      ChebyshevCompositeWpTheory.Powerful Q ∧
      ¬ ChebyshevCompositeWpTheory.Powerful W ∧
      ¬ (p : Int) ^ 2 ∣ W ∧
      Tn = (p : Int) ^ 2 * z * Q ∧
      ∀ n : Nat, 1 ≤ n →
        ((p : Int) ^ (n + 1) ∣ Tn ↔ (p : Int) ^ n ∣ Tb))

/-- **Unified prime/composite barrier for powerful middle terms.**  If `p` is an odd
    prime, `b` is odd, `y` is even, and `T_{p b}(y)` is powerful, then one of the
    following holds:
    1. `p ∤ T_b(y)`, both `T_b(y)` and `W_p(T_b(y))` are powerful, and the outer
       factor carries the Entry 061 mod-8 lock, non-squareness for `p ≡ 3,5 (mod 8)`,
       the cube-kernel valuation `v ≥ 4p - 1` (or `v ≡ 1 (mod 8p)` and `v = 1` or
       `v ≥ 8p+1`), and the prime-factor congruence law `q ≡ ±1 (mod 4p)`.
    2. `p ∣ T_b(y)`: with `T_b(y) = p z` and `W_p(T_b(y)) = p Q`, both `p T_b(y)` and
       `Q` are powerful, `W_p(T_b(y))` is not powerful with `p^2 ∤ W_p(T_b(y))`,
       `T_{p b}(y) = p^2 z Q`, and `v_p(T_{p b}(y)) = v_p(T_b(y)) + 1`. -/
theorem chebT_powerful_composite_barrier {p b : Nat} {y : Int}
    (hp : ChebyshevCompositeWpTheory.IsPrime p) (hpodd : p % 2 = 1)
    (hb : b % 2 = 1) (hy2 : 2 ∣ y)
    (hpow : ChebyshevCompositeWpTheory.Powerful
      (ChebyshevCompositeWpTheory.chebT (p * b) y)) :
    StrongPowerCompositeBarrier p
      (ChebyshevCompositeWpTheory.chebT b y)
      (ChebyshevCompositeWpTheory.chebW p
        (ChebyshevCompositeWpTheory.chebT b y))
      (ChebyshevCompositeWpTheory.chebT (p * b) y) := by
  let k := p / 2
  have hp_eq : p = 2 * k + 1 := by dsimp only [k]; omega
  have hpS : ChebyshevOddPrimeSplitting.IsPrime (2 * k + 1) := by
    rw [← hp_eq]
    exact hp
  have hpowS : ChebyshevOddPrimeSplitting.IsPowerfulInt
      (ChebyshevOddPrimeSplitting.chebT ((2 * k + 1) * b) y) := by
    have hbEq : (2 * k + 1) * b = p * b := by rw [hp_eq]
    rw [hbEq, chebT_S_C]
    exact isPowerful_S_C.mpr hpow
  have hstep := ChebyshevOddPrimeSplitting.powerful_chebT_composite_step_down
    (k := k) (r := b) hpS (a := y) hpowS
  have hTbEq : ChebyshevOddPrimeSplitting.chebT b y =
      ChebyshevCompositeWpTheory.chebT b y := chebT_S_C b y
  have hW_S : ChebyshevOddPrimeSplitting.chebW k
      (ChebyshevOddPrimeSplitting.chebT b y) =
      ChebyshevCompositeWpTheory.chebW p
        (ChebyshevCompositeWpTheory.chebT b y) := by
    rw [hTbEq]
    rw [chebW_S_C (k := k) (y := ChebyshevCompositeWpTheory.chebT b y)]
    rw [← hp_eq]
  have hpCast : ((2 * k + 1 : Nat) : Int) = (p : Int) := by rw [hp_eq]
  have hTeven : ChebyshevCompositeWpTheory.chebT b y % 2 = 0 :=
    ChebyshevCompositeWpTheory.chebT_odd_even hb (Int.emod_eq_zero_of_dvd hy2)
  rcases hstep with ⟨hnot, hpowTb, hpowW⟩ | ⟨z, Q, hz, hQ, hpowpTb, hpowQ⟩
  · left
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hnot
      rw [hpCast, hTbEq] at h
      exact h
    · have h := hpowTb
      rw [hTbEq] at h
      exact isPowerful_S_C.mp h
    · have h := hpowW
      rw [hW_S] at h
      exact isPowerful_S_C.mp h
    · refine ⟨?_, ?_, ?_⟩
      · intro hp8
        have hW5 := ChebyshevCompositeWpTheory.chebW_even_mod8_of_mod8_35 hp hp8 hTeven
        have hns : ∀ u : Int, ChebyshevCompositeWpTheory.chebW p
            (ChebyshevCompositeWpTheory.chebT b y) ≠ u ^ 2 :=
          ChebyshevCompositeWpTheory.chebW_even_not_square_of_mod8_35 hp hp8 hTeven
        refine ⟨hW5, hns, ?_⟩
        intro u v hv heq
        have h := ChebyshevCompositeWpTheory.chebW_even_cube_kernel_lower_bound_of_mod8_35
          hp hpodd hp8 hTeven hv ?_ heq
        · exact h
        · have hn := hnot
          rw [hpCast, hTbEq] at hn
          exact hn
      · intro hp8
        have hW1 := ChebyshevCompositeWpTheory.chebW_mod8_of_mod8_17 hp hp8
          (ChebyshevCompositeWpTheory.chebT b y)
        refine ⟨hW1, ?_⟩
        intro u v hv heq
        have hn := hnot
        rw [hpCast, hTbEq] at hn
        exact ChebyshevCompositeWpTheory.chebW_cube_kernel_mod8p_of_mod8_17
          hp hpodd hp8 hv hn heq
      · intro q hq hqp hqd
        exact ChebyshevCompositeWpTheory.chebW_prime_factor_mod4p hp hpodd hq hqp hqd
  · right
    have hpTb : (p : Int) ∣ ChebyshevCompositeWpTheory.chebT b y := by
      have h := hz
      rw [hTbEq, hpCast] at h
      exact ⟨z, h⟩
    have hzC : ChebyshevCompositeWpTheory.chebT b y = (p : Int) * z := by
      have h := hz
      rw [hTbEq, hpCast] at h
      exact h
    have hQC : ChebyshevCompositeWpTheory.chebW p
        (ChebyshevCompositeWpTheory.chebT b y) = (p : Int) * Q := by
      have h := hQ
      rw [hW_S, hpCast] at h
      exact h
    have hpowpTbC : ChebyshevCompositeWpTheory.Powerful
        ((p : Int) * ChebyshevCompositeWpTheory.chebT b y) := by
      have h := hpowpTb
      rw [hpCast, hTbEq] at h
      exact isPowerful_S_C.mp h
    have hpowQC : ChebyshevCompositeWpTheory.Powerful Q := isPowerful_S_C.mp hpowQ
    have hnotPowW : ¬ ChebyshevCompositeWpTheory.Powerful
        (ChebyshevCompositeWpTheory.chebW p
          (ChebyshevCompositeWpTheory.chebT b y)) :=
      ChebyshevCompositeWpTheory.chebW_not_powerful_of_p_dvd hp hpodd hpTb
    have hvone : (p : Int) ∣ ChebyshevCompositeWpTheory.chebW p
        (ChebyshevCompositeWpTheory.chebT b y) ∧
        ¬ (p : Int) ^ 2 ∣ ChebyshevCompositeWpTheory.chebW p
          (ChebyshevCompositeWpTheory.chebT b y) :=
      ChebyshevCompositeWpTheory.chebW_composite_outer_exact_vp_one
        (m := b) hp hpodd (y := y) hpTb
    have hTnEq : ChebyshevCompositeWpTheory.chebT (p * b) y =
        (p : Int) ^ 2 * z * Q := by
      have hcomp : ChebyshevCompositeWpTheory.chebT (p * b) y =
          ChebyshevCompositeWpTheory.chebT p
            (ChebyshevCompositeWpTheory.chebT b y) :=
        ChebyshevCompositeWpTheory.chebT_mul_compose y b p
      have hmul : ChebyshevCompositeWpTheory.chebT p
          (ChebyshevCompositeWpTheory.chebT b y) =
          ChebyshevCompositeWpTheory.chebT b y *
            ChebyshevCompositeWpTheory.chebW p
              (ChebyshevCompositeWpTheory.chebT b y) :=
        ChebyshevCompositeWpTheory.chebT_mul_chebW hpodd
          (ChebyshevCompositeWpTheory.chebT b y)
      rw [hcomp, hmul, hQC, hzC]
      simp [Int.pow_succ, Int.pow_zero]
      grind
    have hvp : ∀ n : Nat, 1 ≤ n →
        ((p : Int) ^ (n + 1) ∣ ChebyshevCompositeWpTheory.chebT (p * b) y ↔
          (p : Int) ^ n ∣ ChebyshevCompositeWpTheory.chebT b y) := by
      intro n hn
      have hcomp : ChebyshevCompositeWpTheory.chebT (p * b) y =
          ChebyshevCompositeWpTheory.chebT p
            (ChebyshevCompositeWpTheory.chebT b y) :=
        ChebyshevCompositeWpTheory.chebT_mul_compose y b p
      rw [hcomp]
      exact ChebyshevCompositeWpTheory.chebT_p_dvd_power_iff
        (y := ChebyshevCompositeWpTheory.chebT b y) hp hpodd hpTb n hn
    refine ⟨hpTb, z, Q, hzC, hQC, hpowpTbC, hpowQC, hnotPowW, hvone.2, hTnEq, hvp⟩

/-! ### 5. Complete small-index barriers for `n = 3, 5` -/

/-- **Complete square/cube barriers for `n = 3, 5`.**  For every even nonzero `y`:
    `W_3(y)`, `W_5(y)` are not squares; `W_3(y)` is neither a cube nor `3` times a
    cube; `W_5(y)` is not a cube; and when `5 ∣ y`, the coprime cofactor
    `Q_5(y/5) = W_5(y)/5` is not a cube (Entry 045). -/
theorem chebW_small_index_cube_barriers {y v : Int} (hy2 : 2 ∣ y) (hy0 : y ≠ 0) :
    ChebyshevCompositeWpTheory.chebW 3 y ≠ v ^ 2 ∧
    ChebyshevCompositeWpTheory.chebW 5 y ≠ v ^ 2 ∧
    ChebyshevCompositeWpTheory.chebW 3 y ≠ v ^ 3 ∧
    ChebyshevCompositeWpTheory.chebW 3 y ≠ 3 * v ^ 3 ∧
    ChebyshevCompositeWpTheory.chebW 5 y ≠ v ^ 3 ∧
    ((5 : Int) ∣ y → W5EndToEnd.chebW5Div5 (y / 5) ≠ v ^ 3) := by
  have hyabs : 2 ≤ y.natAbs := even_ne_zero_abs hy2 hy0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact chebW_not_square_of_runge_range (n := 3) (y := y) (v := v)
      (by decide) (by decide) (by decide) hyabs
  · exact chebW_not_square_of_runge_range (n := 5) (y := y) (v := v)
      (by decide) (by decide) (by decide) hyabs
  · intro h
    have h' : ChebyshevCubicExclusion.chebW3 y = v ^ 3 := by
      rw [← chebW_three_eq_Ex]
      exact h
    exact ChebyshevCubicExclusion.chebW_three_not_cube_even y v hy2 h'
  · intro h
    have h' : 4 * y ^ 2 - 3 = 3 * v ^ 3 := by
      have hh := h
      unfold ChebyshevCompositeWpTheory.chebW ChebyshevCompositeWpTheory.chebWk at hh
      simpa using hh
    have h2 : 4 * y ^ 2 = 3 * v ^ 3 + 3 := by omega
    exact ChebyshevCubicComplete.ZSqrt3.four_sq_ne_three_cube_add_three y v hy2 hy0 h2
  · intro h
    have h5 : W5EndToEnd.chebW5 y = v ^ 3 := by
      rw [← chebW_five_eq_W5]
      exact h
    by_cases hdvd : (5 : Int) ∣ y
    · exact W5EndToEnd.W5_cube_no_sol_of_dvd5 hdvd h5
    · exact W5EndToEnd.W5_cube_no_sol_of_not_dvd5 hy2 hdvd h5
  · exact (W5EndToEnd.T5_cofactor_no_cube (v := v) hy2 hy0).2

/-! ### 6. Packaged unified barrier -/

/-- **Unified Chebyshev barrier (synthesis plan B).**  Let `p` be an odd prime, `b`
    odd, and `y` even (no assumption `y ≠ 0` is needed for the square clause; the
    strong-power clause also works at `y = 0` by the same valuation laws).

    (A) If `p ≡ 3 (mod 4)`, `3 ≤ b ≤ 33` and `|y| ≥ 2`, then `W_{p b}(y)` is never a
        square.  The square conclusion is in fact available for every odd `b` when
        `p ≡ 3 (mod 8)`, and for every odd `b` with `W_b(y)` non-square when
        `p ≡ 7 (mod 8)`; the stated box is the clean finite-range package.

    (B) If `p ≡ 3 (mod 4)`, `b` is odd, and `T_{p b}(y)` is powerful, the full
        prime/composite dichotomy of `chebT_powerful_composite_barrier` holds:
        either `p ∤ T_b(y)` with both factors powerful and `W_p(T_b(y))` carrying the
        prime mod-8/cube-kernel/prime-factor laws, or `p ∣ T_b(y)` with
        `T_{p b}(y) = p^2 z Q`, `W_p(T_b(y)) = p Q` not powerful, `p^2 ∤ W_p(T_b(y))`,
        both `p T_b(y)` and `Q` powerful, and `v_p(T_{p b}(y)) = v_p(T_b(y)) + 1`. -/
theorem chebyshevBarrierUnified {p b : Nat} {y v : Int}
    (hp : ChebyshevCompositeWpTheory.IsPrime p) (hpodd : p % 2 = 1)
    (hb : b % 2 = 1) (hy2 : 2 ∣ y) :
    ((p % 4 = 3 ∧ 3 ≤ b ∧ b ≤ 33 ∧ 2 ≤ y.natAbs) →
        ChebyshevCompositeWpTheory.chebW (p * b) y ≠ v ^ 2) ∧
    (ChebyshevCompositeWpTheory.Powerful
      (ChebyshevCompositeWpTheory.chebT (p * b) y) →
        StrongPowerCompositeBarrier p
          (ChebyshevCompositeWpTheory.chebT b y)
          (ChebyshevCompositeWpTheory.chebW p
            (ChebyshevCompositeWpTheory.chebT b y))
          (ChebyshevCompositeWpTheory.chebT (p * b) y)) := by
  constructor
  · intro h
    have hp4 : p % 4 = 3 := h.1
    have hy : 2 ≤ y.natAbs := h.2.2.2
    have hp8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
    rcases hp8 with hp8 | hp8
    · exact (chebW_square_descent_mod8_three hp hp8 hb hy hy2) v
    · have hInner : ∀ u : Int,
          ChebyshevCompositeWpTheory.chebW b y ≠ u ^ 2 := by
        intro u
        exact chebW_not_square_of_runge_range (n := b) (y := y) (v := u)
          hb h.2.1 h.2.2.1 hy
      exact (chebW_square_descent_mod8_seven hp hp8 hb hy hy2 hInner) v
  · intro hpow
    exact chebT_powerful_composite_barrier hp hpodd hb hy2 hpow

/-! ### 7. Prime-power tower barriers (Entry 036 coupled with the prime/composite laws) -/

/-- If `W = p A` with `p ∤ A`, then for every `n ≥ 1`, `p^(n+1)` divides
    `X W` exactly when `p^n` divides `X`. -/
private theorem prime_pow_dvd_mul_iff_of_vp_one {p : Nat}
    (hp : ChebyshevCompositeWpTheory.IsPrime p) {X W : Int}
    (hW1 : (p : Int) ∣ W) (hW2 : ¬ (p : Int) ^ 2 ∣ W) :
    ∀ n : Nat, 1 ≤ n →
      ((p : Int) ^ (n + 1) ∣ X * W ↔ (p : Int) ^ n ∣ X) := by
  intro n hn
  rcases hW1 with ⟨A, hA⟩
  have hAnot : ¬ (p : Int) ∣ A := by
    intro hAd
    apply hW2
    rcases hAd with ⟨B, hB⟩
    refine ⟨B, ?_⟩
    rw [hA, hB, Int.pow_succ, Int.pow_one]
    grind
  have hpne : (p : Int) ≠ 0 := by
    have hp2 := hp.1
    omega
  constructor
  · intro h
    have h' := h
    have hpow : (p : Int) ^ (n + 1) = (p : Int) * (p : Int) ^ n := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [hpow, hA] at h'
    have hmul : X * ((p : Int) * A) = (p : Int) * (X * A) := by grind
    rw [hmul] at h'
    have h2 : (p : Int) ^ n ∣ X * A := (Int.mul_dvd_mul_iff_left hpne).mp h'
    have h2' : (p : Int) ^ n ∣ A * X := by rwa [Int.mul_comm]
    exact ChebyshevCompositeWpTheory.prime_pow_dvd_of_dvd_mul_right hp hAnot n h2'
  · intro h
    rcases h with ⟨b, hb⟩
    refine ⟨b * A, ?_⟩
    rw [hA, hb, Int.pow_succ]
    grind

/-- **Prime-power tower barrier.**  Let `q = 2k+1` be an odd prime and let `r` be odd.
    If `T_{q^e r}(a)` is powerful for an even `a`, then:

    * every level `j ≤ e` satisfies `T_{q^j r}(a)` powerful away from `q`;
    * at every level `j < e`, the complete prime/composite dichotomy
      `StrongPowerCompositeBarrier q (T_{q^j r}(a)) (W_q(T_{q^j r}(a)))
      (T_{q^{j+1} r}(a))` holds, including exact valuation coupling
      `v_q(T_{q^{n+1} r}(a)) = v_q(T_{q^j r}(a)) + 1` for all `n ≥ 1`.

    This packages the raw prime-tree descent theorem of Entry 036 with the
    composite `W_p` factor laws, square/cube-kernel laws and the `p ∣ T` branch
    of Entry 064 into a uniform statement over the whole `q`-power tower. -/
theorem chebT_prime_power_tower_strong_barrier {k e r : Nat} {a : Int}
    (hq : ChebyshevCompositeWpTheory.IsPrime (2 * k + 1))
    (hr : r % 2 = 1) (ha2 : 2 ∣ a)
    (hpow : ChebyshevPrimeTreeDescent.IsPowerfulInt
      (ChebyshevPrimeTreeDescent.chebT ((2 * k + 1) ^ e * r) a)) :
    (∀ j : Nat, j ≤ e →
      ChebyshevPrimeTreeDescent.IsPowerfulAwayFrom (2 * k + 1)
        (ChebyshevPrimeTreeDescent.chebT ((2 * k + 1) ^ j * r) a)) ∧
    (∀ j : Nat, j < e →
      StrongPowerCompositeBarrier (2 * k + 1)
        (ChebyshevPrimeTreeDescent.chebT ((2 * k + 1) ^ j * r) a)
        (ChebyshevPrimeTreeDescent.chebW k
          (ChebyshevPrimeTreeDescent.chebT ((2 * k + 1) ^ j * r) a))
        (ChebyshevPrimeTreeDescent.chebT ((2 * k + 1) ^ (j + 1) * r) a)) := by
  let q := 2 * k + 1
  let m : Nat → Nat := fun j => q ^ j * r
  let Tj : Nat → Int := fun j => ChebyshevPrimeTreeDescent.chebT (m j) a
  let Wj : Nat → Int := fun j => ChebyshevPrimeTreeDescent.chebW k (Tj j)
  change (∀ j : Nat, j ≤ e →
      ChebyshevPrimeTreeDescent.IsPowerfulAwayFrom q (Tj j)) ∧
    (∀ j : Nat, j < e →
      StrongPowerCompositeBarrier q (Tj j) (Wj j)
        (ChebyshevPrimeTreeDescent.chebT (q ^ (j + 1) * r) a))
  have hqodd : q % 2 = 1 := by dsimp only [q]; omega
  have hqpowOdd : ∀ d : Nat, q ^ d % 2 = 1 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => simp [Nat.pow_succ, Nat.mul_mod, ih, hqodd]
  have hmOdd : ∀ j : Nat, m j % 2 = 1 := by
    intro j
    dsimp only [m]
    simp [Nat.mul_mod, hqpowOdd j, hr]
  have hmPos : ∀ j : Nat, 0 < m j := by
    intro j
    dsimp only [m]
    have hqpos : 0 < q := by dsimp only [q]; omega
    have hpowpos : 0 < q ^ j := Nat.pow_pos hqpos
    have hrpos : 0 < r := by omega
    exact Nat.mul_pos hpowpos hrpos
  rcases ChebyshevPrimeTreeDescent.powerful_chebT_prime_power_tower
      (k := k) (e := e) (r := r) (a := a) hpow with
    ⟨hAwayT, hAwayW, hQpow⟩
  constructor
  · intro j hj
    exact hAwayT j hj
  · intro j hj
    have hjle : j ≤ e := by omega
    have hTjC : Tj j = ChebyshevCompositeWpTheory.chebT (m j) a := chebT_T_C (m j) a
    have hWjC : Wj j =
        ChebyshevCompositeWpTheory.chebW q
          (ChebyshevCompositeWpTheory.chebT (m j) a) := by
      dsimp only [Wj]
      rw [chebW_T_C (Tj j), hTjC]
    have haMod : a % 2 = 0 := Int.emod_eq_zero_of_dvd ha2
    have hTjEven : ChebyshevCompositeWpTheory.chebT (m j) a % 2 = 0 :=
      ChebyshevCompositeWpTheory.chebT_odd_even (hmOdd j) haMod
    by_cases hdvd : (q : Int) ∣ Tj j
    · have hdvdC : (q : Int) ∣ ChebyshevCompositeWpTheory.chebT (m j) a := by
        have h := hdvd
        rwa [hTjC] at h
      rcases hdvd with ⟨z, hz⟩
      have hdvd' : (q : Int) ∣ Tj j := ⟨z, hz⟩
      rcases hQpow j hj hdvd' with ⟨Q, hWQ, hQpowT⟩
      have hW1 : (q : Int) ∣ Wj j := by
        rw [hWjC]
        exact (ChebyshevCompositeWpTheory.chebW_exact_vp_one hq hqodd hdvdC).1
      have hW2 : ¬ (q : Int) ^ 2 ∣ Wj j := by
        intro h
        apply (ChebyshevCompositeWpTheory.chebW_exact_vp_one hq hqodd hdvdC).2
        rwa [hWjC] at h
      have hNotPowW : ¬ ChebyshevCompositeWpTheory.Powerful (Wj j) := by
        intro h
        exact (ChebyshevCompositeWpTheory.chebW_not_powerful_of_p_dvd
          hq hqodd hdvdC) (by rwa [hWjC] at h)
      have hQC : ChebyshevCompositeWpTheory.Powerful Q := isPowerful_T_C.mp hQpowT
      have hPowQT : ChebyshevCompositeWpTheory.Powerful ((q : Int) * Tj j) := by
        intro p hp hpd
        by_cases hpq : p = q
        · subst p
          refine ⟨z, ?_⟩
          rw [Int.pow_succ, Int.pow_one, hz]
          grind
        · have hndq : ¬ p ∣ q := by
            intro hdiv
            rcases hq.2 p hdiv with h1 | h2
            · have := hp.1; omega
            · exact hpq h2
          have hOr := ChebyshevCompositeWpTheory.prime_dvd_mul_int
            hp (x := (q : Int)) (y := Tj j) hpd
          rcases hOr with hdivq | hdivT
          · exact absurd (Int.ofNat_dvd.mp hdivq) hndq
          · have haway := hAwayT j hjle p (isPrime_T_C.mpr hp) hndq hdivT
            have hawayC : (p : Int) ^ 2 ∣ Tj j := by
              rw [← natSquareCast p]
              exact haway
            rw [Int.mul_comm]
            exact Int.dvd_mul_of_dvd_left (c := (q : Int)) hawayC
      have hTnext : ChebyshevPrimeTreeDescent.chebT (q ^ (j + 1) * r) a =
          Tj j * Wj j := by
        have hidx : q ^ (j + 1) * r = q * m j := by
          dsimp only [m]
          rw [Nat.pow_succ]
          ac_rfl
        rw [hidx, ChebyshevPrimeTreeDescent.chebT_mul_compose a (m j) q,
          ChebyshevPrimeTreeDescent.chebT_odd_eq_mul_W (Tj j) k]
      have hTnEq : ChebyshevPrimeTreeDescent.chebT (q ^ (j + 1) * r) a =
          (q : Int) ^ 2 * z * Q := by
        rw [hTnext, hz]
        dsimp only [Wj]
        rw [hWQ, Int.pow_succ, Int.pow_one]
        grind
      have hPowEq : ∀ n : Nat, 1 ≤ n →
          ((q : Int) ^ (n + 1) ∣ ChebyshevPrimeTreeDescent.chebT (q ^ (j + 1) * r) a ↔
            (q : Int) ^ n ∣ Tj j) := by
        intro n hn
        rw [hTnext]
        exact prime_pow_dvd_mul_iff_of_vp_one hq hW1 hW2 n hn
      exact Or.inr ⟨hdvd', z, Q, hz, hWQ, hPowQT, hQC, hNotPowW, hW2, hTnEq, hPowEq⟩
    · have hnotC : ¬ (q : Int) ∣ ChebyshevCompositeWpTheory.chebT (m j) a := by
        intro h
        apply hdvd
        rwa [hTjC]
      have hTjPowC : ChebyshevCompositeWpTheory.Powerful (Tj j) := by
        intro p hp hpd
        by_cases hpq : p = q
        · subst p
          exact absurd hpd hdvd
        · have hndq : ¬ p ∣ q := by
            intro hdiv
            rcases hq.2 p hdiv with h1 | h2
            · have := hp.1; omega
            · exact hpq h2
          have hres := hAwayT j hjle p (isPrime_T_C.mpr hp) hndq hpd
          rwa [natSquareCast p] at hres
      have hWjPowC : ChebyshevCompositeWpTheory.Powerful (Wj j) := by
        have hqnotWC : ¬ (q : Int) ∣
            ChebyshevCompositeWpTheory.chebW q
              (ChebyshevCompositeWpTheory.chebT (m j) a) := by
          intro h
          exact hnotC ((ChebyshevCompositeWpTheory.chebW_p_dvd_iff
            hq hqodd (ChebyshevCompositeWpTheory.chebT (m j) a)).mp h)
        have hqnotW : ¬ (q : Int) ∣ Wj j := by
          intro h
          exact hqnotWC (by rwa [hWjC] at h)
        intro p hp hpd
        by_cases hpq : p = q
        · subst p
          exact absurd hpd hqnotW
        · have hndq : ¬ p ∣ q := by
            intro hdiv
            rcases hq.2 p hdiv with h1 | h2
            · have := hp.1; omega
            · exact hpq h2
          have hres := hAwayW j hj p (isPrime_T_C.mpr hp) hndq hpd
          rwa [natSquareCast p] at hres
      have hOuter : StrongPowerOuterBarrier q (Wj j) := by
        refine ⟨?_, ?_, ?_⟩
        · intro hq8
          refine ⟨?_, ?_, ?_⟩
          · have h := ChebyshevCompositeWpTheory.chebW_composite_even_mod8
              hq hqodd (hmOdd j) hq8 (y := a) haMod
            rw [hWjC]
            exact h
          · intro u
            have h := ChebyshevCompositeWpTheory.chebW_even_not_square_of_mod8_35
              hq hq8 hTjEven u
            rw [hWjC]
            exact h
          · intro u v hv heq
            have heqC : ChebyshevCompositeWpTheory.chebW q
                (ChebyshevCompositeWpTheory.chebT (m j) a) = u ^ 2 * v ^ 3 := by
              rw [← hWjC]
              exact heq
            exact ChebyshevCompositeWpTheory.chebW_composite_cube_kernel_lower_bound
              hq hqodd (hmOdd j) hq8 (y := a) haMod hv hnotC heqC
        · intro hq8
          refine ⟨?_, ?_⟩
          · have h := ChebyshevCompositeWpTheory.chebW_mod8_of_mod8_17
              hq hq8 (ChebyshevCompositeWpTheory.chebT (m j) a)
            rw [hWjC]
            exact h
          · intro u v hv heq
            have heqC : ChebyshevCompositeWpTheory.chebW q
                (ChebyshevCompositeWpTheory.chebT (m j) a) = u ^ 2 * v ^ 3 := by
              rw [← hWjC]
              exact heq
            exact ChebyshevCompositeWpTheory.chebW_cube_kernel_mod8p_of_mod8_17
              hq hqodd hq8 hv hnotC heqC
        · intro r1 hr1 hne hdiv
          have hdivC : (r1 : Int) ∣ ChebyshevCompositeWpTheory.chebW q
              (ChebyshevCompositeWpTheory.chebT (m j) a) := by
            rw [← hWjC]
            exact hdiv
          exact ChebyshevCompositeWpTheory.chebW_composite_outer_prime_factor_mod4p
            hq hqodd (hmPos j) (hmOdd j) a hr1 hne hdivC
      exact Or.inl ⟨hdvd, hTjPowC, hWjPowC, hOuter⟩

end ChebyshevBarrierUnified

#print axioms ChebyshevBarrierUnified.chebW_not_square_of_runge_range
#print axioms ChebyshevBarrierUnified.chebW_square_barrier_infinite
#print axioms ChebyshevBarrierUnified.chebT_powerful_composite_barrier
#print axioms ChebyshevBarrierUnified.chebW_small_index_cube_barriers
#print axioms ChebyshevBarrierUnified.chebyshevBarrierUnified
#print axioms ChebyshevBarrierUnified.chebT_prime_power_tower_strong_barrier
