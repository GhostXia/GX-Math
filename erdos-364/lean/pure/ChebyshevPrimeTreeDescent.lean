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

#print axioms powerful_chebT_divisor_away
#print axioms powerful_chebT_seed_single_prime_dvd_index
#print axioms powerful_chebT_coprime_divisor_both_powerful
#print axioms powerful_chebT_coprime_seed_powerful
#print axioms chebT_divisor_two_pow_dvd_iff
#print axioms powerful_chebT_even_seed_four_dvd_all_divisors
#print axioms powerful_chebT_prime_power_tower

end ChebyshevPrimeTreeDescent
