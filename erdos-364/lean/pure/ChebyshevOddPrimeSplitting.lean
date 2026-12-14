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

#print axioms chebT_odd_eq_mul_W
#print axioms chebW_mod_sq
#print axioms chebT_mul_compose
#print axioms common_dvd_y_chebW_dvd_odd
#print axioms powerful_chebT_prime_not_dvd
#print axioms powerful_chebT_odd_dvd
#print axioms powerful_chebT_composite_step_down

end ChebyshevOddPrimeSplitting
