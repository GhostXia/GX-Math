/-
  ChebyshevCoupledLattice.lean
  ----------------------------
  Zero-dependency pure Lean 4.36.0 module (no Mathlib, no sorry, no native_decide).

  Unified Endpoint + Middle-Term Coupled Divisor-Lattice Theorem for consecutive
  powerful triples `(T_m(a) - 1, T_m(a), T_m(a) + 1)` at arbitrary odd indices `m`
  in Erdős Problem 364.

  Combines the odd Chebyshev endpoint square factorizations
    `T_{2k+1}(y) - 1 = (y - 1) * S_k(y)^2`,
    `T_{2k+1}(y) + 1 = (y + 1) * R_k(y)^2`,
  with the exact endpoint congruences
    `S_k(y) ≡ 2k + 1 (mod y - 1)`,
    `R_k(y) ≡ (-1)^k * (2k + 1) (mod y + 1)`,
  and the middle-term splitting `T_{2k+1}(y) = y * W_k(y)`.

  Main theorems (all verified over standard axioms [propext, Classical.choice, Quot.sound]):
  1. `chebT_odd_sub_one_eq_mul_sq` & `chebT_odd_add_one_eq_mul_sq`:
     `T_{2k+1}(y) - 1 = (y - 1) * S_k(y)^2` and `T_{2k+1}(y) + 1 = (y + 1) * R_k(y)^2`.
  2. `chebS_mod_sub_one` & `chebR_mod_add_one`:
     `(y - 1) ∣ (S_k(y) - (2k + 1))` and `(y + 1) ∣ (R_k(y) - (-1)^k * (2k + 1))`.
  3. `powerful_triple_divisor_projection`:
     If `(T_m(a) - 1, T_m(a), T_m(a) + 1)` are ALL THREE powerful for odd `m = (2k + 1) * r`,
     then setting `y = T_r(a)`, ALL THREE consecutive numbers `(y - 1, y, y + 1)` are
     simultaneously `IsPowerfulAwayFrom (2k + 1)`.
  4. `powerful_triple_coprime_divisor_descent` & `powerful_triple_coprime_seed_descent`:
     If `gcd(|y * (y^2 - 1)|, 2k + 1) = 1`, then `(y - 1, y, y + 1)` is ITSELF a
     consecutive powerful triple! In particular, `gcd(|a * (a^2 - 1)|, m) = 1`
     collapses the triple directly to `(a - 1, a, a + 1)`.
  5. `powerful_triple_defect_prime_dvd_quotient` & `powerful_triple_nonpowerful_divisor_witness`:
     For ANY divisor `r ∣ m` (`m = (2k + 1) * r`):
     - every prime `p` dividing `T_r(a) - 1`, `T_r(a)`, or `T_r(a) + 1` to the exact
       first power MUST divide `2k + 1` (`= m / r`);
     - if `(T_r(a) - 1, T_r(a), T_r(a) + 1)` is NOT a consecutive powerful triple
       (e.g. for any minimal counterexample to Erdős #364), then there EXISTS a prime
       `p ∣ (2k + 1)` dividing one of `T_r(a) - 1, T_r(a), T_r(a) + 1` to the exact
       first power.
  6. `powerful_triple_prime_power_seed_witness`:
     For ANY odd prime power `m = q^e` (`q` odd prime), if `(T_m(a) - 1, T_m(a), T_m(a) + 1)`
     is powerful while `(a - 1, a, a + 1)` is not, then `q` ITSELF divides one of
     `a - 1, a, a + 1` to the exact first power.
-/

namespace ChebyshevCoupledLattice

/-! ### 1. Core Definitions -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsPowerfulInt (x : Int) : Prop :=
  ∀ p : Nat, IsPrime p → (p : Int) ∣ x → ((p * p : Nat) : Int) ∣ x

def IsPowerfulAwayFrom (S : Nat) (x : Int) : Prop :=
  ∀ p : Nat, IsPrime p → ¬ (p ∣ S) → (p : Int) ∣ x → ((p * p : Nat) : Int) ∣ x

def IsPowerfulTriple (x : Int) : Prop :=
  IsPowerfulInt (x - 1) ∧ IsPowerfulInt x ∧ IsPowerfulInt (x + 1)

def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, a => a
  | n + 2, a => 2 * a * chebT (n + 1) a - chebT n a

def chebW : Nat → Int → Int
  | 0, _ => 1
  | 1, a => 4 * a * a - 3
  | k + 2, a => (4 * a * a - 2) * chebW (k + 1) a - chebW k a

def chebS : Nat → Int → Int
  | 0, _ => 1
  | 1, a => 2 * a + 1
  | k + 2, a => 2 * a * chebS (k + 1) a - chebS k a

def chebR : Nat → Int → Int
  | 0, _ => 1
  | 1, a => 2 * a - 1
  | k + 2, a => 2 * a * chebR (k + 1) a - chebR k a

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
  | 0, h => by rw [Nat.pow_zero] at h; have := Nat.le_of_dvd (by decide) h; have := hp.1; omega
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

private theorem neg_one_pow_sq (k : Nat) : (-1 : Int) ^ k * (-1 : Int) ^ k = 1 := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [Int.pow_succ]
    have : (-1 : Int) ^ n * -1 * ((-1 : Int) ^ n * -1) = (-1 : Int) ^ n * (-1 : Int) ^ n := by grind
    rw [this, ih]

/-! ### 3. Chebyshev Composition, Middle Quotient, and Endpoint Square Factorizations -/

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

/-- Cassini invariant for `S_k(y)`: `S_{k+1}^2 - 2 y S_{k+1} S_k + S_k^2 = 2 (y + 1)`. -/
theorem chebS_cassini (y : Int) :
    ∀ k : Nat, chebS (k + 1) y ^ 2 - 2 * y * chebS (k + 1) y * chebS k y + chebS k y ^ 2 = 2 * (y + 1)
  | 0 => by simp [chebS, Int.pow_succ, Int.pow_zero]; grind
  | k + 1 => by
    have ih := chebS_cassini y k
    have hrec : chebS (k + 2) y = 2 * y * chebS (k + 1) y - chebS k y := rfl
    rw [hrec]
    simp only [Int.pow_succ, Int.pow_zero] at ih ⊢
    grind

/-- Cassini invariant for `R_k(y)`: `R_{k+1}^2 - 2 y R_{k+1} R_k + R_k^2 = -2 (y - 1)`. -/
theorem chebR_cassini (y : Int) :
    ∀ k : Nat, chebR (k + 1) y ^ 2 - 2 * y * chebR (k + 1) y * chebR k y + chebR k y ^ 2 = -2 * (y - 1)
  | 0 => by simp [chebR, Int.pow_succ, Int.pow_zero]; grind
  | k + 1 => by
    have ih := chebR_cassini y k
    have hrec : chebR (k + 2) y = 2 * y * chebR (k + 1) y - chebR k y := rfl
    rw [hrec]
    simp only [Int.pow_succ, Int.pow_zero] at ih ⊢
    grind

private theorem poly_sub_one (y s1 s0 : Int)
    (hcas : s1 * s1 - 2 * y * s1 * s0 + s0 * s0 = 2 * (y + 1)) :
    (4 * y * y - 2) * ((y - 1) * (s1 * s1) + 1) - ((y - 1) * (s0 * s0) + 1) - 1 =
    (y - 1) * ((2 * y * s1 - s0) * (2 * y * s1 - s0)) := by
  have h : (4 * y * y - 2) * ((y - 1) * (s1 * s1) + 1) - ((y - 1) * (s0 * s0) + 1) - 1 -
           (y - 1) * ((2 * y * s1 - s0) * (2 * y * s1 - s0)) =
           2 * (y - 1) * (2 * (y + 1) - (s1 * s1 - 2 * y * s1 * s0 + s0 * s0)) := by grind
  rw [hcas] at h; omega

private theorem poly_add_one (y r1 r0 : Int)
    (hcas : r1 * r1 - 2 * y * r1 * r0 + r0 * r0 = -2 * (y - 1)) :
    (4 * y * y - 2) * ((y + 1) * (r1 * r1) - 1) - ((y + 1) * (r0 * r0) - 1) + 1 =
    (y + 1) * ((2 * y * r1 - r0) * (2 * y * r1 - r0)) := by
  have h : (4 * y * y - 2) * ((y + 1) * (r1 * r1) - 1) - ((y + 1) * (r0 * r0) - 1) + 1 -
           (y + 1) * ((2 * y * r1 - r0) * (2 * y * r1 - r0)) =
           2 * (y + 1) * (-2 * (y - 1) - (r1 * r1 - 2 * y * r1 * r0 + r0 * r0)) := by grind
  rw [hcas] at h; omega

/-- Lower endpoint square factorization: `T_{2k+1}(y) - 1 = (y - 1) * S_k(y)^2`. -/
theorem chebT_odd_sub_one_eq_mul_sq (y : Int) :
    ∀ k : Nat, chebT (2 * k + 1) y - 1 = (y - 1) * chebS k y ^ 2
  | 0 => by simp [chebT, chebS]
  | 1 => by
    show chebT 3 y - 1 = (y - 1) * chebS 1 y ^ 2
    simp only [chebT, chebS, Int.pow_succ, Int.pow_zero]; grind
  | k + 2 => by
    have ih1 := chebT_odd_sub_one_eq_mul_sq y (k + 1)
    have ih0 := chebT_odd_sub_one_eq_mul_sq y k
    have hcas := chebS_cassini y k
    have hstep := chebT_step_two y (2 * k + 1)
    have heq4 : 2 * (k + 2) + 1 = (2 * k + 1) + 4 := by omega
    have heq2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    have hrec : chebS (k + 2) y = 2 * y * chebS (k + 1) y - chebS k y := rfl
    rw [heq4, hstep, ← heq2, hrec]
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at ih1 ih0 hcas ⊢
    have ht1 : chebT (2 * (k + 1) + 1) y = (y - 1) * (chebS (k + 1) y * chebS (k + 1) y) + 1 := by omega
    have ht0 : chebT (2 * k + 1) y = (y - 1) * (chebS k y * chebS k y) + 1 := by omega
    rw [ht1, ht0]
    exact poly_sub_one y (chebS (k + 1) y) (chebS k y) hcas

/-- Upper endpoint square factorization: `T_{2k+1}(y) + 1 = (y + 1) * R_k(y)^2`. -/
theorem chebT_odd_add_one_eq_mul_sq (y : Int) :
    ∀ k : Nat, chebT (2 * k + 1) y + 1 = (y + 1) * chebR k y ^ 2
  | 0 => by simp [chebT, chebR]
  | 1 => by
    show chebT 3 y + 1 = (y + 1) * chebR 1 y ^ 2
    simp only [chebT, chebR, Int.pow_succ, Int.pow_zero]; grind
  | k + 2 => by
    have ih1 := chebT_odd_add_one_eq_mul_sq y (k + 1)
    have ih0 := chebT_odd_add_one_eq_mul_sq y k
    have hcas := chebR_cassini y k
    have hstep := chebT_step_two y (2 * k + 1)
    have heq4 : 2 * (k + 2) + 1 = (2 * k + 1) + 4 := by omega
    have heq2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    have hrec : chebR (k + 2) y = 2 * y * chebR (k + 1) y - chebR k y := rfl
    rw [heq4, hstep, ← heq2, hrec]
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at ih1 ih0 hcas ⊢
    have ht1 : chebT (2 * (k + 1) + 1) y = (y + 1) * (chebR (k + 1) y * chebR (k + 1) y) - 1 := by omega
    have ht0 : chebT (2 * k + 1) y = (y + 1) * (chebR k y * chebR k y) - 1 := by omega
    rw [ht1, ht0]
    exact poly_add_one y (chebR (k + 1) y) (chebR k y) hcas

/-! ### 4. Exact Endpoint Congruences & Common-Divisor Laws -/

/-- Exact lower endpoint congruence: `(y - 1) ∣ (S_k(y) - (2k + 1))`. -/
theorem chebS_mod_sub_one (y : Int) :
    ∀ k : Nat, (y - 1) ∣ (chebS k y - ((2 * k + 1 : Nat) : Int))
  | 0 => ⟨0, by simp [chebS]⟩
  | 1 => ⟨2, by simp [chebS]; grind⟩
  | k + 2 => by
    rcases chebS_mod_sub_one y (k + 1) with ⟨q1, hq1⟩
    rcases chebS_mod_sub_one y k with ⟨q0, hq0⟩
    refine ⟨2 * chebS (k + 1) y + 2 * q1 - q0, ?_⟩
    have hrec : chebS (k + 2) y = 2 * y * chebS (k + 1) y - chebS k y := rfl
    rw [hrec]; grind

/-- Exact upper endpoint congruence: `(y + 1) ∣ (R_k(y) - (-1)^k * (2k + 1))`. -/
theorem chebR_mod_add_one (y : Int) :
    ∀ k : Nat, (y + 1) ∣ (chebR k y - (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int))
  | 0 => ⟨0, by simp [chebR]⟩
  | 1 => ⟨2, by simp [chebR]; grind⟩
  | k + 2 => by
    rcases chebR_mod_add_one y (k + 1) with ⟨q1, hq1⟩
    rcases chebR_mod_add_one y k with ⟨q0, hq0⟩
    have hs1 : (-1 : Int) ^ (k + 1) = -((-1 : Int) ^ k) := by rw [Int.pow_succ]; omega
    have hs2 : (-1 : Int) ^ (k + 2) = (-1 : Int) ^ k := by rw [Int.pow_succ, hs1]; omega
    refine ⟨2 * chebR (k + 1) y - 2 * q1 - q0, ?_⟩
    have hrec : chebR (k + 2) y = 2 * y * chebR (k + 1) y - chebR k y := rfl
    rw [hrec, hs2]
    have h1 : chebR (k + 1) y = (y + 1) * q1 - (-1 : Int) ^ k * ((2 * (k + 1) + 1 : Nat) : Int) := by
      rw [hs1] at hq1; grind
    have h0 : chebR k y = (y + 1) * q0 + (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int) := by omega
    have hsplit : 2 * y * chebR (k + 1) y - chebR k y =
                  2 * (y + 1) * chebR (k + 1) y - 2 * chebR (k + 1) y - chebR k y := by grind
    rw [hsplit]
    have hlin : 2 * chebR (k + 1) y + chebR k y =
                (y + 1) * (2 * q1 + q0) - (-1 : Int) ^ k * ((2 * (k + 2) + 1 : Nat) : Int) := by
      rw [h1, h0]; grind
    grind

theorem common_dvd_sub_one_chebS_dvd_odd {d y : Int} {k : Nat}
    (h1 : d ∣ (y - 1)) (h2 : d ∣ chebS k y) : d ∣ ((2 * k + 1 : Nat) : Int) := by
  rcases h1 with ⟨c1, hc1⟩
  rcases h2 with ⟨c2, hc2⟩
  rcases chebS_mod_sub_one y k with ⟨q, hq⟩
  refine ⟨c2 - c1 * q, ?_⟩
  have : ((2 * k + 1 : Nat) : Int) = chebS k y - (y - 1) * q := by omega
  rw [this, hc2, hc1]; grind

theorem common_dvd_add_one_chebR_dvd_odd {d y : Int} {k : Nat}
    (h1 : d ∣ (y + 1)) (h2 : d ∣ chebR k y) : d ∣ ((2 * k + 1 : Nat) : Int) := by
  rcases h1 with ⟨c1, hc1⟩
  rcases h2 with ⟨c2, hc2⟩
  rcases chebR_mod_add_one y k with ⟨q, hq⟩
  have hval : (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int) = chebR k y - (y + 1) * q := by omega
  have hdiv_sgn : d ∣ ((-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := by
    refine ⟨c2 - c1 * q, ?_⟩
    rw [hval, hc2, hc1]; grind
  rcases hdiv_sgn with ⟨m, hm⟩
  refine ⟨(-1 : Int) ^ k * m, ?_⟩
  have hsign := neg_one_pow_sq k
  calc ((2 * k + 1 : Nat) : Int)
      = ((-1 : Int) ^ k * (-1 : Int) ^ k) * ((2 * k + 1 : Nat) : Int) := by rw [hsign, Int.one_mul]
    _ = (-1 : Int) ^ k * ((-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := Int.mul_assoc _ _ _
    _ = (-1 : Int) ^ k * (d * m) := by rw [hm]
    _ = d * ((-1 : Int) ^ k * m) := Int.mul_left_comm _ _ _

theorem common_dvd_y_chebW_dvd_odd {d y : Int} {k : Nat}
    (h1 : d ∣ y) (h2 : d ∣ chebW k y) : d ∣ ((2 * k + 1 : Nat) : Int) := by
  rcases h1 with ⟨c1, hc1⟩
  rcases h2 with ⟨c2, hc2⟩
  rcases chebW_mod_sq y k with ⟨q, hq⟩
  have hval : (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int) = chebW k y - y * y * q := by omega
  have hdiv_sgn : d ∣ ((-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := by
    refine ⟨c2 - c1 * y * q, ?_⟩
    rw [hval, hc2, hc1]; grind
  rcases hdiv_sgn with ⟨m, hm⟩
  refine ⟨(-1 : Int) ^ k * m, ?_⟩
  have hsign := neg_one_pow_sq k
  calc ((2 * k + 1 : Nat) : Int)
      = ((-1 : Int) ^ k * (-1 : Int) ^ k) * ((2 * k + 1 : Nat) : Int) := by rw [hsign, Int.one_mul]
    _ = (-1 : Int) ^ k * ((-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := Int.mul_assoc _ _ _
    _ = (-1 : Int) ^ k * (d * m) := by rw [hm]
    _ = d * ((-1 : Int) ^ k * m) := Int.mul_left_comm _ _ _

/-! ### 5. Unified Coupled Triple Divisor-Lattice Theorems -/

/-- **Main Theorem 1 (Unified Triple Divisor-Lattice Projection)**:
    If `(T_m(a) - 1, T_m(a), T_m(a) + 1)` is a consecutive powerful triple for odd
    `m = (2k + 1) * r`, then setting `y = T_r(a)`, ALL THREE consecutive numbers
    `(y - 1, y, y + 1)` are simultaneously `IsPowerfulAwayFrom (2k + 1)`. -/
theorem powerful_triple_divisor_projection {k r : Nat} {a : Int}
    (htriple : IsPowerfulTriple (chebT ((2 * k + 1) * r) a)) :
    let y := chebT r a
    IsPowerfulAwayFrom (2 * k + 1) (y - 1) ∧
    IsPowerfulAwayFrom (2 * k + 1) y ∧
    IsPowerfulAwayFrom (2 * k + 1) (y + 1) := by
  rcases htriple with ⟨hm_sub, hm_mid, hm_add⟩
  rw [chebT_mul_compose a r (2 * k + 1)] at hm_sub hm_mid hm_add
  let y := chebT r a
  refine ⟨?_, ?_, ?_⟩
  · -- Lower endpoint: T_{2k+1}(y) - 1 = (y - 1) * S_k(y)^2
    intro p hp hnd hp_sub
    rw [chebT_odd_sub_one_eq_mul_sq y k] at hm_sub
    have hnotS2 : ¬ (p : Int) ∣ chebS k y ^ 2 := by
      intro hpS2
      have hpS : (p : Int) ∣ chebS k y := by
        rw [show chebS k y ^ 2 = chebS k y * chebS k y by simp [Int.pow_succ, Int.pow_zero]] at hpS2
        rcases prime_dvd_mul_int hp hpS2 with h | h <;> exact h
      exact hnd (Int.ofNat_dvd.mp (common_dvd_sub_one_chebS_dvd_odd hp_sub hpS))
    exact prime_sq_dvd_mul_of_not_dvd hp (hm_sub p hp (Int.dvd_mul_of_dvd_left hp_sub)) hnotS2
  · -- Middle term: T_{2k+1}(y) = y * W_k(y)
    intro p hp hnd hp_mid
    rw [chebT_odd_eq_mul_W y k] at hm_mid
    have hnotW : ¬ (p : Int) ∣ chebW k y := by
      intro hpW
      exact hnd (Int.ofNat_dvd.mp (common_dvd_y_chebW_dvd_odd hp_mid hpW))
    exact prime_sq_dvd_mul_of_not_dvd hp (hm_mid p hp (Int.dvd_mul_of_dvd_left hp_mid)) hnotW
  · -- Upper endpoint: T_{2k+1}(y) + 1 = (y + 1) * R_k(y)^2
    intro p hp hnd hp_add
    rw [chebT_odd_add_one_eq_mul_sq y k] at hm_add
    have hnotR2 : ¬ (p : Int) ∣ chebR k y ^ 2 := by
      intro hpR2
      have hpR : (p : Int) ∣ chebR k y := by
        rw [show chebR k y ^ 2 = chebR k y * chebR k y by simp [Int.pow_succ, Int.pow_zero]] at hpR2
        rcases prime_dvd_mul_int hp hpR2 with h | h <;> exact h
      exact hnd (Int.ofNat_dvd.mp (common_dvd_add_one_chebR_dvd_odd hp_add hpR))
    exact prime_sq_dvd_mul_of_not_dvd hp (hm_add p hp (Int.dvd_mul_of_dvd_left hp_add)) hnotR2

/-- **Main Theorem 2 (Coprime Divisor Collapse to a Smaller Triple)**:
    If `(T_m(a) - 1, T_m(a), T_m(a) + 1)` is a consecutive powerful triple (`m = (2k + 1) * r`)
    and `gcd(|y * (y^2 - 1)|, 2k + 1) = 1` where `y = T_r(a)`, then `(y - 1, y, y + 1)` is
    ITSELF a consecutive powerful triple! -/
theorem powerful_triple_coprime_divisor_descent {k r : Nat} {a : Int}
    (hcop : Nat.gcd (chebT r a * (chebT r a * chebT r a - 1)).natAbs (2 * k + 1) = 1)
    (htriple : IsPowerfulTriple (chebT ((2 * k + 1) * r) a)) :
    IsPowerfulTriple (chebT r a) := by
  have ⟨hsub, hmid, hadd⟩ := powerful_triple_divisor_projection htriple
  let y := chebT r a
  have hfac : y * (y * y - 1) = (y - 1) * (y * (y + 1)) := by grind
  have hnd_of_dvd : ∀ p : Nat, IsPrime p →
      ((p : Int) ∣ (y - 1) ∨ (p : Int) ∣ y ∨ (p : Int) ∣ (y + 1)) → ¬ (p ∣ (2 * k + 1)) := by
    intro p hp hdiv hpk
    have hp_prod : (p : Int) ∣ (y * (y * y - 1)) := by
      rw [hfac]
      rcases hdiv with h1 | h2 | h3
      · exact Int.dvd_mul_of_dvd_left h1
      · exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_left h2)
      · exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_right h3)
    have h1 : p ∣ Nat.gcd (y * (y * y - 1)).natAbs (2 * k + 1) :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp hp_prod) hpk
    rw [hcop] at h1
    have := Nat.le_of_dvd (by decide) h1; have := hp.1; omega
  exact ⟨fun p hp h => hsub p hp (hnd_of_dvd p hp (Or.inl h)) h,
         fun p hp h => hmid p hp (hnd_of_dvd p hp (Or.inr (Or.inl h))) h,
         fun p hp h => hadd p hp (hnd_of_dvd p hp (Or.inr (Or.inr h))) h⟩

/-- Specialization to `r = 1`: if `gcd(|a * (a^2 - 1)|, 2k + 1) = 1` and
    `T_{2k+1}(a)` is the center of a consecutive powerful triple, then `a` ITSELF
    is already the center of a consecutive powerful triple. -/
theorem powerful_triple_coprime_seed_descent {k : Nat} {a : Int}
    (hcop : Nat.gcd (a * (a * a - 1)).natAbs (2 * k + 1) = 1)
    (htriple : IsPowerfulTriple (chebT (2 * k + 1) a)) :
    IsPowerfulTriple a := by
  have htriple' : IsPowerfulTriple (chebT ((2 * k + 1) * 1) a) := by rwa [Nat.mul_one]
  exact powerful_triple_coprime_divisor_descent (r := 1) hcop htriple'

/-- **Main Theorem 3 (Universal Defect-Prime Divisibility)**:
    If `T_{(2k+1)*r}(a)` is a powerful triple center, then EVERY prime `p` dividing
    any of `T_r(a) - 1`, `T_r(a)`, or `T_r(a) + 1` to the exact first power MUST divide `2k + 1`. -/
theorem powerful_triple_defect_prime_dvd_quotient {k r p : Nat} {a : Int}
    (hp : IsPrime p)
    (htriple : IsPowerfulTriple (chebT ((2 * k + 1) * r) a))
    (hdefect :
      ((p : Int) ∣ (chebT r a - 1) ∧ ¬ ((p * p : Nat) : Int) ∣ (chebT r a - 1)) ∨
      ((p : Int) ∣ chebT r a       ∧ ¬ ((p * p : Nat) : Int) ∣ chebT r a) ∨
      ((p : Int) ∣ (chebT r a + 1) ∧ ¬ ((p * p : Nat) : Int) ∣ (chebT r a + 1))) :
    p ∣ (2 * k + 1) := by
  have ⟨hsub, hmid, hadd⟩ := powerful_triple_divisor_projection htriple
  by_cases hd : p ∣ (2 * k + 1)
  · exact hd
  · exfalso
    rcases hdefect with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hsub p hp hd h1)
    · exact h2 (hmid p hp hd h1)
    · exact h2 (hadd p hp hd h1)

/-- **Main Theorem 4 (Non-Powerful Divisor Witness)**:
    If `T_{(2k+1)*r}(a)` is a powerful triple center while `T_r(a)` is NOT a powerful triple
    center, then there EXISTS a prime `p ∣ (2k + 1)` dividing one of
    `T_r(a) - 1`, `T_r(a)`, or `T_r(a) + 1` to the exact first power. -/
theorem powerful_triple_nonpowerful_divisor_witness {k r : Nat} {a : Int}
    (htriple : IsPowerfulTriple (chebT ((2 * k + 1) * r) a))
    (hnot : ¬ IsPowerfulTriple (chebT r a)) :
    ∃ p : Nat, IsPrime p ∧ p ∣ (2 * k + 1) ∧
      (((p : Int) ∣ (chebT r a - 1) ∧ ¬ ((p * p : Nat) : Int) ∣ (chebT r a - 1)) ∨
       ((p : Int) ∣ chebT r a       ∧ ¬ ((p * p : Nat) : Int) ∣ chebT r a) ∨
       ((p : Int) ∣ (chebT r a + 1) ∧ ¬ ((p * p : Nat) : Int) ∣ (chebT r a + 1))) := by
  apply Classical.byContradiction
  intro hno
  apply hnot
  have ⟨hsub, hmid, hadd⟩ := powerful_triple_divisor_projection htriple
  refine ⟨?_, ?_, ?_⟩
  · intro p hp h1
    apply Classical.byContradiction
    intro h2
    have hpk := powerful_triple_defect_prime_dvd_quotient hp htriple (Or.inl ⟨h1, h2⟩)
    exact hno ⟨p, hp, hpk, Or.inl ⟨h1, h2⟩⟩
  · intro p hp h1
    apply Classical.byContradiction
    intro h2
    have hpk := powerful_triple_defect_prime_dvd_quotient hp htriple (Or.inr (Or.inl ⟨h1, h2⟩))
    exact hno ⟨p, hp, hpk, Or.inr (Or.inl ⟨h1, h2⟩)⟩
  · intro p hp h1
    apply Classical.byContradiction
    intro h2
    have hpk := powerful_triple_defect_prime_dvd_quotient hp htriple (Or.inr (Or.inr ⟨h1, h2⟩))
    exact hno ⟨p, hp, hpk, Or.inr (Or.inr ⟨h1, h2⟩)⟩

/-- **Main Theorem 5 (Odd Prime-Power Index Witness)**:
    For ANY odd prime `q = 2k + 1` and ANY `e : Nat`, if `T_{q^e}(a)` is a powerful triple
    center while the seed `a` is NOT a powerful triple center, then `q` ITSELF must divide
    one of `a - 1`, `a`, or `a + 1` to the exact first power. -/
theorem powerful_triple_prime_power_seed_witness {k e : Nat} {a : Int}
    (hq : IsPrime (2 * k + 1))
    (htriple : IsPowerfulTriple (chebT ((2 * k + 1) ^ e) a))
    (hnot : ¬ IsPowerfulTriple a) :
    let q : Int := ((2 * k + 1 : Nat) : Int)
    (q ∣ (a - 1) ∧ ¬ ((q * q) ∣ (a - 1))) ∨
    (q ∣ a       ∧ ¬ ((q * q) ∣ a)) ∨
    (q ∣ (a + 1) ∧ ¬ ((q * q) ∣ (a + 1))) := by
  have hodd_pow : (2 * k + 1) ^ e % 2 = 1 := by
    clear htriple hnot hq
    induction e with
    | zero => simp
    | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]
      have : (2 * k + 1) % 2 = 1 := by omega
      rw [this]
  let ke := (2 * k + 1) ^ e / 2
  have hqe : (2 * k + 1) ^ e = 2 * ke + 1 := by omega
  have htriple' : IsPowerfulTriple (chebT ((2 * ke + 1) * 1) a) := by
    rw [Nat.mul_one, ← hqe]; exact htriple
  have hnot' : ¬ IsPowerfulTriple (chebT 1 a) := hnot
  rcases powerful_triple_nonpowerful_divisor_witness htriple' hnot' with ⟨p, hp, hp_dvd, hdef⟩
  rw [← hqe] at hp_dvd
  have hp_q : p ∣ (2 * k + 1) := prime_dvd_pow_nat hp e hp_dvd
  have hp_eq : p = 2 * k + 1 := by
    rcases hq.2 p hp_q with h1 | heq
    · have := hp.1; omega
    · exact heq
  subst hp_eq
  simpa only [chebT, Int.natCast_mul] using hdef

#print axioms chebT_odd_sub_one_eq_mul_sq
#print axioms chebT_odd_add_one_eq_mul_sq
#print axioms chebS_mod_sub_one
#print axioms chebR_mod_add_one
#print axioms powerful_triple_divisor_projection
#print axioms powerful_triple_coprime_divisor_descent
#print axioms powerful_triple_coprime_seed_descent
#print axioms powerful_triple_defect_prime_dvd_quotient
#print axioms powerful_triple_nonpowerful_divisor_witness
#print axioms powerful_triple_prime_power_seed_witness

end ChebyshevCoupledLattice
