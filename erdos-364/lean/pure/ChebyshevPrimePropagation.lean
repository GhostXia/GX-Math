/-
  Entry 027: General Odd-Index Prime Propagation & Exact 2-Adic Rigidity on Pell-Chebyshev Orbits
  Zero-dependency pure Lean 4 (no Mathlib, no sorry, standard axioms only).

  Combines the Chebyshev composition law (Entry 024) and middle-term quotient congruence
  (Entry 016) to prove two structural orbit theorems in pure Lean 4 Core:

  1. **Exact 2-Adic Rigidity** (generalizing ProofMesh Note #5818 `Pmproof/PellOrbit.lean`
     to arbitrary powers `2^e` with zero Mathlib dependency):
     - `chebT_even_is_odd`: For ALL `a : Int` and `k : Nat`, `chebT (2 * k) a` is odd.
     - `chebT_odd_two_pow_dvd_iff`: For ALL `a : Int`, `k e : Nat`,
         `(2 ^ e : Int) ∣ chebT (2 * k + 1) a ↔ (2 ^ e : Int) ∣ a`.
     - `chebT_no_mod16_eight_of_dvd16`: If `(16 : Int) ∣ chebT m a`, then `(16 : Int) ∣ a`,
       and for EVERY `n : Nat`, `chebT n a % 16 ≠ 8`.

  2. **General Odd-Index Prime Propagation Law** (absorbing ProofMesh `p364_lift_prime_propagation`
     in zero-dependency pure Lean 4):
     - `chebT_prime_propagation`: If `m` is odd, `r ∣ m`, `p` is prime, `p ∣ chebT r a`,
       `¬ (p^2 ∣ chebT r a)`, and `p^2 ∣ chebT m a`, then `r * p ∣ m`.
     - `chebT_powerful_prime_propagation`: If `m` is odd and `chebT m a` is powerful
       (every prime dividing it divides it to at least the second power), then for every
       divisor `r ∣ m` and prime `p` with `p ∥ chebT r a`, we have `r * p ∣ m`.
-/

namespace ChebyshevPrimePropagation

/-! ### 1. Primality and Chebyshev Definitions -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsPowerfulInt (x : Int) : Prop :=
  ∀ p : Nat, IsPrime p → (p : Int) ∣ x → ((p : Int) ^ 2) ∣ x

def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, a => a
  | n + 2, a => 2 * a * chebT (n + 1) a - chebT n a

/-- Middle-term quotient `W_k(a)` such that `chebT (2*k + 1) a = a * chebW k a`. -/
def chebW : Nat → Int → Int
  | 0, _ => 1
  | 1, a => 4 * a * a - 3
  | k + 2, a => (4 * a * a - 2) * chebW (k + 1) a - chebW k a

theorem int_sq (z : Int) : z ^ 2 = z * z := by
  simp [Int.pow_succ, Int.pow_zero]

/-! ### 2. Chebyshev Product-to-Sum, Composition, and `W_k` Identities -/

theorem chebT_add_sub (a : Int) :
    ∀ m k : Nat, m ≤ k →
      chebT (k + m) a + chebT (k - m) a = 2 * chebT m a * chebT k a := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k hmk
    match m with
    | 0 => simp only [Nat.add_zero, Nat.sub_zero, chebT]; omega
    | 1 =>
      cases k with
      | zero => omega
      | succ k' =>
        have hk1 : k' + 1 + 1 = k' + 2 := rfl
        have hk2 : k' + 1 - 1 = k' := by omega
        rw [hk1, hk2]; simp only [chebT]; omega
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

theorem chebT_step_two (a : Int) (n : Nat) :
    chebT (n + 4) a = (4 * a * a - 2) * chebT (n + 2) a - chebT n a := by
  have h1 : chebT (n + 4) a = 2 * a * chebT (n + 3) a - chebT (n + 2) a := rfl
  have h2 : chebT (n + 3) a = 2 * a * chebT (n + 2) a - chebT (n + 1) a := rfl
  have h3 : chebT (n + 2) a = 2 * a * chebT (n + 1) a - chebT n a := rfl
  grind

theorem chebT_odd_eq_mul_W (a : Int) :
    ∀ k : Nat, chebT (2 * k + 1) a = a * chebW k a := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [chebT, chebW]
    | 1 =>
      show chebT 3 a = a * (4 * a * a - 3)
      simp only [chebT]; grind
    | k' + 2 =>
      have ih1 := ih (k' + 1) (by omega)
      have ih0 := ih k' (by omega)
      have hidx : 2 * (k' + 2) + 1 = (2 * k' + 1) + 4 := by omega
      have hidx1 : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
      rw [hidx, chebT_step_two, ← hidx1, ih1, ih0]
      simp only [chebW]; grind

/-- Fundamental congruence: `(a * a) ∣ (chebW k a - (-1)^k * (2*k + 1))`. -/
theorem chebW_mod_sq (a : Int) :
    ∀ k : Nat, (a * a) ∣ (chebW k a - (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [chebW]
    | 1 =>
      refine ⟨4, ?_⟩
      simp only [chebW]; grind
    | k' + 2 =>
      rcases ih (k' + 1) (by omega) with ⟨c1, hc1⟩
      rcases ih k' (by omega) with ⟨c0, hc0⟩
      have hpow2 : (-1 : Int) ^ (k' + 2) = (-1 : Int) ^ k' := by
        rw [Int.pow_succ, Int.pow_succ]; grind
      have hpow1 : (-1 : Int) ^ (k' + 1) = -((-1 : Int) ^ k') := by
        rw [Int.pow_succ]; grind
      refine ⟨4 * chebW (k' + 1) a - 2 * c1 - c0, ?_⟩
      simp only [chebW]
      rw [hpow2]
      rw [hpow1] at hc1
      have hcast1 : ((2 * (k' + 1) + 1 : Nat) : Int) = ((2 * k' + 1 : Nat) : Int) + 2 := by omega
      have hcast2 : ((2 * (k' + 2) + 1 : Nat) : Int) = ((2 * k' + 1 : Nat) : Int) + 4 := by omega
      rw [hcast1] at hc1
      rw [hcast2]
      grind

/-- `chebW k a` is ALWAYS odd for every `k : Nat` and `a : Int`! -/
theorem chebW_is_odd (a : Int) : ∀ k : Nat, chebW k a % 2 = 1 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 =>
      simp only [chebW]
      have : 4 * a * a - 3 = 2 * (2 * a * a - 2) + 1 := by grind
      rw [this, Int.mul_add_emod_self_left]; rfl
    | k' + 2 =>
      have ih0 := ih k' (by omega)
      simp only [chebW]
      have hdiff : (4 * a * a - 2) * chebW (k' + 1) a - chebW k' a =
                   2 * ((2 * a * a - 1) * chebW (k' + 1) a - chebW k' a) + chebW k' a := by grind
      rw [hdiff, Int.mul_add_emod_self_left]
      exact ih0

/-! ### 3. Exact 2-Adic Rigidity on Pell-Chebyshev Orbits (Generalizing Note #5818) -/

/-- For ALL `a : Int` and `k : Nat`, `chebT (2 * k) a` is ALWAYS odd. -/
theorem chebT_even_is_odd (a : Int) : ∀ k : Nat, chebT (2 * k) a % 2 = 1 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hidx]
    simp only [chebT]
    have hdiff : 2 * a * chebT (2 * k + 1) a - chebT (2 * k) a =
                 2 * (a * chebT (2 * k + 1) a - chebT (2 * k) a) + chebT (2 * k) a := by grind
    rw [hdiff, Int.mul_add_emod_self_left]
    exact ih

/-- Helper: if `w` is odd and `2^e ∣ a * w`, then `2^e ∣ a`. -/
theorem two_pow_dvd_of_mul_odd {a w : Int} (hw : w % 2 = 1) :
    ∀ e : Nat, ((2 : Int) ^ e) ∣ (a * w) → ((2 : Int) ^ e) ∣ a := by
  intro e
  induction e generalizing a with
  | zero =>
    intro _; exact ⟨a, by simp⟩
  | succ e ih =>
    intro hdvd
    -- First show 2 ∣ a
    have h2aw : (2 : Int) ∣ (a * w) := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨(2 : Int) ^ e * q, ?_⟩
      rw [Int.pow_succ] at hq
      grind
    have h2a : (2 : Int) ∣ a := by
      rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with h0 | h1
      · exact ⟨a / 2, by omega⟩
      · exfalso
        have hmod : (a * w) % 2 = 1 := by rw [Int.mul_emod, h1, hw]; rfl
        rcases h2aw with ⟨q, hq⟩
        rw [hq, Int.mul_emod_right] at hmod
        omega
    rcases h2a with ⟨a', ha'⟩
    have hdvd' : ((2 : Int) ^ e) ∣ (a' * w) := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [ha', Int.pow_succ] at hq
      grind
    rcases ih hdvd' with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [ha', hk, Int.pow_succ]; grind

/-- **Exact 2-adic rigidity**: for EVERY `a : Int`, `k : Nat`, and `e : Nat`,
    `2^e ∣ chebT (2 * k + 1) a ↔ 2^e ∣ a`. -/
theorem chebT_odd_two_pow_dvd_iff (a : Int) (k e : Nat) :
    ((2 : Int) ^ e) ∣ chebT (2 * k + 1) a ↔ ((2 : Int) ^ e) ∣ a := by
  rw [chebT_odd_eq_mul_W]
  constructor
  · exact two_pow_dvd_of_mul_odd (chebW_is_odd a k) e
  · rintro ⟨q, hq⟩
    exact ⟨q * chebW k a, by rw [hq, Int.mul_assoc]⟩

/-- **Mod-16 Pell Vacuity Theorem (absorbing ProofMesh Note #5818)**:
    if `16 ∣ chebT m a` for some `m`, then `m` is odd, `16 ∣ a`, and for EVERY `n : Nat`,
    `chebT n a % 16 ≠ 8` (in fact `chebT n a` is either `≡ 0 mod 16` or odd). -/
theorem chebT_no_mod16_eight_of_dvd16 {a : Int} {m : Nat} (hm : (16 : Int) ∣ chebT m a) :
    m % 2 = 1 ∧ (16 : Int) ∣ a ∧ ∀ n : Nat, chebT n a % 16 ≠ 8 := by
  have hm_odd : m % 2 = 1 := by
    by_cases he : m % 2 = 0
    · exfalso
      have hm_eq : m = 2 * (m / 2) := by omega
      rw [hm_eq] at hm
      have hodd := chebT_even_is_odd a (m / 2)
      rcases hm with ⟨q, hq⟩
      have : chebT (2 * (m / 2)) a % 2 = 0 := by
        rw [hq]; have : 16 * q = 2 * (8 * q) := by grind
        rw [this, Int.mul_emod_right]
      omega
    · omega
  have ha16 : (16 : Int) ∣ a := by
    have hm_eq : m = 2 * (m / 2) + 1 := by omega
    rw [hm_eq] at hm
    exact (chebT_odd_two_pow_dvd_iff a (m / 2) 4).mp hm
  refine ⟨hm_odd, ha16, ?_⟩
  intro n h8
  by_cases hne : n % 2 = 0
  · have hn_eq : n = 2 * (n / 2) := by omega
    rw [hn_eq] at h8
    have hodd := chebT_even_is_odd a (n / 2)
    omega
  · have hn_eq : n = 2 * (n / 2) + 1 := by omega
    rw [hn_eq] at h8
    have hd16 : (16 : Int) ∣ chebT (2 * (n / 2) + 1) a :=
      (chebT_odd_two_pow_dvd_iff a (n / 2) 4).mpr ha16
    rcases hd16 with ⟨q, hq⟩
    rw [hq, Int.mul_emod_right] at h8
    omega

/-! ### 4. General Odd-Index Prime Propagation Law -/

theorem dvd_mul_of_coprime_nat {a b c : Nat} (hcop : Nat.gcd a b = 1) (h : a ∣ b * c) : a ∣ c := by
  have hg : Nat.gcd (a * c) (b * c) = Nat.gcd a b * c := Nat.gcd_mul_right a c b
  rw [hcop, Nat.one_mul] at hg
  have h1 : a ∣ a * c := Nat.dvd_mul_right a c
  have h2 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd h1 h
  rwa [hg] at h2

theorem prime_dvd_mul_int {p : Nat} (hp : IsPrime p) {x y : Int}
    (h : (p : Int) ∣ x * y) : (p : Int) ∣ x ∨ (p : Int) ∣ y := by
  have hnat : p ∣ Int.natAbs x * Int.natAbs y := by
    rcases h with ⟨k, hk⟩
    refine ⟨Int.natAbs k, ?_⟩
    have := congrArg Int.natAbs hk
    rw [Int.natAbs_mul, Int.natAbs_mul] at this
    simpa using this
  by_cases hx : p ∣ Int.natAbs x
  · left
    rcases hx with ⟨k, hk⟩
    by_cases hxn : 0 ≤ x
    · refine ⟨(k : Int), ?_⟩
      have : x = (Int.natAbs x : Int) := by omega
      rw [this, hk, Int.natCast_mul]
    · refine ⟨-(k : Int), ?_⟩
      have : -x = (Int.natAbs x : Int) := by omega
      have hx_eq : x = -(Int.natAbs x : Int) := by omega
      rw [hx_eq, hk, Int.natCast_mul]; grind
  · right
    have hcop : Nat.gcd p (Int.natAbs x) = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left p (Int.natAbs x)) with h1 | heq
      · exact h1
      · exfalso; exact hx (by rw [← heq]; exact Nat.gcd_dvd_right p (Int.natAbs x))
    have hy : p ∣ Int.natAbs y := dvd_mul_of_coprime_nat hcop hnat
    rcases hy with ⟨k, hk⟩
    by_cases hyn : 0 ≤ y
    · refine ⟨(k : Int), ?_⟩
      have : y = (Int.natAbs y : Int) := by omega
      rw [this, hk, Int.natCast_mul]
    · refine ⟨-(k : Int), ?_⟩
      have : -y = (Int.natAbs y : Int) := by omega
      have hy_eq : y = -(Int.natAbs y : Int) := by omega
      rw [hy_eq, hk, Int.natCast_mul]; grind

/-- **General Odd-Index Prime Propagation Law** (absorbing ProofMesh `p364_lift_prime_propagation`):
    if `m` is odd, `r ∣ m`, `p` is prime, `p ∣ chebT r a`, `¬ (p^2 ∣ chebT r a)`,
    and `p^2 ∣ chebT m a`, then `r * p ∣ m`. -/
theorem chebT_prime_propagation {a : Int} {m r p : Nat}
    (hm_odd : m % 2 = 1) (hrm : r ∣ m) (hp : IsPrime p)
    (hp_dvd : (p : Int) ∣ chebT r a)
    (hp2_ndvd : ¬ ((p : Int) ^ 2 ∣ chebT r a))
    (hp2_m : ((p : Int) ^ 2) ∣ chebT m a) :
    r * p ∣ m := by
  rcases hrm with ⟨s, hms⟩
  have hs_odd : s % 2 = 1 := by
    have hmul : (r % 2 * (s % 2)) % 2 = 1 := by rw [← Nat.mul_mod, ← hms]; exact hm_odd
    rcases (by omega : s % 2 = 0 ∨ s % 2 = 1) with h0 | h1
    · rw [h0] at hmul; simp at hmul
    · exact h1
  let k := s / 2
  have hs_eq : s = 2 * k + 1 := by omega
  let x := chebT r a
  -- Step 1: chebT m a = chebT (r * s) a = chebT s x = x * chebW k x
  have hTm : chebT m a = x * chebW k x := by
    rw [hms, chebT_mul_compose, hs_eq, chebT_odd_eq_mul_W]
  -- Step 2: Since p ∣ x, p^2 ∤ x, and p^2 ∣ x * chebW k x, we must have p ∣ chebW k x!
  have hp_dvd_W : (p : Int) ∣ chebW k x := by
    rcases hp_dvd with ⟨c, hc⟩
    have hp_ndvd_c : ¬ ((p : Int) ∣ c) := by
      intro hpc
      rcases hpc with ⟨c', hc'⟩
      apply hp2_ndvd
      refine ⟨c', ?_⟩
      rw [int_sq, hc, hc']; grind
    have hp_dvd_cW : (p : Int) ∣ (c * chebW k x) := by
      have hxc : x = (p : Int) * c := hc
      rw [hTm, hxc] at hp2_m
      rcases hp2_m with ⟨q, hq⟩
      rw [int_sq] at hq
      have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
      refine ⟨q, ?_⟩
      have h1 : (p : Int) * (c * chebW k x) = (p : Int) * ((p : Int) * q) := by grind
      exact Int.eq_of_mul_eq_mul_left (by omega) h1
    rcases prime_dvd_mul_int hp hp_dvd_cW with hpc | hpW
    · exact absurd hpc hp_ndvd_c
    · exact hpW
  -- Step 3: chebW_mod_sq gives x^2 ∣ (chebW k x - (-1)^k * s), and p ∣ x, so p ∣ s!
  have hcong := chebW_mod_sq x k
  have hp_dvd_diff : (p : Int) ∣ (chebW k x - (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := by
    rcases hp_dvd with ⟨c, hc⟩
    have hxc : x = (p : Int) * c := hc
    rcases hcong with ⟨q, hq⟩
    refine ⟨c * x * q, ?_⟩
    rw [hq, hxc]; grind
  have hp_dvd_s_int : (p : Int) ∣ (s : Int) := by
    rw [← hs_eq] at hp_dvd_diff
    rcases hp_dvd_W with ⟨w1, hw1⟩
    rcases hp_dvd_diff with ⟨w2, hw2⟩
    have hsign : (-1 : Int) ^ k = 1 ∨ (-1 : Int) ^ k = -1 := by
      rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
      · left
        have hk2 : k = 2 * (k / 2) := by omega
        rw [hk2, Int.pow_mul]; have : (-1 : Int) ^ 2 = 1 := rfl; rw [this, Int.one_pow]
      · right
        have hk2 : k = 2 * (k / 2) + 1 := by omega
        rw [hk2, Int.pow_succ, Int.pow_mul]; have : (-1 : Int) ^ 2 = 1 := rfl; rw [this, Int.one_pow]; rfl
    rcases hsign with hpos | hneg
    · rw [hpos, Int.one_mul] at hw2
      exact ⟨w1 - w2, by grind⟩
    · rw [hneg] at hw2
      exact ⟨w2 - w1, by grind⟩
  have hp_dvd_s : p ∣ s := by
    rcases hp_dvd_s_int with ⟨q, hq⟩
    have hq_nn : 0 ≤ q := by
      by_cases hlt : q < 0
      · exfalso
        have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
        have hle : q ≤ -1 := by omega
        have := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) ≤ (p : Int))
        have : (p : Int) * (-1) = -(p : Int) := by omega
        omega
      · omega
    refine ⟨Int.toNat q, ?_⟩
    have hqn : (Int.toNat q : Int) = q := Int.toNat_of_nonneg hq_nn
    have : (s : Int) = ((p * Int.toNat q : Nat) : Int) := by
      rw [Int.natCast_mul, hqn]; exact hq
    exact Int.ofNat.inj this
  rcases hp_dvd_s with ⟨t, rfl⟩
  refine ⟨t, ?_⟩
  rw [hms, Nat.mul_assoc]

/-- **Powerful-Middle Corollary**:
    if `m` is odd and `chebT m a` is powerful, then for any divisor `r ∣ m` and any
    prime `p` dividing `chebT r a` to the first power (`p ∥ chebT r a`), we have `r * p ∣ m`. -/
theorem chebT_powerful_prime_propagation {a : Int} {m r p : Nat}
    (hm_odd : m % 2 = 1) (hrm : r ∣ m) (hp : IsPrime p)
    (hpow : IsPowerfulInt (chebT m a))
    (hp_dvd : (p : Int) ∣ chebT r a)
    (hp2_ndvd : ¬ ((p : Int) ^ 2 ∣ chebT r a)) :
    r * p ∣ m := by
  -- First note chebT r a ∣ chebT m a because m = r * s with s odd
  rcases hrm with ⟨s, hms⟩
  have hs_odd : s % 2 = 1 := by
    have hmul : (r % 2 * (s % 2)) % 2 = 1 := by rw [← Nat.mul_mod, ← hms]; exact hm_odd
    rcases (by omega : s % 2 = 0 ∨ s % 2 = 1) with h0 | h1
    · rw [h0] at hmul; simp at hmul
    · exact h1
  have hp_dvd_m : (p : Int) ∣ chebT m a := by
    let k := s / 2
    have hTm : chebT m a = chebT r a * chebW k (chebT r a) := by
      have hs_eq : s = 2 * k + 1 := by omega
      rw [hms, chebT_mul_compose, hs_eq, chebT_odd_eq_mul_W]
    rcases hp_dvd with ⟨c, hc⟩
    exact ⟨c * chebW k (chebT r a), by rw [hTm, hc, Int.mul_assoc]⟩
  have hp2_m : ((p : Int) ^ 2) ∣ chebT m a := hpow p hp hp_dvd_m
  exact chebT_prime_propagation hm_odd ⟨s, hms⟩ hp hp_dvd hp2_ndvd hp2_m

#print axioms chebT_even_is_odd
#print axioms chebT_odd_two_pow_dvd_iff
#print axioms chebT_no_mod16_eight_of_dvd16
#print axioms chebT_prime_propagation
#print axioms chebT_powerful_prime_propagation

end ChebyshevPrimePropagation
