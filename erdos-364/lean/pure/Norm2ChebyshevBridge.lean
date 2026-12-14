/-
  Entry 028: Norm-2 Pell Orbit to Chebyshev Bridge & Unbounded Forced Index Divisibility
  for the Smallest Genus-Immune b = 1 Primes (a = 7, 23, 47)
  Zero-dependency pure Lean 4 (no Mathlib, no sorry, standard axioms only).

  Fuses Entry 025 (`ZSqrt2UnitReduction.lean`) and Entry 027 (`ChebyshevPrimePropagation.lean`)
  via the exact algebraic identity:
      (norm2Orbit d u0 v0 n).1 ^ 2 - 1 = chebT (2 * n + 1) (u0 ^ 2 - 1)
  valid for EVERY `d u0 v0 : Int` with `u0^2 - d * v0^2 = 2` and EVERY `n : Nat`.

  Consequences (all proved with zero Mathlib, zero sorry, standard axioms only):
  1. `norm2_orbit_sq_sub_one_eq_chebT`: Exact identity `x_n^2 - 1 = T_{2n+1}(u0^2 - 1)`.
  2. `norm2_orbit_two_pow_dvd_iff`: Exact 2-adic valuation rigidity along the entire Norm-2 orbit:
       `2^e ∣ (x_n^2 - 1) ↔ 2^e ∣ (u0^2 - 1)`.
  3. `norm2_orbit_powerful_prime_propagation`: If `x_n^2 - 1` is powerful, then for every
       `r ∣ (2 * n + 1)` and prime `p ∥ T_r(u0^2 - 1)`, we have `r * p ∣ (2 * n + 1)`.
  4. **Unbounded forced index divisibility for genus-immune `b = 1` primes** (no upper bound on `X`!):
     - `a7_b1_forced_index_divisibility`: For `a = 7` (`u0 = 3, v0 = 1`),
         `7 ∣ y_n` and `x_n^2 - 1` powerful force `114254287 ∣ (2 * n + 1)`
         (`114254287 = 7 * 29 * 197 * 2857`, forcing `X > 10^(10^8)`!).
     - `a23_b1_forced_index_divisibility`: For `a = 23` (`u0 = 5, v0 = 1`),
         `23 ∣ y_n` and `x_n^2 - 1` powerful force `52923 ∣ (2 * n + 1)`
         (`52923 = 3 * 13 * 23 * 59`).
     - `a47_b1_forced_index_divisibility`: For `a = 47` (`u0 = 7, v0 = 1`),
         `47 ∣ y_n` and `x_n^2 - 1` powerful force `433011 ∣ (2 * n + 1)`
         (`433011 = 3 * 37 * 47 * 83`).
-/

namespace Norm2ChebyshevBridge

/-! ### 1. Definitions -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsPowerfulInt (x : Int) : Prop :=
  ∀ p : Nat, IsPrime p → (p : Int) ∣ x → ((p : Int) ^ 2) ∣ x

def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, a => a
  | n + 2, a => 2 * a * chebT (n + 1) a - chebT n a

def chebW : Nat → Int → Int
  | 0, _ => 1
  | 1, a => 4 * a * a - 3
  | k + 2, a => (4 * a * a - 2) * chebW (k + 1) a - chebW k a

def norm2Step (d u v : Int) (p : Int × Int) : Int × Int :=
  ((d * v ^ 2 + 1) * p.1 + d * u * v * p.2, u * v * p.1 + (d * v ^ 2 + 1) * p.2)

def norm2Orbit (d u v : Int) : Nat → Int × Int
  | 0 => (u, v)
  | n + 1 => norm2Step d u v (norm2Orbit d u v n)

theorem int_sq (z : Int) : z ^ 2 = z * z := by
  simp [Int.pow_succ, Int.pow_zero]

/-! ### 2. Norm-2 Orbit Recurrence and Exact Bridge `x_n^2 - 1 = T_{2n+1}(u0^2 - 1)` -/

theorem norm2_orbit_eq (d u v : Int) (h0 : u ^ 2 - d * v ^ 2 = 2) :
    ∀ n : Nat, (norm2Orbit d u v n).1 ^ 2 - d * (norm2Orbit d u v n).2 ^ 2 = 2
  | 0 => h0
  | n + 1 => by
    have ih := norm2_orbit_eq d u v h0 n
    simp only [norm2Orbit, norm2Step]
    simp only [int_sq] at h0 ih ⊢
    grind

/-- Second-order linear recurrence for `x_n^2 - 1` along the Norm-2 orbit:
    let `M = u^2 - 1`. Then `X_{n+2} = (4 M^2 - 2) X_{n+1} - X_n`. -/
theorem norm2_orbit_x_recurrence (d u v : Int) (h0 : u ^ 2 - d * v ^ 2 = 2) (n : Nat) :
    (norm2Orbit d u v (n + 2)).1 =
      2 * (u ^ 2 - 1) * (norm2Orbit d u v (n + 1)).1 - (norm2Orbit d u v n).1 := by
  simp only [norm2Orbit, norm2Step]
  simp only [int_sq] at h0 ⊢
  grind

theorem norm2_orbit_sq_sub_one_recurrence (d u v : Int) (h0 : u ^ 2 - d * v ^ 2 = 2) (n : Nat) :
    ((norm2Orbit d u v (n + 2)).1 ^ 2 - 1) =
      (4 * (u ^ 2 - 1) * (u ^ 2 - 1) - 2) * ((norm2Orbit d u v (n + 1)).1 ^ 2 - 1) -
      ((norm2Orbit d u v n).1 ^ 2 - 1) := by
  have heq_n := norm2_orbit_eq d u v h0 n
  have heq_n1 := norm2_orbit_eq d u v h0 (n + 1)
  simp only [norm2Orbit, norm2Step] at heq_n1 ⊢
  simp only [int_sq] at h0 heq_n heq_n1 ⊢
  grind

theorem chebT_step_two (a : Int) (n : Nat) :
    chebT (n + 4) a = (4 * a * a - 2) * chebT (n + 2) a - chebT n a := by
  have h1 : chebT (n + 4) a = 2 * a * chebT (n + 3) a - chebT (n + 2) a := rfl
  have h2 : chebT (n + 3) a = 2 * a * chebT (n + 2) a - chebT (n + 1) a := rfl
  have h3 : chebT (n + 2) a = 2 * a * chebT (n + 1) a - chebT n a := rfl
  grind

/-- **Exact Bridge Theorem**:
    for all `d, u, v` with `u^2 - d * v^2 = 2` and all `n : Nat`,
    `(norm2Orbit d u v n).1 ^ 2 - 1 = chebT (2 * n + 1) (u^2 - 1)`. -/
theorem norm2_orbit_sq_sub_one_eq_chebT (d u v : Int) (h0 : u ^ 2 - d * v ^ 2 = 2) :
    ∀ n : Nat, (norm2Orbit d u v n).1 ^ 2 - 1 = chebT (2 * n + 1) (u ^ 2 - 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [norm2Orbit, chebT]
    | 1 =>
      show (norm2Orbit d u v 1).1 ^ 2 - 1 = chebT 3 (u ^ 2 - 1)
      simp only [norm2Orbit, norm2Step, chebT]
      simp only [int_sq] at h0 ⊢
      grind
    | n' + 2 =>
      have ih1 := ih (n' + 1) (by omega)
      have ih0 := ih n' (by omega)
      rw [norm2_orbit_sq_sub_one_recurrence d u v h0 n', ih1, ih0]
      have hidx : 2 * (n' + 2) + 1 = (2 * n' + 1) + 4 := by omega
      have hidx1 : 2 * (n' + 1) + 1 = (2 * n' + 1) + 2 := by omega
      rw [hidx, chebT_step_two, ← hidx1]

/-! ### 3. Norm-2 Orbit Index Congruence (`d ∣ y_n ↔ d ∣ (2n+1) * v`) -/

theorem norm2_orbit_mod (d u v : Int) (h0 : u ^ 2 - d * v ^ 2 = 2) :
    ∀ n : Nat,
      (d * v ^ 2) ∣ ((norm2Orbit d u v n).1 - u) ∧
      (d * v ^ 2) ∣ ((norm2Orbit d u v n).2 - ((2 * n + 1 : Nat) : Int) * v) := by
  intro n
  induction n with
  | zero => simp [norm2Orbit]
  | succ n ih =>
    rcases ih with ⟨⟨kx, hkx⟩, ⟨ky, hky⟩⟩
    simp only [norm2Orbit, norm2Step]
    let xn := (norm2Orbit d u v n).1
    let yn := (norm2Orbit d u v n).2
    have hxn : xn = u + d * v ^ 2 * kx := by omega
    have hyn : yn = ((2 * n + 1 : Nat) : Int) * v + d * v ^ 2 * ky := by omega
    constructor
    · refine ⟨xn + kx + u * ((2 * n + 1 : Nat) : Int) + d * u * v * ky, ?_⟩
      change (d * v ^ 2 + 1) * xn + d * u * v * yn - u =
             d * v ^ 2 * (xn + kx + u * ((2 * n + 1 : Nat) : Int) + d * u * v * ky)
      rw [hxn, hyn, int_sq]; grind
    · refine ⟨v + u * v * kx + yn + ky, ?_⟩
      change u * v * xn + (d * v ^ 2 + 1) * yn - ((2 * (n + 1) + 1 : Nat) : Int) * v =
             d * v ^ 2 * (v + u * v * kx + yn + ky)
      have hcast : ((2 * (n + 1) + 1 : Nat) : Int) = ((2 * n + 1 : Nat) : Int) + 2 := by omega
      rw [hcast, hxn, hyn]
      simp only [int_sq] at h0 ⊢; grind

theorem norm2_orbit_dvd_iff (d u v : Int) (h0 : u ^ 2 - d * v ^ 2 = 2) (n : Nat) :
    d ∣ (norm2Orbit d u v n).2 ↔ d ∣ ((2 * n + 1 : Nat) : Int) * v := by
  have hmod := (norm2_orbit_mod d u v h0 n).2
  rcases hmod with ⟨k, hk⟩
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m - v ^ 2 * k, by grind⟩
  · rintro ⟨m, hm⟩; exact ⟨m + v ^ 2 * k, by grind⟩

/-! ### 4. Chebyshev Composition, 2-Adic Rigidity, and Prime Propagation -/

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
      simp only [chebT]; omega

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

theorem chebW_mod_sq (a : Int) :
    ∀ k : Nat, (a * a) ∣ (chebW k a - (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [chebW]
    | 1 => refine ⟨4, ?_⟩; simp only [chebW]; grind
    | k' + 2 =>
      rcases ih (k' + 1) (by omega) with ⟨c1, hc1⟩
      rcases ih k' (by omega) with ⟨c0, hc0⟩
      have hpow2 : (-1 : Int) ^ (k' + 2) = (-1 : Int) ^ k' := by
        rw [Int.pow_succ, Int.pow_succ]; grind
      have hpow1 : (-1 : Int) ^ (k' + 1) = -((-1 : Int) ^ k') := by
        rw [Int.pow_succ]; grind
      refine ⟨4 * chebW (k' + 1) a - 2 * c1 - c0, ?_⟩
      simp only [chebW]; rw [hpow2]; rw [hpow1] at hc1
      have hcast1 : ((2 * (k' + 1) + 1 : Nat) : Int) = ((2 * k' + 1 : Nat) : Int) + 2 := by omega
      have hcast2 : ((2 * (k' + 2) + 1 : Nat) : Int) = ((2 * k' + 1 : Nat) : Int) + 4 := by omega
      rw [hcast1] at hc1; rw [hcast2]; grind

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
      rw [hdiff, Int.mul_add_emod_self_left]; exact ih0

theorem two_pow_dvd_of_mul_odd {a w : Int} (hw : w % 2 = 1) :
    ∀ e : Nat, ((2 : Int) ^ e) ∣ (a * w) → ((2 : Int) ^ e) ∣ a := by
  intro e
  induction e generalizing a with
  | zero => intro _; exact ⟨a, by simp⟩
  | succ e ih =>
    intro hdvd
    have h2aw : (2 : Int) ∣ (a * w) := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨(2 : Int) ^ e * q, ?_⟩; rw [Int.pow_succ] at hq; grind
    have h2a : (2 : Int) ∣ a := by
      rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with h0 | h1
      · exact ⟨a / 2, by omega⟩
      · exfalso
        have hmod : (a * w) % 2 = 1 := by rw [Int.mul_emod, h1, hw]; rfl
        rcases h2aw with ⟨q, hq⟩; rw [hq, Int.mul_emod_right] at hmod; omega
    rcases h2a with ⟨a', ha'⟩
    have hdvd' : ((2 : Int) ^ e) ∣ (a' * w) := by
      rcases hdvd with ⟨q, hq⟩; refine ⟨q, ?_⟩; rw [ha', Int.pow_succ] at hq; grind
    rcases ih hdvd' with ⟨k, hk⟩
    exact ⟨k, by rw [ha', hk, Int.pow_succ]; grind⟩

/-- **Exact 2-adic rigidity on Norm-2 Pell orbits**:
    `2^e ∣ (x_n^2 - 1) ↔ 2^e ∣ (u^2 - 1)` for all `e, n : Nat`. -/
theorem norm2_orbit_two_pow_dvd_iff (d u v : Int) (h0 : u ^ 2 - d * v ^ 2 = 2) (n e : Nat) :
    ((2 : Int) ^ e) ∣ ((norm2Orbit d u v n).1 ^ 2 - 1) ↔ ((2 : Int) ^ e) ∣ (u ^ 2 - 1) := by
  rw [norm2_orbit_sq_sub_one_eq_chebT d u v h0 n, chebT_odd_eq_mul_W]
  constructor
  · exact two_pow_dvd_of_mul_odd (chebW_is_odd (u ^ 2 - 1) n) e
  · rintro ⟨q, hq⟩; exact ⟨q * chebW n (u ^ 2 - 1), by rw [hq, Int.mul_assoc]⟩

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
      have hy_eq : y = -(Int.natAbs y : Int) := by omega
      rw [hy_eq, hk, Int.natCast_mul]; grind

theorem chebT_powerful_prime_propagation {a : Int} {m r p : Nat}
    (hm_odd : m % 2 = 1) (hrm : r ∣ m) (hp : IsPrime p)
    (hpow : IsPowerfulInt (chebT m a))
    (hp_dvd : (p : Int) ∣ chebT r a)
    (hp2_ndvd : ¬ ((p : Int) ^ 2 ∣ chebT r a)) :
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
  have hTm : chebT m a = x * chebW k x := by
    rw [hms, chebT_mul_compose, hs_eq, chebT_odd_eq_mul_W]
  have hp_dvd_m : (p : Int) ∣ chebT m a := by
    rcases hp_dvd with ⟨c, hc⟩
    have hxc : x = (p : Int) * c := hc
    exact ⟨c * chebW k x, by rw [hTm, hxc, Int.mul_assoc]⟩
  have hp2_m : ((p : Int) ^ 2) ∣ chebT m a := hpow p hp hp_dvd_m
  have hp_dvd_W : (p : Int) ∣ chebW k x := by
    rcases hp_dvd with ⟨c, hc⟩
    have hxc : x = (p : Int) * c := hc
    have hp_ndvd_c : ¬ ((p : Int) ∣ c) := by
      intro hpc; rcases hpc with ⟨c', hc'⟩; apply hp2_ndvd
      exact ⟨c', by rw [int_sq, hc, hc']; grind⟩
    have hp_dvd_cW : (p : Int) ∣ (c * chebW k x) := by
      rw [hTm, hxc] at hp2_m
      rcases hp2_m with ⟨q, hq⟩; rw [int_sq] at hq
      have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
      refine ⟨q, ?_⟩
      exact Int.eq_of_mul_eq_mul_left (by omega) (by grind : (p : Int) * (c * chebW k x) = (p : Int) * ((p : Int) * q))
    rcases prime_dvd_mul_int hp hp_dvd_cW with hpc | hpW
    · exact absurd hpc hp_ndvd_c
    · exact hpW
  have hcong := chebW_mod_sq x k
  have hp_dvd_diff : (p : Int) ∣ (chebW k x - (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int)) := by
    rcases hp_dvd with ⟨c, hc⟩
    have hxc : x = (p : Int) * c := hc
    rcases hcong with ⟨q, hq⟩
    exact ⟨c * x * q, by rw [hq, hxc]; grind⟩
  have hp_dvd_s_int : (p : Int) ∣ (s : Int) := by
    rw [← hs_eq] at hp_dvd_diff
    rcases hp_dvd_W with ⟨w1, hw1⟩
    rcases hp_dvd_diff with ⟨w2, hw2⟩
    have hsign : (-1 : Int) ^ k = 1 ∨ (-1 : Int) ^ k = -1 := by
      rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
      · left; have hk2 : k = 2 * (k / 2) := by omega
        rw [hk2, Int.pow_mul]; have : (-1 : Int) ^ 2 = 1 := rfl; rw [this, Int.one_pow]
      · right; have hk2 : k = 2 * (k / 2) + 1 := by omega
        rw [hk2, Int.pow_succ, Int.pow_mul]; have : (-1 : Int) ^ 2 = 1 := rfl; rw [this, Int.one_pow]; rfl
    rcases hsign with hpos | hneg
    · rw [hpos, Int.one_mul] at hw2; exact ⟨w1 - w2, by grind⟩
    · rw [hneg] at hw2; exact ⟨w2 - w1, by grind⟩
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
    have : (s : Int) = ((p * Int.toNat q : Nat) : Int) := by rw [Int.natCast_mul, hqn]; exact hq
    exact Int.ofNat.inj this
  rcases hp_dvd_s with ⟨t, rfl⟩
  exact ⟨t, by rw [hms, Nat.mul_assoc]⟩

/-- **Norm-2 Orbit Prime Propagation**:
    if `u^2 - d * v^2 = 2` and `x_n^2 - 1` is powerful, then for any divisor `r ∣ (2 * n + 1)`
    and any prime `p ∥ chebT r (u^2 - 1)`, we have `r * p ∣ (2 * n + 1)`. -/
theorem norm2_orbit_powerful_prime_propagation {d u v : Int} (h0 : u ^ 2 - d * v ^ 2 = 2)
    {n r p : Nat} (hr : r ∣ (2 * n + 1)) (hp : IsPrime p)
    (hpow : IsPowerfulInt ((norm2Orbit d u v n).1 ^ 2 - 1))
    (hp_dvd : (p : Int) ∣ chebT r (u ^ 2 - 1))
    (hp2_ndvd : ¬ ((p : Int) ^ 2 ∣ chebT r (u ^ 2 - 1))) :
    r * p ∣ (2 * n + 1) := by
  rw [norm2_orbit_sq_sub_one_eq_chebT d u v h0 n] at hpow
  exact chebT_powerful_prime_propagation (by omega) hr hp hpow hp_dvd hp2_ndvd

/-! ### 5. Unbounded Forced Index Divisibility for `a = 7, 23, 47` (`b = 1` Branch) -/

/-- Decidable primality checker for concrete small primes. -/
def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false
  else
    let rec loop (d fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | fuel' + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else loop (d + 1) fuel'
    loop 2 n

theorem isPrimeBool_loop_sound (n : Nat) :
    ∀ (fuel d : Nat), 2 ≤ d → n < d + fuel →
      isPrimeBool.loop n d fuel = true →
      ∀ k : Nat, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd hlt _ k hdk hk2
    have hkk : k ≤ k * k := Nat.le_mul_of_pos_right k (by omega)
    omega
  | succ fuel ih =>
    intro d hd hlt hloop k hdk hk2
    unfold isPrimeBool.loop at hloop
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ite_false] at hloop
      by_cases hmod : (n % d == 0) = true
      · simp [hmod] at hloop
      · simp only [hmod] at hloop
        by_cases hkeq : k = d
        · subst hkeq
          intro hdn
          have hm0 : n % k = 0 := Nat.mod_eq_zero_of_dvd hdn
          have : (n % k == 0) = true := beq_iff_eq.mpr hm0
          exact hmod this
        · exact ih (d + 1) (by omega) (by omega) hloop k (by omega) hk2

theorem isPrime_of_bool {p : Nat} (h : isPrimeBool p = true) : IsPrime p := by
  unfold isPrimeBool at h
  by_cases hlt : p < 2
  · simp [hlt] at h
  · simp only [hlt, ite_false] at h
    refine ⟨by omega, ?_⟩
    intro d hd
    have hloop := isPrimeBool_loop_sound p p 2 (by omega) (by omega) h
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdp : d = p
      · exact Or.inr hdp
      · exfalso
        have hd0 : 0 < d := by
          cases d with
          | zero => rcases hd with ⟨q, hq⟩; omega
          | succ _ => exact Nat.succ_pos _
        have hdle : d ≤ p := Nat.le_of_dvd (by omega) hd
        rcases hd with ⟨q, hq⟩
        have hq2 : 2 ≤ q := by
          cases q with
          | zero => omega
          | succ q' =>
            cases q' with
            | zero => omega
            | succ _ => omega
        by_cases hdq : d ≤ q
        · have hd2 : d * d ≤ p := by
            have := Nat.mul_le_mul_left d hdq; omega
          exact hloop d (by omega) hd2 ⟨q, hq⟩
        · have hq_le_d : q ≤ d := by omega
          have hq2' : q * q ≤ p := by
            have := Nat.mul_le_mul_left q hq_le_d; rw [Nat.mul_comm] at hq; omega
          exact hloop q hq2 hq2' ⟨d, by rw [Nat.mul_comm]; exact hq⟩

theorem nat_dvd_of_int_dvd {a b : Nat} (h : (a : Int) ∣ (b : Int)) : a ∣ b := by
  rcases h with ⟨k, hk⟩
  by_cases ha0 : a = 0
  · subst ha0; simp at hk; subst hk; exact ⟨0, rfl⟩
  · have hk_nn : 0 ≤ k := by
      by_cases hlt : k < 0
      · exfalso
        have hle : k ≤ -1 := by omega
        have := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) ≤ (a : Int))
        have : (a : Int) * (-1) = -(a : Int) := by omega
        omega
      · omega
    refine ⟨Int.toNat k, ?_⟩
    have hkn : (Int.toNat k : Int) = k := Int.toNat_of_nonneg hk_nn
    have : (b : Int) = ((a * Int.toNat k : Nat) : Int) := by rw [Int.natCast_mul, hkn]; exact hk
    exact Int.ofNat.inj this

theorem lcm_mul_dvd {a b n : Nat} (hcop : Nat.gcd a b = 1) (ha : a ∣ n) (hb : b ∣ n) :
    a * b ∣ n := by
  rcases ha with ⟨k, rfl⟩
  have hbk : b ∣ k := dvd_mul_of_coprime_nat (by rwa [Nat.gcd_comm]) hb
  rcases hbk with ⟨m, rfl⟩
  exact ⟨m, (Nat.mul_assoc a b m).symm⟩

/-- **Unbounded Forced Index Divisibility for `a = 7, b = 1`**:
    on the Norm-2 orbit of `u^2 - 7 v^2 = 2` starting at `(3, 1)`, if `7 ∣ y_n`
    and `x_n^2 - 1` is powerful, then `114254287 = 7 * 29 * 197 * 2857` divides `2 * n + 1`! -/
theorem a7_b1_forced_index_divisibility {n : Nat}
    (h7y : (7 : Int) ∣ (norm2Orbit 7 3 1 n).2)
    (hpow : IsPowerfulInt ((norm2Orbit 7 3 1 n).1 ^ 2 - 1)) :
    114254287 ∣ (2 * n + 1) := by
  have h0 : (3 : Int) ^ 2 - 7 * (1 : Int) ^ 2 = 2 := by decide
  have h7_int : (7 : Int) ∣ ((2 * n + 1 : Nat) : Int) * 1 := (norm2_orbit_dvd_iff 7 3 1 h0 n).mp h7y
  rw [Int.mul_one] at h7_int
  have h7 : 7 ∣ (2 * n + 1) := nat_dvd_of_int_dvd h7_int
  have ht7 : chebT 7 ((3 : Int) ^ 2 - 1) = 130576328 := by decide
  have hp29 : IsPrime 29 := isPrime_of_bool (by decide)
  have hp197 : IsPrime 197 := isPrime_of_bool (by decide)
  have hp2857 : IsPrime 2857 := isPrime_of_bool (by decide)
  have h29 : 7 * 29 ∣ (2 * n + 1) :=
    norm2_orbit_powerful_prime_propagation h0 h7 hp29 hpow
      (by rw [ht7]; exact ⟨4502632, by decide⟩)
      (by rw [ht7]; rintro ⟨k, hk⟩; omega)
  have h197 : 7 * 197 ∣ (2 * n + 1) :=
    norm2_orbit_powerful_prime_propagation h0 h7 hp197 hpow
      (by rw [ht7]; exact ⟨662824, by decide⟩)
      (by rw [ht7]; rintro ⟨k, hk⟩; omega)
  have h2857 : 7 * 2857 ∣ (2 * n + 1) :=
    norm2_orbit_powerful_prime_propagation h0 h7 hp2857 hpow
      (by rw [ht7]; exact ⟨45704, by decide⟩)
      (by rw [ht7]; rintro ⟨k, hk⟩; omega)
  have d29 : 29 ∣ (2 * n + 1) := Nat.dvd_trans ⟨7, by decide⟩ h29
  have d197 : 197 ∣ (2 * n + 1) := Nat.dvd_trans ⟨7, by decide⟩ h197
  have d2857 : 2857 ∣ (2 * n + 1) := Nat.dvd_trans ⟨7, by decide⟩ h2857
  have h7_29 : 7 * 29 ∣ (2 * n + 1) := h29
  have h7_29_197 : (7 * 29) * 197 ∣ (2 * n + 1) :=
    lcm_mul_dvd (by decide) h7_29 d197
  have hall : ((7 * 29) * 197) * 2857 ∣ (2 * n + 1) :=
    lcm_mul_dvd (by decide) h7_29_197 d2857
  exact hall

/-- **Unbounded Forced Index Divisibility for `a = 23, b = 1`**:
    on the Norm-2 orbit of `u^2 - 23 v^2 = 2` starting at `(5, 1)`, if `23 ∣ y_n`
    and `x_n^2 - 1` is powerful, then `52923 = 3 * 13 * 23 * 59` divides `2 * n + 1`! -/
theorem a23_b1_forced_index_divisibility {n : Nat}
    (h23y : (23 : Int) ∣ (norm2Orbit 23 5 1 n).2)
    (hpow : IsPowerfulInt ((norm2Orbit 23 5 1 n).1 ^ 2 - 1)) :
    52923 ∣ (2 * n + 1) := by
  have h0 : (5 : Int) ^ 2 - 23 * (1 : Int) ^ 2 = 2 := by decide
  have h23_int : (23 : Int) ∣ ((2 * n + 1 : Nat) : Int) * 1 := (norm2_orbit_dvd_iff 23 5 1 h0 n).mp h23y
  rw [Int.mul_one] at h23_int
  have h23 : 23 ∣ (2 * n + 1) := nat_dvd_of_int_dvd h23_int
  have hp3 : IsPrime 3 := isPrime_of_bool (by decide)
  have hp13 : IsPrime 13 := isPrime_of_bool (by decide)
  have hp59 : IsPrime 59 := isPrime_of_bool (by decide)
  have ht1 : chebT 1 ((5 : Int) ^ 2 - 1) = 24 := by decide
  have h3_1 : 1 * 3 ∣ (2 * n + 1) :=
    norm2_orbit_powerful_prime_propagation h0 (Nat.one_dvd _) hp3 hpow
      (by rw [ht1]; exact ⟨8, by decide⟩)
      (by rw [ht1]; rintro ⟨k, hk⟩; omega)
  have h3 : 3 ∣ (2 * n + 1) := by simpa using h3_1
  have ht3 : chebT 3 ((5 : Int) ^ 2 - 1) = 55224 := by decide
  have h13 : 3 * 13 ∣ (2 * n + 1) :=
    norm2_orbit_powerful_prime_propagation h0 h3 hp13 hpow
      (by rw [ht3]; exact ⟨4248, by decide⟩)
      (by rw [ht3]; rintro ⟨k, hk⟩; omega)
  have h59 : 3 * 59 ∣ (2 * n + 1) :=
    norm2_orbit_powerful_prime_propagation h0 h3 hp59 hpow
      (by rw [ht3]; exact ⟨936, by decide⟩)
      (by rw [ht3]; rintro ⟨k, hk⟩; omega)
  have d59 : 59 ∣ (2 * n + 1) := Nat.dvd_trans ⟨3, by decide⟩ h59
  have h3_13_23 : (3 * 13) * 23 ∣ (2 * n + 1) := lcm_mul_dvd (by decide) h13 h23
  exact lcm_mul_dvd (by decide) h3_13_23 d59

/-- **Unbounded Forced Index Divisibility for `a = 47, b = 1`**:
    on the Norm-2 orbit of `u^2 - 47 v^2 = 2` starting at `(7, 1)`, if `47 ∣ y_n`
    and `x_n^2 - 1` is powerful, then `433011 = 3 * 37 * 47 * 83` divides `2 * n + 1`! -/
theorem a47_b1_forced_index_divisibility {n : Nat}
    (h47y : (47 : Int) ∣ (norm2Orbit 47 7 1 n).2)
    (hpow : IsPowerfulInt ((norm2Orbit 47 7 1 n).1 ^ 2 - 1)) :
    433011 ∣ (2 * n + 1) := by
  have h0 : (7 : Int) ^ 2 - 47 * (1 : Int) ^ 2 = 2 := by decide
  have h47_int : (47 : Int) ∣ ((2 * n + 1 : Nat) : Int) * 1 := (norm2_orbit_dvd_iff 47 7 1 h0 n).mp h47y
  rw [Int.mul_one] at h47_int
  have h47 : 47 ∣ (2 * n + 1) := nat_dvd_of_int_dvd h47_int
  have hp3 : IsPrime 3 := isPrime_of_bool (by decide)
  have hp37 : IsPrime 37 := isPrime_of_bool (by decide)
  have hp83 : IsPrime 83 := isPrime_of_bool (by decide)
  have ht1 : chebT 1 ((7 : Int) ^ 2 - 1) = 48 := by decide
  have h3_1 : 1 * 3 ∣ (2 * n + 1) :=
    norm2_orbit_powerful_prime_propagation h0 (Nat.one_dvd _) hp3 hpow
      (by rw [ht1]; exact ⟨16, by decide⟩)
      (by rw [ht1]; rintro ⟨k, hk⟩; omega)
  have h3 : 3 ∣ (2 * n + 1) := by simpa using h3_1
  have ht3 : chebT 3 ((7 : Int) ^ 2 - 1) = 442224 := by decide
  have h37 : 3 * 37 ∣ (2 * n + 1) :=
    norm2_orbit_powerful_prime_propagation h0 h3 hp37 hpow
      (by rw [ht3]; exact ⟨11952, by decide⟩)
      (by rw [ht3]; rintro ⟨k, hk⟩; omega)
  have h83 : 3 * 83 ∣ (2 * n + 1) :=
    norm2_orbit_powerful_prime_propagation h0 h3 hp83 hpow
      (by rw [ht3]; exact ⟨5328, by decide⟩)
      (by rw [ht3]; rintro ⟨k, hk⟩; omega)
  have d83 : 83 ∣ (2 * n + 1) := Nat.dvd_trans ⟨3, by decide⟩ h83
  have h3_37_47 : (3 * 37) * 47 ∣ (2 * n + 1) := lcm_mul_dvd (by decide) h37 h47
  exact lcm_mul_dvd (by decide) h3_37_47 d83

#print axioms norm2_orbit_sq_sub_one_eq_chebT
#print axioms norm2_orbit_two_pow_dvd_iff
#print axioms norm2_orbit_powerful_prime_propagation
#print axioms a7_b1_forced_index_divisibility
#print axioms a23_b1_forced_index_divisibility
#print axioms a47_b1_forced_index_divisibility

end Norm2ChebyshevBridge
