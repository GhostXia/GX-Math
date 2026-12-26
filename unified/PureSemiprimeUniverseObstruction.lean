/-
  PureSemiprimeUniverseObstruction.lean
  -----------------------------------------------------------------------------
  Card 52 (Inverted Goldbach / Pure-Semiprime Universe Conservation Law):
  PURE-SEMIPRIME UNIVERSE FLUX OVERFLOW, QUARTIC–CUBIC SIEVE IMPOSSIBILITY
  (`d_lo⁴ < D² ≤ H ≤ d_lo³`), AND THE BEYOND-BV BREAKTHROUGH CORRIDOR

  100% standalone pure Lean 4.36.0 — ZERO Mathlib, ZERO external imports, ZERO sorry.

  Mathematical & Structural Overview:
    For a window of source primes (a separate hypothesis), failure of Goldbach in a rough
    cubic window `W` (`2 ≤ N - p < (d_lo + 1)³`) forces a **100% Pure-Semiprime
    Universe** where every complement `N - p` is a semiprime `q₁ * q₂`:
      1. Section 1 (Pure-Semiprime Universe Structural Law):
         - `pure_semiprime_has_tiny_band_prime_factor`: every `d_lo`-rough
           composite `n < (d_lo + 1)³` with `(d_lo + 1)³ ≤ (d_hi + 1)²` has a
           prime divisor `q` in the tiny band `d_lo < q ≤ d_hi`.
         - `pure_semiprime_universe_forces_flux_ge_window`: if Goldbach fails
           on `W` (pure-semiprime universe), then the tiny-band flux must satisfy
           `|W| ≤ ∑_{q ∈ B_tiny} |{p ∈ W : q ∣ (N - p)}|`; contrapositively,
           `totalTinyFlux < |W| ⟹ ∃ p ∈ W, IsPrime (N - p)`.
      2. Section 2 (Exact Quartic–Cubic Sieve Conservation Law, `[propext, Quot.sound]`):
         - `quartic_cubic_sieve_impossibility`: for ALL `d_lo ≥ 1`, it is
           IMPOSSIBLE to simultaneously satisfy:
             (i)   Pure-semiprime cubic shell: `H ≤ d_lo³`;
             (ii)  Linear-sieve non-emptiness (`s > 2`): `d_lo² < D`;
             (iii) Short-interval Bombieri–Vinogradov cap: `D² ≤ H`.
         - `linear_sieve_forces_cubic_overflow`: whenever `d_lo² < D` and
           `D² ≤ H`, necessarily `d_lo³ < H` (and for `d_lo ≥ 3`, `(d_lo + 1)³ ≤ H`
           follows from `d_lo⁴ < H`). This does not prove that any three-prime products
           occur in the window.
      3. Section 3 (Beyond-BV Breakthrough Corridor, `[propext, Quot.sound]`):
         - `beyond_bv_corridor_nonempty`: for EVERY `d_lo ≥ 2`, there exist
           parameters beyond the assumed cap (`H < D²`) in the
           corridor `d_lo² < D < H ≤ d_lo³` (e.g., `D = d_lo² + 1, H = d_lo³`).
      4. Section 4 (`pure_semiprime_universe_demo`):
         - Certified witness of `d_lo = 5` quartic–cubic impossibility, the
           beyond-BV corridor `(D = 26, H = 125)`, and refutation of a
           pure-semiprime universe at `N = 1000, B_tiny = [7, 11, 13]` with
           `totalTinyFlux = 1 < 5`.
-/

namespace PureSemiprimeUniverseObstruction

/-! ## Section 0: Pure `Nat` Primality, Roughness & List Summation -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsRough (d_lo n : Nat) : Prop :=
  ∀ d : Nat, 2 ≤ d → d ∣ n → d_lo < d

def sumN (L : List Nat) (f : Nat → Nat) : Nat :=
  L.foldr (fun x acc => f x + acc) 0

theorem sumN_nil (f : Nat → Nat) : sumN [] f = 0 := rfl

theorem sumN_cons (x : Nat) (xs : List Nat) (f : Nat → Nat) :
    sumN (x :: xs) f = f x + sumN xs f := rfl

theorem sumN_add (L : List Nat) (f g : Nat → Nat) :
    sumN L (fun x => f x + g x) = sumN L f + sumN L g := by
  induction L with
  | nil => simp [sumN_nil]
  | cons x xs ih => simp only [sumN_cons, ih]; omega

theorem sumN_swap (A B : List Nat) (f : Nat → Nat → Nat) :
    sumN A (fun a => sumN B (fun b => f a b)) =
    sumN B (fun b => sumN A (fun a => f a b)) := by
  induction A with
  | nil =>
    induction B with
    | nil => simp [sumN_nil]
    | cons _ bs ihb => simp only [sumN_cons, sumN_nil, Nat.zero_add]; exact ihb
  | cons _ _ iha => simp only [sumN_cons, iha, sumN_add]

theorem sumN_le_sumN (L : List Nat) (f g : Nat → Nat) (h : ∀ x ∈ L, f x ≤ g x) :
    sumN L f ≤ sumN L g := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumN_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sumN_const (L : List Nat) (c : Nat) : sumN L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [sumN_nil]
  | cons _ xs ih =>
    simp only [sumN_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- Helper: every `n ≥ 2` has a prime divisor. -/
private theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    cases Classical.em (IsPrime n) with
    | inl hp => exact ⟨n, hp, Nat.dvd_refl n⟩
    | inr hnp =>
      have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction; intro hno
        apply hnp; refine ⟨hn, fun d hd => ?_⟩
        apply Classical.byContradiction; intro hne
        exact hno ⟨d, hd, fun h1 => hne (Or.inl h1), fun hn' => hne (Or.inr hn')⟩
      rcases hex with ⟨d, hdvd, hd1, hdn⟩
      have hd_pos : 0 < d := by
        cases d with
        | zero => rcases hdvd with ⟨k, hk⟩; simp at hk; omega
        | succ d' => exact Nat.succ_pos d'
      have hd_ge2 : 2 ≤ d := by omega
      have hd_lt : d < n := by
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      rcases ih d hd_lt hd_ge2 with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hdvd⟩

/-! ## Section 1: Pure-Semiprime Universe Structural Law & Flux Overflow -/

/-- Every `d_lo`-rough composite `n < (d_lo + 1)³` with `(d_lo + 1)³ ≤ (d_hi + 1)²`
    factors as a semiprime `p * q` and MUST have a prime divisor in `(d_lo, d_hi]`. -/
theorem pure_semiprime_has_tiny_band_prime_factor {d_lo d_hi n : Nat}
    (hn2 : 2 ≤ n) (hrough : IsRough d_lo n) (hcomp : ¬ IsPrime n)
    (hlt : n < (d_lo + 1) * ((d_lo + 1) * (d_lo + 1)))
    (hcap : (d_lo + 1) * ((d_lo + 1) * (d_lo + 1)) ≤ (d_hi + 1) * (d_hi + 1)) :
    ∃ q : Nat, IsPrime q ∧ d_lo < q ∧ q ≤ d_hi ∧ q ∣ n := by
  rcases exists_prime_dvd n hn2 with ⟨p, hp, hpn⟩
  rcases hpn with ⟨r, hnr⟩
  have hp_gt : d_lo < p := hrough p hp.1 ⟨r, hnr⟩
  have hr_ge2 : 2 ≤ r := by
    cases r with
    | zero => simp at hnr; omega
    | succ r' =>
      cases r' with
      | zero => simp at hnr; subst hnr; exact False.elim (hcomp hp)
      | succ _ => omega
  rcases exists_prime_dvd r hr_ge2 with ⟨q, hq, hqr⟩
  have hqn : q ∣ n := Nat.dvd_trans hqr ⟨p, by rw [Nat.mul_comm]; exact hnr⟩
  have hq_gt : d_lo < q := hrough q hq.1 hqn
  have hq_le_r : q ≤ r := Nat.le_of_dvd (by omega) hqr
  have hpq_le : p * q ≤ n := by
    rw [hnr]; exact Nat.mul_le_mul_left p hq_le_r
  cases Nat.lt_or_ge d_hi p with
  | inr hple => exact ⟨p, hp, hp_gt, hple, ⟨r, hnr⟩⟩
  | inl hpgt =>
    cases Nat.lt_or_ge d_hi q with
    | inr hqle => exact ⟨q, hq, hq_gt, hqle, hqn⟩
    | inl hqgt =>
      have hp1 : d_hi + 1 ≤ p := by omega
      have hq1 : d_hi + 1 ≤ q := by omega
      have hprod : (d_hi + 1) * (d_hi + 1) ≤ p * q := Nat.mul_le_mul hp1 hq1
      omega

/-- Total tiny-band divisor flux on window `W` for target `N`. -/
def totalTinyFlux (B_tiny W : List Nat) (N : Nat) : Nat :=
  sumN B_tiny (fun q => sumN W (fun p => if (N - p) % q == 0 then 1 else 0))

/-- Helper: if `q ∈ L` and `f q ≥ 1`, then `1 ≤ sumN L f`. -/
private theorem one_le_sumN_of_mem {L : List Nat} {f : Nat → Nat} {q : Nat}
    (hq : q ∈ L) (hf : 1 ≤ f q) : 1 ≤ sumN L f := by
  induction L with
  | nil => cases hq
  | cons x xs ih =>
    simp only [sumN_cons]
    cases hq with
    | head => omega
    | tail _ hmem => have := ih hmem; omega

/-- **PURE-SEMIPRIME UNIVERSE FLUX CONSERVATION (`pure_semiprime_universe_forces_flux_ge_window`)**:
    If Goldbach FAILS on the entire `d_lo`-rough cubic window `W` (forcing a
    100% Pure-Semiprime Universe), and `B_tiny` contains all primes in
    `(d_lo, d_hi]`, then necessarily `|W| ≤ totalTinyFlux B_tiny W N`. -/
theorem pure_semiprime_universe_forces_flux_ge_window
    (N d_lo d_hi : Nat) (B_tiny W : List Nat)
    (hcap : (d_lo + 1) * ((d_lo + 1) * (d_lo + 1)) ≤ (d_hi + 1) * (d_hi + 1))
    (hB_complete : ∀ q, IsPrime q → d_lo < q → q ≤ d_hi → q ∈ B_tiny)
    (hW_shell : ∀ p ∈ W,
      2 ≤ N - p ∧ IsRough d_lo (N - p) ∧
      N - p < (d_lo + 1) * ((d_lo + 1) * (d_lo + 1)))
    (hno_gb : ∀ p ∈ W, ¬ IsPrime (N - p)) :
    W.length ≤ totalTinyFlux B_tiny W N := by
  unfold totalTinyFlux
  rw [sumN_swap B_tiny W]
  have h1 : W.length = sumN W (fun _ => 1) := by
    rw [sumN_const, Nat.mul_one]
  rw [h1]
  apply sumN_le_sumN; intro p hp
  have hsh := hW_shell p hp
  rcases pure_semiprime_has_tiny_band_prime_factor hsh.1 hsh.2.1 (hno_gb p hp) hsh.2.2 hcap with
    ⟨q, hq_prime, hq_lo, hq_hi, hq_dvd⟩
  have hq_mem : q ∈ B_tiny := hB_complete q hq_prime hq_lo hq_hi
  have hmod0 : (N - p) % q = 0 := Nat.mod_eq_zero_of_dvd hq_dvd
  apply one_le_sumN_of_mem hq_mem
  simp [hmod0]

/-- Contrapositive: any tiny-band flux deficit `totalTinyFlux < |W|` REFUTES
    the pure-semiprime universe and forces a Goldbach prime `IsPrime (N - p)`! -/
theorem pure_semiprime_flux_deficit_forces_goldbach
    (N d_lo d_hi : Nat) (B_tiny W : List Nat)
    (hcap : (d_lo + 1) * ((d_lo + 1) * (d_lo + 1)) ≤ (d_hi + 1) * (d_hi + 1))
    (hB_complete : ∀ q, IsPrime q → d_lo < q → q ≤ d_hi → q ∈ B_tiny)
    (hW_shell : ∀ p ∈ W,
      2 ≤ N - p ∧ IsRough d_lo (N - p) ∧
      N - p < (d_lo + 1) * ((d_lo + 1) * (d_lo + 1)))
    (hdeficit : totalTinyFlux B_tiny W N < W.length) :
    ∃ p ∈ W, IsPrime (N - p) := by
  apply Classical.byContradiction; intro hno
  have hall : ∀ p ∈ W, ¬ IsPrime (N - p) := fun p hp hpr => hno ⟨p, hp, hpr⟩
  have hge := pure_semiprime_universe_forces_flux_ge_window N d_lo d_hi B_tiny W
    hcap hB_complete hW_shell hall
  omega

/-! ## Section 2: Exact Quartic–Cubic Sieve Conservation Law -/

/-- **QUARTIC–CUBIC SIEVE IMPOSSIBILITY (`quartic_cubic_sieve_impossibility`, `[propext, Quot.sound]`)**:
    For ANY `d_lo ≥ 1`, `D`, and `H`, it is IMPOSSIBLE to simultaneously have:
      (1) Pure-semiprime cubic shell: `H ≤ d_lo³`;
      (2) Linear-sieve non-emptiness (`s > 2`): `d_lo² < D`;
      (3) Short-interval Bombieri–Vinogradov cap: `D² ≤ H`.
    Proof: `d_lo² < D ⟹ d_lo⁴ < D² ≤ H ≤ d_lo³`, contradicting `d_lo³ ≤ d_lo⁴`! -/
theorem quartic_cubic_sieve_impossibility {d_lo D H : Nat}
    (hd : 1 ≤ d_lo)
    (hsieve : d_lo * d_lo < D)
    (hbv : D * D ≤ H)
    (hcubic : H ≤ d_lo * (d_lo * d_lo)) :
    False := by
  have hd2_lt : d_lo * d_lo + 1 ≤ D := hsieve
  have hpow4_lt : (d_lo * d_lo) * (d_lo * d_lo) < D * D := by
    have h1 : (d_lo * d_lo) * (d_lo * d_lo) < (d_lo * d_lo + 1) * (d_lo * d_lo + 1) := by
      have hsq : (d_lo * d_lo + 1) * (d_lo * d_lo + 1) =
          (d_lo * d_lo) * (d_lo * d_lo) + 2 * (d_lo * d_lo) + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega
    have h2 : (d_lo * d_lo + 1) * (d_lo * d_lo + 1) ≤ D * D :=
      Nat.mul_le_mul hd2_lt hd2_lt
    omega
  have hcubic_le_quartic : d_lo * (d_lo * d_lo) ≤ (d_lo * d_lo) * (d_lo * d_lo) := by
    have hmul : 1 * (d_lo * (d_lo * d_lo)) ≤ d_lo * (d_lo * (d_lo * d_lo)) :=
      Nat.mul_le_mul_right (d_lo * (d_lo * d_lo)) hd
    rw [Nat.one_mul] at hmul
    have hassoc : d_lo * (d_lo * (d_lo * d_lo)) = (d_lo * d_lo) * (d_lo * d_lo) := by
      rw [Nat.mul_assoc]
    rw [hassoc] at hmul
    exact hmul
  omega

/-- Immediate corollary: satisfying the linear-sieve + BV conditions (`d_lo² < D`
    and `D² ≤ H`) UNCONDITIONALLY forces `d_lo³ < H` (cubic overflow, without guaranteeing that
    3-prime products enter the window). -/
theorem linear_sieve_forces_cubic_overflow {d_lo D H : Nat}
    (hd : 1 ≤ d_lo) (hsieve : d_lo * d_lo < D) (hbv : D * D ≤ H) :
    d_lo * (d_lo * d_lo) < H := by
  cases Nat.lt_or_ge (d_lo * (d_lo * d_lo)) H with
  | inl hlt => exact hlt
  | inr hle => exact False.elim (quartic_cubic_sieve_impossibility hd hsieve hbv hle)

/-! ## Section 3: The Beyond-BV Breakthrough Corridor -/

/-- **BEYOND-BV CORRIDOR EXISTENCE (`beyond_bv_corridor_nonempty`, `[propext, Quot.sound]`)**:
    For EVERY `d_lo ≥ 2`, there is a pair of integer parameters beyond the
    assumed cap (`H < D²`) satisfying the other constraints. No distribution
    estimate is proved here. -/
theorem beyond_bv_corridor_nonempty {d_lo : Nat} (hd : 2 ≤ d_lo) :
    ∃ D H : Nat,
      d_lo * d_lo < D ∧
      D < H ∧
      H ≤ d_lo * (d_lo * d_lo) ∧
      H < D * D := by
  refine ⟨d_lo * d_lo + 1, d_lo * (d_lo * d_lo), by omega, ?_, Nat.le_refl _, ?_⟩
  · have h2 : 2 * (d_lo * d_lo) ≤ d_lo * (d_lo * d_lo) :=
      Nat.mul_le_mul_right (d_lo * d_lo) hd
    have hd2_ge4 : 4 ≤ d_lo * d_lo := Nat.mul_le_mul hd hd
    omega
  · have h1 : d_lo * (d_lo * d_lo) ≤ (d_lo * d_lo) * (d_lo * d_lo) := by
      have hm := Nat.mul_le_mul_right (d_lo * (d_lo * d_lo)) (by omega : 1 ≤ d_lo)
      have hassoc : d_lo * (d_lo * (d_lo * d_lo)) = (d_lo * d_lo) * (d_lo * d_lo) := by ac_rfl
      rw [Nat.one_mul, hassoc] at hm; exact hm
    have h2 : (d_lo * d_lo) * (d_lo * d_lo) < (d_lo * d_lo + 1) * (d_lo * d_lo + 1) := by
      have hsq : (d_lo * d_lo + 1) * (d_lo * d_lo + 1) =
          (d_lo * d_lo) * (d_lo * d_lo) + 2 * (d_lo * d_lo) + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega
    omega

/-! ## Section 4: Certified Concrete Witness (`pure_semiprime_universe_demo`) -/

theorem pure_semiprime_universe_demo :
    -- 1. At d_lo = 5, quartic–cubic impossibility blocks ANY (D, H) under BV
    (∀ D H : Nat, 5 * 5 < D → D * D ≤ H → H ≤ 5 * (5 * 5) → False) ∧
    -- 2. Beyond-BV corridor opens cleanly at d_lo = 5: D = 26, H = 125
    (5 * 5 < 26 ∧ 26 < 125 ∧ 125 ≤ 5 * (5 * 5) ∧ 125 < 26 * 26) ∧
    -- 3. At N = 1000, d_lo = 5, B_tiny = [7, 11, 13], W = [809, 827, 863, 881, 887]
    --    (all 5-rough complements: [191, 173, 137, 119=7*17, 113]):
    --    totalTinyFlux = 1 < 5 = |W|, refuting the pure-semiprime universe!
    (totalTinyFlux [7, 11, 13] [809, 827, 863, 881, 887] 1000 = 1 ∧
     totalTinyFlux [7, 11, 13] [809, 827, 863, 881, 887] 1000 <
       ([809, 827, 863, 881, 887] : List Nat).length) := by
  refine ⟨fun D H h1 h2 h3 => quartic_cubic_sieve_impossibility (by omega) h1 h2 h3,
          by decide, by decide, by decide⟩

#print axioms pure_semiprime_has_tiny_band_prime_factor
#print axioms pure_semiprime_universe_forces_flux_ge_window
#print axioms pure_semiprime_flux_deficit_forces_goldbach
#print axioms quartic_cubic_sieve_impossibility
#print axioms linear_sieve_forces_cubic_overflow
#print axioms beyond_bv_corridor_nonempty
#print axioms pure_semiprime_universe_demo

end PureSemiprimeUniverseObstruction
