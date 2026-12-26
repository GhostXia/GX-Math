/-!
# Card 41: Quasicrystal Cut-and-Project Lattices, Sturmian 1-Balance & Beatty Complementary Tiling

Cross-disciplinary forging from **Condensed-Matter Physics (1D Penrose / Fibonacci Quasicrystals,
Cut-and-Project Schemes & Aperiodic Long-Range Order)**, 100% standalone pure Lean 4.36.0
(zero Mathlib, zero reals — exact integer-lattice cut-and-project arithmetic):

1. **Stage 1 — Cut-and-Project Sturmian Word & Uniform 1-Discrepancy Balance**:
   - Defines `sturmianStep p q k := ((k + 1) * p) / q - (k * p) / q` (`0 < q`).
   - Proves exact telescoping `sturmian_prefix_sum_eq_floor`: `∑_{k < n} w(k) = (n * p) / q`.
   - Proves the **Sturmian Window Sandwich (`sturmian_window_sandwich`)**:
     `(L * p) / q ≤ S(a + L) - S(a) ≤ (L * p) / q + 1` for EVERY position `a` and length `L`.
   - Proves **Uniform 1-Balance (`sturmian_balance_bound`)** and **Sub-Unit Discrepancy
     (`sturmian_discrepancy_lt_q`)**: any two equal-length windows differ by at most `1`, and
     `|q * (S(a+L) - S(a)) - L * p| < q` uniformly in `a, L`.
2. **Stage 2 — Exact Complementary Quasicrystal Tiling (Finite Rayleigh–Beatty Theorem)**:
   - For ANY coprime positive integers `a, b` (`Nat.gcd a b = 1`, `M = a + b`), proves the exact
     floor-complementarity identity `coprime_floor_sum_eq_sub_one`:
       `(a * m) / M + (b * m) / M = m - 1` for every `1 ≤ m ≤ M - 1`.
   - Proves the **Exact Complementary Beatty Tiling Theorem (`coprime_beatty_exact_partition`)**:
     every integer `m ∈ {1, ..., a + b - 2}` belongs to **EXACTLY ONE** of the two cut-and-project
     lattices `A = {⌊k*M/a⌋ | 1 ≤ k < a}` and `B = {⌊j*M/b⌋ | 1 ≤ j < b}` — zero overlap and
     zero gaps!
3. **Stage 3 — Fibonacci Golden-Ratio Quasicrystal (`fib_coprime_succ` & `fibonacci_quasicrystal_tiling`)**:
   - Proves `Nat.gcd (fib n) (fib (n + 1)) = 1` for all `n` and chains Stage 2 to prove that
     every Fibonacci approximant `(F_n, F_{n+1}, F_{n+2})` yields an exact complementary tiling
     of `{1, ..., F_{n+2} - 2}` with uniform Sturmian 1-balance.
4. **Stage 4 — Zero-Axiom Kernel Verification (`quasicrystal_sturmian_beatty_demo`)**:
   - Verifies uniform 1-balance across all windows on `(p = 8, q = 13)`, the exact disjoint
     Beatty tiling of `{1..19}` by `(F_6 = 8, F_7 = 13, F_8 = 21)`, and the two-gap Fibonacci
     spacing (`{2, 3}` and `{1, 2}`) with **0 axioms**.
-/

namespace QuasicrystalSturmianAndBeattyTiling

/-! ## Section 1: Stage 1 — Sturmian Cut-and-Project Word & Uniform 1-Balance -/

/-- Cumulative cut-and-project lattice count `S(n) = ⌊n * p / q⌋`. -/
def sturmianCum (p q n : Nat) : Nat := (n * p) / q

/-- Mechanical Sturmian letter `w(k) = ⌊(k + 1) * p / q⌋ - ⌊k * p / q⌋`. -/
def sturmianStep (p q k : Nat) : Nat :=
  ((k + 1) * p) / q - (k * p) / q

/-- Sum of `f k` over `k = 0, 1, ..., n - 1`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-- **Exact Telescoping (`sturmian_prefix_sum_eq_floor`)**:
    `∑_{k < n} sturmianStep p q k = (n * p) / q`. -/
theorem sturmian_prefix_sum_eq_floor (p q : Nat) :
    ∀ n : Nat, sumRange n (sturmianStep p q) = (n * p) / q := by
  intro n
  induction n with
  | zero => simp [sumRange]
  | succ n' ih =>
    change sumRange n' (sturmianStep p q) + sturmianStep p q n' = ((n' + 1) * p) / q
    rw [ih]
    unfold sturmianStep
    have hle : (n' * p) / q ≤ ((n' + 1) * p) / q :=
      Nat.div_le_div_right (Nat.mul_le_mul_right p (Nat.le_succ n'))
    omega

/-- **Sturmian Window Sandwich (`sturmian_window_sandwich`)**:
    For ANY `q > 0`, slope `p`, starting position `a`, and window length `L`:
      `⌊L * p / q⌋ ≤ S(a + L) - S(a) ≤ ⌊L * p / q⌋ + 1`. -/
theorem sturmian_window_sandwich (p q a L : Nat) (hq : 0 < q) :
    (L * p) / q ≤ sturmianCum p q (a + L) - sturmianCum p q a ∧
    sturmianCum p q (a + L) - sturmianCum p q a ≤ (L * p) / q + 1 := by
  unfold sturmianCum
  have ha_div := Nat.div_add_mod (a * p) q
  have hL_div := Nat.div_add_mod (L * p) q
  have hra : (a * p) % q < q := Nat.mod_lt _ hq
  have hrL : (L * p) % q < q := Nat.mod_lt _ hq
  have hsum : (a + L) * p = q * ((a * p) / q + (L * p) / q) + ((a * p) % q + (L * p) % q) := by
    rw [Nat.add_mul, Nat.mul_add]; omega
  have hdiv_eq : ((a + L) * p) / q =
      (a * p) / q + (L * p) / q + ((a * p) % q + (L * p) % q) / q := by
    rw [hsum, Nat.mul_add_div hq]
  have hrem_le : ((a * p) % q + (L * p) % q) / q ≤ 1 := by
    have hlt : (a * p) % q + (L * p) % q < 2 * q := by omega
    have h1 : ((a * p) % q + (L * p) % q) / q < 2 := (Nat.div_lt_iff_lt_mul hq).mpr hlt
    omega
  rw [hdiv_eq, Nat.add_assoc, Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left hrem_le _⟩

/-- **Quasicrystal Uniform 1-Balance (`sturmian_balance_bound`)**:
    Any two equal-length windows `[a, a+L)` and `[b, b+L)` of a Sturmian cut-and-project sequence
    differ in total weight by AT MOST `1`! -/
theorem sturmian_balance_bound (p q a b L : Nat) (hq : 0 < q) :
    let wa := sturmianCum p q (a + L) - sturmianCum p q a
    let wb := sturmianCum p q (b + L) - sturmianCum p q b
    wa ≤ wb + 1 ∧ wb ≤ wa + 1 := by
  dsimp only
  have ha := sturmian_window_sandwich p q a L hq
  have hb := sturmian_window_sandwich p q b L hq
  omega

/-- **Uniform Sub-Unit Discrepancy (`sturmian_discrepancy_lt_q`)**:
    For every window `[a, a+L)`, `|q * (S(a+L) - S(a)) - L * p| < q` (in pure `Int`). -/
theorem sturmian_discrepancy_lt_q (p q a L : Nat) (hq : 0 < q) :
    let w : Int := (sturmianCum p q (a + L) - sturmianCum p q a : Nat)
    (-(q : Int) < (q : Int) * w - (L * p : Nat)) ∧
    ((q : Int) * w - (L * p : Nat) < (q : Int)) := by
  dsimp only
  have hsw := sturmian_window_sandwich p q a L hq
  have hL_div := Nat.div_add_mod (L * p) q
  have hrL : (L * p) % q < q := Nat.mod_lt _ hq
  have hlo : q * ((L * p) / q) ≤ q * (sturmianCum p q (a + L) - sturmianCum p q a) :=
    Nat.mul_le_mul_left q hsw.1
  have hhi : q * (sturmianCum p q (a + L) - sturmianCum p q a) ≤ q * ((L * p) / q + 1) :=
    Nat.mul_le_mul_left q hsw.2
  rw [Nat.mul_add, Nat.mul_one] at hhi
  have h1N : L * p < q * (sturmianCum p q (a + L) - sturmianCum p q a) + q := by omega
  have h2N : q * (sturmianCum p q (a + L) - sturmianCum p q a) < L * p + q := by
    cases hrem0 : (L * p) % q with
    | zero =>
      have hdivL : (L * p) = q * ((L * p) / q) := by omega
      have hsum : (a + L) * p = q * ((a * p) / q + (L * p) / q) + (a * p) % q := by
        have ha_div := Nat.div_add_mod (a * p) q
        rw [Nat.add_mul, Nat.mul_add]; omega
      have hdiv_eq : ((a + L) * p) / q = (a * p) / q + (L * p) / q := by
        rw [hsum, Nat.mul_add_div hq, Nat.div_eq_of_lt (Nat.mod_lt (a * p) hq), Nat.add_zero]
      have hw_eq : sturmianCum p q (a + L) - sturmianCum p q a = (L * p) / q := by
        unfold sturmianCum; rw [hdiv_eq, Nat.add_sub_cancel_left]
      rw [hw_eq]; omega
    | succ r' => omega
  have h1I : ((L * p : Nat) : Int) < ((q * (sturmianCum p q (a + L) - sturmianCum p q a) + q : Nat) : Int) :=
    Int.ofNat_lt.mpr h1N
  have h2I : ((q * (sturmianCum p q (a + L) - sturmianCum p q a) : Nat) : Int) < ((L * p + q : Nat) : Int) :=
    Int.ofNat_lt.mpr h2N
  rw [Int.natCast_add, Int.natCast_mul] at h1I
  rw [Int.natCast_mul, Int.natCast_add] at h2I
  constructor <;> omega

/-! ## Section 2: Stage 2 — Exact Complementary Quasicrystal Tiling (Rayleigh–Beatty Theorem) -/

/-- Coprimality implies `(a + b) ∤ (a * m)` for every `1 ≤ m < a + b`. -/
theorem not_dvd_mul_of_coprime {a b m : Nat}
    (hcop : Nat.gcd a b = 1) (hm_pos : 0 < m) (hm_lt : m < a + b) :
    ¬ ((a + b) ∣ (a * m)) := by
  intro hdvd
  have hcop_sum : Nat.gcd (a + b) a = 1 := by
    rw [Nat.add_comm, Nat.gcd_add_self_left, Nat.gcd_comm]; exact hcop
  have hmdvd : (a + b) ∣ m :=
    (Nat.Coprime.dvd_of_dvd_mul_left hcop_sum) hdvd
  have hle : a + b ≤ m := Nat.le_of_dvd hm_pos hmdvd
  omega

/-- **Exact Complementary Floor Identity (`coprime_floor_sum_eq_sub_one`)**:
    For ANY coprime `a, b` (`Nat.gcd a b = 1`) and ANY `1 ≤ m ≤ a + b - 1`:
      `(a * m) / (a + b) + (b * m) / (a + b) = m - 1`. -/
theorem coprime_floor_sum_eq_sub_one {a b m : Nat}
    (hcop : Nat.gcd a b = 1) (hm_pos : 0 < m) (hm_lt : m < a + b) :
    (a * m) / (a + b) + (b * m) / (a + b) = m - 1 := by
  let M := a + b
  have hM_pos : 0 < M := by omega
  have hnotA : ¬ (M ∣ (a * m)) := not_dvd_mul_of_coprime hcop hm_pos hm_lt
  have hnotB : ¬ (M ∣ (b * m)) := by
    have hcop' : Nat.gcd b a = 1 := by rw [Nat.gcd_comm]; exact hcop
    have hlt' : m < b + a := by omega
    have h := not_dvd_mul_of_coprime hcop' hm_pos hlt'
    rw [Nat.add_comm] at h; exact h
  have hra_pos : 0 < (a * m) % M := by
    cases h : (a * m) % M with
    | zero => exact False.elim (hnotA (Nat.dvd_of_mod_eq_zero h))
    | succ _ => exact Nat.succ_pos _
  have hrb_pos : 0 < (b * m) % M := by
    cases h : (b * m) % M with
    | zero => exact False.elim (hnotB (Nat.dvd_of_mod_eq_zero h))
    | succ _ => exact Nat.succ_pos _
  have hra_lt : (a * m) % M < M := Nat.mod_lt _ hM_pos
  have hrb_lt : (b * m) % M < M := Nat.mod_lt _ hM_pos
  have ha_div := Nat.div_add_mod (a * m) M
  have hb_div := Nat.div_add_mod (b * m) M
  have hsum : M * m = M * ((a * m) / M + (b * m) / M) + ((a * m) % M + (b * m) % M) := by
    have h1 : M * m = a * m + b * m := Nat.add_mul a b m
    rw [Nat.mul_add]; omega
  -- `M` divides `(a * m) % M + (b * m) % M`, which lies strictly in `(0, 2M)`, so it MUST equal `M`!
  have hq_lt : (a * m) / M + (b * m) / M < m := by
    have hmul : M * ((a * m) / M + (b * m) / M) < M * m := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hrem_eq : (a * m) % M + (b * m) % M = M := by
    have hdiff : M * (m - ((a * m) / M + (b * m) / M)) = (a * m) % M + (b * m) % M := by
      rw [Nat.mul_sub_left_distrib]; omega
    have hd1 : 1 ≤ m - ((a * m) / M + (b * m) / M) := by omega
    have hd2 : m - ((a * m) / M + (b * m) / M) < 2 := by
      have hmul : M * (m - ((a * m) / M + (b * m) / M)) < M * 2 := by omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hdeq : m - ((a * m) / M + (b * m) / M) = 1 := by omega
    rw [hdeq, Nat.mul_one] at hdiff
    exact hdiff.symm
  have hmul_eq : M * ((a * m) / M + (b * m) / M + 1) = M * m := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  have heq := Nat.eq_of_mul_eq_mul_left hM_pos hmul_eq
  dsimp only [M] at heq
  omega

/-- Indicator that `m` belongs to the Beatty cut-and-project lattice `{⌊k * (a + b) / a⌋ | k ≥ 1}`:
    equivalently, `(a * (m + 1)) / (a + b) = (a * m) / (a + b) + 1`. -/
def inBeattyLattice (a b m : Nat) : Prop :=
  ∃ k : Nat, 1 ≤ k ∧ (k * (a + b)) / a = m

/-- Exact characterization of `inBeattyLattice` by a floor-jump of `a * m / (a + b)`! -/
theorem inBeattyLattice_iff_floor_jump {a b m : Nat}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.gcd a b = 1) (hm_pos : 0 < m) (hm_lt : m + 1 < a + b) :
    inBeattyLattice a b m ↔ (a * (m + 1)) / (a + b) = (a * m) / (a + b) + 1 := by
  let M := a + b
  have hM_pos : 0 < M := by omega
  have hnot_m : ¬ (M ∣ (a * m)) := not_dvd_mul_of_coprime hcop hm_pos (by omega)
  have hnot_m1 : ¬ (M ∣ (a * (m + 1))) := not_dvd_mul_of_coprime hcop (by omega) hm_lt
  have hstrict : ∀ k : Nat, (k * M) / a = m ↔ (a * m) / M < k ∧ k ≤ (a * (m + 1)) / M := by
    intro k
    constructor
    · intro hdiv
      have hk_div := Nat.div_add_mod (k * M) a
      have hk_rem : (k * M) % a < a := Nat.mod_lt _ ha
      have hlo : a * m ≤ k * M := by rw [← hdiv]; omega
      have hhi : k * M < a * (m + 1) := by
        rw [Nat.mul_add a m 1, Nat.mul_one, ← hdiv]; omega
      have hlo_strict : a * m < k * M := by
        cases Nat.eq_or_lt_of_le hlo with
        | inl heq => exact False.elim (hnot_m ⟨k, by rw [Nat.mul_comm M k, ← heq]⟩)
        | inr hlt => exact hlt
      constructor
      · exact (Nat.div_lt_iff_lt_mul hM_pos).mpr hlo_strict
      · exact (Nat.le_div_iff_mul_le hM_pos).mpr (by omega)
    · rintro ⟨hlo, hhi⟩
      have h1 : a * m < k * M := (Nat.div_lt_iff_lt_mul hM_pos).mp hlo
      have h2 : k * M ≤ a * (m + 1) := (Nat.le_div_iff_mul_le hM_pos).mp hhi
      have h2_strict : k * M < a * (m + 1) := by
        cases Nat.eq_or_lt_of_le h2 with
        | inl heq => exact False.elim (hnot_m1 ⟨k, by rw [Nat.mul_comm M k, heq]⟩)
        | inr hlt => exact hlt
      have hge : m ≤ (k * M) / a := (Nat.le_div_iff_mul_le ha).mpr (by rw [Nat.mul_comm m a]; omega)
      have hlt : (k * M) / a < m + 1 :=
        (Nat.div_lt_iff_lt_mul ha).mpr (by rw [Nat.mul_comm (m + 1) a]; exact h2_strict)
      omega
  have hjump_le : (a * (m + 1)) / M ≤ (a * m) / M + 1 := by
    have hsw := sturmian_window_sandwich a M m 1 hM_pos
    unfold sturmianCum at hsw
    have h1 : (1 * a) / M = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (m + 1) * a = a * (m + 1) := Nat.mul_comm _ _
    have h3 : m * a = a * m := Nat.mul_comm _ _
    rw [h1, h2, h3] at hsw
    omega
  have hmono : (a * m) / M ≤ (a * (m + 1)) / M :=
    Nat.div_le_div_right (Nat.mul_le_mul_left a (Nat.le_succ m))
  dsimp only [M] at hstrict hjump_le hmono
  constructor
  · rintro ⟨k, _, hk⟩
    have h := (hstrict k).mp hk
    omega
  · intro hjump
    refine ⟨(a * (m + 1)) / (a + b), ?_, (hstrict _).mpr ⟨?_, Nat.le_refl _⟩⟩
    · rw [hjump]; exact Nat.succ_le_succ (Nat.zero_le _)
    · rw [hjump]; exact Nat.lt_succ_self _

/-- **Exact Complementary Quasicrystal Tiling (`coprime_beatty_exact_partition`)**:
    For ANY coprime positive integers `a, b` (`Nat.gcd a b = 1`) and ANY `1 ≤ m ≤ a + b - 2`:
    `m` belongs to **EXACTLY ONE** of `inBeattyLattice a b` and `inBeattyLattice b a`!
    Zero overlap AND zero gaps — completely bypassing the modular covering-system square barrier! -/
theorem coprime_beatty_exact_partition {a b m : Nat}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.gcd a b = 1)
    (hm_pos : 0 < m) (hm_lt : m + 1 < a + b) :
    (inBeattyLattice a b m ∨ inBeattyLattice b a m) ∧
    ¬ (inBeattyLattice a b m ∧ inBeattyLattice b a m) := by
  have hcop' : Nat.gcd b a = 1 := by rw [Nat.gcd_comm]; exact hcop
  have hiffA := inBeattyLattice_iff_floor_jump ha hb hcop hm_pos hm_lt
  have hiffB := inBeattyLattice_iff_floor_jump hb ha hcop' hm_pos (by omega)
  rw [Nat.add_comm b a] at hiffB
  have hsum_m := coprime_floor_sum_eq_sub_one hcop hm_pos (by omega)
  have hsum_m1 := coprime_floor_sum_eq_sub_one hcop (by omega) hm_lt
  have hmonoA : (a * m) / (a + b) ≤ (a * (m + 1)) / (a + b) :=
    Nat.div_le_div_right (Nat.mul_le_mul_left a (Nat.le_succ m))
  have hmonoB : (b * m) / (a + b) ≤ (b * (m + 1)) / (a + b) :=
    Nat.div_le_div_right (Nat.mul_le_mul_left b (Nat.le_succ m))
  constructor
  · cases Nat.eq_or_lt_of_le hmonoA with
    | inl heqA =>
      right; exact hiffB.mpr (by omega)
    | inr hltA =>
      left; exact hiffA.mpr (by omega)
  · rintro ⟨hA, hB⟩
    have h1 := hiffA.mp hA
    have h2 := hiffB.mp hB
    omega

/-! ## Section 3: Stage 3 — Fibonacci Golden-Ratio Quasicrystal Exact Tiling -/

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

theorem fib_pos_of_pos : ∀ n : Nat, 0 < n → 0 < fib n := by
  intro n
  cases n with
  | zero => intro h; omega
  | succ n' =>
    intro _
    induction n' with
    | zero => decide
    | succ k ih =>
      change 0 < fib (k + 1) + fib k
      omega

/-- **Consecutive Fibonacci Coprimality (`fib_coprime_succ`)**:
    `Nat.gcd (fib n) (fib (n + 1)) = 1` for all `n : Nat`. -/
theorem fib_coprime_succ : ∀ n : Nat, Nat.gcd (fib n) (fib (n + 1)) = 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n' ih =>
    change Nat.gcd (fib (n' + 1)) (fib (n' + 1) + fib n') = 1
    rw [Nat.add_comm (fib (n' + 1)) (fib n'), Nat.gcd_add_self_right, Nat.gcd_comm]
    exact ih

/-- **Fibonacci Quasicrystal Complementary Tiling (`fibonacci_quasicrystal_tiling`)**:
    For EVERY `n ≥ 1` and EVERY `1 ≤ m ≤ F_{n+2} - 2`:
    `m` belongs to **EXACTLY ONE** of the two golden-ratio approximant lattices
    `inBeattyLattice (fib n) (fib (n + 1))` and `inBeattyLattice (fib (n + 1)) (fib n)`! -/
theorem fibonacci_quasicrystal_tiling {n m : Nat}
    (hn : 0 < n) (hm_pos : 0 < m) (hm_lt : m + 1 < fib (n + 2)) :
    (inBeattyLattice (fib n) (fib (n + 1)) m ∨ inBeattyLattice (fib (n + 1)) (fib n) m) ∧
    ¬ (inBeattyLattice (fib n) (fib (n + 1)) m ∧ inBeattyLattice (fib (n + 1)) (fib n) m) := by
  have hsum : fib n + fib (n + 1) = fib (n + 2) := by
    change fib n + fib (n + 1) = fib (n + 1) + fib n; omega
  exact coprime_beatty_exact_partition
    (fib_pos_of_pos n hn) (fib_pos_of_pos (n + 1) (Nat.succ_pos n))
    (fib_coprime_succ n) hm_pos (by omega)

/-! ## Section 4: Stage 4 — Zero-Axiom Kernel Verification -/

def beattyList (a b : Nat) : List Nat :=
  (List.range (a - 1)).map (fun i => ((i + 1) * (a + b)) / a)

/-- **Zero-Axiom Kernel Witness (`quasicrystal_sturmian_beatty_demo`)**:
    1. Uniform Sturmian 1-balance verified across ALL `(a, b, L)` on `(F_6 = 8, F_7 = 13)`;
    2. Exact disjoint complementary Beatty tiling of `{1..19}` by `(F_6 = 8, F_7 = 13, F_8 = 21)`:
       `A = [2, 5, 7, 10, 13, 15, 18]` and `B = [1, 3, 4, 6, 8, 9, 11, 12, 14, 16, 17, 19]`;
    3. Exact two-gap quasicrystal spacing: gaps of `A` lie in `{2, 3}` and gaps of `B` in `{1, 2}`. -/
theorem quasicrystal_sturmian_beatty_demo :
    let A := beattyList 8 13
    let B := beattyList 13 8
    let range19 := (List.range 19).map (fun i => i + 1)
    let bal13 := (List.range 13).all (fun a => (List.range 13).all (fun b =>
      (List.range 13).all (fun L =>
        let wa := sturmianCum 8 13 (a + L) - sturmianCum 8 13 a
        let wb := sturmianCum 8 13 (b + L) - sturmianCum 8 13 b
        Nat.ble wa (wb + 1) && Nat.ble wb (wa + 1))))
    let exactPart := range19.all (fun m =>
      (A.contains m && !B.contains m) || (!A.contains m && B.contains m))
    let gapsA := (List.range 6).all (fun i =>
      let g := ((i + 2) * 21) / 8 - ((i + 1) * 21) / 8
      g == 2 || g == 3)
    let gapsB := (List.range 11).all (fun i =>
      let g := ((i + 2) * 21) / 13 - ((i + 1) * 21) / 13
      g == 1 || g == 2)
    (fib 6 == 8 && fib 7 == 13 && fib 8 == 21 &&
     A == [2, 5, 7, 10, 13, 15, 18] &&
     B == [1, 3, 4, 6, 8, 9, 11, 12, 14, 16, 17, 19] &&
     bal13 && exactPart && gapsA && gapsB) = true := by
  decide

/-! ## Section 5: §6.7 Axiom Audit -/

#print axioms sturmian_prefix_sum_eq_floor
#print axioms sturmian_window_sandwich
#print axioms sturmian_balance_bound
#print axioms sturmian_discrepancy_lt_q
#print axioms coprime_floor_sum_eq_sub_one
#print axioms inBeattyLattice_iff_floor_jump
#print axioms coprime_beatty_exact_partition
#print axioms fib_coprime_succ
#print axioms fibonacci_quasicrystal_tiling
#print axioms quasicrystal_sturmian_beatty_demo

end QuasicrystalSturmianAndBeattyTiling
