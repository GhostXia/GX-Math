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

#print axioms ZPhi.zphi_euclid_div
#print axioms ZPhi.zphi_coprime_mul_eq_cube
#print axioms ZPhi.zphi_unit_mod_cubes
#print axioms ZPhi.W5_cube_implies_thue

end ZPhiW5CubicReduction
