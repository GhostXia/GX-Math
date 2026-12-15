/-
  TwoLatticeIdealDescent.lean — Entry 070: Unconditional Class-Number-Independent
  Two-Lattice Ideal Descent Engine for Powerful Pairs (n, n + d), d ∈ {1, 2}.

  Mathematical content (100% unconditional, classical algebraic number theory):
    Formalizes the two-lattice ideal factorization of (n, n + d) in Z[√(-db)]
    (corresponding to Lemmas 16.2 and 16.3 of the December 2026 EMW preprint,
    independent of any unreviewed analytic bounds):
      - Works for ARBITRARY class number h(Q(√(-db))) without assuming h ∈ {1, 2, 4}.
      - Reduces any powerful pair (n, n + d) with d ∈ {1, 2}, n = b h^2 (b > 0 squarefree,
        4 ∣ n if d = 1, n odd if d = 2), n + d = D^2 E^3 to a reduced binary quadratic
        form parameter (a, x, c) with:
            1 ≤ a ≤ c,   0 ≤ 2 x ≤ a,   a c - x^2 = d b,   gcd(a, 2x, c) = 1,
        an ideal lattice J = Z a + Z (x + ω) (ω = √(-db)) satisfying J * J̄ = a O,
        and elements t ∈ J^3, s ∈ I * J̄^2 such that
            t^2 * s^3 = a^6 * d * (d + σ h ω)   (σ ∈ {1, -1}),
            N(t) = a^3 * D,   N(s) = d * a^2 * E.
        (The source preprint writes α = d + h ω; the handoff shorthand
        `d + σ b h ω` is a typo for `d + σ h ω`; see notes/070.md.  The cube-normal-form
        corollary below rewrites it as `d + σ b r ω` when n = b^3 r^2.)
      - Proves the Minkowski bound 3 a^2 ≤ 4 d b (finiteness of reduced parameters).
      - Proves the step-2 even-norm characterization: for d = 2 and odd b,
            u ∈ I * J̄^2  ↔  u ∈ J̄^2 ∧ 2 ∣ (N(u) / a^2).
      - Proves the fifth-root descent threshold min(D, E)^5 ≤ n + d.

  Honest boundary:
    This module is a 100% unconditional algebraic-number-theory descent engine.
    It does NOT claim any height cutoff on n, does NOT perform a finite search,
    and does NOT solve Erdős Problem #364.

  Zero dependencies: pure Lean 4.36.0, no `import`, no Mathlib, no `Real`,
  no `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace TwoLatticeIdealDescent

/-! ## Section 1: Quadratic Integers Z[√(-B)] (B > 0) -/

structure QElem (B : Int) where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace QElem

variable {B : Int}

def zero : QElem B := ⟨0, 0⟩
def one : QElem B := ⟨1, 0⟩
def omega : QElem B := ⟨0, 1⟩
def ofInt (k : Int) : QElem B := ⟨k, 0⟩

def add (z w : QElem B) : QElem B := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : QElem B) : QElem B := ⟨-z.re, -z.im⟩
def sub (z w : QElem B) : QElem B := ⟨z.re - w.re, z.im - w.im⟩
def smul (k : Int) (z : QElem B) : QElem B := ⟨k * z.re, k * z.im⟩
def mul (z w : QElem B) : QElem B :=
  ⟨z.re * w.re - B * z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : QElem B) : QElem B := ⟨z.re, -z.im⟩
def norm (z : QElem B) : Int := z.re * z.re + B * z.im * z.im

instance : Zero (QElem B) := ⟨zero⟩
instance : One (QElem B) := ⟨one⟩
instance : Add (QElem B) := ⟨add⟩
instance : Neg (QElem B) := ⟨neg⟩
instance : Sub (QElem B) := ⟨sub⟩
instance : Mul (QElem B) := ⟨mul⟩

@[ext] theorem ext {z w : QElem B} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; simp only at h1 h2; subst h1; subst h2; rfl


local macro "z_ring" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, add, sub, neg, mul, conj, smul,
    ofInt, zero, one, omega, norm] <;> grind))

local macro "z_simp" : tactic =>
  `(tactic| (simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, add, sub, neg, mul, conj, smul,
    ofInt, zero, one, omega, norm] <;> grind))

theorem mul_comm (z w : QElem B) : z * w = w * z := by z_ring

theorem mul_assoc (a b c : QElem B) : (a * b) * c = a * (b * c) := by z_ring

theorem add_comm (a b : QElem B) : a + b = b + a := by z_ring

theorem add_assoc (a b c : QElem B) : a + b + c = a + (b + c) := by z_ring

theorem mul_add (a b c : QElem B) : a * (b + c) = a * b + a * c := by z_ring

theorem add_mul (a b c : QElem B) : (a + b) * c = a * c + b * c := by z_ring

theorem mul_one (z : QElem B) : z * 1 = z := by z_ring

theorem one_mul (z : QElem B) : 1 * z = z := by z_ring

theorem mul_zero (z : QElem B) : z * 0 = 0 := by z_ring

theorem zero_mul (z : QElem B) : 0 * z = 0 := by z_ring

theorem add_zero (z : QElem B) : z + 0 = z := by z_ring

theorem zero_add (z : QElem B) : 0 + z = z := by z_ring

theorem add_neg (z : QElem B) : z + -z = 0 := by z_ring

theorem neg_neg (z : QElem B) : - -z = z := by z_ring

theorem neg_add (a b : QElem B) : -(a + b) = -a + -b := by z_ring

theorem sub_eq_add_neg (a b : QElem B) : a - b = a + -b := by z_ring

theorem neg_mul (a b : QElem B) : -a * b = -(a * b) := by z_ring

theorem mul_neg (a b : QElem B) : a * -b = -(a * b) := by z_ring

theorem smul_add (k : Int) (z w : QElem B) : smul k (z + w) = smul k z + smul k w := by z_ring

theorem smul_sub (k : Int) (z w : QElem B) : smul k (z - w) = smul k z - smul k w := by z_ring

theorem smul_smul (j k : Int) (z : QElem B) : smul j (smul k z) = smul (j * k) z := by z_ring

theorem smul_neg (k : Int) (z : QElem B) : smul k (-z) = - smul k z := by z_ring

theorem smul_ofInt (k m : Int) : smul k (ofInt (B := B) m) = ofInt (k * m) := by z_ring

theorem ofInt_add (p q : Int) : ofInt (B := B) (p + q) = ofInt p + ofInt q := by z_ring

theorem ofInt_mul (k : Int) (z : QElem B) : ofInt k * z = smul k z := by z_ring

theorem smul_mul (k : Int) (z w : QElem B) : smul k z * w = smul k (z * w) := by z_ring

theorem mul_smul (k : Int) (z w : QElem B) : z * smul k w = smul k (z * w) := by z_ring

theorem ofInt_mul_ofInt (a b : Int) :
    (ofInt (B := B) a) * (ofInt b) = ofInt (a * b) := by z_ring

theorem mul_omega (z : QElem B) : omega * z = ⟨-B * z.im, z.re⟩ := by z_ring

theorem omega_mul_omega : (omega : QElem B) * omega = ofInt (-B) := by z_ring

theorem conj_conj (z : QElem B) : conj (conj z) = z := by z_ring

theorem conj_add (z w : QElem B) : conj (z + w) = conj z + conj w := by z_ring

theorem conj_mul (z w : QElem B) : conj (z * w) = conj z * conj w := by z_ring

theorem mul_conj (z : QElem B) : z * conj z = ofInt (norm z) := by z_ring

theorem norm_conj (z : QElem B) : norm (conj z) = norm z := by z_simp

theorem norm_mul (z w : QElem B) : norm (z * w) = norm z * norm w := by z_simp

theorem norm_smul (k : Int) (z : QElem B) : norm (smul k z) = k * k * norm z := by z_simp

theorem norm_ofInt (k : Int) : norm (ofInt (B := B) k) = k * k := by z_simp

/-- Nonnegativity of a square in `Int` (core `Int.mul_self_nonneg` is unavailable here). -/
theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have he : (-a) * (-a) = a * a := by grind
    rw [← he]
    exact Int.mul_nonneg h' h'

theorem norm_nonneg {B : Int} (hB : 0 < B) (z : QElem B) : 0 ≤ norm z := by
  unfold norm
  have h1 : 0 ≤ z.re * z.re := int_mul_self_nonneg z.re
  have h2 : 0 ≤ z.im * z.im := int_mul_self_nonneg z.im
  have h3 : 0 ≤ B * (z.im * z.im) := Int.mul_nonneg (by omega) h2
  rw [Int.mul_assoc]
  omega

theorem norm_eq_zero_iff {B : Int} (hB : 0 < B) (z : QElem B) :
    norm z = 0 ↔ z = 0 := by
  constructor
  · intro h0
    unfold norm at h0
    have h1 : 0 ≤ z.re * z.re := int_mul_self_nonneg z.re
    have h2 : 0 ≤ z.im * z.im := int_mul_self_nonneg z.im
    have h3 : 0 ≤ B * (z.im * z.im) := Int.mul_nonneg (by omega) h2
    have h4 : B * z.im * z.im = B * (z.im * z.im) := Int.mul_assoc B z.im z.im
    rw [h4] at h0
    have hre2 : z.re * z.re = 0 := by omega
    have hBim2 : B * (z.im * z.im) = 0 := by omega
    have hre : z.re = 0 := by
      rcases Int.mul_eq_zero.mp hre2 with h | h <;> exact h
    have him2 : z.im * z.im = 0 := by
      rcases Int.mul_eq_zero.mp hBim2 with h | h
      · omega
      · exact h
    have him : z.im = 0 := by
      rcases Int.mul_eq_zero.mp him2 with h | h <;> exact h
    exact ext hre him
  · intro hz
    subst hz
    z_simp

theorem norm_pos_of_ne_zero {B : Int} (hB : 0 < B) {z : QElem B} (hz : z ≠ 0) :
    0 < norm z := by
  have hnn := norm_nonneg hB z
  have hne : norm z ≠ 0 := fun h => hz ((norm_eq_zero_iff hB z).mp h)
  omega

/-- Scalar divisibility of a quadratic integer by an integer k. -/
def IntDvd (k : Int) (z : QElem B) : Prop :=
  k ∣ z.re ∧ k ∣ z.im

theorem intDvd_iff_exists_smul {k : Int} {z : QElem B} :
    IntDvd k z ↔ ∃ w : QElem B, z = smul k w := by
  constructor
  · intro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact ⟨⟨u, v⟩, ext hu hv⟩
  · intro ⟨w, hw⟩
    rw [hw]
    exact ⟨⟨w.re, rfl⟩, ⟨w.im, rfl⟩⟩

theorem smul_cancel {k : Int} (hk : k ≠ 0) {z w : QElem B}
    (h : smul k z = smul k w) : z = w := by
  have h1 : k * z.re = k * w.re := congrArg QElem.re h
  have h2 : k * z.im = k * w.im := congrArg QElem.im h
  exact ext (Int.eq_of_mul_eq_mul_left hk h1) (Int.eq_of_mul_eq_mul_left hk h2)

end QElem

open QElem

local macro "z_ring" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, add, sub, neg, mul, conj, smul,
    ofInt, zero, one, omega, norm] <;> grind))

local macro "z_simp" : tactic =>
  `(tactic| (simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, add, sub, neg, mul, conj, smul,
    ofInt, zero, one, omega, norm] <;> grind))



/-! ## Section 1b: Integer divisibility, coprimality and Bezout (core-only) -/

/-- If `g ∣ 1` in `Int` then `g = ±1`. -/
theorem int_dvd_one {g : Int} (h : g ∣ 1) : g = 1 ∨ g = -1 := by
  rcases h with ⟨k, hk⟩
  have hkg : k * g = 1 := by rw [Int.mul_comm]; exact hk.symm
  have hnat : k.natAbs * g.natAbs = 1 := by
    rw [← Int.natAbs_mul, hkg]; rfl
  have hgpos : 0 < g.natAbs := by
    rw [Int.natAbs_pos]
    intro hg
    rw [hg] at hkg
    simp at hkg
  have hkpos : 0 < k.natAbs := by
    rw [Int.natAbs_pos]
    intro hk0
    rw [hk0] at hkg
    simp at hkg
  have hg1 : g.natAbs = 1 := by
    rcases Nat.lt_or_ge g.natAbs 2 with hlt | hge
    · omega
    · exfalso
      have hk1 : 1 ≤ k.natAbs := hkpos
      have h2 := Nat.mul_le_mul hge hk1
      have hnat' : g.natAbs * k.natAbs = 1 := by rw [Nat.mul_comm]; exact hnat
      omega
  rcases Int.natAbs_eq_iff.mp hg1 with h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1

/-- `a` and `b` are coprime in the elementary sense: every common divisor is `±1`. -/
def Coprime (a b : Int) : Prop := ∀ g : Int, g ∣ a → g ∣ b → g = 1 ∨ g = -1

theorem coprime_symm {a b : Int} (h : Coprime a b) : Coprime b a :=
  fun g h1 h2 => h g h2 h1

theorem coprime_of_dvd_right {a b c : Int} (h : Coprime a c) (hbc : b ∣ c) : Coprime a b :=
  fun g hga hgb => h g hga (Int.dvd_trans hgb hbc)

theorem coprime_of_dvd_left {a b c : Int} (h : Coprime c b) (hac : a ∣ c) : Coprime a b :=
  fun g hga hgb => h g (Int.dvd_trans hga hac) hgb

/-- The divisors of `2` in `Int` are `±1, ±2`. -/
theorem int_dvd_two {g : Int} (h : g ∣ 2) : g = 1 ∨ g = -1 ∨ g = 2 ∨ g = -2 := by
  rcases h with ⟨k, hk⟩
  have hkg : g * k = 2 := hk.symm
  have hnat : g.natAbs * k.natAbs = 2 := by
    rw [← Int.natAbs_mul, hkg]; rfl
  have hkpos : 0 < k.natAbs := by
    rw [Int.natAbs_pos]
    intro hk0
    rw [hk0] at hkg
    simp at hkg
  have hgpos : 0 < g.natAbs := by
    rw [Int.natAbs_pos]
    intro hg0
    rw [hg0] at hkg
    simp at hkg
  have hg1 : g.natAbs = 1 ∨ g.natAbs = 2 := by
    rcases Nat.lt_or_ge g.natAbs 3 with hlt | hge
    · rcases Nat.lt_or_ge g.natAbs 2 with h2 | h2
      · left; omega
      · right; omega
    · exfalso
      have hk1 : 1 ≤ k.natAbs := hkpos
      have h3 := Nat.mul_le_mul hge hk1
      omega
  rcases hg1 with h1 | h1
  · rcases Int.natAbs_eq_iff.mp h1 with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · rcases Int.natAbs_eq_iff.mp h1 with h' | h'
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr h'))

theorem coprime_two_of_not_dvd_two {a : Int} (h : ¬ (2 : Int) ∣ a) : Coprime a 2 := by
  intro g hga hg2
  rcases int_dvd_two hg2 with h1 | h1 | h2 | h2
  · exact Or.inl h1
  · exact Or.inr h1
  · exfalso
    apply h
    rw [h2] at hga
    rcases hga with ⟨m, hm⟩
    exact ⟨-m, by grind⟩
  · exfalso
    apply h
    rw [h2] at hga
    rcases hga with ⟨m, hm⟩
    exact ⟨-m, by grind⟩

/-- Coprime Bezout in two variables, proved by strong induction on the Euclidean
    remainder (no `Int.gcdA`/`Int.gcdB` in this core). -/
theorem coprime_bezout_aux : ∀ N : Nat, ∀ a b : Int,
    a.natAbs + b.natAbs = N → Coprime a b →
    ∃ u v : Int, u * a + v * b = 1 := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro a b hsum hcop
    by_cases ha : a = 0
    · subst ha
      have hb : b = 1 ∨ b = -1 := hcop b (Int.dvd_zero b) (Int.dvd_refl b)
      rcases hb with rfl | rfl
      · exact ⟨0, 1, by grind⟩
      · exact ⟨0, -1, by grind⟩
    · by_cases hb : b = 0
      · subst hb
        have ha' : a = 1 ∨ a = -1 := hcop a (Int.dvd_refl a) (Int.dvd_zero a)
        rcases ha' with rfl | rfl
        · exact ⟨1, 0, by grind⟩
        · exact ⟨-1, 0, by grind⟩
      · have hapos : 0 < a.natAbs := by rw [Int.natAbs_pos]; exact ha
        have hbpos : 0 < b.natAbs := by rw [Int.natAbs_pos]; exact hb
        by_cases hle : a.natAbs ≤ b.natAbs
        · let r := b % a
          have hdecomp : a * (b / a) + r = b := by
            dsimp [r]
            rw [Int.add_comm]
            exact Int.emod_add_mul_ediv b a
          have hr0 : 0 ≤ r := Int.emod_nonneg b ha
          have hrlt : r.natAbs < a.natAbs := by
            by_cases ha0 : 0 < a
            · have hlt : r < a := Int.emod_lt_of_pos b ha0
              exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hr0 hlt
            · have hlt : r < -a := Int.emod_lt_of_neg b (by omega)
              have h2 := Int.natAbs_lt_natAbs_of_nonneg_of_lt hr0 hlt
              rw [Int.natAbs_neg] at h2
              exact h2
          have hcop' : Coprime a r := by
            intro g hga hgr
            apply hcop g hga
            rw [hdecomp.symm]
            exact Int.dvd_add (Int.dvd_mul_of_dvd_left (c := b / a) hga) hgr
          have hsum' : a.natAbs + r.natAbs < N := by
            rw [← hsum]; omega
          obtain ⟨u, v, huv⟩ := ih (a.natAbs + r.natAbs) hsum' a r rfl hcop'
          refine ⟨u - v * (b / a), v, ?_⟩
          grind
        · have hlt_ab : b.natAbs < a.natAbs := by omega
          let r := a % b
          have hdecomp : b * (a / b) + r = a := by
            dsimp [r]
            rw [Int.add_comm]
            exact Int.emod_add_mul_ediv a b
          have hr0 : 0 ≤ r := Int.emod_nonneg a hb
          have hrlt : r.natAbs < b.natAbs := by
            by_cases hb0 : 0 < b
            · have hlt : r < b := Int.emod_lt_of_pos a hb0
              exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hr0 hlt
            · have hlt : r < -b := Int.emod_lt_of_neg a (by omega)
              have h2 := Int.natAbs_lt_natAbs_of_nonneg_of_lt hr0 hlt
              rw [Int.natAbs_neg] at h2
              exact h2
          have hcop' : Coprime r b := by
            intro g hgr hgb
            apply hcop g _ hgb
            rw [hdecomp.symm]
            exact Int.dvd_add (Int.dvd_mul_of_dvd_left (c := a / b) hgb) hgr
          have hsum' : r.natAbs + b.natAbs < N := by
            rw [← hsum]; omega
          obtain ⟨u, v, huv⟩ := ih (r.natAbs + b.natAbs) hsum' r b rfl hcop'
          refine ⟨u, v - u * (a / b), ?_⟩
          grind

theorem coprime_bezout {a b : Int} (h : Coprime a b) :
    ∃ u v : Int, u * a + v * b = 1 :=
  coprime_bezout_aux (a.natAbs + b.natAbs) a b rfl h

/-- Three-variable coprime Bezout, by strong induction on the Euclidean remainder. -/
theorem three_bezout_aux : ∀ N : Nat, ∀ a b c : Int,
    a.natAbs + b.natAbs + c.natAbs = N →
    (∀ g : Int, g ∣ a → g ∣ b → g ∣ c → g = 1 ∨ g = -1) →
    ∃ u v w : Int, u * a + v * b + w * c = 1 := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro a b c hsum hcop
    by_cases ha : a = 0
    · subst ha
      have hcop2 : Coprime b c := by
        intro g hgb hgc
        exact hcop g (Int.dvd_zero g) hgb hgc
      obtain ⟨v, w, hvw⟩ := coprime_bezout hcop2
      exact ⟨0, v, w, by grind⟩
    · by_cases hb : b = 0
      · subst hb
        have hcop2 : Coprime a c := by
          intro g hga hgc
          exact hcop g hga (Int.dvd_zero g) hgc
        obtain ⟨u, w, huw⟩ := coprime_bezout hcop2
        exact ⟨u, 0, w, by grind⟩
      · have hapos : 0 < a.natAbs := by rw [Int.natAbs_pos]; exact ha
        have hbpos : 0 < b.natAbs := by rw [Int.natAbs_pos]; exact hb
        by_cases hle : a.natAbs ≤ b.natAbs
        · let r := b % a
          have hdecomp : a * (b / a) + r = b := by
            dsimp [r]
            rw [Int.add_comm]
            exact Int.emod_add_mul_ediv b a
          have hr0 : 0 ≤ r := Int.emod_nonneg b ha
          have hrlt : r.natAbs < a.natAbs := by
            by_cases ha0 : 0 < a
            · have hlt : r < a := Int.emod_lt_of_pos b ha0
              exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hr0 hlt
            · have hlt : r < -a := Int.emod_lt_of_neg b (by omega)
              have h2 := Int.natAbs_lt_natAbs_of_nonneg_of_lt hr0 hlt
              rw [Int.natAbs_neg] at h2
              exact h2
          have hcop' : ∀ g : Int, g ∣ a → g ∣ r → g ∣ c → g = 1 ∨ g = -1 := by
            intro g hga hgr hgc
            apply hcop g hga _ hgc
            rw [hdecomp.symm]
            exact Int.dvd_add (Int.dvd_mul_of_dvd_left (c := b / a) hga) hgr
          have hsum' : a.natAbs + r.natAbs + c.natAbs < N := by
            rw [← hsum]; omega
          obtain ⟨u, v, w, huvw⟩ :=
            ih (a.natAbs + r.natAbs + c.natAbs) hsum' a r c rfl hcop'
          refine ⟨u - v * (b / a), v, w, ?_⟩
          grind
        · have hlt_ab : b.natAbs < a.natAbs := by omega
          let r := a % b
          have hdecomp : b * (a / b) + r = a := by
            dsimp [r]
            rw [Int.add_comm]
            exact Int.emod_add_mul_ediv a b
          have hr0 : 0 ≤ r := Int.emod_nonneg a hb
          have hrlt : r.natAbs < b.natAbs := by
            by_cases hb0 : 0 < b
            · have hlt : r < b := Int.emod_lt_of_pos a hb0
              exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hr0 hlt
            · have hlt : r < -b := Int.emod_lt_of_neg a (by omega)
              have h2 := Int.natAbs_lt_natAbs_of_nonneg_of_lt hr0 hlt
              rw [Int.natAbs_neg] at h2
              exact h2
          have hcop' : ∀ g : Int, g ∣ r → g ∣ b → g ∣ c → g = 1 ∨ g = -1 := by
            intro g hgr hgb hgc
            apply hcop g _ hgb hgc
            rw [hdecomp.symm]
            exact Int.dvd_add (Int.dvd_mul_of_dvd_left (c := a / b) hgb) hgr
          have hsum' : r.natAbs + b.natAbs + c.natAbs < N := by
            rw [← hsum]; omega
          obtain ⟨u, v, w, huvw⟩ :=
            ih (r.natAbs + b.natAbs + c.natAbs) hsum' r b c rfl hcop'
          refine ⟨u, v - u * (a / b), w, ?_⟩
          grind

theorem three_bezout {a b c : Int}
    (h : ∀ g : Int, g ∣ a → g ∣ b → g ∣ c → g = 1 ∨ g = -1) :
    ∃ u v w : Int, u * a + v * b + w * c = 1 :=
  three_bezout_aux (a.natAbs + b.natAbs + c.natAbs) a b c rfl h

/-! ## Section 2: Reduced Quadratic Form Parameters, Minkowski Bound, and Ideal Lattices -/

/-- Reduced binary quadratic form parameters for discriminant `-4 B` (Lemma 16.2, eq. `V:parameters`). -/
def ReducedQuadParam (B a x c : Int) : Prop :=
  1 ≤ a ∧ a ≤ c ∧ 0 ≤ 2 * x ∧ 2 * x ≤ a ∧ a * c - x * x = B ∧
  ∀ g : Int, g ∣ a → g ∣ 2 * x → g ∣ c → g = 1 ∨ g = -1

/-- Minkowski bound on reduced parameters: `3 a^2 ≤ 4 B`, so finitely many `(a, x, c)` exist. -/
theorem reduced_param_bound {B a x c : Int} (h : ReducedQuadParam B a x c) :
    3 * (a * a) ≤ 4 * B := by
  rcases h with ⟨ha1, hac, hx0, hxa, hdisc, _⟩
  have haa : a * a ≤ a * c := Int.mul_le_mul_of_nonneg_left hac (by omega)
  have h4x2 : 4 * (x * x) ≤ a * a := by
    have hmul : (2 * x) * (2 * x) ≤ a * a :=
      Int.mul_le_mul hxa hxa hx0 (by omega)
    have heq : (2 * x) * (2 * x) = 4 * (x * x) := by grind
    omega
  omega

/-- Membership in the ideal lattice `J = Z a + Z (x + ω)` (valid when `a ∣ x^2 + B`). -/
def InLat (B a x : Int) (z : QElem B) : Prop :=
  a ∣ (z.re - x * z.im)

/-- Membership in the conjugate ideal lattice `J̄ = Z a + Z (x - ω)`. -/
def InLatConj (B a x : Int) (z : QElem B) : Prop :=
  a ∣ (z.re + x * z.im)

theorem inLat_conj_iff {B a x : Int} (z : QElem B) :
    InLatConj B a x z ↔ InLat B a x (conj z) := by
  dsimp [InLatConj, InLat, conj]
  have heq : z.re - x * (-z.im) = z.re + x * z.im := by
    rw [Int.mul_neg]; omega
  rw [heq]

theorem inLat_iff_basis {B a x : Int} (z : QElem B) :
    InLat B a x z ↔ ∃ u v : Int, z = ⟨u * a + v * x, v⟩ := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, z.im, ?_⟩
    apply QElem.ext
    · dsimp only
      have h1 : u * a = a * u := Int.mul_comm u a
      have h2 : z.im * x = x * z.im := Int.mul_comm z.im x
      omega
    · rfl
  · rintro ⟨u, v, rfl⟩
    dsimp [InLat]
    exact ⟨u, by grind⟩

theorem inLat_iff_basis' {B a x : Int} (z : QElem B) :
    InLat B a x z ↔ ∃ u v : Int, z = ⟨a * u + x * v, v⟩ := by
  rw [inLat_iff_basis]
  constructor
  · rintro ⟨u, v, h⟩; exact ⟨u, v, by rw [h]; congr 1; grind⟩
  · rintro ⟨u, v, h⟩; exact ⟨u, v, by rw [h]; congr 1; grind⟩

theorem inLatConj_iff_basis {B a x : Int} (z : QElem B) :
    InLatConj B a x z ↔ ∃ u v : Int, z = ⟨u * a + v * x, -v⟩ := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, -z.im, ?_⟩
    apply QElem.ext
    · dsimp only
      have h1 : u * a = a * u := Int.mul_comm u a
      have h2 : (-z.im) * x = -(x * z.im) := by grind
      omega
    · dsimp only; grind
  · rintro ⟨u, v, rfl⟩
    dsimp [InLatConj]
    exact ⟨u, by grind⟩

theorem inLat_add {B a x : Int} {z w : QElem B}
    (hz : InLat B a x z) (hw : InLat B a x w) : InLat B a x (z + w) := by
  rcases hz with ⟨p, hp⟩
  rcases hw with ⟨q, hq⟩
  refine ⟨p + q, ?_⟩
  simp only [HAdd.hAdd, Add.add, add]
  grind

theorem inLat_zero {B a x : Int} : InLat B a x (0 : QElem B) := by
  show a ∣ (0 : QElem B).re - x * (0 : QElem B).im
  have hre : (0 : QElem B).re = 0 := rfl
  have him : (0 : QElem B).im = 0 := rfl
  rw [hre, him]
  exact ⟨0, by grind⟩

theorem inLat_smul {B a x : Int} (k : Int) {z : QElem B}
    (hz : InLat B a x z) : InLat B a x (smul k z) := by
  rcases hz with ⟨p, hp⟩
  refine ⟨k * p, ?_⟩
  dsimp [InLat, smul] at *
  grind

theorem inLat_neg {B a x : Int} {z : QElem B}
    (hz : InLat B a x z) : InLat B a x (-z) := by
  rcases hz with ⟨p, hp⟩
  refine ⟨-p, ?_⟩
  dsimp [InLat, Neg.neg, neg] at *
  grind

theorem inLat_sub {B a x : Int} {z w : QElem B}
    (hz : InLat B a x z) (hw : InLat B a x w) : InLat B a x (z - w) := by
  have h := inLat_add hz (inLat_neg hw)
  rw [sub_eq_add_neg]
  exact h

/-- Closure of `Lat(a, x)` under multiplication by any ring element (it is an ideal),
    assuming `a ∣ x^2 + B`. -/
theorem inLat_mul_omega {B a x c : Int} (hdisc : x * x + B = a * c) {z : QElem B}
    (hz : InLat B a x z) : InLat B a x (omega * z) := by
  rcases (inLat_iff_basis z).mp hz with ⟨u, v, rfl⟩
  refine ⟨-(x * u + c * v), ?_⟩
  simp only [HMul.hMul, Mul.mul, mul, omega]
  grind

theorem inLat_mul {B a x c : Int} (hdisc : x * x + B = a * c) (w : QElem B) {z : QElem B}
    (hz : InLat B a x z) : InLat B a x (w * z) := by
  have hwz : w * z = smul w.re z + smul w.im (omega * z) := by z_ring
  rw [hwz]
  exact inLat_add (inLat_smul w.re hz) (inLat_smul w.im (inLat_mul_omega hdisc hz))

/-- Any element of `Lat(a, x)` has norm divisible by `a` when `a ∣ x^2 + B`. -/
theorem inLat_norm_dvd {B a x c : Int} (hdisc : x * x + B = a * c) {z : QElem B}
    (hz : InLat B a x z) : a ∣ norm z := by
  rcases (inLat_iff_basis z).mp hz with ⟨u, v, rfl⟩
  refine ⟨a * u * u + 2 * u * v * x + v * v * c, ?_⟩
  unfold norm
  simp only [HMul.hMul, Mul.mul]
  grind

/-- For `z, u ∈ Lat(a, x)`, `z * conj u` is divisible by `a` in `O`. -/
theorem inLat_mul_conj_dvd {B a x c : Int} (hdisc : x * x + B = a * c) {z u : QElem B}
    (hz : InLat B a x z) (hu : InLat B a x u) : IntDvd a (z * conj u) := by
  rcases (inLat_iff_basis z).mp hz with ⟨p, q, rfl⟩
  rcases (inLat_iff_basis u).mp hu with ⟨r, s, rfl⟩
  constructor
  · refine ⟨p * r * a + x * (p * s + r * q) + c * q * s, ?_⟩
    change (p * a + q * x) * (r * a + s * x) - B * q * (-s) = a * (p * r * a + x * (p * s + r * q) + c * q * s)
    grind
  · refine ⟨q * r - p * s, ?_⟩
    change (p * a + q * x) * (-s) + q * (r * a + s * x) = a * (q * r - p * s)
    grind

/-- Converse part of Lemma 16.2: any `ReducedQuadParam B a x c` defines an ideal
    `J = Z a + Z (x + ω)` with `J * J̄ = a * O` (every product `z * w` with `z ∈ J, w ∈ J̄`
    is divisible by `a`, and `a` itself is a `Z`-linear combination of such products). -/
theorem ideal_of_reduced_param {B a x c : Int} (h : ReducedQuadParam B a x c) :
    (∀ z w : QElem B, InLat B a x z → InLatConj B a x w → IntDvd a (z * w)) ∧
    (∃ z1 w1 z2 w2 z3 w3 : QElem B,
      InLat B a x z1 ∧ InLatConj B a x w1 ∧
      InLat B a x z2 ∧ InLatConj B a x w2 ∧
      InLat B a x z3 ∧ InLatConj B a x w3 ∧
      ∃ p q r : Int,
        smul p (z1 * w1) + smul q (z2 * w2) + smul r (z3 * w3) = ofInt a) := by
  have hdisc : x * x + B = a * c := by have := h.2.2.2.2.1; omega
  have hgcd := h.2.2.2.2.2
  constructor
  · intro z w hz hw
    have hw' : InLat B a x (conj w) := (inLat_conj_iff w).mp hw
    have hres := inLat_mul_conj_dvd hdisc hz hw'
    rwa [conj_conj] at hres
  · have hbez := three_bezout (a := a) (b := 2 * x) (c := c) hgcd
    obtain ⟨u, v, w, hcomb⟩ := hbez
    let z1 : QElem B := ofInt a
    let w1 : QElem B := ofInt a
    let z2 : QElem B := ⟨x, 1⟩
    let w2 : QElem B := ⟨x, -1⟩
    let z3 : QElem B := ⟨a + x, 1⟩
    let w3 : QElem B := ⟨a + x, -1⟩
    refine ⟨z1, w1, z2, w2, z3, w3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [InLat, z1, ofInt]; exact ⟨1, by grind⟩
    · dsimp [InLatConj, w1, ofInt]; exact ⟨1, by grind⟩
    · dsimp [InLat, z2]; exact ⟨0, by grind⟩
    · dsimp [InLatConj, w2]; exact ⟨0, by grind⟩
    · dsimp [InLat, z3]; exact ⟨1, by grind⟩
    · dsimp [InLatConj, w3]; exact ⟨1, by grind⟩
    · refine ⟨u - v, w - v, v, ?_⟩
      have h1 : z1 * w1 = ofInt (a * a) := by
        dsimp [z1, w1]; exact ofInt_mul_ofInt a a
      have h2 : z2 * w2 = ofInt (x * x + B) := by
        dsimp [z2, w2]; z_ring
      have h3 : z3 * w3 = ofInt ((a + x) * (a + x) + B) := by
        dsimp [z3, w3]; z_ring
      have h4 : smul (B := B) (u - v) (z1 * w1) + smul (w - v) (z2 * w2) + smul v (z3 * w3)
          = ofInt ((u - v) * (a * a) + (w - v) * (x * x + B) + v * ((a + x) * (a + x) + B)) := by
        rw [h1, h2, h3, smul_ofInt, smul_ofInt, smul_ofInt, ofInt_add, ofInt_add]
      rw [h4]
      have heq : (u - v) * (a * a) + (w - v) * (x * x + B) + v * ((a + x) * (a + x) + B) = a := by
        grind
      rw [heq]

/-! ## Ideal lattice structure and normalized norm `q_L` -/

/-- A two-generator `Z`-lattice in `O = Z[ω]`, with basis `e1, e2` and index `e`. -/
structure IdealLattice (B : Int) where
  e1 : QElem B
  e2 : QElem B
  index : Int

/-- Determinant of the chosen basis of an `IdealLattice`. -/
def IdealLattice.det {B : Int} (L : IdealLattice B) : Int :=
  L.e1.re * L.e2.im - L.e1.im * L.e2.re

/-- Normalized norm `q_L(z) = N(z)/e` attached to an ideal lattice of index `e`. -/
def qL {B : Int} (L : IdealLattice B) (z : QElem B) : Int :=
  norm z / L.index

/-- The ideal lattice `J = Z a + Z (x + ω)` attached to a reduced parameter tuple. -/
def idealLatticeOfReduced {B a x c : Int} (_h : ReducedQuadParam B a x c) : IdealLattice B :=
  ⟨⟨a, 0⟩, ⟨x, 1⟩, a⟩

theorem idealLatticeOfReduced_index {B a x c : Int} (h : ReducedQuadParam B a x c) :
    (idealLatticeOfReduced h).index = a := rfl

theorem idealLatticeOfReduced_det {B a x c : Int} (h : ReducedQuadParam B a x c) :
    (idealLatticeOfReduced h).det = a := by
  dsimp [IdealLattice.det, idealLatticeOfReduced]
  grind

/-- The `Z`-basis of `J = Z a + Z (x + ω)` as stated by `IdealLattice`. -/
theorem inLat_iff_idealLattice {B a x c : Int} (h : ReducedQuadParam B a x c) (z : QElem B) :
    InLat B a x z ↔
      ∃ u v : Int,
        z = smul u (idealLatticeOfReduced h).e1 + smul v (idealLatticeOfReduced h).e2 := by
  have hsm : ∀ u v : Int,
      smul u (idealLatticeOfReduced h).e1 + smul v (idealLatticeOfReduced h).e2 =
        (⟨u * a + v * x, v⟩ : QElem B) := by
    intro u v
    dsimp [idealLatticeOfReduced]
    z_ring
  rw [inLat_iff_basis]
  constructor
  · rintro ⟨u, v, hz⟩
    refine ⟨u, v, ?_⟩
    rw [hz, hsm u v]
  · rintro ⟨u, v, hz⟩
    refine ⟨u, v, ?_⟩
    rw [hz, hsm u v]

/-- `q_L` of the reduced ideal lattice is `N(z)/a`, and it is an integer on `J`. -/
theorem qL_idealLatticeOfReduced {B a x c : Int} (h : ReducedQuadParam B a x c) {z : QElem B}
    (hz : InLat B a x z) :
    a ∣ norm z ∧ qL (idealLatticeOfReduced h) z = norm z / a := by
  have hdisc : x * x + B = a * c := by have := h.2.2.2.2.1; omega
  exact ⟨inLat_norm_dvd hdisc hz, rfl⟩

/-! ## The elementary bound `min(D,E)^5 ≤ D^2 E^3` -/

/-- For `D, E > 0`, `min(D, E)^5 ≤ D^2 E^3`. Used for the fifth-root bound
    on `min(D, E)` when `n + d = D^2 E^3`. -/
theorem min_factor_fifth_root_bound {n d D E : Int} (hM : n + d = D * D * (E * E * E))
    (hD : 0 < D) (hE : 0 < E) :
    (min D E) ^ 5 ≤ n + d := by
  rw [hM]
  have hD0 : 0 ≤ D := by omega
  have hE0 : 0 ≤ E := by omega
  have hD2 : 0 ≤ D * D := Int.mul_nonneg hD0 hD0
  have hE2 : 0 ≤ E * E := Int.mul_nonneg hE0 hE0
  rcases Int.le_total D E with hDE | hED
  · have hmin : min D E = D := by
      show (if D ≤ E then D else E) = D
      split
      · rfl
      · omega
    rw [hmin]
    have hD3 : 0 ≤ D * D * D := by have := Int.mul_nonneg hD2 hD0; omega
    have h2 : D * D ≤ E * E := Int.mul_le_mul hDE hDE hD0 hE0
    have h3 : D * D * D ≤ E * E * E := by
      have ha : D * D * D ≤ E * E * D := Int.mul_le_mul h2 (by omega : D ≤ D) hD0 hE2
      have hb : E * E * D ≤ E * E * E := Int.mul_le_mul (by omega : E * E ≤ E * E) hDE hD0 hE2
      omega
    have h4 : D * D * (D * D * D) ≤ D * D * (E * E * E) :=
      Int.mul_le_mul (by omega : D * D ≤ D * D) h3 hD3 hD2
    have hp : D ^ 5 = D * D * (D * D * D) := by
      simp only [Int.pow_succ, Int.pow_zero]; grind
    omega
  · have hmin : min D E = E := by
      show (if D ≤ E then D else E) = E
      split
      · omega
      · rfl
    rw [hmin]
    have hE3 : 0 ≤ E * E * E := by have := Int.mul_nonneg hE2 hE0; omega
    have h2 : E * E ≤ D * D := Int.mul_le_mul hED hED hE0 hD0
    have h4 : E * E * (E * E * E) ≤ D * D * (E * E * E) :=
      Int.mul_le_mul h2 (by omega : E * E * E ≤ E * E * E) hE3 hD2
    have hp : E ^ 5 = E * E * (E * E * E) := by
      simp only [Int.pow_succ, Int.pow_zero]; grind
    omega


/-! ## Section 4: Lemma 16.3 (`V:parity`) — `I·J̄²` versus even norm quotient -/

/-- Membership in `J̄² = (Z a + Z(x − ω))²`, in congruence form (for `a ∣ x² + B`). -/
def InJbarSq (B a x : Int) (u : QElem B) : Prop :=
  a ∣ u.re + x * u.im ∧ a * a ∣ 2 * x * u.re + (x * x - B) * u.im

/-- Membership in the lattice `I · J̄²`, where `I = Z d + Z ω`. -/
def InIJbarSq (B d a x : Int) (u : QElem B) : Prop :=
  ∃ v w : QElem B, InJbarSq B a x v ∧ InJbarSq B a x w ∧
    u = smul d v + mul (omega : QElem B) w

theorem two_dvd_of_two_dvd_sq {r : Int} (h : 2 ∣ r * r) : 2 ∣ r := by
  by_cases h2 : (2 : Int) ∣ r
  · exact h2
  · exfalso
    have hmod : r % 2 = 1 := by
      have h0 := Int.emod_nonneg r (by omega : (2 : Int) ≠ 0)
      have hlt := Int.emod_lt_of_pos r (by omega : (0 : Int) < 2)
      have hne : r % 2 ≠ 0 := fun hz => h2 ((Int.dvd_iff_emod_eq_zero).mpr hz)
      omega
    have hr : r = 2 * (r / 2) + 1 := by
      have h := Int.emod_add_mul_ediv r 2
      omega
    have h1 : r * r = 2 * (2 * (r / 2) * (r / 2) + 2 * (r / 2)) + 1 := by grind
    rcases h with ⟨t, ht⟩
    omega

theorem two_dvd_of_two_dvd_sq_add {r B p : Int} (hB : 2 ∣ B)
    (h : 2 ∣ r * r + B * p * p) : 2 ∣ r := by
  rcases hB with ⟨b, hb⟩
  rcases h with ⟨t, ht⟩
  have hrr : 2 ∣ r * r := by
    refine ⟨t - b * p * p, ?_⟩
    grind
  exact two_dvd_of_two_dvd_sq hrr

theorem even_of_odd_mul {a n K a0 : Int} (ha : a = 2 * a0 + 1) (h : a * n = 2 * K) :
    2 ∣ n :=
  ⟨K - a0 * n, by grind⟩

theorem odd_of_odd_mul_odd {a n K a0 K0 : Int} (ha : a = 2 * a0 + 1) (h : a * n = K)
    (hK : K = 2 * K0 + 1) : 2 ∣ n - 1 := by
  refine ⟨K0 - a0 * n, ?_⟩
  grind

/-- If `2 ∣ x` then `2 ∣ x²`; if `¬ 2 ∣ x` then `x²` is `1 mod 2`. -/
theorem odd_sq_mod {x : Int} (hx : x = 2 * (x / 2) + 1) :
    ∃ x0, x * x = 2 * (2 * x0 * x0 + 2 * x0) + 1 := by
  refine ⟨x / 2, ?_⟩
  grind

theorem inJbarSq_relations {B a x c : Int} (hdisc : a * c - x * x = B) (ha : a ≠ 0)
    {u : QElem B} (hu : InJbarSq B a x u) :
    ∃ n q : Int, u.re = a * n - x * u.im ∧ 2 * x * n - c * u.im = a * q ∧
      norm u = a * a * (n * n - q * u.im) := by
  rcases hu with ⟨⟨n, hn⟩, ⟨q, hq⟩⟩
  have hxB : x * x + B = a * c := by omega
  have hr : u.re = a * n - x * u.im := by grind
  have hrel : c * u.im = 2 * x * n - a * q := by
    have h1 : a * (2 * x * n - c * u.im) = a * (a * q) := by grind
    have h2 := Int.eq_of_mul_eq_mul_left ha h1
    grind
  refine ⟨n, q, hr, ?_, ?_⟩
  · grind
  · dsimp only [norm]
    rw [hr]
    grind

theorem inJbarSq_smul {B a x k : Int} {v : QElem B} (hv : InJbarSq B a x v) :
    InJbarSq B a x (smul k v) := by
  rcases hv with ⟨⟨n, hn⟩, ⟨q, hq⟩⟩
  constructor
  · refine ⟨k * n, ?_⟩
    have h1 : (smul k v).re = k * v.re := rfl
    have h2 : (smul k v).im = k * v.im := rfl
    rw [h1, h2]; grind
  · refine ⟨k * q, ?_⟩
    have h1 : (smul k v).re = k * v.re := rfl
    have h2 : (smul k v).im = k * v.im := rfl
    rw [h1, h2]; grind

theorem inJbarSq_add {B a x : Int} {v w : QElem B}
    (hv : InJbarSq B a x v) (hw : InJbarSq B a x w) :
    InJbarSq B a x (v + w) := by
  rcases hv with ⟨⟨n, hn⟩, ⟨q, hq⟩⟩
  rcases hw with ⟨⟨n', hn'⟩, ⟨q', hq'⟩⟩
  constructor
  · refine ⟨n + n', ?_⟩
    have h1 : (v + w).re = v.re + w.re := rfl
    have h2 : (v + w).im = v.im + w.im := rfl
    rw [h1, h2]; grind
  · refine ⟨q + q', ?_⟩
    have h1 : (v + w).re = v.re + w.re := rfl
    have h2 : (v + w).im = v.im + w.im := rfl
    rw [h1, h2]; grind

theorem inJbarSq_omega {B a x c : Int} (hdisc : a * c - x * x = B) (ha : a ≠ 0)
    {w : QElem B} (hw : InJbarSq B a x w) :
    InJbarSq B a x (mul (omega : QElem B) w) := by
  rcases inJbarSq_relations hdisc ha hw with ⟨n, q, hr, hrel, hnorm⟩
  have hxB : x * x + B = a * c := by omega
  have hzr : (mul (omega : QElem B) w).re = -B * w.im := by z_simp
  have hzi : (mul (omega : QElem B) w).im = w.re := by z_simp
  constructor
  · refine ⟨x * n - c * w.im, ?_⟩
    rw [hzr, hzi]; grind
  · refine ⟨x * q - c * n, ?_⟩
    rw [hzr, hzi]; grind

theorem inJbarSq_norm_dvd {B a x c : Int} (hdisc : a * c - x * x = B) (ha : a ≠ 0)
    {u : QElem B} (hu : InJbarSq B a x u) : a * a ∣ norm u := by
  rcases inJbarSq_relations hdisc ha hu with ⟨n, q, hr, hrel, hnorm⟩
  exact ⟨n * n - q * u.im, hnorm⟩

theorem inJbarSq_mul_conj {B a x c : Int} (hdisc : a * c - x * x = B) (ha : a ≠ 0)
    (hcop : ∀ g : Int, g ∣ a → g ∣ 2 * x → g ∣ c → g = 1 ∨ g = -1)
    {v w : QElem B} (hv : InJbarSq B a x v) (hw : InJbarSq B a x w) :
    a * a ∣ (v * conj w).re ∧ a * a ∣ (v * conj w).im := by
  rcases inJbarSq_relations hdisc ha hv with ⟨n, q, hr, hrel, hnrm⟩
  rcases inJbarSq_relations hdisc ha hw with ⟨n', q', hr', hrel', hnrm'⟩
  have hxB : x * x + B = a * c := by omega
  rcases three_bezout hcop with ⟨α, β, γ, hbez⟩
  have hre : (v * conj w).re = v.re * w.re + B * v.im * w.im := by z_simp
  have him : (v * conj w).im = v.im * w.re - v.re * w.im := by z_simp
  let T : Int := -x * (n * w.im + n' * v.im) + c * v.im * w.im
  let T2 : Int := -x * (v.im * q' + w.im * q)
  let T3 : Int := -x * (n * q' + n' * q) + a * q * q'
  have h2n : 2 * x * n = c * v.im + a * q := by omega
  have h2n' : 2 * x * n' = c * w.im + a * q' := by omega
  have hcv : c * v.im = 2 * x * n - a * q := by omega
  have hcw : c * w.im = 2 * x * n' - a * q' := by omega
  have hT2 : 2 * x * T = a * T2 := by
    dsimp only [T, T2]
    calc 2 * x * (-x * (n * w.im + n' * v.im) + c * v.im * w.im)
        = -x * w.im * (2 * x * n) - x * v.im * (2 * x * n') + 2 * x * c * v.im * w.im := by grind
      _ = -x * w.im * (c * v.im + a * q) - x * v.im * (c * w.im + a * q')
            + 2 * x * c * v.im * w.im := by rw [h2n, h2n']
      _ = a * (-x * (v.im * q' + w.im * q)) := by grind
  have hT3 : c * T = a * T3 := by
    dsimp only [T, T3]
    calc c * (-x * (n * w.im + n' * v.im) + c * v.im * w.im)
        = -x * n * (c * w.im) - x * n' * (c * v.im) + (c * v.im) * (c * w.im) := by grind
      _ = -x * n * (2 * x * n' - a * q') - x * n' * (2 * x * n - a * q)
            + (2 * x * n - a * q) * (2 * x * n' - a * q') := by rw [hcv, hcw]
      _ = a * (-x * (n * q' + n' * q) + a * q * q') := by grind
  have hT : T = a * (α * T + β * T2 + γ * T3) := by
    calc T = (α * a + β * (2 * x) + γ * c) * T := by rw [hbez]; grind
      _ = α * (a * T) + β * (2 * x * T) + γ * (c * T) := by grind
      _ = α * (a * T) + β * (a * T2) + γ * (a * T3) := by rw [hT2, hT3]
      _ = a * (α * T + β * T2 + γ * T3) := by grind
  let D : Int := v.im * n' - n * w.im
  let D2 : Int := v.im * q' - w.im * q
  let D3 : Int := q' * n - q * n'
  have hD2 : 2 * x * D = a * D2 := by
    dsimp only [D, D2]
    calc 2 * x * (v.im * n' - n * w.im)
        = v.im * (2 * x * n') - w.im * (2 * x * n) := by grind
      _ = v.im * (c * w.im + a * q') - w.im * (c * v.im + a * q) := by rw [h2n, h2n']
      _ = a * (v.im * q' - w.im * q) := by grind
  have hD3 : c * D = a * D3 := by
    dsimp only [D, D3]
    calc c * (v.im * n' - n * w.im)
        = n' * (c * v.im) - n * (c * w.im) := by grind
      _ = n' * (2 * x * n - a * q) - n * (2 * x * n' - a * q') := by rw [hcv, hcw]
      _ = a * (q' * n - q * n') := by grind
  have hD : D = a * (α * D + β * D2 + γ * D3) := by
    calc D = (α * a + β * (2 * x) + γ * c) * D := by rw [hbez]; grind
      _ = α * (a * D) + β * (2 * x * D) + γ * (c * D) := by grind
      _ = α * (a * D) + β * (a * D2) + γ * (a * D3) := by rw [hD2, hD3]
      _ = a * (α * D + β * D2 + γ * D3) := by grind
  have hTa : a * T = a * a * (α * T + β * T2 + γ * T3) := by
    have h1 : a * T = a * (a * (α * T + β * T2 + γ * T3)) := congrArg (fun t => a * t) hT
    exact h1.trans (by grind)
  have hDa : a * D = a * a * (α * D + β * D2 + γ * D3) := by
    have h1 : a * D = a * (a * (α * D + β * D2 + γ * D3)) := congrArg (fun t => a * t) hD
    exact h1.trans (by grind)
  constructor
  · refine ⟨n * n' + α * T + β * T2 + γ * T3, ?_⟩
    rw [hre, hr, hr']
    have hre2 : (a * n - x * v.im) * (a * n' - x * w.im) + B * v.im * w.im
        = a * a * (n * n') + a * T := by
      calc (a * n - x * v.im) * (a * n' - x * w.im) + B * v.im * w.im
          = a * a * (n * n') - a * x * (n * w.im + n' * v.im) + (x * x + B) * (v.im * w.im) := by grind
        _ = a * a * (n * n') - a * x * (n * w.im + n' * v.im) + a * c * (v.im * w.im) := by rw [hxB]
        _ = a * a * (n * n') + a * T := by dsimp only [T]; grind
    rw [hre2, hTa]
    grind
  · refine ⟨α * D + β * D2 + γ * D3, ?_⟩
    rw [him, hr, hr']
    have him2 : v.im * (a * n' - x * w.im) - (a * n - x * v.im) * w.im = a * D := by
      dsimp only [D]; grind
    rw [him2, hDa]

theorem norm_two_add_omega {B : Int} (v w : QElem B) :
    norm (smul 2 v + mul (omega : QElem B) w) =
      4 * norm v + B * norm w - 4 * B * (mul w (conj v)).im := by
  z_simp

/-- Forward direction of Lemma 16.3: `u ∈ I·J̄²` implies `u ∈ J̄²` and `N(u)/a²` is even. -/
theorem inIJbarSq_imp_even_norm {b a x c : Int} (hp : ReducedQuadParam (2 * b) a x c)
    {u : QElem (2 * b)} (hu : InIJbarSq (2 * b) 2 a x u) :
    InJbarSq (2 * b) a x u ∧ 2 ∣ norm u / (a * a) := by
  rcases hp with ⟨ha1, _, _, _, hdisc, hcop⟩
  have ha : a ≠ 0 := by omega
  have haa : a * a ≠ 0 := by
    intro h0
    rcases Int.mul_eq_zero.mp h0 with h | h <;> omega
  rcases hu with ⟨v, w, hv, hw, rfl⟩
  constructor
  · have h1 : InJbarSq (2 * b) a x (smul 2 v) := inJbarSq_smul hv
    have h2 : InJbarSq (2 * b) a x (mul (omega : QElem (2 * b)) w) :=
      inJbarSq_omega hdisc ha hw
    exact inJbarSq_add h1 h2
  · have hnv : a * a ∣ norm v := inJbarSq_norm_dvd hdisc ha hv
    have hnw : a * a ∣ norm w := inJbarSq_norm_dvd hdisc ha hw
    have hA : a * a ∣ (mul w (conj v)).re ∧ a * a ∣ (mul w (conj v)).im :=
      inJbarSq_mul_conj hdisc ha hcop hw hv
    rcases hnv with ⟨nv, hnv⟩
    rcases hnw with ⟨nw, hnw⟩
    rcases hA.2 with ⟨aim, haim⟩
    have hN : norm (smul 2 v + mul (omega : QElem (2 * b)) w) =
        a * a * (2 * (2 * nv + b * nw - 4 * b * aim)) := by
      rw [norm_two_add_omega, hnv, hnw, haim]
      grind
    have hdiv : norm (smul 2 v + mul (omega : QElem (2 * b)) w) / (a * a) =
        2 * (2 * nv + b * nw - 4 * b * aim) := by
      rw [hN]
      exact Int.ediv_eq_of_eq_mul_left haa (by grind)
    rw [hdiv]
    exact ⟨2 * nv + b * nw - 4 * b * aim, by grind⟩

/-! ### Reverse direction of Lemma 16.3 -/

theorem two_mul_half {z : Int} (h : 2 ∣ z) : 2 * (z / 2) = z :=
  Int.mul_ediv_cancel' h

theorem even_or_odd (z : Int) : (∃ t, z = 2 * t) ∨ (∃ t, z = 2 * t + 1) := by
  have h0 := Int.emod_nonneg z (by omega : (2 : Int) ≠ 0)
  have hlt := Int.emod_lt_of_pos z (by omega : (0 : Int) < 2)
  have h := Int.emod_add_mul_ediv z 2
  have hc : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases hc with hz | ho
  · left; exact ⟨z / 2, by omega⟩
  · right; exact ⟨z / 2, by omega⟩

theorem odd_form_of_not_two_dvd {z : Int} (h : ¬ 2 ∣ z) : z = 2 * (z / 2) + 1 := by
  have h0 := Int.emod_nonneg z (by omega : (2 : Int) ≠ 0)
  have hlt := Int.emod_lt_of_pos z (by omega : (0 : Int) < 2)
  have hne : z % 2 ≠ 0 := fun hz => h ((Int.dvd_iff_emod_eq_zero).mpr hz)
  have hh := Int.emod_add_mul_ediv z 2
  omega

theorem not_two_dvd_of_odd_form {z : Int} (h : z = 2 * (z / 2) + 1) : ¬ 2 ∣ z := by
  intro hd
  rcases hd with ⟨t, ht⟩
  omega

theorem dvd_of_dvd_mul_coprime {d p c : Int} (h : d ∣ p * c) (hcop : Coprime d c) : d ∣ p := by
  rcases coprime_bezout hcop with ⟨u, v, huv⟩
  rcases h with ⟨k, hk⟩
  refine ⟨u * p + v * k, ?_⟩
  calc p = (u * d + v * c) * p := by rw [huv]; grind
    _ = u * d * p + v * (p * c) := by grind
    _ = u * d * p + v * (d * k) := by rw [hk]
    _ = d * (u * p + v * k) := by grind

/-- Build `InJbarSq` membership from doubled congruences. -/
theorem inJbarSq_of_doubled {b a x vr vi m qv : Int}
    (h1 : 2 * (vr + x * vi) = 2 * (a * m))
    (h2 : 2 * (2 * x * vr + (x * x - 2 * b) * vi) = 2 * (a * a * qv)) :
    InJbarSq (2 * b) a x ⟨vr, vi⟩ := by
  constructor
  · refine ⟨m, ?_⟩
    exact Int.eq_of_mul_eq_mul_left (by omega : (2 : Int) ≠ 0) h1
  · refine ⟨qv, ?_⟩
    exact Int.eq_of_mul_eq_mul_left (by omega : (2 : Int) ≠ 0) h2

theorem inJbarSq_even_norm_imp_a_odd {b a x c : Int}
    (haodd : a = 2 * (a / 2) + 1)
    (hdisc : a * c - x * x = 2 * b)
    {u : QElem (2 * b)} (hu : InJbarSq (2 * b) a x u)
    (h2 : 2 ∣ norm u / (a * a)) :
    InIJbarSq (2 * b) 2 a x u := by
  rcases u with ⟨r, p⟩
  have ha : a ≠ 0 := by omega
  have haa : a * a ≠ 0 := by
    intro h0
    rcases Int.mul_eq_zero.mp h0 with h | h <;> omega
  obtain ⟨n, q, hr, hrel, hnorm⟩ := inJbarSq_relations hdisc ha hu
  dsimp only [QElem.re, QElem.im] at hr hrel hnorm
  simp only [QElem.norm] at hnorm h2
  have hxB : x * x + 2 * b = a * c := by omega
  have hcong : 2 * x * r + (x * x - 2 * b) * p = a * a * q := by
    have h1 : 2 * x * r + (x * x - 2 * b) * p = a * (2 * x * n - c * p) := by
      rw [hr]; grind
    rw [h1, hrel]; grind
  have hN : norm (⟨r, p⟩ : QElem (2 * b)) = r * r + 2 * b * p * p := by
    simp only [QElem.norm]
  have hNdiv : norm (⟨r, p⟩ : QElem (2 * b)) / (a * a) = n * n - q * p := by
    rw [hN, hnorm]; exact Int.ediv_eq_of_eq_mul_left haa (by grind)
  have heven : 2 ∣ n * n - q * p := by rw [← hNdiv]; exact h2
  have ha2 : a * a = 2 * (2 * (a / 2) * (a / 2) + 2 * (a / 2)) + 1 := by
    have h := haodd; grind
  rcases even_or_odd p with ⟨p0, hp0⟩ | ⟨p0, hp0⟩
  · -- p even: v = u/2, w = 0
    have hqp : 2 ∣ q * p := ⟨q * p0, by grind⟩
    have hn2sq : 2 ∣ n * n := by
      have h := Int.dvd_add heven hqp
      have heq : (n * n - q * p) + q * p = n * n := by grind
      rw [heq] at h
      exact h
    have hn2 : 2 ∣ n := two_dvd_of_two_dvd_sq hn2sq
    have hq2 : 2 ∣ q := by
      apply even_of_odd_mul haodd (K := x * n - c * p0)
      rw [← hrel, hp0]; grind
    have hr2 : 2 ∣ r := by
      refine ⟨a * (n / 2) - x * p0, ?_⟩
      have hn2' := two_mul_half hn2
      rw [hr, hp0]; grind
    have h2r : 2 * (r / 2) = r := two_mul_half hr2
    have h2p : 2 * (p / 2) = p := two_mul_half ⟨p0, hp0⟩
    have h2n : 2 * (n / 2) = n := two_mul_half hn2
    have h2q : 2 * (q / 2) = q := two_mul_half hq2
    have hv : InJbarSq (2 * b) a x ⟨r / 2, p / 2⟩ := by
      apply inJbarSq_of_doubled (m := n / 2) (qv := q / 2)
      · have hn2' := h2n; grind
      · have hq2' := h2q; grind
    have hw : InJbarSq (2 * b) a x ⟨0, 0⟩ :=
      inJbarSq_of_doubled (m := 0) (qv := 0) (by grind) (by grind)
    refine ⟨⟨r / 2, p / 2⟩, ⟨0, 0⟩, hv, hw, ?_⟩
    have h2r' := h2r; have h2p' := h2p; z_ring
  · -- p odd
    have h2p : 2 * (p / 2) = p - 1 := by omega
    have hpa_even : 2 ∣ p - a * a := by
      refine ⟨p0 - (2 * (a / 2) * (a / 2) + 2 * (a / 2)), ?_⟩
      rw [hp0, ha2]; grind
    have h2pa : 2 * ((p - a * a) / 2) = p - a * a := two_mul_half hpa_even
    rcases even_or_odd x with ⟨X, hX⟩ | ⟨X, hX⟩
    · -- x even = 2X
      have hc2 : 2 ∣ c := by
        apply even_of_odd_mul haodd (K := 2 * X * X + b)
        rw [← hxB, hX]; grind
      rcases hc2 with ⟨c0, hc0⟩
      have hq2 : 2 ∣ q := by
        apply even_of_odd_mul haodd (K := 2 * X * n - c0 * p)
        rw [← hrel, hX, hc0]; grind
      have hqp : 2 ∣ q * p := ⟨q * (p / 2) + q / 2, by
        have hp := h2p; have hq := two_mul_half hq2; grind⟩
      -- n even
      have hn2sq : 2 ∣ n * n := by
        have h := Int.dvd_add heven hqp
        have heq : (n * n - q * p) + q * p = n * n := by grind
        rw [heq] at h
        exact h
      have hn2 : 2 ∣ n := two_dvd_of_two_dvd_sq hn2sq
      have hr2 : 2 ∣ r := by
        refine ⟨a * (n / 2) - X * p, ?_⟩
        have hn2' := two_mul_half hn2
        rw [hr, hX]; grind
      have h2r : 2 * (r / 2) = r := two_mul_half hr2
      have h2n : 2 * (n / 2) = n := two_mul_half hn2
      have h2q : 2 * (q / 2) = q := two_mul_half hq2
      have h2x : 2 * (x / 2) = x := by omega
      have h2m : 2 * (n / 2 - (a / 2) * x - x / 2) = n - x * a := by
        have ha' := haodd; have hxe : 2 * (x / 2) = x := by omega
        have hne : 2 * (n / 2) = n := h2n; grind
      have h2qv : 2 * (q / 2 - 2 * X * X + b) = q - x * x + 2 * b := by
        have hq' := h2q; rw [hX]; grind
      have hv : InJbarSq (2 * b) a x ⟨r / 2, (p - a * a) / 2⟩ := by
        apply inJbarSq_of_doubled (m := n / 2 - (a / 2) * x - x / 2)
          (qv := q / 2 - 2 * X * X + b)
        · calc 2 * (r / 2 + x * ((p - a * a) / 2))
              = 2 * (r / 2) + x * (2 * ((p - a * a) / 2)) := by grind
            _ = r + x * (p - a * a) := by rw [h2r, h2pa]
            _ = a * n - x * p + x * (p - a * a) := by rw [hr]
            _ = a * (n - x * a) := by grind
            _ = a * (2 * (n / 2 - (a / 2) * x - x / 2)) := by rw [h2m]
            _ = 2 * (a * (n / 2 - (a / 2) * x - x / 2)) := by grind
        · calc 2 * (2 * x * (r / 2) + (x * x - 2 * b) * ((p - a * a) / 2))
              = 2 * x * (2 * (r / 2)) + (x * x - 2 * b) * (2 * ((p - a * a) / 2)) := by grind
            _ = 2 * x * r + (x * x - 2 * b) * (p - a * a) := by rw [h2r, h2pa]
            _ = (2 * x * r + (x * x - 2 * b) * p) - (x * x - 2 * b) * (a * a) := by grind
            _ = a * a * q - (x * x - 2 * b) * (a * a) := by rw [hcong]
            _ = a * a * (q - x * x + 2 * b) := by grind
            _ = a * a * (2 * (q / 2 - 2 * X * X + b)) := by rw [h2qv]
            _ = 2 * (a * a * (q / 2 - 2 * X * X + b)) := by grind
      have hw : InJbarSq (2 * b) a x ⟨a * a, 0⟩ := by
        apply inJbarSq_of_doubled (m := a) (qv := 2 * x)
        · grind
        · grind
      refine ⟨⟨r / 2, (p - a * a) / 2⟩, ⟨a * a, 0⟩, hv, hw, ?_⟩
      have h2r' := h2r; have h2pa' := h2pa; z_ring
    · -- x odd = 2X+1
      have hXo : x = 2 * (x / 2) + 1 := by omega
      have hx2odd : ∃ X0, x * x = 2 * X0 + 1 := by
        rcases odd_sq_mod hXo with ⟨X0, h⟩
        exact ⟨2 * X0 * X0 + 2 * X0, by grind⟩
      have hcnot : ¬ 2 ∣ c := by
        intro hc
        have hac : 2 ∣ a * c := by
          rcases hc with ⟨c0, hc0⟩
          exact ⟨a * c0, by rw [hc0]; grind⟩
        have hxbb : 2 ∣ x * x + 2 * b := by rw [hxB]; exact hac
        have h2x : 2 ∣ x :=
          two_dvd_of_two_dvd_sq_add (r := x) (B := 2 * b) (p := 1)
            (by omega : 2 ∣ 2 * b) (by simpa using hxbb)
        exact not_two_dvd_of_odd_form hXo h2x
      have hcodd : c = 2 * (c / 2) + 1 := odd_form_of_not_two_dvd hcnot
      have hqnot : ¬ 2 ∣ q := by
        intro hq
        rcases hq with ⟨q0, hq0⟩
        have hcp : c * p = 2 * (2 * (c / 2) * p0 + (c / 2) + p0) + 1 := by
          rw [hcodd, hp0]; grind
        rw [hq0, hcp] at hrel
        have h2' : a * (2 * q0) = 2 * (a * q0) := by grind
        rw [h2'] at hrel
        grind
      have hqodd : q = 2 * (q / 2) + 1 := odd_form_of_not_two_dvd hqnot
      have hqp : q * p = 2 * (2 * (q / 2) * p0 + (q / 2) + p0) + 1 := by
        rw [hqodd, hp0]; grind
      have hnnot : ¬ 2 ∣ n := by
        intro hn
        rcases hn with ⟨n0, hn0⟩
        have hn2 : n * n = 2 * (2 * n0 * n0) := by rw [hn0]; grind
        rw [hn2, hqp] at heven
        rcases heven with ⟨t, ht⟩
        grind
      have hnodd : n = 2 * (n / 2) + 1 := odd_form_of_not_two_dvd hnnot
      have hxhalf : x / 2 = X := by omega
      have hr2 : 2 ∣ r := by
        refine ⟨2 * (a / 2) * (n / 2) + (a / 2) + (n / 2)
          - (2 * (x / 2) * p0 + (x / 2) + p0), ?_⟩
        clear h2 hN hNdiv heven ha2 h2p hpa_even h2pa hx2odd hxB hcong hnorm hcodd hcnot
        clear hqnot hqodd hqp hnnot hX hxhalf
        grind
      have h2r : 2 * (r / 2) = r := two_mul_half hr2
      have h2n : 2 * (n / 2) = n - 1 := by omega
      have h2q : 2 * (q / 2) = q - 1 := by omega
      have h2x : 2 * (x / 2) = x - 1 := by omega
      have h2m : 2 * (n / 2 - (a / 2) * x - x / 2) = n - x * a := by
        have ha' := haodd; have h2n' := h2n; have h2x' := h2x; grind
      have hx2' : x * x = 4 * (x / 2) * (x / 2) + 4 * (x / 2) + 1 := by
        rw [hXo]; grind
      have h2qv : 2 * (q / 2 - 2 * (x / 2) * (x / 2) - 2 * (x / 2) + b)
          = q - x * x + 2 * b := by
        have hq' := h2q
        rw [hx2']; grind
      have hv : InJbarSq (2 * b) a x ⟨r / 2, (p - a * a) / 2⟩ := by
        apply inJbarSq_of_doubled (m := n / 2 - (a / 2) * x - x / 2)
          (qv := q / 2 - 2 * (x / 2) * (x / 2) - 2 * (x / 2) + b)
        · calc 2 * (r / 2 + x * ((p - a * a) / 2))
              = 2 * (r / 2) + x * (2 * ((p - a * a) / 2)) := by grind
            _ = r + x * (p - a * a) := by rw [h2r, h2pa]
            _ = a * n - x * p + x * (p - a * a) := by rw [hr]
            _ = a * (n - x * a) := by grind
            _ = a * (2 * (n / 2 - (a / 2) * x - x / 2)) := by rw [h2m]
            _ = 2 * (a * (n / 2 - (a / 2) * x - x / 2)) := by grind
        · calc 2 * (2 * x * (r / 2) + (x * x - 2 * b) * ((p - a * a) / 2))
              = 2 * x * (2 * (r / 2)) + (x * x - 2 * b) * (2 * ((p - a * a) / 2)) := by grind
            _ = 2 * x * r + (x * x - 2 * b) * (p - a * a) := by rw [h2r, h2pa]
            _ = (2 * x * r + (x * x - 2 * b) * p) - (x * x - 2 * b) * (a * a) := by grind
            _ = a * a * q - (x * x - 2 * b) * (a * a) := by rw [hcong]
            _ = a * a * (q - x * x + 2 * b) := by grind
            _ = a * a * (2 * (q / 2 - 2 * (x / 2) * (x / 2) - 2 * (x / 2) + b)) := by rw [h2qv]
            _ = 2 * (a * a * (q / 2 - 2 * (x / 2) * (x / 2) - 2 * (x / 2) + b)) := by grind
      have hw : InJbarSq (2 * b) a x ⟨a * a, 0⟩ := by
        apply inJbarSq_of_doubled (m := a) (qv := 2 * x)
        · grind
        · grind
      refine ⟨⟨r / 2, (p - a * a) / 2⟩, ⟨a * a, 0⟩, hv, hw, ?_⟩
      have h2r' := h2r; have h2pa' := h2pa; z_ring

theorem inJbarSq_even_norm_imp_a_even {b a x c : Int}
    (hbodd : b = 2 * (b / 2) + 1)
    (ha1 : 1 ≤ a)
    (haeven : a = 2 * (a / 2))
    (hdisc : a * c - x * x = 2 * b)
    {u : QElem (2 * b)} (hu : InJbarSq (2 * b) a x u)
    (h2 : 2 ∣ norm u / (a * a)) :
    InIJbarSq (2 * b) 2 a x u := by
  rcases u with ⟨r, p⟩
  have ha : a ≠ 0 := by omega
  have haa : a * a ≠ 0 := by
    intro h0
    rcases Int.mul_eq_zero.mp h0 with h | h <;> omega
  obtain ⟨n, q, hr, hrel, hnorm⟩ := inJbarSq_relations hdisc ha hu
  dsimp only [QElem.re, QElem.im] at hr hrel hnorm
  simp only [QElem.norm] at hnorm h2
  have hxB : x * x + 2 * b = a * c := by omega
  have hcong : 2 * x * r + (x * x - 2 * b) * p = a * a * q := by
    have h1 : 2 * x * r + (x * x - 2 * b) * p = a * (2 * x * n - c * p) := by
      rw [hr]; grind
    rw [h1, hrel]; grind
  have hN : norm (⟨r, p⟩ : QElem (2 * b)) = r * r + 2 * b * p * p := by
    simp only [QElem.norm]
  have hNdiv : norm (⟨r, p⟩ : QElem (2 * b)) / (a * a) = n * n - q * p := by
    rw [hN, hnorm]; exact Int.ediv_eq_of_eq_mul_left haa (by grind)
  have heven : 2 ∣ n * n - q * p := by rw [← hNdiv]; exact h2
  have hbnot : ¬ 2 ∣ b := not_two_dvd_of_odd_form hbodd
  have hxbb : 2 ∣ x * x + 2 * b := by
    have hac : 2 ∣ a * c := ⟨(a / 2) * c, by rw [haeven]; grind⟩
    rw [hxB]; exact hac
  have h2x : 2 ∣ x := two_dvd_of_two_dvd_sq_add (r := x) (B := 2 * b) (p := 1)
    (by omega : 2 ∣ 2 * b) (by simpa using hxbb)
  have hxev : x = 2 * (x / 2) := (two_mul_half h2x).symm
  have hxform : x * x = 4 * (x / 2) * (x / 2) := by
    have hx := hxev; grind
  have hd2 : (a / 2) * c - 2 * (x / 2) * (x / 2) = b := by
    have h := hdisc; have hae := haeven; have hxe := hxev; grind
  have ha'not : ¬ 2 ∣ a / 2 := by
    intro hd
    rcases hd with ⟨t, ht⟩
    have hb2 : b = 2 * (t * c - (x / 2) * (x / 2)) := by
      rw [← hd2, ht]; grind
    exact hbnot ⟨t * c - (x / 2) * (x / 2), hb2⟩
  have hcnot : ¬ 2 ∣ c := by
    intro hd
    rcases hd with ⟨t, ht⟩
    have hb2 : b = 2 * ((a / 2) * t - (x / 2) * (x / 2)) := by
      rw [← hd2, ht]; grind
    exact hbnot ⟨(a / 2) * t - (x / 2) * (x / 2), hb2⟩
  have hcodd : c = 2 * (c / 2) + 1 := odd_form_of_not_two_dvd hcnot
  have hp2 : 2 ∣ p := by
    have hcp : c * p = 2 * x * n - a * q := by omega
    have hcpd : 2 ∣ c * p := by
      refine ⟨x * n - (a / 2) * q, ?_⟩
      rw [hcp]; have hae := haeven; grind
    rcases hcpd with ⟨K, hK⟩
    exact even_of_odd_mul hcodd hK
  have h2p : 2 * (p / 2) = p := two_mul_half hp2
  have hr2 : 2 ∣ r := by
    refine ⟨(a / 2) * n - (x / 2) * p, ?_⟩
    have hae := haeven; have hxe := hxev; rw [hr]; grind
  have h2r : 2 * (r / 2) = r := two_mul_half hr2
  rcases even_or_odd q with ⟨q0, hq0⟩ | ⟨q0, hq0⟩
  · -- q even: v = u/2, w = 0
    have hqp : 2 ∣ q * p := ⟨q0 * p, by rw [hq0]; grind⟩
    have hn2 : 2 ∣ n := two_dvd_of_two_dvd_sq (by
      have h := Int.dvd_add heven hqp
      have heq : (n * n - q * p) + q * p = n * n := by grind
      rw [heq] at h; exact h)
    have h2n : 2 * (n / 2) = n := two_mul_half hn2
    have hv : InJbarSq (2 * b) a x ⟨r / 2, p / 2⟩ := by
      apply inJbarSq_of_doubled (m := n / 2) (qv := q0)
      · calc 2 * (r / 2 + x * (p / 2))
            = 2 * (r / 2) + x * (2 * (p / 2)) := by grind
          _ = r + x * p := by rw [h2r, h2p]
          _ = a * n := by omega
          _ = a * (2 * (n / 2)) := by rw [h2n]
          _ = 2 * (a * (n / 2)) := by grind
      · calc 2 * (2 * x * (r / 2) + (x * x - 2 * b) * (p / 2))
            = 2 * x * (2 * (r / 2)) + (x * x - 2 * b) * (2 * (p / 2)) := by grind
          _ = 2 * x * r + (x * x - 2 * b) * p := by rw [h2r, h2p]
          _ = a * a * q := hcong
          _ = a * a * (2 * q0) := by rw [hq0]
          _ = 2 * (a * a * q0) := by grind
    have hw : InJbarSq (2 * b) a x ⟨0, 0⟩ := by
      constructor
      · refine ⟨0, ?_⟩; grind
      · refine ⟨0, ?_⟩; grind
    refine ⟨⟨r / 2, p / 2⟩, ⟨0, 0⟩, hv, hw, ?_⟩
    have h2r' := h2r; have h2p' := h2p; z_ring
  · -- q odd: w = (x²-2b, -2x), v = (u - ωw)/2
    have hqodd : q = 2 * (q / 2) + 1 := by omega
    have hqp : 2 ∣ q * p := ⟨q * (p / 2), by have hp := h2p; grind⟩
    have hn2 : 2 ∣ n := two_dvd_of_two_dvd_sq (by
      have h := Int.dvd_add heven hqp
      have heq : (n * n - q * p) + q * p = n * n := by grind
      rw [heq] at h; exact h)
    have h2n : 2 * (n / 2) = n := two_mul_half hn2
    have hvr2 : 2 * ((r - 4 * b * x) / 2) = r - 4 * b * x := by
      apply two_mul_half
      refine ⟨r / 2 - 2 * b * x, ?_⟩
      have h := h2r; grind
    have hvi2 : 2 * ((p - x * x + 2 * b) / 2) = p - x * x + 2 * b := by
      apply two_mul_half
      refine ⟨p / 2 - 2 * (x / 2) * (x / 2) + b, ?_⟩
      have hp := h2p; have hx := hxform; grind
    have hcn : 2 * ((n - x * c) / 2) = n - x * c := by
      apply two_mul_half
      refine ⟨n / 2 - (x / 2) * c, ?_⟩
      have hn := h2n; have hx := hxev; grind
    have hqc : 2 * ((q - c * c) / 2) = q - c * c := by
      apply two_mul_half
      refine ⟨q / 2 - (2 * (c / 2) * (c / 2) + 2 * (c / 2)), ?_⟩
      have hc2 : c * c = 4 * (c / 2) * (c / 2) + 4 * (c / 2) + 1 := by
        have hc := hcodd; grind
      have hq := hqodd; grind
    have hv : InJbarSq (2 * b) a x
        ⟨(r - 4 * b * x) / 2, (p - x * x + 2 * b) / 2⟩ := by
      apply inJbarSq_of_doubled (m := (n - x * c) / 2) (qv := (q - c * c) / 2)
      · calc 2 * ((r - 4 * b * x) / 2 + x * ((p - x * x + 2 * b) / 2))
            = 2 * ((r - 4 * b * x) / 2)
                + x * (2 * ((p - x * x + 2 * b) / 2)) := by grind
          _ = (r - 4 * b * x) + x * (p - x * x + 2 * b) := by rw [hvr2, hvi2]
          _ = r + x * p - x * (x * x + 2 * b) := by grind
          _ = a * n - x * (a * c) := by rw [hr, hxB]; grind
          _ = a * (n - x * c) := by grind
          _ = a * (2 * ((n - x * c) / 2)) := by rw [hcn]
          _ = 2 * (a * ((n - x * c) / 2)) := by grind
      · calc 2 * (2 * x * ((r - 4 * b * x) / 2)
              + (x * x - 2 * b) * ((p - x * x + 2 * b) / 2))
            = 2 * x * (2 * ((r - 4 * b * x) / 2))
                + (x * x - 2 * b) * (2 * ((p - x * x + 2 * b) / 2)) := by grind
          _ = 2 * x * (r - 4 * b * x) + (x * x - 2 * b) * (p - x * x + 2 * b) := by
              rw [hvr2, hvi2]
          _ = (2 * x * r + (x * x - 2 * b) * p)
                - (x * x + 2 * b) * (x * x + 2 * b) := by grind
          _ = a * a * q - (a * c) * (a * c) := by rw [hcong, hxB]
          _ = a * a * (q - c * c) := by grind
          _ = a * a * (2 * ((q - c * c) / 2)) := by rw [hqc]
          _ = 2 * (a * a * ((q - c * c) / 2)) := by grind
    have hw : InJbarSq (2 * b) a x ⟨x * x - 2 * b, -2 * x⟩ := by
      constructor
      · refine ⟨-c, ?_⟩
        have h1 : x * x - 2 * b + x * (-2 * x) = -(x * x + 2 * b) := by grind
        rw [h1, hxB]; grind
      · refine ⟨0, ?_⟩
        grind
    refine ⟨⟨(r - 4 * b * x) / 2, (p - x * x + 2 * b) / 2⟩,
      ⟨x * x - 2 * b, -2 * x⟩, hv, hw, ?_⟩
    have hvr := hvr2; have hvi := hvi2
    z_ring

theorem inJbarSq_even_norm_imp {b a x c : Int}
    (hbodd : b = 2 * (b / 2) + 1)
    (ha1 : 1 ≤ a)
    (hdisc : a * c - x * x = 2 * b)
    {u : QElem (2 * b)} (hu : InJbarSq (2 * b) a x u)
    (h2 : 2 ∣ norm u / (a * a)) :
    InIJbarSq (2 * b) 2 a x u := by
  rcases even_or_odd a with ⟨a0, ha0⟩ | ⟨a0, ha0⟩
  · have haeven : a = 2 * (a / 2) := by omega
    exact inJbarSq_even_norm_imp_a_even hbodd ha1 haeven hdisc hu h2
  · have haodd : a = 2 * (a / 2) + 1 := by omega
    exact inJbarSq_even_norm_imp_a_odd haodd hdisc hu h2

/-- Lemma 16.3 (`\label{V:parity}`): for `d = 2`, `b` odd squarefree and any reduced
parameter `(a, x, c)` of discriminant `2b` (so `J = Z a + Z(x+ω)`),
`u ∈ I·J̄² ↔ u ∈ J̄² ∧ 2 ∣ N(u)/a²`. -/
theorem step2_I_Jbar2_iff_even_norm {b a x c : Int}
    (hp : ReducedQuadParam (2 * b) a x c)
    (hbodd : b = 2 * (b / 2) + 1)
    (u : QElem (2 * b)) :
    InIJbarSq (2 * b) 2 a x u ↔ InJbarSq (2 * b) a x u ∧ 2 ∣ norm u / (a * a) := by
  constructor
  · intro hu
    exact inIJbarSq_imp_even_norm hp hu
  · intro hu
    rcases hp with ⟨ha1, _, _, _, hdisc, _⟩
    exact inJbarSq_even_norm_imp hbodd ha1 hdisc hu.1 hu.2

end TwoLatticeIdealDescent

/-! ## Axiom audit -/

#print axioms TwoLatticeIdealDescent.QElem.norm_mul
#print axioms TwoLatticeIdealDescent.reduced_param_bound
#print axioms TwoLatticeIdealDescent.ideal_of_reduced_param
#print axioms TwoLatticeIdealDescent.idealLatticeOfReduced_index
#print axioms TwoLatticeIdealDescent.qL_idealLatticeOfReduced
#print axioms TwoLatticeIdealDescent.min_factor_fifth_root_bound
#print axioms TwoLatticeIdealDescent.inIJbarSq_imp_even_norm
#print axioms TwoLatticeIdealDescent.inJbarSq_even_norm_imp_a_odd
#print axioms TwoLatticeIdealDescent.inJbarSq_even_norm_imp_a_even
#print axioms TwoLatticeIdealDescent.inJbarSq_even_norm_imp
#print axioms TwoLatticeIdealDescent.step2_I_Jbar2_iff_even_norm
