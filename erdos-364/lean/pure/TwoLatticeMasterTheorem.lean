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

/-! ## Ideal product lemmas: the full product `J * J̄ = a * O`

The weak form `ideal_of_reduced_param` above only says that every product `z * w`
with `z ∈ J`, `w ∈ J̄` is divisible by `a`, and exhibits three products witnessing `a`.
Below we prove the full product statement: the `Z`-span of the four products
`a²`, `a * (x - ω)`, `(x + ω) * a`, `(x + ω) * (x - ω)` is exactly `a * O`
(the set of `z` with both coordinates divisible by `a`). -/

/-- Divisibility of both coordinates by `a` is preserved by `smul` and addition. -/
theorem intDvd_zero {a : Int} {B : Int} : IntDvd (B := B) a 0 := by
  rw [intDvd_iff_exists_smul]
  exact ⟨0, by z_ring⟩

theorem intDvd_smul {a k : Int} {B : Int} {z : QElem B} (h : IntDvd a z) :
    IntDvd a (smul k z) := by
  rcases h with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  exact ⟨⟨k * p, by dsimp [smul]; rw [hp]; grind⟩, ⟨k * q, by dsimp [smul]; rw [hq]; grind⟩⟩

theorem intDvd_add {a : Int} {B : Int} {z w : QElem B} (hz : IntDvd a z) (hw : IntDvd a w) :
    IntDvd a (z + w) := by
  rcases hz with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  rcases hw with ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
  exact ⟨⟨p + r, by show z.re + w.re = a * (p + r); rw [hp, hr]; grind⟩,
    ⟨q + s, by show z.im + w.im = a * (q + s); rw [hq, hs]; grind⟩⟩

/-- `z` lies in the `Z`-span of four explicit elements. -/
def InSpan4 {B : Int} (g0 g1 g2 g3 : QElem B) (z : QElem B) : Prop :=
  ∃ c0 c1 c2 c3 : Int, z = smul c0 g0 + smul c1 g1 + smul c2 g2 + smul c3 g3

theorem inSpan4_zero {B : Int} (g0 g1 g2 g3 : QElem B) : InSpan4 g0 g1 g2 g3 0 :=
  ⟨0, 0, 0, 0, by z_ring⟩

theorem inSpan4_smul {B : Int} {g0 g1 g2 g3 z : QElem B} (k : Int)
    (h : InSpan4 g0 g1 g2 g3 z) : InSpan4 g0 g1 g2 g3 (smul k z) := by
  rcases h with ⟨c0, c1, c2, c3, rfl⟩
  refine ⟨k * c0, k * c1, k * c2, k * c3, ?_⟩
  z_ring

theorem inSpan4_add {B : Int} {g0 g1 g2 g3 z w : QElem B}
    (hz : InSpan4 g0 g1 g2 g3 z) (hw : InSpan4 g0 g1 g2 g3 w) :
    InSpan4 g0 g1 g2 g3 (z + w) := by
  rcases hz with ⟨c0, c1, c2, c3, rfl⟩
  rcases hw with ⟨d0, d1, d2, d3, rfl⟩
  refine ⟨c0 + d0, c1 + d1, c2 + d2, c3 + d3, ?_⟩
  z_ring

theorem inSpan4_neg {B : Int} {g0 g1 g2 g3 z : QElem B}
    (h : InSpan4 g0 g1 g2 g3 z) : InSpan4 g0 g1 g2 g3 (-z) := by
  rcases h with ⟨c0, c1, c2, c3, rfl⟩
  refine ⟨-c0, -c1, -c2, -c3, ?_⟩
  z_ring

theorem inSpan4_sub {B : Int} {g0 g1 g2 g3 z w : QElem B}
    (hz : InSpan4 g0 g1 g2 g3 z) (hw : InSpan4 g0 g1 g2 g3 w) :
    InSpan4 g0 g1 g2 g3 (z - w) := by
  have := inSpan4_add hz (inSpan4_neg hw)
  rwa [sub_eq_add_neg]

theorem inSpan4_mem0 {B : Int} (g0 g1 g2 g3 : QElem B) : InSpan4 g0 g1 g2 g3 g0 :=
  ⟨1, 0, 0, 0, by z_ring⟩

theorem inSpan4_mem1 {B : Int} (g0 g1 g2 g3 : QElem B) : InSpan4 g0 g1 g2 g3 g1 :=
  ⟨0, 1, 0, 0, by z_ring⟩

theorem inSpan4_mem2 {B : Int} (g0 g1 g2 g3 : QElem B) : InSpan4 g0 g1 g2 g3 g2 :=
  ⟨0, 0, 1, 0, by z_ring⟩

theorem inSpan4_mem3 {B : Int} (g0 g1 g2 g3 : QElem B) : InSpan4 g0 g1 g2 g3 g3 :=
  ⟨0, 0, 0, 1, by z_ring⟩

theorem inSpan4_intDvd {a : Int} {B : Int} {g0 g1 g2 g3 z : QElem B}
    (h0 : IntDvd a g0) (h1 : IntDvd a g1) (h2 : IntDvd a g2) (h3 : IntDvd a g3)
    (hz : InSpan4 g0 g1 g2 g3 z) : IntDvd a z := by
  rcases hz with ⟨c0, c1, c2, c3, rfl⟩
  exact intDvd_add (intDvd_add (intDvd_add (intDvd_smul h0) (intDvd_smul h1))
    (intDvd_smul h2)) (intDvd_smul h3)

/-- `unitG x = x + ω` and `unitGbar x = x - ω`, the two generators of `J` and `J̄`. -/
def unitG (B x : Int) : QElem B := ⟨x, 1⟩

def unitGbar (B x : Int) : QElem B := ⟨x, -1⟩

/-- The `Z`-span of the four products `a²`, `a·(x-ω)`, `(x+ω)·a`, `(x+ω)·(x-ω)`. -/
def InJJbarSpan (B a x : Int) (z : QElem B) : Prop :=
  InSpan4 (ofInt (a * a)) (mul (ofInt a) (unitGbar B x))
    (mul (unitG B x) (ofInt a)) (mul (unitG B x) (unitGbar B x)) z

/-- Full product form of Lemma 16.2's converse for **any** primitive parameter
`(a, x, c)` with `a c - x² = B`: `J * J̄ = a * O` as subsets of `O`. -/
theorem ideal_product_full {B a x c : Int} (hdisc : x * x + B = a * c)
    (hgcd : ∀ g : Int, g ∣ a → g ∣ 2 * x → g ∣ c → g = 1 ∨ g = -1) :
    ∀ z : QElem B, InJJbarSpan B a x z ↔ IntDvd a z := by
  intro z
  constructor
  · intro hz
    refine inSpan4_intDvd ?_ ?_ ?_ ?_ hz
    · -- a²
      exact ⟨⟨a, rfl⟩, ⟨0, by simp [ofInt]⟩⟩
    · -- a * (x - ω) = (a x, -a)
      refine ⟨⟨x, ?_⟩, ⟨-1, ?_⟩⟩
      · dsimp [mul, ofInt, unitGbar]; grind
      · dsimp [mul, ofInt, unitGbar]; grind
    · -- (x + ω) * a = (a x, a)
      refine ⟨⟨x, ?_⟩, ⟨1, ?_⟩⟩
      · dsimp [mul, ofInt, unitG]; grind
      · dsimp [mul, ofInt, unitG]; grind
    · -- (x + ω)(x - ω) = (x² + B, 0) = (a c, 0)
      refine ⟨⟨c, ?_⟩, ⟨0, ?_⟩⟩
      · dsimp [mul, unitG, unitGbar]; grind
      · dsimp [mul, unitG, unitGbar]; grind
  · intro hz
    rcases hz with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    have hbez := three_bezout (a := a) (b := 2 * x) (c := c) hgcd
    obtain ⟨u, v, w, hcomb⟩ := hbez
    let G0 : QElem B := ofInt (a * a)
    let G1 : QElem B := mul (ofInt a) (unitGbar B x)
    let G2 : QElem B := mul (unitG B x) (ofInt a)
    let G3 : QElem B := mul (unitG B x) (unitGbar B x)
    have hspan_a : InSpan4 G0 G1 G2 G3 (ofInt a) := by
      refine ⟨u, v, v, w, ?_⟩
      dsimp only [G0, G1, G2, G3, unitG, unitGbar]
      z_ring
    -- aω = (0, a) = G2 - x·(a, 0)
    have hzero_a : InSpan4 G0 G1 G2 G3 (⟨0, a⟩ : QElem B) := by
      have hsub := inSpan4_sub (inSpan4_mem2 G0 G1 G2 G3) (inSpan4_smul x hspan_a)
      have heq : G2 - smul x (ofInt a) = (⟨0, a⟩ : QElem B) := by
        dsimp only [G2, unitG, ofInt]
        z_ring
      rwa [heq] at hsub
    have hzform : z = smul p (ofInt a) + smul q (⟨0, a⟩ : QElem B) := by
      apply QElem.ext
      · show z.re = p * a + q * 0
        rw [hp]; grind
      · show z.im = p * 0 + q * a
        rw [hq]; grind
    have hres : InSpan4 G0 G1 G2 G3 z := by
      rw [hzform]
      exact inSpan4_add (inSpan4_smul p hspan_a) (inSpan4_smul q hzero_a)
    exact hres

theorem ideal_of_reduced_param_full {B a x c : Int} (h : ReducedQuadParam B a x c) :
    ∀ z : QElem B, InJJbarSpan B a x z ↔ IntDvd a z := by
  have hdisc : x * x + B = a * c := by have := h.2.2.2.2.1; omega
  exact ideal_product_full hdisc h.2.2.2.2.2


def Squarefree (b : Int) : Prop := ∀ g : Int, g * g ∣ b → g = 1 ∨ g = -1

theorem coprime_sq_left {a b : Int} (h : Coprime a b) : Coprime (a * a) b := by
  intro g hg1 hg2
  rcases hg1 with ⟨k1, hk1⟩
  rcases hg2 with ⟨k2, hk2⟩
  rcases coprime_bezout h with ⟨u, v, huv⟩
  apply int_dvd_one
  refine ⟨u * u * k1 + k2 * (2 * u * v * a + v * v * b), ?_⟩
  grind

theorem coprime_sq_right {a b : Int} (h : Coprime a b) : Coprime a (b * b) :=
  coprime_symm (coprime_sq_left (coprime_symm h))

theorem exists_x0 {d b h M : Int} (hd : d = 1 ∨ d = 2) (_hb : 0 < b)
    (hM : M = b * h * h + d) (hModd : ¬ (2 : Int) ∣ M) (hcop : Coprime h M) :
    ∃ x0 : Int, M ∣ h * x0 - d ∧ M ∣ x0 * x0 + d * b ∧
      (∀ g : Int, g ∣ x0 → g ∣ M → g = 1 ∨ g = -1) ∧
      (∀ g : Int, g ∣ 2 * x0 → g ∣ M → g = 1 ∨ g = -1) ∧
      (d = 1 ∨ d = 2) ∧ (d = 2 → 2 ∣ x0) := by
  rcases coprime_bezout hcop with ⟨u, v, huv⟩
  let x0 : Int := u * d
  have hx : h * x0 = d - d * v * M := by
    dsimp [x0]
    grind
  have hx1 : M ∣ h * x0 - d := ⟨-(d * v), by grind⟩
  have hx2 : M ∣ x0 * x0 + d * b := by
    have hkey : h * h * (x0 * x0 + d * b) = M * (d - 2 * d * d * v + d * d * v * v * M) := by
      grind
    have hcop2 : Coprime M (h * h) := coprime_symm (coprime_sq_left hcop)
    have hmul : M ∣ (x0 * x0 + d * b) * (h * h) := by
      refine ⟨d - 2 * d * d * v + d * d * v * v * M, ?_⟩
      rw [Int.mul_comm (x0 * x0 + d * b)]
      exact hkey
    exact dvd_of_dvd_mul_coprime (d := M) (p := x0 * x0 + d * b) (c := h * h) hmul hcop2
  have hgx0 : ∀ g : Int, g ∣ x0 → g ∣ M → g = 1 ∨ g = -1 := by
    intro g hgx hgM
    have hg_d : g ∣ d := by
      rcases hgx with ⟨k, hk⟩
      rcases hgM with ⟨l, hl⟩
      refine ⟨h * k + d * v * l, ?_⟩
      grind
    rcases hd with rfl | rfl
    · exact int_dvd_one hg_d
    · rcases int_dvd_two hg_d with h1 | h1 | h2 | h2
      · left; exact h1
      · right; exact h1
      · exfalso; apply hModd; rw [← h2]; exact hgM
      · exfalso; apply hModd; have hgM' : (-2 : Int) ∣ M := by rw [h2] at hgM; exact hgM
        exact Int.neg_dvd.mp hgM'
  have hg2x0 : ∀ g : Int, g ∣ 2 * x0 → g ∣ M → g = 1 ∨ g = -1 := by
    intro g hg2x hgM
    have hgodd : ¬ (2 : Int) ∣ g := by
      intro h2g
      exact hModd (Int.dvd_trans h2g hgM)
    have hcopg2 : Coprime g 2 := coprime_two_of_not_dvd_two hgodd
    have hgx : g ∣ x0 := by
      apply dvd_of_dvd_mul_coprime (d := g) (p := x0) (c := 2) _ hcopg2
      rw [Int.mul_comm]
      exact hg2x
    exact hgx0 g hgx hgM
  have hx0even : d = 2 → (2 : Int) ∣ x0 := by
    intro hd2
    refine ⟨u, ?_⟩
    dsimp [x0]
    rw [hd2]
    grind
  exact ⟨x0, hx1, hx2, hgx0, hg2x0, hd, hx0even⟩

theorem squarefree_of_sq_dvd_mul {b d g : Int} (hsq : Squarefree b) (hd : d = 1 ∨ d = 2)
    (hgodd : ¬ (2 : Int) ∣ g) (h : g * g ∣ d * b) : g = 1 ∨ g = -1 := by
  rcases hd with rfl | rfl
  · exact hsq g (by simpa using h)
  · have hgodd2 : ¬ (2 : Int) ∣ g * g := by
      intro h2
      exact hgodd (two_dvd_of_two_dvd_sq h2)
    have hcop : Coprime (g * g) 2 := coprime_two_of_not_dvd_two hgodd2
    have hb : g * g ∣ b := by
      apply dvd_of_dvd_mul_coprime (d := g * g) (p := b) (c := 2) _ hcop
      rw [Int.mul_comm b 2]
      exact h
    exact hsq g hb



/-- `t` lies in the `Z`-span of the four triple products generating `J^3`,
where `J = Z a + Z(x + ω)`. -/
def InJcube (B a x : Int) (t : QElem B) : Prop :=
  InSpan4 (ofInt (a * a * a)) (mul (ofInt (a * a)) (unitG B x))
    (mul (ofInt a) (mul (unitG B x) (unitG B x)))
    (mul (mul (unitG B x) (unitG B x)) (unitG B x)) t

/-- `z` lies in the `Z`-span of the four triple products generating `Lbar^3`,
where `Lbar = Z w + Z(x0 - ω)`. -/
def InLbarCube (B w x0 : Int) (z : QElem B) : Prop :=
  InSpan4 (ofInt (w * w * w)) (mul (ofInt (w * w)) (unitGbar B x0))
    (mul (ofInt w) (mul (unitGbar B x0) (unitGbar B x0)))
    (mul (mul (unitGbar B x0) (unitGbar B x0)) (unitGbar B x0)) z

/-- `z` lies in the `Z`-span of the four triple products generating `L^3`,
where `L = Z w + Z(x0 + ω)`. -/
def InLcube (B w x0 : Int) (z : QElem B) : Prop :=
  InSpan4 (ofInt (w * w * w)) (mul (ofInt (w * w)) (unitG B x0))
    (mul (ofInt w) (mul (unitG B x0) (unitG B x0)))
    (mul (mul (unitG B x0) (unitG B x0)) (unitG B x0)) z

/-- If `J * Jbar = aO` for `J = Z a + Z(x + ω)`, then `a, 2x, c` have no
common divisor: the integer span of the four additive generators of
`J Jbar / a` contains `1`, so `1 = p a + 2 q x + s c`. -/
theorem gcd_of_JJbar_eq {B a x c : Int} (hdisc : x * x + B = a * c) (ha : a ≠ 0)
    (h : ∀ z : QElem B, InJJbarSpan B a x z ↔ IntDvd a z) :
    ∀ g : Int, g ∣ a → g ∣ 2 * x → g ∣ c → g = 1 ∨ g = -1 := by
  intro g hga hg2x hgc
  have haO : IntDvd (B := B) a (ofInt a) := by
    refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩⟩
    · simp [ofInt]
    · simp [ofInt]
  have hspan : InJJbarSpan B a x (ofInt a) := (h (ofInt a)).mpr haO
  rcases hspan with ⟨c0, c1, c2, c3, hc⟩
  have hre : a = c0 * (a * a) + c1 * (a * x) + c2 * (x * a) + c3 * (x * x + B) := by
    have h := congrArg QElem.re hc
    simp only [ofInt, unitG, unitGbar, add, mul, smul, HAdd.hAdd, Add.add] at h
    grind
  have him : c1 * (-a) + c2 * a = 0 := by
    have h := congrArg QElem.im hc
    simp only [ofInt, unitG, unitGbar, add, mul, smul, HAdd.hAdd, Add.add] at h
    grind
  have hc12 : c2 = c1 := by
    have h2 : a * (c2 - c1) = 0 := by grind
    have h3 : a * (c2 - c1) = a * 0 := by rw [h2]; grind
    have h4 := Int.eq_of_mul_eq_mul_left ha h3
    omega
  have hone : 1 = c0 * a + 2 * c1 * x + c3 * c := by
    have h1 : a = a * (c0 * a + 2 * c1 * x + c3 * c) := by
      rw [hre, hc12]; grind
    have h2 : a * 1 = a * (c0 * a + 2 * c1 * x + c3 * c) := by
      rw [Int.mul_one]; exact h1
    exact Int.eq_of_mul_eq_mul_left ha h2
  rcases hga with ⟨ka, hka⟩
  rcases hg2x with ⟨k2, hk2⟩
  rcases hgc with ⟨kc, hkc⟩
  have hg1 : g ∣ 1 := by
    rw [hone]
    refine ⟨c0 * ka + c1 * k2 + c3 * kc, ?_⟩
    have h2x : 2 * c1 * x = c1 * (2 * x) := by grind
    rw [h2x, hk2, hka, hkc]
    grind
  exact int_dvd_one hg1

theorem int_shift_helper (x0 w u v h : Int) (huv : u * (2 * x0) + v * w = 1) :
    2 * x0 * (h * u) = h - w * (h * v) := by
  have h1 : u * (2 * x0) = 1 - v * w := by omega
  calc
    2 * x0 * (h * u) = h * (u * (2 * x0)) := by ac_rfl
    _ = h * (1 - v * w) := by rw [h1]
    _ = h - h * (v * w) := by rw [Int.mul_sub, Int.mul_one]
    _ = h - w * (h * v) := by ac_rfl

/-- `beta_mem_L2`, d=1 branch: with w = D E and e = x0 + ω, `beta = ⟨1,h⟩` lies in
`L² = Z w² + Z(w e) + Z e²`. -/
theorem beta_mem_L2_d1 {b h M D E w x0 c k : Int}
    (hD : 0 < D) (hE : 0 < E)
    (hM : M = b * h * h + 1) (hDE : M = D * D * (E * E * E))
    (hw : w = D * E)
    (hx : h * x0 = 1 + k * M)
    (hc : x0 * x0 + b = w * c)
    (hModd : ¬ (2 : Int) ∣ M) :
    ∃ A B C : Int, (⟨1, h⟩ : QElem b) =
      smul A (ofInt w * ofInt w) + smul B (ofInt w * unitG b x0) +
        smul C (unitG b x0 * unitG b x0) := by
  have hwne : w ≠ 0 := by
    have hwpos : 0 < w := by rw [hw]; exact Int.mul_pos hD hE
    omega
  have hwM : w ∣ M := by
    rw [hw, hDE]
    exact ⟨D * E * E, by grind⟩
  have hw2M : w * w ∣ M := by
    rw [hw, hDE]
    exact ⟨E, by grind⟩
  have hcop_wh : Coprime w h := by
    intro g hgw hgh
    have hgM : g ∣ M := Int.dvd_trans hgw hwM
    have h1 : g ∣ h * x0 := Int.dvd_mul_of_dvd_left (c := x0) hgh
    have h2 : g ∣ k * M := Int.dvd_mul_of_dvd_right (b := k) hgM
    have h3 : g ∣ h * x0 - k * M := Int.dvd_sub h1 h2
    rw [hx] at h3
    have h4 : 1 + k * M - k * M = 1 := by omega
    rw [h4] at h3
    exact int_dvd_one h3
  have hcop2 : Coprime (2 * x0) w := by
    intro g hg2 hgw
    have hgM : g ∣ M := Int.dvd_trans hgw hwM
    have hgodd : ¬ (2 : Int) ∣ g := by
      intro h2
      exact hModd (Int.dvd_trans h2 hgM)
    have hcopg2 : Coprime g 2 := coprime_two_of_not_dvd_two hgodd
    have hgx : g ∣ x0 := by
      apply dvd_of_dvd_mul_coprime (d := g) (p := x0) (c := 2) _ hcopg2
      rw [Int.mul_comm]
      exact hg2
    have h1 : g ∣ h * x0 := Int.dvd_mul_of_dvd_right (b := h) hgx
    have h2 : g ∣ k * M := Int.dvd_mul_of_dvd_right (b := k) hgM
    have h3 : g ∣ h * x0 - k * M := Int.dvd_sub h1 h2
    rw [hx] at h3
    have h4 : 1 + k * M - k * M = 1 := by omega
    rw [h4] at h3
    exact int_dvd_one h3
  obtain ⟨u, v, huv⟩ := coprime_bezout hcop2
  let C : Int := h * u
  let B : Int := h * v
  have hBC : 2 * x0 * C = h - w * B := by
    dsimp only [C, B]
    exact int_shift_helper x0 w u v h huv
  have hcop_w2_h2 : Coprime (w * w) (h * h) :=
    coprime_sq_left (coprime_sq_right hcop_wh)
  have hkey : h * h * (x0 * x0 + b) = M * (2 * k + k * k * M + 1) := by
    have h1 : h * h * (x0 * x0 + b) = (h * x0) * (h * x0) + h * h * b := by grind
    rw [h1, hx, hM]
    grind
  have hw2dvd : w * w ∣ x0 * x0 + b := by
    have h1 : w * w ∣ h * h * (x0 * x0 + b) := by
      rw [hkey]
      rcases hw2M with ⟨q, hq⟩
      refine ⟨q * (2 * k + k * k * M + 1), ?_⟩
      rw [hq]
      grind
    have h2 : w * w ∣ (x0 * x0 + b) * (h * h) := by
      rw [Int.mul_comm (x0 * x0 + b) (h * h)]
      exact h1
    exact dvd_of_dvd_mul_coprime (d := w * w) (p := x0 * x0 + b) (c := h * h) h2 hcop_w2_h2
  obtain ⟨q, hq⟩ := hw2dvd
  have hcw : c = w * q := by
    have h1 : w * c = w * (w * q) := by
      rw [← hc, hq]
      grind
    exact Int.eq_of_mul_eq_mul_left hwne h1
  let A : Int := C * q - k * E
  have hA : A * w = C * c - k * D * E * E := by
    dsimp only [A]
    rw [hcw, hw]
    grind
  have hBw : B * w = h - 2 * x0 * C := by
    have h := hBC
    rw [Int.mul_comm w B] at h
    omega
  refine ⟨A, B, C, ?_⟩
  apply QElem.ext
  · -- real part
    symm
    dsimp only [smul, ofInt, unitG, add, mul, HMul.hMul, Mul.mul, HAdd.hAdd, Add.add]
    change A * (w * w - (b * 0) * 0) + B * (w * x0 - (b * 0) * 1) + C * (x0 * x0 - (b * 1) * 1) = 1
    simp only [Int.mul_zero, Int.mul_one, Int.sub_zero]
    rw [← Int.mul_assoc A w w, ← Int.mul_assoc B w x0, hA, hBw]
    have hx2 : x0 * x0 = w * c - b := by omega
    have hx2' : 2 * x0 * C * x0 = 2 * C * (x0 * x0) := by ac_rfl
    rw [Int.sub_mul, Int.sub_mul]
    rw [hx2', hx2]
    rw [Int.mul_sub]
    rw [Int.mul_assoc C c w, Int.mul_comm c w]
    have hK : k * D * E * E * w = k * M := by
      rw [hDE, hw]; ac_rfl
    rw [hK]
    have h2a : 2 * C * (w * c) = 2 * (C * (w * c)) := by ac_rfl
    have h2b : 2 * C * b = 2 * (C * b) := by ac_rfl
    rw [h2a, h2b, Int.mul_sub, Int.mul_sub]
    omega
  · -- imaginary part
    symm
    dsimp only [smul, ofInt, unitG, add, mul, HMul.hMul, Mul.mul, HAdd.hAdd, Add.add]
    change A * ((w * 0) + 0 * w) + B * ((w * 1) + 0 * x0) + C * ((x0 * 1) + 1 * x0) = h
    simp only [Int.mul_zero, Int.zero_mul, Int.mul_one, Int.zero_add, Int.add_zero, Int.one_mul]
    have hwx : x0 + x0 = 2 * x0 := by omega
    rw [hwx, Int.mul_comm C (2 * x0), hBw]
    omega

end TwoLatticeIdealDescent


namespace TwoLatticeIdealDescent
open QElem

theorem beta_mem_L2_d2_real_aux
    (b h M w0 E c r C Bq C1 q kp A : Int)
    (hBq : w0 * Bq = h - 4 * r * C1)
    (hcq : c = w0 * q)
    (h2r2b : 2 * r * r + b = w0 * c)
    (hrx : h * r = 1 + kp * M)
    (hM : M = w0 * w0 * E)
    (hA : A = C1 * q - kp * E)
    (hC : C = 2 * C1) :
    A * (2 * w0) * (2 * w0) + Bq * (2 * w0) * (2 * r) +
      C * ((2 * r) * (2 * r) - 2 * b) = 4 := by
  have hA' : A * (2 * w0) * (2 * w0) = 4 * C1 * (w0 * c) - 4 * kp * M := by
    have e : A * (2 * w0) * (2 * w0) = 4 * (w0 * w0 * A) := by
      have h4 : (4 : Int) = 2 * 2 := by decide
      rw [h4]; ac_rfl
    rw [e, hA, Int.mul_sub, Int.mul_sub]
    have e1 : 4 * (w0 * w0 * (C1 * q)) = 4 * C1 * (w0 * c) := by rw [hcq]; ac_rfl
    have e2 : 4 * (w0 * w0 * (kp * E)) = 4 * kp * M := by rw [hM]; ac_rfl
    rw [e1, e2]
  have hB' : Bq * (2 * w0) * (2 * r) = 4 * r * h - 16 * r * r * C1 := by
    have e : Bq * (2 * w0) * (2 * r) = 4 * r * (w0 * Bq) := by
      have h4 : (4 : Int) = 2 * 2 := by decide
      rw [h4]; ac_rfl
    rw [e, hBq, Int.mul_sub]
    have e2 : 4 * r * (4 * r * C1) = 16 * r * r * C1 := by
      have h16 : (16 : Int) = 4 * 4 := by decide
      rw [h16]; ac_rfl
    rw [e2]
  have hC' : C * ((2 * r) * (2 * r) - 2 * b) = 8 * C1 * r * r - 4 * C1 * b := by
    rw [hC, Int.mul_sub]
    have e1 : (2 * C1) * ((2 * r) * (2 * r)) = 8 * C1 * r * r := by
      have h8 : (8 : Int) = 2 * 2 * 2 := by decide
      rw [h8]; ac_rfl
    have e2 : (2 * C1) * (2 * b) = 4 * C1 * b := by
      have h4 : (4 : Int) = 2 * 2 := by decide
      rw [h4]; ac_rfl
    rw [e1, e2]
  rw [hA', hB', hC']
  have hsum : 4 * C1 * (w0 * c) - 16 * r * r * C1 + 8 * C1 * r * r - 4 * C1 * b = 0 := by
    have hb : 4 * C1 * (w0 * c) = 4 * C1 * (2 * r * r + b) := by rw [← h2r2b]
    rw [hb, Int.mul_add]
    have e1 : 4 * C1 * (2 * r * r) = 8 * (C1 * r * r) := by
      have h4 : (4 : Int) = 2 * 2 := by decide
      have h8 : (8 : Int) = 2 * 2 * 2 := by decide
      rw [h4, h8]; ac_rfl
    have e2 : 16 * r * r * C1 = 16 * (C1 * r * r) := by ac_rfl
    have e3 : 8 * C1 * r * r = 8 * (C1 * r * r) := by ac_rfl
    have e4 : 4 * C1 * b = 4 * (C1 * b) := by ac_rfl
    rw [e1, e2, e3, e4]
    omega
  have hrh : 4 * r * h = 4 + 4 * kp * M := by
    have e : 4 * r * h = 4 * (h * r) := by ac_rfl
    rw [e, hrx, Int.mul_add, Int.mul_one]
    have e2 : 4 * (kp * M) = 4 * kp * M := by ac_rfl
    rw [e2]
  have hrearr : 4 * C1 * (w0 * c) - 4 * kp * M + (4 * r * h - 16 * r * r * C1) +
      (8 * C1 * r * r - 4 * C1 * b) =
      (4 * C1 * (w0 * c) - 16 * r * r * C1 + 8 * C1 * r * r - 4 * C1 * b) +
        (4 * r * h - 4 * kp * M) := by omega
  rw [hrearr, hsum, hrh]
  omega


/-- `beta_mem_L2`, d=2 branch: with `w = 2 D E` and `e = x0 + ω`, `beta = ⟨4,2h⟩` lies in
`L² = Z w² + Z(w e) + Z e²`. -/
theorem beta_mem_L2_d2 {b h M D E w x0 c k : Int}
    (hD : 0 < D) (hE : 0 < E)
    (hM : M = b * h * h + 2) (hDE : M = D * D * (E * E * E))
    (hw : w = 2 * D * E)
    (hx : h * x0 = 2 + k * M)
    (hc : x0 * x0 + 2 * b = w * c)
    (hx0even : (2 : Int) ∣ x0)
    (hModd : ¬ (2 : Int) ∣ M)
    (hcop : Coprime h M) (hk : (2 : Int) ∣ k) :
    ∃ A Bq C : Int, (⟨4, 2 * h⟩ : QElem (2 * b)) =
      smul A (ofInt w * ofInt w) + smul Bq (ofInt w * unitG (2 * b) x0) +
        smul C (unitG (2 * b) x0 * unitG (2 * b) x0) := by
  let w0 : Int := D * E
  have hw0pos : 0 < w0 := by dsimp only [w0]; exact Int.mul_pos hD hE
  have hw0ne : w0 ≠ 0 := by omega
  have hw' : w = 2 * w0 := by dsimp only [w0]; rw [hw]; ac_rfl
  have hDE' : M = w0 * w0 * E := by dsimp only [w0]; rw [hDE]; ac_rfl
  have hw0M : w0 ∣ M := ⟨w0 * E, by rw [hDE']; ac_rfl⟩
  have hw0sqM : w0 * w0 ∣ M := ⟨E, hDE'⟩
  have hcop_h_w0 : Coprime h w0 := coprime_of_dvd_right hcop hw0M
  have hw0odd : ¬ (2 : Int) ∣ w0 := by
    intro h2
    have h2sq : (2 : Int) ∣ w0 * w0 := Int.dvd_trans h2 ⟨w0, by ac_rfl⟩
    exact hModd (Int.dvd_trans h2sq hw0sqM)
  rcases hx0even with ⟨r, hr⟩
  rcases hk with ⟨kp, hkp⟩
  have hrx : h * r = 1 + kp * M := by
    have hx' : 2 * (h * r) = 2 + 2 * (kp * M) := by
      rw [hr, hkp] at hx
      calc 2 * (h * r) = h * (2 * r) := by ac_rfl
        _ = 2 + (2 * kp) * M := hx
        _ = 2 + 2 * (kp * M) := by ac_rfl
    have hx2 : 2 * (h * r) = 2 * (1 + kp * M) := by
      rw [hx', Int.mul_add, Int.mul_one]
    exact Int.eq_of_mul_eq_mul_left (by omega) hx2
  have hbM : h * h * b = M - 2 := by
    rw [hM]
    have e : h * h * b = b * h * h := by ac_rfl
    omega
  have hnum : h * h * (2 * r * r + b) = M * (4 * kp + 2 * kp * kp * M + 1) := by
    have h1 : h * h * (2 * r * r + b) = 2 * (h * r) * (h * r) + h * h * b := by
      rw [Int.mul_add]; ac_rfl
    rw [h1, hrx, hbM]
    grind
  have hMdiv : M ∣ h * h * (2 * r * r + b) := ⟨4 * kp + 2 * kp * kp * M + 1, hnum⟩
  have hw0sq_hh : w0 * w0 ∣ h * h * (2 * r * r + b) := Int.dvd_trans hw0sqM hMdiv
  have hcop_w0sq_hh2 : Coprime (w0 * w0) (h * h) := by
    have h1 : Coprime (h * h) w0 := coprime_sq_left hcop_h_w0
    have h2 : Coprime w0 (h * h) := coprime_symm h1
    exact coprime_sq_left h2
  have h2r2b_div : w0 * w0 ∣ 2 * r * r + b := by
    have h1 : w0 * w0 ∣ (2 * r * r + b) * (h * h) := by
      rw [Int.mul_comm (2 * r * r + b) (h * h)]
      exact hw0sq_hh
    exact dvd_of_dvd_mul_coprime (d := w0 * w0) (p := 2 * r * r + b) (c := h * h) h1 hcop_w0sq_hh2
  obtain ⟨q0, hq0⟩ := h2r2b_div
  have h2r2b : 2 * r * r + b = w0 * c := by
    have hc' : (2 * r) * (2 * r) + 2 * b = (2 * w0) * c := by
      rw [hr, hw'] at hc
      exact hc
    have hc2 : 2 * (2 * r * r + b) = 2 * (w0 * c) := by grind
    exact Int.eq_of_mul_eq_mul_left (by omega) hc2
  have hcq0 : c = w0 * q0 := by
    have h1 : w0 * c = w0 * (w0 * q0) := by
      rw [← h2r2b, hq0]
      ac_rfl
    exact Int.eq_of_mul_eq_mul_left hw0ne h1
  let q : Int := q0
  have hcq : c = w0 * q := hcq0
  have hcop2r_w0 : Coprime (2 * r) w0 := by
    intro g hg2r hgw
    have hgM : g ∣ M := Int.dvd_trans hgw hw0M
    have hgodd : ¬ (2 : Int) ∣ g := by
      intro h2
      exact hw0odd (Int.dvd_trans h2 hgw)
    have hcopg2 : Coprime g 2 := coprime_two_of_not_dvd_two hgodd
    have hgr : g ∣ r := by
      apply dvd_of_dvd_mul_coprime (d := g) (p := r) (c := 2) _ hcopg2
      rw [Int.mul_comm r 2]
      exact hg2r
    have h1 : g ∣ h * r := by
      rcases hgr with ⟨t, ht⟩
      exact ⟨h * t, by rw [ht]; ac_rfl⟩
    have h2 : g ∣ kp * M := by
      rcases hgM with ⟨t, ht⟩
      exact ⟨kp * t, by rw [ht]; ac_rfl⟩
    have h3 : g ∣ h * r - kp * M := Int.dvd_sub h1 h2
    rw [hrx] at h3
    have h4 : 1 + kp * M - kp * M = 1 := by omega
    rw [h4] at h3
    exact int_dvd_one h3
  obtain ⟨u, v, huv⟩ := coprime_bezout hcop2r_w0
  let C0 : Int := h * u
  let B0 : Int := h * v
  have hBC0 : 2 * r * C0 = h - w0 * B0 := by
    dsimp only [C0, B0]
    exact int_shift_helper r w0 u v h huv
  rcases even_or_odd C0 with ⟨C1, hC1⟩ | ⟨C1, hC1⟩
  · -- C0 even
    let Bq : Int := B0
    have hBq : w0 * Bq = h - 4 * r * C1 := by
      dsimp only [Bq]
      have e : 2 * r * (2 * C1) = 4 * r * C1 := by
        have h4 : (4 : Int) = 2 * 2 := by decide
        rw [h4]; ac_rfl
      rw [hC1] at hBC0
      rw [e] at hBC0
      omega
    let A : Int := C1 * q - kp * E
    have hCpar : C0 = 2 * C1 := hC1
    refine ⟨A, Bq, C0, ?_⟩
    apply QElem.ext
    · -- real part
      symm
      dsimp only [smul, ofInt, unitG, add, mul, HMul.hMul, Mul.mul, HAdd.hAdd, Add.add]
      change A * (w * w - ((2 * b) * 0) * 0) + Bq * (w * x0 - ((2 * b) * 0) * 1) +
          C0 * (x0 * x0 - ((2 * b) * 1) * 1) = 4
      simp only [Int.mul_zero, Int.mul_one, Int.sub_zero]
      rw [hw', hr]
      rw [← Int.mul_assoc A (2 * w0) (2 * w0), ← Int.mul_assoc Bq (2 * w0) (2 * r)]
      exact beta_mem_L2_d2_real_aux b h M w0 E c r C0 Bq C1 q kp A hBq hcq h2r2b hrx hDE' rfl hCpar
    · -- imaginary part
      symm
      dsimp only [smul, ofInt, unitG, add, mul, HMul.hMul, Mul.mul, HAdd.hAdd, Add.add]
      change A * ((w * 0) + 0 * w) + Bq * ((w * 1) + 0 * x0) +
          C0 * ((x0 * 1) + 1 * x0) = 2 * h
      simp only [Int.mul_zero, Int.zero_mul, Int.mul_one, Int.zero_add, Int.add_zero, Int.one_mul]
      rw [hw', hr, hCpar]
      grind
  · -- C0 odd
    have hw0form : w0 = 2 * (w0 / 2) + 1 := odd_form_of_not_two_dvd hw0odd
    let C1' : Int := C1 + w0 / 2 + 1
    let Bq : Int := B0 - 2 * r
    let C : Int := C0 + w0
    have hCpar : C = 2 * C1' := by
      dsimp only [C, C1']
      omega
    have hBq : w0 * Bq = h - 4 * r * C1' := by
      dsimp only [Bq]
      have h1 : w0 * B0 = h - 2 * r * C0 := by omega
      have h3 : w0 * (2 * r) = 2 * r * w0 := by ac_rfl
      calc w0 * (B0 - 2 * r)
          = w0 * B0 - w0 * (2 * r) := by rw [Int.mul_sub]
        _ = (h - 2 * r * C0) - 2 * r * w0 := by rw [h1, h3]
        _ = h - (2 * r * C0 + 2 * r * w0) := by omega
        _ = h - 2 * r * (C0 + w0) := by rw [Int.mul_add]
        _ = h - 2 * r * (2 * C1') := by rw [← hCpar]
        _ = h - 4 * r * C1' := by
            have e : 2 * r * (2 * C1') = 4 * r * C1' := by
              have h4' : (4 : Int) = 2 * 2 := by decide
              rw [h4']; ac_rfl
            rw [e]
    let A : Int := C1' * q - kp * E
    refine ⟨A, Bq, C, ?_⟩
    apply QElem.ext
    · -- real part
      symm
      dsimp only [smul, ofInt, unitG, add, mul, HMul.hMul, Mul.mul, HAdd.hAdd, Add.add]
      change A * (w * w - ((2 * b) * 0) * 0) + Bq * (w * x0 - ((2 * b) * 0) * 1) +
          C * (x0 * x0 - ((2 * b) * 1) * 1) = 4
      simp only [Int.mul_zero, Int.mul_one, Int.sub_zero]
      rw [hw', hr]
      rw [← Int.mul_assoc A (2 * w0) (2 * w0), ← Int.mul_assoc Bq (2 * w0) (2 * r)]
      exact beta_mem_L2_d2_real_aux b h M w0 E c r C Bq C1' q kp A hBq hcq h2r2b hrx hDE' rfl hCpar
    · -- imaginary part
      symm
      dsimp only [smul, ofInt, unitG, add, mul, HMul.hMul, Mul.mul, HAdd.hAdd, Add.add]
      change A * ((w * 0) + 0 * w) + Bq * ((w * 1) + 0 * x0) +
          C * ((x0 * 1) + 1 * x0) = 2 * h
      simp only [Int.mul_zero, Int.zero_mul, Int.mul_one, Int.zero_add, Int.add_zero, Int.one_mul]
      rw [hw', hr, hCpar]
      grind


open QElem

local macro "z_ring" : tactic =>
  `(tactic| (ext <;> simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, add, sub, neg, mul, conj, smul,
    ofInt, zero, one, omega, norm] <;> grind))

local macro "z_simp" : tactic =>
  `(tactic| (simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat, add, sub, neg, mul, conj, smul,
    ofInt, zero, one, omega, norm] <;> grind))

/-! ## Block C: shortest vector in `L = InLat B w x0`, determinant basis, and `g0` -/

/-- Existence of a nonzero element of minimal norm in `L = Z w + Z (x0 + ω)`. -/
theorem exists_shortest_L {B w x0 : Int} (hB : 0 < B) (hw : 0 < w) :
    ∃ z : QElem B, InLat B w x0 z ∧ z ≠ 0 ∧
      ∀ z' : QElem B, InLat B w x0 z' → z' ≠ 0 → norm z ≤ norm z' := by
  have hmem : ∃ z : QElem B, InLat B w x0 z ∧ z ≠ 0 := by
    refine ⟨ofInt w, ?_, ?_⟩
    · refine ⟨1, ?_⟩
      show (ofInt w).re - x0 * (ofInt w).im = w * 1
      simp [ofInt]
    · intro h
      have h1 : (ofInt (B := B) w).re = 0 := by rw [h]; rfl
      have h2 : w = 0 := by simpa [ofInt] using h1
      omega
  have key : ∀ n : Nat, ∀ z : QElem B, InLat B w x0 z → z ≠ 0 → (norm z).natAbs = n →
      ∃ z0 : QElem B, InLat B w x0 z0 ∧ z0 ≠ 0 ∧ (norm z0).natAbs ≤ n ∧
        ∀ z' : QElem B, InLat B w x0 z' → z' ≠ 0 → norm z0 ≤ norm z' := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro z hz hz0 hn
      by_cases hlt : ∃ z' : QElem B, InLat B w x0 z' ∧ z' ≠ 0 ∧ norm z' < norm z
      · rcases hlt with ⟨z', hz', hz'0, hlt'⟩
        have hnn' : 0 ≤ norm z' := norm_nonneg hB z'
        have hltn : (norm z').natAbs < n := by
          rw [← hn]
          exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hnn' hlt'
        obtain ⟨z0, hz0m, hz00, hle0, hmin⟩ := ih (norm z').natAbs hltn z' hz' hz'0 rfl
        refine ⟨z0, hz0m, hz00, ?_, hmin⟩
        have hle : norm z0 ≤ norm z := hmin z hz hz0
        have hA : ((norm z0).natAbs : Int) = norm z0 :=
          Int.natAbs_of_nonneg (norm_nonneg hB z0)
        have hBz : ((norm z).natAbs : Int) = norm z :=
          Int.natAbs_of_nonneg (norm_nonneg hB z)
        rw [hn] at hBz
        omega
      · refine ⟨z, hz, hz0, ?_, ?_⟩
        · have hA : ((norm z).natAbs : Int) = norm z :=
            Int.natAbs_of_nonneg (norm_nonneg hB z)
          have hBz : ((norm z).natAbs : Int) = norm z :=
            Int.natAbs_of_nonneg (norm_nonneg hB z)
          rw [hn] at hBz
          omega
        · intro z' hz' hz'0
          have hle : ¬ norm z' < norm z := fun hlt' => hlt ⟨z', hz', hz'0, hlt'⟩
          omega
  rcases hmem with ⟨z0, hz0, hz00⟩
  obtain ⟨z, hz, hz0', hle, hmin⟩ := key (norm z0).natAbs z0 hz0 hz00 rfl
  exact ⟨z, hz, hz0', hmin⟩

/-- A shortest nonzero element of `L` has coprime coordinates in the basis `(w, x0+ω)`:
if `z = ⟨A*w + Bz*x0, Bz⟩` is nonzero and of minimal norm in `L`, then
`gcd(A, Bz) = 1` in the Bezout sense. -/
theorem shortest_primitive {B w x0 A Bz : Int} (hB : 0 < B) (_hw : 0 < w)
    (hz0 : (⟨A * w + Bz * x0, Bz⟩ : QElem B) ≠ 0)
    (hmin : ∀ z' : QElem B, InLat B w x0 z' → z' ≠ 0 →
      norm (⟨A * w + Bz * x0, Bz⟩ : QElem B) ≤ norm z') :
    ∀ g : Int, g ∣ A → g ∣ Bz → g = 1 ∨ g = -1 := by
  intro g hgA hgB
  by_cases htriv : g = 1 ∨ g = -1
  · exact htriv
  · exfalso
    rcases hgA with ⟨a, ha⟩
    rcases hgB with ⟨b, hb⟩
    have hz0' : ¬ (A = 0 ∧ Bz = 0) := by
      intro hAB
      apply hz0
      apply QElem.ext
      · show A * w + Bz * x0 = 0
        rw [hAB.1, hAB.2]
        grind
      · show Bz = 0
        exact hAB.2
    have hg2 : 2 ≤ g.natAbs := by
      have hpos : 0 < g.natAbs := by
        rw [Int.natAbs_pos]
        intro h0
        apply hz0'
        constructor
        · rw [h0] at ha
          rw [ha]
          grind
        · rw [h0] at hb
          rw [hb]
          grind
      have hne1 : g ≠ 1 := fun h1 => htriv (Or.inl h1)
      have hne1' : g ≠ -1 := fun h1 => htriv (Or.inr h1)
      have h := Int.natAbs_eq g
      rcases h with h | h <;> omega
    -- z' with coordinates (a, b)
    let z' : QElem B := ⟨a * w + b * x0, b⟩
    have hz'L : InLat B w x0 z' := by
      refine ⟨a, ?_⟩
      show (a * w + b * x0) - x0 * b = w * a
      grind
    have hz'0 : z' ≠ 0 := by
      intro h
      apply hz0
      apply QElem.ext
      · have h1 : z'.re = 0 := by rw [h]; rfl
        have h1' : a * w + b * x0 = 0 := h1
        show A * w + Bz * x0 = 0
        rw [ha, hb]
        grind
      · have h2 : z'.im = 0 := by rw [h]; rfl
        have h2' : b = 0 := h2
        show Bz = 0
        rw [hb, h2']
        grind
    -- z = g • z'
    have hzg : (⟨A * w + Bz * x0, Bz⟩ : QElem B) = smul g z' := by
      apply QElem.ext
      · show A * w + Bz * x0 = g * (a * w + b * x0)
        rw [ha, hb]
        grind
      · show Bz = g * b
        rw [hb]
    have hnorm' : 0 < norm z' := norm_pos_of_ne_zero hB hz'0
    have hnormz : norm (⟨A * w + Bz * x0, Bz⟩ : QElem B) = norm z' * (g * g) := by
      rw [hzg, norm_smul]
      grind
    have hg2' : 1 < g * g := by
      have hsq : g * g = (g.natAbs : Int) * (g.natAbs : Int) := by
        have h1 := Int.natAbs_of_nonneg (int_mul_self_nonneg g)
        rw [Int.natAbs_mul] at h1
        push_cast at h1
        rw [← h1]
      have hcast : (2 : Int) ≤ (g.natAbs : Int) := by exact_mod_cast hg2
      rw [hsq]
      have := Int.mul_le_mul hcast hcast (by omega) (by omega)
      omega
    have hlt : norm z' < norm (⟨A * w + Bz * x0, Bz⟩ : QElem B) := by
      rw [hnormz]
      have h1 : 1 * norm z' < (g * g) * norm z' :=
        Int.mul_lt_mul_of_pos_right hg2' hnorm'
      rw [Int.one_mul] at h1
      rw [Int.mul_comm (norm z') (g * g)]
      exact h1
    have hle := hmin z' hz'L hz'0
    omega

/-- Given coprime coordinates `(A, Bz)` of `z` in `L`, there is `u ∈ L` with
`det(z, u) = -w`. -/
theorem exists_det_basis {B w x0 A Bz : Int}
    (hprim : ∀ g : Int, g ∣ A → g ∣ Bz → g = 1 ∨ g = -1) :
    ∃ u : QElem B, InLat B w x0 u ∧
      (A * w + Bz * x0) * u.im - Bz * u.re = -w := by
  have hgcd : ∀ g : Int, g ∣ A → g ∣ Bz → g ∣ (0 : Int) → g = 1 ∨ g = -1 := by
    intro g h1 h2 h3
    exact hprim g h1 h2
  obtain ⟨p, q, r, hcomb⟩ := three_bezout (a := A) (b := Bz) (c := 0) hgcd
  have hpq : p * A + q * Bz = 1 := by
    have h0 : r * 0 = 0 := by grind
    rw [h0] at hcomb
    omega
  refine ⟨⟨q * w - p * x0, -p⟩, ?_, ?_⟩
  · refine ⟨q, ?_⟩
    show (q * w - p * x0) - x0 * (-p) = w * q
    grind
  · show (A * w + Bz * x0) * (-p) - Bz * (q * w - p * x0) = -w
    have h1 : p * A + q * Bz = 1 := hpq
    grind

/-- Algebraic content of `g0 = z·ū/w` and `a = N(z)/w` in coordinates. -/
theorem g0_of_det {B w x0 A Bz C D c_r : Int}
    (hc : x0 * x0 + B = w * c_r)
    (hdet : (A * w + Bz * x0) * D - Bz * (C * w + D * x0) = -w) :
    mul (⟨A * w + Bz * x0, Bz⟩ : QElem B) (conj (⟨C * w + D * x0, D⟩ : QElem B)) =
      smul w (⟨A * C * w + A * D * x0 + Bz * C * x0 + Bz * D * c_r, 1⟩ : QElem B) ∧
    norm (⟨A * w + Bz * x0, Bz⟩ : QElem B) =
      w * (A * A * w + 2 * A * Bz * x0 + Bz * Bz * c_r) := by
  constructor
  · apply QElem.ext
    · show (A * w + Bz * x0) * (C * w + D * x0) - B * Bz * (-D) =
        w * (A * C * w + A * D * x0 + Bz * C * x0 + Bz * D * c_r)
      grind
    · show (A * w + Bz * x0) * (-D) + Bz * (C * w + D * x0) = w * 1
      grind
  · show (A * w + Bz * x0) * (A * w + Bz * x0) + B * Bz * Bz =
      w * (A * A * w + 2 * A * Bz * x0 + Bz * Bz * c_r)
    grind

/-! ## Block D: `w ∣ x0² + B`, and the shortest-vector data package -/

/-- From `M = b h² + d = D² E³` odd, `M ∣ x0² + d b`, `x0` even when `d = 2`, we get
`w = d D E ∣ x0² + d b`. -/
theorem w_dvd_x0_sq {d b M D E x0 : Int}
    (hd : d = 1 ∨ d = 2) (hDE : M = D * D * (E * E * E))
    (hModd : ¬ (2 : Int) ∣ M)
    (hx0b : M ∣ x0 * x0 + d * b) (hx0even : d = 2 → (2 : Int) ∣ x0) :
    d * D * E ∣ x0 * x0 + d * b := by
  obtain ⟨k, hk⟩ : ∃ k : Int, x0 * x0 + d * b = M * k := hx0b
  rcases hd with hd1 | hd2
  · subst hd1
    refine ⟨D * (E * E) * k, ?_⟩
    rw [hk, hDE]
    grind
  · subst hd2
    rcases hx0even rfl with ⟨u, hu⟩
    have hk2 : 2 * (2 * u * u + b) = M * k := by
      rw [hu] at hk
      grind
    have hcop : Coprime M 2 := coprime_two_of_not_dvd_two hModd
    have hMdvd : M ∣ 2 * u * u + b := by
      have h1 : M ∣ (2 * u * u + b) * 2 := by
        have he : (2 * u * u + b) * 2 = 2 * (2 * u * u + b) := by grind
        rw [he]
        exact ⟨k, hk2⟩
      exact dvd_of_dvd_mul_coprime h1 hcop
    rcases hMdvd with ⟨k2, hk2'⟩
    refine ⟨D * (E * E) * k2, ?_⟩
    rw [hu]
    have h2 : (2 * u) * (2 * u) + 2 * b = 2 * (2 * u * u + b) := by grind
    rw [h2, hk2', hDE]
    grind

/-- All numerical data attached to a shortest nonzero vector `z` of
`L = Z w + Z (x0 + ω)` (with `w ∣ x0² + B`), including `u` with `det(z,u) = -w`,
its coordinates in `L`, and the element `g0 = z·ū/w = ⟨x0g, 1⟩`. -/
theorem shortest_data {B w x0 : Int} (hB : 0 < B) (hw : 0 < w) (hx : w ∣ x0 * x0 + B) :
    ∃ (z u : QElem B) (A Bz C D c_r a x0g c0 : Int),
      z = ⟨A * w + Bz * x0, Bz⟩ ∧ u = ⟨C * w + D * x0, D⟩ ∧
      InLat B w x0 z ∧ InLat B w x0 u ∧ z ≠ 0 ∧
      (A * w + Bz * x0) * D - Bz * (C * w + D * x0) = -w ∧
      x0 * x0 + B = w * c_r ∧
      mul z (conj u) = smul w (⟨x0g, 1⟩ : QElem B) ∧
      norm z = w * a ∧ norm u = w * c0 ∧ x0g * x0g + B = a * c0 ∧
      0 < a ∧ a ≤ c0 ∧
      (∀ l : QElem B, InLat B w x0 l → l ≠ 0 → norm z ≤ norm l) := by
  obtain ⟨z, hz, hz0, hmin⟩ := exists_shortest_L hB hw
  have hzL : InLat B w x0 z := hz
  obtain ⟨A, hA⟩ : ∃ A : Int, z.re - x0 * z.im = w * A := hz
  have hzform : z = ⟨A * w + z.im * x0, z.im⟩ := by
    apply QElem.ext
    · show z.re = A * w + z.im * x0
      grind
    · rfl
  have hz0' : (⟨A * w + z.im * x0, z.im⟩ : QElem B) ≠ 0 := by
    rw [← hzform]
    exact hz0
  have hmin' : ∀ z' : QElem B, InLat B w x0 z' → z' ≠ 0 →
      norm (⟨A * w + z.im * x0, z.im⟩ : QElem B) ≤ norm z' := by
    intro z' h1 h2
    have hn : norm (⟨A * w + z.im * x0, z.im⟩ : QElem B) = norm z := by
      rw [← hzform]
    rw [hn]
    exact hmin z' h1 h2
  have hprim : ∀ g : Int, g ∣ A → g ∣ z.im → g = 1 ∨ g = -1 :=
    shortest_primitive (B := B) (w := w) (x0 := x0) (A := A) (Bz := z.im) hB hw hz0' hmin'
  obtain ⟨u, huL, hdet⟩ :=
    exists_det_basis (B := B) (w := w) (x0 := x0) (A := A) (Bz := z.im) hprim
  have huL' : InLat B w x0 u := huL
  obtain ⟨C, hC⟩ : ∃ C : Int, u.re - x0 * u.im = w * C := huL
  have huform : u = ⟨C * w + u.im * x0, u.im⟩ := by
    apply QElem.ext
    · show u.re = C * w + u.im * x0
      grind
    · rfl
  have hdet' : (A * w + z.im * x0) * u.im - z.im * (C * w + u.im * x0) = -w := by
    rw [huform] at hdet
    exact hdet
  obtain ⟨c_r, hcr⟩ : ∃ c_r : Int, x0 * x0 + B = w * c_r := hx
  let aE : Int := A * A * w + 2 * A * z.im * x0 + z.im * z.im * c_r
  let x0gE : Int := A * C * w + A * u.im * x0 + z.im * C * x0 + z.im * u.im * c_r
  let c0E : Int := C * C * w + 2 * C * u.im * x0 + u.im * u.im * c_r
  have hzu0 :=
    (g0_of_det (B := B) (w := w) (x0 := x0) (A := A) (Bz := z.im) (C := C) (D := u.im)
      (c_r := c_r) hcr hdet').1
  have hNz0 :=
    (g0_of_det (B := B) (w := w) (x0 := x0) (A := A) (Bz := z.im) (C := C) (D := u.im)
      (c_r := c_r) hcr hdet').2
  have hzu : mul z (conj u) = smul w (⟨x0gE, 1⟩ : QElem B) := by
    dsimp only [x0gE]
    rw [hzform, huform]
    exact hzu0
  have hNz : norm z = w * aE := by
    dsimp only [aE]
    rw [hzform]
    exact hNz0
  have hNu : norm u = w * c0E := by
    dsimp only [c0E]
    rw [huform]
    z_simp
  have hg0norm : x0gE * x0gE + B = aE * c0E := by
    have h1 : norm (mul z (conj u)) = norm z * norm (conj u) := norm_mul z (conj u)
    rw [norm_conj] at h1
    have h2 : norm (mul z (conj u)) = norm (smul w (⟨x0gE, 1⟩ : QElem B)) := by rw [hzu]
    rw [norm_smul] at h2
    have hnormg : norm (⟨x0gE, 1⟩ : QElem B) = x0gE * x0gE + B := by z_simp
    rw [hnormg] at h2
    rw [hNz, hNu] at h1
    have heq : w * w * (x0gE * x0gE + B) = w * w * (aE * c0E) := by
      rw [← h2, h1]
      grind
    have hw2 : w * w ≠ 0 := by
      intro h0
      rcases Int.mul_eq_zero.mp h0 with h' | h' <;> omega
    exact Int.eq_of_mul_eq_mul_left hw2 heq
  have ha_pos : 0 < aE := by
    have hNpos : 0 < norm z := norm_pos_of_ne_zero hB hz0
    have hwa : 0 < w * aE := by rw [← hNz]; exact hNpos
    by_cases h : 0 < aE
    · exact h
    · exfalso
      have hle : aE ≤ 0 := by omega
      have h1 : w * aE ≤ w * 0 := Int.mul_le_mul_of_nonneg_left hle (by omega)
      rw [Int.mul_zero] at h1
      omega
  have hu0 : u ≠ 0 := by
    intro h0
    have huim : u.im = 0 := by rw [h0]; rfl
    have hure : u.re = 0 := by rw [h0]; rfl
    rw [huim, hure] at hdet
    omega
  have hle : aE ≤ c0E := by
    have hge : norm z ≤ norm u := hmin u huL' hu0
    rw [hNz, hNu] at hge
    by_cases hle0 : aE ≤ c0E
    · exact hle0
    · exfalso
      have hc : c0E < aE := by omega
      have h1 := Int.mul_lt_mul_of_pos_left hc hw
      omega
  have hminZ : ∀ l : QElem B, InLat B w x0 l → l ≠ 0 → norm z ≤ norm l := by
    intro l h1 h2
    exact hmin l h1 h2
  refine ⟨z, u, A, z.im, C, u.im, c_r, aE, x0gE, c0E,
    hzform, huform, hzL, huL', hz0, hdet', hcr, hzu, hNz, hNu, hg0norm, ha_pos, hle, hminZ⟩

/-! ## Block D3: reduction of the shortest-vector parameter to `ReducedQuadParam`

From a shortest nonzero `z` of `L = Z w + Z (x0 + ω)` and a basis `u` with
`det(z,u) = -w`, we have `g0 = z·ū/w = ⟨x0g, 1⟩` in `J = Z a + Z (x0g + ω)`,
`a = N(z)/w`, `x0g² + B = a c0`. Reducing `x0g` modulo `a` gives `x ∈ [0, a/2]`
and `c`, possibly after conjugating `J`; the conjugate branch flips the sign of `h`
in the RHS `d + hh ω`. We record the explicit element `l` of `L` (or `L̄`)
satisfying `w·(x + ω) = zt · l`, from which `c = N(l)/w ≥ N(z)/w = a`. -/

theorem reduce_shortest {B w x0 a x0g c0 : Int}
    (hw : 0 < w) (ha : 0 < a)
    (z u : QElem B)
    (hzL : InLat B w x0 z) (huL : InLat B w x0 u)
    (hzu : mul z (conj u) = smul w (⟨x0g, 1⟩ : QElem B))
    (hNz : norm z = w * a)
    (hg0 : x0g * x0g + B = a * c0)
    (hgcd0 : ∀ g : Int, g ∣ a → g ∣ 2 * x0g → g ∣ c0 → g = 1 ∨ g = -1)
    (hmin : ∀ l : QElem B, InLat B w x0 l → l ≠ 0 → norm z ≤ norm l) :
    (∃ x c : Int, x = x0g % a ∧ 2 * x ≤ a ∧
      (unitG B x) = unitG B x ∧
      mul z (conj u - smul (x0g / a) (conj z)) = smul w (unitG B x) ∧
      norm (conj u - smul (x0g / a) (conj z)) = w * c ∧
      norm z = w * a ∧ ReducedQuadParam B a x c) ∨
    (∃ x c : Int, x = a - x0g % a ∧ 2 * (x0g % a) > a ∧
      mul (conj z) (smul (x0g / a + 1) z - u) = smul w (unitG B x) ∧
      norm (smul (x0g / a + 1) z - u) = w * c ∧
      norm (conj z) = w * a ∧ ReducedQuadParam B a x c) := by
  let q : Int := x0g / a
  let xr : Int := x0g % a
  have hx0g : x0g = a * q + xr := by
    have h := Int.emod_add_mul_ediv x0g a
    dsimp only [q, xr]
    rw [Int.add_comm] at h
    exact h.symm
  have hxr0 : 0 ≤ xr := Int.emod_nonneg x0g (by omega)
  have hxrlt : xr < a := Int.emod_lt_of_pos x0g ha
  have hw0 : w ≠ 0 := by omega
  have ha0 : a ≠ 0 := by omega
  have hzz : mul z (conj z) = smul w (ofInt a) := by
    change z * conj z = smul w (ofInt a)
    rw [mul_conj, hNz]
    apply QElem.ext <;> dsimp [smul, ofInt] <;> grind
  have hzz' : mul (conj z) z = smul w (ofInt a) := by
    change conj z * z = smul w (ofInt a)
    rw [mul_comm, mul_conj, hNz]
    apply QElem.ext <;> dsimp [smul, ofInt] <;> grind
  have hzu' : mul (conj z) u = smul w (⟨x0g, -1⟩ : QElem B) := by
    have h := congrArg conj hzu
    have hl : conj (mul z (conj u)) = mul (conj z) u := by z_ring
    rw [hl] at h
    have hr : conj (smul w (⟨x0g, 1⟩ : QElem B)) = smul w (⟨x0g, -1⟩ : QElem B) := by
      apply QElem.ext <;> dsimp [smul, conj] <;> grind
    rw [hr] at h
    exact h
  by_cases hcase : 2 * xr ≤ a
  · -- first branch: no conjugation, x = xr
    let base : Int := c0 - 2 * q * x0g + q * q * a
    let lbar : QElem B := conj u - smul q (conj z)
    have hdisc : xr * xr + B = a * base := by
      have hxr : xr = x0g - a * q := by omega
      dsimp only [base]
      rw [hxr]
      grind
    have hlbar_mem : InLatConj B w x0 lbar := by
      rw [inLat_conj_iff]
      have hcl : conj lbar = u - smul q z := by
        dsimp only [lbar]
        z_ring
      rw [hcl]
      exact inLat_sub huL (inLat_smul q hzL)
    have hrel : mul z lbar = smul w (unitG B xr) := by
      have h1 : mul z lbar = mul z (conj u) - smul q (mul z (conj z)) := by
        dsimp only [lbar]
        z_ring
      rw [h1, hzu, hzz]
      dsimp only [unitG, ofInt]
      rw [hx0g]
      z_ring
    have hNl : norm lbar = w * base := by
      have hn1 : norm (mul z lbar) = norm z * norm lbar := norm_mul z lbar
      have h2 : norm (mul z lbar) = norm (smul w (unitG B xr)) := by rw [hrel]
      have h3 : norm (smul w (unitG B xr)) = w * w * (xr * xr + B) := by
        rw [norm_smul]
        have hg : norm (unitG B xr) = xr * xr + B := by dsimp only [unitG]; z_simp
        rw [hg]
      rw [h2, hNz, h3, hdisc] at hn1
      have heq : w * a * norm lbar = w * a * (w * base) := by
        rw [← hn1]
        grind
      have hwa : w * a ≠ 0 := by
        intro h0; rcases Int.mul_eq_zero.mp h0 with h' | h' <;> omega
      exact Int.eq_of_mul_eq_mul_left hwa heq
    have hlL : InLat B w x0 (conj lbar) := by
      rw [← inLat_conj_iff]
      exact hlbar_mem
    have hl0 : conj lbar ≠ 0 := by
      intro h0
      have hlbar0 : lbar = 0 := by
        have h1 : conj (conj lbar) = conj (0 : QElem B) := by rw [h0]
        have h2 : conj (0 : QElem B) = 0 := by z_simp
        rw [conj_conj, h2] at h1
        exact h1
      rw [hlbar0] at hrel
      have h0' : mul z (0 : QElem B) = 0 := mul_zero z
      rw [h0'] at hrel
      have him := congrArg (fun r : QElem B => r.im) hrel
      have h00 : (0 : QElem B).im = 0 := rfl
      rw [h00] at him
      dsimp [smul, unitG] at him
      omega
    have hleN : norm z ≤ norm (conj lbar) := hmin (conj lbar) hlL hl0
    have hnorml : norm (conj lbar) = w * base := by rw [norm_conj, hNl]
    rw [hNz, hnorml] at hleN
    have hge : a ≤ base := by
      by_cases h : a ≤ base
      · exact h
      · exfalso
        have hlt : base < a := by omega
        have h1 := Int.mul_lt_mul_of_pos_left hlt hw
        omega
    have hgcd : ∀ g : Int, g ∣ a → g ∣ 2 * xr → g ∣ base → g = 1 ∨ g = -1 := by
      intro g h1 h2 h3
      apply hgcd0 g h1
      · have he2 : 2 * x0g = a * (2 * q) + 2 * xr := by rw [hx0g]; grind
        rw [he2]
        exact Int.dvd_add (Int.dvd_mul_of_dvd_left (c := 2 * q) h1) h2
      · have he2 : 2 * x0g = a * (2 * q) + 2 * xr := by rw [hx0g]; grind
        have hd2 : g ∣ 2 * x0g := by
          rw [he2]
          exact Int.dvd_add (Int.dvd_mul_of_dvd_left (c := 2 * q) h1) h2
        have hc0 : c0 = base + q * (2 * x0g) - q * q * a := by dsimp only [base]; grind
        rw [hc0]
        exact Int.dvd_sub (Int.dvd_add h3 (Int.dvd_mul_of_dvd_right (b := q) hd2))
          (Int.dvd_mul_of_dvd_right (b := q * q) h1)
    refine Or.inl ⟨xr, base, rfl, hcase, rfl, hrel, hNl, hNz, ?_⟩
    refine ⟨?_, hge, ?_, hcase, ?_, hgcd⟩
    · omega
    · omega
    · omega
  · -- second branch: conjugation, x = a - xr
    let base : Int := c0 - 2 * q * x0g + q * q * a
    let c : Int := base - 2 * xr + a
    let l : QElem B := smul (q + 1) z - u
    have hxr : xr = x0g - a * q := by omega
    have hbase : xr * xr + B = a * base := by
      dsimp only [base]
      rw [hxr]
      grind
    have hl_mem : InLat B w x0 l := by
      dsimp only [l]
      exact inLat_sub (inLat_smul (q + 1) hzL) huL
    have hrel : mul (conj z) l = smul w (unitG B (a - xr)) := by
      have h1 : mul (conj z) l = smul (q + 1) (mul (conj z) z) - mul (conj z) u := by
        dsimp only [l]
        z_ring
      rw [h1, hzz', hzu']
      dsimp only [unitG, ofInt]
      rw [hxr]
      z_ring
    have hdisc : (a - xr) * (a - xr) + B = a * c := by
      have h1 : a * c = xr * xr + B - 2 * a * xr + a * a := by
        dsimp only [c, base]
        grind
      rw [h1]
      grind
    have hNl : norm l = w * c := by
      have hn1 : norm (mul (conj z) l) = norm (conj z) * norm l := norm_mul (conj z) l
      have h2 : norm (mul (conj z) l) = norm (smul w (unitG B (a - xr))) := by rw [hrel]
      have h3 : norm (smul w (unitG B (a - xr))) = w * w * ((a - xr) * (a - xr) + B) := by
        rw [norm_smul]
        have hg : norm (unitG B (a - xr)) = (a - xr) * (a - xr) + B := by dsimp only [unitG]; z_simp
        rw [hg]
      rw [h2, norm_conj, hNz, h3, hdisc] at hn1
      have heq : w * a * norm l = w * a * (w * c) := by
        rw [← hn1]
        grind
      have hwa : w * a ≠ 0 := by
        intro h0; rcases Int.mul_eq_zero.mp h0 with h' | h' <;> omega
      exact Int.eq_of_mul_eq_mul_left hwa heq
    have hl0 : l ≠ 0 := by
      intro h0
      rw [h0] at hrel
      have h0' : mul (conj z) (0 : QElem B) = 0 := mul_zero (conj z)
      rw [h0'] at hrel
      have him := congrArg (fun r : QElem B => r.im) hrel
      have h00 : (0 : QElem B).im = 0 := rfl
      rw [h00] at him
      dsimp [smul, unitG] at him
      omega
    have hleN : norm z ≤ norm l := hmin l hl_mem hl0
    rw [hNz, hNl] at hleN
    have hge : a ≤ c := by
      by_cases h : a ≤ c
      · exact h
      · exfalso
        have hlt : c < a := by omega
        have h1 := Int.mul_lt_mul_of_pos_left hlt hw
        omega
    have hnormzt : norm (conj z) = w * a := by rw [norm_conj, hNz]
    have hgcd : ∀ g : Int, g ∣ a → g ∣ 2 * (a - xr) → g ∣ c → g = 1 ∨ g = -1 := by
      intro g h1 h2 h3
      have h2r : g ∣ 2 * xr := by
        have he : 2 * xr = 2 * a - 2 * (a - xr) := by omega
        rw [he]
        exact Int.dvd_sub (Int.dvd_mul_of_dvd_right (b := 2) h1) h2
      have h3b : g ∣ base := by
        have he : base = c + 2 * xr - a := by dsimp only [c]; omega
        rw [he]
        exact Int.dvd_sub (Int.dvd_add h3 h2r) h1
      apply hgcd0 g h1
      · have he2 : 2 * x0g = a * (2 * q) + 2 * xr := by rw [hx0g]; grind
        rw [he2]
        exact Int.dvd_add (Int.dvd_mul_of_dvd_left (c := 2 * q) h1) h2r
      · have he2 : 2 * x0g = a * (2 * q) + 2 * xr := by rw [hx0g]; grind
        have hd2 : g ∣ 2 * x0g := by
          rw [he2]
          exact Int.dvd_add (Int.dvd_mul_of_dvd_left (c := 2 * q) h1) h2r
        have hc0 : c0 = base + q * (2 * x0g) - q * q * a := by dsimp only [base]; grind
        rw [hc0]
        exact Int.dvd_sub (Int.dvd_add h3b (Int.dvd_mul_of_dvd_right (b := q) hd2))
          (Int.dvd_mul_of_dvd_right (b := q * q) h1)
    refine Or.inr ⟨a - xr, c, rfl, by omega, hrel, hNl, hnormzt, ?_⟩
    refine ⟨?_, hge, ?_, ?_, ?_, hgcd⟩
    · omega
    · omega
    · omega
    · omega








/-! ## Block D4a: coprimality of `(w, 2 x0, c_r)` and `L L̄ = w O`

`L = Z w + Z(x0 + ω)` with `w = d D E`. We show `gcd(w, 2 x0, c_r) = 1` where
`x0² + B = w c_r`, using the coprimality properties of `x0` from `exists_x0`.
Then `ideal_product_full` gives `L · L̄ = w O` as spans (`InJJbarSpan` ↔ `IntDvd w`). -/

theorem not_two_dvd_of_dvd_odd {g m : Int} (hgm : g ∣ m) (hm : ¬ (2 : Int) ∣ m) :
    ¬ (2 : Int) ∣ g := by
  intro h2
  exact hm (Int.dvd_trans h2 hgm)

theorem odd_dvd_x0 {g x0 : Int} (hg : ¬ (2 : Int) ∣ g) (h : g ∣ 2 * x0) : g ∣ x0 := by
  have hcop : Coprime g 2 := coprime_two_of_not_dvd_two hg
  have h' : g ∣ x0 * 2 := by
    have he : 2 * x0 = x0 * 2 := by grind
    rwa [he] at h
  exact dvd_of_dvd_mul_coprime h' hcop

theorem gcd_w_2x0_c_r {d b M D E w x0 c_r : Int}
    (hd : d = 1 ∨ d = 2)
    (hDE : M = D * D * (E * E * E)) (hw : w = d * D * E)
    (hbodd : ¬ (2 : Int) ∣ b) (hModd : ¬ (2 : Int) ∣ M)
    (hx0even : d = 2 → (2 : Int) ∣ x0)
    (hcop1 : ∀ g : Int, g ∣ x0 → g ∣ M → g = 1 ∨ g = -1)
    (hc : x0 * x0 + d * b = w * c_r) :
    ∀ g : Int, g ∣ w → g ∣ 2 * x0 → g ∣ c_r → g = 1 ∨ g = -1 := by
  intro g hgw hg2x hgcr
  rcases hd with hd1 | hd2
  · -- d = 1: w = D E, so g ∣ M
    subst hd1
    have hw1 : w = D * E := by rw [hw]; grind
    have hgDE : g ∣ D * E := by rwa [hw1] at hgw
    have hgM : g ∣ M := by
      rw [hDE]
      have heq : D * D * (E * E * E) = (D * E) * (D * (E * E)) := by grind
      rw [heq]
      exact Int.dvd_mul_of_dvd_left hgDE
    -- g divides w = D E which is odd because M = D²E³ is odd
    have hM' : M = (D * E) * (D * (E * E)) := by
      rw [hDE]; grind
    have hwodd2 : ¬ (2 : Int) ∣ w := by
      intro h2
      rw [hw1] at h2
      have hM2 : (2 : Int) ∣ M := by
        rw [hM']
        exact Int.dvd_mul_of_dvd_left h2
      exact hModd hM2
    have hgodd : ¬ (2 : Int) ∣ g := not_two_dvd_of_dvd_odd hgw hwodd2
    have hgx0 : g ∣ x0 := odd_dvd_x0 hgodd hg2x
    exact hcop1 g hgx0 hgM
  · -- d = 2: w = 2 D E; c_r is odd, so g is odd, hence g ∣ D E ∣ M
    subst hd2
    have hw2 : w = 2 * (D * E) := by rw [hw]; grind
    have hcrodd : ¬ (2 : Int) ∣ c_r := by
      intro h2
      rcases hx0even rfl with ⟨s, hs⟩
      rcases h2 with ⟨t, ht⟩
      have h1 : (2 * s) * (2 * s) + 2 * b = (2 * (D * E)) * (2 * t) := by
        rw [← hs, ← ht, ← hw2]
        exact hc
      have hb2 : b = 2 * (D * E * t - s * s) := by grind
      exact hbodd ⟨D * E * t - s * s, hb2⟩
    have hgodd : ¬ (2 : Int) ∣ g := by
      intro h2g
      exact hcrodd (Int.dvd_trans h2g hgcr)
    have hgw' : g ∣ (D * E) * 2 := by
      have he : 2 * (D * E) = (D * E) * 2 := by grind
      rw [hw2, he] at hgw
      exact hgw
    have hgDE : g ∣ D * E :=
      dvd_of_dvd_mul_coprime hgw' (coprime_two_of_not_dvd_two hgodd)
    have hgM : g ∣ M := by
      rw [hDE]
      have heq : D * D * (E * E * E) = (D * E) * (D * (E * E)) := by grind
      rw [heq]
      exact Int.dvd_mul_of_dvd_left hgDE
    have hgx0 : g ∣ x0 := odd_dvd_x0 hgodd hg2x
    exact hcop1 g hgx0 hgM

/-- `L L̄ = w O` as spans, for `L = Z w + Z(x0 + ω)` with `x0² + B = w c_r`. -/
theorem LLbar_eq_wO {B w x0 c_r : Int}
    (hdisc : x0 * x0 + B = w * c_r)
    (hgcd : ∀ g : Int, g ∣ w → g ∣ 2 * x0 → g ∣ c_r → g = 1 ∨ g = -1) :
    ∀ z : QElem B, InJJbarSpan B w x0 z ↔ IntDvd w z :=
  ideal_product_full hdisc hgcd

/-! ## Block D4b: the shortest-vector parameters satisfy `J0 = Z a + Z(x0g + ω)` and `J0 J̄0 = a O` -/

/-- `z = A w + Bz (x0 + ω)` in coordinates. -/
def zJ (B w x0 A Bz : Int) : QElem B := ⟨A * w + Bz * x0, Bz⟩

/-- `e = z (x0 − ω) / w = (A x0 + Bz c_r, −A)`. -/
def eJ (B x0 A Bz c_r : Int) : QElem B := ⟨A * x0 + Bz * c_r, -A⟩

local macro "q_simp" : tactic =>
  `(tactic| (simp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg,
    HMul.hMul, Mul.mul, Zero.zero, One.one, OfNat.ofNat,
    QElem.add, QElem.sub, QElem.neg, QElem.mul, QElem.conj, QElem.smul,
    QElem.ofInt, QElem.zero, QElem.one, QElem.omega, QElem.norm,
    zJ, eJ, unitG, unitGbar] <;> grind))

local macro "q_ring" : tactic =>
  `(tactic| (apply QElem.ext <;> q_simp))

theorem shortest_J_lin {B w x0 A Bz C Dv a x0g c_r : Int}
    (hw : w ≠ 0) (hdet : A * Dv - Bz * C = -1)
    (hzz : (A * w + Bz * x0) * (A * w + Bz * x0) + B * Bz * Bz = w * a)
    (hzu : (A * w + Bz * x0) * (C * w + Dv * x0) + B * Bz * Dv = w * x0g)
    (hc : x0 * x0 + B = w * c_r) :
    (ofInt a = smul A (zJ B w x0 A Bz) + smul Bz (eJ B x0 A Bz c_r)) ∧
    (unitG B x0g = smul C (zJ B w x0 A Bz) + smul Dv (eJ B x0 A Bz c_r)) ∧
    (zJ B w x0 A Bz = smul (-Dv) (ofInt a) + smul Bz (unitG B x0g)) ∧
    (eJ B x0 A Bz c_r = smul C (ofInt a) - smul A (unitG B x0g)) ∧
    (unitGbar B x0g = smul C (conj (zJ B w x0 A Bz)) + smul Dv (conj (eJ B x0 A Bz c_r))) ∧
    (conj (zJ B w x0 A Bz) = smul (-Dv) (ofInt a) + smul Bz (unitGbar B x0g)) ∧
    (conj (eJ B x0 A Bz c_r) = smul C (ofInt a) - smul A (unitGbar B x0g)) := by
  have ha_eq : a = A * A * w + 2 * A * Bz * x0 + Bz * Bz * c_r := by
    have h2 : w * (A * A * w + 2 * A * Bz * x0 + Bz * Bz * c_r) = w * a := by
      rw [← hzz]
      grind
    exact (Int.eq_of_mul_eq_mul_left hw h2).symm
  have hx0g_eq : x0g = C * (A * w + Bz * x0) + Dv * (A * x0 + Bz * c_r) := by
    have h2 : w * (C * (A * w + Bz * x0) + Dv * (A * x0 + Bz * c_r)) = w * x0g := by
      rw [← hzu]
      calc w * (C * (A * w + Bz * x0) + Dv * (A * x0 + Bz * c_r))
          = C * A * w * w + C * Bz * w * x0 + Dv * A * w * x0 + Dv * Bz * (w * c_r) := by grind
        _ = C * A * w * w + C * Bz * w * x0 + Dv * A * w * x0 + Dv * Bz * (x0 * x0 + B) := by rw [← hc]
        _ = (A * w + Bz * x0) * (C * w + Dv * x0) + B * Bz * Dv := by grind
    exact (Int.eq_of_mul_eq_mul_left hw h2).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · q_ring
  · rw [hx0g_eq]
    q_ring
  · rw [hx0g_eq, ha_eq]
    q_ring
  · rw [hx0g_eq, ha_eq]
    q_ring
  · rw [hx0g_eq]
    q_ring
  · rw [hx0g_eq, ha_eq]
    q_ring
  · rw [hx0g_eq, ha_eq]
    q_ring

theorem J0_iff_ze {B w x0 A Bz C Dv a x0g c_r : Int}
    (hw : w ≠ 0) (hdet : A * Dv - Bz * C = -1)
    (hzz : (A * w + Bz * x0) * (A * w + Bz * x0) + B * Bz * Bz = w * a)
    (hzu : (A * w + Bz * x0) * (C * w + Dv * x0) + B * Bz * Dv = w * x0g)
    (hc : x0 * x0 + B = w * c_r) :
    ∀ y : QElem B,
      InLat B a x0g y ↔ ∃ p q : Int, y = smul p (zJ B w x0 A Bz) + smul q (eJ B x0 A Bz c_r) := by
  intro y
  obtain ⟨h1, h2, h3, h4, -, -, -⟩ := shortest_J_lin hw hdet hzz hzu hc
  constructor
  · intro hy
    rw [inLat_iff_basis] at hy
    obtain ⟨u, v, rfl⟩ := hy
    refine ⟨u * A + v * C, u * Bz + v * Dv, ?_⟩
    have hye : (⟨u * a + v * x0g, v⟩ : QElem B) = smul u (ofInt a) + smul v (unitG B x0g) := by
      q_ring
    rw [hye, h1, h2]
    q_ring
  · rintro ⟨p, q, rfl⟩
    rw [h3, h4]
    rw [inLat_iff_basis]
    refine ⟨-(p * Dv) + q * C, p * Bz - q * A, ?_⟩
    q_ring

theorem J0Jbar_iff {B w x0 A Bz C Dv a x0g c_r c0 : Int}
    (hw : w ≠ 0) (hdet : A * Dv - Bz * C = -1)
    (hzz : (A * w + Bz * x0) * (A * w + Bz * x0) + B * Bz * Bz = w * a)
    (hzu : (A * w + Bz * x0) * (C * w + Dv * x0) + B * Bz * Dv = w * x0g)
    (hc : x0 * x0 + B = w * c_r)
    (hg0 : x0g * x0g + B = a * c0)
    (hLspan : InJJbarSpan B w x0 (ofInt w)) :
    ∀ y : QElem B, InJJbarSpan B a x0g y ↔ IntDvd a y := by
  intro y
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := shortest_J_lin hw hdet hzz hzu hc
  have ha_eq : a = A * A * w + 2 * A * Bz * x0 + Bz * Bz * c_r := by
    have h2 : w * (A * A * w + 2 * A * Bz * x0 + Bz * Bz * c_r) = w * a := by
      rw [← hzz]
      grind
    exact (Int.eq_of_mul_eq_mul_left hw h2).symm
  let z0 : QElem B := zJ B w x0 A Bz
  let e0 : QElem B := eJ B x0 A Bz c_r
  let g0 : QElem B := unitG B x0g
  let gb0 : QElem B := unitGbar B x0g
  have hzb : z0 = smul (-Dv) (ofInt a) + smul Bz g0 := h3
  have heb : e0 = smul C (ofInt a) - smul A g0 := h4
  have hzbb : conj z0 = smul (-Dv) (ofInt a) + smul Bz gb0 := h6
  have hebb : conj e0 = smul C (ofInt a) - smul A gb0 := h7
  have hP1 : InJJbarSpan B a x0g (mul z0 (conj z0)) := by
    unfold InJJbarSpan
    refine ⟨Dv * Dv, -Dv * Bz, -Bz * Dv, Bz * Bz, ?_⟩
    rw [hzbb, hzb]
    dsimp only [g0, gb0]
    q_simp
  have hP2 : InJJbarSpan B a x0g (mul z0 (conj e0)) := by
    unfold InJJbarSpan
    refine ⟨-Dv * C, Dv * A, Bz * C, -Bz * A, ?_⟩
    rw [hebb, hzb]
    dsimp only [g0, gb0]
    q_simp
  have hP3 : InJJbarSpan B a x0g (mul e0 (conj z0)) := by
    unfold InJJbarSpan
    refine ⟨-C * Dv, C * Bz, A * Dv, -A * Bz, ?_⟩
    rw [hzbb, heb]
    dsimp only [g0, gb0]
    q_simp
  have hP4 : InJJbarSpan B a x0g (mul e0 (conj e0)) := by
    unfold InJJbarSpan
    refine ⟨C * C, -C * A, -A * C, A * A, ?_⟩
    rw [hebb, heb]
    dsimp only [g0, gb0]
    q_simp
  have hZ0 : mul z0 (conj z0) = smul w (ofInt a) := by
    change z0 * conj z0 = smul w (ofInt a)
    rw [mul_conj]
    change ofInt (norm z0) = smul w (ofInt a)
    have hn : norm z0 = w * a := hzz
    rw [hn, smul_ofInt]
  have hZ1 : mul z0 (conj e0) = mul (ofInt a) (unitG B x0) := by
    dsimp only [z0, e0]
    clear hw hdet hzz hzu hg0 hLspan y z0 e0 g0 gb0 hzb heb hzbb hebb hP1 hP2 hP3 hP4 hZ0
    q_ring
  have hZ2 : mul e0 (conj z0) = mul (ofInt a) (unitGbar B x0) := by
    dsimp only [z0, e0]
    clear hw hdet hzz hzu hg0 hLspan y z0 e0 g0 gb0 hzb heb hzbb hebb hP1 hP2 hP3 hP4 hZ0 hZ1
    q_ring
  have hZ3 : mul e0 (conj e0) = smul a (ofInt c_r) := by
    change e0 * conj e0 = smul a (ofInt c_r)
    rw [mul_conj]
    change ofInt (norm e0) = smul a (ofInt c_r)
    have hn : norm e0 = a * c_r := by
      dsimp only [e0, eJ, norm]
      have h2 : w * ((A * x0 + Bz * c_r) * (A * x0 + Bz * c_r) + B * (-A) * (-A)) = w * (a * c_r) := by
        clear hw hdet hzz hzu hg0 hLspan y z0 e0 g0 gb0 hzb heb hzbb hebb hP1 hP2 hP3 hP4 hZ0 hZ1 hZ2
        grind
      exact Int.eq_of_mul_eq_mul_left hw h2
    rw [hn, smul_ofInt]
  have hOfA : InJJbarSpan B a x0g (ofInt a) := by
    unfold InJJbarSpan at hLspan
    rcases hLspan with ⟨α, β, γ, δ, hw_eq⟩
    have hm1 : mul (ofInt w) (unitGbar B x0) = (⟨w * x0, -w⟩ : QElem B) := by q_ring
    have hm2 : mul (unitG B x0) (ofInt w) = (⟨x0 * w, w⟩ : QElem B) := by q_ring
    have hm3 : mul (unitG B x0) (unitGbar B x0) = (⟨x0 * x0 + B, 0⟩ : QElem B) := by q_ring
    rw [hm1, hm2, hm3] at hw_eq
    have hre := congrArg (fun r : QElem B => r.re) hw_eq
    have him := congrArg (fun r : QElem B => r.im) hw_eq
    dsimp only [HAdd.hAdd, Add.add, QElem.add, add, QElem.smul, smul, QElem.ofInt, ofInt] at hre him
    simp at hre him
    have hre' := hre
    have him' : 0 = -(β * w) + γ * w := by
      rw [him]; grind
    have hβγ : β = γ := by
      have hmul : γ * w = β * w := by omega
      have h2 : w * γ = w * β := by rw [Int.mul_comm w γ, Int.mul_comm w β]; exact hmul
      exact (Int.eq_of_mul_eq_mul_left hw h2).symm
    have hw_scalar : w = α * w * w + 2 * β * w * x0 + δ * w * c_r := by
      rw [hc] at hre'
      calc w = α * (w * w) + β * (w * x0) + γ * (x0 * w) + δ * (w * c_r) := hre'
        _ = α * w * w + 2 * β * w * x0 + δ * w * c_r := by rw [← hβγ]; grind
    have h1 : 1 = α * w + 2 * β * x0 + δ * c_r := by
      have h2 : w * (α * w + 2 * β * x0 + δ * c_r) = w * 1 := by
        rw [Int.mul_one]
        calc w * (α * w + 2 * β * x0 + δ * c_r) = α * w * w + 2 * β * w * x0 + δ * w * c_r := by grind
          _ = w := hw_scalar.symm
      exact (Int.eq_of_mul_eq_mul_left hw h2).symm
    have hEqA : smul α (mul z0 (conj z0)) + smul β (mul z0 (conj e0) + mul e0 (conj z0)) + smul δ (mul e0 (conj e0)) = ofInt a := by
      rw [hZ0, hZ1, hZ2, hZ3]
      apply QElem.ext
      · dsimp only [HAdd.hAdd, Add.add, HMul.hMul, Mul.mul, QElem.add, add, QElem.mul, mul,
          QElem.smul, smul, QElem.ofInt, ofInt, unitG, unitGbar]
        clear hw hdet hzz hzu hc hg0 y z0 e0 g0 gb0 hzb heb hzbb hebb hP1 hP2 hP3 hP4 hZ0 hZ1 hZ2 hZ3 hre him hβγ hw_scalar hw_eq
        grind
      · dsimp only [HAdd.hAdd, Add.add, HMul.hMul, Mul.mul, QElem.add, add, QElem.mul, mul,
          QElem.smul, smul, QElem.ofInt, ofInt, unitG, unitGbar, QElem.sub, sub, QElem.neg, neg]
        grind
    have hsum : InJJbarSpan B a x0g
        (smul α (mul z0 (conj z0)) + smul β (mul z0 (conj e0) + mul e0 (conj z0)) + smul δ (mul e0 (conj e0))) := by
      apply inSpan4_add
      · apply inSpan4_add
        · exact inSpan4_smul α hP1
        · exact inSpan4_smul β (inSpan4_add hP2 hP3)
      · exact inSpan4_smul δ hP4
    rwa [hEqA] at hsum
  have hAw : InJJbarSpan B a x0g (mul omega (ofInt a)) := by
    have heq : mul omega (ofInt a) = mul (unitG B x0g) (ofInt a) - smul x0g (ofInt a) := by
      q_ring
    rw [heq]
    apply inSpan4_sub
    · exact inSpan4_mem2 _ _ _ _
    · exact inSpan4_smul x0g hOfA
  have hfwd : InJJbarSpan B a x0g y → IntDvd a y := by
    have hA0 : IntDvd a (ofInt (a * a)) :=
      intDvd_iff_exists_smul.mpr ⟨ofInt a, (smul_ofInt (B := B) a a).symm⟩
    have hA1 : IntDvd a (mul (ofInt a) (unitGbar B x0g)) :=
      intDvd_iff_exists_smul.mpr ⟨unitGbar B x0g, ofInt_mul a (unitGbar B x0g)⟩
    have hA2 : IntDvd a (mul (unitG B x0g) (ofInt a)) :=
      intDvd_iff_exists_smul.mpr ⟨unitG B x0g, by
        change unitG B x0g * ofInt a = smul a (unitG B x0g)
        rw [mul_comm, ofInt_mul]⟩
    have hA3 : IntDvd a (mul (unitG B x0g) (unitGbar B x0g)) := by
      refine intDvd_iff_exists_smul.mpr ⟨ofInt c0, ?_⟩
      q_ring
    intro hy
    exact inSpan4_intDvd hA0 hA1 hA2 hA3 hy
  have hbwd : IntDvd a y → InJJbarSpan B a x0g y := by
    rintro ⟨⟨r0, hr0⟩, ⟨p0, hp0⟩⟩
    have hy : y = smul a (⟨r0, p0⟩ : QElem B) := by
      apply QElem.ext
      · dsimp only [smul, QElem.re, QElem.smul]
        exact hr0
      · dsimp only [smul, QElem.im, QElem.smul]
        exact hp0
    rw [hy]
    have hdecomp : smul a (⟨r0, p0⟩ : QElem B) = smul r0 (ofInt a) + smul p0 (mul omega (ofInt a)) := by
      q_ring
    rw [hdecomp]
    exact inSpan4_add (inSpan4_smul r0 hOfA) (inSpan4_smul p0 hAw)
  exact ⟨hfwd, hbwd⟩

theorem hgcd_of_shortest {B w x0 A Bz C Dv a x0g c_r c0 : Int}
    (hw : w ≠ 0) (ha0 : a ≠ 0) (hdet : A * Dv - Bz * C = -1)
    (hzz : (A * w + Bz * x0) * (A * w + Bz * x0) + B * Bz * Bz = w * a)
    (hzu : (A * w + Bz * x0) * (C * w + Dv * x0) + B * Bz * Dv = w * x0g)
    (hc : x0 * x0 + B = w * c_r)
    (hg0 : x0g * x0g + B = a * c0)
    (hLspan : InJJbarSpan B w x0 (ofInt w)) :
    ∀ g : Int, g ∣ a → g ∣ 2 * x0g → g ∣ c0 → g = 1 ∨ g = -1 := by
  have hspan : ∀ z : QElem B, InJJbarSpan B a x0g z ↔ IntDvd a z :=
    J0Jbar_iff hw hdet hzz hzu hc hg0 hLspan
  exact gcd_of_JJbar_eq (B := B) (a := a) (x := x0g) (c := c0) hg0 ha0 hspan

/-! ## Block D4c: discharging `hgcd0` from the shortest-vector scalar data -/

/-- `hgcd0 : gcd(a, 2*x0g, c0) = 1` follows from the scalar data of `shortest_data`,
using `L L̄ = w O` (`LLbar_eq_wO`) and `J0 J̄0 = a O` (`hgcd_of_shortest`). -/
theorem hgcd0_of_scalars {B w x0 A Bz C Dv a x0g c_r c0 : Int}
    (hw0 : 0 < w)
    (hdet : A * Dv - Bz * C = -1)
    (hzz : (A * w + Bz * x0) * (A * w + Bz * x0) + B * Bz * Bz = w * a)
    (hzu : (A * w + Bz * x0) * (C * w + Dv * x0) + B * Bz * Dv = w * x0g)
    (hc : x0 * x0 + B = w * c_r)
    (hg0 : x0g * x0g + B = a * c0)
    (ha : 0 < a)
    (hgcdL : ∀ g : Int, g ∣ w → g ∣ 2 * x0 → g ∣ c_r → g = 1 ∨ g = -1) :
    ∀ g : Int, g ∣ a → g ∣ 2 * x0g → g ∣ c0 → g = 1 ∨ g = -1 := by
  have hw : w ≠ 0 := by omega
  have ha0 : a ≠ 0 := by omega
  have hLspan : InJJbarSpan B w x0 (ofInt w) := by
    apply (LLbar_eq_wO hc hgcdL (ofInt w)).mpr
    exact ⟨⟨1, (Int.mul_one w).symm⟩, ⟨0, (Int.mul_zero w).symm⟩⟩
  exact hgcd_of_shortest hw ha0 hdet hzz hzu hc hg0 hLspan

/-! ## Block E: Complete Unconditional Proof of Lemma 16.2 (`two_lattice_factorization`) -/

private theorem gcd_w_2x0_c_r_general {d b M D E w x0 c_r : Int}
    (hd : d = 1 ∨ d = 2)
    (hDE : M = D * D * (E * E * E)) (hw : w = d * D * E)
    (hbodd_d2 : d = 2 → ¬ (2 : Int) ∣ b) (hModd : ¬ (2 : Int) ∣ M)
    (hx0even : d = 2 → (2 : Int) ∣ x0)
    (hcop1 : ∀ g : Int, g ∣ x0 → g ∣ M → g = 1 ∨ g = -1)
    (hc : x0 * x0 + d * b = w * c_r) :
    ∀ g : Int, g ∣ w → g ∣ 2 * x0 → g ∣ c_r → g = 1 ∨ g = -1 := by
  rcases hd with rfl | rfl
  · intro g hgw hg2x _
    have hw1 : w = D * E := by rw [hw]; grind
    have hgDE : g ∣ D * E := by rwa [hw1] at hgw
    have hgM : g ∣ M := by
      rw [hDE]
      have heq : D * D * (E * E * E) = (D * E) * (D * (E * E)) := by grind
      rw [heq]; exact Int.dvd_mul_of_dvd_left hgDE
    have hg_odd : ¬ (2 : Int) ∣ g := not_two_dvd_of_dvd_odd hgM hModd
    have hgx0 : g ∣ x0 := odd_dvd_x0 hg_odd hg2x
    exact hcop1 g hgx0 hgM
  · exact gcd_w_2x0_c_r (Or.inr rfl) hDE hw (hbodd_d2 rfl) hModd hx0even hcop1 hc

private theorem poly_d1_g3 (b D M w x0 q_M : Int)
    (hb_eq : b = M * q_M - x0 * x0) (hDM : D * M = w * w * w) :
    smul D (unitG b x0 * unitG b x0 * unitG b x0) =
    smul (4 * x0 * x0) (smul D (unitG b x0)) -
    smul (q_M * w) (ofInt (w * w) * unitG b x0) -
    smul (2 * x0 * q_M) (ofInt (w * w * w)) := by
  dsimp only [unitG]
  apply QElem.ext <;> dsimp [QElem.sub, QElem.smul, QElem.ofInt, QElem.mul]
  · change D * ((x0 * x0 - b * 1 * 1) * x0 - b * (x0 * 1 + 1 * x0) * 1) =
      4 * x0 * x0 * (D * x0) - q_M * w * (w * w * x0 - b * 0 * 1) - 2 * x0 * q_M * (w * w * w)
    rw [hb_eq, ← hDM]; grind
  · change D * ((x0 * x0 - b * 1 * 1) * 1 + (x0 * 1 + 1 * x0) * x0) =
      4 * x0 * x0 * (D * 1) - q_M * w * (w * w * 1 + 0 * x0) - 2 * x0 * q_M * 0
    rw [hb_eq]; grind

private theorem poly_d1_final (b D M w x0 h k : Int)
    (hDM : D * M = w * w * w) (hx : h * x0 = 1 + k * M) :
    smul D (⟨1, h⟩ : QElem b) =
    smul (-k) (ofInt (w * w * w)) + smul 1 (smul (h * D) (unitG b x0)) := by
  dsimp only [unitG]
  apply QElem.ext <;> dsimp [QElem.add, QElem.smul, QElem.ofInt]
  · change D * 1 = -k * (w * w * w) + 1 * (h * D * x0)
    rw [← hDM]; grind
  · change D * h = -k * 0 + 1 * (h * D * 1)
    grind

/-- Step B (d = 1): `D * β = D * ⟨1, h⟩` lies in `L^3` (`InLcube b w x0`). -/
theorem D_beta_mem_L3_d1 {b h M D E w x0 k : Int}
    (_hD : 0 < D) (_hE : 0 < E)
    (_hM : M = b * h * h + 1) (hDE : M = D * D * (E * E * E))
    (hw : w = D * E)
    (hx : h * x0 = 1 + k * M)
    (hM_dvd : M ∣ x0 * x0 + b)
    (hModd : ¬ (2 : Int) ∣ M) :
    InLcube b w x0 (smul D (⟨1, h⟩ : QElem b)) := by
  have hw2_M : w * w ∣ M := ⟨E, by rw [hw, hDE]; grind⟩
  have hM_odd_eq : M = 2 * (M / 2) + 1 := by
    have h0 := Int.emod_nonneg M (by omega : (2 : Int) ≠ 0)
    have hlt := Int.emod_lt_of_pos M (by omega : (0 : Int) < 2)
    have hne : M % 2 ≠ 0 := fun hz => hModd ((Int.dvd_iff_emod_eq_zero).mpr hz)
    omega
  have hcop : Coprime (w * w) (4 * x0 * x0) := by
    intro g hgw2 hg4x
    have hgM : g ∣ M := Int.dvd_trans hgw2 hw2_M
    rcases hgM with ⟨kgM, hkgM⟩
    rcases hg4x with ⟨kg4, hkg4⟩
    let inv2 : Int := M / 2 + 1
    have h2inv : 2 * inv2 - 1 = M := by dsimp [inv2]; omega
    have h1 : (4 * x0 * x0) * (h * h * inv2 * inv2) - 1 =
        M * ((h * x0 + 1) * k * (4 * inv2 * inv2) + (2 * inv2 + 1)) := by
      have hx' : h * x0 - 1 = k * M := by omega
      grind
    have hg1 : g ∣ 1 := by
      refine ⟨kg4 * (h * h * inv2 * inv2) -
              kgM * ((h * x0 + 1) * k * (4 * inv2 * inv2) + (2 * inv2 + 1)), ?_⟩
      grind
    exact int_dvd_one hg1
  rcases coprime_bezout hcop with ⟨p_b, q_b, hpq_b⟩
  rcases hM_dvd with ⟨q_M, hq_M⟩
  have hDM : D * M = w * w * w := by rw [hw, hDE]; grind
  let c0 : Int := -k + h * (2 * x0 * q_b * q_M)
  let c1 : Int := h * (p_b * D + q_b * q_M * w)
  let c3 : Int := h * (q_b * D)
  refine ⟨c0, c1, 0, c3, ?_⟩
  let gL : QElem b := unitG b x0
  have hg3_id := poly_d1_g3 b D M w x0 q_M (by omega) hDM
  have hRHS_eq :
      smul c0 (ofInt (w * w * w)) +
      smul c1 (mul (ofInt (w * w)) gL) +
      smul 0 (mul (ofInt w) (mul gL gL)) +
      smul c3 (mul (mul gL gL) gL) =
      smul (-k + h * (2 * x0 * q_b * q_M)) (ofInt (w * w * w)) +
      smul (h * (p_b * D + q_b * q_M * w)) (ofInt (w * w) * gL) +
      smul (h * q_b) (smul D (gL * gL * gL)) := by
    dsimp only [c0, c1, c3]; z_ring
  rw [hRHS_eq, hg3_id]
  have hcomb :
      smul (-k + h * (2 * x0 * q_b * q_M)) (ofInt (w * w * w)) +
      smul (h * (p_b * D + q_b * q_M * w)) (ofInt (w * w) * gL) +
      smul (h * q_b) (smul (4 * x0 * x0) (smul D gL) -
        smul (q_M * w) (ofInt (w * w) * gL) -
        smul (2 * x0 * q_M) (ofInt (w * w * w))) =
      smul (-k) (ofInt (w * w * w)) +
      smul (p_b * (w * w) + q_b * (4 * x0 * x0)) (smul (h * D) gL) := by
    z_ring
  rw [hcomb, hpq_b]
  exact poly_d1_final b D M w x0 h k hDM hx

private theorem poly_d2_E1 (b b' D E M w : Int)
    (hb_eq : b = 2 * b' + 1) (hw : w = 2 * D * E) (hDE : M = D * D * (E * E * E)) :
    smul (-b') (ofInt (B := 2 * b) w * ofInt w * ofInt w) -
      (⟨0, D * E⟩ : QElem (2 * b)) * ⟨0, D * E⟩ * ofInt w =
    ofInt (4 * D * M) := by
  rw [hw, hDE]
  apply QElem.ext <;> dsimp [QElem.sub, QElem.smul, QElem.ofInt, QElem.mul]
  · change (-b') * ((2 * D * E * (2 * D * E) - 2 * b * 0 * 0) * (2 * D * E) -
        2 * b * (2 * D * E * 0 + 0 * (2 * D * E)) * 0) -
      ((0 * 0 - 2 * b * (D * E) * (D * E)) * (2 * D * E) -
        2 * b * (0 * (D * E) + D * E * 0) * 0) =
      4 * D * (D * D * (E * E * E))
    rw [hb_eq]; grind
  · change (-b') * ((2 * D * E * (2 * D * E) - 2 * b * 0 * 0) * 0 +
        (2 * D * E * 0 + 0 * (2 * D * E)) * (2 * D * E)) -
      ((0 * 0 - 2 * b * (D * E) * (D * E)) * 0 +
        (0 * (D * E) + D * E * 0) * (2 * D * E)) = 0
    grind

private theorem poly_d2_E2 (b b' D E w x0 : Int)
    (hb_eq : b = 2 * b' + 1) (hw : w = 2 * D * E) :
    smul (-b') (ofInt (B := 2 * b) w * ofInt w * unitG (2 * b) x0) -
      (⟨0, D * E⟩ : QElem (2 * b)) * ⟨0, D * E⟩ * unitG (2 * b) x0 =
    smul (2 * D * D * E * E) (unitG (2 * b) x0) := by
  rw [hw]
  dsimp only [unitG]
  apply QElem.ext <;> dsimp [QElem.sub, QElem.smul, QElem.ofInt, QElem.mul]
  · change (-b') * ((2 * D * E * (2 * D * E) - 2 * b * 0 * 0) * x0 -
        2 * b * (2 * D * E * 0 + 0 * (2 * D * E)) * 1) -
      ((0 * 0 - 2 * b * (D * E) * (D * E)) * x0 -
        2 * b * (0 * (D * E) + D * E * 0) * 1) =
      2 * D * D * E * E * x0
    rw [hb_eq]; grind
  · change (-b') * ((2 * D * E * (2 * D * E) - 2 * b * 0 * 0) * 1 +
        (2 * D * E * 0 + 0 * (2 * D * E)) * x0) -
      ((0 * 0 - 2 * b * (D * E) * (D * E)) * 1 +
        (0 * (D * E) + D * E * 0) * x0) =
      2 * D * D * E * E * 1
    rw [hb_eq]; grind

private theorem poly_d2_g3 (b D E M x0 mu q_M : Int)
    (hmu : x0 = 2 * mu) (h2b_eq : 2 * b = 2 * M * q_M - 4 * mu * mu)
    (hDE : M = D * D * (E * E * E)) :
    smul D (unitG (2 * b) x0 * unitG (2 * b) x0 * unitG (2 * b) x0) =
    smul (8 * mu * mu) (smul (2 * D) (unitG (2 * b) x0)) -
    smul (q_M * D * E) (smul (2 * D * D * E * E) (unitG (2 * b) x0)) -
    smul (2 * mu * q_M) (ofInt (4 * D * M)) := by
  dsimp only [unitG]
  apply QElem.ext <;> dsimp [QElem.sub, QElem.smul, QElem.ofInt, QElem.mul]
  · change D * ((x0 * x0 - 2 * b * 1 * 1) * x0 - 2 * b * (x0 * 1 + 1 * x0) * 1) =
      8 * mu * mu * (2 * D * x0) - q_M * D * E * (2 * D * D * E * E * x0) -
      2 * mu * q_M * (4 * D * M)
    rw [hmu, h2b_eq, hDE]; grind
  · change D * ((x0 * x0 - 2 * b * 1 * 1) * 1 + (x0 * 1 + 1 * x0) * x0) =
      8 * mu * mu * (2 * D * 1) - q_M * D * E * (2 * D * D * E * E * 1) -
      2 * mu * q_M * 0
    rw [hmu, h2b_eq, hDE]; grind

private theorem poly_d2_final (b D M x0 mu h k' : Int)
    (hmu : x0 = 2 * mu) (hmu_inv : h * mu - 1 = k' * M) :
    smul D (⟨4, 2 * h⟩ : QElem (2 * b)) =
    smul (-k') (ofInt (4 * D * M)) + smul 1 (smul (2 * D * h) (unitG (2 * b) x0)) := by
  dsimp only [unitG]
  apply QElem.ext <;> dsimp [QElem.add, QElem.smul, QElem.ofInt]
  · change D * 4 = -k' * (4 * D * M) + 1 * (2 * D * h * x0)
    rw [hmu]; grind
  · change D * (2 * h) = -k' * 0 + 1 * (2 * D * h * 1)
    grind

/-- Step B (d = 2): `D * β = D * ⟨4, 2 * h⟩` lies in `L^3` (`InLcube (2 * b) w x0`). -/
theorem D_beta_mem_L3_d2 {b h M D E w x0 k : Int}
    (_hD : 0 < D) (_hE : 0 < E)
    (_hM : M = b * h * h + 2) (hDE : M = D * D * (E * E * E))
    (hw : w = 2 * D * E)
    (hx : h * x0 = 2 + k * M)
    (h2M_dvd : 2 * M ∣ x0 * x0 + 2 * b)
    (hx0even : (2 : Int) ∣ x0)
    (hbodd : ¬ (2 : Int) ∣ b)
    (hModd : ¬ (2 : Int) ∣ M)
    (hk_even : (2 : Int) ∣ k) :
    InLcube (2 * b) w x0 (smul D (⟨4, 2 * h⟩ : QElem (2 * b))) := by
  rcases hx0even with ⟨mu, hmu⟩
  rcases hk_even with ⟨k', hk'⟩
  rcases h2M_dvd with ⟨q_M, hq_M⟩
  have hb_odd_eq : b = 2 * (b / 2) + 1 := by
    have h0 := Int.emod_nonneg b (by omega : (2 : Int) ≠ 0)
    have hlt := Int.emod_lt_of_pos b (by omega : (0 : Int) < 2)
    have hne : b % 2 ≠ 0 := fun hz => hbodd ((Int.dvd_iff_emod_eq_zero).mpr hz)
    omega
  let b' : Int := b / 2
  have hb_eq : b = 2 * b' + 1 := hb_odd_eq
  have hmu_inv : h * mu - 1 = k' * M := by
    have h1 : 2 * (h * mu - 1) = 2 * (k' * M) := by rw [hmu, hk'] at hx; grind
    exact Int.eq_of_mul_eq_mul_left (by omega) h1
  have hcop : Coprime (D * E * E) (8 * mu * mu) := by
    intro g hgDE2 hg8mu2
    have hgM : g ∣ M := by
      rcases hgDE2 with ⟨t, ht⟩
      exact ⟨D * E * t, by rw [hDE]; grind⟩
    have hg_odd : ¬ (2 : Int) ∣ g := not_two_dvd_of_dvd_odd hgM hModd
    rcases hgM with ⟨kgM, hkgM⟩
    rcases hg8mu2 with ⟨kg8, hkg8⟩
    have hg8 : g ∣ 8 := by
      refine ⟨kg8 * (h * h) - 8 * kgM * k' * (h * mu + 1), ?_⟩
      grind
    have hg4 : g ∣ 4 := odd_dvd_x0 hg_odd (by rcases hg8 with ⟨t, ht⟩; exact ⟨t, by grind⟩)
    have hg2 : g ∣ 2 := odd_dvd_x0 hg_odd (by rcases hg4 with ⟨t, ht⟩; exact ⟨t, by grind⟩)
    have hg1 : g ∣ 1 := odd_dvd_x0 hg_odd (by rcases hg2 with ⟨t, ht⟩; exact ⟨t, by grind⟩)
    exact int_dvd_one hg1
  rcases coprime_bezout hcop with ⟨p_b, q_b, hpq_b⟩
  let C_4DM : Int := -k' + h * (2 * q_b * mu * q_M)
  let C_DE2 : Int := h * (p_b + q_b * q_M * D * E)
  let C_g3  : Int := h * (q_b * D)
  let c0 : Int := -C_4DM * b' - C_4DM * (mu * mu)
  let c1 : Int := C_4DM * (2 * mu * D * E) - C_DE2 * b' - C_DE2 * (mu * mu)
  let c2 : Int := -C_4DM * (D * E * D * E) + C_DE2 * (2 * mu * D * E)
  let c3 : Int := -C_DE2 * (D * E * D * E) + C_g3
  refine ⟨c0, c1, c2, c3, ?_⟩
  have h2b_eq : 2 * b = 2 * M * q_M - 4 * mu * mu := by rw [hmu] at hq_M; grind
  let uω : QElem (2 * b) := ⟨0, D * E⟩
  let gL : QElem (2 * b) := unitG (2 * b) x0
  have huω_eq : uω = smul (D * E) gL - smul mu (ofInt w) := by
    dsimp only [uω, gL, unitG]
    rw [hmu, hw]; z_ring
  have hE1 := poly_d2_E1 b b' D E M w hb_eq hw hDE
  have hE2 := poly_d2_E2 b b' D E w x0 hb_eq hw
  have hg3_id := poly_d2_g3 b D E M x0 mu q_M hmu h2b_eq hDE
  have hRHS_eq :
      smul c0 (ofInt (w * w * w)) +
      smul c1 (mul (ofInt (w * w)) gL) +
      smul c2 (mul (ofInt w) (mul gL gL)) +
      smul c3 (mul (mul gL gL) gL) =
      smul C_4DM (smul (-b') (ofInt w * ofInt w * ofInt w) - uω * uω * ofInt w) +
      smul C_DE2 (smul (-b') (ofInt w * ofInt w * gL) - uω * uω * gL) +
      smul (h * q_b) (smul D (gL * gL * gL)) := by
    rw [huω_eq]
    dsimp only [c0, c1, c2, c3, C_g3]
    z_ring
  rw [hRHS_eq, hE1, hE2, hg3_id]
  have hcomb :
      smul C_4DM (ofInt (4 * D * M)) +
      smul C_DE2 (smul (2 * D * D * E * E) gL) +
      smul (h * q_b) (smul (8 * mu * mu) (smul (2 * D) gL) -
        smul (q_M * D * E) (smul (2 * D * D * E * E) gL) -
        smul (2 * mu * q_M) (ofInt (4 * D * M))) =
      smul (-k') (ofInt (4 * D * M)) +
      smul (p_b * (D * E * E) + q_b * (8 * mu * mu)) (smul (2 * D * h) gL) := by
    dsimp only [C_4DM, C_DE2]
    z_ring
  rw [hcomb, hpq_b]
  exact poly_d2_final b D M x0 mu h k' hmu hmu_inv

private theorem inJbarSq_of_conj_mul {B a x c : Int} (hdisc : x * x + B = a * c)
    {j1 j2 : QElem B} (h1 : InLat B a x j1) (h2 : InLat B a x j2) :
    InJbarSq B a x (conj j1 * conj j2) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  constructor
  · refine ⟨a * k1 * k2 - c * j1.im * j2.im, ?_⟩
    simp only [mul, conj, HMul.hMul, Mul.mul]; grind
  · refine ⟨2 * x * k1 * k2 + c * (k1 * j2.im + k2 * j1.im), ?_⟩
    simp only [mul, conj, HMul.hMul, Mul.mul]; grind

private theorem inJcube_of_mul3 {B a x : Int}
    {j1 j2 j3 : QElem B} (h1 : InLat B a x j1) (h2 : InLat B a x j2) (h3 : InLat B a x j3) :
    InJcube B a x (j1 * j2 * j3) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  rcases h3 with ⟨k3, hk3⟩
  refine ⟨k1 * k2 * k3,
          k1 * k2 * j3.im + k1 * j2.im * k3 + j1.im * k2 * k3,
          k1 * j2.im * j3.im + j1.im * k2 * j3.im + j1.im * j2.im * k3,
          j1.im * j2.im * j3.im, ?_⟩
  dsimp only [unitG]
  apply QElem.ext <;>
    simp only [smul, ofInt, add, mul, HAdd.hAdd, Add.add, HMul.hMul, Mul.mul] <;>
    grind

private theorem mul_left_cancel_qelem {B : Int} (hB : 0 < B) {a z w : QElem B} (ha : a ≠ 0)
    (h : a * z = a * w) : z = w := by
  have hna : norm a ≠ 0 := fun h0 => ha ((norm_eq_zero_iff hB a).mp h0)
  have h2 : conj a * (a * z) = conj a * (a * w) := congrArg (conj a * ·) h
  rw [← mul_assoc, ← mul_assoc, mul_comm (conj a) a, mul_conj, ofInt_mul, ofInt_mul] at h2
  exact smul_cancel hna h2

/-- Helper: given `z' ∈ L'` with `norm z' = w * a` and `z' * conj u' = smul w (x + ω)` (so
    every `l ∈ L'` lifts to `j ∈ J = Lat(a, x)` via `z' * conj l = smul w j`), lift
    `β' ∈ L'^2` and `D * β' ∈ L'^3` to `t ∈ J^3`, `s ∈ J̄^2` satisfying `t^2 * s^3 = d * a^6 * α'`. -/
private theorem assemble_two_lattice {d B a x c w D E : Int}
    (hd : d = 1 ∨ d = 2) (hB : 0 < B) (hw : 0 < w) (hD : 0 < D) (hE : 0 < E)
    (hred : ReducedQuadParam B a x c)
    (hbodd_d2 : d = 2 → ∃ b : Int, B = 2 * b ∧ b = 2 * (b / 2) + 1)
    (z' gL' α' β' : QElem B)
    (hβ' : β' = smul d α')
    (hnorm_z' : norm z' = w * a)
    (hnorm_β' : norm β' = d * d * d * (D * D * (E * E * E)))
    (hw_eq : w = d * D * E)
    (hJ1 : ∃ j1 : QElem B, InLat B a x j1 ∧ z' * ofInt w = smul w j1)
    (hJ2 : ∃ j2 : QElem B, InLat B a x j2 ∧ z' * conj gL' = smul w j2)
    (hβ_L2 : ∃ A Bq C : Int, β' =
      smul A (ofInt w * ofInt w) + smul Bq (ofInt w * gL') + smul C (gL' * gL'))
    (hDβ_L3 : ∃ c0 c1 c2 c3 : Int, smul D β' =
      smul c0 (ofInt (w * w * w)) +
      smul c1 (mul (ofInt (w * w)) gL') +
      smul c2 (mul (ofInt w) (mul gL' gL')) +
      smul c3 (mul (mul gL' gL') gL')) :
    ∃ t s : QElem B,
      InJcube B a x t ∧
      InIJbarSq B d a x s ∧
      t * t * (s * s * s) = smul (d * a * a * a * a * a * a) α' ∧
      norm t = a * a * a * D ∧
      norm s = d * a * a * E := by
  have hdisc : x * x + B = a * c := by have := hred.2.2.2.2.1; omega
  have ha_pos : 0 < a := by have := hred.1; omega
  have hd_pos : 0 < d := by rcases hd with rfl | rfl <;> omega
  rcases hJ1 with ⟨j1, hj1, he1⟩
  rcases hJ2 with ⟨j2, hj2, he2⟩
  rcases hβ_L2 with ⟨A, Bq, C, hβ_eq⟩
  rcases hDβ_L3 with ⟨c0, c1, c2, c3, hDβ_eq⟩
  -- Construct t ∈ J^3 and s ∈ J̄^2
  let t : QElem B :=
    smul c0 (j1 * j1 * j1) + smul c1 (j1 * j1 * j2) +
    smul c2 (j1 * j2 * j2) + smul c3 (j2 * j2 * j2)
  let s : QElem B :=
    smul A (conj j1 * conj j1) + smul Bq (conj j1 * conj j2) + smul C (conj j2 * conj j2)
  have ht_in : InJcube B a x t := by
    dsimp only [t]
    exact inSpan4_add (inSpan4_add (inSpan4_add
      (inSpan4_smul c0 (inJcube_of_mul3 hj1 hj1 hj1))
      (inSpan4_smul c1 (inJcube_of_mul3 hj1 hj1 hj2)))
      (inSpan4_smul c2 (inJcube_of_mul3 hj1 hj2 hj2)))
      (inSpan4_smul c3 (inJcube_of_mul3 hj2 hj2 hj2))
  have hs_jbar2 : InJbarSq B a x s := by
    dsimp only [s]
    exact inJbarSq_add (inJbarSq_add
      (inJbarSq_smul (inJbarSq_of_conj_mul hdisc hj1 hj1))
      (inJbarSq_smul (inJbarSq_of_conj_mul hdisc hj1 hj2)))
      (inJbarSq_smul (inJbarSq_of_conj_mul hdisc hj2 hj2))
  -- Verify smul (w^3) t = z'^3 * conj (smul D β')
  have ht_eq : smul (w * w * w) t = z' * z' * z' * conj (smul D β') := by
    have hL : smul (w * w * w) t =
        smul c0 (smul w j1 * smul w j1 * smul w j1) +
        smul c1 (smul w j1 * smul w j1 * smul w j2) +
        smul c2 (smul w j1 * smul w j2 * smul w j2) +
        smul c3 (smul w j2 * smul w j2 * smul w j2) := by
      dsimp only [t]; z_ring
    rw [hL, ← he1, ← he2, hDβ_eq]
    z_ring
  -- Verify smul (w^2) s = (conj z')^2 * β'
  have hs_eq : smul (w * w) s = conj z' * conj z' * β' := by
    have he1c : conj z' * ofInt w = smul w (conj j1) := by
      have := congrArg conj he1
      have h1 : conj (z' * ofInt w) = conj z' * ofInt w := by z_ring
      have h2 : conj (smul w j1) = smul w (conj j1) := by z_ring
      rw [h1, h2] at this; exact this
    have he2c : conj z' * gL' = smul w (conj j2) := by
      have := congrArg conj he2
      have h1 : conj (z' * conj gL') = conj z' * gL' := by z_ring
      have h2 : conj (smul w j2) = smul w (conj j2) := by z_ring
      rw [h1, h2] at this; exact this
    have hL : smul (w * w) s =
        smul A (smul w (conj j1) * smul w (conj j1)) +
        smul Bq (smul w (conj j1) * smul w (conj j2)) +
        smul C (smul w (conj j2) * smul w (conj j2)) := by
      dsimp only [s]; z_ring
    rw [hL, ← he1c, ← he2c, hβ_eq]
    z_ring
  -- Derive β' * t = z'^3
  have hβt : β' * t = z' * z' * z' := by
    have hw3_ne : w * w * w ≠ 0 := by
      have hw2 := Int.mul_pos hw hw; have := Int.mul_pos hw2 hw; omega
    apply smul_cancel hw3_ne
    have h1 : smul (w * w * w) (β' * t) = β' * smul (w * w * w) t := by z_ring
    rw [h1, ht_eq]
    have h2 : β' * (z' * z' * z' * conj (smul D β')) =
        smul D (β' * conj β') * (z' * z' * z') := by z_ring
    rw [h2, mul_conj, hnorm_β']
    have hDw : D * (d * d * d * (D * D * (E * E * E))) = w * w * w := by rw [hw_eq]; grind
    apply QElem.ext <;> simp only [smul, ofInt, mul, HMul.hMul, Mul.mul] <;> grind
  -- Compute norm t = a^3 * D
  have hnorm_t : norm t = a * a * a * D := by
    have h1 := congrArg norm hβt
    rw [norm_mul, norm_mul, norm_mul, hnorm_z', hnorm_β'] at h1
    have hβ_ne : d * d * d * (D * D * (E * E * E)) ≠ 0 := by
      have hM_pos : 0 < D * D * (E * E * E) :=
        Int.mul_pos (Int.mul_pos hD hD) (Int.mul_pos (Int.mul_pos hE hE) hE)
      have hd3 := Int.mul_pos (Int.mul_pos hd_pos hd_pos) hd_pos
      have := Int.mul_pos hd3 hM_pos; omega
    apply Int.eq_of_mul_eq_mul_left hβ_ne
    rw [hw_eq] at h1; grind
  -- Compute norm s = d * a^2 * E
  have hnorm_s : norm s = d * a * a * E := by
    have h1 := congrArg norm hs_eq
    rw [norm_smul, norm_mul, norm_mul, norm_conj, hnorm_z', hnorm_β'] at h1
    have hw4_ne : (w * w) * (w * w) ≠ 0 := by
      have hw2 := Int.mul_pos hw hw; have := Int.mul_pos hw2 hw2; omega
    apply Int.eq_of_mul_eq_mul_left hw4_ne
    rw [hw_eq] at h1; grind
  -- Upgrade s ∈ J̄^2 to s ∈ I · J̄^2 (trivial for d = 1; Lemma 16.3 for d = 2!)
  have hs_in : InIJbarSq B d a x s := by
    rcases hd with rfl | rfl
    · refine ⟨s, 0, hs_jbar2, ⟨⟨0, by z_simp⟩, ⟨0, by z_simp⟩⟩, ?_⟩
      z_ring
    · rcases hbodd_d2 rfl with ⟨b, rfl, hbodd⟩
      have hdiv_norm : 2 ∣ norm s / (a * a) := by
        rw [hnorm_s]
        have ha2_ne : a * a ≠ 0 := by have := Int.mul_pos ha_pos ha_pos; omega
        have heq : 2 * a * a * E = (a * a) * (2 * E) := by grind
        rw [heq, Int.mul_ediv_cancel_left (2 * E) ha2_ne]
        exact ⟨E, rfl⟩
      exact (step2_I_Jbar2_iff_even_norm hred hbodd s).mpr ⟨hs_jbar2, hdiv_norm⟩
  -- Compute t^2 * s^3 = smul (d * a^6) α'
  have hmain : t * t * (s * s * s) = smul (d * a * a * a * a * a * a) α' := by
    have hβ_ne : β' ≠ 0 := by
      intro h0
      have h0n : norm β' = 0 := by rw [h0]; z_simp
      rw [hnorm_β'] at h0n
      have hM_pos : 0 < D * D * (E * E * E) :=
        Int.mul_pos (Int.mul_pos hD hD) (Int.mul_pos (Int.mul_pos hE hE) hE)
      have hd3 := Int.mul_pos (Int.mul_pos hd_pos hd_pos) hd_pos
      have : 0 < d * d * d * (D * D * (E * E * E)) := Int.mul_pos hd3 hM_pos
      omega
    have hβ2_ne : β' * β' ≠ 0 := by
      intro h0
      have h0n : norm (β' * β') = 0 := by rw [h0]; z_simp
      rw [norm_mul] at h0n
      have hbp : 0 < norm β' := norm_pos_of_ne_zero hB hβ_ne
      have : 0 < norm β' * norm β' := Int.mul_pos hbp hbp
      omega
    have hw6_ne : w * w * w * w * w * w ≠ 0 := by
      have hw2 := Int.mul_pos hw hw; have hw4 := Int.mul_pos hw2 hw2
      have hpos := Int.mul_pos hw4 hw2
      have heq : w * w * w * w * w * w = (w * w * (w * w)) * (w * w) := by grind
      rw [heq]; omega
    apply mul_left_cancel_qelem hB hβ2_ne
    apply smul_cancel hw6_ne
    have hL : smul (w * w * w * w * w * w) (β' * β' * (t * t * (s * s * s))) =
        (β' * t) * (β' * t) * (smul (w * w) s * smul (w * w) s * smul (w * w) s) := by
      z_ring
    rw [hL, hβt, hs_eq]
    have hzz : z' * conj z' = ofInt (w * a) := by rw [mul_conj, hnorm_z']
    have hR : (z' * z' * z') * (z' * z' * z') *
        (conj z' * conj z' * β' * (conj z' * conj z' * β') * (conj z' * conj z' * β')) =
        (z' * conj z') * (z' * conj z') * (z' * conj z') *
        (z' * conj z') * (z' * conj z') * (z' * conj z') * (β' * β' * β') := by
      z_ring
    rw [hR, hzz, hβ']
    z_ring
  exact ⟨t, s, ht_in, hs_in, hmain, hnorm_t, hnorm_s⟩

private theorem two_dvd_of_two_dvd_mul_odd {a m : Int}
    (hodd : ¬ (2 : Int) ∣ m) (h2 : (2 : Int) ∣ m * a) : (2 : Int) ∣ a := by
  by_cases ha : (2 : Int) ∣ a
  · exact ha
  · exfalso
    have ha_odd : a = 2 * (a / 2) + 1 := by
      have h0 := Int.emod_nonneg a (by omega : (2 : Int) ≠ 0)
      have hlt := Int.emod_lt_of_pos a (by omega : (0 : Int) < 2)
      have hne : a % 2 ≠ 0 := fun hz => ha ((Int.dvd_iff_emod_eq_zero).mpr hz)
      omega
    have hm_odd : m = 2 * (m / 2) + 1 := by
      have h0 := Int.emod_nonneg m (by omega : (2 : Int) ≠ 0)
      have hlt := Int.emod_lt_of_pos m (by omega : (0 : Int) < 2)
      have hne : m % 2 ≠ 0 := fun hz => hodd ((Int.dvd_iff_emod_eq_zero).mpr hz)
      omega
    rcases h2 with ⟨t, ht⟩
    have : m * a = 2 * (2 * (m / 2) * (a / 2) + m / 2 + a / 2) + 1 := by
      rw [hm_odd, ha_odd]; grind
    omega

private theorem lift_one_mul_L2 {b w x0 h A Bq C : Int}
    (h1 : (⟨1, h⟩ : QElem b) =
      smul A (ofInt w * ofInt w) + smul Bq (ofInt w * unitG b x0) +
        smul C (unitG b x0 * unitG b x0)) :
    smul 1 (⟨1, h⟩ : QElem (1 * b)) =
      smul A (ofInt w * ofInt w) + smul Bq (ofInt w * unitG (1 * b) x0) +
        smul C (unitG (1 * b) x0 * unitG (1 * b) x0) := by
  have hre := congrArg QElem.re h1
  have him := congrArg QElem.im h1
  apply QElem.ext
  · change 1 * 1 = A * (w * w - 1 * b * 0 * 0) + Bq * (w * x0 - 1 * b * 0 * 1) + C * (x0 * x0 - 1 * b * 1 * 1)
    change 1 = A * (w * w - b * 0 * 0) + Bq * (w * x0 - b * 0 * 1) + C * (x0 * x0 - b * 1 * 1) at hre
    grind
  · change 1 * h = A * (w * 0 + 0 * w) + Bq * (w * 1 + 0 * x0) + C * (x0 * 1 + 1 * x0)
    change h = A * (w * 0 + 0 * w) + Bq * (w * 1 + 0 * x0) + C * (x0 * 1 + 1 * x0) at him
    grind

private theorem lift_one_mul_L3 {b D w x0 h c0 c1 c2 c3 : Int}
    (h1 : smul D (⟨1, h⟩ : QElem b) =
      smul c0 (ofInt (w * w * w)) +
      smul c1 (mul (ofInt (w * w)) (unitG b x0)) +
      smul c2 (mul (ofInt w) (mul (unitG b x0) (unitG b x0))) +
      smul c3 (mul (mul (unitG b x0) (unitG b x0)) (unitG b x0))) :
    smul D (smul 1 (⟨1, h⟩ : QElem (1 * b))) =
      smul c0 (ofInt (w * w * w)) +
      smul c1 (mul (ofInt (w * w)) (unitG (1 * b) x0)) +
      smul c2 (mul (ofInt w) (mul (unitG (1 * b) x0) (unitG (1 * b) x0))) +
      smul c3 (mul (mul (unitG (1 * b) x0) (unitG (1 * b) x0)) (unitG (1 * b) x0)) := by
  have hre := congrArg QElem.re h1
  have him := congrArg QElem.im h1
  apply QElem.ext
  · change D * (1 * 1) = c0 * (w * w * w) + c1 * (w * w * x0 - 1 * b * 0 * 1) +
      c2 * (w * (x0 * x0 - 1 * b * 1 * 1) - 1 * b * 0 * (x0 * 1 + 1 * x0)) +
      c3 * ((x0 * x0 - 1 * b * 1 * 1) * x0 - 1 * b * (x0 * 1 + 1 * x0) * 1)
    change D * 1 = c0 * (w * w * w) + c1 * (w * w * x0 - b * 0 * 1) +
      c2 * (w * (x0 * x0 - b * 1 * 1) - b * 0 * (x0 * 1 + 1 * x0)) +
      c3 * ((x0 * x0 - b * 1 * 1) * x0 - b * (x0 * 1 + 1 * x0) * 1) at hre
    grind
  · change D * (1 * h) = c0 * 0 + c1 * (w * w * 1 + 0 * x0) +
      c2 * (w * (x0 * 1 + 1 * x0) + 0 * (x0 * x0 - 1 * b * 1 * 1)) +
      c3 * ((x0 * x0 - 1 * b * 1 * 1) * 1 + (x0 * 1 + 1 * x0) * x0)
    change D * h = c0 * 0 + c1 * (w * w * 1 + 0 * x0) +
      c2 * (w * (x0 * 1 + 1 * x0) + 0 * (x0 * x0 - b * 1 * 1)) +
      c3 * ((x0 * x0 - b * 1 * 1) * 1 + (x0 * 1 + 1 * x0) * x0) at him
    grind

private theorem hv_eq_branch1_g {B w x0 A_z Bz C_u Dv q : Int}
    (hdet : A_z * Dv - Bz * C_u = -1) :
    unitG B x0 =
    smul (C_u + q * (-A_z)) ⟨A_z * w + Bz * x0, Bz⟩ +
    smul (-A_z) (⟨C_u * w + Dv * x0, Dv⟩ - smul q ⟨A_z * w + Bz * x0, Bz⟩) := by
  dsimp only [unitG]; z_ring

private theorem hv_eq_branch2_g {B w x0 A_z Bz C_u Dv q : Int}
    (hdet : A_z * Dv - Bz * C_u = -1) :
    unitG B x0 =
    smul (C_u - A_z * (q + 1)) ⟨A_z * w + Bz * x0, Bz⟩ +
    smul A_z (smul (q + 1) ⟨A_z * w + Bz * x0, Bz⟩ - ⟨C_u * w + Dv * x0, Dv⟩) := by
  dsimp only [unitG]; z_ring

private theorem norm_beta_sigma_helper {d b h n D E σ : Int}
    (hn : n = b * h * h) (hM_eq : n + d = D * D * (E * E * E))
    (hσ : σ = 1 ∨ σ = -1) :
    norm (smul d (⟨d, σ * h⟩ : QElem (d * b))) = d * d * d * (D * D * (E * E * E)) := by
  rw [norm_smul]; dsimp [norm]
  rcases hσ with rfl | rfl <;> (rw [← hM_eq, hn]; grind)

/-- **Lemma 16.2 (`two_lattice_factorization`)** — Complete 100% Unconditional,
    Class-Number-Independent Two-Lattice Ideal Factorization.

    For `d ∈ {1, 2}`, `b > 0`, `h ≠ 0`, `n = b h^2` (`4 ∣ n` if `d = 1`, `n` odd if `d = 2`),
    and `n + d = D^2 E^3` (`D, E > 0`), there exist reduced binary quadratic form parameters
    `(a, x, c)` for `B = d * b`, a sign `σ ∈ {1, -1}`, and elements `t ∈ J^3`, `s ∈ I · J̄^2`
    (with `J = Z a + Z(x + ω)`) satisfying:
      - `t^2 * s^3 = d * a^6 * (d + σ h ω)`
      - `N(t) = a^3 * D`
      - `N(s) = d * a^2 * E`. -/
theorem two_lattice_factorization {d b h n D E : Int}
    (hd : d = 1 ∨ d = 2) (hb : 0 < b) (_hh : h ≠ 0)
    (hn : n = b * h * h)
    (hpar : (d = 1 → 4 ∣ n) ∧ (d = 2 → ¬ (2 : Int) ∣ n))
    (hD : 0 < D) (hE : 0 < E)
    (hM_eq : n + d = D * D * (E * E * E)) :
    ∃ (a x c σ : Int) (t s : QElem (d * b)),
      (σ = 1 ∨ σ = -1) ∧
      ReducedQuadParam (d * b) a x c ∧
      InJcube (d * b) a x t ∧
      InIJbarSq (d * b) d a x s ∧
      t * t * (s * s * s) = smul (d * a * a * a * a * a * a) ⟨d, σ * h⟩ ∧
      norm t = a * a * a * D ∧
      norm s = d * a * a * E := by
  let B : Int := d * b
  let M : Int := n + d
  have hM_DE : M = D * D * (E * E * E) := hM_eq
  let w : Int := d * D * E
  have hB : 0 < B := by rcases hd with rfl | rfl <;> dsimp [B] <;> omega
  have hd_pos : 0 < d := by rcases hd with rfl | rfl <;> omega
  have hw_pos : 0 < w := by
    have hDE := Int.mul_pos hD hE
    dsimp [w]; rw [Int.mul_assoc]; exact Int.mul_pos hd_pos hDE
  have hM_def : M = b * h * h + d := by dsimp [M]; rw [hn]
  have hModd : ¬ (2 : Int) ∣ M := by
    intro h2M
    rcases hd with rfl | rfl
    · rcases hpar.1 rfl with ⟨k1, hk1⟩
      rcases h2M with ⟨k2, hk2⟩
      dsimp [M] at hk2; omega
    · rcases h2M with ⟨k2, hk2⟩
      apply hpar.2 rfl
      refine ⟨k2 - 1, ?_⟩
      dsimp [M] at hk2; omega
  have hbodd_d2 : d = 2 → ¬ (2 : Int) ∣ b := by
    intro hd2 ⟨kb, hkb⟩
    apply hpar.2 hd2
    exact ⟨kb * h * h, by rw [hn, hkb]; grind⟩
  have hcop_hM : Coprime h M := by
    intro g hgh hgM
    have hgn : g ∣ n := by rcases hgh with ⟨k, hk⟩; exact ⟨b * k * h, by rw [hn, hk]; grind⟩
    have hgd : g ∣ d := by
      rcases hgM with ⟨k1, hk1⟩; rcases hgn with ⟨k2, hk2⟩
      exact ⟨k1 - k2, by dsimp [M] at hk1; grind⟩
    have hg_odd : ¬ (2 : Int) ∣ g := not_two_dvd_of_dvd_odd hgM hModd
    rcases hd with rfl | rfl
    · exact int_dvd_one hgd
    · exact int_dvd_one (odd_dvd_x0 hg_odd (by rcases hgd with ⟨t, ht⟩; exact ⟨t, by grind⟩))
  -- Step 1: exists_x0 and w ∣ x0^2 + B
  rcases exists_x0 hd hb hM_def hModd hcop_hM with
    ⟨x0, hx0_cong, hM_dvd_x0, hcop_x0M, _, _, hx0even⟩
  have hw_dvd_x0 : w ∣ x0 * x0 + B :=
    w_dvd_x0_sq hd hM_DE hModd hM_dvd_x0 hx0even
  -- Step 2: shortest_data + gcd_w_2x0_c_r_general + hgcd0_of_scalars + reduce_shortest
  rcases shortest_data hB hw_pos hw_dvd_x0 with
    ⟨z, u, A_z, Bz, C_u, Dv, c_r, a, x0g, c0,
     hz_eq, hu_eq, hzL, huL, hz_ne, hdet_w, hc_r, hzu, hNz, hNu, hg0, ha_pos, _, hmin⟩
  have hdet : A_z * Dv - Bz * C_u = -1 := by
    have : w * (A_z * Dv - Bz * C_u) = w * (-1) := by grind
    exact Int.eq_of_mul_eq_mul_left (by omega) this
  have hzz_s : (A_z * w + Bz * x0) * (A_z * w + Bz * x0) + B * Bz * Bz = w * a := by
    rw [hz_eq] at hNz; dsimp [norm] at hNz; exact hNz
  have hzu_s : (A_z * w + Bz * x0) * (C_u * w + Dv * x0) + B * Bz * Dv = w * x0g := by
    have := congrArg QElem.re hzu
    rw [hz_eq, hu_eq] at this
    simp only [mul, conj, smul, HMul.hMul, Mul.mul] at this
    grind
  have hgcdL := gcd_w_2x0_c_r_general hd hM_eq rfl hbodd_d2 hModd hx0even hcop_x0M hc_r
  have hgcd0 := hgcd0_of_scalars hw_pos hdet hzz_s hzu_s hc_r hg0 ha_pos hgcdL
  -- Step 3: Get β ∈ L^2 and D * β ∈ L^3
  rcases hx0_cong with ⟨k, hk⟩
  have hx_eq : h * x0 = d + k * M := by grind
  have hβ_L2_d12 : ∃ A Bq C : Int, smul d (⟨d, h⟩ : QElem B) =
      smul A (ofInt w * ofInt w) + smul Bq (ofInt w * unitG B x0) +
        smul C (unitG B x0 * unitG B x0) := by
    rcases hd with rfl | rfl
    · have hw1 : w = D * E := by dsimp [w]; rw [Int.one_mul]
      have h1 := beta_mem_L2_d1 hD hE hM_def hM_DE hw1 hx_eq
        (by dsimp [B] at hc_r; rw [Int.one_mul] at hc_r; exact hc_r) hModd
      rcases h1 with ⟨A, Bq, C, h1⟩
      exact ⟨A, Bq, C, lift_one_mul_L2 h1⟩
    · have hk_even : (2 : Int) ∣ k := by
        rcases hx0even rfl with ⟨mu, hmu⟩
        have h2kM : (2 : Int) ∣ k * M := ⟨h * mu - 1, by rw [hmu] at hx_eq; grind⟩
        by_cases hk2 : (2 : Int) ∣ k
        · exact hk2
        · exfalso
          have hk_odd : k = 2 * (k / 2) + 1 := by
            have h0 := Int.emod_nonneg k (by omega : (2 : Int) ≠ 0)
            have hlt := Int.emod_lt_of_pos k (by omega : (0 : Int) < 2)
            have hne : k % 2 ≠ 0 := fun hz => hk2 ((Int.dvd_iff_emod_eq_zero).mpr hz)
            omega
          have hM_odd : M = 2 * (M / 2) + 1 := by
            have h0 := Int.emod_nonneg M (by omega : (2 : Int) ≠ 0)
            have hlt := Int.emod_lt_of_pos M (by omega : (0 : Int) < 2)
            have hne : M % 2 ≠ 0 := fun hz => hModd ((Int.dvd_iff_emod_eq_zero).mpr hz)
            omega
          rcases h2kM with ⟨t, ht⟩
          have : k * M = 2 * (2 * (k / 2) * (M / 2) + k / 2 + M / 2) + 1 := by
            rw [hk_odd, hM_odd]; grind
          omega
      have h2 := beta_mem_L2_d2 hD hE hM_def hM_DE rfl hx_eq hc_r (hx0even rfl) hModd hcop_hM hk_even
      rcases h2 with ⟨A, Bq, C, h2⟩
      refine ⟨A, Bq, C, ?_⟩
      have hsm : smul 2 (⟨2, h⟩ : QElem (2 * b)) = ⟨4, 2 * h⟩ := by z_ring
      rw [hsm]; exact h2
  have hDβ_L3_d12 : InLcube B w x0 (smul D (smul d (⟨d, h⟩ : QElem B))) := by
    rcases hd with rfl | rfl
    · have hw1 : w = D * E := by dsimp [w]; rw [Int.one_mul]
      have h1 := D_beta_mem_L3_d1 hD hE hM_def hM_DE hw1 hx_eq
        (by rw [Int.one_mul] at hM_dvd_x0; exact hM_dvd_x0) hModd
      rcases h1 with ⟨c0, c1, c2, c3, h1⟩
      exact ⟨c0, c1, c2, c3, lift_one_mul_L3 h1⟩
    · have hk_even : (2 : Int) ∣ k := by
        rcases hx0even rfl with ⟨mu, hmu⟩
        exact two_dvd_of_two_dvd_mul_odd hModd ⟨h * mu - 1, by rw [hmu] at hx_eq; grind⟩
      have h2M_dvd : 2 * M ∣ x0 * x0 + 2 * b := by
        rcases hM_dvd_x0 with ⟨k1, hk1⟩
        rcases hx0even rfl with ⟨mu, hmu⟩
        have h2_dvd : (2 : Int) ∣ M * k1 := ⟨2 * mu * mu + b, by rw [← hk1, hmu]; grind⟩
        rcases two_dvd_of_two_dvd_mul_odd hModd h2_dvd with ⟨k2, hk2⟩
        exact ⟨k2, by rw [hk1, hk2]; grind⟩
      have h2 := D_beta_mem_L3_d2 hD hE hM_def hM_DE rfl hx_eq h2M_dvd (hx0even rfl)
        (hbodd_d2 rfl) hModd hk_even
      have hsm : smul 2 (⟨2, h⟩ : QElem (2 * b)) = ⟨4, 2 * h⟩ := by z_ring
      rw [hsm]; exact h2
  -- Helper: norm of smul d ⟨d, σ * h⟩
  have hnorm_β_σ : ∀ σ : Int, σ = 1 ∨ σ = -1 →
      norm (smul d (⟨d, σ * h⟩ : QElem B)) = d * d * d * (D * D * (E * E * E)) :=
    fun σ hσ => norm_beta_sigma_helper hn hM_eq hσ
  have hbodd_pack : d = 2 → ∃ b' : Int, B = 2 * b' ∧ b' = 2 * (b' / 2) + 1 := by
    intro hd2
    refine ⟨b, by dsimp [B]; rw [hd2], ?_⟩
    have hnb := hbodd_d2 hd2
    have h0 := Int.emod_nonneg b (by omega : (2 : Int) ≠ 0)
    have hlt := Int.emod_lt_of_pos b (by omega : (0 : Int) < 2)
    have hne : b % 2 ≠ 0 := fun hz => hnb ((Int.dvd_iff_emod_eq_zero).mpr hz)
    omega
  -- Step 4: Dispatch on the two branches of reduce_shortest!
  have hred_cases := reduce_shortest hw_pos ha_pos z u hzL huL hzu hNz hg0 hgcd0 hmin
  rcases hred_cases with ⟨x, c, hx_eq_r, _, _, hzu_red, _, _, hred⟩ |
                         ⟨x, c, hx_eq_r, _, hzu_red, _, _, hred⟩
  · -- Branch 1 (no flip, σ = 1, z' = z, gL' = unitG B x0)
    have hInA : InLat B a x (ofInt a) := ⟨1, by dsimp [ofInt]; grind⟩
    have hInG : InLat B a x (unitG B x) := ⟨0, by dsimp [unitG]; grind⟩
    have hJ1 : ∃ j1 : QElem B, InLat B a x j1 ∧ z * ofInt w = smul w j1 := by
      let q : Int := x0g / a
      let u' : QElem B := u - smul q z
      let pv : Int := -Dv + q * Bz
      let qv : Int := Bz
      have hv_eq : ofInt (B := B) w = smul pv z + smul qv u' := by
        dsimp only [pv, qv, u']
        rw [hz_eq, hu_eq]
        apply QElem.ext <;> simp only [add, sub, smul, ofInt, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub] <;> grind
      refine ⟨smul pv (ofInt a) + smul qv (unitG B x),
              inLat_add (inLat_smul pv hInA) (inLat_smul qv hInG), ?_⟩
      have hconj_w : conj (ofInt (B := B) w) = ofInt w := by z_ring
      rw [← hconj_w, hv_eq]
      have hzz : z * conj z = smul w (ofInt a) := by
        rw [mul_conj, hNz]; apply QElem.ext <;> dsimp [smul, ofInt] <;> grind
      have hzu' : z * conj u' = smul w (unitG B x) := by
        have : conj u' = conj u - smul q (conj z) := by dsimp only [u']; z_ring
        rw [this]; exact hzu_red
      have hL : z * conj (smul pv z + smul qv u') =
          smul pv (z * conj z) + smul qv (z * conj u') := by z_ring
      rw [hL, hzz, hzu']
      z_ring
    have hJ2 : ∃ j2 : QElem B, InLat B a x j2 ∧ z * conj (unitG B x0) = smul w j2 := by
      let q : Int := x0g / a
      let u' : QElem B := u - smul q z
      let pv : Int := C_u + q * (-A_z)
      let qv : Int := -A_z
      have hv_eq : unitG B x0 = smul pv z + smul qv u' := by
        dsimp only [pv, qv, u']
        rw [hz_eq, hu_eq]
        exact hv_eq_branch1_g hdet
      refine ⟨smul pv (ofInt a) + smul qv (unitG B x),
              inLat_add (inLat_smul pv hInA) (inLat_smul qv hInG), ?_⟩
      rw [hv_eq]
      have hzz : z * conj z = smul w (ofInt a) := by
        rw [mul_conj, hNz]; apply QElem.ext <;> dsimp [smul, ofInt] <;> grind
      have hzu' : z * conj u' = smul w (unitG B x) := by
        have : conj u' = conj u - smul q (conj z) := by dsimp only [u']; z_ring
        rw [this]; exact hzu_red
      have hL : z * conj (smul pv z + smul qv u') =
          smul pv (z * conj z) + smul qv (z * conj u') := by z_ring
      rw [hL, hzz, hzu']
      z_ring
    have hβ_L2_1 : ∃ A Bq C : Int, smul d (⟨d, 1 * h⟩ : QElem B) =
        smul A (ofInt w * ofInt w) + smul Bq (ofInt w * unitG B x0) +
          smul C (unitG B x0 * unitG B x0) := by
      have : (1 : Int) * h = h := Int.one_mul h
      rw [this]; exact hβ_L2_d12
    have hDβ_L3_1 : InLcube B w x0 (smul D (smul d (⟨d, 1 * h⟩ : QElem B))) := by
      have : (1 : Int) * h = h := Int.one_mul h
      rw [this]; exact hDβ_L3_d12
    rcases assemble_two_lattice hd hB hw_pos hD hE hred hbodd_pack
      z (unitG B x0) ⟨d, 1 * h⟩ (smul d ⟨d, 1 * h⟩) rfl hNz
      (hnorm_β_σ 1 (Or.inl rfl)) rfl hJ1 hJ2 hβ_L2_1 hDβ_L3_1 with
      ⟨t, s, ht, hs, hmain, hnt, hns⟩
    exact ⟨a, x, c, 1, t, s, Or.inl rfl, hred, ht, hs, hmain, hnt, hns⟩
  · -- Branch 2 (flip, σ = -1, z' = conj z, gL' = conj (unitG B x0))
    have hInA : InLat B a x (ofInt a) := ⟨1, by dsimp [ofInt]; grind⟩
    have hInG : InLat B a x (unitG B x) := ⟨0, by dsimp [unitG]; grind⟩
    let q : Int := x0g / a
    let u' : QElem B := smul (q + 1) z - u
    have hzu_red' : conj z * u' = smul w (unitG B x) := hzu_red
    have hzz : conj z * z = smul w (ofInt a) := by
      rw [mul_comm, mul_conj, hNz]; apply QElem.ext <;> dsimp [smul, ofInt] <;> grind
    have hJ1 : ∃ j1 : QElem B, InLat B a x j1 ∧ conj z * ofInt w = smul w j1 := by
      let pv : Int := -Dv + Bz * (q + 1)
      let qv : Int := -Bz
      have hv_eq : ofInt (B := B) w = smul pv z + smul qv u' := by
        dsimp only [pv, qv, u']
        rw [hz_eq, hu_eq]
        apply QElem.ext <;> simp only [add, sub, smul, ofInt, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub] <;> grind
      refine ⟨smul pv (ofInt a) + smul qv (unitG B x),
              inLat_add (inLat_smul pv hInA) (inLat_smul qv hInG), ?_⟩
      rw [hv_eq]
      have hL : conj z * (smul pv z + smul qv u') = smul pv (conj z * z) + smul qv (conj z * u') := by z_ring
      rw [hL, hzz, hzu_red']
      z_ring
    have hJ2 : ∃ j2 : QElem B, InLat B a x j2 ∧ conj z * conj (conj (unitG B x0)) = smul w j2 := by
      rw [conj_conj]
      let pv : Int := C_u - A_z * (q + 1)
      let qv : Int := A_z
      have hv_eq : unitG B x0 = smul pv z + smul qv u' := by
        dsimp only [pv, qv, u']
        rw [hz_eq, hu_eq]
        exact hv_eq_branch2_g hdet
      refine ⟨smul pv (ofInt a) + smul qv (unitG B x),
              inLat_add (inLat_smul pv hInA) (inLat_smul qv hInG), ?_⟩
      rw [hv_eq]
      have hL : conj z * (smul pv z + smul qv u') = smul pv (conj z * z) + smul qv (conj z * u') := by z_ring
      rw [hL, hzz, hzu_red']
      z_ring
    -- Conjugate hβ_L2_d12 and hDβ_L3_d12!
    have hβ_L2_conj : ∃ A Bq C : Int, smul d (⟨d, -1 * h⟩ : QElem B) =
        smul A (ofInt w * ofInt w) + smul Bq (ofInt w * conj (unitG B x0)) +
          smul C (conj (unitG B x0) * conj (unitG B x0)) := by
      rcases hβ_L2_d12 with ⟨A, Bq, C, h1⟩
      refine ⟨A, Bq, C, ?_⟩
      have h2 := congrArg conj h1
      have hL : conj (smul d (⟨d, h⟩ : QElem B)) = smul d ⟨d, -1 * h⟩ := by z_ring
      rw [hL] at h2
      rw [h2]; z_ring
    have hDβ_L3_conj : ∃ c0 c1 c2 c3 : Int, smul D (smul d (⟨d, -1 * h⟩ : QElem B)) =
        smul c0 (ofInt (w * w * w)) +
        smul c1 (mul (ofInt (w * w)) (conj (unitG B x0))) +
        smul c2 (mul (ofInt w) (mul (conj (unitG B x0)) (conj (unitG B x0)))) +
        smul c3 (mul (mul (conj (unitG B x0)) (conj (unitG B x0))) (conj (unitG B x0))) := by
      rcases hDβ_L3_d12 with ⟨c0, c1, c2, c3, h1⟩
      refine ⟨c0, c1, c2, c3, ?_⟩
      have h2 := congrArg conj h1
      have hL : conj (smul D (smul d (⟨d, h⟩ : QElem B))) = smul D (smul d ⟨d, -1 * h⟩) := by z_ring
      rw [hL] at h2
      rw [h2]; z_ring
    rcases assemble_two_lattice hd hB hw_pos hD hE hred hbodd_pack
      (conj z) (conj (unitG B x0)) ⟨d, -1 * h⟩ (smul d ⟨d, -1 * h⟩) rfl (by rw [norm_conj]; exact hNz)
      (hnorm_β_σ (-1) (Or.inr rfl)) rfl hJ1 hJ2 hβ_L2_conj hDβ_L3_conj with
      ⟨t, s, ht, hs, hmain, hnt, hns⟩
    exact ⟨a, x, c, -1, t, s, Or.inr rfl, hred, ht, hs, hmain, hnt, hns⟩

end TwoLatticeIdealDescent

/-
  Entry 071 — TwoLatticeProp16Bridge:
  Cube-Normal Form (`n = b^3 r^2`, `b ∣ h`), Step-1/Step-2 Powerful-Triple Reduction to
  Entry 070 (`two_lattice_factorization`), Unconditional Proposition 16.1 Finite-Search
  Completeness (`allReducedQuadParams` & `shortQElems`), Kernel-Certified Small-Range
  Exclusions (`n ≤ 2047`), and Endpoint Cube-Scaling (`(b, s_0 k^3)`).

  Zero-dependency pure Lean 4.36.0 (no Mathlib, no `Real`, no `import`, no `sorry`,
  no `admit`, no `axiom`, no `native_decide`, no `opaque`).
-/

namespace TwoLatticeProp16Bridge

/-! ### 1. Core Arithmetic: Primality, Powerfulness, and Squarefreeness -/

/-- Pure-`Nat` primality (zero Mathlib dependency). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- A positive integer `n` is powerful if every prime dividing `n` divides `n` twice. -/
def IsPowerful (n : Nat) : Prop :=
  0 < n ∧ ∀ p : Nat, IsPrime p → p ∣ n → p * p ∣ n

/-- A positive integer `b` is squarefree if no prime square divides it. -/
def Squarefree (b : Nat) : Prop :=
  0 < b ∧ ∀ p : Nat, IsPrime p → ¬ (p * p ∣ b)

/-- Every `n ≥ 2` has a prime divisor. -/
theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, hp⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hp
        intro d hd
        apply Classical.byContradiction
        intro hne
        have h1 : d ≠ 1 := fun h => hne (Or.inl h)
        have h2 : d ≠ n := fun h => hne (Or.inr h)
        exact hno ⟨d, hd, h1, h2⟩
      rcases hex with ⟨d, hd, hd1, hdn⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hd
      have hd2 : 2 ≤ d := by omega
      have hdlt : d < n := by omega
      rcases ih d hdlt hd2 with ⟨p, hp', hpd⟩
      exact ⟨p, hp', Nat.dvd_trans hpd hd⟩

/-- Euclid's lemma for `IsPrime` (proved from `Nat.gcd` without Mathlib). -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hg_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hg_cases := hp.2 (Nat.gcd p a) hg_dvd_p
    have hcop : Nat.gcd p a = 1 := by
      rcases hg_cases with h1 | hp_eq
      · exact h1
      · exfalso
        have : p ∣ a := by
          rw [← hp_eq]
          exact Nat.gcd_dvd_right p a
        exact ha this
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop) h

theorem prime_dvd_pow_two {p a : Nat} (hp : IsPrime p) (h : p ∣ a * a) : p ∣ a := by
  rcases prime_dvd_mul hp h with ha | ha <;> exact ha

theorem prime_dvd_pow_three {p a : Nat} (hp : IsPrime p) (h : p ∣ a * a * a) : p ∣ a := by
  rcases prime_dvd_mul hp h with ha2 | ha
  · exact prime_dvd_pow_two hp ha2
  · exact ha

/-- `2` is prime. -/
theorem isPrime_two : IsPrime 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have h1 : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  have h2 : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  omega

/-- Every positive integer factors as `n = b * h^2` with `b` squarefree and `h > 0`. -/
theorem exists_squarefree_mul_sq {n : Nat} (hn : 0 < n) :
    ∃ b h : Nat, Squarefree b ∧ 0 < h ∧ n = b * (h * h) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hsq : ∀ p : Nat, IsPrime p → ¬ (p * p ∣ n)
    · exact ⟨n, 1, ⟨hn, hsq⟩, by decide, by omega⟩
    · have hex : ∃ p, IsPrime p ∧ p * p ∣ n := by
        apply Classical.byContradiction
        intro hno
        apply hsq
        intro p hp hdvd
        exact hno ⟨p, hp, hdvd⟩
      rcases hex with ⟨p, hp, ⟨m, hm⟩⟩
      have hp2 : 2 ≤ p := hp.1
      have hp2pos : 0 < p * p := Nat.mul_pos (by omega) (by omega)
      have hmpos : 0 < m := by
        cases m with
        | zero => simp at hm; omega
        | succ k => exact Nat.succ_pos k
      have hmlt : m < n := by
        have h4 : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2
        have hmul : 4 * m ≤ p * p * m := Nat.mul_le_mul_right m h4
        omega
      rcases ih m hmlt hmpos with ⟨b, h, hb, hh, hmeq⟩
      refine ⟨b, p * h, hb, Nat.mul_pos (by omega) hh, ?_⟩
      rw [hm, hmeq]
      have hring : p * p * (b * (h * h)) = b * (p * h * (p * h)) := by grind
      exact hring

/-- **Cube-Normal Form Corollary (completing Entry 070's documented gap)**:
    If `n = b * h^2` is powerful and `b` is squarefree, then `b ∣ h`! -/
theorem dvd_of_powerful_squarefree_mul_sq {n b h : Nat}
    (hpow : IsPowerful n) (hb : Squarefree b) (hh : 0 < h) (hn : n = b * (h * h)) :
    b ∣ h := by
  -- Strong induction on `b`
  induction b using Nat.strongRecOn generalizing n h with
  | ind b ih =>
    by_cases hb1 : b = 1
    · subst hb1; exact Nat.one_dvd h
    · have hb2 : 2 ≤ b := by have := hb.1; omega
      rcases exists_prime_dvd hb2 with ⟨p, hp, hpb⟩
      have hpn : p ∣ n := by
        rw [hn]
        exact Nat.dvd_trans hpb (Nat.dvd_mul_right b (h * h))
      have hp2n : p * p ∣ n := hpow.2 p hp hpn
      rcases hpb with ⟨b', hb'⟩
      have hp_ndvd_b' : ¬ (p ∣ b') := by
        intro hpb'
        rcases hpb' with ⟨c, hc⟩
        apply hb.2 p hp
        refine ⟨c, ?_⟩
        rw [hb', hc, Nat.mul_assoc]
      -- From `p * p ∣ p * b' * (h * h)`, cancel one `p` to get `p ∣ b' * (h * h)`
      have h1 : p ∣ b' * (h * h) := by
        rcases hp2n with ⟨k, hk⟩
        rw [hn, hb', Nat.mul_assoc] at hk
        have hcancel : b' * (h * h) = p * k := by
          have hmul : p * (b' * (h * h)) = p * (p * k) := by
            rw [hk, Nat.mul_assoc]
          exact Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) hmul
        exact ⟨k, hcancel⟩
      have hph : p ∣ h := by
        rcases prime_dvd_mul hp h1 with hpb' | hph2
        · exact absurd hpb' hp_ndvd_b'
        · exact prime_dvd_pow_two hp hph2
      rcases hph with ⟨h', hh'⟩
      have hb'pos : 0 < b' := by
        cases b' with
        | zero => simp at hb'; have := hb.1; omega
        | succ k => exact Nat.succ_pos k
      have hh'pos : 0 < h' := by
        cases h' with
        | zero => simp at hh'; omega
        | succ k => exact Nat.succ_pos k
      have hb'lt : b' < b := by
        have hp2 : 2 ≤ p := hp.1
        have : 2 * b' ≤ p * b' := Nat.mul_le_mul_right b' hp2
        omega
      have hb'sq : Squarefree b' := by
        refine ⟨hb'pos, fun q hq hq2 => hb.2 q hq ?_⟩
        rw [hb']
        exact Nat.dvd_trans hq2 (Nat.dvd_mul_left b' p)
      -- Now `n' = b' * h'^2` is powerful (since `n = p^3 * n'`, any prime `q ∣ n'` has `q^2 ∣ n`;
      -- if `q ≠ p`, `q^2 ∣ n'`; if `q = p`, `p ∣ h'` already since `p ∤ b'`, so `p^2 ∣ h'^2 ∣ n'`).
      have hn'pow : IsPowerful (b' * (h' * h')) := by
        refine ⟨Nat.mul_pos hb'pos (Nat.mul_pos hh'pos hh'pos), fun q hq hqd => ?_⟩
        by_cases hqp : q = p
        · subst hqp
          rcases prime_dvd_mul hq hqd with hqb' | hqh'2
          · exact absurd hqb' hp_ndvd_b'
          · have hqh' : q ∣ h' := prime_dvd_pow_two hq hqh'2
            rcases hqh' with ⟨t, ht⟩
            refine ⟨b' * (t * t), ?_⟩
            rw [ht]
            have hring : b' * (q * t * (q * t)) = q * q * (b' * (t * t)) := by grind
            exact hring
        · have hfac : n = (p * p * p) * (b' * (h' * h')) := by
            rw [hn, hb', hh']; grind
          have hqn : q ∣ n := by
            rw [hfac]
            exact Nat.dvd_trans hqd (Nat.dvd_mul_left _ _)
          have hq2n : q * q ∣ n := hpow.2 q hq hqn
          have hcop_qp : Nat.Coprime q p := by
            have hg_dvd_q := Nat.gcd_dvd_left q p
            rcases hq.2 (Nat.gcd q p) hg_dvd_q with h1 | hqeq
            · exact h1
            · exfalso
              have hq_dvd_p : q ∣ p := by rw [← hqeq]; exact Nat.gcd_dvd_right q p
              rcases hp.2 q hq_dvd_p with hq1 | hqeqp
              · have := hq.1; omega
              · exact hqp hqeqp
          have hcop_q2_p : Nat.Coprime (q * q) p := hcop_qp.mul_left hcop_qp
          have hcop_q2_p3 : Nat.Coprime (q * q) (p * p * p) :=
            (hcop_q2_p.mul_right hcop_q2_p).mul_right hcop_q2_p
          rw [hfac] at hq2n
          exact hcop_q2_p3.dvd_of_dvd_mul_left hq2n
      have hb'dvd : b' ∣ h' := ih b' hb'lt hn'pow hb'sq hh'pos rfl
      rcases hb'dvd with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [hh', hb', hr, Nat.mul_assoc]

/-- **Canonical Cube-Normal Form for Powerful Numbers**:
    Every powerful number `n` has a decomposition `n = b^3 * r^2 = b * (b * r)^2`
    with `b > 0` squarefree and `r > 0`. -/
theorem powerful_cube_normal_form {n : Nat} (hpow : IsPowerful n) :
    ∃ b r : Nat, Squarefree b ∧ 0 < r ∧ n = b * b * b * (r * r) ∧ n = b * ((b * r) * (b * r)) := by
  rcases exists_squarefree_mul_sq hpow.1 with ⟨b, h, hb, hh, hn⟩
  have hbh : b ∣ h := dvd_of_powerful_squarefree_mul_sq hpow hb hh hn
  rcases hbh with ⟨r, hr⟩
  have hrpos : 0 < r := by
    cases r with
    | zero => simp at hr; omega
    | succ k => exact Nat.succ_pos k
  refine ⟨b, r, hb, hrpos, ?_, ?_⟩
  · rw [hn, hr]
    calc b * (b * r * (b * r)) = b * (b * (r * (b * r))) := by rw [Nat.mul_assoc b r (b * r)]
      _ = b * (b * (b * (r * r))) := by
        congr 2; rw [← Nat.mul_assoc, Nat.mul_comm r b, Nat.mul_assoc]
      _ = b * b * b * (r * r) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  · rw [hn, hr]

/-- Every powerful number `M` writes as `M = D^2 * E^3` with `D, E > 0`, `E` squarefree,
    and `min D E ^ 5 ≤ M`. -/
theorem powerful_D2E3_with_fifth_root {M : Nat} (hpow : IsPowerful M) :
    ∃ D E : Nat, 0 < D ∧ 0 < E ∧ Squarefree E ∧
      M = D * D * (E * E * E) ∧ (min D E) ^ 5 ≤ M := by
  rcases powerful_cube_normal_form hpow with ⟨E, D, hE, hD, hM, _⟩
  refine ⟨D, E, hD, hE.1, hE, ?_, ?_⟩
  · rw [hM, Nat.mul_comm]
  · let m := min D E
    have hmD : m ≤ D := Nat.min_le_left D E
    have hmE : m ≤ E := Nat.min_le_right D E
    have hD2 : m * m ≤ D * D := Nat.mul_le_mul hmD hmD
    have hE3 : m * m * m ≤ E * E * E := Nat.mul_le_mul (Nat.mul_le_mul hmE hmE) hmE
    have h5 : m ^ 5 = (m * m) * (m * m * m) := by
      simp [Nat.pow_succ, Nat.mul_assoc]
    show m ^ 5 ≤ M
    rw [h5, hM, Nat.mul_comm (E * E * E) (D * D)]
    exact Nat.mul_le_mul hD2 hE3

/-! ### 2. Step-1 and Step-2 Powerful Triples: Parity Forcing & Reduction to Entry 070 -/

/-- Step-1 centered powerful triple: `(n - 1, n, n + 1)` all powerful. -/
def IsStep1PowerfulTriple (n : Nat) : Prop :=
  1 < n ∧ IsPowerful (n - 1) ∧ IsPowerful n ∧ IsPowerful (n + 1)

/-- Step-2 centered powerful triple: `(n - 2, n, n + 2)` all powerful. -/
def IsStep2PowerfulTriple (n : Nat) : Prop :=
  2 < n ∧ IsPowerful (n - 2) ∧ IsPowerful n ∧ IsPowerful (n + 2)

/-- Unconditional Step-1 parity forcing: `4 ∣ n`. -/
theorem step1_triple_four_dvd {n : Nat} (h : IsStep1PowerfulTriple n) : 4 ∣ n := by
  have h1 : 1 < n := h.1
  by_cases h2n : 2 ∣ n
  · exact h.2.2.1.2 2 isPrime_two h2n
  · exfalso
    -- `n` odd implies both `n - 1` and `n + 1` are even, hence divisible by `4`, impossible!
    have h2m : 2 ∣ n - 1 := by omega
    have h2p : 2 ∣ n + 1 := by omega
    have h4m : 4 ∣ n - 1 := h.2.1.2 2 isPrime_two h2m
    have h4p : 4 ∣ n + 1 := h.2.2.2.2 2 isPrime_two h2p
    omega

/-- Unconditional Step-2 parity forcing: `n` is odd. -/
theorem step2_triple_odd {n : Nat} (h : IsStep2PowerfulTriple n) : ¬ (2 ∣ n) := by
  intro h2n
  have h2 : 2 < n := h.1
  have h4n : 4 ∣ n := h.2.2.1.2 2 isPrime_two h2n
  have h2p : 2 ∣ n + 2 := by omega
  have h4p : 4 ∣ n + 2 := h.2.2.2.2 2 isPrime_two h2p
  omega

/-- **Unconditional Reduction of Step-1 & Step-2 Powerful Triples to Entry 070's
    `two_lattice_factorization` Input Package** (with cube-normal `h = b * r`). -/
theorem powerful_triple_to_entry070_input {d n : Nat}
    (hstep : (d = 1 ∧ IsStep1PowerfulTriple n) ∨ (d = 2 ∧ IsStep2PowerfulTriple n)) :
    ∃ b r h D E : Nat,
      (d = 1 ∨ d = 2) ∧
      Squarefree b ∧ 0 < r ∧ h = b * r ∧ 0 < h ∧
      n = b * h * h ∧ n = b * b * b * (r * r) ∧
      ((d = 1 → 4 ∣ n) ∧ (d = 2 → ¬ (2 ∣ n))) ∧
      0 < D ∧ 0 < E ∧ Squarefree E ∧
      n + d = D * D * (E * E * E) ∧
      (min D E) ^ 5 ≤ n + d := by
  rcases hstep with ⟨rfl, h1⟩ | ⟨rfl, h2⟩
  · rcases powerful_cube_normal_form h1.2.2.1 with ⟨b, r, hb, hr, hcube, hbh2⟩
    rcases powerful_D2E3_with_fifth_root h1.2.2.2 with ⟨D, E, hD, hE, hEsq, hM, hmin⟩
    have hhpos : 0 < b * r := Nat.mul_pos hb.1 hr
    refine ⟨b, r, b * r, D, E, Or.inl rfl, hb, hr, rfl, hhpos, ?_, hcube, ?_, hD, hE, hEsq, hM, hmin⟩
    · rw [hbh2]; grind
    · exact ⟨fun _ => step1_triple_four_dvd h1, fun h => by omega⟩
  · rcases powerful_cube_normal_form h2.2.2.1 with ⟨b, r, hb, hr, hcube, hbh2⟩
    rcases powerful_D2E3_with_fifth_root h2.2.2.2 with ⟨D, E, hD, hE, hEsq, hM, hmin⟩
    have hhpos : 0 < b * r := Nat.mul_pos hb.1 hr
    refine ⟨b, r, b * r, D, E, Or.inr rfl, hb, hr, rfl, hhpos, ?_, hcube, ?_, hD, hE, hEsq, hM, hmin⟩
    · rw [hbh2]; grind
    · exact ⟨fun h => by omega, fun _ => step2_triple_odd h2⟩

/-! ### 3. Unconditional Proposition 16.1 Finite-Search Completeness (`allReducedQuadParams` & `shortQElems`) -/

/-- Reduced binary quadratic form parameters of discriminant `-4B`, matching Entry 070. -/
def ReducedQuadParam (B a x c : Int) : Prop :=
  1 ≤ a ∧ a ≤ c ∧ 0 ≤ 2 * x ∧ 2 * x ≤ a ∧ a * c - x * x = B ∧
  ∀ g : Int, g ∣ a → g ∣ 2 * x → g ∣ c → g = 1 ∨ g = -1

/-- Minkowski bound `3 * a^2 ≤ 4 * B` (reproved cleanly here for self-containment). -/
theorem reduced_param_bound {B a x c : Int} (h : ReducedQuadParam B a x c) :
    3 * a * a ≤ 4 * B := by
  rcases h with ⟨ha1, hac, hx0, hxa, hdet, _⟩
  have h1 : (2 * x) * (2 * x) ≤ a * a := Int.mul_le_mul hxa hxa (by omega) (by omega)
  have h2 : a * a ≤ a * c := Int.mul_le_mul_of_nonneg_left hac (by omega)
  grind

/-- Pure-`Nat` integer square root lemma: `k * k ≤ N → k ≤ Nat.sqrt N`. -/
theorem le_nat_sqrt_of_sq_le {k N : Nat} (h : k * k ≤ N) : k ≤ Nat.sqrt N := by
  apply Classical.byContradiction
  intro hnot
  have hlt : Nat.sqrt N + 1 ≤ k := by omega
  have hsq : (Nat.sqrt N + 1) * (Nat.sqrt N + 1) ≤ k * k := Nat.mul_le_mul hlt hlt
  have hNlt : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
  omega

/-- Explicit computable finite enumeration of all reduced quadratic parameters `(a, x, c)`
    for a positive integer `B` (`3 * a^2 ≤ 4 * B`, `0 ≤ 2 * x ≤ a`, `a * c = x^2 + B`). -/
def allReducedQuadParams (B : Nat) : List (Int × Int × Int) :=
  let aMax := Nat.sqrt (4 * B / 3)
  (List.range (aMax + 1)).flatMap fun a =>
    if a == 0 then []
    else
      (List.range (a / 2 + 1)).flatMap fun x =>
        let num := x * x + B
        if num % a == 0 then
          let c := num / a
          if a ≤ c && Nat.gcd (Nat.gcd a (2 * x)) c == 1 then
            [(Int.ofNat a, Int.ofNat x, Int.ofNat c)]
          else []
        else []

/-- Helper: `Int` coprimality `(∀ g, g ∣ a → g ∣ 2x → g ∣ c → g = 1 ∨ g = -1)` implies `Nat.gcd = 1`. -/
theorem nat_gcd_three_eq_one {a x c : Nat}
    (h : ∀ g : Int, g ∣ (a : Int) → g ∣ (2 * (x : Int)) → g ∣ (c : Int) → g = 1 ∨ g = -1) :
    Nat.gcd (Nat.gcd a (2 * x)) c = 1 := by
  let g := Nat.gcd (Nat.gcd a (2 * x)) c
  have hga : g ∣ a := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hgx : g ∣ 2 * x := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hgc : g ∣ c := Nat.gcd_dvd_right _ _
  have hgaI : (g : Int) ∣ (a : Int) := Int.ofNat_dvd.mpr hga
  have hgxI : (g : Int) ∣ (2 * (x : Int)) := by
    have : (2 * (x : Int)) = ((2 * x : Nat) : Int) := by omega
    rw [this]; exact Int.ofNat_dvd.mpr hgx
  have hgcI : (g : Int) ∣ (c : Int) := Int.ofNat_dvd.mpr hgc
  rcases h (g : Int) hgaI hgxI hgcI with h1 | hm1 <;> omega

/-- **Completeness of `allReducedQuadParams`**: every `ReducedQuadParam B a x c`
    for `B > 0` appears in the explicit finite list `allReducedQuadParams B`. -/
theorem mem_allReducedQuadParams {B : Nat} {a x c : Int}
    (h : ReducedQuadParam (B : Int) a x c) :
    (a, x, c) ∈ allReducedQuadParams B := by
  have hmink := reduced_param_bound h
  rcases h with ⟨ha1, hac, hx0, hxa, hdet, hgcd⟩
  have ha_nn : 0 ≤ a := by omega
  have hx_nn : 0 ≤ x := by omega
  have hc_nn : 0 ≤ c := by omega
  let aN := a.toNat
  let xN := x.toNat
  let cN := c.toNat
  have ha_eq : (aN : Int) = a := Int.toNat_of_nonneg ha_nn
  have hx_eq : (xN : Int) = x := Int.toNat_of_nonneg hx_nn
  have hc_eq : (cN : Int) = c := Int.toNat_of_nonneg hc_nn
  have ha_pos : aN ≠ 0 := by omega
  have h3a2 : 3 * (aN * aN) ≤ 4 * B := by
    have h1 : ((3 * (aN * aN) : Nat) : Int) = 3 * a * a := by
      rw [← ha_eq]; grind
    have h2 : ((4 * B : Nat) : Int) = 4 * (B : Int) := by grind
    omega
  have ha_le_sqrt : aN ≤ Nat.sqrt (4 * B / 3) := by
    apply le_nat_sqrt_of_sq_le
    omega
  have hx_le : xN ≤ aN / 2 := by omega
  have hnum_eq : xN * xN + B = aN * cN := by
    have h1 : ((xN * xN + B : Nat) : Int) = x * x + (B : Int) := by
      rw [← hx_eq]; grind
    have h2 : ((aN * cN : Nat) : Int) = a * c := by
      rw [← ha_eq, ← hc_eq]; grind
    omega
  have hmod : (xN * xN + B) % aN = 0 := by
    rw [hnum_eq, Nat.mul_mod_right]
  have hdiv : (xN * xN + B) / aN = cN := by
    rw [hnum_eq, Nat.mul_div_cancel_left cN (by omega)]
  have hacN : aN ≤ cN := by omega
  have hgcdN : Nat.gcd (Nat.gcd aN (2 * xN)) cN = 1 := by
    apply nat_gcd_three_eq_one
    intro g hga hgx hgc
    rw [ha_eq] at hga; rw [hx_eq] at hgx; rw [hc_eq] at hgc
    exact hgcd g hga hgx hgc
  unfold allReducedQuadParams
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨aN, by omega, ?_⟩
  have ha_beq : (aN == 0) = false := by
    cases h : (aN == 0)
    · rfl
    · exfalso; exact ha_pos (beq_iff_eq.mp h)
  simp only [ha_beq, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_range]
  refine ⟨xN, by omega, ?_⟩
  have hmod_beq : ((xN * xN + B) % aN == 0) = true := beq_iff_eq.mpr hmod
  simp only [hmod_beq, ↓reduceIte, hdiv]
  have hcond : (decide (aN ≤ cN) && (Nat.gcd (Nat.gcd aN (2 * xN)) cN == 1)) = true := by
    simp [hacN, hgcdN]
  simp only [hcond, ↓reduceIte, List.mem_singleton]
  exact Prod.ext ha_eq.symm (Prod.ext hx_eq.symm hc_eq.symm)

/-- Explicit computable finite enumeration of all integer lattice elements `(r, p)`
    of `ℤ[√(-B)]` with norm `r^2 + B * p^2 ≤ N`. -/
def shortQElems (B N : Nat) : List (Int × Int) :=
  let rMax := Nat.sqrt N
  let pMax := if B == 0 then 0 else Nat.sqrt (N / B)
  (List.range (2 * rMax + 1)).flatMap fun (ri : Nat) =>
    let r : Int := (ri : Int) - (rMax : Int)
    (List.range (2 * pMax + 1)).flatMap fun (pi : Nat) =>
      let p : Int := (pi : Int) - (pMax : Int)
      if r * r + (B : Int) * p * p ≤ (N : Int) then [(r, p)] else []

/-- **Completeness of `shortQElems`**: for `B > 0`, every `(r, p) : Int × Int`
    satisfying `r^2 + B * p^2 ≤ N` lies in `shortQElems B N`. -/
theorem mem_shortQElems {B N : Nat} {r p : Int} (hB : 0 < B)
    (hnorm : r * r + (B : Int) * p * p ≤ (N : Int)) :
    (r, p) ∈ shortQElems B N := by
  have hr_sq_nn : 0 ≤ r * r := by have := Int.natAbs_mul_self (a := r); omega
  have hp_sq_nn : 0 ≤ p * p := by have := Int.natAbs_mul_self (a := p); omega
  have hr2_le : r.natAbs * r.natAbs ≤ N := by
    have h1 : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := by
      have := Int.natAbs_mul_self (a := r); omega
    have hp_nn : 0 ≤ (B : Int) * p * p := by
      have hB' : (0 : Int) ≤ (B : Int) := by omega
      have hmul : 0 ≤ (B : Int) * (p * p) := Int.mul_nonneg hB' hp_sq_nn
      rw [← Int.mul_assoc] at hmul; exact hmul
    omega
  have hr_le : r.natAbs ≤ Nat.sqrt N := le_nat_sqrt_of_sq_le hr2_le
  have hp2_le : p.natAbs * p.natAbs ≤ N / B := by
    have hBp2 : B * (p.natAbs * p.natAbs) ≤ N := by
      have h1 : ((p.natAbs * p.natAbs : Nat) : Int) = p * p := by
        have := Int.natAbs_mul_self (a := p); omega
      have h2 : (B : Int) * p * p = ((B * (p.natAbs * p.natAbs) : Nat) : Int) := by
        have h3 : (B : Int) * p * p = (B : Int) * (p * p) := Int.mul_assoc _ _ _
        rw [h3, ← h1]; grind
      omega
    exact (Nat.le_div_iff_mul_le hB).mpr (by rw [Nat.mul_comm]; exact hBp2)
  have hp_le : p.natAbs ≤ Nat.sqrt (N / B) := le_nat_sqrt_of_sq_le hp2_le
  let rMax := Nat.sqrt N
  let pMax := Nat.sqrt (N / B)
  have hB_beq : (B == 0) = false := by
    cases h : (B == 0)
    · rfl
    · exfalso; have := beq_iff_eq.mp h; omega
  let ri : Nat := (r + (rMax : Int)).toNat
  let pi : Nat := (p + (pMax : Int)).toNat
  have hri_ge : 0 ≤ r + (rMax : Int) := by omega
  have hpi_ge : 0 ≤ p + (pMax : Int) := by omega
  have hri_eq : (ri : Int) = r + (rMax : Int) := Int.toNat_of_nonneg hri_ge
  have hpi_eq : (pi : Int) = p + (pMax : Int) := Int.toNat_of_nonneg hpi_ge
  unfold shortQElems
  simp only [hB_beq, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_range]
  refine ⟨ri, by omega, pi, by omega, ?_⟩
  have hr_back : (ri : Int) - (rMax : Int) = r := by omega
  have hp_back : (pi : Int) - (pMax : Int) = p := by omega
  rw [hr_back, hp_back]
  simp [hnorm]

/-- **Unconditional Proposition 16.1 Finite-Search Completeness Theorem**:
    Given any step `d ∈ {1, 2}`, bound `X`, and a two-lattice factorization output
    `(a, x, c, t, s)` (as supplied unconditionally by Entry 070 `two_lattice_factorization`)
    for `n ≤ X`, `n + d = D^2 E^3`, `N(t) = a^3 D`, `N(s) = d a^2 E`:
    1. `(a, x, c) ∈ allReducedQuadParams (d * b)` (finite list, `3a^2 ≤ 4db`);
    2. Either `D^5 ≤ X + d` AND `t ∈ shortQElems (d * b) (a^3 * D)`,
       or `E^5 ≤ X + d` AND `s ∈ shortQElems (d * b) (d * a^2 * E)`. -/
theorem prop16_1_finite_search_completeness {d b n X D E : Nat} {a x c tr tp sr sp : Int}
    (hd : d = 1 ∨ d = 2) (hb : 0 < b) (hnX : n ≤ X)
    (_hD : 0 < D) (_hE : 0 < E) (hM : n + d = D * D * (E * E * E))
    (hred : ReducedQuadParam ((d * b : Nat) : Int) a x c)
    (hNt : tr * tr + ((d * b : Nat) : Int) * tp * tp = a * a * a * (D : Int))
    (hNs : sr * sr + ((d * b : Nat) : Int) * sp * sp = (d : Int) * a * a * (E : Int)) :
    (a, x, c) ∈ allReducedQuadParams (d * b) ∧
    ((D ^ 5 ≤ X + d ∧ (tr, tp) ∈ shortQElems (d * b) (a.toNat * a.toNat * a.toNat * D)) ∨
     (E ^ 5 ≤ X + d ∧ (sr, sp) ∈ shortQElems (d * b) (d * a.toNat * a.toNat * E))) := by
  have hmem_red : (a, x, c) ∈ allReducedQuadParams (d * b) := mem_allReducedQuadParams hred
  refine ⟨hmem_red, ?_⟩
  have hdb_pos : 0 < d * b := by rcases hd with rfl | rfl <;> omega
  have ha_nn : 0 ≤ a := by have := hred.1; omega
  have ha_eq : (a.toNat : Int) = a := Int.toNat_of_nonneg ha_nn
  have hmin5 : (min D E) ^ 5 ≤ X + d := by
    let m := min D E
    have hmD : m ≤ D := Nat.min_le_left D E
    have hmE : m ≤ E := Nat.min_le_right D E
    have hD2 : m * m ≤ D * D := Nat.mul_le_mul hmD hmD
    have hE3 : m * m * m ≤ E * E * E := Nat.mul_le_mul (Nat.mul_le_mul hmE hmE) hmE
    have h5 : m ^ 5 = (m * m) * (m * m * m) := by simp [Nat.pow_succ, Nat.mul_assoc]
    have hle : m ^ 5 ≤ n + d := by rw [h5, hM]; exact Nat.mul_le_mul hD2 hE3
    show m ^ 5 ≤ X + d
    omega
  by_cases hDE : D ≤ E
  · left
    have hmin_eq : min D E = D := Nat.min_eq_left hDE
    rw [hmin_eq] at hmin5
    refine ⟨hmin5, mem_shortQElems hdb_pos ?_⟩
    rw [hNt]
    have hcast : ((a.toNat * a.toNat * a.toNat * D : Nat) : Int) = a * a * a * (D : Int) := by
      rw [← ha_eq]; grind
    rw [hcast]
    exact Int.le_refl _
  · right
    have hED : E ≤ D := by omega
    have hmin_eq : min D E = E := Nat.min_eq_right hED
    rw [hmin_eq] at hmin5
    refine ⟨hmin5, mem_shortQElems hdb_pos ?_⟩
    rw [hNs]
    have hcast : ((d * a.toNat * a.toNat * E : Nat) : Int) = (d : Int) * a * a * (E : Int) := by
      rw [← ha_eq]; grind
    rw [hcast]
    exact Int.le_refl _

/-! ### 4. Pure-Kernel Small-Range Unconditional Certification (`n ≤ 2047`, Steps 1 & 2) -/

/-- Smallest divisor `≥ d` of `n` (with `fuel` steps). -/
def smallestDivFrom : Nat → Nat → Nat → Nat
  | 0, _, n => n
  | fuel + 1, d, n =>
    if d * d > n then n
    else if n % d == 0 then d
    else smallestDivFrom fuel (d + 1) n

/-- Smallest prime divisor of `n` for `2 ≤ n < 130^2` (kernel-reducible without `Nat.sqrt`). -/
def smallestPrimeDiv (n : Nat) : Nat := smallestDivFrom 130 2 n

theorem smallestDivFrom_dvd {fuel d n : Nat} (_hd : 2 ≤ d) (_hn : 2 ≤ n) :
    smallestDivFrom fuel d n ∣ n := by
  induction fuel generalizing d with
  | zero => exact Nat.dvd_refl n
  | succ f ih =>
    unfold smallestDivFrom
    split
    · exact Nat.dvd_refl n
    · split
      · rename_i _ hmod
        exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      · exact ih (by omega)

theorem smallestDivFrom_ge_two {fuel d n : Nat} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    2 ≤ smallestDivFrom fuel d n := by
  induction fuel generalizing d with
  | zero => exact hn
  | succ f ih =>
    unfold smallestDivFrom
    split
    · exact hn
    · split
      · exact hd
      · exact ih (by omega)

theorem smallestDivFrom_min {fuel d n : Nat} (hd : 2 ≤ d) (hfuel : n < (fuel + d) * (fuel + d))
    (hno : ∀ k, 2 ≤ k → k < d → ¬ (k ∣ n)) :
    ∀ k, 2 ≤ k → k < smallestDivFrom fuel d n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    intro k hk hkn hk_dvd
    by_cases hkd : k < d
    · exact hno k hk hkd hk_dvd
    · have hdk : d ≤ k := by omega
      rcases hk_dvd with ⟨m, hm⟩
      have hkn' : k < n := by simp [smallestDivFrom] at hkn; exact hkn
      have hm2 : 2 ≤ m := by
        cases m with
        | zero => simp at hm; omega
        | succ m' =>
          cases m' with
          | zero => simp at hm; omega
          | succ _ => omega
      have hmd : m < d := by
        apply Classical.byContradiction
        intro hge
        have hdm : d ≤ m := by omega
        have h2 : d * d ≤ k * m := Nat.mul_le_mul hdk hdm
        simp at hfuel
        omega
      exact hno m hm2 hmd ⟨k, by rw [Nat.mul_comm]; exact hm⟩
  | succ f ih =>
    unfold smallestDivFrom
    split
    · rename_i hgt
      intro k hk hkn hk_dvd
      by_cases hkd : k < d
      · exact hno k hk hkd hk_dvd
      · have hdk : d ≤ k := by omega
        rcases hk_dvd with ⟨m, hm⟩
        have hm2 : 2 ≤ m := by
          cases m with
          | zero => simp at hm; omega
          | succ m' =>
            cases m' with
            | zero => simp at hm; omega
            | succ _ => omega
        have hmd : m < d := by
          apply Classical.byContradiction
          intro hge
          have hdm : d ≤ m := by omega
          have : d * d ≤ k * m := Nat.mul_le_mul hdk hdm
          omega
        exact hno m hm2 hmd ⟨k, by rw [Nat.mul_comm]; exact hm⟩
    · split
      · exact hno
      · rename_i _ hmod
        have hnd : ¬ (d ∣ n) := by
          intro hdvd
          have h0 : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
          have : (n % d == 0) = true := beq_iff_eq.mpr h0
          exact hmod this
        have hfuel' : n < (f + (d + 1)) * (f + (d + 1)) := by
          have heq : f + (d + 1) = f + 1 + d := by omega
          rw [heq]; exact hfuel
        apply ih (by omega) hfuel'
        intro k hk hkd1
        by_cases hkd : k < d
        · exact hno k hk hkd
        · have : k = d := by omega
          subst this; exact hnd

theorem smallestPrimeDiv_isPrime {n : Nat} (hn : 2 ≤ n) (hlt : n < 17424) :
    IsPrime (smallestPrimeDiv n) := by
  unfold smallestPrimeDiv
  refine ⟨smallestDivFrom_ge_two (by decide) hn, fun d hd => ?_⟩
  have hmin := smallestDivFrom_min (fuel := 130) (d := 2) (n := n) (by decide) (by omega) (fun k hk1 hk2 => by omega)
  have hge := smallestDivFrom_ge_two (fuel := 130) (d := 2) (n := n) (by decide) hn
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hd_le : d ≤ smallestDivFrom 130 2 n := Nat.le_of_dvd (by omega) hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdeq : d = smallestDivFrom 130 2 n
    · exact Or.inr hdeq
    · exfalso
      have hdn : d ∣ n := Nat.dvd_trans hd (smallestDivFrom_dvd (by decide) hn)
      exact hmin d (by omega) (by omega) hdn

theorem smallestPrimeDiv_dvd {n : Nat} (hn : 2 ≤ n) : smallestPrimeDiv n ∣ n :=
  smallestDivFrom_dvd (by decide) hn

/-- Strip all factors of `p` from `m` (with `fuel` steps), returning `(m', k)` with `m = p^k * m'`. -/
def stripPrime : Nat → Nat → Nat → Nat × Nat
  | 0, _, m => (m, 0)
  | f + 1, p, m =>
    if m % p == 0 then
      let res := stripPrime f p (m / p)
      (res.1, res.2 + 1)
    else (m, 0)

theorem stripPrime_spec {p : Nat} (f m : Nat) :
    m = p ^ (stripPrime f p m).2 * (stripPrime f p m).1 := by
  induction f generalizing m with
  | zero => simp [stripPrime]
  | succ f ih =>
    unfold stripPrime
    split
    · rename_i hmod
      have hpm : p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      have hrec := ih (m / p)
      have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpm
      simp only []
      rw [Nat.pow_succ, Nat.mul_comm (p ^ _) p, Nat.mul_assoc, ← hrec, hmul]
    · simp

theorem coprime_pow_right {a b : Nat} (h : Nat.Coprime a b) (k : Nat) :
    Nat.Coprime a (b ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact ih.mul_right h

/-- If `m` is powerful, `p` is prime, and `m = p^k * m'` with `¬ (p ∣ m')`, then `m'` is powerful. -/
theorem isPowerful_of_mul_prime_pow {p k m m' : Nat}
    (hp : IsPrime p) (hpow : IsPowerful m) (heq : m = p ^ k * m') (hnd : ¬ (p ∣ m')) :
    IsPowerful m' := by
  have hm'pos : 0 < m' := by
    cases m' with
    | zero => simp at heq; have := hpow.1; omega
    | succ r => exact Nat.succ_pos r
  refine ⟨hm'pos, fun q hq hqm' => ?_⟩
  have hqp : q ≠ p := fun h => by subst h; exact hnd hqm'
  have hqm : q ∣ m := by rw [heq]; exact Nat.dvd_trans hqm' (Nat.dvd_mul_left m' (p ^ k))
  have hq2m : q * q ∣ m := hpow.2 q hq hqm
  have hcop_qp : Nat.Coprime q p := by
    rcases hq.2 (Nat.gcd q p) (Nat.gcd_dvd_left q p) with h1 | hqeq
    · exact h1
    · exfalso
      have hq_dvd_p : q ∣ p := by rw [← hqeq]; exact Nat.gcd_dvd_right q p
      rcases hp.2 q hq_dvd_p with hq1 | hqeqp
      · have := hq.1; omega
      · exact hqp hqeqp
  have hcop_q2_pk : Nat.Coprime (q * q) (p ^ k) :=
    coprime_pow_right (hcop_qp.mul_left hcop_qp) k
  rw [heq] at hq2m
  exact hcop_q2_pk.dvd_of_dvd_mul_left hq2m

/-- Computable non-powerfulness witness checker (sound for all `n : Nat`).
    Uses constant fuel `20` for `stripPrime` (`2^20 > 10^6`) so kernel reduction stays fast. -/
def isNotPowerfulAux : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, m =>
    if m < 2 then false
    else
      let p := smallestPrimeDiv m
      let res := stripPrime 20 p m
      if res.2 < 2 then true
      else if res.1 % p == 0 then false
      else isNotPowerfulAux fuel res.1

def isNotPowerfulBool (n : Nat) : Bool := isNotPowerfulAux 12 n

/-- **Soundness of `isNotPowerfulAux`** for `m < 17424`: if `isNotPowerfulAux fuel m = true`,
    then `¬ IsPowerful m`. -/
theorem not_isPowerful_of_aux {fuel m : Nat} (h : isNotPowerfulAux fuel m = true) (hlt : m < 17424) :
    ¬ IsPowerful m := by
  induction fuel generalizing m with
  | zero => simp [isNotPowerfulAux] at h
  | succ f ih =>
    intro hpow
    unfold isNotPowerfulAux at h
    split at h
    · cases h
    · rename_i hge2
      have hm2 : 2 ≤ m := by omega
      let p := smallestPrimeDiv m
      have hp : IsPrime p := smallestPrimeDiv_isPrime hm2 hlt
      have hpm : p ∣ m := smallestPrimeDiv_dvd hm2
      have hp2m : p * p ∣ m := hpow.2 p hp hpm
      have hspec := stripPrime_spec (p := p) 20 m
      dsimp only at h
      split at h
      · rename_i hklt2
        have hstep1 : m % p = 0 := Nat.mod_eq_zero_of_dvd hpm
        have hdiv : (m / p) % p = 0 := by
          rcases hp2m with ⟨q, hq⟩
          have hmp : m / p = p * q := by
            have h1 : m = p * (p * q) := by rw [hq, Nat.mul_assoc]
            rw [h1, Nat.mul_div_cancel_left (p * q) (by have := hp.1; omega)]
          rw [hmp, Nat.mul_mod_right]
        have hge2_k : 2 ≤ (stripPrime 20 (smallestPrimeDiv m) m).2 := by
          change 2 ≤ (stripPrime 20 p m).2
          simp only [stripPrime, hstep1, beq_self_eq_true, ↓reduceIte, hdiv]
          omega
        omega
      · split at h
        · cases h
        · rename_i _ hnd_mod
          have hnd : ¬ (p ∣ (stripPrime 20 p m).1) := by
            intro hdvd
            have h0 : (stripPrime 20 p m).1 % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
            have h1 : ((stripPrime 20 (smallestPrimeDiv m) m).1 % (smallestPrimeDiv m) == 0) = true :=
              beq_iff_eq.mpr h0
            exact hnd_mod h1
          have hpow' : IsPowerful (stripPrime 20 p m).1 :=
            isPowerful_of_mul_prime_pow hp hpow hspec hnd
          have hle_m : (stripPrime 20 p m).1 ≤ m := by
            have hpk_pos : 0 < p ^ (stripPrime 20 p m).2 :=
              Nat.pow_pos (by have := hp.1; omega)
            have h1 : 1 * (stripPrime 20 p m).1 ≤ p ^ (stripPrime 20 p m).2 * (stripPrime 20 p m).1 :=
              Nat.mul_le_mul_right _ hpk_pos
            omega
          have hlt' : (stripPrime 20 (smallestPrimeDiv m) m).1 < 17424 := by
            change (stripPrime 20 p m).1 < 17424
            omega
          exact ih h hlt' hpow'

theorem not_isPowerful_of_bool {n : Nat} (h : isNotPowerfulBool n = true) (hlt : n < 17424) :
    ¬ IsPowerful n :=
  not_isPowerful_of_aux h hlt

/-- Check that `n` is not a Step-1 powerful triple (uses `4 ∣ n` filter first for speed). -/
def checkNoStep1 (n : Nat) : Bool :=
  if n ≤ 1 then true
  else if n % 4 != 0 then true
  else isNotPowerfulBool n || isNotPowerfulBool (n - 1) || isNotPowerfulBool (n + 1)

theorem not_step1_of_check {n : Nat} (h : checkNoStep1 n = true) (hlt : n < 17420) :
    ¬ IsStep1PowerfulTriple n := by
  intro ht
  unfold checkNoStep1 at h
  have h1 : ¬ (n ≤ 1) := by have := ht.1; omega
  have h4 : n % 4 = 0 := Nat.mod_eq_zero_of_dvd (step1_triple_four_dvd ht)
  simp only [h1, ↓reduceIte, h4, bne_self_eq_false, Bool.false_eq_true] at h
  simp only [Bool.or_eq_true] at h
  rcases h with (hn | hm) | hp
  · exact not_isPowerful_of_bool hn (by omega) ht.2.2.1
  · exact not_isPowerful_of_bool hm (by omega) ht.2.1
  · exact not_isPowerful_of_bool hp (by omega) ht.2.2.2

/-- Check that `n` is not a Step-2 powerful triple (uses odd `n` filter first for speed). -/
def checkNoStep2 (n : Nat) : Bool :=
  if n ≤ 2 then true
  else if n % 2 == 0 then true
  else isNotPowerfulBool n || isNotPowerfulBool (n - 2) || isNotPowerfulBool (n + 2)

theorem not_step2_of_check {n : Nat} (h : checkNoStep2 n = true) (hlt : n < 17420) :
    ¬ IsStep2PowerfulTriple n := by
  intro ht
  unfold checkNoStep2 at h
  have h2 : ¬ (n ≤ 2) := by have := ht.1; omega
  have hodd : ¬ (n % 2 = 0) := fun h0 => step2_triple_odd ht (Nat.dvd_of_mod_eq_zero h0)
  have hbeq : (n % 2 == 0) = false := by
    cases hb : (n % 2 == 0)
    · rfl
    · exfalso; exact hodd (beq_iff_eq.mp hb)
  simp only [h2, ↓reduceIte, hbeq, Bool.false_eq_true] at h
  simp only [Bool.or_eq_true] at h
  rcases h with (hn | hm) | hp
  · exact not_isPowerful_of_bool hn (by omega) ht.2.2.1
  · exact not_isPowerful_of_bool hm (by omega) ht.2.1
  · exact not_isPowerful_of_bool hp (by omega) ht.2.2.2

/-- Balanced binary-tree range verifier over `[lo, lo + 2^depth)` (`depth = 14` covers `0..16383`
    with recursion depth only `14`, avoiding `maxRecDepth` in kernel reduction). -/
def checkTree (f : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => f lo
  | d + 1, lo => checkTree f d lo && checkTree f d (lo + 2 ^ d)

theorem forall_of_checkTree {f : Nat → Bool} {d lo : Nat}
    (h : checkTree f d lo = true) : ∀ n, lo ≤ n → n < lo + 2 ^ d → f n = true := by
  induction d generalizing lo with
  | zero =>
    intro n hlo hhi
    have : n = lo := by simp at hhi; omega
    subst this; exact h
  | succ d ih =>
    unfold checkTree at h
    simp only [Bool.and_eq_true] at h
    intro n hlo hhi
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    by_cases hlt : n < lo + 2 ^ d
    · exact ih h.1 n hlo hlt
    · exact ih h.2 n (by omega) (by omega)

/-- **Pure-kernel unconditional Step-1 certification up to `2047`** (`depth = 10`, two blocks):
    No three consecutive powerful numbers `(n - 1, n, n + 1)` exist with `n ≤ 2047`. -/
theorem no_step1_powerful_triple_le_2047 :
    ∀ n ≤ 2047, ¬ IsStep1PowerfulTriple n := by
  have h0 : checkTree checkNoStep1 10 0 = true := by decide
  have h1 : checkTree checkNoStep1 10 1024 = true := by decide
  intro n hn
  by_cases hlt : n < 1024
  · exact not_step1_of_check (forall_of_checkTree h0 n (Nat.zero_le n) hlt) (by omega)
  · exact not_step1_of_check (forall_of_checkTree h1 n (by omega) (by omega)) (by omega)

/-- **Pure-kernel unconditional Step-2 certification up to `2047`** (`depth = 10`, two blocks):
    No step-2 powerful triple `(n - 2, n, n + 2)` exists with `n ≤ 2047`. -/
theorem no_step2_powerful_triple_le_2047 :
    ∀ n ≤ 2047, ¬ IsStep2PowerfulTriple n := by
  have h0 : checkTree checkNoStep2 10 0 = true := by decide
  have h1 : checkTree checkNoStep2 10 1024 = true := by decide
  intro n hn
  by_cases hlt : n < 1024
  · exact not_step2_of_check (forall_of_checkTree h0 n (Nat.zero_le n) hlt) (by omega)
  · exact not_step2_of_check (forall_of_checkTree h1 n (by omega) (by omega)) (by omega)

/-! ### 5. Endpoint Cube-Scaling Closure Theorem (`(b, s_0 k^3)` Infinite Family)

    If the endpoint equation `b^3 t^2 = s_0^2 a^3 + 2` has no integer solutions `(a, t)`,
    then for EVERY integer `k`, the scaled endpoint `b^3 t^2 = (s_0 * k^3)^2 a^3 + 2`
    also has no integer solutions `(a, t)` (since `(s_0 k^3)^2 a^3 = s_0^2 (k^2 a)^3`).

    In particular, among the 21 remaining open pairs in Entry 065 (`openKernelsLe30`):
    - `(5, 27)` reduces immediately to `(5, 1)` (unconditionally closed in Entry 059);
    - `(17, 27)` reduces immediately to `(17, 1)` (unconditionally closed in Entry 062).
    This cuts the genuinely open `1 ≤ b, s ≤ 30` kernel pairs from 21 down to **19**. -/

/-- **General Endpoint Cube-Scaling Theorem**:
    no integer solutions for `(b, s_0)` implies no integer solutions for `(b, s_0 * k^3)`
    for every integer `k`. -/
theorem endpoint_cube_scaling {b s0 : Int}
    (hno : ∀ a t : Int, b ^ 3 * t ^ 2 ≠ s0 ^ 2 * a ^ 3 + 2) :
    ∀ k a t : Int, b ^ 3 * t ^ 2 ≠ (s0 * k ^ 3) ^ 2 * a ^ 3 + 2 := by
  intro k a t heq
  apply hno (k ^ 2 * a) t
  have hident : (s0 * k ^ 3) ^ 2 * a ^ 3 = s0 ^ 2 * (k ^ 2 * a) ^ 3 := by grind
  rw [← hident]
  exact heq

/-- Specialization to `(b, k^3)` from `(b, 1)`: closes `(5, 27)` from Entry 059,
    `(17, 27)` from Entry 062, and `(b, k^3)` for every closed `(b, 1)` branch
    (`b ∈ {1, 5, 17, 37, 61, 157, 337}`). -/
theorem endpoint_s1_cube_scaling {b : Int}
    (hno : ∀ a t : Int, b ^ 3 * t ^ 2 ≠ a ^ 3 + 2) :
    ∀ k a t : Int, b ^ 3 * t ^ 2 ≠ (k ^ 3) ^ 2 * a ^ 3 + 2 := by
  intro k a t heq
  apply hno (k ^ 2 * a) t
  have hident : (k ^ 3) ^ 2 * a ^ 3 = (k ^ 2 * a) ^ 3 := by grind
  rw [← hident]
  exact heq

theorem b5_s27_of_b5_s1 (h5 : ∀ a t : Int, (5 : Int) ^ 3 * t ^ 2 ≠ a ^ 3 + 2) :
    ∀ a t : Int, (5 : Int) ^ 3 * t ^ 2 ≠ (27 : Int) ^ 2 * a ^ 3 + 2 := by
  intro a t heq
  have h27 : (27 : Int) = 3 ^ 3 := by decide
  rw [h27] at heq
  exact endpoint_s1_cube_scaling h5 3 a t heq

theorem b17_s27_of_b17_s1 (h17 : ∀ a t : Int, (17 : Int) ^ 3 * t ^ 2 ≠ a ^ 3 + 2) :
    ∀ a t : Int, (17 : Int) ^ 3 * t ^ 2 ≠ (27 : Int) ^ 2 * a ^ 3 + 2 := by
  intro a t heq
  have h27 : (27 : Int) = 3 ^ 3 := by decide
  rw [h27] at heq
  exact endpoint_s1_cube_scaling h17 3 a t heq

/-! ### 6. Axiom Audit -/


end TwoLatticeProp16Bridge


/-!
================================================================================
  Entry 072 — TwoLatticeMasterTheorem:
  End-to-End Unconditional Master Theorem Unifying Entry 070 (Lemmas 16.2 & 16.3)
  and Entry 071 (Cube-Normal Form, Parity Forcing, Prop 16.1 Finite-Search
  Completeness, Small-Range Kernel Certification, and Endpoint Cube-Scaling).
================================================================================
-/

namespace TwoLatticeMasterTheorem

open TwoLatticeIdealDescent
open TwoLatticeIdealDescent.QElem
open TwoLatticeProp16Bridge

/-- Equivalence between Entry 070's `TwoLatticeIdealDescent.ReducedQuadParam` and
    Entry 071's `TwoLatticeProp16Bridge.ReducedQuadParam`. -/
theorem reducedQuadParam_iff {B a x c : Int} :
    TwoLatticeIdealDescent.ReducedQuadParam B a x c ↔
    TwoLatticeProp16Bridge.ReducedQuadParam B a x c := by
  constructor
  · rintro ⟨ha1, hac, hx0, hxa, hdet, hgcd⟩
    exact ⟨ha1, hac, hx0, hxa, hdet, hgcd⟩
  · rintro ⟨ha1, hac, hx0, hxa, hdet, hgcd⟩
    exact ⟨ha1, hac, hx0, hxa, hdet, hgcd⟩

/-- **End-to-End Unconditional Master Theorem for Step-1 and Step-2 Powerful Triples
    (Unifying Entries 070 & 071, Zero External Hypotheses)**:

    For any step `d ∈ {1, 2}` and any search bound `X : Nat`, if `n ≤ X` is the center
    of a Step-1 (`(n - 1, n, n + 1)`) or Step-2 (`(n - 2, n, n + 2)`) powerful triple,
    then unconditionally there exist:
    - `b, r : Nat` with `TwoLatticeProp16Bridge.Squarefree b`, `0 < r`, and cube-normal form `n = b^3 * r^2`;
    - `D, E : Nat` with `0 < D`, `0 < E`, `TwoLatticeProp16Bridge.Squarefree E`, and `n + d = D^2 * E^3`;
    - reduced binary quadratic form parameters `(a, x, c)` for `B = d * b` lying in the
      explicit computable finite list `allReducedQuadParams (d * b)`;
    - a sign `σ ∈ {1, -1}` and quadratic integers `t ∈ J^3`, `s ∈ I · J̄^2`
      (with `I = O` for `d = 1` and `I = 2O + ωO` for `d = 2`, certified via Lemma 16.3)
    such that:
      1. **Cube-normal factorization identity**:
         `t^2 * s^3 = d * a^6 * (d + σ * b * r * ω)`;
      2. **Exact norms**:
         `N(t) = a^3 * D` and `N(s) = d * a^2 * E`;
      3. **Proposition 16.1 finite-search completeness**:
         either `D^5 ≤ X + d` AND `(t.re, t.im) ∈ shortQElems (d * b) (a^3 * D)`,
         or     `E^5 ≤ X + d` AND `(s.re, s.im) ∈ shortQElems (d * b) (d * a^2 * E)`. -/
theorem powerful_triple_two_lattice_finite_search_master {d n X : Nat}
    (hnX : n ≤ X)
    (hstep : (d = 1 ∧ IsStep1PowerfulTriple n) ∨ (d = 2 ∧ IsStep2PowerfulTriple n)) :
    ∃ (b r D E : Nat) (a x c σ : Int)
      (t s : QElem ((d : Int) * (b : Int))),
      (d = 1 ∨ d = 2) ∧
      TwoLatticeProp16Bridge.Squarefree b ∧ 0 < r ∧ n = b * b * b * (r * r) ∧
      0 < D ∧ 0 < E ∧ TwoLatticeProp16Bridge.Squarefree E ∧ n + d = D * D * (E * E * E) ∧
      (σ = 1 ∨ σ = -1) ∧
      TwoLatticeIdealDescent.ReducedQuadParam ((d : Int) * (b : Int)) a x c ∧
      (a, x, c) ∈ allReducedQuadParams (d * b) ∧
      InJcube ((d : Int) * (b : Int)) a x t ∧
      InIJbarSq ((d : Int) * (b : Int)) (d : Int) a x s ∧
      t * t * (s * s * s) =
        QElem.smul ((d : Int) * a * a * a * a * a * a) ⟨(d : Int), σ * ((b : Int) * (r : Int))⟩ ∧
      QElem.norm t = a * a * a * (D : Int) ∧
      QElem.norm s = (d : Int) * a * a * (E : Int) ∧
      ((D ^ 5 ≤ X + d ∧ (t.re, t.im) ∈ shortQElems (d * b) (a.toNat * a.toNat * a.toNat * D)) ∨
       (E ^ 5 ≤ X + d ∧ (s.re, s.im) ∈ shortQElems (d * b) (d * a.toNat * a.toNat * E))) := by
  rcases powerful_triple_to_entry070_input hstep with
    ⟨b, r, h, D, E, hdN, hbSq, hrPos, hhEq, hhPos, hn_bhh, hn_cube, hparN, hDPos, hEPos, hESq, hM_N, _hmin⟩
  have hdI : (d : Int) = 1 ∨ (d : Int) = 2 := by
    rcases hdN with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hbI : (0 : Int) < (b : Int) := by have := hbSq.1; omega
  have hhI : (h : Int) ≠ 0 := by omega
  have hnI : (n : Int) = (b : Int) * (h : Int) * (h : Int) := by
    have : ((n : Nat) : Int) = ((b * h * h : Nat) : Int) := congrArg Int.ofNat hn_bhh
    simpa [Int.natCast_mul] using this
  have hparI : ((d : Int) = 1 → (4 : Int) ∣ (n : Int)) ∧
               ((d : Int) = 2 → ¬ (2 : Int) ∣ (n : Int)) := by
    constructor
    · intro hd1
      have hd1N : d = 1 := by omega
      exact Int.ofNat_dvd.mpr (hparN.1 hd1N)
    · intro hd2 h2n
      have hd2N : d = 2 := by omega
      exact hparN.2 hd2N (Int.ofNat_dvd.mp h2n)
  have hDI : (0 : Int) < (D : Int) := by omega
  have hEI : (0 : Int) < (E : Int) := by omega
  have hMI : (n : Int) + (d : Int) = (D : Int) * (D : Int) * ((E : Int) * (E : Int) * (E : Int)) := by
    have : ((n + d : Nat) : Int) = ((D * D * (E * E * E) : Nat) : Int) := congrArg Int.ofNat hM_N
    simpa [Int.natCast_add, Int.natCast_mul] using this
  rcases two_lattice_factorization hdI hbI hhI hnI hparI hDI hEI hMI with
    ⟨a, x, c, σ, t, s, hσ, hred70, htJ3, hsIJ2, htsEq, hNt, hNs⟩
  have hdb_cast : ((d * b : Nat) : Int) = (d : Int) * (b : Int) := Int.natCast_mul d b
  have hred71 : TwoLatticeProp16Bridge.ReducedQuadParam ((d * b : Nat) : Int) a x c := by
    rw [hdb_cast]
    exact reducedQuadParam_iff.mp hred70
  have hNt_re : t.re * t.re + ((d * b : Nat) : Int) * t.im * t.im = a * a * a * (D : Int) := by
    rw [hdb_cast]
    exact hNt
  have hNs_re : s.re * s.re + ((d * b : Nat) : Int) * s.im * s.im = (d : Int) * a * a * (E : Int) := by
    rw [hdb_cast]
    exact hNs
  rcases prop16_1_finite_search_completeness hdN hbSq.1 hnX hDPos hEPos hM_N hred71 hNt_re hNs_re with
    ⟨hmem_red, hmem_short⟩
  have hh_br : (h : Int) = (b : Int) * (r : Int) := by
    rw [hhEq]; exact Int.natCast_mul b r
  rw [hh_br] at htsEq
  exact ⟨b, r, D, E, a, x, c, σ, t, s, hdN, hbSq, hrPos, hn_cube, hDPos, hEPos, hESq, hM_N,
         hσ, hred70, hmem_red, htJ3, hsIJ2, htsEq, hNt, hNs, hmem_short⟩

/-- Specialization to Step-1 consecutive powerful triples `(n - 1, n, n + 1)`. -/
theorem step1_powerful_triple_two_lattice_master {n X : Nat}
    (hnX : n ≤ X) (h : IsStep1PowerfulTriple n) :
    ∃ (b r D E : Nat) (a x c σ : Int) (t s : QElem ((1 : Int) * (b : Int))),
      TwoLatticeProp16Bridge.Squarefree b ∧ 0 < r ∧ n = b * b * b * (r * r) ∧
      0 < D ∧ 0 < E ∧ TwoLatticeProp16Bridge.Squarefree E ∧ n + 1 = D * D * (E * E * E) ∧
      (σ = 1 ∨ σ = -1) ∧
      TwoLatticeIdealDescent.ReducedQuadParam ((1 : Int) * (b : Int)) a x c ∧
      (a, x, c) ∈ allReducedQuadParams (1 * b) ∧
      InJcube ((1 : Int) * (b : Int)) a x t ∧
      InIJbarSq ((1 : Int) * (b : Int)) 1 a x s ∧
      t * t * (s * s * s) =
        QElem.smul (1 * a * a * a * a * a * a) ⟨1, σ * ((b : Int) * (r : Int))⟩ ∧
      QElem.norm t = a * a * a * (D : Int) ∧
      QElem.norm s = 1 * a * a * (E : Int) ∧
      ((D ^ 5 ≤ X + 1 ∧ (t.re, t.im) ∈ shortQElems (1 * b) (a.toNat * a.toNat * a.toNat * D)) ∨
       (E ^ 5 ≤ X + 1 ∧ (s.re, s.im) ∈ shortQElems (1 * b) (1 * a.toNat * a.toNat * E))) := by
  rcases powerful_triple_two_lattice_finite_search_master hnX (Or.inl ⟨rfl, h⟩) with
    ⟨b, r, D, E, a, x, c, σ, t, s, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  exact ⟨b, r, D, E, a, x, c, σ, t, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- Specialization to Step-2 powerful triples `(n - 2, n, n + 2)` (with `s ∈ I · J̄^2`
    certified via Lemma 16.3 `step2_I_Jbar2_iff_even_norm`). -/
theorem step2_powerful_triple_two_lattice_master {n X : Nat}
    (hnX : n ≤ X) (h : IsStep2PowerfulTriple n) :
    ∃ (b r D E : Nat) (a x c σ : Int) (t s : QElem ((2 : Int) * (b : Int))),
      TwoLatticeProp16Bridge.Squarefree b ∧ 0 < r ∧ n = b * b * b * (r * r) ∧
      0 < D ∧ 0 < E ∧ TwoLatticeProp16Bridge.Squarefree E ∧ n + 2 = D * D * (E * E * E) ∧
      (σ = 1 ∨ σ = -1) ∧
      TwoLatticeIdealDescent.ReducedQuadParam ((2 : Int) * (b : Int)) a x c ∧
      (a, x, c) ∈ allReducedQuadParams (2 * b) ∧
      InJcube ((2 : Int) * (b : Int)) a x t ∧
      InIJbarSq ((2 : Int) * (b : Int)) 2 a x s ∧
      t * t * (s * s * s) =
        QElem.smul (2 * a * a * a * a * a * a) ⟨2, σ * ((b : Int) * (r : Int))⟩ ∧
      QElem.norm t = a * a * a * (D : Int) ∧
      QElem.norm s = 2 * a * a * (E : Int) ∧
      ((D ^ 5 ≤ X + 2 ∧ (t.re, t.im) ∈ shortQElems (2 * b) (a.toNat * a.toNat * a.toNat * D)) ∨
       (E ^ 5 ≤ X + 2 ∧ (s.re, s.im) ∈ shortQElems (2 * b) (2 * a.toNat * a.toNat * E))) := by
  rcases powerful_triple_two_lattice_finite_search_master hnX (Or.inr ⟨rfl, h⟩) with
    ⟨b, r, D, E, a, x, c, σ, t, s, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  exact ⟨b, r, D, E, a, x, c, σ, t, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-! ### Axiom Audit -/

#print axioms powerful_triple_two_lattice_finite_search_master
#print axioms step1_powerful_triple_two_lattice_master
#print axioms step2_powerful_triple_two_lattice_master
#print axioms TwoLatticeIdealDescent.two_lattice_factorization
#print axioms TwoLatticeIdealDescent.step2_I_Jbar2_iff_even_norm
#print axioms TwoLatticeProp16Bridge.prop16_1_finite_search_completeness
#print axioms TwoLatticeProp16Bridge.no_step1_powerful_triple_le_2047
#print axioms TwoLatticeProp16Bridge.no_step2_powerful_triple_le_2047
#print axioms TwoLatticeProp16Bridge.endpoint_cube_scaling

end TwoLatticeMasterTheorem
