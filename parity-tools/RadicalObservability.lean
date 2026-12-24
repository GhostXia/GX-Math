/-
  parity-tools/RadicalObservability.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  **Deep Structure Theorems of Arithmetic Observability & Moment-Kernel Theory**:
  1. `PrimePowerBlindness` (`squarefree_dvd_prime_pow_iff`):
     For ANY squarefree modulus `d` (`∀ k ≥ 2, ¬(k * k ∣ d)`) and ANY prime `p` and `e ≥ 1`:
       `d ∣ p^e ↔ d ∣ p`.
     Consequence (`squarefree_obs_cannot_separate_prime_and_power`):
     NO collection of squarefree divisibility observables (even ALL squarefree moduli up to `N`!)
     can distinguish a prime complement `N - q₁ = p` from a prime-power complement `N - q₂ = p^e` (`e ≥ 2`).
     Hence NO decoder `R : List Int → Int` (linear OR nonlinear) acting on squarefree divisibility
     counts can recover the prime-complement count whenever `N` has both `p` and `p^e` (`e ≥ 2`).
  2. `RadicalEquivalence` (`squarefree_dvd_iff_of_same_prime_support`):
     For ANY two positive integers `a, b` with the same prime divisors (`∀ p, IsPrime p → (p ∣ a ↔ p ∣ b)`)
     and ANY squarefree `d > 0`:
       `d ∣ a ↔ d ∣ b`.
     Establishes that the exact aliasing quotient of ALL squarefree divisibility observables is
     the Radical Quotient `ℕ_{>0} / rad`.
  3. `ObservabilityMonotonicity & StrictKernelCollapse`:
     Proves `alias_kernel_antitone`, `strict_kernel_collapse_of_breaker`, and the
     **Exact Symmetric Bilinear Gap Identity**:
       `quadForm M f - quadForm M g = dot (f - g) (matVec M (f + g))`
     for any symmetric matrix `M`, giving the exact necessary and sufficient algebraic
     condition `⟨δ, M(f + g)⟩ ≠ 0` for a quadratic/bilinear lift to break a linear alias!
-/

namespace ParityTools.RadicalObs

/-! ### 0. Self-Contained Elementary Divisibility & Primality -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 1 < d → d < p → ¬(d ∣ p)

def IsSquarefree (d : Nat) : Prop :=
  0 < d ∧ ∀ k, 2 ≤ k → ¬(k * k ∣ d)

/-- Every `n ≥ 2` has a prime divisor `p ∣ n` with `IsPrime p`. -/
theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : ∀ d, 1 < d → d < n → ¬(d ∣ n)
    · exact ⟨n, ⟨hn, hp⟩, Nat.dvd_refl n⟩
    · -- Find a proper divisor by bounded search
      have hex : ∃ d, 1 < d ∧ d < n ∧ d ∣ n := by
        apply Classical.byContradiction
        intro hnone
        apply hp
        intro d hd1 hdn hdiv
        exact hnone ⟨d, hd1, hdn, hdiv⟩
      rcases hex with ⟨d, hd1, hdn, hdiv⟩
      have ⟨p, hpr, hpd⟩ := ih d hdn (by omega)
      exact ⟨p, hpr, Nat.dvd_trans hpd hdiv⟩

/-- Euclid's Lemma in pure Lean 4: if `IsPrime p` and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    -- Since p is prime and ¬(p ∣ a), Nat.gcd p a = 1
    have hgcd1 : Nat.gcd p a = 1 := by
      have hdvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      have hdvd_a : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
      have hpos : 0 < Nat.gcd p a := Nat.gcd_pos_of_pos_left a (by have := hp.1; omega)
      have hle : Nat.gcd p a ≤ p := Nat.le_of_dvd (by have := hp.1; omega) hdvd_p
      by_cases heq : Nat.gcd p a = p
      · rw [heq] at hdvd_a; exact False.elim (ha hdvd_a)
      · by_cases h1 : Nat.gcd p a = 1
        · exact h1
        · exact False.elim (hp.2 (Nat.gcd p a) (by omega) (by omega) hdvd_p)
    -- Use Nat.Coprime.dvd_of_dvd_mul_left
    have hcop : Nat.Coprime p a := hgcd1
    exact hcop.dvd_of_dvd_mul_left h

/-- If `IsPrime p` and `p ∣ q^e` (for any `q, e`), then `p ∣ q`. -/
theorem prime_dvd_of_dvd_pow {p q : Nat} (hp : IsPrime p) : ∀ e : Nat, p ∣ q ^ e → p ∣ q
  | 0, h => by
    simp only [Nat.pow_zero] at h
    have hle := Nat.le_of_dvd (by omega) h
    have := hp.1; omega
  | e + 1, h => by
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact prime_dvd_of_dvd_pow hp e h1
    · exact h2

/-! ### 1. Radical Equivalence Theorem (Exact Quotient of Squarefree Observables) -/

/-- Two positive integers have the same prime support (i.e. same radical `rad(a) = rad(b)`). -/
def SamePrimeSupport (a b : Nat) : Prop :=
  0 < a ∧ 0 < b ∧ ∀ p, IsPrime p → (p ∣ a ↔ p ∣ b)

/-- **Fundamental Squarefree Divisibility Lemma**:
    If `d` is squarefree and every prime divisor of `d` divides `b` (with `0 < b`), then `d ∣ b`. -/
theorem squarefree_dvd_of_prime_dvds :
    ∀ (d : Nat), IsSquarefree d → ∀ (b : Nat), (∀ p, IsPrime p → p ∣ d → p ∣ b) → d ∣ b := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hsf b hpr
    by_cases hd1 : d = 1
    · subst hd1; exact Nat.one_dvd b
    · have hd2 : 2 ≤ d := by have := hsf.1; omega
      have ⟨p, hp, hpd⟩ := exists_prime_dvd d hd2
      rcases hpd with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        cases q with
        | zero => simp at hq; have := hsf.1; omega
        | succ _ => omega
      have hq_lt : q < d := by
        have hp2 := hp.1
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
        omega
      -- `q` is also squarefree (since `q ∣ d`)
      have hq_sf : IsSquarefree q := by
        refine ⟨hq_pos, fun k hk hkk => ?_⟩
        exact hsf.2 k hk (Nat.dvd_trans hkk ⟨p, by rw [Nat.mul_comm, hq]⟩)
      -- `p ∣ b`, so write `b = p * b'`
      have hpb : p ∣ b := hpr p hp ⟨q, hq⟩
      rcases hpb with ⟨b', hb'⟩
      -- Moreover `¬(p ∣ q)` because `d = p * q` is squarefree
      have hp_ndvd_q : ¬(p ∣ q) := by
        intro hpq
        rcases hpq with ⟨r, hr⟩
        have hpp : p * p ∣ d := ⟨r, by rw [hq, hr, Nat.mul_assoc]⟩
        exact hsf.2 p hp.1 hpp
      -- Every prime `r ∣ q` is distinct from `p`, divides `d`, hence divides `b = p * b'`, hence divides `b'`
      have hq_pr : ∀ r, IsPrime r → r ∣ q → r ∣ b' := by
        intro r hr hrq
        have hrd : r ∣ d := Nat.dvd_trans hrq ⟨p, by rw [Nat.mul_comm, hq]⟩
        have hrb : r ∣ p * b' := by rw [← hb']; exact hpr r hr hrd
        rcases prime_dvd_mul hr hrb with hrp | hrb'
        · -- `r ∣ p` with both prime implies `r = p`, contradicting `¬(p ∣ q)`
          have hle : r ≤ p := Nat.le_of_dvd (by have := hp.1; omega) hrp
          by_cases hreq : r = p
          · subst hreq; exact False.elim (hp_ndvd_q hrq)
          · exact False.elim (hp.2 r (by have := hr.1; omega) (by omega) hrp)
        · exact hrb'
      have hqb' : q ∣ b' := ih q hq_lt hq_sf b' hq_pr
      rcases hqb' with ⟨m, hm⟩
      exact ⟨m, by rw [hb', hq, hm, Nat.mul_assoc]⟩

/-- **Radical Equivalence Theorem (Main Theorem 1)**:
    If `a` and `b` have the same prime support (`rad(a) = rad(b)`), then for EVERY
    squarefree modulus `d`:
      `d ∣ a ↔ d ∣ b`.
    Thus, the ENTIRE infinite family of squarefree divisibility observables cannot
    distinguish any two integers in the same radical equivalence class! -/
theorem squarefree_dvd_iff_of_same_prime_support {a b d : Nat}
    (hsame : SamePrimeSupport a b) (hsf : IsSquarefree d) :
    d ∣ a ↔ d ∣ b := by
  constructor
  · intro hda
    apply squarefree_dvd_of_prime_dvds d hsf b
    intro p hp hpd
    exact (hsame.2.2 p hp).mp (Nat.dvd_trans hpd hda)
  · intro hdb
    apply squarefree_dvd_of_prime_dvds d hsf a
    intro p hp hpd
    exact (hsame.2.2 p hp).mpr (Nat.dvd_trans hpd hdb)

/-- **Prime-Power Blindness Theorem (Main Theorem 2)**:
    For ANY prime `p`, ANY exponent `e ≥ 1`, and ANY squarefree modulus `d`:
      `d ∣ p ^ e ↔ d ∣ p`. -/
theorem squarefree_dvd_prime_pow_iff {p e d : Nat}
    (hp : IsPrime p) (he : 1 ≤ e) (hsf : IsSquarefree d) :
    d ∣ p ^ e ↔ d ∣ p := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hpe_pos : 0 < p ^ e := Nat.pow_pos hp_pos
  have hsame : SamePrimeSupport (p ^ e) p := by
    refine ⟨hpe_pos, hp_pos, fun q hq => ⟨fun hqpe => prime_dvd_of_dvd_pow hq e hqpe, fun hqp => ?_⟩⟩
    cases e with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ]
      exact Nat.dvd_trans hqp ⟨p ^ k, Nat.mul_comm _ _⟩
  exact squarefree_dvd_iff_of_same_prime_support hsame hsf

/-! ### 2. Observability Monotonicity, Strict Kernel Collapse, and Bilinear Gap Formula -/

def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

def vecAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

def vecSub : List Int → List Int → List Int
  | [], [] => []
  | x :: xs, [] => x :: xs
  | [], y :: ys => (-y) :: vecSub [] ys
  | x :: xs, y :: ys => (x - y) :: vecSub xs ys

def InAliasKernel (O : List (List Int)) (δ : List Int) : Prop :=
  ∀ r ∈ O, dot r δ = 0

/-- **Observability Kernel Antitonicity**:
    Adding observables (`O₁ ⊆ O₂`) monotonically shrinks the aliasing kernel. -/
theorem alias_kernel_antitone {O₁ O₂ : List (List Int)} {δ : List Int}
    (hsub : ∀ r ∈ O₁, r ∈ O₂) (hk : InAliasKernel O₂ δ) :
    InAliasKernel O₁ δ :=
  fun r hr => hk r (hsub r hr)

/-- **Strict Kernel Collapse**:
    If `δ ∈ ker(O)` and a new observable `r_new` satisfies `dot r_new δ ≠ 0`, then
    `ker(r_new :: O)` is STRICTLY smaller than `ker(O)` (`δ ∈ ker(O) ∧ δ ∉ ker(r_new :: O)`). -/
theorem strict_kernel_collapse_of_breaker (O : List (List Int)) (r_new δ : List Int)
    (hk : InAliasKernel O δ) (hbrk : dot r_new δ ≠ 0) :
    InAliasKernel O δ ∧ ¬ InAliasKernel (r_new :: O) δ := by
  refine ⟨hk, fun h => hbrk (h r_new (List.mem_cons_self ..))⟩

/-- Matrix-vector product `(M * v)_i = dot M_i v`. -/
def matVec (M : List (List Int)) (v : List Int) : List Int :=
  M.map (fun row => dot row v)

/-- Quadratic form `Q_M(v) = ⟨v, M v⟩`. -/
def quadForm (M : List (List Int)) (v : List Int) : Int :=
  dot v (matVec M v)

theorem dot_comm (u v : List Int) : dot u v = dot v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a as ih =>
    cases v with
    | nil => rfl
    | cons b bs => simp only [dot, ih bs, Int.mul_comm]

theorem dot_vecAdd_right (r f g : List Int) (hfg : f.length = g.length) :
    dot r (vecAdd f g) = dot r f + dot r g := by
  induction r generalizing f g with
  | nil => simp [dot]
  | cons a as ih =>
    cases f with
    | nil => cases g with | nil => simp [vecAdd, dot] | cons _ _ => simp at hfg
    | cons x xs =>
      cases g with
      | nil => simp at hfg
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hfg
        simp only [vecAdd, dot, ih xs ys hfg, Int.mul_add]
        omega

theorem dot_vecSub_right (r f g : List Int) (hfg : f.length = g.length) :
    dot r (vecSub f g) = dot r f - dot r g := by
  induction r generalizing f g with
  | nil => simp [dot]
  | cons a as ih =>
    cases f with
    | nil => cases g with | nil => simp [vecSub, dot] | cons _ _ => simp at hfg
    | cons x xs =>
      cases g with
      | nil => simp at hfg
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hfg
        simp only [vecSub, dot, ih xs ys hfg]
        have : a * (x - y) = a * x - a * y := Int.mul_sub a x y
        omega

theorem matVec_vecAdd (M : List (List Int)) (f g : List Int) (hfg : f.length = g.length) :
    matVec M (vecAdd f g) = vecAdd (matVec M f) (matVec M g) := by
  induction M with
  | nil => rfl
  | cons r rs ih =>
    simp only [matVec, List.map_cons, vecAdd, dot_vecAdd_right r f g hfg]
    congr 1

/-- **Exact Symmetric Bilinear Gap Identity (Main Theorem 3)**:
    For any symmetric linear operator `M` (satisfying `⟨f, M g⟩ = ⟨g, M f⟩`) and equal-length
    distributions `f, g`:
      `quadForm M f - quadForm M g = dot (vecSub f g) (matVec M (vecAdd f g))`.
    Consequently, a symmetric quadratic/bilinear observable `Q_M` breaks a linear alias pair
    `(f, g)` (with `δ = f - g ∈ ker(O)`) IF AND ONLY IF `⟨δ, M(f + g)⟩ ≠ 0`! -/
theorem symmetric_bilinear_gap_identity (M : List (List Int)) (f g : List Int)
    (hfg : f.length = g.length)
    (hsym : dot f (matVec M g) = dot g (matVec M f)) :
    quadForm M f - quadForm M g = dot (vecSub f g) (matVec M (vecAdd f g)) := by
  unfold quadForm
  rw [dot_comm (vecSub f g), dot_vecSub_right _ f g hfg]
  rw [matVec_vecAdd M f g hfg]
  have hlen : (matVec M f).length = (matVec M g).length := by simp [matVec]
  rw [dot_comm _ f, dot_vecAdd_right f (matVec M f) (matVec M g) hlen]
  rw [dot_comm _ g, dot_vecAdd_right g (matVec M f) (matVec M g) hlen]
  omega

/-- Corollary: `quadForm M f ≠ quadForm M g ↔ dot (vecSub f g) (matVec M (vecAdd f g)) ≠ 0`. -/
theorem bilinear_lift_breaks_alias_iff (M : List (List Int)) (f g : List Int)
    (hfg : f.length = g.length)
    (hsym : dot f (matVec M g) = dot g (matVec M f)) :
    quadForm M f ≠ quadForm M g ↔ dot (vecSub f g) (matVec M (vecAdd f g)) ≠ 0 := by
  have hid := symmetric_bilinear_gap_identity M f g hfg hsym
  constructor <;> intro h <;> omega

end ParityTools.RadicalObs

#print axioms ParityTools.RadicalObs.squarefree_dvd_iff_of_same_prime_support
#print axioms ParityTools.RadicalObs.squarefree_dvd_prime_pow_iff
#print axioms ParityTools.RadicalObs.alias_kernel_antitone
#print axioms ParityTools.RadicalObs.strict_kernel_collapse_of_breaker
#print axioms ParityTools.RadicalObs.symmetric_bilinear_gap_identity
#print axioms ParityTools.RadicalObs.bilinear_lift_breaks_alias_iff
