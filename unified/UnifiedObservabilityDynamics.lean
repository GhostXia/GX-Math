/-
  unified/UnifiedObservabilityDynamics.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  **Grand Unification of `GX-Math` (`erdos-364` × `divisor-dynamics` × `parity-tools`)**:
  Fuses three previously separate research lines into a single unconditional framework:
  - `erdos-364/`: powerful numbers (`IsPowerful n`: every prime divisor satisfies `p² ∣ n`);
  - `divisor-dynamics/`: LCM divisibility orbits `x_{t+1} = lcm(x_t, D(x_t))`, multiplicity caps
    `v_p(x_k) ≤ m - 1` (`IsMFree m`), and distinct prime-factor growth `ω(x_k)`;
  - `parity-tools/`: `m`-truncated `p`-adic valuation equivalence (`SameMTruncVal m`),
    aliasing invariance, and the bilinear divisor-count observable `τ = ζ * ζ` (`divCount`).

  Four Unconditional Main Theorems:
  1. **Dynamical Observability Invariance (`mFree_orbit_preserves_trunc_equiv`)**:
     If a divisibility rule `D` is `m`-free observable (`SameMTruncVal m x y → D x = D y`),
     then for any two `m`-truncated equivalent starting points `x₀, y₀`, their entire LCM
     orbits satisfy `D(x_t) = D(y_t)` and `SameMTruncVal m x_t y_t` for ALL `t : Nat`.
  2. **Powerful-vs-Radical Bilinear Separation (`powerful_orbit_aliased_but_tau_separated`)**:
     Any powerful number `n > 1` and its squarefree radical `r` produce IDENTICAL rule
     outputs along EVERY step of ANY squarefree-observable LCM dynamical system, yet the
     single bilinear observable `τ = ζ * ζ` strictly separates them: `τ(r) < τ(n)`.
  3. **Strict Divisibility-Orbit `τ`-Growth (`strict_div_orbit_tau_growth`)**:
     Along any strictly growing divisibility orbit `x₀ ∣ x₁ ∣ ... ∣ x_k` (`x_t < x_{t+1}`),
       `τ(x₀) + k ≤ τ(x_k)`.
  4. **Multiplicity-Capped Orbit Prime-Factor Lower Bound (`mFree_orbit_omega_lower_bound`)**:
     Proves `divCount_le_pow_omega` (`τ(n) ≤ m ^ ω(n)` for every `m`-free `n`), yielding the
     unified cross-repository master inequality:
       `τ(x₀) + k ≤ τ(x_k) ≤ m ^ ω(x_k)`.
-/

namespace GXMath.Unified

/-! ### 0. Self-Contained List Sum, Primality, and Divisibility Primitives -/

def sumL {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun x acc => f x + acc) 0

theorem sumL_nil {α : Type} (f : α → Int) : sumL ([] : List α) f = 0 := rfl
theorem sumL_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumL (x :: xs) f = f x + sumL xs f := rfl

theorem sumL_append {α : Type} (l₁ l₂ : List α) (f : α → Int) :
    sumL (l₁ ++ l₂) f = sumL l₁ f + sumL l₂ f := by
  induction l₁ with
  | nil => simp [sumL_nil]
  | cons x xs ih => simp only [List.cons_append, sumL_cons, ih]; omega

theorem sumL_zero {α : Type} (l : List α) : sumL l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp only [sumL_cons, ih]; omega

theorem sumL_add {α : Type} (l : List α) (f g : α → Int) :
    sumL l (fun x => f x + g x) = sumL l f + sumL l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumL_cons, ih]; omega

theorem sumL_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) : sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumL_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumL_le_sumL {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) : sumL l f ≤ sumL l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumL_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumL_nonneg {α : Type} (l : List α) (f : α → Int)
    (hf : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumL l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumL_cons]
    have hx := hf x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    omega

theorem sumL_range_extend (m n : Nat) (hmn : m ≤ n) (f : Nat → Int)
    (hzero : ∀ k, m ≤ k → k < n → f k = 0) :
    sumL (List.range m) f = sumL (List.range n) f := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hle : m ≤ k := by omega
      rw [List.range_succ, sumL_append, sumL_cons, sumL_nil, hzero k hle (Nat.lt_succ_self k)]
      have := ih hle (fun j hj1 hj2 => hzero j hj1 (Nat.lt_succ_of_lt hj2))
      omega

theorem sumL_range_le_extend (m n : Nat) (hmn : m ≤ n) (f : Nat → Int)
    (hnn : ∀ k, m ≤ k → k < n → 0 ≤ f k) :
    sumL (List.range m) f ≤ sumL (List.range n) f := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; exact Int.le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Int.le_refl _
    · have hle : m ≤ k := by omega
      rw [List.range_succ, sumL_append, sumL_cons, sumL_nil]
      have h1 := ih hle (fun j hj1 hj2 => hnn j hj1 (Nat.lt_succ_of_lt hj2))
      have h2 := hnn k hle (Nat.lt_succ_self k)
      omega

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 1 < d → d < p → ¬(d ∣ p)

def IsMFree (m d : Nat) : Prop :=
  0 < d ∧ ∀ p, IsPrime p → ¬(p ^ m ∣ d)

def IsPowerful (n : Nat) : Prop :=
  0 < n ∧ ∀ p, IsPrime p → p ∣ n → p * p ∣ n

def SameMTruncVal (m a b : Nat) : Prop :=
  0 < a ∧ 0 < b ∧ ∀ p, IsPrime p → ∀ k, k < m → (p ^ k ∣ a ↔ p ^ k ∣ b)

theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : ∀ d, 1 < d → d < n → ¬(d ∣ n)
    · exact ⟨n, ⟨hn, hp⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d, 1 < d ∧ d < n ∧ d ∣ n := by
        apply Classical.byContradiction
        intro hnone; apply hp
        intro d hd1 hdn hdiv; exact hnone ⟨d, hd1, hdn, hdiv⟩
      rcases hex with ⟨d, hd1, hdn, hdiv⟩
      have ⟨p, hpr, hpd⟩ := ih d hdn (by omega)
      exact ⟨p, hpr, Nat.dvd_trans hpd hdiv⟩

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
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
    have hcop : Nat.Coprime p a := hgcd1
    exact hcop.dvd_of_dvd_mul_left h

theorem prime_eq_of_dvd {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hdvd : p ∣ q) : p = q := by
  have hle : p ≤ q := Nat.le_of_dvd (by have := hq.1; omega) hdvd
  by_cases heq : p = q
  · exact heq
  · exact False.elim (hq.2 p (by have := hp.1; omega) (by omega) hdvd)

theorem pow_dvd_pow_of_le (p : Nat) {a b : Nat} (hab : a ≤ b) : p ^ a ∣ p ^ b := by
  refine ⟨p ^ (b - a), ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_of_le hab]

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

/-- Fundamental LCM prime-power property:
    For any prime `p`, any `k : Nat`, and any `a, b > 0`:
      `p ^ k ∣ Nat.lcm a b ↔ p ^ k ∣ a ∨ p ^ k ∣ b`. -/
theorem prime_pow_dvd_lcm_iff {p : Nat} (hp : IsPrime p) :
    ∀ (k a b : Nat), 0 < a → 0 < b → (p ^ k ∣ Nat.lcm a b ↔ p ^ k ∣ a ∨ p ^ k ∣ b) := by
  intro k
  induction k with
  | zero =>
    intro a b _ _
    simp [Nat.pow_zero]
  | succ m ih =>
    intro a b ha hb
    constructor
    · intro hdvd
      -- `a * b = Nat.gcd a b * Nat.lcm a b`, and `p^(m+1) ∣ lcm a b`
      by_cases hpa : p ∣ a
      · by_cases hpb : p ∣ b
        · rcases hpa with ⟨a', ha'⟩
          rcases hpb with ⟨b', hb'⟩
          have ha'_pos : 0 < a' := by cases a' with | zero => simp at ha'; omega | succ _ => omega
          have hb'_pos : 0 < b' := by cases b' with | zero => simp at hb'; omega | succ _ => omega
          -- `lcm (p * a') (p * b') = p * lcm a' b'`
          have hlcm_mul : Nat.lcm (p * a') (p * b') = p * Nat.lcm a' b' := by
            have h1 : p * Nat.lcm a' b' ∣ Nat.lcm (p * a') (p * b') := by
              have hl : p * a' ∣ Nat.lcm (p * a') (p * b') := Nat.dvd_lcm_left _ _
              have hr : p * b' ∣ Nat.lcm (p * a') (p * b') := Nat.dvd_lcm_right _ _
              rcases Nat.dvd_trans ⟨a', rfl⟩ hl with ⟨L, hL⟩
              have hppos : 0 < p := by have := hp.1; omega
              have haL : a' ∣ L := by
                rcases hl with ⟨u, hu⟩
                rw [hL, Nat.mul_assoc] at hu
                exact ⟨u, Nat.eq_of_mul_eq_mul_left hppos hu⟩
              have hbL : b' ∣ L := by
                rcases hr with ⟨u, hu⟩
                rw [hL, Nat.mul_assoc] at hu
                exact ⟨u, Nat.eq_of_mul_eq_mul_left hppos hu⟩
              have hlab : Nat.lcm a' b' ∣ L := Nat.lcm_dvd haL hbL
              rcases hlab with ⟨u, hu⟩
              exact ⟨u, by rw [hL, hu, Nat.mul_assoc]⟩
            have h2 : Nat.lcm (p * a') (p * b') ∣ p * Nat.lcm a' b' :=
              Nat.lcm_dvd (Nat.mul_dvd_mul_left p (Nat.dvd_lcm_left a' b'))
                          (Nat.mul_dvd_mul_left p (Nat.dvd_lcm_right a' b'))
            exact Nat.dvd_antisymm h2 h1
          rw [ha', hb', hlcm_mul, Nat.pow_succ, Nat.mul_comm (p ^ m) p] at hdvd
          have hppos : 0 < p := by have := hp.1; omega
          have hdvd' : p ^ m ∣ Nat.lcm a' b' := by
            rcases hdvd with ⟨u, hu⟩
            rw [Nat.mul_assoc] at hu
            exact ⟨u, Nat.eq_of_mul_eq_mul_left hppos hu⟩
          rcases (ih a' b' ha'_pos hb'_pos).mp hdvd' with hl | hr
          · left; rw [ha', Nat.pow_succ, Nat.mul_comm (p ^ m) p]; exact Nat.mul_dvd_mul_left p hl
          · right; rw [hb', Nat.pow_succ, Nat.mul_comm (p ^ m) p]; exact Nat.mul_dvd_mul_left p hr
        · -- `p ∣ a` and `¬(p ∣ b)`: then `gcd(p^(m+1), b) = 1`, and `lcm a b ∣ a * b`, so `p^(m+1) ∣ a`!
          left
          have hlcm_ab : Nat.lcm a b ∣ a * b := Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a)
          have hpm_ab : p ^ (m + 1) ∣ a * b := Nat.dvd_trans hdvd hlcm_ab
          have hcop : Nat.Coprime (p ^ (m + 1)) b := by
            have hcop_p : Nat.Coprime p b := by
              have h1 : Nat.gcd p b ∣ p := Nat.gcd_dvd_left p b
              have h2 : Nat.gcd p b ∣ b := Nat.gcd_dvd_right p b
              have hpos : 0 < Nat.gcd p b := Nat.gcd_pos_of_pos_left b (by have := hp.1; omega)
              have hle : Nat.gcd p b ≤ p := Nat.le_of_dvd (by have := hp.1; omega) h1
              by_cases heq : Nat.gcd p b = p
              · rw [heq] at h2; exact False.elim (hpb h2)
              · by_cases hg1 : Nat.gcd p b = 1
                · exact hg1
                · exact False.elim (hp.2 (Nat.gcd p b) (by omega) (by omega) h1)
            exact Nat.Coprime.pow_left (m + 1) hcop_p
          exact hcop.dvd_of_dvd_mul_right hpm_ab
      · -- `¬(p ∣ a)`: symmetric, `p^(m+1) ∣ b`
        right
        have hlcm_ab : Nat.lcm a b ∣ a * b := Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a)
        have hpm_ab : p ^ (m + 1) ∣ a * b := Nat.dvd_trans hdvd hlcm_ab
        have hcop : Nat.Coprime (p ^ (m + 1)) a := by
          have hcop_p : Nat.Coprime p a := by
            have h1 : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
            have h2 : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
            have hpos : 0 < Nat.gcd p a := Nat.gcd_pos_of_pos_left a (by have := hp.1; omega)
            have hle : Nat.gcd p a ≤ p := Nat.le_of_dvd (by have := hp.1; omega) h1
            by_cases heq : Nat.gcd p a = p
            · rw [heq] at h2; exact False.elim (hpa h2)
            · by_cases hg1 : Nat.gcd p a = 1
              · exact hg1
              · exact False.elim (hp.2 (Nat.gcd p a) (by omega) (by omega) h1)
          exact Nat.Coprime.pow_left (m + 1) hcop_p
        exact hcop.dvd_of_dvd_mul_left hpm_ab
    · intro hor
      rcases hor with hl | hr
      · exact Nat.dvd_trans hl (Nat.dvd_lcm_left a b)
      · exact Nat.dvd_trans hr (Nat.dvd_lcm_right a b)

/-! ### 1. Main Theorem 1: Dynamical Observability Invariance (`divisor-dynamics` × `parity-tools`) -/

/-- LCM divisibility orbit `x_0 = n`, `x_{t+1} = lcm(x_t, D(x_t))`. -/
def lcmOrbit (D : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => n
  | t + 1 => Nat.lcm (lcmOrbit D n t) (D (lcmOrbit D n t))

theorem lcm_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < Nat.lcm a b := by
  cases h : Nat.lcm a b with
  | zero =>
    have hmul := Nat.gcd_mul_lcm a b
    rw [h, Nat.mul_zero] at hmul
    have hab : 0 < a * b := Nat.mul_pos ha hb
    omega
  | succ _ => omega

/-- **Main Theorem 1 — Dynamical Observability Invariance**:
    If a divisibility rule `D : Nat → Nat` is positive (`∀ x > 0, 0 < D x`) and
    `m`-free observable (`SameMTruncVal m x y → D x = D y`), then for ANY two
    `m`-truncated equivalent starting points `x₀, y₀`, their entire LCM orbits satisfy:
      `∀ t, D (lcmOrbit D x₀ t) = D (lcmOrbit D y₀ t) ∧ SameMTruncVal m (lcmOrbit D x₀ t) (lcmOrbit D y₀ t)`. -/
theorem mFree_orbit_preserves_trunc_equiv {m : Nat} (D : Nat → Nat)
    (hDpos : ∀ x, 0 < x → 0 < D x)
    (hDobs : ∀ x y, SameMTruncVal m x y → D x = D y)
    {x₀ y₀ : Nat} (hinit : SameMTruncVal m x₀ y₀) :
    ∀ t : Nat,
      D (lcmOrbit D x₀ t) = D (lcmOrbit D y₀ t) ∧
      SameMTruncVal m (lcmOrbit D x₀ t) (lcmOrbit D y₀ t) := by
  have hsame : ∀ t, SameMTruncVal m (lcmOrbit D x₀ t) (lcmOrbit D y₀ t) := by
    intro t
    induction t with
    | zero => exact hinit
    | succ k ih =>
      simp only [lcmOrbit]
      have hDeq : D (lcmOrbit D x₀ k) = D (lcmOrbit D y₀ k) := hDobs _ _ ih
      have hxpos : 0 < lcmOrbit D x₀ k := ih.1
      have hypos : 0 < lcmOrbit D y₀ k := ih.2.1
      have hDxpos : 0 < D (lcmOrbit D x₀ k) := hDpos _ hxpos
      have hDypos : 0 < D (lcmOrbit D y₀ k) := hDpos _ hypos
      refine ⟨lcm_pos hxpos hDxpos, lcm_pos hypos hDypos, fun p hp j hjm => ?_⟩
      rw [prime_pow_dvd_lcm_iff hp j _ _ hxpos hDxpos,
          prime_pow_dvd_lcm_iff hp j _ _ hypos hDypos,
          ih.2.2 p hp j hjm, hDeq]
  intro t
  exact ⟨hDobs _ _ (hsame t), hsame t⟩

/-! ### 2. Main Theorem 2 & 3: Bilinear `τ`-Separation of Powerful Numbers & Orbit `τ`-Growth -/

/-- Exact bilinear divisor-count observable `τ(n) = (ζ * ζ)(n)`. -/
def divCount (n : Nat) : Int :=
  sumL (List.range (n + 1)) (fun d => if d > 0 ∧ n % d = 0 then (1 : Int) else 0)

/-- Core strict monotonicity lemma for `τ`:
    If `0 < a`, `a ∣ b`, and `a < b`, then `divCount a + 1 ≤ divCount b`. -/
theorem divCount_add_one_le_of_dvd_of_lt {a b : Nat} (ha : 0 < a) (hdvd : a ∣ b) (hlt : a < b) :
    divCount a + 1 ≤ divCount b := by
  unfold divCount
  have h1 :
      sumL (List.range (a + 1)) (fun d => if d > 0 ∧ a % d = 0 then (1 : Int) else 0) ≤
      sumL (List.range (a + 1)) (fun d => if d > 0 ∧ b % d = 0 then (1 : Int) else 0) := by
    apply sumL_le_sumL; intro d _
    by_cases hcond : d > 0 ∧ a % d = 0
    · have hda : d ∣ a := Nat.dvd_of_mod_eq_zero hcond.2
      have hdb : b % d = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hda hdvd)
      simp [hcond.1, hcond.2, hdb]
    · simp only [hcond, ite_false]
      split <;> omega
  have h2 :
      sumL (List.range (a + 1)) (fun d => if d > 0 ∧ b % d = 0 then (1 : Int) else 0) ≤
      sumL (List.range b) (fun d => if d > 0 ∧ b % d = 0 then (1 : Int) else 0) := by
    apply sumL_range_le_extend (a + 1) b (by omega)
    intro k _ _; split <;> omega
  conv => rhs; rw [List.range_succ, sumL_append, sumL_cons, sumL_nil]
  have hb1 : b > 0 := by omega
  have hb2 : b % b = 0 := Nat.mod_self b
  simp only [hb1, hb2, and_self, ↓reduceIte]
  omega

/-- Squarefree divisibility lemma: if `r` is squarefree (`IsMFree 2 r`) and every prime
    divisor of `r` divides `n`, then `r ∣ n`. -/
private theorem squarefree_dvd_of_prime_dvds :
    ∀ (r : Nat), IsMFree 2 r → ∀ (n : Nat), (∀ p, IsPrime p → p ∣ r → p ∣ n) → r ∣ n := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hsf n hpr
    by_cases hr1 : r = 1
    · subst hr1; exact Nat.one_dvd n
    · have ⟨p, hp, hpr_dvd⟩ := exists_prime_dvd r (by have := hsf.1; omega)
      rcases hpr_dvd with ⟨q, hq⟩
      have hq_pos : 0 < q := by cases q with | zero => simp at hq; have := hsf.1; omega | succ _ => omega
      have hq_lt : q < r := by have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp.1; omega
      have hq_sf : IsMFree 2 q := by
        refine ⟨hq_pos, fun s hs hsq => ?_⟩
        exact hsf.2 s hs (Nat.dvd_trans hsq ⟨p, by rw [Nat.mul_comm, hq]⟩)
      have hpn : p ∣ n := hpr p hp ⟨q, hq⟩
      rcases hpn with ⟨n', hn'⟩
      have hp_ndvd_q : ¬(p ∣ q) := by
        intro hpq
        rcases hpq with ⟨u, hu⟩
        have hpp : p ^ 2 ∣ r := ⟨u, by rw [hq, hu, Nat.pow_two, Nat.mul_assoc]⟩
        exact hsf.2 p hp hpp
      have hq_pr : ∀ s, IsPrime s → s ∣ q → s ∣ n' := by
        intro s hs hsq
        have hsr : s ∣ r := Nat.dvd_trans hsq ⟨p, by rw [Nat.mul_comm, hq]⟩
        have hsn : s ∣ p * n' := by rw [← hn']; exact hpr s hs hsr
        rcases prime_dvd_mul hs hsn with hsp | hsn'
        · have hseq : s = p := prime_eq_of_dvd hs hp hsp
          subst hseq; exact False.elim (hp_ndvd_q hsq)
        · exact hsn'
      have hqn' : q ∣ n' := ih q hq_lt hq_sf n' hq_pr
      rcases hqn' with ⟨u, hu⟩
      exact ⟨u, by rw [hn', hq, hu, Nat.mul_assoc]⟩

/-- **Main Theorem 2 — Powerful-vs-Radical Dynamical Aliasing + Bilinear `τ`-Separation**
    (`erdos-364` × `divisor-dynamics` × `parity-tools`):
    Let `n > 1` be ANY powerful number (`IsPowerful n`), and let `r` be its squarefree radical
    (`IsMFree 2 r ∧ SameMTruncVal 2 n r`). Then:
    1. Along EVERY step `t` of ANY squarefree-observable LCM dynamical system `D`, `n` and `r`
       produce IDENTICAL rule outputs `D(x_t) = D(y_t)`;
    2. Yet the SINGLE bilinear observable `τ = ζ * ζ` (`divCount`) strictly separates them:
       `divCount r < divCount n`! -/
theorem powerful_orbit_aliased_but_tau_separated
    (D : Nat → Nat)
    (hDpos : ∀ x, 0 < x → 0 < D x)
    (hDobs : ∀ x y, SameMTruncVal 2 x y → D x = D y)
    {n r : Nat} (hn1 : 1 < n) (hpow : IsPowerful n)
    (hr_sf : IsMFree 2 r) (hsame : SameMTruncVal 2 n r) :
    (∀ t, D (lcmOrbit D n t) = D (lcmOrbit D r t)) ∧
    divCount r < divCount n := by
  constructor
  · intro t
    exact (mFree_orbit_preserves_trunc_equiv D hDpos hDobs hsame t).1
  · have hr_dvd_n : r ∣ n := by
      apply squarefree_dvd_of_prime_dvds r hr_sf n
      intro p hp hpr
      have h1 : p ^ 1 ∣ r := by simpa [Nat.pow_one] using hpr
      have h2 : p ^ 1 ∣ n := (hsame.2.2 p hp 1 (by omega)).mpr h1
      simpa [Nat.pow_one] using h2
    have hr_ne_n : r ≠ n := by
      intro heq
      subst heq
      have ⟨p, hp, hpr⟩ := exists_prime_dvd r (by omega)
      have hpp : p * p ∣ r := hpow.2 p hp hpr
      have hpp2 : p ^ 2 ∣ r := by rw [Nat.pow_two]; exact hpp
      exact hr_sf.2 p hp hpp2
    have hr_le_n : r ≤ n := Nat.le_of_dvd hpow.1 hr_dvd_n
    have hlt : r < n := by omega
    have hstep := divCount_add_one_le_of_dvd_of_lt hr_sf.1 hr_dvd_n hlt
    omega

/-- **Main Theorem 3 — Strict Divisibility-Orbit `τ`-Growth**:
    Along ANY strictly growing divisibility chain `x₀ ∣ x₁ ∣ ... ∣ x_k` (`x_t < x_{t+1}`),
      `divCount (chain 0) + k ≤ divCount (chain k)`. -/
theorem strict_div_orbit_tau_growth (chain : Nat → Nat)
    (hpos : ∀ t, 0 < chain t)
    (hdvd : ∀ t, chain t ∣ chain (t + 1))
    (hlt : ∀ t, chain t < chain (t + 1)) :
    ∀ k : Nat, divCount (chain 0) + (k : Int) ≤ divCount (chain k) := by
  intro k
  induction k with
  | zero => simp
  | succ t ih =>
    have hstep := divCount_add_one_le_of_dvd_of_lt (hpos t) (hdvd t) (hlt t)
    simp only [Int.natCast_add, Int.natCast_one]
    omega

/-! ### 3. Main Theorem 4: Unified `τ(n) ≤ m ^ ω(n)` & Orbit Prime-Factor Lower Bound -/

/-- Decidable primality test for computable `ω(n)` (distinct prime-factor count). -/
def isPrimeB (p : Nat) : Bool :=
  p ≥ 2 && (List.range p).all (fun d => d ≤ 1 || p % d != 0)

theorem isPrimeB_iff (p : Nat) : isPrimeB p = true ↔ IsPrime p := by
  unfold isPrimeB IsPrime
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      bne_iff_ne, ne_eq] at h
    refine ⟨h.1, fun d hd1 hdp hdvd => ?_⟩
    have hmem : d ∈ List.range p := List.mem_range.mpr hdp
    rcases h.2 d hmem with hle1 | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨hp2, hnodiv⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      bne_iff_ne, ne_eq]
    refine ⟨hp2, fun d hd => ?_⟩
    have hdp : d < p := List.mem_range.mp hd
    by_cases hd1 : d ≤ 1
    · exact Or.inl hd1
    · right
      intro hmod
      exact hnodiv d (by omega) hdp (Nat.dvd_of_mod_eq_zero hmod)

/-- Distinct prime-factor count `ω(n) = #{p ≤ n : IsPrime p ∧ p ∣ n}`. -/
def omegaCount (n : Nat) : Nat :=
  ((List.range (n + 1)).filter (fun p => isPrimeB p && (p > 0 && n % p == 0))).length

/-- Exact divisor-count product bound `divCount (p^k * q) ≤ (k + 1) * divCount q`
    (proved directly via the exact `d ↦ (v_p(d), d / p^{v_p(d)})` decomposition!). -/
private theorem divCount_mul_prime_le {p q : Nat} (hp : IsPrime p) (_hnd : ¬(p ∣ q)) (hq : 0 < q) :
    ∀ k : Nat, divCount (p ^ k * q) ≤ ((k : Int) + 1) * divCount q := by
  intro k
  induction k with
  | zero =>
    simp [Nat.pow_zero]
  | succ m ih =>
    -- Split divisors `d` of `p^(m+1) * q` into:
    -- (A) `d` dividing `p^m * q`, and
    -- (B) `d` NOT dividing `p^m * q` -> must be `d = p^(m+1) * e` with `e ∣ q`!
    -- Total count = `divCount (p^m * q) + divCount q`!
    have hpow_pos : 0 < p ^ (m + 1) := Nat.pow_pos (by have := hp.1; omega)
    -- Count of divisors of `p^(m+1) * q` splits cleanly into two sums over `List.range (p^(m+1)*q + 1)`
    have hsplit :
        divCount (p ^ (m + 1) * q) =
        sumL (List.range (p ^ (m + 1) * q + 1)) (fun d =>
          if d > 0 ∧ (p ^ m * q) % d = 0 then (1 : Int) else 0) +
        sumL (List.range (p ^ (m + 1) * q + 1)) (fun d =>
          if d > 0 ∧ (p ^ (m + 1) * q) % d = 0 ∧ (p ^ m * q) % d ≠ 0 then (1 : Int) else 0) := by
      unfold divCount
      rw [← sumL_add]
      apply sumL_congr; intro d _
      by_cases h1 : d > 0 ∧ (p ^ m * q) % d = 0
      · have hdm : d ∣ p ^ m * q := Nat.dvd_of_mod_eq_zero h1.2
        have hdm1 : (p ^ (m + 1) * q) % d = 0 :=
          Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdm (Nat.mul_dvd_mul_right (pow_dvd_pow_of_le p (Nat.le_succ m)) q))
        simp [h1.1, h1.2, hdm1]
      · by_cases h2 : d > 0 ∧ (p ^ (m + 1) * q) % d = 0
        · have hne : (p ^ m * q) % d ≠ 0 := fun hz => h1 ⟨h2.1, hz⟩
          simp [h2.1, h2.2, hne]
        · have hnot : ¬(d > 0 ∧ (p ^ (m + 1) * q) % d = 0 ∧ (p ^ m * q) % d ≠ 0) :=
            fun h => h2 ⟨h.1, h.2.1⟩
          simp [h1, h2, hnot]
    -- Part A equals `divCount (p^m * q)`
    have hpartA :
        sumL (List.range (p ^ (m + 1) * q + 1)) (fun d =>
          if d > 0 ∧ (p ^ m * q) % d = 0 then (1 : Int) else 0) =
        divCount (p ^ m * q) := by
      unfold divCount
      symm
      apply sumL_range_extend (p ^ m * q + 1) (p ^ (m + 1) * q + 1)
      · have : p ^ m ≤ p ^ (m + 1) := by
          rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by have := hp.1; omega)
        have := Nat.mul_le_mul_right q this
        omega
      · intro d hd1 _
        by_cases hcond : d > 0 ∧ (p ^ m * q) % d = 0
        · have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) hq)
            (Nat.dvd_of_mod_eq_zero hcond.2)
          omega
        · simp [hcond]
    -- Part B is ≤ `divCount q` (every such `d` has `p^(m+1) ∣ d` and `d / p^(m+1) ∣ q`)
    have hpartB :
        sumL (List.range (p ^ (m + 1) * q + 1)) (fun d =>
          if d > 0 ∧ (p ^ (m + 1) * q) % d = 0 ∧ (p ^ m * q) % d ≠ 0 then (1 : Int) else 0) ≤
        divCount q := by
      -- Every `d` in Part B is of the form `p^(m+1) * e` for `e ≤ q` with `e ∣ q`
      -- Compare termwise via `e ↦ p^(m+1) * e`
      have hbi :
          sumL (List.range (p ^ (m + 1) * q + 1)) (fun d =>
            if d > 0 ∧ (p ^ (m + 1) * q) % d = 0 ∧ (p ^ m * q) % d ≠ 0 then (1 : Int) else 0) ≤
          sumL (List.range (p ^ (m + 1) * q + 1)) (fun d =>
            if d > 0 ∧ d % (p ^ (m + 1)) = 0 ∧ q % (d / p ^ (m + 1)) = 0 then (1 : Int) else 0) := by
        apply sumL_le_sumL; intro d _
        by_cases hcond : d > 0 ∧ (p ^ (m + 1) * q) % d = 0 ∧ (p ^ m * q) % d ≠ 0
        · have hd_dvd : d ∣ p ^ (m + 1) * q := Nat.dvd_of_mod_eq_zero hcond.2.1
          have hpm1_dvd_d : p ^ (m + 1) ∣ d := by
            by_cases hdiv : p ^ (m + 1) ∣ d
            · exact hdiv
            · generalize hg_def : Nat.gcd d (p ^ (m + 1)) = g
              have hg_dvd_pm1 : g ∣ p ^ (m + 1) := by rw [← hg_def]; exact Nat.gcd_dvd_right _ _
              have hg_dvd_d : g ∣ d := by rw [← hg_def]; exact Nat.gcd_dvd_left _ _
              have hpm_dvd_g_not : ¬(p ^ (m + 1) ∣ g) := fun h => hdiv (Nat.dvd_trans h hg_dvd_d)
              have hg_dvd_pm : g ∣ p ^ m := by
                rcases hg_dvd_pm1 with ⟨s, hs⟩
                have hs_ne1 : s ≠ 1 := by
                  intro hs1; rw [hs1, Nat.mul_one] at hs
                  exact hpm_dvd_g_not ⟨1, by rw [Nat.mul_one, hs]⟩
                have hs_pos : 0 < s := by
                  cases s with | zero => rw [Nat.mul_zero] at hs; omega | succ _ => omega
                have ⟨r, hr, hrs⟩ := exists_prime_dvd s (by omega)
                have hr_pm1 : r ∣ p ^ (m + 1) := Nat.dvd_trans hrs ⟨g, by rw [Nat.mul_comm, hs]⟩
                have hr_p : r ∣ p := prime_dvd_of_dvd_pow hr (m + 1) hr_pm1
                have hreq : r = p := prime_eq_of_dvd hr hp hr_p
                rw [hreq] at hrs
                rcases hrs with ⟨u, hu⟩
                rw [hu, Nat.pow_succ, Nat.mul_comm (p ^ m) p, ← Nat.mul_assoc,
                    Nat.mul_comm g p, Nat.mul_assoc] at hs
                exact ⟨u, Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) hs⟩
              rcases hg_dvd_d with ⟨d', hd'⟩
              have hd'_dvd_q : d' ∣ q := by
                rcases hg_dvd_pm1 with ⟨s, hs⟩
                have hg_pos : 0 < g := by rw [← hg_def]; exact Nat.gcd_pos_of_pos_left _ hcond.1
                have hd'_dvd_sq : d' ∣ s * q := by
                  rcases hd_dvd with ⟨u, hu⟩
                  rw [hs, hd', Nat.mul_assoc, Nat.mul_assoc] at hu
                  exact ⟨u, Nat.eq_of_mul_eq_mul_left hg_pos hu⟩
                have hcop_d's : Nat.Coprime d' s := by
                  have hgcd_eq : Nat.gcd (g * d') (g * s) = g * Nat.gcd d' s := Nat.gcd_mul_left g d' s
                  rw [← hd', ← hs, hg_def] at hgcd_eq
                  have hmul1 : g * 1 = g * Nat.gcd d' s := by rw [Nat.mul_one]; exact hgcd_eq
                  exact (Nat.eq_of_mul_eq_mul_left hg_pos hmul1).symm
                exact hcop_d's.dvd_of_dvd_mul_left hd'_dvd_sq
              have hd_dvd_pmq : d ∣ p ^ m * q := by
                rw [hd']; exact Nat.mul_dvd_mul hg_dvd_pm hd'_dvd_q
              exact False.elim (hcond.2.2 (Nat.mod_eq_zero_of_dvd hd_dvd_pmq))
          have hmod_pm1 : d % p ^ (m + 1) = 0 := Nat.mod_eq_zero_of_dvd hpm1_dvd_d
          have hq_div : q % (d / p ^ (m + 1)) = 0 := by
            rcases hpm1_dvd_d with ⟨e, he⟩
            have he_eq : d / p ^ (m + 1) = e := by rw [he, Nat.mul_div_cancel_left e hpow_pos]
            rw [he_eq]
            rcases hd_dvd with ⟨u, hu⟩
            rw [he, Nat.mul_assoc] at hu
            exact Nat.mod_eq_zero_of_dvd ⟨u, Nat.eq_of_mul_eq_mul_left hpow_pos hu⟩
          simp [hcond.1, hcond.2.1, hcond.2.2, hmod_pm1, hq_div]
        · simp only [hcond, ite_false]; split <;> omega
      -- Now evaluate the RHS sum by grouping into multiples of `p^(m+1)` up to `q`
      have hcount_mult : ∀ K : Nat,
          sumL (List.range (p ^ (m + 1) * K + 1)) (fun d =>
            if d > 0 ∧ d % p ^ (m + 1) = 0 ∧ q % (d / p ^ (m + 1)) = 0 then (1 : Int) else 0) =
          sumL (List.range (K + 1)) (fun e =>
            if e > 0 ∧ q % e = 0 then (1 : Int) else 0) := by
        intro K
        induction K with
        | zero =>
          simp [List.range_succ, sumL_cons, sumL_nil]
        | succ r ihr =>
          have hstep_range : p ^ (m + 1) * (r + 1) + 1 = (p ^ (m + 1) * r + 1) + p ^ (m + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          -- Intermediate `d` strictly between `p^(m+1)*r` and `p^(m+1)*(r+1)` have `d % p^(m+1) ≠ 0`!
          have hext_mid :
              sumL (List.range (p ^ (m + 1) * r + 1)) (fun d =>
                if d > 0 ∧ d % p ^ (m + 1) = 0 ∧ q % (d / p ^ (m + 1)) = 0 then (1 : Int) else 0) =
              sumL (List.range (p ^ (m + 1) * (r + 1))) (fun d =>
                if d > 0 ∧ d % p ^ (m + 1) = 0 ∧ q % (d / p ^ (m + 1)) = 0 then (1 : Int) else 0) := by
            apply sumL_range_extend (p ^ (m + 1) * r + 1) (p ^ (m + 1) * (r + 1))
            · rw [Nat.mul_add, Nat.mul_one]; omega
            · intro d hd1 hd2
              by_cases hmod : d % p ^ (m + 1) = 0
              · rcases Nat.dvd_of_mod_eq_zero hmod with ⟨u, hu⟩
                have hu_gt : r < u := by
                  by_cases hle : u ≤ r
                  · have := Nat.mul_le_mul_left (p ^ (m + 1)) hle; omega
                  · omega
                have hu_ge : r + 1 ≤ u := by omega
                have hge := Nat.mul_le_mul_left (p ^ (m + 1)) hu_ge
                omega
              · simp [hmod]
          rw [List.range_succ, sumL_append, sumL_cons, sumL_nil, ← hext_mid, ihr]
          conv => rhs; rw [List.range_succ, sumL_append, sumL_cons, sumL_nil]
          have hdiv_self : (p ^ (m + 1) * (r + 1)) / p ^ (m + 1) = r + 1 :=
            Nat.mul_div_cancel_left (r + 1) hpow_pos
          have hmod_self : (p ^ (m + 1) * (r + 1)) % p ^ (m + 1) = 0 :=
            Nat.mul_mod_right _ _
          have hpos_prod : 0 < p ^ (m + 1) * (r + 1) := Nat.mul_pos hpow_pos (by omega)
          have hr1_pos : 0 < r + 1 := by omega
          by_cases hqdiv : q % (r + 1) = 0 <;> simp [hpos_prod, hmod_self, hdiv_self, hr1_pos, hqdiv]
      have hfinal := hcount_mult q
      unfold divCount
      omega
    have hstep_sum : divCount (p ^ (m + 1) * q) ≤ divCount (p ^ m * q) + divCount q := by omega
    have hdist : (((m + 1 : Nat) : Int) + 1) * divCount q = ((m : Int) + 1) * divCount q + divCount q := by
      simp only [Int.natCast_add, Int.natCast_one]; grind
    omega

/-- Helper: `omegaCount (p^k * q) = omegaCount q + 1` when `p` is prime, `1 ≤ k`, `0 < q`, `¬(p ∣ q)`. -/
private theorem omegaCount_mul_prime_pow {p q k : Nat} (hp : IsPrime p) (hk : 1 ≤ k)
    (hq : 0 < q) (hnd : ¬(p ∣ q)) :
    omegaCount (p ^ k * q) = omegaCount q + 1 := by
  have hpk_pos : 0 < p ^ k := Nat.pow_pos (by have := hp.1; omega)
  have hN_pos : 0 < p ^ k * q := Nat.mul_pos hpk_pos hq
  -- Express `omegaCount` as `sumL` of 0/1 indicators to reuse our clean `sumL` lemmas
  have hlen_eq_sum : ∀ (l : List Nat) (P : Nat → Bool),
      ((l.filter P).length : Int) = sumL l (fun x => if P x then (1 : Int) else 0) := by
    intro l P
    induction l with
    | nil => simp [sumL_nil]
    | cons x xs ih =>
      simp only [List.filter_cons, sumL_cons]
      cases P x <;> simp [ih] <;> omega
  suffices hInt : (omegaCount (p ^ k * q) : Int) = (omegaCount q : Int) + 1 by omega
  unfold omegaCount
  rw [hlen_eq_sum, hlen_eq_sum]
  have hpred_iff : ∀ r,
      (isPrimeB r && (r > 0 && (p ^ k * q) % r == 0)) = true ↔
      (r = p ∨ (isPrimeB r && (r > 0 && q % r == 0)) = true) := by
    intro r
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, isPrimeB_iff]
    constructor
    · rintro ⟨hr, _, hmod⟩
      have hr_dvd : r ∣ p ^ k * q := Nat.dvd_of_mod_eq_zero hmod
      rcases prime_dvd_mul hr hr_dvd with h1 | h2
      · left
        exact prime_eq_of_dvd hr hp (prime_dvd_of_dvd_pow hr k h1)
      · right; exact ⟨hr, by have := hr.1; omega, Nat.mod_eq_zero_of_dvd h2⟩
    · rintro (hrp | ⟨hr, hrpos, hmod⟩)
      · rw [hrp]
        refine ⟨hp, by have := hp.1; omega, Nat.mod_eq_zero_of_dvd ?_⟩
        exact Nat.dvd_trans (by simpa [Nat.pow_one] using pow_dvd_pow_of_le p hk) (Nat.dvd_mul_right _ q)
      · exact ⟨hr, hrpos, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hmod) (Nat.dvd_mul_left q _))⟩
  -- Extend `q + 1` to `p^k * q + 1` on RHS (no divisor of `q` exceeds `q`)
  have hq_le_N : q + 1 ≤ p ^ k * q + 1 := by
    have : 1 ≤ p ^ k := by omega
    have := Nat.mul_le_mul_right q this
    omega
  have hext_q :
      sumL (List.range (q + 1)) (fun r => if (isPrimeB r && (r > 0 && q % r == 0)) then (1 : Int) else 0) =
      sumL (List.range (p ^ k * q + 1)) (fun r => if (isPrimeB r && (r > 0 && q % r == 0)) then (1 : Int) else 0) := by
    apply sumL_range_extend (q + 1) (p ^ k * q + 1) hq_le_N
    intro r hr1 _
    by_cases h : (isPrimeB r && (r > 0 && q % r == 0)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have hle := Nat.le_of_dvd hq (Nat.dvd_of_mod_eq_zero h.2.2)
      omega
    · simp [h]
  rw [hext_q]
  have hp_lt : p < p ^ k * q + 1 := by
    have hp_le_pk : p ≤ p ^ k := by
      have := pow_dvd_pow_of_le p hk
      rw [Nat.pow_one] at this
      exact Nat.le_of_dvd hpk_pos this
    have : p ^ k ≤ p ^ k * q := Nat.le_mul_of_pos_right _ hq
    omega
  have h1_p : sumL (List.range (p ^ k * q + 1)) (fun r => if r = p then (1 : Int) else 0) = 1 := by
    have hite : ∀ (n m : Nat), m < n → sumL (List.range n) (fun r => if r = m then (1 : Int) else 0) = 1 := by
      intro n
      induction n with
      | zero => intro m hm; omega
      | succ s ihs =>
        intro m hm
        rw [List.range_succ, sumL_append, sumL_cons, sumL_nil]
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hlt
        · have h0 : sumL (List.range m) (fun r => if r = m then (1 : Int) else 0) = 0 := by
            rw [sumL_congr (List.range m) _ (fun _ => 0)]
            · exact sumL_zero _
            · intro x hx
              have := List.mem_range.mp hx
              have hne : x ≠ m := by omega
              simp [hne]
          simp [h0]
        · have hne : s ≠ m := by omega
          simp [hne, ihs m hlt]
    exact hite _ p hp_lt
  have hgoal :
      sumL (List.range (p ^ k * q + 1)) (fun r => if (isPrimeB r && (r > 0 && (p ^ k * q) % r == 0)) then (1 : Int) else 0) =
      sumL (List.range (p ^ k * q + 1)) (fun r => if (isPrimeB r && (r > 0 && q % r == 0)) then (1 : Int) else 0) +
      sumL (List.range (p ^ k * q + 1)) (fun r => if r = p then (1 : Int) else 0) := by
    rw [← sumL_add]
    apply sumL_congr; intro r _
    by_cases hrp : r = p
    · subst hrp
      have hL : (isPrimeB r && (r > 0 && (r ^ k * q) % r == 0)) = true := (hpred_iff r).mpr (Or.inl rfl)
      have hR : (isPrimeB r && (r > 0 && q % r == 0)) = false := by
        cases h : (isPrimeB r && (r > 0 && q % r == 0)) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
          exact False.elim (hnd (Nat.dvd_of_mod_eq_zero h.2.2))
      simp [hL, hR]
    · by_cases hR : (isPrimeB r && (r > 0 && q % r == 0)) = true
      · have hL := (hpred_iff r).mpr (Or.inr hR)
        simp [hrp, hL, hR]
      · have hL : ¬((isPrimeB r && (r > 0 && (p ^ k * q) % r == 0)) = true) := by
          intro h
          rcases (hpred_iff r).mp h with rfl | h2
          · exact hrp rfl
          · exact hR h2
        simp [hrp, hL, hR]
  rw [hgoal, h1_p]

/-- Extract maximum prime power `p^k ∣ n` (`1 ≤ k < m`) from an `m`-free `n ≥ 2`. -/
private theorem extract_mFree_prime_pow {m : Nat} (hm : 2 ≤ m) :
    ∀ (n p : Nat), IsMFree m n → IsPrime p → p ∣ n →
      ∃ k q, 1 ≤ k ∧ k < m ∧ n = p ^ k * q ∧ ¬(p ∣ q) ∧ 0 < q ∧ q < n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p hnm hp hpn
    rcases hpn with ⟨r, hr⟩
    have hr_pos : 0 < r := by cases r with | zero => simp at hr; have := hnm.1; omega | succ _ => omega
    have hr_lt : r < n := by have : 2 * r ≤ p * r := Nat.mul_le_mul_right r hp.1; omega
    by_cases hpr : p ∣ r
    · have hr_mf : IsMFree m r := by
        refine ⟨hr_pos, fun s hs hsr => ?_⟩
        exact hnm.2 s hs (Nat.dvd_trans hsr ⟨p, by rw [Nat.mul_comm, hr]⟩)
      have ⟨k, q, hk1, hkm, hrq, hpq, hqpos, hqlt⟩ := ih r hr_lt p hr_mf hp hpr
      have hkm1 : k + 1 < m := by
        by_cases hlt : k + 1 < m
        · exact hlt
        · have heq : k + 1 = m := by omega
          have hpm : p ^ m ∣ n := ⟨q, by rw [hr, hrq, ← Nat.mul_assoc, ← heq, Nat.pow_succ, Nat.mul_comm (p ^ k) p]⟩
          exact False.elim (hnm.2 p hp hpm)
      refine ⟨k + 1, q, by omega, hkm1, ?_, hpq, hqpos, by omega⟩
      rw [hr, hrq, ← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (p ^ k) p]
    · refine ⟨1, r, Nat.le_refl 1, by omega, ?_, hpr, hr_pos, hr_lt⟩
      rw [Nat.pow_one]; exact hr

/-- Exact integer power `m ^ w` over `Int`. -/
def ipow (base : Int) : Nat → Int
  | 0 => 1
  | k + 1 => base * ipow base k

theorem ipow_nonneg {b : Int} (hb : 0 ≤ b) : ∀ k, 0 ≤ ipow b k
  | 0 => by simp [ipow]
  | k + 1 => Int.mul_nonneg hb (ipow_nonneg hb k)

/-- **Universal `m`-Free Divisor-Count Upper Bound**:
    For EVERY `m ≥ 2` and EVERY `m`-free `n` (`IsMFree m n`):
      `divCount n ≤ (m : Int) ^ omegaCount n`. -/
theorem divCount_le_pow_omega {m : Nat} (hm : 2 ≤ m) :
    ∀ n, IsMFree m n → divCount n ≤ ipow (m : Int) (omegaCount n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hnm
    by_cases hn1 : n = 1
    · subst hn1
      have hd1 : divCount 1 = 1 := by decide
      have ho1 : omegaCount 1 = 0 := by decide
      rw [hd1, ho1]; simp [ipow]
    · have ⟨p, hp, hpn⟩ := exists_prime_dvd n (by have := hnm.1; omega)
      have ⟨k, q, hk1, hkm, hneq, hpq, hqpos, hqlt⟩ := extract_mFree_prime_pow hm n p hnm hp hpn
      have hq_mf : IsMFree m q := by
        refine ⟨hqpos, fun s hs hsq => ?_⟩
        exact hnm.2 s hs (Nat.dvd_trans hsq ⟨p ^ k, by rw [Nat.mul_comm, hneq]⟩)
      have ihq : divCount q ≤ ipow (m : Int) (omegaCount q) := ih q hqlt hq_mf
      have hdiv_le : divCount (p ^ k * q) ≤ ((k : Int) + 1) * divCount q :=
        divCount_mul_prime_le hp hpq hqpos k
      have hdivq_nn : 0 ≤ divCount q := by
        unfold divCount; apply sumL_nonneg; intro d _; split <;> omega
      have hk_le_m : (k : Int) + 1 ≤ (m : Int) := by omega
      have hstep1 : ((k : Int) + 1) * divCount q ≤ (m : Int) * divCount q :=
        Int.mul_le_mul_of_nonneg_right hk_le_m hdivq_nn
      have hstep2 : (m : Int) * divCount q ≤ (m : Int) * ipow (m : Int) (omegaCount q) :=
        Int.mul_le_mul_of_nonneg_left ihq (by omega)
      rw [hneq, omegaCount_mul_prime_pow hp hk1 hqpos hpq]
      simp only [ipow]
      omega

/-- **Main Theorem 4 — Unified Cross-Repository Master Inequality**
    (`erdos-364` × `divisor-dynamics` × `parity-tools`):
    For ANY strictly growing divisibility orbit `x₀ ∣ x₁ ∣ ... ∣ x_k` whose endpoint `x_k`
    is `m`-free (`IsMFree m (chain k)`, i.e. multiplicity-capped by `m - 1` at every prime):
      `divCount (chain 0) + k ≤ divCount (chain k) ≤ m ^ omegaCount (chain k)`! -/
theorem mFree_orbit_omega_lower_bound {m : Nat} (hm : 2 ≤ m)
    (chain : Nat → Nat)
    (hpos : ∀ t, 0 < chain t)
    (hdvd : ∀ t, chain t ∣ chain (t + 1))
    (hlt : ∀ t, chain t < chain (t + 1))
    (k : Nat) (hmk : IsMFree m (chain k)) :
    divCount (chain 0) + (k : Int) ≤ divCount (chain k) ∧
    divCount (chain k) ≤ ipow (m : Int) (omegaCount (chain k)) :=
  ⟨strict_div_orbit_tau_growth chain hpos hdvd hlt k, divCount_le_pow_omega hm (chain k) hmk⟩

end GXMath.Unified

#print axioms GXMath.Unified.mFree_orbit_preserves_trunc_equiv
#print axioms GXMath.Unified.powerful_orbit_aliased_but_tau_separated
#print axioms GXMath.Unified.strict_div_orbit_tau_growth
#print axioms GXMath.Unified.divCount_le_pow_omega
#print axioms GXMath.Unified.mFree_orbit_omega_lower_bound
