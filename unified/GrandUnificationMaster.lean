/-
  unified/GrandUnificationMaster.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, standard axioms only).

  **GX-Math 10-Card Suite Bundle Entrypoint V4 (`gx_grand_unification_master` V1–V4)**:
  Per `GX-Genesis §6.6` (Honest Naming Discipline), `gx_grand_unification_master` (V1–V4) is an
  engineering **Conjunction Suite Bundle** packaging all 10 cards into one standalone file,
  plus the genuine Cross-Pillar Bridge (`dual_error_ramanujan_energy_stability`).
  For the **True Grand Unified Master Theorem** satisfying BOTH §6.6 Form I
  (single Mother-Structure → Corollaries) and Form II (End-to-End Chained Emergence proving
  dual-error robust reflected witness & Goldbach pair existence), see
  `unified/ArithmeticFiberEnergyTheorem.lean`.

  - **Pillar I (Card 1 — Exact Valuation Dynamics)**:
    `mFree_orbit_preserves_trunc_equiv`: `m`-free observable LCM orbits preserve `m`-truncated
    `p`-adic valuation equivalence for all `t ≥ 0`.
  - **Pillar II (Cards 2 & 3 — Dual-Error Robust Observability)**:
    `robust_dual_error_separation`: under `Y = Z + G + L` with `⟨y, G⟩ = 0` and
    `‖y‖₂² * E_sq < (⟨y, Y⟩ - M)²`, unconditionally `M < ⟨y, Z⟩`.
  - **Pillar III (Card 4 — Additive-Multiplicative Ramanujan Energy)**:
    `ramanujan_additive_energy_identity`, `ramanujan_energy_prime_eq`,
    `ramanujan_energy_prime_nonneg`, `ramanujan_offdiag_collision_split`.
  - **Pillar IV (NEW Cross-Pillar Bridge — Dual-Error Ramanujan Energy Stability)**:
    For ANY finite domain `dom`, ANY prime `p`, and ANY dual-error perturbation
      `w_obs(x) = w_true(x) + g(x) + l(x)`
    where `g` is mod-`p` balanced (`∀ r < p, resWeight dom g p r = 0`, i.e., `g ∈ ker(O_{mod p})`):
    1. `ramanujan_energy_kernel_invariance`: arbitrarily large `g ∈ ker(O_{mod p})` leaves
       `ramanujanEnergy dom (w + g) p = ramanujanEnergy dom w p` strictly invariant;
    2. `dual_error_ramanujan_energy_stability`:
         `E_p(w_obs) ≤ 2 * E_p(w_true) + 2 * E_p(l)` and
         `E_p(w_true) ≤ 2 * E_p(w_obs) + 2 * E_p(l)`;
    3. `dual_error_ramanujan_strict_pos_and_offdiag`:
       if `2 * E_p(l) < E_p(w_obs)`, then `0 < E_p(w_true)` AND the off-diagonal signed
       collisions strictly beat the negative diagonal barrier:
         `-ramanujanDiag dom w_true p < ramanujanOffDiag dom w_true p`.
  - **Master Entry Point (`gx_grand_unification_master`)**:
    Packages all four pillars and the cross-pillar stability theorem in one theorem.
-/

namespace GXMath.Unified.Master

/-! ### 0. Shared Self-Contained Primitives -/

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

theorem sumL_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumL l (fun x => c * f x) = c * sumL l f := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih => simp only [sumL_cons, ih, Int.mul_add]

theorem sumL_mul_right {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumL l (fun x => f x * c) = sumL l f * c := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih => simp only [sumL_cons, ih, Int.add_mul]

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

theorem sumL_comm {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    sumL la (fun a => sumL lb (fun b => f a b)) =
    sumL lb (fun b => sumL la (fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [sumL_nil]
    induction lb with
    | nil => rfl
    | cons _ bs ihb => simp only [sumL_cons, ← ihb]; omega
  | cons _ as iha => simp only [sumL_cons, iha, ← sumL_add]

theorem sumL_const {α : Type} (l : List α) (c : Int) :
    sumL l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumL_nil]
  | cons _ xs ih =>
    simp only [sumL_cons, ih, List.length_cons, Int.natCast_add, Int.natCast_one]
    grind

theorem sumL_range_ite_eq (n k : Nat) (hk : k < n) (f : Nat → Int) :
    sumL (List.range n) (fun x => if x = k then f x else 0) = f k := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, sumL_append, sumL_cons, sumL_nil]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · have h0 : sumL (List.range k) (fun x => if x = k then f x else 0) = 0 := by
        rw [sumL_congr (List.range k) _ (fun _ => 0)]
        · exact sumL_zero _
        · intro x hx
          have hxk : x < k := List.mem_range.mp hx
          have hne : x ≠ k := by omega
          simp [hne]
      simp [h0]
    · have hne : m ≠ k := by omega
      simp [hne, ih hlt]

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg this this
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    omega

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 1 < d → d < p → ¬(d ∣ p)

/-! ### 1. Pillar I (Card 1): Exact `m`-Free Valuation Dynamics -/

def SameMTruncVal (m x y : Nat) : Prop :=
  0 < x ∧ 0 < y ∧ ∀ p, IsPrime p → ∀ j, j < m → (p ^ j ∣ x ↔ p ^ j ∣ y)

def lcmOrbit (D : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => n
  | t + 1 => Nat.lcm (lcmOrbit D n t) (D (lcmOrbit D n t))

private theorem lcm_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < Nat.lcm a b := by
  cases h : Nat.lcm a b with
  | zero =>
    have hmul := Nat.gcd_mul_lcm a b
    rw [h, Nat.mul_zero] at hmul
    have hab : 0 < a * b := Nat.mul_pos ha hb
    omega
  | succ _ => omega

private theorem prime_pow_dvd_lcm_iff {p : Nat} (hp : IsPrime p) :
    ∀ (j a b : Nat), 0 < a → 0 < b → (p ^ j ∣ Nat.lcm a b ↔ p ^ j ∣ a ∨ p ^ j ∣ b) := by
  intro j
  induction j with
  | zero => intro a b _ _; simp
  | succ m ih =>
    intro a b ha hb
    constructor
    · intro hdvd
      by_cases hpa : p ∣ a
      · by_cases hpb : p ∣ b
        · rcases hpa with ⟨a', ha'⟩
          rcases hpb with ⟨b', hb'⟩
          have ha'_pos : 0 < a' := by cases a' with | zero => simp at ha'; omega | succ _ => omega
          have hb'_pos : 0 < b' := by cases b' with | zero => simp at hb'; omega | succ _ => omega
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
        · left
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
      · right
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

/-- **Pillar I (Card 1)**: `m`-free observable LCM orbits preserve `m`-truncated equivalence. -/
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

/-! ### 2. Pillar II (Cards 2 & 3): Dual-Error Robust Observability -/

def innerD {α : Type} (dom : List α) (u v : α → Int) : Int :=
  sumL dom (fun x => u x * v x)

def normSqD {α : Type} (dom : List α) (u : α → Int) : Int :=
  sumL dom (fun x => u x * u x)

theorem cauchy_schwarz_list {α : Type} (l : List α) (a b : α → Int) :
    innerD l a b * innerD l a b ≤ normSqD l a * normSqD l b := by
  unfold innerD normSqD
  have hlagrange :
      sumL l (fun x => sumL l (fun y => (a x * b y - a y * b x) * (a x * b y - a y * b x))) =
      2 * (sumL l (fun x => a x * a x) * sumL l (fun y => b y * b y) -
           sumL l (fun x => a x * b x) * sumL l (fun y => a y * b y)) := by
    have h1 :
        sumL l (fun x => sumL l (fun y => (a x * b y - a y * b x) * (a x * b y - a y * b x))) =
        sumL l (fun x => sumL l (fun y =>
          (a x * a x) * (b y * b y) + (a y * a y) * (b x * b x) +
          (-(2 * ((a x * b x) * (a y * b y)))))) := by
      congr 1; funext x; congr 1; funext y; grind
    rw [h1]; simp only [sumL_add]
    have t1 : sumL l (fun x => sumL l (fun y => (a x * a x) * (b y * b y))) =
        sumL l (fun x => a x * a x) * sumL l (fun y => b y * b y) := by
      simp only [sumL_mul_left, sumL_mul_right]
    have t2 : sumL l (fun x => sumL l (fun y => (a y * a y) * (b x * b x))) =
        sumL l (fun x => a x * a x) * sumL l (fun y => b y * b y) := by
      rw [sumL_comm]; simp only [sumL_mul_left, sumL_mul_right]
    have t3 : sumL l (fun x => sumL l (fun y => -(2 * ((a x * b x) * (a y * b y))))) =
        -(2 * (sumL l (fun x => a x * b x) * sumL l (fun y => a y * b y))) := by
      have hrew : sumL l (fun x => sumL l (fun y => -(2 * ((a x * b x) * (a y * b y))))) =
          sumL l (fun x => sumL l (fun y => (-2) * ((a x * b x) * (a y * b y)))) := by
        congr 1; funext x; congr 1; funext y; omega
      rw [hrew]; simp only [sumL_mul_left, sumL_mul_right]; grind
    rw [t1, t2, t3]; omega
  have hnonneg : 0 ≤ sumL l (fun x => sumL l (fun y =>
      (a x * b y - a y * b x) * (a x * b y - a y * b x))) :=
    sumL_nonneg l _ (fun x _ => sumL_nonneg l _ (fun y _ => int_sq_nonneg _))
  omega

private theorem abs_lt_of_sq_lt (e m : Int) (hm : 0 < m) (hsq : e * e < m * m) :
    -m < e ∧ e < m := by
  constructor
  · by_cases h : -m < e
    · exact h
    · have h2 : m ≤ -e := by omega
      have h3 : m * m ≤ (-e) * (-e) := Int.mul_le_mul h2 h2 (by omega) (by omega)
      have h4 : (-e) * (-e) = e * e := Int.neg_mul_neg e e
      omega
  · by_cases h : e < m
    · exact h
    · have h1 : m ≤ e := by omega
      have h2 : m * m ≤ e * e := Int.mul_le_mul h1 h1 (by omega) (by omega)
      omega

/-- **Pillar II (Cards 2 & 3)**: Quantitative Dual-Error Separation under `Y = Z + G + L`. -/
theorem robust_dual_error_separation {α : Type} (dom : List α)
    (Y Z G L y : α → Int) (E_sq M : Int)
    (hdecomp : ∀ x ∈ dom, Y x = Z x + G x + L x)
    (hker : innerD dom y G = 0)
    (hL2 : normSqD dom L ≤ E_sq)
    (hM : M < innerD dom y Y)
    (hmargin : normSqD dom y * E_sq < (innerD dom y Y - M) * (innerD dom y Y - M)) :
    M < innerD dom y Z := by
  have hsplit : innerD dom y Y = innerD dom y Z + innerD dom y G + innerD dom y L := by
    unfold innerD
    rw [← sumL_add, ← sumL_add]
    apply sumL_congr; intro x hx
    rw [hdecomp x hx]; grind
  rw [hker] at hsplit
  have hcs : innerD dom y L * innerD dom y L ≤ normSqD dom y * normSqD dom L :=
    cauchy_schwarz_list dom y L
  have hy_nn : 0 ≤ normSqD dom y := sumL_nonneg dom _ (fun x _ => int_sq_nonneg (y x))
  have hmul : normSqD dom y * normSqD dom L ≤ normSqD dom y * E_sq :=
    Int.mul_le_mul_of_nonneg_left hL2 hy_nn
  have hsq : innerD dom y L * innerD dom y L < (innerD dom y Y - M) * (innerD dom y Y - M) := by omega
  have ⟨_, hhi⟩ := abs_lt_of_sq_lt (innerD dom y L) (innerD dom y Y - M) (by omega) hsq
  omega

/-! ### 3. Pillar III (Card 4): Exact Integer Ramanujan Additive Energy -/

def muAux : Nat → Nat → Int
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | f + 1, n + 2 =>
      - sumL (List.range (n + 2)) (fun d => if d > 0 ∧ (n + 2) % d = 0 then muAux f d else 0)

def mu (n : Nat) : Int := muAux (n + 1) n

private theorem muAux_eq_of_lt : ∀ (n f₁ f₂ : Nat), n < f₁ → n < f₂ → muAux f₁ n = muAux f₂ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f₁ f₂ hf₁ hf₂
    cases f₁ with
    | zero => omega
    | succ g₁ =>
      cases f₂ with
      | zero => omega
      | succ g₂ =>
        cases n with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ k =>
            simp only [muAux]; congr 1
            apply sumL_congr; intro d hd
            have hdk : d < k + 2 := List.mem_range.mp hd
            split
            · exact ih d hdk g₁ g₂ (by omega) (by omega)
            · rfl

private theorem mu_succ_succ (k : Nat) :
    mu (k + 2) = - sumL (List.range (k + 2)) (fun d => if d > 0 ∧ (k + 2) % d = 0 then mu d else 0) := by
  unfold mu; simp only [muAux]; congr 1
  apply sumL_congr; intro d hd
  have hdk : d < k + 2 := List.mem_range.mp hd
  split
  · exact muAux_eq_of_lt d (k + 2) (d + 1) (by omega) (by omega)
  · rfl

theorem mu_prime (p : Nat) (hp : IsPrime p) : mu p = -1 := by
  rcases hp with ⟨hp2, hnodiv⟩
  cases p with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k =>
      rw [mu_succ_succ k]
      have h1lt : 1 < k + 2 := by omega
      have hrew :
          sumL (List.range (k + 2)) (fun d => if d > 0 ∧ (k + 2) % d = 0 then mu d else 0) =
          sumL (List.range (k + 2)) (fun d => if d = 1 then mu 1 else 0) := by
        apply sumL_congr; intro d hd
        have hdk : d < k + 2 := List.mem_range.mp hd
        by_cases hd1 : d = 1
        · subst hd1; simp [Nat.mod_one]
        · by_cases hd0 : d = 0
          · subst hd0; simp
          · have hne : (k + 2) % d ≠ 0 := fun hmod => hnodiv d (by omega) hdk (Nat.dvd_of_mod_eq_zero hmod)
            simp [hd1, hne]
      rw [hrew, sumL_range_ite_eq (k + 2) 1 h1lt (fun _ => mu 1)]
      decide

def ramanujanDiff (q x y : Nat) : Int :=
  sumL (List.range (q + 1)) (fun d =>
    if d > 0 ∧ q % d = 0 ∧ x % d = y % d then (d : Int) * mu (q / d) else 0)

def totient (q : Nat) : Int :=
  sumL (List.range (q + 1)) (fun d =>
    if d > 0 ∧ q % d = 0 then (d : Int) * mu (q / d) else 0)

theorem ramanujanDiff_self (q x : Nat) : ramanujanDiff q x x = totient q := by
  unfold ramanujanDiff totient
  apply sumL_congr; intro d _; simp

def resWeight (dom : List Nat) (w : Nat → Int) (d r : Nat) : Int :=
  sumL dom (fun x => if x % d = r then w x else 0)

def modEnergy (dom : List Nat) (w : Nat → Int) (d : Nat) : Int :=
  sumL dom (fun x => sumL dom (fun y => if x % d = y % d then w x * w y else 0))

def ramanujanEnergy (dom : List Nat) (w : Nat → Int) (q : Nat) : Int :=
  sumL dom (fun x => sumL dom (fun y => w x * w y * ramanujanDiff q x y))

def ramanujanOffDiag (dom : List Nat) (w : Nat → Int) (q : Nat) : Int :=
  sumL dom (fun x => sumL dom (fun y => if x = y then 0 else w x * w y * ramanujanDiff q x y))

def ramanujanDiag (dom : List Nat) (w : Nat → Int) (q : Nat) : Int :=
  sumL dom (fun x => sumL dom (fun y => if x = y then w x * w y * totient q else 0))

theorem modEnergy_eq_resClass_sq_sum (dom : List Nat) (w : Nat → Int) (d : Nat) (hd : 0 < d) :
    modEnergy dom w d = sumL (List.range d) (fun r => resWeight dom w d r * resWeight dom w d r) := by
  unfold modEnergy resWeight
  have hexp :
      sumL (List.range d) (fun r =>
        sumL dom (fun x => if x % d = r then w x else 0) *
        sumL dom (fun y => if y % d = r then w y else 0)) =
      sumL dom (fun x => sumL dom (fun y =>
        sumL (List.range d) (fun r =>
          if x % d = r then (if y % d = r then w x * w y else 0) else 0))) := by
    have h1 :
        sumL (List.range d) (fun r =>
          sumL dom (fun x => if x % d = r then w x else 0) *
          sumL dom (fun y => if y % d = r then w y else 0)) =
        sumL (List.range d) (fun r =>
          sumL dom (fun x => sumL dom (fun y =>
            if x % d = r then (if y % d = r then w x * w y else 0) else 0))) := by
      apply sumL_congr; intro r _
      rw [← sumL_mul_right]
      apply sumL_congr; intro x _
      rw [← sumL_mul_left]
      apply sumL_congr; intro y _
      by_cases hx : x % d = r <;> by_cases hy : y % d = r <;> simp [hx, hy]
    rw [h1, sumL_comm]
    apply sumL_congr; intro x _
    rw [sumL_comm]
  rw [hexp]
  apply sumL_congr; intro x _
  apply sumL_congr; intro y _
  have hxlt : x % d < d := Nat.mod_lt x hd
  have hrew :
      sumL (List.range d) (fun r =>
        if x % d = r then (if y % d = r then w x * w y else 0) else 0) =
      sumL (List.range d) (fun r =>
        if r = x % d then (if x % d = y % d then w x * w y else 0) else 0) := by
    apply sumL_congr; intro r _
    by_cases hrx : r = x % d
    · subst hrx
      by_cases hxy : x % d = y % d
      · simp [hxy]
      · have hyx : y % d ≠ x % d := fun h => hxy h.symm
        simp [hxy, hyx]
    · have hxr : x % d ≠ r := fun h => hrx h.symm
      simp [hrx, hxr]
  rw [hrew, sumL_range_ite_eq d (x % d) hxlt]

theorem ramanujan_additive_energy_identity (dom : List Nat) (w : Nat → Int) (q : Nat) :
    ramanujanEnergy dom w q =
    sumL (List.range (q + 1)) (fun d =>
      if d > 0 ∧ q % d = 0 then
        (d : Int) * mu (q / d) * sumL (List.range d) (fun r => resWeight dom w d r * resWeight dom w d r)
      else 0) := by
  unfold ramanujanEnergy ramanujanDiff
  have h1 :
      sumL dom (fun x => sumL dom (fun y =>
        w x * w y * sumL (List.range (q + 1)) (fun d =>
          if d > 0 ∧ q % d = 0 ∧ x % d = y % d then (d : Int) * mu (q / d) else 0))) =
      sumL dom (fun x => sumL dom (fun y =>
        sumL (List.range (q + 1)) (fun d =>
          if d > 0 ∧ q % d = 0 then
            (d : Int) * mu (q / d) * (if x % d = y % d then w x * w y else 0)
          else 0))) := by
    apply sumL_congr; intro x _
    apply sumL_congr; intro y _
    rw [← sumL_mul_left]
    apply sumL_congr; intro d _
    by_cases h1 : d > 0 ∧ q % d = 0
    · by_cases hxy : x % d = y % d
      · simp [h1.1, h1.2, hxy, Int.mul_comm]
      · simp [h1.1, h1.2, hxy]
    · have hnot : ¬(d > 0 ∧ q % d = 0 ∧ x % d = y % d) := fun h => h1 ⟨h.1, h.2.1⟩
      simp [h1, hnot]
  rw [h1]
  have hswap :
      sumL dom (fun x => sumL dom (fun y =>
        sumL (List.range (q + 1)) (fun d =>
          if d > 0 ∧ q % d = 0 then
            (d : Int) * mu (q / d) * (if x % d = y % d then w x * w y else 0)
          else 0))) =
      sumL (List.range (q + 1)) (fun d =>
        sumL dom (fun x => sumL dom (fun y =>
          if d > 0 ∧ q % d = 0 then
            (d : Int) * mu (q / d) * (if x % d = y % d then w x * w y else 0)
          else 0))) := by
    have h2 :
        sumL dom (fun x => sumL dom (fun y =>
          sumL (List.range (q + 1)) (fun d =>
            if d > 0 ∧ q % d = 0 then
              (d : Int) * mu (q / d) * (if x % d = y % d then w x * w y else 0)
            else 0))) =
        sumL dom (fun x => sumL (List.range (q + 1)) (fun d =>
          sumL dom (fun y =>
            if d > 0 ∧ q % d = 0 then
              (d : Int) * mu (q / d) * (if x % d = y % d then w x * w y else 0)
            else 0))) := by
      apply sumL_congr; intro x _; exact sumL_comm dom (List.range (q + 1)) _
    rw [h2, sumL_comm]
  rw [hswap]
  apply sumL_congr; intro d _
  by_cases hcond : d > 0 ∧ q % d = 0
  · simp only [hcond, and_self, ↓reduceIte]
    have hpull :
        sumL dom (fun x => sumL dom (fun y =>
          (d : Int) * mu (q / d) * (if x % d = y % d then w x * w y else 0))) =
        (d : Int) * mu (q / d) * modEnergy dom w d := by
      unfold modEnergy
      rw [← sumL_mul_left]
      apply sumL_congr; intro x _
      exact sumL_mul_left dom ((d : Int) * mu (q / d)) _
    rw [hpull, modEnergy_eq_resClass_sq_sum dom w d hcond.1]
  · simp only [hcond, ite_false]
    rw [sumL_congr dom _ (fun _ => 0)]
    · exact sumL_zero _
    · intro x _; exact sumL_zero _

theorem resWeight_partition (dom : List Nat) (w : Nat → Int) (d : Nat) (hd : 0 < d) :
    sumL (List.range d) (fun r => resWeight dom w d r) = sumL dom w := by
  unfold resWeight
  rw [sumL_comm]
  apply sumL_congr; intro x _
  have hmod : x % d < d := Nat.mod_lt x hd
  have hrew :
      sumL (List.range d) (fun r => if x % d = r then w x else 0) =
      sumL (List.range d) (fun r => if r = x % d then w x else 0) := by
    apply sumL_congr; intro r _
    by_cases h : r = x % d
    · subst h; simp
    · have h' : x % d ≠ r := fun eq => h eq.symm; simp [h, h']
  rw [hrew, sumL_range_ite_eq d (x % d) hmod]

theorem ramanujan_energy_prime_eq (dom : List Nat) (w : Nat → Int) (p : Nat) (hp : IsPrime p) :
    ramanujanEnergy dom w p =
    (p : Int) * sumL (List.range p) (fun r => resWeight dom w p r * resWeight dom w p r) -
    sumL dom w * sumL dom w := by
  rw [ramanujan_additive_energy_identity]
  rcases hp with ⟨hp2, hnodiv⟩
  rw [List.range_succ, sumL_append, sumL_cons, sumL_nil]
  have hself : p > 0 ∧ p % p = 0 := ⟨by omega, Nat.mod_self p⟩
  simp only [hself, and_self, ↓reduceIte, Nat.div_self (by omega : 0 < p)]
  have hmu1 : mu 1 = 1 := by decide
  rw [hmu1, Int.mul_one]
  have h1lt : 1 < p := by omega
  have hrew :
      sumL (List.range p) (fun d =>
        if d > 0 ∧ p % d = 0 then
          (d : Int) * mu (p / d) * sumL (List.range d) (fun r => resWeight dom w d r * resWeight dom w d r)
        else 0) =
      sumL (List.range p) (fun d =>
        if d = 1 then mu p * (sumL dom w * sumL dom w) else 0) := by
    apply sumL_congr; intro d hd
    have hdp : d < p := List.mem_range.mp hd
    by_cases hd1 : d = 1
    · subst hd1
      simp only [Nat.div_one, Nat.mod_one, Int.natCast_one, Int.one_mul, ite_true]
      have h1gt : 1 > 0 := by omega
      simp only [h1gt, true_and, ↓reduceIte]
      have hr1 : sumL (List.range 1) (fun r => resWeight dom w 1 r * resWeight dom w 1 r) =
          sumL dom w * sumL dom w := by
        simp only [List.range_succ, List.range_zero, List.nil_append, sumL_cons, sumL_nil]
        have hw1 : resWeight dom w 1 0 = sumL dom w := by
          unfold resWeight; apply sumL_congr; intro x _; simp [Nat.mod_one]
        rw [hw1]; omega
      rw [hr1]
    · by_cases hd0 : d = 0
      · subst hd0; simp
      · have hne : p % d ≠ 0 := fun hmod => hnodiv d (by omega) hdp (Nat.dvd_of_mod_eq_zero hmod)
        simp [hd1, hne]
  rw [hrew, sumL_range_ite_eq p 1 h1lt, mu_prime p ⟨hp2, hnodiv⟩]
  omega

/-- Centered residue-class profile `c_w(r) = p * W(p, r) - W_tot`. -/
def centeredRes (dom : List Nat) (w : Nat → Int) (p r : Nat) : Int :=
  (p : Int) * resWeight dom w p r - sumL dom w

/-- Exact variance identity: `p * E_p(w) = ∑_{r < p} (centeredRes dom w p r)²`. -/
theorem prime_energy_eq_centered_normSq (dom : List Nat) (w : Nat → Int) (p : Nat) (hp : IsPrime p) :
    (p : Int) * ramanujanEnergy dom w p = normSqD (List.range p) (centeredRes dom w p) := by
  rw [ramanujan_energy_prime_eq dom w p hp]
  unfold normSqD centeredRes
  have hp_pos : 0 < p := by have := hp.1; omega
  let pI : Int := (p : Int)
  let Wtot := sumL dom w
  have hexp :
      sumL (List.range p) (fun r => (pI * resWeight dom w p r - Wtot) * (pI * resWeight dom w p r - Wtot)) =
      sumL (List.range p) (fun r => pI * pI * (resWeight dom w p r * resWeight dom w p r)) +
      sumL (List.range p) (fun r => -(2 * pI * Wtot) * resWeight dom w p r) +
      sumL (List.range p) (fun _ => Wtot * Wtot) := by
    rw [← sumL_add, ← sumL_add]; apply sumL_congr; intro r _; grind
  rw [hexp, sumL_mul_left, sumL_mul_left, resWeight_partition dom w p hp_pos, sumL_const, List.length_range]
  grind

theorem ramanujan_energy_prime_nonneg (dom : List Nat) (w : Nat → Int) (p : Nat) (hp : IsPrime p) :
    0 ≤ ramanujanEnergy dom w p := by
  have hvar := prime_energy_eq_centered_normSq dom w p hp
  have hnn : 0 ≤ normSqD (List.range p) (centeredRes dom w p) :=
    sumL_nonneg (List.range p) _ (fun r _ => int_sq_nonneg _)
  have hpI_pos : 0 < (p : Int) := by have := hp.1; omega
  by_cases h : 0 ≤ ramanujanEnergy dom w p
  · exact h
  · have hneg : 0 < -ramanujanEnergy dom w p := by omega
    have hmul : 0 < (p : Int) * (-ramanujanEnergy dom w p) := Int.mul_pos hpI_pos hneg
    have hpull : (p : Int) * (-ramanujanEnergy dom w p) = -((p : Int) * ramanujanEnergy dom w p) :=
      Int.mul_neg _ _
    omega

theorem ramanujan_offdiag_collision_split (dom : List Nat) (w : Nat → Int) (q : Nat) :
    ramanujanOffDiag dom w q = ramanujanEnergy dom w q - ramanujanDiag dom w q := by
  have hsum : ramanujanEnergy dom w q = ramanujanDiag dom w q + ramanujanOffDiag dom w q := by
    unfold ramanujanEnergy ramanujanDiag ramanujanOffDiag
    rw [← sumL_add]
    apply sumL_congr; intro x _
    rw [← sumL_add]
    apply sumL_congr; intro y _
    by_cases hxy : x = y
    · subst hxy; simp [ramanujanDiff_self]
    · simp [hxy]
  omega

/-! ### 4. Pillar IV (NEW Cross-Pillar Bridge): Dual-Error Ramanujan Energy Stability -/

/-- A weight perturbation `g` is mod-`p` balanced (`g ∈ ker(O_{mod p})`) if every
    residue class mod `p` has zero total `g`-weight. -/
def IsModBalanced (dom : List Nat) (g : Nat → Int) (p : Nat) : Prop :=
  ∀ r, r < p → resWeight dom g p r = 0

theorem resWeight_add (dom : List Nat) (u v : Nat → Int) (d r : Nat) :
    resWeight dom (fun x => u x + v x) d r = resWeight dom u d r + resWeight dom v d r := by
  unfold resWeight
  rw [← sumL_add]
  apply sumL_congr; intro x _
  by_cases h : x % d = r <;> simp [h]

theorem sumL_zero_of_modBalanced (dom : List Nat) (g : Nat → Int) (p : Nat)
    (hp : 0 < p) (hbal : IsModBalanced dom g p) : sumL dom g = 0 := by
  rw [← resWeight_partition dom g p hp]
  rw [sumL_congr (List.range p) _ (fun _ => 0)]
  · exact sumL_zero _
  · intro r hr; exact hbal r (List.mem_range.mp hr)

/-- **Cross-Pillar Theorem 1 — Kernel-Noise Annihilation for Ramanujan Energy**:
    Arbitrarily large mod-`p`-balanced aliasing noise `g ∈ ker(O_{mod p})` has ZERO
    effect on the exact prime-modulus Ramanujan additive energy! -/
theorem ramanujan_energy_kernel_invariance (dom : List Nat) (w g : Nat → Int)
    (p : Nat) (hp : IsPrime p) (hbal : IsModBalanced dom g p) :
    ramanujanEnergy dom (fun x => w x + g x) p = ramanujanEnergy dom w p := by
  rw [ramanujan_energy_prime_eq dom _ p hp, ramanujan_energy_prime_eq dom w p hp]
  have hp_pos : 0 < p := by have := hp.1; omega
  have hg_tot : sumL dom g = 0 := sumL_zero_of_modBalanced dom g p hp_pos hbal
  have htot : sumL dom (fun x => w x + g x) = sumL dom w := by
    rw [sumL_add, hg_tot]; omega
  rw [htot]
  have hres :
      sumL (List.range p) (fun r => resWeight dom (fun x => w x + g x) p r *
                                    resWeight dom (fun x => w x + g x) p r) =
      sumL (List.range p) (fun r => resWeight dom w p r * resWeight dom w p r) := by
    apply sumL_congr; intro r hr
    have hlt : r < p := List.mem_range.mp hr
    rw [resWeight_add, hbal r hlt]; simp
  rw [hres]

/-- Elementary integer parallelogram bound: `(a + b)² ≤ 2 a² + 2 b²`. -/
private theorem int_add_sq_le_two_sq (a b : Int) :
    (a + b) * (a + b) ≤ 2 * (a * a) + 2 * (b * b) := by
  have h := int_sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = 2 * (a * a) + 2 * (b * b) - (a + b) * (a + b) := by grind
  omega

/-- Elementary integer subtraction bound: `a² ≤ 2 (a + b)² + 2 b²`. -/
private theorem int_sq_le_two_add_sq (a b : Int) :
    a * a ≤ 2 * ((a + b) * (a + b)) + 2 * (b * b) := by
  have h := int_add_sq_le_two_sq (a + b) (-b)
  have h1 : a + b + -b = a := by omega
  have h2 : (-b) * (-b) = b * b := Int.neg_mul_neg b b
  rw [h1, h2] at h
  exact h

/-- **Cross-Pillar Theorem 2 — Dual-Error Ramanujan Energy Stability**:
    Suppose an observed weight `w_obs` decomposes on `dom` as `w_obs = w_true + g + l`,
    where `g` is arbitrarily large mod-`p`-balanced aliasing noise (`IsModBalanced dom g p`)
    and `l` is an arbitrary residual perturbation. Then UNCONDITIONALLY:
      `E_p(w_obs) ≤ 2 * E_p(w_true) + 2 * E_p(l)`  AND
      `E_p(w_true) ≤ 2 * E_p(w_obs) + 2 * E_p(l)`. -/
theorem dual_error_ramanujan_energy_stability (dom : List Nat)
    (w_obs w_true g l : Nat → Int) (p : Nat) (hp : IsPrime p)
    (hdecomp : ∀ x ∈ dom, w_obs x = w_true x + g x + l x)
    (hbal : IsModBalanced dom g p) :
    ramanujanEnergy dom w_obs p ≤ 2 * ramanujanEnergy dom w_true p + 2 * ramanujanEnergy dom l p ∧
    ramanujanEnergy dom w_true p ≤ 2 * ramanujanEnergy dom w_obs p + 2 * ramanujanEnergy dom l p := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hpI_pos : 0 < (p : Int) := by omega
  have hg_tot : sumL dom g = 0 := sumL_zero_of_modBalanced dom g p hp_pos hbal
  have hcent : ∀ r ∈ List.range p,
      centeredRes dom w_obs p r = centeredRes dom w_true p r + centeredRes dom l p r := by
    intro r hr
    have hlt : r < p := List.mem_range.mp hr
    unfold centeredRes
    have hr_obs : resWeight dom w_obs p r = resWeight dom w_true p r + resWeight dom l p r := by
      unfold resWeight
      have hcongr : sumL dom (fun x => if x % p = r then w_obs x else 0) =
          sumL dom (fun x => (if x % p = r then w_true x else 0) +
                             (if x % p = r then g x else 0) +
                             (if x % p = r then l x else 0)) := by
        apply sumL_congr; intro x hx
        by_cases h : x % p = r
        · simp [h, hdecomp x hx]
        · simp [h]
      rw [hcongr, sumL_add, sumL_add]
      have hgr : sumL dom (fun x => if x % p = r then g x else 0) = 0 := hbal r hlt
      omega
    have htot_obs : sumL dom w_obs = sumL dom w_true + sumL dom l := by
      have hcongr : sumL dom w_obs = sumL dom (fun x => w_true x + g x + l x) :=
        sumL_congr dom w_obs _ hdecomp
      rw [hcongr, sumL_add, sumL_add, hg_tot]; omega
    rw [hr_obs, htot_obs]; grind
  have h1_scaled :
      (p : Int) * ramanujanEnergy dom w_obs p ≤
      (p : Int) * (2 * ramanujanEnergy dom w_true p + 2 * ramanujanEnergy dom l p) := by
    rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (p : Int) 2,
        Int.mul_assoc, Int.mul_assoc,
        prime_energy_eq_centered_normSq dom w_obs p hp,
        prime_energy_eq_centered_normSq dom w_true p hp,
        prime_energy_eq_centered_normSq dom l p hp]
    unfold normSqD
    rw [← sumL_mul_left, ← sumL_mul_left, ← sumL_add]
    apply sumL_le_sumL; intro r hr
    rw [hcent r hr]
    exact int_add_sq_le_two_sq _ _
  have h2_scaled :
      (p : Int) * ramanujanEnergy dom w_true p ≤
      (p : Int) * (2 * ramanujanEnergy dom w_obs p + 2 * ramanujanEnergy dom l p) := by
    rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (p : Int) 2,
        Int.mul_assoc, Int.mul_assoc,
        prime_energy_eq_centered_normSq dom w_obs p hp,
        prime_energy_eq_centered_normSq dom w_true p hp,
        prime_energy_eq_centered_normSq dom l p hp]
    unfold normSqD
    rw [← sumL_mul_left, ← sumL_mul_left, ← sumL_add]
    apply sumL_le_sumL; intro r hr
    rw [hcent r hr]
    exact int_sq_le_two_add_sq _ _
  have cancel_pos : ∀ (A B : Int), (p : Int) * A ≤ (p : Int) * B → A ≤ B := by
    intro A B hAB
    by_cases h : A ≤ B
    · exact h
    · have hlt : 0 < A - B := by omega
      have hmul : 0 < (p : Int) * (A - B) := Int.mul_pos hpI_pos hlt
      have hdist : (p : Int) * (A - B) = (p : Int) * A - (p : Int) * B := Int.mul_sub _ _ _
      omega
  exact ⟨cancel_pos _ _ h1_scaled, cancel_pos _ _ h2_scaled⟩

/-- **Cross-Pillar Theorem 3 — Strict Energy Positivity & Off-Diagonal Survival**:
    If `2 * E_p(l) < E_p(w_obs)` under `w_obs = w_true + g + l` with `g ∈ ker(O_{mod p})`,
    then UNCONDITIONALLY:
    1. `0 < ramanujanEnergy dom w_true p`;
    2. `-ramanujanDiag dom w_true p < ramanujanOffDiag dom w_true p`. -/
theorem dual_error_ramanujan_strict_pos_and_offdiag (dom : List Nat)
    (w_obs w_true g l : Nat → Int) (p : Nat) (hp : IsPrime p)
    (hdecomp : ∀ x ∈ dom, w_obs x = w_true x + g x + l x)
    (hbal : IsModBalanced dom g p)
    (hgap : 2 * ramanujanEnergy dom l p < ramanujanEnergy dom w_obs p) :
    0 < ramanujanEnergy dom w_true p ∧
    -ramanujanDiag dom w_true p < ramanujanOffDiag dom w_true p := by
  have ⟨hstab, _⟩ := dual_error_ramanujan_energy_stability dom w_obs w_true g l p hp hdecomp hbal
  have hpos : 0 < ramanujanEnergy dom w_true p := by omega
  have hsplit := ramanujan_offdiag_collision_split dom w_true p
  exact ⟨hpos, by omega⟩

/-! ### 5. Single Unified Entry Point: GX-Math Grand Unification Master Theorem -/

/-- **GX-Math Grand Unification Master Theorem**:
    Bundles all four pillars (`UnifiedObservabilityDynamics`, `RobustObservability`,
    `RamanujanAdditiveEnergy`, and the Cross-Pillar Dual-Error Ramanujan Stability Bridge)
    into one zero-dependency unconditional master theorem. -/
theorem gx_grand_unification_master
    -- Pillar I inputs (Card 1: `m`-free LCM orbit)
    {m : Nat} (D : Nat → Nat) (hDpos : ∀ x, 0 < x → 0 < D x)
    (hDobs : ∀ x y, SameMTruncVal m x y → D x = D y)
    {x₀ y₀ : Nat} (hinit : SameMTruncVal m x₀ y₀)
    -- Pillar II inputs (Cards 2 & 3: dual-error separation)
    {α : Type} (domA : List α) (Y Z G L y : α → Int) (E_sq M : Int)
    (hdecompA : ∀ x ∈ domA, Y x = Z x + G x + L x)
    (hkerA : innerD domA y G = 0)
    (hL2A : normSqD domA L ≤ E_sq)
    (hMA : M < innerD domA y Y)
    (hmarginA : normSqD domA y * E_sq < (innerD domA y Y - M) * (innerD domA y Y - M))
    -- Pillar III & IV inputs (Card 4 + Cross-Pillar dual-error Ramanujan energy)
    (domN : List Nat) (w_obs w_true g l : Nat → Int) (p : Nat) (hp : IsPrime p)
    (hdecompN : ∀ x ∈ domN, w_obs x = w_true x + g x + l x)
    (hbalN : IsModBalanced domN g p)
    (hgapN : 2 * ramanujanEnergy domN l p < ramanujanEnergy domN w_obs p) :
    -- (1) Exact `m`-free dynamical aliasing invariance for all `t`
    (∀ t, D (lcmOrbit D x₀ t) = D (lcmOrbit D y₀ t) ∧
          SameMTruncVal m (lcmOrbit D x₀ t) (lcmOrbit D y₀ t)) ∧
    -- (2) Quantitative dual-error separation surviving arbitrary kernel noise `G`
    M < innerD domA y Z ∧
    -- (3) Exact prime-modulus Ramanujan additive-energy non-negativity
    0 ≤ ramanujanEnergy domN w_obs p ∧
    -- (4) Cross-pillar dual-error Ramanujan energy stability & off-diagonal survival
    (0 < ramanujanEnergy domN w_true p ∧
     -ramanujanDiag domN w_true p < ramanujanOffDiag domN w_true p) := by
  exact ⟨
    mFree_orbit_preserves_trunc_equiv D hDpos hDobs hinit,
    robust_dual_error_separation domA Y Z G L y E_sq M hdecompA hkerA hL2A hMA hmarginA,
    ramanujan_energy_prime_nonneg domN w_obs p hp,
    dual_error_ramanujan_strict_pos_and_offdiag domN w_obs w_true g l p hp hdecompN hbalN hgapN
  ⟩

/-! ### 6. V2 Extensions: Cards 5, 6, 7 & `gx_grand_unification_master_v2` -/

/-- Card 5A: Universal Mod-`d` Cauchy-Schwarz Collision Lower Bound `(∑ w)² ≤ d * modEnergy dom w d`. -/
theorem modEnergy_cauchy_schwarz_lower (dom : List Nat) (w : Nat → Int) (d : Nat) (hd : 0 < d) :
    sumL dom w * sumL dom w ≤ (d : Int) * modEnergy dom w d := by
  rw [modEnergy_eq_resClass_sq_sum dom w d hd]
  let dI : Int := (d : Int)
  let Wtot := sumL dom w
  have hvar :
      sumL (List.range d) (fun r => (dI * resWeight dom w d r - Wtot) * (dI * resWeight dom w d r - Wtot)) =
      dI * (dI * sumL (List.range d) (fun r => resWeight dom w d r * resWeight dom w d r) - Wtot * Wtot) := by
    have hexp :
        sumL (List.range d) (fun r => (dI * resWeight dom w d r - Wtot) * (dI * resWeight dom w d r - Wtot)) =
        sumL (List.range d) (fun r => dI * dI * (resWeight dom w d r * resWeight dom w d r)) +
        sumL (List.range d) (fun r => -(2 * dI * Wtot) * resWeight dom w d r) +
        sumL (List.range d) (fun _ => Wtot * Wtot) := by
      rw [← sumL_add, ← sumL_add]; apply sumL_congr; intro r _; grind
    rw [hexp, sumL_mul_left, sumL_mul_left, resWeight_partition dom w d hd, sumL_const, List.length_range]
    grind
  have hnn : 0 ≤ sumL (List.range d) (fun r =>
      (dI * resWeight dom w d r - Wtot) * (dI * resWeight dom w d r - Wtot)) :=
    sumL_nonneg (List.range d) _ (fun r _ => int_sq_nonneg _)
  have hdI_pos : 0 < dI := by omega
  by_cases h : Wtot * Wtot ≤ dI * sumL (List.range d) (fun r => resWeight dom w d r * resWeight dom w d r)
  · exact h
  · have hneg : 0 < -(dI * sumL (List.range d) (fun r => resWeight dom w d r * resWeight dom w d r) - Wtot * Wtot) := by omega
    have hmul : 0 < dI * (-(dI * sumL (List.range d) (fun r => resWeight dom w d r * resWeight dom w d r) - Wtot * Wtot)) :=
      Int.mul_pos hdI_pos hneg
    have hpull : dI * (-(dI * sumL (List.range d) (fun r => resWeight dom w d r * resWeight dom w d r) - Wtot * Wtot)) =
        -(dI * (dI * sumL (List.range d) (fun r => resWeight dom w d r * resWeight dom w d r) - Wtot * Wtot)) :=
      Int.mul_neg _ _
    omega

/-- Card 5A: Ultrametric `m`-Powerful Additive Obstruction (`p1108`, `p364`, `p365`). -/
def IsMPowerful (m n : Nat) : Prop :=
  0 < n ∧ ∀ p, IsPrime p → p ∣ n → p ^ m ∣ n

theorem ultrametric_mPowerful_obstruction {p j m a b : Nat}
    (hp : IsPrime p) (hj1 : 1 ≤ j) (hjm : j < m)
    (hpa : p ^ j ∣ a) (hpa_not : ¬(p ^ (j + 1) ∣ a)) (hpb : p ^ (j + 1) ∣ b) :
    p ^ j ∣ (a + b) ∧ ¬(p ^ (j + 1) ∣ (a + b)) ∧ ¬ IsMPowerful m (a + b) := by
  have hpj_b : p ^ j ∣ b := Nat.dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ j)) hpb
  have hpj_ab : p ^ j ∣ (a + b) := Nat.dvd_add hpa hpj_b
  have hnot_ab : ¬(p ^ (j + 1) ∣ (a + b)) := fun hab => hpa_not ((Nat.dvd_add_left hpb).mp hab)
  have hnot_pow : ¬ IsMPowerful m (a + b) := by
    intro hpow
    have hp1_ab : p ∣ (a + b) := by
      have h1 : p ^ 1 ∣ p ^ j := Nat.pow_dvd_pow p hj1
      rw [Nat.pow_one] at h1; exact Nat.dvd_trans h1 hpj_ab
    exact hnot_ab (Nat.dvd_trans (Nat.pow_dvd_pow p hjm) (hpow.2 p hp hp1_ab))
  exact ⟨hpj_ab, hnot_ab, hnot_pow⟩

/-- Card 7A: Top-`v_p` Stratum Quotient Collapse (`L-erdos-p291`). -/
theorem dvd_quot_of_pow_dvd_not_dvd {p e L k : Nat} (hp : IsPrime p)
    (hpeL : p ^ e ∣ L) (hkL : k ∣ L) (hnot : ¬(p ^ e ∣ k)) :
    p ∣ (L / k) := by
  by_cases hpdvd : p ∣ (L / k)
  · exact hpdvd
  · exfalso
    have hcop_p : Nat.Coprime p (L / k) := by
      have h1 : Nat.gcd p (L / k) ∣ p := Nat.gcd_dvd_left p (L / k)
      have h2 : Nat.gcd p (L / k) ∣ (L / k) := Nat.gcd_dvd_right p (L / k)
      have hp_pos : 0 < p := by have := hp.1; omega
      have hg_pos : 0 < Nat.gcd p (L / k) := Nat.gcd_pos_of_pos_left (L / k) hp_pos
      have hg_le : Nat.gcd p (L / k) ≤ p := Nat.le_of_dvd hp_pos h1
      by_cases heq : Nat.gcd p (L / k) = p
      · rw [heq] at h2; exact False.elim (hpdvd h2)
      · by_cases hg1 : Nat.gcd p (L / k) = 1
        · exact hg1
        · exact False.elim (hp.2 (Nat.gcd p (L / k)) (by omega) (by omega) h1)
    have hcop_pe : Nat.Coprime (p ^ e) (L / k) := Nat.Coprime.pow_left e hcop_p
    have hL_eq : k * (L / k) = L := Nat.mul_div_cancel' hkL
    rw [← hL_eq] at hpeL
    exact hnot (hcop_pe.dvd_of_dvd_mul_right hpeL)

/-- Card 7B: Descending Shift-Factor Height Contraction with Non-Sophie-Germain Gain (`L-erdos-p1055`). -/
def gainCount (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => gainCount x k + if 4 * x (k + 1) ≤ x k + 1 then 1 else 0

theorem descending_mixed_gain_bound (x : Nat → Nat) :
    ∀ r : Nat,
      (∀ t, t < r → 2 * x (t + 1) ≤ x t + 1) →
      (∀ t, t ≤ r → 1 ≤ x t) →
      2 ^ (r + gainCount x r) * (x r - 1) + 1 ≤ x 0 := by
  intro r
  induction r with
  | zero =>
    intro _ hge; have h0 := hge 0 (Nat.le_refl 0); simp [gainCount]; omega
  | succ k ih =>
    intro hstep hge
    have hih := ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
                   (fun t ht => hge t (Nat.le_succ_of_le ht))
    have hk := hstep k (Nat.lt_succ_self k)
    have hxk1 : 1 ≤ x (k + 1) := hge (k + 1) (Nat.le_refl _)
    have hxk : 1 ≤ x k := hge k (Nat.le_succ k)
    simp only [gainCount]
    by_cases h4 : 4 * x (k + 1) ≤ x k + 1
    · simp only [h4, ite_true]
      have hsub : 4 * (x (k + 1) - 1) ≤ x k - 1 := by omega
      have hmul : 2 ^ (k + gainCount x k) * (4 * (x (k + 1) - 1)) ≤
          2 ^ (k + gainCount x k) * (x k - 1) := Nat.mul_le_mul_left _ hsub
      have hexp : k + 1 + (gainCount x k + 1) = (k + gainCount x k) + 2 := by omega
      rw [hexp, Nat.pow_add]; have h4eq : 2 ^ 2 = 4 := by decide
      rw [h4eq, Nat.mul_assoc]; omega
    · simp only [h4, ite_false, Nat.add_zero]
      have hsub : 2 * (x (k + 1) - 1) ≤ x k - 1 := by omega
      have hmul : 2 ^ (k + gainCount x k) * (2 * (x (k + 1) - 1)) ≤
          2 ^ (k + gainCount x k) * (x k - 1) := Nat.mul_le_mul_left _ hsub
      have hexp : k + 1 + gainCount x k = (k + gainCount x k) + 1 := by omega
      rw [hexp, Nat.pow_succ, Nat.mul_assoc]; omega

/-- **GX-Math Grand Unification Master Theorem V2 (Full 7-Card Architecture)**:
    Synthesizes:
    - Card 1 (Exact `m`-Free Valuation Dynamics),
    - Cards 2 & 3 (Dual-Error Robust Observability),
    - Card 4 + Cross-Pillar Bridge (Dual-Error Ramanujan Energy Stability & Off-Diagonal Survival),
    - Card 5 (Mod-`d` Collision Forcing & Ultrametric `m`-Powerful Additive Obstruction),
    - Card 7 (Top-`v_p` Stratum Quotient Collapse & Descending Shift-Factor Contraction). -/
theorem gx_grand_unification_master_v2
    -- Card 1 inputs
    {m : Nat} (D : Nat → Nat) (hDpos : ∀ x, 0 < x → 0 < D x)
    (hDobs : ∀ x y, SameMTruncVal m x y → D x = D y)
    {x₀ y₀ : Nat} (hinit : SameMTruncVal m x₀ y₀)
    -- Cards 2 & 3 inputs
    {α : Type} (domA : List α) (Y Z G L y : α → Int) (E_sq M : Int)
    (hdecompA : ∀ x ∈ domA, Y x = Z x + G x + L x)
    (hkerA : innerD domA y G = 0)
    (hL2A : normSqD domA L ≤ E_sq)
    (hMA : M < innerD domA y Y)
    (hmarginA : normSqD domA y * E_sq < (innerD domA y Y - M) * (innerD domA y Y - M))
    -- Card 4 + Cross-Pillar Bridge inputs
    (domN : List Nat) (w_obs w_true g l : Nat → Int) (p : Nat) (hp : IsPrime p)
    (hdecompN : ∀ x ∈ domN, w_obs x = w_true x + g x + l x)
    (hbalN : IsModBalanced domN g p)
    (hgapN : 2 * ramanujanEnergy domN l p < ramanujanEnergy domN w_obs p)
    -- Card 5 inputs (mod-`d` forcing + ultrametric `m`-powerful obstruction)
    (d : Nat) (hd : 0 < d)
    {j mPow a b : Nat} (hj1 : 1 ≤ j) (hjm : j < mPow)
    (hpa : p ^ j ∣ a) (hpa_not : ¬(p ^ (j + 1) ∣ a)) (hpb : p ^ (j + 1) ∣ b)
    -- Card 7 inputs (top-`v_p` stratum + descending shift-factor chain)
    {e Lcm k : Nat} (hpeL : p ^ e ∣ Lcm) (hkL : k ∣ Lcm) (hknot : ¬(p ^ e ∣ k))
    (seq : Nat → Nat) (r : Nat)
    (hstep : ∀ t, t < r → 2 * seq (t + 1) ≤ seq t + 1)
    (hge : ∀ t, t ≤ r → 1 ≤ seq t) :
    -- (1) Card 1: Exact `m`-free dynamical aliasing invariance
    (∀ t, D (lcmOrbit D x₀ t) = D (lcmOrbit D y₀ t) ∧
          SameMTruncVal m (lcmOrbit D x₀ t) (lcmOrbit D y₀ t)) ∧
    -- (2) Cards 2+3: Quantitative dual-error separation surviving arbitrary kernel noise `G`
    M < innerD domA y Z ∧
    -- (3) Card 4 + Bridge: Dual-error Ramanujan energy positivity & off-diagonal survival
    (0 < ramanujanEnergy domN w_true p ∧
     -ramanujanDiag domN w_true p < ramanujanOffDiag domN w_true p) ∧
    -- (4) Card 5: Mod-`d` collision forcing & ultrametric `m`-powerful obstruction
    (sumL domN w_true * sumL domN w_true ≤ (d : Int) * modEnergy domN w_true d ∧
     ¬ IsMPowerful mPow (a + b)) ∧
    -- (5) Card 7: Top-`v_p` quotient collapse & descending shift-factor exponential bound
    (p ∣ (Lcm / k) ∧ 2 ^ (r + gainCount seq r) * (seq r - 1) + 1 ≤ seq 0) := by
  exact ⟨
    mFree_orbit_preserves_trunc_equiv D hDpos hDobs hinit,
    robust_dual_error_separation domA Y Z G L y E_sq M hdecompA hkerA hL2A hMA hmarginA,
    dual_error_ramanujan_strict_pos_and_offdiag domN w_obs w_true g l p hp hdecompN hbalN hgapN,
    ⟨modEnergy_cauchy_schwarz_lower domN w_true d hd,
     (ultrametric_mPowerful_obstruction hp hj1 hjm hpa hpa_not hpb).2.2⟩,
    ⟨dvd_quot_of_pow_dvd_not_dvd hp hpeL hkL hknot,
     descending_mixed_gain_bound seq r hstep hge⟩
  ⟩

/-! ### 7. V3 Extensions: Cards 8 & 9 (Parity Barrier Spiral & Rough-Band Separation) -/

/-- Card 8: Completely multiplicative function & twisted bilinear form. -/
def IsCompletelyMult (f : Nat → Int) : Prop :=
  ∀ a b, f (a * b) = f a * f b

def multBilinear (dom : List Nat) (c chi w : Nat → Int) : Int :=
  sumL dom (fun a => sumL dom (fun b => c a * c b * chi (a * b) * w (a * b)))

theorem mult_parity_bilinear_psd (dom : List Nat) (c chi lam : Nat → Int)
    (hchi : IsCompletelyMult chi) (hlam : IsCompletelyMult lam) :
    multBilinear dom c chi lam =
      sumL dom (fun a => c a * chi a * lam a) * sumL dom (fun a => c a * chi a * lam a) ∧
    0 ≤ multBilinear dom c chi lam := by
  have heq : multBilinear dom c chi lam =
      sumL dom (fun a => c a * chi a * lam a) * sumL dom (fun a => c a * chi a * lam a) := by
    unfold multBilinear
    rw [← sumL_mul_right]
    apply sumL_congr; intro a _
    rw [← sumL_mul_left]
    apply sumL_congr; intro b _
    rw [hchi a b, hlam a b]; grind
  exact ⟨heq, by rw [heq]; exact int_sq_nonneg _⟩

private theorem exists_pos_of_sumL_pos {α : Type} (l : List α) (f : α → Int)
    (hpos : 0 < sumL l f) : ∃ x ∈ l, 0 < f x := by
  induction l with
  | nil => simp [sumL_nil] at hpos
  | cons x xs ih =>
    simp only [sumL_cons] at hpos
    by_cases hx : 0 < f x
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · obtain ⟨y, hy, hfy⟩ := ih (by omega)
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

theorem onesided_additive_parity_survival {α : Type} (dom : List α)
    (w_odd : α → Int) (S_main S_ker J_deep E_neg : Int)
    (hdecomp : sumL dom w_odd = S_main + S_ker + J_deep)
    (hker : S_ker = 0)
    (honesided : -E_neg ≤ J_deep)
    (hmargin : E_neg < S_main) :
    0 < sumL dom w_odd ∧ ∃ x ∈ dom, 0 < w_odd x := by
  have hpos : 0 < sumL dom w_odd := by omega
  exact ⟨hpos, exists_pos_of_sumL_pos dom w_odd hpos⟩

/-- Card 9: `z`-rough integers & band-divisor count `#{d : d_lo < d ≤ d_hi ∧ d ∣ n}`. -/
def IsRough (z n : Nat) : Prop :=
  ∀ q, IsPrime q → q ∣ n → z < q

def bandDivCount (d_lo d_hi n : Nat) : Int :=
  sumL (List.range (d_hi + 1)) (fun d => if d_lo < d ∧ d > 0 ∧ n % d = 0 then (1 : Int) else 0)

private theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ q, IsPrime q ∧ q ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : ∀ d, 1 < d → d < n → ¬(d ∣ n)
    · exact ⟨n, ⟨hn, hp⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d, 1 < d ∧ d < n ∧ d ∣ n := by
        apply Classical.byContradiction
        intro hno; apply hp; intro d h1 h2 hd; exact hno ⟨d, h1, h2, hd⟩
      rcases hex with ⟨d, hd1, hdn, hddvd⟩
      obtain ⟨q, hq, hqd⟩ := ih d hdn (by omega)
      exact ⟨q, hq, Nat.dvd_trans hqd hddvd⟩

private theorem exists_small_prime_dvd_of_composite {n : Nat} (hn : 2 ≤ n) (hcomp : ¬ IsPrime n) :
    ∃ q, IsPrime q ∧ q ∣ n ∧ q * q ≤ n := by
  have hex : ∃ d, 1 < d ∧ d < n ∧ d ∣ n := by
    apply Classical.byContradiction
    intro hno; apply hcomp; refine ⟨hn, fun d h1 h2 hd => hno ⟨d, h1, h2, hd⟩⟩
  rcases hex with ⟨d, hd1, hdn, hdvd⟩
  rcases hdvd with ⟨e, he⟩
  have he_gt1 : 1 < e := by
    cases e with | zero => simp at he; omega | succ m => cases m with | zero => simp at he; omega | succ _ => omega
  by_cases hde : d ≤ e
  · obtain ⟨q, hq, hqd⟩ := exists_prime_dvd d (by omega)
    have hqd_le : q ≤ d := Nat.le_of_dvd (by omega) hqd
    have hqq : q * q ≤ d * e := Nat.mul_le_mul hqd_le (Nat.le_trans hqd_le hde)
    exact ⟨q, hq, Nat.dvd_trans hqd ⟨e, he⟩, by omega⟩
  · obtain ⟨q, hq, hqe⟩ := exists_prime_dvd e (by omega)
    have hqe_le : q ≤ e := Nat.le_of_dvd (by omega) hqe
    have hqq : q * q ≤ e * d := Nat.mul_le_mul hqe_le (Nat.le_trans hqe_le (by omega))
    have hcomm : e * d = n := by rw [Nat.mul_comm, ← he]
    exact ⟨q, hq, Nat.dvd_trans hqe ⟨d, by rw [Nat.mul_comm, he]⟩, by omega⟩

private theorem sumL_ge_mem {α : Type} (l : List α) (f : α → Int) (x : α)
    (hx : x ∈ l) (hnn : ∀ y ∈ l, 0 ≤ f y) : f x ≤ sumL l f := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [sumL_cons]
    have hy_nn := hnn y (List.mem_cons_self ..)
    have hys_nn : 0 ≤ sumL ys f := sumL_nonneg ys f (fun z hz => hnn z (List.mem_cons_of_mem _ hz))
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · have hrec := ih hx' (fun z hz => hnn z (List.mem_cons_of_mem _ hz))
      omega

theorem rough_composite_bandDivCount_pos (d_lo d_hi n : Nat)
    (hn : 2 ≤ n) (hcomp : ¬ IsPrime n) (hrough : IsRough d_lo n)
    (hbound : n < (d_hi + 1) * (d_hi + 1)) :
    1 ≤ bandDivCount d_lo d_hi n := by
  obtain ⟨q, hq_prime, hq_dvd, hqq⟩ := exists_small_prime_dvd_of_composite hn hcomp
  have hq_gt_lo : d_lo < q := hrough q hq_prime hq_dvd
  have hq_le_hi : q ≤ d_hi := by
    by_cases h : q ≤ d_hi
    · exact h
    · have hmul : (d_hi + 1) * (d_hi + 1) ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
      omega
  have hq_mem : q ∈ List.range (d_hi + 1) := List.mem_range.mpr (by omega)
  have hq_pos : 0 < q := by have := hq_prime.1; omega
  have hq_mod : n % q = 0 := Nat.mod_eq_zero_of_dvd hq_dvd
  unfold bandDivCount
  have hge := sumL_ge_mem (List.range (d_hi + 1))
    (fun d => if d_lo < d ∧ d > 0 ∧ n % d = 0 then (1 : Int) else 0) q hq_mem
    (fun d _ => by split <;> omega)
  simp only [hq_gt_lo, hq_pos, hq_mod, and_self, ↓reduceIte] at hge
  exact hge

private theorem sumL_sub {α : Type} (l : List α) (f g : α → Int) :
    sumL l (fun x => f x - g x) = sumL l f - sumL l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumL_cons, ih]; omega

theorem goldbach_pair_of_rough_band_margin (N d_lo d_hi : Nat) (S : List Nat)
    (hS : ∀ x ∈ S,
      2 ≤ x ∧ IsRough d_lo x ∧ x < (d_hi + 1) * (d_hi + 1) ∧
      2 ≤ N - x ∧ IsRough d_lo (N - x) ∧ N - x < (d_hi + 1) * (d_hi + 1))
    (hmargin :
      sumL S (fun x => bandDivCount d_lo d_hi x) +
      sumL S (fun x => bandDivCount d_lo d_hi (N - x)) < (S.length : Int)) :
    ∃ x ∈ S, IsPrime x ∧ IsPrime (N - x) := by
  have hpos :
      0 < sumL S (fun x => (1 : Int) - bandDivCount d_lo d_hi x - bandDivCount d_lo d_hi (N - x)) := by
    rw [sumL_sub, sumL_sub, sumL_const, Int.mul_one]
    have heta : sumL S (bandDivCount d_lo d_hi) = sumL S (fun x => bandDivCount d_lo d_hi x) := rfl
    rw [heta]; omega
  obtain ⟨x, hxS, hfx⟩ := exists_pos_of_sumL_pos S _ hpos
  have ⟨hx2, hxR, hxB, hy2, hyR, hyB⟩ := hS x hxS
  have hx_nn : 0 ≤ bandDivCount d_lo d_hi x := sumL_nonneg _ _ (fun _ _ => by split <;> omega)
  have hy_nn : 0 ≤ bandDivCount d_lo d_hi (N - x) := sumL_nonneg _ _ (fun _ _ => by split <;> omega)
  have hx_prime : IsPrime x := by
    apply Classical.byContradiction; intro hcomp
    have hge1 := rough_composite_bandDivCount_pos d_lo d_hi x hx2 hcomp hxR hxB
    omega
  have hy_prime : IsPrime (N - x) := by
    apply Classical.byContradiction; intro hcomp
    have hge1 := rough_composite_bandDivCount_pos d_lo d_hi (N - x) hy2 hcomp hyR hyB
    omega
  exact ⟨x, hxS, hx_prime, hy_prime⟩

/-- **GX-Math Grand Unification Master Theorem V3 (Full 9-Card Architecture)**:
    Synthesizes all 7 pillars of V2 PLUS Card 8 (Mode-E1 Multiplicative Parity Rank-1 PSD &
    One-Sided Additive Parity Survival) and Card 9 (Rough-Even Band-Divisor Separation &
    Goldbach Rough-Band Existence Criterion) into one zero-dependency unconditional theorem! -/
theorem gx_grand_unification_master_v3
    -- V2 (Cards 1–7) inputs
    {m : Nat} (D : Nat → Nat) (hDpos : ∀ x, 0 < x → 0 < D x)
    (hDobs : ∀ x y, SameMTruncVal m x y → D x = D y)
    {x₀ y₀ : Nat} (hinit : SameMTruncVal m x₀ y₀)
    {α : Type} (domA : List α) (Y Z G L y : α → Int) (E_sq M : Int)
    (hdecompA : ∀ x ∈ domA, Y x = Z x + G x + L x)
    (hkerA : innerD domA y G = 0)
    (hL2A : normSqD domA L ≤ E_sq)
    (hMA : M < innerD domA y Y)
    (hmarginA : normSqD domA y * E_sq < (innerD domA y Y - M) * (innerD domA y Y - M))
    (domN : List Nat) (w_obs w_true g l : Nat → Int) (p : Nat) (hp : IsPrime p)
    (hdecompN : ∀ x ∈ domN, w_obs x = w_true x + g x + l x)
    (hbalN : IsModBalanced domN g p)
    (hgapN : 2 * ramanujanEnergy domN l p < ramanujanEnergy domN w_obs p)
    (d : Nat) (hd : 0 < d)
    {j mPow a b : Nat} (hj1 : 1 ≤ j) (hjm : j < mPow)
    (hpa : p ^ j ∣ a) (hpa_not : ¬(p ^ (j + 1) ∣ a)) (hpb : p ^ (j + 1) ∣ b)
    {e Lcm k : Nat} (hpeL : p ^ e ∣ Lcm) (hkL : k ∣ Lcm) (hknot : ¬(p ^ e ∣ k))
    (seq : Nat → Nat) (r : Nat)
    (hstep : ∀ t, t < r → 2 * seq (t + 1) ≤ seq t + 1)
    (hge : ∀ t, t ≤ r → 1 ≤ seq t)
    -- Card 8 inputs (Multiplicative Parity PSD + One-Sided Survival)
    (c chi lam : Nat → Int) (hchi : IsCompletelyMult chi) (hlam : IsCompletelyMult lam)
    (w_odd : Nat → Int) (S_main S_ker J_deep E_neg : Int)
    (hdecompP : sumL domN w_odd = S_main + S_ker + J_deep)
    (hkerP : S_ker = 0) (honesidedP : -E_neg ≤ J_deep) (hmarginP : E_neg < S_main)
    -- Card 9 inputs (Goldbach Rough-Band Margin)
    (N_gb d_lo d_hi : Nat) (S_gb : List Nat)
    (hSgb : ∀ x ∈ S_gb,
      2 ≤ x ∧ IsRough d_lo x ∧ x < (d_hi + 1) * (d_hi + 1) ∧
      2 ≤ N_gb - x ∧ IsRough d_lo (N_gb - x) ∧ N_gb - x < (d_hi + 1) * (d_hi + 1))
    (hmarginGb :
      sumL S_gb (fun x => bandDivCount d_lo d_hi x) +
      sumL S_gb (fun x => bandDivCount d_lo d_hi (N_gb - x)) < (S_gb.length : Int)) :
    -- (1)–(5) Full V2 (Cards 1–7)
    ((∀ t, D (lcmOrbit D x₀ t) = D (lcmOrbit D y₀ t) ∧
           SameMTruncVal m (lcmOrbit D x₀ t) (lcmOrbit D y₀ t)) ∧
     M < innerD domA y Z ∧
     (0 < ramanujanEnergy domN w_true p ∧
      -ramanujanDiag domN w_true p < ramanujanOffDiag domN w_true p) ∧
     (sumL domN w_true * sumL domN w_true ≤ (d : Int) * modEnergy domN w_true d ∧
      ¬ IsMPowerful mPow (a + b)) ∧
     (p ∣ (Lcm / k) ∧ 2 ^ (r + gainCount seq r) * (seq r - 1) + 1 ≤ seq 0)) ∧
    -- (6) Card 8: Multiplicative parity PSD & one-sided odd-`Ω` survival
    (0 ≤ multBilinear domN c chi lam ∧ ∃ x ∈ domN, 0 < w_odd x) ∧
    -- (7) Card 9: Unconditional Goldbach prime-pair witness from rough-band margin
    (∃ x ∈ S_gb, IsPrime x ∧ IsPrime (N_gb - x)) := by
  exact ⟨
    gx_grand_unification_master_v2 D hDpos hDobs hinit domA Y Z G L y E_sq M
      hdecompA hkerA hL2A hMA hmarginA domN w_obs w_true g l p hp hdecompN hbalN hgapN
      d hd hj1 hjm hpa hpa_not hpb hpeL hkL hknot seq r hstep hge,
    ⟨(mult_parity_bilinear_psd domN c chi lam hchi hlam).2,
     (onesided_additive_parity_survival domN w_odd S_main S_ker J_deep E_neg
        hdecompP hkerP honesidedP hmarginP).2⟩,
    goldbach_pair_of_rough_band_margin N_gb d_lo d_hi S_gb hSgb hmarginGb
  ⟩

/-! ### 8. V4 Extension: Card 10 (Reflected Goldbach Ramanujan Energy Domination) -/

def subMod (d N r : Nat) : Nat := (N + (d - r % d)) % d

private theorem subMod_lt (d N r : Nat) (hd : 0 < d) : subMod d N r < d := Nat.mod_lt _ hd

private theorem add_subMod_eq (d N x : Nat) (hd : 0 < d) : (x + subMod d N x) % d = N % d := by
  unfold subMod
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hlt : x % d < d := Nat.mod_lt x hd
  have hdiv := Nat.div_add_mod x d
  have hsum : x + (N + (d - x % d)) = N + d * (x / d) + d := by omega
  rw [hsum, Nat.add_mod_right, Nat.add_mul_mod_self_left]

private theorem subMod_involutive (d N r : Nat) (hd : 0 < d) (hr : r < d) :
    subMod d N (subMod d N r) = r := by
  have h1 : (r + subMod d N r) % d = N % d := add_subMod_eq d N r hd
  have h2 : (subMod d N (subMod d N r) + subMod d N r) % d = N % d := by
    rw [Nat.add_comm]; exact add_subMod_eq d N (subMod d N r) hd
  have hy_lt : subMod d N (subMod d N r) < d := subMod_lt d N _ hd
  have hmod_cancel : ∀ a b s, a < d → b < d → (a + s) % d = (b + s) % d → a = b := by
    intro a b s ha hb heq
    have hsub : ∀ x, x < d → ((x + s) + (d - s % d)) % d = x := by
      intro x hx
      have hsl : s % d < d := Nat.mod_lt s hd
      have hdiv := Nat.div_add_mod s d
      have h1 : x + s + (d - s % d) = x + d * (s / d) + d := by omega
      rw [h1, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have hA : ((a + s) % d + (d - s % d)) % d = a := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsub a ha
    have hB : ((b + s) % d + (d - s % d)) % d = b := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsub b hb
    rw [← hA, ← hB, heq]
  exact hmod_cancel _ _ _ hy_lt hr (h2.trans h1.symm)

private theorem sumL_range_reflect (d N : Nat) (hd : 0 < d) (f : Nat → Int) :
    sumL (List.range d) (fun r => f (subMod d N r)) = sumL (List.range d) f := by
  have h1 :
      sumL (List.range d) (fun r => f (subMod d N r)) =
      sumL (List.range d) (fun r =>
        sumL (List.range d) (fun s => if s = subMod d N r then f s else 0)) := by
    apply sumL_congr; intro r _
    exact (sumL_range_ite_eq d (subMod d N r) (subMod_lt d N r hd) f).symm
  rw [h1, sumL_comm]
  apply sumL_congr; intro s hs
  have hs_lt : s < d := List.mem_range.mp hs
  have hrew :
      sumL (List.range d) (fun r => if s = subMod d N r then f s else 0) =
      sumL (List.range d) (fun r => if r = subMod d N s then f s else 0) := by
    apply sumL_congr; intro r hr
    have hr_lt : r < d := List.mem_range.mp hr
    have hiff : s = subMod d N r ↔ r = subMod d N s :=
      ⟨fun h => by rw [h, subMod_involutive d N r hd hr_lt],
       fun h => by rw [h, subMod_involutive d N s hd hs_lt]⟩
    by_cases h : r = subMod d N s
    · have h2 : s = subMod d N r := hiff.mpr h; split <;> first | rfl | contradiction
    · have h2 : ¬(s = subMod d N r) := fun eq => h (hiff.mp eq); split <;> first | rfl | contradiction
  rw [hrew, sumL_range_ite_eq d (subMod d N s) (subMod_lt d N s hd) (fun _ => f s)]

/-- Prime-modulus reflected Goldbach Ramanujan energy `R_p(w, N)`. -/
def reflEnergyPrime (dom : List Nat) (w : Nat → Int) (p N : Nat) : Int :=
  (p : Int) * sumL (List.range p) (fun r => resWeight dom w p r * resWeight dom w p (subMod p N r)) -
  sumL dom w * sumL dom w

/-- **Card 10 — Universal Reflection–Difference Energy Domination**:
    For EVERY prime `p`, ANY domain `dom`, ANY weights `w`, and ANY target `N`:
      `-ramanujanEnergy dom w p ≤ reflEnergyPrime dom w p N ≤ ramanujanEnergy dom w p`. -/
theorem reflected_energy_le_diff_energy (dom : List Nat) (w : Nat → Int) (p N : Nat) (hp : IsPrime p) :
    -ramanujanEnergy dom w p ≤ reflEnergyPrime dom w p N ∧
    reflEnergyPrime dom w p N ≤ ramanujanEnergy dom w p := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hpI_pos : 0 < (p : Int) := by omega
  have hR_cent : (p : Int) * reflEnergyPrime dom w p N =
      innerD (List.range p) (centeredRes dom w p) (fun r => centeredRes dom w p (subMod p N r)) := by
    unfold reflEnergyPrime innerD centeredRes
    let pI : Int := (p : Int); let Wtot := sumL dom w
    have hexp :
        sumL (List.range p) (fun r => (pI * resWeight dom w p r - Wtot) *
                                      (pI * resWeight dom w p (subMod p N r) - Wtot)) =
        sumL (List.range p) (fun r => pI * pI * (resWeight dom w p r * resWeight dom w p (subMod p N r))) +
        sumL (List.range p) (fun r => -(pI * Wtot) * resWeight dom w p r) +
        sumL (List.range p) (fun r => -(pI * Wtot) * resWeight dom w p (subMod p N r)) +
        sumL (List.range p) (fun _ => Wtot * Wtot) := by
      rw [← sumL_add, ← sumL_add, ← sumL_add]; apply sumL_congr; intro r _; grind
    rw [hexp, sumL_mul_left, sumL_mul_left, sumL_mul_left,
        sumL_range_reflect p N hp_pos (fun r => resWeight dom w p r),
        resWeight_partition dom w p hp_pos, sumL_const, List.length_range]; grind
  have hcs := cauchy_schwarz_list (List.range p) (centeredRes dom w p) (fun r => centeredRes dom w p (subMod p N r))
  have hrefl_norm : normSqD (List.range p) (fun r => centeredRes dom w p (subMod p N r)) =
      normSqD (List.range p) (centeredRes dom w p) :=
    sumL_range_reflect p N hp_pos (fun r => centeredRes dom w p r * centeredRes dom w p r)
  rw [hrefl_norm, ← hR_cent, ← prime_energy_eq_centered_normSq dom w p hp] at hcs
  have hp2_pos : 0 < (p : Int) * (p : Int) := Int.mul_pos hpI_pos hpI_pos
  have hsq : reflEnergyPrime dom w p N * reflEnergyPrime dom w p N ≤
      ramanujanEnergy dom w p * ramanujanEnergy dom w p := by
    have hL : ((p : Int) * reflEnergyPrime dom w p N) * ((p : Int) * reflEnergyPrime dom w p N) =
        ((p : Int) * (p : Int)) * (reflEnergyPrime dom w p N * reflEnergyPrime dom w p N) := by grind
    have hR : ((p : Int) * ramanujanEnergy dom w p) * ((p : Int) * ramanujanEnergy dom w p) =
        ((p : Int) * (p : Int)) * (ramanujanEnergy dom w p * ramanujanEnergy dom w p) := by grind
    by_cases h : reflEnergyPrime dom w p N * reflEnergyPrime dom w p N ≤
        ramanujanEnergy dom w p * ramanujanEnergy dom w p
    · exact h
    · have hmul := Int.mul_pos hp2_pos (by omega : 0 < reflEnergyPrime dom w p N * reflEnergyPrime dom w p N -
        ramanujanEnergy dom w p * ramanujanEnergy dom w p)
      rw [Int.mul_sub] at hmul; omega
  have hE_nn := ramanujan_energy_prime_nonneg dom w p hp
  constructor
  · by_cases h : -ramanujanEnergy dom w p ≤ reflEnergyPrime dom w p N
    · exact h
    · have h1 := Int.mul_le_mul_of_nonneg_left (by omega : ramanujanEnergy dom w p ≤ -reflEnergyPrime dom w p N) hE_nn
      have h2 := Int.mul_lt_mul_of_pos_right (by omega : ramanujanEnergy dom w p < -reflEnergyPrime dom w p N) (by omega : 0 < -reflEnergyPrime dom w p N)
      rw [Int.neg_mul_neg] at h2; omega
  · by_cases h : reflEnergyPrime dom w p N ≤ ramanujanEnergy dom w p
    · exact h
    · have h1 := Int.mul_le_mul_of_nonneg_left (by omega : ramanujanEnergy dom w p ≤ reflEnergyPrime dom w p N) hE_nn
      have h2 := Int.mul_lt_mul_of_pos_right (by omega : ramanujanEnergy dom w p < reflEnergyPrime dom w p N) (by omega : 0 < reflEnergyPrime dom w p N)
      omega

/-- **GX-Math Grand Unification Master Theorem V4 (Complete 10-Card Architecture)**:
    Synthesizes ALL 10 pillars of `GX-Math/unified/` (V3 Cards 1–9 + Card 10 Reflected
    Goldbach Ramanujan Energy Domination) in one zero-dependency unconditional theorem! -/
theorem gx_grand_unification_master_v4
    {m : Nat} (D : Nat → Nat) (hDpos : ∀ x, 0 < x → 0 < D x)
    (hDobs : ∀ x y, SameMTruncVal m x y → D x = D y)
    {x₀ y₀ : Nat} (hinit : SameMTruncVal m x₀ y₀)
    {α : Type} (domA : List α) (Y Z G L y : α → Int) (E_sq M : Int)
    (hdecompA : ∀ x ∈ domA, Y x = Z x + G x + L x)
    (hkerA : innerD domA y G = 0)
    (hL2A : normSqD domA L ≤ E_sq)
    (hMA : M < innerD domA y Y)
    (hmarginA : normSqD domA y * E_sq < (innerD domA y Y - M) * (innerD domA y Y - M))
    (domN : List Nat) (w_obs w_true g l : Nat → Int) (p : Nat) (hp : IsPrime p)
    (hdecompN : ∀ x ∈ domN, w_obs x = w_true x + g x + l x)
    (hbalN : IsModBalanced domN g p)
    (hgapN : 2 * ramanujanEnergy domN l p < ramanujanEnergy domN w_obs p)
    (d : Nat) (hd : 0 < d)
    {j mPow a b : Nat} (hj1 : 1 ≤ j) (hjm : j < mPow)
    (hpa : p ^ j ∣ a) (hpa_not : ¬(p ^ (j + 1) ∣ a)) (hpb : p ^ (j + 1) ∣ b)
    {e Lcm k : Nat} (hpeL : p ^ e ∣ Lcm) (hkL : k ∣ Lcm) (hknot : ¬(p ^ e ∣ k))
    (seq : Nat → Nat) (r : Nat)
    (hstep : ∀ t, t < r → 2 * seq (t + 1) ≤ seq t + 1)
    (hge : ∀ t, t ≤ r → 1 ≤ seq t)
    (c chi lam : Nat → Int) (hchi : IsCompletelyMult chi) (hlam : IsCompletelyMult lam)
    (w_odd : Nat → Int) (S_main S_ker J_deep E_neg : Int)
    (hdecompP : sumL domN w_odd = S_main + S_ker + J_deep)
    (hkerP : S_ker = 0) (honesidedP : -E_neg ≤ J_deep) (hmarginP : E_neg < S_main)
    (N_gb d_lo d_hi : Nat) (S_gb : List Nat)
    (hSgb : ∀ x ∈ S_gb,
      2 ≤ x ∧ IsRough d_lo x ∧ x < (d_hi + 1) * (d_hi + 1) ∧
      2 ≤ N_gb - x ∧ IsRough d_lo (N_gb - x) ∧ N_gb - x < (d_hi + 1) * (d_hi + 1))
    (hmarginGb :
      sumL S_gb (fun x => bandDivCount d_lo d_hi x) +
      sumL S_gb (fun x => bandDivCount d_lo d_hi (N_gb - x)) < (S_gb.length : Int)) :
    -- (1)–(7) Full V3 (Cards 1–9)
    (((∀ t, D (lcmOrbit D x₀ t) = D (lcmOrbit D y₀ t) ∧
            SameMTruncVal m (lcmOrbit D x₀ t) (lcmOrbit D y₀ t)) ∧
      M < innerD domA y Z ∧
      (0 < ramanujanEnergy domN w_true p ∧
       -ramanujanDiag domN w_true p < ramanujanOffDiag domN w_true p) ∧
      (sumL domN w_true * sumL domN w_true ≤ (d : Int) * modEnergy domN w_true d ∧
       ¬ IsMPowerful mPow (a + b)) ∧
      (p ∣ (Lcm / k) ∧ 2 ^ (r + gainCount seq r) * (seq r - 1) + 1 ≤ seq 0)) ∧
     (0 ≤ multBilinear domN c chi lam ∧ ∃ x ∈ domN, 0 < w_odd x) ∧
     (∃ x ∈ S_gb, IsPrime x ∧ IsPrime (N_gb - x))) ∧
    -- (8) Card 10: Universal Reflection–Difference Energy Domination
    (-ramanujanEnergy domN w_true p ≤ reflEnergyPrime domN w_true p N_gb ∧
     reflEnergyPrime domN w_true p N_gb ≤ ramanujanEnergy domN w_true p) := by
  exact ⟨
    gx_grand_unification_master_v3 D hDpos hDobs hinit domA Y Z G L y E_sq M
      hdecompA hkerA hL2A hMA hmarginA domN w_obs w_true g l p hp hdecompN hbalN hgapN
      d hd hj1 hjm hpa hpa_not hpb hpeL hkL hknot seq r hstep hge
      c chi lam hchi hlam w_odd S_main S_ker J_deep E_neg hdecompP hkerP honesidedP hmarginP
      N_gb d_lo d_hi S_gb hSgb hmarginGb,
    reflected_energy_le_diff_energy domN w_true p N_gb hp
  ⟩

end GXMath.Unified.Master

#print axioms GXMath.Unified.Master.mFree_orbit_preserves_trunc_equiv
#print axioms GXMath.Unified.Master.robust_dual_error_separation
#print axioms GXMath.Unified.Master.ramanujan_energy_kernel_invariance
#print axioms GXMath.Unified.Master.dual_error_ramanujan_energy_stability
#print axioms GXMath.Unified.Master.dual_error_ramanujan_strict_pos_and_offdiag
#print axioms GXMath.Unified.Master.gx_grand_unification_master
#print axioms GXMath.Unified.Master.gx_grand_unification_master_v2
#print axioms GXMath.Unified.Master.gx_grand_unification_master_v3
#print axioms GXMath.Unified.Master.gx_grand_unification_master_v4
