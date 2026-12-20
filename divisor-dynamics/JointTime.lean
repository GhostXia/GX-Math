import Asymptotic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Joint arrival times for bounded prime multiplicities. -/
namespace DivisorDynamics
open Finset Real
noncomputable section

/-- The scale may be real. We use the logarithmic version of the trigger cost. -/
def LogTriggers (C : ℝ) (D : ℕ → ℕ) : Prop :=
  ∀ m > 0, ∀ p e : ℕ, p.Prime → 0 < e → p^e ∣ D m →
    ∃ d, d ∣ m ∧ 1 + logb C d ≤ e * logb C p ∧ ∀ x > 0, d ∣ x → p^e ∣ D x

theorem LogTriggers.of_real {C : ℝ} {D : ℕ → ℕ} (hc : 1 < C)
    (tr : ∀ m > 0, ∀ p e : ℕ, p.Prime → 0 < e → p^e ∣ D m →
      ∃ d, d ∣ m ∧ C*d ≤ (p:ℝ)^e ∧ ∀ x > 0, d ∣ x → p^e ∣ D x) : LogTriggers C D := by
  intro m hm p e hp he hit
  obtain ⟨d,dm,cost,force⟩ := tr m hm p e hp he hit
  have hd := Nat.pos_of_dvd_of_pos dm hm
  have cp : 0 < C := by linarith
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have l := logb_le_logb_of_le hc (mul_pos cp dp) cost
  rw [logb_mul cp.ne' dp.ne', logb_self_eq_one hc, logb_pow] at l
  exact ⟨d,dm,l,force⟩

theorem ScaledTriggers.logarithmic {c : ℕ} {D : ℕ → ℕ} (tr : ScaledTriggers c D)
    (hc : 2 ≤ c) : LogTriggers c D := by
  apply LogTriggers.of_real (by exact_mod_cast (show 1 < c by omega))
  intro m hm p e hp he hit
  obtain ⟨d,dm,cost,force⟩ := tr m hm p e hp he hit
  exact ⟨d,dm,by exact_mod_cast cost,force⟩

variable {C : ℝ} {D : ℕ → ℕ} {M p : ℕ} {s : Finset ℕ} {I t : ℕ → ℕ}

/-- Pick all witnesses in one descending pass, including repeated levels.
The output layer is absent after t i + 1 rounds, its witness after t i rounds. -/
theorem nestedTriggers (pos : ∀ m > 0, 0 < D m) (tr : LogTriggers C D)
    (hp : p.Prime) (hm : 0 < M) (mono : MonotoneOn I (s : Set ℕ))
    (layers : ∀ i ∈ s, 0 < I i ∧ p^(I i) ∣ D M)
    (miss : ∀ i ∈ s, ¬ p^(I i) ∣ orbit D 1 (t i + 1)) :
    ∃ d : ℕ → ℕ, (∀ i ∈ s, d i ∣ M ∧ 1 + logb C (d i) ≤ I i * logb C p ∧
      ¬ d i ∣ orbit D 1 (t i)) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≤ j → d i ∣ d j := by
  induction s using induction_on_max generalizing M with
  | empty => exact ⟨fun _ => 1, by simp⟩
  | insert a s top ih =>
    have ha := mem_insert_self a s
    have sub := fun i (hi : i ∈ s) => (show i ∈ insert a s from mem_insert.mpr (.inr hi))
    obtain ⟨r,rm,cost,force⟩ := tr M hm p (I a) hp (layers a ha).1 (layers a ha).2
    have hr := Nat.pos_of_dvd_of_pos rm hm
    have lower : ∀ i ∈ s, 0 < I i ∧ p^(I i) ∣ D r := by
      intro i hi
      exact ⟨(layers i (sub i hi)).1, (pow_dvd_pow p
        (mono (sub i hi) ha (top i hi).le)).trans (force r hr dvd_rfl)⟩
    obtain ⟨d,h,nest⟩ := ih hr (mono.mono (by intro i hi; exact sub i hi))
      lower (fun i hi => miss i (sub i hi))
    refine ⟨fun i => if i = a then r else d i, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simp only [↓reduceIte]
        exact ⟨rm,cost,fun dv => miss _ ha (Nat.dvd_lcm_of_dvd_right
          (force _ (orbitPos pos (by decide) _) dv) _)⟩
      · simp only [ite_eq_right (top i hi).ne]
        exact ⟨(h i hi).1.trans rm,(h i hi).2⟩
    · intro i hi j hj le
      rcases mem_insert.mp hj with rfl|hj
      · simp only [↓reduceIte]
        rcases mem_insert.mp hi with rfl|hi
        · simp
        · simpa [(top i hi).ne] using (h i hi).1
      · have ne := (le.trans_lt (top j hj)).ne
        simp only [ite_eq_right ne, ite_eq_right (top j hj).ne]
        exact nest i ((mem_insert.mp hi).resolve_left ne) j hj le

theorem logFactorSum (C : ℝ) {m : ℕ} (hm : 0 < m) :
    ∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * logb C q = logb C m := by
  have eq : (m : ℝ) = ∏ q ∈ m.primeFactors, (q : ℝ)^m.factorization q := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm.ne'
  conv => rhs; rw [eq]
  rw [logb_prod]
  · simp only [logb_pow]
  · intro q hq
    exact pow_ne_zero _ (by exact_mod_cast (Nat.mem_primeFactors.mp hq).1.ne_zero)

#print axioms nestedTriggers

/-- The selected prime's full exponent is nondecreasing along its fiber. -/
theorem triggerSources (pos : ∀ m > 0, 0 < D m) (tr : LogTriggers C D)
    (hp : p.Prime) (hm : 0 < M) (mono : MonotoneOn I (s : Set ℕ))
    (layers : ∀ i ∈ s, 0 < I i ∧ p^(I i) ∣ D M)
    (miss : ∀ i ∈ s, ¬ p^(I i) ∣ orbit D 1 (t i + 1)) :
    ∃ d q : ℕ → ℕ, (∀ i ∈ s, d i ∣ M ∧ 1 + logb C (d i) ≤ I i * logb C p ∧
      q i ∈ (d i).primeFactors ∧ ¬ q i ^ (d i).factorization (q i) ∣ orbit D 1 (t i)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≤ j → d i ∣ d j := by
  obtain ⟨d,h,nest⟩ := nestedTriggers pos tr hp hm mono layers miss
  have pick : ∀ i ∈ s, ∃ q ∈ (d i).primeFactors,
      ¬ q ^ (d i).factorization q ∣ orbit D 1 (t i) := by
    intro i hi
    have hd := Nat.pos_of_dvd_of_pos (h i hi).1 hm
    have hx := orbitPos pos (by decide : 0 < 1) (t i)
    have bad := mt (Nat.factorization_le_iff_dvd hd.ne' hx.ne').mp (h i hi).2.2
    obtain ⟨q,hq⟩ := not_forall.mp (show ¬∀ q, (d i).factorization q ≤
      (orbit D 1 (t i)).factorization q from bad)
    have mem : q ∈ (d i).primeFactors :=
      (Nat.support_factorization (d i)) ▸ Finsupp.mem_support_iff.mpr (by omega)
    exact ⟨q,mem,mt ((Nat.prime_of_mem_primeFactors mem).pow_dvd_iff_le_factorization hx.ne').mp hq⟩
  choose! q mem no using pick
  exact ⟨d,q,fun i hi => ⟨(h i hi).1,(h i hi).2.1,mem i hi,no i hi⟩,nest⟩

/-- Positions with equal prices can share a group, even when nonconsecutive. -/
def PrefixPrices (s : Finset ℕ) (I : ℕ → ℕ) (w : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ i ∈ s, 0 ≤ f i ∧ ∑ y ∈ (s.filter (· ≤ i)).image f, y ≤ I i * w

private lemma priceImage {f : ℕ → ℝ} {a : Finset ℕ}
    (hn : ∀ i ∈ a, 0 ≤ f i) {y : ℝ} (hy : y ∈ a.image f) : 0 ≤ y := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact hn i hi

theorem prefixBudget {f : ℕ → ℝ} {u : ℝ}
    (hn : ∀ i ∈ s, 0 ≤ f i)
    (h : ∀ i ∈ s, ∑ y ∈ (s.filter (· ≤ i)).image f, y ≤ u + (s.filter (· < i)).card) :
    GroupBudget u s.card (∑ i ∈ s, f i) := by
  induction s using Finset.strongInductionOn generalizing u
  rename_i s ih
  ·
    rcases s.eq_empty_or_nonempty with rfl|ne
    · simpa using GroupBudget.nil u
    let a := s.min' ne
    have ha : a ∈ s := min'_mem s ne
    have low : ∀ i ∈ s, a ≤ i := fun i hi => min'_le s i hi
    let g := s.filter (fun i => f i = f a)
    let b := s.filter (fun i => f i ≠ f a)
    have sub : b ⊆ s := filter_subset _ _
    have ss : b ⊂ s := ⟨sub,fun l => (mem_filter.mp (l ha)).2 rfl⟩
    have first : f a ≤ u := by
      have eq : s.filter (· ≤ a) = {a} := by
        ext i
        exact ⟨fun hi => mem_singleton.mpr ((mem_filter.mp hi).2.antisymm
          (low i (mem_filter.mp hi).1)),fun hi => by
            rw [mem_singleton.mp hi]; exact mem_filter.mpr ⟨ha,le_rfl⟩⟩
      have em : s.filter (· < a) = ∅ := filter_eq_empty_iff.mpr
        (fun i hi => not_lt.mpr (low i hi))
      simpa [eq,em] using h a ha
    have tail : GroupBudget (u - f a + g.card) b.card (∑ i ∈ b, f i) := by
      apply ih b ss (fun i hi => hn i (sub hi))
      intro i hi
      have hi' := sub hi
      have no : f a ∉ (b.filter (· ≤ i)).image f := by
        intro m
        obtain ⟨r,hr,e⟩ := mem_image.mp m
        exact (mem_filter.mp (mem_filter.mp hr).1).2 e
      have ins : insert (f a) ((b.filter (· ≤ i)).image f) ⊆ (s.filter (· ≤ i)).image f := by
        apply insert_subset (mem_image_of_mem _ (mem_filter.mpr ⟨ha,low i hi'⟩))
        exact image_mono f (filter_subset_filter _ sub)
      have step := sum_le_sum_of_subset_of_nonneg (f := id) ins
        (fun _ hy _ => priceImage (fun k hk => hn k (mem_filter.mp hk).1) hy)
      rw [sum_insert no] at step
      simp only [id_eq] at step
      have co : s.filter (· < i) ⊆ g ∪ b.filter (· < i) := by
        intro k hk
        obtain ⟨m,l⟩ := mem_filter.mp hk
        by_cases eq : f k = f a
        · exact mem_union_left _ (mem_filter.mpr ⟨m,eq⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨m,eq⟩,l⟩)
      have cnt : ((s.filter (· < i)).card : ℝ) ≤ g.card + ((b.filter (· < i)).card : ℝ) := by
        exact_mod_cast (card_le_card co).trans (card_union_le _ _)
      linarith only [step,h i hi',cnt]
    have split := GroupBudget.step (hn a ha) first tail
    have cnt : g.card + b.card = s.card := card_filter_add_card_filter_not (fun i => f i = f a)
    have eq : (g.card : ℝ) * f a + ∑ i ∈ b, f i = ∑ i ∈ s, f i := by
      have eg : ∑ i ∈ g, f i = (g.card : ℝ) * f a := by
        rw [sum_congr rfl (show ∀ i ∈ g, f i = f a from fun i hi => (mem_filter.mp hi).2)]
        simp
      rw [← eg]
      exact sum_filter_add_sum_filter_not _ _ _
    rwa [cnt,eq] at split

#print axioms triggerSources
#print axioms prefixBudget

theorem PrefixPrices.scale {w z : ℝ} {f : ℕ → ℝ} (h : PrefixPrices s I w f) (hz : 0 ≤ z) :
    PrefixPrices s I (z*w) (fun i => z*f i) := by
  intro i hi
  refine ⟨mul_nonneg hz (h i hi).1,?_⟩
  rw [← Function.comp_def (fun x => z*x) f, ← image_image]
  apply (sum_image_le_of_nonneg (f := id) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mul_nonneg hz (priceImage (fun k hk => (h k (mem_filter.mp hk).1).1) hx))).trans
  simp only [id_eq]
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (h i hi).2 hz]

theorem sharpPrefixBound {e : ℕ} {f : ℕ → ℝ}
    (h : PrefixPrices (range e) (fun i => i+1) 1 f) :
    ∑ i ∈ range e, f i ≤ (↑((e+1)^2 / 4 : ℕ) : ℝ) := by
  have b := prefixBudget (u := 1) (s := range e) (f := f) (fun i hi => (h i hi).1) (by
    intro i hi
    have eq : (range e).filter (· < i) = range i := by
      ext r
      have := mem_range.mp hi
      simp only [mem_filter, mem_range]
      omega
    rw [eq,card_range]
    simpa [add_comm] using (h i hi).2)
  simpa using groupBudgetBound b

/-- Merge arbitrary interleaved subfamilies. If two sources choose equal prices
their union spends that price only once. -/
private lemma imageBill {q : ℕ → ℕ} {f : ℕ → ℝ} {Q : Finset ℕ}
    (hn : ∀ i ∈ s, 0 ≤ f i) (maps : ∀ i ∈ s, q i ∈ Q) :
    ∑ y ∈ s.image f, y ≤ ∑ a ∈ Q, ∑ y ∈ (s.filter (fun i => q i = a)).image f, y := by
  let U (a : ℕ) := (s.filter (fun i => q i = a)).image f
  have sub (a : ℕ) : U a ⊆ s.image f := image_mono f (filter_subset _ _)
  have eq (a : ℕ) : ∑ y ∈ U a, y = ∑ y ∈ s.image f, if y ∈ U a then y else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub a)]
  change _ ≤ ∑ a ∈ Q, ∑ y ∈ U a, y
  simp_rw [eq]
  rw [sum_comm]
  apply sum_le_sum
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have mem : f i ∈ U (q i) := mem_image_of_mem _ (mem_filter.mpr ⟨hi,rfl⟩)
  exact (ite_eq_left mem).symm.le.trans (single_le_sum
    (f := fun a => if f i ∈ U a then f i else 0)
    (fun a _ => by split <;> simp [hn i hi]) (maps i hi))

#print axioms sharpPrefixBound

/-- It suffices to check a price bound at the last occupied position in a prefix. -/
private lemma priceCut {f : ℕ → ℝ} {i : ℕ} {x w : ℝ}
    (h : PrefixPrices s I w f) (hx : 0 ≤ x)
    (bound : ∀ r ∈ s, r ≤ i → (I r : ℝ)*w ≤ x) :
    ∑ y ∈ (s.filter (· ≤ i)).image f, y ≤ x := by
  rcases (s.filter (· ≤ i)).eq_empty_or_nonempty with empty|ne
  · simpa [empty] using hx
  let a := (s.filter (· ≤ i)).max' ne
  have ha : a ∈ s.filter (· ≤ i) := max'_mem _ ne
  obtain ⟨mem,le⟩ := mem_filter.mp ha
  have eq : s.filter (· ≤ i) = s.filter (· ≤ a) := by
    ext k
    exact ⟨fun m => mem_filter.mpr ⟨(mem_filter.mp m).1,le_max' _ k m⟩,
      fun m => mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.trans le⟩⟩
  rw [eq]
  exact (h a mem).2.trans (bound a mem le)

theorem mergeTriggerPrices {q d : ℕ → ℕ} {f : ℕ → ℝ}
    (hc : 1 < C) (hm : 0 < M)
    (src : ∀ i ∈ s, d i ∣ M ∧ 1 + logb C (d i) ≤ I i * logb C p ∧
      q i ∈ (d i).primeFactors)
    (nest : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → d i ∣ d j)
    (prices : ∀ a ∈ s.image q, PrefixPrices (s.filter (fun i => q i = a))
      (fun i => (d i).factorization a) (logb C a) f) :
    PrefixPrices s I (logb C p) f := by
  have hn (i) (hi : i ∈ s) := (prices (q i) (mem_image_of_mem _ hi) i
    (mem_filter.mpr ⟨hi,rfl⟩)).1
  have hd (i) (hi : i ∈ s) := Nat.pos_of_dvd_of_pos (src i hi).1 hm
  intro i hi
  let u := s.filter (· ≤ i)
  have maps (k) (hk : k ∈ u) : q k ∈ (d i).primeFactors := by
    obtain ⟨m,l⟩ := mem_filter.mp hk
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (src k m).2.2
    exact Nat.mem_primeFactors.mpr ⟨pr,dv.trans (nest k m i hi l),(hd i hi).ne'⟩
  refine ⟨hn i hi, (imageBill (s := u) (fun k hk => hn k (mem_filter.mp hk).1) maps).trans ?_⟩
  apply le_trans _ (show logb C (d i) ≤ I i * logb C p by linarith [(src i hi).2.1])
  rw [← logFactorSum C (hd i hi)]
  apply sum_le_sum
  intro a ha
  have wa : 0 ≤ logb C a := logb_nonneg hc
    (by exact_mod_cast (Nat.prime_of_mem_primeFactors ha).pos)
  have nonneg := mul_nonneg (Nat.cast_nonneg (α := ℝ) ((d i).factorization a)) wa
  have eq : u.filter (fun k => q k = a) = (s.filter (fun k => q k = a)).filter (· ≤ i) := by
    ext k
    simp [u,and_left_comm,and_comm]
  rw [eq]
  by_cases ma : a ∈ s.image q
  · apply priceCut (prices a ma) nonneg
    intro r hr le
    have mem := (mem_filter.mp hr).1
    apply mul_le_mul_of_nonneg_right _ wa
    exact_mod_cast (Nat.factorization_le_iff_dvd (hd r mem).ne' (hd i hi).ne').mpr
      (nest r mem i hi le) a
  · have em : s.filter (fun k => q k = a) = ∅ :=
      filter_eq_empty_iff.mpr (fun k mk eq => ma (mem_image.mpr ⟨k,mk,eq⟩))
    simpa [em] using nonneg

#print axioms mergeTriggerPrices

/-- Single-layer propagation for the logarithmic hypotheses, at real scales. -/
theorem logLate (pos : ∀ m > 0, 0 < D m) (hc : 1 < C) (tr : LogTriggers C D)
    (hm : 0 < M) (sup : M ∣ D M) {b r : ℕ}
    (rm : r ∣ M) (no : ¬ r ∣ orbit D 1 b) : (b : ℝ) ≤ logb C r := by
  have hr := Nat.pos_of_dvd_of_pos rm hm
  induction b generalizing r with
  | zero => simpa using logb_nonneg hc (show (1 : ℝ) ≤ r by exact_mod_cast hr)
  | succ b ih =>
    rw [Nat.dvd_iff_prime_pow_dvd_dvd] at no
    push Not at no
    obtain ⟨q,e,hq,d,miss⟩ := no
    have he : 0 < e := Nat.pos_of_ne_zero (by intro e0; simp [e0] at miss)
    obtain ⟨a,am,price,force⟩ := tr M hm q e hq he ((d.trans rm).trans sup)
    have late := ih am (fun hit => miss (Nat.dvd_lcm_of_dvd_right
      (force _ (orbitPos pos (by decide) _) hit) _)) (Nat.pos_of_dvd_of_pos am hm)
    have pw : (0 : ℝ) < (q : ℝ)^e := by exact_mod_cast pow_pos hq.pos e
    have up := logb_le_logb_of_le hc pw
      (show (q : ℝ)^e ≤ r by exact_mod_cast Nat.le_of_dvd hr d)
    rw [logb_pow] at up
    push_cast
    linarith

private lemma priceTotal {f : ℕ → ℝ} (hf : PrefixPrices s I 1 f) :
    ∑ i ∈ s, f i ≤ ((∑ i ∈ s, I i : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i hi
  have h := single_le_sum (f := id)
    (fun y hy => priceImage (fun r hr => (hf r (mem_filter.mp hr).1).1) hy)
    (show f i ∈ (s.filter (· ≤ i)).image f from mem_image_of_mem _ (mem_filter.mpr ⟨hi,le_rfl⟩))
  simpa using h.trans (hf i hi).2

/-- For a non-proportional transition the rational cross product differs by at
least one. This pays for a whole time step using a bounded potential. -/
private lemma rankGap {A B a b n R : ℕ} {z : ℝ}
    (ha : 0 < a) (hB : 0 < B) (ar : a ≤ R) (nr : n ≤ R)
    (capA : A ≤ R^2) (capB : B ≤ R^2) (hz : 1 ≤ z)
    (gap : b*B < a*A) :
    (n : ℝ) + ((b:ℝ)/a*z)*((R:ℝ)^6/A) ≤ z*((R:ℝ)^6/B) := by
  have hA : 0 < A := Nat.pos_of_ne_zero (by intro e; simp [e] at gap)
  have prod : n*a*A*B ≤ R^6 := by
    calc
      _ ≤ R*R*R^2*R^2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul nr ar) capA) capB
      _ = _ := by ring
  have g : (b:ℝ)*B + 1 ≤ (a:ℝ)*A := by exact_mod_cast gap
  have m : (n:ℝ)*a*A*B ≤ (R:ℝ)^6 := by exact_mod_cast prod
  have v : 1 ≤ z*((a:ℝ)*A-b*B) := one_le_mul_of_one_le_of_one_le hz (by linarith)
  have w := mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ (R:ℝ)^6 from by positivity)
  have pa : (0:ℝ) < a := by exact_mod_cast ha
  have pA : (0:ℝ) < A := by exact_mod_cast hA
  have pB : (0:ℝ) < B := by exact_mod_cast hB
  field_simp
  linarith only [m,w]

#print axioms logLate

variable {R : ℕ} {J : ℕ → ℕ}

private def discount (R : ℕ) (s : Finset ℕ) (I : ℕ → ℕ) : ℝ :=
  (R : ℝ)^6 / ↑(∑ i ∈ s, I i)

private lemma totalBounds (ne : s.Nonempty) (nr : s.card ≤ R)
    (rng : ∀ i ∈ s, 0 < I i ∧ I i ≤ R) :
    0 < ∑ i ∈ s, I i ∧ ∑ i ∈ s, I i ≤ R^2 := by
  constructor
  · exact sum_pos (fun i hi => (rng i hi).1) ne
  · calc
      _ ≤ ∑ _i ∈ s, R := sum_le_sum (fun i hi => (rng i hi).2)
      _ = s.card * R := by simp
      _ ≤ R^2 := by rw [sq]; exact Nat.mul_le_mul_right R nr

/-- Transfer a price assignment without losing a constant at each recursion. -/
private theorem transfer {w y : ℝ} {f : ℕ → ℝ}
    (ne : s.Nonempty) (nr : s.card ≤ R)
    (ri : ∀ i ∈ s, 0 < I i ∧ I i ≤ R)
    (rj : ∀ i ∈ s, 0 < J i ∧ J i ≤ R)
    (edge : ∀ i ∈ s, 1 + J i * y ≤ I i * w)
    (hf : PrefixPrices s J 1 f)
    (base : ∃ i ∈ s, (s.card : ℝ) * J i ≤ ∑ k ∈ s, f k) :
    ∃ g, PrefixPrices s I 1 g ∧
      (∑ k ∈ s, f k)*(y-discount R s J) + s.card ≤
        (∑ k ∈ s, g k)*(w-discount R s I) := by
  obtain ⟨k,hk,low⟩ := exists_min_image s (fun i => (I i : ℝ)/J i) ne
  let ρ := (I k : ℝ)/J k
  have jp (i) (hi : i ∈ s) : (0:ℝ) < J i := by exact_mod_cast (rj i hi).1
  have positive : 0 ≤ ρ := by unfold ρ; positivity
  have le (i) (hi : i ∈ s) : ρ * J i ≤ (I i : ℝ) := (le_div_iff₀ (jp i hi)).mp (low i hi)
  have cross (i) (hi : i ∈ s) : I k * J i ≤ J k * I i := by
    rw [Nat.mul_comm (J k)]
    exact_mod_cast (div_le_div_iff₀ (jp k hk) (jp i hi)).mp (low i hi)
  refine ⟨fun i => ρ*f i, ?_, ?_⟩
  · intro i hi
    obtain ⟨l,h⟩ := hf.scale positive i hi
    exact ⟨l,h.trans (by simpa [mul_comm] using le i hi)⟩
  rw [← mul_sum]
  obtain ⟨r,hr,hz⟩ := base
  let z := ∑ i ∈ s, f i
  have one : 1 ≤ z := le_trans (one_le_mul_of_one_le_of_one_le
    (show (1:ℝ) ≤ s.card by exact_mod_cast card_pos.mpr ne)
    (show (1:ℝ) ≤ J r by exact_mod_cast (rj r hr).1)) hz
  have posZ : 0 ≤ z := by linarith
  obtain ⟨pa,ca⟩ := totalBounds ne nr ri
  obtain ⟨pb,cb⟩ := totalBounds ne nr rj
  by_cases eq : ∀ i ∈ s, I k * J i = J k * I i
  · have scalar (i) (hi : i ∈ s) : ρ * J i = (I i : ℝ) := by
      unfold ρ
      rw [div_mul_eq_mul_div, div_eq_iff (jp k hk).ne', mul_comm (I i : ℝ)]
      exact_mod_cast eq i hi
    have rel : ρ * ↑(∑ i ∈ s, J i) = (↑(∑ i ∈ s, I i) : ℝ) := by
      rw [Nat.cast_sum,Nat.cast_sum,mul_sum]
      exact sum_congr rfl scalar
    have bonus : ρ * discount R s I = discount R s J := by
      unfold discount
      rw [← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity)]
      linarith only [congrArg (fun x => (R:ℝ)^6*x) rel]
    have delay : 1 ≤ J r * (ρ*w-y) := by
      linarith only [edge r hr,congrArg (fun x => x*w) (scalar r hr)]
    have h := mul_le_mul_of_nonneg_left delay (Nat.cast_nonneg (α := ℝ) s.card)
    have d : 0 ≤ ρ*w-y := nonneg_of_mul_nonneg_right
      (show 0 ≤ (J r:ℝ)*(ρ*w-y) by linarith) (jp r hr)
    linarith only [h,mul_le_mul_of_nonneg_right hz d,
      congrArg (fun x => x*z) bonus]
  · push Not at eq
    obtain ⟨i,hi,neq⟩ := eq
    have gap : I k * (∑ i ∈ s, J i) < J k * (∑ i ∈ s, I i) := by
      rw [mul_sum,mul_sum]
      exact sum_lt_sum cross ⟨i,hi,(cross i hi).lt_of_ne neq⟩
    have cost : y ≤ ρ*w := by
      apply le_of_mul_le_mul_left _ (jp k hk)
      have rel : ρ * J k = (I k : ℝ) := div_mul_cancel₀ _ (jp k hk).ne'
      linarith only [edge k hk,congrArg (fun x => x*w) rel]
    have bonus : (s.card : ℝ) + ρ*z*discount R s I ≤ z*discount R s J :=
      rankGap (rj k hk).1 pb (rj k hk).2 nr ca cb one gap
    linarith only [bonus,mul_le_mul_of_nonneg_left cost posZ]


private def allowance (R : ℕ) : ℝ := 2*(R:ℝ)^6 + R + 1

/-- The discount is bounded after summing the prices. The quadratic allowance
pays for splitting into proper subfamilies, not for individual time steps. -/
private def Joint (R : ℕ) (s : Finset ℕ) (I t : ℕ → ℕ) (w : ℝ) : Prop :=
  ∃ f, PrefixPrices s I 1 f ∧ (∃ i ∈ s, (s.card : ℝ)*I i ≤ ∑ k ∈ s, f k) ∧
    ∑ i ∈ s, (t i : ℝ) ≤ (∑ k ∈ s, f k)*(w-discount R s I) +
      allowance R * s.card^2

private lemma zeroPrice {w : ℝ} (hw : 0 ≤ w) :
    PrefixPrices s I w (fun _ => 0) := by
  intro i hi
  have eq : (s.filter (· ≤ i)).image (fun _ => (0:ℝ)) = {0} :=
    image_const (show (s.filter (· ≤ i)).Nonempty from
      ⟨i,mem_filter.mpr ⟨hi,le_rfl⟩⟩) _
  rw [eq,sum_singleton]
  exact ⟨le_rfl,mul_nonneg (by positivity) hw⟩

private lemma finishJoint {w : ℝ} {f : ℕ → ℝ}
    (ne : s.Nonempty) (nr : s.card ≤ R)
    (ri : ∀ i ∈ s, 0 < I i ∧ I i ≤ R) (hw : 0 ≤ w)
    (late : ∀ i ∈ s, (t i : ℝ) ≤ I i * w)
    (hf : PrefixPrices s I 1 f)
    (bill : ∑ i ∈ s, (t i : ℝ) ≤ (∑ k ∈ s, f k)*(w-discount R s I) +
      allowance R * s.card^2) : Joint R s I t w := by
  obtain ⟨i,hi,minI⟩ := exists_min_image s I ne
  rcases le_total ((s.card : ℝ)*I i) (∑ k ∈ s, f k) with good|bad
  · exact ⟨f,hf,⟨i,hi,good⟩,bill⟩
  have pc : PrefixPrices s I 1 (fun _ => I i) := by
    intro j hj
    have ne' : (s.filter (· ≤ j)).Nonempty := ⟨j,mem_filter.mpr ⟨hj,le_rfl⟩⟩
    simp only [image_const ne',sum_singleton,mul_one]
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast minI j hj⟩
  refine ⟨_,pc,⟨i,hi,by simp⟩,?_⟩
  simp only [sum_const,nsmul_eq_mul]
  by_cases big : discount R s I ≤ w
  · exact bill.trans (add_le_add_left (mul_le_mul_of_nonneg_right bad
      (sub_nonneg.mpr big)) _)
  have h := sum_le_sum late
  rw [← sum_mul,← Nat.cast_sum (f := I)] at h
  have pos : (0:ℝ) < ↑(∑ i ∈ s, I i) := by exact_mod_cast (totalBounds ne nr ri).1
  have small : (↑(∑ i ∈ s, I i) : ℝ) * w < (R:ℝ)^6 := by
    rw [mul_comm]
    exact (lt_div_iff₀ pos).mp (lt_of_not_ge big)
  have le := priceTotal pc
  simp only [sum_const,nsmul_eq_mul] at le
  have u := mul_le_mul_of_nonneg_right le (show 0 ≤ discount R s I by unfold discount; positivity)
  rw [show (↑(∑ i ∈ s, I i) : ℝ) * discount R s I = (R:ℝ)^6 from
    mul_div_cancel₀ _ pos.ne'] at u
  have one : (1:ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr ne
  have e : 2*(R:ℝ)^6 ≤ allowance R * s.card^2 := by
    apply le_trans _ (le_mul_of_one_le_right (by unfold allowance; positivity) (one_le_pow₀ one))
    unfold allowance
    linarith [(Nat.cast_nonneg (α := ℝ) R)]
  linarith only [small,h,u,e,mul_nonneg (show 0 ≤ (s.card:ℝ)*I i by positivity) hw]

private lemma rawJoint {w : ℝ} (hw : 0 ≤ w) (h : Joint R s I t w) :
    ∃ f, PrefixPrices s I w f ∧ ∑ i ∈ s, (t i : ℝ) ≤
      (∑ i ∈ s, f i) + allowance R * s.card^2 := by
  obtain ⟨f,hf,_,bill⟩ := h
  have nonneg : 0 ≤ ∑ i ∈ s, f i := sum_nonneg fun i hi => (hf i hi).1
  have loss : 0 ≤ discount R s I := by unfold discount; positivity
  refine ⟨fun i => w*f i,by simpa using hf.scale hw,?_⟩
  rw [← mul_sum]
  linarith only [bill,mul_nonneg nonneg loss]

private lemma absorb {w : ℝ} {f : ℕ → ℝ}
    (ne : s.Nonempty) (nr : s.card ≤ R) (hw : 0 < w)
    (ri : ∀ i ∈ s, 0 < I i ∧ I i ≤ R)
    (late : ∀ i ∈ s, (t i : ℝ) ≤ I i * w)
    (hf : PrefixPrices s I w f)
    (bill : ∑ i ∈ s, (t i : ℝ) ≤ (∑ i ∈ s, f i) +
      allowance R * ((s.card:ℝ)-1) * s.card + s.card) : Joint R s I t w := by
  let g i := w⁻¹*f i
  have hg : PrefixPrices s I 1 g := by simpa [g,hw.ne'] using hf.scale (inv_nonneg.mpr hw.le)
  apply finishJoint ne nr ri hw.le late hg
  have pos : (0:ℝ) < ↑(∑ i ∈ s, I i) := by exact_mod_cast (totalBounds ne nr ri).1
  have u := mul_le_mul_of_nonneg_right (priceTotal hg)
    (show 0 ≤ discount R s I by unfold discount; positivity)
  rw [show (↑(∑ i ∈ s, I i) : ℝ) * discount R s I = (R:ℝ)^6 from
    mul_div_cancel₀ _ pos.ne'] at u
  have eq : (∑ i ∈ s, g i)*w = ∑ i ∈ s, f i := by
    rw [sum_mul]
    exact sum_congr rfl (fun i _ => by unfold g; field_simp)
  have one : (1:ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr ne
  have extra : (R:ℝ)^6 + s.card ≤ allowance R * s.card := by
    apply le_trans _ (le_mul_of_one_le_right (by unfold allowance; positivity) one)
    unfold allowance
    linarith [show (s.card:ℝ) ≤ R by exact_mod_cast nr, show (0:ℝ) ≤ (R:ℝ)^6 by positivity]
  linarith only [bill,u,eq,extra]

private lemma zeroStep {w : ℝ} {a : ℕ} (ha : a ∈ s) (ta : t a = 0)
    (mono : MonotoneOn I (s : Set ℕ)) (nr : s.card ≤ R) (hw : 0 < w)
    (ri : ∀ i ∈ s, 0 < I i ∧ I i ≤ R)
    (late : ∀ i ∈ s, (t i : ℝ) ≤ I i * w)
    (ih : (s.erase a).Nonempty → Joint R (s.erase a) I t w) :
    Joint R s I t w := by
  obtain ⟨f,hf,bt⟩ : ∃ f, PrefixPrices (s.erase a) I w f ∧
      ∑ i ∈ s.erase a, (t i : ℝ) ≤ (∑ i ∈ s.erase a, f i) +
        allowance R * ((s.erase a).card:ℝ)^2 := by
    rcases (s.erase a).eq_empty_or_nonempty with em|ne
    · exact ⟨_,zeroPrice hw.le,by simp [em]⟩
    exact rawJoint hw.le (ih ne)
  let g i := if i = a then (0:ℝ) else f i
  have pg : PrefixPrices s I w g := by
    intro i hi
    constructor
    · by_cases eq : i = a
      · simp [g,eq]
      · simpa [g,eq] using (hf i (mem_erase.mpr ⟨eq,hi⟩)).1
    let U := ((s.erase a).filter (· ≤ i)).image f
    have sub : (s.filter (· ≤ i)).image g ⊆ insert 0 U := by
      intro x hx
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      obtain ⟨m,l⟩ := mem_filter.mp hk
      by_cases eq : k = a
      · simp [g,eq]
      simp only [g,ite_eq_right eq]
      exact mem_insert_of_mem (mem_image_of_mem f (mem_filter.mpr ⟨mem_erase.mpr ⟨eq,m⟩,l⟩))
    have step := sum_le_sum_of_subset_of_nonneg (f := id) sub (by
      intro x hx _
      rcases mem_insert.mp hx with rfl|m
      · exact le_rfl
      exact priceImage (fun r hr => (hf r (mem_filter.mp hr).1).1) m)
    have cut : ∑ y ∈ U, y ≤ I i*w := priceCut hf (i := i) (by positivity)
      (fun r hr l => mul_le_mul_of_nonneg_right
        (by exact_mod_cast mono (mem_of_mem_erase hr) hi l) hw.le)
    apply step.trans
    by_cases m : 0 ∈ U
    · simpa [insert_eq_of_mem m] using cut
    · simpa [sum_insert m] using cut
  apply absorb ⟨a,ha⟩ nr hw ri late pg
  have t0 := sum_erase_add s (fun i => (t i:ℝ)) ha
  have g0 := sum_erase_add s g ha
  have eq : ∑ i ∈ s.erase a, g i = ∑ i ∈ s.erase a, f i :=
    sum_congr rfl (fun i hi => by simp [g,(mem_erase.mp hi).1])
  rw [eq,show g a = 0 by simp [g],add_zero] at g0
  rw [ta,Nat.cast_zero,add_zero] at t0
  rw [← t0,← g0]
  have cp : 1 ≤ s.card := card_pos.mpr ⟨a,ha⟩
  rw [card_erase_of_mem ha,Nat.cast_sub cp,Nat.cast_one] at bt
  have one : (1:ℝ) ≤ s.card := by exact_mod_cast cp
  have z : 0 ≤ allowance R := by unfold allowance; positivity
  linarith only [bt,mul_nonneg z (sub_nonneg.mpr one),one]

private lemma jointStep {q d : ℕ → ℕ}
    (hc : 1 < C) (hm : 0 < M) (hp : p.Prime) (ne : s.Nonempty) (nr : s.card ≤ R)
    (ri : ∀ i ∈ s, 0 < I i ∧ I i ≤ R)
    (src : ∀ i ∈ s, d i ∣ M ∧ 1 + logb C (d i) ≤ I i * logb C p ∧
      q i ∈ (d i).primeFactors)
    (nest : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → d i ∣ d j)
    (late : ∀ i ∈ s, (t i : ℝ) ≤ I i * logb C p)
    (positive : ∀ i ∈ s, 0 < t i)
    (cap : ∀ a ∈ M.primeFactors, M.factorization a ≤ R)
    (children : ∀ a ∈ s.image q, Joint R (s.filter (fun i => q i = a))
      (fun i => (d i).factorization a) (fun i => t i - 1) (logb C a)) :
    Joint R s I t (logb C p) := by
  have pw := logb_pos hc (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  let F (a : ℕ) := s.filter (fun i => q i = a)
  have hd (i) (hi : i ∈ s) := Nat.pos_of_dvd_of_pos (src i hi).1 hm
  have prime (a) (ha : a ∈ s.image q) : Nat.Prime a := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact Nat.prime_of_mem_primeFactors (src i hi).2.2
  have wp (a) (ha : a ∈ s.image q) : 0 < logb C a :=
    logb_pos hc (by exact_mod_cast (prime a ha).one_lt)
  have shift : ∑ i ∈ s, (t i : ℝ) = (∑ i ∈ s, (↑(t i - 1 : ℕ) : ℝ)) + s.card := by
    rw [show (s.card:ℝ) = ∑ _i ∈ s, (1:ℝ) by simp,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [Nat.cast_sub (positive i hi),Nat.cast_one]; ring
  by_cases same : ∃ a ∈ s.image q, F a = s
  · obtain ⟨a,ha,eq⟩ := same
    have mem (i) (hi : i ∈ s) : a ∈ (d i).primeFactors := by
      have h := (mem_filter.mp (show i ∈ F a by rw [eq]; exact hi)).2
      rw [← h]
      exact (src i hi).2.2
    have rg (i) (hi : i ∈ s) : 0 < (d i).factorization a ∧ (d i).factorization a ≤ R := by
      have dv := (Nat.mem_primeFactors.mp (mem i hi)).2.1
      exact ⟨(prime a ha).factorization_pos_of_dvd (hd i hi).ne' dv,
        ((Nat.factorization_le_iff_dvd (hd i hi).ne' hm.ne').mpr (src i hi).1 a).trans
          (cap a (Nat.mem_primeFactors.mpr ⟨prime a ha,dv.trans (src i hi).1,hm.ne'⟩))⟩
    have edge (i) (hi : i ∈ s) :
        1 + (d i).factorization a * logb C a ≤ I i * logb C p := by
      have l := (src i hi).2.1
      rw [← logFactorSum C (hd i hi)] at l
      apply le_trans _ l
      exact add_le_add le_rfl (single_le_sum
        (f := fun r => ((d i).factorization r : ℝ)*logb C r)
        (fun r hr => mul_nonneg (Nat.cast_nonneg _) (logb_nonneg hc
          (by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).pos))) (mem i hi))
    have child := children a ha
    rw [show s.filter (fun i => q i = a) = s from eq] at child
    obtain ⟨f,hf,base,bill⟩ := child
    obtain ⟨g,hg,x⟩ := transfer ne nr ri rg edge hf base
    apply finishJoint ne nr ri pw.le late hg
    rw [shift]
    linarith only [bill,x]
  push Not at same
  have parts (a) (ha : a ∈ s.image q) := rawJoint (wp a ha).le (children a ha)
  choose! f hf cost using parts
  let g i := f (q i) i
  have ge (a) (i) (hi : i ∈ F a) : g i = f a i := by
    unfold g
    rw [(mem_filter.mp hi).2]
  have mg : PrefixPrices s I (logb C p) g := by
    apply mergeTriggerPrices hc hm src nest
    intro a ha i hi
    have eq : ((F a).filter (· ≤ i)).image g =
        ((F a).filter (· ≤ i)).image (f a) :=
      image_congr fun r hr => ge a r (mem_filter.mp hr).1
    change 0 ≤ g i ∧ ∑ y ∈ ((F a).filter (· ≤ i)).image g, y ≤ _
    rw [eq,ge a i hi]
    exact hf a ha i hi
  apply absorb ne nr pw ri late mg
  have cover : ∀ i ∈ s, q i ∈ s.image q := fun i hi => mem_image_of_mem _ hi
  have sub (a) (ha : a ∈ s.image q) : (F a).card < s.card :=
    card_lt_card ⟨filter_subset _ _,fun incl => same a ha (Subset.antisymm (filter_subset _ _) incl)⟩
  have bound (a) (ha : a ∈ s.image q) :
      ∑ i ∈ F a, (↑(t i - 1 : ℕ) : ℝ) ≤ (∑ i ∈ F a, g i) +
        allowance R * ((s.card:ℝ)-1) * (F a).card := by
    rw [sum_congr rfl (ge a)]
    apply (cost a ha).trans
    have le : ((F a).card:ℝ) + 1 ≤ s.card := by exact_mod_cast sub a ha
    have v := mul_le_mul_of_nonneg_left (show ((F a).card:ℝ) ≤ s.card-1 by linarith)
      (show 0 ≤ allowance R * ((F a).card : ℝ) by unfold allowance; positivity)
    change _ + allowance R * ((F a).card:ℝ)^2 ≤ _
    linarith only [v]
  have tot := sum_le_sum bound
  have cnt : ∑ a ∈ s.image q, ((F a).card:ℝ) = s.card := by
    simpa [F] using sum_fiberwise_of_maps_to cover (fun _ => (1:ℝ))
  rw [sum_add_distrib,← mul_sum,cnt] at tot
  rw [shift,← sum_fiberwise_of_maps_to cover (fun i => (↑(t i - 1 : ℕ) : ℝ)),
    ← sum_fiberwise_of_maps_to cover g]
  exact add_le_add tot le_rfl

/-- Induct on a common strict upper bound for elapsed time plus the number of
positions. Dropping a zero or following a witness both decrease this bound. -/
private theorem jointAux (pos : ∀ m > 0, 0 < D m) (hc : 1 < C) (tr : LogTriggers C D)
    (hm : 0 < M) (sup : M ∣ D M) (cap : ∀ a ∈ M.primeFactors, M.factorization a ≤ R)
    (T : ℕ) (hp : p.Prime) (ne : s.Nonempty) (nr : s.card ≤ R)
    (mono : MonotoneOn I (s : Set ℕ))
    (hit : ∀ i ∈ s, 0 < I i ∧ p^(I i) ∣ M)
    (miss : ∀ i ∈ s, ¬ p^(I i) ∣ orbit D 1 (t i))
    (lt : ∀ i ∈ s, t i + s.card < T) : Joint R s I t (logb C p) := by
  induction T generalizing p s I t with
  | zero =>
    obtain ⟨i,hi⟩ := ne
    exact False.elim (Nat.not_lt_zero _ (lt i hi))
  | succ T ih =>
    have pw := logb_pos hc (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
    have ri (i) (hi : i ∈ s) : 0 < I i ∧ I i ≤ R := by
      obtain ⟨l,d⟩ := hit i hi
      exact ⟨l,((hp.pow_dvd_iff_le_factorization hm.ne').mp d).trans
        (cap p (Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p l.ne').trans d,hm.ne'⟩))⟩
    have late (i) (hi : i ∈ s) : (t i : ℝ) ≤ I i * logb C p := by
      simpa only [Nat.cast_pow,logb_pow] using
        logLate pos hc tr hm sup (hit i hi).2 (miss i hi)
    by_cases z : ∃ i ∈ s, t i = 0
    · obtain ⟨a,ha,h0⟩ := z
      apply zeroStep ha h0 mono nr pw ri late
      intro hn
      have sub := erase_subset a s
      apply ih hp hn ((card_le_card sub).trans nr)
        (mono.mono sub) (fun i hi => hit i (sub hi)) (fun i hi => miss i (sub hi))
      intro i hi
      have := lt i (sub hi)
      have := card_lt_card (erase_ssubset ha)
      omega
    push Not at z
    have pre (i) (hi : i ∈ s) : ¬ p^(I i) ∣ orbit D 1 (t i - 1 + 1) := by
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (z i hi))]
      exact miss i hi
    obtain ⟨d,q,src,nest⟩ := triggerSources (t := fun i => t i - 1) pos tr hp hm mono
      (fun i hi => ⟨(hit i hi).1,(hit i hi).2.trans sup⟩) pre
    apply jointStep (d := d) (q := q) hc hm hp ne nr ri
      (fun i hi => ⟨(src i hi).1,(src i hi).2.1,(src i hi).2.2.1⟩) nest late
      (fun i hi => Nat.pos_of_ne_zero (z i hi)) cap
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    let u := s.filter (fun i => q i = q r)
    have sub : u ⊆ s := filter_subset _ _
    have hd (i) (hi : i ∈ u) := Nat.pos_of_dvd_of_pos (src i (sub hi)).1 hm
    have pr := Nat.prime_of_mem_primeFactors (src r hr).2.2.1
    apply ih pr (show u.Nonempty from ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩) ((card_le_card sub).trans nr)
    · intro i hi j hj le
      exact (Nat.factorization_le_iff_dvd (hd i hi).ne' (hd j hj).ne').mpr
        (nest i (sub hi) j (sub hj) le) _
    · intro i hi
      have m := src i (sub hi)
      have mem : q r ∈ (d i).primeFactors := (mem_filter.mp hi).2 ▸ m.2.2.1
      exact ⟨pr.factorization_pos_of_dvd (hd i hi).ne' (Nat.mem_primeFactors.mp mem).2.1,
        (Nat.ordProj_dvd _ _).trans m.1⟩
    · intro i hi
      have no := (src i (sub hi)).2.2.2
      rw [(mem_filter.mp hi).2] at no
      exact no
    · intro i hi
      have := lt i (sub hi)
      have := z i (sub hi)
      have := card_le_card sub
      change t i - 1 + u.card < T
      omega

/-- An explicit uniform loss, independent of the horizon and trigger ratio. -/
def jointError (R : ℕ) : ℝ := (2*(R:ℝ)^6 + R + 1)*R^2

/-- t i counts elapsed rounds while the (i+1)-st layer is still absent.
Several layers may have equal times. -/
theorem jointTime (pos : ∀ m > 0, 0 < D m) (hc : 1 < C) (tr : LogTriggers C D)
    (hm : 0 < M) (sup : M ∣ D M) (cap : ∀ a ∈ M.primeFactors, M.factorization a ≤ R)
    (hp : p.Prime) {e : ℕ} (hit : p^e ∣ M)
    (miss : ∀ i ∈ range e, ¬ p^(i+1) ∣ orbit D 1 (t i)) :
    ∑ i ∈ range e, (t i : ℝ) ≤ (↑((e+1)^2 / 4 : ℕ) : ℝ)*logb C p + jointError R := by
  by_cases z : e = 0
  · subst e
    simp [jointError]
    positivity
  have er := ((hp.pow_dvd_iff_le_factorization hm.ne').mp hit).trans
    (cap p (Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p z).trans hit,hm.ne'⟩))
  have ne : (range e).Nonempty := ⟨0,mem_range.mpr (Nat.pos_of_ne_zero z)⟩
  obtain ⟨a,_,maximal⟩ := exists_max_image (range e) t ne
  obtain ⟨f,hf,_,bill⟩ := jointAux (I := fun i => i+1) pos hc tr hm sup cap
    (t a+e+1) hp ne (by simpa using er) (fun _ _ _ _ le => Nat.succ_le_succ le)
    (fun i hi => ⟨Nat.succ_pos i,(pow_dvd_pow p (mem_range.mp hi)).trans hit⟩) miss
    (fun i hi => by rw [card_range]; have := maximal i hi; omega)
  rw [card_range] at bill
  apply bill.trans
  apply add_le_add
  · have u : 0 ≤ discount R (range e) (fun i => i+1) := by unfold discount; positivity
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ u)
      (sum_nonneg (fun i hi => (hf i hi).1))).trans
      (mul_le_mul_of_nonneg_right (sharpPrefixBound hf) (logb_pos hc
        (by exact_mod_cast hp.one_lt)).le)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg e)
      (show (e:ℝ) ≤ R by exact_mod_cast er) 2) (by unfold allowance; positivity)

#print axioms jointTime

private lemma ratioStep (e : ℕ) (he : 0 < e) :
    (e+1) * ((e+1)^2 / 4) ≤ e * ((e+2)^2 / 4) := by
  obtain ⟨r,hr⟩ : ∃ r, e = 2*r ∨ e = 2*r+1 := ⟨e/2,by omega⟩
  have even (n : ℕ) : (2*n)^2/4 = n^2 := by
    apply Nat.div_eq_of_lt_le <;> nlinarith
  have odd (n : ℕ) : (2*n+1)^2/4 = n*(n+1) := by
    apply Nat.div_eq_of_lt_le <;> nlinarith
  rcases hr with rfl|rfl
  · rw [odd,show 2*r+2 = 2*(r+1) by omega,even]
    nlinarith
  · rw [show 2*r+1+1 = 2*(r+1) by omega,show 2*r+1+2 = 2*(r+1)+1 by omega,even,odd]
    nlinarith

private lemma ratioMono {e : ℕ} (he : 0 < e) (le : e ≤ R) :
    R * ((e+1)^2 / 4) ≤ e * ((R+1)^2 / 4) := by
  induction le with
  | refl => exact le_rfl
  | @step r h ih =>
    apply le_of_mul_le_mul_left _ (he.trans_le h)
    calc
      _ = (r+1) * (r * ((e+1)^2 / 4)) := by rw [Nat.succ_eq_add_one, mul_left_comm]
      _ ≤ (r+1) * (e * ((r+1)^2 / 4)) := Nat.mul_le_mul_left _ ih
      _ = e * ((r+1) * ((r+1)^2 / 4)) := mul_left_comm _ _ _
      _ ≤ e * (r * ((r+2)^2 / 4)) := Nat.mul_le_mul_left _ (ratioStep r (he.trans_le h))
      _ = _ := mul_left_comm _ _ _

private lemma logSupported (pos : ∀ m > 0, 0 < D m) (tr : LogTriggers C D) (k : ℕ) :
    orbit D 1 k ∣ D (orbit D 1 k) := by
  induction k with
  | zero => exact one_dvd _
  | succ k ih =>
    have step : orbit D 1 k ∣ orbit D 1 (k+1) := Nat.dvd_lcm_left _ _
    have mono : D (orbit D 1 k) ∣ D (orbit D 1 (k+1)) := by
      apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
      intro p e hp hit
      by_cases z : e = 0
      · simp [z]
      obtain ⟨a,d,_,force⟩ := tr _ (orbitPos pos (by decide : 0 < 1) k)
        p e hp (Nat.pos_of_ne_zero z) hit
      exact force _ (orbitPos pos (by decide) _) (d.trans step)
    exact Nat.lcm_dvd (ih.trans mono) mono

private lemma eventCharge {k : ℕ} {v : ℕ → ℕ} (hv : Monotone v) (v0 : v 0 = 0)
    {K A : ℝ} (hk : 0 ≤ K) (ha : 0 ≤ A)
    (price : ∀ t : ℕ → ℕ, (∀ i ∈ range (v k), v (t i) ≤ i) →
      ∑ i ∈ range (v k), (t i:ℝ) ≤ A + K) :
    ∑ i ∈ range k, (if v i < v (i+1) then max 0 ((i:ℝ)-K) else 0) ≤ A := by
  let s := (range k).filter (fun i => v i < v (i+1) ∧ K < (i:ℝ))
  have eq : (∑ i ∈ range k, (if v i < v (i+1) then max 0 ((i:ℝ)-K) else 0)) =
      ∑ i ∈ s, ((i:ℝ)-K) := by
    unfold s
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : v i < v (i+1)
    · by_cases l : K < (i:ℝ)
      · simp [h,l,max_eq_right (sub_nonneg.mpr l.le)]
      · simp [h,l,max_eq_left (sub_nonpos.mpr (le_of_not_gt l))]
    · simp [h]
  rw [eq]
  rcases s.eq_empty_or_nonempty with em|ne
  · simpa [em] using ha
  have sub : s.image v ⊆ range (v k) := by
    intro a m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    obtain ⟨l,b,_⟩ := mem_filter.mp hi
    exact mem_range.mpr (b.trans_le (hv (mem_range.mp l)))
  have inj : Set.InjOn v s := by
    apply StrictMonoOn.injOn
    intro i hi j _ lt
    exact (mem_filter.mp hi).2.1.trans_le (hv lt)
  let t := Function.invFunOn v (↑s : Set ℕ)
  have ti : ∀ i ∈ s, t (v i) = i := fun i hi => inj.leftInvOn_invFunOn hi
  let u i := if i ∈ s.image v then t i else 0
  have bill := price u (by
    intro a _
    unfold u
    split
    next h =>
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      rw [ti i hi]
    next => rw [v0]; exact Nat.zero_le _)
  have h := (sum_le_sum_of_subset_of_nonneg (f := fun i => (u i:ℝ)) sub
    (fun _ _ _ => Nat.cast_nonneg _)).trans bill
  rw [sum_image inj] at h
  have e : ∑ i ∈ s, (u (v i):ℝ) = ∑ i ∈ s, (i:ℝ) := by
    exact sum_congr rfl (fun i hi => by simp only [u,ite_eq_left (mem_image_of_mem v hi),ti i hi])
  rw [e] at h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  have one : (1:ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr ne
  linarith only [h,mul_le_mul_of_nonneg_right one hk]

/-- Finite lower bound for every R, sharp in the sufficient-branching regime.
The width counts distinct primes, not newly traversed layers. -/
theorem jointGrowth (pos : ∀ m > 0, 0 < D m) (hc : 1 < C) (tr : LogTriggers C D)
    (k B : ℕ) (width : ∀ t < k, B ≤ branches (orbit D 1 t) (orbit D 1 (t+1)))
    (cap : ∀ p ∈ (orbit D 1 k).primeFactors, (orbit D 1 k).factorization p ≤ R) :
    (R:ℝ) * B * ((k:ℝ)*(k-1)/2 - k*jointError R) ≤
      (↑((R+1)^2 / 4 : ℕ) : ℝ) * logb C (orbit D 1 k) := by
  let x := orbit D 1
  let v (p t : ℕ) := (x t).factorization p
  let score (i : ℕ) := max 0 ((i:ℝ) - jointError R)
  let pay (p i : ℕ) := if v p i < v p (i+1) then score i else 0
  let F (e : ℕ) := (↑((e+1)^2 / 4 : ℕ) : ℝ)
  have hx : ∀ i, 0 < x i := orbitPos pos (by decide)
  have below (i j : ℕ) (l : i ≤ j) : x i ∣ x j := by
    induction l with
    | refl => exact dvd_rfl
    | step _ ih => exact ih.trans (Nat.dvd_lcm_left _ _)
  have mono (p) : Monotone (v p) := fun i j l =>
    (Nat.factorization_le_iff_dvd (hx i).ne' (hx j).ne').mpr (below i j l) p
  have per (p) (mem : p ∈ (x k).primeFactors) :
      (R:ℝ) * (∑ i ∈ range k, pay p i) ≤ F R * (v p k * logb C p) := by
    obtain ⟨hp,d,m⟩ := Nat.mem_primeFactors.mp mem
    have pw := logb_pos hc (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
    have h : ∑ i ∈ range k, pay p i ≤ F (v p k) * logb C p := by
      apply eventCharge (v := v p) (K := jointError R) (mono p)
        (by simp [v,x,orbit]) (by unfold jointError; positivity) (by unfold F; positivity)
      intro t absent
      exact jointTime pos hc tr (hx k) (logSupported pos tr k) cap hp (Nat.ordProj_dvd _ _)
        (fun i hi hit => Nat.not_succ_le_self i
          (((hp.pow_dvd_iff_le_factorization (hx (t i)).ne').mp hit).trans (absent i hi)))
    have rat : (R:ℝ) * F (v p k) ≤ v p k * F R := by
      unfold F
      exact_mod_cast ratioMono (hp.factorization_pos_of_dvd m d) (cap p mem)
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) R),
      mul_le_mul_of_nonneg_right rat pw.le]
  have row (i) (hi : i ∈ range k) :
      (B:ℝ)*((i:ℝ)-jointError R) ≤ ∑ p ∈ (x k).primeFactors, pay p i := by
    have l : (B:ℝ) ≤ (branches (x i) (x (i+1)) : ℝ) := by
      exact_mod_cast width i (mem_range.mp hi)
    apply le_trans (mul_le_mul_of_nonneg_left (le_max_right 0 _) (Nat.cast_nonneg B))
    apply le_trans (mul_le_mul_of_nonneg_right l (le_max_left 0 _))
    rw [branches_eq_sum (hx k) (below (i+1) k (mem_range.mp hi)), Nat.cast_sum, sum_mul]
    apply sum_le_sum
    intro p _
    by_cases hit : (x i).factorization p < (x (i+1)).factorization p <;>
      simp [pay,score,v,hit]
  have tri : ∑ i ∈ range k, (i:ℝ) = (k:ℝ)*(k-1)/2 := by
    clear width cap per row
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  have main := sum_le_sum row
  rw [← mul_sum, sum_sub_distrib,tri,sum_const,card_range,nsmul_eq_mul,sum_comm] at main
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left main (Nat.cast_nonneg (α := ℝ) R)).trans
  rw [mul_sum,← logFactorSum C (hx k),mul_sum]
  exact sum_le_sum per

#print axioms jointGrowth

/-- Uniform asymptotic lower bound. The horizon can be chosen before the rule,
so this also applies to a different optimizing rule at each horizon. -/
theorem jointGrowthEventually (R B : ℕ) (hr : 0 < R) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ (C : ℝ) (D : ℕ → ℕ), 1 < C → (∀ m > 0, 0 < D m) →
      LogTriggers C D →
      (∀ t < k, B ≤ branches (orbit D 1 t) (orbit D 1 (t+1))) →
      (∀ p ∈ (orbit D 1 k).primeFactors, (orbit D 1 k).factorization p ≤ R) →
      (R:ℝ)*B / (2 * (↑((R+1)^2 / 4 : ℕ) : ℝ)) - ε ≤
        logb C (orbit D 1 k) / (k:ℝ)^2 := by
  let F := (↑((R+1)^2 / 4 : ℕ) : ℝ)
  have hf : 0 < F := by
    have h : 1 ≤ (R+1)^2 / 4 := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
      (by nlinarith)
    unfold F
    exact_mod_cast (show 0 < (R+1)^2 / 4 from h)
  obtain ⟨N,hN⟩ := exists_nat_gt ((R:ℝ)*B*(1/2+jointError R)/(F*ε))
  refine ⟨N+1,?_⟩
  intro k hk C D hc pos tr width cap
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have lt := hN.trans (show (N:ℝ) < k by exact_mod_cast hk)
  have small := mul_le_mul_of_nonneg_right ((div_lt_iff₀ (mul_pos hf he)).mp lt).le kp.le
  have low := jointGrowth pos hc tr k B width cap
  change (R:ℝ)*B / (2*F) - ε ≤ _
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (k:ℝ)^2)).mpr
  apply le_of_mul_le_mul_left _ hf
  have eq : F * ((R:ℝ)*B / (2*F)) = (R:ℝ)*B / 2 := by field_simp
  change _ ≤ F * logb C (orbit D 1 k) at low
  linarith only [low, small, congrArg (fun x => x*(k:ℝ)^2) eq]

#print axioms ScaledTriggers.logarithmic
#print axioms LogTriggers.of_real
#print axioms jointGrowthEventually
end
end DivisorDynamics
