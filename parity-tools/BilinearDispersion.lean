/-
  parity-tools/BilinearDispersion.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry).

  Core formalization toolkit for parity-barrier research:
  1. Exact integer Cauchy-Schwarz inequality over finite lists (`cauchy_schwarz_list`).
  2. Universal Bilinear Dispersion identity & bound (`bilinear_dispersion_bound`):
     separates any bilinear sum ∑_{m} α(m) ∑_{k} β(k) W(m, k) into
     ‖α‖₂² * (Diagonal + Off-Diagonal), ready to plug into any off-diagonal cancellation bound.
  3. Exact integer Farkas Dual Barrier Certificate Verifier (`farkas_barrier_no_nonneg_comb`):
     proves that if ⟨y, A_i⟩ ≤ 0 for all adversary/basis rows A_i and ⟨y, b⟩ > 0,
     then target b cannot be expressed as a nonnegative linear combination of A_i.
  4. Conditional Parity-Closure Interface (`goldbach_closure_of_sieve_and_dispersion`):
     reduces R > 0 to a 1+2 lower bound L, semiprime upper bound U, and dispersion error E
     with U + E < L.
-/

namespace ParityTools

/-- Exact integer inner product of two lists (truncated to shorter length). -/
def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

/-- Sum of an integer-valued function over a finite list. -/
def sumList {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun x acc => f x + acc) 0

theorem sumList_nil {α : Type} (f : α → Int) : sumList ([] : List α) f = 0 := rfl

theorem sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumList (x :: xs) f = f x + sumList xs f := rfl

theorem sumList_zero {α : Type} (l : List α) : sumList l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp only [sumList_cons, ih]; omega

theorem sumList_add {α : Type} (l : List α) (f g : α → Int) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList_cons, ih]
    omega

theorem sumList_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumList l (fun x => c * f x) = c * sumList l f := by
  induction l with
  | nil => simp [sumList_nil]
  | cons x xs ih =>
    simp only [sumList_cons, ih, Int.mul_add]

theorem sumList_mul_right {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumList l (fun x => f x * c) = sumList l f * c := by
  induction l with
  | nil => simp [sumList_nil]
  | cons x xs ih =>
    simp only [sumList_cons, ih, Int.add_mul]

theorem sumList_nonneg {α : Type} (l : List α) (f : α → Int)
    (hf : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumList l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumList_cons]
    have hx : 0 ≤ f x := hf x (List.mem_cons_self ..)
    have hxs : 0 ≤ sumList xs f := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    omega

theorem sumList_nonpos {α : Type} (l : List α) (f : α → Int)
    (hf : ∀ x ∈ l, f x ≤ 0) : sumList l f ≤ 0 := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumList_cons]
    have hx : f x ≤ 0 := hf x (List.mem_cons_self ..)
    have hxs : sumList xs f ≤ 0 := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    omega

theorem sumList_le_sumList {α : Type} (l : List α) (f g : α → Int)
    (hfg : ∀ x ∈ l, f x ≤ g x) : sumList l f ≤ sumList l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumList_cons]
    have hx : f x ≤ g x := hfg x (List.mem_cons_self ..)
    have hxs : sumList xs f ≤ sumList xs g :=
      ih (fun y hy => hfg y (List.mem_cons_of_mem _ hy))
    omega

theorem sumList_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumList_comm {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    sumList la (fun a => sumList lb (fun b => f a b)) =
    sumList lb (fun b => sumList la (fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [sumList_nil]
    induction lb with
    | nil => rfl
    | cons b bs ihb =>
      simp only [sumList_cons, ← ihb]
      omega
  | cons a as iha =>
    simp only [sumList_cons, iha, ← sumList_add]

/-! ### 1. Exact Integer Cauchy-Schwarz Inequality -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    have eq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

/-- Lagrange's identity for lists (doubled form, exact over `Int`). -/
theorem lagrange_identity {α : Type} (l : List α) (a b : α → Int) :
    2 * (sumList l (fun x => a x * a x) * sumList l (fun x => b x * b x) -
         sumList l (fun x => a x * b x) * sumList l (fun x => a x * b x)) =
    sumList l (fun x => sumList l (fun y =>
      (a x * b y - a y * b x) * (a x * b y - a y * b x))) := by
  have h1 : sumList l (fun x => sumList l (fun y =>
      (a x * b y - a y * b x) * (a x * b y - a y * b x))) =
      sumList l (fun x => sumList l (fun y =>
        (a x * a x) * (b y * b y) + (a y * a y) * (b x * b x) +
        (-(2 * ((a x * b x) * (a y * b y)))))) := by
    congr 1
    funext x
    congr 1
    funext y
    have : (a x * b y - a y * b x) * (a x * b y - a y * b x) =
        (a x * a x) * (b y * b y) + (a y * a y) * (b x * b x) +
        -(2 * ((a x * b x) * (a y * b y))) := by
      grind
    exact this
  rw [h1]
  have hsplit : ∀ (f g h : α → α → Int),
      sumList l (fun x => sumList l (fun y => f x y + g x y + h x y)) =
      sumList l (fun x => sumList l (fun y => f x y)) +
      sumList l (fun x => sumList l (fun y => g x y)) +
      sumList l (fun x => sumList l (fun y => h x y)) := by
    intro f g h
    simp only [sumList_add]
  rw [hsplit]
  have t1 : sumList l (fun x => sumList l (fun y => (a x * a x) * (b y * b y))) =
      sumList l (fun x => a x * a x) * sumList l (fun y => b y * b y) := by
    simp only [sumList_mul_left, sumList_mul_right]
  have t2 : sumList l (fun x => sumList l (fun y => (a y * a y) * (b x * b x))) =
      sumList l (fun x => a x * a x) * sumList l (fun y => b y * b y) := by
    rw [sumList_comm]
    simp only [sumList_mul_left, sumList_mul_right]
  have t3 : sumList l (fun x => sumList l (fun y => -(2 * ((a x * b x) * (a y * b y))))) =
      -(2 * (sumList l (fun x => a x * b x) * sumList l (fun y => a y * b y))) := by
    have hneg : ∀ (m : List α) (f : α → Int), sumList m (fun x => -f x) = -sumList m f := by
      intro m f
      induction m with
      | nil => rfl
      | cons z zs ih => simp only [sumList_cons, ih]; omega
    simp only [hneg, sumList_mul_left, sumList_mul_right]
  rw [t1, t2, t3]
  omega

/-- Exact integer Cauchy-Schwarz inequality over any finite list. -/
theorem cauchy_schwarz_list {α : Type} (l : List α) (a b : α → Int) :
    sumList l (fun x => a x * b x) * sumList l (fun x => a x * b x) ≤
    sumList l (fun x => a x * a x) * sumList l (fun x => b x * b x) := by
  have hlag := lagrange_identity l a b
  have hnonneg : 0 ≤ sumList l (fun x => sumList l (fun y =>
      (a x * b y - a y * b x) * (a x * b y - a y * b x))) :=
    sumList_nonneg l _ (fun x _ => sumList_nonneg l _ (fun y _ => int_sq_nonneg _))
  omega

/-! ### 2. Universal Bilinear Dispersion (Diagonal + Off-Diagonal Split) -/

private theorem sumList_ite_eq_of_not_mem {β : Type} [DecidableEq β]
    (l : List β) (k : β) (f : β → Int) (hnot : k ∉ l) :
    sumList l (fun y => if k = y then f y else 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList_cons]
    have hne : k ≠ x := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : k ∉ xs := fun h => hnot (List.mem_cons_of_mem _ h)
    simp only [ite_eq_right hne, ih hnot']
    omega

private theorem sumList_ite_eq_of_nodup {β : Type} [DecidableEq β]
    (l : List β) (hnodup : l.Nodup) (k : β) (hk : k ∈ l) (f : β → Int) :
    sumList l (fun y => if k = y then f y else 0) = f k := by
  induction l with
  | nil => cases hk
  | cons x xs ih =>
    simp only [sumList_cons]
    rw [List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hk with rfl | hmem
    · simp only [ite_true]
      rw [sumList_ite_eq_of_not_mem xs k f hnodup.1]
      omega
    · have hne : k ≠ x := fun h => hnodup.1 (h ▸ hmem)
      simp only [ite_eq_right hne, ih hnodup.2 hmem]
      omega

/-- Exact square expansion for duplicate-free lists into diagonal + off-diagonal. -/
theorem sumList_sq_nodup_split {β : Type} [DecidableEq β]
    (K : List β) (hK : K.Nodup) (g : β → Int) :
    sumList K g * sumList K g =
    sumList K (fun k => g k * g k) +
    sumList K (fun k1 => sumList K (fun k2 => if k1 = k2 then 0 else g k1 * g k2)) := by
  have hprod : sumList K g * sumList K g =
      sumList K (fun k1 => sumList K (fun k2 => g k1 * g k2)) := by
    simp only [sumList_mul_left, sumList_mul_right]
  rw [hprod]
  have hsum : sumList K (fun k1 => sumList K (fun k2 => g k1 * g k2)) =
      sumList K (fun k1 => sumList K (fun k2 => if k1 = k2 then g k1 * g k2 else 0)) +
      sumList K (fun k1 => sumList K (fun k2 => if k1 = k2 then 0 else g k1 * g k2)) := by
    rw [← sumList_add]
    congr 1
    funext k1
    rw [← sumList_add]
    congr 1
    funext k2
    split <;> omega
  rw [hsum]
  congr 1
  exact sumList_congr K _ _ (fun k1 hk1 => sumList_ite_eq_of_nodup K hK k1 hk1 (fun y => g k1 * g y))

/-- Universal Bilinear Dispersion Inequality (Diagonal + Off-Diagonal):
    For any bilinear form `S = ∑_{m ∈ M} α(m) ∑_{k ∈ K} β(k) W(m, k)` with `K.Nodup`,
    `S² ≤ (∑_{m ∈ M} α(m)²) * (Diagonal + OffDiagonal)` where:
    - `Diagonal = ∑_{k ∈ K} β(k)² ∑_{m ∈ M} W(m, k)²`,
    - `OffDiagonal = ∑_{k1 ∈ K} ∑_{k2 ∈ K, k1 ≠ k2} β(k1) β(k2) ∑_{m ∈ M} W(m, k1) W(m, k2)`. -/
theorem bilinear_dispersion_bound {α β : Type} [DecidableEq β]
    (M : List α) (K : List β) (hK : K.Nodup)
    (a : α → Int) (b : β → Int) (W : α → β → Int) :
    let S := sumList M (fun m => a m * sumList K (fun k => b k * W m k))
    let A2 := sumList M (fun m => a m * a m)
    let Diag := sumList K (fun k => b k * b k * sumList M (fun m => W m k * W m k))
    let OffDiag := sumList K (fun k1 => sumList K (fun k2 =>
      if k1 = k2 then 0 else b k1 * b k2 * sumList M (fun m => W m k1 * W m k2)))
    S * S ≤ A2 * (Diag + OffDiag) := by
  dsimp only
  have hcs := cauchy_schwarz_list M a (fun m => sumList K (fun k => b k * W m k))
  have hexp :
      sumList M (fun m => sumList K (fun k => b k * W m k) * sumList K (fun k => b k * W m k)) =
      sumList K (fun k => b k * b k * sumList M (fun m => W m k * W m k)) +
      sumList K (fun k1 => sumList K (fun k2 =>
        if k1 = k2 then 0 else b k1 * b k2 * sumList M (fun m => W m k1 * W m k2))) := by
    have hstep1 :
        sumList M (fun m => sumList K (fun k => b k * W m k) * sumList K (fun k => b k * W m k)) =
        sumList M (fun m => sumList K (fun k => (b k * W m k) * (b k * W m k))) +
        sumList M (fun m => sumList K (fun k1 => sumList K (fun k2 =>
          if k1 = k2 then 0 else (b k1 * W m k1) * (b k2 * W m k2)))) := by
      rw [← sumList_add]
      congr 1
      funext m
      exact sumList_sq_nodup_split K hK (fun k => b k * W m k)
    rw [hstep1]
    congr 1
    · rw [sumList_comm]
      congr 1
      funext k
      rw [← sumList_mul_left]
      congr 1
      funext m
      grind
    · rw [sumList_comm]
      congr 1
      funext k1
      rw [sumList_comm]
      congr 1
      funext k2
      split
      · exact sumList_zero M
      · rw [← sumList_mul_left]
        congr 1
        funext m
        grind
  rw [hexp] at hcs
  exact hcs

/-! ### 3. Exact Integer Farkas Dual Barrier Certificate Verifier -/

/-- Dot product linearity in the second argument (scalar multiplication). -/
theorem dot_map_mul (y row : List Int) (c : Int) :
    dot y (row.map (fun x => c * x)) = c * dot y row := by
  induction y generalizing row with
  | nil => simp [dot]
  | cons yh yt ih =>
    cases row with
    | nil => simp [dot]
    | cons rh rt =>
      simp only [List.map_cons, dot, ih, Int.mul_add]
      have h1 : yh * (c * rh) = c * (yh * rh) := by grind
      rw [h1]

/-- Vector addition of two lists (truncated to shorter length). -/
def vecAdd : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a + b) :: vecAdd as bs

theorem dot_vecAdd (y u v : List Int) (hu : u.length = y.length) (hv : v.length = y.length) :
    dot y (vecAdd u v) = dot y u + dot y v := by
  induction y generalizing u v with
  | nil => simp [dot]
  | cons yh yt ih =>
    cases u with
    | nil => simp at hu
    | cons uh ut =>
      cases v with
      | nil => simp at hv
      | cons vh vt =>
        simp only [List.length_cons, Nat.succ.injEq] at hu hv
        simp only [vecAdd, dot, ih ut vt hu hv, Int.mul_add]
        omega

/-- Weighted nonnegative linear combination of rows (all of length `d`). -/
def linComb (d : Nat) : List (Int × List Int) → List Int
  | [] => List.replicate d 0
  | (c, row) :: rest => vecAdd (row.map (fun x => c * x)) (linComb d rest)

theorem length_vecAdd (u v : List Int) : (vecAdd u v).length = min u.length v.length := by
  induction u generalizing v with
  | nil => simp [vecAdd]
  | cons uh ut ih =>
    cases v with
    | nil => simp [vecAdd]
    | cons vh vt =>
      simp only [vecAdd, List.length_cons, ih]
      omega

theorem length_linComb (d : Nat) (terms : List (Int × List Int))
    (hlen : ∀ t ∈ terms, t.2.length = d) : (linComb d terms).length = d := by
  induction terms with
  | nil => simp [linComb]
  | cons t ts ih =>
    simp only [linComb, length_vecAdd, List.length_map,
      hlen t (List.mem_cons_self ..),
      ih (fun u hu => hlen u (List.mem_cons_of_mem _ hu))]
    omega

theorem dot_replicate_zero (y : List Int) (d : Nat) :
    dot y (List.replicate d 0) = 0 := by
  induction y generalizing d with
  | nil => rfl
  | cons yh yt ih =>
    cases d with
    | zero => rfl
    | succ d' =>
      simp only [List.replicate_succ, dot, Int.mul_zero, ih]
      omega

/-- Exact Integer Farkas Dual Barrier Certificate Verifier:
    If `y` satisfies `⟨y, row⟩ ≤ 0` for every row in `terms`, every coefficient `c ≥ 0`,
    and `⟨y, target⟩ > 0`, then `target` CANNOT equal the nonnegative combination `linComb`. -/
theorem farkas_barrier_no_nonneg_comb (y target : List Int) (terms : List (Int × List Int))
    (hlen : ∀ t ∈ terms, t.2.length = y.length)
    (hnonneg : ∀ t ∈ terms, 0 ≤ t.1)
    (hdual : ∀ t ∈ terms, dot y t.2 ≤ 0)
    (htarget : 0 < dot y target) :
    linComb y.length terms ≠ target := by
  intro heq
  have hdot_le : ∀ (ts : List (Int × List Int)),
      (∀ t ∈ ts, t.2.length = y.length) →
      (∀ t ∈ ts, 0 ≤ t.1) →
      (∀ t ∈ ts, dot y t.2 ≤ 0) →
      dot y (linComb y.length ts) ≤ 0 := by
    intro ts
    induction ts with
    | nil =>
      intro _ _ _
      simp only [linComb, dot_replicate_zero]
      exact Int.le_refl 0
    | cons t ts ih =>
      intro hlen' hnonneg' hdual'
      simp only [linComb]
      have ht_len : (t.2.map (fun x => t.1 * x)).length = y.length := by
        simp [hlen' t (List.mem_cons_self ..)]
      have hts_len : (linComb y.length ts).length = y.length :=
        length_linComb y.length ts (fun u hu => hlen' u (List.mem_cons_of_mem _ hu))
      rw [dot_vecAdd y _ _ ht_len hts_len, dot_map_mul]
      have hc : 0 ≤ t.1 := hnonneg' t (List.mem_cons_self ..)
      have hd : dot y t.2 ≤ 0 := hdual' t (List.mem_cons_self ..)
      have hprod : t.1 * dot y t.2 ≤ 0 := by
        have h1 : 0 ≤ t.1 * (-dot y t.2) := Int.mul_nonneg hc (by omega)
        have h2 : t.1 * (-dot y t.2) = -(t.1 * dot y t.2) := Int.mul_neg t.1 (dot y t.2)
        omega
      have hrest : dot y (linComb y.length ts) ≤ 0 := ih
        (fun u hu => hlen' u (List.mem_cons_of_mem _ hu))
        (fun u hu => hnonneg' u (List.mem_cons_of_mem _ hu))
        (fun u hu => hdual' u (List.mem_cons_of_mem _ hu))
      omega
  have hle := hdot_le terms hlen hnonneg hdual
  rw [heq] at hle
  omega

/-! ### 4. Conditional Parity-Closure Reduction Interface (`if/` pattern) -/

/-- Abstract parity-closure bridge:
    Given a prime-pair count `R` and semiprime pollution `P2`,
    if a 1+2 sieve gives `R + P2 ≥ L`, an upper bound gives `P2 ≤ U + E`,
    and `U + E < L`, then `R > 0`. -/
theorem goldbach_closure_of_sieve_and_dispersion
    {R P2 L U E : Int}
    (h12 : L ≤ R + P2)
    (hP2 : P2 ≤ U + E)
    (hgap : U + E < L) :
    0 < R := by
  omega

/-! ### 5. Kernel-Checked Concrete Gate-1 Farkas Certificate Example -/

/-- Concrete certificate from `tools/farkas_cert.py` (N=30000 scaled x1000 features):
    proves `b_lambda` cannot lie in the nonnegative cone of `{RoughEven, Twist_q3, SmallBlind}`
    under the 4-feature projection `[L2, SelfRefl, ConePhaseRatio, HighBand IPR]`. -/
theorem gate1_probe_farkas_witness (c1 c2 c3 : Int)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) :
    linComb 4 [(c1, [1226, 3277, 194, 2319]),
               (c2, [510,    58, 427, 1755]),
               (c3, [127,  1220, 119, 2471])] ≠ [899, 3456, 493, 1446] := by
  apply farkas_barrier_no_nonneg_comb [-1, 1, 10, -3]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> rfl
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> (dsimp only; decide)
  · decide

end ParityTools

#print axioms ParityTools.cauchy_schwarz_list
#print axioms ParityTools.bilinear_dispersion_bound
#print axioms ParityTools.farkas_barrier_no_nonneg_comb
#print axioms ParityTools.gate1_probe_farkas_witness
