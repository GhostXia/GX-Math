/- Fixed-target implication paths. For Liouville, extend f to signed integers by
   f(-x) = -f(x), f(0) = 0. The first coefficient a is stored NEGATIVE so that
   b*t = N + a*r. 'ok' can impose squarefreeness and roughness on both summands.
   No existence of paths or analytic estimates is assumed unconditionally. -/
namespace ParityCycles

inductive Path (N : Int) (H : Nat) (f : Int → Int) (ok : Int → Int → Prop) :
    Int → Int → Int → Int → Nat → Int → Int → Prop where
  | stop (r s : Int) : Path N H f ok r s r s 0 1 1
  | step {a b r t v u A B : Int} {k : Nat}
      (ha : a < 0) (hb : 0 < b) (hr : 1 < r) (ht : 1 < t)
      (ca : a.natAbs ≤ H) (cb : b.natAbs ≤ H)
      (row : b*t = N + a*r) (allowed : ok (-a*r) (b*t))
      (tail : Path N H f ok t (f b) v u k A B) :
      Path N H f ok r (f a) v u (k+1) (a*A) (b*B)

variable {N r s t u A B : Int} {H k : Nat} {f : Int → Int} {ok : Int → Int → Prop}

theorem invariants (p : Path N H f ok r s t u k A B)
    (mul : ∀ x y, f (x*y) = f x * f y) :
    N ∣ B*t - A*r ∧ s * f B = u * f A ∧ 0 < B ∧
      A.natAbs ≤ H^k ∧ B.natAbs ≤ H^k := by
  induction p with
  | stop => simp
  | @step a b r t v u A B k ha hb hr ht ca cb row _ _ ih =>
    obtain ⟨⟨q, hq⟩, hs, hB, cA, cB⟩ := ih
    refine ⟨⟨b*q + A, ?_⟩, ?_, Int.mul_pos hb hB, ?_, ?_⟩
    · grind
    · rw [mul b B, mul a A]; grind
    · rw [Int.natAbs_mul, Nat.mul_comm, Nat.pow_succ]; exact Nat.mul_le_mul cA ca
    · rw [Int.natAbs_mul, Nat.mul_comm, Nat.pow_succ]; exact Nat.mul_le_mul cB cb

theorem flip_bound (p : Path N H f ok r s r (-s) k A B)
    (mul : ∀ x y, f (x*y) = f x * f y)
    (nz : ∀ x, 0 < x → f x ≠ 0) (hs : s ≠ 0)
    (cop : Nat.Coprime N.natAbs r.natAbs) :
    N.natAbs ∣ (B-A).natAbs ∧ 0 < (B-A).natAbs ∧
    N.natAbs ≤ (B-A).natAbs ∧ (B-A).natAbs ≤ 2 * H^k := by
  obtain ⟨hd, h, hB, cA, cB⟩ := invariants p mul
  rw [← Int.sub_mul, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul] at hd
  have d := cop.dvd_of_dvd_mul_right hd
  have ne : A ≠ B := by
    intro he
    rw [he, Int.neg_mul] at h
    exact Int.mul_ne_zero hs (nz B hB) (by omega)
  have pos : 0 < (B-A).natAbs := by omega
  exact ⟨d, pos, Nat.le_of_dvd pos d, by omega⟩

def Composite (x : Int) := ∃ d q : Int, 1 < d ∧ 1 < q ∧ x = d*q

-- Large cofactors occur only with coefficient 1, so they can all be set to +1.
def paint (N : Int) (f : Int → Int) (r : Int) := if 2*r < N then f r else 1

theorem propagate (p : Path N H f ok r s t u k A B)
    (mul : ∀ x y, f (x*y) = f x * f y) (neg : ∀ x, f (-x) = -f x)
    (sign : ∀ x, 0 < x → f x = 1 ∨ f x = -1)
    (avoid : ∀ x y, x + y = N → ok x y → Composite (max x y) →
      f x = -1 → f y ≠ -1)
    (start : paint N f r = s) : paint N f t = u := by
  induction p with
  | stop => exact start
  | @step a b r t v u A B k ha hb hr ht ca cb row allowed _ ih =>
    have one : f 1 = 1 := by
      have h := mul 1 1
      rw [Int.one_mul] at h
      rcases sign 1 (by decide) with e | e
      · exact e
      · rw [e] at h; contradiction
    have hxy : -a*r + b*t = N := by rw [Int.neg_mul]; omega
    have hx := Int.mul_pos (show 0 < -a by omega) (show 0 < r by omega)
    have hy := Int.mul_pos hb (show 0 < t by omega)
    unfold paint at start
    have small : 2*r < N := by
      by_cases h : 2*r < N
      · exact h
      rw [ite_eq_right h] at start
      have : a ≠ -1 := by intro e; rw [e, neg, one] at start; omega
      have := Int.mul_le_mul_of_nonneg_right (show 2 ≤ -a by omega) (show 0 ≤ r by omega)
      omega
    rw [ite_eq_left small] at start
    apply ih
    unfold paint
    split
    case isFalse h =>
      have e : b = 1 := by
        apply Classical.byContradiction
        intro hne
        have := Int.mul_le_mul_of_nonneg_right (show 2 ≤ b by omega) (show 0 ≤ t by omega)
        omega
      rw [e, one]
    case isTrue h =>
      have comp : Composite (max (-a*r) (b*t)) := by
        by_cases e : -a*r ≤ b*t
        · have : b ≠ 1 := by intro eb; rw [eb, Int.one_mul] at hxy e; omega
          exact ⟨b, t, by omega, ht, by omega⟩
        · have : -a ≠ 1 := by intro ea; rw [ea, Int.one_mul] at hxy e; omega
          exact ⟨-a, r, by omega, hr, by omega⟩
      have left : f (-a*r) = -1 := by
        rw [mul, neg, ← start]
        have := sign r (by omega)
        grind
      have right := avoid _ _ hxy allowed comp left
      rw [mul] at right
      have := sign b hb
      have := sign t (by omega)
      grind

theorem opposite_paths_force_composite_pair {l : Nat} {C D : Int}
    (p : Path N H f ok r 1 r (-1) k A B) (q : Path N H f ok r (-1) r 1 l C D)
    (hr : 0 < r) (mul : ∀ x y, f (x*y) = f x * f y) (neg : ∀ x, f (-x) = -f x)
    (sign : ∀ x, 0 < x → f x = 1 ∨ f x = -1) :
    ∃ x y, x + y = N ∧ ok x y ∧ Composite (max x y) ∧ f x = -1 ∧ f y = -1 := by
  apply Classical.byContradiction
  intro h
  have avoid x y he ho hc hx hy := h ⟨x, y, he, ho, hc, hx, hy⟩
  have root : paint N f r = 1 ∨ paint N f r = -1 := by
    unfold paint; split
    · exact sign r hr
    · exact .inl rfl
  rcases root with hp | hq
  · have := propagate p mul neg sign avoid hp; omega
  · have := propagate q mul neg sign avoid hq; omega

/- Integer slopes after clearing the common denominator L. -/
theorem quadratic_lift (x y i j a b L P d : Int)
    (linear : x*(i+a) + y*(j+b) = 0)
    (quadratic : x*i*a + y*j*b = 4*(x+y)*L*L) :
    x*(P+i*d)*(P+a*d) + y*(P+j*d)*(P+b*d) = (x+y)*(P*P+4*L*L*d*d) := by
  grind

#print axioms quadratic_lift
#print axioms flip_bound
#print axioms opposite_paths_force_composite_pair
end ParityCycles
