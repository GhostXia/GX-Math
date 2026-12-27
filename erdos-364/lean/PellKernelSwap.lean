import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify
import Mathlib.Tactic.IntervalCases

namespace PellKernelSwap

private theorem cancel {a b : ℕ} (ha : 0 < a) (h : IsSquare (a^2*b)) : IsSquare b := by
  obtain ⟨r, hr⟩ := h.exists_sq
  have hd : a^2 ∣ r^2 := ⟨b, hr.symm⟩
  obtain ⟨s, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  rw [mul_pow] at hr
  exact ⟨s, by rw [← sq]; exact Nat.eq_of_mul_eq_mul_left (by positivity) hr⟩

private theorem link {a b c : ℕ} (ha : 0 < a) (h : IsSquare (a*b))
    (g : IsSquare (a*c)) : IsSquare (b*c) := by
  apply cancel ha
  convert h.mul g using 1
  ring

private theorem descend {x y w : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (rel : w^2+x^2+y^2 = (x*y)^2+1) :
    ∃ z : ℕ, 1 ≤ z ∧ z+w = x*y ∧ z^2+x^2+y^2 = 2*x*y*z+1 := by
  have lt : w < x*y := by
    by_contra! g
    nlinarith [Nat.pow_le_pow_left g 2]
  let z := x*y-w
  have hz : 1 ≤ z := by unfold z; omega
  have ew : z+w = x*y := Nat.sub_add_cancel lt.le
  have mark : z^2+x^2+y^2 = 2*x*y*z+1 := by
    rw [← ew] at rel
    nlinarith [congrArg (fun t : ℕ => t*z) ew]
  exact ⟨z,hz,ew,mark⟩

def F (x : ℕ) := 2*(x+1)

/-- If the Pell discriminants of x and y have the same square class,
at most one nontrivial class occurs among 2(x+1) and 2(y+1). -/
theorem pellClasses (x y w : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (rel : w^2+x^2+y^2 = (x*y)^2+1) :
    IsSquare (F x) ∨ IsSquare (F y) ∨ IsSquare (F x * F y) := by
  by_cases h : x < y
  · have r := pellClasses y x w hy hx (by rw [mul_comm y]; linarith)
    rw [mul_comm (F y)] at r
    rcases r with i|i|i
    · exact .inr (.inl i)
    · exact .inl i
    · exact .inr (.inr i)
  by_cases hb : y = 1
  · subst y; exact .inr (.inl ⟨2, rfl⟩)
  obtain ⟨z,hz,ew,mark⟩ := descend (by omega) (by omega) rel
  have hz' : z < x := by
    by_contra! g
    have hy2 : 2 ≤ y := by omega
    have ge : x ≤ x*y := by nlinarith
    have hh : z+x ≤ 2*x*y := by rw [mul_assoc]; omega
    zify at hy2 h g hh mark
    have h2 : (y:ℤ)+1 < 2*(x:ℤ)^2 := by nlinarith
    nlinarith [mul_pos (show 0 < (y:ℤ)-1 by omega) (sub_pos.mpr h2),
      mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr hh)]
  have next : (Int.natAbs ((y:ℤ)*z-x))^2+y^2+z^2 = (y*z)^2+1 := by
    zify at mark ⊢
    rw [abs_eq_max_neg]
    rcases max_choice ((y:ℤ)*z-x) (-((y:ℤ)*z-x)) with t|t <;> rw [t] <;> linarith
  have prod : IsSquare (F z * (F x * F y)) := by
    refine ⟨2*(x+y+z+1), ?_⟩
    unfold F
    zify at mark ⊢
    linear_combination -4 * mark
  rcases pellClasses y z _ hy hz next with sy|sz|syz
  · exact .inr (.inl sy)
  · right; right
    have res := link (a := F z) (b := 1) (by unfold F; omega) (by simpa using sz) prod
    simpa using res
  · left
    have hp : IsSquare (F y * F z * F x) := by convert prod using 1; ring
    have res := link (a := F y * F z) (b := 1) (by unfold F; positivity) (by simpa using syz) hp
    simpa using res
termination_by (x+y,y)
decreasing_by all_goals omega

#print axioms pellClasses

private theorem reduce {a b : ℕ} (ha : 0 < a) (s : IsSquare a)
    (p : IsSquare (a*b)) : IsSquare b := by
  simpa using link (a := a) (b := 1) ha (by simpa using s) p

private theorem modFour {a : ℕ} (h : IsSquare a) : a%4 = 0 ∨ a%4 = 1 := by
  obtain ⟨r, rfl⟩ := h
  rw [Nat.mul_mod]
  have h4 := Nat.mod_lt r (by decide : 0 < 4)
  interval_cases r%4 <;> decide

private theorem adjacent (a : ℕ) (h : 0 < a) : ¬ IsSquare (a*(a+1)) := by
  rintro ⟨r, e⟩
  rcases le_or_gt r a with t|t
  · nlinarith [Nat.mul_le_mul t t]
  · nlinarith [Nat.mul_le_mul (show a+1 ≤ r from t) t]

private theorem trace {x y a b : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (ex : x^2 = 1+a) (ey : y^2 = 1+b) (h : IsSquare (a*b)) :
    IsSquare (F x) ∨ IsSquare (F y) ∨ IsSquare (F x * F y) := by
  obtain ⟨w, e⟩ := h.exists_sq
  apply pellClasses x y w hx hy
  rw [mul_pow, ex, ey, ← e]
  ring

/-- Write p=n-1, q=m-1. Crossing the center and the left endpoint is impossible. -/
theorem leftSwap {p q : ℕ} (hp : p%4 = 3) (hq : q%4 = 3)
    (a : IsSquare (p*(q+1))) (b : IsSquare (q*(p+1))) : False := by
  have h : IsSquare ((4*p*(p+1))*(4*q*(q+1))) := by
    convert (IsSquare.sq 4).mul (a.mul b) using 1
    ring
  have r := trace (x := 2*p+1) (y := 2*q+1) (by omega) (by omega)
    (by ring) (by ring) h
  rw [show F (2*p+1) = 2^2*(p+1) by unfold F; ring,
      show F (2*q+1) = 2^2*(q+1) by unfold F; ring] at r
  rcases r with s|s|s
  · have t := cancel (by decide : 0 < 2) s
    rw [mul_comm] at b
    have := modFour (reduce (by omega) t b)
    omega
  · have t := cancel (by decide : 0 < 2) s
    rw [mul_comm] at a
    have := modFour (reduce (by omega) t a)
    omega
  · have t : IsSquare ((p+1)*(q+1)) := by
      apply cancel (by decide : 0 < 4)
      convert s using 1
      ring
    rw [mul_comm] at t a
    exact adjacent p (by omega) (by rw [mul_comm]; exact link (by omega) t a)

private theorem rightSquare {p q : ℕ} (hq : q%4 = 3)
    (a : IsSquare (p*q)) (b : IsSquare ((p+1)*(q+2))) : IsSquare (p+1) := by
  have h : IsSquare ((4*p*(p+1))*(q*(q+2))) := by
    convert (IsSquare.sq 2).mul (a.mul b) using 1
    ring
  have r := trace (x := 2*p+1) (y := q+1) (by omega) (by omega)
    (by ring) (by ring) h
  rw [show F (2*p+1) = 2^2*(p+1) by unfold F; ring,
      show F (q+1) = 2*(q+2) by unfold F; ring] at r
  rcases r with s|s|s
  · exact cancel (by decide : 0 < 2) s
  · have := modFour s
    omega
  · have u : IsSquare (((p+1)*(q+2))*8) := by convert s using 1; ring
    have := modFour (cancel (by decide : 0 < 2) (b := 2)
      (by simpa using reduce (by positivity) b u))
    omega

/-- Crossing the center and the right endpoint forces adjacent squares. -/
theorem rightSwap {p q : ℕ} (hp : p%4 = 3) (hq : q%4 = 3)
    (a : IsSquare (p*q)) (b : IsSquare ((p+1)*(q+2)))
    (c : IsSquare ((q+1)*(p+2))) : False := by
  have s := rightSquare hq a b
  rw [mul_comm] at a
  have t := rightSquare hp a c
  exact adjacent (p+1) (by omega) (s.mul (reduce (by omega) t c))

#print axioms leftSwap
#print axioms rightSwap

private theorem opposite {p q : ℕ} (hp : p%4 = 3) (hq : q%4 = 3) :
    ¬ IsSquare (p*(q+2)) := by
  intro s
  have h := modFour s
  rw [Nat.mul_mod, hp, show (q+2)%4 = 1 by omega] at h
  contradiction

def InPlane (a b c d : ℕ) : Prop := d = a ∨ d = b ∨ d = c ∨ d = a*b*c

private theorem divides {a b c d : ℕ} (h : InPlane a b c d) : d ∣ a*b*c := by
  rcases h with rfl|rfl|rfl|rfl
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact dvd_mul_left _ _
  · exact dvd_refl _

private theorem trim {a b c d e f : ℕ} (hd : InPlane a b c d)
    (he : InPlane a b c e) (hf : InPlane a b c f)
    (de : Nat.Coprime d e) (df : Nat.Coprime d f) (ef : e ≠ f) :
    d = a ∨ d = b ∨ d = c := by
  rcases hd with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  subst d
  have u := Nat.eq_one_of_dvd_coprimes de (divides he) (dvd_refl e)
  have v := Nat.eq_one_of_dvd_coprimes df (divides hf) (dvd_refl f)
  exact (ef (u.trans v.symm)).elim

def Factor (x k : ℕ) : Prop := ∃ r : ℕ, x = k*r^2

private theorem pair {x y k l : ℕ} (a : Factor x k) (b : Factor y l)
    (h : k = l) : IsSquare (x*y) := by
  subst l
  obtain ⟨u, rfl⟩ := a
  obtain ⟨v, rfl⟩ := b
  exact ⟨k*u*v, by ring⟩

/-- Arithmetic part of degree-four rigidity. Each target kernel lies in
the affine plane of the three source kernels. No uniqueness theorem is used. -/
theorem ordered {p q a b c d e f : ℕ} (hp : p%4 = 3) (hq : q%4 = 3)
    (pa : Factor p a) (pb : Factor (p+1) b) (pc : Factor (p+2) c)
    (qd : Factor q d) (qe : Factor (q+1) e) (qf : Factor (q+2) f)
    (hd : InPlane a b c d) (he : InPlane a b c e) (hf : InPlane a b c f)
    (de : Nat.Coprime d e) (df : Nat.Coprime d f) (ef : Nat.Coprime e f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    d = a ∧ e = b ∧ f = c := by
  have D := trim hd he hf de df hef
  have E := trim he hd hf de.symm ef hdf
  have G := trim hf hd he df.symm ef.symm hde
  have dc : d ≠ c := fun h => opposite hq hp (pair qd pc h)
  have fa : f ≠ a := fun h => opposite hp hq (pair pa qf h.symm)
  have badL : d = b → e = a → False := fun h i =>
    leftSwap hp hq (pair pa qe i.symm) (pair qd pb h)
  have badR : d = a → e = c → f = b → False := fun h i j =>
    rightSwap hp hq (pair pa qd h.symm) (pair pb qf j.symm) (pair qe pc i)
  grind only

#print axioms ordered

/-- A larger Pell trace in the same discriminant class is more than
three times as large. This rules out a reversed trace order for smaller centers. -/
theorem traceGap {x y w : ℕ} (hx : 2 ≤ x) (h : x < y)
    (rel : w^2+x^2+y^2 = (x*y)^2+1) : 3*x < y := by
  obtain ⟨z,hz,ew,mark⟩ := descend (by omega) (by omega) rel
  have hz2 : 2 ≤ z := by
    by_contra! hh
    rw [show z = 1 by omega] at mark
    nlinarith
  have ub : z+2 ≤ 2*x*y := by
    have : 2 ≤ x*y := by nlinarith
    rw [mul_assoc]
    omega
  by_contra! le
  zify at hx h mark hz2 ub le
  nlinarith [mul_nonneg (sub_nonneg.mpr hz2) (sub_nonneg.mpr ub),
    mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr h.le)]

#print axioms traceGap

/-- The three possible traces are separated across distinct centers divisible by 4. -/
theorem heightBound {n m x y w : ℕ} (hm : 4 ≤ m) (lt : m < n)
    (hn4 : n%4 = 0) (hm4 : m%4 = 0)
    (tx : x = n ∨ x+1 = 2*n ∨ x = 2*n+1)
    (ty : y = m ∨ y+1 = 2*m ∨ y = 2*m+1)
    (rel : w^2+x^2+y^2 = (x*y)^2+1) : 3*m ≤ 2*n := by
  rcases lt_trichotomy x y with h|h|h
  · have := traceGap (by omega) h rel
    omega
  · omega
  · have := traceGap (x := y) (y := x) (w := w) (by omega) h
      (by rw [mul_comm y]; linarith)
    omega

#print axioms heightBound

private theorem oddFactor {b r : ℕ} (h : (b*r^2)%4 = 3 ∨ (b*r^2)%4 = 1) :
    (b*r^2)%4 = b%4 ∧ (r = 1 ∨ 3 ≤ r) := by
  have t := modFour (IsSquare.sq r)
  rw [Nat.mul_mod] at h ⊢
  have hr : r^2%4 = 1 := by
    rcases t with t|t
    · simp [t] at h
    · exact t
  constructor
  · simp [hr]
  · by_contra! bad
    have : r = 0 ∨ r = 2 := by omega
    rcases this with rfl|rfl <;> norm_num at hr

/-- Entry 075. One endpoint retains its cube kernel. No assertion is made
about powerfulness at the other two positions of the target. -/
theorem endpointDrop {n a c r s : ℕ} (hn4 : n%4 = 0)
    (left : n = a^3*r^2+1) (right : n+1 = c^3*s^2) (hc : 1 < c) :
    ∃ m : ℕ, 4 ≤ m ∧ m%4 = 0 ∧ m < n ∧ 9*m ≤ n+8 ∧
      ((m = a^3+1 ∧ 3 ≤ r) ∨ (m+1 = c^3 ∧ 3 ≤ s)) := by
  obtain ⟨ha4, hr⟩ := oddFactor (b := a^3) (r := r) (by omega)
  obtain ⟨hc4, hs⟩ := oddFactor (b := c^3) (r := s) (by omega)
  rcases hr with rfl|hr
  · rcases hs with rfl|hs
    · simp at left right
      have ac : a < c := by
        by_contra! h
        have := Nat.pow_le_pow_left h 3
        omega
      have := Nat.pow_le_pow_left (show a+1 ≤ c by omega) 3
      have : 0 < a := by by_contra! h; interval_cases a; omega
      nlinarith
    · have := Nat.mul_le_mul_left (c^3) (Nat.pow_le_pow_left hs 2)
      have := Nat.pow_le_pow_left (show 2 ≤ c by omega) 3
      exact ⟨c^3-1, by omega, by omega, by omega, by omega, .inr ⟨by omega, hs⟩⟩
  · have := Nat.mul_le_mul_left (a^3) (Nat.pow_le_pow_left hr 2)
    exact ⟨a^3+1, by omega, by omega, by omega, by omega, .inl ⟨rfl, hr⟩⟩

#print axioms endpointDrop
end PellKernelSwap
