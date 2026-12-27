import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace LorentzRigidity

@[simp] private theorem castSq (q : ℚ) : ((q^2:ℚ):ℝ) = (q:ℝ)^2 := by simp [sq]

private theorem gap {k t : ℕ} (lo : k*k < t) (hi : t < (k+1)*(k+1)) :
    ¬ IsSquare t := by
  rintro ⟨s, rfl⟩
  rcases le_or_gt s k with h|h
  · exact (not_lt_of_ge (Nat.mul_le_mul h h)) lo
  · exact (not_lt_of_ge (Nat.mul_le_mul h h)) hi

private theorem noProd {i j : ℕ} {u v : ℝ} (hu : u^2 = i) (hv : v^2 = j)
    (h : ¬ IsSquare (i*j)) (q : ℚ) (e : u*v = q) : False := by
  apply h
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨q, ?_⟩
  apply Rat.cast_injective (α := ℝ)
  push_cast
  rw [← e, ← hu, ← hv]
  ring

private theorem separate {i j k : ℕ} {u v w : ℝ} (hu : u^2 = i) (hv : v^2 = j)
    (hw : w^2 = k) (ij : ¬ IsSquare (i*j)) (ik : ¬ IsSquare (i*k))
    (jk : ¬ IsSquare (j*k)) (a b c m : ℚ) (ha : a ≠ 0) (hb : b ≠ 0)
    (e : ((a:ℝ)*u + b*v + c*w)^2 = m) : False := by
  let x := (a:ℝ)*u
  let y := (b:ℝ)*v
  let z := (c:ℝ)*w
  let A := a^2*i
  let B := b^2*j
  let C := c^2*k
  have hx : x^2 = (A:ℝ) := by simp [x,A,mul_pow,hu]
  have hy : y^2 = (B:ℝ) := by simp [y,B,mul_pow,hv]
  have hz : z^2 = (C:ℝ) := by simp [z,C,mul_pow,hw]
  change (x+y+z)^2 = (m:ℝ) at e
  let d := (m-A-B+C)/2
  have hd : (d:ℝ) = (x+z)*(y+z) := by
    unfold d
    push_cast
    rw [← hx, ← hy, ← hz, ← e]
    ring
  have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  by_cases h : (d:ℝ) = 0
  · rw [hd] at h
    rcases mul_eq_zero.mp h with f|f
    · apply noProd hu hw ik (-c*k/a)
      push_cast
      rw [← hw]
      apply (eq_div_iff ha').mpr
      unfold x z at f
      linear_combination w * f
    · apply noProd hv hw jk (-c*k/b)
      push_cast
      rw [← hw]
      apply (eq_div_iff hb').mpr
      unfold y z at f
      linear_combination w * f
  apply noProd hu hv ij ((d^2+A*B-m*C)/(2*d*a*b))
  push_cast
  apply (eq_div_iff (by repeat' first | apply mul_ne_zero | assumption | norm_num)).mpr
  rw [castSq, ← hx, ← hy, ← hz, ← e, hd]
  unfold x y z
  ring

/-- The middle row of a rational isometry of diag(-1,2,-1)
satisfies the dual norm equation below. No other rows are needed. -/
theorem rigidRow {i j k : ℕ} {u v w : ℝ} (hu : u^2 = i) (hv : v^2 = j)
    (hw : w^2 = k) (ij : ¬ IsSquare (i*j)) (ik : ¬ IsSquare (i*k))
    (jk : ¬ IsSquare (j*k)) (a b c m : ℚ)
    (norm : b^2 = 1 + 2*a^2 + 2*c^2)
    (e : ((a:ℝ)*u + b*v + c*w)^2 = m) : m = j := by
  have hb : b ≠ 0 := by
    intro h
    rw [h] at norm
    nlinarith [sq_nonneg a, sq_nonneg c]
  have ha : a = 0 := by
    by_contra h
    exact separate hu hv hw ij ik jk a b c m h hb e
  have hc : c = 0 := by
    by_contra h
    apply separate hw hv hu (by rwa [mul_comm]) (by rwa [mul_comm]) (by rwa [mul_comm]) c b a m h hb
    rw [← e]
    ring
  subst a c
  have h : b^2 = 1 := by simpa using norm
  apply Rat.cast_injective (α := ℝ)
  rw [← e]
  have h' : (b:ℝ)^2 = 1 := by rw [← castSq, h]; simp
  simp [mul_pow,h',hv]

/-- n = t+1. The new squared middle coordinate can even be rational. -/
theorem consecutive {t : ℕ} (ht : 0 < t) {u v w : ℝ} (hu : u^2 = t)
    (hv : v^2 = ↑(t+1 : ℕ)) (hw : w^2 = ↑(t+2 : ℕ))
    (a b c m : ℚ) (norm : b^2 = 1 + 2*a^2 + 2*c^2)
    (e : ((a:ℝ)*u + b*v + c*w)^2 = m) : m = ↑(t+1 : ℕ) := by
  apply rigidRow hu hv hw _ _ _ a b c m norm e
  · exact gap (k := t) (by nlinarith) (by nlinarith)
  · exact gap (k := t) (by nlinarith) (by nlinarith)
  · exact gap (k := t+1) (by nlinarith) (by nlinarith)

#print axioms rigidRow
#print axioms consecutive

/-- Arithmetic obstruction when the two singleton outer entries are exchanged. -/
theorem outerSwap (m : ℕ) (hm : 2 ≤ m) :
    ¬ IsSquare ((m-1)*m*((m+2)*(m+3))) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 2+s-1 = 1+s by omega]
  apply gap (k := s^2 + 6*s + 6) <;> nlinarith

/-- The two merged pairs in the mixed case would force n*h to be square. -/
theorem mixedSwap (n h : ℕ) (hn : 1 < n) (hh : 0 < h)
    (e : n = 4*h+3 ∨ n+3 = 4*h) : ¬ IsSquare (n*h) := by
  rcases e with e|e
  · subst n
    exact gap (k := 2*h) (by nlinarith) (by nlinarith)
  · have ht : 2 ≤ h := by omega
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
    have en : n = 4*s+5 := by omega
    rw [en]
    exact gap (k := 2*s+3) (by nlinarith) (by nlinarith)

#print axioms outerSwap
#print axioms mixedSwap

/-- Entry 006 on the cone, in squared coordinates. -/
theorem coneEnergy (x y z : ℤ) (q : 2*y = x+z) :
    2*((x-y+1)^2+(x-y+1)*(y-z+1)+(y-z+1)^2) = 6*(x-y+1)^2 := by
  rw [show y-z+1 = x-y+1 by omega]
  ring

#print axioms coneEnergy

/- Entry 078. In the positive component k√d of the Lorentz product,
either both endpoints have other classes or one has joined the center.
H is the square of the sum of the absolute negative components. -/
def GramCode (N d k : ℕ) (H : ℝ) : Prop :=
  ∃ a : ℕ, N = d*a^2 ∧ (k = 2*a ∨
    ∃ b : ℕ, Odd (d*b^2) ∧ k+b = 2*a ∧ ((d*b^2 : ℕ) : ℝ)+H = 2*(N:ℝ)+2)

private theorem coeffParity {N d a b k : ℕ} (h : N = d*a^2)
    (hn : 16 ∣ N) (ho : Odd (d*b^2)) (e : k+b = 2*a) :
    4 ∣ a ∧ k%2 = 1 := by
  have hd := (Nat.odd_mul.mp ho).1
  have hb := (Nat.odd_mul.mp (show Odd (d*(b*b)) by rwa [← sq])).2
  obtain ⟨j,hj⟩ := (Nat.odd_mul.mp hb).1
  rw [h] at hn
  have cop : Nat.Coprime 16 d := (Nat.coprime_two_right.mpr hd).symm.pow_left 4
  have dv : 4^2 ∣ a^2 := cop.dvd_of_dvd_mul_left hn
  exact ⟨(Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp dv, by omega⟩

/-- Once the positive radical and the absolute negative sum are read,
the center product is unique, including in the merged-class case. -/
theorem gramProduct {N M d k : ℕ} {H : ℝ} (hd : 0 < d)
    (hn : 16 ∣ N) (hm : 16 ∣ M) (s : GramCode N d k H) (t : GramCode M d k H) :
    N = M := by
  obtain ⟨a,ha,u⟩ := s
  obtain ⟨c,hc,v⟩ := t
  suffices a = c by rw [ha,hc,this]
  rcases u with h|⟨b,ob,eb,rb⟩
  · rcases v with g|⟨f,of',ef,_⟩
    · omega
    · have := coeffParity hc hm of' ef
      omega
  have pa := coeffParity ha hn ob eb
  rcases v with g|⟨f,of',ef,rf⟩
  · omega
  have pc := coeffParity hc hm of' ef
  have eq : d*b^2 + 2*M = d*f^2 + 2*N := by
    have e : ((d*b^2 : ℕ):ℝ) + 2*(M:ℝ) = ((d*f^2 : ℕ):ℝ) + 2*(N:ℝ) := by linarith
    exact_mod_cast e
  have r : b^2 + 2*c^2 = f^2 + 2*a^2 := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [ha,hc] at eq
    nlinarith
  zify at r
  rw [show (b:ℤ) = 2*a-(k:ℤ) by omega, show (f:ℤ) = 2*c-(k:ℤ) by omega] at r
  have zero : ((a:ℤ)-c)*(a+c-2*(k:ℤ)) = 0 := by nlinarith
  rcases mul_eq_zero.mp zero with h|h <;> omega

#print axioms gramProduct

/-- The ordered outer radicals and the product determine the unordered pair.
Here t is the common positive square root of the two center products. -/
theorem gramPair {n m r s x w y z t : ℝ}
    (h : n*m = r*s)
    (hx : x^2 = (n-1)*(m-1)) (hw : w^2 = (n+1)*(m+1))
    (hy : y^2 = (r-1)*(s-1)) (hz : z^2 = (r+1)*(s+1))
    (lt : x < w) (lt' : y < z)
    (eq : 2*t-x-w = 2*t-y-z) :
    (n = r ∧ m = s) ∨ (n = s ∧ m = r) := by
  have sum : x+w = y+z := by linarith
  have squares : x^2+w^2 = y^2+z^2 := by nlinarith
  have roots : (x-y)*(x-z) = 0 := by
    rw [show w = y+z-x by linarith] at squares
    nlinarith
  have same : x = y := by
    rcases mul_eq_zero.mp roots with e|e <;> linarith
  have centers : n+m = r+s := by rw [same] at hx; nlinarith
  have pairs : (n-r)*(n-s) = 0 := by
    rw [show m = r+s-n by linarith] at h
    nlinarith
  rcases mul_eq_zero.mp pairs with e|e
  · left; constructor <;> linarith
  · right; constructor <;> linarith

#print axioms gramPair

/-- Eliminating the three terms of the derivative of a fixed linear
functional on the curve. The common multiplier is √((x-1)x(x+1)). -/
def axisPoly (a b c x : ℝ) : ℝ :=
  (a^2*x*(x+1) + b^2*(x^2-1) - c^2*x*(x-1))^2
    - 4*(a^2*x*(x+1))*(b^2*(x^2-1))

theorem axisCritical {a b c x u v w : ℝ}
    (hu : u^2 = a^2*x*(x+1)) (hv : v^2 = b^2*(x^2-1))
    (hw : w^2 = c^2*x*(x-1)) (h : u+v+w = 0) : axisPoly a b c x = 0 := by
  unfold axisPoly
  rw [← hu, ← hv, ← hw, show w = -(u+v) by linarith]
  ring

theorem axisNonzero {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ x : ℝ, axisPoly a b c x ≠ 0 := by
  rcases h with ha|hb|hc
  · exact ⟨1, by norm_num [axisPoly, ha]⟩
  · exact ⟨0, by norm_num [axisPoly, hb]⟩
  · exact ⟨-1, by norm_num [axisPoly, hc]⟩

#print axioms axisCritical
#print axioms axisNonzero

/- Entry 079. Write the cone as the determinant-zero locus of a
symmetric 2 × 2 matrix with entries (h,j,l). -/
theorem rayDet (u v w : ℝ) :
    (2*v+u+w)*(2*v-u-w)-(w-u)^2 = 2*(2*v^2-u^2-w^2) := by ring

/-- Congruence by [[1,0],[b,a]], before dividing by the determinant. -/
theorem affineRayDet (a b h j l : ℝ) :
    h*(b^2*h+2*a*b*j+a^2*l) - (b*h+a*j)^2 = a^2*(h*l-j^2) := by ring

/-- The slope and its conjugate are transported by one affine map.
The last entry is forced by the null relation. -/
theorem affineRayImage {a b h j l t : ℝ} (hh : h ≠ 0)
    (cone : h*l = j^2) (slope : b*h+a*j = h*t) :
    b^2*h+2*a*b*j+a^2*l = h*t^2 := by
  apply mul_left_cancel₀ hh
  have det := affineRayDet a b h j l
  rw [slope, cone] at det
  nlinarith

#print axioms rayDet
#print axioms affineRayDet
#print axioms affineRayImage
end LorentzRigidity
