/-!
# Card 33: Wronskian identities, ramification transfer and conditional degree bounds

In a commutative ring with no zero divisors and a derivation, the Wronskian is
unchanged on replacing y by x + y. With A and B nonzero the two transfer
equations imply R*T = D(f)*D(g).

The degree lemmas operate on natural numbers. The identities for excess
multiplicity, divisibility by the excess factor, nonvanishing and the upper
bounds on Wronskian degrees would need separate polynomial proofs to obtain
Mason–Stothers. The final example checks polynomial and integer arithmetic.
-/

namespace DifferentialRamificationABC

/-! ## Section 1: Abstract Commutative Integral Domain with Derivation `D` -/

/-- A commutative ring without zero divisors equipped with a derivation `D` (Leibniz rule). -/
structure DiffDomain (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  D : R → R
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  mul_eq_zero : ∀ x y, mul x y = zero → x = zero ∨ y = zero
  D_add : ∀ x y, D (add x y) = add (D x) (D y)
  D_mul : ∀ x y, D (mul x y) = add (mul x (D y)) (mul y (D x))

namespace DiffDomain

variable {R : Type} (dom : DiffDomain R)

def sub (x y : R) : R := dom.add x (dom.neg y)

def wronskian (x y : R) : R := dom.sub (dom.mul x (dom.D y)) (dom.mul y (dom.D x))

theorem add_zero (x : R) : dom.add x dom.zero = x := by
  rw [dom.add_comm, dom.zero_add]

theorem neg_add (x : R) : dom.add (dom.neg x) x = dom.zero := by
  rw [dom.add_comm, dom.add_neg]

theorem add_left_cancel {a b c : R} (h : dom.add a b = dom.add a c) : b = c := by
  have h1 : dom.add (dom.neg a) (dom.add a b) = dom.add (dom.neg a) (dom.add a c) :=
    congrArg (dom.add (dom.neg a)) h
  rw [← dom.add_assoc, ← dom.add_assoc, dom.neg_add, dom.zero_add, dom.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : dom.add b a = dom.add c a) : b = c := by
  rw [dom.add_comm b a, dom.add_comm c a] at h
  exact dom.add_left_cancel h

theorem mul_zero (x : R) : dom.mul x dom.zero = dom.zero := by
  have h : dom.add (dom.mul x dom.zero) (dom.mul x dom.zero) =
      dom.add (dom.mul x dom.zero) dom.zero := by
    rw [← dom.mul_add, dom.zero_add, dom.add_zero]
  exact dom.add_left_cancel h

theorem zero_mul (x : R) : dom.mul dom.zero x = dom.zero := by
  rw [dom.mul_comm, dom.mul_zero]

theorem add_mul (x y z : R) : dom.mul (dom.add x y) z = dom.add (dom.mul x z) (dom.mul y z) := by
  rw [dom.mul_comm, dom.mul_add, dom.mul_comm z x, dom.mul_comm z y]

theorem mul_neg (x y : R) : dom.mul x (dom.neg y) = dom.neg (dom.mul x y) := by
  have h : dom.add (dom.mul x y) (dom.mul x (dom.neg y)) =
      dom.add (dom.mul x y) (dom.neg (dom.mul x y)) := by
    rw [← dom.mul_add, dom.add_neg, dom.mul_zero, dom.add_neg]
  exact dom.add_left_cancel h

theorem neg_mul (x y : R) : dom.mul (dom.neg x) y = dom.neg (dom.mul x y) := by
  rw [dom.mul_comm, dom.mul_neg, dom.mul_comm]

theorem neg_neg (x : R) : dom.neg (dom.neg x) = x := by
  have h : dom.add (dom.neg x) (dom.neg (dom.neg x)) = dom.add (dom.neg x) x := by
    rw [dom.add_neg, dom.neg_add]
  exact dom.add_left_cancel h

theorem neg_add_distrib (x y : R) : dom.neg (dom.add x y) = dom.add (dom.neg x) (dom.neg y) := by
  have h : dom.add (dom.add x y) (dom.neg (dom.add x y)) =
      dom.add (dom.add x y) (dom.add (dom.neg x) (dom.neg y)) := by
    rw [dom.add_neg]
    calc
      dom.zero = dom.add dom.zero dom.zero := (dom.zero_add dom.zero).symm
      _ = dom.add (dom.add x (dom.neg x)) (dom.add y (dom.neg y)) := by rw [dom.add_neg, dom.add_neg]
      _ = dom.add (dom.add x y) (dom.add (dom.neg x) (dom.neg y)) := by
        rw [dom.add_assoc, ← dom.add_assoc (dom.neg x) y, dom.add_comm (dom.neg x) y,
            dom.add_assoc y (dom.neg x), ← dom.add_assoc]
  exact dom.add_left_cancel h

theorem mul_left_cancel {a b c : R} (ha : a ≠ dom.zero) (h : dom.mul a b = dom.mul a c) :
    b = c := by
  have hsub : dom.mul a (dom.sub b c) = dom.zero := by
    unfold sub
    rw [dom.mul_add, dom.mul_neg, h, dom.add_neg]
  rcases dom.mul_eq_zero a (dom.sub b c) hsub with ha0 | hbc0
  · exact False.elim (ha ha0)
  · have h1 : dom.add (dom.sub b c) c = dom.add dom.zero c := congrArg (fun t => dom.add t c) hbc0
    unfold sub at h1
    rw [dom.add_assoc, dom.neg_add, dom.add_zero, dom.zero_add] at h1
    exact h1

/-- `D 0 = 0` for every derivation. -/
theorem D_zero : dom.D dom.zero = dom.zero := by
  have h : dom.add (dom.D dom.zero) (dom.D dom.zero) = dom.add (dom.D dom.zero) dom.zero := by
    rw [← dom.D_add, dom.zero_add, dom.add_zero]
  exact dom.add_left_cancel h

/-- `D 1 = 0` for every derivation. -/
theorem D_one : dom.D dom.one = dom.zero := by
  have h : dom.add (dom.D dom.one) (dom.D dom.one) = dom.add (dom.D dom.one) dom.zero := by
    have hmul := dom.D_mul dom.one dom.one
    rw [dom.one_mul, dom.one_mul] at hmul
    rw [← hmul, dom.add_zero]
  exact dom.add_left_cancel h

/-! ## Section 2: Wronskian invariance and the final degree inequalities -/

/-- **Wronskian Addition Invariance (`wronskian_add_right`, 100% Constructive)**:
    If `x + y = z`, then `W(x, z) = W(x, y)`. -/
theorem wronskian_add_right (x y z : R) (hsum : dom.add x y = z) :
    dom.wronskian x z = dom.wronskian x y := by
  rw [← hsum]
  unfold wronskian sub
  rw [dom.D_add, dom.mul_add, dom.add_mul, dom.neg_add_distrib]
  -- (x*Dx + x*Dy) + (-(x*Dx) + -(y*Dx)) = x*Dy + -(y*Dx)
  calc
    dom.add (dom.add (dom.mul x (dom.D x)) (dom.mul x (dom.D y)))
            (dom.add (dom.neg (dom.mul x (dom.D x))) (dom.neg (dom.mul y (dom.D x))))
      = dom.add (dom.add (dom.mul x (dom.D x)) (dom.neg (dom.mul x (dom.D x))))
                (dom.add (dom.mul x (dom.D y)) (dom.neg (dom.mul y (dom.D x)))) := by
        rw [dom.add_assoc, ← dom.add_assoc (dom.mul x (dom.D y)) (dom.neg (dom.mul x (dom.D x))),
            dom.add_comm (dom.mul x (dom.D y)) (dom.neg (dom.mul x (dom.D x))),
            dom.add_assoc (dom.neg (dom.mul x (dom.D x))), ← dom.add_assoc]
    _ = dom.add (dom.mul x (dom.D y)) (dom.neg (dom.mul y (dom.D x))) := by
        rw [dom.add_neg, dom.zero_add]

/-- **Wronskian Antisymmetry**: `W(y, x) = - W(x, y)`. -/
theorem wronskian_antisymm (x y : R) :
    dom.wronskian y x = dom.neg (dom.wronskian x y) := by
  unfold wronskian sub
  rw [dom.neg_add_distrib, dom.neg_neg, dom.add_comm]

/-- **Conditional degree inequality (pure `Nat`)**:
    Given `degX, degY, degZ, radDeg, degE, degW : Nat` representing the degrees of
    `x, y, z, rad(xyz), E, W(x, y)` where:
    - `degE + radDeg = degX + degY + degZ` (excess multiplicity definition),
    - `degE ≤ degW` (`E ∣ W(x, y)` and `W(x, y) ≠ 0`),
    - `degW + 1 ≤ degX + degY` (degree of `x * D y - y * D x`),
    then `degZ < radDeg`. -/
theorem mason_stothers_abc_bound (degX degY degZ radDeg degE degW : Nat)
    (hexcess : degE + radDeg = degX + degY + degZ)
    (hdvd : degE ≤ degW)
    (hwdeg : degW + 1 ≤ degX + degY) :
    degZ < radDeg := by
  omega

/-- **Symmetric degree inequality**:
    When `W(x, y) = W(x, z) = -W(y, z) ≠ 0` gives all three degree bounds,
    **`max(degX, max(degY, degZ)) < radDeg`**! -/
theorem mason_stothers_abc_symmetric (degX degY degZ radDeg degE degW : Nat)
    (hexcess : degE + radDeg = degX + degY + degZ)
    (hdvd : degE ≤ degW)
    (hxy : degW + 1 ≤ degX + degY)
    (hxz : degW + 1 ≤ degX + degZ)
    (hyz : degW + 1 ≤ degY + degZ) :
    degX < radDeg ∧ degY < radDeg ∧ degZ < radDeg := by
  omega

/-! ## Section 3: `L-erdos-p931` Ramification Transfer Product Law -/

/-- **Universal Ramification Transfer Law (`ramification_transfer_product_law`, 100% Constructive)**:
    In ANY `DiffDomain R`, if `A ≠ 0`, `B ≠ 0`, and the ramification transfer equations
      `D(g) * A = B * R`  and  `D(f) * B = A * T`
    hold, then
      `R * T = D(f) * D(g)`. -/
theorem ramification_transfer_product_law (A B f g R_pol T_pol : R)
    (hA : A ≠ dom.zero) (hB : B ≠ dom.zero)
    (h1 : dom.mul (dom.D g) A = dom.mul B R_pol)
    (h2 : dom.mul (dom.D f) B = dom.mul A T_pol) :
    dom.mul R_pol T_pol = dom.mul (dom.D f) (dom.D g) := by
  have hAB : dom.mul A B ≠ dom.zero := by
    intro h0
    rcases dom.mul_eq_zero A B h0 with ha | hb
    · exact hA ha
    · exact hB hb
  apply dom.mul_left_cancel hAB
  calc
    dom.mul (dom.mul A B) (dom.mul R_pol T_pol)
      = dom.mul (dom.mul B R_pol) (dom.mul A T_pol) := by
        rw [dom.mul_assoc, ← dom.mul_assoc B R_pol T_pol,
            dom.mul_comm A (dom.mul (dom.mul B R_pol) T_pol),
            dom.mul_assoc (dom.mul B R_pol) T_pol A,
            dom.mul_comm T_pol A]
    _ = dom.mul (dom.mul (dom.D g) A) (dom.mul (dom.D f) B) := by rw [← h1, ← h2]
    _ = dom.mul (dom.mul A B) (dom.mul (dom.D f) (dom.D g)) := by
        rw [dom.mul_comm (dom.D g) A, dom.mul_comm (dom.D f) B]
        rw [dom.mul_assoc A (dom.D g), ← dom.mul_assoc (dom.D g) B (dom.D f),
            dom.mul_comm (dom.D g) B, dom.mul_assoc B (dom.D g) (dom.D f),
            ← dom.mul_assoc A B, dom.mul_comm (dom.D g) (dom.D f)]

/-- **Ramification Degree Conservation (`L-erdos-p931`)**:
    When `deg R + b*d₂ = (d₂ - 1) + a*d₁` and `deg T + a*d₁ = (d₁ - 1) + b*d₂`,
    we immediately have `deg R + deg T = (d₁ - 1) + (d₂ - 1)`, and at the `deg R = 0`
    boundary, `a * d₁ = (b - 1) * d₂ + 1` and `deg T = d₁ + d₂ - 2`. -/
theorem ramification_degree_conservation (a b d1 d2 degR degT : Nat)
    (hb : 1 ≤ b) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (hR : degR + b * d2 = (d2 - 1) + a * d1)
    (hT : degT + a * d1 = (d1 - 1) + b * d2) :
    degR + degT = (d1 - 1) + (d2 - 1) ∧
    (degR = 0 → a * d1 = (b - 1) * d2 + 1 ∧ degT = d1 + d2 - 2) := by
  refine ⟨by omega, fun hR0 => ?_⟩
  have hbmul : (b - 1) * d2 + d2 = b * d2 := by
    have h1 : (b - 1) + 1 = b := by omega
    calc
      (b - 1) * d2 + d2 = (b - 1) * d2 + 1 * d2 := by rw [Nat.one_mul]
      _ = ((b - 1) + 1) * d2 := (Nat.add_mul (b - 1) 1 d2).symm
      _ = b * d2 := by rw [h1]
  omega

end DiffDomain

/-! ## Section 4: Concrete Executable `Int` Polynomials (standard axioms) -/

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

def polySub (p q : List Int) : List Int :=
  polyAdd p (q.map (fun x => -x))

def polyScale (c : Int) (p : List Int) : List Int :=
  p.map (fun x => c * x)

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: ps, q => polyAdd (polyScale a q) (0 :: polyMul ps q)

def polyDerivAux (idx : Nat) : List Int → List Int
  | [] => []
  | a :: ps => ((idx : Int) * a) :: polyDerivAux (idx + 1) ps

def polyDeriv : List Int → List Int
  | [] => []
  | _ :: ps => polyDerivAux 1 ps

def polyTrim (p : List Int) : List Int :=
  (p.reverse.dropWhile (· == 0)).reverse

def polyWronskian (p q : List Int) : List Int :=
  polyTrim (polySub (polyMul p (polyDeriv q)) (polyMul q (polyDeriv p)))

/-- Kernel-checked examples using standard axioms:
    1. Concrete Leibniz rule on `p = 1 + t²` (`[1, 0, 1]`) and `q = -t + t³` (`[0, -1, 0, 1]`);
    2. Wronskian invariance `W(p, q) = W(p, p + q) ≠ []` (`[-1, 0, 4, 0, 1]`);
    3. `p931` `deg R = 0` degree conservation at `(a=4, b=4, d₁=4, d₂=5)`:
       `4*4 = 3*5 + 1`, `degT = 7 = 4 + 5 - 2`. -/
theorem differential_abc_and_p931_demo :
    let p : List Int := [1, 0, 1]
    let q : List Int := [0, -1, 0, 1]
    let pq := polyMul p q
    let leibnizRHS := polyAdd (polyMul p (polyDeriv q)) (polyMul q (polyDeriv p))
    (polyTrim (polyDeriv pq) == polyTrim leibnizRHS &&
     polyWronskian p q == polyWronskian p (polyAdd p q) &&
     !(polyWronskian p q).isEmpty &&
     4 * 4 == 3 * 5 + 1 &&
     4 + 5 - 2 == 7) = true := by
  decide

/-! ## Section 5: §6.7 Axiom Audit -/

#print axioms DiffDomain.wronskian_add_right
#print axioms DiffDomain.mason_stothers_abc_bound
#print axioms DiffDomain.mason_stothers_abc_symmetric
#print axioms DiffDomain.ramification_transfer_product_law
#print axioms DiffDomain.ramification_degree_conservation
#print axioms differential_abc_and_p931_demo

end DifferentialRamificationABC
