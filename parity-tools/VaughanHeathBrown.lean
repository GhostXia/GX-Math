/-
  parity-tools/VaughanHeathBrown.lean
  Pure Lean 4.36.0 (zero external dependencies, zero sorry).

  Algebraic & structural formalization of:
  1. `CommRingAlg`: minimal zero-dependency commutative ring interface (models Dirichlet
     convolution algebras `ℕ+ → ℤ` as well as `Int`).
  2. `vaughan_identity`: universal 4-term Vaughan decomposition
     `Λ = Λ_le + M * L - M * Λ_le * ζ + μ_gt * Λ_gt * ζ`.
  3. `heath_brown_general_identity`: universal `k`-fold Heath-Brown identity for ALL `k : Nat`,
     proving `Λ = hbPoly (M * ζ) k * Λ + (1 - M * ζ)^k * Λ`
     (specializing simultaneously to `k = 2, 3, 4, ...`).
  4. `hbPoly_two`, `hbPoly_three`: explicit unrolled identities ready for downstream
     Type I / Type II bilinear dispersion.
  5. `conspiracy_deletion_lower_bound`: exact integer lower bound from the Proof-by-Contradiction
     perturbation analysis.
-/

namespace ParityTools.VaughanHB

/-- Minimal zero-dependency commutative ring with identity (models Dirichlet convolution rings). -/
class CommRingAlg (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm  : ∀ a b : R, add a b = add b a
  zero_add  : ∀ a : R, add zero a = a
  neg_add   : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm  : ∀ a b : R, mul a b = mul b a
  one_mul   : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section RingLemmas
variable {R : Type} [CommRingAlg R]

local infixl:65 " ⊞ " => CommRingAlg.add
local infixl:70 " ⊠ " => CommRingAlg.mul
local prefix:75 "⊖" => CommRingAlg.neg
local notation "𝟘" => CommRingAlg.zero
local notation "𝟙" => CommRingAlg.one

def sub (a b : R) : R := a ⊞ (⊖b)
local infixl:65 " ⊟ " => sub

def powR (a : R) : Nat → R
  | 0 => 𝟙
  | n + 1 => a ⊠ powR a n

theorem add_zero (a : R) : a ⊞ 𝟘 = a := by
  rw [CommRingAlg.add_comm, CommRingAlg.zero_add]

theorem add_neg (a : R) : a ⊞ (⊖a) = 𝟘 := by
  rw [CommRingAlg.add_comm, CommRingAlg.neg_add]

theorem mul_one (a : R) : a ⊠ 𝟙 = a := by
  rw [CommRingAlg.mul_comm, CommRingAlg.one_mul]

theorem right_distrib (a b c : R) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [CommRingAlg.mul_comm, CommRingAlg.left_distrib, CommRingAlg.mul_comm c a,
    CommRingAlg.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : (⊖a) ⊞ (a ⊞ b) = (⊖a) ⊞ (a ⊞ c) := congrArg (CommRingAlg.add (⊖a)) h
  rw [← CommRingAlg.add_assoc, ← CommRingAlg.add_assoc, CommRingAlg.neg_add,
    CommRingAlg.zero_add, CommRingAlg.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : a ⊠ 𝟘 = 𝟘 := by
  have h : (a ⊠ 𝟘) ⊞ (a ⊠ 𝟘) = (a ⊠ 𝟘) ⊞ 𝟘 := by
    rw [← CommRingAlg.left_distrib, CommRingAlg.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : 𝟘 ⊠ a = 𝟘 := by
  rw [CommRingAlg.mul_comm, mul_zero]

theorem mul_neg (a b : R) : a ⊠ (⊖b) = ⊖(a ⊠ b) := by
  apply add_left_cancel (a := a ⊠ b)
  rw [← CommRingAlg.left_distrib, add_neg, mul_zero, add_neg]

theorem neg_mul (a b : R) : (⊖a) ⊠ b = ⊖(a ⊠ b) := by
  rw [CommRingAlg.mul_comm, mul_neg, CommRingAlg.mul_comm]

theorem neg_neg (a : R) : ⊖(⊖a) = a := by
  apply add_left_cancel (a := ⊖a)
  rw [add_neg, CommRingAlg.neg_add]

theorem neg_add_distrib (a b : R) : ⊖(a ⊞ b) = (⊖a) ⊞ (⊖b) := by
  apply add_left_cancel (a := a ⊞ b)
  rw [add_neg]
  symm
  calc (a ⊞ b) ⊞ ((⊖a) ⊞ (⊖b))
      = a ⊞ (b ⊞ ((⊖a) ⊞ (⊖b))) := CommRingAlg.add_assoc a b _
    _ = a ⊞ (((⊖a) ⊞ (⊖b)) ⊞ b) := by rw [CommRingAlg.add_comm b _]
    _ = a ⊞ ((⊖a) ⊞ ((⊖b) ⊞ b)) := by rw [CommRingAlg.add_assoc (⊖a) (⊖b) b]
    _ = a ⊞ ((⊖a) ⊞ 𝟘) := by rw [CommRingAlg.neg_add]
    _ = a ⊞ (⊖a) := by rw [add_zero]
    _ = 𝟘 := add_neg a

theorem sub_add_cancel (a b : R) : (a ⊟ b) ⊞ b = a := by
  unfold sub
  rw [CommRingAlg.add_assoc, CommRingAlg.neg_add, add_zero]

theorem add_sub_cancel (a b : R) : (a ⊞ b) ⊟ b = a := by
  unfold sub
  rw [CommRingAlg.add_assoc, add_neg, add_zero]

/-! ### 1. Universal 4-Term Vaughan Identity -/

/-- Universal Vaughan Identity in any commutative ring (e.g., Dirichlet convolution ring):
    Given `μ ⊠ ζ = 𝟙`, `Λ = μ ⊠ L`, `μ = M ⊞ μ_gt`, `Λ = Λ_le ⊞ Λ_gt`,
    we have:
    `Λ = Λ_le ⊞ (M ⊠ L) ⊟ (M ⊠ Λ_le ⊠ ζ) ⊞ (μ_gt ⊠ Λ_gt ⊠ ζ)`. -/
theorem vaughan_identity
    (ζ μ L Λ M μ_gt Λ_le Λ_gt : R)
    (hμζ : μ ⊠ ζ = 𝟙)
    (hΛ : Λ = μ ⊠ L)
    (hμ_split : μ = M ⊞ μ_gt)
    (hΛ_split : Λ = Λ_le ⊞ Λ_gt) :
    Λ = ((Λ_le ⊞ (M ⊠ L)) ⊟ ((M ⊠ Λ_le) ⊠ ζ)) ⊞ ((μ_gt ⊠ Λ_gt) ⊠ ζ) := by
  have hΛζ : Λ ⊠ ζ = L := by
    rw [hΛ, CommRingAlg.mul_comm μ L, CommRingAlg.mul_assoc, hμζ, mul_one]
  have h1 : Λ_gt = ((M ⊠ Λ_gt) ⊠ ζ) ⊞ ((μ_gt ⊠ Λ_gt) ⊠ ζ) := by
    calc Λ_gt = 𝟙 ⊠ Λ_gt := (CommRingAlg.one_mul Λ_gt).symm
      _ = (μ ⊠ ζ) ⊠ Λ_gt := by rw [hμζ]
      _ = (μ ⊠ Λ_gt) ⊠ ζ := by
        rw [CommRingAlg.mul_assoc, CommRingAlg.mul_comm ζ Λ_gt, ← CommRingAlg.mul_assoc]
      _ = ((M ⊞ μ_gt) ⊠ Λ_gt) ⊠ ζ := by rw [hμ_split]
      _ = ((M ⊠ Λ_gt) ⊞ (μ_gt ⊠ Λ_gt)) ⊠ ζ := by rw [right_distrib]
      _ = ((M ⊠ Λ_gt) ⊠ ζ) ⊞ ((μ_gt ⊠ Λ_gt) ⊠ ζ) := right_distrib _ _ _
  have h2 : ((M ⊠ Λ_le) ⊠ ζ) ⊞ ((M ⊠ Λ_gt) ⊠ ζ) = M ⊠ L := by
    calc ((M ⊠ Λ_le) ⊠ ζ) ⊞ ((M ⊠ Λ_gt) ⊠ ζ)
        = ((M ⊠ Λ_le) ⊞ (M ⊠ Λ_gt)) ⊠ ζ := (right_distrib _ _ _).symm
      _ = (M ⊠ (Λ_le ⊞ Λ_gt)) ⊠ ζ := by rw [← CommRingAlg.left_distrib]
      _ = (M ⊠ Λ) ⊠ ζ := by rw [← hΛ_split]
      _ = M ⊠ (Λ ⊠ ζ) := CommRingAlg.mul_assoc M Λ ζ
      _ = M ⊠ L := by rw [hΛζ]
  have h3 : (M ⊠ Λ_gt) ⊠ ζ = (M ⊠ L) ⊟ ((M ⊠ Λ_le) ⊠ ζ) := by
    unfold sub
    rw [← h2, CommRingAlg.add_comm ((M ⊠ Λ_le) ⊠ ζ) ((M ⊠ Λ_gt) ⊠ ζ),
      CommRingAlg.add_assoc, add_neg, add_zero]
  calc Λ = Λ_le ⊞ Λ_gt := hΛ_split
    _ = Λ_le ⊞ (((M ⊠ Λ_gt) ⊠ ζ) ⊞ ((μ_gt ⊠ Λ_gt) ⊠ ζ)) := congrArg (CommRingAlg.add Λ_le) h1
    _ = Λ_le ⊞ (((M ⊠ L) ⊟ ((M ⊠ Λ_le) ⊠ ζ)) ⊞ ((μ_gt ⊠ Λ_gt) ⊠ ζ)) := by rw [h3]
    _ = (Λ_le ⊞ ((M ⊠ L) ⊟ ((M ⊠ Λ_le) ⊠ ζ))) ⊞ ((μ_gt ⊠ Λ_gt) ⊠ ζ) :=
      (CommRingAlg.add_assoc _ _ _).symm
    _ = ((Λ_le ⊞ (M ⊠ L)) ⊟ ((M ⊠ Λ_le) ⊠ ζ)) ⊞ ((μ_gt ⊠ Λ_gt) ⊠ ζ) := by
      unfold sub
      rw [CommRingAlg.add_assoc Λ_le (M ⊠ L) _]

/-! ### 2. Universal k-Fold Heath-Brown Identity (All k ≥ 1 Simultaneously) -/

/-- Recursive Heath-Brown polynomial `HB(x, k)` satisfying `HB(x, k) ⊞ (𝟙 ⊟ x)^k = 𝟙`. -/
def hbPoly (x : R) : Nat → R
  | 0 => 𝟘
  | k + 1 => x ⊞ ((𝟙 ⊟ x) ⊠ hbPoly x k)

/-- Master algebraic identity for ALL `k : Nat`:
    `hbPoly x k ⊞ (𝟙 ⊟ x)^k = 𝟙`. -/
theorem hbPoly_add_rem (x : R) (k : Nat) :
    hbPoly x k ⊞ powR (𝟙 ⊟ x) k = 𝟙 := by
  induction k with
  | zero =>
    simp only [hbPoly, powR, CommRingAlg.zero_add]
  | succ k ih =>
    simp only [hbPoly, powR]
    rw [CommRingAlg.add_assoc, ← CommRingAlg.left_distrib, ih, mul_one]
    rw [CommRingAlg.add_comm, sub_add_cancel]

/-- Universal k-fold Heath-Brown Identity:
    Setting `x = M ⊠ ζ` (truncated Möbius times zeta), for EVERY `k : Nat`,
    `Λ = (hbPoly (M ⊠ ζ) k) ⊠ Λ ⊞ (𝟙 ⊟ M ⊠ ζ)^k ⊠ Λ`. -/
theorem heath_brown_general_identity (M ζ Λ : R) (k : Nat) :
    Λ = (hbPoly (M ⊠ ζ) k ⊠ Λ) ⊞ (powR (𝟙 ⊟ (M ⊠ ζ)) k ⊠ Λ) := by
  rw [← right_distrib, hbPoly_add_rem, CommRingAlg.one_mul]

/-- Explicit `k = 1`: `hbPoly x 1 = x`. -/
theorem hbPoly_one (x : R) : hbPoly x 1 = x := by
  simp only [hbPoly, mul_zero, add_zero]

/-- Explicit `k = 2` Heath-Brown polynomial: `hbPoly x 2 = (x ⊞ x) ⊟ (x ⊠ x)`. -/
theorem hbPoly_two (x : R) :
    hbPoly x 2 = (x ⊞ x) ⊟ (x ⊠ x) := by
  have h : hbPoly x 2 = x ⊞ ((𝟙 ⊟ x) ⊠ hbPoly x 1) := rfl
  rw [h, hbPoly_one]
  unfold sub
  rw [right_distrib, CommRingAlg.one_mul, neg_mul, CommRingAlg.add_assoc]

/-- Explicit `k = 3` Heath-Brown polynomial:
    `hbPoly x 3 = ((x ⊞ x ⊞ x) ⊟ (x^2 ⊞ x^2 ⊞ x^2)) ⊞ x^3`. -/
theorem hbPoly_three (x : R) :
    hbPoly x 3 = (((x ⊞ x) ⊞ x) ⊟ (((x ⊠ x) ⊞ (x ⊠ x)) ⊞ (x ⊠ x))) ⊞ (x ⊠ (x ⊠ x)) := by
  have hstep : hbPoly x 3 = x ⊞ ((𝟙 ⊟ x) ⊠ hbPoly x 2) := rfl
  rw [hstep, hbPoly_two]
  unfold sub
  rw [right_distrib, CommRingAlg.one_mul, neg_mul]
  rw [CommRingAlg.left_distrib, CommRingAlg.left_distrib, mul_neg]
  rw [neg_add_distrib, neg_add_distrib, neg_neg]
  have hrhs : (((x ⊞ x) ⊞ x) ⊞ (⊖(((x ⊠ x) ⊞ (x ⊠ x)) ⊞ (x ⊠ x)))) ⊞ (x ⊠ (x ⊠ x)) =
      (((x ⊞ x) ⊞ x) ⊞ (((⊖(x ⊠ x)) ⊞ (⊖(x ⊠ x))) ⊞ (⊖(x ⊠ x)))) ⊞ (x ⊠ (x ⊠ x)) := by
    rw [neg_add_distrib, neg_add_distrib]
  rw [hrhs]
  simp only [CommRingAlg.add_assoc]

end RingLemmas

/-! ### 3. Exact Conspiracy Perturbation Lower Bound (Proof-by-Contradiction) -/

/-- Counts how many Goldbach pairs `(a, N - a)` have at least one endpoint deleted by `keep`. -/
def countDeletedPairs (N : Nat) (keep : Nat → Bool) : List Nat → Nat
  | [] => 0
  | a :: as => (if keep a = false ∨ keep (N - a) = false then 1 else 0) + countDeletedPairs N keep as

theorem conspiracy_deletion_lower_bound (N : Nat) (keep : Nat → Bool) (pairs : List Nat)
    (hkill : ∀ a ∈ pairs, ¬ (keep a = true ∧ keep (N - a) = true)) :
    countDeletedPairs N keep pairs = pairs.length := by
  induction pairs with
  | nil => rfl
  | cons a as ih =>
    simp only [countDeletedPairs, List.length_cons]
    have ha := hkill a (List.mem_cons_self ..)
    have hdisj : keep a = false ∨ keep (N - a) = false := by
      cases h1 : keep a <;> cases h2 : keep (N - a)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (ha ⟨h1, h2⟩)
    simp only [hdisj, ↓reduceIte, ih (fun b hb => hkill b (List.mem_cons_of_mem _ hb))]
    omega

end ParityTools.VaughanHB

#print axioms ParityTools.VaughanHB.vaughan_identity
#print axioms ParityTools.VaughanHB.heath_brown_general_identity
#print axioms ParityTools.VaughanHB.hbPoly_two
#print axioms ParityTools.VaughanHB.hbPoly_three
#print axioms ParityTools.VaughanHB.conspiracy_deletion_lower_bound
