/-
  P364FromOpenAIEMW.lean — Direction L: Conditional Interface to OpenAI Family 385
  EMW Preprint (Theorem 15.4 + Proposition 16.1) with Kernel-Certified Reduction
  of All 46 Step-1 and 15 Step-2 Candidate Powerful Pairs.

  Upstream source (unreviewed preprint, NO upstream Lean formalization of EMW):
    openai/math commit d8a83e9 (merged 2026-12-15), Family 385:
    "The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions"
    (December 14, 2026), specifically:
      - Theorem 1.1 (`\label{I:main}`): No 3-term powerful AP with step d ∈ {1, 2}
      - Theorem 15.4 (`\label{A:cut}`): n * s^3 < 2^{112.15} (< 2^{114}) for d = 1
      - Proposition 16.1 (`\label{V:finite}`): Exactly 46 powerful pairs (n, n+1)
        with 4 ∣ n and n * s^3 ≤ 2^{114}, recorded in verification/computations/verify/pairs.tsv
      - Step d = 2: Theorem 15.4 gives n * s^3 < 2^{127.35} << 3 * 2^{126}, and
        Proposition 16.1 gives exactly 15 odd powerful pairs (n, n+2) with
        n * s^3 ≤ 3 * 2^{126}, recorded in verification/computations/step2/pairs.json

  CRITICAL HONEST BOUNDARY:
    1. OpenAI's own Lean 4 formalization in Family 385 (`lean/docs/385.md`) covers
       ONLY Beal's conjecture and Fermat's Last Theorem — NOT EMW / Erdős #364.
    2. Section 3–14 of the EMW preprint (arithmetic tensor geometry / spectral
       inequality) is an unreviewed 701 KB LaTeX manuscript. Thus Theorem 15.4
       is taken here strictly as an EXPLICIT conditional interface hypothesis
       (`OAI_EMW_Theorem15_4_Step1` / `OAI_EMW_Theorem15_4_Exact`).
    3. Proposition 16.1's exhaustiveness of the 46 pairs (`n * s^3 ≤ 2^{114}`)
       relies on an external C++ ideal-lattice search and is likewise taken as an
       EXPLICIT conditional interface hypothesis (`OAI_EMW_Prop16_1_Completeness`).
    4. What IS 100% UNCONDITIONALLY proved by the Lean 4.36.0 kernel here:
       - Parity forcing: every centered powerful triple (n-1, n, n+1) satisfies 4 ∣ n;
       - Canonical powerful decomposition: every powerful n admits n = r^2 * s^3 with s squarefree;
       - Pure-Nat Lucas–Pratt primality soundness (`isPrime_of_lucas`, zero Mathlib);
       - Full kernel verification of all 106 primes in the recursive Pratt DAG (up to 23 digits);
       - Full kernel verification of all 46 rows of `pairs.tsv` (`n = a^2 b^3`, `n+1 = c^2 d^3`,
         `4 ∣ n`, `n * b^3 ≤ 2^114`, and exact simple prime divisor `p ∥ (n - 1)`);
       - Unconditional elimination `openAI_EMW_46_pairs_no_triple`: NONE of the 46 pairs
         extends to a consecutive powerful triple;
       - Unconditional step-2 parity forcing (`step2_triple_odd`: every step-2 triple center is odd);
       - Full kernel verification of all 15 rows of `step2/pairs.json` (`n = a^2 b^3`,
         `n+2 = c^2 d^3`, `n` odd, `n * b^3 ≤ 3 * 2^126`, exact simple prime divisor
         `p ∥ (n - 2)`), and unconditional elimination of all 15 centers;
       - Exact conditional closure `p364_no_triple_of_oai_emw` / `..._exact`, the step-2 closure
         `p364_no_step2_triple_of_oai_emw`, and the combined d ∈ {1, 2} closure
         `p364_oai_theorem1_1_steps_1_and_2` (conditional on four explicit hypotheses).

  Zero dependencies: pure Lean 4.36.0, no `import`, no Mathlib, no `Real`,
  no `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P364FromOpenAIEMW

/-! ## Section 1: Core Definitions and Unconditional Parity / Decomposition -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsPowerful (n : Nat) : Prop :=
  0 < n ∧ ∀ p : Nat, IsPrime p → p ∣ n → p * p ∣ n

def IsPowerfulTriple (x : Nat) : Prop :=
  IsPowerful x ∧ IsPowerful (x + 1) ∧ IsPowerful (x + 2)

def IsCenteredPowerfulTriple (n : Nat) : Prop :=
  1 < n ∧ IsPowerful (n - 1) ∧ IsPowerful n ∧ IsPowerful (n + 1)

def Squarefree (s : Nat) : Prop :=
  0 < s ∧ ∀ p : Nat, IsPrime p → ¬ (p * p ∣ s)

def CanonicalPowerfulDecomp (n r s : Nat) : Prop :=
  0 < r ∧ Squarefree s ∧ n = r * r * (s * s * s)

theorem isPowerfulTriple_iff_centered (x : Nat) :
    IsPowerfulTriple x ↔ IsCenteredPowerfulTriple (x + 1) := by
  constructor
  · intro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, h1, h2⟩
    · have hx : 0 < x := h0.1
      omega
    · simpa using h0
  · intro ⟨hn, hm, h0, hp⟩
    refine ⟨?_, h0, hp⟩
    simpa using hm

theorem prime_2 : IsPrime 2 := by
  refine ⟨by omega, ?_⟩
  intro d hd
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  omega

/-- Unconditional parity forcing: in any consecutive powerful triple (n-1, n, n+1),
    we must have 4 ∣ n. -/
theorem centered_triple_four_dvd {n : Nat} (h : IsCenteredPowerfulTriple n) : 4 ∣ n := by
  rcases h with ⟨hn, hnm1, hn_pow, hnp1⟩
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · exact Nat.dvd_of_mod_eq_zero h0
  · have h2dvd : 2 ∣ n + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h4dvd : 4 ∣ n + 1 := hnp1.2 2 prime_2 h2dvd
    omega
  · have h2dvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
    have h4dvd : 4 ∣ n := hn_pow.2 2 prime_2 h2dvd
    omega
  · have h2dvd : 2 ∣ n - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h4dvd : 4 ∣ n - 1 := hnm1.2 2 prime_2 h2dvd
    omega

/-- Unconditional simple-prime-factor obstruction: if p is prime, p ∣ m, and p^2 ∤ m,
    then m is not powerful. -/
theorem not_powerful_of_exact_prime {m p : Nat}
    (hp : IsPrime p) (hdvd : p ∣ m) (hndvd : ¬ (p * p ∣ m)) : ¬ IsPowerful m := by
  intro hm
  exact hndvd (hm.2 p hp hdvd)

/-! ## Section 2: Elementary Divisibility and Canonical Powerful Decomposition -/

private theorem exists_prime_dvd_of_gt_one : ∀ n : Nat, 1 < n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · unfold IsPrime at hp
      have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        by_cases h : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
        · exfalso; exact hp ⟨by omega, h⟩
        · rcases Classical.not_forall.mp h with ⟨d, hd⟩
          have h1 := Classical.not_imp.mp hd
          exact ⟨d, h1.1, fun heq => h1.2 (Or.inl heq), fun heq => h1.2 (Or.inr heq)⟩
      rcases hex with ⟨d, hdn, hd1, hdn_ne⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
      have hd_gt1 : 1 < d := by omega
      have hd_lt : d < n := by omega
      rcases ih d hd_lt hd_gt1 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdn⟩

private theorem prime_dvd_mul_aux : ∀ a : Nat, ∀ p b : Nat,
    IsPrime p → p ∣ a * b → ¬ (p ∣ a) → p ∣ b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro p b hp hab hna
    have ha_pos : 0 < a := by
      by_cases h0 : a = 0
      · subst h0; exfalso; exact hna (Nat.dvd_zero p)
      · omega
    by_cases hlt : a < p
    · by_cases ha1 : a = 1
      · subst ha1; simpa using hab
      · have hrem_pos : 0 < p % a := by
          by_cases h0 : p % a = 0
          · have hadvd : a ∣ p := Nat.dvd_of_mod_eq_zero h0
            rcases hp.2 a hadvd with h1 | h2
            · omega
            · omega
          · omega
        have hrem_lt : p % a < a := Nat.mod_lt p ha_pos
        have hdiv_eq : a * (p / a) + p % a = p := Nat.div_add_mod p a
        have hrb : p ∣ (p % a) * b := by
          rcases hab with ⟨k, hk⟩
          have heq : a * (p / a) * b + (p % a) * b = p * b := by
            have := congrArg (· * b) hdiv_eq
            simpa [Nat.add_mul] using this
          have h1 : a * (p / a) * b = (p / a) * (a * b) := by
            rw [Nat.mul_comm a (p / a), Nat.mul_assoc]
          rw [h1, hk] at heq
          have h2 : (p / a) * (p * k) = p * ((p / a) * k) := by
            rw [Nat.mul_left_comm]
          rw [h2] at heq
          have hle : (p / a) * k ≤ b := by
            have hp_pos : 0 < p := by have := hp.1; omega
            have hmul_le : p * ((p / a) * k) ≤ p * b := by omega
            exact Nat.le_of_mul_le_mul_left hmul_le hp_pos
          refine ⟨b - (p / a) * k, ?_⟩
          have hsub : p * (b - (p / a) * k) = p * b - p * ((p / a) * k) :=
            Nat.mul_sub_left_distrib p b ((p / a) * k)
          omega
        have hnrem : ¬ (p ∣ p % a) := by
          intro hd
          have hle : p ≤ p % a := Nat.le_of_dvd hrem_pos hd
          omega
        exact ih (p % a) hrem_lt p b hp hrb hnrem
    · have hp_pos : 0 < p := by have := hp.1; omega
      have hrem_lt_p : a % p < p := Nat.mod_lt a hp_pos
      have hrem_lt_a : a % p < a := by omega
      have hdiv_eq : p * (a / p) + a % p = a := Nat.div_add_mod a p
      have hrb : p ∣ (a % p) * b := by
        have heq : p * (a / p) * b + (a % p) * b = a * b := by
          have := congrArg (· * b) hdiv_eq
          simpa [Nat.add_mul] using this
        have h1 : p ∣ p * (a / p) * b := ⟨(a / p) * b, by rw [Nat.mul_assoc]⟩
        exact (Nat.dvd_add_right h1).mp (by rw [heq]; exact hab)
      have hnrem : ¬ (p ∣ a % p) := by
        intro hd
        have h1 : p ∣ p * (a / p) := Nat.dvd_mul_right p (a / p)
        exact hna (by rw [← hdiv_eq]; exact Nat.dvd_add h1 hd)
      exact ih (a % p) hrem_lt_a p b hp hrb hnrem

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr (prime_dvd_mul_aux a p b hp h ha)

/-- Every powerful integer n admits a canonical representation n = r^2 * s^3 with s squarefree. -/
theorem powerful_has_canonical_decomp : ∀ n : Nat, IsPowerful n →
    ∃ r s : Nat, CanonicalPowerfulDecomp n r s := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1
      refine ⟨1, 1, by omega, ⟨by omega, ?_⟩, rfl⟩
      intro p hp hpp
      have hle : p * p ≤ 1 := Nat.le_of_dvd (by omega) hpp
      have hp2 : 2 ≤ p := hp.1
      have : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2
      omega
    · have hgt1 : 1 < n := by have := hn.1; omega
      rcases exists_prime_dvd_of_gt_one n hgt1 with ⟨p, hp, hpn⟩
      have hp2 : 2 ≤ p := hp.1
      have hp2_dvd : p * p ∣ n := hn.2 p hp hpn
      rcases hp2_dvd with ⟨m, hm⟩
      have hm_pos : 0 < m := by
        by_cases h0 : m = 0
        · subst h0; simp at hm; have := hn.1; omega
        · omega
      have hm_lt : m < n := by
        have h4 : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2
        have h4m : 4 * m ≤ p * p * m := Nat.mul_le_mul_right m h4
        omega
      by_cases hpm : p ∣ m
      · rcases hpm with ⟨k, hk⟩
        have hk_pos : 0 < k := by
          by_cases h0 : k = 0
          · subst h0; simp at hk; omega
          · omega
        by_cases hpk : p ∣ k
        · have hm_pow : IsPowerful m := by
            refine ⟨hm_pos, ?_⟩
            intro q hq hqm
            by_cases hqp : q = p
            · subst hqp
              rcases hpk with ⟨t, ht⟩
              exact ⟨t, by rw [hk, ht, Nat.mul_assoc]⟩
            · have hqn : q ∣ n := Nat.dvd_trans hqm ⟨p * p, by rw [hm, Nat.mul_comm]⟩
              have hq2n : q * q ∣ n := hn.2 q hq hqn
              have hnqp : ¬ (q ∣ p) := by
                intro hd
                rcases hp.2 q hd with hq1 | hqeq
                · have := hq.1; omega
                · exact hqp hqeq
              have hnqp2 : ¬ (q ∣ p * p) := by
                intro hd
                rcases prime_dvd_mul hq hd with ha | hb
                · exact hnqp ha
                · exact hnqp hb
              rcases hq2n with ⟨u, hu⟩
              rcases hqm with ⟨m1, hm1⟩
              have hq_pm1 : q ∣ p * p * m1 := by
                have heq : q * (q * u) = q * (p * p * m1) := by
                  rw [← Nat.mul_assoc, ← hu, hm, hm1, Nat.mul_left_comm]
                have hq_pos : 0 < q := by have := hq.1; omega
                have hcancel : q * u = p * p * m1 := Nat.eq_of_mul_eq_mul_left hq_pos heq
                exact ⟨u, hcancel.symm⟩
              rcases prime_dvd_mul hq hq_pm1 with hbad | hqm1
              · exact False.elim (hnqp2 hbad)
              · rcases hqm1 with ⟨m2, hm2⟩
                exact ⟨m2, by rw [hm1, hm2, Nat.mul_assoc]⟩
          rcases ih m hm_lt hm_pow with ⟨r, s, hr, hs, hms⟩
          refine ⟨p * r, s, Nat.mul_pos (by omega) hr, hs, ?_⟩
          rw [hm, hms]
          have hmul : (p * r) * (p * r) = p * p * (r * r) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm r p r, ← Nat.mul_assoc]
          rw [hmul]
          simp only [Nat.mul_assoc]
        · have hk_lt : k < n := by
            have : k ≤ m := by rw [hk]; exact Nat.le_mul_of_pos_left k (by omega)
            omega
          have hne_pk : n = p * p * p * k := by
            rw [hm, hk]
            simp only [Nat.mul_assoc]
          have hk_pow : IsPowerful k := by
            refine ⟨hk_pos, ?_⟩
            intro q hq hqk
            have hqp : q ≠ p := by
              intro hEq; subst hEq; exact hpk hqk
            have hnqp : ¬ (q ∣ p) := by
              intro hd
              rcases hp.2 q hd with hq1 | hqeq
              · have := hq.1; omega
              · exact hqp hqeq
            have hnqp3 : ¬ (q ∣ p * p * p) := by
              intro hd
              rcases prime_dvd_mul hq hd with h12 | h3
              · rcases prime_dvd_mul hq h12 with ha | hb
                · exact hnqp ha
                · exact hnqp hb
              · exact hnqp h3
            have hqn : q ∣ n := Nat.dvd_trans hqk ⟨p * p * p, by rw [hne_pk, Nat.mul_comm]⟩
            have hq2n : q * q ∣ n := hn.2 q hq hqn
            rcases hq2n with ⟨u, hu⟩
            rcases hqk with ⟨k1, hk1⟩
            have hq_pk1 : q ∣ p * p * p * k1 := by
              have heq : q * (q * u) = q * (p * p * p * k1) := by
                rw [← Nat.mul_assoc, ← hu, hne_pk, hk1, Nat.mul_left_comm]
              have hq_pos : 0 < q := by have := hq.1; omega
              have hcancel : q * u = p * p * p * k1 := Nat.eq_of_mul_eq_mul_left hq_pos heq
              exact ⟨u, hcancel.symm⟩
            rcases prime_dvd_mul hq hq_pk1 with hbad | hqk1
            · exact False.elim (hnqp3 hbad)
            · rcases hqk1 with ⟨k2, hk2⟩
              exact ⟨k2, by rw [hk1, hk2, Nat.mul_assoc]⟩
          rcases ih k hk_lt hk_pow with ⟨r, s, hr, hs, hks⟩
          have hnps : ¬ (p ∣ s) := by
            intro hps
            have hps3 : p ∣ s * s * s :=
              Nat.dvd_trans hps (Nat.dvd_trans (Nat.dvd_mul_right s s) (Nat.dvd_mul_right (s * s) s))
            have hpk_bad : p ∣ k := by
              rw [hks]
              exact Nat.dvd_trans hps3 (Nat.dvd_mul_left (s * s * s) (r * r))
            exact hpk hpk_bad
          refine ⟨r, p * s, hr, ⟨Nat.mul_pos (by omega) hs.1, ?_⟩, ?_⟩
          · intro q hq hq2ps
            by_cases hqp : q = p
            · subst hqp
              rcases hq2ps with ⟨u, hu⟩
              have hq_pos : 0 < q := by omega
              have hcancel : q * u = s := Nat.eq_of_mul_eq_mul_left hq_pos (by
                rw [← Nat.mul_assoc, ← hu])
              exact hnps ⟨u, hcancel.symm⟩
            · have hnqp : ¬ (q ∣ p) := by
                intro hd
                rcases hp.2 q hd with hq1 | hqeq
                · have := hq.1; omega
                · exact hqp hqeq
              have hqs : q ∣ s := by
                have hqps : q ∣ p * s := Nat.dvd_trans (Nat.dvd_mul_right q q) hq2ps
                rcases prime_dvd_mul hq hqps with hbad | hok
                · exact False.elim (hnqp hbad)
                · exact hok
              rcases hq2ps with ⟨u, hu⟩
              rcases hqs with ⟨s1, hs1⟩
              have hq_ps1 : q ∣ p * s1 := by
                have heq : q * (q * u) = q * (p * s1) := by
                  rw [← Nat.mul_assoc, ← hu, hs1, Nat.mul_left_comm]
                have hq_pos : 0 < q := by have := hq.1; omega
                have hcancel : q * u = p * s1 := Nat.eq_of_mul_eq_mul_left hq_pos heq
                exact ⟨u, hcancel.symm⟩
              rcases prime_dvd_mul hq hq_ps1 with hbad | hqs1
              · exact False.elim (hnqp hbad)
              · rcases hqs1 with ⟨s2, hs2⟩
                exact hs.2 q hq ⟨s2, by rw [hs1, hs2, Nat.mul_assoc]⟩
          · rw [hne_pk, hks]
            have h3 : (p * s) * (p * s) * (p * s) = p * p * p * (s * s * s) := by
              have h2 : (p * s) * (p * s) = p * p * (s * s) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm s p s, ← Nat.mul_assoc]
              rw [h2, Nat.mul_assoc, Nat.mul_left_comm (s * s) p s, ← Nat.mul_assoc, ← Nat.mul_assoc]
            rw [h3, Nat.mul_left_comm (r * r) (p * p * p) (s * s * s)]
      · have hm_pow : IsPowerful m := by
          refine ⟨hm_pos, ?_⟩
          intro q hq hqm
          have hqp : q ≠ p := by intro hEq; subst hEq; exact hpm hqm
          have hnqp : ¬ (q ∣ p) := by
            intro hd
            rcases hp.2 q hd with hq1 | hqeq
            · have := hq.1; omega
            · exact hqp hqeq
          have hnqp2 : ¬ (q ∣ p * p) := by
            intro hd
            rcases prime_dvd_mul hq hd with ha | hb
            · exact hnqp ha
            · exact hnqp hb
          have hqn : q ∣ n := Nat.dvd_trans hqm ⟨p * p, by rw [hm, Nat.mul_comm]⟩
          have hq2n : q * q ∣ n := hn.2 q hq hqn
          rcases hq2n with ⟨u, hu⟩
          rcases hqm with ⟨m1, hm1⟩
          have hq_pm1 : q ∣ p * p * m1 := by
            have heq : q * (q * u) = q * (p * p * m1) := by
              rw [← Nat.mul_assoc, ← hu, hm, hm1, Nat.mul_left_comm]
            have hq_pos : 0 < q := by have := hq.1; omega
            have hcancel : q * u = p * p * m1 := Nat.eq_of_mul_eq_mul_left hq_pos heq
            exact ⟨u, hcancel.symm⟩
          rcases prime_dvd_mul hq hq_pm1 with hbad | hqm1
          · exact False.elim (hnqp2 hbad)
          · rcases hqm1 with ⟨m2, hm2⟩
            exact ⟨m2, by rw [hm1, hm2, Nat.mul_assoc]⟩
        rcases ih m hm_lt hm_pow with ⟨r, s, hr, hs, hms⟩
        refine ⟨p * r, s, Nat.mul_pos (by omega) hr, hs, ?_⟩
        rw [hm, hms]
        have hmul : (p * r) * (p * r) = p * p * (r * r) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm r p r, ← Nat.mul_assoc]
        rw [hmul]
        simp only [Nat.mul_assoc]

/-! ## Section 3: Pure-Nat Lucas–Pratt Primality Engine (Zero Mathlib) -/

/-- Structurally recursive binary modular exponentiation (reduces by `rfl` in Lean's kernel). -/
def modPowFuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, base, exp, m =>
    if exp = 0 then 1 % m
    else
      let half := modPowFuel fuel ((base * base) % m) (exp / 2) m
      if exp % 2 = 1 then (base * half) % m else half

private theorem pow_mod_eq (base exp m : Nat) :
    (base % m) ^ exp % m = base ^ exp % m := by
  induction exp with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem modPowFuel_eq_pow_mod : ∀ fuel base exp m : Nat,
    exp < 2 ^ fuel →
    modPowFuel fuel base exp m = base ^ exp % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro base exp m hlt
    have hexp0 : exp = 0 := by simp at hlt; omega
    subst hexp0
    simp [modPowFuel]
  | succ k ih =>
    intro base exp m hlt
    simp only [modPowFuel]
    by_cases h0 : exp = 0
    · subst h0; simp
    · simp only [h0, ite_false]
      have hdiv_lt : exp / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hlt
        omega
      have hhalf : modPowFuel k ((base * base) % m) (exp / 2) m = (base * base) ^ (exp / 2) % m := by
        rw [ih ((base * base) % m) (exp / 2) m hdiv_lt, pow_mod_eq]
      rw [hhalf]
      have hsq : (base * base) ^ (exp / 2) = base ^ (2 * (exp / 2)) := by
        rw [← Nat.pow_two, ← Nat.pow_mul]
      rw [hsq]
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, ite_true]
        have hexp : base ^ exp = base * base ^ (2 * (exp / 2)) := by
          have he : exp = 2 * (exp / 2) + 1 := by omega
          calc base ^ exp
              = base ^ (2 * (exp / 2) + 1) := congrArg (base ^ ·) he
            _ = base ^ (2 * (exp / 2)) * base := Nat.pow_succ _ _
            _ = base * base ^ (2 * (exp / 2)) := Nat.mul_comm _ _
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← hexp]
      · simp only [hodd, ite_false]
        have he : exp = 2 * (exp / 2) := by omega
        exact congrArg (fun t => base ^ t % m) he.symm

def factorProd : List (Nat × Nat) → Nat
  | [] => 1
  | (q, e) :: rest => q ^ e * factorProd rest

private theorem prime_dvd_pow {p q e : Nat} (hp : IsPrime p) (h : p ∣ q ^ e) : p ∣ q := by
  induction e with
  | zero =>
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) h
    have := hp.1; omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

private theorem prime_dvd_factorProd {p : Nat} (hp : IsPrime p) :
    ∀ factors : List (Nat × Nat),
      (∀ q e, (q, e) ∈ factors → IsPrime q ∧ 0 < e) →
      p ∣ factorProd factors →
      ∃ e : Nat, (p, e) ∈ factors := by
  intro factors
  induction factors with
  | nil =>
    intro _ hdvd
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hdvd
    have := hp.1; omega
  | cons hd tl ih =>
    rcases hd with ⟨q, e⟩
    intro hprimes hdvd
    simp only [factorProd] at hdvd
    rcases prime_dvd_mul hp hdvd with h1 | h2
    · have hpq : p ∣ q := prime_dvd_pow hp h1
      have hq : IsPrime q := (hprimes q e (by simp)).1
      rcases hq.2 p hpq with hp1 | hpeq
      · have := hp.1; omega
      · subst hpeq
        exact ⟨e, by simp⟩
    · have htl : ∀ q' e', (q', e') ∈ tl → IsPrime q' ∧ 0 < e' :=
        fun q' e' hm => hprimes q' e' (List.mem_cons_of_mem _ hm)
      rcases ih htl h2 with ⟨e', he'⟩
      exact ⟨e', List.mem_cons_of_mem _ he'⟩

private theorem exists_min_pos (P : Nat → Prop) (h : ∃ k : Nat, 0 < k ∧ P k) :
    ∃ m : Nat, 0 < m ∧ P m ∧ ∀ j : Nat, 0 < j → j < m → ¬ P j := by
  rcases h with ⟨k, hk_pos, hPk⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hmin : ∀ j : Nat, 0 < j → j < k → ¬ P j
    · exact ⟨k, hk_pos, hPk, hmin⟩
    · rcases Classical.not_forall.mp hmin with ⟨j, hj⟩
      have h1 := Classical.not_imp.mp hj
      have h2 := Classical.not_imp.mp h1.2
      have hPj : P j := Classical.not_not.mp h2.2
      exact ih j h2.1 h1.1 hPj

/-- Pigeonhole principle on Nat: there is no injective map from {0..n} to {0..n-1}. -/
private theorem no_inj_succ : ∀ n : Nat, ∀ f : Nat → Nat,
    (∀ i, i < n + 1 → f i < n) →
    (∀ i j, i < n + 1 → j < n + 1 → f i = f j → i = j) →
    False := by
  intro n
  induction n with
  | zero =>
    intro f hlt _
    have := hlt 0 (by omega)
    omega
  | succ k ih =>
    intro f hlt hinj
    by_cases hhit : ∃ i, i < k + 1 ∧ f i = k
    · rcases hhit with ⟨i0, hi0, hfi0⟩
      let g : Nat → Nat := fun i => if i = i0 then f (k + 1) else f i
      apply ih g
      · intro i hi
        dsimp only [g]
        by_cases heq : i = i0
        · simp only [heq, ite_true]
          have h1 : f (k + 1) < k + 1 := hlt (k + 1) (by omega)
          have hne : f (k + 1) ≠ k := by
            intro hfk
            have : k + 1 = i0 := hinj (k + 1) i0 (by omega) (by omega) (by rw [hfk, hfi0])
            omega
          omega
        · simp only [heq, ite_false]
          have h1 : f i < k + 1 := hlt i (by omega)
          have hne : f i ≠ k := by
            intro hfi
            have : i = i0 := hinj i i0 (by omega) (by omega) (by rw [hfi, hfi0])
            exact heq this
          omega
      · intro i j hi hj hgf
        dsimp only [g] at hgf
        by_cases h1 : i = i0 <;> by_cases h2 : j = i0
        · rw [h1, h2]
        · simp only [h1, h2, ite_true, ite_false] at hgf
          have := hinj (k + 1) j (by omega) (by omega) hgf
          omega
        · simp only [h1, h2, ite_true, ite_false] at hgf
          have := hinj i (k + 1) (by omega) (by omega) hgf
          omega
        · simp only [h1, h2, ite_false] at hgf
          exact hinj i j (by omega) (by omega) hgf
    · apply ih f
      · intro i hi
        have h1 : f i < k + 1 := hlt i (by omega)
        have hne : f i ≠ k := fun hfk => hhit ⟨i, hi, hfk⟩
        omega
      · intro i j hi hj hfeq
        exact hinj i j (by omega) (by omega) hfeq

/-- Pure-Nat Lucas–Pratt primality theorem (100% unconditional, zero Mathlib). -/
theorem isPrime_of_lucas (p g fuel : Nat) (hp : 2 < p)
    (hfuel : p - 1 < 2 ^ fuel)
    (hfermat : modPowFuel fuel g (p - 1) p = 1)
    (factors : List (Nat × Nat))
    (hprod : factorProd factors = p - 1)
    (hprimes : ∀ q e, (q, e) ∈ factors → IsPrime q ∧ 0 < e)
    (horder : ∀ q e, (q, e) ∈ factors → modPowFuel fuel g ((p - 1) / q) p ≠ 1) :
    IsPrime p := by
  have hg_fermat : g ^ (p - 1) % p = 1 := by
    rw [← modPowFuel_eq_pow_mod fuel g (p - 1) p hfuel]; exact hfermat
  rcases exists_min_pos (fun k => g ^ k % p = 1) ⟨p - 1, by omega, hg_fermat⟩ with
    ⟨m, hm_pos, hgm, hm_min⟩
  have hm_dvd : m ∣ p - 1 := by
    have hdiv : m * ((p - 1) / m) + (p - 1) % m = p - 1 := Nat.div_add_mod (p - 1) m
    have hrem : g ^ ((p - 1) % m) % p = 1 := by
      have h1 : g ^ (m * ((p - 1) / m)) % p = 1 := by
        rw [Nat.pow_mul, ← pow_mod_eq, hgm, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
      have h2 : (g ^ (m * ((p - 1) / m)) * g ^ ((p - 1) % m)) % p = 1 := by
        rw [← Nat.pow_add, hdiv]; exact hg_fermat
      rw [Nat.mul_mod, h1, Nat.one_mul, Nat.mod_mod] at h2
      exact h2
    by_cases hrem0 : (p - 1) % m = 0
    · exact Nat.dvd_of_mod_eq_zero hrem0
    · exfalso
      exact hm_min ((p - 1) % m) (by omega) (Nat.mod_lt (p - 1) hm_pos) hrem
  have hm_eq : m = p - 1 := by
    rcases hm_dvd with ⟨c, hc⟩
    by_cases hc1 : c = 1
    · rw [hc1, Nat.mul_one] at hc; exact hc.symm
    · have hc_gt1 : 1 < c := by
        by_cases hc0 : c = 0
        · rw [hc0, Nat.mul_zero] at hc; omega
        · omega
      rcases exists_prime_dvd_of_gt_one c hc_gt1 with ⟨q, hq, hqc⟩
      have hq_dvd_pm1 : q ∣ p - 1 := Nat.dvd_trans hqc ⟨m, by rw [hc, Nat.mul_comm]⟩
      have hq_in : ∃ e, (q, e) ∈ factors :=
        prime_dvd_factorProd hq factors hprimes (by rw [hprod]; exact hq_dvd_pm1)
      rcases hq_in with ⟨e, hqe⟩
      have hbad : modPowFuel fuel g ((p - 1) / q) p ≠ 1 := horder q e hqe
      exfalso; apply hbad
      have hdiv_le : (p - 1) / q ≤ p - 1 := Nat.div_le_self (p - 1) q
      rw [modPowFuel_eq_pow_mod fuel g ((p - 1) / q) p (by omega)]
      rcases hqc with ⟨c1, hc1_eq⟩
      have hquot : (p - 1) / q = m * c1 := by
        have hq_pos : 0 < q := by have := hq.1; omega
        have heq : p - 1 = q * (m * c1) := by
          rw [hc, hc1_eq, Nat.mul_left_comm]
        rw [heq, Nat.mul_div_right _ hq_pos]
      rw [hquot, Nat.pow_mul, ← pow_mod_eq, hgm, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
  have hpow_ne_zero : ∀ k, k < p - 1 → g ^ k % p ≠ 0 := by
    intro k hk h0
    have hmul : (g ^ k * g ^ (p - 1 - k)) % p = 0 := by
      rw [Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod]
    have hadd : k + (p - 1 - k) = p - 1 := by omega
    rw [← Nat.pow_add, hadd] at hmul
    omega
  have hpow_inj : ∀ i j, i < p - 1 → j < p - 1 → g ^ i % p = g ^ j % p → i = j := by
    intro i j hi hj heq
    by_cases hlt : i < j
    · exfalso
      have h1 : (g ^ i * g ^ (p - 1 - i)) % p = (g ^ j * g ^ (p - 1 - i)) % p := by
        rw [Nat.mul_mod, heq, ← Nat.mul_mod]
      have hL : i + (p - 1 - i) = p - 1 := by omega
      have hR : j + (p - 1 - i) = (p - 1) + (j - i) := by omega
      rw [← Nat.pow_add, hL, hg_fermat, ← Nat.pow_add, hR, Nat.pow_add, Nat.mul_mod,
          hg_fermat, Nat.one_mul, Nat.mod_mod] at h1
      exact hm_min (j - i) (by omega) (by omega) h1.symm
    · by_cases hgt : j < i
      · exfalso
        have h1 : (g ^ j * g ^ (p - 1 - j)) % p = (g ^ i * g ^ (p - 1 - j)) % p := by
          rw [Nat.mul_mod, ← heq, ← Nat.mul_mod]
        have hL : j + (p - 1 - j) = p - 1 := by omega
        have hR : i + (p - 1 - j) = (p - 1) + (i - j) := by omega
        rw [← Nat.pow_add, hL, hg_fermat, ← Nat.pow_add, hR, Nat.pow_add, Nat.mul_mod,
            hg_fermat, Nat.one_mul, Nat.mod_mod] at h1
        exact hm_min (i - j) (by omega) (by omega) h1.symm
      · omega
  refine ⟨by omega, ?_⟩
  intro d hdvd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdp : d = p
    · exact Or.inr hdp
    · exfalso
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hdvd
      have hd_lt : d < p := by omega
      have hd_gt1 : 1 < d := by omega
      have hne_d : ∀ k, k < p - 1 → g ^ k % p ≠ d := by
        intro k hk hkd
        have hd_gk : d ∣ g ^ k := by
          have hdiv : p * (g ^ k / p) + g ^ k % p = g ^ k := Nat.div_add_mod (g ^ k) p
          rw [hkd] at hdiv
          rw [← hdiv]
          exact Nat.dvd_add (Nat.dvd_trans hdvd (Nat.dvd_mul_right p _)) (Nat.dvd_refl d)
        have hd_gpm1 : d ∣ g ^ (p - 1) := by
          have hadd : k + (p - 1 - k) = p - 1 := by omega
          rw [← hadd, Nat.pow_add]
          exact Nat.dvd_trans hd_gk (Nat.dvd_mul_right (g ^ k) _)
        have hd_one : d ∣ 1 := by
          have hdiv : p * (g ^ (p - 1) / p) + g ^ (p - 1) % p = g ^ (p - 1) :=
            Nat.div_add_mod (g ^ (p - 1)) p
          rw [hg_fermat] at hdiv
          have h1 : d ∣ p * (g ^ (p - 1) / p) := Nat.dvd_trans hdvd (Nat.dvd_mul_right p _)
          exact (Nat.dvd_add_right h1).mp (by rw [hdiv]; exact hd_gpm1)
        have : d ≤ 1 := Nat.le_of_dvd (by omega) hd_one
        omega
      let f : Nat → Nat := fun k =>
        let r := g ^ k % p
        if r < d then r - 1 else r - 2
      have hpm2 : (p - 2) + 1 = p - 1 := by omega
      apply no_inj_succ (p - 2) f
      · intro k hk
        have hk' : k < p - 1 := by omega
        have hr_pos : 0 < g ^ k % p := by
          have := hpow_ne_zero k hk'; omega
        have hr_lt : g ^ k % p < p := Nat.mod_lt (g ^ k) (by omega)
        have hr_ne : g ^ k % p ≠ d := hne_d k hk'
        dsimp only [f]
        by_cases hlt : g ^ k % p < d
        · simp only [hlt, ite_true]; omega
        · simp only [hlt, ite_false]; omega
      · intro i j hi hj hfeq
        have hi' : i < p - 1 := by omega
        have hj' : j < p - 1 := by omega
        have hri_pos : 0 < g ^ i % p := by have := hpow_ne_zero i hi'; omega
        have hrj_pos : 0 < g ^ j % p := by have := hpow_ne_zero j hj'; omega
        have hri_ne : g ^ i % p ≠ d := hne_d i hi'
        have hrj_ne : g ^ j % p ≠ d := hne_d j hj'
        dsimp only [f] at hfeq
        have hreq : g ^ i % p = g ^ j % p := by
          by_cases h1 : g ^ i % p < d <;> by_cases h2 : g ^ j % p < d
          · simp only [h1, h2, ite_true] at hfeq; omega
          · simp only [h1, h2, ite_true, ite_false] at hfeq; omega
          · simp only [h1, h2, ite_true, ite_false] at hfeq; omega
          · simp only [h1, h2, ite_false] at hfeq; omega
        exact hpow_inj i j hi' hj' hreq

/-! ## Section 4: Kernel-Certified Pratt DAG (All 76 Primes, Up to 21 Digits) -/

private theorem prime_3 : IsPrime 3 := by
  refine isPrime_of_lucas 3 2 3 (by decide) (by decide) (by rfl) [(2, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    simp only [List.mem_singleton] at hmem; cases hmem; exact ⟨prime_2, by decide⟩
  · intro q e hmem
    simp only [List.mem_singleton] at hmem; cases hmem; decide

private theorem prime_5 : IsPrime 5 := by
  refine isPrime_of_lucas 5 2 4 (by decide) (by decide) (by rfl) [(2, 2)] (by rfl) ?_ ?_
  · intro q e hmem
    simp only [List.mem_singleton] at hmem; cases hmem; exact ⟨prime_2, by decide⟩
  · intro q e hmem
    simp only [List.mem_singleton] at hmem; cases hmem; decide

private theorem prime_7 : IsPrime 7 := by
  refine isPrime_of_lucas 7 3 4 (by decide) (by decide) (by rfl) [(2, 1), (3, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_3, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_11 : IsPrime 11 := by
  refine isPrime_of_lucas 11 2 5 (by decide) (by decide) (by rfl) [(2, 1), (5, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_5, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_13 : IsPrime 13 := by
  refine isPrime_of_lucas 13 2 5 (by decide) (by decide) (by rfl) [(2, 2), (3, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_3, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_17 : IsPrime 17 := by
  refine isPrime_of_lucas 17 3 6 (by decide) (by decide) (by rfl) [(2, 4)] (by rfl) ?_ ?_
  · intro q e hmem
    simp only [List.mem_singleton] at hmem; cases hmem; exact ⟨prime_2, by decide⟩
  · intro q e hmem
    simp only [List.mem_singleton] at hmem; cases hmem; decide

private theorem prime_19 : IsPrime 19 := by
  refine isPrime_of_lucas 19 2 6 (by decide) (by decide) (by rfl) [(2, 1), (3, 2)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_3, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_23 : IsPrime 23 := by
  refine isPrime_of_lucas 23 5 6 (by decide) (by decide) (by rfl) [(2, 1), (11, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_11, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_31 : IsPrime 31 := by
  refine isPrime_of_lucas 31 3 6 (by decide) (by decide) (by rfl) [(2, 1), (3, 1), (5, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_5, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_37 : IsPrime 37 := by
  refine isPrime_of_lucas 37 2 7 (by decide) (by decide) (by rfl) [(2, 2), (3, 2)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_3, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_41 : IsPrime 41 := by
  refine isPrime_of_lucas 41 6 7 (by decide) (by decide) (by rfl) [(2, 3), (5, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_5, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_43 : IsPrime 43 := by
  refine isPrime_of_lucas 43 3 7 (by decide) (by decide) (by rfl) [(2, 1), (3, 1), (7, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_7, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_47 : IsPrime 47 := by
  refine isPrime_of_lucas 47 5 7 (by decide) (by decide) (by rfl) [(2, 1), (23, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_23, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_53 : IsPrime 53 := by
  refine isPrime_of_lucas 53 2 7 (by decide) (by decide) (by rfl) [(2, 2), (13, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_13, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_61 : IsPrime 61 := by
  refine isPrime_of_lucas 61 2 7 (by decide) (by decide) (by rfl) [(2, 2), (3, 1), (5, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_5, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_67 : IsPrime 67 := by
  refine isPrime_of_lucas 67 2 8 (by decide) (by decide) (by rfl) [(2, 1), (3, 1), (11, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_11, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_71 : IsPrime 71 := by
  refine isPrime_of_lucas 71 7 8 (by decide) (by decide) (by rfl) [(2, 1), (5, 1), (7, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_7, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_83 : IsPrime 83 := by
  refine isPrime_of_lucas 83 2 8 (by decide) (by decide) (by rfl) [(2, 1), (41, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_41, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_89 : IsPrime 89 := by
  refine isPrime_of_lucas 89 3 8 (by decide) (by decide) (by rfl) [(2, 3), (11, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_11, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_103 : IsPrime 103 := by
  refine isPrime_of_lucas 103 5 8 (by decide) (by decide) (by rfl) [(2, 1), (3, 1), (17, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_17, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_107 : IsPrime 107 := by
  refine isPrime_of_lucas 107 2 8 (by decide) (by decide) (by rfl) [(2, 1), (53, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_53, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_113 : IsPrime 113 := by
  refine isPrime_of_lucas 113 3 8 (by decide) (by decide) (by rfl) [(2, 4), (7, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_7, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_131 : IsPrime 131 := by
  refine isPrime_of_lucas 131 2 9 (by decide) (by decide) (by rfl) [(2, 1), (5, 1), (13, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_13, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_151 : IsPrime 151 := by
  refine isPrime_of_lucas 151 6 9 (by decide) (by decide) (by rfl) [(2, 1), (3, 1), (5, 2)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_5, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_173 : IsPrime 173 := by
  refine isPrime_of_lucas 173 2 9 (by decide) (by decide) (by rfl) [(2, 2), (43, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_43, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_179 : IsPrime 179 := by
  refine isPrime_of_lucas 179 2 9 (by decide) (by decide) (by rfl) [(2, 1), (89, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_89, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_181 : IsPrime 181 := by
  refine isPrime_of_lucas 181 2 9 (by decide) (by decide) (by rfl) [(2, 2), (3, 2), (5, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_5, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_191 : IsPrime 191 := by
  refine isPrime_of_lucas 191 19 9 (by decide) (by decide) (by rfl) [(2, 1), (5, 1), (19, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_19, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_239 : IsPrime 239 := by
  refine isPrime_of_lucas 239 7 9 (by decide) (by decide) (by rfl) [(2, 1), (7, 1), (17, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_7, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_17, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_241 : IsPrime 241 := by
  refine isPrime_of_lucas 241 7 9 (by decide) (by decide) (by rfl) [(2, 4), (3, 1), (5, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_5, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_263 : IsPrime 263 := by
  refine isPrime_of_lucas 263 5 10 (by decide) (by decide) (by rfl) [(2, 1), (131, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_131, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_283 : IsPrime 283 := by
  refine isPrime_of_lucas 283 3 10 (by decide) (by decide) (by rfl) [(2, 1), (3, 1), (47, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_47, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_311 : IsPrime 311 := by
  refine isPrime_of_lucas 311 17 10 (by decide) (by decide) (by rfl) [(2, 1), (5, 1), (31, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_31, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_347 : IsPrime 347 := by
  refine isPrime_of_lucas 347 2 10 (by decide) (by decide) (by rfl) [(2, 1), (173, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_173, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_367 : IsPrime 367 := by
  refine isPrime_of_lucas 367 6 10 (by decide) (by decide) (by rfl) [(2, 1), (3, 1), (61, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_61, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_373 : IsPrime 373 := by
  refine isPrime_of_lucas 373 2 10 (by decide) (by decide) (by rfl) [(2, 2), (3, 1), (31, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_31, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_443 : IsPrime 443 := by
  refine isPrime_of_lucas 443 2 10 (by decide) (by decide) (by rfl) [(2, 1), (13, 1), (17, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_13, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_17, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_647 : IsPrime 647 := by
  refine isPrime_of_lucas 647 5 11 (by decide) (by decide) (by rfl) [(2, 1), (17, 1), (19, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_17, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_19, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_659 : IsPrime 659 := by
  refine isPrime_of_lucas 659 2 11 (by decide) (by decide) (by rfl) [(2, 1), (7, 1), (47, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_7, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_47, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_701 : IsPrime 701 := by
  refine isPrime_of_lucas 701 2 11 (by decide) (by decide) (by rfl) [(2, 2), (5, 2), (7, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_7, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_757 : IsPrime 757 := by
  refine isPrime_of_lucas 757 2 11 (by decide) (by decide) (by rfl) [(2, 2), (3, 3), (7, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_7, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_853 : IsPrime 853 := by
  refine isPrime_of_lucas 853 2 11 (by decide) (by decide) (by rfl) [(2, 2), (3, 1), (71, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_71, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_953 : IsPrime 953 := by
  refine isPrime_of_lucas 953 3 11 (by decide) (by decide) (by rfl) [(2, 3), (7, 1), (17, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_7, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_17, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_1151 : IsPrime 1151 := by
  refine isPrime_of_lucas 1151 17 12 (by decide) (by decide) (by rfl) [(2, 1), (5, 2), (23, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_23, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_1153 : IsPrime 1153 := by
  refine isPrime_of_lucas 1153 5 12 (by decide) (by decide) (by rfl) [(2, 7), (3, 2)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_3, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_1163 : IsPrime 1163 := by
  refine isPrime_of_lucas 1163 5 12 (by decide) (by decide) (by rfl) [(2, 1), (7, 1), (83, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_7, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_83, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_1319 : IsPrime 1319 := by
  refine isPrime_of_lucas 1319 13 12 (by decide) (by decide) (by rfl) [(2, 1), (659, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_659, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_1447 : IsPrime 1447 := by
  refine isPrime_of_lucas 1447 3 12 (by decide) (by decide) (by rfl) [(2, 1), (3, 1), (241, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_241, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_2083 : IsPrime 2083 := by
  refine isPrime_of_lucas 2083 2 13 (by decide) (by decide) (by rfl) [(2, 1), (3, 1), (347, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_347, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_2293 : IsPrime 2293 := by
  refine isPrime_of_lucas 2293 2 13 (by decide) (by decide) (by rfl) [(2, 2), (3, 1), (191, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_191, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_2297 : IsPrime 2297 := by
  refine isPrime_of_lucas 2297 5 13 (by decide) (by decide) (by rfl) [(2, 3), (7, 1), (41, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_7, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_41, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_2713 : IsPrime 2713 := by
  refine isPrime_of_lucas 2713 5 13 (by decide) (by decide) (by rfl) [(2, 3), (3, 1), (113, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_113, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_4019 : IsPrime 4019 := by
  refine isPrime_of_lucas 4019 2 13 (by decide) (by decide) (by rfl) [(2, 1), (7, 2), (41, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_7, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_41, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_6449 : IsPrime 6449 := by
  refine isPrime_of_lucas 6449 3 14 (by decide) (by decide) (by rfl) [(2, 4), (13, 1), (31, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_13, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_31, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_8039 : IsPrime 8039 := by
  refine isPrime_of_lucas 8039 11 14 (by decide) (by decide) (by rfl) [(2, 1), (4019, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_4019, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_9173 : IsPrime 9173 := by
  refine isPrime_of_lucas 9173 2 15 (by decide) (by decide) (by rfl) [(2, 2), (2293, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_2293, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_12479 : IsPrime 12479 := by
  refine isPrime_of_lucas 12479 23 15 (by decide) (by decide) (by rfl) [(2, 1), (17, 1), (367, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_17, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_367, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_28591 : IsPrime 28591 := by
  refine isPrime_of_lucas 28591 3 16 (by decide) (by decide) (by rfl) [(2, 1), (3, 1), (5, 1), (953, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_953, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_37591 : IsPrime 37591 := by
  refine isPrime_of_lucas 37591 6 17 (by decide) (by decide) (by rfl) [(2, 1), (3, 1), (5, 1), (7, 1), (179, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_7, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_179, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_42409 : IsPrime 42409 := by
  refine isPrime_of_lucas 42409 14 17 (by decide) (by decide) (by rfl) [(2, 3), (3, 2), (19, 1), (31, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_19, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_31, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_75659 : IsPrime 75659 := by
  refine isPrime_of_lucas 75659 2 18 (by decide) (by decide) (by rfl) [(2, 1), (11, 1), (19, 1), (181, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_11, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_19, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_181, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_274957 : IsPrime 274957 := by
  refine isPrime_of_lucas 274957 2 20 (by decide) (by decide) (by rfl) [(2, 2), (3, 1), (11, 1), (2083, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_11, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_2083, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_424577 : IsPrime 424577 := by
  refine isPrime_of_lucas 424577 3 20 (by decide) (by decide) (by rfl) [(2, 7), (31, 1), (107, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_31, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_107, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_530641 : IsPrime 530641 := by
  refine isPrime_of_lucas 530641 21 21 (by decide) (by decide) (by rfl) [(2, 4), (3, 2), (5, 1), (11, 1), (67, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_11, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_67, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_796337 : IsPrime 796337 := by
  refine isPrime_of_lucas 796337 3 21 (by decide) (by decide) (by rfl) [(2, 4), (71, 1), (701, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_71, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_701, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_1984079 : IsPrime 1984079 := by
  refine isPrime_of_lucas 1984079 11 22 (by decide) (by decide) (by rfl) [(2, 1), (853, 1), (1163, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_853, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_1163, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_2192273 : IsPrime 2192273 := by
  refine isPrime_of_lucas 2192273 3 23 (by decide) (by decide) (by rfl) [(2, 4), (181, 1), (757, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_181, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_757, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_6291487 : IsPrime 6291487 := by
  refine isPrime_of_lucas 6291487 5 24 (by decide) (by decide) (by rfl) [(2, 1), (3, 3), (263, 1), (443, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_263, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_443, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_88526929 : IsPrime 88526929 := by
  refine isPrime_of_lucas 88526929 23 28 (by decide) (by decide) (by rfl) [(2, 4), (3, 1), (7, 3), (19, 1), (283, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_7, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_19, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_283, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_223611847 : IsPrime 223611847 := by
  refine isPrime_of_lucas 223611847 3 29 (by decide) (by decide) (by rfl) [(2, 1), (3, 1), (17, 1), (2192273, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_17, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_2192273, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_6662713730399 : IsPrime 6662713730399 := by
  refine isPrime_of_lucas 6662713730399 11 44 (by decide) (by decide) (by rfl) [(2, 1), (11, 2), (311, 1), (88526929, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_11, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_311, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_88526929, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_13325427460799 : IsPrime 13325427460799 := by
  refine isPrime_of_lucas 13325427460799 11 45 (by decide) (by decide) (by rfl) [(2, 1), (6662713730399, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_6662713730399, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_53719847633183 : IsPrime 53719847633183 := by
  refine isPrime_of_lucas 53719847633183 5 47 (by decide) (by decide) (by rfl) [(2, 1), (17, 1), (796337, 1), (1984079, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_17, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_796337, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_1984079, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_208241673295152023 : IsPrime 208241673295152023 := by
  refine isPrime_of_lucas 208241673295152023 5 59 (by decide) (by decide) (by rfl) [(2, 1), (37, 1), (373, 1), (647, 1), (42409, 1), (274957, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_37, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_373, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_647, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_42409, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_274957, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

set_option maxRecDepth 2000 in
private theorem prime_370385962041286630031 : IsPrime 370385962041286630031 := by
  refine isPrime_of_lucas 370385962041286630031 13 70 (by decide) (by decide) (by rfl) [(2, 1), (5, 1), (1447, 1), (9173, 1), (12479, 1), (223611847, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_1447, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_9173, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_12479, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_223611847, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

/-! ## Section 5: All 46 Step-1 Powerful Pairs from OpenAI `pairs.tsv` (Kernel-Verified) -/

/-- The exact 46 step-1 powerful pairs `(n, a, b, c, d, p)` with `4 ∣ n` and `n * b^3 ≤ 2^114`
    from OpenAI Family 385 `verification/computations/verify/pairs.tsv`. -/
def openAI_EMW_pairs_46 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
  (8, 1, 2, 3, 1, 7),
  (288, 6, 2, 17, 1, 7),
  (9800, 35, 2, 99, 1, 41),
  (235224, 33, 6, 485, 1, 71),
  (332928, 204, 2, 577, 1, 7),
  (465124, 682, 1, 61, 5, 3),
  (1825200, 260, 3, 1351, 1, 1153),
  (11309768, 1189, 2, 3363, 1, 7),
  (384199200, 6930, 2, 19601, 1, 23),
  (592192224, 78, 46, 24335, 1, 7),
  (13051463048, 40391, 2, 114243, 1, 7),
  (221322261600, 32010, 6, 470449, 1, 2713),
  (443365544448, 235416, 2, 665857, 1, 7),
  (865363202000, 83204, 5, 930249, 1, 37591),
  (8192480787000, 321, 430, 2862251, 1, 151),
  (13325427460800, 702520, 3, 3650401, 1, 13325427460799),
  (15061377048200, 1372105, 2, 3880899, 1, 103),
  (511643454094368, 7997214, 2, 22619537, 1, 239),
  (1558709801289000, 1248483, 10, 39480499, 1, 1151),
  (17380816062160328, 46611179, 2, 131836323, 1, 47),
  (208241673295152024, 31049667, 6, 456335045, 1, 208241673295152023),
  (590436102659356800, 271669860, 2, 768398401, 1, 41),
  (1402766523033033600, 3796260, 46, 1184384449, 1, 41),
  (1610006506595061124, 1268860318, 1, 113490317, 5, 3),
  (20057446674355970888, 1583407981, 2, 4478554083, 1, 7),
  (97286307456665386800, 1898208780, 3, 9863382151, 1, 23),
  (117725514040791821024, 207130114, 14, 10850138895, 1, 6291487),
  (161461422688535037152, 388918, 1022, 29527189, 57, 75659),
  (681362750825443653408, 9228778026, 2, 26102926097, 1, 7),
  (23146276081390728245000, 53789260175, 2, 152139002499, 1, 424577),
  (195934173919840627286400, 30118144980, 6, 442644523201, 1, 370385962041286630031),
  (786292024016459316676608, 313506783024, 2, 886731088897, 1, 7),
  (2995413885506232668808000, 154800875592, 5, 1730726404001, 1, 28591),
  (26710782540478226038759688, 1827251437969, 2, 5168247530883, 1, 7),
  (710268068052224243856403200, 5128959421040, 3, 26650854921601, 1, 530641),
  (907380314352243226001152800, 10650001844790, 2, 30122754096401, 1, 41),
  (3322829710916250618861165024, 184763974122, 46, 57643991108495, 1, 53719847633183),
  (9482766332091483269809558224, 1011902298628, 21, 97379496466615, 1, 1319),
  (30824219905435791458000435528, 62072759630771, 2, 175568277047523, 1, 7),
  (184354072372621964859224505624, 29214569580933, 6, 429364731169925, 1, 8039),
  (1047116096470464666346013655168, 361786555939836, 2, 1023286908188737, 1, 7),
  (2130548494946799848717665989136, 1459639851109444, 1, 20824391977457, 17, 5),
  (5572961543154964861345352253124, 2360712083917682, 1, 211148507797805, 5, 3),
  (9718304978537581699085289156000, 98581463666034, 10, 3117419602578001, 1, 6449),
  (35571123060090362864306463840200, 2108646576008245, 2, 5964153172084899, 1, 2297),
  (1208371067946601872720073756911648, 12290092900109634, 2, 34761632124320657, 1, 7)
]

def openAI_EMW_centers_46 : List Nat :=
  openAI_EMW_pairs_46.map (fun t => t.1)

theorem openAI_EMW_pairs_46_length : openAI_EMW_pairs_46.length = 46 := rfl

private def checkPairRow (row : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (n, a, b, c, d, p) := row
  decide (1 < n) &&
  decide (n = a * a * (b * b * b)) &&
  decide (n + 1 = c * c * (d * d * d)) &&
  decide (n % 4 = 0) &&
  decide (n * (b * b * b) ≤ 2 ^ 114) &&
  decide ((n - 1) % p = 0) &&
  decide ((n - 1) % (p * p) ≠ 0)

private theorem openAI_EMW_pairs_46_check :
    openAI_EMW_pairs_46.all checkPairRow = true := rfl

private theorem openAI_EMW_pairs_46_witness_prime :
    ∀ row ∈ openAI_EMW_pairs_46, IsPrime row.2.2.2.2.2 := by
  intro row hmem
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_7
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_7
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_41
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_71
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_7
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_3
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_1153
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_7
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_23
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_7
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_7
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_2713
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_7
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_37591
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_151
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_13325427460799
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_103
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_239
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_1151
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_47
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_208241673295152023
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_41
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_41
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_3
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_7
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_23
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_6291487
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_75659
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_7
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_424577
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_370385962041286630031
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_7
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_28591
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_7
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_530641
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_41
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_53719847633183
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_1319
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_7
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_8039
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_7
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_5
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_3
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_6449
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_2297
  simp only [List.mem_singleton] at hmem
  cases hmem; exact prime_7

/-- Every row `(n, a, b, c, d, p)` in `openAI_EMW_pairs_46` is a genuine powerful pair
    `(n, n+1)` with `4 ∣ n`, `n * b^3 ≤ 2^114`, and an exact prime divisor `p ∥ (n - 1)`. -/
theorem openAI_EMW_pairs_46_structure :
    ∀ row ∈ openAI_EMW_pairs_46,
      let (n, a, b, c, d, p) := row
      1 < n ∧
      n = a * a * (b * b * b) ∧
      n + 1 = c * c * (d * d * d) ∧
      4 ∣ n ∧
      n * (b * b * b) ≤ 2 ^ 114 ∧
      IsPrime p ∧
      p ∣ (n - 1) ∧
      ¬ (p * p ∣ (n - 1)) := by
  intro row hmem
  have hchk : checkPairRow row = true :=
    List.all_eq_true.mp openAI_EMW_pairs_46_check row hmem
  have hp : IsPrime row.2.2.2.2.2 := openAI_EMW_pairs_46_witness_prime row hmem
  rcases row with ⟨n, a, b, c, d, p⟩
  dsimp only [checkPairRow] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  refine ⟨h1, h2, h3, Nat.dvd_of_mod_eq_zero h4, h5, hp, Nat.dvd_of_mod_eq_zero h6, ?_⟩
  intro hdvd
  exact h7 (Nat.mod_eq_zero_of_dvd hdvd)

/-- **100% Unconditional Kernel-Certified Elimination**:
    NONE of the 46 step-1 powerful pairs in OpenAI's `pairs.tsv` extends to a
    consecutive powerful triple `(n - 1, n, n + 1)`. -/
theorem openAI_EMW_46_pairs_no_triple :
    ∀ n ∈ openAI_EMW_centers_46, ¬ IsCenteredPowerfulTriple n := by
  intro n hn htriple
  rcases List.mem_map.mp hn with ⟨row, hmem, hrow_eq⟩
  have hstr := openAI_EMW_pairs_46_structure row hmem
  rcases row with ⟨n0, a, b, c, d, p⟩
  dsimp only at hrow_eq hstr
  subst hrow_eq
  rcases hstr with ⟨_, _, _, _, _, hp, hdvd, hndvd⟩
  exact not_powerful_of_exact_prime hp hdvd hndvd htriple.2.1

/-! ## Section 6: Exact Conditional Interfaces to OpenAI Family 385 EMW Preprint -/

/-- Exact integer-power form of OpenAI Family 385 Theorem 15.4 (`\label{A:cut}`, step `d = 1`):
    `n * s^3 < 2^{112.15}`, i.e., `(n * s^3)^20 < 2^2243` (unreviewed preprint). -/
def OAI_EMW_Theorem15_4_Exact : Prop :=
  ∀ n r s : Nat,
    IsCenteredPowerfulTriple n →
    CanonicalPowerfulDecomp n r s →
    (n * (s * s * s)) ^ 20 < 2 ^ 2243

/-- Coarse form of OpenAI Family 385 Theorem 15.4 (`\label{A:cut}`, step `d = 1`):
    `n * s^3 ≤ 2^114` (matching the search range `H_1 = 2^114` of Proposition 16.1). -/
def OAI_EMW_Theorem15_4_Step1 : Prop :=
  ∀ n r s : Nat,
    IsCenteredPowerfulTriple n →
    CanonicalPowerfulDecomp n r s →
    n * (s * s * s) ≤ 2 ^ 114

private theorem two_pow_lt_two_pow (a b : Nat) (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

/-- Exactness implication: `(n * s^3)^20 < 2^2243` immediately implies `n * s^3 ≤ 2^114`. -/
theorem oai_emw_exact_implies_step1 :
    OAI_EMW_Theorem15_4_Exact → OAI_EMW_Theorem15_4_Step1 := by
  intro hExact n r s htriple hdecomp
  have hpow : (n * (s * s * s)) ^ 20 < 2 ^ 2243 := hExact n r s htriple hdecomp
  by_cases hle : n * (s * s * s) ≤ 2 ^ 114
  · exact hle
  · exfalso
    have hge : 2 ^ 114 ≤ n * (s * s * s) := by omega
    have hpow_ge : (2 ^ 114) ^ 20 ≤ (n * (s * s * s)) ^ 20 := Nat.pow_le_pow_left hge 20
    have h2280 : (2 ^ 114) ^ 20 = 2 ^ (114 * 20) := (Nat.pow_mul 2 114 20).symm
    have hlt2 := two_pow_lt_two_pow 2243 (114 * 20) (by decide)
    have hge2 : 2 ^ (114 * 20) ≤ (n * (s * s * s)) ^ 20 := by rw [← h2280]; exact hpow_ge
    exact Nat.lt_irrefl _ (Nat.lt_trans hpow (Nat.lt_of_lt_of_le hlt2 hge2))

/-- Conditional interface for OpenAI Family 385 Proposition 16.1 (`\label{V:finite}`, step `d = 1`):
    completeness of the external C++ ideal-lattice search on `n * s^3 ≤ 2^114`. -/
def OAI_EMW_Prop16_1_Completeness : Prop :=
  ∀ n r s : Nat,
    1 < n →
    4 ∣ n →
    CanonicalPowerfulDecomp n r s →
    IsPowerful (n + 1) →
    n * (s * s * s) ≤ 2 ^ 114 →
    n ∈ openAI_EMW_centers_46

/-! ## Section 7: Conditional Closure Theorems for Erdős Problem #364 -/

/-- **Conditional Closure (Centered Form)**:
    OpenAI Theorem 15.4 (`n * s^3 ≤ 2^114`) + Proposition 16.1 (46-pair completeness)
    + our kernel-certified elimination of all 46 pairs ⇒ no centered powerful triple. -/
theorem p364_no_centered_triple_of_oai_emw
    (h15_4 : OAI_EMW_Theorem15_4_Step1)
    (h16_1 : OAI_EMW_Prop16_1_Completeness) :
    ∀ n : Nat, ¬ IsCenteredPowerfulTriple n := by
  intro n htriple
  have h4 : 4 ∣ n := centered_triple_four_dvd htriple
  rcases powerful_has_canonical_decomp n htriple.2.2.1 with ⟨r, s, hdecomp⟩
  have hbound : n * (s * s * s) ≤ 2 ^ 114 := h15_4 n r s htriple hdecomp
  have hmem : n ∈ openAI_EMW_centers_46 :=
    h16_1 n r s htriple.1 h4 hdecomp htriple.2.2.2 hbound
  exact openAI_EMW_46_pairs_no_triple n hmem htriple

/-- **Conditional Closure (Standard `IsPowerfulTriple` Form)**:
    OpenAI Theorem 15.4 (`n * s^3 ≤ 2^114`) + Proposition 16.1 (46-pair completeness)
    ⇒ no three consecutive powerful positive integers (Erdős Problem #364). -/
theorem p364_no_triple_of_oai_emw
    (h15_4 : OAI_EMW_Theorem15_4_Step1)
    (h16_1 : OAI_EMW_Prop16_1_Completeness) :
    ∀ x : Nat, ¬ IsPowerfulTriple x := by
  intro x hx
  exact p364_no_centered_triple_of_oai_emw h15_4 h16_1 (x + 1)
    ((isPowerfulTriple_iff_centered x).mp hx)

/-- **Conditional Closure (Exact `2^{112.15}` Form)**:
    OpenAI Theorem 15.4 (`(n * s^3)^20 < 2^2243`) + Proposition 16.1
    ⇒ no three consecutive powerful positive integers (Erdős Problem #364). -/
theorem p364_no_triple_of_oai_emw_exact
    (h15_4 : OAI_EMW_Theorem15_4_Exact)
    (h16_1 : OAI_EMW_Prop16_1_Completeness) :
    ∀ x : Nat, ¬ IsPowerfulTriple x :=
  p364_no_triple_of_oai_emw (oai_emw_exact_implies_step1 h15_4) h16_1

/-! ## Section 8: Axiom Audit -/

#print axioms centered_triple_four_dvd
#print axioms powerful_has_canonical_decomp
#print axioms isPrime_of_lucas
#print axioms openAI_EMW_pairs_46_length
#print axioms openAI_EMW_pairs_46_structure
#print axioms openAI_EMW_46_pairs_no_triple
#print axioms oai_emw_exact_implies_step1
#print axioms p364_no_centered_triple_of_oai_emw
#print axioms p364_no_triple_of_oai_emw
#print axioms p364_no_triple_of_oai_emw_exact


/-! ## Section 9: Step-2 (d = 2) Unconditional Parity Forcing & 30 Incremental Pratt Primes -/

def IsStep2PowerfulTriple (n : Nat) : Prop :=
  2 < n ∧ IsPowerful (n - 2) ∧ IsPowerful n ∧ IsPowerful (n + 2)

/-- Unconditional parity forcing for step d = 2: in any powerful 3-term AP (n-2, n, n+2),
    the center n must be odd (otherwise one of n-2, n, n+2 is ≡ 2 (mod 4)). -/
theorem step2_triple_odd {n : Nat} (h : IsStep2PowerfulTriple n) : n % 2 = 1 := by
  rcases h with ⟨hn, hnm2, hn_pow, hnp2⟩
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have h2dvd : 2 ∣ n + 2 := Nat.dvd_of_mod_eq_zero (by omega)
    have h4dvd : 4 ∣ n + 2 := hnp2.2 2 prime_2 h2dvd
    omega
  · omega
  · have h2dvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
    have h4dvd : 4 ∣ n := hn_pow.2 2 prime_2 h2dvd
    omega
  · omega

private theorem prime_139 : IsPrime 139 := by
  refine isPrime_of_lucas 139 2 9 (by decide) (by decide) (by rfl) [(2, 1), (3, 1), (23, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_23, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_433 : IsPrime 433 := by
  refine isPrime_of_lucas 433 5 10 (by decide) (by decide) (by rfl) [(2, 4), (3, 3)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_3, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_491 : IsPrime 491 := by
  refine isPrime_of_lucas 491 2 10 (by decide) (by decide) (by rfl) [(2, 1), (5, 1), (7, 2)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_7, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_541 : IsPrime 541 := by
  refine isPrime_of_lucas 541 2 11 (by decide) (by decide) (by rfl) [(2, 2), (3, 3), (5, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_5, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_631 : IsPrime 631 := by
  refine isPrime_of_lucas 631 3 11 (by decide) (by decide) (by rfl) [(2, 1), (3, 2), (5, 1), (7, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_7, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_643 : IsPrime 643 := by
  refine isPrime_of_lucas 643 11 11 (by decide) (by decide) (by rfl) [(2, 1), (3, 1), (107, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_107, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_677 : IsPrime 677 := by
  refine isPrime_of_lucas 677 2 11 (by decide) (by decide) (by rfl) [(2, 2), (13, 2)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_13, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_941 : IsPrime 941 := by
  refine isPrime_of_lucas 941 2 11 (by decide) (by decide) (by rfl) [(2, 2), (5, 1), (47, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_47, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_983 : IsPrime 983 := by
  refine isPrime_of_lucas 983 5 11 (by decide) (by decide) (by rfl) [(2, 1), (491, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_491, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_1117 : IsPrime 1117 := by
  refine isPrime_of_lucas 1117 2 12 (by decide) (by decide) (by rfl) [(2, 2), (3, 2), (31, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_31, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_3511 : IsPrime 3511 := by
  refine isPrime_of_lucas 3511 7 13 (by decide) (by decide) (by rfl) [(2, 1), (3, 3), (5, 1), (13, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_13, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_9479 : IsPrime 9479 := by
  refine isPrime_of_lucas 9479 7 15 (by decide) (by decide) (by rfl) [(2, 1), (7, 1), (677, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_7, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_677, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_9871 : IsPrime 9871 := by
  refine isPrime_of_lucas 9871 3 15 (by decide) (by decide) (by rfl) [(2, 1), (3, 1), (5, 1), (7, 1), (47, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_7, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_47, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_10009 : IsPrime 10009 := by
  refine isPrime_of_lucas 10009 11 15 (by decide) (by decide) (by rfl) [(2, 3), (3, 2), (139, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_139, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_11171 : IsPrime 11171 := by
  refine isPrime_of_lucas 11171 2 15 (by decide) (by decide) (by rfl) [(2, 1), (5, 1), (1117, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_1117, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_11779 : IsPrime 11779 := by
  refine isPrime_of_lucas 11779 2 15 (by decide) (by decide) (by rfl) [(2, 1), (3, 1), (13, 1), (151, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_13, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_151, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_22343 : IsPrime 22343 := by
  refine isPrime_of_lucas 22343 5 16 (by decide) (by decide) (by rfl) [(2, 1), (11171, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_11171, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_35111 : IsPrime 35111 := by
  refine isPrime_of_lucas 35111 13 17 (by decide) (by decide) (by rfl) [(2, 1), (5, 1), (3511, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_3511, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_44687 : IsPrime 44687 := by
  refine isPrime_of_lucas 44687 5 17 (by decide) (by decide) (by rfl) [(2, 1), (22343, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_22343, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_70223 : IsPrime 70223 := by
  refine isPrime_of_lucas 70223 5 18 (by decide) (by decide) (by rfl) [(2, 1), (35111, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_35111, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_114553 : IsPrime 114553 := by
  refine isPrime_of_lucas 114553 7 18 (by decide) (by decide) (by rfl) [(2, 3), (3, 2), (37, 1), (43, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_37, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_43, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_141461 : IsPrime 141461 := by
  refine isPrime_of_lucas 141461 7 19 (by decide) (by decide) (by rfl) [(2, 2), (5, 1), (11, 1), (643, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_11, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_643, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_263759 : IsPrime 263759 := by
  refine isPrime_of_lucas 263759 11 20 (by decide) (by decide) (by rfl) [(2, 1), (11, 1), (19, 1), (631, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_11, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_19, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_631, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_632353 : IsPrime 632353 := by
  refine isPrime_of_lucas 632353 5 21 (by decide) (by decide) (by rfl) [(2, 5), (3, 1), (7, 1), (941, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_7, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_941, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_1373059 : IsPrime 1373059 := by
  refine isPrime_of_lucas 1373059 2 22 (by decide) (by decide) (by rfl) [(2, 1), (3, 3), (47, 1), (541, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_47, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_541, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_12155929 : IsPrime 12155929 := by
  refine isPrime_of_lucas 12155929 13 25 (by decide) (by decide) (by rfl) [(2, 3), (3, 1), (43, 1), (11779, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_43, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_11779, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_189750623 : IsPrime 189750623 := by
  refine isPrime_of_lucas 189750623 5 29 (by decide) (by decide) (by rfl) [(2, 1), (9479, 1), (10009, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_9479, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_10009, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

private theorem prime_13837575261121 : IsPrime 13837575261121 := by
  refine isPrime_of_lucas 13837575261121 7 45 (by decide) (by decide) (by rfl) [(2, 6), (3, 1), (5, 1), (13, 1), (17, 1), (31, 1), (43, 1), (113, 1), (433, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_3, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_13, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_17, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_31, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_43, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_113, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_433, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

set_option maxRecDepth 2000 in
private theorem prime_5057016404808970637111 : IsPrime 5057016404808970637111 := by
  refine isPrime_of_lucas 5057016404808970637111 13 74 (by decide) (by decide) (by rfl) [(2, 1), (5, 1), (9871, 1), (141461, 1), (263759, 1), (1373059, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_5, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_9871, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_141461, by decide⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_263759, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_1373059, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

set_option maxRecDepth 2000 in
private theorem prime_10114032809617941274223 : IsPrime 10114032809617941274223 := by
  refine isPrime_of_lucas 10114032809617941274223 5 75 (by decide) (by decide) (by rfl) [(2, 1), (5057016404808970637111, 1)] (by rfl) ?_ ?_
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; exact ⟨prime_2, by decide⟩
    simp only [List.mem_singleton] at hmem
    cases hmem; exact ⟨prime_5057016404808970637111, by decide⟩
  · intro q e hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · cases hEq; decide
    simp only [List.mem_singleton] at hmem
    cases hmem; decide

/-! ## Section 10: The 15 Step-2 Powerful Pairs from OpenAI step2/pairs.json (Kernel-Verified) -/

/-- The 15 step-2 powerful pairs (n, a, b, c, d, p) listed in
    `verification/computations/step2/pairs.json`, each with `n` odd and
    `n * b^3 ≤ 3 * 2^126`. -/
def openAI_EMW_step2_pairs_15 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
  (25, 5, 1, 1, 3, 23),
  (70225, 265, 1, 51, 3, 70223),
  (130576327, 617, 7, 11427, 1, 11),
  (189750625, 13775, 1, 2651, 3, 189750623),
  (512706121225, 716035, 1, 137801, 3, 632353),
  (13837575261123, 715893, 3, 332717, 5, 13837575261121),
  (99612037019889, 9980583, 1, 273569, 11, 7),
  (1385331749802025, 37220045, 1, 7163001, 3, 47),
  (3743165875258953025, 1934726305, 1, 372338251, 3, 983),
  (10114032809617941274225, 100568547815, 1, 19354426051, 3, 10114032809617941274223),
  (8905398244301708746029223, 161131189369, 7, 2984191388685, 1, 103),
  (27328112908421802064005625, 5227629760075, 1, 1006057816401, 3, 12155929),
  (73840550964522899559001927225, 271736178976085, 1, 52295652026801, 3, 44687),
  (199517141378027966186621143359025, 14125053676996345, 1, 2718367847577251, 3, 114553),
  (539095242162880600113350770354161025, 734231055024833855, 1, 141302832421990251, 3, 23)
]

def openAI_EMW_step2_centers_15 : List Nat :=
  openAI_EMW_step2_pairs_15.map (fun t => t.1)

theorem openAI_EMW_step2_pairs_15_length : openAI_EMW_step2_pairs_15.length = 15 := rfl

private def checkStep2Row (row : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (n, a, b, c, d, p) := row
  decide (2 < n) &&
  decide (n = a * a * (b * b * b)) &&
  decide (n + 2 = c * c * (d * d * d)) &&
  decide (n % 2 = 1) &&
  decide (n * (b * b * b) ≤ 3 * 2 ^ 126) &&
  decide ((n - 2) % p = 0) &&
  decide ((n - 2) % (p * p) ≠ 0)

private theorem openAI_EMW_step2_pairs_15_check :
    openAI_EMW_step2_pairs_15.all checkStep2Row = true := rfl

private theorem openAI_EMW_step2_pairs_15_witness_prime :
    ∀ row ∈ openAI_EMW_step2_pairs_15, IsPrime row.2.2.2.2.2 := by
  intro row hmem
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_23
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_70223
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_11
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_189750623
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_632353
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_13837575261121
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_7
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_47
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_983
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_10114032809617941274223
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_103
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_12155929
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_44687
  rcases List.mem_cons.mp hmem with hEq | hmem
  · cases hEq; exact prime_114553
  simp only [List.mem_singleton] at hmem
  cases hmem; exact prime_23

/-- Every row (n, a, b, c, d, p) in openAI_EMW_step2_pairs_15 is a genuine odd powerful
    pair (n, n+2) with `n * b^3 ≤ 3 * 2^126` and exact simple prime divisor `p ∥ (n - 2)`. -/
theorem openAI_EMW_step2_pairs_15_structure :
    ∀ row ∈ openAI_EMW_step2_pairs_15,
      let (n, a, b, c, d, p) := row
      2 < n ∧
      n = a * a * (b * b * b) ∧
      n + 2 = c * c * (d * d * d) ∧
      n % 2 = 1 ∧
      n * (b * b * b) ≤ 3 * 2 ^ 126 ∧
      IsPrime p ∧
      p ∣ (n - 2) ∧
      ¬ (p * p ∣ (n - 2)) := by
  intro row hmem
  have hchk : checkStep2Row row = true :=
    List.all_eq_true.mp openAI_EMW_step2_pairs_15_check row hmem
  have hp : IsPrime row.2.2.2.2.2 := openAI_EMW_step2_pairs_15_witness_prime row hmem
  rcases row with ⟨n, a, b, c, d, p⟩
  dsimp only [checkStep2Row] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  refine ⟨h1, h2, h3, h4, h5, hp, Nat.dvd_of_mod_eq_zero h6, ?_⟩
  intro hdvd
  exact h7 (Nat.mod_eq_zero_of_dvd hdvd)

/-- **Unconditional Kernel-Certified Elimination Over the 15 Listed Centers (Step d = 2)**:
    NONE of the 15 step-2 powerful pairs listed in `step2/pairs.json` extends to a
    step-2 powerful triple (n - 2, n, n + 2). Exhaustiveness of this list over all
    `n * s^3 ≤ 3 * 2^126` is the separate conditional hypothesis
    `OAI_EMW_Prop16_1_Step2_Completeness`. -/
theorem openAI_EMW_step2_15_pairs_no_triple :
    ∀ n ∈ openAI_EMW_step2_centers_15, ¬ IsStep2PowerfulTriple n := by
  intro n hn htriple
  rcases List.mem_map.mp hn with ⟨row, hmem, hrow_eq⟩
  have hstr := openAI_EMW_step2_pairs_15_structure row hmem
  rcases row with ⟨n0, a, b, c, d, p⟩
  dsimp only at hrow_eq hstr
  subst hrow_eq
  rcases hstr with ⟨_, _, _, _, _, hp, hdvd, hndvd⟩
  exact not_powerful_of_exact_prime hp hdvd hndvd htriple.2.1

/-! ## Section 11: Step-2 Conditional Interfaces & Combined Theorem 1.1 Closure (d ∈ {1, 2}) -/

/-- Exact integer-power form of OpenAI Family 385 Theorem 15.4 (\label{A:cut}, step d = 2):
    `n * s^3 < 2^{127.35}`, i.e., `(n * s^3)^20 < 2^2547` (unreviewed preprint). -/
def OAI_EMW_Theorem15_4_Step2_Exact : Prop :=
  ∀ n r s : Nat,
    IsStep2PowerfulTriple n →
    CanonicalPowerfulDecomp n r s →
    (n * (s * s * s)) ^ 20 < 2 ^ 2547

/-- Coarse form of OpenAI Family 385 Theorem 15.4 (\label{A:cut}, step d = 2):
    n * s^3 ≤ 3 * 2^126 (matching H_2 = 3 * 2^126 of Proposition 16.1). -/
def OAI_EMW_Theorem15_4_Step2 : Prop :=
  ∀ n r s : Nat,
    IsStep2PowerfulTriple n →
    CanonicalPowerfulDecomp n r s →
    n * (s * s * s) ≤ 3 * 2 ^ 126

private theorem two_pow_add_lt_mul (a b c d : Nat) (h1 : 2 ^ a < c) (h2 : a + b = d) :
    2 ^ d < c * 2 ^ b := by
  have hmul : 2 ^ a * 2 ^ b < c * 2 ^ b :=
    Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
  rw [← Nat.pow_add, h2] at hmul
  exact hmul

theorem oai_emw_step2_exact_implies_coarse :
    OAI_EMW_Theorem15_4_Step2_Exact → OAI_EMW_Theorem15_4_Step2 := by
  intro hExact n r s htriple hdecomp
  have hpow : (n * (s * s * s)) ^ 20 < 2 ^ 2547 := hExact n r s htriple hdecomp
  by_cases hle : n * (s * s * s) ≤ 3 * 2 ^ 126
  · exact hle
  · exfalso
    have hge : 3 * 2 ^ 126 ≤ n * (s * s * s) := by omega
    have hpow_ge : (3 * 2 ^ 126) ^ 20 ≤ (n * (s * s * s)) ^ 20 := Nat.pow_le_pow_left hge 20
    have hexpand : (3 * 2 ^ 126) ^ 20 = 3 ^ 20 * 2 ^ (126 * 20) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    have hlt2 := two_pow_add_lt_mul 27 (126 * 20) (3 ^ 20) 2547 (by decide) (by decide)
    have hge2 : 3 ^ 20 * 2 ^ (126 * 20) ≤ (n * (s * s * s)) ^ 20 := by
      rw [← hexpand]; exact hpow_ge
    exact Nat.lt_irrefl _ (Nat.lt_trans hpow (Nat.lt_of_lt_of_le hlt2 hge2))

/-- Conditional interface for OpenAI Family 385 Proposition 16.1 (\label{V:finite}, step d = 2):
    completeness of the external C++ ideal-lattice search on `n * s^3 ≤ 3 * 2^126`. -/
def OAI_EMW_Prop16_1_Step2_Completeness : Prop :=
  ∀ n r s : Nat,
    2 < n →
    n % 2 = 1 →
    CanonicalPowerfulDecomp n r s →
    IsPowerful (n + 2) →
    n * (s * s * s) ≤ 3 * 2 ^ 126 →
    n ∈ openAI_EMW_step2_centers_15

theorem p364_no_step2_triple_of_oai_emw
    (h15_4 : OAI_EMW_Theorem15_4_Step2)
    (h16_1 : OAI_EMW_Prop16_1_Step2_Completeness) :
    ∀ n : Nat, ¬ IsStep2PowerfulTriple n := by
  intro n htriple
  have hodd : n % 2 = 1 := step2_triple_odd htriple
  rcases powerful_has_canonical_decomp n htriple.2.2.1 with ⟨r, s, hdecomp⟩
  have hbound : n * (s * s * s) ≤ 3 * 2 ^ 126 := h15_4 n r s htriple hdecomp
  have hmem : n ∈ openAI_EMW_step2_centers_15 :=
    h16_1 n r s htriple.1 hodd hdecomp htriple.2.2.2 hbound
  exact openAI_EMW_step2_15_pairs_no_triple n hmem htriple

/-- **Combined Conditional Closure of OpenAI Family 385 Theorem 1.1 (d ∈ {1, 2})**:
    Neither step d = 1 (Erdős #364) nor step d = 2 admits a 3-term powerful progression. -/
theorem p364_oai_theorem1_1_steps_1_and_2
    (h15_1 : OAI_EMW_Theorem15_4_Exact)
    (h16_1 : OAI_EMW_Prop16_1_Completeness)
    (h15_2 : OAI_EMW_Theorem15_4_Step2_Exact)
    (h16_2 : OAI_EMW_Prop16_1_Step2_Completeness) :
    (∀ x : Nat, ¬ IsPowerfulTriple x) ∧ (∀ n : Nat, ¬ IsStep2PowerfulTriple n) :=
  ⟨p364_no_triple_of_oai_emw_exact h15_1 h16_1,
   p364_no_step2_triple_of_oai_emw (oai_emw_step2_exact_implies_coarse h15_2) h16_2⟩

#print axioms step2_triple_odd
#print axioms openAI_EMW_step2_pairs_15_length
#print axioms openAI_EMW_step2_pairs_15_structure
#print axioms openAI_EMW_step2_15_pairs_no_triple
#print axioms oai_emw_step2_exact_implies_coarse
#print axioms p364_no_step2_triple_of_oai_emw
#print axioms p364_oai_theorem1_1_steps_1_and_2

end P364FromOpenAIEMW
