/-
Copyright (c) 2025 The Formal Conjectures Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors, OpenAI, Lean Pool contributors
-/

-- Adapted by Lean Pool for the challenge and submission interface.

module

public import LeanPool.ABCConjecture
meta import LeanPoolLinters.Challenge

/-! # Challenges for the abc conjecture

The integer statements adapt OpenAI's `ClassicalABC` comparator, which credits
the Formal Conjectures authors. The remaining statements adapt OpenAI's
`EffectiveABC`, `SharpHigherABC`, and `MinimalFourTermException` comparators.
-/

challenge_pair

open OAI.NumberTheory.ABC

public theorem problem_abc :
    ∀ (ε : ℝ), 0 < ε →
      {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ (radical (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite :=
  OAI.NumberTheory.ABC.abc

public theorem problem_lt_constant_mul :
    ∀ (ε : ℝ), 0 < ε → ∃ K, ∀ (a b c : ℕ),
      0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime →
      a + b = c → c < K * (radical (a * b * c) : ℝ) ^ (1 + ε) :=
  OAI.NumberTheory.ABC.abc.variants.lt_constant_mul

public theorem problem_quality :
    ∀ (ε : ℝ), 0 < ε →
      {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ OAI.NumberTheory.ABC.quality a b c > 1 + ε}.Finite :=
  OAI.NumberTheory.ABC.abc.variants.quality

open OAI.NumberTheory.ABC.Effective

public theorem problem_log_radical_bound :
    ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
      0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (heightThreshold η : ℝ) ≤ Real.log c →
      (1 - η) * Real.log c < Real.log (radical (a * b * c)) :=
  OAI.NumberTheory.ABC.Effective.log_radical_bound

public theorem problem_explicit_abc_bound :
    ∀ (δ : ℝ), 0 < δ → ∀ (a b c : ℕ),
      0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ) :=
  OAI.NumberTheory.ABC.Effective.explicit_abc_bound

public theorem problem_strict_cutoff :
    ∀ (δ : ℝ), 0 < δ → ∀ (t : RawTriple),
      Admissible t → cutoff δ ≤ t.2.2 → ratio δ t < ratio δ (1, 1, 2) :=
  OAI.NumberTheory.ABC.Effective.strict_cutoff

public theorem problem_optimal_multiplier :
    ∀ (δ : ℝ), 0 < δ →
      (cut δ).Finite ∧ 0 < optimum δ ∧ IsLeast (multipliers δ) (optimum δ) ∧
        IsGreatest (ratio δ '' cut δ) (optimum δ) :=
  OAI.NumberTheory.ABC.Effective.optimal_multiplier

public theorem problem_primrec_maximizers :
    ∃ (limit : ℕ → ℕ → ℕ) (best : ℕ → ℕ → List RawTriple),
      Primrec₂ limit ∧ Primrec₂ best ∧ ∀ p q : ℕ, 0 < p → 0 < q →
        let δ := (p : ℝ) / q
        limit p q = cutoff δ ∧ best p q ≠ [] ∧
          ∀ t, t ∈ best p q ↔ Admissible t ∧ ratio δ t = optimum δ :=
  OAI.NumberTheory.ABC.Effective.primrec_maximizers

public theorem problem_primrec_optimum :
    ∃ (power : ℕ → ℕ → ℕ × ℕ) (digits : ℕ × ℕ → ℕ → ℕ),
      Primrec₂ power ∧ Primrec₂ digits ∧ ∀ p q : ℕ, 0 < p → 0 < q →
        let δ := (p : ℝ) / q
        let v := power p q
        0 < v.2 ∧ optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
          optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
          ∀ n : ℕ, digits (p, q) n = ⌊optimum δ * 2 ^ n⌋₊ :=
  OAI.NumberTheory.ABC.Effective.primrec_optimum

open OAI.NumberTheory.Vojta.Unbounded
open scoped BigOperators

public theorem problem_sharp_higher_abc :
    ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
      ∃ P : MvPolynomial (Fin n) ℚ,
        P ≠ 0 ∧
        P.IsHomogeneous P.totalDegree ∧
        (n = 2 → P = 1) ∧
        ∀ u : ℝ, 0 < u →
          ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
            [Algebra F E] (a : Fin (n + 1) → E),
            ∑ i, a i = 0 →
            (∀ i, a i ≠ 0) →
            MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
            Module.finrank F (ratioField F a) ≤ b →
              tupleHeight a ≤ (1 + ε) * (radical a + charge F E) + C * cost u F :=
  OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc

open OAI.NumberTheory.Vojta.Unbounded.Four

public theorem problem_minimal_four_term_exception :
    (∀ c : ℝ, 1 < c → Smallest c) ∧ CanCompute toQbar bad :=
  OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception
