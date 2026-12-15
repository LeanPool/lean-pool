/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Cyclic.Cover
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Algebra.FiniteSupport.Basic

/-! # Global in the Cyclic development -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

open Real

/-- The qbar for the cyclic number-field estimates, given by `AlgebraicClosure ℚ`. -/
abbrev Qbar := AlgebraicClosure ℚ

/-- The prime sum for the cyclic number-field estimates, given by `∑ᶠ p : Nat.Primes, g p * log
  p.val`. -/
def primeSum (g : Nat.Primes → ℝ) : ℝ :=
  ∑ᶠ p : Nat.Primes, g p * log p.val

/-- Budget, ex δ and frame size. Uses numerical upper bound
−2γ − 2 log (2π) < −4.83. -/
def budget (q : ℝ) : ℝ :=
  2 * log q + 2 * (q / (q-1) * log q - log (q-1)) - 4.83

/-- The local pred for the cyclic number-field estimates, given by `Shape → (p : Nat.Primes) →
  ℝ → PadicAlgCl p.val → ℝ → Prop`. -/
abbrev LocalPred :=
  Shape → (p : Nat.Primes) → ℝ → PadicAlgCl p.val → ℝ → Prop

/-- The inverse stable condition, expressed by `∀ t ∈ R, ∀ σ : Qbar →+* Qbar, (σ w = w → σ t ∈
  R) ∧ (σ w ≠ w → (σ t)⁻¹ ∈ R)`. -/
def inverseStable (w : Qbar) (R : Finset Qbar) : Prop :=
  ∀ t ∈ R, ∀ σ : Qbar →+* Qbar,
    (σ w = w → σ t ∈ R) ∧ (σ w ≠ w → (σ t)⁻¹ ∈ R)

/-- The pad val for the cyclic number-field estimates, given by `-log ‖x‖ / log p`. -/
def padVal {p : ℕ} [Fact p.Prime] (x : PadicAlgCl p) : ℝ :=
  -log ‖x‖ / log p

/-- The pad min for the cyclic number-field estimates, given by `2 / s.n * min (padVal a)
  (padVal b)`. -/
def Shape.padMin (s : Shape) {p : ℕ} [Fact p.Prime] (a b : PadicAlgCl p) : ℝ :=
  2 / s.n * min (padVal a) (padVal b)

/-- The global predicate in the cyclic number-field estimates. -/
def Global (Local : LocalPred) : Prop :=
  ∀ (s : Shape) (w : Qbar) (R : Finset Qbar)
    {ι : Type} [Fintype ι] [Nonempty ι]
    (a b : ι → Qbar) (q A : ℝ) (g cap : Nat.Primes → ℝ),
    s.Root w →
    inverseStable w R →
    (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) →
    (∀ i, a i / b i ∈ R) →
    1 < q →
    g.HasFiniteSupport → cap.HasFiniteSupport →
    (∀ i (σ : Qbar →+* ℂ),
      log (‖σ (a i)‖ ^ ((2:ℝ)/s.n) + ‖σ (b i)‖ ^ ((2:ℝ)/s.n)) ≤ A) →
    (∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : ι → ℝ,
        (∀ i, Local s p q (σ (a i) / σ (b i)) (d i) ∧
          s.padMin (σ (a i)) (σ (b i)) ≤ cap p) ∧
        Fintype.card ι * g p ≤
          ∑ i, (d i + s.padMin (σ (a i)) (σ (b i)))) →
    9 + primeSum cap ≤ A →
    primeSum g ≤
      A + s.delta + max 0 (log ((s.n : ℝ) * R.card / 2) + budget q)

end OAI.NumberTheory.Beal.Cyclic
