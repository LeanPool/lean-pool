/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149CHKernelInterface
public import Mathlib.Algebra.MvPolynomial.Eval

/-! The uniform finite-test output required from the terminating symbolic CH
induction. This is an explicitly named proposition, not an asserted theorem.
It is independent of the C149 physical model and formula encoding. -/

@[expose] public section


noncomputable section

namespace C149.CohenHormander

open Polynomial C149.PolynomialSignTable

/-- Evaluation of a rational multivariate polynomial at the real parameters. -/
abbrev parameterEval {σ : Type*} (x : σ → ℝ) : MvPolynomial σ ℚ →+* ℝ :=
  MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x

/-- The finite polynomial sign tests required to determine the one-variable sign table. -/
def FiniteTableTests (σ : Type*) : Prop :=
  ∀ ps : List (Polynomial (MvPolynomial σ ℚ)),
    ∃ tests : List (MvPolynomial σ ℚ),
      ∀ x y : σ → ℝ,
        (∀ a ∈ tests,
          SignType.sign (parameterEval x a) = SignType.sign (parameterEval y a)) →
        SameTable (ps.map (fun p => p.map (parameterEval x)))
          (ps.map (fun p => p.map (parameterEval y)))


end C149.CohenHormander
