/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PointwiseComposition
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_no_quotient_of_enumerable_axioms :
    ∀ (T : PointwiseComposition.FFL.FirstOrder.ArithmeticTheory) [𝐏𝐀 ≼ T]
      [PointwiseComposition.FFL.Entailment.Consistent T],
      REPred (PointwiseComposition.FailureOfComposition.AxiomCodes T) →
        PointwiseComposition.FailureOfComposition.ConcreteIndices.NoIndexQuotientComposition
          T :=
  _root_.PointwiseComposition.no_quotient_of_enumerable_axioms
