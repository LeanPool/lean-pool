/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ScottMeasurement.Probability.Finite
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theorem_4_1_vector.{u} :
    ∀ {B : Type u} [BooleanAlgebra B] [Finite B] (R : B → B → Prop),
      Scott1964.MeasurementStructures.RealizableProbability R ↔
        Scott1964.MeasurementStructures.ProbNontrivial R ∧
          Scott1964.MeasurementStructures.ProbNonneg R ∧
            Scott1964.MeasurementStructures.ProbTotal R ∧
              Scott1964.MeasurementStructures.ProbVectorCancellation R :=
  _root_.Scott1964.MeasurementStructures.theorem_4_1_vector
