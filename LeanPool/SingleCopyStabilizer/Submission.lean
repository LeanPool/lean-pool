/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SingleCopyStabilizer.ExactLearningTheorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exact_learning.{u_1} :
    ∀ {ι : Type u_1} [Fintype ι] [DecidableEq ι]
      (S : LeanPool.SingleCopyStabilizer.PureStabilizerState ι) (δ : ℝ),
      0 < δ →
        δ ≤ 1 →
          have T :=
            LeanPool.SingleCopyStabilizer.SharpExactLearning.roundBudget (Fintype.card ι) δ;
          1 - δ ≤
              LeanPool.SingleCopyStabilizer.ExactLearningTheorem.successProbability T S ∧
            ∀
              d ∈
                (LeanPool.SingleCopyStabilizer.OutputCorrectness.descriptionPMF T
                    S).support,
              d.1.length = T ∧
                LeanPool.SingleCopyStabilizer.ExactResources.protocolCopyCount d.1 =
                    2 * T + 1 ∧
                  LeanPool.SingleCopyStabilizer.ExactResources.protocolGateCost d.1 ≤
                      (Fintype.card ι + 1) * T ^ 2 ∧
                    LeanPool.SingleCopyStabilizer.InstructionSemantics.instructionsEquiv
                          (LeanPool.SingleCopyStabilizer.ExactResources.circuitInstructions
                            d.1) =
                        LeanPool.SingleCopyStabilizer.Circuit.circuitEquiv d.1 ∧
                      LeanPool.SingleCopyStabilizer.Measurement.IsNormalized
                        (LeanPool.SingleCopyStabilizer.Circuit.decode d.1 d.2) :=
  _root_.LeanPool.SingleCopyStabilizer.ExactLearningTheorem.exact_learning
