/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LowDimSolvClassification.Classification3
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_classification.{u_1, u_2} :
    ∀ {K : Type u_1} {L : Type u_2} [Field K] [LieRing L]
      [LieAlgebra K L],
      Module.finrank K L = 3 →
        LieAlgebra.IsSolvable L →
          Nonempty (L ≃ₗ⁅K⁆ LieAlgebra.Dim3.Abelian K) ∨
            Nonempty (L ≃ₗ⁅K⁆ LieAlgebra.Dim3.Heisenberg K) ∨
              Nonempty (L ≃ₗ⁅K⁆ LieAlgebra.Dim3.AffinePlusAbelian K) ∨
                Nonempty (L ≃ₗ⁅K⁆ LieAlgebra.Dim3.Hyperbolic K) ∨
                  (∃ (α : K), α ≠ 0 ∧ Nonempty (L ≃ₗ⁅K⁆ LieAlgebra.Dim3.Family K α 0)) ∨
                    ∃ (α : K), α ≠ 0 ∧ Nonempty (L ≃ₗ⁅K⁆ LieAlgebra.Dim3.Family K α 1) :=
  _root_.LieAlgebra.Dim3.classification
