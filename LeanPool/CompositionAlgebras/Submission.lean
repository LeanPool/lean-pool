/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CompositionAlgebras.Composition.Classification
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_hurwitz_classification.{u} :
    ∀ {C : Type u} [NonAssocRing C] [Module ℝ C]
      [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
      [CompositionAlgebra C] [Nontrivial C] [FiniteDimensional ℝ C],
      (∃ (f : C ≃ₗ[ℝ] ℝ), CompositionAlgebra.IsCompIso f) ∨
        (∃ (f : C ≃ₗ[ℝ] ℂ), CompositionAlgebra.IsCompIso f) ∨
          (∃ (f : C ≃ₗ[ℝ] Quaternion ℝ), CompositionAlgebra.IsCompIso f) ∨
            ∃ (f : C ≃ₗ[ℝ] Octonion), CompositionAlgebra.IsCompIso f :=
  _root_.CompositionAlgebra.hurwitz_classification
