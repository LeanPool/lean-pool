/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Effective.AlgebraicCodeSpecification
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.Exact
import LeanPool.ABCConjecture.NumberTheory.Transcendence.Effective.StandardCode

/-! # Algebraic Normalization -/

public section

namespace OAI.NumberTheory.Transcendence.Effective

theorem AlgNormalization.assemblyStep : AlgNormalization where
  decode := decodeAlg_graph
  normalize := by
    apply (can_iff_computable (Spec := fun z z' => decodeAlg z' = decodeAlg z ∧
      ∀ y : ℝ, z'.describes y ↔ y = (decodeAlg z : ℝ))).mp
    eff_intro z
    eff_search
    · obtain ⟨z', h⟩ := exists_describes (decodeAlg z)
      refine ⟨z', Eq.symm (Subtype.ext ?_), h⟩
      have hu : ∃! y, z'.describes y := ⟨_, (h _).mpr rfl, fun x => (h x).mp⟩
      exact (decodeAlg_graph ..).mpr ⟨fun _ => (h _).mpr rfl, fun a => (a hu).elim⟩
    · eff
    · eff_intro z'
      eff_apply can_semi_of_decide
      rw [Subtype.ext_iff]
      eff_apply esa.decide
      esa_eff

end OAI.NumberTheory.Transcendence.Effective
