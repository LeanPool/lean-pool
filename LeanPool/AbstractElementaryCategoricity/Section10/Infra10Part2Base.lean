/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
# Hole tip `infra_10_2_base`

Proposition 10.2: a closed level `λ₀ ≥ ℵ₀` and a model of that size.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Choose `λ₀` closed under the single-model package and the singleton-type bound, and a model
of that cardinality. -/
theorem infra_10_2_base (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    ∃ lam0 : Cardinal.{u}, aleph0 ≤ lam0 ∧ LamClosedLevel K lam0 ∧
      ∃ M0 : Model K.τ, K.Mem M0 ∧ Model.card M0 = lam0 := by
  obtain ⟨lam0, -, h⟩ := exists_lamClosedLevel K ℵ₀
  exact ⟨lam0, h.1.le, h, h.categorical.exists_model⟩

end
end AEC
