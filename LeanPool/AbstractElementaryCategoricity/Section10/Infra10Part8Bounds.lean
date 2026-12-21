/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
# Hole tip `infra_10_8_bounds`

Lemma 10.8: one cardinal `β` bounding the approximation list, and a level above the stable-diagram
threshold for that length.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_8_bounds (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (_hD : D.ProductAxioms) (SD : StableDiagram K) :
    ∃ β : Cardinal.{u}, aleph0 ≤ β ∧ D.lam0 ≤ β ∧ ∃ lam : Cardinal.{u}, SD.t β ≤ lam := by
  refine ⟨max ℵ₀ D.lam0, le_max_left _ _, le_max_right _ _, SD.t (max ℵ₀ D.lam0), le_rfl⟩

end
end AEC
