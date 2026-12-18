/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7FromOne
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7FromLong

/-!
The converse base change for a nonempty list: a product over the pointed base is geometrically
independent over `P(B)`. A singleton is the product step applied to a `λ₀`-hull. Longer lists
are a separate tip.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_7_from_pos (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms) {lam : Cardinal.{u}} (hlam : D.lam0 < lam)
    (hls0 : ls K ≤ D.lam0) :
    ∀ (B : PointedModel K D) (N : Model K.τ)
      (g : Language.Embedding K.τ B.M.carrier N.carrier),
      K.Mem B.M → K.Mem N → K.Strong g → lam ≤ Model.card B.M →
      ∀ xs : List N.carrier, xs ≠ [] → (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
        IsProductOverBase D B N g xs →
          ∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
            FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs) := by
  intro B N g hB hN hg hBcard xs hne hpts hprod F hF
  by_cases hlen : xs.length = 1
  · exact infra_10_7_from_one K D hD hls0 B N g hB hN hg
      ((le_of_lt hlam).trans hBcard) xs hlen hpts hprod F hF
  · exact infra_10_7_from_long K D hD hlam hls0 B N g hB hN hg hBcard xs hne hlen
      hpts hprod F hF

end
end AEC
