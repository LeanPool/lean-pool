/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7ToProduct
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7FromProduct

/-!
# Proposition 10.7

Both directions of the change-of-base equivalence, at the closed level chosen for the forward
direction.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_10_7_assemble`. -/
theorem infra_10_7_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (W : WorkingScheme K oneVertexShape.{u}) (hW : IsWorkingPackage W)
    (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) (hPS : C.IsPointedScheme) (hT5 : ∃ T5 : Set Cardinal.{u},
      EligibleSubclass W.eligible T5) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ∃ T : Set Cardinal.{u}, StrongTail W.eligible T ∧
      ∀ (B : PointedModel K D) (N : Model K.τ)
        (g : Language.Embedding K.τ B.M.carrier N.carrier),
        C.IsLargeObject T lam B → K.Mem B.M → K.Mem N → K.Strong g → Model.card N = Model.card B.M →
        ∀ xs : List N.carrier, (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
          ((∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
              FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) ↔
            IsProductOverBase D B N g xs) := by
  obtain ⟨lam, hlam, T, hT, hfwd⟩ := infra_10_7_to_product K D hD hD0 hls0 W hW hlev hne C hPS hT5
  have hrev := infra_10_7_from_product K D hD hlam hls0
  refine ⟨lam, hlam, T, hT, fun B N g hBW hB hN hg hNc xs hxs => ?_⟩
  constructor
  · intro hindep
    exact hfwd B N g hBW hB hN hg hNc xs hxs hindep
  · intro hprod
    exact hrev B N g hB hN hg hBW.card_le xs hxs hprod

end
end AEC
