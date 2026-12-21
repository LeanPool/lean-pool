/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7FreeHead
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7FreeLater

/-!
Successive freeness of a nonempty product over a pointed base. The first entry lies outside
the image of the base. Later entries are a separate tip.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_7_free (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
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
        ∀ xs : List N.carrier, xs ≠ [] → (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
          (∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
              FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) →
            ∀ i : Fin xs.length,
              ∃ (N' : Model K.τ) (h : Language.Embedding K.τ N.carrier N'.carrier)
                (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N'.carrier)
                (b : Language.Embedding K.τ B.M.carrier M'.carrier),
                K.Mem N' ∧ K.Mem M' ∧ K.Strong h ∧ K.Strong k ∧ K.Strong b ∧
                (∀ x, k (b x) = h (g x)) ∧
                (∀ j : Fin xs.length, j < i → ∃ y, k y = h (xs.get j)) ∧
                ∀ y, k y ≠ h (xs.get i) := by
  obtain ⟨lam, hlam, T, hT, hlater⟩ := infra_10_7_free_later K D hD hD0 hls0 W hW hlev hne C hPS hT5
  refine ⟨lam, hlam, T, hT, ?_⟩
  intro B N g hBW hB hN hg hNc xs hne hpts hindep i
  by_cases hi : i.val = 0
  · exact infra_10_7_free_head K D hD hls0 B N g hB hN hg
      ((le_of_lt hlam).trans hBW.card_le) xs hne hpts hindep i hi
  · exact hlater B N g hBW hB hN hg hNc xs hne hpts hindep i hi

end
end AEC
