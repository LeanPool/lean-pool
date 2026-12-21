/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7FreeLaterLong

/-!
A later entry lies outside a strong extension of a model that already contains the pointed base
and the earlier entries. A list of length at most one has no such index. Longer lists are a
separate tip.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_7_free_later (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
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
            ∀ i : Fin xs.length, i.val ≠ 0 →
              ∃ (N' : Model K.τ) (h : Language.Embedding K.τ N.carrier N'.carrier)
                (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N'.carrier)
                (b : Language.Embedding K.τ B.M.carrier M'.carrier),
                K.Mem N' ∧ K.Mem M' ∧ K.Strong h ∧ K.Strong k ∧ K.Strong b ∧
                (∀ x, k (b x) = h (g x)) ∧
                (∀ j : Fin xs.length, j < i → ∃ y, k y = h (xs.get j)) ∧
                ∀ y, k y ≠ h (xs.get i) := by
  obtain ⟨lam, hlam, T, hT, hlong⟩ := infra_10_7_free_later_long K D hD hD0 hls0 W hW hlev hne C
    hPS hT5
  refine ⟨lam, hlam, T, hT, ?_⟩
  intro B N g hBW hB hN hg hNc xs _hne hpts hindep i hi
  by_cases hshort : xs.length ≤ 1
  · exfalso
    exact hi (Nat.lt_one_iff.mp (lt_of_lt_of_le i.isLt hshort))
  · have hlen : 2 ≤ xs.length := Nat.succ_le_of_lt (Nat.lt_of_not_le hshort)
    exact hlong B N g hBW hB hN hg hNc xs hlen hpts hindep i hi

end
end AEC
