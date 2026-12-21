/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7Free

/-!
A product can be witnessed by successive free realizations in models containing all preceding
entries. Each point realizes the minimal type because it lies in the point set. The nonempty
outsideness is a separate tip.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private theorem realizes_of_point {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (hM : K.Mem M)
    {x : M.carrier} (hx : InPointSet D M incl x) : D.realizes M incl x := by
  obtain ⟨N0, f0, g0, b0, hN0, hf0, hg0, _, hcomp0, hb0, hr0⟩ := hx
  have hiff := hD.map_strong N0 M f0 g0 [b0] hN0 hM hf0 hg0
  have hleft : D.productCopies N0 f0 [b0] := (D.singleton N0 f0 b0).mpr hr0
  have hright : D.productCopies M (g0.comp f0) [g0 b0] := hiff.mp hleft
  simpa [hcomp0, hb0, D.singleton] using hright

theorem infra_10_7_to_product (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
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
          (∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
              FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) →
            IsProductOverBase D B N g xs := by
  obtain ⟨lam, hlam, T, hT, hfree⟩ := infra_10_7_free K D hD hD0 hls0 W hW hlev hne C hPS hT5
  refine ⟨lam, hlam, T, hT, ?_⟩
  intro B N g hBW hB hN hg hNc xs hpts hindep
  refine ⟨fun x hx => realizes_of_point D hD N (g.comp B.copy) hN (hpts x hx), ?_⟩
  intro i
  by_cases hxs : xs = []
  · subst hxs
    exact Fin.elim0 i
  · exact hfree B N g hBW hB hN hg hNc xs hxs hpts hindep i

end
end AEC
