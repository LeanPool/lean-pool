/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:539-546
- step: Pointed categoricity at µ would make this model isomorphic to N over $ M_{0}. $
- excerpt: Pointed categoricity at µ would make this model isomorphic to N over $ M_{0}, a $
  contradiction.
- note: the tower model is grown from `N` by a strong copy-preserving map, so the two copies of
  `M₀` have the same stabilized diagram (Proposition 4.2), and bounded-diagram homogeneity at the
  sufficiently closed level µ (Proposition 4.3) identifies the models over `M₀`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **Pointed categoricity at a sufficiently closed level (Theorem 10.9, last step).** Two
pointed models of one single-model level `μ > λ₀` joined by a strong copy-preserving map are
isomorphic over `M₀`. -/
theorem infra_10_9_compare (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ (singleModelDataOfCategorical K).eligible) (hlμ : D.lam0 < μ)
    (N M : PointedModel K D) (hN : Model.card N.M = μ) (hM : Model.card M.M = μ)
    (g : Language.Embedding K.τ N.M.carrier M.M.carrier) (hg : K.Strong g)
    (hgc : g.comp N.copy = M.copy) :
    ∃ e : N.M.carrier ≃[K.τ] M.M.carrier,
      K.Strong e.toEmbedding ∧ e.toEmbedding.comp N.copy = M.copy := by
  let P := singleModelDataOfCategorical K
  have hα : #D.M0.carrier < μ := D.card_eq.trans_lt hlμ
  have hS : P.D.SameD N.M M.M N.copy M.copy :=
    P.sameD_of_strong hμ hμ hN hM g hg N.copy M.copy
      (fun a => DFunLike.congr_fun hgc a) hα hα
  obtain ⟨e, he⟩ := P.sameD_equiv hμ hN hM hS hα
  refine ⟨e, strong_of_equiv K e (K.strong_mem_cod N.copy N.copy_strong), ?_⟩
  ext a
  exact he a

end
end AEC
