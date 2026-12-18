/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7PrimeAvoid

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:108-111
- step: coding (bridge step (a)): a strong map between models of size λ₀ in K is an arrow of the
  single-model scheme between their codes at level λ₀ (Proposition 5.6's objects: the K-models
  coded on λ₀), commuting with the coding isomorphisms; λ₀ is eligible by `D.LamClosed`.
- excerpt: aec.tex 3963 "These definitions do not depend on the section. Any two sections are
  joined by a larger one, and the embeddings into that section preserve their types over $
  M_{0}.$"; 3941 (Proposition 10.2) "over every $ M_{0} \leq_K A ∈ K $ of size \(λ_{0},\) there is
  exactly one nonalgebraic extension of $ p_{0}.$ This extension is its free lift."; 2688
  (Proposition 6.12) "For bounded types $ p(x) $, $ q(y) $ over $ A $, realize $ p $ in an
  extension $ B \ge A $ and then realize $ q^{B} $ in a further extension."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): bridge step (a) of `infra_10_3_swap_tail`.
  Proposition 6.12 is proved for the objects of the single-model scheme (`proposition_6_12`,
  AEC/Section6/ProductTied.lean), so the size-λ₀ sections of Definition 10.3 and the copy of M₀ are
  coded there (`SMObject.ofModel`). No paper statement changes. Proved (Dec 15): the transported
  map `eN ∘ g ∘ eM⁻¹` is strong by `transport_strong` and `strong_trans`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_swap_code (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) :
    ∀ (M N : Model K.τ) (hM : K.Mem M) (hN : K.Mem N) (hMc : Model.card M = D.lam0)
      (hNc : Model.card N = D.lam0) (g : Language.Embedding K.τ M.carrier N.carrier),
      K.Strong g →
      ∃ a : SystemArrow K oneVertexShape
          ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel M hM hMc))
          ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel N hN hNc)),
        ∀ x, a.onVertex PUnit.unit (SMObject.ofModelEquiv M hM hMc x) =
          SMObject.ofModelEquiv N hN hNc (g x) := by
  intro M N hM hN hMc hNc g hg
  set eM := SMObject.ofModelEquiv M hM hMc
  set eN := SMObject.ofModelEquiv N hN hNc
  have hsymm : K.Strong eM.symm.toEmbedding := by
    have := K.transport_strong (Language.Embedding.refl K.τ _) eM.symm
      (K.strong_refl _ (SMObject.ofModel M hM hMc).mem)
    rwa [Language.Embedding.comp_refl] at this
  have hf : K.Strong (eN.toEmbedding.comp (g.comp eM.symm.toEmbedding)) :=
    K.transport_strong _ eN (K.strong_trans _ _ hsymm hg)
  refine ⟨oneVertexArrow (hM := (SMObject.ofModel M hM hMc).mem)
    (hN := (SMObject.ofModel N hN hNc).mem) _ hf, fun x => ?_⟩
  change eN (g (eM.symm (eM x))) = eN (g x)
  simp

end
end AEC
