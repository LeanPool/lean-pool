/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.BAMatch83
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83VertexLsGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the host-order arrow induced by a chart embedding.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3382): "The host-order embedding identifies u with u_* and
embeds X_H into X." Substitution of positions along an order embedding of the chart
(aec.tex 2103 "Substitution of positions along an order embedding induces an arrow") is a system
arrow of the presentations `F(α) → F(β)`, read through the identifications `eX`, `eY` by
`conjugate83` (the same reading as `transport83`, for an arrow of shape `S`). One statement for
`X_H → X` (`φJ`, `genX`, `eJ`) and for `L_H → L` (`lexSumEmb83 φJ φW`, `genL`, `eL`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_bm_toA_general`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `hX` and `hY` say the identifications are
isomorphisms of systems (aec.tex 3364 "X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)"; aec.tex 3341
"choose a pair X = F(J)"; aec.tex 3343 "L = F(J + W)"), so they commute with the specified maps.
Discharged by `Template83G.genX_edge` / `genL_edge` and `Sample83G.eJ_edge` / `eL_edge`. -/
theorem infra_83_bm_tr_arrow_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    (X : W.Object μ hμ) (Y : W.Object ν hν)
    {α β : Type u} [LinearOrder α] [Nonempty α] [LinearOrder β] [Nonempty β] (φ : α ↪o β)
    (eX : ∀ v, ((W.template.present α).obj v).carrier ≃[K.τ]
      ((W.asSystem hμ X).obj v).carrier)
    (eY : ∀ v, ((W.template.present β).obj v).carrier ≃[K.τ]
      ((W.asSystem hν Y).obj v).carrier)
    (hX : ∀ i j (h : S.specified i j) (x : ((W.template.present α).obj i).carrier),
      (W.asSystem hμ X).edge h (eX i x) = eX j ((W.template.present α).edge h x))
    (hY : ∀ i j (h : S.specified i j) (x : ((W.template.present β).obj i).carrier),
      (W.asSystem hν Y).edge h (eY i x) = eY j ((W.template.present β).edge h x)) :
    ∃ f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y),
      ∀ v x, f.onVertex v (eX v x) =
        eY v ((W.template.onOrder φ).onVertex v x) :=
  ⟨conjugate83 (W.template.onOrder φ) eX eY hX hY,
    fun v x => conjugate83_apply (W.template.onOrder φ) eX eY hX hY v x⟩

end
end AEC
