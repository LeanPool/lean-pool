/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.BAMatch83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the host-order arrow is componentwise strong.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3368-3370): "The vertex LS witnesses prove X_H → Y_H → L_H
componentwise strong over X_H → L_H. They also prove this for maps induced by order embeddings of
H, including mixed sizes. ... Since arrows of C are componentwise, these are underlying arrows."
The host-order arrow is a system arrow, hence componentwise strong (`SystemArrow.onVertex_strong`).
interpretation (Dec 9) of aec.tex 3368-3370: the vertex LS witnesses are the strongness of
`X_H → Y_H → L_H` and of the maps induced by order embeddings of `H`. This arrow is induced by an
order embedding of the chart, and its strongness is the system-arrow field. `hLS` is passed by the
assembly and is not consulted here.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_bm_toA_general`. -/
theorem infra_83_bm_tr_strong_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (_hLS : D.VertexLS)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)) :
    ∀ v, K.Strong (f.onVertex v) :=
  f.onVertex_strong

end
end AEC
