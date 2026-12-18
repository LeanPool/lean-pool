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
- step: the host-order arrow preserves the distinguished data.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Definition 5.2(2), aec.tex 2103): "Fixed distinguished data are included in this
request." A fixed datum is a label on the empty list, so substitution along an order embedding
sends it to itself (`preserves_of_fixed`). The host-order arrow therefore preserves the
distinguished data.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `hSL : DDFixedAt` is the hypothesis of
`infra_83_evaluate_on_H_general`, threaded into `infra_83_bm_toA_general`. Without it the data of
an arbitrary scheme need not be the fixed terms of the presentation.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `hfixX` and `hfixY` say the data of the
two objects are those fixed terms through `eX` and `eY` (aec.tex 2103 "Fixed distinguished data
are included in this request"; aec.tex 3341 "choose a pair X = F(J)"; aec.tex 3343 "L = F(J + W)";
aec.tex 3364 "X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)"). `preserves_of_fixed` needs the
objects to be the presentation itself; these clauses are the reading on `X_H`, `L_H`, `X`, and `L`.
-/
theorem infra_83_bm_tr_dd_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R}
    (hSL : DDFixedAt DD SL.pres SL.ft)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν}
    {α β : Type u} [LinearOrder α] [Nonempty α] [LinearOrder β] [Nonempty β] (φ : α ↪o β)
    (eX : ∀ v, ((W.template.present α).obj v).carrier ≃[K.τ]
      ((W.asSystem hμ X).obj v).carrier)
    (eY : ∀ v, ((W.template.present β).obj v).carrier ≃[K.τ]
      ((W.asSystem hν Y).obj v).carrier)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    (hf : ∀ v x, f.onVertex v (eX v x) =
      eY v ((W.template.onOrder φ).onVertex v x))
    (hfixX : DDHostClause DD SL.ft hSL.choose X eX)
    (hfixY : DDHostClause DD SL.ft hSL.choose Y eY) :
    DD.Preserves f := by
  obtain ⟨σX, hX⟩ := hfixX
  obtain ⟨σY, hY⟩ := hfixY
  refine ⟨σX.trans σY.symm, fun i => ⟨?_, ?_⟩⟩
  · rw [Equiv.trans_apply, (hY (σY.symm (σX i))).1, Equiv.apply_symm_apply, (hX i).1]
  · have hmap := SL.fs.realize_map φ (SL.ft.vtx (σX i)) (SL.ft.term (σX i))
    have hsub : (⟨(SL.ft.term (σX i)).label,
        φ ∘ (SL.ft.term (σX i)).pos,
        φ.strictMono.comp (SL.ft.term (σX i)).increasing⟩ :
        SupportTerm (SL.fs.Lab (SL.ft.vtx (σX i))) (SL.fs.arity (SL.ft.vtx (σX i))) β) =
        SL.ft.term (σX i) :=
      SL.ft.eq_term (σX i) _ rfl
    rw [hsub] at hmap
    have hYd := (hY (σY.symm (σX i))).2
    rw [Equiv.apply_symm_apply] at hYd
    rw [(hX i).2, SystemArrow.mapOcc_mk, hf, hmap, ← hYd, Equiv.trans_apply]

end
end AEC
