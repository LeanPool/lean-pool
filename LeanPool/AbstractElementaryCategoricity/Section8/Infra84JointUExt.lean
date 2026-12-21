/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Layout

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:428-446
- step: The layout extends tp(b, u/A) along A → A_{H'}.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (aec.tex 3411–3412). The tuple of `(b, u)` in `U_{H'}`
restricts along `A → A_{H'}` to `tp(b, u/A)`. The arrow is the template arrow
(`presIso.onX ≫ step.onX`), and the values are the images under the `Y`-clause of that
arrow. -/
theorem infra_84_joint_U_ext {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (_hu : #ι < F.ν) :
    SameGaloisType
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      ((⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx ⊕ ι,
          Sum.elim (fun j => B.layU.mapOcc (F.M.b j)) (fun i => B.layU.mapOcc (u i))⟩ :
          TupleOver K S W B.base.hμ B.AH).restrict B.aAH B.haAH)
      (Equiv.refl _) (Equiv.refl _) := by
  refine ⟨F.M.μ, F.M.hμ, B.UH, B.layU, SystemArrow.refl _, B.hlayU,
    W.structural_iso _ _ (SystemArrow.refl _) (W.isStructIso_refl _), ?_, ?_⟩
  · intro v
    ext x
    have hglue := congrFun (congrArg (fun f => f.onVertex v) B.hglue) x
    simp only [SystemArrow.comp, SystemArrow.refl, Language.Embedding.comp_apply] at hglue ⊢
    exact hglue
  · intro i
    cases i with
    | inl j => rfl
    | inr i => rfl

end
end AEC
