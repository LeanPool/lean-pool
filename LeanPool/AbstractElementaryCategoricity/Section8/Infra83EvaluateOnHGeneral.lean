/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralStages
public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalColoursGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalTemplateGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Evaluate the extracted term data on H.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, 3362-3366): "Let H be a well-order of a sufficiently closed input
size λ, and evaluate the extracted term data on H. ... X_H = F(J_H), Y_H ≃ F(Z_H),
L_H = F(J_H + W_H). Representation equalities concern fixed finite tuples of terms and therefore
hold in actual homogeneous samples." REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper):
restated from a trivially true support stub to a stage of the general `Template83G`
(`Lemma83GeneralStages`). (Previously a wrapper of
`infra_83_values_general`.)
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): proved from two pieces, the colours
evaluated on `H` (`infra_83_eval_colours_general`) and the template read off that evaluation
(`infra_83_eval_template_general`). -/
theorem infra_83_evaluate_on_H_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (SL : SampleLang83G W P R) (Hc : Hulls83G SL) (hSL : DDFixedAt DD SL.pres SL.ft) :
    ∃ D : Template83G W P R DD SL Hc, Template83ChartProvenance D := by
  obtain ⟨A⟩ := infra_83_eval_colours_general W P hpack harr hiso hTA hcompIso hElig R hR SL Hc
  obtain ⟨-, -, -, D, ⟨-, hchart⟩⟩ :=
    infra_83_eval_template_general W P hpack (DD :=
      DD) harr hiso hTA hcompIso hElig R hR SL Hc A hSL
  exact ⟨D, hchart⟩

end
end AEC
