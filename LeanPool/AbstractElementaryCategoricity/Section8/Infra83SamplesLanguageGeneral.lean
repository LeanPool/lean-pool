/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralStages
public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83SamplesHighGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83SampleExpansionGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: The samples and their language.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, "The samples and their language", 3341-3358): "Let F be the template
of C. At arbitrarily high closed input levels choose a pair X = F(J) ≤ Y, Y ≃ F(Z), with Y
all-dominated over X + b. ... Expand a sample by sorts for the orders and charts, chart evaluation
maps, the inclusions, and the mark. ... This is one fixed set-sized finitary expansion."
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): restated from a trivially true
support stub to a stage of the general `Template83G` (`Lemma83GeneralStages`). -/
theorem infra_83_samples_language_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) (hfix : DDFixedPres W DD) :
    ∃ SL : SampleLang83G W P R, DDFixedAt DD SL.pres SL.ft := by
  -- REPAIR OF STUB DECOMPOSITION (Dec 8 night): split into the samples and the expansion
  -- REPAIR OF STUB DECOMPOSITION (Dec 9): with fixed distinguished data (Definition 5.2(2), aec.tex
  -- 2103; aec.tex 4072; `DDFixedPres`)
  obtain ⟨fs, N, ft, hN, hS⟩ := infra_83_samples_high_general W P hpack harr hiso hTA hcompIso
    hElig R hR hfix
  exact infra_83_sample_expansion_general W P hpack harr hiso hTA hcompIso hElig R hR fs N ft hN hS

end
end AEC
