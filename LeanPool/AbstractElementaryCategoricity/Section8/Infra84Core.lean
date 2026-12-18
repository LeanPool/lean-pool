/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84SubobjectGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84StripGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84EmbedGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84Cor67General
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84BoundGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84DetermineGeneral

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:401-406
- step: For each σ < ν there is a bound k(σ) < ν, uniform in these objects, with the following
  property.
- excerpt: For each σ < ν there is a bound k(σ) < ν, uniform in these objects, with the following
  property. If v ∈ T and v' ∈ T' have length at most σ, their comparisons on joint tests from U and
  C of total size at most k(σ) determine their comparisons on all such tests of total size < ν.
  Tests in U' are read by the specified map.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the standing hypotheses of Lemma 8.3
(`hfix`, `hTA`, `hcompIso`, `hElig`, `[CategoricalUnbounded K]`; aec.tex 3301, 3303), because the
proof
presents the pair by Lemma 8.3 (aec.tex 3407 "Present (A, U, b) as F^b(H)"). -/
theorem infra_84_testing_subclass {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ hE : EligibleSubclass W.eligible T, Lemma84TestingOn W P ⟨hE.1, hE.2.1⟩ := by
  exact infra_84_determine_general W P hpack harr hfix hiso hTA hcompIso hElig
    (infra_84_subobject_general W hpack)
    (infra_84_strip_general : Infra84Strip.{u})
    (infra_84_embed_general W hpack)
    (infra_84_cor67_general W hpack)
    (infra_84_bound_general W hpack)

theorem infra_84_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible) :
    Lemma84Conclusion W P := by
  obtain ⟨T, hT, test⟩ := infra_84_testing_subclass W P hpack harr hfix hiso hTA hcompIso hElig
  exact ⟨T, ⟨hT.1, hT.2.1⟩, test⟩

end
end AEC
