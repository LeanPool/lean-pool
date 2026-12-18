/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralStages
public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83IsolationMatchedGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BaMarkGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BaMatchGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Bounded horizontal arity.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, "Bounded horizontal arity", 3372-3385): "The mixed stationary
prescription first shows that the mark in Y_H realizes p_{X_H}. ... It follows that tp(b, c/X_H) is
isolated relative to b." REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): restated
from a trivially true support stub to a stage of the general `Template83G`
(`Lemma83GeneralStages`).
REPAIR OF STUB DECOMPOSITION (Dec 8 night, stage-5 split; not of the paper): proved from the mark
piece `infra_83_ba_mark_general`, the matching piece `infra_83_ba_match_general` and the isolation
property `hmatch` of the levels of `R` (`MatchedIsolation83`, supplied in `infra_83_values_general`
by `infra_83_isolation_matched_general`; 3363 "Let H be a well-order of a sufficiently closed input
size λ", 3385 "its fragment bound is below λ by closure").
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `hamR` is amalgamation at the levels of `R`
(aec.tex 2643 "At sufficiently closed levels, C has amalgamation"; aec.tex 3339 "on a further class
of sufficiently closed eligible levels"). -/
theorem infra_83_bounded_arity_isolation_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (hamR : ∀ μ (_hμR : μ ∈ R) (hμ : μ ∈ W.eligible), General.AmalgamationAt W hμ)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc)
    (hLS : D.VertexLS) (hSL : DDFixedAt DD SL.pres SL.ft)
    (hmatch : MatchedIsolation83 W R) : D.BoundedArity hLS := by
  intro I _ _ _ hI
  refine ⟨infra_83_ba_mark_general W P hpack harr hiso hTA hcompIso hElig R hR hamR D hLS hSL I hI,
    fun q cIdx c hc hq => ?_⟩
  obtain ⟨l, hl, hlR, hIl, A, U, toA, htoA, incl, hincl, ι, r, hr, hι, halm, dU, hd, himg, hExt,
    hIso⟩ := infra_83_ba_match_general W P hpack harr hiso hTA hcompIso hElig R hR D hLS hSL I hI
      q cIdx c
      hc hq
  exact hmatch #I l (D.hT.1 hI) hl (D.hTR hI) hlR hIl A U (D.X I hI) (D.Y I hI) toA htoA incl hincl
    (D.incl I hI) (hLS.1 I hI).1 r hr hι halm _ dU hd himg hExt hIso

end
end AEC
