/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralChartsObj

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the template charts carry the fixed distinguished data.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)

/-- English (Definition 5.2(2), aec.tex 2103): "Fixed distinguished data are included in this
request." In the canonical template, `X_H = Xo = N.pres` and `genX = eXo = N.e` (and the same for
`L_H`; aec.tex 3364 "X_H = F(J_H), ... L_H = F(J_H + W_H)"; aec.tex 3341 "choose a pair X = F(J)";
aec.tex 3343 "L = F(J + W)"), so the fixed-data clauses are `hSL` itself.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): supplies `Template83G.ddGenX` and
`ddGenL` inside `infra_83_eval_template_general`. -/
theorem infra_83_eval_ddgen_general {DD : DistinguishedData W}
    (hSL : DDFixedAt DD SL.pres SL.ft) :
    (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
      DDHostClause DD SL.ft hSL.choose (Xo Hc A SL.pres I hI) (eXo Hc A SL.pres I hI)) ∧
    (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
      DDHostClause DD SL.ft hSL.choose (Lo Hc A SL.pres I hI) (eLo Hc A SL.pres I hI)) := by
  refine ⟨fun I _ _ _ hI => ?_, fun I _ _ _ hI => ?_⟩
  · have : Fact (IsPadded (Ch Hc 0 I)) := ⟨((size Hc A I hI).1 0).2⟩
    obtain ⟨σ, hσ⟩ := hSL.choose_spec.2 (A.hT.1 hI) (Ch Hc 0 I) ((size Hc A I hI).1 0).1
    exact ⟨σ, hσ⟩
  · have : Fact (IsPadded (Ch Hc 0 I ⊕ₗ Ch Hc 2 I)) := ⟨(size Hc A I hI).2.2⟩
    obtain ⟨σ, hσ⟩ := hSL.choose_spec.2 (A.hT.1 hI) (Ch Hc 0 I ⊕ₗ Ch Hc 2 I) (size Hc A I hI).2.1
    exact ⟨σ, hσ⟩

end Charts83G
end AEC
