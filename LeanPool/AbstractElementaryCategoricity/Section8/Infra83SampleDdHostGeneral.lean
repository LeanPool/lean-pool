/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralStages

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the constructed samples carry the fixed distinguished data.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (aec.tex 3341): "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)". English (aec.tex 3343):
"L = F(J + W)". English (Definition 5.2(2), aec.tex 2103): "Fixed distinguished data are included
in this request." The samples that witness an admissible structure are those values, so `X` and
`L` carry the fixed terms of `N` through `eJ` and `eL`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the field `SampleLang83G.expandsDD` for
the language built in `infra_83_sample_expansion_general`. Not a fact about an arbitrary
`Sample83G`. -/
theorem infra_83_sample_dd_host_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (D : SampleLangData83G W P R)
    (N : General.NaturalPresentation W D.fs (fun J _ => IsPadded J))
    {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hSL : DDFixedAt DD N D.ft)
    {M : Type u} [D.L.Structure M]
    (h : ∃ μ ∈ R, ∃ Sm : Sample83G W P μ, D.ExpandsBy M μ Sm ∧ Sm.PresBy N) :
    ∃ μ ∈ R, ∃ Sm : Sample83G W P μ, D.ExpandsBy M μ Sm ∧
      DDHostClause DD D.ft hSL.choose Sm.M.X Sm.eJ ∧
      DDHostClause DD D.ft hSL.choose Sm.L Sm.eL := by
  obtain ⟨μ, hμR, Sm, hBy, hPres⟩ := h
  obtain ⟨⟨hpadJ, hJ, e, he, heJ⟩, ⟨hpadL, hLW, g, hg, heL⟩⟩ := hPres
  refine ⟨μ, hμR, Sm, hBy, ?_, ?_⟩
  · have : Fact (IsPadded Sm.J.α) := hpadJ
    obtain ⟨-, hall⟩ := hSL.choose_spec
    obtain ⟨σ0, hσ0⟩ := hall Sm.M.hμ Sm.J.α hJ
    obtain ⟨σ1, hσ1⟩ := ((harr (N.pres Sm.M.hμ Sm.J.α hJ) Sm.M.X e).1 he).2
    refine ⟨σ1.symm.trans σ0, fun i => ⟨?_, ?_⟩⟩
    · rw [Equiv.trans_apply σ1.symm σ0 i]
      have h1 := (hσ1 (σ1.symm i)).1
      rw [Equiv.apply_symm_apply] at h1
      exact h1.trans (hσ0 (σ1.symm i)).1
    · rw [← σ1.apply_symm_apply i]
      have hd := (hσ1 (σ1.symm i)).2
      have hdat := (hσ0 (σ1.symm i)).2
      rw [← hd, hdat, SystemArrow.mapOcc_mk]
      have hidx : (σ1.symm.trans σ0) (σ1 (σ1.symm i)) = σ0 (σ1.symm i) := by
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [hidx, heJ]
  · have : Fact (IsPadded (Sm.J.α ⊕ₗ Sm.Wo.α)) := hpadL
    obtain ⟨-, hall⟩ := hSL.choose_spec
    obtain ⟨σ0, hσ0⟩ := hall Sm.M.hμ (Sm.J.α ⊕ₗ Sm.Wo.α) hLW
    obtain ⟨σ1, hσ1⟩ := ((harr (N.pres Sm.M.hμ (Sm.J.α ⊕ₗ Sm.Wo.α) hLW) Sm.L g).1 hg).2
    refine ⟨σ1.symm.trans σ0, fun i => ⟨?_, ?_⟩⟩
    · rw [Equiv.trans_apply σ1.symm σ0 i]
      have h1 := (hσ1 (σ1.symm i)).1
      rw [Equiv.apply_symm_apply] at h1
      exact h1.trans (hσ0 (σ1.symm i)).1
    · rw [← σ1.apply_symm_apply i]
      have hd := (hσ1 (σ1.symm i)).2
      have hdat := (hσ0 (σ1.symm i)).2
      rw [← hd, hdat, SystemArrow.mapOcc_mk]
      have hidx : (σ1.symm.trans σ0) (σ1 (σ1.symm i)) = σ0 (σ1.symm i) := by
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [hidx, heL]

end
end AEC
