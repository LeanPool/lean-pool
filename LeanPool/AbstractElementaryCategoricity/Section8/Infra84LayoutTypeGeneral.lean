/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84Built
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84IsoOverA
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84JointT
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84JointTprime
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84JointDiag
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84StripLanguage

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:424-435
- step: Assemble the layout and the joint-type comparisons.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A layout tail together with the built-layout comparison available at every frame on it. -/
structure Infra84LayoutTail {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    {DD : DistinguishedData W} (source : Infra84TailData W P DD) where
  /-- The eligible tail for the marked-increment layout. -/
  T : Set Cardinal.{u}
  hT : Tail W.eligible T
  eligible : EligibleSubclass W.eligible T
  source_subset : T ⊆ source.source.data.T
  /-- The marked-pair template data used to build the layout. -/
  D : Lemma83Data W P
  template_subset : T ⊆ D.T
  language : Nonempty D.StripLanguage
  built : ∀ (F : Infra84Frame W P), F.ν ∈ T → F.μ ∈ T →
    ∃ B : Infra84Built F, B.D = D ∧ Infra84Built.HasTemplateStep B ∧
      ∀ {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y)), #ι < F.ν →
      ∀ {β : Type u} (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH)), #β < F.ν →
        SameGaloisType (B.jointT u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) ∧
        SameGaloisType (B.jointT' u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) ∧
        W.DiagramEq (X := F.Tt) (Y := B.UH) (B.jointT u z).val (B.jointUH u z).val ∧
        W.DiagramEq (X := F.Tt') (Y := B.UH) (B.jointT' u z).val (B.jointUH u z).val

/-- English (aec.tex 3411–3413): the joint bounded diagrams of `U` and `A_{H'}` inside `T` are
the diagrams of layout (8) inside `U_{H'}`, and the same holds in `T'` through `U ≃ U'`. The
joint is one concatenated list, so an overlap of the two parts is part of the comparison.
REPAIR OF STUB DECOMPOSITION (not of the paper): the previous statement quantified over every
frame. The paper claims this at sufficiently closed levels where Lemma 8.3 holds (aec.tex
3399, 3407), so the comparisons are stated on a tail. The assembly is the layout from
`infra_84_built` and the three comparison steps; it is the only stub that states all four
conjuncts together. -/
theorem infra_84_layout_type_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W}
    (harr : Section8Arrows W DD) (hfix : DDFixedPres W DD)
    (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible)
    (source : Infra84TailData W P DD)
    (hsub : Infra84Subobject W) (hstrip : Infra84Strip)
    (hembed : Infra84Embed W) (h67 : Infra84Cor67 W) :
    Nonempty (Infra84LayoutTail W P source) := by
  obtain ⟨D, rfl, T, hT, hTD, hEligible, hSourceSubset, -, hF⟩ :=
    infra_84_built W P hpack harr hfix hiso hTA hcompIso hElig source hsub hstrip hembed h67
  refine ⟨⟨T, hT, hEligible, hSourceSubset, _, hTD,
    infra_84_source_strip_language source hpack harr hiso, ?_⟩⟩
  intro F hν hμ
  obtain ⟨B, hD, hmarg, hstep⟩ := hF F hν hμ
  refine ⟨B, hD, hstep, ?_⟩
  intro ι u hu β z hz
  have hiso := infra_84_iso_over_A F u hu
  have hTjoint := infra_84_joint_T hpack hTA B hmarg u hu hiso z hz
  have hT'joint := infra_84_joint_Tprime hpack hTA B hmarg u hu hiso z hz
  have hdiag := infra_84_joint_diag B u hu z hz hTjoint hT'joint
  exact ⟨hTjoint, hT'joint, hdiag.1, hdiag.2⟩

end
end AEC
