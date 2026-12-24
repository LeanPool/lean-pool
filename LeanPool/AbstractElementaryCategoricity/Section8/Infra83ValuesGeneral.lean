/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83SamplesLanguageGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83HomogeneousHullsGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvaluateOnHGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83VertexLsGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BoundedArityIsolationGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83RemoveArityGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: There is a fixed set-sized finitary term template $ F^{b} $ such that, on a further class
  of sufficiently closed eligible levels, its values on well-orders are objects of $ C^{b}. $
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The marked-pair template construction together with its chart provenance. -/
structure Template83ConstructionWithChart {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {R : Set Cardinal.{u}} {DD : DistinguishedData W}
    (C : Template83Construction W P R DD) : Prop where
  chart : Template83ChartProvenance C.data

/-- Lemma 8.3, first sentence (aec.tex 3339): "There is a fixed set-sized finitary term template F^b
such that, on a further class of sufficiently closed eligible levels, its values on well-orders are
objects of C^b."
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the sample levels are cut down to the
amalgamation subclass of `infra_79s_amalgam_subclass` (aec.tex 2643 "At sufficiently closed levels,
C has amalgamation"; aec.tex 3339 "on a further class of sufficiently closed eligible levels").
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): the stub took an arbitrary template
`F` and only asked for some marked pair of size `#I` at each level, which says nothing about `F`
(it follows from Lemma 8.2's existence clause), while `infra_83_from_values` received an arbitrary
`val` and so had to prove all of Lemma 8.3. The template is now constructed here, and the
conclusion is `Lemma83Values`: the values are marked pairs presented by `F^b`, with the order arrows
carrying the mark. The class lies inside a given eligible subclass `R` ("on a further class of
sufficiently closed eligible levels"), so that `infra_83_from_values` can intersect with Lemma 8.2's
class. Lemma 8.2 is used through the proof ("Proposition 6.15 ... puts Y over X into", 3351ff), so
`[CategoricalUnbounded K]`, `hTA` (Definition 8.1, 3303) and `hcompIso`, `hElig` (aec.tex 3301
"Throughout this Section, C is a working scheme whose arrows are precisely the componentwise strong
embeddings preserving its specified maps and distinguished data"; "An unbounded output class is
asserted under the eligible-subclass hypothesis of Convention 5.3") are taken, as in `lemma_8_2`.
Port plan: the single-model proof `infra_83_lemma_8_3_full_single_closed` (`Lemma83ListStages`:
`infra_83_pair_template_clauses_small`, `infra_83_bounded_list_match`; Stage 1-3 data in
`Lemma83Stages12`, `Lemma83Stage3F/L/X`; isolation in `Lemma83Isolation`). -/
theorem infra_83_construction_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (hfix : DDFixedPres W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ R' : Set Cardinal.{u}, R' ⊆ R ∧
      ∃ C : Template83Construction W P R' DD, Template83ConstructionWithChart C := by
  -- the stages of the English proof, in order; the levels are cut down to those closed enough
  -- for the isolation step (REPAIR OF STUB DECOMPOSITION, Dec 8 night: 3363 "Let H be a
  -- well-order of a sufficiently closed input size λ") and to an amalgamation subclass
  -- (REPAIR OF STUB DECOMPOSITION, Dec 9: aec.tex 2643, 3339)
  obtain ⟨Tam, hTam, hamal⟩ := infra_79s_amalgam_subclass W hpack R hR
  have hRam : EligibleSubclass W.eligible Tam := EligibleSubclass.trans hTam hR
  obtain ⟨T5, hT5, H5⟩ := infra_83_isolation_matched_general W hpack Tam hRam
  have hR5 : EligibleSubclass W.eligible T5 := EligibleSubclass.trans hT5 hRam
  -- REPAIR OF STUB DECOMPOSITION (Dec 9): and to the levels of the arity-removal step
  -- (`RemoveArityLevels83`: countable cofinality, Lemma 8.2's existence, Galois transitivity)
  obtain ⟨T6, hE6, hRA⟩ := RemoveArityLevels83.exists W P hpack harr hiso _ hR5
  have hR6 : EligibleSubclass W.eligible T6 := EligibleSubclass.trans hE6 hR5
  have ham6 : ∀ μ (hμT : μ ∈ T6) (hμ : μ ∈ W.eligible), General.AmalgamationAt W hμ :=
    fun μ hμT hμ => hamal μ (hT5.1 (hE6.1 hμT)) hμ
  obtain ⟨SL, hSL⟩ := infra_83_samples_language_general W P hpack harr hiso hTA hcompIso hElig _
    hR6 hfix
  obtain ⟨Hc⟩ := infra_83_homogeneous_hulls_general W P hpack harr hiso hTA hcompIso hElig _ hR6 SL
  obtain ⟨D, hchart⟩ :=
    infra_83_evaluate_on_H_general W P hpack harr hiso hTA hcompIso hElig _ hR6 SL Hc hSL
  have hLS := infra_83_vertex_ls_general W P hpack harr hiso hTA hcompIso hElig _ hR6 D
  have hBA := infra_83_bounded_arity_isolation_general W P hpack harr hiso hTA hcompIso hElig _ hR6
    ham6 D hLS hSL (H5.mono hE6.1)
  have hAD := infra_83_remove_arity_general W P hpack harr hiso hTA hcompIso hElig _ hR6 D hLS
    hBA hRA
  refine ⟨T6, ?_, ?_⟩
  · intro μ hμ
    exact hTam.1 (hT5.1 (hE6.1 hμ))
  · refine ⟨{
    samples := SL
    fixed := hSL
    hulls := Hc
    data := D
    vertexLS := hLS
    boundedArity := hBA
    allDominated := hAD
    amalgamation := fun μ hμ hμW => ham6 μ hμ hμW
  }, ⟨hchart⟩⟩

/-- The values of the concrete Lemma 8.3 construction, with its presentation provenance erased.
Use `infra_83_construction_general` when a later argument needs the chart orders or the original
natural presentation. -/
theorem infra_83_values_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (hfix : DDFixedPres W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ F : TermTemplate K S.doubled, ∃ T, ∃ _hT : Tail W.eligible T, T ⊆ R ∧
      ∃ val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
          #I ∈ T → MarkedPair K S W P,
      ∃ eX : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
          (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
            ((W.asSystem (val I hI).hμ (val I hI).X).obj v).carrier,
      ∃ eY : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
          (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
            ((W.asSystem (val I hI).hμ (val I hI).Y).obj v).carrier,
        Lemma83Values W P F T val eX eY := by
  obtain ⟨R', hR'R, C, _hchart⟩ :=
    infra_83_construction_general W P hpack harr hfix hiso hTA hcompIso hElig R hR
  let D := C.data
  exact ⟨D.F, D.T, D.hT, fun μ hμ => hR'R (D.hTR hμ),
    fun I _ _ _ hI => D.val C.vertexLS C.boundedArity C.allDominated I hI,
    fun I _ _ _ hI => D.eX I hI,
    fun I _ _ _ hI => D.eY I hI,
    D.values C.vertexLS C.boundedArity C.allDominated⟩

end
end AEC
