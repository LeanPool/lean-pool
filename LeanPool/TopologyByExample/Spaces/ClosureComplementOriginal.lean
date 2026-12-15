/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.ClosureComplementSubsets
public import LeanPool.TopologyByExample.Spaces.ClosureComplementChart
public import LeanPool.TopologyByExample.Spaces.Rationals
public import LeanPool.TopologyByExample.Theorems.Connectedness

/-!
# The open rational obstruction in the fourteen-set example

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology TopologicalSpace
namespace TopologyByExample.ClosureComplementSubsets

/-- The open rational interval in the final component. -/
abbrev RationalOpen := Ioo (7 : ℚ) 8

/-- Inclusion of the rational interval into the original real subset. -/
def rationalOpenInclusion (q : RationalOpen) : OriginalSpace :=
  ⟨(q.val : ℝ), Or.inl (Or.inr ⟨⟨q.val, rfl⟩,
    by exact_mod_cast q.property.1.le, by exact_mod_cast q.property.2⟩)⟩

/-- The rational interval is embedded with its usual topology. -/
theorem isEmbedding_rationalOpenInclusion : IsEmbedding rationalOpenInclusion :=
  IsEmbedding.subtypeVal.of_comp_iff.mp
    (Rat.isEmbedding_coe_real.comp IsEmbedding.subtypeVal)

/-- The embedded interval is relatively open in the original set. -/
theorem range_rationalOpenInclusion : range rationalOpenInclusion =
    (Subtype.val ⁻¹' Ioo (7 : ℝ) 8 : Set OriginalSpace) := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    change 7 < (q.val : ℝ) ∧ (q.val : ℝ) < 8
    exact_mod_cast q.property
  · intro hx
    change 7 < x.val ∧ x.val < 8 at hx
    have hr : x.val ∈ range (fun q : ℚ ↦ (q : ℝ)) := by
      rcases x.property with (((hrec | hp) | hrat) | ((h23 | h34) | h56))
      · obtain ⟨n, hn⟩ := hrec
        have hb := ReciprocalSubsets.reciprocal_le_one n
        rw [hn] at hb
        exfalso
        linarith [hx.1]
      · have hp' : x.val = 9 / 2 := hp
        exfalso
        linarith [hx.1]
      · exact hrat.1
      · exfalso; linarith [hx.1, h23.2]
      · exfalso; linarith [hx.1, h34.2]
      · exfalso; linarith [hx.1, h56.2]
    obtain ⟨q, hq⟩ := hr
    have hqq : (7 : ℚ) < q ∧ q < 8 := by
      have hh : (7 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 8 := by simpa only [hq] using hx
      exact_mod_cast hh
    exact ⟨⟨q, hqq⟩, Subtype.ext hq⟩

/-- The rational interval is an open subspace of the original set. -/
theorem isOpenEmbedding_rationalOpenInclusion : IsOpenEmbedding rationalOpenInclusion :=
  ⟨isEmbedding_rationalOpenInclusion, by
    rw [range_rationalOpenInclusion]
    exact isOpen_Ioo.preimage continuous_subtype_val⟩

/-- The open rational interval is nonempty. -/
instance : Nonempty RationalOpen := ⟨⟨15 / 2, by norm_num⟩⟩

/-- No point of the open rational interval is isolated. -/
theorem rationalOpen_not_hasIsolatedPoint : ¬HasIsolatedPoint RationalOpen := by
  rintro ⟨q, hq⟩
  apply Rationals.not_hasIsolatedPoint
  refine ⟨q.val, ?_⟩
  simpa only [image_singleton] using
    isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap {q} hq

/-- The original set is not Baire because it has an open countable crowded subspace. -/
theorem not_baire_original : ¬BaireSpace OriginalSpace := by
  intro h
  have : BaireSpace RationalOpen := isOpenEmbedding_rationalOpenInclusion.baireSpace
  exact rationalOpen_not_hasIsolatedPoint
    (hasIsolatedPoint_of_countable_of_not_isMeagre_univ not_isMeagre_univ_of_baireSpace)

/-- The original set is not locally connected because its rational interval is not discrete. -/
theorem not_locallyConnected_original : ¬LocallyConnectedSpace OriginalSpace := by
  intro h
  have : LocallyConnectedSpace RationalOpen :=
    isOpenEmbedding_rationalOpenInclusion.locallyConnectedSpace
  have : DiscreteTopology RationalOpen := discreteTopology_of_locallyConnectedSpace
  exact rationalOpen_not_hasIsolatedPoint ⟨Classical.choice inferInstance, isOpen_discrete _⟩

/-- The isolated point in the original subset. -/
def isolatedOriginal : OriginalSpace := ⟨9 / 2, Or.inl (Or.inl (Or.inr rfl))⟩

/-- The original set is nonempty. -/
theorem nonempty_original : Nonempty OriginalSpace := ⟨isolatedOriginal⟩

/-- The original set inherits a metric from the real line. -/
theorem metrizable_original : MetrizableSpace OriginalSpace := inferInstance

/-- The isolated point makes the original space of second category in itself. -/
theorem hasIsolatedPoint_original : HasIsolatedPoint OriginalSpace := by
  refine ⟨isolatedOriginal, ?_⟩
  have he : ({isolatedOriginal} : Set OriginalSpace) = Subtype.val ⁻¹' Ioo (4 : ℝ) 5 := by
    ext x
    constructor
    · intro hx
      have hx' : x = isolatedOriginal := hx
      subst x
      norm_num [isolatedOriginal]
    · intro hx
      change 4 < x.val ∧ x.val < 5 at hx
      change x = isolatedOriginal
      apply Subtype.ext
      change x.val = 9 / 2
      rcases x.property with (((hr | hp) | hq) | ((h23 | h34) | h56))
      · obtain ⟨n, hn⟩ := hr
        have hb := ReciprocalSubsets.reciprocal_le_one n
        rw [hn] at hb
        linarith [hx.1]
      · exact hp
      · linarith [hx.2, hq.2.1]
      · linarith [hx.1, h23.2]
      · linarith [hx.1, h34.2]
      · linarith [hx.2, h56.1]
  rw [he]
  exact isOpen_Ioo.preimage continuous_subtype_val

/-- The complement cannot be sigma-compact, since that would make the original set G-delta. -/
theorem not_sigmaCompact_complement : ¬SigmaCompactSpace ComplementSpace := by
  intro h
  obtain ⟨K, hK, hcover⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr h
  have he : original = ⋂ n, (K n)ᶜ := by
    rw [← compl_iUnion, hcover, compl_compl]
  have hg : IsGδ original := by
    rw [he]
    exact IsGδ.iInter (fun n ↦ (hK n).isClosed.isOpen_compl.isGδ)
  have : IsCompletelyMetrizableSpace OriginalSpace := hg.isCompletelyMetrizableSpace
  exact not_baire_original baireSpace_of_isCompletelyMetrizableSpace

end TopologyByExample.ClosureComplementSubsets
