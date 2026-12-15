/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalCompactification
public import LeanPool.TopologyByExample.Theorems.OrderSeqCompact
public import LeanPool.TopologyByExample.Theorems.SeqCompactProduct
public import LeanPool.TopologyByExample.Theorems.CountableChainCondition
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import LeanPool.TopologyByExample.Theorems.OrdinalCardinalities

/-!
# Properties of the deleted ordinal square

The square is sequentially compact, scattered and zero-dimensional, but not
first countable, metacompact or extremally disconnected. Its cardinality is
the first uncountable cardinal.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Topology Cardinal
namespace TopologyByExample.DeletedOrdinalSquare

/-- The deleted square is totally separated. -/
instance : TotallySeparatedSpace DeletedOrdinalSquare := by
  let : TotallySeparatedSpace (WithTop OmegaOne) := totallySeparatedSpace_of_wellFoundedLT
  exact totallySeparatedSpace_of_injective continuous_subtype_val Subtype.val_injective

/-- The deleted square is zero-dimensional. -/
instance : ZeroDimensionalSpace DeletedOrdinalSquare := inferInstance

/-- The deleted square is scattered. -/
theorem scatteredSpace : ScatteredSpace DeletedOrdinalSquare := by
  let : ScatteredSpace OmegaOne := OmegaOne.scatteredSpace
  let : ScatteredSpace (WithTop OmegaOne) :=
    .of_injective OmegaOnePlusOne.homeomorphWithTop.symm.injective
      OmegaOnePlusOne.homeomorphWithTop.symm.continuous
  exact .of_injective Subtype.val_injective continuous_subtype_val

/-- A converging subsequence in the compact square stays in a bounded strip and
therefore avoids the missing corner. -/
instance : SeqCompactSpace DeletedOrdinalSquare := by
  let : SeqCompactSpace (WithTop OmegaOne) :=
    seqCompactSpace_of_exists_linearOrder ⟨inferInstance, inferInstance⟩
  refine ⟨fun x _ ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_strip_of_countable (countable_range x)
  obtain ⟨p, -, φ, hφ, hp⟩ := isSeqCompact_univ
    (x := fun n ↦ (x n).val) (fun _ ↦ mem_univ _)
  have hpK : p ∈ strip a := (isClosed_strip a).mem_of_tendsto hp
    (Eventually.of_forall fun n ↦ ha (mem_range_self (φ n)))
  obtain ⟨q, rfl⟩ := strip_subset_range a hpK
  exact ⟨q, mem_univ _, φ, hφ, tendsto_subtype_rng.mpr hp⟩

/-- A full closed ordinal interval embeds as the row with second coordinate zero. -/
theorem isClosedEmbedding_right_bot :
    IsClosedEmbedding (fun a : WithTop OmegaOne ↦ right a ⊥) := by
  apply (continuous_right.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding
  intro a b h
  exact congrArg (fun p : DeletedOrdinalSquare ↦ p.val.1) h

/-- The deleted square is not first countable. -/
theorem not_firstCountableTopology : ¬FirstCountableTopology DeletedOrdinalSquare := by
  intro h
  let : FirstCountableTopology (WithTop OmegaOne) :=
    isClosedEmbedding_right_bot.isEmbedding.firstCountableTopology
  let : FirstCountableTopology (OnePoint OmegaOne) :=
    OmegaOnePlusOne.homeomorphWithTop.isEmbedding.firstCountableTopology
  exact OmegaOnePlusOne.not_firstCountableTopology inferInstance

/-- The deleted square does not satisfy the countable chain condition. -/
theorem not_countableChainCondition :
    ¬∀ S : Set (Set DeletedOrdinalSquare), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable := by
  have hW := not_countableChainCondition_of_isOpenEmbedding
    (WithTop.isOpenEmbedding_coe (ι := OmegaOne)) OmegaOne.not_countableChainCondition
  exact not_countableChainCondition_of_surjective
    (continuous_fst.comp continuous_subtype_val) (fun a ↦ ⟨right a ⊥, rfl⟩) hW

/-- A metacompact countably compact space would be compact, so the deleted square
is not metacompact. -/
theorem not_metacompactSpace : ¬MetacompactSpace DeletedOrdinalSquare := by
  intro h
  exact not_compactSpace compactSpace_of_metacompactSpace_of_countablyCompactSpace

/-- Sequential compactness and noncompactness rule out sequential discreteness. -/
theorem not_sequentiallyDiscreteSpace : ¬SequentiallyDiscreteSpace DeletedOrdinalSquare := by
  intro h
  let : Finite DeletedOrdinalSquare := SequentiallyDiscreteSpace.finite
  exact not_compactSpace inferInstance

/-- The deleted square is not extremally disconnected. -/
theorem not_extremallyDisconnected : ¬ExtremallyDisconnected DeletedOrdinalSquare := by
  intro h
  exact not_sequentiallyDiscreteSpace SequentiallyDiscreteSpace.of_extremallyDisconnected

/-- The deleted square has cardinality the first uncountable cardinal. -/
theorem cardinality : #DeletedOrdinalSquare = aleph 1 := by
  have hW : #(WithTop OmegaOne) = aleph 1 := by
    change #(Option OmegaOne) = _
    rw [mk_option, OrdinalCardinalities.omegaOne]
    exact add_eq_left (aleph0_le_aleph _) (one_le_aleph0.trans (aleph0_le_aleph _))
  apply le_antisymm
  · apply (mk_set_le _).trans_eq
    simp only [mk_prod, hW, lift_id]
    exact mul_eq_self (aleph0_le_aleph _)
  · rw [← OrdinalCardinalities.omegaOne]
    apply mk_le_of_injective (f := diagonal)
    intro a b h
    exact WithTop.coe_injective (congrArg (fun p : DeletedOrdinalSquare ↦ p.val.1) h)

/-- Under CH the deleted square has continuum cardinality. -/
theorem cardinalityContinuum_of_ch (h : continuum.{0} = aleph 1) :
    CardinalityContinuum DeletedOrdinalSquare := OrdinalCardinalities.continuum_of_ch cardinality h

/-- Without CH the deleted square is smaller than the continuum. -/
theorem cardinalityLessThanContinuum_of_not_ch (h : continuum.{0} ≠ aleph 1) :
    CardinalityLessThanContinuum DeletedOrdinalSquare :=
  OrdinalCardinalities.less_of_not_ch cardinality h

/-- Under CH the deleted square is not smaller than the continuum. -/
theorem not_cardinalityLessThanContinuum_of_ch (h : continuum.{0} = aleph 1) :
    ¬CardinalityLessThanContinuum DeletedOrdinalSquare :=
  OrdinalCardinalities.not_less_of_ch cardinality h

/-- Without CH the deleted square does not have continuum cardinality. -/
theorem not_cardinalityContinuum_of_not_ch (h : continuum.{0} ≠ aleph 1) :
    ¬CardinalityContinuum DeletedOrdinalSquare :=
  OrdinalCardinalities.not_continuum_of_not_ch cardinality h

/-- The deleted square satisfies the upper cardinal bound. -/
theorem cardinalityAtMostTwoToContinuum : CardinalityAtMostTwoToContinuum DeletedOrdinalSquare :=
  OrdinalCardinalities.atMost cardinality

end TopologyByExample.DeletedOrdinalSquare
