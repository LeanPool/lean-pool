/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ClosedDiscreteSubset
public import LeanPool.TopologyByExample.Theorems.CollapseDispersion
public import LeanPool.TopologyByExample.Spaces.CompleteErdosInfinityProperties

/-!
# A perfectly normal nonmetrizable dispersion-point space

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section
open Set Topology TopologicalSpace
namespace TopologyByExample
namespace CollapsedErdosInfinity

/-- A suitable set exists by noncompactness and the Lindelöf property. -/
theorem exists_collapsedSet :
    ∃ A : Set CompleteErdosInfinity, CompleteErdosInfinity.point ∈ A ∧
      A.Countable ∧ A.Infinite ∧ IsClosed A ∧ IsDiscrete A := by
  apply exists_countable_infinite_closed_discrete_containing
  intro h
  let := h
  exact CompleteErdosInfinity.not_sigmaCompactSpace inferInstance

/-- A chosen countably infinite closed discrete set containing the dispersion point. -/
def collapsedSet : Set CompleteErdosInfinity := exists_collapsedSet.choose

/-- The chosen set has the properties used in the collapse construction. -/
theorem collapsedSet_spec : CompleteErdosInfinity.point ∈ collapsedSet ∧
    collapsedSet.Countable ∧ collapsedSet.Infinite ∧ IsClosed collapsedSet ∧
    IsDiscrete collapsedSet := exists_collapsedSet.choose_spec

/-- The collapsed set has empty interior. -/
theorem interior_collapsedSet : interior collapsedSet = ∅ := by
  let : Nontrivial CompleteErdosInfinity :=
    ⟨⟨CompleteErdosInfinity.ofErdos 0, CompleteErdosInfinity.point,
      CompleteErdosInfinity.ofErdos_ne_point 0⟩⟩
  let : ConnectedSpace CompleteErdosInfinity := ⟨inferInstance⟩
  exact interior_eq_empty_of_isDiscrete collapsedSet_spec.2.2.2.2

end CollapsedErdosInfinity

/-- The complete Erdős dispersion space with a countable closed discrete set collapsed. -/
abbrev CollapsedErdosInfinity := Collapse CollapsedErdosInfinity.collapsedSet

namespace CollapsedErdosInfinity

instance : T1Space CollapsedErdosInfinity := Collapse.t1Space collapsedSet_spec.2.2.2.1
instance : PerfectlyNormalSpace CollapsedErdosInfinity :=
  Collapse.perfectlyNormalSpace collapsedSet_spec.2.2.2.1
instance : ParacompactSpace CollapsedErdosInfinity :=
  Collapse.paracompactSpace collapsedSet_spec.2.2.2.1
instance : ConnectedSpace CollapsedErdosInfinity := by
  let : ConnectedSpace CompleteErdosInfinity := ⟨inferInstance⟩
  exact Collapse.surjective_mk.connectedSpace Collapse.continuous_mk

instance : SeparableSpace CollapsedErdosInfinity :=
  Collapse.surjective_mk.denseRange.separableSpace Collapse.continuous_mk

instance : BaireSpace CollapsedErdosInfinity :=
  Collapse.baireSpace collapsedSet_spec.2.2.2.1 interior_collapsedSet

instance : HasDispersionPoint CollapsedErdosInfinity where
  exists_point := ⟨Collapse.mk collapsedSet CompleteErdosInfinity.point,
    Collapse.isTotallyDisconnected_compl_collapsed collapsedSet_spec.2.2.2.1
      collapsedSet_spec.1 CompleteErdosInfinity.isTotallyDisconnected_compl_point⟩

/-- The collapsed point has no countable neighbourhood basis. -/
theorem not_firstCountableTopology : ¬ FirstCountableTopology CollapsedErdosInfinity := by
  apply Collapse.not_firstCountableTopology collapsedSet_spec.2.2.2.1
    (Set.Subset.refl collapsedSet) collapsedSet_spec.2.2.1
    collapsedSet_spec.2.2.2.1 collapsedSet_spec.2.2.2.2
  rw [interior_collapsedSet]
  exact Set.disjoint_empty _

/-- The collapse is not metrizable. -/
theorem not_metrizableSpace : ¬ MetrizableSpace CollapsedErdosInfinity := by
  intro h
  let := h
  exact not_firstCountableTopology inferInstance

/-- The collapsed space has more than one point. -/
theorem nontrivial : Nontrivial CollapsedErdosInfinity := by
  rcases subsingleton_or_nontrivial CollapsedErdosInfinity with h | h
  · exact False.elim (not_firstCountableTopology inferInstance)
  · exact h

/-- Sigma-compactness of the quotient would imply sigma-compactness before collapsing. -/
theorem not_sigmaCompactSpace : ¬ SigmaCompactSpace CollapsedErdosInfinity := by
  intro h
  let := h
  let p := Collapse.mk collapsedSet CompleteErdosInfinity.point
  obtain ⟨U, ho, he⟩ := isGδ_iff_eq_iInter_nat.mp
    (isClosed_singleton (x := p)).isGδ
  have hp : IsSigmaCompact ({p}ᶜ : Set CollapsedErdosInfinity) := by
    rw [he, compl_iInter]
    exact isSigmaCompact_iUnion _ fun n =>
      isSigmaCompact_univ.of_isClosed_subset (ho n).isClosed_compl (subset_univ _)
  have hemb := (Collapse.isOpenEmbedding_compl collapsedSet_spec.2.2.2.1).isEmbedding
  have hpun : IsSigmaCompact (Set.univ : Set ↥(collapsedSetᶜ)) := by
    apply hemb.isSigmaCompact_iff.mpr
    simpa only [Set.image_univ, Collapse.range_compl collapsedSet_spec.1] using hp
  have hcomp : IsSigmaCompact (collapsedSetᶜ : Set CompleteErdosInfinity) :=
    isSigmaCompact_iff_isSigmaCompact_univ.mpr hpun
  have hset : IsSigmaCompact collapsedSet := by
    rw [← Set.biUnion_of_singleton collapsedSet]
    exact isSigmaCompact_biUnion collapsedSet_spec.2.1 fun _ _ =>
      isCompact_singleton.isSigmaCompact
  have hall := isSigmaCompact_iUnion (fun b : Bool => cond b collapsedSet collapsedSetᶜ)
    (fun b => by cases b <;> simpa using (show _ from by assumption))
  have hwhole : IsSigmaCompact (Set.univ : Set CompleteErdosInfinity) := by
    simpa only [← Set.union_eq_iUnion, Set.union_compl_self] using hall
  exact CompleteErdosInfinity.not_sigmaCompactSpace (isSigmaCompact_univ_iff.mp hwhole)

/-- Collapsing countably many points leaves the cardinality equal to the continuum. -/
theorem cardinalityContinuum : CardinalityContinuum CollapsedErdosInfinity := by
  have hc : Cardinal.mk CompleteErdosInfinity = Cardinal.continuum :=
    CompleteErdosInfinity.cardinalityContinuum
  apply le_antisymm
  · exact hc ▸ Cardinal.mk_le_of_surjective (Collapse.surjective_mk (A := collapsedSet))
  · let : Infinite CompleteErdosInfinity := Cardinal.infinite_iff.mpr
      (hc ▸ Cardinal.aleph0_lt_continuum.le)
    have hsmall : Cardinal.mk collapsedSet < Cardinal.mk CompleteErdosInfinity := by
      rw [hc]
      exact (Cardinal.le_aleph0_iff_set_countable.mpr collapsedSet_spec.2.1).trans_lt
        Cardinal.aleph0_lt_continuum
    have he := Cardinal.mk_compl_of_infinite collapsedSet hsmall
    have hi := Cardinal.mk_le_of_injective
      (Collapse.isOpenEmbedding_compl collapsedSet_spec.2.2.2.1).injective
    rwa [he, hc] at hi

end CollapsedErdosInfinity
end TopologyByExample
