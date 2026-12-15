/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.LocallyCompactRemainderMetacompact
public import LeanPool.TopologyByExample.Spaces.NiemytzkiPlane
public import LeanPool.TopologyByExample.Spaces.HalfDisc

/-!
# Countable metacompactness of two upper half-plane topologies

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Topology TopologicalSpace
namespace TopologyByExample

/-- The Niemytzki plane is countably metacompact. -/
theorem Niemytzki.countablyMetacompactSpace : CountablyMetacompactSpace Niemytzki := by
  let : LocallyCompactSpace {q : ℝ × ℝ // 0 < q.2} :=
    (isOpen_lt continuous_const continuous_snd).locallyCompactSpace
  let e : {q : ℝ × ℝ // 0 < q.2} ≃ₜ (axisᶜ : Set Niemytzki) :=
    isOpenEmbedding_ofUpper.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr range_ofUpper)
  let : LocallyCompactSpace (axisᶜ : Set Niemytzki) := e.symm.isOpenEmbedding.locallyCompactSpace
  let : SecondCountableTopology (axisᶜ : Set Niemytzki) :=
    e.symm.isInducing.secondCountableTopology
  exact countablyMetacompactSpace_of_closed_discrete_locallyCompact_compl
    isClosed_discreteTopology_mk_axis.1
    (isDiscrete_iff_discreteTopology.mpr isClosed_discreteTopology_mk_axis.2.1)

/-- The HalfDisc plane is countably metacompact. -/
theorem HalfDisc.countablyMetacompactSpace : CountablyMetacompactSpace HalfDisc := by
  let : LocallyCompactSpace {q : ℝ × ℝ // 0 < q.2} :=
    (isOpen_lt continuous_const continuous_snd).locallyCompactSpace
  let e : {q : ℝ × ℝ // 0 < q.2} ≃ₜ (axisᶜ : Set HalfDisc) :=
    isOpenEmbedding_ofUpper.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr range_ofUpper)
  let : LocallyCompactSpace (axisᶜ : Set HalfDisc) := e.symm.isOpenEmbedding.locallyCompactSpace
  let : SecondCountableTopology (axisᶜ : Set HalfDisc) :=
    e.symm.isInducing.secondCountableTopology
  exact countablyMetacompactSpace_of_closed_discrete_locallyCompact_compl
    isClosed_discreteTopology_mk_axis.1
    (isDiscrete_iff_discreteTopology.mpr isClosed_discreteTopology_mk_axis.2.1)

end TopologyByExample
