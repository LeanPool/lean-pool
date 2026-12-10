/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SuslinCarrier
public import LeanPool.TopologyByExample.Theorems.OrderIntervals
public import LeanPool.TopologyByExample.Theorems.ConnectedCardinality
public import LeanPool.TopologyByExample.Theorems.LindelofCharacterBound
public import LeanPool.TopologyByExample.Theorems.CccSigmaLocallyFiniteBase
public import LeanPool.TopologyByExample.Theorems.SeparationVariants
public import LeanPool.TopologyByExample.Theorems.DispersionExamples

/-!
# Topological and cardinal properties of the selected Suslin line

The selected interval is connected and locally connected, but every path is
constant. Its countable compact covering and first countability bound its
cardinality by the continuum; connectedness and separation give the reverse
bound. Nonseparability rules out a countable base.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Cardinal

namespace TopologyByExample.SuslinLine.StandardLine

variable (L : StandardLine)

instance : Nontrivial L.Reduced := by
  obtain ⟨y, hy⟩ := exists_gt (default : L.Reduced)
  exact ⟨⟨default, y, ne_of_lt hy⟩⟩

instance : ConnectedSpace L.Reduced :=
  isConnected_iff_connectedSpace.mp (isConnected_Ioo L.left_lt_right)

instance : WeaklyLocallyCompactSpace L.Reduced :=
  weaklyLocallyCompactSpace_of_compactIccSpace

/-- The selected line has no countable base. -/
theorem not_secondCountableTopology : ¬SecondCountableTopology L.Reduced := by
  intro h
  let := h
  exact L.reduced_nonseparable inferInstance

/-- The selected line has no sigma-locally finite base. -/
theorem not_sigmaLocallyFiniteBase : ¬SigmaLocallyFiniteBase L.Reduced := by
  intro h
  let := h
  exact L.not_secondCountableTopology
    (secondCountableTopology_of_sigmaLocallyFiniteBase_of_ccc L.reduced_ccc)

/-- The selected line is not compact, since its order has no greatest point. -/
theorem not_compactSpace : ¬CompactSpace L.Reduced := not_compactSpace_of_noMaxOrder

/-- The selected topology is given by its inherited linear order. -/
theorem exists_linearOrder_orderTopology :
    ∃ o : LinearOrder L.Reduced, @OrderTopology L.Reduced inferInstance o.toPreorder :=
  ⟨inferInstance, inferInstance⟩

/-- Two nondegenerate connected order pieces partition the selected line. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace L.Reduced :=
  DispersionExamples.not_biconnected_of_dense_complete_order

/-- The selected line has exactly continuum many points. -/
theorem cardinality_continuum : CardinalityContinuum L.Reduced := by
  apply le_antisymm CardinalFunctions.cardinal_le_continuum_of_firstCountable_lindelof
  apply le_of_not_gt
  intro h
  let : StronglyConnectedSpace L.Reduced :=
    stronglyConnectedSpace_of_preconnectedSpace_of_cardinalityLessThanContinuum h
  let : Subsingleton L.Reduced :=
    subsingleton_of_stronglyConnectedSpace_of_functionallyHausdorffSpace
  exact not_subsingleton L.Reduced inferInstance

end TopologyByExample.SuslinLine.StandardLine
