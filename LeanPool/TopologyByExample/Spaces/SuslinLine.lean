/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.SuslinProperties
public import LeanPool.TopologyByExample.Theorems.SuslinTreeCompletion

/-!
# The conditional Suslin-line example

From a normal binary Souslin tree, construct a complete dense endpoint-free
line and then its proved nowhere-separable interval. All properties below
concern this actual selected ordered subspace.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.SuslinLine

/-- The complete line constructed from a chosen normal binary Souslin tree. -/
def chosenLine (h : ExistsBinarySouslinTree) : StandardLine :=
  (Classical.choice h).standardLine

/-- The selected nowhere-separable interval of the chosen standard line. -/
abbrev Space (h : ExistsBinarySouslinTree) := (chosenLine h).Reduced

variable (h : ExistsBinarySouslinTree)

/-- The selected line is first countable. -/
theorem firstCountableTopology : FirstCountableTopology (Space h) := inferInstance

/-- The selected line is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace (Space h) := inferInstance

/-- The selected line satisfies the countable chain condition. -/
theorem countableChainCondition : ∀ S : Set (Set (Space h)),
    (∀ U ∈ S, IsOpen U ∧ U.Nonempty) → S.PairwiseDisjoint id → S.Countable :=
  (chosenLine h).reduced_ccc

/-- The selected line is nonseparable. -/
theorem not_separableSpace : ¬SeparableSpace (Space h) := (chosenLine h).reduced_nonseparable

/-- The selected line is not compact. -/
theorem not_compactSpace : ¬CompactSpace (Space h) := (chosenLine h).not_compactSpace

/-- The inherited linear order induces the selected topology. -/
theorem exists_linearOrder_orderTopology :
    ∃ o : LinearOrder (Space h), @OrderTopology (Space h) inferInstance o.toPreorder :=
  (chosenLine h).exists_linearOrder_orderTopology

/-- The selected line has cardinality continuum. -/
theorem cardinality_continuum : CardinalityContinuum (Space h) :=
  (chosenLine h).cardinality_continuum

/-- The selected line is not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace (Space h) :=
  (chosenLine h).not_biconnectedSpace

/-- The selected line has no sigma-locally finite base. -/
theorem not_sigmaLocallyFiniteBase : ¬SigmaLocallyFiniteBase (Space h) :=
  (chosenLine h).not_sigmaLocallyFiniteBase

end TopologyByExample.SuslinLine
