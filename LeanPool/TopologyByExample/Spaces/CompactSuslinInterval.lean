/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.SuslinCantorCone

/-!
# A compact interval in the constructed Suslin line

This is the compact height interval already used by the Suslin Cantor cone,
selected directly from the assumed normal binary Souslin tree. Its existing
instances supply compactness, perfect normality and connectedness; it remains
nonseparable and every path is constant.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open TopologicalSpace

namespace TopologyByExample.SuslinProductCone

/-- A compact nondegenerate interval in the constructed nowhere-separable line. -/
abbrev Interval (h : SuslinLine.ExistsBinarySouslinTree) :=
  SuslinCantorCone.Height (SuslinLine.chosenLine h)

/-- The compact interval remains nonseparable. -/
theorem interval_not_separable (h : SuslinLine.ExistsBinarySouslinTree) :
    ¬SeparableSpace (Interval h) :=
  SuslinCantorCone.height_not_separable (SuslinLine.chosenLine h)

end TopologyByExample.SuslinProductCone
