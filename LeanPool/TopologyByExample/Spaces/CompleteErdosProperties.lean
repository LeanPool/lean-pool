/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.CompleteErdosClopen
public import LeanPool.TopologyByExample.Theorems.SigmaCompactZeroDimensional

/-!
# Chart properties of the dyadic Erdős space

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
namespace TopologyByExample.CompleteErdosSpace

/-- The dyadic Erdős space is not sigma-compact. -/
theorem not_sigmaCompactSpace : ¬SigmaCompactSpace CompleteErdosSpace := by
  intro h
  exact not_zeroDimensionalSpace SigmaCompactSeparation.zeroDimensionalSpace_of_sigmaCompactSpace

end TopologyByExample.CompleteErdosSpace
