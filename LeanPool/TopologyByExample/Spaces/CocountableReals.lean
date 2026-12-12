/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import LeanPool.TopologyByExample.Theorems.CocountableTopology

/-!
# The cocountable topology on the real line

The real line with the cocountable topology, `TopologyByExample.CocountableTopology ℝ`, is the
example of the cocountable topology on an uncountable set. Everything about it follows from the
general theory in `TopologyByExample.Theorems.CocountableTopology` once `ℝ` is known to be
uncountable; this file records that fact and the main consequences at `ℝ`.

## Main statements

* `TopologyByExample.CocountableReal.uncountable`: the reals are uncountable.
* `TopologyByExample.CocountableReal.preirreducibleSpace`,
  `TopologyByExample.CocountableReal.not_separableSpace`,
  `TopologyByExample.CocountableReal.not_isMeagre_univ`: the cocountable topology on `ℝ` is
  hyperconnected, not separable and of second category.

## Tags

cocountable topology, countable complement topology, counterexample

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set TopologicalSpace

namespace TopologyByExample

namespace CocountableReal

/-- The reals are uncountable. -/
theorem uncountable : Uncountable ℝ := inferInstance

/-- The cocountable topology on `ℝ` is hyperconnected. -/
theorem preirreducibleSpace : PreirreducibleSpace (CocountableTopology ℝ) := inferInstance

/-- The cocountable topology on `ℝ` is not separable. -/
theorem not_separableSpace : ¬SeparableSpace (CocountableTopology ℝ) :=
  CocountableTopology.not_separableSpace

/-- The cocountable topology on `ℝ` is of second category. -/
theorem not_isMeagre_univ : ¬IsMeagre (univ : Set (CocountableTopology ℝ)) :=
  CocountableTopology.not_isMeagre_univ

end CocountableReal

end TopologyByExample
