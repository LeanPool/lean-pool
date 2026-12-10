/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.Circle

/-!
# The torus

The torus is the product `S¹ × S¹` of two circles, as `Circle × Circle`. Its values on the grid all
come from those of the circle through general theorems about products; this file proves only that
it is a compact commutative topological group under coordinatewise multiplication of complex
numbers.

## Main statements

* `TopologyByExample.Torus.compactSpace_isTopologicalGroup_comm`: the torus is a compact
  topological group, and its multiplication is commutative.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.Torus

/-- The torus `S¹ × S¹` is a compact topological group under coordinatewise multiplication, and
the multiplication is commutative. -/
theorem compactSpace_isTopologicalGroup_comm :
    CompactSpace (Circle × Circle) ∧ IsTopologicalGroup (Circle × Circle) ∧
      ∀ a b : Circle × Circle, a * b = b * a :=
  ⟨inferInstance, inferInstance, mul_comm⟩

end TopologyByExample.Torus
