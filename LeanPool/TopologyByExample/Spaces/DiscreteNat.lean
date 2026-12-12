/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Instances.Nat
public import LeanPool.TopologyByExample.Theorems.Connectedness

/-!
# The countably infinite discrete space

Mathlib's `ℕ` carries the discrete topology. Most of its properties are Mathlib instances; this
file records two negative facts.

## Main statements

* `TopologyByExample.DiscreteNat.not_preconnectedSpace`: the space is not connected (it is
  nontrivial and totally disconnected).
* `TopologyByExample.DiscreteNat.not_countablyCompactSpace`: the space is not countably compact
  (it is Lindelöf and not compact).

## Tags

discrete space, natural numbers

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.DiscreteNat

/-- The discrete space `ℕ` is not connected. -/
theorem not_preconnectedSpace : ¬PreconnectedSpace ℕ := not_preconnectedSpace_of_nontrivial

/-- The discrete natural numbers are not countably compact: they are Lindelöf and not
compact. -/
theorem not_countablyCompactSpace : ¬CountablyCompactSpace ℕ := fun _ ↦
  not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℕ) LindelofSpace.compactSpace

end TopologyByExample.DiscreteNat
