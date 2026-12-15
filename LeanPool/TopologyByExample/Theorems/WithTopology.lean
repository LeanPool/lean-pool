/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Basic.Countable.Basic
public import Mathlib.Topology.WithTopology

/-!
# Instances for `WithTopology`

Mathlib's type synonym `WithTopology X t` is `X` with the topology `t`. Mathlib transfers
finiteness and infiniteness to it; this file adds countability and nontriviality, both through the
equivalence `WithTopology.equiv`.

## Main statements

* `WithTopology.instCountable`, `WithTopology.instNontrivial`.

## Tags

type synonym, topology, countable, nontrivial

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-- A copy of a countable type with any topology is countable. -/
instance WithTopology.instCountable {X : Type*} [Countable X] (t : TopologicalSpace X) :
    Countable (WithTopology X t) :=
  (WithTopology.equiv X t).injective.countable

/-- A copy of a nontrivial type with any topology is nontrivial. -/
instance WithTopology.instNontrivial {X : Type*} [Nontrivial X] (t : TopologicalSpace X) :
    Nontrivial (WithTopology X t) :=
  (WithTopology.equiv X t).nontrivial
