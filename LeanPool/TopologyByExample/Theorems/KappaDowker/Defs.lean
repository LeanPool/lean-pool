/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import Mathlib.Topology.Basic
public import Mathlib.Order.Monotone.Defs

/-!
# κ-Dowker families

A family `D` of subsets of a topological space indexed by a preorder `ι` is a *κ-Dowker family*
(for `ι` of order type `κ`) if it is decreasing, consists of closed sets, has empty intersection,
and cannot be expanded to open sets with empty intersection: whenever `D i ⊆ U i` with every
`U i` open, the sets `U i` have a common point. A normal space carrying such a family indexed by
the initial ordinal of `κ` is a *κ-Dowker space*; for `κ = ℵ₀` these are exactly the Dowker
spaces (normal spaces that are not countably paracompact).

## Main definitions

* `TopologyByExample.KappaDowker.IsKappaDowkerFamily`: the defining property.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set

namespace TopologyByExample.KappaDowker

/-- A decreasing family of closed sets with empty intersection whose every open expansion has
nonempty intersection. -/
def IsKappaDowkerFamily {ι Y : Type*} [Preorder ι] [TopologicalSpace Y] (D : ι → Set Y) :
    Prop :=
  Antitone D ∧ (∀ i, IsClosed (D i)) ∧ ⋂ i, D i = ∅ ∧
    ∀ U : ι → Set Y, (∀ i, IsOpen (U i)) → (∀ i, D i ⊆ U i) → (⋂ i, U i).Nonempty

end TopologyByExample.KappaDowker
