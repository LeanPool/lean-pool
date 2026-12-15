/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Order.Cover
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Order.Basic

/-!
# Linear orders with jumps between any two points

A *jump* in a linear order is a pair `c ⋖ d`: `c < d` with nothing strictly between them. In the
order topology the set `Set.Iic c = Set.Iio d` is then both closed and open. If every two points
are separated by a jump, these sets separate points, so the space is totally separated.

## Main statements

* `TopologyByExample.isClopen_Iic_of_covBy`, `TopologyByExample.isClopen_Ici_of_covBy`: the two
  sides of a jump are clopen.
* `TopologyByExample.totallySeparatedSpace_of_exists_covBy`: a linear order with the order
  topology in which every two points `a < b` have a jump `a ≤ c ⋖ d ≤ b` between them is totally
  separated.

## Tags

order topology, covering relation, jump, clopen, totally separated

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set

namespace TopologyByExample

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]

/-- If `c ⋖ d`, then `Set.Iic c = Set.Iio d` is clopen in the order topology. -/
theorem isClopen_Iic_of_covBy {c d : α} (h : c ⋖ d) : IsClopen (Iic c) :=
  ⟨isClosed_Iic, h.Iio_eq ▸ isOpen_Iio⟩

/-- If `c ⋖ d`, then `Set.Ici d = Set.Ioi c` is clopen in the order topology. -/
theorem isClopen_Ici_of_covBy {c d : α} (h : c ⋖ d) : IsClopen (Ici d) :=
  ⟨isClosed_Ici, h.Ioi_eq ▸ isOpen_Ioi⟩

/-- A linear order with the order topology in which any two points `a < b` have a jump
`a ≤ c ⋖ d ≤ b` between them is totally separated: the clopen set `Set.Iic c` contains `a` but
not `b`. -/
theorem totallySeparatedSpace_of_exists_covBy
    (h : ∀ a b : α, a < b → ∃ c d, a ≤ c ∧ c ⋖ d ∧ d ≤ b) : TotallySeparatedSpace α := by
  refine totallySeparatedSpace_iff_exists_isClopen.2 fun a b hab ↦ ?_
  rcases hab.lt_or_gt with hab | hab
  · obtain ⟨c, d, hac, hcd, hdb⟩ := h a b hab
    exact ⟨Iic c, isClopen_Iic_of_covBy hcd, hac, fun hbc ↦ (hcd.lt.trans_le hdb).not_ge hbc⟩
  · obtain ⟨c, d, hbc, hcd, hda⟩ := h b a hab
    exact ⟨Ici d, isClopen_Ici_of_covBy hcd, hda, fun hdb ↦ (hbc.trans_lt hcd.lt).not_ge hdb⟩

end TopologyByExample
