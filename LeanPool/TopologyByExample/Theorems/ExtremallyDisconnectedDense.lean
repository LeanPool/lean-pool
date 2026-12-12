/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.ExtremallyDisconnected

/-!
# Dense subspaces of extremally disconnected spaces

A dense subspace of an extremally disconnected space is extremally disconnected: the closure of
an open set of the subspace is the trace of the closure of an open set of the whole space.

## Main statements

* `TopologyByExample.ExtremallyDisconnected.of_isInducing_of_denseRange`,
  `TopologyByExample.ExtremallyDisconnected.of_isDenseEmbedding`: a space with an inducing map with
  dense range (for instance a dense embedding) into an extremally disconnected space is extremally
  disconnected.
* `TopologyByExample.ExtremallyDisconnected.of_dense`: the same for a dense subset, with the
  subspace topology.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A space with an inducing map with dense range into an extremally disconnected space is
extremally disconnected. If `U = f ⁻¹' V` with `V` open, the closure of `U` is the preimage of the
closure of `V ∩ range f`, which is the closure of `V` since `range f` is dense, and so open. -/
theorem ExtremallyDisconnected.of_isInducing_of_denseRange [ExtremallyDisconnected Y] {f : X → Y}
    (hf : IsInducing f) (hd : DenseRange f) : ExtremallyDisconnected X := by
  refine ⟨fun U hU ↦ ?_⟩
  obtain ⟨V, hV, rfl⟩ := hf.isOpen_iff.1 hU
  have h : closure (f '' (f ⁻¹' V)) = closure V := by
    refine (closure_mono (image_preimage_subset f V)).antisymm ?_
    rw [image_preimage_eq_inter_range]
    exact closure_minimal (hd.open_subset_closure_inter hV) isClosed_closure
  rw [hf.closure_eq_preimage_closure_image, h]
  exact (ExtremallyDisconnected.open_closure V hV).preimage hf.continuous

/-- A space with a dense embedding into an extremally disconnected space is extremally
disconnected. -/
theorem ExtremallyDisconnected.of_isDenseEmbedding [ExtremallyDisconnected Y] {f : X → Y}
    (hf : IsDenseEmbedding f) : ExtremallyDisconnected X :=
  ExtremallyDisconnected.of_isInducing_of_denseRange hf.isInducing hf.dense

/-- A dense subset of an extremally disconnected space is extremally disconnected in the subspace
topology. -/
theorem ExtremallyDisconnected.of_dense [ExtremallyDisconnected Y] {s : Set Y} (hs : Dense s) :
    ExtremallyDisconnected s :=
  ExtremallyDisconnected.of_isInducing_of_denseRange IsInducing.subtypeVal
    (by rwa [DenseRange, Subtype.range_coe])

end TopologyByExample
