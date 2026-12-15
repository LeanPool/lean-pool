/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.UnitInterval

/-!
# Continua injected into the real line

A compact nondegenerate connected space admitting a continuous injection into
the real line is homeomorphic to the closed unit interval.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set

namespace TopologyByExample

/-- A nondegenerate continuum continuously injected into the line is an arc. -/
theorem exists_homeomorph_unitInterval_of_injective_real
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] [Nontrivial X]
    {f : X → ℝ} (hf : Continuous f) (hinj : Function.Injective f) :
    Nonempty (X ≃ₜ unitInterval) := by
  have hc : IsCompact (range f) := isCompact_range hf
  have hconn : IsConnected (range f) := isConnected_range hf
  have heq := eq_Icc_of_connected_compact hconn hc
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hfx : f x ∈ Icc (sInf (range f)) (sSup (range f)) :=
    heq ▸ mem_range_self x
  have hfy : f y ∈ Icc (sInf (range f)) (sSup (range f)) :=
    heq ▸ mem_range_self y
  have hlt : sInf (range f) < sSup (range f) := by
    apply lt_of_le_of_ne (hfx.1.trans hfx.2)
    intro he
    apply hxy
    apply hinj
    exact (le_antisymm (hfx.2.trans he.ge) hfx.1).trans
      (le_antisymm (hfy.2.trans he.ge) hfy.1).symm
  let e : X ≃ range f := Equiv.ofBijective (fun x ↦ ⟨f x, mem_range_self x⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), by
      rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩⟩
  have he : Continuous e := hf.subtype_mk _
  exact ⟨he.homeoOfEquivCompactToT2 |>.trans
    ((Homeomorph.setCongr heq).trans (iccHomeoI _ _ hlt))⟩

end TopologyByExample
