/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.KappaDowker.Defs
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Logic.Small.Defs

/-!
# Transporting κ-Dowker families along homeomorphisms

A κ-Dowker family is carried to a κ-Dowker family by a homeomorphism. In particular a small
normal `T₁` space with a κ-Dowker family yields one in the smaller universe, through `Shrink`.

## Main results

* `TopologyByExample.KappaDowker.IsKappaDowkerFamily.image_homeomorph`: transport along a
  homeomorphism.
* `TopologyByExample.KappaDowker.exists_small_of_small`: a small normal `T₁` space with a
  κ-Dowker family gives such a space in `Type u`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set

namespace TopologyByExample.KappaDowker

/-- A homeomorphism carries a κ-Dowker family to a κ-Dowker family. -/
theorem IsKappaDowkerFamily.image_homeomorph {ι Y Z : Type*} [Preorder ι] [TopologicalSpace Y]
    [TopologicalSpace Z] {D : ι → Set Y} (hD : IsKappaDowkerFamily D) (e : Y ≃ₜ Z) :
    IsKappaDowkerFamily (fun i ↦ e '' D i) := by
  obtain ⟨hanti, hclosed, hempty, hexp⟩ := hD
  refine ⟨fun i j hij ↦ image_mono (hanti hij), fun i ↦ e.isClosedMap _ (hclosed i), ?_, ?_⟩
  · rw [← image_iInter e.bijective, hempty, image_empty]
  · intro U hU hDU
    obtain ⟨y, hy⟩ := hexp (fun i ↦ e ⁻¹' U i) (fun i ↦ (hU i).preimage e.continuous)
      (fun i ↦ by
        intro x hx
        exact hDU i ⟨x, hx, rfl⟩)
    exact ⟨e y, mem_iInter.2 fun i ↦ mem_iInter.1 hy i⟩

universe u v w

/-- A small normal `T₁` space with a κ-Dowker family gives a normal `T₁` space with a κ-Dowker
family in the universe `u`. -/
theorem exists_small_of_small {ι : Type w} [Preorder ι] {Y : Type v} [TopologicalSpace Y]
    [NormalSpace Y] [T1Space Y] [Small.{u} Y] {D : ι → Set Y} (hD : IsKappaDowkerFamily D) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (D' : ι → Set Z),
      NormalSpace Z ∧ T1Space Z ∧ IsKappaDowkerFamily D' := by
  let e := equivShrink.{u} Y
  let _ : TopologicalSpace (Shrink.{u} Y) := TopologicalSpace.induced e.symm inferInstance
  let h : Shrink.{u} Y ≃ₜ Y := e.symm.toHomeomorphOfIsInducing ⟨rfl⟩
  refine ⟨Shrink.{u} Y, inferInstance, fun i ↦ h.symm '' D i, ?_, ?_,
    hD.image_homeomorph h.symm⟩
  · exact h.isClosedEmbedding.normalSpace
  · exact h.isEmbedding.t1Space

end TopologyByExample.KappaDowker
