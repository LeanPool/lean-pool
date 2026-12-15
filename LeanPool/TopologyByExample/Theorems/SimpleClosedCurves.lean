/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HereditaryUnicoherence
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Simple closed curves and hereditary unicoherence

A simple closed curve is the image of a continuous injective map from the
circle. Hereditary unicoherence excludes such a curve: the images of its two
semicircles would have a disconnected two-point intersection.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace TopologyByExample

/-- The space contains no simple closed curve. -/
def NoSimpleClosedCurve (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : C(Circle, X), ¬ Function.Injective f

/-- Hereditary unicoherence excludes simple closed curves in Hausdorff spaces. -/
theorem HereditarilyUnicoherentSpace.noSimpleClosedCurve {X : Type*}
    [TopologicalSpace X] [T2Space X] (hX : HereditarilyUnicoherentSpace X) :
    NoSimpleClosedCurve X := by
  intro f hf
  let a : Circle := 1
  let b : Circle := -1
  have hab : a ≠ b := (Circle.neg_ne_self 1).symm
  let A := range (Circle.path a b)
  let B := range (Circle.path b a)
  have hAc : IsCompact A := isCompact_range (Circle.path a b).continuous
  have hBc : IsCompact B := isCompact_range (Circle.path b a).continuous
  have hA : IsPreconnected A := isPreconnected_range (Circle.path a b).continuous
  have hB : IsPreconnected B := isPreconnected_range (Circle.path b a).continuous
  have hi := hX (f '' A) (f '' B) (hAc.image f.continuous)
    (hA.image _ f.continuous.continuousOn) (hBc.image f.continuous)
    (hB.image _ f.continuous.continuousOn)
  have he : f '' A ∩ f '' B = {f a, f b} := by
    rw [← Set.image_inter hf]
    change f '' (range (Circle.path a b) ∩ range (Circle.path b a)) = _
    rw [Circle.range_path_inter_range_path hab]
    simp
  rw [he] at hi
  have hsub := hi.isDiscrete_iff_subsingleton.mp (Set.toFinite {f a, f b}).isDiscrete
  exact hab (hf (hsub (by simp) (by simp)))

end TopologyByExample
