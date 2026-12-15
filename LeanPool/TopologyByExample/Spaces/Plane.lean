/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import LeanPool.TopologyByExample.Spaces.RealLine

/-!
# The Euclidean plane

The plane `ℝ × ℝ`, the product of two copies of the real line. Every value of its properties
follows from those of the line through the product theorems, so this file holds only its own
theory: the plane minus any point is path connected, so the plane is not homeomorphic to the line
(removing a point disconnects the line), and the plane is homeomorphic to the complex numbers.

## Main statements

* `TopologyByExample.Plane.isPathConnected_compl_singleton`: the plane minus a point is path
  connected.
* `TopologyByExample.Plane.isEmpty_homeomorph_real`: the plane is not homeomorphic to `ℝ`.
* `TopologyByExample.Plane.nonempty_homeomorph_complex`: the plane is homeomorphic to `ℂ`.

## Tags

plane, path connected, invariance of dimension, complex numbers

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

namespace Plane

/-- The plane with any one point removed is path connected. -/
theorem isPathConnected_compl_singleton (p : ℝ × ℝ) : IsPathConnected ({p}ᶜ : Set (ℝ × ℝ)) :=
  isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [rank_prod', CommSemiring.rank_self]; norm_num) p

/-- The plane is not homeomorphic to the real line: removing a point from the plane leaves a
connected set, while removing a point from the line does not. -/
theorem isEmpty_homeomorph_real : IsEmpty (ℝ × ℝ ≃ₜ ℝ) := by
  refine ⟨fun h ↦ RealLine.not_isPreconnected_compl_singleton (h (0, 0)) ?_⟩
  have := (isPathConnected_compl_singleton (0, 0)).isConnected.isPreconnected.image h
    h.continuous.continuousOn
  rwa [image_compl_eq h.bijective, image_singleton] at this

/-- The plane is homeomorphic to the complex numbers, by `(x, y) ↦ x + iy`. -/
theorem nonempty_homeomorph_complex : Nonempty (ℝ × ℝ ≃ₜ ℂ) :=
  ⟨Complex.equivRealProdCLM.toHomeomorph.symm⟩

end Plane

end TopologyByExample
