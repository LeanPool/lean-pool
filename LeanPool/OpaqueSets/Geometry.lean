/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.Cone

/-! The barrier class and the two inequalities of the manuscript. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- Pulling both sets back to an affine two-plane preserves all-line opacity.
This includes planes tangent to the body. -/
theorem blocksLines_section {d : ℕ} {K B : Set (Space d)} (h : BlocksLines K B)
    (e : Space 2 →ᵃⁱ[ℝ] Space d) : BlocksLines (e ⁻¹' K) (e ⁻¹' B) := by
  intro p hp v hv
  have hv' : e.linearIsometry v ≠ 0 := by
    intro hz
    apply hv
    apply e.linearIsometry.injective
    simpa only [map_zero] using hz
  obtain ⟨t, ht⟩ := h (e p) hp (e.linearIsometry v) hv'
  refine ⟨t, ?_⟩
  change e (p + t • v) ∈ B
  have he : e (t • v + p) = e.linearIsometry (t • v) + e p := e.map_vadd p (t • v)
  rw [add_comm p, he, map_smul, add_comm]
  exact ht

end OpaqueSets
