/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics

/-!
# Endpoint comparisons for gradient faces

Two nonempty direction intervals with the same points have equal endpoints. A direction outside
a gradient face lies strictly beyond one of its endpoints. This supports Lemma 3.2(b) of
*Geodesics with a common direction in the planar corner growth model*.

The endpoint formulas are given in `eq:face-ends`.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- Two nonempty intervals with the same points have the same endpoint coordinates
(`eq:face-ends`). -/
theorem interval_bounds_eq_of_same_set
    (S : Set Direction) (a b c d : Direction)
    (h₁ : ∀ η : Direction,
      η ∈ S ↔ a.val.1 ≤ η.val.1 ∧ η.val.1 ≤ b.val.1)
    (h₂ : ∀ η : Direction,
      η ∈ S ↔ c.val.1 ≤ η.val.1 ∧ η.val.1 ≤ d.val.1)
    (hne : ∃ η : Direction, η ∈ S) :
    a.val.1 = c.val.1 ∧ b.val.1 = d.val.1 := by
  -- A point of the common interval orders each lower and upper endpoint.
  obtain ⟨η, hη⟩ := hne
  obtain ⟨haη, hηb⟩ := (h₁ η).mp hη
  obtain ⟨hcη, hηd⟩ := (h₂ η).mp hη
  have hab : a.val.1 ≤ b.val.1 := haη.trans hηb
  have hcd : c.val.1 ≤ d.val.1 := hcη.trans hηd
  have ha_c : a.val.1 ≤ c.val.1 := ((h₁ c).mp ((h₂ c).mpr ⟨le_rfl, hcd⟩)).1
  have hc_a : c.val.1 ≤ a.val.1 := ((h₂ a).mp ((h₁ a).mpr ⟨le_rfl, hab⟩)).1
  have hb_d : b.val.1 ≤ d.val.1 := ((h₂ b).mp ((h₁ b).mpr ⟨hab, le_rfl⟩)).2
  have hd_b : d.val.1 ≤ b.val.1 := ((h₁ d).mp ((h₂ d).mpr ⟨hcd, le_rfl⟩)).2
  exact ⟨le_antisymm ha_c hc_a, le_antisymm hb_d hd_b⟩

/-- A direction outside a gradient face forces strict separation of the endpoint maps
(`eq:face-ends`). -/
theorem exterior_face_separation
    (g : DifferentiableShape) (left right : Direction → Direction)
    (hInterval : ∀ ξ : Direction,
      gFace g ξ = {ζ | (left ξ).val.1 ≤ ζ.val.1 ∧ ζ.val.1 ≤ (right ξ).val.1})
    (hBounds : ∀ ξ : Direction,
      (left ξ).val.1 ≤ ξ.val.1 ∧ ξ.val.1 ≤ (right ξ).val.1)
    (ξ ζ : Direction) :
    (ζ.val.1 < (left ξ).val.1 → (right ζ).val.1 < (left ξ).val.1) ∧
      ((right ξ).val.1 < ζ.val.1 → (right ξ).val.1 < (left ζ).val.1) := by
  -- An overlapping endpoint would put the exterior direction in the same face.
  have hLeftMem : left ξ ∈ gFace g ξ := by
    rw [hInterval ξ]
    exact ⟨le_rfl, (hBounds ξ).1.trans (hBounds ξ).2⟩
  have hRightMem : right ξ ∈ gFace g ξ := by
    rw [hInterval ξ]
    exact ⟨(hBounds ξ).1.trans (hBounds ξ).2, le_rfl⟩
  constructor
  · intro hζ
    by_contra hOverlap
    have hShared : left ξ ∈ gFace g ζ := by
      rw [hInterval ζ]
      exact ⟨(hBounds ζ).1.trans hζ.le, le_of_not_gt hOverlap⟩
    have hζFace : ζ ∈ gFace g ξ := by
      change shapeGradient g ζ = shapeGradient g ξ
      exact hShared.symm.trans hLeftMem
    rw [hInterval ξ] at hζFace
    exact (not_lt_of_ge hζFace.1) hζ
  · intro hζ
    by_contra hOverlap
    have hShared : right ξ ∈ gFace g ζ := by
      rw [hInterval ζ]
      exact ⟨le_of_not_gt hOverlap, hζ.le.trans (hBounds ζ).2⟩
    have hζFace : ζ ∈ gFace g ξ := by
      change shapeGradient g ζ = shapeGradient g ξ
      exact hShared.symm.trans hRightMem
    rw [hInterval ξ] at hζFace
    exact (not_lt_of_ge hζFace.2) hζ

end LPP.NoThreeGeodesics
