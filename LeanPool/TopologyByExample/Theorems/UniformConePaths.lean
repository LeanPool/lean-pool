/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.UniformCone
public import LeanPool.TopologyByExample.Theorems.PathToArc

/-!
# Radial paths in the uniform-height cone

Each spine is parametrized by the closed unit interval. The uniform strip
condition gives continuity at the apex, without a compactness assumption on
the base. Joining through the apex gives path connectedness, and the Hausdorff
path-to-arc theorem supplies arc connectedness when the base is Hausdorff.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample.UniformCone

variable {X : Type*}

/-- The closed interval parametrizes a spine, with zero sent to the apex. -/
def radial (x : X) (t : unitInterval) : UniformCone X :=
  if h : 0 < t.val then of (x, ⟨t.val, h, t.property.2⟩) else apex

@[simp]
theorem radial_zero (x : X) : radial x 0 = apex := by simp [radial]

@[simp]
theorem radial_one (x : X) : radial x 1 = base x := by simp [radial, base]

/-- The height recovers the parameter of a radial point. -/
@[simp]
theorem height_radial (x : X) (t : unitInterval) : height (radial x t) = t.val := by
  dsimp only [radial]
  split_ifs with h
  · rfl
  · exact (le_antisymm (not_lt.mp h) t.property.1).symm

variable [TopologicalSpace X]

/-- A radial map is continuous on the closed interval. -/
theorem continuous_radial (x : X) : Continuous (radial x) := by
  have hpositive : ContinuousOn (radial x) {t : unitInterval | 0 < t.val} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun t : {t : unitInterval | 0 < t.val} ↦
        (⟨t.val.val, t.property, t.val.property.2⟩ : ConeHeight)) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    convert continuous_of.comp (continuous_const.prodMk hc) using 1
    · funext t
      exact dite_eq_left t.property
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : 0 < t.val
  · exact (hpositive t ht).continuousAt
      ((isOpen_lt continuous_const continuous_subtype_val).mem_nhds ht)
  · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
    subst t
    rw [continuousAt_def, radial_zero]
    intro U hU
    obtain ⟨ε, hε, hstrip⟩ := exists_strip_subset hU
    apply mem_of_superset ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds hε)
    intro s hs
    apply hstrip
    simpa only [mem_ofPred_eq, height_radial] using hs

/-- Every positive point can be joined to the apex. -/
theorem joined_apex_of (p : X × ConeHeight) : Joined apex (of p) := by
  let t : unitInterval := ⟨p.2.val, p.2.property.1.le, p.2.property.2⟩
  let : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.mpr zero_le_one))
  have h := (PathConnectedSpace.joined (0 : unitInterval) t).map (continuous_radial p.1)
  have ht : radial p.1 t = of p := by
    simp only [radial, t, dite_eq_left p.2.property.1]
  simpa only [radial_zero, ht] using h

/-- Every cone point can be joined to its apex. -/
theorem joined_apex (z : UniformCone X) : Joined apex z := by
  cases z with
  | none => exact Joined.refl apex
  | some p => exact joined_apex_of p

instance : PathConnectedSpace (UniformCone X) where
  nonempty := ⟨apex⟩
  joined x y := (joined_apex x).symm.trans (joined_apex y)

/-- A uniform-height cone over a Hausdorff space is arc connected. -/
theorem arcConnectedSpace [T2Space X] : ArcConnectedSpace (UniformCone X) :=
  arcConnectedSpace_of_t2_pathPreconnected

end TopologyByExample.UniformCone
