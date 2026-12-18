/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Pause
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CollapseCharts

/-!
# Images of characteristic charts after removing pauses

Surjectivity of the parameter map, together with preservation and
reflection of the interior, identifies both images. An interior point
in a descended chart still has a singleton fibre in the whole disk.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable (A : Stage.{u}) (j : RelCWComplex.cell A.carrier 2)
  (d : C(Disk 2, A.carrier)) (g : C(I, I)) (hm : Monotone g)
  (h0 : g 0 = 0) (h1 : g 1 = 1) (desc : ∀ z, d (Pause.phi g z) = chart A j z)

private theorem chart_unique {z w : Disk 2} (hz : ‖z.val‖ < 1)
    (he : chart A j z = chart A j w) : z = w := by
  have zo : z.val ∈ ball 0 1 := by rwa [mem_ball, dist_zero_right]
  have wo : w.val ∈ ball 0 1 := by
    rw [mem_ball]
    apply lt_of_le_of_ne (mem_closedBall.mp w.property)
    intro hb
    have low := RelCWComplex.cellFrontier_subset_skeletonLT
      (C := (univ : Set A.carrier)) 2 j ⟨w.val, hb, rfl⟩
    exact (RelCWComplex.disjoint_skeletonLT_openCell (C := (univ : Set A.carrier))
      (j := j) le_rfl).notMem_of_mem_left low ⟨z.val, zo, he⟩
  apply Subtype.ext
  exact (RelCWComplex.map (C := (univ : Set A.carrier)) 2 j).injOn
    (by rwa [RelCWComplex.source_eq]) (by rwa [RelCWComplex.source_eq]) he

include h0 h1 desc in
private theorem pause_image (S : Set (Disk 2))
    (preserve : ∀ z, Pause.phi g z ∈ S ↔ z ∈ S) :
    d '' S = chart A j '' S := by
  apply Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, rfl⟩ := Pause.surjective g h0 h1 w
    exact ⟨z, (preserve z).mp hw, (desc z).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, (preserve z).mpr hz, desc z⟩

include hm h0 h1 desc

theorem pause_open_image :
    d '' {z : Disk 2 | ‖z.val‖ < 1} = chart A j '' {z : Disk 2 | ‖z.val‖ < 1} :=
  pause_image A j d g h0 h1 desc _ (Pause.interior_iff g hm h0 h1)

theorem pause_frontier_image :
    d '' {z : Disk 2 | ‖z.val‖ = 1} = chart A j '' {z : Disk 2 | ‖z.val‖ = 1} :=
  pause_image A j d g h0 h1 desc _ (Pause.boundary_iff g hm h0 h1)

theorem pause_open :
    d '' {z : Disk 2 | ‖z.val‖ < 1} =
      RelCWComplex.openCell (C := (univ : Set A.carrier)) 2 j := by
  rw [pause_open_image A j d g hm h0 h1 desc]
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.val, by rw [mem_ball, dist_zero_right]; exact hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, ball_subset_closedBall hz⟩, by rwa [mem_ball, dist_zero_right] at hz, rfl⟩

theorem pause_frontier :
    d '' {z : Disk 2 | ‖z.val‖ = 1} =
      RelCWComplex.cellFrontier (C := (univ : Set A.carrier)) 2 j := by
  rw [pause_frontier_image A j d g hm h0 h1 desc]
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.val, by rw [mem_sphere, dist_zero_right]; exact hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, sphere_subset_closedBall hz⟩, by rwa [mem_sphere, dist_zero_right] at hz, rfl⟩

theorem pause_unique {z w : Disk 2} (hz : ‖z.val‖ < 1) (he : d z = d w) : z = w := by
  obtain ⟨s, rfl⟩ := Pause.surjective g h0 h1 z
  obtain ⟨t, rfl⟩ := Pause.surjective g h0 h1 w
  rw [desc, desc] at he
  exact congrArg (Pause.phi g) (chart_unique A j ((Pause.interior_iff g hm h0 h1 s).mp hz) he)

end WhiteheadDirect.Model.Polygon
