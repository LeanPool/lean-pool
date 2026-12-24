/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqCells

/-!
# Comparing extensions over the cylinder of a disk

Any two extensions of the same bottom and side data have homotopic top
faces relative to the rim. Project the top face to the bottom and sides
by the disk HEP retraction and join it to its projection by straight lines.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.DiskHEP
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.AttachEquivCylinder
variable {n : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Include the disk at time one in its cylinder. -/
def top (n : ℕ) : C(Disk n,I × Disk n) :=
  ⟨fun z => (1,z), continuous_const.prodMk continuous_id⟩

/-- Map the top of the cylinder to the corner using the disk-prism retraction. -/
def projected (n : ℕ) : C(Disk n,I × Disk n) :=
  ⟨fun z => (retract n (1,z)).val, continuous_subtype_val.comp
    ((retract n).continuous.comp (continuous_const.prodMk continuous_id))⟩

theorem projected_rim (z : Disk n) (hz : ‖z.val‖ = 1) :
    projected n z = (1,z) :=
  congrArg Subtype.val (retract_corner (⟨(1,z), Or.inr hz⟩ : Corner n))

theorem project_top (n : ℕ) :
    (top n).HomotopicRel (projected n) {z | ‖z.val‖ = 1} := by
  let r := projected n
  let h (t : I) (z : Disk n) : I × Disk n :=
    (⟨(1 - t.val) • (1 : ℝ) + t.val • (r z).1.val,
       convex_Icc (0 : ℝ) 1 (right_mem_Icc.mpr zero_le_one) (r z).1.property
         (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)⟩,
     ⟨(1 - t.val) • z.val + t.val • (r z).2.val,
       convex_closedBall 0 1 z.property (r z).2.property (sub_nonneg.mpr t.property.2)
         t.property.1 (sub_add_cancel _ _)⟩)
  refine ⟨{ toFun := fun p => h p.1 p.2
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · unfold h
    fun_prop
  · intro z
    apply Prod.ext <;> apply Subtype.ext <;> simp [h,top]
  · intro z
    apply Prod.ext <;> apply Subtype.ext <;> simp [h,r]
  · intro t z hz
    have hr : r z = (1,z) := projected_rim z hz
    apply Prod.ext <;> apply Subtype.ext <;> simp [h,hr,top,← add_smul]

theorem top_to_projection (L : C(I × Disk n, Y)) :
    (L.comp (top n)).HomotopicRel (L.comp (projected n)) {z | ‖z.val‖ = 1} := by
  obtain ⟨H⟩ := project_top n
  exact ⟨{ toFun := L.comp H.toContinuousMap
           continuous_toFun := (L.comp H.toContinuousMap).continuous
           map_zero_left := fun z => congrArg L (H.apply_zero z)
           map_one_left := fun z => congrArg L (H.apply_one z)
           prop' := fun t _ hz => congrArg L (H.eq_fst t hz) }⟩

/-- Two lifts with matching data on the bottom and sides agree up to a
homotopy of their top faces fixing the rim pointwise. -/
theorem tops (L R : C(I × Disk n, Y))
    (base : ∀ z, L (0, z) = R (0, z))
    (rim : ∀ t z, L (t, boundaryInclusion n z) = R (t, boundaryInclusion n z)) :
    (L.comp (top n)).HomotopicRel (R.comp (top n)) {z | ‖z.val‖ = 1} := by
  have corner (z : Corner n) : L z.val = R z.val := by
    obtain ⟨w,rfl⟩ := cornerQuot_surjective n z
    rcases w with w | ⟨t,w⟩
    · exact base w
    · exact rim t w
  have h : L.comp (projected n) = R.comp (projected n) :=
    ContinuousMap.ext fun z => corner (retract n (1,z))
  have hl := top_to_projection L
  rw [h] at hl
  exact hl.trans (top_to_projection R).symm

theorem extend_proj (d : C(Disk n, Y)) (w : C(I × Boundary n, Y))
    (hw : ∀ z, w (0, z) = d (boundaryInclusion n z)) (p : I × Disk n) :
    extend d w hw p = extend d w hw (retract n p).val := by
  simp only [extend,ContinuousMap.comp_apply,retract_corner]

/-- The extension from DiskHEP only uses the values on the bottom and
side selected by the fixed retraction, so it commutes with postcomposition. -/
theorem extend_natural (f : C(Disk n, Y)) (h : C(I × Boundary n, Y))
    (hf : ∀ z, h (0, z) = f (boundaryInclusion n z))
    (f' : C(Disk n, Z)) (h' : C(I × Boundary n, Z))
    (hf' : ∀ z, h' (0, z) = f' (boundaryInclusion n z))
    (g : C(Y, Z)) (base : ∀ z, g (f z) = f' z)
    (rim : ∀ t z, g (h (t, z)) = h' (t, z)) (p : I × Disk n) :
    g (extend f h hf p) = extend f' h' hf' p := by
  rw [extend_proj f h hf p,extend_proj f' h' hf' p]
  obtain ⟨z,hz⟩ := cornerQuot_surjective n (retract n p)
  rw [← hz,extend_corner,extend_corner]
  rcases z with z | ⟨t,z⟩
  · exact base z
  · exact rim t z

end WhiteheadDirect.AttachEquivCylinder
