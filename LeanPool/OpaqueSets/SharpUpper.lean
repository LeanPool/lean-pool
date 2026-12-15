/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.JohnCompletion
public import LeanPool.OpaqueSets.PrescribedCone

/-! The matching-cone half of the main theorem. -/

public section

namespace OpaqueSets

open MeasureTheory Set

/-- For every dimension and every prescribed list of John semiaxes, an actual
solid cone has a barrier whose excess is at most a dimension-only constant
times the product of the long axes times the square of the shortest axis
divided by the second-shortest. All competitors and measures are geometric. -/
theorem matchingCone_unconditional : MatchingConeClaim := by
  intro m
  refine ⟨coneUpperConstant m, coneUpperConstant_pos m, ?_⟩
  intro a ha hpos
  have hr : 0 < modelR m := by unfold modelR; positivity
  have hh : 0 < modelH m := by unfold modelH; positivity
  let w := horizontalRadii a
  let H := shortest a / modelH m
  have hw : ∀ i, 0 < w i := fun i => div_pos (hpos _) hr
  have hH : 0 < H := div_pos (hpos _) hh
  let T := stretchedConeMap w hw H hH
  have hJ : JohnAxes (T '' unitSolidCone (Space (m + 1))) a :=
    stretchedCone_johnAxes m a ha hpos w hw H hH
      (fun i => div_mul_cancel₀ _ hr.ne') (div_mul_cancel₀ _ hh.ne')
  refine ⟨T, 0, ?_⟩
  simpa only [zero_add] using
    (show FullBody (T '' unitSolidCone (Space (m + 1))) ∧
       JohnAxes (T '' unitSolidCone (Space (m + 1))) a ∧
       barrierInf (T '' unitSolidCone (Space (m + 1))) ≤
         hmeasure (m + 1) (frontier (T '' unitSolidCone (Space (m + 1)))) / 2 +
         ENNReal.ofReal (coneUpperConstant m * shape a) from
       ⟨full_stretchedCone T, hJ, prescribedCone_upper a ha hpos hw hH⟩)

end OpaqueSets
