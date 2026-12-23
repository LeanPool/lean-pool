/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Newton.NativeResponseWitness

/-! # SourceResponseObstruction -/

@[expose] public section

noncomputable section

namespace LeanNewton

open LeanDirac

/-- Same chi clock sector, but with no relative Psi phase between the sites. -/
def twoSiteAlignedState : State Bool where
  chi := fun _ => basis 0
  psi := fun _ => basis 1

theorem two_site_aligned_clock_sector_eq_twisted :
    (fun site => density (twoSiteAlignedState.chi site)) =
      (fun site => density (twoSiteState.chi site)) := by
  funext site
  rfl

theorem two_site_aligned_native_moment_zero :
    directedCurrentMoment twoSiteGeometry twoSiteAlignedState twoSiteCoordinate = 0 := by
  unfold directedCurrentMoment
  apply Finset.sum_eq_zero
  intro site hsite
  apply Finset.sum_eq_zero
  intro direction hdirection
  apply mul_eq_zero_of_right
  apply nativeBondCurrent_zero_of_equal_area
  unfold areaField twoSiteAlignedState twoSiteGeometry c19Bond
  funext component
  simp [wedge, basis]

theorem two_site_clock_sector_does_not_determine_action_moment :
    (fun site => density (twoSiteAlignedState.chi site)) =
        (fun site => density (twoSiteState.chi site)) ∧
      directedCurrentMoment twoSiteGeometry twoSiteAlignedState twoSiteCoordinate = 0 ∧
      directedCurrentMoment twoSiteGeometry twoSiteState twoSiteCoordinate < 0 := by
  refine ⟨two_site_aligned_clock_sector_eq_twisted,
    two_site_aligned_native_moment_zero, ?_⟩
  exact two_site_phase_twist_native_moment_inward

end LeanNewton

end
