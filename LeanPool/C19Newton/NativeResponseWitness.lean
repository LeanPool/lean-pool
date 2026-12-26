/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Newton.BackgroundCriterion

/-! # NativeResponseWitness -/

@[expose] public section

noncomputable section

namespace LeanNewton

open LeanDirac

/-!
# Finite native response witness

This is the strongest concrete packet result currently available without
assuming a packet-to-clock identification. The complete v40.5 centered update
is used with its inverse-prepared previous layer; the committed next state has
a strictly inward native area-current moment, and the same action has a
nonzero native acceleration. It is an existence witness only. It does not
assert that this moment is the center-of-charge current variation or that it
persists with an inverse-square coefficient.
-/

theorem two_site_action_update_inward_current_witness (h : ℝ) :
    directedCurrentMoment twoSiteGeometry
        (LeanGauge.advance h (c19Bond twoSiteGeometry)
          (twoSiteTurningPrevious h) twoSiteState)
        twoSiteCoordinate < 0 ∧
      LeanGauge.advance h (c19Bond twoSiteGeometry)
          (twoSiteTurningPrevious h) twoSiteState = twoSiteState ∧
      (LeanGauge.acceleration twoSiteState
        (c19Bond twoSiteGeometry)).psi false 1 ≠ 0 := by
  have hstep := two_site_turning_step_returns_candidate h
  refine ⟨?_, hstep, two_site_phase_twist_v40_5_acceleration_nonzero⟩
  rw [hstep]
  exact two_site_phase_twist_native_moment_inward

/-!
The compatible turning-point layer preserves this inward moment.  Thus the
finite witness is not, by itself, an acceleration proof: the exact current
moment variation entering the center-of-charge theorem is zero.
-/
theorem two_site_action_update_current_moment_variation_zero (h : ℝ) :
    directedCurrentMoment twoSiteGeometry
        (LeanGauge.advance h (c19Bond twoSiteGeometry)
          (twoSiteTurningPrevious h) twoSiteState)
        twoSiteCoordinate -
      directedCurrentMoment twoSiteGeometry twoSiteState twoSiteCoordinate = 0 := by
  rw [two_site_turning_step_returns_candidate]
  ring

end LeanNewton

end
