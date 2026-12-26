/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Newton.NewtonComparison
public import LeanPool.C19Newton.SourceResponseObstruction

/-! # PacketResponse -/

@[expose] public section

noncomputable section

namespace LeanNewton

open LeanDirac Filter Topology

/-- A two-site packet whose relative Psi phase is supplied by a scalar response. -/
def twoSitePhaseResponseState (y : ℝ) : State Bool :=
  twoSitePhaseState ((y : ℂ) * Complex.I)

theorem two_site_phase_action_response (y : ℝ) :
    directedCurrentMoment twoSiteGeometry
        (twoSitePhaseResponseState y) twoSiteCoordinate =
      -(96 : ℝ) / 361 * y := by
  change directedCurrentMoment twoSiteGeometry
      (twoSitePhaseState ((y : ℂ) * Complex.I)) twoSiteCoordinate = _
  rw [two_site_phase_moment_formula]
  simp

theorem two_site_phase_action_response_clock_slope_limit {r : ℝ}
    (hr : 0 < r) :
    Tendsto
      (fun b : ℝ => directedCurrentMoment twoSiteGeometry
        (twoSitePhaseResponseState (clockSlopeAt r b)) twoSiteCoordinate)
      (𝓝[>] 0)
      (𝓝 ((96 : ℝ) / 361 * ((coupling * sourceMass) / r ^ 2))) := by
  have hs := radial_limit hr
  have hm := hs.1.const_mul (-(96 : ℝ) / 361)
  convert hm using 1
  · funext b
    rw [two_site_phase_action_response]
    rfl
  · field_simp [hr.ne']

theorem two_site_phase_action_response_clock_slope_limit_positive {r : ℝ}
    (hr : 0 < r) :
      0 < (96 : ℝ) / 361 * ((coupling * sourceMass) / r ^ 2) := by
  have hs : 0 < coupling * sourceMass :=
    mul_pos coupling_pos (source_calibration 0).2
  positivity

end LeanNewton

end
