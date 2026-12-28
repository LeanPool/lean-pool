/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.StandingPhaseLimit

/-! # Joint vanishing of the uniform tracking and continuum phase bounds -/

@[expose] public section

namespace C19SchrodingerPoisson

open Filter Complex
open scoped Topology

/-- Here the first input is the timestep and the second is the square
    root of the weak spatial scale. The conclusion therefore applies
    to all the compatible approaches to zero in the standing theorem. -/
theorem standing_uniform_error_tends_to_zero (C T freq : ℝ) :
    Tendsto (fun x : ℝ × ℝ => C * x.2 +
      T * (‖standingPhaseSlope freq (x.1, x.2 ^ 4) - (-I * (freq : ℂ))‖ + x.1 * x.2 ^ 4 * freq ^ 2))
      (𝓝 (0, 0)) (𝓝 0) := by
  let f := fun x : ℝ × ℝ => (x.1, x.2 ^ 4)
  have hf : ContinuousAt f (0, 0) := by unfold f; fun_prop
  have hf' : Tendsto f (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa [f] using hf.tendsto
  have hSlope := (standing_phase_slope_tendsto freq).comp hf'
  have hc : Tendsto (fun _ : ℝ × ℝ => -I * (freq : ℂ)) (𝓝 (0, 0)) (𝓝 (-I * (freq : ℂ))) :=
    tendsto_const_nhds
  have hNorm : Tendsto (fun x : ℝ × ℝ =>
      ‖standingPhaseSlope freq (x.1, x.2 ^ 4) - (-I * (freq : ℂ))‖) (𝓝 (0, 0)) (𝓝 0) := by
    simpa only [Function.comp_apply, f, sub_self, norm_zero] using
      (hSlope.sub hc).norm
  have hPoly : ContinuousAt (fun x : ℝ × ℝ => x.1 * x.2 ^ 4 * freq ^ 2) (0, 0) := by fun_prop
  have hPoly' : Tendsto (fun x : ℝ × ℝ => x.1 * x.2 ^ 4 * freq ^ 2) (𝓝 (0, 0)) (𝓝 0) := by
    simpa using hPoly.tendsto
  have hLin : ContinuousAt (fun x : ℝ × ℝ => C * x.2) (0, 0) := by fun_prop
  have hLin' : Tendsto (fun x : ℝ × ℝ => C * x.2) (𝓝 (0, 0)) (𝓝 0) := by simpa using hLin.tendsto
  simpa only [zero_add, mul_zero] using hLin'.add ((hNorm.add hPoly').const_mul T)

end C19SchrodingerPoisson
