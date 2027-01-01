/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Gouy.Convergence

/-! # Finite-tick consequences of the native Gouy limit -/

@[expose] public section

namespace Gouy

open Complex Filter MeasureTheory
open scoped Topology

noncomputable section

/-- The continuous Gaussian comparator divided by its real initial amplitude. -/
def gaussianRatio (time : ℝ) : ℂ := gaussianReadout time / gaussianReadout 0

private theorem initial_reference :
    gaussianReadout 0 = (Real.sqrt Real.pi : ℂ) := by
  have h : (∫ x : ℝ, Real.exp (-x ^ 2)) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  unfold gaussianReadout
  rw [← h, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  simp

theorem gaussianRatio_ne_zero (time : ℝ) : gaussianRatio time ≠ 0 :=
  div_ne_zero (gaussianReadout_ne_zero time) (gaussianReadout_ne_zero 0)

theorem gaussianRatio_arg (time : ℝ) : (gaussianRatio time).arg = -Real.arctan time / 2 := by
  rw [gaussianRatio, initial_reference, div_eq_mul_inv,
    ← Complex.ofReal_inv, mul_comm, Complex.arg_ofReal_mul (by positivity) _, gaussianReadout_arg]

/-- The principal phase of the native detector converges with no branch ambiguity. -/
theorem native_gouy_angle {time : ℝ} (ht : 0 < time) (ht' : time ≤ 1) :
    Tendsto (fun level => (packetReadout (beamStep time level)
      (beamWidth level) (beamTick level)).arg) atTop (𝓝 (-Real.arctan time / 2)) := by
  have hp := Real.pi_pos
  have ha := Real.neg_pi_div_two_lt_arctan time
  have hs : gaussianRatio time ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg, gaussianRatio_arg]
    exact ⟨by linarith, gaussianRatio_ne_zero time⟩
  rw [← gaussianRatio_arg time]
  exact (Complex.continuousAt_arg hs).tendsto.comp (native_gouy_limit ht ht')

/-- Every requested accuracy is reached by a nonzero native reading at
one spreading time, at all sufficiently high integer resolutions. -/
theorem finite_tick_eighth_phase {tolerance : ℝ} (he : 0 < tolerance) :
    ∃ firstResolution : ℕ, ∀ level ≥ firstResolution,
      let reading := packetReadout (beamStep 1 level) (beamWidth level) (beamTick level)
      ‖reading‖ > ‖gaussianRatio 1‖ / 2 ∧
        ‖reading - gaussianRatio 1‖ < tolerance ∧
        |reading.arg - (-Real.pi / 8)| < tolerance := by
  have h := native_gouy_limit (time := 1) (by norm_num) (by norm_num)
  have ha := native_gouy_angle (time := 1) (by norm_num) (by norm_num)
  have hangle : -Real.arctan 1 / 2 = -Real.pi / 8 := by rw [Real.arctan_one]; ring
  rw [hangle] at ha
  have hp : 0 < ‖gaussianRatio 1‖ := norm_pos_iff.mpr (gaussianRatio_ne_zero 1)
  have hm : ∀ᶠ level : ℕ in atTop,
      ‖gaussianRatio 1‖ / 2 < ‖packetReadout (beamStep 1 level)
        (beamWidth level) (beamTick level)‖ :=
    h.norm.eventually (lt_mem_nhds (half_lt_self hp))
  have hz := (Metric.tendsto_nhds.mp h) tolerance he
  have hr := (Metric.tendsto_nhds.mp ha) tolerance he
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hm.and (hz.and hr))
  refine ⟨N, fun level hl => ?_⟩
  simpa only [dist_eq_norm, Real.norm_eq_abs, gaussianRatio] using hN level hl

end

end Gouy
