/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance at commit
d57b98dc2b62998b4b7b140c95c5940babd85f2a.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.PacketBand
public import LeanPool.LatticeDiracDerivation.FirstPrinciplesFreeDirac

/-! # Difference readouts and component bounds for the native packets -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open BigOperators

/-- Forward difference on a single mode. Both the spatial circulation and
the temporal electric readout use this multiplier with their own increments. -/
def forwardWaveSlope (step angle : ℝ) : ℂ :=
  (wavePhase angle - 1) / (step : ℂ)

theorem forward_wave_slope_error (step angle : ℝ) (hs : step ≠ 0) (ha : |angle| ≤ 1) :
    ‖forwardWaveSlope step angle - Complex.I * (angle / step : ℝ)‖ ≤ angle ^ 2 / |step| := by
  have hstep : (step : ℂ) ≠ 0 := by exact_mod_cast hs
  have hq : forwardWaveSlope step angle - Complex.I * (angle / step : ℝ) =
      (Complex.exp (Complex.I * (angle : ℂ)) - 1 - Complex.I * (angle : ℂ)) /
        (step : ℂ) := by
    simp only [forwardWaveSlope, wavePhase, Complex.ofReal_div]
    field_simp
  rw [hq, norm_div, Complex.norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  have h := Complex.norm_exp_sub_one_sub_id_le
    (x := Complex.I * (angle : ℂ)) (by simpa [norm_mul, Real.norm_eq_abs] using ha)
  simpa [norm_mul, Real.norm_eq_abs, sq_abs] using h

/-- The centered difference multiplier on a wave whose phase advances by `angle` per step. -/
def centeredWaveSlope (step angle : ℝ) : ℂ :=
  (wavePhase angle - wavePhase (-angle)) / (2 * (step : ℂ))

theorem centered_wave_slope_eq (step angle : ℝ) (hstep : step ≠ 0) :
    centeredWaveSlope step angle = Complex.I * (Real.sin angle / step : ℝ) := by
  have hs : (step : ℂ) ≠ 0 := by exact_mod_cast hstep
  simp [centeredWaveSlope, wave_phase_eq_multiplier, phaseMultiplier, Real.cos_neg, Real.sin_neg]
  field_simp
  ring

/-- Integer-layer velocity alignment gives a quadratic time step error
when the phase increment is proportional to the time step. -/
theorem centered_wave_slope_error (step angle : ℝ) (hs : step ≠ 0) (ha : 0 ≤ angle) :
    ‖centeredWaveSlope step angle - Complex.I * (angle / step : ℝ)‖ ≤
      angle ^ 3 / (6 * |step|) := by
  rw [centered_wave_slope_eq step angle hs, ← mul_sub, norm_mul, Complex.norm_I, one_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_div, abs_div]
  have hlo := Real.sin_ge_sub_cube ha
  have hup : Real.sin angle ≤ angle := (le_abs_self _).trans
    (by simpa only [abs_of_nonneg ha] using (Real.abs_sin_le_abs : |Real.sin angle| ≤ |angle|))
  have h : |Real.sin angle - angle| ≤ angle ^ 3 / 6 := by
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ angle ^ 3 by positivity]
  exact (div_le_div_of_nonneg_right h (abs_nonneg _)).trans (by rw [div_div])

/-- Dirac's phase readout depends on velocity with an explicit coefficient
in every component, with position and assigned momentum held at the same
values for both evaluations. -/
theorem dirac_readout_velocity_bound (mass px py pz : ℂ) (u a b : LeanDirac.UniformCell2)
    (j : Fin 4) :
    ‖LeanDirac.cubicalPhaseReadout mass px py pz (u,a) j -
        LeanDirac.cubicalPhaseReadout mass px py pz (u,b) j‖ ≤
      (‖a 0 - b 0‖ + ‖a 1 - b 1‖) / ‖mass‖ := by
  have diff (i : Fin 2) :
      (Complex.I * a i + LeanDirac.cubicalSpatialLower px py pz u i) / mass -
        (Complex.I * b i + LeanDirac.cubicalSpatialLower px py pz u i) / mass =
      Complex.I * (a i - b i) / mass := by
    rw [← sub_div]
    congr 1
    ring
  have left : ‖a 0 - b 0‖ / ‖mass‖ ≤ (‖a 0 - b 0‖ + ‖a 1 - b 1‖) / ‖mass‖ :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
  have right : ‖a 1 - b 1‖ / ‖mass‖ ≤ (‖a 0 - b 0‖ + ‖a 1 - b 1‖) / ‖mass‖ :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
  have cancel (c x y : ℂ) : c + x - (c + y)=x - y := by ring
  fin_cases j <;> norm_num [LeanDirac.cubicalPhaseReadout, cancel,
      LeanDirac.cubicalPhaseLower, diff, norm_div, norm_mul] <;> first | exact left | exact right

/-- Varying both phase and readout amplitude over a packet introduces two
separate terms. An upstream readout bound can be substituted into the
amplitude term independently of the frequency error. -/
theorem packet_component_error {I : Type*} [Fintype I]
    (a b : I → ℂ) (phase native reference : I → ℝ) (t : ℝ) :
    ‖phasePacket a phase native t - phasePacket b phase reference t‖ ≤
      (∑ i, ‖a i - b i‖) + |t| * ∑ i, ‖b i‖ * |native i - reference i| := by
  have hab : ‖phasePacket a phase native t - phasePacket b phase native t‖ ≤
      ∑ i, ‖a i - b i‖ := by
    unfold phasePacket
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [← sub_mul, norm_mul, wave_phase_norm, mul_one]
  have h := dist_triangle (phasePacket a phase native t) (phasePacket b phase native t)
    (phasePacket b phase reference t)
  simp only [dist_eq_norm] at h
  exact h.trans (add_le_add hab (phase_packet_error b phase native reference t))

end
end LeanLorentz
