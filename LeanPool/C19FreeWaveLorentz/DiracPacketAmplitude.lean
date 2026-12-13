/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance. The source commit is pinned in the project card.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.MatterPacketInterference

/-! # Centered Dirac packet amplitudes -/

@[expose] public section

namespace LeanLorentz

noncomputable section

open BigOperators LeanEinstein.V37Substrate

/-- The cubical Dirac readout on phase-space data for a chart mode. -/
def diracChartSpinor {I : Type*} (chart : PacketChart I .matter) (i : I)
    (data : LeanDirac.UniformTwoChannelPhase) : LeanDirac.CubicalCell4 :=
  let p := (observedMomentum .matter (chart.k i)).2
  LeanDirac.cubicalPhaseReadout chi0 (p 0) (p 1) (p 2) data

/-- The Dirac readout of the position mode and its actual centered difference velocity. -/
def centeredDiracChartSpinor {I : Type*} (chart : PacketChart I .matter) (i : I)
    (position : LeanDirac.UniformCell2) : LeanDirac.CubicalCell4 :=
  diracChartSpinor chart i (position, fun j => centeredWaveSlope chart.dt (-chart.theta i) *
    position j)

/-- The continuum Dirac residual in a chart mode's reference four-momentum. -/
def diracChartResidual {I : Type*} (chart : PacketChart I .matter) (i : I)
    (data : LeanDirac.UniformTwoChannelPhase) : LeanDirac.CubicalCell4 :=
  let mode := observedMomentum .matter (chart.k i)
  LeanDirac.covariantSpinorDiracResidual chi0 mode.1 (mode.2 0) (mode.2 1) (mode.2 2)
    (diracChartSpinor chart i data)

/-- Component-amplitude error derived from the native velocity, the signed frequency
certificate and the cubical readout. -/
def diracChartAmplitudeError {I : Type*} (chart : PacketChart I .matter) (i : I)
    (position : LeanDirac.UniformCell2) : ℝ :=
  (chart.theta i ^ 3 / (6 * |chart.dt|) +
    (|matterFrequencyCorrection chart.dt (chart.k i)| +
      matterFrequencyCorrectionError chart.dt (chart.k i))) *
    (‖position 0‖ + ‖position 1‖) / 19

/-- Native and reference amplitudes are compared on the same position mode.
The exact reference velocity follows from the free Dirac residual. -/
theorem centered_dirac_chart_amplitude_bound {I : Type*} (chart : PacketChart I .matter) (i : I)
    (data : LeanDirac.UniformTwoChannelPhase) (hstep : chart.dt ≤ 1 / 40)
    (hsolve : diracChartResidual chart i data = 0) (j : Fin 4) :
    ‖centeredDiracChartSpinor chart i data.1 j - diracChartSpinor chart i data j‖ ≤
      diracChartAmplitudeError chart i data.1 := by
  let mode := observedMomentum .matter (chart.k i)
  let correction := matterFrequencyCorrection chart.dt (chart.k i)
  have hvel := dirac_reference_velocity mode.1 (mode.2 0) (mode.2 1) (mode.2 2) data hsolve
  have heq : diracChartSpinor chart i data =
      diracChartSpinor chart i (data.1, fun l => -Complex.I * (mode.1 : ℂ) * data.1 l) :=
    congrArg (diracChartSpinor chart i) (Prod.ext rfl hvel)
  have hrate : |chart.theta i / chart.dt - mode.1| ≤
      |correction| + matterFrequencyCorrectionError chart.dt (chart.k i) := by
    rw [show chart.theta i / chart.dt - mode.1 =
      correction + (chart.theta i / chart.dt - mode.1 - correction) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      (matter_chart_frequency_correction chart i hstep))
  rw [heq]
  refine (dirac_centered_component_error chart.dt (chart.theta i) mode.1
    (mode.2 0) (mode.2 1) (mode.2 2) data.1 (chart.lowPhase i).1 j).trans ?_
  unfold diracChartAmplitudeError
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hrate) (by positivity)) (by norm_num)

/-- Each axial cubical generator is a signed unit-modulus coordinate permutation. -/
theorem standard_gamma_component_error (axis : Fin 3)
    (z w : LeanDirac.CubicalCell4) (error : ℝ) (h : ∀ j, ‖z j - w j‖ ≤ error) (j : Fin 4) :
    ‖LeanDirac.standardCubicalGamma axis z j - LeanDirac.standardCubicalGamma axis w j‖ ≤
      error := by
  fin_cases axis <;> fin_cases j
  all_goals
    simp only [LeanDirac.standardCubicalGamma, LeanDirac.cubicalStandardAlphaX,
      LeanDirac.cubicalStandardAlphaY, LeanDirac.cubicalStandardAlphaZ, neg_sub_neg,
      ← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue]
  all_goals first | exact h _ | rw [norm_sub_rev]; exact h _

/-- A single coordinate of a boosted error is controlled by the two row coefficients
of the native cubical boost. -/
theorem standard_boost_component_error (axis : Fin 3) (η : ℝ)
    (z w : LeanDirac.CubicalCell4) (error : ℝ) (h : ∀ j, ‖z j - w j‖ ≤ error) (j : Fin 4) :
    ‖LeanDirac.standardCubicalFiniteBoost axis η z j -
      LeanDirac.standardCubicalFiniteBoost axis η w j‖ ≤
      (|Real.cosh (η / 2)| + |Real.sinh (η / 2)|) * error := by
  let c : ℂ := Real.cosh (η / 2)
  let s : ℂ := Real.sinh (η / 2)
  let g := LeanDirac.standardCubicalGamma axis
  change ‖c * z j + s * g z j - (c * w j + s * g w j)‖ ≤ _
  rw [show c * z j + s * g z j - (c * w j + s * g w j) =
    c * (z j - w j) + s * (g z j - g w j) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, add_mul]
  have hg := standard_gamma_component_error axis z w error h j
  exact add_le_add
    (by simpa only [c, Complex.norm_real, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left (h j) (norm_nonneg c))
    (by simpa only [s, Complex.norm_real, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left hg (norm_nonneg s))

/-- Prepare the second chart by inverse cubical readout of the boosted reference spinor. -/
def boostedDiracChartData {I : Type*} (a b : PacketChart I .matter) (axis : Fin 3) (η : ℝ)
    (data : I → LeanDirac.UniformTwoChannelPhase) (i : I) : LeanDirac.UniformTwoChannelPhase :=
  let p := (observedMomentum .matter (b.k i)).2
  LeanDirac.cubicalPhaseReadoutInverse chi0 (p 0) (p 1) (p 2)
    (LeanDirac.standardCubicalFiniteBoost axis η (diracChartSpinor a i (data i)))

end

end LeanLorentz
