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

public import LeanPool.C19FreeWaveLorentz.DiracPacketAmplitude

/-! # Four-component Dirac packet comparison along generated frame paths -/

@[expose] public section

namespace LeanLorentz

noncomputable section

open LeanDirac hiding chi0
open BigOperators LeanEinstein.V37Substrate

/-- Prepare a positive-frequency mode from either native transverse position channel. -/
def positiveDiracChartData {I : Type*} (a : PacketChart I .matter) (i : I)
    (position : UniformCell2) : UniformTwoChannelPhase :=
  (position, fun j => -Complex.I * ((observedMomentum .matter (a.k i)).1 : ℂ) * position j)

theorem positive_dirac_chart_residual {I : Type*} (a : PacketChart I .matter) (i : I)
    (position : UniformCell2) :
    diracChartResidual a i (positiveDiracChartData a i position) = 0 := by
  let mode := observedMomentum .matter (a.k i)
  let data := positiveDiracChartData a i position
  let z := diracChartSpinor a i data
  have hs : mode.1 ^ 2 = chi0 ^ 2 + mode.2 0 ^ 2 + mode.2 1 ^ 2 + mode.2 2 ^ 2 := by
    unfold mode observedMomentum
    change (Real.sqrt (branchContinuumSq .matter (a.k i))) ^ 2 = _
    rw [Real.sq_sqrt]
    · simp only [branchContinuumSq, branchMassSq, momentumNormSq, mul_pow,
        c19_continuum_speed_square]
      ring
    · unfold branchContinuumSq branchMassSq momentumNormSq
      positivity
  have hc : (mode.1 : ℂ) ^ 2 =
      (chi0 : ℂ) ^ 2 + (mode.2 0 : ℂ) ^ 2 + (mode.2 1 : ℂ) ^ 2 + (mode.2 2 : ℂ) ^ 2 := by
    exact_mod_cast hs
  have hd : uniformTwoChannelKleinGordonVector chi0 (mode.2 0) (mode.2 1) (mode.2 2) data =
      uniformTwoChannelScale (-Complex.I * (mode.1 : ℂ)) data := by
    apply Prod.ext
    · rfl
    · funext j
      change -((chi0 : ℂ) ^ 2 + (mode.2 0 : ℂ) ^ 2 + (mode.2 1 : ℂ) ^ 2 +
        (mode.2 2 : ℂ) ^ 2) * position j =
        (-Complex.I * (mode.1 : ℂ)) * (-Complex.I * (mode.1 : ℂ) * position j)
      rw [← hc]
      linear_combination -(mode.1 : ℂ) ^ 2 * position j * Complex.I_sq
  have he (j : Fin 4) :
      cubicalStandardHamiltonian chi0 (mode.2 0) (mode.2 1) (mode.2 2) z j =
      (mode.1 : ℂ) * z j := by
    have h := congrArg
      (fun d => cubicalPhaseReadout chi0 (mode.2 0) (mode.2 1) (mode.2 2) d j) hd
    rw [cubical_phase_readout_intertwines _ _ _ _ (by norm_num [chi0]),
      cubical_phase_readout_scale] at h
    change -Complex.I * cubicalStandardHamiltonian chi0 (mode.2 0) (mode.2 1) (mode.2 2) z j =
      (-Complex.I * (mode.1 : ℂ)) * z j at h
    exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
      (by simpa only [mul_assoc] using h)
  change covariantSpinorDiracResidual chi0 mode.1 (mode.2 0) (mode.2 1) (mode.2 2) z = 0
  rw [covariant_spinor_dirac_residual_is_hamiltonian_residual]
  funext j
  have hj := he j
  fin_cases j
  all_goals first | exact sub_eq_zero.mpr hj.symm | exact neg_eq_zero.mpr (sub_eq_zero.mpr hj.symm)

/-- The signed phase and centered amplitude budget for an entire free spinor packet.
Both end charts follow the C19 centered evolution. The path relates their
reference momenta and spinor coordinates. The bound uses the actual
phase-corrected gap at the supplied observation events. -/
theorem dirac_frame_packet_bound_at_events {I : Type*} [Fintype I]
    (a b : PacketChart I .matter) (data : I → UniformTwoChannelPhase)
    (steps : List FrameStep) (t t' : ℝ) (x x' : Fin 3 → ℝ)
    (hstepA : a.dt ≤ 1 / 40) (hstepB : b.dt ≤ 1 / 40)
    (hsolve : ∀ i, diracChartResidual a i (data i) = 0)
    (hmode : ∀ i, observedMomentum .matter (b.k i) =
      steps.foldl (fun v step => step.apply v) (observedMomentum .matter (a.k i))) :
    let backward := covariantObservableInverseLorentzWord (steps.map FrameStep.spinorStep)
    let moved := transportedDiracChartData a b steps data
    let reference (j : Fin 4) (i : I) := diracChartSpinor a i (data i) j
    let nativeA (j : Fin 4) (i : I) := centeredDiracChartSpinor a i (data i).1 j
    let nativeB (j : Fin 4) (i : I) := covariantObservableApplyLorentzWord backward
      (centeredDiracChartSpinor b i (moved i).1) j
    let amp := (∑ i, diracChartAmplitudeError a i (data i).1) +
      (∑ i, (backward.map diracStepErrorFactor).prod * diracChartAmplitudeError b i (moved i).1)
    let phase (j : Fin 4) :=
      ‖correctedMatterPacket a (reference j) t x -
        correctedMatterPacket b (reference j) t' x'‖ +
      (correctedMatterPacketRemainder a (reference j) t +
        correctedMatterPacketRemainder b (reference j) t')
    diracSpinorSize (fun j => chartPacket a (nativeA j) t x - chartPacket b (nativeB j) t' x') ≤
      Real.sqrt (∑ j, (amp + phase j) ^ 2) := by
  dsimp only [diracSpinorSize]
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _)
      (dirac_frame_component_bound a b data steps t t' x x' j hstepA hstepB hsolve hmode) 2

/-- On a transported event, each corrected gap is also bounded by its signed mode sum. -/
theorem dirac_frame_packet_bound {I : Type*} [Fintype I]
    (a b : PacketChart I .matter) (data : I → UniformTwoChannelPhase)
    (steps : List FrameStep) (t t' : ℝ) (x x' : Fin 3 → ℝ)
    (hstepA : a.dt ≤ 1 / 40) (hstepB : b.dt ≤ 1 / 40)
    (hsolve : ∀ i, diracChartResidual a i (data i) = 0)
    (hmode : ∀ i, observedMomentum .matter (b.k i) =
      steps.foldl (fun v step => step.apply v) (observedMomentum .matter (a.k i)))
    (hevent : observedEvent t' x' =
      steps.foldl (fun v step => step.apply v) (observedEvent t x)) :
    let forward := steps.map FrameStep.spinorStep
    let backward := covariantObservableInverseLorentzWord forward
    let moved := transportedDiracChartData a b steps data
    let reference (j : Fin 4) (i : I) := diracChartSpinor a i (data i) j
    let nativeA (j : Fin 4) (i : I) := centeredDiracChartSpinor a i (data i).1 j
    let nativeB (j : Fin 4) (i : I) := covariantObservableApplyLorentzWord backward
      (centeredDiracChartSpinor b i (moved i).1) j
    let amp := (∑ i, diracChartAmplitudeError a i (data i).1) +
      (∑ i, (backward.map diracStepErrorFactor).prod * diracChartAmplitudeError b i (moved i).1)
    let phase (j : Fin 4) :=
      min (‖correctedMatterPacket a (reference j) t x -
          correctedMatterPacket b (reference j) t' x'‖)
        (∑ i, ‖reference j i‖ *
          |t * matterFrequencyCorrection a.dt (a.k i) -
            t' * matterFrequencyCorrection b.dt (b.k i)|) +
      (correctedMatterPacketRemainder a (reference j) t +
        correctedMatterPacketRemainder b (reference j) t')
    diracSpinorSize (fun j => chartPacket a (nativeA j) t x - chartPacket b (nativeB j) t' x') ≤
      Real.sqrt (∑ j, (amp + phase j) ^ 2) := by
  have hle (j : Fin 4) := corrected_matter_interference_le_mode_sum a b
    (fun i => diracChartSpinor a i (data i) j) t t' x x' steps hmode hevent
  simpa only [min_eq_left (hle _)] using
    dirac_frame_packet_bound_at_events a b data steps t t' x x' hstepA hstepB hsolve hmode

/-- Conjugate a positive x boost by the inherited 45-degree rotation.
Only the two end charts have native histories. -/
def faceDiagonalFrame (η : ℝ) : List FrameStep :=
  [.rotate 0 (Real.pi / 4), .boost 2 (-η), .rotate 0 (-(Real.pi / 4))]

/-- The transformed rest four-vector has equal x and y components proportional to its
rest energy, and zero z component. Positive rapidity and positive rest energy
give positive x and y components. -/
theorem face_diagonal_frame_direction (η energy : ℝ) :
    (faceDiagonalFrame η).foldl (fun value step => step.apply value)
      (energy, fun _ => 0) =
      (Real.cosh η * energy,
        ![Real.sqrt 2 / 2 * Real.sinh η * energy,
          Real.sqrt 2 / 2 * Real.sinh η * energy, 0]) := by
  have hc (u : ℝ) : Real.cos (u / 2) ^ 2 - Real.sin (u / 2) ^ 2 = Real.cos u := by
    have h := Real.cos_two_mul (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h
    linarith [Real.cos_sq_add_sin_sq (u / 2)]
  have hs (u : ℝ) : 2 * Real.cos (u / 2) * Real.sin (u / 2) = Real.sin u := by
    have h := Real.sin_two_mul (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h
    linear_combination -h
  have hch : Real.cosh (η / 2) ^ 2 + Real.sinh (η / 2) ^ 2 = Real.cosh η := by
    rw [← Real.cosh_two_mul]
    congr 1
    ring
  have hsh : 2 * Real.cosh (η / 2) * Real.sinh (η / 2) = Real.sinh η := by
    have h := Real.sinh_two_mul (η / 2)
    rw [show 2 * (η / 2) = η by ring] at h
    linear_combination -h
  simp [faceDiagonalFrame, FrameStep.apply, nativeContinuumRotation, nativeContinuumBoost,
    covariantObservableFiniteRotationMomentum, covariantObservableFiniteBoostEnergy,
    covariantObservableFiniteBoostMomentum, native_cubical_spin_scale_eq_half,
    one_div, inv_mul_eq_div,
    hc, hs, neg_div, Real.cosh_neg, Real.sinh_neg, hch, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  linear_combination (Real.sqrt 2 / 2 * energy) * hsh

end

end LeanLorentz
