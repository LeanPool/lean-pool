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

public import LeanPool.C19FreeWaveLorentz.DiracPacketFrame

/-! # Native-amplitude interference and a spacetime-window bound -/

@[expose] public section

namespace LeanLorentz

noncomputable section

open BigOperators

/-- The magnitude of the integer-layer velocity multiplier from the centered force law. -/
def nativeCenteredRate {I : Type*} (chart : PacketChart I .matter) (i : I) : ℝ :=
  let force := branchNativeSq .matter (chart.k i)
  Real.sqrt (force * (1 - chart.dt ^ 2 * force / 4))

theorem native_centered_rate_eq {I : Type*} (chart : PacketChart I .matter) (i : I) :
    nativeCenteredRate chart i = Real.sin (chart.theta i) / chart.dt := by
  let force := branchNativeSq .matter (chart.k i)
  let θ := chart.theta i
  let dt := chart.dt
  have hdt := chart.dtPositive
  have hc : Real.cos θ = 1 - dt ^ 2 * force / 2 := by linarith [chart.phaseLaw i]
  have hs : Real.sin θ ^ 2 = dt ^ 2 * (force * (1 - dt ^ 2 * force / 4)) := by
    have h := Real.sin_sq_add_cos_sq θ
    rw [hc] at h
    linear_combination h
  have he : (Real.sin θ / dt) ^ 2 = force * (1 - dt ^ 2 * force / 4) := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hdt.ne')]
    linear_combination hs
  have hn : 0 ≤ Real.sin θ / dt := div_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi (chart.lowPhase i).1
      ((chart.lowPhase i).2.trans (by linarith [Real.pi_gt_three]))) hdt.le
  change Real.sqrt (force * (1 - dt ^ 2 * force / 4)) = _
  rw [← he, Real.sqrt_sq hn]

/-- The exact native spinor amplitude uses only the prepared position and the force symbol. -/
theorem centered_dirac_amplitude_from_force {I : Type*} (chart : PacketChart I .matter)
    (i : I) (position : LeanDirac.UniformCell2) :
    centeredDiracChartSpinor chart i position = diracChartSpinor chart i
      (position, fun j => -Complex.I * (nativeCenteredRate chart i : ℂ) * position j) := by
  unfold centeredDiracChartSpinor
  rw [centered_wave_slope_eq, Real.sin_neg, neg_div, Complex.ofReal_neg, ← native_centered_rate_eq]
  simp only [mul_neg, neg_mul]

/-- Keep each native amplitude inside the signed-phase reconstruction of its own chart. -/
theorem corrected_native_packet_pair_error {I : Type*} [Fintype I]
    (a b : PacketChart I .matter) (amplitudeA amplitudeB : I → ℂ)
    (t t' : ℝ) (x x' : Fin 3 → ℝ) (hA : a.dt ≤ 1 / 40) (hB : b.dt ≤ 1 / 40) :
    ‖chartPacket a amplitudeA t x - chartPacket b amplitudeB t' x'‖ ≤
      ‖correctedMatterPacket a amplitudeA t x - correctedMatterPacket b amplitudeB t' x'‖ +
      (correctedMatterPacketRemainder a amplitudeA t +
        correctedMatterPacketRemainder b amplitudeB t') := by
  let p := chartPacket a amplitudeA t x
  let q := chartPacket b amplitudeB t' x'
  let u := correctedMatterPacket a amplitudeA t x
  let v := correctedMatterPacket b amplitudeB t' x'
  change ‖p - q‖ ≤ _
  rw [show p - q = (p - u) + (u - v) - (q - v) by ring]
  have ha : ‖p - u‖ ≤ correctedMatterPacketRemainder a amplitudeA t := by
    simpa [p, u] using corrected_matter_packet_error a amplitudeA amplitudeA t x hA
  have hb : ‖q - v‖ ≤ correctedMatterPacketRemainder b amplitudeB t' := by
    simpa [q, v] using corrected_matter_packet_error b amplitudeB amplitudeB t' x' hB
  apply (norm_sub_le _ _).trans
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add ha le_rfl)) hb).trans_eq (by ring)

/-- The actual centered readouts, with the second chart expressed in the first spinor basis. -/
def diracFrameAmplitudes {I : Type*} (a b : PacketChart I .matter)
    (steps : List FrameStep) (data : I → LeanDirac.UniformTwoChannelPhase) :
    (Fin 4 → I → ℂ) × (Fin 4 → I → ℂ) :=
  let backward := LeanDirac.covariantObservableInverseLorentzWord (steps.map FrameStep.spinorStep)
  let moved := transportedDiracChartData a b steps data
  (fun j i => centeredDiracChartSpinor a i (data i).1 j,
    fun j i => LeanDirac.covariantObservableApplyLorentzWord backward
      (centeredDiracChartSpinor b i (moved i).1) j)

/-- Pointwise Euclidean error certificate that keeps both native spinors inside the
mode sums. The earlier frame theorem supplies the covariant interpretation
when the reference data, momenta, and events are related by the same path. -/
theorem dirac_joint_packet_bound {I : Type*} [Fintype I]
    (a b : PacketChart I .matter) (steps : List FrameStep)
    (data : I → LeanDirac.UniformTwoChannelPhase)
    (t t' : ℝ) (x x' : Fin 3 → ℝ) (hA : a.dt ≤ 1 / 40) (hB : b.dt ≤ 1 / 40) :
    let amplitudes := diracFrameAmplitudes a b steps data
    diracSpinorSize (fun j => chartPacket a (amplitudes.1 j) t x -
      chartPacket b (amplitudes.2 j) t' x') ≤ Real.sqrt (∑ j,
        (‖correctedMatterPacket a (amplitudes.1 j) t x -
          correctedMatterPacket b (amplitudes.2 j) t' x'‖ +
        (correctedMatterPacketRemainder a (amplitudes.1 j) t +
          correctedMatterPacketRemainder b (amplitudes.2 j) t')) ^ 2) := by
  dsimp only
  unfold diracSpinorSize
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact corrected_native_packet_pair_error a b _ _ t t' x x' hA hB

/-- A single-component uniform budget on a window defined by bounds on the first time
and on the difference of the two chart times. The signed rate corrections are
subtracted before bounding their phase difference. -/
def packetWindowBudget {I : Type*} [Fintype I] (a b : PacketChart I .matter)
    (amplitudeA amplitudeB : I → ℂ) (timeBound timeShiftBound : ℝ) : ℝ :=
  ∑ i, (‖amplitudeA i - amplitudeB i‖ +
    ‖amplitudeB i‖ *
      (timeBound * |matterFrequencyCorrection a.dt (a.k i) -
        matterFrequencyCorrection b.dt (b.k i)| +
        timeShiftBound * |matterFrequencyCorrection b.dt (b.k i)|) +
    (timeBound * ‖amplitudeA i‖ * matterFrequencyCorrectionError a.dt (a.k i) +
      (timeBound + timeShiftBound) * ‖amplitudeB i‖ * matterFrequencyCorrectionError b.dt (b.k i)))

private theorem corrected_gap_in_window {I : Type*} [Fintype I]
    (a b : PacketChart I .matter) (amplitudeA amplitudeB : I → ℂ)
    (t t' : ℝ) (x x' : Fin 3 → ℝ) (timeBound timeShiftBound : ℝ)
    (hT : |t| ≤ timeBound) (hL : |t' - t| ≤ timeShiftBound)
    (hpair : ∀ i, intervalPair (observedMomentum .matter (b.k i)) (observedEvent t' x') =
      intervalPair (observedMomentum .matter (a.k i)) (observedEvent t x)) :
    ‖correctedMatterPacket a amplitudeA t x - correctedMatterPacket b amplitudeB t' x'‖ ≤
      ∑ i, (‖amplitudeA i - amplitudeB i‖ +
        ‖amplitudeB i‖ * (timeBound * |matterFrequencyCorrection a.dt (a.k i) -
          matterFrequencyCorrection b.dt (b.k i)| +
          timeShiftBound * |matterFrequencyCorrection b.dt (b.k i)|)) := by
  unfold correctedMatterPacket phasePacket
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  let ca := matterFrequencyCorrection a.dt (a.k i)
  let cb := matterFrequencyCorrection b.dt (b.k i)
  let base := -intervalPair (observedMomentum .matter (a.k i)) (observedEvent t x)
  have ha : spatialPacketPhase (a.k i) x -
      t * (Real.sqrt (branchContinuumSq .matter (a.k i)) + ca) = base - t * ca := by
    simp only [base, observed_phase_eq]
    ring
  have hb : spatialPacketPhase (b.k i) x' -
      t' * (Real.sqrt (branchContinuumSq .matter (b.k i)) + cb) = base - t' * cb := by
    have h := observed_phase_eq .matter (b.k i) x' t'
    rw [hpair i] at h
    dsimp only [base]
    linear_combination -h
  change ‖amplitudeA i * wavePhase _ - amplitudeB i * wavePhase _‖ ≤
    ‖amplitudeA i - amplitudeB i‖ + ‖amplitudeB i‖ *
      (timeBound * |ca - cb| + timeShiftBound * |cb|)
  rw [ha, hb]
  let f := wavePhase (base - t * ca)
  let g := wavePhase (base - t' * cb)
  change ‖amplitudeA i * f - amplitudeB i * g‖ ≤ _
  rw [show amplitudeA i * f - amplitudeB i * g =
    (amplitudeA i - amplitudeB i) * f + amplitudeB i * (f - g) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, wave_phase_norm, mul_one]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (wave_phase_difference _ _).trans
  rw [show base - t * ca - (base - t' * cb) = -(t * (ca - cb)) + (t' - t) * cb by ring]
  apply (abs_add_le _ _).trans
  rw [abs_neg, abs_mul, abs_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right hT (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hL (abs_nonneg _))

private theorem native_gap_in_window {I : Type*} [Fintype I]
    (a b : PacketChart I .matter) (amplitudeA amplitudeB : I → ℂ)
    (t t' : ℝ) (x x' : Fin 3 → ℝ) (timeBound timeShiftBound : ℝ)
    (hA : a.dt ≤ 1 / 40) (hB : b.dt ≤ 1 / 40)
    (hT : |t| ≤ timeBound) (hL : |t' - t| ≤ timeShiftBound)
    (hpair : ∀ i, intervalPair (observedMomentum .matter (b.k i)) (observedEvent t' x') =
      intervalPair (observedMomentum .matter (a.k i)) (observedEvent t x)) :
    ‖chartPacket a amplitudeA t x - chartPacket b amplitudeB t' x'‖ ≤
      packetWindowBudget a b amplitudeA amplitudeB timeBound timeShiftBound := by
  have hT' : |t'| ≤ timeBound + timeShiftBound := by
    rw [show t' = t + (t' - t) by ring]
    have h := (abs_add_le t (t' - t)).trans (add_le_add hT hL)
    simpa only [add_sub_cancel] using h
  refine (corrected_native_packet_pair_error a b amplitudeA amplitudeB t t' x x' hA hB).trans ?_
  have ha : correctedMatterPacketRemainder a amplitudeA t ≤
      timeBound * ∑ i, ‖amplitudeA i‖ * matterFrequencyCorrectionError a.dt (a.k i) :=
    mul_le_mul_of_nonneg_right hT (Finset.sum_nonneg fun i _ =>
      mul_nonneg (norm_nonneg _) (by
        unfold matterFrequencyCorrectionError matterSquaredFrequencyBudget momentumNormSq
        positivity))
  have hb : correctedMatterPacketRemainder b amplitudeB t' ≤
      (timeBound + timeShiftBound) *
        ∑ i, ‖amplitudeB i‖ * matterFrequencyCorrectionError b.dt (b.k i) :=
    mul_le_mul_of_nonneg_right hT' (Finset.sum_nonneg fun i _ =>
      mul_nonneg (norm_nonneg _) (by
        unfold matterFrequencyCorrectionError matterSquaredFrequencyBudget momentumNormSq
        positivity))
  refine (add_le_add (corrected_gap_in_window a b amplitudeA amplitudeB
    t t' x x' timeBound timeShiftBound hT hL hpair) (add_le_add ha hb)).trans_eq ?_
  unfold packetWindowBudget
  simp_rw [Finset.mul_sum, mul_assoc, Finset.sum_add_distrib]

/-- Uniform control of the actual four-component packet readout for every pair of
related events in the stated spacetime window. -/
theorem dirac_packet_window_bound {I : Type*} [Fintype I]
    (a b : PacketChart I .matter) (steps : List FrameStep)
    (data : I → LeanDirac.UniformTwoChannelPhase)
    (timeBound timeShiftBound : ℝ) (hA : a.dt ≤ 1 / 40) (hB : b.dt ≤ 1 / 40)
    (hmode : ∀ i, observedMomentum .matter (b.k i) =
      steps.foldl (fun v step => step.apply v) (observedMomentum .matter (a.k i))) :
    let amplitudes := diracFrameAmplitudes a b steps data
    ∀ (t t' : ℝ) (x x' : Fin 3 → ℝ), |t| ≤ timeBound → |t' - t| ≤ timeShiftBound →
      observedEvent t' x' = steps.foldl (fun v step => step.apply v) (observedEvent t x) →
      diracSpinorSize (fun j => chartPacket a (amplitudes.1 j) t x -
        chartPacket b (amplitudes.2 j) t' x') ≤
        Real.sqrt (∑ j, packetWindowBudget a b (amplitudes.1 j) (amplitudes.2 j)
          timeBound timeShiftBound ^ 2) := by
  dsimp only
  intro t t' x x' hT hL hevent
  unfold diracSpinorSize
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact native_gap_in_window a b _ _ t t' x x' timeBound timeShiftBound hA hB hT hL
    (fun i => by rw [hmode i, hevent, frame_path_preserves_interval])

end

end LeanLorentz
