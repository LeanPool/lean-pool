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

public import LeanPool.C19FreeWaveLorentz.MassiveWaveCertificate

/-! # Massive packet interference -/

@[expose] public section

namespace LeanLorentz

noncomputable section

open BigOperators

/-- The packet reconstructed with the signed leading correction to each reference rate. -/
def correctedMatterPacket {I : Type*} [Fintype I] (chart : PacketChart I .matter)
    (reference : I → ℂ) (t : ℝ) (x : Fin 3 → ℝ) : ℂ :=
  phasePacket reference (fun i => spatialPacketPhase (chart.k i) x)
    (fun i => Real.sqrt (branchContinuumSq .matter (chart.k i)) +
      matterFrequencyCorrection chart.dt (chart.k i)) t

/-- The accumulated certified phase remainder for a corrected massive packet. -/
def correctedMatterPacketRemainder {I : Type*} [Fintype I] (chart : PacketChart I .matter)
    (reference : I → ℂ) (t : ℝ) : ℝ :=
  |t| * ∑ i, ‖reference i‖ * matterFrequencyCorrectionError chart.dt (chart.k i)

/-- Compare the native packet with the signed corrected reconstruction in one chart. -/
theorem corrected_matter_packet_error {I : Type*} [Fintype I]
    (chart : PacketChart I .matter) (native reference : I → ℂ)
    (t : ℝ) (x : Fin 3 → ℝ) (hstep : chart.dt ≤ 1 / 40) :
    ‖chartPacket chart native t x - correctedMatterPacket chart reference t x‖ ≤
      (∑ i, ‖native i - reference i‖) + correctedMatterPacketRemainder chart reference t := by
  unfold chartPacket correctedMatterPacket correctedMatterPacketRemainder
  apply (packet_component_error native reference _ _ _ t).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
  apply Finset.sum_le_sum
  intro i _
  rw [sub_add_eq_sub_sub]
  exact mul_le_mul_of_nonneg_left (matter_chart_frequency_correction chart i hstep) (norm_nonneg _)

/-- Take the norm of the difference of the two corrected packets after summing their modes.
The native amplitude errors and phase remainders are retained separately. -/
theorem massive_wave_interference_bound {I : Type*} [Fintype I]
    (a b : PacketChart I .matter) (nativeA nativeB reference : I → ℂ)
    (t t' : ℝ) (x x' : Fin 3 → ℝ) (hstepA : a.dt ≤ 1 / 40) (hstepB : b.dt ≤ 1 / 40) :
    ‖chartPacket a nativeA t x - chartPacket b nativeB t' x'‖ ≤
      ((∑ i, ‖nativeA i - reference i‖) + (∑ i, ‖nativeB i - reference i‖)) +
        (‖correctedMatterPacket a reference t x - correctedMatterPacket b reference t' x'‖ +
          (correctedMatterPacketRemainder a reference t +
            correctedMatterPacketRemainder b reference t')) := by
  let p := chartPacket a nativeA t x
  let q := chartPacket b nativeB t' x'
  let u := correctedMatterPacket a reference t x
  let v := correctedMatterPacket b reference t' x'
  change ‖p - q‖ ≤ _
  rw [show p - q = (p - u) + (u - v) - (q - v) by ring]
  apply (norm_sub_le _ _).trans
  have ha := corrected_matter_packet_error a nativeA reference t x hstepA
  have hb := corrected_matter_packet_error b nativeB reference t' x' hstepB
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add ha le_rfl)) hb).trans_eq (by ring)

/-- When the reference events and momenta match, the corrected-packet comparison is at most
the old sum of the individual signed phase contributions. -/
theorem corrected_matter_interference_le_mode_sum {I : Type*} [Fintype I]
    (a b : PacketChart I .matter) (reference : I → ℂ)
    (t t' : ℝ) (x x' : Fin 3 → ℝ) (steps : List FrameStep)
    (hmode : ∀ i, observedMomentum .matter (b.k i) =
      steps.foldl (fun v step => step.apply v) (observedMomentum .matter (a.k i)))
    (hevent : observedEvent t' x' =
      steps.foldl (fun v step => step.apply v) (observedEvent t x)) :
    ‖correctedMatterPacket a reference t x - correctedMatterPacket b reference t' x'‖ ≤
      ∑ i, ‖reference i‖ * |t * matterFrequencyCorrection a.dt (a.k i) -
        t' * matterFrequencyCorrection b.dt (b.k i)| := by
  unfold correctedMatterPacket phasePacket
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (wave_phase_difference _ _).trans
  have pair : spatialPacketPhase (a.k i) x -
      t * Real.sqrt (branchContinuumSq .matter (a.k i)) =
    spatialPacketPhase (b.k i) x' - t' * Real.sqrt (branchContinuumSq .matter (b.k i)) := by
    simp_rw [← observed_phase_eq .matter, hmode i, hevent, frame_path_preserves_interval]
  rw [show _ - _ = -(t * matterFrequencyCorrection a.dt (a.k i) -
      t' * matterFrequencyCorrection b.dt (b.k i)) by linear_combination pair, abs_neg]

end

end LeanLorentz
