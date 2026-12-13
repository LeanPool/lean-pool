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

public import LeanPool.C19FreeWaveLorentz.CenteredMode
public import LeanPool.C19FreeWaveLorentz.FiniteLatticeDiagnostics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Native centered finite Fourier packets and their phase error -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open BigOperators

theorem wave_phase_add (a b : ℝ) : wavePhase (a + b) = wavePhase a * wavePhase b := by
  simp [wavePhase, mul_add, Complex.exp_add]

theorem wave_phase_norm (a : ℝ) : ‖wavePhase a‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal a

theorem wave_phase_eq_multiplier (a : ℝ) : wavePhase a = phaseMultiplier a := rfl

theorem wave_phase_difference (a b : ℝ) : ‖wavePhase a - wavePhase b‖ ≤ |a - b| := by
  conv_lhs =>
    rw [show a = b + (a - b) by ring, wave_phase_add]
  rw [← mul_sub_one, norm_mul, wave_phase_norm, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- A discrete centered solution obtained from the actual phase law, evaluated
on the two adjacent layers. The phase can carry an arbitrary spatial offset. -/
theorem centered_wave_phase_step (dt θ frequencySq phase : ℝ) (a : ℂ)
    (hphase : 2 * (1 - Real.cos θ) = dt ^ 2 * frequencySq) :
    a * wavePhase (phase + θ) =
      2 * (a * wavePhase phase) - a * wavePhase (phase - θ) -
        (dt ^ 2 * frequencySq : ℝ) * (a * wavePhase phase) := by
  by_cases h : a * wavePhase phase = 0
  · have ha := (mul_eq_zero.mp h).resolve_right (Complex.exp_ne_zero _)
    simp [ha]
  have hs := (centered_phase_iff dt frequencySq θ (a * wavePhase phase) h).2 hphase
  rw [show phase - θ = phase + (-θ) by ring, wave_phase_add phase θ, wave_phase_add phase (-θ)]
  linear_combination hs

/-- This finite superposition applies to each prepared field component. -/
def phasePacket {I : Type*} [Fintype I] (amplitude : I → ℂ)
    (spatialPhase frequency : I → ℝ) (t : ℝ) : ℂ :=
  ∑ i, amplitude i * wavePhase (spatialPhase i - t * frequency i)

/-- A pointwise bound for a finite packet, with no assumed phase alignment
between its distinct modes. The amplitude weight retains interference. -/
theorem phase_packet_error {I : Type*} [Fintype I] (a : I → ℂ)
    (phase omega reference : I → ℝ) (t : ℝ) :
    ‖phasePacket a phase omega t - phasePacket a phase reference t‖ ≤
      |t| * ∑ i, ‖a i‖ * |omega i - reference i| := by
  unfold phasePacket
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, norm_mul]
  calc
    _ ≤ ‖a i‖ * |(phase i - t * omega i) - (phase i - t * reference i)| :=
      mul_le_mul_of_nonneg_left (wave_phase_difference _ _) (norm_nonneg _)
    _ = _ := by
      rw [show (phase i - t * omega i) - (phase i - t * reference i) =
        -(t * (omega i - reference i)) by ring, abs_neg, abs_mul]
      ring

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

/-- Compare two packets in a common observation after separately estimating
native evolution in each chart. A continuum reference equality must be
proved for the stated readout before using this estimate as a boost result. -/
theorem two_frame_packet_bound (nativeA nativeB referenceA referenceB : ℂ)
    (boundA boundB : ℝ) (ha : ‖nativeA - referenceA‖ ≤ boundA)
    (hb : ‖nativeB - referenceB‖ ≤ boundB) (hr : referenceA = referenceB) :
    ‖nativeA - nativeB‖ ≤ boundA + boundB := by
  have he : nativeA - nativeB = (nativeA - referenceA) - (nativeB - referenceB) := by rw [hr]; ring
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add ha hb)

end
end LeanLorentz
