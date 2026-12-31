/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19QuantumRecurrence.PhaseMeasure
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Dephasing for general integrable spectral weights -/

@[expose] public section

open Complex ComplexConjugate Ehrenfest MeasureTheory Filter
open scoped Ehrenfest Topology ENNReal

namespace C19Recurrence

noncomputable section

/-- The phase factor in Ehrenfest's Fourier convention. -/
def oscillation (n : ℕ) (a : ℝ) : ℂ := Complex.exp (-(n : ℂ) * I * (a : ℂ))

private theorem continuous_oscillation (n : ℕ) : Continuous (oscillation n) := by
  unfold oscillation
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- The integer-tick oscillatory integrals of an absolutely continuous finite
phase measure tend to zero. -/
theorem finite_ac_phase_dephases (μ : Measure ℝ) [IsFiniteMeasure μ] (ha : μ ≪ volume) :
    Tendsto (fun n : ℕ => ∫ a, oscillation n a ∂μ) atTop (𝓝 0) := by
  let ρ (x : ℝ) : ℂ := ((μ.rnDeriv volume x).toReal : ℂ)
  have ht : Tendsto (fun n : ℕ => (2 * Real.pi)⁻¹ * (n : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by positivity)).2 tendsto_natCast_atTop_atTop
  have hh := ((Real.tendsto_integral_exp_smul_cocompact ρ).mono_left atTop_le_cocompact).comp ht
  apply hh.congr' (Eventually.of_forall fun n => ?_)
  change (∫ a : ℝ, _ ∂volume) = ∫ a, oscillation n a ∂μ
  rw [← Measure.withDensity_rnDeriv_eq μ volume ha,
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ volume)
      (Measure.rnDeriv_lt_top μ volume)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  change Real.fourierChar (-(a * ((2 * Real.pi)⁻¹ * (n : ℝ)))) • ρ a =
    (μ.rnDeriv volume a).toReal • oscillation n a
  rw [Circle.smul_def, Real.fourierChar_apply, Complex.real_smul]
  have hf : 2 * Real.pi * -(a * ((2 * Real.pi)⁻¹ * (n : ℝ))) = -(n : ℝ) * a := by
    field_simp [Real.pi_ne_zero]
  rw [hf]
  simp only [ρ, oscillation, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast]
  have he : (-(n : ℂ) * (a : ℂ)) * I = -(n : ℂ) * I * (a : ℂ) := by ring
  rw [he, smul_eq_mul, mul_comm (Complex.exp _)]

/-- Any integrable nonnegative spectral weight of the native infinite-lattice
phase dephases. The phase is the one computed from C19Core at the input step. -/
theorem native_spectral_weight_dephases {h : ℝ} (hs : StableStep h)
    (w : Torus → ℝ) (hw : Measurable w) (hi : Integrable w) (hn : ∀ x, 0 ≤ w x) :
    Tendsto (fun n : ℕ => ∫ x : Torus, (w x : ℂ) * oscillation n (angle h x)) atTop (𝓝 0) := by
  let η := (volume : Measure Torus).withDensity fun x => ENNReal.ofReal (w x)
  let μ := η.map (angle h)
  have : IsFiniteMeasure η := isFiniteMeasure_withDensity_ofReal hi.2
  have : IsFiniteMeasure μ := Measure.isFiniteMeasure_map η _
  have hc : Continuous (angle h) := Real.continuous_arccos.comp (continuous_argument h)
  have hη : η ≪ volume := withDensity_absolutelyContinuous _ _
  have ha : μ ≪ volume := (hη.map hc.measurable).trans (native_phase_map_ac hs)
  apply (finite_ac_phase_dephases μ ha).congr' (Eventually.of_forall fun n => ?_)
  rw [show μ = η.map (angle h) from rfl,
    integral_map hc.measurable.aemeasurable (continuous_oscillation n).aestronglyMeasurable]
  change (∫ x, oscillation n (angle h x) ∂(volume : Measure Torus).withDensity
    (fun x => ENNReal.ofReal (w x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  rw [ENNReal.toReal_ofReal (hn x), Complex.real_smul]

/-- Ehrenfest's actual site overlap is the oscillatory integral of its squared
spectral amplitude, for every continuous square-summable Fourier packet. -/
theorem infinite_overlap_eq_integral {h : ℝ} (hs : StableStep h) (F : Spectrum) (n : ℕ) :
    infiniteOverlap h F n = ∫ x : Torus, (normSq (F x) : ℂ) * oscillation n (angle h x) := by
  unfold infiniteOverlap packetAt
  rw [(synthesis_pair _ _).tsum_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change conj (timeRoot h (energySq x)^0 * F x) *
    (timeRoot h (energySq x)^n * F x) = _
  rw [pow_zero, one_mul, timeRoot_eq_angle hs, ← Complex.exp_natCast_mul]
  have hosc : Complex.exp ((n : ℂ) * -((angle h x : ℂ) * I)) = oscillation n (angle h x) := by
    unfold oscillation; congr 1; ring
  rw [hosc, show conj (F x) * (oscillation n (angle h x) * F x) =
     (F x * conj (F x)) * oscillation n (angle h x) by ring, Complex.mul_conj]

/-- Every continuous Brillouin spectrum produces an infinite C19 packet
whose literal spatial overlap tends to zero, at every stable timestep. -/
theorem infinite_overlap_dephases {h : ℝ} (hs : StableStep h) (F : Spectrum) :
    Tendsto (infiniteOverlap h F) atTop (𝓝 0) := by
  have hc : Continuous (fun x => normSq (F x)) := Complex.continuous_normSq.comp F.continuous
  simpa only [← infinite_overlap_eq_integral hs F] using
    native_spectral_weight_dephases hs (fun x => normSq (F x)) hc.measurable
      (continuous_integrable hc) (fun x => normSq_nonneg (F x))

end
end C19Recurrence
