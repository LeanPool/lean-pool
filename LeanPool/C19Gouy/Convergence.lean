/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Gouy.Beam
public import LeanPool.C19Gouy.Gaussian
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Carrier-referenced central Gaussian diffraction -/

@[expose] public section

namespace Gouy

open C19Airy Complex Ehrenfest Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- The Gaussian mass density in scaled angular momenta. -/
def gaussianEnvelope (k : Fin 3 → ℝ) : ℝ := Real.exp (-∑ i, k i ^ 2)

/-- The exact scaled chart integrand, extended by zero beyond the chart. -/
def scaledSignal (time : ℝ) (level n : ℕ) (k : Fin 3 → ℝ) : ℂ :=
  (scaledCell (beamScale level)).indicator
    (fun v => relativeRoot (beamStep time level) (liftScaled (beamScale level) v) ^ n *
      (gaussianEnvelope v : ℂ)) k

theorem envelope_integrable : Integrable gaussianEnvelope := by
  have hg : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) (by norm_num)
  have hp : Integrable (fun k : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-(k i) ^ 2))
      (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) :=
    Integrable.fintype_prod (f := fun (_ : Fin 3) (x : ℝ) => Real.exp (-x ^ 2))
      (μ := fun _ : Fin 3 => (volume : Measure ℝ)) (fun _ => hg)
  have he (k : Fin 3 → ℝ) : (∏ i : Fin 3, Real.exp (-(k i) ^ 2)) = gaussianEnvelope k := by
    rw [gaussianEnvelope, ← Real.exp_sum, Finset.sum_neg_distrib]
  exact hp.congr (ae_of_all _ he)

private theorem continuous_chartSignal (dt : ℝ) (width : Fin 3 → ℝ) (n : ℕ) :
    Continuous (chartSignal dt width n) := by
  have hm : Continuous toTorus :=
    continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)
  have hroot : Continuous (relativeRoot dt) :=
    ((timeRoot_continuous dt).comp hm).div_const (carrierRoot dt)
  exact (hroot.pow n).mul
    (Complex.continuous_ofReal.comp ((continuous_gaussianWeight width).comp hm))

private theorem weight_rescaled (level : ℕ) (k : Fin 3 → ℝ)
    (hk : k ∈ scaledCell (beamScale level)) :
    gaussianWeight (beamWidth level) (toTorus (liftScaled (beamScale level) k)) =
      gaussianEnvelope k := by
  let u := liftScaled (beamScale level) k
  have hu (i : Fin 3) : |u i| ≤ 1 / 2 := by
    have hi := hk i (mem_univ i)
    exact abs_le.mpr ⟨hi.1.le, hi.2⟩
  rw [gaussianWeight_on_chart _ _ hu, gaussianEnvelope]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  have hw : beamWidth level i ≠ 0 := fun h => by
    simpa [beamScale, h] using beamScale_pos level i
  have he : beamWidth level i * radians u i = k i := by
    change beamWidth level i * (2 * Real.pi * (k i / beamScale level i)) = k i
    unfold beamScale
    field_simp [Real.pi_ne_zero, hw]
  rw [he]

private theorem scaled_integral_eq (time : ℝ) (level n : ℕ) :
    (∫ u, chartSignal (beamStep time level) (beamWidth level) n u ∂chartMeasure) =
      (|(LinearMap.det
        (diagonalScale (beamScale level)
          (fun i => (beamScale_pos level i).ne')).toLinearMap)⁻¹| : ℝ) •
        ∫ k, scaledSignal time level n k := by
  rw [chart_change (beamScale level) (fun i => (beamScale_pos level i).ne') _
    (continuous_chartSignal _ _ _)]
  congr 1
  unfold scaledSignal
  rw [integral_indicator (measurable_scaledCell _)]
  apply setIntegral_congr_fun (measurable_scaledCell _)
  intro k hk
  change relativeRoot (beamStep time level) (liftScaled (beamScale level) k) ^ n *
    (gaussianWeight (beamWidth level) (toTorus (liftScaled (beamScale level) k)) : ℂ) =
      relativeRoot (beamStep time level) (liftScaled (beamScale level) k) ^ n *
        (gaussianEnvelope k : ℂ)
  rw [weight_rescaled _ _ hk]

/-- The common Jacobian cancels in the actual normalized detector reading. -/
theorem readout_rescaled {time : ℝ} (ht : 0 < time) (ht' : time ≤ 1) (level : ℕ) :
    packetReadout (beamStep time level) (beamWidth level) (beamTick level) =
      (∫ k, scaledSignal time level (beamTick level) k) / ∫ k, scaledSignal time level 0 k := by
  rw [readout_from_chart _ _ _ (beam_stable ht ht' level), scaled_integral_eq, scaled_integral_eq]
  let h := fun i => (beamScale_pos level i).ne'
  have hd : LinearMap.det (diagonalScale (beamScale level) h).toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  simp only [Complex.real_smul]
  rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (inv_ne_zero hd)))]

theorem scaledSignal_measurable (time : ℝ) (level n : ℕ) :
    AEStronglyMeasurable (scaledSignal time level n) volume := by
  have hroot : Continuous (fun k => relativeRoot (beamStep time level)
      (liftScaled (beamScale level) k) ^ n) := by
    have hm : Continuous toTorus :=
      continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)
    exact ((((timeRoot_continuous _).comp hm).div_const _).pow n).comp
      (continuous_liftScaled _)
  have he : Continuous gaussianEnvelope := by unfold gaussianEnvelope; fun_prop
  exact ((hroot.mul (Complex.continuous_ofReal.comp he)).aestronglyMeasurable).indicator
    (measurable_scaledCell _)

theorem scaledSignal_norm_le {time : ℝ} (ht : 0 < time) (ht' : time ≤ 1)
    (level n : ℕ) (k : Fin 3 → ℝ) : ‖scaledSignal time level n k‖ ≤ gaussianEnvelope k := by
  have hp : 0 ≤ gaussianEnvelope k := (Real.exp_pos _).le
  unfold scaledSignal
  by_cases hk : k ∈ scaledCell (beamScale level)
  · rw [indicator_of_mem hk, norm_mul, norm_pow, relative_norm _ (beam_stable ht ht' _),
      one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg hp]
  · simpa only [indicator_of_notMem hk, norm_zero]

private theorem numerator_converges {time : ℝ} (ht : 0 < time) (ht' : time ≤ 1) :
    Tendsto (fun level => ∫ k, scaledSignal time level (beamTick level) k) atTop
      (𝓝 (∫ k : Fin 3 → ℝ, phase (-time * k 0 ^ 2) * (gaussianEnvelope k : ℂ))) := by
  apply tendsto_integral_of_dominated_convergence gaussianEnvelope
    (fun level => scaledSignal_measurable _ _ _) envelope_integrable
    (fun level => ae_of_all _ (scaledSignal_norm_le ht ht' level _))
  apply ae_of_all
  intro k
  refine ((rescaled_native_phase_tendsto ht ht' k).mul_const (gaussianEnvelope k : ℂ)).congr' ?_
  filter_upwards [eventually_in_scaledCell k] with level hk
  rw [scaledSignal, indicator_of_mem hk]

private theorem denominator_converges {time : ℝ} (ht : 0 < time) (ht' : time ≤ 1) :
    Tendsto (fun level => ∫ k, scaledSignal time level 0 k) atTop
      (𝓝 (∫ k : Fin 3 → ℝ, (gaussianEnvelope k : ℂ))) := by
  apply tendsto_integral_of_dominated_convergence gaussianEnvelope
    (fun level => scaledSignal_measurable _ _ _) envelope_integrable
    (fun level => ae_of_all _ (scaledSignal_norm_le ht ht' level _))
  apply ae_of_all
  intro k
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_in_scaledCell k] with level hk
  rw [scaledSignal, indicator_of_mem hk, pow_zero, one_mul]

theorem gaussian_product (time : ℝ) :
    (∫ k : Fin 3 → ℝ, phase (-time * k 0 ^ 2) * (gaussianEnvelope k : ℂ)) =
      gaussianReadout time * gaussianReadout 0 * gaussianReadout 0 := by
  let f := fun (i : Fin 3) (x : ℝ) =>
    Complex.exp (-(1 + Complex.I * ((if i = 0 then time else 0 : ℝ) : ℂ)) * (x : ℂ) ^ 2)
  have he (k : Fin 3 → ℝ) :
      phase (-time * k 0 ^ 2) * (gaussianEnvelope k : ℂ) = ∏ i, f i (k i) := by
    rw [Fin.prod_univ_three]
    unfold f gaussianEnvelope phase
    rw [Fin.sum_univ_three, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    simp only [ite_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ite_false]
    push_cast
    congr 1
    ring
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_prod, Fin.prod_univ_three]
  rfl

theorem gaussian_mass_product :
    (∫ k : Fin 3 → ℝ, (gaussianEnvelope k : ℂ)) = gaussianReadout 0 ^ 3 := by
  simpa [phase, pow_succ] using gaussian_product 0

/-- The fixed-time continuum profile of the actual integer-tick detector readings. -/
theorem native_gouy_limit {time : ℝ} (ht : 0 < time) (ht' : time ≤ 1) :
    Tendsto (fun level => packetReadout (beamStep time level) (beamWidth level) (beamTick level))
      atTop (𝓝 (gaussianReadout time / gaussianReadout 0)) := by
  simp_rw [readout_rescaled ht ht']
  have h₁ := numerator_converges ht ht'
  have h₀ := denominator_converges ht ht'
  rw [gaussian_product] at h₁
  rw [gaussian_mass_product] at h₀
  have hn := gaussianReadout_ne_zero 0
  have h := h₁.div h₀ (pow_ne_zero _ hn)
  convert h using 2
  field_simp

end

end Gouy
