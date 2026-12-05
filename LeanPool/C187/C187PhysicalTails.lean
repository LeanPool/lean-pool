/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ClosedFormGraph
public import LeanPool.C187.C187ShiftedFourierEnergy

/-! Quantitative position and frequency tails for the physical oscillator form graph. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal FourierTransform

namespace C187.PassB

variable {N M : ℕ}

theorem oscillatorWeight_ge_norm_sq {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (x : Configuration N M) :
    (min ωx ωy) ^ 2 / 2 * ‖x‖ ^ 2 ≤ oscillatorWeight ωx ωy x := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, oscillatorWeight, Finset.mul_sum]
  have hm : 0 ≤ min ωx ωy := le_min hx.le hy.le
  have hmx := (sq_le_sq₀ hm hx.le).mpr (min_le_left ωx ωy)
  have hmy := (sq_le_sq₀ hm hy.le).mpr (min_le_right ωx ωy)
  apply Finset.sum_le_sum
  intro a _
  rw [Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  have h0 := mul_le_mul_of_nonneg_right hmx (sq_nonneg (x (a, 0)))
  have h1 := mul_le_mul_of_nonneg_right hmy (sq_nonneg (x (a, 1)))
  linarith only [h0, h1]

private theorem tail_le_weighted {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) {f : α → ℝ≥0∞} {W : α → ℝ}
    {c : ℝ} (hc : 0 < c) (hW : ∀ x ∈ s, c ≤ W x) :
    (∫⁻ x in s, f x ∂μ) ≤ ENNReal.ofReal (c⁻¹) * ∫⁻ x, ENNReal.ofReal (W x) * f x ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hs]
  apply lintegral_mono
  intro x
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs]
    change f x ≤ ENNReal.ofReal c⁻¹ * (ENNReal.ofReal (W x) * f x)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
    have h : 1 ≤ c⁻¹ * W x := by
      rw [← inv_mul_cancel₀ hc.ne']
      exact mul_le_mul_of_nonneg_left (hW x hxs) (inv_nonneg.mpr hc.le)
    calc
      f x = 1 * f x := (one_mul _).symm
      _ ≤ ENNReal.ofReal (c⁻¹ * W x) * f x := by
        gcongr
        exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h
  · simp [indicator_of_notMem hxs]

theorem physical_position_tail {ωx ωy : ℝ} {z : OscillatorGraphSpace N M}
    (hz : z ∈ oscillatorGraph ωx ωy) (hx : 0 < ωx) (hy : 0 < ωy)
    {R : ℝ} (hR : 0 < R) :
    (∫⁻ x in {x | R < ‖x‖}, ‖z.1 x‖ₑ ^ 2) ≤
      ENNReal.ofReal (2 / ((min ωx ωy) ^ 2 * R ^ 2)) * ENNReal.ofReal (‖z.2.2‖ ^ 2) := by
  have hm : 0 < min ωx ωy := lt_min hx hy
  have hc : 0 < (min ωx ωy) ^ 2 / 2 * R ^ 2 := by positivity
  have hpoint (x : Configuration N M) (hxs : x ∈ {x : Configuration N M | R < ‖x‖}) :
      (min ωx ωy) ^ 2 / 2 * R ^ 2 ≤ oscillatorWeight ωx ωy x :=
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hR.le (norm_nonneg x)).2 (le_of_lt hxs))
      (by positivity)).trans (oscillatorWeight_ge_norm_sq hx hy x)
  have h := tail_le_weighted (μ := volume) (f := fun x ↦ ‖z.1 x‖ₑ ^ 2)
    (measurableSet_lt continuous_const.measurable continuous_norm.measurable) hc hpoint
  have hEnergy : (∫⁻ x, ENNReal.ofReal (oscillatorWeight ωx ωy x) * ‖z.1 x‖ₑ ^ 2) =
      ENNReal.ofReal (‖z.2.2‖ ^ 2) := by
    calc
      _ = ∫⁻ x, ENNReal.ofReal ((z.2.2 x) ^ 2) := by
        apply lintegral_congr_ae
        filter_upwards [hz.2.1] with x he
        rw [he, mul_pow, Real.sq_sqrt (oscillatorWeight_nonneg ωx ωy x),
          ENNReal.ofReal_mul (oscillatorWeight_nonneg ωx ωy x),
          ← sq_abs (z.1 x), ENNReal.ofReal_pow (abs_nonneg _)]
        rw [← Real.norm_eq_abs, ofReal_norm]
      _ = _ := by
        have hIntegrable := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable z.2.2)).mp
          (Lp.memLp z.2.2)
        rw [← ofReal_integral_eq_lintegral_ofReal hIntegrable (ae_of_all _ fun x ↦ sq_nonneg _)]
        congr 1
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp [pow_two]
  rw [hEnergy] at h
  convert h using 3
  ring

theorem physical_frequency_tail {ωx ωy : ℝ} {z : OscillatorGraphSpace N M}
    (hz : z ∈ oscillatorGraph ωx ωy) {R : ℝ} (hR : 0 < R) :
    (∫⁻ ξ in {ξ | R < ‖ξ‖}, ‖(𝓕 (complexifyL2 (Lp.memLp z.1))) ξ‖ₑ ^ 2) ≤
      ENNReal.ofReal ((2 * Real.pi ^ 2 * R ^ 2)⁻¹) *
        ENNReal.ofReal ((1 / 2) * ∑ i, ‖z.2.1 i‖ ^ 2) := by
  have hc : 0 < 2 * Real.pi ^ 2 * R ^ 2 := by positivity
  have hpoint (ξ : Configuration N M) (hξ : ξ ∈ {ξ : Configuration N M | R < ‖ξ‖}) :
      2 * Real.pi ^ 2 * R ^ 2 ≤ 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 :=
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ hR.le (norm_nonneg ξ)).2 (le_of_lt hξ))
      (by positivity)
  have h := tail_le_weighted (μ := volume)
    (f := fun ξ ↦ ‖(𝓕 (complexifyL2 (Lp.memLp z.1))) ξ‖ₑ ^ 2)
    (measurableSet_lt continuous_const.measurable continuous_norm.measurable) hc hpoint
  have hEnergy := (hz.1.shifted_fourier_energy (Lp.memLp z.1)
    (fun i ↦ Lp.memLp (z.2.1 i)) (rate := 0) le_rfl).2
  simp only [zero_add, zero_mul, Lp.toLp_coeFn] at hEnergy
  rwa [hEnergy] at h


end C187.PassB

end
