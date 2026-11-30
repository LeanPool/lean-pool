/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Division by the positive source time factor preserves integrability

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 233–249.
DAG: `G06B_TimeFactorIntegrability`. The source denominator is `1 + T Z`, with `Z ≥ 0`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace Hilbert16.Melnikov.ConnectionData

variable {I : Type*} [Fintype I]

/-- Any integrable real function stays integrable after division by the source time factor.

Source: §2.3, lines 233–249 of `Hilbert16_PowerLowerBound_Proof.tex`.
The reference orbit takes values in the curve interior and hence the field domain.
Thus `Z ∘ gamma` is continuous and nonnegative. For `T ≥ 0`, the denominator is
continuous and at least one, so its reciprocal is continuous with norm at most one.
Apply `Integrable.mul_bdd` to this reciprocal and the given integrable function.
This proof allows signed functions, `T = 0`, and zeros of `Z`; no endpoint estimate
or finiteness of the Melnikov measure is assumed.
-/
theorem integrableDivTimeFactor (D : Hilbert16.Melnikov.ConnectionData I)
    (f : ℝ → ℝ) (hf : Integrable f) (T : ℝ) (hT : 0 ≤ T) :
    Integrable (fun t ↦ f t / D.timeFactor T (D.gamma t)) := by
  have hγmem (t : ℝ) : D.gamma t ∈ D.domain := by
    have hm : D.gamma t ∈ range D.gamma := mem_range_self t
    rw [D.gamma_range] at hm
    obtain ⟨r, hr, heq⟩ := hm
    rw [← heq]
    exact D.curve_mem_domain r (D.interval_subset_arcDomain ⟨hr.1.le, hr.2.le⟩)
  have hz : Continuous (fun t ↦ D.Z (D.gamma t)) :=
    D.Z_smooth.continuousOn.comp_continuous D.gamma_integralCurve.continuous hγmem
  have hden (t : ℝ) : 1 ≤ D.timeFactor T (D.gamma t) := by
    exact le_add_of_nonneg_right (mul_nonneg hT (D.Z_nonneg _ (hγmem t)))
  have hpos (t : ℝ) : 0 < D.timeFactor T (D.gamma t) :=
    lt_of_lt_of_le zero_lt_one (hden t)
  have hc : Continuous (fun t ↦ (D.timeFactor T (D.gamma t))⁻¹) :=
    (continuous_const.add (continuous_const.mul hz)).inv₀ (fun t ↦ (hpos t).ne')
  have hb : ∀ᵐ t ∂(volume : Measure ℝ), ‖(D.timeFactor T (D.gamma t))⁻¹‖ ≤ 1 :=
    Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos t))]
      exact inv_le_one_of_one_le₀ (hden t)
  simpa only [div_eq_mul_inv] using hf.mul_bdd hc.aestronglyMeasurable hb

end Hilbert16.Melnikov.ConnectionData
