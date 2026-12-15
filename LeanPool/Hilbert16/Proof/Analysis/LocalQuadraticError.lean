/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.QuadraticKernelBounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Local logarithmic error estimate

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 243–251.
This supplies the estimate on one density neighborhood in the concentration argument.
-/

@[expose] public section

namespace Hilbert16

open Set MeasureTheory

/-- A linearly vanishing numerator over a quadratic denominator has logarithmic decay.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, line 250.
DAG: `G07_LocalQuadraticError`.

Restrict the density identity to the open symmetric interval. Continuity makes the
density measurable for restricted Lebesgue measure, so the weighted integral is the
ordinary integral of `ρ * |Q| / (1 + T * Z)`. Its integrand is bounded above by
`M * H * |x-p| / (1 + α*T*(x-p)^2)`. Both functions are integrable by continuity
on the containing compact interval. Translate by `p`, remove the Lebesgue-null
endpoints, and apply the logarithmic estimate in `quadraticKernelBounds`.
The resulting coefficient `M * H * B` is nonnegative, including when `H = 0`.
-/
theorem localQuadraticError (p δ α M H : ℝ) (hδ : 0 < δ) (hα : 0 < α)
    (hM : 0 < M) (hH : 0 ≤ H) (μ : Measure ℝ)
    (U : Set ℝ) (ρ Z Q : ℝ → ℝ) (_hU : IsOpen U)
    (hsub : Icc (p - δ) (p + δ) ⊆ U) (hρ : ContinuousOn ρ U)
    (hZ : ContinuousOn Z (Icc (p - δ) (p + δ)))
    (hQ : ContinuousOn Q (Icc (p - δ) (p + δ)))
    (hμ : μ.restrict U =
      (volume.restrict U).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hbound : ∀ x : ℝ, |x - p| ≤ δ →
      α * (x - p) ^ 2 ≤ Z x ∧ 0 ≤ ρ x ∧ ρ x ≤ M ∧ |Q x| ≤ H * |x - p|) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 2 ≤ T →
      (∫ x in Ioo (p - δ) (p + δ), |Q x| / (1 + T * Z x) ∂μ) ≤
        D * Real.log T / T := by
  let B := (1 + Real.log (1 + α * δ ^ 2) / Real.log 2) / α
  have hkernel := quadraticKernelBounds δ α hδ hα
  change 0 < B ∧ _ at hkernel
  refine ⟨M * H * B, mul_nonneg (mul_nonneg hM.le hH) hkernel.1.le, ?_⟩
  intro T hT
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hab : p - δ ≤ p + δ := by linarith
  have hab0 : -δ ≤ δ := by linarith
  have hmem (x : ℝ) (hx : x ∈ Icc (p - δ) (p + δ)) : |x - p| ≤ δ := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hsubo : Ioo (p - δ) (p + δ) ⊆ U := Ioo_subset_Icc_self.trans hsub
  have hden (x : ℝ) (hx : x ∈ Icc (p - δ) (p + δ)) : 0 < 1 + T * Z x := by
    have hz := (hbound x (hmem x hx)).1
    have : 0 ≤ Z x := (mul_nonneg hα.le (sq_nonneg _)).trans hz
    positivity
  have hdenmodel (x : ℝ) : 0 < 1 + α * T * (x - p) ^ 2 := by positivity
  have hcont : ContinuousOn (fun x ↦ ρ x * |Q x| / (1 + T * Z x))
      (Icc (p - δ) (p + δ)) :=
    ((hρ.mono hsub).mul hQ.abs).div
      (continuousOn_const.add (continuousOn_const.mul hZ)) (fun x hx ↦ (hden x hx).ne')
  have hcmodel : Continuous (fun x : ℝ ↦ M * H * (|x - p| /
      (1 + α * T * (x - p) ^ 2))) := by
    apply continuous_const.mul
    exact (continuous_id.sub continuous_const).abs.div
      (by fun_prop) (fun x ↦ (hdenmodel x).ne')
  have hrestrict : μ.restrict (Ioo (p - δ) (p + δ)) =
      (volume.restrict (Ioo (p - δ) (p + δ))).withDensity
        (fun x ↦ ENNReal.ofReal (ρ x)) := by
    calc
      _ = (μ.restrict U).restrict (Ioo (p - δ) (p + δ)) :=
        (Measure.restrict_restrict_of_subset hsubo).symm
      _ = ((volume.restrict U).withDensity (fun x ↦ ENNReal.ofReal (ρ x))).restrict
          (Ioo (p - δ) (p + δ)) := by rw [hμ]
      _ = _ := by
        rw [restrict_withDensity measurableSet_Ioo, Measure.restrict_restrict_of_subset hsubo]
  have heq : (∫ x in Ioo (p - δ) (p + δ), |Q x| / (1 + T * Z x) ∂μ) =
      ∫ x in Ioo (p - δ) (p + δ), ρ x * |Q x| / (1 + T * Z x) := by
    rw [hrestrict, integral_withDensity_eq_integral_toReal_smul₀
      ((hρ.mono hsubo).aemeasurable measurableSet_Ioo).ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only
    rw [ENNReal.toReal_ofReal (hbound x (hmem x (Ioo_subset_Icc_self hx))).2.1]
    simp only [smul_eq_mul, mul_div_assoc]
  have hle : (∫ x in Ioo (p - δ) (p + δ), ρ x * |Q x| / (1 + T * Z x)) ≤
      ∫ x in Ioo (p - δ) (p + δ), M * H *
        (|x - p| / (1 + α * T * (x - p) ^ 2)) := by
    apply setIntegral_mono_on
      ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
      ((hcmodel.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    obtain ⟨hz, hρ0, hρM, hq⟩ := hbound x (hmem x hx')
    have hnum : ρ x * |Q x| ≤ M * H * |x - p| := by
      calc
        _ ≤ M * (H * |x - p|) := mul_le_mul hρM hq (abs_nonneg _) hM.le
        _ = _ := by ring
    calc
      _ ≤ (M * H * |x - p|) / (1 + T * Z x) :=
        div_le_div_of_nonneg_right hnum (hden x hx').le
      _ ≤ (M * H * |x - p|) / (1 + α * T * (x - p) ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (hdenmodel x)
        nlinarith [mul_le_mul_of_nonneg_left hz hTpos.le]
      _ = _ := by ring
  have htranslate : (∫ x in Ioo (p - δ) (p + δ),
      |x - p| / (1 + α * T * (x - p) ^ 2)) =
      ∫ u in Icc (-δ) δ, |u| / (1 + α * T * u ^ 2) := by
    rw [← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_sub_right
        (fun u : ℝ ↦ |u| / (1 + α * T * u ^ 2)) p]
    have hleft : p - δ - p = -δ := by ring
    have hright : p + δ - p = δ := by ring
    rw [hleft, hright, intervalIntegral.integral_of_le hab0,
      ← integral_Icc_eq_integral_Ioc]
  calc
    _ = _ := heq
    _ ≤ _ := hle
    _ = M * H * (∫ u in Icc (-δ) δ, |u| / (1 + α * T * u ^ 2)) := by
      rw [integral_const_mul, htranslate]
    _ ≤ M * H * (B * Real.log T / T) :=
      mul_le_mul_of_nonneg_left (hkernel.2.2 T hT).1 (mul_nonneg hM.le hH)
    _ = _ := by ring

end Hilbert16
