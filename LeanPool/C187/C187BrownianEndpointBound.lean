/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianContinuousConfiguration

/-! The exact free endpoint density on the continuous physical path law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace C187.PassB

/-- The peak free heat density on the space of L planar particle positions. -/
theorem configFreeDensity_le_peak {L : ℕ} {s : ℝ} (hs : 0 < s)
    (a x : KatoConfiguration L) :
    configFreeDensity s a x ≤ ENNReal.ofReal (((2 : ℝ) * Real.pi * s)⁻¹ ^ L) := by
  have hConst : 0 ≤ (2 : ℝ) * Real.pi * s :=
    mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hs.le
  have hScalar (m z : ℝ) :
      gaussianPDFReal m s.toNNReal z ≤ (Real.sqrt (2 * Real.pi * s))⁻¹ := by
    unfold gaussianPDFReal
    rw [Real.coe_toNNReal _ hs.le]
    have hExponent : -(z - m) ^ 2 / (2 * s) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    calc
      _ ≤ (Real.sqrt (2 * Real.pi * s))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hExponent)
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = _ := mul_one _
  have hPlanar (j : Fin L) :
      planarFreeDensityReal (a j) s.toNNReal (x j) ≤ (2 * Real.pi * s)⁻¹ := by
    unfold planarFreeDensityReal
    calc
      _ ≤ (Real.sqrt (2 * Real.pi * s))⁻¹ * (Real.sqrt (2 * Real.pi * s))⁻¹ :=
        mul_le_mul (hScalar _ _) (hScalar _ _) (gaussianPDFReal_nonneg _ _ _)
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = ((Real.sqrt (2 * Real.pi * s))⁻¹) ^ 2 := (pow_two _).symm
      _ = _ := by rw [inv_pow, Real.sq_sqrt hConst]
  unfold configFreeDensity
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∏ _j : Fin L, (2 * Real.pi * s)⁻¹ :=
      Finset.prod_le_prod₀ (fun j _ ↦ by
        exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
        (fun j _ ↦ hPlanar j)
    _ = _ := by simp

/-- The translated configuration law is dominated by the peak free density
times Lebesgue measure. Its square-expectation bound has the physical power
s^(-L) for L planar particles. -/
theorem configFreeLaw_le_peak {L : ℕ} {s : ℝ} (hs : 0 < s) (a : KatoConfiguration L) :
    configFreeLaw a s.toNNReal ≤ ENNReal.ofReal (((2 : ℝ) * Real.pi * s)⁻¹ ^ L) •
      (volume : Measure (KatoConfiguration L)) := by
  rw [configFreeLaw_eq_density a hs, ← withDensity_const]
  exact withDensity_mono (ae_of_all _ (configFreeDensity_le_peak hs a))

/-- The same Lebesgue domination holds for the actual continuous path endpoint. -/
theorem continuousConfigBrownian_endpoint_le_peak {L : ℕ} {s : ℝ} (hs : 0 < s)
    (a : KatoConfiguration L) :
    (configBrownianMeasure L).map (continuousConfigBrownian a s.toNNReal) ≤
      ENNReal.ofReal (((2 : ℝ) * Real.pi * s)⁻¹ ^ L) •
        (volume : Measure (KatoConfiguration L)) := by
  rw [(continuousConfigBrownian_hasLaw a s.toNNReal).map_eq]
  exact configFreeLaw_le_peak hs a

end C187.PassB
