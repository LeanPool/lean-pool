/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187DysonLaplacePath
public import LeanPool.C187.C187BrownianContinuousConfiguration

/-! Discount and shift for a bounded signed potential on the actual paths. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace C187.PassB

/-- The discounted terminal expectation for a signed configuration
potential on the jointly measurable continuous Brownian paths. -/
noncomputable def configSignedPathLaplace {L : ℕ} (W : KatoConfiguration L → ℝ)
    (F : KatoConfiguration L → ℝ≥0∞) (rate : ℝ) (a : KatoConfiguration L) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-rate * t)) *
    ∫⁻ ω, ENNReal.ofReal
      (Real.exp (-(∫ s in Icc 0 t, W (continuousConfigBrownian a s.toNNReal ω)))) *
      F (continuousConfigBrownian a t.toNNReal ω) ∂configBrownianMeasure L

private theorem toReal_pathOccupation_sub_const {L : ℕ} {W : KatoConfiguration L → ℝ}
    (hW : Measurable W) {B : ℝ} (hbound : ∀ x, |W x| ≤ B)
    (a : KatoConfiguration L) (ω : BrownianConfigurationPaths L)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ s in Icc 0 t, ENNReal.ofReal (B - W (continuousConfigBrownian a s.toNNReal ω))).toReal =
      B * t - ∫ s in Icc 0 t, W (continuousConfigBrownian a s.toNNReal ω) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 t)
  let w (s : ℝ) := W (continuousConfigBrownian a s.toNNReal ω)
  have hμ : μ univ = ENNReal.ofReal t := by
    rw [show μ univ = volume (Icc 0 t) from Measure.restrict_apply_univ _,
      Real.volume_Icc, sub_zero]
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.ofReal_lt_top⟩
  have hw : Measurable w :=
    hW.comp ((continuous_continuousConfigBrownian a ω).comp
      continuous_real_toNNReal).measurable
  have hc : Integrable (fun _ : ℝ => B) μ := integrable_const _
  have hi : Integrable w μ := hc.mono' hw.aestronglyMeasurable (ae_of_all _ fun s => by
    rw [Real.norm_eq_abs]
    exact hbound _)
  have hd : 0 ≤ᵐ[μ] fun s => B - w s :=
    ae_of_all _ fun s => sub_nonneg.mpr ((le_abs_self _).trans (hbound _))
  have hm : AEStronglyMeasurable (fun s => B - w s) μ :=
    (measurable_const.sub hw).aestronglyMeasurable
  change (∫⁻ s, ENNReal.ofReal (B - w s) ∂μ).toReal = B * t - ∫ s, w s ∂μ
  rw [← integral_eq_lintegral_of_nonneg_ae hd hm, integral_sub hc hi, integral_const,
    measureReal_def, hμ, ENNReal.toReal_ofReal ht, smul_eq_mul, mul_comm t B]

/-- For a bounded signed potential, shifting by the bound gives exactly
the positive occupation transform at the increased discount. -/
theorem configSignedPathLaplace_eq_positive {L : ℕ} {W : KatoConfiguration L → ℝ}
    (hW : Measurable W) {B : ℝ} (hbound : ∀ x, |W x| ≤ B)
    (F : KatoConfiguration L → ℝ≥0∞) (rate : ℝ) (a : KatoConfiguration L) :
    configSignedPathLaplace W F rate a =
      configTerminalOccupationLaplace (fun x => ENNReal.ofReal (B - W x)) F (rate + B) a := by
  unfold configSignedPathLaplace configTerminalOccupationLaplace
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  let μ := configBrownianMeasure L
  let J (ω : BrownianConfigurationPaths L) :=
    ∫ s in Icc 0 t, W (continuousConfigBrownian a s.toNNReal ω)
  let G (ω : BrownianConfigurationPaths L) :=
    F (continuousConfigBrownian a t.toNNReal ω)
  have hcont : ∀ᵐ ω ∂μ, ∀ b : KatoConfiguration L, ∀ s : ℝ≥0,
      continuousConfigBrownian b s ω = configBrownian b s ω :=
    ae_continuousConfigBrownian_eq
  have hpos (ω : BrownianConfigurationPaths L) (hω : ∀ s : ℝ≥0,
      continuousConfigBrownian a s ω = configBrownian a s ω) :
      (∫⁻ s in Icc 0 t, ENNReal.ofReal (B - W (configBrownian a s.toNNReal ω))).toReal =
        B * t - J ω := by
    simpa only [J, hω] using toReal_pathOccupation_sub_const hW hbound a ω ht.le
  have hright :
      (∫⁻ ω, ENNReal.ofReal (Real.exp
        ((∫⁻ s in Icc 0 t, ENNReal.ofReal (B - W (configBrownian a s.toNNReal ω))).toReal)) *
        F (configBrownian a t.toNNReal ω) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (B * t - J ω)) * G ω ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hcont] with ω hω
    rw [hpos ω (hω a)]
    simp only [G, hω]
  rw [hright]
  have hGt : ∀ ω, ENNReal.ofReal (Real.exp (B * t - J ω)) * G ω =
      ENNReal.ofReal (Real.exp (B * t)) * (ENNReal.ofReal (Real.exp (-J ω)) * G ω) := by
    intro ω
    rw [sub_eq_add_neg (B * t), Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  simp_rw [hGt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have hdiscount : -(rate + B) * t + B * t = -rate * t := by ring
  rw [hdiscount]

end C187.PassB
