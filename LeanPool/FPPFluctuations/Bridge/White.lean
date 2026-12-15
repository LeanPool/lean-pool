/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Bridge.Growth
public import Mathlib.Probability.Moments.Variance
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Noise.IsWhiteNoise
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Bridge.White
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Instances.DistributionCoding
import LeanPool.FPPFluctuations.Array.White
import LeanPool.FPPFluctuations.Assembly.TailToVariance
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.SettingBounds

/-!
# Growth for Gaussian white noise

Use the law of the white noise on the configuration space to transfer
the canonical passage-time laws back to the original probability space.
-/

public section

open IsotropicVariance IsotropicVariance.Paper IsotropicVariance.Paper.Proofs.Bridge
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace FPPFluctuations.Bridge

/-- The main growth estimate for the white-noise root, conditional on the abstract estimate. -/
theorem lintegral_exp_rpow_passageTime_le_of_isWhiteNoise_of_growth (hG : GrowthOfSquareArray) {Ω :
  Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → WhiteNoiseConfig (Pt 1)} (hW : IsWhiteNoise W P)
    {ρ : WhiteNoiseConfig (Pt 1) → Pt 1 → ℝ}
    (hρ : IsLocalDensity WhiteNoiseConfig.AgreeOn WhiteNoiseConfig.IsMovedBy ρ) :
    ∃ μ : ℝ, Tendsto (fun s : ℝ => s⁻¹ * ∫ ω, passageTime (ρ (W ω)) 0 (s • e₁) ∂P) atTop
        (𝓝 μ) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s →
        AEMeasurable (fun ω => passageTime (ρ (W ω)) 0 (s • e₁)) P ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp
              ((|passageTime (ρ (W ω)) 0 (s • e₁) - μ * s| / (C * s ^ ((1 : ℝ) / 3))) ^
                ((3 : ℝ) / 2))) ∂P ≤ 2 := by
  let : StandardBorelSpace (WhiteNoiseConfig (Pt 1)) :=
    Infra.Instances.standardBorel_whiteNoiseConfig
  let : IsProbabilityMeasure (P.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW.1.aemeasurable).2 inferInstance
  let hQ := isWhiteNoise_id_map hW
  let X := whiteSetting (P.map W) hQ ρ hρ
  refine growth_of_passageTime_hasLaw hG (X := X) (Array.whiteSquareArray (P.map W) hQ) fun s => ?_
  have hX : HasLaw (X.TRV s) (X.P.map (X.TRV s)) X.P :=
    ⟨(Infra.TimeConstant.aestronglyMeasurable_passTime X _ _).aemeasurable, rfl⟩
  have hWlaw : HasLaw W (P.map W) P := ⟨hW.1.aemeasurable, rfl⟩
  exact hX.comp hWlaw

/-- The variance corollary for the white-noise root, conditional on the abstract estimate. -/
theorem variance_passageTime_le_rpow_of_isWhiteNoise_of_growth (hG : GrowthOfSquareArray) {Ω :
  Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → WhiteNoiseConfig (Pt 1)} (hW : IsWhiteNoise W P)
    {ρ : WhiteNoiseConfig (Pt 1) → Pt 1 → ℝ}
    (hρ : IsLocalDensity WhiteNoiseConfig.AgreeOn WhiteNoiseConfig.IsMovedBy ρ) :
    ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s →
      AEMeasurable (fun ω => passageTime (ρ (W ω)) 0 (s • e₁)) P ∧
        evariance (fun ω => passageTime (ρ (W ω)) 0 (s • e₁)) P ≤
          ENNReal.ofReal (C * s ^ ((2 : ℝ) / 3)) := by
  obtain ⟨μ, _, C, hC, htail⟩ :=
    lintegral_exp_rpow_passageTime_le_of_isWhiteNoise_of_growth hG hW hρ
  exact Assembly.evariance_le_rpow_of_lintegral_exp_rpow_le (μ := μ) hC htail

end FPPFluctuations.Bridge
