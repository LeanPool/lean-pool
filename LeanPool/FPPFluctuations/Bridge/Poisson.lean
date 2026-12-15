/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Bridge.Growth
public import Mathlib.Probability.Moments.Variance
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Noise.IsPoissonProcess
import LeanPool.FPPFluctuations.Array.Poisson
import LeanPool.FPPFluctuations.Assembly.TailToVariance
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Instances.PoissonRealization

/-!
# Growth for homogeneous Poisson processes

Compare the passage-time laws with the canonical planar Poisson setting by the
measure-preserving lift of the source process.
-/

public section

open IsotropicVariance IsotropicVariance.Paper IsotropicVariance.Infra.Instances
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace FPPFluctuations.Bridge

/-- The passage times of a Poisson realization have the laws of the canonical setting. -/
private theorem poisson_passageTime_hasLaw {lam : ℝ≥0}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
 {η : Ω → Measure (Pt 1)} (hη : IsPoissonProcess lam η P)
    {ρ : Measure (Pt 1) → Pt 1 → ℝ}
    (hρ : IsLocalDensity PoissonConfig.AgreeOn PoissonConfig.IsMovedBy ρ) (s : ℝ) :
    HasLaw (fun ω => passageTime (ρ (η ω)) 0 (s • e₁))
      ((poissonSetting lam ρ hρ).P.map ((poissonSetting lam ρ hρ).TRV s)) P := by
  let X := poissonSetting lam ρ hρ
  obtain ⟨f, _, hmp, hdecode⟩ := exists_poissonCarrier_lift hη
  have hX : HasLaw (X.TRV s) (X.P.map (X.TRV s)) X.P :=
    ⟨(Infra.TimeConstant.aestronglyMeasurable_passTime X _ _).aemeasurable, rfl⟩
  apply (hX.comp hmp.hasLaw).congr
  filter_upwards [hdecode] with ω hω
  change passageTime (ρ (η ω)) 0 (s • e₁) =
    passageTime (ρ (poissonCarrierDecode (f ω))) 0 (s • e₁)
  rw [hω]

/-- The main growth estimate for the Poisson root, conditional on the abstract estimate. -/
theorem lintegral_exp_rpow_passageTime_le_of_isPoissonProcess_of_growth (hG : GrowthOfSquareArray)
  {lam : ℝ≥0} (hlam : 0 < lam)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
 {η : Ω → Measure (Pt 1)} (hη : IsPoissonProcess lam η P)
    {ρ : Measure (Pt 1) → Pt 1 → ℝ}
    (hρ : IsLocalDensity PoissonConfig.AgreeOn PoissonConfig.IsMovedBy ρ) :
    ∃ μ : ℝ, Tendsto (fun s : ℝ => s⁻¹ * ∫ ω, passageTime (ρ (η ω)) 0 (s • e₁) ∂P) atTop
        (𝓝 μ) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s →
        AEMeasurable (fun ω => passageTime (ρ (η ω)) 0 (s • e₁)) P ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp
              ((|passageTime (ρ (η ω)) 0 (s • e₁) - μ * s| / (C * s ^ ((1 : ℝ) / 3))) ^
                ((3 : ℝ) / 2))) ∂P ≤ 2 := by
  exact growth_of_passageTime_hasLaw hG (X := poissonSetting lam ρ hρ)
    (Array.poissonSquareArray lam hlam) (poisson_passageTime_hasLaw hη hρ)

/-- The variance corollary for the Poisson root, conditional on the abstract estimate. -/
theorem variance_passageTime_le_rpow_of_isPoissonProcess_of_growth (hG : GrowthOfSquareArray) {lam
  : ℝ≥0} (hlam : 0 < lam)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Ω → Measure (Pt 1)} (hη : IsPoissonProcess lam η P)
    {ρ : Measure (Pt 1) → Pt 1 → ℝ}
    (hρ : IsLocalDensity PoissonConfig.AgreeOn PoissonConfig.IsMovedBy ρ) :
    ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s →
      AEMeasurable (fun ω => passageTime (ρ (η ω)) 0 (s • e₁)) P ∧
        evariance (fun ω => passageTime (ρ (η ω)) 0 (s • e₁)) P ≤
          ENNReal.ofReal (C * s ^ ((2 : ℝ) / 3)) := by
  obtain ⟨μ, _, C, hC, htail⟩ :=
    lintegral_exp_rpow_passageTime_le_of_isPoissonProcess_of_growth hG hlam hη hρ
  exact Assembly.evariance_le_rpow_of_lintegral_exp_rpow_le (μ := μ) hC htail

end FPPFluctuations.Bridge
