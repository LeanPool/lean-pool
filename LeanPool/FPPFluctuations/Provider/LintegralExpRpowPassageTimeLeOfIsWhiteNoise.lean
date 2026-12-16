/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Assumption.IsLocalDensity
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Configurations.WhiteNoiseConfig
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Configurations.WhiteNoiseConfigAgreeOn
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Configurations.WhiteNoiseConfigInstMeasurableSpace
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Configurations.WhiteNoiseConfigIsMovedBy
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Curves.PassageTime
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Noise.IsWhiteNoise
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Space.EOne
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Space.Pt
import LeanPool.FPPFluctuations.Bridge.White
import LeanPool.FPPFluctuations.Final.Theorem

/-! Provider for `FPPFluctuations.lintegral_exp_rpow_passageTime_le_of_isWhiteNoise`: the bridge
`Bridge.lintegral_exp_rpow_passageTime_le_of_isWhiteNoise_of_growth` applied to Theorem `main` over
the noise interface (`Final.growthOfSquareArray`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPFluctuations.Provider

open IsotropicVariance

/-- **Theorem A** (`paper/growth.tex`, Theorem `main`, lines 53–71), for Gaussian white noise. Let
`W` be white noise on the plane `Pt 1 = ℝ²`, defined on a probability space, and let
the density `ρ` satisfy Assumption A of Armstrong–Bou-Rabee (`IsLocalDensity`: jointly measurable,
bounded between two positive constants, determined at each point by the noise in the closed unit
ball about it, and equivariant under translations and rotations). Write `T(0, x)` for the passage
time `passageTime`, the infimum over rectifiable curves from `0` to `x` of the integral of `ρ` along
the curve. Then the time constant `μ = lim_{s→∞} s⁻¹ E[T(0, s e₁)]` exists, and there is `C > 0`
such that, for every `s ≥ 1`, `T(0, s e₁)` is a random variable and `E[exp((|T(0, s e₁) − μ s| / (C
s^{1/3}))^{3/2})] ≤ 2`. -/
theorem lintegral_exp_rpow_passageTime_le_of_isWhiteNoise {Ω : Type*}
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
                ((3 : ℝ) / 2))) ∂P ≤ 2 :=
  Bridge.lintegral_exp_rpow_passageTime_le_of_isWhiteNoise_of_growth Final.growthOfSquareArray hW hρ

end FPPFluctuations.Provider
