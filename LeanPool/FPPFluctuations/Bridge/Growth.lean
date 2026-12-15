/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Array.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.HasLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.SettingBounds

/-!
# Growth over a square array

The abstract growth estimate from `paper/growth.tex`, lines 53–71, and the transfer of
its mean limit and exponential moment along equality of passage-time laws.
-/

@[expose] public section

open IsotropicVariance.Paper MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace FPPFluctuations.Bridge

/-- Theorem `main` over the noise interface (`G-final`): every planar setting with an array
presentation has
`E exp[(|T_s − μs| / (C s^{1/3}))^{3/2}] ≤ 2` for `s ≥ 1`. -/
def GrowthOfSquareArray : Prop :=
  ∀ (X : Setting.{0} 1), FPPFluctuations.Array.SquareArray X.toNoiseModel →
    ∃ μ : ℝ, Tendsto (fun t : ℝ => X.mean t / t) atTop (𝓝 μ) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s →
        AEMeasurable (X.TRV s) X.P ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp
            ((|X.TRV s ω - μ * s| / (C * s ^ ((1 : ℝ) / 3))) ^ ((3 : ℝ) / 2))) ∂X.P ≤ 2

/-- Transfer the growth estimate to passage times with the laws of a square-array setting. -/
theorem growth_of_passageTime_hasLaw (hG : GrowthOfSquareArray)
    {X : Setting.{0} 1} (A : Array.SquareArray X.toNoiseModel)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ → Ω → ℝ}
    (hT : ∀ s, HasLaw (T s) (X.P.map (X.TRV s)) P) :
    ∃ μ : ℝ, Tendsto (fun s : ℝ => s⁻¹ * ∫ ω, T s ω ∂P) atTop (𝓝 μ) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s →
        AEMeasurable (T s) P ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp
            ((|T s ω - μ * s| / (C * s ^ ((1 : ℝ) / 3))) ^ ((3 : ℝ) / 2))) ∂P ≤ 2 := by
  obtain ⟨μ, hμ, C, hC, htail⟩ := hG X A
  have hX (s : ℝ) : HasLaw (X.TRV s) (X.P.map (X.TRV s)) X.P :=
    ⟨(IsotropicVariance.Infra.TimeConstant.aestronglyMeasurable_passTime X _ _).aemeasurable, rfl⟩
  have hmean (s : ℝ) : (∫ ω, T s ω ∂P) = X.mean s :=
    (hT s).integral_eq.trans (hX s).integral_eq.symm
  refine ⟨μ, ?_, C, hC, fun s hs => ⟨(hT s).aemeasurable, ?_⟩⟩
  · simpa only [hmean, div_eq_mul_inv, mul_comm] using hμ
  · let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp
      ((|x - μ * s| / (C * s ^ ((1 : ℝ) / 3))) ^ ((3 : ℝ) / 2)))
    have hf : Continuous f := by
      unfold f
      apply ENNReal.continuous_ofReal.comp
      apply Real.continuous_exp.comp
      exact ((continuous_id.sub continuous_const).abs.div_const _).rpow_const
        (fun _ => Or.inr (by positivity))
    change (∫⁻ ω, f (T s ω) ∂P) ≤ 2
    rw [(hT s).lintegral_comp hf.measurable.aemeasurable,
      ← (hX s).lintegral_comp hf.measurable.aemeasurable]
    exact (htail s hs).2

end FPPFluctuations.Bridge
