/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.AirySheetCoupledExponential

/-! # Airy sheet coupled eventual exponential -/

@[expose] public section
open Filter MeasureTheory
open scoped ENNReal Topology
namespace PathLaws.DL

/-- DOV L:Sn-tight, E:super-exp: eventual compact-norm tails suffice for
expectation convergence along the original coupling. This uses the accepted
`tendsto_exp_compactNorm_sub_of_stretched_tail` after removing a finite prefix. -/
theorem tendsto_exp_compactNorm_sub_of_eventually_stretched_tail
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : ℕ → Ω → E) (V : Ω → E)
    (hU : ∀ n, Measurable (U n)) (hV : Measurable V)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => U n ω) atTop (𝓝 (V ω)))
    (K b : ℝ) (hK : 0 < K) (hb : 0 < b)
    (htail : ∀ᶠ n : ℕ in atTop, ∀ t, 0 < t →
      μ {ω | t < ‖U n ω‖} ≤ ENNReal.ofReal (K * Real.exp (-b * t ^ ((3 : ℝ) / 2)))) :
    ∃ a : ℝ, 1 < a ∧
      (∀ᶠ n : ℕ in atTop, Integrable (fun ω => a ^ (‖U n ω - V ω‖ ^ ((3 : ℝ)/2))) μ) ∧
      Tendsto (fun n => ∫ ω, a ^ (‖U n ω - V ω‖ ^ ((3 : ℝ)/2)) ∂μ) atTop (𝓝 1) := by
  -- Choose one cutoff that works simultaneously for every threshold.
  obtain ⟨N, hN⟩ := eventually_atTop.1 htail
  have hshiftlim : ∀ᵐ ω ∂μ,
      Tendsto (fun n => U (n + N) ω) atTop (𝓝 (V ω)) := by
    filter_upwards [hlim] with ω hω
    exact hω.comp (tendsto_add_atTop_nat N)
  have hshifttail : ∀ n t, 0 < t →
      μ {ω | t < ‖U (n + N) ω‖} ≤
        ENNReal.ofReal (K * Real.exp (-b * t ^ ((3 : ℝ) / 2))) := by
    intro n t ht
    exact hN (n + N) (Nat.le_add_left N n) t ht
  -- Apply the accepted coupling step to the shifted sequence on the same space.
  obtain ⟨a, ha, hint, hconv⟩ :=
    tendsto_exp_compactNorm_sub_of_stretched_tail μ (fun n => U (n + N)) V
      (fun n => hU (n + N)) hV hshiftlim K b hK hb hshifttail
  refine ⟨a, ha, ?_, ?_⟩
  · -- Every index beyond the cutoff is a shifted index.
    apply eventually_atTop.2
    refine ⟨N, ?_⟩
    intro n hn
    simpa only [Nat.sub_add_cancel hn] using hint (n - N)
  · -- Removing a finite prefix does not change the expectation limit.
    exact (Filter.tendsto_add_atTop_iff_nat N).1 hconv

end PathLaws.DL
