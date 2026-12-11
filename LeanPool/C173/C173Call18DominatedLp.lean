/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Dominated strong Lp limits for native path likelihoods -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace C173.Call18

variable {Ω I E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {l : Filter I} [l.IsCountablyGenerated]

/-- Dominated convergence in a finite exponent, directly from an integrable
bound on the exponentiated error. Covers squared root-jet differences
and the corresponding normalized strong derivative remainders. -/
theorem tendsto_eLpNorm_zero_of_dominated_error {p : ℝ≥0∞}
    (hp : p ≠ 0) (hp' : p ≠ ∞) {f : I → Ω → E}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (H : Ω → ℝ≥0∞)
    (hH : (∫⁻ x, H x ∂μ) ≠ ∞)
    (hbound : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x‖ₑ ^ p.toReal ≤ H x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (f i) p μ) l (𝓝 0) := by
  have hpp : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hm : ∀ᶠ i in l, AEMeasurable (fun x ↦ ‖f i x‖ₑ ^ p.toReal) μ :=
    Eventually.of_forall fun i ↦
      ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (hf i).eNorm
  have hz : ∀ᵐ x ∂μ, Tendsto (fun i ↦ ‖f i x‖ₑ ^ p.toReal) l (𝓝 0) := by
    filter_upwards [hlim] with x hx
    have hcont : Continuous (fun a : ℝ≥0∞ ↦ a ^ p.toReal) := ENNReal.continuous_rpow_const
    have ht := hcont.continuousAt.tendsto.comp hx.eNorm
    change Tendsto (fun i ↦ ‖f i x‖ₑ ^ p.toReal) l (𝓝 (‖(0 : E)‖ₑ ^ p.toReal)) at ht
    simpa only [eNorm_zero, ENNReal.zero_rpow_of_pos hpp] using ht
  have hI : Tendsto (fun i ↦ ∫⁻ x, ‖f i x‖ₑ ^ p.toReal ∂μ) l (𝓝 0) := by
    simpa only [lintegral_zero] using
      tendsto_lintegral_filter_of_dominated_convergence' H hm hbound hH hz
  have hcont : Continuous (fun a : ℝ≥0∞ ↦ a ^ (1 / p.toReal)) := ENNReal.continuous_rpow_const
  have hEq : (fun i ↦ eLpNorm (f i) p μ) =
      (fun i ↦ (∫⁻ x, ‖f i x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)) := by
    funext i
    exact eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp' (hf i)
  rw [hEq]
  have hPower := hcont.continuousAt.tendsto.comp hI
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpp)] using hPower

/-- Lift a measurable family to Lp and use the dominated bound on its
error to obtain genuine strong continuity/directional convergence. -/
theorem tendsto_toLp_of_dominated_error {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp' : p ≠ ∞) {f : I → Ω → E} {f₀ : Ω → E}
    (hf : ∀ i, MemLp (f i) p μ) (hf₀ : MemLp f₀ p μ) (H : Ω → ℝ≥0∞)
    (hH : (∫⁻ x, H x ∂μ) ≠ ∞)
    (hbound : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x - f₀ x‖ₑ ^ p.toReal ≤ H x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (f₀ x))) :
    Tendsto (fun i ↦ (hf i).toLp (f i)) l (𝓝 (hf₀.toLp f₀)) := by
  have hp : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f₀ hf₀]
  apply tendsto_eLpNorm_zero_of_dominated_error hp hp'
    (fun i ↦ ((hf i).sub hf₀).aestronglyMeasurable) H hH hbound
  filter_upwards [hlim] with x hx
  have ht : Tendsto (fun _ : I ↦ f₀ x) l (𝓝 (f₀ x)) := tendsto_const_nhds
  simpa only [Pi.sub_apply, sub_self] using hx.sub ht

end C173.Call18
