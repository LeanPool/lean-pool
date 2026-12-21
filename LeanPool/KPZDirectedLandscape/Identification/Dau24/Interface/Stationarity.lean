/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Interface.Window
public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Interface.ALE
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonPrefixWeakLimit

/-! # DAU-STAT: window shift of the top line, and U7m on every window

Dau24 (8) (dau 494–500) and Remark 1.2 (dau 132–136): `A(x) + x²` is stationary, hence for the
parabolic Airy₂ process `A` and every `a`,

`A(a + ·) - A(a) =d A(·) - A(0) - 2a·`   on `[0, ℓ]`.

This is `map_airyIncrementWindow_shift`, from the package's path-level shift symmetry
`actual_top_rows_time_symmetries` (`f(t) ↦ f(t - z) - 2zt + z²`). As a consequence U7m on the
window `[0, ℓ]` gives U7m on every window `[a, a + ℓ]`, with the drift law shifted by `-2a`
(`u7mWindowStatement_of_u7mStatement`). -/

public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace KPZIdentification.Dau24.Interface

open PathLaws PathLaws.DL PathLaws.DL.Draft PathLaws.BrownianBridgeGibbs

/-- The drift paths are additive in the drift. -/
theorem u7mDrift_sub (ℓ : ℝ≥0) (σ τ : ℝ) :
    u7mDrift ℓ σ - u7mDrift ℓ τ = u7mDrift ℓ (σ - τ) := by
  ext u
  simp only [ContinuousMap.sub_apply, u7mDrift, ContinuousMap.coe_mk]
  ring

/-- **DAU-STAT.** For a parabolic Airy line ensemble, `A(a + ·) - A(a)` on `[0, ℓ]` has the law
of `A(·) - A(0) - 2a·`. -/
theorem map_airyIncrementWindow_shift {P : ProbabilityMeasure LineEnsemble}
    (hP : IsParabolicAiryLineEnsembleLaw P) (ℓ : ℝ≥0) (a : ℝ) :
    (P : Measure LineEnsemble).map (airyIncrementWindow ℓ a) =
      (P : Measure LineEnsemble).map (fun L => airyIncrementWindow ℓ 0 L - u7mDrift ℓ (2 * a)) := by
  obtain ⟨-, -, -, -, hrect⟩ := ale_package_hyps hP
  have hsym := (actual_top_rows_time_symmetries P 0 (fun d r N y hy rank hN =>
    hrect d r N y hy rank hN)).2 (-a)
  -- The top-row projection and the two window readouts.
  let proj : LineEnsemble → RowProfiles 0 := fun f i => f i.val
  have hproj : Measurable proj := (continuous_pi fun i => continuous_apply i.val).measurable
  let T : RowProfiles 0 → RowProfiles 0 := fun f i =>
    (f i).comp ⟨fun t => t - -a, continuous_id.sub continuous_const⟩ +
      ⟨fun t => -2 * -a * t + (-a) ^ 2, by fun_prop⟩
  let R0 : RowProfiles 0 → C(Icc (0 : ℝ) (ℓ : ℝ), ℝ) := fun f =>
    ⟨fun u => f 0 (0 + u.1) - f 0 0, by fun_prop⟩
  let Ra : RowProfiles 0 → C(Icc (0 : ℝ) (ℓ : ℝ), ℝ) := fun f =>
    ⟨fun u => f 0 (a + u.1) - f 0 a, by fun_prop⟩
  have hR0 : Measurable R0 := ContinuousMap.measurable_iff_eval.mpr fun u =>
    ((continuous_eval_const _).measurable.comp (measurable_pi_apply 0)).sub
      ((continuous_eval_const _).measurable.comp (measurable_pi_apply 0))
  have hRa : Measurable Ra := ContinuousMap.measurable_iff_eval.mpr fun u =>
    ((continuous_eval_const _).measurable.comp (measurable_pi_apply 0)).sub
      ((continuous_eval_const _).measurable.comp (measurable_pi_apply 0))
  have hT : Measurable T := by
    have hc : Continuous T := continuous_pi fun i =>
      ((ContinuousMap.continuous_precomp _).comp (continuous_apply i)).add continuous_const
    exact hc.measurable
  -- `R0 ∘ T = Ra + drift(2a)` pathwise.
  have hRT : R0 ∘ T = fun f => Ra f + u7mDrift ℓ (2 * a) := by
    funext f
    ext u
    simp only [Function.comp_apply, R0, Ra, T, u7mDrift, ContinuousMap.add_apply,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    ring_nf
  have hS : ((P : Measure LineEnsemble).map proj).map T = (P : Measure LineEnsemble).map proj := by
    have h := hsym
    simp only [ProbabilityMeasure.toMeasure_map] at h
    exact h
  have h0 : (P : Measure LineEnsemble).map (airyIncrementWindow ℓ 0) =
      ((P : Measure LineEnsemble).map proj).map R0 := by
    rw [Measure.map_map hR0 hproj]
    rfl
  have ha : (P : Measure LineEnsemble).map (airyIncrementWindow ℓ a) =
      ((P : Measure LineEnsemble).map proj).map Ra := by
    rw [Measure.map_map hRa hproj]
    rfl
  -- Transport: `law(R0) = law(R0 ∘ T) = law(Ra + drift)`, then subtract the drift.
  have hlaw : (P : Measure LineEnsemble).map (airyIncrementWindow ℓ 0) =
      ((P : Measure LineEnsemble).map (airyIncrementWindow ℓ a)).map
        (fun g => g + u7mDrift ℓ (2 * a)) := by
    rw [h0, ← hS, Measure.map_map hR0 hT, hRT, ha,
      Measure.map_map (measurable_add_const _) hRa]
    rfl
  have hsub : Measurable fun g : C(Icc (0 : ℝ) (ℓ : ℝ), ℝ) => g - u7mDrift ℓ (2 * a) :=
    measurable_sub_const _
  rw [show (fun L => airyIncrementWindow ℓ 0 L - u7mDrift ℓ (2 * a)) =
      (fun g => g - u7mDrift ℓ (2 * a)) ∘ airyIncrementWindow ℓ 0 from rfl,
    ← Measure.map_map hsub (measurable_airyIncrementWindow ℓ 0), hlaw,
    Measure.map_map hsub (measurable_add_const _)]
  conv_rhs => rw [show ((fun g : C(Icc (0 : ℝ) (ℓ : ℝ), ℝ) => g - u7mDrift ℓ (2 * a)) ∘
      fun g => g + u7mDrift ℓ (2 * a)) = id from funext fun g => add_sub_cancel_right _ _]
  rw [Measure.map_id]

/-- Shifting the drift: the law of `W + σ·` evaluated on `U - τ·` is that of `W + (σ - τ)·`. -/
theorem driftedWienerWindowLaw_preimage_sub (ℓ : ℝ≥0) (σ τ : ℝ)
    {U : Set C(Icc (0 : ℝ) (ℓ : ℝ), ℝ)} (hU : MeasurableSet U) :
    driftedWienerWindowLaw ℓ σ ((fun g => g - u7mDrift ℓ τ) ⁻¹' U) =
      driftedWienerWindowLaw ℓ (σ - τ) U := by
  have hsub : Measurable fun g : C(Icc (0 : ℝ) (ℓ : ℝ), ℝ) => g - u7mDrift ℓ τ :=
    measurable_id.sub_const _
  simp only [driftedWienerWindowLaw]
  rw [Measure.map_apply (measurable_driftedWienerPath ℓ σ) (hsub hU),
    Measure.map_apply (measurable_driftedWienerPath ℓ (σ - τ)) hU]
  congr 1
  ext w
  simp only [mem_preimage, add_sub_assoc, u7mDrift_sub]

/-- **U7m on every window.** `U7mStatement` implies `U7mWindowStatement`, with the drift law
`ρ` shifted by `-2a` and the constants adjusted by `e^{2c|a|}`. -/
theorem u7mWindowStatement_of_u7mStatement (h : U7mStatement) : U7mWindowStatement := by
  intro P hP ℓ hℓ a
  obtain ⟨C, c, hC, hc, ρ, hρ, htail, hdom⟩ := h P hP ℓ hℓ
  let ρa : Measure ℝ := ρ.map (fun σ => σ - 2 * a)
  have hm : Measurable fun σ : ℝ => σ - 2 * a := measurable_id.sub_const _
  have hρa : IsProbabilityMeasure ρa := by simp only [ρa]; infer_instance
  let C' : ℝ := max C 1 * Real.exp (c * (2 * |a|))
  have hC1 : 1 ≤ Real.exp (c * (2 * |a|)) := Real.one_le_exp (by positivity)
  have hCC' : C ≤ C' := (le_max_left C 1).trans (le_mul_of_one_le_right (by positivity) hC1)
  refine ⟨C', c, by positivity, hc, ρa, hρa, ?_, ?_⟩
  · intro u hu
    have hset : MeasurableSet {σ : ℝ | u < |σ|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    rw [Measure.map_apply hm hset]
    by_cases hua : 2 * |a| ≤ u
    · -- `|σ - 2a| > u` forces `|σ| > u - 2|a|`.
      have hsub : (fun σ => σ - 2 * a) ⁻¹' {σ : ℝ | u < |σ|} ⊆ {σ : ℝ | u - 2 * |a| < |σ|} := by
        intro σ hσ
        simp only [mem_preimage, mem_ofPred_eq] at hσ ⊢
        have h1 := abs_sub σ (2 * a)
        rw [abs_mul, abs_two] at h1
        linarith
      refine (measure_mono hsub).trans ((htail _ (by linarith)).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      have he : Real.exp (-(c * (u - 2 * |a|))) = Real.exp (c * (2 * |a|)) *
          Real.exp (-(c * u)) := by
        rw [← Real.exp_add]; ring_nf
      rw [he, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le) (Real.exp_pos _).le
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have he : 1 ≤ Real.exp (c * (2 * |a|)) * Real.exp (-(c * u)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      calc (1 : ℝ) ≤ Real.exp (c * (2 * |a|)) * Real.exp (-(c * u)) := he
        _ ≤ max C 1 * Real.exp (c * (2 * |a|)) * Real.exp (-(c * u)) := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (by positivity) (le_max_right C 1)
  · intro U hU
    have hsub : Measurable fun g : C(Icc (0 : ℝ) (ℓ : ℝ), ℝ) => g - u7mDrift ℓ (2 * a) :=
      measurable_id.sub_const _
    rw [map_airyIncrementWindow_shift hP ℓ a,
      show (fun L => airyIncrementWindow ℓ 0 L - u7mDrift ℓ (2 * a)) =
        (fun g => g - u7mDrift ℓ (2 * a)) ∘ airyIncrementWindow ℓ 0 from rfl,
      ← Measure.map_map hsub (measurable_airyIncrementWindow ℓ 0),
      Measure.map_apply hsub hU]
    refine (hdom _ (hsub hU)).trans ?_
    rw [lintegral_map (measurable_driftedWienerWindowLaw_apply ℓ hU) hm]
    simp_rw [driftedWienerWindowLaw_preimage_sub ℓ _ _ hU]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hCC') _

end KPZIdentification.Dau24.Interface

end
