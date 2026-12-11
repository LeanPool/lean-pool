/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileStaticRank
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! # Testing the actual native initial signed score against bounded readout probes -/
@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal BigOperators ProbabilityTheory

namespace C173.Call47
open StaticEq30 RootDensity
open Call38 (PairGraph Site pairStiffness)

/-- Expectation of a bounded scalar readout probe times the physical
centered power insertion is exactly the tested native conditional score. -/
theorem nativeInitialConditionalScore_tested (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (d : ℕ)
    (ψ : ℝ → ℝ) (hψ : Measurable ψ) {C : ℝ} (hC : ∀ y, ‖ψ y‖ ≤ C) :
    let Q := initialReference G α κ T
    let A (x : Site → ℝ) := ∑ i, (x i) ^ d
    (∫ x, ψ (initialBright x) * ((∫ z, A z ∂Q)-A x) ∂Q) =
      ∫ y, ψ y * nativeInitialConditionalScore G α κ T d y ∂observedReference G α κ T := by
  let Q := initialReference G α κ T
  let : IsProbabilityMeasure Q := initial_reference_isProbability G hα hκ hT
  let B : (Site → ℝ) → ℝ := initialBright
  have hB : Measurable B := by unfold B initialBright; fun_prop
  let O := Q.map B
  let : IsProbabilityMeasure O := (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2
    inferInstance
  let η := condDistrib id B Q
  let A (x : Site → ℝ) := ∑ i, (x i) ^ d
  let c := ∫ x, A x ∂Q
  let J (z : ℝ × (Site → ℝ)) := ψ z.1 * (c-A z.2)
  let P (x : Site → ℝ) := (B x, x)
  have hA : Measurable A := by unfold A; fun_prop
  have hJ : Measurable J := (hψ.comp measurable_fst).mul (measurable_const.sub (hA.comp
    measurable_snd))
  have hP : Measurable P := hB.prodMk measurable_id
  have hη : η =ᵐ[O] scalarKernel G α κ T := scalarKernel_condDistrib G hα hκ hT
  have hM : O ⊗ₘ η = Q.map P := compProd_map_condDistrib (μ := Q) hB.aemeasurable aemeasurable_id
  have hAi : Integrable A Q := nativeInitialPowerSum_integrable G hα hκ hT d
  have hJi : Integrable J (O ⊗ₘ η) := by
    rw [hM]
    apply (integrable_map_measure hJ.aestronglyMeasurable hP.aemeasurable).2
    exact ((integrable_const c).sub hAi).bdd_mul (hψ.comp hB).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hC (B x))
  have hAi' : Integrable (fun z : ℝ × (Site → ℝ) ↦ A z.2) (O ⊗ₘ η) := by
    rw [hM]
    exact (integrable_map_measure (hA.comp measurable_snd).aestronglyMeasurable
      hP.aemeasurable).2 hAi
  have hCond : ∀ᵐ y ∂O, Integrable A (η y) := (Measure.integrable_compProd_iff hAi'.1).1 hAi' |>.1
  change (∫ x, J (P x) ∂Q) = ∫ y, ψ y * nativeInitialConditionalScore G α κ T d y ∂O
  rw [← integral_map hP.aemeasurable hJ.aestronglyMeasurable, ← hM, Measure.integral_compProd hJi]
  apply integral_congr_ae
  filter_upwards [hCond, hη] with y hy hy'
  have hInner : (∫ b, J (y, b) ∂η y) = ψ y * (c-∫ x, A x ∂η y) := by
    change (∫ b, ψ y * (c-A b) ∂η y) = _
    rw [integral_const_mul, integral_sub (integrable_const c) hy]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact hInner.trans (by rw [hy']; rfl)

/-- Bounded measurable tests suffice to certify independence of the two
actual initial scores. This avoids requiring a differentiability theorem
for unbounded Hermite observables along the path. -/
theorem nativeInitialConditionalScores_tests_separate (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (b₂ b₄ : ℝ)
    (h : ∀ (ψ : ℝ → ℝ), Measurable ψ → (∀ y, ‖ψ y‖ ≤ 1) →
      b₂ * (∫ y, ψ y * nativeInitialConditionalScore G α κ T 2 y ∂observedReference G α κ T) +
        b₄ * (∫ y, ψ y * nativeInitialConditionalScore G α κ T 4 y ∂observedReference G α κ
          T) = 0) :
    b₂ = 0 ∧ b₄ = 0 := by
  let O := observedReference G α κ T
  let S₂ := nativeInitialConditionalScore G α κ T 2
  let S₄ := nativeInitialConditionalScore G α κ T 4
  let Z (y : ℝ) := b₂ * S₂ y + b₄ * S₄ y
  have hI₂ : Integrable S₂ O := nativeInitialConditionalScore_integrable G hα hκ hT 2
  have hI₄ : Integrable S₄ O := nativeInitialConditionalScore_integrable G hα hκ hT 4
  have hI : Integrable Z O := (hI₂.const_mul b₂).add (hI₄.const_mul b₄)
  apply nativeInitialConditionalScores_independent G hα hκ hT b₂ b₄
  apply hI.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro s hs _
  let ψ := s.indicator (fun _ : ℝ ↦ (1 : ℝ))
  have hm : Measurable ψ := measurable_const.indicator hs
  have hψ (y : ℝ) : ‖ψ y‖ ≤ 1 := by
    classical
    by_cases hy : y ∈ s
    · simp [ψ, Set.indicator_of_mem hy]
    · simp [ψ, Set.indicator_of_notMem hy]
  have hInt (S : ℝ → ℝ) : (∫ y, ψ y * S y ∂O) = ∫ y in s, S y ∂O := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    exact Eventually.of_forall fun y ↦ by
      classical
      by_cases hy : y ∈ s
      · simp [ψ, Set.indicator_of_mem hy]
      · simp [ψ, Set.indicator_of_notMem hy]
  have he := h ψ hm hψ
  change b₂ * (∫ y, ψ y * S₂ y ∂O) + b₄ * (∫ y, ψ y * S₄ y ∂O) = 0 at he
  rw [hInt, hInt] at he
  change (∫ y in s, b₂ * S₂ y + b₄ * S₄ y ∂O) = 0
  rw [integral_add (hI₂.const_mul b₂).restrict (hI₄.const_mul b₄).restrict,
    integral_const_mul, integral_const_mul]
  exact he

end C173.Call47
