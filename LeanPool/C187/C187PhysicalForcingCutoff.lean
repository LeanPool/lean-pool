/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalCutoffResidual
public import LeanPool.C187.C187ReducedFormBilinData

/-! The exact singular pair forcing is a form-dual norm limit of L² forcings. -/

@[expose] public section

open Filter MeasureTheory InnerProductSpace Set
open scoped Topology InnerProductSpace

namespace C187.PassB

private theorem tendsto_dual_of_eventual_unit_bound {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : StrongDual ℝ Y} {F : ℕ → StrongDual ℝ Y}
    (h : ∀ a > (0 : ℝ), ∀ᶠ n in atTop, ∀ y : Y, ‖y‖ ≤ 1 → |(F n - f) y| < a) :
    Tendsto F atTop (𝓝 f) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (norm_nonneg (F n - f)), ?_⟩
  intro a ha
  have hHalf : 0 < a / 2 := by positivity
  filter_upwards [h (a / 2) hHalf] with n hn
  have hn' : ‖F n - f‖ ≤ a / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hHalf.le
    intro y hy
    exact (hn y hy.le).le
  exact hn'.trans_lt (by linarith)

private theorem exists_forcing_cutoff_from_unit_bound {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E →L[ℝ] Lp ℝ 2 μ) (u : Lp ℝ 2 μ) {V : α → ℝ} (hV : Measurable V)
    (f : StrongDual ℝ E) (hf : ∀ y, f y = ∫ q, V q * u q * J y q ∂μ)
    (hInt : ∀ y, Integrable (fun q => V q * u q * J y q) μ)
    (hResidual : ∀ a > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ y, ‖y‖ ≤ 1 →
      |∫ q in {q | (n : ℝ) < |V q|}, V q * u q * J y q ∂μ| < a) :
    ∃ F : ℕ → Lp ℝ 2 μ,
      (∀ n, (F n : α → ℝ) =ᵐ[μ] fun q => if |V q| ≤ (n : ℝ) then V q * u q else 0) ∧
      Tendsto (fun n => (toDual ℝ (Lp ℝ 2 μ) (F n)).comp J) atTop (𝓝 f) := by
  let tail (n : ℕ) : Set α := {q | (n : ℝ) < |V q|}
  have hTail (n : ℕ) : MeasurableSet (tail n) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hV)
  let G (n : ℕ) : α → ℝ := (tail n)ᶜ.indicator fun q => V q * u q
  have hG (n : ℕ) : MemLp (G n) 2 μ := by
    refine MemLp.of_le_mul (c := (n : ℝ)) (Lp.memLp u)
      ((hV.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)).indicator (hTail n).compl) ?_
    apply ae_of_all
    intro q
    dsimp only [G]
    by_cases hq : q ∈ tail n
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hq), norm_zero]
      positivity
    · rw [indicator_of_mem (show q ∈ (tail n)ᶜ from hq), norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt hq) (norm_nonneg _)
  let F (n : ℕ) := (hG n).toLp (G n)
  refine ⟨F, ?_, ?_⟩
  · intro n
    refine ((hG n).coeFn_toLp).trans (ae_of_all μ fun q => ?_)
    dsimp only [G]
    by_cases hq : q ∈ tail n
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hq), ite_eq_right (not_le.mpr hq)]
    · rw [indicator_of_mem (show q ∈ (tail n)ᶜ from hq), ite_eq_left (le_of_not_gt hq)]
  have hTest (n : ℕ) (y : E) : ((toDual ℝ (Lp ℝ 2 μ) (F n)).comp J - f) y =
      -(∫ q in tail n, V q * u q * J y q ∂μ) := by
    have hApprox : ⟪F n, J y⟫_ℝ = ∫ q in (tail n)ᶜ, V q * u q * J y q ∂μ := by
      rw [L2.inner_def, ← integral_indicator (hTail n).compl]
      apply integral_congr_ae
      filter_upwards [(hG n).coeFn_toLp] with q hq
      rw [Real.inner_apply, hq]
      by_cases hqt : q ∈ tail n
      · simp [G, notMem_compl_iff.mpr hqt]
      · simp [G, hqt]
    change ⟪F n, J y⟫_ℝ - f y = _
    refine (congrArg₂ (· - ·) hApprox (hf y)).trans ?_
    have hCompl : (∫ q in (tail n)ᶜ, V q * u q * J y q ∂μ) =
        (∫ q, V q * u q * J y q ∂μ) - ∫ q in tail n, V q * u q * J y q ∂μ :=
      setIntegral_compl (hTail n) (hInt y)
    refine (congrArg (· - (∫ q, V q * u q * J y q ∂μ)) hCompl).trans ?_
    ring
  let dualN (n : ℕ) : StrongDual ℝ E := (toDual ℝ (Lp ℝ 2 μ) (F n)).comp J
  have hUnit (a : ℝ) (ha : 0 < a) : ∀ᶠ n in atTop,
      ∀ y : E, ‖y‖ ≤ 1 → |(dualN n - f) y| < a := by
    filter_upwards [hResidual a ha] with n hn
    intro y hy
    have hAbs : |(dualN n - f) y| = |∫ q in tail n, V q * u q * J y q ∂μ| :=
      (congrArg abs (hTest n y)).trans (abs_neg _)
    exact hAbs.trans_lt (hn y hy)
  exact tendsto_dual_of_eventual_unit_bound (Y := E) (f := f) (F := dualN) hUnit

variable {N M : ℕ} {ωx ωy : ℝ}
local notation "State" => ConfigurationL2 N M
local notation "Graph" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy

attribute [local irreducible] configurationPairWeight oscillatorHilbertState in
/-- Bounded magnitude cutoffs of the complete signed pair field times the fixed state
converge in the oscillator form dual. The original forcing need not be square-integrable. -/
theorem exists_physical_forcing_cutoff {w : KatoPlane → ℝ} (hw : Measurable w)
    (hRel : PhysicalRelativePairBound N M w) (x : Graph) (f : StrongDual ℝ Graph)
    (hf : ∀ y : Graph, f y = physicalPairFormValue w (J x) (J y)) :
    ∃ F : ℕ → State,
      (∀ n, (F n : Configuration N M → ℝ) =ᵐ[volume] fun q =>
        if |configurationPairWeight w q| ≤ (n : ℝ) then configurationPairWeight w q * J x q
            else 0) ∧
      Tendsto (fun n => (toDual ℝ State (F n)).comp J) atTop (𝓝 f) := by
  let V := configurationPairWeight (N := N) (M := M) w
  have hV : Measurable V := measurable_configurationPairWeight hw
  have hInt (y : Graph) : Integrable (fun q => V q * J x q * J y q) :=
    (oscillatorHilbertState_mem_formDomain hRel x).2.2.1.integrable_mul
      (oscillatorHilbertState_mem_formDomain hRel y).2.2.1 hV.aemeasurable
      (Lp.memLp (J x)) (Lp.memLp (J y))
  exact exists_forcing_cutoff_from_unit_bound J (J x) hV f hf hInt
    (fun _ ha => physicalCutoff_residual_graphUnit hw hRel x ha)

end C187.PassB
