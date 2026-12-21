/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.Holder

/-! Set integration on L² and the pointwise representative of an integral of L² sections. -/

@[expose] public section

open MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal NNReal

namespace GaussianAnalysis.GaussianSobolev

/-- Integration over a measurable set as a bounded linear map on `L²`; pinned ZH-E6 §7.5, proof of (15). -/
noncomputable def setIntegralL2 {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] {s : Set Ω} (hs : MeasurableSet s) :
    Lp E 2 P →L[ℝ] E :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).lpPairing P 2 2
    (indicatorConstLp 2 hs (measure_ne_top P _) (1 : ℝ))

/-- The `L²` set-integral map agrees with its Bochner integral, which is integrable; pinned ZH-E6 §7.5, proof of (15). -/
theorem setIntegralL2_apply {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] {s : Set Ω} (hs : MeasurableSet s)
    (u : Lp E 2 P) : IntegrableOn u s P ∧ setIntegralL2 P hs u = ∫ x in s, u x ∂P := by
  refine ⟨((Lp.memLp u).integrable (by norm_num)).integrableOn, ?_⟩
  rw [setIntegralL2, ContinuousLinearMap.lpPairing_eq_integral, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs)
    (hμs := measure_ne_top P _) (c := (1 : ℝ))] with x hx
  rw [ContinuousLinearMap.lsmul_apply, hx]
  by_cases hxs : x ∈ s <;> simp [Set.indicator, hxs]

/-- Fubini identifies a Bochner integral of `L²` sections with the pointwise integral; pinned ZH-E6 §7.5, proof of (15). -/
theorem coeFn_integral_L2_sections {T Ω E : Type*} [MeasurableSpace T]
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (ν : Measure T) [SFinite ν]
    (f : T → Ω → E) (hi : Integrable (fun z : T × Ω => f z.1 z.2) (ν.prod P))
    (u : T → Lp E 2 P) (hu : Integrable u ν)
    (he : ∀ᵐ t ∂ν, (u t : Ω → E) =ᵐ[P] f t) :
    (∀ᵐ s ∂P, Integrable (fun t => f t s) ν) ∧
      (↑(∫ t, u t ∂ν) : Ω → E) =ᵐ[P] fun s => ∫ t, f t s ∂ν := by
  refine ⟨hi.prod_left_ae, ?_⟩
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp (∫ t, u t ∂ν)).integrable (by norm_num)) hi.integral_prod_right
  intro s hs _
  rw [← (setIntegralL2_apply P hs _).2, ← (setIntegralL2 P hs).integral_comp_comm hu]
  have he' : (fun t => setIntegralL2 P hs (u t)) =ᵐ[ν] fun t => ∫ x in s, f t x ∂P := by
    filter_upwards [he] with t ht
    exact (setIntegralL2_apply P hs (u t)).2.trans (integral_congr_ae (ae_restrict_of_ae ht))
  rw [integral_congr_ae he']
  have hsi : Integrable (fun z : T × Ω => f z.1 z.2) (ν.prod (P.restrict s)) := by
    rw [← Measure.restrict_univ (μ := ν), Measure.prod_restrict]
    exact hi.restrict
  exact integral_integral_swap hsi

end GaussianAnalysis.GaussianSobolev
