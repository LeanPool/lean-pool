/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.BoundedPositiveExitGeometry

/-! # Positive-exit C.5 with the actual slow entrance and trace on its annulus -/

@[expose] public section

noncomputable section
open Matrix Filter Set Finset
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.BoundedPositiveExit
open C153.BoundedLostMass C153.BoundedPhysical C153.FiniteSampleCH C153.ThreeStateC1
open C153.RegularFastSlow C153.RegularTwoState C153.AnnularLogLift

private theorem divide_from_scaled (f D : ℕ → ℂ) (d : ℕ → ℝ) (F₀ D₀ : ℂ)
    (hD₀ : D₀ ≠ 0) (hd : ∀ᶠ k in atTop, d k ≠ 0)
    (hD : Tendsto (fun k => D k / (d k : ℂ)) atTop (𝓝 D₀))
    (hf : Tendsto (fun k => f k / (d k : ℂ)) atTop (𝓝 F₀)) :
    Tendsto (fun k => f k / D k) atTop (𝓝 (F₀/D₀)) := by
  apply (hf.div hD hD₀).congr'
  filter_upwards [hd] with k hk
  exact div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hk) _ _

/-- With a>0 the actual normalized limits hold throughout the explicit
nonvanishing annulus, including the base point. -/
theorem positive_exit_chart_of_limits (m : ℕ → PhysicalThree) (M : PhysicalThree)
    (hcols : ColumnLimits m M)
    (hscale : Tendsto (fun k => diagonalRate (m k) 0) atTop atTop)
    (ha : 0 < fastExit M) (z : ℂ) (hz : z ∈ annulus (radius M)) :
    PointwiseChart m z (physicalChartC M z) (physicalChartU M z) 0 := by
  have hdM := mixed_limit_diagonal_one m M hcols hscale
  let d := fun k => diagonalRate (m k) 0
  let D := fun k => actualD (m k) z
  have hD : Tendsto (fun k => D k / (d k : ℂ)) atTop (𝓝 (actualD M z)) :=
    actualD_ratio_limit m M hcols z
  have hDpos := (half_pos ha).trans_le (positiveExit_D_re_lower M ha hdM z hz)
  have hD₀ := positiveExit_D_ne_zero M ha hdM z hz
  have hdi : Tendsto (fun k => (d k : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero, d] using
      (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp hscale)
  have hdn : ∀ᶠ k in atTop, d k ≠ 0 :=
    (tendsto_atTop.1 hscale 1).mono fun _ h => ne_of_gt ((by norm_num : (0 : ℝ) < 1).trans_le h)
  have hU : Tendsto (fun k => physicalChartU (m k) z) atTop (𝓝 (physicalChartU M z)) := by
    apply tendsto_pi_nhds.2
    intro i
    have hraw : Tendsto (fun k => actualU (m k) z i / (d k : ℂ)) atTop (𝓝 (actualU M z i)) := by
      have h := hcols z i.succ 0
      change Tendsto (fun k => actualU (m k) z i / (columnScale (m k) 0 : ℂ)) atTop
        (𝓝 (actualU M z i)) at h
      simpa [columnScale, d] using h
    exact divide_from_scaled (fun k => actualU (m k) z i) D d _ _ hD₀ hdn hD hraw
  have hV : Tendsto (fun k => physicalChartV (m k) z) atTop (𝓝 (0 : Vec)) := by
    apply tendsto_pi_nhds.2
    intro i
    have hraw : Tendsto (fun k => actualV (m k) z i / (d k : ℂ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using (actualV_component_limit m M hcols z i).mul hdi
    have h := divide_from_scaled (fun k => actualV (m k) z i) D d _ _ hD₀ hdn hD hraw
    simpa only [physicalChartV, normalized, D, Pi.zero_apply, zero_div] using h
  have hC : Tendsto (fun k => physicalChartC (m k) z) atTop (𝓝 (physicalChartC M z)) := by
    apply tendsto_pi_nhds.2
    intro i
    apply tendsto_pi_nhds.2
    intro j
    have hUi : Tendsto (fun k => physicalChartU (m k) z i) atTop (𝓝 (physicalChartU M z i)) :=
      tendsto_pi_nhds.1 hU i
    simpa only [physicalChartC_as_outer, Matrix.add_apply, vecMulVec_apply] using
      (actualE_component_limit m M hcols z i j).add
        (hUi.mul (actualV_component_limit m M hcols z j))
  have hE₀ : Tendsto (fun k => actualE (m k) z 0 0 / (d k : ℂ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (actualE_component_limit m M hcols z 0 0).mul hdi
  have hE₁ : Tendsto (fun k => actualE (m k) z 1 1 / (d k : ℂ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (actualE_component_limit m M hcols z 1 1).mul hdi
  have hTr : Tendsto (fun k => ((m k).tilted z).trace / (d k : ℂ)) atTop (𝓝 (-(actualD M z))) := by
    have h := (hD.neg.add hE₀).add hE₁
    simp only [add_zero] at h
    apply h.congr
    intro k
    rw [actual_trace_split]
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, add_assoc, add_div, neg_div, D]
  have hTr' : Tendsto (fun k => ((m k).tilted z).trace.re / d k) atTop (𝓝 (-(actualD M z).re)) := by
    simpa only [Function.comp_def, Complex.div_ofReal_re, Complex.neg_re] using
      (Complex.continuous_re.tendsto _).comp hTr
  exact ⟨⟨actualD M z,hD₀,hD⟩,⟨-(actualD M z).re,neg_lt_zero.mpr hDpos,hTr'⟩,hU,hV,hC⟩

private theorem positiveExit_chartMetric (M : PhysicalThree) (z : ℂ) :
    chartMetric (physicalChartU M) zeroChart z = (1 : Mat) := by
  ext i j
  simp [chartMetric, zeroChart, metric]

/-- The positive-exit bona fide physical samples give exact normalization
at 1, then the same C.2/C.4 contradiction, with no substituted entrance. -/
theorem positive_exit_impossible_of_columns (m : ℕ → PhysicalThree) (M : PhysicalThree)
    (hcols : ColumnLimits m M)
    (hprep : ∀ j, Tendsto (fun k => ((m k).preparation j : ℂ)) atTop (𝓝 (M.preparation j : ℂ)))
    (hscale : Tendsto (fun k => diagonalRate (m k) 0) atTop atTop)
    (ha : 0 < fastExit M)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (r : ℝ) (hr : 0 < r) (hpar : ∀ k, ((m k).endpoint (-1) 1).re ≤ -r)
    (hdef : ∀ k z, ‖z‖ = 1 → sampleDefect (m k) z ≤ δ k) : False := by
  let U := physicalChartU M
  let C₀ := physicalChartC M
  let p₁ : ℂ := (M.preparation 0 : ℂ)
  let pS := slowPreparation M
  have hρ := radius_pos M ha
  have hd := mixed_limit_diagonal_one m M hcols hscale
  have hU (i : Fin 2) : AnalyticOnNhd ℂ (fun z => U z i) (annulus (radius M)) :=
    fun z hz => posU_analyticAt M z (nonzero_on_annulus hz) (positiveExit_D_ne_zero M ha hd z hz) i
  have hV (i : Fin 2) : AnalyticOnNhd ℂ (fun z => zeroChart z i) (annulus (radius M)) :=
    fun _ _ => analyticAt_const
  have hC (i j : Fin 2) : AnalyticOnNhd ℂ (fun z => C₀ z i j) (annulus (radius M)) :=
    fun z hz => posC_analyticAt M z (nonzero_on_annulus hz)
      (positiveExit_D_ne_zero M ha hd z hz) i j
  have hT (z : ℂ) (_ : z ∈ annulus (radius M)) : (chartMetric U zeroChart z).det ≠ 0 := by
    simp [U, positiveExit_chartMetric]
  have hchart (z : ℂ) (hz : z ∈ annulus (radius M)) :
      PointwiseChart m z (C₀ z) (U z) (zeroChart z) :=
    positive_exit_chart_of_limits m M hcols hscale ha z hz
  have hπS : Tendsto (fun k (i : Fin 2) => ((m k).preparation i.succ : ℂ)) atTop (𝓝 pS) :=
    tendsto_pi_nhds.2 fun i => hprep i.succ
  have h₁ := one_mem_annulus hρ
  have hlim := regularSample_limit_C5 m C₀ U zeroChart 1 p₁ pS 1 (by norm_num)
    hscale (hchart 1 h₁) (hT 1 h₁) (hprep 0) hπS
  have hread := physical_regular_limit_at_one m _ hlim
  have hp : 0 ≤ (schurEndpoint (chartMetric U zeroChart) C₀ U zeroChart p₁ pS 1 1).re := by
    rw [hread]
    simp
  exact physical_regular_chart_obstruction hρ m C₀ U zeroChart p₁ pS hscale hU hV hC hT
    (fun z hz _ => hchart z (circle_mem_annulus hρ hz)) (hprep 0) hπS δ hδ r hr hpar hdef hp

/-- Complete bounded-d₂ alternative (after relabeling) in the original
unbounded d₁ branch. The normalized escape subsequence and its sign
split are results, not hypotheses. The unbounded-d₂ branch is separate. -/
theorem unbounded_d1_bounded_d2_impossible (B : ℝ) (m : ℕ → PhysicalThree)
    (hbounded : ∀ k, diagonalRate (m k) 1 ≤ B)
    (horder : ∀ k, diagonalRate (m k) 2 ≤ diagonalRate (m k) 1)
    (hscale : Tendsto (fun k => diagonalRate (m k) 0) atTop atTop)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (r : ℝ) (hr : 0 < r) (hpar : ∀ k, ((m k).endpoint (-1) 1).re ≤ -r)
    (hdef : ∀ k z, ‖z‖ = 1 → sampleDefect (m k) z ≤ δ k) : False := by
  let B' := max 1 B
  have hB : 1 ≤ B' := le_max_left _ _
  have hs (k : ℕ) (j : Fin 3) (hj : j ≠ 0) : diagonalRate (m k) j ≤ B' := by
    fin_cases j
    · exact (hj rfl).elim
    · exact (hbounded k).trans (le_max_right _ _)
    · exact ((horder k).trans (hbounded k)).trans (le_max_right _ _)
  obtain ⟨M,f,hf,hcols,hprep⟩ := mixed_physical_subsequence B' hB m hs
  have hscale' : Tendsto (fun k => diagonalRate (m (f k)) 0) atTop atTop :=
    hscale.comp hf.tendsto_atTop
  rcases eq_or_lt_of_le (fastExit_nonneg M) with hzero | hpos
  · have hl := fastExit_ratio_limit (m ∘ f) M hcols
    rw [← hzero] at hl
    exact bounded_d2_lostMass_impossible B (m ∘ f) (fun k => hbounded (f k))
      (fun k => horder (f k)) hscale' hl (δ ∘ f) (hδ.comp hf.tendsto_atTop) r hr
      (fun k => hpar (f k)) (fun k z hz => hdef (f k) z hz)
  · exact positive_exit_impossible_of_columns (m ∘ f) M hcols hprep hscale' hpos
      (δ ∘ f) (hδ.comp hf.tendsto_atTop) r hr (fun k => hpar (f k))
      (fun k z hz => hdef (f k) z hz)

end C153.BoundedPositiveExit
