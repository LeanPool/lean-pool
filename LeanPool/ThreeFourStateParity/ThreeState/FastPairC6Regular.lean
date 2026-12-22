/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.FastPairC6Limit

public import LeanPool.ThreeFourStateParity.ThreeState.BoundedLostMassBranch

/-! # Bounded-h C.6: actual regular chart and checked winding contradiction -/

@[expose] public section

noncomputable section
open Matrix Set Filter Finset
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.FastPairC6
open C153.BoundedLostMass C153.BoundedPhysical C153.FiniteSampleCH C153.ThreeStateC1
open C153.RegularFastSlow C153.RegularTwoState C153.AnnularLogLift

theorem normalized_outer_identity (m : PhysicalThree) (z : ℂ) (i j : Fin 2)
    (hD : actualD m z ≠ 0) (hd : (d₁ m : ℂ) ≠ 0) :
    physicalChartC m z i j/(d₁ m : ℂ) - actualE m z i j/(d₁ m : ℂ) =
      (actualD m z/(d₁ m : ℂ))*(physicalChartU m z i*physicalChartV m z j) := by
  simp only [physicalChartC, physicalChartU, physicalChartV, normalized, correctedCenter,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
  field_simp
  ring

/-- In the regular case the metric needs the limiting outer product,
not separately selected monomial representatives of the fast link.
It is obtained directly from the exact Schur-center identity. -/
theorem limiting_outer (m : ℕ → PhysicalThree) (K R : ℝ) (a : ChartCoeffs)
    (he : ExtractedLimits m a) (hR : 1 ≤ R)
    (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) (z : ℂ) (hz : z ∈ band R)
    (i j : Fin 2) : liftedU a z i*liftedV a z j = -(scaledSlowLimit a i j) := by
  have hd₁ := d₁_tendsto_atTop m K h hd₂
  have hC := C_limit_of_extracted m K R a he hR h hd₂ z hz i j
  have hCB : ∀ᶠ k in atTop, ‖physicalChartC (m k) z i j‖ ≤ ‖centerLimit a z i j‖+1 :=
    ((tendsto_order.1 hC.norm).2 _ (by linarith)).mono fun _ hk => hk.le
  have hC₀ := bounded_over_divergent (fun k => physicalChartC (m k) z i j)
    (fun k => d₁ (m k)) _ hCB hd₁
  have hS := hC₀.sub (E_scaled_limit m K R a he hR h hd₂ z hz i j)
  rw [zero_sub] at hS
  have hU := U_limit_of_extracted m K R a he hR h hd₂ z hz i
  have hV := V_limit_of_extracted m K R a he hR h hd₂ z hz j
  have hProd := (D_ratio_fast_diagonal_limit m K R hR h hd₂ z hz).mul (hU.mul hV)
  rw [one_mul] at hProd
  have hProd' : Tendsto (fun k => physicalChartC (m k) z i j/(d₁ (m k) : ℂ) -
      actualE (m k) z i j/(d₁ (m k) : ℂ)) atTop (𝓝 (liftedU a z i*liftedV a z j)) := by
    apply hProd.congr'
    filter_upwards [proper_D_eventually_nonzero m K R hR h hd₂ z hz, tendsto_atTop.1 hd₁ 1]
      with k hk hpos
    have hn : (d₁ (m k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((by norm_num : (0 : ℝ) < 1).trans_le hpos).ne'
    exact (normalized_outer_identity (m k) z i j hk.2 hn).symm
  exact tendsto_nhds_unique hProd' hS

theorem limiting_metric_det (m : ℕ → PhysicalThree) (K R : ℝ) (a : ChartCoeffs)
    (he : ExtractedLimits m a) (hR : 1 ≤ R) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) (z : ℂ) (hz : z ∈ band R) :
    (metric (liftedU a z) (liftedV a z)).det = 1+(eta a : ℂ) := by
  have hm (i j : Fin 2) :
      metric (liftedU a z) (liftedV a z) i j = (1 : Mat) i j-scaledSlowLimit a i j := by
    change (1 : Mat) i j + liftedU a z i * liftedV a z j = _
    rw [limiting_outer m K R a he hR h hd₂ z hz i j, sub_eq_add_neg]
  simp only [Matrix.det_fin_two, hm]
  norm_num [Matrix.one_apply, scaledSlowLimit]

theorem normalized_trace_regular_limit (m : ℕ → PhysicalThree) (K R : ℝ) (a : ChartCoeffs)
    (he : ExtractedLimits m a) (hR : 1 ≤ R) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) (z : ℂ) (hz : z ∈ band R) :
    Tendsto (fun k => ((m k).tilted z).trace.re/d₁ (m k)) atTop (𝓝 (-(1+eta a))) := by
  have hD := D_ratio_fast_diagonal_limit m K R hR h hd₂ z hz
  have hE₀ := E_scaled_limit m K R a he hR h hd₂ z hz 0 0
  have hE₁ := E_scaled_limit m K R a he hR h hd₂ z hz 1 1
  have hraw := hD.neg.add (hE₀.add hE₁)
  norm_num [scaledSlowLimit] at hraw
  have hTr : Tendsto (fun k => ((m k).tilted z).trace/(d₁ (m k) : ℂ))
      atTop (𝓝 (-(1+(eta a : ℂ)))) := by
    rw [neg_add_rev, add_comm]
    apply hraw.congr
    intro k
    rw [actual_trace_split]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, add_div, neg_div]
  simpa only [Function.comp_def, Complex.div_ofReal_re, Complex.neg_re, Complex.add_re,
    Complex.ofReal_re, Complex.one_re] using (Complex.continuous_re.tendsto _).comp hTr

theorem C6_chart_of_extracted (m : ℕ → PhysicalThree) (K R : ℝ) (a : ChartCoeffs)
    (he : ExtractedLimits m a) (hR : 1 ≤ R) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) (z : ℂ) (hz : z ∈ band R) :
    PointwiseChart m z (centerLimit a z) (liftedU a z) (liftedV a z) := by
  refine ⟨⟨1,one_ne_zero,D_ratio_fast_diagonal_limit m K R hR h hd₂ z hz⟩,
    ⟨-(1+eta a), by linarith [eta_nonneg m K a he h],
      normalized_trace_regular_limit m K R a he hR h hd₂ z hz⟩, ?_, ?_, ?_⟩
  · exact tendsto_pi_nhds.2 (U_limit_of_extracted m K R a he hR h hd₂ z hz)
  · exact tendsto_pi_nhds.2 (V_limit_of_extracted m K R a he hR h hd₂ z hz)
  · exact tendsto_pi_nhds.2 fun i =>
      tendsto_pi_nhds.2 (C_limit_of_extracted m K R a he hR h hd₂ z hz i)

theorem log_two_annulus_in_band {z : ℂ} (hz : z ∈ annulus (Real.log 2)) : z ∈ band 2 := by
  have hE : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hp : (2:ℝ)⁻¹ < ‖z‖ := by simpa only [Real.exp_neg,hE] using hz.1
  refine ⟨nonzero_on_annulus hz, (hz.2.trans_eq hE).le, ?_⟩
  rw [norm_inv]
  have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (2:ℝ)⁻¹) hp.le
  simpa only [one_div, inv_inv] using hh

/-- The original unbounded-d₂, bounded-h C.6 regular alternative is
impossible. A single compact subsequence supplies the fixed-degree
Laurent data; no chart, mode simplicity, or sampling at moving z is
assumed in this theorem. -/
theorem unbounded_d2_bounded_h_regular_impossible (m : ℕ → PhysicalThree) (K H : ℝ)
    (h : ∀ᶠ k in atTop, PairHypotheses (m k) K) (hH : 0 ≤ H)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) (hh : ∀ᶠ k in atTop, harmonicMass (m k) ≤ H)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (r : ℝ) (hr : 0 < r) (hpar : ∀ k, ((m k).endpoint (-1) 1).re ≤ -r)
    (hdef : ∀ k z, ‖z‖ = 1 → sampleDefect (m k) z ≤ δ k) : False := by
  obtain ⟨f,hf,a,he⟩ := common_bounded_h_subsequence m K H h hH hd₂ hh
  let n := m ∘ f
  let C₀ := centerLimit a
  let U := liftedU a
  let V := liftedV a
  let p₁ := preparationLimit a 0
  let pS : Vec := fun i => preparationLimit a i.succ
  let ρ := Real.log 2
  have hρ : 0 < ρ := Real.log_pos (by norm_num)
  have h' : ∀ᶠ k in atTop, PairHypotheses (n k) K := hf.tendsto_atTop.eventually h
  have hd₂' : Tendsto (fun k => d₂ (n k)) atTop atTop := hd₂.comp hf.tendsto_atTop
  have hd₁ := d₁_tendsto_atTop n K h' hd₂'
  have hη := eta_nonneg n K a he h'
  have hTdet : (1+(eta a : ℂ)) ≠ 0 := by
    have hr : (1+(eta a : ℂ)).re > 0 := by
      rw [Complex.add_re, Complex.one_re, Complex.ofReal_re]
      linarith
    intro hzero
    rw [hzero, Complex.zero_re] at hr
    exact (lt_irrefl 0) hr
  have hU (i : Fin 2) : AnalyticOnNhd ℂ (fun z => U z i) (annulus ρ) :=
    fun _ hz => evalL2_analyticAt _ (nonzero_on_annulus hz)
  have hV (i : Fin 2) : AnalyticOnNhd ℂ (fun z => V z i) (annulus ρ) :=
    fun _ hz => evalL2_analyticAt _ (nonzero_on_annulus hz)
  have hC (i j : Fin 2) : AnalyticOnNhd ℂ (fun z => C₀ z i j) (annulus ρ) :=
    fun _ hz => evalL2_analyticAt _ (nonzero_on_annulus hz)
  have hT (z : ℂ) (hz : z ∈ annulus ρ) : (chartMetric U V z).det ≠ 0 := by
    change (metric (U z) (V z)).det ≠ 0
    rw [limiting_metric_det n K 2 a he (by norm_num) h' hd₂' z (log_two_annulus_in_band hz)]
    exact hTdet
  have hchart (z : ℂ) (hz : z ∈ annulus ρ) : PointwiseChart n z (C₀ z) (U z) (V z) :=
    C6_chart_of_extracted n K 2 a he (by norm_num) h' hd₂' z (log_two_annulus_in_band hz)
  have hπS : Tendsto (fun k (i : Fin 2) => ((n k).preparation i.succ : ℂ)) atTop (𝓝 pS) :=
    tendsto_pi_nhds.2 fun i => he.prep i.succ
  have h₁ := one_mem_annulus hρ
  have hstep := regularSample_limit_C5 n C₀ U V 1 p₁ pS 1 (by norm_num)
    hd₁ (hchart 1 h₁) (hT 1 h₁) (he.prep 0) hπS
  have hread := physical_regular_limit_at_one n _ hstep
  have hp : 0 ≤ (schurEndpoint (chartMetric U V) C₀ U V p₁ pS 1 1).re := by
    rw [hread]
    simp
  exact physical_regular_chart_obstruction hρ n C₀ U V p₁ pS hd₁ hU hV hC hT
    (fun z hz _ => hchart z (circle_mem_annulus hρ hz)) (he.prep 0) hπS (δ ∘ f)
    (hδ.comp hf.tendsto_atTop) r hr (fun k => hpar (f k)) (fun k z hz => hdef (f k) z hz) hp

end C153.FastPairC6
