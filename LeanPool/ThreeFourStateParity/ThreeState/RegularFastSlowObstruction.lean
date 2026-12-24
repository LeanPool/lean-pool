/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.RegularFastSlowPhysical

public import LeanPool.ThreeFourStateParity.ThreeState.RegularPhysicalLimit

/-! # Attach the proved physical C.5 limits to the C.2/C.4 contradiction -/

@[expose] public section

noncomputable section
open Matrix Filter Finset
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.RegularFastSlow
open C153.RegularTwoState C153.FiniteSampleCH C153.ThreeStateC1
  C153.AnnularLogLift C153.BoundedPhysical

/-- The corrected slow metric evaluated at a Fourier point. -/
def chartMetric (U V : ℂ → Vec) (z : ℂ) : Mat := metric (U z) (V z)

/-- Physical chart data at one Fourier point; the scale is the original
fast diagonal magnitude d₁, not an unconstrained new scalar sequence. -/
structure PointwiseChart (m : ℕ → PhysicalThree) (z : ℂ)
    (C₀ : Mat) (U₀ V₀ : Vec) : Prop where
  dRatio : ∃ D₀ : ℂ, D₀ ≠ 0 ∧
    Tendsto (fun k => actualD (m k) z / (diagonalRate (m k) 0 : ℂ)) atTop (𝓝 D₀)
  realTraceRatio : ∃ τ : ℝ, τ < 0 ∧
    Tendsto (fun k => ((m k).tilted z).trace.re / diagonalRate (m k) 0) atTop (𝓝 τ)
  limitU : Tendsto (fun k => physicalChartU (m k) z) atTop (𝓝 U₀)
  limitV : Tendsto (fun k => physicalChartV (m k) z) atTop (𝓝 V₀)
  limitC : Tendsto (fun k => physicalChartC (m k) z) atTop (𝓝 C₀)

theorem chartMetric_analyticAt (U V : ℂ → Vec) (z : ℂ)
    (hU : ∀ i, AnalyticAt ℂ (fun v => U v i) z)
    (hV : ∀ i, AnalyticAt ℂ (fun v => V v i) z) (i j : Fin 2) :
    AnalyticAt ℂ (fun v => chartMetric U V v i j) z := by
  simpa only [chartMetric, metric, Matrix.add_apply, vecMulVec_apply] using
    (analyticAt_const (v := (1 : Mat) i j)).fun_add ((hU i).fun_mul (hV j))

/-- Original integer samples are the actual convergent physical samples
required by the earlier analytic obstruction theorem. -/
theorem regularSample_limit_C5
    (m : ℕ → PhysicalThree) (C₀ : ℂ → Mat) (U V : ℂ → Vec) (z : ℂ)
    (p₁ : ℂ) (pS : Vec) (n : ℕ) (hn : 0 < n)
    (hscale : Tendsto (fun k => diagonalRate (m k) 0) atTop atTop)
    (hchart : PointwiseChart m z (C₀ z) (U z) (V z))
    (hT : (chartMetric U V z).det ≠ 0)
    (hπ₁ : Tendsto (fun k => ((m k).preparation 0 : ℂ)) atTop (𝓝 p₁))
    (hπS : Tendsto (fun k (i : Fin 2) => ((m k).preparation i.succ : ℂ)) atTop (𝓝 pS)) :
    Tendsto (fun k => (m k).endpoint z n) atTop
      (𝓝 (schurEndpoint (chartMetric U V) C₀ U V p₁ pS z n)) := by
  obtain ⟨D₀,hD₀,hD⟩ := hchart.dRatio
  obtain ⟨τ,hτ,htrace⟩ := hchart.realTraceRatio
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h := pointwise_physical_C5 m z D₀ (C₀ z) (U z) (V z) p₁ pS τ (n : ℝ)
    hnR hD₀ hτ hscale hD htrace hchart.limitU hchart.limitV hchart.limitC hT hπ₁ hπS
  have hentr : schurEntrance (chartMetric U V) U p₁ pS z =
      (metric (U z) (V z))⁻¹ *ᵥ (pS + p₁ • U z) := by
    unfold schurEntrance chartMetric
    congr 1
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (U z i) p₁]
  have hobs : schurObservation V z = observation (V z) := rfl
  unfold schurEndpoint sample observe
  rw [hobs, hentr]
  simpa only [physicalEndpoint_nat, schurGenerator, chartMetric, reduced, Nat.cast_smul_eq_nsmul ℝ]
    using h

/-- Discharge the previous *assumed physical C.5 sample convergence* from
explicit normalized rate data and negative normalized trace. The limiting
readback at 1 may only be nonnegative (the lost-mass chart); neither tightness
nor physical convergence at that point is assumed. The case-specific rate
estimates that establish chart existence are separate. -/
theorem physical_regular_chart_obstruction {ρ : ℝ} (hρ : 0 < ρ)
    (m : ℕ → PhysicalThree) (C₀ : ℂ → Mat) (U V : ℂ → Vec) (p₁ : ℂ) (pS : Vec)
    (hscale : Tendsto (fun k => diagonalRate (m k) 0) atTop atTop)
    (hU : ∀ i, AnalyticOnNhd ℂ (fun z => U z i) (annulus ρ))
    (hV : ∀ i, AnalyticOnNhd ℂ (fun z => V z i) (annulus ρ))
    (hC : ∀ i j, AnalyticOnNhd ℂ (fun z => C₀ z i j) (annulus ρ))
    (hT : ∀ z ∈ annulus ρ, (chartMetric U V z).det ≠ 0)
    (hchart : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → PointwiseChart m z (C₀ z) (U z) (V z))
    (hπ₁ : Tendsto (fun k => ((m k).preparation 0 : ℂ)) atTop (𝓝 p₁))
    (hπS : Tendsto (fun k (i : Fin 2) => ((m k).preparation i.succ : ℂ)) atTop (𝓝 pS))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (r : ℝ) (hr : 0 < r) (hpar : ∀ k, ((m k).endpoint (-1) 1).re ≤ -r)
    (hdef : ∀ k z, ‖z‖ = 1 → sampleDefect (m k) z ≤ δ k)
    (hpos : 0 ≤ (schurEndpoint (chartMetric U V) C₀ U V p₁ pS 1 1).re) : False := by
  have ha (i j : Fin 2) : AnalyticOnNhd ℂ (fun z => chartMetric U V z i j) (annulus ρ) :=
    fun z hz => chartMetric_analyticAt U V z (fun k => hU k z hz) (fun k => hV k z hz) i j
  apply physical_regular_schur_limit_impossible hρ (chartMetric U V) C₀ U V p₁ pS
    ha hT hC hU hV m δ hδ r hr hpar hdef _ hpos
  intro z hz hnez n hn _
  exact regularSample_limit_C5 m C₀ U V z p₁ pS n (by omega) hscale
    (hchart z hz hnez) (hT z (circle_mem_annulus hρ hz)) hπ₁ hπS

end C153.RegularFastSlow
