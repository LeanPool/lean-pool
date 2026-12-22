/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.BoundedLostMassLimits

public import LeanPool.ThreeFourStateParity.ThreeState.BoundedLostMassPositive

/-! # Actual original bounded-d₂, a=0 branch of C.2 to the winding contradiction -/

@[expose] public section

noncomputable section
open Matrix Filter Set
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.BoundedLostMass
open C153.BoundedPhysical C153.FiniteSampleCH C153.ThreeStateC1
open C153.RegularFastSlow C153.RegularTwoState C153.AnnularLogLift

theorem nonzero_on_annulus {ρ : ℝ} {z : ℂ} (hz : z ∈ annulus ρ) : z ≠ 0 :=
  norm_ne_zero_iff.mp (ne_of_gt ((Real.exp_pos _).trans hz.1))

/-- The identically zero coupling correction in the lost-mass chart. -/
def zeroChart : ℂ → Vec := fun _ => 0

theorem metric_zero_zero : metric (0 : Vec) 0 = (1 : Mat) := by
  ext i j
  simp [metric]

theorem chartMetric_zeroChart (z : ℂ) : chartMetric zeroChart zeroChart z = (1 : Mat) :=
  metric_zero_zero

theorem lostMass_schur_readback (M : PhysicalThree) (z : ℂ) (n : ℕ) :
    schurEndpoint (chartMetric zeroChart zeroChart) (actualE M) zeroChart zeroChart
      (M.preparation 0 : ℂ) (slowPreparation M) z n =
      (fun _ : Fin 2 => (1 : ℂ)) ⬝ᵥ
        (NormedSpace.exp (n • actualE M z) *ᵥ slowPreparation M) := by
  simp [schurEndpoint, sample, observe, schurObservation, schurGenerator, schurEntrance,
    chartMetric_zeroChart, zeroChart]

/-- This is the physical endpoint limit on the punctured unit circle,
with its exact real-time slow output and no assertion at the base point. -/
theorem lostMass_pointwise_of_columns (m : ℕ → PhysicalThree) (M : PhysicalThree)
    (hcols : ColumnLimits m M)
    (hprep : ∀ j, Tendsto (fun k => ((m k).preparation j : ℂ)) atTop (𝓝 (M.preparation j : ℂ)))
    (hscale : Tendsto (fun k => diagonalRate (m k) 0) atTop atTop)
    (ha : Tendsto (fun k => fastExit (m k) / diagonalRate (m k) 0) atTop (𝓝 0))
    (z : ℂ) (hz : ‖z‖ = 1) (hz₁ : z ≠ 1) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun k => physicalEndpoint (m k) z t) atTop
      (𝓝 ((fun _ : Fin 2 => (1 : ℂ)) ⬝ᵥ
        (NormedSpace.exp (t • actualE M z) *ᵥ slowPreparation M))) := by
  have hchart := lost_mass_chart_of_limits m M hcols hscale ha z hz hz₁
  obtain ⟨D₀,hD₀,hD⟩ := hchart.dRatio
  obtain ⟨τ,hτ,htr⟩ := hchart.realTraceRatio
  have hπS : Tendsto (fun k (i : Fin 2) => ((m k).preparation i.succ : ℂ)) atTop
      (𝓝 (slowPreparation M)) :=
    tendsto_pi_nhds.2 fun i => hprep i.succ
  have hT : (metric (0 : Vec) 0).det ≠ 0 := by simp [metric_zero_zero]
  have h := pointwise_physical_C5 m z D₀ (actualE M z) 0 0 (M.preparation 0 : ℂ)
    (slowPreparation M) τ t ht hD₀ hτ hscale hD htr hchart.limitU hchart.limitV hchart.limitC
      hT (hprep 0) hπS
  simpa [observation, reduced, metric_zero_zero] using h

/-- A single actual subsequence simultaneously supplies the slow limit for
every unit character off 1 and every fixed positive time. -/
theorem lostMass_physical_subsequence (B : ℝ) (hB : 1 ≤ B) (m : ℕ → PhysicalThree)
    (hslow : ∀ k (j : Fin 3), j ≠ 0 → diagonalRate (m k) j ≤ B)
    (hscale : Tendsto (fun k => diagonalRate (m k) 0) atTop atTop)
    (ha : Tendsto (fun k => fastExit (m k) / diagonalRate (m k) 0) atTop (𝓝 0)) :
    ∃ (M : PhysicalThree) (f : ℕ → ℕ), StrictMono f ∧
      ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → ∀ t : ℝ, 0 < t →
      Tendsto (fun k => physicalEndpoint (m (f k)) z t) atTop
        (𝓝 ((fun _ : Fin 2 => (1 : ℂ)) ⬝ᵥ
          (NormedSpace.exp (t • actualE M z) *ᵥ slowPreparation M))) := by
  obtain ⟨M,f,hf,hcols,hprep⟩ := mixed_physical_subsequence B hB m hslow
  exact ⟨M,f,hf,lostMass_pointwise_of_columns (m ∘ f) M hcols hprep
    (hscale.comp hf.tendsto_atTop) (ha.comp hf.tendsto_atTop)⟩

/-- The actual bounded-d₂, a=0 branch cannot carry asymptotically exact
three-sample powers and a uniformly negative parity readback. The
normalized limiting coefficients and lost-mass base readback are all
derived from the original rates and the common preparation subsequence. -/
theorem bounded_d2_lostMass_impossible (B : ℝ) (m : ℕ → PhysicalThree)
    (hbounded : ∀ k, diagonalRate (m k) 1 ≤ B)
    (horder : ∀ k, diagonalRate (m k) 2 ≤ diagonalRate (m k) 1)
    (hscale : Tendsto (fun k => diagonalRate (m k) 0) atTop atTop)
    (ha : Tendsto (fun k => fastExit (m k) / diagonalRate (m k) 0) atTop (𝓝 0))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (r : ℝ) (hr : 0 < r) (hpar : ∀ k, ((m k).endpoint (-1) 1).re ≤ -r)
    (hdef : ∀ k z, ‖z‖ = 1 → sampleDefect (m k) z ≤ δ k) : False := by
  let B' := max 1 B
  have hB : 1 ≤ B' := le_max_left _ _
  have hslow (k : ℕ) (j : Fin 3) (hj : j ≠ 0) : diagonalRate (m k) j ≤ B' := by
    fin_cases j
    · exact (hj rfl).elim
    · exact (hbounded k).trans (le_max_right _ _)
    · exact ((horder k).trans (hbounded k)).trans (le_max_right _ _)
  obtain ⟨M,f,hf,hcols,hprep⟩ := mixed_physical_subsequence B' hB m hslow
  let p₁ : ℂ := (M.preparation 0 : ℂ)
  let pS := slowPreparation M
  have hZ (i : Fin 2) : AnalyticOnNhd ℂ (fun z => zeroChart z i) (annulus 1) :=
    fun _ _ => analyticAt_const
  have hE (i j : Fin 2) : AnalyticOnNhd ℂ (fun z => actualE M z i j) (annulus 1) :=
    fun _ hz => tilted_entry_analyticAt M (nonzero_on_annulus hz) i.succ j.succ
  have hT (z : ℂ) (_ : z ∈ annulus 1) : (chartMetric zeroChart zeroChart z).det ≠ 0 := by
    simp [chartMetric_zeroChart]
  have hchart (z : ℂ) (hz : ‖z‖ = 1) (hn : z ≠ 1) :
      PointwiseChart (m ∘ f) z (actualE M z) (zeroChart z) (zeroChart z) :=
    lost_mass_chart_of_limits (m ∘ f) M hcols
      (hscale.comp hf.tendsto_atTop) (ha.comp hf.tendsto_atTop) z hz hn
  have hπS : Tendsto (fun k (i : Fin 2) => ((m (f k)).preparation i.succ : ℂ)) atTop (𝓝 pS) :=
    tendsto_pi_nhds.2 fun i => hprep i.succ
  have hp : 0 ≤ (schurEndpoint (chartMetric zeroChart zeroChart) (actualE M) zeroChart
      zeroChart p₁ pS 1 1).re := by
    change 0 ≤ (schurEndpoint (chartMetric zeroChart zeroChart) (actualE M) zeroChart zeroChart
      (M.preparation 0 : ℂ) (slowPreparation M) 1 1).re
    rw [lostMass_schur_readback, one_nsmul]
    exact slow_visible_at_one_nonneg M
  exact physical_regular_chart_obstruction (ρ := 1) (by norm_num) (m ∘ f) (actualE M)
    zeroChart zeroChart p₁ pS (hscale.comp hf.tendsto_atTop) hZ hZ hE hT hchart
    (hprep 0) hπS (δ ∘ f) (hδ.comp hf.tendsto_atTop) r hr (fun k => hpar (f k))
    (fun k z hz => hdef (f k) z hz) hp

end C153.BoundedLostMass
