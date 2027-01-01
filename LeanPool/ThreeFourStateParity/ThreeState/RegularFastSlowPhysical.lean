/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.RegularFastSlowLimit

/-! # Pointwise regular-chart C.5 for the original three-state rate model -/

@[expose] public section

noncomputable section
open Matrix Filter Finset
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.RegularFastSlow
open C153.RegularTwoState C153.FiniteSampleCH C153.ThreeStateC1

/-- The observed physical three-state endpoint at real time. -/
def physicalEndpoint (m : PhysicalThree) (z : ℂ) (t : ℝ) : ℂ :=
  visible (NormedSpace.exp (t • m.tilted z)) (fun i => (m.preparation i : ℂ))

theorem physicalEndpoint_nat (m : PhysicalThree) (z : ℂ) (n : ℕ) :
    physicalEndpoint m z (n : ℝ) = m.endpoint z n := by
  rw [physicalEndpoint, Model.endpoint, Nat.cast_smul_eq_nsmul ℝ]

/-- Real-time observation of the same prepared original model, not a
replacement of the microscopic ODE by a slow matrix. -/
theorem physicalEndpoint_eq_block (m : PhysicalThree) (z : ℂ) (t : ℝ) :
    physicalEndpoint m z t = ∑ i : Phase,
      flow (blockGenerator (actualD m z) (actualE m z) (actualU m z) (actualV m z))
        (actualEntrance m) t i := by
  rw [actual_blockGenerator]
  unfold flow
  have hmul : reindexPhysical (t • m.tilted z) = t • reindexPhysical (m.tilted z) := by
    ext i j
    rfl
  rw [← hmul, ← reindexPhysical_exp]
  let T : MatThree := NormedSpace.exp (t • m.tilted z)
  have he : reindexPhysical T *ᵥ actualEntrance m =
      (T *ᵥ fun i => (m.preparation i : ℂ)) ∘ phaseIndex := by
    change T.submatrix phaseIndex phaseIndex *ᵥ actualEntrance m = _
    rw [Matrix.submatrix_mulVec_equiv]
    have hi : actualEntrance m ∘ phaseIndex.symm = fun i => (m.preparation i : ℂ) := by
      funext i
      simp [actualEntrance_apply]
    rw [hi]
  change visible T (fun i => (m.preparation i : ℂ)) =
    ∑ i : Phase, (reindexPhysical T *ᵥ actualEntrance m) i
  rw [he]
  simp only [Function.comp_def, visible, Matrix.mulVec_apply, dotProduct]
  exact (Equiv.sum_comp phaseIndex _).symm

/-- The physical fast-to-slow column divided by the true fast denominator. -/
def physicalChartU (m : PhysicalThree) (z : ℂ) : Vec :=
  normalized (actualD m z) (actualU m z)

/-- The physical slow-to-fast row divided by the true fast denominator. -/
def physicalChartV (m : PhysicalThree) (z : ℂ) : Vec :=
  normalized (actualD m z) (actualV m z)

/-- The exact Schur center of the actual tilted generator at the Fourier point. -/
def physicalChartC (m : PhysicalThree) (z : ℂ) : Mat :=
  correctedCenter (actualD m z) (actualE m z) (actualU m z) (actualV m z)

theorem normalized_physical_generator (m : PhysicalThree) (z : ℂ) (hD : actualD m z ≠ 0) :
    regularGenerator (actualD m z) (physicalChartC m z) (physicalChartU m z) (physicalChartV m z) =
      reindexPhysical (m.tilted z) :=
  (normalize_literal_block _ _ _ _ hD).trans (actual_blockGenerator m z)

theorem reindexPhysical_trace (A : MatThree) :
    (reindexPhysical A).trace = A.trace := by
  exact Equiv.sum_comp phaseIndex (fun i => A i i)

/-- The fast–slow proof applies to any sequence of physical models and
Fourier points whose regular normalized data have the given limits.
This is not a claim for the distinct singular C.3 moving layer. -/
theorem physical_C5_along_regular_data
    (m : ℕ → PhysicalThree) (z : ℕ → ℂ) (D₀ : ℂ) (C₀ : Mat) (U₀ V₀ : Vec)
    (p₁ : ℂ) (pS : Vec) (τ t : ℝ) (ht : 0 < t) (hD₀ : D₀ ≠ 0) (hτ : τ < 0)
    (hscale : Tendsto (fun k => diagonalRate (m k) 0) atTop atTop)
    (hD : Tendsto (fun k => actualD (m k) (z k) / (diagonalRate (m k) 0 : ℂ)) atTop (𝓝 D₀))
    (htrace : Tendsto (fun k => ((m k).tilted (z k)).trace.re / diagonalRate (m k) 0)
      atTop (𝓝 τ))
    (hU : Tendsto (fun k => physicalChartU (m k) (z k)) atTop (𝓝 U₀))
    (hV : Tendsto (fun k => physicalChartV (m k) (z k)) atTop (𝓝 V₀))
    (hC : Tendsto (fun k => physicalChartC (m k) (z k)) atTop (𝓝 C₀))
    (hT : (metric U₀ V₀).det ≠ 0)
    (hπ₁ : Tendsto (fun k => ((m k).preparation 0 : ℂ)) atTop (𝓝 p₁))
    (hπS : Tendsto (fun k (i : Fin 2) => ((m k).preparation i.succ : ℂ)) atTop (𝓝 pS)) :
    Tendsto (fun k => physicalEndpoint (m k) (z k) t) atTop
      (𝓝 (observation V₀ ⬝ᵥ (NormedSpace.exp (t • reduced C₀ U₀ V₀) *ᵥ
        ((metric U₀ V₀)⁻¹ *ᵥ (pS + p₁ • U₀))))) := by
  have hDk : ∀ᶠ k in atTop, actualD (m k) (z k) ≠ 0 :=
    (hD.eventually_ne hD₀).mono fun k h hk => h (by simp [hk])
  have htr := normalized_trace_implies_divergent_trace (fun k => ((m k).tilted (z k)).trace.re)
    (fun k => diagonalRate (m k) 0) τ hscale hτ htrace
  have htr' : Tendsto (fun k => -(regularGenerator (actualD (m k) (z k))
      (physicalChartC (m k) (z k)) (physicalChartU (m k) (z k))
        (physicalChartV (m k) (z k))).trace.re)
      atTop atTop := by
    apply htr.congr'
    filter_upwards [hDk] with k hk
    rw [normalized_physical_generator (m k) (z k) hk, reindexPhysical_trace]
  have h := normalized_observed_C5_tendsto (fun k => actualD (m k) (z k))
    (fun k => physicalChartC (m k) (z k)) (fun k => physicalChartU (m k) (z k))
    (fun k => physicalChartV (m k) (z k)) (fun k => ((m k).preparation 0 : ℂ))
    (fun k (i : Fin 2) => ((m k).preparation i.succ : ℂ))
    C₀ U₀ V₀ p₁ pS t ht hC hU hV hπ₁ hπS hT htr'
  apply h.congr'
  filter_upwards [hDk] with k hk
  rw [physicalEndpoint_eq_block, ← normalize_literal_block _ _ _ _ hk]
  rfl

/-- Exact pointwise C.5 under the regular limits at the specified z:
nonzero analytic D/d₁ value, U,V,C limits, invertible limiting T, negative
real normalized trace, and convergence of the one physical preparation.
The condition is imposed on the original matrices' trace, not on the
fast trajectory or a selected root. No annular or moving-z uniformity
is asserted here. -/
theorem pointwise_physical_C5
    (m : ℕ → PhysicalThree) (z D₀ : ℂ) (C₀ : Mat) (U₀ V₀ : Vec)
    (p₁ : ℂ) (pS : Vec) (τ t : ℝ) (ht : 0 < t) (hD₀ : D₀ ≠ 0) (hτ : τ < 0)
    (hscale : Tendsto (fun k => diagonalRate (m k) 0) atTop atTop)
    (hD : Tendsto (fun k => actualD (m k) z / (diagonalRate (m k) 0 : ℂ)) atTop (𝓝 D₀))
    (htrace : Tendsto (fun k => ((m k).tilted z).trace.re / diagonalRate (m k) 0)
      atTop (𝓝 τ))
    (hU : Tendsto (fun k => physicalChartU (m k) z) atTop (𝓝 U₀))
    (hV : Tendsto (fun k => physicalChartV (m k) z) atTop (𝓝 V₀))
    (hC : Tendsto (fun k => physicalChartC (m k) z) atTop (𝓝 C₀))
    (hT : (metric U₀ V₀).det ≠ 0)
    (hπ₁ : Tendsto (fun k => ((m k).preparation 0 : ℂ)) atTop (𝓝 p₁))
    (hπS : Tendsto (fun k (i : Fin 2) => ((m k).preparation i.succ : ℂ)) atTop (𝓝 pS)) :
    Tendsto (fun k => physicalEndpoint (m k) z t) atTop
      (𝓝 (observation V₀ ⬝ᵥ (NormedSpace.exp (t • reduced C₀ U₀ V₀) *ᵥ
        ((metric U₀ V₀)⁻¹ *ᵥ (pS + p₁ • U₀))))) :=
  physical_C5_along_regular_data m (fun _ => z) D₀ C₀ U₀ V₀ p₁ pS τ t ht hD₀ hτ
    hscale hD htrace hU hV hC hT hπ₁ hπS

end C153.RegularFastSlow
