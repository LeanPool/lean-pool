/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Isonormal.Defs
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Tactic

/-!
# Isonormal processes from linear isometries

A centered Gaussian process represented by a linear isometry into real L² has
the covariance and almost-sure linearity of an isonormal process, as used in [BI-2.1].
-/

@[expose] public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

/-- A centered Gaussian linear isometry defines an isonormal process, as used in [BI-2.1]. -/
theorem isIsonormalProcess_of_linearIsometry {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (P : Measure Ω) (Φ : H →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hmean : ∀ f, Integrable (Φ f : Ω → ℝ) P ∧ ∫ ω, (Φ f : Ω → ℝ) ω ∂P = 0)
    (hG : IsGaussianProcess (fun f => (Φ f : Ω → ℝ)) P) :
    IsIsonormalProcess P (fun f => (Φ f : Ω → ℝ)) := by
  refine ⟨fun f => (Lp.stronglyMeasurable (Φ f)).measurable, hG, hmean, ?_, ?_⟩
  · intro a b f g
    have hmap : Φ (a • f + b • g) = a • Φ f + b • Φ g := by
      rw [map_add, map_smul, map_smul]
    change ∀ᵐ ω ∂P, (Φ (a • f + b • g) : Ω → ℝ) ω =
      a * (Φ f : Ω → ℝ) ω + b * (Φ g : Ω → ℝ) ω
    rw [hmap]
    filter_upwards [Lp.coeFn_add (a • Φ f) (b • Φ g), Lp.coeFn_smul a (Φ f),
      Lp.coeFn_smul b (Φ g)] with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    simp
  · intro f g
    refine ⟨?_, ?_⟩
    · have h := L2.integrable_inner (𝕜 := ℝ) (Φ f) (Φ g)
      simpa [mul_comm] using h
    · rw [← LinearIsometry.inner_map_map Φ f g, L2.inner_def]
      simp [mul_comm]


end GaussianAnalysis
end
