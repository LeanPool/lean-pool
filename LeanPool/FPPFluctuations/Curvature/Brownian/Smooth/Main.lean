/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.Upper
import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.Lower

/-! Uniform smoothing and curvature of the truncated Gaussian comparison. -/

public section

namespace FPPCurvature

open MeasureTheory CurvatureVariance FPPLattice
open scoped NNReal ContDiff

/-- j:CM, j:curv (pl:3243–3276), uniform in the truncation radius `R ≥ 2`. -/
theorem jGauss_curv_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (cσ Cσ : ℝ) (hcσ : 0 < cσ) (hcC : cσ ≤ Cσ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ σ : ℝ, cσ ≤ σ → σ ≤ Cσ → ∀ R : ℝ, 2 ≤ R →
        ContDiff ℝ 3 (jGauss μ P (k ^ 20) t σ R) ∧
        ∀ x : ℝ, |x| ≤ 1 →
          c ≤ iteratedDeriv 2 (jGauss μ P (k ^ 20) t σ R) x ∧
          iteratedDeriv 2 (jGauss μ P (k ^ 20) t σ R) x ≤ C ∧
          |iteratedDeriv 3 (jGauss μ P (k ^ 20) t σ R) x| ≤ C := by
  obtain ⟨c, hc, kl, hl⟩ := smooth_jGauss_lower F hU P hP μ hμ cσ Cσ hcσ hcC
  obtain ⟨C₂, hC₂, k₂, h₂⟩ := smooth_jGauss_upper F hU P hP μ hμ cσ Cσ hcσ hcC 2 (by decide)
  obtain ⟨C₃, _, k₃, h₃⟩ := smooth_jGauss_upper F hU P hP μ hμ cσ Cσ hcσ hcC 3 le_rfl
  refine ⟨c, max C₂ C₃, hc, hC₂.trans_le (le_max_left _ _), max kl (max k₂ k₃), ?_⟩
  intro k hk t ht σ hσ₀ hσC R hR
  have hk₂ := (le_max_left k₂ k₃).trans ((le_max_right kl (max k₂ k₃)).trans hk)
  have hk₃ := (le_max_right k₂ k₃).trans ((le_max_right kl (max k₂ k₃)).trans hk)
  obtain ⟨hs, hU₂⟩ := h₂ k hk₂ t ht σ hσ₀ hσC R hR
  refine ⟨hs.of_le (by simp), fun x hx => ⟨?_, ?_, ?_⟩⟩
  · exact hl k ((le_max_left _ _).trans hk) t ht σ hσ₀ hσC R hR x hx
  · exact (le_abs_self _).trans ((hU₂ x hx).trans (le_max_left _ _))
  · exact ((h₃ k hk₃ t ht σ hσ₀ hσC R hR).2 x hx).trans (le_max_right _ _)

end FPPCurvature
