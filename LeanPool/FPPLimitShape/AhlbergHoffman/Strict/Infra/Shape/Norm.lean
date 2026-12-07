/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Norm

/-!
# The shape norm with atoms allowed

This is the proof of `AhlbergHoffman.Shape.exists_planeNorm_ae_tendsto`, with its
atomlessness assumption replaced by the sole consequence used in that proof:
`F {0} < bondCriticalProb 1`. The subcritical cheap-path estimate supplies a
strictly positive lower bound for the lattice time constant. All integrability,
translation, norm extension and radial convergence steps are unchanged.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open AhlbergHoffman.Shape

namespace AhlbergHoffman.Strict.Shape

variable {P : Measure Config} {F : Measure ℝ≥0}

/-- A deterministic norm with radial limits for an iid law whose zero atom is subcritical.
For each fixed lattice direction the limit holds almost surely. -/
theorem exists_planeNorm_ae_tendsto [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F)
    (h0 : F {0} < ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1))
    (hA : ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) :
    ∃ μ : PlaneNorm, ∀ z : ℤ × ℤ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (passageTime ω 0 (n • z) : ℝ) / n) atTop (𝓝 (μ.1 (toPlane z))) := by
  set P' := P.map Bridge.configEquiv with hP'def
  have : IsProbabilityMeasure P' :=
    (Measure.isProbabilityMeasure_map_iff Bridge.configEquiv.measurable.aemeasurable).2
      inferInstance
  have hP' : CurvatureVariance.IsIIDWeights P' F := (Bridge.isIIDWeights_map_iff P F).1 hP
  have hT : ∀ a, MeasurePreserving (CurvatureVariance.Infra.FPP.translate a) P' P' :=
    CurvatureVariance.Infra.FPP.IsIIDWeights.measurePreserving_translate hP'
  have hI : ∀ u v : CurvatureVariance.Vertex 1,
      Integrable (fun ω ↦ (CurvatureVariance.passageTime ω u v : ℝ)) P' :=
    integrable_map_passageTime hP hA
  have hK : CurvatureVariance.Infra.FPP.KestenEstimate 1 F :=
    CurvatureVariance.measure_exists_isPath_walkCost_lt_le le_rfl F h0
  obtain ⟨a, c, ha, hc, hcheap⟩ := CurvatureVariance.Infra.FPP.KestenEstimate.exists_cheapPaths hK
  set A := (∫⁻ ω, (minCost4 hBypass ω : ℝ≥0∞) ∂P).toReal +
    (∫⁻ ω, (minCost4 vBypass ω : ℝ≥0∞) ∂P).toReal
  have hlin : ∀ x : CurvatureVariance.Vertex 1,
      CurvatureVariance.Infra.FPP.meanTime P' x ≤ A * ‖CurvatureVariance.point x‖ := by
    intro x
    obtain ⟨z, rfl⟩ := Bridge.toVertex.surjective x
    rw [meanTime_map_toVertex, norm_point_toVertex]
    exact integral_passageTime_le hP hA z
  obtain ⟨μ', hμ'⟩ := CurvatureVariance.Infra.FPP.exists_ptNorm_extend ha
    (CurvatureVariance.Infra.FPP.latticeTimeConstant_nsmul hT hI)
    (CurvatureVariance.Infra.FPP.latticeTimeConstant_add_le hT hI)
    (CurvatureVariance.Infra.FPP.latticeTimeConstant_neg hT hI)
    (CurvatureVariance.Infra.FPP.le_latticeTimeConstant hT hI ha hc (hcheap P' hP'))
    (CurvatureVariance.Infra.FPP.latticeTimeConstant_le hT hI hlin)
  refine ⟨⟨μ'.1.comp planeToPt, fun x hx ↦ planeToPt_eq_zero (μ'.2 _ hx)⟩, fun z ↦ ?_⟩
  have hval : (μ'.1.comp planeToPt) (toPlane z) =
      ⨅ n : ℕ, (∫ ω, (passageTime ω 0 ((n + 1) • z) : ℝ) ∂P) / (n + 1) := by
    rw [Seminorm.comp_apply, planeToPt_toPlane, hμ', latticeTimeConstant_toVertex]
  rcases eq_or_ne z 0 with rfl | hz
  · refine ae_of_all _ fun ω ↦ ?_
    simp only [smul_zero, passageTime_self, NNReal.coe_zero, zero_div, toPlane_zero, map_zero]
    exact tendsto_const_nhds
  · simp only
    rw [hval]
    exact ae_tendsto_passageTime_div hP hz (integrable_passageTime hP hA 0 z)

end AhlbergHoffman.Strict.Shape
