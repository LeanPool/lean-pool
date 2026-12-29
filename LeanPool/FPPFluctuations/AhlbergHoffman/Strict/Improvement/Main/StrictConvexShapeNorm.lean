/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.NoFlatFace
public import Mathlib.Analysis.Convex.Strict
import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Providers.StageA.FlatFace

/-!
# Provider of `strictConvex_shapeNorm`

Source: `thm:strict-convexity` (Part V, Theorem 1.1), proof Part V, Section 10: a failure of strict
convexity gives a
maximal contact segment (`FlatFace`, library lemma `exists_flatFace_of_not_strictConvex`, Part V,
Section 10), which the
lemma `noFlatFace` refutes. The statement is exactly the frozen
`AhlbergHoffman.Strict.strictConvex_shapeNorm`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.Main

/-- Strict convexity of the shape ball (Theorem 1.1). -/
theorem strictConvex_shapeNorm
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    StrictConvex ℝ {x : Plane | μ.val x ≤ 1} := by
  by_contra hsc
  obtain ⟨f, -⟩ := AhlbergHoffman.Strict.Providers.StageA.exists_flatFace_of_not_strictConvex μ hsc
  exact noFlatFace P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement.Main
