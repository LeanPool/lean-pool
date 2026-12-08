/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.HEdge
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.VEdge
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Infra.Shape.Law
import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Infra.Shape.Theorem

/-!
# The shape theorem for laws with an atom below one half at the essential infimum

The hypotheses are those of `AhlbergHoffman.differentiableAt_shapeNorm_of_atom_lt_half`: i.i.d.
weights
with law `F`, an atom of mass less than `1/2` at the essential infimum of `F` (atoms elsewhere are
allowed), and a finite second moment of the minimum of the four weights at the origin. Under them
the
limit-shape norm exists.

The mass at zero is at most the mass at the essential infimum, so it is less than `1/2`, hence below
the critical probability of bond percolation by Harris's bound
(`Strict.Shape.measure_zero_lt_bondCriticalProb`). The second-moment hypothesis is by definition the
square integrability of `Shape.minEdge`. These are the two hypotheses of the shape theorem with
atoms
`Strict.Shape.exists_isShapeNorm_of_iid`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Providers.AtomLtHalf

/-- The limit-shape norm exists for i.i.d. weights whose law gives mass less than `1/2` to its
essential infimum, when the minimum of the four weights at the origin has a finite second moment. -/
theorem exists_isShapeNorm (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hAtom : F {Strict.weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hMoment : ∫⁻ ω, ((min (min (ω (hEdge 0)) (ω (vEdge 0)))
      (min (ω (hEdge (-1, 0))) (ω (vEdge (0, -1)))) : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P < ∞) :
    ∃ μ : PlaneNorm, IsShapeNorm P μ :=
  AhlbergHoffman.Strict.Shape.exists_isShapeNorm_of_iid hPF
    (AhlbergHoffman.Strict.Shape.measure_zero_lt_bondCriticalProb F hAtom) hMoment

end AhlbergHoffman.Providers.AtomLtHalf
