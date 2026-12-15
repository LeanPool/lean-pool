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
public import LeanPool.FPPLimitShape.AhlbergHoffman.Providers.AtomLtHalf.ExistsIsShapeNorm

/-!
# `exists_isShapeNorm_of_atom_lt_half`

The atom-at-the-essential-infimum version of the rooted shape theorem.
Armstrong and Bou-Rabee, Part I, Sections 1–2, give its hypotheses and the
asymptotic formula (1.2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- If the common weight law assigns less than `1/2` mass to its essential infimum
and the minimum of the four incident weights has a finite second moment, then the
limit-shape norm exists. Atoms elsewhere are allowed. -/
theorem exists_isShapeNorm_of_atom_lt_half (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hAtom : F {Strict.weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hMoment : ∫⁻ ω, ((min (min (ω (hEdge 0)) (ω (vEdge 0)))
      (min (ω (hEdge (-1, 0))) (ω (vEdge (0, -1)))) : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P < ∞) :
    ∃ μ : PlaneNorm, IsShapeNorm P μ :=
  AhlbergHoffman.Providers.AtomLtHalf.exists_isShapeNorm P F hPF hAtom hMoment
end AhlbergHoffman
