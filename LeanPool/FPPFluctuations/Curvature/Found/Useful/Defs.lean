/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Frozen.Curvature.Defs.OrientedCriticalProb
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight

/-! The usefulness hypothesis for planar first-passage percolation. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Hypothesis (U) of planar.tex (pl:117–125). -/
structure UsefulLaw (F : Measure ℝ≥0) [IsProbabilityMeasure F] : Prop where
  exp_moment : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F
  atom_zero : minWeight F = 0 → F {0} < 1 / 2
  atom_min : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb

theorem UsefulLaw.mk' {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (huse₀ : minWeight F = 0 → F {0} < 1 / 2)
    (huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb) :
    UsefulLaw F := ⟨hexp, huse₀, huse⟩

end FPPCurvature
