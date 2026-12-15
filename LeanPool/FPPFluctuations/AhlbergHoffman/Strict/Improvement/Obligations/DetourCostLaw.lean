/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.DetourCostLawAux

/-!
# The least route cost has the same law at every bond

Source: Part V, Section 2 ("Translate these routes and rotate them for vertical bonds. Let `W_b` be
the least raw cost of
the four"; `w = E W_b` is written without a bond). The least route cost `W_b` has the same law for
every bond `b`,
horizontal or vertical, at every base vertex. Proof: the four routes of a bond are edge-disjoint,
the weights are iid,
and translation and the quarter turn carry the edge set of the routes at `(0,0)` bijectively onto
that at `u`, route by
route. Used by `meanPassage_lipschitz`, `cappedMinimum_moments` and `proxy_surgery_mean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The detour cost `W_b` of the bond with base end `u` and orientation `vertical` has the law of
the detour cost of the
horizontal bond at the origin (Part V, Section 2). -/
theorem detourCost_law
    (P : Measure Config)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ)
    (u : ℤ × ℤ) (vertical : Bool) :
    P.map (fun ω => detourCost ω u vertical) = P.map (fun ω => detourCost ω 0 false) := by
  exact map_detourCost_eq P F hPF u vertical

end AhlbergHoffman.Strict.Improvement
