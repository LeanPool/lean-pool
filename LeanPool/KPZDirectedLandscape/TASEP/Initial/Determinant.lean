/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Config.Coordinates
public import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Probability.ConditionalProbability

/-! The finite TASEP determinant in the increasing spatial order of Schütz §2
and BFPS Lemma 3.1. Both configuration labels are reversed from `Config`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The Schütz determinant, also defined for coordinate vectors outside the chamber. -/
noncomputable def schutzDet {N : ℕ} (t : ℝ≥0) (y : Config N) (x : Fin N → ℤ) : ℝ :=
  Matrix.det (fun i j : Fin N =>
    schutzF ((i.val : ℤ) - j.val) t (x i.rev - y.val j.rev))

end KPZDirectedLandscape.TASEP
