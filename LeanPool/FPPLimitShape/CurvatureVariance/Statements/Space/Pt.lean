/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Combinatorics.SimpleGraph.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# `CurvatureVariance.Pt`

One of the definitions in which the statements of this library are written: the main theorem
`CurvatureVariance.lintegral_exp_passageTime_le` (Theorem `thm:main`), its corollary
`CurvatureVariance.evariance_passageTime_floorVertex_le_uniform`, the theorem at one direction
`CurvatureVariance.evariance_passageTime_floorVertex_le`, the results the paper cites and their
companions. Each statement and each definition is in a file of its own, and depends only on Mathlib
and on these definitions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace CurvatureVariance

/-- The space `ℝ^d`, `d = m + 1`, with points `(s, y)`, `s ∈ ℝ` the first coordinate and `y ∈ ℝ^m`
the others (as for `Vertex`), as the `L²` product, which carries the Euclidean norm. -/
abbrev Pt (m : ℕ) : Type := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))

end CurvatureVariance
