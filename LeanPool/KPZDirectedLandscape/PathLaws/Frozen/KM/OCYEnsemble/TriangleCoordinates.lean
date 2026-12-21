/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib

/-! # Triangle coordinates -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

abbrev TriangleCoordinates (N : ℕ) := (Σ k : Fin N, Fin (k.1 + 1)) → ℝ

end PathLaws.Polymer.OCY

end
