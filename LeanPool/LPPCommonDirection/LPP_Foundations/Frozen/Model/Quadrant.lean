/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Quadrant

The closed positive quadrant, the actual domain of the shape.
-/

@[expose] public section

open scoped NNReal

namespace LPPDifferentiability

/-- The closed positive quadrant, the actual domain of the shape. -/
abbrev Quadrant := ℝ≥0 × ℝ≥0

end LPPDifferentiability
