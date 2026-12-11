/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Quadrant
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# To quadrant

Retraction used solely to express local calculus at interior points.
-/

@[expose] public section

open scoped NNReal

namespace LPPDifferentiability

/-- Retraction used solely to express local calculus at interior points. -/
def toQuadrant (x : ℝ × ℝ) : Quadrant := (x.1.toNNReal, x.2.toNNReal)

end LPPDifferentiability
