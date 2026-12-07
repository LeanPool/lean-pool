/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Config

/-!
# The cost of a walk.

Frozen statement-surface definition. Source: AH-tex 246-250 (pins in `sources/SOURCES.md`).
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman

/-- The cost of a walk: the sum of the weights of its edges, with multiplicity. -/
def walkCost (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) : ℝ≥0 :=
  (p.darts.map fun t => ω ⟨t.edge, t.edge_mem⟩).sum

end AhlbergHoffman
