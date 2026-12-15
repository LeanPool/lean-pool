/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.WalkCost
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.HEdge
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.VEdge

/-!
# Helpers for `surgery_step_light`

Appending one dart to a walk adds the weight of its bond to the cost of the walk (`walkCost_concat`)
and one to its length. The bond between consecutive vertices `γ.getVert j` and `γ.getVert (j + 1)`
of a
walk is `hEdge u` or `vEdge u` when its ends are `u` and `u + (1,0)` or `u + (0,1)` in either order
(`edge_getVert_eq`).
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

open AhlbergHoffman

/-- Appending a dart adds the weight of its bond to the cost of a walk. -/
theorem walkCost_concat (ω : Config) {x y z : ℤ × ℤ} (p : grid.Walk x y) (h : grid.Adj y z) :
    walkCost ω (p.concat h) = walkCost ω p + ω ⟨s(y, z), h⟩ := by
  simp only [walkCost, SimpleGraph.Walk.darts_concat, List.concat_eq_append,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  rfl

/-- The bond between consecutive vertices of a walk is `hEdge u` or `vEdge u` when its ends are `u`
and
`u + (1,0)` or `u + (0,1)` in either order. -/
theorem edge_getVert_eq {x y : ℤ × ℤ} (γ : grid.Walk x y) (j : ℕ)
    (h : grid.Adj (γ.getVert j) (γ.getVert (j + 1)))
    (u : ℤ × ℤ) (o : Bool)
    (hbond : (γ.getVert j = u ∧ γ.getVert (j + 1) = u + (cond o (0, 1) (1, 0) : ℤ × ℤ)) ∨
      (γ.getVert j = u + (cond o (0, 1) (1, 0) : ℤ × ℤ) ∧ γ.getVert (j + 1) = u)) :
    (⟨s(γ.getVert j, γ.getVert (j + 1)), h⟩ : Edge) = cond o (vEdge u) (hEdge u) := by
  apply Subtype.ext
  cases o <;>
  · rcases hbond with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [vEdge, hEdge, h1, h2]
    · simp [vEdge, hEdge, h1, h2, Sym2.eq_swap]

end AhlbergHoffman.Strict.Improvement
