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
# Helpers for `cappedSuffix_step`

The cost of the suffix `γ.drop j` of a walk is the sum of the weights along `γ.darts.drop j`
(`walkCost_drop_eq_sum`). Splitting off the first dart of that list gives the weight of the bond
traversed at step `j` plus the cost of `γ.drop (j + 1)` (`walkCost_drop_succ`), and since weights
are
nonnegative the cost of the suffix is nonincreasing in `j` (`walkCost_drop_anti`). The bond
traversed at
step `j` is identified with `hEdge u` or `vEdge u` by `edge_dart_getElem_eq`.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

open AhlbergHoffman

/-- The cost of a suffix is the sum of the weights along the dart list with the first `j` darts
removed.
-/
theorem walkCost_drop_eq_sum (ω : Config) {x y : ℤ × ℤ} (γ : grid.Walk x y) (j : ℕ) :
    walkCost ω (γ.drop j) = ((γ.darts.drop j).map fun t => ω ⟨t.edge, t.edge_mem⟩).sum := by
  unfold walkCost
  rw [SimpleGraph.Walk.darts_drop]

/-- The cost of `γ.drop j` splits off the weight of the dart at index `j`. -/
theorem walkCost_drop_succ (ω : Config) {x y : ℤ × ℤ} (γ : grid.Walk x y) {j : ℕ}
    (hj : j < γ.length) :
    walkCost ω (γ.drop j) =
      ω ⟨(γ.darts[j]'(by rwa [SimpleGraph.Walk.length_darts])).edge, SimpleGraph.Dart.edge_mem _⟩ +
        walkCost ω (γ.drop (j + 1)) := by
  have hj' : j < γ.darts.length := by rwa [SimpleGraph.Walk.length_darts]
  rw [walkCost_drop_eq_sum, walkCost_drop_eq_sum, List.drop_eq_getElem_cons hj', List.map_cons,
    List.sum_cons]

/-- Suffix costs are nonincreasing: the weights are nonnegative. -/
theorem walkCost_drop_anti (ω : Config) {x y : ℤ × ℤ} (γ : grid.Walk x y) {j j' : ℕ}
    (h : j ≤ j') : walkCost ω (γ.drop j') ≤ walkCost ω (γ.drop j) := by
  rw [walkCost_drop_eq_sum, walkCost_drop_eq_sum]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  set f : SimpleGraph.Dart grid → ℝ≥0 := fun t => ω ⟨t.edge, t.edge_mem⟩ with hf
  have hsplit : (γ.darts.drop j) = (γ.darts.drop j).take k ++ (γ.darts.drop j).drop k :=
    (List.take_append_drop k _).symm
  have hdrop : γ.darts.drop (j + k) = (γ.darts.drop j).drop k := by
    rw [List.drop_drop, Nat.add_comm]
  rw [hdrop]
  conv_rhs => rw [hsplit]
  rw [List.map_append, List.sum_append]
  exact le_add_self

/-- The bond at index `j` of a walk is `hEdge u` or `vEdge u` when its ends are `u` and `u + (1,0)`
or
`u + (0,1)` in either order. -/
theorem edge_dart_getElem_eq {x y : ℤ × ℤ} (γ : grid.Walk x y) {j : ℕ} (hj : j < γ.darts.length)
    (u : ℤ × ℤ) (o : Bool)
    (hbond : (γ.getVert j = u ∧ γ.getVert (j + 1) = u + (cond o (0, 1) (1, 0) : ℤ × ℤ)) ∨
      (γ.getVert j = u + (cond o (0, 1) (1, 0) : ℤ × ℤ) ∧ γ.getVert (j + 1) = u)) :
    (γ.darts[j]).edge = (cond o (vEdge u) (hEdge u)).val := by
  rw [SimpleGraph.Walk.darts_getElem_eq_getVert]
  cases o <;>
  · rcases hbond with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [vEdge, hEdge, SimpleGraph.Dart.edge, h1, h2]
    · simp [vEdge, hEdge, SimpleGraph.Dart.edge, h1, h2, Sym2.eq_swap]

end AhlbergHoffman.Strict.Improvement
