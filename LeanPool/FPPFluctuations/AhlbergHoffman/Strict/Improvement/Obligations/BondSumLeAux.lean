/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Grid
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-!
# Helper lemmas for `bond_sum_le`

Two elementary facts about grid walks from `0`: the `ℓ¹`-norm of the `j`-th vertex is at most `j`,
and the dart-edges `s(γ.getVert i, γ.getVert (i + 1))` of a path are pairwise distinct.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.BondSumLeAux

open AhlbergHoffman

/-- Adjacent vertices of the grid differ by at most one in `ℓ¹`-norm. -/
theorem grid_adj_l1 {x y : ℤ × ℤ} (h : grid.Adj x y) :
    y.1.natAbs + y.2.natAbs ≤ x.1.natAbs + x.2.natAbs + 1 := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  simp only [grid, SimpleGraph.fromRel_adj, Prod.mk.injEq, Prod.mk_add_mk] at h
  omega

/-- The `j`-th vertex of a grid walk from `0` has `ℓ¹`-norm at most `j`. -/
theorem getVert_l1_le {z : ℤ × ℤ} (γ : grid.Walk 0 z) :
    ∀ j : ℕ, j ≤ γ.length →
      (γ.getVert j).1.natAbs + (γ.getVert j).2.natAbs ≤ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := grid_adj_l1 (γ.adj_getVert_succ (i := j) (by omega))
    omega

/-- The dart-edges of a path are pairwise distinct. -/
theorem edge_injOn {z : ℤ × ℤ} (γ : grid.Walk 0 z) (hγ : γ.IsPath) {i j : ℕ}
    (hi : i < γ.length) (hj : j < γ.length)
    (h : (s(γ.getVert i, γ.getVert (i + 1)) : Sym2 (ℤ × ℤ)) =
      s(γ.getVert j, γ.getVert (j + 1))) : i = j := by
  have hnd := hγ.isTrail.edges_nodup
  have hi' : i < γ.edges.length := by rwa [SimpleGraph.Walk.length_edges]
  have hj' : j < γ.edges.length := by rwa [SimpleGraph.Walk.length_edges]
  rw [← SimpleGraph.Walk.getElem_edges hi', ← SimpleGraph.Walk.getElem_edges hj'] at h
  exact (List.Nodup.getElem_inj_iff hnd).1 h

end AhlbergHoffman.Strict.Improvement.BondSumLeAux
