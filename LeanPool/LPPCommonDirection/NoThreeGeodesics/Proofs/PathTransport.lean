/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.PathWeight

/-!
# Finite paths with equal displacements

Viewing a finite path with an equal displacement preserves its vertices and collected weight.
These identities support the finite-path arguments in Lemma 6.2, Lemma A.1, and Remark 4.4 of
*Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/--
Replacing a path's displacement by an equal pair preserves its vertices, as used in Lemma 6.2.
-/
theorem pathCast_vertex {u : Lattice} {d e : ℕ × ℕ} (h : d = e)
    (p : Path u d) (i : Fin (e.1 + e.2 + 1)) :
    (h ▸ p : Path u e).vertex i = p.vertex (h.symm ▸ i) := by
  cases h
  rfl

/--
Replacing a path's displacement by an equal pair preserves its collected weight, as used in
Lemma A.1 and Remark 4.4.
-/
theorem pathCast_weight (ω : Environment) {u : Lattice} {d e : ℕ × ℕ}
    (h : d = e) (p : Path u d) :
    pathWeight ω (h ▸ p : Path u e) = pathWeight ω p := by
  cases h
  rfl

end LPP.NoThreeGeodesics
