/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Strip.Defs

/-! Edges in the middle half of the slab in pl:2859. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The internal strip edges between the rounded quarter columns. -/
def midHalfEdges (a : ℤ) (n : ℕ) : Set (Edge 1) :=
  stripEdgeSet (a + ((n + 3) / 4 : ℕ)) (a + (3 * n / 4 : ℕ))

end FPPCurvature
