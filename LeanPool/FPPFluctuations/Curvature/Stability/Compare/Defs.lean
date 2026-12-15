/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs

/-! The band edge set and its simple crossings for pl:2814–2827. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Edges of the strip whose endpoints lie in the specified transverse band. -/
def bandBox (t h : ℝ) (a : ℤ) (s : ℕ) (w : ℝ) : Set (Edge 1) :=
  {e | e ∈ stripEdgeSet a (a + s) ∧ ∀ x ∈ (e : Sym2 (Vertex 1)), |lineOffset t h x| ≤ w}

/-- A simple walk joining the faces and meeting each face only at its endpoint. -/
def IsBandCrossing (a : ℤ) (s : ℕ) {x y : Vertex 1} (q : (latticeGraph 1).Walk x y) : Prop :=
  q.IsPath ∧ x.1 = a ∧ y.1 = a + s ∧ ∀ z ∈ q.support, (a < z.1 ∧ z.1 < a + s) ∨ z = x ∨ z = y

end FPPCurvature
