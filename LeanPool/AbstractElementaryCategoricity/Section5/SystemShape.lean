/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section1.AbstractElementaryClass

/-! # System shape -/

@[expose] public section

namespace AEC
section

universe u

/-- Convention 5.1. A system shape has finitely many vertices and a specification of which
pairs of vertices carry a map. -/
structure SystemShape where
  /-- The type of vertices in a diagram of the chosen shape. -/
  Vertex : Type u
  vertexFinite : Finite Vertex
  /-- The ordered pairs of vertices for which a transition embedding is required. -/
  specified : Vertex → Vertex → Prop

end
end AEC
