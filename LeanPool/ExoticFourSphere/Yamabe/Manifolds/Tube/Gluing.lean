/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Tube.Identification
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Space.Smoothness

/-!
# Smooth tubes and gluings
-/

namespace ExoticFourSphere

@[expose] public section

open Set Filter Topology

namespace Yamabe.Manifolds

variable {A B X Y : Type*} [TopologicalSpace A] [Space A]
  [TopologicalSpace B] [Space B] [TopologicalSpace X] [Space X]
  [TopologicalSpace Y] [Space Y]

/-- Smooth tube chart for part of `s`. -/
structure Tube.RegularOn (t : Tube X Y) (s : Set X) : Prop where
  smoothOn : SmoothOn ⊤ t.embedding t.domain
  smoothOn_inv : SmoothOn ⊤ t.inv t.range
  sub : t.range ⊆ s
  nhds : ∀ ⦃x⦄, x ∈ t.range → t.range ∈ 𝓝[s] x

/-- Smooth tube chart. -/
abbrev Tube.Regular (t : Tube X Y) := t.RegularOn univ

/-- Compatible smooth gluing. -/
structure Glue.Regular (g : Glue A B X Y) : Prop where
  regular_leftTube : g.leftTube.Regular
  regular_rightTube : g.rightTube.Regular
  tube : g.tube.Regular
  smooth_left : Smooth ⊤ g.left
  smooth_right : Smooth ⊤ g.right
  smoothOn_left : SmoothOn ⊤ g.leftInv (range g.left)
  smoothOn_right : SmoothOn ⊤ g.rightInv (range g.right)
  closed_left : IsClosed (range g.left)
  closed_right : IsClosed (range g.right)

end Yamabe.Manifolds

end

end ExoticFourSphere
