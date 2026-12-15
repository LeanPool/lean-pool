/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Erdos97ConvexOctagon.Classification
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_erdos97_convex_octagon :
    ∀ {p : Erdos97Octagon.Vertex → Erdos97Octagon.Plane},
      ConvexIndependent ℝ p →
        ∃ (vertex : Erdos97Octagon.Vertex), ¬Erdos97Octagon.HasFourEquidistant p vertex :=
  _root_.Erdos97Octagon.erdos97_convex_octagon
