/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Rado.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_rado_riemannSurface.{u_1} :
    ∀ {X : Type u_1} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
      [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X],
      SecondCountableTopology X :=
  _root_.rado_riemannSurface
