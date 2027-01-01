/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity
meta import LeanPoolLinters.Challenge

/-! # C19WardIdentity challenge pair -/

challenge_pair

open LeanDirac Complex C19Ward

/-- The complete V3.7 action is invariant under both independent global phase angles. -/
public theorem problem_action_angle_invariant :
    ∀ {Site Edge : Type} [Fintype Site] [Fintype Edge]
    (s : State Site) (v : Velocity Site)
    (bond : Edge → Bond Site) (t u : ℝ),
    substrateLagrangian 19 1 (angleState t u s)
      (angleVelocity t u v) bond =
      substrateLagrangian 19 1 s v bond :=
  C19Ward.action_angle_invariant
