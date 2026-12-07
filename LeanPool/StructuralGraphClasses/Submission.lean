/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.StructuralGraphClasses.ThresholdCreation
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_isThreshold_iff_nonempty_creationRepresentation.{u_1} :
    ∀ {V : Type u_1} {G : SimpleGraph V} [Finite V],
      G.IsThreshold ↔ Nonempty.{u_1 + 1} G.ThresholdCreationRepresentation :=
  _root_.SimpleGraph.isThreshold_iff_nonempty_creationRepresentation
