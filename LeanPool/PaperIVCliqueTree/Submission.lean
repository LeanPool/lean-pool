/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PaperIVCliqueTree.Gavril
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_isChordal_iff_nonempty_subtreeRepresentation :
    ∀ {V : Type} {G : SimpleGraph V} [Finite V],
      G.IsChordal ↔ Nonempty G.SubtreeRepresentation :=
  _root_.SimpleGraph.isChordal_iff_nonempty_subtreeRepresentation
