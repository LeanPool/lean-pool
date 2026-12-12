/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Erdos81PaperIIContrib.Chordal
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_two_nonadj_isSimplicial.{u_1} :
    ∀ {V : Type u_1} {G : SimpleGraph V} [Finite V],
      G.IsChordal →
        G.Connected →
          (¬∀ (u v : V), u ≠ v → G.Adj u v) →
            ∃ x y, x ≠ y ∧ ¬G.Adj x y ∧ G.IsSimplicial x ∧ G.IsSimplicial y :=
  _root_.SimpleGraph.IsChordal.exists_two_nonadj_isSimplicial
