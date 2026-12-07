/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GraphColouringMatching.Basic
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_matchingDecomposition_lineGraphColoring.{u_1, u_2} :
    ∀ {V : Type u_1} {C : Type u_2} {G : SimpleGraph V} (D : G.MatchingDecomposition C),
      D.lineGraphColoring.matchingDecomposition = D :=
  _root_.SimpleGraph.MatchingDecomposition.matchingDecomposition_lineGraphColoring

public theorem problem_lineGraphColoring_matchingDecomposition.{u_1, u_2} :
    ∀ {V : Type u_1} {C : Type u_2} {G : SimpleGraph V} (K : G.lineGraph.Coloring C),
      K.matchingDecomposition.lineGraphColoring = K :=
  _root_.SimpleGraph.Coloring.lineGraphColoring_matchingDecomposition
