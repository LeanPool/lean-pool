/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Vizing.Corollaries
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_equitable_edge_colouring.{u_1} :
    ∀ {V : Type u_1} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (c : ℕ),
      G.maxDegree + 1 ≤ c →
        ∃ (colour : Sym2 V → Fin c),
          LeanPool.Vizing.ColourClasses.ProperOn G.edgeFinset colour ∧
            LeanPool.Vizing.EquitableDefinitions.IsEquitable G.edgeFinset colour ∧
              ∀ (a : Fin c),
                (LeanPool.Vizing.ColourClasses.colourClass G.edgeFinset colour a).card ≤
                  LeanPool.Vizing.EquitableDefinitions.classCeiling G.edgeFinset.card c :=
  _root_.LeanPool.Vizing.exists_equitable_edge_colouring
