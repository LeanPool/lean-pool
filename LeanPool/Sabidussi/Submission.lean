/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Sabidussi.OrdinaryCircuit
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_loop_sabidussi_compatibility_ordinary.{u_1, u_2} :
    ∀ {V : Type u_1} {E : Type u_2} [Fintype V] [Fintype E]
      [DecidableEq V] [DecidableEq E] {G : Sabidussi.LoopMultigraph V E}
      (T : G.EulerTour),
      (∀ (v : V), 4 ≤ G.degree v) → ∃ (S : G.OrdinaryCircuitDecomposition), S.Compatible T :=
  _root_.Sabidussi.LoopMultigraph.loop_sabidussi_compatibility_ordinary
