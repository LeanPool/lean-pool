/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.TseitinPCRSpace.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_terminal_separation.{u_1, u_2} :
    ∀ {V : Type u_1} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (F : Type u_2) [Field F]
      [DecidableEq F], TseitinPCRSpace.TerminalStatement G F :=
  _root_.TseitinPCRSpace.Solution.terminal_separation

public theorem problem_bridgeless.{u_1, u_2} :
    ∀ {V : Type u_1} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (F : Type u_2) [Field F]
      [DecidableEq F], TseitinPCRSpace.BridgelessStatement G F :=
  _root_.TseitinPCRSpace.Solution.bridgeless

public theorem problem_three_edge_connected_strong.{u_1, u_2} :
    ∀ {V : Type u_1} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (F : Type u_2) [Field F]
      [DecidableEq F], TseitinPCRSpace.PCRThreeEdgeConnectedStrongStatement G F :=
  _root_.TseitinPCRSpace.Solution.three_edge_connected_strong
