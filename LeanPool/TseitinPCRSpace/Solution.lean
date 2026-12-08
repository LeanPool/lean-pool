/-
Copyright (c) 2026 Yuki Obuchi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuki Obuchi
-/
module

-- Upstream code is MIT-licensed. The entry module includes the license text.
-- Modified for Lean Pool.

public import LeanPool.TseitinPCRSpace.Statement
public import LeanPool.TseitinPCRSpace.MainStrong
public import LeanPool.TseitinPCRSpace.Connectivity

/-!
# The main theorems

Each theorem below proves one statement of `Statement.lean`. `Challenge.lean` restates the
same theorems, with the same names, with the proofs left open.

| theorem | statement | paper |
|---|---|---|
| `three_edge_connected` | `PCRThreeEdgeConnectedStatement` | Corollary D, part 1 |
| `three_edge_connected_strong` | `PCRThreeEdgeConnectedStrongStatement` | Remark 9.2 with `K = 3` |
| `pcr_main` | `PCRMainStatement` | Remark 9.2 |
| `semantic_main` | `SemanticMainStatement` | Proposition 9.1 |
| `terminal_separation` | `TerminalStatement` | Theorem A |
| `semantic_terminal_separation` | `SemanticTerminalStatement` | Theorem 5.1 |
| `bridgeless` | `BridgelessStatement` | Proposition E |
| `cubic_bridgeless` | `CubicBridgelessStatement` | Proposition E, 3-regular case |

The proofs of the last four go through the definitions `IsBalancedCut` (`Terminal.lean`) and
`connExpansion` (`Connectivity.lean`); `balancedTerminalCut_iff` and `connectivityExpansion_eq`
show that they agree with `BalancedTerminalCut` and `connectivityExpansion` of
`Statement.lean`.
-/

@[expose] public section

namespace TseitinPCRSpace

theorem balancedTerminalCut_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) (W : Finset V) (Y : Finset (Edge G)) :
    BalancedTerminalCut G W Y ↔ IsBalancedCut G W Y :=
  Iff.rfl

theorem connectivityExpansion_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) : connectivityExpansion G = connExpansion G := by
  classical
  unfold connectivityExpansion connExpansion IsThirdSplit
  simp only [and_assoc]

namespace Solution

theorem three_edge_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Type*) [Field F] [DecidableEq F] :
    PCRThreeEdgeConnectedStatement G F :=
  pcr_three_edge_connected_assembled G F

theorem three_edge_connected_strong {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Type*) [Field F] [DecidableEq F] :
    PCRThreeEdgeConnectedStrongStatement G F :=
  pcr_three_edge_connected_strong_assembled G F

theorem pcr_main {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Type*) [Field F] [DecidableEq F] :
    PCRMainStatement G F :=
  pcr_main_assembled G F

theorem semantic_main {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : SemanticMainStatement G :=
  semantic_main_assembled G

theorem terminal_separation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Type*) [Field F] [DecidableEq F] :
    TerminalStatement G F := by
  intro χ W s hconn hW R
  exact terminal_semantic_exists G hconn χ W hW s (toSemantic G F χ s R)

theorem semantic_terminal_separation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : SemanticTerminalStatement G := by
  intro χ W s hconn hW R
  exact terminal_semantic_exists G hconn χ W hW s R

theorem bridgeless {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Type*) [Field F] [DecidableEq F] :
    BridgelessStatement G F := by
  intro χ s hconn h2 hN R
  rw [connectivityExpansion_eq]
  exact conn_expansion_le_eight G F hconn h2 hN χ s R

theorem cubic_bridgeless {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Type*) [Field F] [DecidableEq F] :
    CubicBridgelessStatement G F := by
  intro χ s hconn hreg h2 R
  rw [connectivityExpansion_eq]
  exact (cubic_bridgeless_conn_expansion G F hconn hreg h2 χ s R).2

end Solution

end TseitinPCRSpace
