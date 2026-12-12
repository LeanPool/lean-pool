/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ChipFiring.ChipFiringWithLean.PalomarSolution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_riemann_roch.{u_1} :
    ∀ {G : ChipFiring.CFGraph.{u_1}},
      ChipFiring.graphConnected G →
        ∀ (D : ChipFiring.CFDiv G) (r rdual : ℤ),
          ChipFiring.rankEq G D r →
            ChipFiring.rankEq G (ChipFiring.canonicalDivisor G - D) rdual →
              r - rdual =
                HAdd.hAdd (α := ℤ) ((ChipFiring.deg : ChipFiring.CFDiv G → ℤ) D : ℤ) 1 -
                  ChipFiring.genus G :=
  _root_.ChipFiring.Propositions.riemann_roch

public theorem problem_clifford.{u_1} :
    ∀ {G : ChipFiring.CFGraph.{u_1}},
      ChipFiring.graphConnected G →
        ∀ (D : ChipFiring.CFDiv G) (r rdual : ℤ),
          ChipFiring.rankEq G D r →
            ChipFiring.rankEq G (ChipFiring.canonicalDivisor G - D) rdual →
              0 ≤ r →
                0 ≤ rdual → (↑r : ℚ) ≤ (↑((ChipFiring.deg : ChipFiring.CFDiv G → ℤ) D) : ℚ) / 2 :=
  _root_.ChipFiring.Propositions.clifford
