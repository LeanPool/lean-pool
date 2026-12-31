/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.RecoveringCocycle
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeEast
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeNorth
public import LeanPool.LPPCommonDirection.Busemann.Geometry.CocycleSoutheastOrder
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.RecoveryRecursionLocal
import Mathlib.Tactic

/-!
# Diagonal increments of recovering cocycles

A diagonal cocycle increment is the north increment minus the east increment. Its sign compares
outgoing edges, and recovery gives a recursion for neighboring diagonal increments. This
supports Lemma 7.1 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open LPPDifferentiability LPP.Busemann
open scoped LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- The diagonal increment from the east site to the north site, as in `eq:F`. -/
def diagonalIncrement (B : LatticeField) (x : Lattice) : ℝ :=
  B (x + e₁) (x + e₂)

/-- Additivity writes the diagonal increment as north minus east (Section 2.2, before `eq:F`). -/
theorem diagonalIncrement_eq_north_sub_east
    (B : LatticeField) (hAdd : isAdditive B) (x : Lattice) :
    diagonalIncrement B x = B x (x + e₂) - B x (x + e₁) := by
  simpa only [diagonalIncrement] using
    cocycle_diagonal_eq_north_sub_east_of_additive B hAdd x

/-- A nonpositive diagonal increment means the north increment is at most the east increment
(Section 2.2, before `eq:F`). -/
theorem diagonalIncrement_nonpos_iff
    (B : LatticeField) (hAdd : isAdditive B) (x : Lattice) :
    diagonalIncrement B x ≤ 0 ↔ B x (x + e₂) ≤ B x (x + e₁) := by
  rw [diagonalIncrement_eq_north_sub_east B hAdd x]
  exact sub_nonpos

/-- A nonnegative diagonal increment means the east increment is at most the north increment
(Section 2.2, before `eq:F`). -/
theorem diagonalIncrement_nonneg_iff
    (B : LatticeField) (hAdd : isAdditive B) (x : Lattice) :
    0 ≤ diagonalIncrement B x ↔ B x (x + e₁) ≤ B x (x + e₂) := by
  rw [diagonalIncrement_eq_north_sub_east B hAdd x]
  exact sub_nonneg

/-- Southeast order compares diagonal increments of additive fields, `eq:diag-mono`. -/
theorem diagonalIncrement_mono_of_cocycleSoutheastLE
    (B C : LatticeField) (hAddB : isAdditive B) (hAddC : isAdditive C)
    (hOrder : cocycleSoutheastLE B C) (x : Lattice) :
    diagonalIncrement B x ≤ diagonalIncrement C x := by
  simpa only [diagonalIncrement] using
    cocycle_diagonal_mono_of_southeastLE B C hAddB hAddC hOrder x

/-- The recovery recursion for diagonal increments, `eq:rec`. -/
theorem recoveringCocycle_diagonalIncrement_recursion
    (ω : WeightEnvironment) (B : RecoveringCocycle ω) (x : Lattice) :
    diagonalIncrement B.val x =
      ω (x + e₁) - ω (x + e₂) +
        max (diagonalIncrement B.val (x + e₁)) 0 -
        max (-diagonalIncrement B.val (x + e₂)) 0 := by
  have hSwitch : x + e₂ + e₁ = x + e₁ + e₂ := add_right_comm x e₂ e₁
  simpa only [diagonalIncrement, hSwitch] using
    recovering_cocycle_diagonal_recursion ω B x

end LPP.NoThreeGeodesics
