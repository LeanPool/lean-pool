/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.Additive
import Mathlib.Tactic

/-!
# Southeast order of cocycles

The southeast order compares east and north increments in opposite directions. Additivity
transfers this order to diagonal increments, as in Section 2.2 of the common-direction paper.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- At every site, `B` has an east increment at least as large as `C` and a north
increment at most as large as `C`. This is the southeast order on cocycles
in Section 2.2 of the common-direction paper. -/
def cocycleSoutheastLE (B C : Lattice → Lattice → ℝ) : Prop :=
  ∀ x : Lattice,
    C x (x + ((1 : ℤ), (0 : ℤ))) ≤ B x (x + ((1 : ℤ), (0 : ℤ))) ∧
    B x (x + ((0 : ℤ), (1 : ℤ))) ≤ C x (x + ((0 : ℤ), (1 : ℤ)))

/-- Expand the southeast order `eq:order-B` into its two edge inequalities at every site. -/
theorem cocycleSoutheastLE_iff (B C : Lattice → Lattice → ℝ) :
    cocycleSoutheastLE B C ↔
      ∀ x : Lattice,
        C x (x + ((1 : ℤ), (0 : ℤ))) ≤ B x (x + ((1 : ℤ), (0 : ℤ))) ∧
        B x (x + ((0 : ℤ), (1 : ℤ))) ≤ C x (x + ((0 : ℤ), (1 : ℤ))) :=
  Iff.rfl

/-- Reflexivity of the southeast order `eq:order-B` follows from real-order reflexivity. -/
theorem cocycleSoutheastLE_refl (B : Lattice → Lattice → ℝ) :
    cocycleSoutheastLE B B :=
  fun _ => ⟨le_rfl, le_rfl⟩

/-- Transitivity of the southeast order `eq:order-B` follows from real-order transitivity. -/
theorem cocycleSoutheastLE_trans {B C D : Lattice → Lattice → ℝ}
    (hBC : cocycleSoutheastLE B C) (hCD : cocycleSoutheastLE C D) :
    cocycleSoutheastLE B D :=
  fun x => ⟨le_trans (hCD x).1 (hBC x).1, le_trans (hBC x).2 (hCD x).2⟩

/-- For an additive field, the diagonal increment is the north increment minus the east
increment, as noted in Section 2.2 of *Geodesics with a common direction* before `eq:F`. -/
theorem cocycle_diagonal_eq_north_sub_east_of_additive
    (B : Lattice → Lattice → ℝ) (hadd : isAdditive B) (x : Lattice) :
    B (x + ((1 : ℤ), (0 : ℤ))) (x + ((0 : ℤ), (1 : ℤ))) =
      B x (x + ((0 : ℤ), (1 : ℤ))) - B x (x + ((1 : ℤ), (0 : ℤ))) := by
  -- Additivity through the two neighboring sites identifies the diagonal difference.
  have haddAtCorners :=
    hadd x (x + ((1 : ℤ), (0 : ℤ))) (x + ((0 : ℤ), (1 : ℤ)))
  linarith only [haddAtCorners]

/-- Southeast order between additive fields orders their diagonal increments, `eq:diag-mono`. -/
theorem cocycle_diagonal_mono_of_southeastLE
    (B C : Lattice → Lattice → ℝ)
    (haddB : isAdditive B) (haddC : isAdditive C)
    (hBC : cocycleSoutheastLE B C) (x : Lattice) :
    B (x + ((1 : ℤ), (0 : ℤ))) (x + ((0 : ℤ), (1 : ℤ))) ≤
      C (x + ((1 : ℤ), (0 : ℤ))) (x + ((0 : ℤ), (1 : ℤ))) := by
  -- The north edge increases in the order while the east edge decreases.
  have hDiagB := cocycle_diagonal_eq_north_sub_east_of_additive B haddB x
  have hDiagC := cocycle_diagonal_eq_north_sub_east_of_additive C haddC x
  have hNorth := (hBC x).2
  have hEast := (hBC x).1
  linarith only [hDiagB, hDiagC, hNorth, hEast]

end LPP.Busemann
