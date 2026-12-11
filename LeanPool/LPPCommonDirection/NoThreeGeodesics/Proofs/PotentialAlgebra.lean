/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Geometry.CocycleSoutheastOrder
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.CocyclePotential
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.IsDownRightNondecreasing
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.PhiPotential
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.PsiPotential
import Mathlib.Tactic

/-!
# Potential increments of ordered cocycles

Additivity expresses field increments as differences of potentials based at the origin.
Southeast order then makes the potential differences nondecreasing along down-right paths, as
used in Section 5 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open LPPDifferentiability LPP.Busemann

namespace LPP.NoThreeGeodesics

/-- Additivity recovers a field increment from its origin-based potential, `eq:phipsi`. -/
theorem cocyclePotential_sub_eq_field
    (B : LatticeField) (hadd : isAdditive B) (x y : Lattice) :
    cocyclePotential B y - cocyclePotential B x = B x y := by
  -- Apply additivity from the origin to the two endpoints.
  have haddOrigin := hadd (0, 0) x y
  dsimp only [cocyclePotential]
  linarith only [haddOrigin]

private theorem potentialDifference_sub_eq_field
    (B C : LatticeField) (haddB : isAdditive B) (haddC : isAdditive C)
    (x y : Lattice) :
    (cocyclePotential B y - cocyclePotential C y) -
        (cocyclePotential B x - cocyclePotential C x) = B x y - C x y := by
  -- Subtract the two origin-based increment identities.
  have hB := cocyclePotential_sub_eq_field B haddB x y
  have hC := cocyclePotential_sub_eq_field C haddC x y
  linarith only [hB, hC]

/-- The increment of `φ` is the difference of the two field increments, `eq:phipsi`. -/
theorem phiPotential_sub_eq_field
    (B C : LatticeField) (haddB : isAdditive B) (haddC : isAdditive C)
    (x y : Lattice) :
    phiPotential B C y - phiPotential B C x = B x y - C x y := by
  simpa only [phiPotential] using potentialDifference_sub_eq_field B C haddB haddC x y

/-- The increment of `ψ` is the difference of the two field increments, `eq:phipsi`. -/
theorem psiPotential_sub_eq_field
    (B C : LatticeField) (haddB : isAdditive B) (haddC : isAdditive C)
    (x y : Lattice) :
    psiPotential B C y - psiPotential B C x = B x y - C x y := by
  simpa only [psiPotential] using potentialDifference_sub_eq_field B C haddB haddC x y

private theorem potentialDifference_is_down_right_nondecreasing
    (B C : LatticeField) (haddB : isAdditive B) (haddC : isAdditive C)
    (hBC : cocycleSoutheastLE B C) :
    IsDownRightNondecreasing
      (fun x => cocyclePotential B x - cocyclePotential C x) := by
  intro x
  constructor
  · -- The east order makes the potential difference increase to the east.
    change cocyclePotential B x - cocyclePotential C x ≤
      cocyclePotential B (x + ((1 : ℤ), (0 : ℤ))) -
        cocyclePotential C (x + ((1 : ℤ), (0 : ℤ)))
    have hB := cocyclePotential_sub_eq_field B haddB x (x + ((1 : ℤ), (0 : ℤ)))
    have hC := cocyclePotential_sub_eq_field C haddC x (x + ((1 : ℤ), (0 : ℤ)))
    have hOrder := (hBC x).1
    linarith only [hB, hC, hOrder]
  · -- The north order gives the increase when moving one site south.
    change cocyclePotential B x - cocyclePotential C x ≤
      cocyclePotential B (x - ((0 : ℤ), (1 : ℤ))) -
        cocyclePotential C (x - ((0 : ℤ), (1 : ℤ)))
    have hB :=
      cocyclePotential_sub_eq_field B haddB (x - ((0 : ℤ), (1 : ℤ))) x
    have hC :=
      cocyclePotential_sub_eq_field C haddC (x - ((0 : ℤ), (1 : ℤ))) x
    have hOrder := (hBC (x - ((0 : ℤ), (1 : ℤ)))).2
    have hSite : x - ((0 : ℤ), (1 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = x :=
      sub_add_cancel _ _
    rw [hSite] at hOrder
    linarith only [hB, hC, hOrder]

/-- A southeast ordered additive pair has a down-right nondecreasing `φ`, `eq:phipsi`. -/
theorem phiPotential_is_down_right_nondecreasing
    (B C : LatticeField) (haddB : isAdditive B) (haddC : isAdditive C)
    (hBC : cocycleSoutheastLE B C) :
    IsDownRightNondecreasing (phiPotential B C) := by
  change IsDownRightNondecreasing
    (fun x => cocyclePotential B x - cocyclePotential C x)
  exact potentialDifference_is_down_right_nondecreasing B C haddB haddC hBC

/-- A southeast ordered additive pair has a down-right nondecreasing `ψ`, `eq:phipsi`. -/
theorem psiPotential_is_down_right_nondecreasing
    (B C : LatticeField) (haddB : isAdditive B) (haddC : isAdditive C)
    (hBC : cocycleSoutheastLE B C) :
    IsDownRightNondecreasing (psiPotential B C) := by
  change IsDownRightNondecreasing
    (fun x => cocyclePotential B x - cocyclePotential C x)
  exact potentialDifference_is_down_right_nondecreasing B C haddB haddC hBC

end LPP.NoThreeGeodesics
