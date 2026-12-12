/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CocycleDiagonal
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.SignedPathOrder
import Mathlib.Tactic

/-!
# Diagonal signs and geodesic first steps

The sign of a diagonal cocycle increment determines the first step under either tie rule. These
implications give the local path tests used for competition directions in Remark 4.4 of
*Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open LPPDifferentiability LPP.Busemann LPP.GeodesicGeometry
open scoped LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- The first vertex after the root follows the rule `eq:tiebreak-t` of Section 2.2. -/
theorem signedCocyclePath_one (B : LatticeField) (tieEast : Bool) (u : Lattice) :
    signedCocyclePath B tieEast u 1 = signedCocycleSuccessor B tieEast u := by
  rw [signedCocyclePath_eq_iterate]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

/-- The north-tie rule steps north at a nonpositive diagonal, by Section 2.2, `eq:tiebreak-t`. -/
theorem signedCocyclePath_north_of_diagonal_nonpos
    (B : LatticeField) (hAdd : isAdditive B) (u : Lattice)
    (hDiagonal : diagonalIncrement B u ≤ 0) :
    signedCocyclePath B false u 1 = u + e₂ := by
  have hCompare := (diagonalIncrement_nonpos_iff B hAdd u).mp hDiagonal
  have hNotEast : signedCocycleSuccessor B false u ≠ u + e₁ := by
    intro hEast
    exact (not_lt_of_ge hCompare)
      ((signedCocycleSuccessor_eq_east_iff B false u).mp hEast)
  rw [signedCocyclePath_one]
  exact (signedCocycleSuccessor_step B false u).resolve_left hNotEast

/-- The east-tie rule steps east at a nonnegative diagonal, by Section 2.2, `eq:tiebreak-t`. -/
theorem signedCocyclePath_east_of_diagonal_nonneg
    (B : LatticeField) (hAdd : isAdditive B) (u : Lattice)
    (hDiagonal : 0 ≤ diagonalIncrement B u) :
    signedCocyclePath B true u 1 = u + e₁ := by
  rw [signedCocyclePath_one]
  exact (signedCocycleSuccessor_eq_east_iff B true u).mpr
    ((diagonalIncrement_nonneg_iff B hAdd u).mp hDiagonal)

/-- A north step of the north-tie rule implies a nonpositive diagonal, by `eq:tiebreak-t`. -/
theorem diagonal_nonpos_of_signedCocyclePath_north
    (B : LatticeField) (hAdd : isAdditive B) (u : Lattice)
    (hNorth : signedCocyclePath B false u 1 = u + e₂) :
    diagonalIncrement B u ≤ 0 := by
  apply (diagonalIncrement_nonpos_iff B hAdd u).mpr
  by_contra hNotLe
  have hEast := (signedCocycleSuccessor_eq_east_iff B false u).mpr
    (lt_of_not_ge hNotLe)
  rw [signedCocyclePath_one, hEast] at hNorth
  have hFirst := congrArg Prod.fst hNorth
  simp [latticeNorth] at hFirst

/-- An east step of the east-tie rule implies a nonnegative diagonal, by `eq:tiebreak-t`. -/
theorem diagonal_nonneg_of_signedCocyclePath_east
    (B : LatticeField) (hAdd : isAdditive B) (u : Lattice)
    (hEast : signedCocyclePath B true u 1 = u + e₁) :
    0 ≤ diagonalIncrement B u := by
  apply (diagonalIncrement_nonneg_iff B hAdd u).mpr
  rw [signedCocyclePath_one] at hEast
  exact (signedCocycleSuccessor_eq_east_iff B true u).mp hEast

end LPP.NoThreeGeodesics
