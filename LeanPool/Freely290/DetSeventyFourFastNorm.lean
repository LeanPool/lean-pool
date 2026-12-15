/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourPeriodicFamily

/-! # Det seventy four fast norm -/

@[expose] public section
namespace Freely290

/-- Use the five nonzero terms when evaluating the family on a residue chart. -/
def detSeventyFourFastNorm0 (x : Fin 3 → ℤ) : ℤ :=
  let a := x 0
  let b := x 1
  let c := x 2
  a^2 + 2*b^2 - a*c - b*c + 5*c^2

/-- The det seventy four fast norm 1 data used in the quadratic-form certificates. -/
def detSeventyFourFastNorm1 (x : Fin 3 → ℤ) : ℤ :=
  let a := x 0
  let b := x 1
  let c := x 2
  2*a^2 + a*b + 2*b^2 + 2*a*c + 3*c^2

theorem detSeventyFourFastNorm0_eq (x : Fin 3 → ℤ) :
    detSeventyFourFastNorm0 x = matrixValue (detSeventyFourFamilySources 0) x := by
  rw [matrixValue_eq_form]
  exact (oneTwoFiveNeighborThirtySeven_apply x).symm

theorem detSeventyFourFastNorm1_eq (x : Fin 3 → ℤ) :
    detSeventyFourFastNorm1 x = matrixValue (detSeventyFourFamilySources 1) x := by
  rw [matrixValue_eq_form]
  exact (twoTwoThreeCrossThirtySeven_apply x).symm

end Freely290
