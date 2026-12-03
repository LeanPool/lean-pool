/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneThreeNeighborSevenTail
public import LeanPool.Freely290.RegularDiagonalPeriodic

/-! A proved periodic source on candidate 15's actual integral lattice. -/

@[expose] public section
namespace Freely290

/-- The one one three neighbor seven periodic data used in the quadratic-form certificates. -/
def oneOneThreeNeighborSevenPeriodic :
    PeriodicTernaryRepresentation oneOneThreeNeighborSevenMatrix where
  modulus := 9
  modulus_pos := by decide
  good := (regularDiagonalPeriodic .oneOneThree).good
  periodic := (regularDiagonalPeriodic .oneOneThree).periodic
  represents n hn := by
    change Represents oneOneThreeNeighborSeven n
    apply (oneOneThreeNeighborSeven_represents_oneOneThree_iff n).mpr
    have h := (regularDiagonalPeriodic .oneOneThree).represents n hn
    rw [regularDiagonalMatrix_form] at h
    exact h

end Freely290
