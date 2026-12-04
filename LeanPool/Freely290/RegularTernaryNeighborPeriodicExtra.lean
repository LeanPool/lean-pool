/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RegularDiagonalPeriodic
public import LeanPool.Freely290.OneOneTwoNeighborThree
public import LeanPool.Freely290.OneTwoThreeNeighborEleven

/-! Periodic source criteria retaining the actual candidate17/19 matrices. -/

@[expose] public section
namespace Freely290

/-- The one one two neighbor three periodic data used in the quadratic-form certificates. -/
def oneOneTwoNeighborThreePeriodic :
    PeriodicTernaryRepresentation oneOneTwoNeighborThreeMatrix where
  modulus := 16
  modulus_pos := by decide
  good := (regularDiagonalPeriodic .oneOneTwo).good
  periodic := (regularDiagonalPeriodic .oneOneTwo).periodic
  represents n hn := by
    change Represents oneOneTwoNeighborThree n
    have hr := (regularDiagonalPeriodic .oneOneTwo).represents n hn
    rw [regularDiagonalMatrix_form] at hr
    exact (oneOneTwoNeighborThree_represents_iff n).mpr hr

/-- The one two three neighbor eleven periodic data used in the quadratic-form certificates. -/
def oneTwoThreeNeighborElevenPeriodic :
    PeriodicTernaryRepresentation oneTwoThreeNeighborElevenMatrix where
  modulus := 16
  modulus_pos := by decide
  good := (regularDiagonalPeriodic .oneTwoThree).good
  periodic := (regularDiagonalPeriodic .oneTwoThree).periodic
  represents n hn := by
    change Represents oneTwoThreeNeighborEleven n
    have hr := (regularDiagonalPeriodic .oneTwoThree).represents n hn
    rw [regularDiagonalMatrix_form] at hr
    exact (oneTwoThreeNeighborEleven_represents_oneTwoThree_iff n).mpr hr

end Freely290
