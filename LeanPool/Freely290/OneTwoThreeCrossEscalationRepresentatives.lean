/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedOneTwoThreeCrossUpgrades00
public import LeanPool.Freely290.GeneratedOneTwoThreeCrossUpgrades01
public import LeanPool.Freely290.GeneratedOneTwoThreeCrossUpgrades02
public import LeanPool.Freely290.GeneratedOneTwoThreeCrossUpgrades03

/-! # One two three cross escalation representatives -/


@[expose] public section

namespace Freely290

/-- The one two three cross upgrade representatives data used in the quadratic-form certificates.
-/
def oneTwoThreeCrossUpgradeRepresentatives (i : Fin 145) :
    OneTwoThreeCrossUpgradeCertificate :=
  if h : i.val < 40 then oneTwoThreeCrossUpgradeRepresentatives00 ⟨i.val, h⟩
  else
    if h : i.val < 80 then oneTwoThreeCrossUpgradeRepresentatives01 ⟨i.val - 40, by omega⟩
    else
      if h : i.val < 120 then
        oneTwoThreeCrossUpgradeRepresentatives02 ⟨i.val - 80, by omega⟩
      else
        oneTwoThreeCrossUpgradeRepresentatives03
          ⟨i.val - 120, by have hi := i.isLt; omega⟩

/-- Look up the coefficient code by its representative index. -/
def oneTwoThreeCrossUpgradeRepresentativeCodes (i : Fin 145) :
    OneTwoThreeCrossUpgradeCode :=
  (oneTwoThreeCrossUpgradeRepresentatives i).code

theorem oneTwoThreeCrossUpgradeRepresentative_universal (i : Fin 145) :
    Universal
      (oneTwoThreeCrossUpgradeForm (oneTwoThreeCrossUpgradeRepresentativeCodes i)) :=
  (oneTwoThreeCrossUpgradeRepresentatives i).universal

/-- The one two three cross upgrade automorphisms data used in the quadratic-form certificates. -/
def oneTwoThreeCrossUpgradeAutomorphisms : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, -1, -1, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 1, 1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, -1, -1, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, 1, 1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]]

end Freely290
