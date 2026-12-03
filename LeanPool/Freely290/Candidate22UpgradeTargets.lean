/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborTwentyTwoEscalationCore

/-! # Candidate 22 upgrade targets

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

/-- The one two five neighbor twenty two upgrade known target data used in the quadratic-form
certificates.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeKnownTarget : Fin 13 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![1, 0, -2], ![0, 1, -1], ![0, 0, 3]], ![![1, 1, -2], ![0, 2, -2], ![0, 0, 3]],
    ![![1, 1, -2], ![0, 2, -1], ![0, 0, 3]], ![![1, 0, -3], ![0, 2, -2], ![0, 0, 5]],
    ![![1, 0, -3], ![0, 2, -1], ![0, 0, 5]], ![![1, 0, -3], ![0, 2, 0], ![0, 0, 5]],
    ![![1, 0, 0], ![0, 2, -5], ![0, 0, 5]], ![![1, 0, 0], ![0, 2, -2], ![0, 0, 5]],
    ![![1, 0, 0], ![0, 1, 0], ![0, 0, 3]], ![![1, 0, 0], ![0, 2, 0], ![0, 0, 2]],
    ![![1, 0, 0], ![0, 2, 0], ![0, 0, 3]], ![![1, 0, 0], ![0, 2, 0], ![0, 0, 4]],
    ![![1, 0, 0], ![0, 2, 0], ![0, 0, 5]]]

/-- Certificate table entries 0 through 7. -/
def oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows00 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, -2], ![0, 2, -2, 0], ![0, 0, 5, -4], ![0, 0, 0, 7]],
    ![![1, 0, -2, 0], ![0, 2, -2, -5], ![0, 0, 5, 2], ![0, 0, 0, 7]],
    ![![1, 0, -2, 0], ![0, 2, -2, -1], ![0, 0, 5, -2], ![0, 0, 0, 7]],
    ![![1, 0, -2, 0], ![0, 2, -2, -2], ![0, 0, 5, 0], ![0, 0, 0, 7]],
    ![![1, 0, -2, -3], ![0, 2, -2, -2], ![0, 0, 5, 0], ![0, 0, 0, 7]],
    ![![1, 0, -2, -2], ![0, 2, -2, -3], ![0, 0, 5, -1], ![0, 0, 0, 7]],
    ![![1, 0, -2, -1], ![0, 2, -2, 0], ![0, 0, 5, -2], ![0, 0, 0, 7]],
    ![![1, 0, -2, -3], ![0, 2, -2, -2], ![0, 0, 5, 2], ![0, 0, 0, 7]]]

/-- Certificate table entries 8 through 15. -/
def oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows01 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, -3], ![0, 2, -2, -1], ![0, 0, 5, 3], ![0, 0, 0, 7]],
    ![![1, 0, -2, 0], ![0, 2, -2, -1], ![0, 0, 5, 0], ![0, 0, 0, 7]],
    ![![1, 0, -2, -3], ![0, 2, -2, -1], ![0, 0, 5, 1], ![0, 0, 0, 7]],
    ![![1, 0, -2, -2], ![0, 2, -2, -3], ![0, 0, 5, 2], ![0, 0, 0, 7]],
    ![![1, 0, -2, 0], ![0, 2, -2, -5], ![0, 0, 5, -1], ![0, 0, 0, 7]],
    ![![1, 0, -2, -1], ![0, 2, -2, -3], ![0, 0, 5, 1], ![0, 0, 0, 7]],
    ![![1, 0, -2, -3], ![0, 2, -2, -1], ![0, 0, 5, 0], ![0, 0, 0, 7]],
    ![![1, 0, -2, 0], ![0, 2, -2, -1], ![0, 0, 5, -3], ![0, 0, 0, 7]]]

/-- Certificate table entries 16 through 23. -/
def oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows02 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, -3], ![0, 2, -2, -2], ![0, 0, 5, 3], ![0, 0, 0, 7]],
    ![![1, 0, -2, -1], ![0, 2, -2, 0], ![0, 0, 5, 1], ![0, 0, 0, 7]],
    ![![1, 0, -2, -4], ![0, 2, -2, -2], ![0, 0, 5, 5], ![0, 0, 0, 7]],
    ![![1, 0, -2, -4], ![0, 2, -2, -1], ![0, 0, 5, 1], ![0, 0, 0, 7]],
    ![![1, 0, -2, -4], ![0, 2, -2, -1], ![0, 0, 5, 2], ![0, 0, 0, 7]],
    ![![1, 0, -2, -4], ![0, 2, -2, -1], ![0, 0, 5, 3], ![0, 0, 0, 7]],
    ![![1, 0, -2, -4], ![0, 2, -2, -1], ![0, 0, 5, 4], ![0, 0, 0, 7]],
    ![![1, 0, -2, -3], ![0, 2, -2, -3], ![0, 0, 5, 1], ![0, 0, 0, 7]]]

/-- Certificate table entries 24 through 31. -/
def oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows03 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, -3], ![0, 2, -2, -3], ![0, 0, 5, 2], ![0, 0, 0, 7]],
    ![![1, 0, -2, -3], ![0, 2, -2, -3], ![0, 0, 5, 3], ![0, 0, 0, 7]],
    ![![1, 0, -2, -3], ![0, 2, -2, -3], ![0, 0, 5, 4], ![0, 0, 0, 7]],
    ![![1, 0, -2, -3], ![0, 2, -2, -2], ![0, 0, 5, 1], ![0, 0, 0, 7]],
    ![![1, 0, -2, -3], ![0, 2, -2, -2], ![0, 0, 5, 4], ![0, 0, 0, 7]],
    ![![1, 0, -2, -3], ![0, 2, -2, -1], ![0, 0, 5, 2], ![0, 0, 0, 7]],
    ![![1, 0, -2, -3], ![0, 2, -2, 0], ![0, 0, 5, -2], ![0, 0, 0, 7]],
    ![![1, 0, -2, -3], ![0, 2, -2, 0], ![0, 0, 5, 0], ![0, 0, 0, 7]]]

/-- Certificate table entries 32 through 39. -/
def oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows04 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, -3], ![0, 2, -2, 0], ![0, 0, 5, 1], ![0, 0, 0, 7]],
    ![![1, 0, -2, -3], ![0, 2, -2, 0], ![0, 0, 5, 2], ![0, 0, 0, 7]],
    ![![1, 0, -2, -3], ![0, 2, -2, 0], ![0, 0, 5, 3], ![0, 0, 0, 7]],
    ![![1, 0, -2, -2], ![0, 2, -2, -3], ![0, 0, 5, 0], ![0, 0, 0, 7]],
    ![![1, 0, -2, -2], ![0, 2, -2, -3], ![0, 0, 5, 1], ![0, 0, 0, 7]],
    ![![1, 0, -2, -2], ![0, 2, -2, -3], ![0, 0, 5, 3], ![0, 0, 0, 7]],
    ![![1, 0, -2, -2], ![0, 2, -2, -2], ![0, 0, 5, 0], ![0, 0, 0, 7]],
    ![![1, 0, -2, -2], ![0, 2, -2, -2], ![0, 0, 5, 1], ![0, 0, 0, 7]]]

/-- Certificate table entries 40 through 47. -/
def oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows05 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, -2], ![0, 2, -2, -2], ![0, 0, 5, 2], ![0, 0, 0, 7]],
    ![![1, 0, -2, -2], ![0, 2, -2, -2], ![0, 0, 5, 3], ![0, 0, 0, 7]],
    ![![1, 0, -2, -2], ![0, 2, -2, -1], ![0, 0, 5, -3], ![0, 0, 0, 7]],
    ![![1, 0, -2, -2], ![0, 2, -2, -1], ![0, 0, 5, -1], ![0, 0, 0, 7]],
    ![![1, 0, -2, -2], ![0, 2, -2, -1], ![0, 0, 5, 0], ![0, 0, 0, 7]],
    ![![1, 0, -2, -2], ![0, 2, -2, -1], ![0, 0, 5, 1], ![0, 0, 0, 7]],
    ![![1, 0, -2, -2], ![0, 2, -2, -1], ![0, 0, 5, 2], ![0, 0, 0, 7]],
    ![![1, 0, -2, -2], ![0, 2, -2, 0], ![0, 0, 5, -1], ![0, 0, 0, 7]]]

/-- Certificate table entries 48 through 55. -/
def oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows06 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, -2], ![0, 2, -2, 0], ![0, 0, 5, 0], ![0, 0, 0, 7]],
    ![![1, 0, -2, -2], ![0, 2, -2, 0], ![0, 0, 5, 1], ![0, 0, 0, 7]],
    ![![1, 0, -2, -2], ![0, 2, -2, 0], ![0, 0, 5, 2], ![0, 0, 0, 7]],
    ![![1, 0, -2, -1], ![0, 2, -2, -3], ![0, 0, 5, -1], ![0, 0, 0, 7]],
    ![![1, 0, -2, -1], ![0, 2, -2, -3], ![0, 0, 5, 0], ![0, 0, 0, 7]],
    ![![1, 0, -2, -1], ![0, 2, -2, -3], ![0, 0, 5, 2], ![0, 0, 0, 7]],
    ![![1, 0, -2, -1], ![0, 2, -2, -2], ![0, 0, 5, -4], ![0, 0, 0, 7]],
    ![![1, 0, -2, -1], ![0, 2, -2, -2], ![0, 0, 5, -2], ![0, 0, 0, 7]]]

/-- Certificate table entries 56 through 63. -/
def oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows07 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, -1], ![0, 2, -2, -2], ![0, 0, 5, -1], ![0, 0, 0, 7]],
    ![![1, 0, -2, -1], ![0, 2, -2, -2], ![0, 0, 5, 0], ![0, 0, 0, 7]],
    ![![1, 0, -2, -1], ![0, 2, -2, -2], ![0, 0, 5, 1], ![0, 0, 0, 7]],
    ![![1, 0, -2, -1], ![0, 2, -2, -2], ![0, 0, 5, 2], ![0, 0, 0, 7]],
    ![![1, 0, -2, -1], ![0, 2, -2, -1], ![0, 0, 5, -2], ![0, 0, 0, 7]],
    ![![1, 0, -2, -1], ![0, 2, -2, -1], ![0, 0, 5, -1], ![0, 0, 0, 7]],
    ![![1, 0, -2, -1], ![0, 2, -2, -1], ![0, 0, 5, 0], ![0, 0, 0, 7]],
    ![![1, 0, -2, -1], ![0, 2, -2, -1], ![0, 0, 5, 1], ![0, 0, 0, 7]]]

/-- Certificate table entries 64 through 71. -/
def oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows08 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, -1], ![0, 2, -2, 0], ![0, 0, 5, -6], ![0, 0, 0, 7]],
    ![![1, 0, -2, -1], ![0, 2, -2, 0], ![0, 0, 5, -4], ![0, 0, 0, 7]],
    ![![1, 0, -2, -1], ![0, 2, -2, 0], ![0, 0, 5, -1], ![0, 0, 0, 7]],
    ![![1, 0, -2, -1], ![0, 2, -2, 0], ![0, 0, 5, 0], ![0, 0, 0, 7]],
    ![![1, 0, -2, 0], ![0, 2, -2, -2], ![0, 0, 5, -2], ![0, 0, 0, 7]],
    ![![1, 0, -2, 0], ![0, 2, -2, -2], ![0, 0, 5, -1], ![0, 0, 0, 7]],
    ![![1, 0, -2, 0], ![0, 2, -2, -2], ![0, 0, 5, 1], ![0, 0, 0, 7]],
    ![![1, 0, -2, 0], ![0, 2, -2, -1], ![0, 0, 5, -1], ![0, 0, 0, 7]]]

/-- Certificate table entries 72 through 76. -/
def oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows09 : Fin 5 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, 0], ![0, 2, -2, 0], ![0, 0, 5, -7], ![0, 0, 0, 7]],
    ![![1, 0, -2, 0], ![0, 2, -2, 0], ![0, 0, 5, -3], ![0, 0, 0, 7]],
    ![![1, 0, -2, 0], ![0, 2, -2, 0], ![0, 0, 5, -2], ![0, 0, 0, 7]],
    ![![1, 0, -2, 0], ![0, 2, -2, 0], ![0, 0, 5, -1], ![0, 0, 0, 7]],
    ![![1, 0, -2, 0], ![0, 2, -2, 0], ![0, 0, 5, 0], ![0, 0, 0, 7]]]

/-- The one two five neighbor twenty two upgrade quad target data used in the quadratic-form
certificates.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget : Fin 77 → Matrix (Fin 4) (Fin 4) ℤ :=
  Fin.append
    (Fin.append
      (Fin.append
        oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows00
        oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows01)
      (Fin.append
        oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows02
        (Fin.append
          oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows03
          oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows04)))
    (Fin.append
      (Fin.append
        oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows05
        oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows06)
      (Fin.append
        oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows07
        (Fin.append
          oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows08
          oneTwoFiveNeighborTwentyTwoUpgradeQuadTargetRows09)))

/-- The supplied integer witnesses for one two five neighbor twenty two upgrade subform. -/
abbrev OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  (Fin 13 × Matrix (Fin 4) (Fin 3) ℤ) ⊕ (Fin 77 × Matrix (Fin 4) (Fin 4) ℤ)

/-- The condition checked during replay of the one two five neighbor twenty two upgrade subform
certificate.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck
    (c : OneTwoFiveNeighborTwentyTwoUpgradeCode)
    (w : OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness) : Bool :=
  match w with
  | .inl (i, T) =>
    matrixSubformCheck (oneTwoFiveNeighborTwentyTwoUpgradeMatrix c)
      (oneTwoFiveNeighborTwentyTwoUpgradeKnownTarget i) T
  | .inr (i, T) =>
    matrixSubformCheck (oneTwoFiveNeighborTwentyTwoUpgradeMatrix c)
      (oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget i) T

end Freely290
