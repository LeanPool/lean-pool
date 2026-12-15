/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeCrossNeighborFourteenEscalationCore

/-! # Generated one two three cross neighbor fourteen upgrades 15

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- Escalation code for representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 5, 12)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![4, -3, 0, 1], ![0, 0, 0, 3], ![2, -1, 3, 1],
          ![0, 1, 4, 1], ![0, 0, 0, 4], ![4, -4, 3, 1], ![0, 0, 5, 1], ![8, -6, 0, 2],
          ![5, -4, 4, 1], ![4, -3, 5, 1], ![7, -1, 5, 1], ![5, -6, 4, 1], ![0, 0, 0, 6],
          ![6, -8, 3, 1], ![4, -6, 5, 1], ![4, -2, 6, 2], ![0, 1, 8, 1], ![0, 0, 0, 7],
          ![10, -9, 3, 1], ![12, -9, 0, 3], ![0, 2, 8, 2], ![14, -3, 5, 1],
          ![4, -4, 8, 1], ![0, 0, 0, 8], ![5, 4, 9, 1], ![4, -3, 9, 1], ![4, -6, 8, 1],
          ![5, -4, 9, 1], ![8, -8, 6, 2], ![9, -11, 5, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 9], ![0, 0, 10, 2], ![7, -8, 8, 1], ![10, -12, 5, 1], ![6, -7, 9, 1],
          ![5, -2, 11, 1], ![16, -12, 0, 4], ![6, -3, 9, 3], ![7, -3, 11, 1],
          ![10, -8, 8, 2], ![7, -7, 10, 1], ![9, -9, 9, 1], ![4, -8, 10, 1],
          ![15, -9, 8, 1], ![8, -6, 10, 2], ![5, -7, 11, 1], ![0, 0, 0, 11],
          ![14, -2, 10, 2], ![0, 3, 12, 3], ![11, -11, 9, 1], ![6, -3, 13, 1],
          ![5, -4, 13, 1], ![10, -12, 8, 2], ![12, -8, 11, 1], ![15, -11, 9, 1],
          ![0, 0, 0, 12], ![4, -3, 14, 1], ![13, -9, 11, 1], ![4, -4, 14, 1],
          ![15, -14, 8, 1], ![12, -16, 6, 2], ![2, -2, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -8, 13, 1], ![8, -12, 10, 2], ![9, -16, 8, 1], ![0, 0, 0, 13], ![12, -12, 9, 3],
          ![19, -11, 10, 1], ![8, -4, 12, 4], ![4, -8, 14, 1], ![6, -12, 12, 1],
          ![0, 2, 16, 2], ![7, -6, 15, 1], ![0, 0, 15, 3], ![5, -7, 15, 1],
          ![10, -9, 14, 1], ![0, 0, 0, 14], ![4, -8, 15, 1], ![16, -12, 12, 1],
          ![20, -18, 6, 2], ![14, -9, 14, 1], ![2, 2, 18, 1], ![7, -13, 13, 1],
          ![7, -7, 16, 1], ![24, -18, 0, 6], ![6, -12, 14, 1], ![6, -8, 16, 1],
          ![0, 4, 16, 4], ![12, -7, 16, 1], ![7, -11, 15, 1], ![9, -11, 15, 1],
          ![15, -12, 12, 3], ![28, -6, 10, 2], ![16, -12, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, -1, 19, 1], ![8, -8, 16, 2], ![11, -17, 12, 1], ![4, -6, 18, 1],
          ![6, -2, 19, 1], ![17, -18, 11, 1], ![0, 0, 0, 16], ![4, -4, 19, 1],
          ![12, -9, 15, 3], ![10, 8, 18, 2], ![17, -16, 13, 1], ![12, -12, 16, 1],
          ![10, -16, 14, 1], ![7, -13, 16, 1], ![8, -6, 18, 2], ![21, -3, 15, 3],
          ![12, -18, 13, 1], ![8, -12, 16, 2], ![11, -17, 14, 1], ![0, 0, 0, 17],
          ![4, -8, 19, 1], ![28, -21, 0, 7], ![10, -8, 18, 2], ![4, -6, 20, 1],
          ![5, -9, 19, 1], ![16, -16, 12, 4], ![15, -18, 12, 3], ![12, -17, 15, 1],
          ![14, -8, 19, 1], ![17, -22, 11, 1], ![18, -22, 10, 2], ![14, -9, 19, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -17, 15, 1], ![0, 0, 0, 18], ![11, -13, 18, 1], ![11, -11, 19, 1],
          ![14, -21, 13, 1], ![19, -19, 14, 1], ![0, 0, 20, 4], ![25, -15, 15, 1],
          ![15, -11, 19, 1], ![14, -16, 16, 2], ![11, -18, 16, 1], ![9, -13, 19, 1],
          ![18, -24, 9, 3], ![11, -8, 21, 1], ![20, -24, 10, 2], ![14, -13, 19, 1],
          ![0, 0, 0, 19], ![12, -14, 18, 2], ![22, -17, 16, 1], ![12, -18, 15, 3],
          ![14, -16, 18, 1], ![15, -14, 19, 1], ![10, -4, 22, 2], ![19, -13, 19, 1],
          ![17, -21, 15, 1], ![32, -24, 0, 8], ![14, -13, 20, 1], ![20, -7, 21, 1],
          ![10, -16, 19, 1], ![15, -22, 15, 1], ![12, -6, 18, 6], ![12, -6, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -12, 20, 1], ![14, -6, 22, 2], ![15, -12, 21, 1], ![12, -13, 21, 1],
          ![14, -23, 15, 1], ![0, 3, 24, 3], ![20, -16, 16, 4], ![6, -12, 22, 1],
          ![12, -16, 20, 1], ![14, -14, 20, 2], ![11, -6, 24, 1], ![22, -18, 18, 1],
          ![14, -9, 23, 1], ![10, -17, 20, 1], ![18, -18, 18, 2], ![10, -19, 19, 1],
          ![0, 0, 0, 21], ![8, -16, 20, 2], ![15, 0, 25, 1], ![16, -26, 14, 1],
          ![14, -11, 23, 1], ![13, -24, 16, 1], ![30, -18, 16, 2], ![30, -27, 9, 3],
          ![20, -19, 19, 1], ![16, -12, 20, 4], ![15, -9, 24, 1], ![12, -13, 23, 1],
          ![15, -17, 21, 1], ![11, -11, 24, 1], ![10, -14, 22, 2], ![10, -14, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -12, 24, 1], ![0, 0, 0, 22], ![36, -27, 0, 9], ![16, -18, 21, 1],
          ![17, -7, 25, 1], ![11, -17, 22, 1], ![28, -4, 20, 4], ![13, -19, 21, 1],
          ![7, -11, 25, 1], ![0, 6, 24, 6], ![14, -21, 20, 1], ![12, -11, 25, 1],
          ![10, -14, 24, 1], ![7, -12, 25, 1], ![22, -22, 18, 2], ![14, -14, 24, 1],
          ![12, -12, 25, 1], ![12, -6, 26, 2], ![15, -22, 20, 1], ![0, 0, 0, 23],
          ![42, -9, 15, 3], ![27, -23, 18, 1], ![10, -8, 26, 2], ![14, -7, 21, 7],
          ![10, -16, 24, 1], ![20, -24, 16, 4], ![18, -9, 26, 1], ![12, -12, 24, 3],
          ![10, -12, 26, 1], ![17, -18, 23, 1], ![24, -16, 22, 2], ![10, -19, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -12, 24, 1], ![30, -22, 18, 2], ![11, -13, 26, 1], ![15, -15, 25, 1],
          ![14, -6, 28, 1], ![9, -18, 24, 1], ![0, 0, 0, 24], ![14, -18, 24, 1],
          ![14, -16, 25, 1], ![8, -6, 28, 2], ![15, -25, 20, 1], ![16, -22, 22, 1],
          ![10, -17, 25, 1], ![15, 12, 27, 3], ![26, -18, 22, 2], ![14, -21, 23, 1],
          ![18, -24, 21, 1], ![8, -8, 28, 2], ![7, -11, 28, 1], ![12, -2, 30, 1],
          ![19, -21, 23, 1], ![12, -11, 28, 1], ![30, -28, 16, 2], ![24, -18, 24, 1],
          ![12, -9, 27, 3], ![24, -32, 12, 4], ![10, -17, 26, 1], ![26, -22, 22, 1],
          ![24, -26, 20, 1], ![7, -13, 28, 1], ![4, -4, 30, 2], ![12, -18, 24, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -23, 23, 1], ![12, -16, 26, 2], ![12, -7, 30, 1], ![11, -11, 29, 1],
          ![10, -14, 28, 1], ![29, -18, 24, 1], ![16, -24, 20, 4], ![14, -24, 23, 1],
          ![15, -27, 21, 1], ![18, -32, 16, 2], ![15, -12, 27, 3], ![20, -27, 21, 1],
          ![20, -24, 23, 1], ![24, -11, 28, 1], ![0, 0, 0, 26], ![19, -21, 25, 1],
          ![0, 1, 33, 1], ![24, -24, 18, 6], ![0, 7, 28, 7], ![10, -14, 29, 1],
          ![22, -21, 25, 1], ![15, -24, 24, 1], ![38, -22, 20, 2], ![10, -12, 30, 1],
          ![20, -22, 25, 1], ![16, -8, 24, 8], ![17, -26, 23, 1], ![22, -22, 25, 1],
          ![27, -33, 15, 3], ![25, -14, 28, 1], ![8, -16, 28, 2], ![12, -18, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -22, 26, 1], ![12, -24, 24, 2], ![44, -33, 0, 11], ![0, 0, 0, 27],
          ![18, -9, 31, 1], ![26, -37, 14, 1], ![0, 4, 32, 4], ![11, -17, 29, 1],
          ![4, -6, 33, 1], ![14, -12, 30, 2], ![16, -23, 26, 1], ![16, -17, 29, 1],
          ![7, -13, 31, 1], ![15, -15, 30, 1], ![0, 0, 30, 6], ![17, -3, 33, 1],
          ![14, -18, 29, 1], ![10, -14, 30, 2], ![7, -8, 33, 1], ![16, -13, 31, 1],
          ![18, -24, 26, 1], ![21, -24, 24, 3], ![20, -18, 28, 2], ![14, -19, 29, 1],
          ![15, -19, 29, 1], ![0, 0, 0, 28], ![15, -17, 30, 1], ![22, -26, 25, 1],
          ![18, -14, 31, 1], ![7, -2, 35, 1], ![8, -16, 30, 2], ![17, -27, 25, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -36, 15, 3], ![32, -24, 24, 2], ![21, -14, 31, 1], ![32, -22, 26, 1],
          ![22, -27, 25, 1], ![19, -29, 24, 1], ![40, -36, 12, 4], ![18, -21, 27, 3],
          ![12, -17, 31, 1], ![28, -18, 28, 2], ![19, -28, 25, 1], ![19, -31, 23, 1],
          ![17, -11, 33, 1], ![15, -27, 26, 1], ![4, 4, 36, 2], ![12, -18, 31, 1],
          ![0, 0, 0, 29], ![14, -26, 26, 2], ![15, -6, 33, 3], ![40, -24, 24, 1],
          ![4, -8, 35, 1], ![11, -11, 34, 1], ![14, -14, 32, 2], ![14, -23, 29, 1],
          ![14, -14, 33, 1], ![48, -36, 0, 12], ![21, -18, 31, 1], ![19, -23, 29, 1],
          ![18, -19, 31, 1], ![25, -24, 28, 1], ![12, -24, 28, 2], ![36, -24, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -24, 29, 1], ![12, -16, 32, 2], ![9, -16, 33, 1], ![12, -16, 33, 1],
          ![18, -9, 27, 9], ![19, -26, 28, 1], ![0, 8, 32, 8], ![17, -31, 25, 1],
          ![22, -22, 30, 1], ![24, -14, 32, 2], ![11, -8, 36, 1], ![21, -9, 33, 3],
          ![10, -12, 35, 1], ![25, -24, 29, 1], ![14, -22, 30, 2], ![12, -22, 31, 1],
          ![34, -18, 30, 1], ![18, -22, 30, 2], ![17, -22, 31, 1], ![16, -26, 29, 1],
          ![28, -28, 21, 7], ![31, -32, 24, 1], ![30, -24, 24, 6], ![34, -38, 19, 1],
          ![12, -23, 31, 1], ![56, -12, 20, 4], ![15, -25, 30, 1], ![15, -19, 33, 1],
          ![5, 1, 39, 1], ![21, -21, 30, 3], ![32, -24, 28, 2], ![10, -15, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 31], ![2, -2, 38, 2], ![19, -29, 28, 1], ![14, -26, 30, 1],
          ![18, -24, 31, 1], ![11, -13, 36, 1], ![16, -16, 32, 4], ![12, -16, 35, 1],
          ![27, -27, 27, 3], ![22, -34, 24, 2], ![35, -24, 29, 1], ![20, -15, 35, 1],
          ![25, -19, 33, 1], ![15, -27, 30, 1], ![8, -12, 36, 2], ![12, -24, 30, 3],
          ![6, -12, 37, 1], ![12, -4, 38, 2], ![19, -19, 34, 1], ![20, -29, 29, 1],
          ![22, -21, 33, 1], ![52, -39, 0, 13], ![34, -36, 22, 2], ![14, -28, 30, 1],
          ![24, -29, 29, 1], ![0, 0, 0, 32], ![45, -27, 24, 3], ![0, 0, 35, 7],
          ![22, -17, 35, 1], ![15, -21, 34, 1], ![8, -8, 38, 2], ![17, -27, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -26, 30, 1], ![24, -18, 30, 6], ![21, -12, 37, 1], ![25, -17, 35, 1],
          ![22, -27, 31, 1], ![15, -24, 33, 1], ![20, 16, 36, 4], ![24, -18, 35, 1],
          ![20, -31, 29, 1], ![34, -32, 26, 2], ![7, -13, 38, 1], ![2, -2, 41, 1],
          ![15, -21, 33, 3], ![17, -18, 36, 1], ![24, -24, 32, 2], ![14, -21, 35, 1],
          ![24, -24, 33, 1], ![20, -32, 28, 2], ![19, -23, 34, 1], ![0, 0, 0, 33],
          ![11, -17, 37, 1], ![27, -33, 28, 1], ![14, -26, 32, 2], ![12, -22, 35, 1],
          ![14, -26, 33, 1], ![16, -12, 36, 4], ![17, -22, 35, 1], ![24, -38, 25, 1],
          ![20, -24, 34, 1], ![24, -31, 30, 1], ![42, -6, 30, 6], ![16, -12, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -17, 37, 1], ![24, -36, 26, 2], ![27, -31, 30, 1], ![7, -7, 41, 1],
          ![20, -32, 30, 1], ![0, 9, 36, 9], ![16, -24, 32, 4], ![34, -18, 35, 1],
          ![6, -8, 41, 1], ![22, -34, 28, 2], ![15, -14, 39, 1], ![16, -26, 34, 1],
          ![26, -17, 37, 1], ![17, -28, 33, 1], ![0, 0, 0, 34], ![22, -16, 38, 1],
          ![33, -33, 27, 3], ![8, -16, 38, 2], ![15, -12, 40, 1], ![16, -18, 38, 1],
          ![15, -25, 35, 1], ![16, -27, 34, 1], ![56, -42, 0, 14], ![18, -9, 39, 3],
          ![20, -25, 35, 1], ![20, -16, 36, 4], ![15, -19, 38, 1], ![20, -12, 40, 1],
          ![11, -17, 39, 1], ![13, -24, 36, 1], ![8, -12, 40, 2], ![14, -28, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -22, 37, 1], ![10, -18, 38, 2], ![15, -12, 39, 3], ![12, -12, 41, 1],
          ![22, -26, 35, 1], ![15, -15, 40, 1], ![32, -32, 24, 8], ![24, -28, 34, 1],
          ![15, -27, 35, 1], ![30, -36, 24, 6], ![15, -29, 34, 1], ![20, -27, 35, 1],
          ![10, -19, 39, 1], ![21, -34, 31, 1], ![24, -34, 30, 2], ![30, -14, 39, 1],
          ![26, -22, 37, 1], ![28, -16, 38, 2], ![19, -16, 40, 1], ![24, -31, 33, 1],
          ![36, -24, 33, 3], ![32, -23, 36, 1], ![34, -44, 22, 2], ![12, -8, 43, 1],
          ![27, -31, 33, 1], ![36, -44, 20, 4], ![31, -24, 36, 1], ![45, -33, 27, 3],
          ![29, -31, 33, 1], ![35, -28, 28, 7], ![28, -18, 38, 2], ![15, -21, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -21, 39, 1], ![34, -34, 30, 2], ![20, -31, 34, 1], ![32, -31, 33, 1],
          ![31, -17, 39, 1], ![27, -37, 30, 1], ![0, 0, 0, 36], ![22, -33, 33, 1],
          ![20, -39, 29, 1], ![22, -26, 36, 2], ![21, -28, 36, 1], ![22, -28, 36, 1],
          ![16, -32, 34, 1], ![12, -9, 42, 3], ![22, -22, 38, 2], ![29, -39, 29, 1],
          ![16, -27, 37, 1], ![28, -42, 26, 2], ![18, -29, 36, 1], ![19, -11, 43, 1],
          ![22, -11, 33, 11], ![27, -41, 28, 1], ![38, -38, 28, 2], ![13, -19, 41, 1],
          ![39, -27, 33, 3], ![0, 0, 40, 8], ![9, -14, 43, 1], ![22, -18, 41, 1],
          ![12, -22, 40, 1], ![15, -22, 40, 1], ![50, -30, 30, 2], ![12, -12, 42, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -26, 38, 1], ![30, -22, 38, 2], ![15, -11, 44, 1], ![0, 0, 0, 37],
          ![46, -38, 28, 1], ![19, -14, 43, 1], ![28, -32, 32, 4], ![20, -40, 30, 1],
          ![24, -34, 34, 1], ![22, -36, 32, 2], ![45, -42, 24, 3], ![22, -36, 33, 1],
          ![19, -33, 35, 1], ![14, -13, 44, 1], ![18, -26, 38, 2], ![16, -28, 38, 1],
          ![24, -33, 35, 1], ![36, -48, 18, 6], ![24, -23, 40, 1], ![26, -42, 29, 1],
          ![22, -28, 38, 1], ![15, -14, 44, 1], ![22, -16, 42, 2], ![14, -11, 45, 1],
          ![28, -21, 35, 7], ![40, -48, 20, 4], ![15, -29, 38, 1], ![12, -23, 41, 1],
          ![6, -6, 45, 3], ![27, -32, 36, 1], ![28, -26, 38, 2], ![32, -22, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -16, 44, 1], ![0, 0, 0, 38], ![22, -33, 36, 1], ![18, -24, 39, 3],
          ![14, -28, 39, 1], ![13, -24, 41, 1], ![24, -28, 36, 4], ![22, -18, 43, 1],
          ![16, -32, 37, 1], ![44, -34, 32, 2], ![21, -32, 37, 1], ![20, -19, 43, 1],
          ![18, -34, 36, 1], ![21, -34, 36, 1], ![24, -36, 30, 6], ![15, -29, 39, 1],
          ![26, -32, 37, 1], ![28, -32, 36, 2], ![19, -31, 38, 1], ![24, -39, 33, 1],
          ![24, -36, 35, 1], ![27, -48, 24, 3], ![30, -28, 38, 2], ![36, -36, 34, 1],
          ![17, -21, 43, 1], ![20, -8, 44, 4], ![31, -32, 37, 1], ![20, -15, 45, 1],
          ![30, -42, 31, 1], ![27, -27, 40, 1], ![38, -26, 38, 2], ![49, -7, 35, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 39], ![34, -42, 30, 2], ![20, -19, 44, 1], ![24, -21, 43, 1],
          ![27, -37, 35, 1], ![20, -39, 34, 1], ![64, -48, 0, 16], ![36, -36, 27, 9],
          ![12, -23, 43, 1], ![28, -26, 40, 2], ![24, -19, 44, 1], ![24, -16, 45, 1],
          ![44, -24, 39, 1], ![15, -21, 44, 1], ![40, -14, 42, 2], ![21, -23, 43, 1],
          ![16, -28, 41, 1], ![20, -32, 38, 2], ![57, -33, 30, 3], ![27, -27, 41, 1],
          ![35, -37, 35, 1], ![11, -22, 44, 1], ![30, -44, 30, 2], ![16, -22, 44, 1],
          ![32, -41, 33, 1], ![24, -12, 36, 12], ![15, -17, 46, 1], ![16, -29, 41, 1],
          ![18, -29, 41, 1], ![19, -31, 40, 1], ![24, -12, 46, 2], ![19, -33, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -18, 46, 1], ![40, -24, 40, 2], ![24, -31, 40, 1], ![12, -21, 45, 1],
          ![12, -24, 42, 3], ![27, -38, 36, 1], ![28, -12, 44, 4], ![14, -26, 43, 1],
          ![21, -37, 37, 1], ![30, -24, 42, 2], ![15, -24, 44, 1], ![18, -36, 36, 3],
          ![20, -34, 39, 1], ![19, -24, 44, 1], ![24, -26, 42, 2], ![24, -34, 39, 1],
          ![12, -6, 50, 1], ![28, -46, 30, 2], ![27, -32, 40, 1], ![20, -22, 45, 1],
          ![31, -37, 37, 1], ![19, -33, 40, 1], ![0, 6, 48, 6], ![14, -23, 45, 1],
          ![30, -32, 40, 1], ![40, -32, 32, 8], ![35, -42, 28, 7], ![19, -23, 45, 1],
          ![20, -14, 48, 1], ![21, -18, 45, 3], ![12, -24, 44, 2], ![16, -26, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 41], ![24, -32, 40, 2], ![17, -2, 51, 1], ![24, -23, 45, 1],
          ![22, -42, 35, 1], ![0, 11, 44, 11], ![28, -28, 40, 4], ![26, -17, 47, 1],
          ![0, 0, 45, 9], ![22, -12, 48, 2], ![16, -27, 44, 1], ![17, -33, 41, 1],
          ![15, -25, 45, 1], ![34, -33, 40, 1], ![44, -36, 36, 2], ![15, -21, 45, 3],
          ![20, -25, 45, 1], ![28, -18, 46, 2], ![39, -34, 39, 1], ![21, -37, 39, 1],
          ![27, -33, 41, 1], ![68, -51, 0, 17], ![20, -34, 40, 2], ![26, -37, 39, 1],
          ![18, -34, 41, 1], ![36, -36, 36, 4], ![30, -27, 42, 3], ![13, -9, 51, 1],
          ![18, -24, 46, 1], ![11, -22, 47, 1], ![20, -38, 38, 2], ![16, -22, 47, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -26, 45, 1], ![0, 0, 0, 42], ![19, -29, 44, 1], ![20, -16, 49, 1],
          ![22, -31, 43, 1], ![21, -22, 47, 1], ![16, -32, 40, 4], ![22, -27, 45, 1],
          ![32, -22, 46, 1], ![30, 0, 50, 2], ![22, -37, 40, 1], ![27, -31, 43, 1],
          ![12, -24, 45, 3], ![14, -21, 48, 1], ![32, -52, 28, 2], ![29, -31, 43, 1],
          ![24, -39, 39, 1], ![28, -22, 46, 2], ![19, -21, 48, 1], ![48, -36, 36, 3],
          ![14, -19, 49, 1], ![22, -41, 38, 1], ![26, -48, 32, 2], ![30, -39, 39, 1],
          ![26, -44, 36, 1], ![60, -36, 32, 4], ![15, -27, 46, 1], ![21, -33, 43, 1],
          ![22, -33, 43, 1], ![20, -27, 46, 1], ![60, -54, 18, 6], ![34, -39, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -37, 41, 1], ![40, -38, 38, 2], ![16, -23, 48, 1], ![0, 0, 0, 43],
          ![18, -14, 51, 1], ![42, -27, 42, 3], ![32, -24, 40, 8], ![26, -13, 39, 13],
          ![16, -21, 49, 1], ![30, -18, 48, 2], ![21, -14, 51, 1], ![14, -24, 48, 1],
          ![24, -48, 34, 1], ![35, -19, 48, 1], ![24, -26, 46, 2], ![36, -22, 47, 1],
          ![6, 6, 54, 3], ![30, -34, 42, 2], ![19, -33, 44, 1], ![16, -27, 47, 1],
          ![22, -31, 45, 1], ![25, -40, 40, 1], ![22, -22, 48, 2], ![21, -39, 39, 3],
          ![36, -33, 43, 1], ![20, -28, 44, 4], ![21, -42, 39, 1], ![27, -31, 45, 1],
          ![42, -56, 21, 7], ![17, -32, 45, 1], ![20, -28, 46, 2], ![20, -34, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -32, 45, 1], ![12, -24, 48, 2], ![21, -21, 48, 3], ![44, -26, 45, 1],
          ![24, -36, 43, 1], ![15, -24, 49, 1], ![0, 0, 0, 44], ![22, -26, 48, 1],
          ![24, -9, 53, 1], ![72, -54, 0, 18], ![29, -34, 44, 1], ![31, -27, 47, 1],
          ![30, -34, 44, 1], ![39, -34, 43, 1], ![32, -36, 42, 2], ![27, -17, 51, 1],
          ![20, -22, 50, 1], ![34, -14, 50, 2], ![25, -42, 40, 1], ![22, -22, 50, 1],
          ![18, -36, 42, 3], ![29, -26, 48, 1], ![22, -34, 44, 2], ![20, -32, 46, 1],
          ![16, -28, 48, 1], ![56, -8, 40, 8], ![21, -36, 44, 1], ![18, -24, 48, 3],
          ![26, -47, 37, 1], ![21, -38, 43, 1], ![26, -38, 42, 2], ![46, -41, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -47, 37, 1], ![14, -22, 50, 2], ![27, -38, 43, 1], ![28, -42, 35, 7],
          ![12, -22, 51, 1], ![19, -29, 48, 1], ![0, 12, 48, 12], ![32, -18, 51, 1],
          ![22, -42, 41, 1], ![28, -42, 40, 2], ![15, -25, 50, 1], ![20, -39, 43, 1],
          ![46, -42, 39, 1], ![36, -21, 48, 3], ![24, -22, 50, 2], ![16, -32, 47, 1],
          ![18, -34, 46, 1], ![20, -28, 48, 2], ![19, -36, 45, 1], ![22, -36, 45, 1],
          ![30, -39, 43, 1], ![19, -38, 44, 1], ![14, -24, 50, 2], ![24, -38, 44, 1],
          ![21, -33, 45, 3], ![44, -44, 36, 4], ![47, -41, 40, 1], ![22, -26, 50, 1],
          ![18, -24, 51, 1], ![19, -31, 48, 1], ![28, -28, 48, 2], ![27, -33, 45, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -37, 45, 1], ![24, -24, 50, 2], ![24, -31, 48, 1], ![25, -37, 45, 1],
          ![40, -32, 46, 1], ![24, -39, 44, 1], ![24, -12, 52, 4], ![34, -38, 44, 1],
          ![26, -44, 41, 1], ![30, -44, 40, 2], ![45, -36, 36, 9], ![42, -42, 41, 1],
          ![14, -28, 50, 1], ![31, -44, 41, 1], ![0, 0, 0, 46], ![24, -46, 40, 1],
          ![24, -38, 45, 1], ![84, -18, 30, 6], ![32, -31, 48, 1], ![17, -21, 53, 1],
          ![24, -28, 50, 1], ![39, -38, 44, 1], ![54, -46, 36, 2], ![34, -41, 43, 1],
          ![20, -31, 49, 1], ![20, -16, 52, 4], ![22, -37, 46, 1], ![15, -27, 51, 1],
          ![48, -36, 42, 3], ![26, -33, 48, 1], ![28, -14, 42, 14], ![26, -31, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -38, 45, 1], ![20, -32, 48, 2], ![76, -57, 0, 19], ![3, -3, 57, 3],
          ![20, -34, 48, 1], ![21, -32, 49, 1], ![40, -48, 32, 8], ![16, -28, 51, 1],
          ![22, -38, 46, 1], ![36, -18, 52, 2], ![31, -41, 44, 1], ![20, -40, 45, 1],
          ![22, -28, 51, 1], ![25, -40, 45, 1], ![24, -24, 48, 6], ![22, -17, 55, 1],
          ![14, -24, 53, 1], ![20, -24, 52, 2], ![19, -31, 50, 1], ![0, 0, 0, 47],
          ![18, -29, 51, 1], ![33, -51, 36, 3], ![34, -36, 46, 2], ![26, -37, 47, 1],
          ![16, -22, 54, 1], ![48, -32, 44, 4], ![5, 0, 60, 1], ![24, -41, 45, 1],
          ![30, -44, 43, 1], ![25, -24, 53, 1], ![20, -38, 46, 2], ![20, -32, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -18, 54, 3], ![52, -24, 48, 2], ![39, -48, 40, 1], ![36, -32, 49, 1],
          ![36, -54, 36, 1], ![0, 7, 56, 7], ![60, -44, 36, 4], ![18, -6, 57, 3],
          ![12, -21, 55, 1], ![22, -26, 52, 2], ![39, -34, 48, 1], ![30, -34, 49, 1],
          ![14, -24, 54, 1], ![24, -23, 54, 1], ![30, -30, 50, 2], ![50, -37, 45, 1],
          ![24, -44, 44, 1], ![28, -12, 56, 2], ![51, -54, 33, 3], ![32, -42, 45, 1],
          ![30, -50, 40, 1], ![17, -22, 55, 1], ![18, -36, 48, 2], ![44, -44, 33, 11],
          ![36, -29, 51, 1], ![0, 0, 0, 48], ![21, -36, 49, 1], ![34, -44, 44, 1],
          ![22, -38, 48, 1], ![25, -36, 49, 1], ![28, -36, 48, 2], ![26, -38, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -14, 58, 1], ![28, -32, 50, 2], ![21, -28, 53, 1], ![22, -42, 46, 1],
          ![12, -12, 57, 3], ![57, -56, 33, 1], ![16, -12, 56, 4], ![38, -49, 41, 1],
          ![21, -37, 49, 1], ![30, -50, 40, 2], ![20, -39, 48, 1], ![36, -27, 45, 9],
          ![19, -29, 53, 1], ![31, -18, 56, 1], ![32, -44, 44, 2], ![27, -33, 51, 1],
          ![26, -26, 54, 1], ![20, -34, 50, 2], ![0, 13, 52, 13], ![25, -29, 53, 1],
          ![18, -34, 51, 1], ![21, -34, 51, 1], ![30, 24, 54, 6], ![24, -36, 50, 1],
          ![24, -38, 49, 1], ![52, -36, 44, 4], ![12, -23, 56, 1], ![29, -29, 53, 1],
          ![39, -53, 39, 1], ![51, -48, 39, 3], ![28, -42, 46, 2], ![14, -26, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 49], ![36, -48, 42, 2], ![19, -26, 55, 1], ![22, -2, 61, 1],
          ![17, -31, 53, 1], ![13, -24, 56, 1], ![16, -16, 56, 4], ![25, -39, 49, 1],
          ![36, -36, 48, 3], ![14, -22, 56, 2], ![41, -46, 44, 1], ![15, -27, 55, 1],
          ![17, -27, 55, 1], ![30, -37, 50, 1], ![24, -4, 60, 2], ![30, -48, 42, 3],
          ![32, -46, 45, 1], ![38, -42, 46, 2], ![19, -19, 58, 1], ![24, -38, 50, 1],
          ![54, -41, 45, 1], ![44, -23, 54, 1], ![24, -22, 56, 2], ![14, -28, 55, 1],
          ![35, -39, 49, 1], ![60, -56, 32, 4], ![21, -39, 48, 3], ![27, -47, 45, 1],
          ![32, -26, 55, 1], ![41, -42, 47, 1], ![48, -36, 48, 2], ![22, -37, 51, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -33, 53, 1], ![24, -18, 54, 6], ![20, -31, 54, 1], ![21, -41, 49, 1],
          ![27, -37, 51, 1], ![30, -49, 44, 1], ![48, -64, 24, 8], ![70, -63, 21, 7],
          ![44, -38, 49, 1], ![20, -34, 52, 2], ![27, -43, 48, 1], ![24, -48, 45, 1],
          ![63, -9, 45, 9], ![21, -38, 51, 1], ![52, -44, 44, 2], ![20, -40, 50, 1],
          ![24, -34, 53, 1], ![48, -52, 40, 2], ![27, -38, 51, 1], ![36, -54, 39, 3],
          ![35, -41, 49, 1], ![17, -28, 56, 1], ![14, -26, 56, 2], ![30, -40, 50, 1],
          ![0, 0, 55, 11], ![8, -8, 60, 4], ![32, -47, 46, 1], ![39, -51, 43, 1],
          ![21, -39, 51, 1], ![9, -18, 60, 1], ![24, -36, 48, 6], ![26, -39, 51, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -28, 56, 1], ![32, -46, 46, 2], ![18, -29, 56, 1], ![24, -43, 49, 1],
          ![36, -38, 51, 1], ![33, -51, 42, 3], ![24, -32, 52, 4], ![29, -43, 49, 1],
          ![27, -31, 55, 1], ![24, -14, 60, 2], ![40, -47, 46, 1], ![24, -36, 53, 1],
          ![20, -32, 55, 1], ![34, -41, 50, 1], ![22, -22, 58, 2], ![26, -47, 47, 1],
          ![0, 0, 0, 51], ![20, -28, 56, 2], ![29, -36, 53, 1], ![24, -44, 49, 1],
          ![14, -23, 59, 1], ![35, -57, 40, 1], ![58, -36, 48, 2], ![12, -24, 57, 3],
          ![14, -26, 58, 1], ![32, -48, 40, 8], ![27, -46, 48, 1], ![36, -47, 47, 1],
          ![30, -21, 59, 1], ![14, -21, 60, 1], ![28, -48, 46, 2], ![14, -24, 59, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -34, 54, 1], ![30, -54, 42, 2], ![84, -63, 0, 21], ![32, -51, 45, 1],
          ![20, -24, 59, 1], ![37, -36, 53, 1], ![36, -64, 32, 4], ![12, -22, 60, 1],
          ![43, -39, 51, 1], ![30, -24, 54, 6], ![17, -22, 60, 1], ![22, -32, 56, 1],
          ![18, -19, 61, 1], ![27, -42, 51, 1], ![40, -54, 42, 2], ![46, -53, 43, 1],
          ![37, -57, 41, 1], ![40, -48, 46, 2], ![27, -32, 56, 1], ![32, -38, 53, 1],
          ![12, -18, 60, 3], ![9, -14, 63, 1], ![48, -22, 56, 2], ![25, -39, 53, 1],
          ![30, -46, 49, 1], ![0, 0, 0, 52], ![35, -42, 51, 1], ![15, -27, 57, 3],
          ![26, -43, 51, 1], ![15, -29, 58, 1], ![38, -42, 50, 2], ![36, -36, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -48, 48, 1], ![0, 2, 66, 2], ![25, -26, 59, 1], ![16, -27, 59, 1],
          ![18, -34, 56, 1], ![21, -34, 56, 1], ![48, -48, 36, 12], ![21, -27, 59, 1],
          ![35, -39, 53, 1], ![0, 14, 56, 14], ![15, -25, 60, 1], ![36, -43, 51, 1],
          ![26, -44, 51, 1], ![45, -54, 36, 9], ![20, -28, 58, 2], ![14, -28, 59, 1],
          ![24, -46, 50, 1], ![44, -42, 50, 2], ![20, -39, 54, 1], ![16, -23, 61, 1],
          ![22, -41, 53, 1], ![35, -49, 48, 1], ![30, -48, 48, 2], ![27, -41, 53, 1],
          ![36, -51, 45, 3], ![76, -44, 40, 4], ![15, -14, 64, 1], ![31, -27, 59, 1],
          ![15, -29, 59, 1], ![24, -31, 58, 1], ![20, -24, 60, 2], ![42, -24, 57, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -37, 55, 1], ![40, -44, 50, 2], ![15, -27, 60, 1], ![0, 0, 0, 53],
          ![46, -36, 54, 1], ![20, -27, 60, 1], ![32, -16, 48, 16], ![35, -37, 55, 1],
          ![25, -49, 49, 1], ![34, -52, 46, 2], ![51, -66, 33, 3], ![36, -27, 59, 1],
          ![24, -14, 64, 1], ![32, -31, 58, 1], ![44, -44, 50, 2], ![34, -49, 49, 1],
          ![31, -23, 61, 1], ![54, -66, 30, 6], ![41, -34, 56, 1], ![44, -46, 50, 1],
          ![22, -43, 53, 1], ![22, -33, 58, 1], ![50, -28, 56, 2], ![52, -42, 51, 1],
          ![20, -31, 59, 1], ![16, -32, 56, 4], ![26, -33, 58, 1], ![31, -43, 53, 1],
          ![42, -27, 57, 3], ![32, -27, 60, 1], ![24, -36, 56, 2], ![20, -40, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![44, -41, 53, 1], ![24, -44, 52, 2], ![35, -41, 54, 1], ![51, -51, 45, 3],
          ![98, -21, 35, 7], ![25, -44, 53, 1], ![24, -48, 48, 4], ![30, -40, 55, 1],
          ![35, -47, 51, 1], ![88, -66, 0, 22], ![31, -38, 56, 1], ![14, -16, 65, 1],
          ![26, -32, 59, 1], ![19, -19, 64, 1], ![0, 0, 0, 54], ![22, -41, 55, 1],
          ![24, -41, 55, 1], ![36, -18, 62, 2], ![24, -43, 54, 1], ![22, -28, 61, 1],
          ![32, -48, 51, 1], ![33, -39, 54, 3], ![52, -74, 28, 2], ![30, -27, 61, 1],
          ![30, -50, 50, 1], ![0, 8, 64, 8], ![40, -27, 60, 1], ![16, -29, 61, 1],
          ![18, -29, 61, 1], ![15, -21, 64, 1], ![22, -34, 58, 2], ![22, -42, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -33, 57, 3], ![8, -12, 66, 2], ![27, -42, 55, 1], ![52, -41, 53, 1],
          ![24, -34, 59, 1], ![25, -34, 59, 1], ![28, -24, 60, 4], ![42, -63, 39, 3],
          ![40, -50, 50, 1], ![32, -46, 52, 2], ![25, -32, 60, 1], ![28, -28, 56, 7],
          ![34, -54, 48, 1], ![27, -32, 60, 1], ![32, -34, 58, 2], ![38, -49, 51, 1],
          ![24, -43, 55, 1], ![14, -26, 62, 2], ![57, -57, 42, 3], ![30, -32, 60, 1],
          ![29, -43, 55, 1], ![35, -65, 40, 1], ![30, -30, 60, 2], ![34, -34, 59, 1],
          ![32, -32, 60, 1], ![0, 0, 60, 12], ![35, -34, 59, 1], ![44, -41, 55, 1],
          ![34, -43, 55, 1], ![47, -38, 56, 1], ![34, -6, 66, 2], ![24, -26, 63, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -38, 58, 1], ![28, -36, 58, 2], ![19, -24, 64, 1], ![20, -24, 64, 1],
          ![75, -45, 45, 3], ![27, -26, 63, 1], ![20, -28, 60, 4], ![32, -42, 56, 1],
          ![30, -46, 54, 1], ![14, -16, 66, 2], ![27, -48, 53, 1], ![45, -33, 57, 3],
          ![42, -36, 58, 1], ![24, -39, 58, 1], ![32, -26, 62, 2], ![16, -28, 63, 1],
          ![32, -56, 48, 1], ![36, -48, 52, 2], ![37, -42, 56, 1], ![21, -33, 61, 1],
          ![22, -33, 61, 1], ![31, -43, 56, 1], ![42, -48, 48, 6], ![16, -26, 64, 1],
          ![32, -32, 61, 1], ![40, -36, 56, 4], ![31, -47, 54, 1], ![25, -49, 53, 1],
          ![15, -29, 63, 1], ![33, -54, 48, 3], ![28, -38, 58, 2], ![46, -57, 47, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block039Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -34, 61, 1], ![30, -38, 58, 2], ![36, -47, 54, 1], ![24, -29, 63, 1],
          ![16, -32, 62, 1], ![29, -46, 55, 1], ![0, 0, 0, 56], ![24, -48, 54, 1],
          ![27, -39, 57, 3], ![30, -34, 60, 2], ![55, -44, 44, 11], ![20, -39, 59, 1],
          ![26, -32, 62, 1], ![22, -37, 60, 1], ![44, -52, 50, 2], ![54, -72, 27, 9],
          ![14, -28, 64, 1], ![36, -28, 62, 2], ![27, -37, 60, 1], ![38, -44, 56, 1],
          ![25, -47, 55, 1], ![92, -69, 0, 23], ![14, -4, 70, 2], ![34, -17, 51, 17],
          ![19, -31, 63, 1], ![16, -32, 60, 4], ![33, -24, 63, 3], ![41, -53, 51, 1],
          ![34, -39, 59, 1], ![15, -29, 64, 1], ![34, -54, 50, 2], ![42, -46, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block039_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 39
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block040Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -51, 53, 1], ![60, -72, 30, 6], ![35, -49, 54, 1], ![32, -51, 53, 1],
          ![52, -52, 39, 13], ![62, -57, 46, 1], ![64, -48, 48, 4], ![38, -54, 51, 1],
          ![20, -27, 65, 1], ![42, -28, 62, 2], ![39, -49, 54, 1], ![21, -41, 59, 1],
          ![42, -39, 57, 3], ![35, 28, 63, 7], ![64, -44, 52, 2], ![25, -27, 65, 1],
          ![25, -37, 61, 1], ![44, -54, 50, 2], ![43, -54, 51, 1], ![0, 0, 0, 57],
          ![31, -41, 59, 1], ![32, -43, 58, 1], ![38, -58, 48, 2], ![30, -37, 61, 1],
          ![40, -62, 46, 1], ![80, -72, 24, 8], ![20, -31, 64, 1], ![20, -40, 60, 1],
          ![27, -33, 63, 1], ![25, -40, 60, 1], ![36, -42, 54, 6], ![45, -39, 59, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block040_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 40
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block041Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -38, 61, 1], ![24, -34, 62, 2], ![19, -34, 63, 1], ![30, -40, 60, 1],
          ![31, -33, 63, 1], ![66, -51, 48, 3], ![56, -36, 56, 4], ![31, -53, 53, 1],
          ![32, -53, 53, 1], ![38, -56, 50, 2], ![25, -50, 55, 1], ![52, -32, 61, 1],
          ![21, -39, 61, 1], ![29, -34, 63, 1], ![38, -62, 46, 2], ![26, -39, 61, 1],
          ![36, -54, 45, 9], ![34, -22, 66, 2], ![26, -37, 62, 1], ![36, -38, 61, 1],
          ![16, -28, 66, 1], ![19, -33, 64, 1], ![30, -54, 52, 2], ![42, -48, 54, 3],
          ![20, -19, 69, 1], ![8, 8, 72, 4], ![31, -49, 56, 1], ![19, -31, 65, 1],
          ![22, -42, 60, 1], ![25, -42, 60, 1], ![24, -36, 62, 2], ![26, -28, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block041_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 41
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block042Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -46, 58, 1], ![0, 0, 0, 58], ![45, -42, 57, 3], ![40, -57, 51, 1],
          ![20, -34, 64, 1], ![38, -49, 56, 1], ![28, -52, 52, 4], ![24, -34, 64, 1],
          ![28, -21, 63, 7], ![30, -12, 66, 6], ![19, -24, 68, 1], ![22, -32, 65, 1],
          ![40, -34, 63, 1], ![24, -43, 60, 1], ![80, -48, 48, 2], ![32, -36, 63, 1],
          ![32, -31, 65, 1], ![8, -16, 70, 2], ![27, -32, 65, 1], ![16, -22, 69, 1],
          ![57, -39, 57, 3], ![11, -12, 72, 1], ![22, -22, 68, 2], ![19, -33, 65, 1],
          ![30, -54, 54, 1], ![28, -28, 64, 4], ![61, -54, 51, 1], ![51, -63, 45, 3],
          ![50, -50, 55, 1], ![35, -34, 64, 1], ![28, -46, 58, 2], ![22, -38, 63, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block042_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 42
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block043Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -24, 68, 1], ![28, -28, 66, 2], ![21, -36, 64, 1], ![30, -42, 61, 1],
          ![26, -48, 58, 1], ![25, -36, 64, 1], ![96, -72, 0, 24], ![34, -53, 55, 1],
          ![36, -62, 49, 1], ![42, -36, 62, 2], ![31, -38, 63, 1], ![20, -17, 71, 1],
          ![20, -32, 66, 1], ![42, -39, 60, 3], ![38, -46, 58, 2], ![28, -42, 56, 7],
          ![0, 0, 0, 59], ![36, -38, 62, 2], ![47, -42, 60, 1], ![54, -54, 53, 1],
          ![14, -11, 73, 1], ![26, -37, 64, 1], ![50, -48, 56, 2], ![30, -39, 63, 1],
          ![60, -21, 63, 3], ![24, -48, 56, 4], ![17, -28, 68, 1], ![44, -33, 55, 11],
          ![32, -26, 68, 1], ![34, -49, 58, 1], ![72, -48, 52, 2], ![30, -48, 57, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block043_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 43
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block044Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -44, 61, 1], ![28, -48, 58, 2], ![27, -46, 60, 1], ![16, -26, 69, 1],
          ![24, -48, 59, 1], ![31, -44, 61, 1], ![24, -32, 64, 4], ![32, -46, 60, 1],
          ![18, -34, 66, 1], ![18, -32, 66, 2], ![45, -66, 45, 3], ![0, 0, 65, 13],
          ![34, -48, 59, 1], ![29, -36, 65, 1], ![24, -32, 66, 2], ![22, -41, 63, 1],
          ![24, -41, 63, 1], ![36, -18, 54, 18], ![24, -39, 64, 1], ![20, -37, 65, 1],
          ![22, -37, 65, 1], ![39, -46, 60, 1], ![38, -52, 56, 2], ![49, -71, 43, 1],
          ![29, -49, 59, 1], ![0, 16, 64, 16], ![15, -25, 70, 1], ![36, -67, 47, 1],
          ![36, -18, 69, 3], ![35, -47, 60, 1], ![34, -62, 50, 2], ![35, -49, 59, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block044_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 44
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block045Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![35, -59, 53, 1], ![44, -44, 60, 2], ![43, -44, 61, 1], ![60, -36, 60, 3],
          ![44, -48, 59, 1], ![41, -54, 56, 1], ![48, -28, 64, 4], ![39, -49, 59, 1],
          ![31, -27, 69, 1], ![22, -16, 72, 2], ![35, -28, 63, 7], ![38, -34, 66, 1],
          ![19, -29, 69, 1], ![27, -31, 68, 1], ![42, -18, 66, 6], ![52, -68, 46, 1],
          ![24, -26, 70, 1], ![20, -24, 70, 2], ![40, -39, 64, 1], ![27, -43, 63, 1],
          ![25, -47, 61, 1], ![45, -36, 63, 3], ![50, -48, 58, 2], ![30, -47, 61, 1],
          ![31, -43, 63, 1], ![28, -44, 60, 4], ![31, -41, 64, 1], ![29, -29, 69, 1],
          ![26, -51, 59, 1], ![11, -22, 72, 1], ![24, -44, 62, 2], ![42, -37, 65, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block045_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 45
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block046Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -39, 63, 3], ![68, -36, 60, 2], ![21, -42, 64, 1], ![20, -40, 65, 1],
          ![26, -42, 64, 1], ![25, -40, 65, 1], ![36, -44, 60, 4], ![42, -69, 45, 3],
          ![20, -31, 69, 1], ![34, -44, 62, 2], ![25, -50, 60, 1], ![32, -48, 61, 1],
          ![30, -50, 60, 1], ![44, -59, 54, 1], ![32, -52, 58, 2], ![26, -52, 59, 1],
          ![0, 0, 0, 61], ![56, -56, 42, 14], ![0, 9, 72, 9], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block046_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code 46
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Witnesses :
    Fin 47 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block033Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block037Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block038Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block039Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block040Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block041Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block042Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block043Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block044Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block045Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block046Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231_checked :
    ∀ b : Fin 47,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block038_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block039_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block040_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block041_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block042_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block043_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block044_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block045_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Block046_checked

/-- The checked finite certificate for representative 231. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative231_checked

/-- Escalation code for representative 232. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative232Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 5, 13)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative232_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative232Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 232. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative232Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative232Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative232Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative232Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 232. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative232Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative232Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative232_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative232Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative232Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative232Block000_checked

/-- The checked finite certificate for representative 232. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative232 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative232Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative232_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative232Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative232_checked

/-- Escalation code for representative 233. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 5, 14)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 233. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![3, -2, 1, 1], ![0, 0, 0, 3], ![4, -4, 1, 1],
          ![3, -6, -4, 1], ![0, 0, 0, 4], ![8, 0, 2, 1], ![2, 4, 4, 1], ![6, -4, 2, 2],
          ![3, -4, 4, 1], ![6, -4, 4, 1], ![4, -3, 5, 1], ![3, -1, 6, 1], ![0, 0, 0, 6],
          ![5, -5, 5, 1], ![2, 0, 7, 1], ![8, -8, 2, 2], ![7, -6, 5, 1], ![0, 0, 0, 7],
          ![7, -7, 5, 1], ![9, -6, 3, 3], ![6, -12, -8, 2], ![12, -6, 5, 1],
          ![7, -5, 7, 1], ![0, 0, 0, 8], ![1, 6, 9, 1], ![5, -7, 7, 1], ![7, -7, 7, 1],
          ![3, -6, 8, 1], ![16, 0, 4, 2], ![6, -4, 9, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 233. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 9], ![4, 8, 8, 2], ![4, -3, 10, 1], ![10, -9, 7, 1], ![10, -12, 5, 1],
          ![9, -6, 9, 1], ![12, -8, 4, 4], ![12, -12, 3, 3], ![4, -6, 10, 1],
          ![6, -8, 8, 2], ![5, -4, 11, 1], ![6, -9, 9, 1], ![5, -5, 11, 1],
          ![8, -11, 8, 1], ![12, -8, 8, 2], ![8, -10, 9, 1], ![0, 0, 0, 11],
          ![8, -6, 10, 2], ![9, -18, -12, 3], ![9, -11, 9, 1], ![15, -15, 5, 1],
          ![15, -7, 10, 1], ![6, -2, 12, 2], ![5, -9, 11, 1], ![14, -11, 9, 1],
          ![0, 0, 0, 12], ![17, -10, 9, 1], ![13, -15, 7, 1], ![8, 0, 14, 1],
          ![12, -7, 12, 1], ![10, -10, 10, 2], ![8, -11, 11, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 233. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, -1, 15, 1], ![4, 0, 14, 2], ![7, -10, 12, 1], ![0, 0, 0, 13], ![24, 0, 6, 3],
          ![14, -13, 10, 1], ![16, -16, 4, 4], ![4, 6, 16, 1], ![14, -12, 11, 1],
          ![14, -12, 10, 2], ![7, -12, 12, 1], ![6, 12, 12, 3], ![14, -16, 9, 1],
          ![6, -9, 14, 1], ![0, 0, 0, 14], ![7, -7, 15, 1], ![14, -14, 11, 1],
          ![14, -14, 10, 2], ![9, -4, 16, 1], ![10, -4, 16, 1], ![10, -14, 12, 1],
          ![7, -11, 14, 1], ![18, -12, 6, 6], ![4, -4, 17, 1], ![30, -15, 5, 1],
          ![12, -24, -16, 4], ![12, -15, 12, 1], ![10, -10, 15, 1], ![9, -17, 11, 1],
          ![9, -12, 12, 3], ![24, -12, 10, 2], ![22, -16, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 233. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![5, -7, 17, 1], ![14, -10, 14, 2], ![5, -10, 16, 1], ![8, -14, 14, 1],
          ![10, -10, 16, 1], ![14, -9, 16, 1], ![0, 0, 0, 16], ![5, -9, 17, 1],
          ![18, -12, 12, 3], ![2, 12, 18, 2], ![12, -15, 14, 1], ![8, -12, 16, 1],
          ![8, -10, 17, 1], ![2, -1, 20, 1], ![10, -14, 14, 2], ![12, -9, 15, 3],
          ![4, -6, 19, 1], ![14, -14, 14, 2], ![4, -3, 20, 1], ![0, 0, 0, 17],
          ![12, -5, 19, 1], ![21, -14, 7, 7], ![6, -12, 16, 2], ![12, -12, 17, 1],
          ![12, -16, 15, 1], ![32, 0, 8, 4], ![9, -3, 18, 3], ![6, -9, 19, 1],
          ![8, -9, 19, 1], ![9, -6, 20, 1], ![12, -8, 18, 2], ![10, -14, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 233. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -16, 16, 1], ![0, 0, 0, 18], ![13, -16, 16, 1], ![12, -10, 19, 1],
          ![8, -15, 17, 1], ![3, -6, 21, 1], ![8, 16, 16, 4], ![12, -11, 19, 1],
          ![18, -16, 16, 1], ![8, -6, 20, 2], ![5, -10, 20, 1], ![9, -7, 21, 1],
          ![15, -15, 15, 3], ![3, -5, 22, 1], ![20, -18, 14, 2], ![10, -4, 22, 1],
          ![0, 0, 0, 19], ![20, -24, 10, 2], ![12, -11, 20, 1], ![6, 0, 21, 3],
          ![8, -16, 18, 1], ![5, -10, 21, 1], ![18, -12, 18, 2], ![10, -10, 21, 1],
          ![14, -21, 15, 1], ![24, -16, 8, 8], ![15, -12, 20, 1], ![13, -15, 19, 1],
          ![18, -16, 18, 1], ![14, -13, 20, 1], ![24, -24, 6, 6], ![8, -12, 21, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 233. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -16, 19, 1], ![8, -12, 20, 2], ![3, -4, 24, 1], ![6, -4, 24, 1],
          ![12, -20, 17, 1], ![21, -18, 15, 3], ![12, -16, 16, 4], ![18, -24, 14, 1],
          ![22, -22, 15, 1], ![10, -8, 22, 2], ![9, -16, 20, 1], ![12, -16, 20, 1],
          ![10, -12, 22, 1], ![19, -22, 16, 1], ![12, -18, 18, 2], ![12, -6, 24, 1],
          ![0, 0, 0, 21], ![10, -10, 22, 2], ![33, -16, 16, 1], ![13, -19, 19, 1],
          ![15, -15, 21, 1], ![6, -9, 24, 1], ![16, -22, 16, 2], ![21, -21, 15, 3],
          ![18, -19, 19, 1], ![24, -16, 16, 4], ![7, -10, 24, 1], ![22, -26, 14, 1],
          ![9, -17, 21, 1], ![12, -15, 22, 1], ![16, -20, 18, 2], ![12, -7, 25, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 233. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -30, 11, 1], ![0, 0, 0, 22], ![27, -18, 9, 9], ![18, -17, 21, 1],
          ![17, -21, 19, 1], ![17, -10, 24, 1], ![16, -12, 20, 4], ![20, -24, 17, 1],
          ![17, -27, 15, 1], ![18, -36, -24, 6], ![5, -4, 27, 1], ![14, -19, 21, 1],
          ![7, -11, 25, 1], ![14, -21, 20, 1], ![18, -22, 18, 2], ![8, -14, 24, 1],
          ![14, -28, 15, 1], ![30, -30, 10, 2], ![13, -14, 24, 1], ![0, 0, 0, 23],
          ![36, -18, 15, 3], ![8, -15, 24, 1], ![30, -14, 20, 2], ![28, -28, 7, 7],
          ![10, -7, 27, 1], ![12, -4, 24, 4], ![8, -11, 26, 1], ![21, -15, 21, 3],
          ![15, -27, 17, 1], ![19, -19, 22, 1], ![10, -18, 22, 2], ![8, -12, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 233. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -9, 27, 1], ![28, -22, 18, 2], ![17, -16, 24, 1], ![10, -15, 25, 1],
          ![18, -22, 21, 1], ![19, -22, 21, 1], ![0, 0, 0, 24], ![15, -15, 25, 1],
          ![22, -25, 19, 1], ![34, -20, 18, 2], ![33, -34, 9, 1], ![10, -14, 26, 1],
          ![14, -16, 25, 1], ![3, 18, 27, 3], ![26, -30, 14, 2], ![20, -15, 25, 1],
          ![10, -17, 25, 1], ![16, 0, 28, 2], ![4, -3, 30, 1], ![15, -17, 25, 1],
          ![12, -6, 29, 1], ![15, -15, 26, 1], ![24, -14, 24, 2], ![8, -16, 26, 1],
          ![15, -21, 21, 3], ![20, -20, 20, 4], ![29, -22, 21, 1], ![6, -9, 29, 1],
          ![8, -9, 29, 1], ![20, -15, 26, 1], ![16, -22, 22, 2], ![21, -21, 21, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 233. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, 0, 31, 1], ![4, -2, 30, 2], ![13, -26, 21, 1], ![22, -20, 24, 1],
          ![18, -26, 21, 1], ![19, -21, 24, 1], ![8, 0, 28, 4], ![13, -1, 31, 1],
          ![18, -15, 27, 1], ![14, -20, 24, 2], ![9, -18, 24, 3], ![14, -27, 21, 1],
          ![43, -19, 19, 1], ![22, -25, 22, 1], ![0, 0, 0, 26], ![22, -32, 17, 1],
          ![15, -17, 27, 1], ![48, 0, 12, 6], ![21, -42, -28, 7], ![19, -21, 25, 1],
          ![10, -20, 26, 1], ![7, -11, 30, 1], ![28, -26, 20, 2], ![8, -14, 29, 1],
          ![22, -21, 25, 1], ![32, -32, 8, 8], ![13, -14, 29, 1], ![10, -19, 27, 1],
          ![18, -12, 27, 3], ![24, -19, 26, 1], ![8, 12, 32, 2], ![12, -15, 29, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 233. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -15, 29, 1], ![28, -24, 22, 2], ![33, -22, 11, 11], ![0, 0, 0, 27],
          ![20, -19, 27, 1], ![14, -13, 30, 1], ![28, -24, 20, 4], ![14, -16, 29, 1],
          ![18, -22, 26, 1], ![14, -24, 24, 2], ![23, -25, 24, 1], ![8, -12, 31, 1],
          ![24, -19, 27, 1], ![19, -26, 24, 1], ![12, 24, 24, 6], ![8, -6, 33, 1],
          ![15, -25, 25, 1], ![28, -32, 18, 2], ![15, -15, 30, 1], ![12, -22, 27, 1],
          ![20, -25, 25, 1], ![12, -9, 30, 3], ![12, -18, 28, 2], ![14, -16, 30, 1],
          ![10, -14, 31, 1], ![0, 0, 0, 28], ![17, -26, 25, 1], ![13, -19, 29, 1],
          ![25, -25, 25, 1], ![35, -27, 22, 1], ![14, -14, 30, 2], ![22, -26, 25, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 233. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -27, 21, 3], ![28, -28, 22, 2], ![15, -12, 32, 1], ![17, -27, 25, 1],
          ![22, -16, 30, 1], ![15, -24, 27, 1], ![28, -28, 20, 4], ![30, -36, 15, 3],
          ![22, -27, 25, 1], ![18, -8, 32, 2], ![22, -17, 30, 1], ![14, -21, 29, 1],
          ![9, -17, 31, 1], ![15, -14, 32, 1], ![20, -8, 32, 2], ![17, -25, 27, 1],
          ![0, 0, 0, 29], ![20, -28, 24, 2], ![27, -18, 27, 3], ![18, -17, 31, 1],
          ![24, -28, 25, 1], ![29, -12, 31, 1], ![14, -22, 28, 2], ![24, -34, 21, 1],
          ![10, -7, 35, 1], ![36, -24, 12, 12], ![24, -27, 26, 1], ![10, -19, 31, 1],
          ![28, -20, 29, 1], ![10, -17, 32, 1], ![8, -8, 34, 2], ![24, -17, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 233. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -21, 29, 1], ![60, -30, 10, 2], ![24, -31, 24, 1], ![10, -20, 31, 1],
          ![36, -36, 9, 9], ![15, -20, 31, 1], ![24, -48, -32, 8], ![8, -16, 33, 1],
          ![38, -15, 29, 1], ![24, -30, 24, 2], ![13, -6, 36, 1], ![12, -18, 30, 3],
          ![13, -21, 31, 1], ![27, -15, 32, 1], ![20, -20, 30, 2], ![17, -25, 29, 1],
          ![18, -25, 29, 1], ![18, -34, 22, 2], ![8, -15, 34, 1], ![12, -12, 35, 1],
          ![56, 0, 14, 7], ![13, -20, 32, 1], ![18, -24, 24, 6], ![14, -26, 29, 1],
          ![18, -22, 31, 1], ![48, -24, 20, 4], ![19, -26, 29, 1], ![14, -13, 35, 1],
          ![14, -16, 34, 1], ![15, -12, 33, 3], ![44, -32, 20, 2], ![12, -7, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 233. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 31], ![10, -14, 34, 2], ![23, -20, 32, 1], ![8, -12, 36, 1],
          ![5, -9, 37, 1], ![23, -15, 34, 1], ![28, -20, 28, 4], ![28, -34, 24, 1],
          ![18, -27, 27, 3], ![10, -20, 32, 2], ![19, -24, 31, 1], ![20, -24, 31, 1],
          ![20, -22, 32, 1], ![31, -34, 24, 1], ![16, -28, 28, 2], ![15, -15, 33, 3],
          ![15, -25, 31, 1], ![20, -20, 32, 2], ![15, -27, 30, 1], ![10, -17, 35, 1],
          ![12, -17, 35, 1], ![39, -26, 13, 13], ![28, -18, 32, 2], ![10, -12, 37, 1],
          ![14, -24, 32, 1], ![0, 0, 0, 32], ![24, -33, 24, 3], ![14, 28, 28, 7],
          ![14, -28, 30, 1], ![29, -24, 31, 1], ![10, -18, 34, 2], ![34, -32, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 233. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -29, 29, 1], ![36, -24, 24, 6], ![14, -21, 34, 1], ![14, -27, 31, 1],
          ![10, -14, 37, 1], ![23, -30, 29, 1], ![4, 24, 36, 4], ![14, -14, 37, 1],
          ![30, -25, 31, 1], ![24, -30, 28, 2], ![23, -25, 32, 1], ![10, -20, 35, 1],
          ![24, -30, 27, 3], ![15, -20, 35, 1], ![16, -24, 32, 2], ![4, -6, 40, 1],
          ![24, -34, 27, 1], ![16, -20, 34, 2], ![27, -25, 32, 1], ![0, 0, 0, 33],
          ![12, -21, 35, 1], ![15, -27, 32, 1], ![4, -2, 40, 2], ![17, -21, 35, 1],
          ![15, -29, 31, 1], ![20, -28, 28, 4], ![33, -30, 29, 1], ![22, -15, 37, 1],
          ![28, -36, 26, 1], ![13, -26, 33, 1], ![24, -18, 30, 6], ![18, -26, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 233. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![43, -21, 31, 1], ![8, -12, 38, 2], ![24, -31, 30, 1], ![20, -22, 35, 1],
          ![20, -17, 37, 1], ![27, -54, -36, 9], ![28, -28, 28, 4], ![10, -10, 40, 1],
          ![22, -17, 37, 1], ![8, -6, 40, 2], ![15, -29, 32, 1], ![14, -19, 37, 1],
          ![15, -19, 37, 1], ![22, -25, 34, 1], ![0, 0, 0, 34], ![28, -26, 33, 1],
          ![27, -33, 27, 3], ![24, -10, 38, 2], ![7, -12, 40, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 233. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Witnesses :
    Fin 15 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block014Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233_checked :
    ∀ b : Fin 15,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Block014_checked

/-- The checked finite certificate for representative 233. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative233_checked

/-- Escalation code for representative 234. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 6, 0)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 234. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 1, 2, 1], ![2, 2, 4, 2], ![5, -2, 2, 1], ![3, 3, 6, 3], ![3, -3, 4, 1],
          ![3, -4, 4, 1], ![4, 4, 8, 4], ![5, -5, 4, 1], ![2, -3, 6, 1], ![10, -4, 4, 2],
          ![7, -7, 3, 1], ![3, -5, 6, 1], ![4, 1, 8, 1], ![3, -6, 6, 1], ![6, 6, 12, 6],
          ![8, -6, 6, 1], ![4, -4, 8, 1], ![6, -6, 8, 2], ![3, -3, 9, 1], ![7, 7, 14, 7],
          ![8, -5, 8, 1], ![15, -6, 6, 3], ![6, -8, 8, 2], ![7, -7, 8, 1],
          ![12, -12, -3, 1], ![8, 8, 16, 8], ![10, -5, 9, 1], ![6, -2, 11, 1],
          ![5, -9, 8, 1], ![5, -8, 9, 1], ![10, -10, 8, 2], ![6, -12, 6, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 234. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 9, 18, 9], ![4, -6, 12, 2], ![3, -4, 12, 1], ![6, -4, 12, 1], ![2, -2, 13, 1],
          ![5, -2, 13, 1], ![20, -8, 8, 4], ![9, -9, 12, 3], ![4, -4, 13, 1],
          ![14, -14, 6, 2], ![3, -5, 13, 1], ![6, -12, 9, 1], ![3, -3, 14, 1],
          ![7, -8, 12, 1], ![6, -10, 12, 2], ![6, -4, 14, 1], ![11, 11, 22, 11],
          ![8, 2, 16, 2], ![9, -12, 12, 3], ![11, -9, 12, 1], ![8, -14, 9, 1],
          ![12, -7, 13, 1], ![6, -12, 12, 2], ![22, -12, 7, 1], ![16, -8, 12, 1],
          ![12, 12, 24, 12], ![7, -10, 13, 1], ![6, -3, 16, 1], ![10, -8, 14, 1],
          ![14, -9, 13, 1], ![16, -12, 12, 2], ![2, -2, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 234. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![7, -13, 12, 1], ![8, -8, 16, 2], ![7, -12, 13, 1], ![13, 13, 26, 13],
          ![15, -15, 12, 3], ![12, -15, 11, 1], ![12, -12, 16, 4], ![2, -2, 18, 1],
          ![6, -8, 16, 1], ![6, -6, 18, 2], ![7, -2, 18, 1], ![6, -9, 18, 3],
          ![4, -4, 18, 1], ![7, -7, 17, 1], ![14, 14, 28, 14], ![14, -14, 13, 1],
          ![6, -8, 17, 1], ![16, -10, 16, 2], ![3, -3, 19, 1], ![12, -10, 16, 1],
          ![8, -11, 16, 1], ![13, -14, 14, 1], ![30, -12, 12, 6], ![8, -4, 19, 1],
          ![6, -12, 16, 1], ![12, -16, 16, 4], ![11, -12, 16, 1], ![12, -18, 12, 1],
          ![5, -9, 18, 1], ![21, -21, 9, 3], ![14, -14, 16, 2], ![12, -13, 16, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 234. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -12, 16, 1], ![24, -24, -6, 2], ![11, -7, 19, 1], ![12, -12, 17, 1],
          ![10, -8, 19, 1], ![7, -13, 17, 1], ![16, 16, 32, 16], ![8, -15, 16, 1],
          ![9, -15, 18, 3], ![20, -10, 18, 2], ![3, -5, 21, 1], ![10, -10, 19, 1],
          ![12, -12, 18, 1], ![3, -6, 21, 1], ![12, -4, 22, 2], ![12, 3, 24, 3],
          ![13, -19, 14, 1], ![10, -18, 16, 2], ![17, -20, 13, 1], ![17, 17, 34, 17],
          ![10, -14, 18, 1], ![35, -14, 14, 7], ![10, -16, 18, 2], ![14, -14, 18, 1],
          ![22, -15, 16, 1], ![20, -20, 16, 4], ![9, -18, 18, 3], ![5, -7, 22, 1],
          ![7, -7, 22, 1], ![7, -10, 21, 1], ![12, -24, 12, 2], ![6, -8, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 234. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -15, 18, 1], ![18, 18, 36, 18], ![8, -11, 21, 1], ![6, -9, 22, 1],
          ![8, -9, 22, 1], ![27, -20, 13, 1], ![8, -12, 24, 4], ![8, -3, 24, 1],
          ![15, -17, 18, 1], ![6, -8, 24, 2], ![17, -20, 16, 1], ![18, -20, 16, 1],
          ![24, -18, 18, 3], ![11, -13, 21, 1], ![12, -8, 24, 2], ![20, -17, 18, 1],
          ![19, 19, 38, 19], ![4, -4, 26, 2], ![18, -5, 23, 1], ![12, -12, 24, 3],
          ![12, -12, 22, 1], ![5, -8, 24, 1], ![10, -4, 26, 2], ![27, -15, 18, 1],
          ![11, -13, 22, 1], ![40, -16, 16, 8], ![10, -5, 25, 1], ![18, -18, 19, 1],
          ![8, -14, 22, 1], ![11, -14, 22, 1], ![18, -18, 24, 6], ![12, -12, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 234. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -10, 24, 1], ![8, -8, 26, 2], ![15, -5, 25, 1], ![7, -5, 26, 1],
          ![8, -5, 26, 1], ![9, -9, 27, 3], ![28, -28, 12, 4], ![12, -22, 18, 1],
          ![6, -12, 24, 1], ![6, -10, 26, 2], ![5, -10, 25, 1], ![14, -14, 23, 1],
          ![10, -10, 25, 1], ![8, -15, 23, 1], ![12, -24, 18, 2], ![12, -17, 22, 1],
          ![21, 21, 42, 21], ![6, -6, 28, 2], ![15, -10, 25, 1], ![8, -14, 24, 1],
          ![17, -17, 22, 1], ![11, -18, 22, 1], ![14, -16, 24, 2], ![24, -15, 24, 3],
          ![12, -20, 21, 1], ![12, -20, 24, 4], ![10, -17, 23, 1], ![3, -5, 28, 1],
          ![11, -19, 22, 1], ![15, -17, 23, 1], ![12, -8, 28, 2], ![16, -19, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 234. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -11, 26, 1], ![22, 22, 44, 22], ![45, -18, 18, 9], ![5, -7, 28, 1],
          ![7, -7, 28, 1], ![3, -4, 29, 1], ![16, 4, 32, 4], ![0, 0, 30, 1],
          ![11, -13, 26, 1], ![18, -24, 24, 6], ![15, -19, 23, 1], ![22, -28, 16, 1],
          ![5, -9, 28, 1], ![10, -5, 29, 1], ![22, -18, 24, 2], ![12, -20, 23, 1],
          ![16, -28, 17, 1], ![16, -28, 18, 2], ![20, -15, 25, 1], ![23, 23, 46, 23],
          ![21, -21, 24, 3], ![11, -13, 27, 1], ![24, -14, 26, 2], ![21, -21, 28, 7],
          ![10, -8, 29, 1], ![12, -24, 24, 4], ![6, -9, 29, 1], ![36, -36, -9, 3],
          ![16, -23, 22, 1], ![15, -20, 24, 1], ![44, -24, 14, 2], ![20, -9, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 234. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -17, 26, 1], ![32, -16, 24, 2], ![15, -12, 28, 1], ![20, -20, 24, 1],
          ![16, -17, 26, 1], ![17, -12, 28, 1], ![24, 24, 48, 24], ![12, -18, 26, 1],
          ![10, -20, 25, 1], ![14, -20, 26, 2], ![15, -20, 25, 1], ![14, -14, 28, 1],
          ![21, -17, 26, 1], ![30, -15, 27, 3], ![12, -6, 32, 2], ![12, -15, 28, 1],
          ![13, -15, 28, 1], ![20, -16, 28, 2], ![21, -18, 26, 1], ![13, -23, 24, 1],
          ![15, -23, 24, 1], ![15, -13, 29, 1], ![28, -18, 26, 2], ![12, -8, 31, 1],
          ![18, -6, 33, 3], ![32, -24, 24, 4], ![18, -25, 23, 1], ![10, -17, 28, 1],
          ![12, -17, 28, 1], ![25, -32, 17, 1], ![4, -4, 34, 2], ![15, -27, 24, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 234. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -10, 31, 1], ![14, -26, 24, 2], ![8, -11, 31, 1], ![22, -27, 22, 1],
          ![22, -32, 18, 1], ![11, -22, 26, 1], ![16, -16, 32, 4], ![6, -12, 31, 1],
          ![25, -27, 22, 1], ![14, -24, 26, 2], ![15, -24, 27, 3], ![10, -15, 30, 1],
          ![15, -19, 28, 1], ![7, -13, 31, 1], ![26, 26, 52, 26], ![16, -23, 26, 1],
          ![17, -23, 26, 1], ![30, -30, 24, 6], ![21, -28, 28, 7], ![12, -22, 27, 1],
          ![5, -5, 34, 1], ![17, -20, 28, 1], ![24, -30, 22, 2], ![18, -18, 29, 1],
          ![10, -12, 32, 1], ![24, -24, 32, 8], ![8, -15, 31, 1], ![21, -27, 24, 1],
          ![18, -36, 18, 3], ![16, -23, 27, 1], ![4, -4, 36, 2], ![13, -25, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 234. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -20, 29, 1], ![12, -16, 32, 2], ![55, -22, 22, 11], ![27, 27, 54, 27],
          ![16, -13, 32, 1], ![25, -18, 29, 1], ![12, -12, 36, 4], ![18, -24, 27, 1],
          ![10, -12, 33, 1], ![14, -4, 36, 2], ![25, -28, 24, 1], ![22, -22, 28, 1],
          ![13, -9, 34, 1], ![15, -12, 33, 1], ![12, -18, 36, 6], ![10, -20, 30, 1],
          ![12, -18, 31, 1], ![8, -8, 36, 2], ![25, -20, 29, 1], ![14, -24, 28, 1],
          ![10, -14, 33, 1], ![9, -12, 36, 3], ![14, -14, 34, 2], ![6, -12, 34, 1],
          ![10, -17, 32, 1], ![28, 28, 56, 28], ![8, -15, 33, 1], ![15, -17, 32, 1],
          ![13, -25, 28, 1], ![32, -23, 27, 1], ![28, -28, 26, 2], ![12, -20, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 234. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -12, 36, 3], ![12, -16, 34, 2], ![13, -24, 29, 1], ![16, -24, 29, 1],
          ![8, -14, 34, 1], ![11, -14, 34, 1], ![32, -20, 32, 4], ![6, -6, 39, 3],
          ![13, -19, 32, 1], ![6, -6, 38, 2], ![25, -30, 25, 1], ![10, -15, 34, 1],
          ![20, -13, 34, 1], ![23, -15, 33, 1], ![24, -20, 32, 2], ![15, -27, 28, 1],
          ![29, 29, 58, 29], ![16, -22, 32, 2], ![15, -6, 39, 3], ![23, -13, 34, 1],
          ![8, -11, 36, 1], ![18, -29, 27, 1], ![26, -28, 28, 2], ![20, -15, 34, 1],
          ![13, -11, 36, 1], ![60, -24, 24, 12], ![16, -23, 31, 1], ![15, -25, 30, 1],
          ![37, -33, 22, 1], ![11, -9, 37, 1], ![16, -8, 38, 2], ![20, -25, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 234. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -22, 32, 1], ![12, -24, 32, 2], ![13, -18, 34, 1], ![15, -29, 28, 1],
          ![27, -27, 36, 9], ![33, -24, 29, 1], ![24, -32, 32, 8], ![18, -18, 34, 1],
          ![40, -20, 29, 1], ![22, -24, 32, 2], ![31, -29, 27, 1], ![12, -12, 39, 3],
          ![16, -19, 34, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 234. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Witnesses :
    Fin 12 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block011Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234_checked :
    ∀ b : Fin 12,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Block011_checked

/-- The checked finite certificate for representative 234. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative234_checked

/-- Escalation code for representative 235. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 6, 1)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 235. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 2, 1], ![0, 0, 4, 2], ![1, 0, 4, 1], ![0, 0, 6, 3], ![3, -4, 3, 1],
          ![6, -4, 3, 1], ![0, 0, 8, 4], ![4, -5, 4, 1], ![4, -2, 6, 1], ![2, 0, 8, 2],
          ![3, -4, 6, 1], ![6, -4, 6, 1], ![3, 1, 8, 1], ![4, -4, 7, 1], ![0, 0, 12, 6],
          ![4, -3, 8, 1], ![1, -1, 9, 1], ![6, -8, 6, 2], ![6, 0, 9, 1], ![0, 0, 14, 7],
          ![7, -2, 9, 1], ![3, 0, 12, 3], ![12, -8, 6, 2], ![6, -5, 9, 1], ![3, 1, 11, 1],
          ![0, 0, 16, 8], ![7, -12, 4, 1], ![5, -7, 9, 1], ![7, -7, 9, 1], ![3, 4, 12, 1],
          ![8, -10, 8, 2], ![10, -5, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 235. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 18, 9], ![8, -4, 12, 2], ![10, 4, 11, 1], ![4, -4, 12, 1], ![3, -1, 13, 1],
          ![6, 0, 13, 1], ![4, 0, 16, 4], ![9, -12, 9, 3], ![6, -11, 9, 1],
          ![6, -8, 12, 2], ![6, -4, 13, 1], ![4, -5, 13, 1], ![6, -5, 13, 1],
          ![10, -12, 9, 1], ![12, -8, 12, 2], ![11, -4, 13, 1], ![0, 0, 22, 11],
          ![6, 2, 16, 2], ![18, -12, 9, 3], ![10, -9, 12, 1], ![10, -11, 11, 1],
          ![8, -16, 7, 1], ![8, -8, 14, 2], ![5, -7, 14, 1], ![7, -7, 14, 1],
          ![0, 0, 24, 12], ![-2, 4, 17, 1], ![16, -11, 11, 1], ![9, -10, 13, 1],
          ![3, -4, 16, 1], ![8, -6, 16, 2], ![8, -11, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 235. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -4, 16, 1], ![2, -2, 18, 2], ![18, -12, 11, 1], ![0, 0, 26, 13],
          ![12, -15, 12, 3], ![4, -4, 17, 1], ![12, -16, 12, 4], ![8, -7, 16, 1],
          ![5, -5, 17, 1], ![12, 0, 18, 2], ![7, -12, 14, 1], ![12, -6, 18, 3],
          ![10, -5, 17, 1], ![3, -4, 18, 1], ![0, 0, 28, 14], ![8, -7, 17, 1],
          ![4, -5, 18, 1], ![14, -4, 18, 2], ![13, -16, 12, 1], ![9, -5, 18, 1],
          ![7, -2, 19, 1], ![20, -16, 11, 1], ![6, 0, 24, 6], ![10, -9, 17, 1],
          ![14, -17, 12, 1], ![24, -16, 12, 4], ![9, -12, 16, 1], ![11, -19, 11, 1],
          ![5, -6, 19, 1], ![9, -12, 18, 3], ![12, -10, 18, 2], ![5, -7, 19, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 235. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![7, -7, 19, 1], ![6, 2, 22, 2], ![8, -12, 17, 1], ![8, -14, 16, 1],
          ![10, -17, 14, 1], ![24, -20, 9, 1], ![0, 0, 32, 16], ![15, -17, 14, 1],
          ![18, -12, 18, 3], ![14, -24, 8, 2], ![6, -4, 21, 1], ![16, -10, 18, 1],
          ![9, -14, 17, 1], ![18, -12, 17, 1], ![10, -14, 18, 2], ![9, 3, 24, 3],
          ![9, -13, 18, 1], ![14, -14, 18, 2], ![15, -16, 16, 1], ![0, 0, 34, 17],
          ![7, -12, 19, 1], ![7, 0, 28, 7], ![6, 8, 24, 2], ![19, -14, 17, 1],
          ![16, -11, 19, 1], ![16, -20, 16, 4], ![12, -12, 21, 3], ![8, -9, 21, 1],
          ![19, -13, 18, 1], ![19, -20, 14, 1], ![20, -10, 20, 2], ![9, -7, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 235. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -16, 18, 1], ![0, 0, 36, 18], ![13, -16, 18, 1], ![6, -11, 21, 1],
          ![9, -15, 19, 1], ![15, -24, 12, 1], ![16, -8, 24, 4], ![10, -9, 22, 1],
          ![18, -16, 18, 1], ![20, 8, 22, 2], ![10, -16, 19, 1], ![10, -10, 22, 1],
          ![12, -9, 24, 3], ![14, -12, 21, 1], ![8, -8, 24, 2], ![9, -5, 24, 1],
          ![0, 0, 38, 19], ![6, -2, 26, 2], ![23, -16, 18, 1], ![3, -3, 27, 3],
          ![11, -14, 21, 1], ![20, -16, 19, 1], ![12, 0, 26, 2], ![11, -10, 23, 1],
          ![14, -12, 22, 1], ![8, 0, 32, 8], ![11, -20, 18, 1], ![14, -20, 18, 1],
          ![10, -5, 25, 1], ![11, 4, 26, 1], ![18, -24, 18, 6], ![11, -16, 21, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 235. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -10, 24, 1], ![12, -22, 18, 2], ![0, 0, 27, 1], ![8, -4, 26, 1],
          ![9, -13, 23, 1], ![18, 0, 27, 3], ![12, -16, 24, 4], ![11, -11, 24, 1],
          ![14, -13, 23, 1], ![12, -8, 26, 2], ![7, -12, 24, 1], ![10, -12, 24, 1],
          ![5, -10, 25, 1], ![4, -4, 27, 1], ![8, -10, 26, 2], ![9, -15, 23, 1],
          ![0, 0, 42, 21], ![12, -10, 26, 2], ![10, -4, 27, 1], ![13, -19, 21, 1],
          ![6, -9, 26, 1], ![8, -16, 23, 1], ![20, -24, 18, 2], ![21, -6, 27, 3],
          ![4, -7, 27, 1], ![24, -16, 24, 4], ![3, -4, 28, 1], ![9, -15, 24, 1],
          ![11, -15, 24, 1], ![18, -16, 23, 1], ![22, -8, 26, 2], ![10, -11, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 235. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -11, 26, 1], ![0, 0, 44, 22], ![9, 0, 36, 9], ![8, -12, 26, 1],
          ![19, -25, 18, 1], ![15, -16, 24, 1], ![12, 4, 32, 4], ![23, -16, 23, 1],
          ![10, -17, 24, 1], ![36, -24, 18, 6], ![32, -32, 9, 1], ![8, -11, 27, 1],
          ![15, -15, 25, 1], ![27, -12, 24, 1], ![20, -18, 24, 2], ![8, -9, 28, 1],
          ![24, -32, 12, 1], ![20, -22, 22, 2], ![14, -20, 23, 1], ![0, 0, 46, 23],
          ![18, -15, 27, 3], ![14, -12, 27, 1], ![16, -32, 14, 2], ![21, -28, 21, 7],
          ![18, -22, 22, 1], ![16, -16, 28, 4], ![16, -24, 21, 1], ![9, 3, 33, 3],
          ![9, -14, 27, 1], ![11, -20, 24, 1], ![10, -14, 28, 2], ![21, -24, 21, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 235. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -20, 24, 1], ![14, -14, 28, 2], ![25, -32, 14, 1], ![13, -17, 26, 1],
          ![9, -13, 28, 1], ![15, -24, 22, 1], ![0, 0, 48, 24], ![16, -21, 24, 1],
          ![10, -11, 29, 1], ![-4, 8, 34, 2], ![10, -20, 25, 1], ![28, -22, 22, 1],
          ![7, -12, 29, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 235. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Witnesses :
    Fin 8 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block007Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235_checked :
    ∀ b : Fin 8,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Block007_checked

/-- The checked finite certificate for representative 235. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative235_checked

/-- Escalation code for representative 236. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 6, 2)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 236. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![1, -2, 3, 1], ![0, 0, 0, 3], ![0, 0, 5, 1],
          ![3, -6, -1, 1], ![0, 0, 0, 4], ![8, -1, 4, 1], ![10, -5, 0, 1], ![2, -4, 6, 2],
          ![5, -5, 5, 1], ![8, -6, 4, 1], ![1, 3, 8, 1], ![13, -6, -1, 1], ![0, 0, 0, 6],
          ![-2, 4, 9, 1], ![6, -2, 8, 1], ![0, 0, 10, 2], ![1, 8, 8, 1], ![0, 0, 0, 7],
          ![0, 0, 10, 1], ![3, -6, 9, 3], ![6, -12, -2, 2], ![8, -11, 4, 1],
          ![6, -7, 8, 1], ![0, 0, 0, 8], ![11, -12, 3, 1], ![8, -6, 9, 1],
          ![5, -5, 10, 1], ![13, -1, 9, 1], ![16, -2, 8, 2], ![18, -6, -6, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 236. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 9], ![20, -10, 0, 2], ![1, 3, 13, 1], ![18, -11, 4, 1], ![16, -7, 8, 1],
          ![13, -16, -1, 1], ![4, -8, 12, 4], ![0, 0, 15, 3], ![6, -12, 8, 1],
          ![10, -10, 10, 2], ![5, -10, 10, 1], ![3, -1, 14, 1], ![10, -10, 10, 1],
          ![13, -11, 9, 1], ![16, -12, 8, 2], ![8, -1, 14, 1], ![0, 0, 0, 11],
          ![2, 6, 16, 2], ![9, -18, -3, 3], ![18, -16, 4, 1], ![20, -5, 10, 1],
          ![3, -6, 14, 1], ![26, -12, -2, 2], ![8, -6, 14, 1], ![10, 0, 15, 1],
          ![0, 0, 0, 12], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 236. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Witnesses :
    Fin 2 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Block001Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236_checked :
    ∀ b : Fin 2,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Block001_checked

/-- The checked finite certificate for representative 236. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative236_checked

/-- Escalation code for representative 237. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 6, 3)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 237. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 1, 1], ![2, 0, 2, 2], ![2, 2, 3, 1], ![3, 0, 3, 3], ![4, -1, 4, 1],
          ![7, -4, 2, 1], ![4, 0, 4, 4], ![7, -3, 4, 1], ![5, -6, 3, 1], ![4, 4, 6, 2],
          ![9, -4, 4, 1], ![1, -2, 7, 1], ![5, -9, 1, 1], ![6, -2, 7, 1], ![6, 0, 6, 6],
          ![5, -1, 8, 1], ![2, -3, 8, 1], ![8, -2, 8, 2], ![4, -6, 7, 1], ![7, 0, 7, 7],
          ![2, -3, 9, 1], ![6, 6, 9, 3], ![14, -8, 4, 2], ![7, -11, 4, 1], ![9, -9, 6, 1],
          ![8, 0, 8, 8], ![4, -6, 9, 1], ![6, -8, 8, 1], ![7, -13, 3, 1], ![6, -10, 7, 1],
          ![14, -6, 8, 2], ![15, -9, 6, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 237. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 9, 9], ![10, -12, 6, 2], ![12, -14, 3, 1], ![6, -2, 12, 1], ![9, -9, 9, 1],
          ![9, 0, 12, 1], ![8, 8, 12, 4], ![12, -3, 12, 3], ![6, -5, 12, 1],
          ![18, -8, 8, 2], ![0, 10, 13, 1], ![7, -3, 13, 1], ![2, -1, 14, 1],
          ![17, -16, 2, 1], ![2, -4, 14, 2], ![2, -3, 14, 1], ![11, 0, 11, 11],
          ![10, -18, 2, 2], ![21, -12, 6, 3], ![7, -9, 12, 1], ![12, -13, 9, 1],
          ![9, -4, 14, 1], ![12, -4, 14, 2], ![12, -9, 12, 1], ![12, -3, 14, 1],
          ![12, 0, 12, 12], ![14, -14, 9, 1], ![5, -5, 15, 1], ![11, -17, 7, 1],
          ![7, -8, 14, 1], ![10, -2, 16, 2], ![10, -5, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 237. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![5, -9, 14, 1], ![4, -6, 16, 2], ![10, -14, 11, 1], ![13, 0, 13, 13],
          ![21, -9, 12, 3], ![6, -2, 17, 1], ![16, -4, 16, 4], ![11, -15, 11, 1],
          ![7, -11, 14, 1], ![8, -12, 14, 2], ![5, 0, 18, 1], ![15, -18, 9, 3],
          ![12, -13, 13, 1], ![4, -6, 17, 1], ![14, 0, 14, 14], ![5, -9, 16, 1],
          ![2, -4, 18, 1], ![4, -6, 18, 2], ![9, -16, 12, 1], ![6, -10, 16, 1],
          ![10, -15, 13, 1], ![15, -8, 16, 1], ![12, 12, 18, 6], ![10, -5, 18, 1],
          ![7, -9, 17, 1], ![28, -16, 8, 4], ![15, 0, 18, 1], ![18, -8, 16, 1],
          ![12, -9, 17, 1], ![27, -12, 12, 3], ![14, -22, 8, 2], ![15, -19, 11, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 237. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![7, -11, 17, 1], ![18, -18, 12, 2], ![14, -10, 17, 1], ![10, -15, 15, 1],
          ![13, -13, 16, 1], ![12, -18, 13, 1], ![16, 0, 16, 16], ![15, -15, 15, 1],
          ![3, -6, 21, 3], ![8, -12, 18, 2], ![11, -20, 12, 1], ![9, -15, 16, 1],
          ![11, -15, 16, 1], ![1, 0, 22, 1], ![12, -16, 16, 2], ![15, -27, 3, 3],
          ![6, -5, 21, 1], ![14, -26, 6, 2], ![22, -18, 13, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 237. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Witnesses :
    Fin 4 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block003Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237_checked :
    ∀ b : Fin 4,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Block003_checked

/-- The checked finite certificate for representative 237. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative237_checked

/-- Escalation code for representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 6, 4)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 1, 1], ![0, 0, 2, 2], ![2, -1, 3, 1], ![0, 0, 3, 3], ![5, -5, 0, 1],
          ![7, -1, 3, 1], ![0, 0, 4, 4], ![0, 0, 6, 1], ![3, -5, 4, 1], ![4, -2, 6, 2],
          ![5, -2, 6, 1], ![7, -1, 6, 1], ![4, -7, 4, 1], ![3, -3, 7, 1], ![0, 0, 6, 6],
          ![4, -6, 6, 1], ![4, -2, 8, 1], ![10, -10, 0, 2], ![7, -5, 7, 1], ![0, 0, 7, 7],
          ![4, -8, 6, 1], ![6, -3, 9, 3], ![14, -2, 6, 2], ![8, -2, 9, 1],
          ![12, -10, 4, 1], ![0, 0, 8, 8], ![7, -5, 9, 1], ![9, -7, 8, 1],
          ![10, -10, 6, 1], ![4, -7, 9, 1], ![0, 0, 12, 2], ![9, -13, 4, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 9, 9], ![6, -10, 8, 2], ![9, -8, 9, 1], ![6, -1, 12, 1], ![3, -3, 12, 1],
          ![3, 2, 13, 1], ![8, -4, 12, 4], ![15, -15, 0, 3], ![3, -5, 12, 1],
          ![10, -4, 12, 2], ![3, -3, 13, 1], ![6, -6, 12, 1], ![2, 0, 14, 1],
          ![8, -3, 13, 1], ![14, -2, 12, 2], ![4, -2, 14, 1], ![0, 0, 11, 11],
          ![8, -14, 8, 2], ![21, -3, 9, 3], ![10, -10, 11, 1], ![12, -16, 6, 1],
          ![7, -11, 11, 1], ![6, -6, 14, 2], ![8, -5, 14, 1], ![8, -10, 12, 1],
          ![0, 0, 12, 12], ![15, -8, 12, 1], ![6, -11, 12, 1], ![8, -7, 14, 1],
          ![13, -8, 13, 1], ![8, -12, 12, 2], ![4, -3, 16, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -8, 12, 1], ![8, -4, 16, 2], ![7, -11, 13, 1], ![0, 0, 13, 13], ![0, 0, 18, 3],
          ![7, -10, 14, 1], ![20, -20, 0, 4], ![13, -13, 12, 1], ![10, -5, 16, 1],
          ![14, -10, 14, 2], ![13, -12, 13, 1], ![9, -15, 12, 3], ![4, -1, 18, 1],
          ![7, -5, 17, 1], ![0, 0, 14, 14], ![6, -6, 17, 1], ![5, -3, 18, 1],
          ![8, -16, 12, 2], ![10, -17, 11, 1], ![10, -16, 12, 1], ![15, -7, 16, 1],
          ![5, -8, 17, 1], ![12, -6, 18, 6], ![4, -6, 18, 1], ![10, -8, 17, 1],
          ![28, -4, 12, 4], ![9, -16, 13, 1], ![12, -16, 13, 1], ![8, -15, 14, 1],
          ![15, -6, 18, 3], ![16, -4, 18, 2], ![8, -8, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -12, 16, 1], ![24, -20, 8, 2], ![13, -10, 17, 1], ![17, -15, 14, 1],
          ![10, -20, 11, 1], ![8, -7, 19, 1], ![0, 0, 16, 16], ![4, -8, 19, 1],
          ![21, -3, 18, 3], ![14, -10, 18, 2], ![16, -11, 17, 1], ![9, -11, 18, 1],
          ![18, -18, 13, 1], ![9, -18, 14, 1], ![18, -14, 16, 2], ![12, -21, 12, 3],
          ![8, -10, 19, 1], ![20, -20, 12, 2], ![9, -16, 16, 1], ![0, 0, 17, 17],
          ![8, -13, 18, 1], ![14, -7, 21, 7], ![8, -14, 18, 2], ![13, -13, 18, 1],
          ![10, -17, 16, 1], ![0, 0, 24, 4], ![9, -9, 21, 3], ![4, -8, 21, 1],
          ![24, -7, 18, 1], ![9, -8, 21, 1], ![18, -26, 8, 2], ![6, -6, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -18, 16, 1], ![0, 0, 18, 18], ![14, -13, 19, 1], ![14, -8, 21, 1],
          ![18, -12, 19, 1], ![3, 0, 24, 1], ![12, -20, 16, 4], ![10, -18, 17, 1],
          ![32, -16, 13, 1], ![18, -16, 18, 2], ![12, -15, 19, 1], ![10, -20, 16, 1],
          ![12, -18, 18, 3], ![7, -12, 21, 1], ![12, -2, 24, 2], ![8, -10, 22, 1],
          ![0, 0, 19, 19], ![6, -6, 24, 2], ![13, -18, 18, 1], ![12, -6, 24, 3],
          ![10, -8, 23, 1], ![13, -20, 17, 1], ![6, 4, 26, 2], ![15, -15, 20, 1],
          ![19, -21, 16, 1], ![16, -8, 24, 8], ![17, -10, 22, 1], ![9, -7, 24, 1],
          ![16, -11, 22, 1], ![15, -21, 17, 1], ![30, -30, 0, 6], ![20, -15, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -7, 24, 1], ![6, -10, 24, 2], ![12, -19, 19, 1], ![15, -13, 22, 1],
          ![8, -12, 23, 1], ![21, -15, 21, 3], ![20, -8, 24, 4], ![10, -2, 26, 1],
          ![18, -13, 22, 1], ![6, -6, 26, 2], ![10, -17, 21, 1], ![13, -15, 22, 1],
          ![20, -13, 22, 1], ![15, -17, 21, 1], ![12, -12, 24, 2], ![10, -16, 22, 1],
          ![0, 0, 21, 21], ![4, 0, 28, 2], ![5, -10, 25, 1], ![10, -20, 20, 1],
          ![10, -10, 25, 1], ![15, -20, 20, 1], ![16, -6, 26, 2], ![12, -24, 18, 3],
          ![14, -22, 19, 1], ![28, -4, 24, 4], ![15, -10, 25, 1], ![6, -6, 27, 1],
          ![10, -18, 22, 1], ![13, -18, 22, 1], ![8, -4, 28, 2], ![23, -23, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -7, 26, 1], ![0, 0, 22, 22], ![18, -9, 27, 9], ![13, -15, 24, 1],
          ![7, -11, 26, 1], ![25, -20, 20, 1], ![16, -28, 16, 4], ![12, -11, 26, 1],
          ![10, -18, 23, 1], ![42, -6, 18, 6], ![19, -17, 23, 1], ![14, -28, 16, 1],
          ![12, -12, 26, 1], ![19, -28, 16, 1], ![20, -20, 22, 2], ![9, -13, 26, 1],
          ![14, -17, 24, 1], ![24, -32, 12, 2], ![15, -15, 25, 1], ![0, 0, 23, 23],
          ![24, -6, 27, 3], ![15, -28, 17, 1], ![14, -22, 22, 2], ![35, -35, 0, 7],
          ![18, -27, 18, 1], ![12, -12, 28, 4], ![4, -7, 29, 1], ![36, -30, 12, 3],
          ![12, -19, 24, 1], ![10, -13, 27, 1], ![16, -10, 28, 2], ![7, -11, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -11, 28, 1], ![16, -20, 24, 2], ![15, -13, 27, 1], ![12, -20, 24, 1],
          ![14, -16, 26, 1], ![9, -12, 28, 1], ![0, 0, 24, 24], ![20, -23, 22, 1],
          ![10, -17, 26, 1], ![30, -16, 24, 2], ![12, -15, 27, 1], ![10, -13, 28, 1],
          ![12, -10, 29, 1], ![21, -15, 27, 3], ![12, -22, 24, 2], ![10, -16, 27, 1],
          ![10, -20, 25, 1], ![16, -14, 28, 2], ![15, -20, 25, 1], ![8, -12, 29, 1],
          ![16, -16, 27, 1], ![34, -17, 23, 1], ![26, -16, 26, 2], ![3, -3, 32, 1],
          ![27, -21, 24, 3], ![16, -24, 24, 4], ![27, -20, 24, 1], ![14, -23, 24, 1],
          ![4, -8, 31, 1], ![9, -16, 28, 1], ![8, -6, 32, 2], ![30, -30, 18, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -16, 28, 1], ![36, -16, 24, 2], ![25, -20, 25, 1], ![12, -24, 24, 1],
          ![9, -17, 28, 1], ![8, -15, 29, 1], ![16, -8, 32, 4], ![24, -23, 24, 1],
          ![14, -26, 23, 1], ![14, -22, 26, 2], ![12, -21, 27, 3], ![10, -18, 28, 1],
          ![12, -20, 27, 1], ![20, -7, 31, 1], ![0, 0, 26, 26], ![18, -28, 22, 1],
          ![22, -21, 26, 1], ![0, 0, 36, 6], ![49, -7, 21, 7], ![22, -25, 24, 1],
          ![12, -12, 31, 1], ![15, -21, 27, 1], ![14, -20, 28, 2], ![22, -22, 26, 1],
          ![20, -10, 31, 1], ![40, -40, 0, 8], ![9, -18, 29, 1], ![6, -11, 32, 1],
          ![27, -39, 12, 3], ![25, -22, 26, 1], ![26, -26, 24, 2], ![28, -25, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -27, 24, 1], ![20, -10, 32, 2], ![22, -11, 33, 11], ![0, 0, 27, 27],
          ![16, -11, 32, 1], ![15, -23, 27, 1], ![28, -20, 28, 4], ![8, -13, 32, 1],
          ![15, -25, 26, 1], ![26, -24, 26, 2], ![13, -20, 29, 1], ![14, -22, 28, 1],
          ![12, -16, 31, 1], ![17, -20, 29, 1], ![18, -30, 24, 6], ![28, -27, 24, 1],
          ![24, -28, 24, 1], ![8, -2, 36, 2], ![10, -17, 31, 1], ![13, -23, 28, 1],
          ![8, -15, 32, 1], ![27, -24, 27, 3], ![14, -10, 34, 2], ![8, -10, 34, 1],
          ![24, -22, 28, 1], ![0, 0, 28, 28], ![13, -22, 29, 1], ![10, -16, 32, 1],
          ![12, -1, 36, 1], ![15, -13, 33, 1], ![12, -12, 34, 2], ![24, -16, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -3, 36, 3], ![10, -6, 36, 2], ![18, -13, 33, 1], ![20, -26, 27, 1],
          ![14, -28, 26, 1], ![23, -22, 29, 1], ![16, -32, 24, 4], ![9, -9, 36, 3],
          ![34, -28, 24, 1], ![20, -34, 22, 2], ![15, -30, 25, 1], ![12, -24, 29, 1],
          ![20, -30, 25, 1], ![17, -24, 29, 1], ![20, -32, 24, 2], ![12, -7, 36, 1],
          ![0, 0, 29, 29], ![30, -14, 32, 2], ![9, 6, 39, 3], ![22, -24, 29, 1],
          ![18, -28, 27, 1], ![14, -17, 33, 1], ![10, -16, 34, 2], ![12, -15, 34, 1],
          ![14, -27, 28, 1], ![24, -12, 36, 12], ![13, -20, 32, 1], ![10, -10, 36, 1],
          ![30, -30, 25, 1], ![15, -18, 33, 1], ![8, -12, 36, 2], ![7, -11, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -22, 31, 1], ![20, -16, 34, 2], ![15, -28, 28, 1], ![15, -21, 32, 1],
          ![45, -45, 0, 9], ![7, -12, 36, 1], ![56, -8, 24, 8], ![30, -28, 27, 1],
          ![18, -30, 27, 1], ![18, -32, 26, 2], ![19, -27, 29, 1], ![9, -15, 36, 3],
          ![9, -13, 36, 1], ![30, -37, 21, 1], ![24, -32, 26, 2], ![20, -32, 26, 1],
          ![14, -13, 36, 1], ![16, -30, 28, 2], ![16, -31, 27, 1], ![13, -23, 32, 1],
          ![0, 0, 42, 7], ![15, -25, 31, 1], ![30, -12, 36, 6], ![24, -17, 34, 1],
          ![17, -19, 34, 1], ![32, -8, 36, 4], ![16, -11, 37, 1], ![20, -40, 20, 1],
          ![12, -20, 34, 1], ![9, -9, 39, 3], ![16, -16, 36, 2], ![18, -22, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 31, 31], ![24, -24, 32, 2], ![20, -35, 25, 1], ![14, -16, 36, 1],
          ![7, -11, 38, 1], ![15, -23, 33, 1], ![48, -40, 16, 4], ![17, -25, 32, 1],
          ![18, -18, 36, 3], ![26, -20, 34, 2], ![20, -23, 33, 1], ![15, -17, 36, 1],
          ![27, -31, 28, 1], ![13, -22, 34, 1], ![34, -30, 28, 2], ![6, 0, 42, 3],
          ![16, -26, 32, 1], ![20, -40, 22, 2], ![19, -22, 34, 1], ![10, -16, 37, 1],
          ![13, -13, 38, 1], ![26, -13, 39, 13], ![16, -14, 38, 2], ![32, -31, 28, 1],
          ![16, -16, 37, 1], ![0, 0, 32, 32], ![24, -9, 39, 3], ![21, -35, 28, 7],
          ![32, -19, 34, 1], ![19, -32, 29, 1], ![8, -16, 38, 2], ![12, -24, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -20, 36, 1], ![42, -6, 36, 6], ![17, -26, 33, 1], ![27, -17, 36, 1],
          ![28, -22, 34, 1], ![15, -18, 37, 1], ![28, -20, 36, 4], ![12, -16, 38, 1],
          ![20, -20, 36, 1], ![32, -22, 34, 2], ![23, -28, 32, 1], ![18, -25, 34, 1],
          ![12, -6, 42, 3], ![19, -27, 33, 1], ![18, -22, 36, 2], ![13, -17, 38, 1],
          ![14, -17, 38, 1], ![36, -36, 26, 2], ![8, -15, 39, 1], ![0, 0, 33, 33],
          ![8, -5, 42, 1], ![15, -28, 33, 1], ![18, -36, 28, 2], ![24, -21, 36, 1],
          ![20, -28, 33, 1], ![36, -28, 32, 4], ![39, -22, 33, 1], ![14, -23, 36, 1],
          ![18, -18, 38, 1], ![15, -21, 37, 1], ![24, -42, 24, 6], ![19, -27, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -20, 36, 1], ![16, -20, 38, 2], ![23, -35, 29, 1], ![38, -32, 29, 1],
          ![16, -31, 32, 1], ![63, -9, 27, 9], ![40, -40, 24, 4], ![14, -28, 34, 1],
          ![12, -12, 41, 1], ![18, -32, 32, 2], ![19, -33, 31, 1], ![14, -18, 39, 1],
          ![28, -17, 38, 1], ![7, -10, 42, 1], ![0, 0, 34, 34], ![12, -21, 38, 1],
          ![30, -30, 33, 3], ![16, -26, 36, 2], ![12, -19, 39, 1], ![6, -11, 42, 1],
          ![32, -16, 38, 1], ![39, -38, 26, 1], ![28, -14, 42, 14], ![36, -48, 18, 3],
          ![14, -26, 36, 1], ![16, -28, 36, 4], ![23, -37, 29, 1], ![18, -33, 32, 1],
          ![18, -22, 38, 1], ![17, -30, 34, 1], ![26, -26, 36, 2], ![18, -20, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -41, 26, 1], ![20, -34, 32, 2], ![21, -33, 33, 3], ![17, -27, 36, 1],
          ![13, -13, 42, 1], ![23, -32, 33, 1], ![0, 0, 48, 8], ![20, -23, 38, 1],
          ![22, -27, 36, 1], ![18, -18, 42, 6], ![10, -17, 41, 1], ![18, -13, 42, 1],
          ![16, -26, 37, 1], ![18, -33, 33, 1], ![8, -16, 42, 2], ![20, -26, 37, 1],
          ![18, -22, 39, 1], ![48, -14, 36, 2], ![9, -18, 41, 1], ![18, -35, 32, 1],
          ![24, -15, 42, 3], ![10, -5, 45, 1], ![18, -16, 42, 2], ![10, -16, 42, 1],
          ![18, -15, 42, 1], ![36, -52, 16, 4], ![19, -23, 39, 1], ![24, -30, 36, 3],
          ![16, -16, 42, 1], ![35, -14, 42, 7], ![12, -12, 44, 2], ![12, -24, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -33, 34, 1], ![28, -36, 32, 2], ![19, -26, 38, 1], ![10, -20, 41, 1],
          ![24, -33, 34, 1], ![15, -20, 41, 1], ![0, 0, 36, 36], ![10, -18, 42, 1],
          ![38, -32, 33, 1], ![28, -26, 38, 2], ![15, -18, 42, 1], ![18, -27, 38, 1],
          ![19, -27, 38, 1], ![45, -24, 36, 3], ![28, -16, 42, 2], ![19, -31, 36, 1],
          ![28, -28, 37, 1], ![36, -24, 38, 2], ![19, -21, 41, 1], ![22, -36, 33, 1],
          ![55, -55, 0, 11], ![25, -20, 41, 1], ![6, 0, 48, 2], ![18, -30, 37, 1],
          ![18, -33, 36, 3], ![24, -40, 32, 8], ![17, -32, 36, 1], ![20, -32, 36, 1],
          ![20, -22, 41, 1], ![19, -17, 43, 1], ![20, -36, 34, 2], ![24, -21, 42, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -38, 32, 1], ![64, -32, 26, 2], ![16, -31, 37, 1], ![0, 0, 37, 37],
          ![16, -21, 42, 1], ![23, -27, 39, 1], ![36, -32, 36, 4], ![35, -43, 28, 1],
          ![33, -27, 38, 1], ![24, -30, 38, 2], ![39, -24, 39, 3], ![9, -11, 46, 1],
          ![13, -17, 44, 1], ![23, -38, 33, 1], ![20, -40, 32, 2], ![8, -8, 47, 1],
          ![14, -11, 46, 1], ![24, -36, 36, 6], ![34, -37, 33, 1], ![23, -37, 34, 1],
          ![24, -37, 34, 1], ![15, -15, 45, 1], ![14, -24, 42, 2], ![19, -31, 38, 1],
          ![49, -7, 42, 7], ![24, -4, 48, 4], ![18, -33, 37, 1], ![23, -17, 44, 1],
          ![12, -9, 48, 3], ![23, -33, 37, 1], ![16, -20, 44, 2], ![20, -35, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -30, 39, 1], ![0, 0, 38, 38], ![22, -21, 43, 1], ![54, -24, 36, 3],
          ![22, -26, 41, 1], ![13, -20, 44, 1], ![12, -12, 48, 4], ![24, -32, 38, 1],
          ![10, -15, 46, 1], ![26, -36, 36, 2], ![16, -11, 47, 1], ![18, -25, 42, 1],
          ![15, -15, 46, 1], ![27, -26, 41, 1], ![24, -12, 48, 6], ![20, -33, 38, 1],
          ![22, -25, 42, 1], ![20, -16, 46, 2], ![27, -36, 36, 1], ![14, -28, 41, 1],
          ![16, -26, 42, 1], ![21, -33, 39, 3], ![26, -40, 34, 2], ![18, -32, 39, 1],
          ![14, -22, 44, 1], ![12, 8, 52, 4], ![27, -35, 37, 1], ![10, -20, 45, 1],
          ![24, -32, 39, 1], ![15, -20, 45, 1], ![30, -30, 40, 2], ![28, -49, 28, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 39, 39], ![38, -42, 32, 2], ![23, -8, 48, 1], ![20, -20, 45, 1],
          ![33, -33, 38, 1], ![29, -28, 41, 1], ![32, -16, 48, 16], ![0, 0, 54, 9],
          ![24, -38, 36, 1], ![34, -20, 44, 2], ![15, -30, 41, 1], ![12, -24, 44, 1],
          ![20, -30, 41, 1], ![17, -24, 44, 1], ![18, -14, 48, 2], ![48, -38, 33, 1],
          ![22, -26, 43, 1], ![32, -22, 44, 2], ![21, -30, 42, 3], ![22, -24, 44, 1],
          ![37, -37, 36, 1], ![28, -43, 33, 1], ![30, -42, 34, 2], ![17, -25, 44, 1],
          ![18, -25, 44, 1], ![60, -60, 0, 12], ![35, -26, 42, 1], ![30, -20, 45, 1],
          ![12, -21, 46, 1], ![24, -27, 43, 1], ![40, -30, 40, 2], ![17, -21, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -16, 48, 1], ![26, -14, 48, 2], ![17, -32, 41, 1], ![20, -32, 41, 1],
          ![39, -39, 36, 3], ![23, -30, 42, 1], ![12, -20, 48, 4], ![9, -17, 48, 1],
          ![12, -6, 51, 1], ![24, -38, 38, 2], ![33, -38, 37, 1], ![30, -15, 48, 3],
          ![16, -31, 42, 1], ![15, -25, 45, 1], ![30, -26, 44, 2], ![20, -38, 38, 1],
          ![14, -23, 46, 1], ![16, -24, 46, 2], ![25, -38, 38, 1], ![25, -31, 42, 1],
          ![19, -23, 46, 1], ![15, -21, 47, 1], ![42, -30, 42, 6], ![32, -30, 42, 1],
          ![23, -17, 48, 1], ![40, -16, 48, 8], ![21, -21, 49, 7], ![28, -40, 37, 1],
          ![24, -23, 46, 1], ![39, -36, 39, 3], ![20, -4, 52, 2], ![31, -31, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 41, 41], ![36, -26, 44, 2], ![14, -17, 49, 1], ![23, -45, 34, 1],
          ![28, -20, 47, 1], ![77, -11, 33, 11], ![12, -12, 52, 4], ![40, -17, 46, 1],
          ![27, -45, 36, 9], ![20, -34, 42, 2], ![34, -37, 39, 1], ![39, -41, 36, 1],
          ![12, -21, 48, 1], ![20, -23, 47, 1], ![26, -30, 44, 2], ![12, -3, 54, 3],
          ![38, -40, 37, 1], ![40, -26, 44, 2], ![19, -26, 46, 1], ![30, -33, 42, 1],
          ![24, -32, 43, 1], ![34, -17, 51, 17], ![30, -34, 42, 2], ![33, -17, 48, 1],
          ![24, -36, 41, 1], ![24, -24, 48, 4], ![21, -15, 51, 3], ![17, -27, 46, 1],
          ![40, -31, 42, 1], ![28, -23, 47, 1], ![20, -32, 44, 2], ![29, -41, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -23, 48, 1], ![0, 0, 42, 42], ![23, -43, 37, 1], ![18, -23, 48, 1],
          ![32, -41, 38, 1], ![15, -30, 45, 1], ![8, 0, 56, 4], ![20, -30, 45, 1],
          ![16, -26, 47, 1], ![10, -20, 50, 2], ![23, -32, 44, 1], ![20, -26, 47, 1],
          ![18, -18, 51, 3], ![25, -30, 45, 1], ![20, -40, 40, 2], ![14, -22, 49, 1],
          ![30, -27, 46, 1], ![20, -20, 50, 2], ![10, -17, 51, 1], ![15, -9, 54, 3],
          ![10, -20, 50, 1], ![15, -17, 51, 1], ![30, -40, 40, 2], ![24, -33, 44, 1],
          ![25, -43, 38, 1], ![32, -12, 52, 4], ![23, -22, 49, 1], ![30, -23, 48, 1],
          ![20, -20, 50, 1], ![15, -30, 46, 1], ![24, -48, 36, 6], ![18, -28, 47, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -26, 48, 1], ![28, -44, 38, 2], ![27, -45, 37, 1], ![0, 0, 43, 43],
          ![22, -36, 43, 1], ![30, -51, 33, 3], ![56, -8, 48, 8], ![65, -65, 0, 13],
          ![16, -16, 52, 1], ![30, -20, 50, 2], ![25, -38, 42, 1], ![14, -27, 48, 1],
          ![27, -47, 36, 1], ![24, -43, 39, 1], ![12, -12, 54, 2], ![23, -35, 44, 1],
          ![30, -48, 36, 3], ![20, -36, 44, 2], ![23, -37, 43, 1], ![10, -2, 56, 1],
          ![27, -35, 44, 1], ![22, -25, 49, 1], ![26, -36, 44, 2], ![45, -21, 48, 3],
          ![18, -28, 48, 1], ![16, -8, 56, 4], ![25, -16, 52, 1], ![18, -18, 52, 1],
          ![28, -42, 42, 7], ![23, -28, 48, 1], ![46, -46, 36, 2], ![32, -31, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -35, 44, 1], ![34, -14, 52, 2], ![15, -24, 51, 3], ![19, -33, 46, 1],
          ![22, -40, 42, 1], ![20, -35, 45, 1], ![0, 0, 44, 44], ![24, -33, 46, 1],
          ![19, -37, 44, 1], ![36, -18, 54, 18], ![34, -41, 41, 1], ![22, -22, 51, 1],
          ![20, -25, 50, 1], ![24, -27, 49, 1], ![26, -30, 48, 2], ![28, -37, 44, 1],
          ![14, -28, 49, 1], ![14, -22, 52, 2], ![19, -28, 49, 1], ![15, -21, 52, 1],
          ![12, -18, 54, 3], ![28, -27, 49, 1], ![50, -40, 40, 2], ![28, -47, 38, 1],
          ![24, -38, 44, 1], ![32, -56, 32, 8], ![24, -43, 41, 1], ![30, -24, 51, 3],
          ![19, -31, 48, 1], ![35, -35, 45, 1], ![24, -22, 52, 2], ![39, -27, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -25, 50, 1], ![20, -36, 46, 2], ![15, -25, 51, 1], ![28, -14, 56, 7],
          ![40, -32, 46, 1], ![45, -30, 46, 1], ![84, -12, 36, 12], ![15, -23, 52, 1],
          ![18, -32, 48, 1], ![38, -34, 46, 2], ![22, -41, 43, 1], ![39, -33, 46, 1],
          ![22, -36, 46, 1], ![27, -48, 39, 3], ![28, -56, 32, 2], ![44, -52, 34, 1],
          ![34, -28, 49, 1], ![24, -24, 52, 2], ![19, -21, 53, 1], ![22, -40, 44, 1],
          ![12, -19, 54, 1], ![29, -32, 48, 1], ![38, -56, 32, 2], ![14, -22, 53, 1],
          ![36, -48, 39, 3], ![40, -40, 44, 4], ![30, -25, 51, 1], ![33, -43, 42, 1],
          ![13, -25, 52, 1], ![27, -35, 47, 1], ![18, -26, 52, 2], ![24, -45, 42, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -19, 54, 1], ![28, -34, 48, 2], ![15, -30, 50, 1], ![22, -25, 52, 1],
          ![14, -28, 51, 1], ![23, -32, 49, 1], ![48, -64, 24, 4], ![32, -37, 46, 1],
          ![16, -26, 52, 1], ![30, -30, 50, 2], ![45, -18, 54, 9], ![20, -40, 45, 1],
          ![24, -28, 51, 1], ![25, -40, 45, 1], ![0, 0, 46, 46], ![30, -36, 47, 1],
          ![23, -45, 42, 1], ![48, -12, 54, 6], ![13, -22, 54, 1], ![30, -40, 45, 1],
          ![30, -30, 50, 1], ![17, -16, 56, 1], ![30, -56, 34, 2], ![32, -45, 42, 1],
          ![10, -17, 56, 1], ![28, -44, 44, 4], ![27, -47, 41, 1], ![34, -32, 49, 1],
          ![24, -24, 54, 3], ![19, -36, 48, 1], ![70, -70, 0, 14], ![24, -22, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -38, 47, 1], ![36, -54, 36, 2], ![38, -19, 57, 19], ![36, -36, 48, 3],
          ![20, -40, 46, 1], ![19, -26, 53, 1], ![24, -24, 56, 8], ![12, -24, 54, 1],
          ![38, -42, 44, 1], ![8, -14, 58, 2], ![19, -31, 51, 1], ![19, -37, 48, 1],
          ![30, -40, 46, 1], ![43, -43, 43, 1], ![72, -60, 24, 6], ![22, -24, 54, 1],
          ![22, -44, 44, 1], ![24, -38, 48, 2], ![28, -35, 49, 1], ![0, 0, 47, 47],
          ![24, -41, 46, 1], ![39, -30, 51, 3], ![20, -26, 54, 2], ![20, -32, 51, 1],
          ![18, -30, 52, 1], ![32, -20, 56, 4], ![15, -28, 53, 1], ![18, -28, 53, 1],
          ![33, -37, 48, 1], ![45, -40, 45, 1], ![14, -22, 56, 2], ![12, -21, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![51, -45, 42, 3], ![18, -22, 56, 2], ![37, -44, 44, 1], ![30, -38, 48, 1],
          ![16, -31, 52, 1], ![49, -35, 49, 7], ![32, -40, 48, 4], ![30, -60, 33, 3],
          ![25, -35, 50, 1], ![30, -26, 54, 2], ![28, -47, 43, 1], ![18, -27, 54, 1],
          ![19, -27, 54, 1], ![23, -18, 57, 1], ![24, -40, 48, 2], ![42, -20, 54, 1],
          ![30, -35, 50, 1], ![28, -32, 52, 2], ![24, -21, 57, 3], ![22, -22, 56, 1],
          ![33, -25, 54, 1], ![31, -41, 47, 1], ![18, -24, 56, 2], ![0, 0, 66, 11],
          ![18, -17, 58, 1], ![0, 0, 48, 48], ![52, -47, 41, 1], ![43, -37, 48, 1],
          ![35, -35, 50, 1], ![15, -21, 57, 1], ![40, -46, 44, 2], ![20, -33, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 2, 63, 1], ![20, -34, 52, 2], ![39, -27, 53, 1], ![29, -47, 44, 1],
          ![12, -24, 57, 3], ![24, -31, 53, 1], ![60, -32, 48, 4], ![24, -41, 48, 1],
          ![33, -47, 44, 1], ![24, -30, 54, 2], ![27, -31, 53, 1], ![63, -9, 54, 9],
          ![29, -41, 48, 1], ![19, -32, 53, 1], ![20, -26, 56, 2], ![18, -30, 54, 1],
          ![30, -52, 41, 1], ![24, -20, 58, 2], ![91, -13, 39, 13], ![54, -26, 51, 1],
          ![33, -33, 52, 1], ![27, -40, 49, 1], ![42, -30, 54, 6], ![25, -25, 56, 1],
          ![28, -32, 53, 1], ![24, -44, 48, 4], ![18, -33, 53, 1], ![22, -35, 52, 1],
          ![23, -35, 52, 1], ![48, -33, 51, 3], ![20, -32, 54, 2], ![43, -47, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 49, 49], ![20, -40, 50, 2], ![12, -19, 59, 1], ![17, -27, 56, 1],
          ![14, -22, 58, 1], ![30, -37, 51, 1], ![32, -28, 56, 4], ![18, -22, 58, 1],
          ![27, -33, 54, 3], ![30, -40, 50, 2], ![18, -25, 57, 1], ![24, -38, 51, 1],
          ![20, -40, 50, 1], ![27, -45, 47, 1], ![16, -24, 58, 2], ![54, -54, 39, 3],
          ![33, -43, 48, 1], ![32, -32, 54, 2], ![37, -46, 46, 1], ![30, -36, 52, 1],
          ![16, -26, 57, 1], ![29, -42, 49, 1], ![68, -34, 46, 2], ![20, -26, 57, 1],
          ![30, -27, 56, 1], ![52, -32, 52, 4], ![27, -54, 42, 3], ![34, -38, 51, 1],
          ![33, -53, 42, 1], ![29, -22, 58, 1], ![6, -6, 64, 2], ![28, -52, 43, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -46, 47, 1], ![54, -42, 48, 6], ![34, -17, 59, 1], ![14, -16, 61, 1],
          ![24, -48, 46, 1], ![39, -57, 39, 1], ![32, -48, 48, 8], ![28, -56, 42, 7],
          ![34, -61, 36, 1], ![54, -40, 48, 2], ![27, -36, 53, 1], ![28, -38, 52, 1],
          ![36, -63, 36, 9], ![29, -36, 53, 1], ![28, -46, 48, 2], ![30, -40, 51, 1],
          ![22, -44, 49, 1], ![8, -16, 62, 2], ![19, -37, 53, 1], ![24, -30, 57, 3],
          ![23, -35, 54, 1], ![25, -28, 57, 1], ![18, -32, 56, 2], ![12, -24, 59, 1],
          ![33, -55, 44, 11], ![16, -12, 64, 4], ![27, -41, 51, 1], ![28, -28, 57, 1],
          ![50, -58, 38, 1], ![27, -16, 61, 1], ![60, -60, 36, 6], ![19, -27, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -46, 48, 1], ![28, -32, 56, 2], ![17, -32, 56, 1], ![22, -40, 52, 1],
          ![23, -27, 58, 1], ![27, -48, 48, 3], ![72, -32, 48, 4], ![28, -38, 53, 1],
          ![28, -40, 52, 1], ![50, -40, 50, 2], ![23, -30, 57, 1], ![34, -22, 59, 1],
          ![20, -28, 58, 1], ![45, -50, 45, 1], ![24, -48, 48, 2], ![40, -23, 58, 1],
          ![0, 0, 51, 51], ![18, -34, 56, 2], ![16, -31, 57, 1], ![38, -35, 54, 1],
          ![25, -41, 52, 1], ![35, -38, 53, 1], ![16, -30, 58, 2], ![24, -39, 54, 3],
          ![38, -47, 48, 1], ![32, -16, 64, 8], ![37, -40, 52, 1], ![31, -41, 52, 1],
          ![25, -45, 50, 1], ![19, -38, 54, 1], ![48, -46, 48, 2], ![24, -38, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -45, 50, 1], ![28, -52, 46, 2], ![42, -21, 63, 21], ![35, -41, 52, 1],
          ![20, -22, 61, 1], ![29, -38, 54, 1], ![28, -44, 52, 4], ![14, -28, 59, 1],
          ![35, -45, 50, 1], ![24, -42, 54, 6], ![14, -17, 63, 1], ![54, -38, 51, 1],
          ![20, -35, 56, 1], ![18, -33, 57, 1], ![20, -36, 56, 2], ![24, -28, 59, 1],
          ![17, -31, 58, 1], ![24, -40, 54, 2], ![27, -41, 53, 1], ![25, -43, 52, 1],
          ![39, -39, 54, 3], ![29, -48, 49, 1], ![40, -14, 62, 2], ![38, -28, 58, 1],
          ![30, -43, 52, 1], ![0, 0, 52, 52], ![19, -36, 56, 1], ![30, -51, 48, 3],
          ![22, -40, 54, 1], ![34, -41, 53, 1], ![36, -56, 44, 2], ![24, -42, 53, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![42, -55, 44, 1], ![44, -42, 52, 2], ![40, -31, 57, 1], ![54, -46, 48, 1],
          ![35, -35, 56, 1], ![27, -49, 49, 1], ![0, 0, 72, 12], ![32, -40, 54, 1],
          ![24, -46, 51, 1], ![98, -14, 42, 14], ![33, -42, 53, 1], ![18, -33, 58, 1],
          ![20, -33, 58, 1], ![27, -27, 63, 9], ![44, -50, 48, 2], ![44, -38, 54, 1],
          ![19, -17, 64, 1], ![24, -24, 62, 2], ![28, -43, 53, 1], ![23, -45, 52, 1],
          ![40, -35, 56, 1], ![40, -55, 45, 1], ![30, -42, 54, 2], ![32, -37, 56, 1],
          ![12, -24, 63, 3], ![28, -40, 56, 4], ![27, -47, 51, 1], ![52, -50, 47, 1],
          ![18, -32, 59, 1], ![35, -43, 53, 1], ![44, -44, 52, 2], ![72, -21, 54, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -52, 48, 1], ![40, -20, 62, 2], ![37, -50, 49, 1], ![0, 0, 53, 53],
          ![37, -45, 52, 1], ![31, -36, 57, 1], ![80, -80, 0, 16], ![28, -32, 59, 1],
          ![30, -46, 52, 1], ![18, -36, 58, 2], ![27, -24, 63, 3], ![18, -20, 64, 1],
          ![24, -43, 54, 1], ![20, -23, 63, 1], ![12, -22, 64, 2], ![20, -26, 62, 1],
          ![29, -43, 54, 1], ![54, -78, 24, 6], ![25, -50, 50, 1], ![30, -53, 48, 1],
          ![30, -50, 50, 1], ![39, -42, 54, 1], ![50, -44, 52, 2], ![22, -36, 58, 1],
          ![34, -43, 54, 1], ![52, -52, 48, 4], ![35, -50, 50, 1], ![28, -52, 49, 1],
          ![18, -18, 66, 3], ![28, -55, 47, 1], ![56, -50, 48, 2], ![30, -38, 57, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -22, 64, 1], ![36, -54, 48, 2], ![27, -46, 53, 1], ![42, -54, 48, 3],
          ![56, -14, 63, 7], ![33, -38, 57, 1], ![40, -20, 64, 4], ![24, -41, 56, 1],
          ![28, -48, 52, 1], ![44, -22, 66, 22], ![35, -38, 57, 1], ![14, -26, 63, 1],
          ![29, -41, 56, 1], ![19, -31, 61, 1], ![0, 0, 54, 54], ![28, -45, 54, 1],
          ![30, -50, 51, 1], ![32, -22, 64, 2], ![24, -47, 53, 1], ![12, -24, 64, 1],
          ![20, -38, 58, 1], ![42, -39, 57, 3], ![30, -46, 54, 2], ![48, -53, 48, 1],
          ![34, -37, 58, 1], ![56, -40, 56, 8], ![17, -32, 61, 1], ![20, -32, 61, 1],
          ![37, -41, 56, 1], ![29, -58, 46, 1], ![16, -26, 64, 2], ![18, -30, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![42, -24, 63, 3], ![30, -50, 52, 2], ![33, -40, 57, 1], ![38, -37, 58, 1],
          ![44, -46, 53, 1], ![23, -37, 59, 1], ![52, -48, 52, 4], ![54, -36, 57, 3],
          ![23, -25, 64, 1], ![26, -40, 58, 2], ![33, -48, 53, 1], ![84, -70, 28, 7],
          ![16, -31, 62, 1], ![31, -41, 57, 1], ![28, -44, 56, 2], ![24, -47, 54, 1],
          ![27, -25, 64, 1], ![24, -32, 62, 2], ![9, 0, 72, 3], ![25, -31, 62, 1],
          ![30, -52, 51, 1], ![35, -41, 57, 1], ![34, -40, 58, 2], ![40, -38, 58, 1],
          ![14, -27, 64, 1], ![36, -60, 48, 12], ![43, -35, 59, 1], ![42, -40, 57, 1],
          ![63, -43, 52, 1], ![37, -32, 61, 1], ![56, -54, 48, 2], ![31, -51, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -47, 54, 1], ![48, -56, 48, 2], ![38, -37, 59, 1], ![22, -41, 58, 1],
          ![30, -54, 51, 3], ![23, -43, 57, 1], ![16, -4, 72, 4], ![22, -22, 66, 1],
          ![18, -33, 62, 1], ![20, -34, 62, 2], ![34, -53, 51, 1], ![96, -48, 39, 3],
          ![13, -17, 68, 1], ![19, -31, 63, 1], ![26, -46, 56, 2], ![44, -43, 56, 1],
          ![30, -55, 50, 1], ![16, -30, 64, 2], ![24, -31, 63, 1], ![27, -49, 54, 1],
          ![24, -42, 58, 1], ![15, -21, 67, 1], ![54, -48, 54, 6], ![28, -42, 58, 1],
          ![44, -26, 63, 1], ![28, -20, 68, 4], ![27, -36, 61, 1], ![45, -51, 52, 1],
          ![40, -55, 50, 1], ![36, -45, 57, 3], ![16, -20, 68, 2], ![24, -32, 63, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block039Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -30, 64, 1], ![48, -44, 56, 2], ![32, -31, 63, 1], ![22, -30, 64, 1],
          ![23, -43, 58, 1], ![27, -50, 54, 1], ![0, 0, 56, 56], ![23, -35, 62, 1],
          ![30, -60, 48, 3], ![26, -44, 58, 2], ![55, -22, 66, 11], ![25, -47, 56, 1],
          ![27, -47, 56, 1], ![30, -37, 61, 1], ![20, -32, 64, 2], ![36, -54, 54, 9],
          ![48, -58, 48, 1], ![24, -2, 72, 2], ![19, -38, 61, 1], ![24, -42, 59, 1],
          ![20, -36, 62, 1], ![46, -23, 69, 23], ![30, -26, 66, 2], ![85, -85, 0, 17],
          ![33, -35, 62, 1], ![24, -24, 68, 4], ![21, -36, 63, 3], ![18, -32, 64, 1],
          ![30, -46, 57, 1], ![31, -46, 57, 1], ![48, -32, 62, 2], ![30, -36, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block039_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 39
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block040Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -32, 64, 1], ![36, -6, 72, 6], ![29, -26, 66, 1], ![37, -35, 62, 1],
          ![0, 0, 78, 13], ![18, -25, 67, 1], ![20, -12, 72, 4], ![14, -28, 66, 1],
          ![58, -40, 57, 1], ![36, -26, 66, 2], ![22, -25, 67, 1], ![33, -55, 52, 1],
          ![24, -30, 66, 3], ![49, -35, 63, 7], ![40, -52, 54, 2], ![34, -52, 54, 1],
          ![16, -26, 67, 1], ![28, -56, 52, 2], ![33, -32, 64, 1], ![0, 0, 57, 57],
          ![22, -44, 59, 1], ![25, -38, 62, 1], ![46, -44, 58, 2], ![24, -46, 58, 1],
          ![32, -60, 49, 1], ![32, -64, 48, 8], ![29, -46, 58, 1], ![25, -23, 68, 1],
          ![32, -44, 59, 1], ![31, -56, 52, 1], ![18, -18, 72, 6], ![35, -27, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block040_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 40
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block041Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -10, 72, 1], ![68, -56, 48, 2], ![22, -41, 61, 1], ![30, -50, 56, 1],
          ![20, -30, 66, 1], ![39, -54, 54, 3], ![40, -68, 44, 4], ![18, -22, 69, 1],
          ![22, -35, 64, 1], ![30, -60, 50, 2], ![25, -30, 66, 1], ![29, -47, 58, 1],
          ![20, -28, 67, 1], ![50, -65, 45, 1], ![24, -48, 58, 2], ![28, -35, 64, 1],
          ![36, -18, 72, 9], ![40, -60, 50, 2], ![10, -17, 71, 1], ![20, -38, 63, 1],
          ![27, -51, 56, 1], ![27, -42, 61, 1], ![34, -48, 58, 2], ![30, -24, 69, 3],
          ![22, -26, 68, 1], ![40, -64, 48, 4], ![29, -56, 53, 1], ![12, -24, 69, 1],
          ![28, -48, 58, 1], ![39, -41, 61, 1], ![24, -14, 72, 2], ![20, -32, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block041_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 41
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block042Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -27, 68, 1], ![0, 0, 58, 58], ![39, -60, 51, 3], ![22, -24, 69, 1],
          ![25, -41, 62, 1], ![33, -50, 57, 1], ![60, -28, 64, 4], ![24, -37, 64, 1],
          ![63, -49, 56, 7], ![18, 12, 78, 6], ![28, -47, 59, 1], ![31, -41, 62, 1],
          ![28, -37, 64, 1], ![35, -52, 56, 1], ![44, -48, 58, 2], ![40, -48, 58, 1],
          ![38, -38, 63, 1], ![36, -56, 54, 2], ![16, -31, 67, 1], ![35, -41, 62, 1],
          ![45, -45, 60, 3], ![31, -51, 57, 1], ![28, -34, 66, 2], ![42, -50, 57, 1],
          ![34, -37, 64, 1], ![20, -32, 68, 4], ![35, -51, 57, 1], ![57, -63, 48, 3],
          ![39, -31, 66, 1], ![49, -56, 53, 1], ![24, -30, 68, 2], ![40, -28, 67, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block042_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 42
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block043Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -28, 68, 1], ![28, -54, 56, 2], ![25, -16, 72, 1], ![38, -37, 64, 1],
          ![23, -43, 62, 1], ![31, -31, 67, 1], ![48, -24, 72, 24], ![28, -43, 62, 1],
          ![42, -31, 66, 1], ![26, -40, 64, 2], ![30, -45, 61, 1], ![15, -25, 70, 1],
          ![29, -57, 54, 1], ![51, -30, 66, 3], ![20, -20, 72, 2], ![70, -70, 42, 7],
          ![0, 0, 59, 59], ![60, -60, 50, 2], ![23, -33, 67, 1], ![29, -51, 58, 1],
          ![42, -32, 66, 1], ![23, -40, 64, 1], ![30, -36, 66, 2], ![24, -46, 61, 1],
          ![27, -21, 72, 3], ![16, -24, 72, 4], ![29, -46, 61, 1], ![77, -11, 66, 11],
          ![24, -36, 66, 1], ![30, -33, 67, 1], ![14, -22, 72, 2], ![48, -33, 66, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block043_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 43
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block044Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -50, 59, 1], ![40, -44, 62, 2], ![33, -40, 64, 1], ![18, -32, 68, 1],
          ![16, -21, 72, 1], ![23, -43, 63, 1], ![40, -32, 68, 4], ![40, -70, 45, 1],
          ![27, -45, 62, 1], ![30, -56, 56, 2], ![45, -63, 51, 3], ![39, -65, 52, 13],
          ![25, -37, 66, 1], ![27, -20, 72, 1], ![30, -42, 64, 2], ![33, -45, 62, 1],
          ![34, -31, 68, 1], ![90, -90, 0, 18], ![57, -50, 57, 1], ![30, -37, 66, 1],
          ![42, -46, 61, 1], ![28, -35, 67, 1], ![14, -24, 72, 2], ![25, -33, 68, 1],
          ![34, -56, 56, 1], ![112, -16, 48, 16], ![33, -32, 68, 1], ![24, -48, 61, 1],
          ![60, -45, 60, 3], ![29, -48, 61, 1], ![60, -56, 54, 2], ![44, -52, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block044_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 44
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block045Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -33, 68, 1], ![36, -60, 54, 2], ![32, -55, 57, 1], ![39, -21, 72, 3],
          ![37, -37, 66, 1], ![47, -46, 61, 1], ![36, -64, 52, 4], ![24, -43, 64, 1],
          ![43, -45, 62, 1], ![38, -54, 58, 2], ![28, -49, 63, 7], ![29, -43, 64, 1],
          ![48, -52, 58, 1], ![15, -30, 70, 1], ![18, -30, 72, 6], ![20, -30, 70, 1],
          ![30, -10, 75, 1], ![18, -26, 72, 2], ![41, -46, 62, 1], ![34, -43, 64, 1],
          ![17, -25, 72, 1], ![36, -57, 57, 3], ![60, -74, 42, 2], ![34, -62, 53, 1],
          ![22, -44, 64, 1], ![48, -64, 52, 4], ![27, -44, 64, 1], ![20, -38, 67, 1],
          ![28, -17, 74, 1], ![34, -53, 59, 1], ![40, -64, 52, 2], ![30, -48, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block045_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 45
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block046Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![45, -39, 66, 3], ![28, -26, 72, 2], ![41, -56, 57, 1], ![34, -46, 63, 1],
          ![18, -20, 74, 1], ![27, -36, 68, 1], ![32, -60, 56, 4], ![24, -36, 69, 3],
          ![55, -65, 50, 1], ![32, -62, 54, 2], ![37, -44, 64, 1], ![27, -45, 64, 1],
          ![28, -45, 64, 1], ![28, -47, 63, 1], ![26, -46, 64, 2], ![29, -41, 66, 1],
          ![0, 0, 61, 61], ![0, 0, 84, 14], ![63, -45, 63, 9], ![20, -30, 71, 1],
          ![32, -41, 66, 1], ![23, -35, 69, 1], ![30, -50, 62, 2], ![29, -37, 68, 1],
          ![34, -41, 66, 1], ![60, -24, 72, 12], ![27, -35, 69, 1], ![18, -28, 72, 1],
          ![44, -77, 44, 11], ![27, -42, 66, 1], ![48, -34, 68, 2], ![28, -48, 63, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block046_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 46
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 047 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block047Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -16, 76, 1], ![34, -38, 68, 2], ![27, -50, 62, 1], ![30, -30, 71, 1],
          ![30, -6, 78, 3], ![24, -31, 71, 1], ![64, -16, 72, 8], ![32, -40, 67, 1],
          ![30, -52, 61, 1], ![32, -22, 74, 2], ![35, -42, 66, 1], ![54, -39, 66, 3],
          ![24, -43, 66, 1], ![35, -52, 61, 1], ![40, -80, 40, 2], ![28, -47, 64, 1],
          ![29, -47, 64, 1], ![24, -40, 68, 2], ![19, -37, 69, 1], ![56, -56, 57, 1],
          ![49, -73, 46, 1], ![31, -41, 67, 1], ![18, -18, 78, 6], ![20, -35, 70, 1],
          ![34, -43, 66, 1], ![32, -32, 72, 4], ![24, -27, 73, 1], ![25, -35, 70, 1],
          ![35, -51, 62, 1], ![30, -51, 63, 3], ![36, -44, 66, 2], ![54, -62, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block047_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 47
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block047Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 048 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block048Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -48, 64, 1], ![0, 0, 62, 62], ![19, -38, 69, 1], ![30, -35, 70, 1],
          ![24, -38, 69, 1], ![34, -37, 69, 1], ![48, -48, 64, 4], ![40, -58, 58, 1],
          ![39, -45, 66, 3], ![40, -70, 50, 2], ![29, -38, 69, 1], ![25, -31, 72, 1],
          ![63, -91, 28, 7], ![43, -58, 58, 1], ![28, -32, 72, 2], ![60, -39, 66, 3],
          ![22, -41, 68, 1], ![14, -22, 76, 2], ![28, -43, 67, 1], ![27, -49, 64, 1],
          ![34, -38, 69, 1], ![34, -33, 71, 1], ![30, -46, 66, 2], ![32, -49, 64, 1],
          ![18, -27, 74, 1], ![96, -80, 32, 8], ![45, -51, 63, 3], ![35, -45, 66, 1],
          ![28, -53, 62, 1], ![35, -43, 67, 1], ![34, -50, 64, 2], ![33, -53, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block048_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 48
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block048Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 049 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block049Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -58, 59, 1], ![36, -36, 72, 6], ![27, -46, 66, 1], ![22, -40, 69, 1],
          ![14, -28, 74, 1], ![39, -51, 63, 1], ![52, -40, 68, 4], ![32, -46, 66, 1],
          ![28, -40, 69, 1], ![40, -46, 66, 2], ![19, -31, 73, 1], ![42, -49, 64, 1],
          ![30, -48, 66, 3], ![43, -67, 53, 1], ![30, -34, 72, 2], ![34, -52, 63, 1],
          ![30, -33, 72, 1], ![54, -62, 56, 2], ![23, -45, 67, 1], ![0, 0, 63, 63],
          ![95, -95, 0, 19], ![39, -46, 66, 1], ![26, -44, 68, 2], ![33, -33, 72, 1],
          ![30, -43, 68, 1], ![68, -60, 56, 4], ![37, -40, 69, 1], ![47, -49, 64, 1],
          ![44, -41, 68, 1], ![37, -56, 61, 1], ![12, 0, 84, 6], ![34, -36, 71, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block049_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 49
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block049Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 050 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block050Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -35, 72, 1], ![32, -52, 64, 2], ![15, -18, 78, 1], ![28, -32, 73, 1],
          ![28, -55, 62, 1], ![15, -30, 75, 3], ![40, -80, 44, 4], ![20, -40, 70, 1],
          ![30, -46, 67, 1], ![38, -44, 68, 2], ![29, -42, 69, 1], ![37, -55, 62, 1],
          ![20, -25, 76, 1], ![29, -52, 64, 1], ![20, -32, 74, 2], ![30, -40, 70, 1],
          ![30, -60, 60, 3], ![26, -26, 76, 2], ![119, -17, 51, 17], ![33, -35, 72, 1],
          ![34, -62, 58, 1], ![30, -33, 73, 1], ![52, -26, 78, 26], ![30, -30, 75, 3],
          ![38, -52, 64, 1], ![32, -28, 76, 4], ![39, -52, 64, 1], ![30, -36, 72, 1],
          ![38, -42, 69, 1], ![31, -36, 72, 1], ![64, -62, 56, 2], ![47, -47, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block050_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 50
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block050Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 051 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block051Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![52, -50, 64, 1], ![32, -32, 74, 2], ![45, -60, 60, 3], ![17, -27, 76, 1],
          ![40, -56, 62, 1], ![65, -58, 58, 1], ![0, 0, 64, 64], ![40, -40, 70, 1],
          ![22, -44, 69, 1], ![48, -18, 78, 6], ![27, -44, 69, 1], ![50, -47, 66, 1],
          ![20, -40, 71, 1], ![33, -33, 77, 11], ![42, -70, 56, 14], ![44, -42, 69, 1],
          ![20, -38, 72, 1], ![64, -38, 68, 2], ![19, -28, 76, 1], ![48, -52, 64, 1],
          ![36, -72, 54, 9], ![19, -36, 73, 1], ![38, -64, 58, 2], ![34, -32, 74, 1],
          ![24, -36, 73, 1], ![16, -32, 76, 4], ![23, -45, 69, 1], ![42, -66, 57, 3],
          ![28, -47, 68, 1], ![22, -41, 71, 1], ![24, -48, 68, 2], ![27, -51, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block051_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 51
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block051Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 052 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block052Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![29, -51, 66, 1], ![20, -40, 72, 2], ![29, -28, 76, 1], ![34, -47, 68, 1],
          ![38, -32, 74, 1], ![19, -37, 73, 1], ![84, -12, 72, 12], ![40, -67, 56, 1],
          ![42, -44, 69, 1], ![34, -52, 66, 2], ![45, -36, 72, 1], ![18, -35, 74, 1],
          ![40, -58, 62, 1], ![45, -30, 75, 3], ![54, -34, 72, 2], ![44, -56, 63, 1],
          ![28, -50, 67, 1], ![56, -44, 68, 2], ![23, -40, 72, 1], ![32, -50, 67, 1],
          ![30, -52, 66, 1], ![63, -56, 63, 7], ![30, -36, 74, 2], ![48, -48, 67, 1],
          ![18, -18, 81, 3], ![56, -40, 72, 8], ![47, -44, 69, 1], ![17, -31, 76, 1],
          ![28, -38, 73, 1], ![23, -28, 77, 1], ![24, -32, 76, 2], ![30, -54, 66, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block052_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 52
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block052Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 053 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block053Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -23, 78, 1], ![40, -40, 72, 2], ![34, -61, 61, 1], ![30, -45, 70, 1],
          ![25, -41, 72, 1], ![31, -51, 67, 1], ![64, -44, 68, 4], ![29, -53, 66, 1],
          ![48, -72, 53, 1], ![46, -56, 64, 2], ![39, -54, 66, 3], ![19, -37, 74, 1],
          ![24, -26, 78, 1], ![49, -68, 56, 1], ![36, -50, 68, 2], ![12, -24, 79, 1],
          ![14, -27, 78, 1], ![24, -12, 84, 6], ![20, -35, 75, 1], ![39, -53, 66, 1],
          ![33, -57, 64, 1], ![43, -37, 73, 1], ![38, -54, 66, 2], ![40, -45, 70, 1],
          ![42, -40, 72, 1], ![36, -44, 72, 4], ![37, -62, 61, 1], ![39, -57, 64, 1],
          ![69, -69, 54, 3], ![43, -47, 69, 1], ![26, -34, 76, 2], ![44, -53, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block053_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 53
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block053Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 054 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block054Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![37, -31, 76, 1], ![28, -34, 76, 2], ![16, -31, 77, 1], ![51, -21, 78, 3],
          ![41, -41, 72, 1], ![27, -49, 69, 1], ![72, -72, 52, 4], ![27, -51, 68, 1],
          ![29, -51, 68, 1], ![16, -30, 78, 2], ![35, -35, 75, 1], ![30, -43, 72, 1],
          ![41, -61, 62, 1], ![33, -30, 77, 1], ![0, 0, 66, 66], ![49, -53, 66, 1],
          ![42, -7, 84, 7], ![16, -10, 84, 2], ![39, -63, 61, 1], ![42, -31, 76, 1],
          ![35, -55, 66, 1], ![54, -27, 81, 27], ![30, -56, 66, 2], ![62, -56, 63, 1],
          ![40, -32, 76, 1], ![36, -72, 56, 4], ![23, -42, 73, 1], ![28, -52, 68, 1],
          ![32, -50, 69, 1], ![65, -26, 78, 13], ![48, -42, 72, 2], ![44, -37, 74, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block054_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 54
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block054Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 055 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block055Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, -45, 72, 3], ![40, -56, 66, 2], ![59, -61, 61, 1], ![54, -53, 66, 1],
          ![39, -71, 56, 1], ![33, -42, 73, 1], ![72, -56, 64, 8], ![21, -33, 78, 3],
          ![45, -55, 66, 1], ![78, -44, 66, 2], ![27, -47, 71, 1], ![27, -45, 72, 1],
          ![28, -45, 72, 1], ![42, -41, 73, 1], ![28, -46, 72, 2], ![28, -53, 68, 1],
          ![30, -53, 68, 1], ![36, -36, 76, 2], ![75, -60, 60, 3], ![32, -60, 64, 1],
          ![42, -56, 66, 1], ![32, -55, 67, 1], ![30, -42, 74, 2], ![21, -21, 84, 7],
          ![38, -60, 64, 1], ![48, -84, 48, 12], ![35, -43, 73, 1], ![59, -53, 66, 1],
          ![24, -48, 71, 1], ![25, -50, 70, 1], ![38, -54, 68, 2], ![30, -50, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block055_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 55
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block055Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 056 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block056Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -52, 69, 1], ![60, -40, 72, 2], ![23, -35, 77, 1], ![0, 0, 67, 67],
          ![36, -33, 78, 3], ![29, -42, 74, 1], ![32, -40, 76, 4], ![32, -37, 76, 1],
          ![18, -33, 78, 1], ![46, -70, 58, 2], ![47, -60, 64, 1], ![30, -54, 69, 3],
          ![30, -40, 75, 1], ![39, -52, 69, 1], ![76, -64, 58, 2], ![40, -50, 70, 1],
          ![20, -36, 77, 1], ![32, -62, 64, 2], ![47, -55, 67, 1], ![40, -46, 72, 1],
          ![40, -56, 67, 1], ![48, -55, 67, 1], ![126, -18, 54, 18], ![38, -42, 74, 1],
          ![68, -68, 57, 1], ![80, -80, 48, 8], ![39, -42, 74, 1], ![30, -36, 77, 1],
          ![44, -48, 71, 1], ![57, -51, 69, 3], ![28, -56, 68, 2], ![37, -65, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block056_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 56
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block056Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 057 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block057Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -62, 64, 1], ![24, -24, 82, 2], ![25, -48, 72, 1], ![28, -48, 72, 1],
          ![22, -44, 74, 1], ![29, -46, 73, 1], ![36, -64, 64, 4], ![53, -53, 68, 1],
          ![42, -84, 48, 3], ![38, -66, 62, 2], ![49, -52, 69, 1], ![20, -40, 76, 1],
          ![32, -44, 74, 1], ![29, -56, 68, 1], ![28, -36, 78, 2], ![36, -36, 78, 3],
          ![34, -56, 68, 1], ![56, -34, 76, 2], ![21, 14, 91, 7], ![30, -58, 67, 1],
          ![40, -33, 78, 1], ![24, -47, 73, 1], ![14, -20, 84, 2], ![28, -38, 77, 1],
          ![27, -45, 74, 1], ![0, 0, 68, 68], ![57, -84, 48, 3], ![44, -38, 76, 1],
          ![52, -65, 62, 1], ![28, -55, 69, 1], ![24, -42, 76, 2], ![33, -45, 74, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block057_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 57
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block057Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 058 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block058Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -41, 76, 1], ![60, -60, 66, 6], ![60, -35, 75, 1], ![49, -31, 78, 1],
          ![33, -57, 68, 1], ![39, -51, 71, 1], ![32, -52, 72, 4], ![32, -41, 76, 1],
          ![19, -37, 78, 1], ![24, -38, 78, 2], ![47, -56, 68, 1], ![30, -48, 73, 1],
          ![27, -39, 78, 3], ![35, -27, 81, 1], ![12, -22, 84, 2], ![28, -37, 78, 1],
          ![48, -58, 67, 1], ![64, -32, 76, 2], ![35, -48, 73, 1], ![42, -51, 72, 3],
          ![37, -61, 66, 1], ![23, -20, 84, 1], ![78, -76, 52, 2], ![54, -42, 74, 1],
          ![30, -58, 68, 1], ![56, -28, 84, 28], ![23, -38, 78, 1], ![42, -61, 66, 1],
          ![24, -47, 74, 1], ![45, -40, 76, 1], ![72, -96, 36, 6], ![44, -66, 66, 11]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block058_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 58
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block058Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 059 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block059Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![42, -50, 72, 1], ![28, -52, 72, 2], ![30, -45, 75, 1], ![30, -55, 70, 1],
          ![35, -51, 72, 1], ![45, -45, 75, 3], ![32, -56, 72, 8], ![35, -55, 70, 1],
          ![63, -65, 62, 1], ![46, -74, 58, 2], ![34, -57, 69, 1], ![40, -42, 76, 1],
          ![49, -61, 66, 1], ![31, -41, 77, 1], ![36, -66, 64, 2], ![24, -48, 74, 1],
          ![0, 0, 69, 69], ![36, -44, 76, 2], ![23, -37, 79, 1], ![20, -32, 81, 1],
          ![40, -70, 61, 1], ![31, -61, 67, 1], ![34, -60, 68, 2], ![72, -18, 81, 9],
          ![43, -37, 78, 1], ![52, -52, 72, 4], ![45, -70, 61, 1], ![45, -55, 70, 1],
          ![40, -38, 78, 1], ![29, -58, 69, 1], ![36, -40, 78, 2], ![34, -58, 69, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block059_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 59
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block059Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 060 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block060Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![60, -58, 67, 1], ![54, -82, 52, 2], ![45, -84, 51, 3], ![27, -49, 74, 1],
          ![50, -62, 66, 1], ![39, -58, 69, 1], ![40, -68, 64, 4], ![32, -49, 74, 1],
          ![58, -57, 68, 1], ![42, -66, 66, 6], ![59, -46, 73, 1], ![35, -53, 72, 1],
          ![16, -31, 82, 1], ![35, -55, 71, 1], ![34, -54, 72, 2], ![37, -49, 74, 1],
          ![27, -41, 78, 1], ![26, -26, 84, 2], ![39, -51, 73, 1], ![34, -38, 79, 1],
          ![105, -105, 0, 21], ![40, -55, 71, 1], ![46, -64, 66, 2], ![28, -50, 74, 1],
          ![24, -46, 76, 1], ![0, 0, 96, 16], ![34, -33, 81, 1], ![54, -81, 54, 3],
          ![44, -67, 64, 1], ![49, -58, 69, 1], ![40, -46, 76, 2], ![24, -42, 78, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block060_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 60
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block060Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 061 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block061Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, -61, 68, 1], ![44, -54, 72, 2], ![37, -50, 74, 1], ![38, -52, 73, 1],
          ![22, -40, 79, 1], ![39, -52, 73, 1], ![36, -36, 84, 12], ![19, -27, 84, 1],
          ![91, -13, 78, 13], ![20, -34, 82, 2], ![33, -60, 69, 1], ![25, -47, 76, 1],
          ![27, -47, 76, 1], ![12, -21, 87, 3], ![36, -26, 84, 2], ![28, -55, 72, 1],
          ![47, -61, 68, 1], ![32, -52, 74, 2], ![35, -53, 73, 1], ![22, -36, 81, 1],
          ![28, -43, 78, 1], ![19, -28, 84, 1], ![36, -66, 66, 2], ![54, -48, 74, 1],
          ![108, -90, 36, 9], ![16, -32, 84, 4], ![35, -35, 81, 1], ![21, -35, 84, 7],
          ![40, -31, 82, 1], ![47, -50, 74, 1], ![40, -52, 74, 2], ![36, -57, 72, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block061_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 61
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block061Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 062 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block062Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![44, -22, 88, 11], ![36, -44, 78, 2], ![42, -57, 71, 1], ![48, -60, 69, 1],
          ![30, -46, 77, 1], ![31, -56, 72, 1], ![96, -28, 72, 4], ![19, -23, 86, 1],
          ![24, -42, 79, 1], ![18, -36, 82, 2], ![30, -39, 81, 3], ![34, -58, 71, 1],
          ![40, -43, 78, 1], ![30, -37, 81, 1], ![36, -70, 64, 2], ![30, -60, 70, 1],
          ![40, -56, 72, 1], ![48, -30, 84, 6], ![41, -56, 72, 1], ![34, -28, 84, 1],
          ![29, -53, 74, 1], ![18, -33, 83, 1], ![20, -10, 90, 2], ![34, -62, 69, 1],
          ![34, -53, 74, 1], ![36, -32, 84, 4], ![24, -43, 79, 1], ![44, -58, 71, 1],
          ![21, -33, 84, 3], ![47, -45, 77, 1], ![20, -32, 84, 2], ![40, -67, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block062_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 62
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block062Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 063 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block063Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 71, 71], ![36, -30, 84, 2], ![58, -29, 87, 29], ![27, -33, 84, 3],
          ![44, -62, 69, 1], ![133, -19, 57, 19], ![72, -104, 32, 8], ![30, -36, 82, 1],
          ![28, -48, 77, 1], ![38, -46, 78, 2], ![27, -46, 78, 1], ![50, -56, 72, 1],
          ![22, -44, 79, 1], ![33, -48, 77, 1], ![48, -60, 72, 6], ![32, -46, 78, 1],
          ![30, -58, 72, 1], ![32, -32, 84, 2], ![37, -56, 73, 1], ![52, -70, 64, 1],
          ![32, -44, 79, 1], ![45, -39, 81, 3], ![70, -28, 84, 14], ![52, -67, 66, 1],
          ![40, -50, 76, 1], ![24, -24, 88, 4], ![44, -63, 69, 1], ![29, -51, 76, 1],
          ![24, -47, 78, 1], ![39, -46, 78, 1], ![24, -48, 78, 2], ![32, -55, 74, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block063_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 63
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block063Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 064 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block064Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -60, 72, 3], ![38, -66, 68, 2], ![44, -43, 79, 1], ![33, -47, 78, 1],
          ![28, -38, 82, 1], ![58, -65, 67, 1], ![56, -72, 64, 4], ![42, -48, 78, 3],
          ![57, -67, 66, 1], ![38, -52, 76, 2], ![39, -57, 73, 1], ![42, -76, 61, 1],
          ![42, -44, 79, 1], ![34, -61, 71, 1], ![20, -40, 82, 2], ![28, -50, 77, 1],
          ![30, -52, 76, 1], ![48, -66, 68, 2], ![27, -36, 84, 3], ![50, -58, 72, 1],
          ![54, -68, 66, 1], ![35, -52, 76, 1], ![30, -40, 82, 2], ![30, -58, 73, 1],
          ![44, -66, 68, 1], ![0, 0, 72, 72], ![35, -58, 73, 1], ![20, -26, 87, 1],
          ![38, -50, 77, 1], ![21, -21, 91, 7], ![20, -36, 84, 2], ![38, -48, 78, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block064_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 64
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block064Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 065 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block065Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -35, 84, 1], ![76, -64, 66, 2], ![47, -61, 71, 1], ![32, -62, 71, 1],
          ![60, -69, 66, 3], ![24, -47, 79, 1], ![56, -52, 76, 4], ![27, -35, 84, 1],
          ![34, -53, 76, 1], ![30, -36, 84, 2], ![35, -55, 75, 1], ![30, -51, 78, 3],
          ![32, -40, 82, 1], ![24, -43, 81, 1], ![36, -54, 76, 2], ![52, -91, 52, 13],
          ![38, -57, 74, 1], ![38, -54, 76, 2], ![40, -55, 75, 1], ![31, -61, 72, 1],
          ![25, -41, 82, 1], ![47, -50, 77, 1], ![90, -48, 72, 6], ![40, -42, 81, 1],
          ![66, -56, 72, 1], ![56, -32, 84, 4], ![55, -77, 61, 1], ![31, -41, 82, 1],
          ![41, -61, 72, 1], ![36, -45, 81, 3], ![38, -62, 72, 2], ![39, -71, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block065_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 65
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block065Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 066 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block066Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -68, 68, 1], ![56, -56, 74, 2], ![64, -63, 69, 1], ![35, -65, 70, 1],
          ![24, -37, 84, 1], ![39, -43, 81, 1], ![72, -48, 76, 4], ![40, -65, 70, 1],
          ![30, -39, 84, 3], ![38, -42, 82, 2], ![19, -23, 89, 1], ![38, -70, 67, 1],
          ![27, -51, 78, 1], ![27, -49, 79, 1], ![44, -72, 66, 2], ![36, -30, 87, 3],
          ![42, -35, 84, 1], ![110, -110, 0, 22], ![35, -53, 77, 1], ![0, 0, 73, 73],
          ![41, -41, 82, 1], ![44, -67, 69, 1], ![50, -40, 82, 2], ![23, -43, 82, 1],
          ![42, -42, 84, 7], ![12, 0, 96, 4], ![63, -45, 81, 9], ![50, -65, 70, 1],
          ![68, -40, 79, 1], ![22, -41, 83, 1], ![36, -60, 74, 2], ![48, -40, 82, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block066_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 66
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block066Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 067 of representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block067Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -37, 84, 1], ![36, -66, 72, 6], ![43, -53, 77, 1], ![39, -37, 84, 1],
          ![60, -58, 73, 1], ![42, -61, 73, 1], ![48, -80, 64, 16], ![40, -63, 72, 1],
          ![74, -46, 76, 1], ![34, -64, 72, 2], ![37, -56, 76, 1], ![55, -65, 70, 1],
          ![30, -48, 81, 3], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block067_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code 67
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block067Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Witnesses :
    Fin 68 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness :=
  Fin.append
    (Fin.append
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block007Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block016Witnesses]))
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block024Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block033Witnesses])))
    (Fin.append
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block037Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block038Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block039Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block040Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block041Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block042Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block043Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block044Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block045Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block046Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block047Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block048Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block049Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block050Witnesses]))
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block051Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block052Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block053Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block054Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block055Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block056Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block057Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block058Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block059Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block060Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block061Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block062Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block063Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block064Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block065Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block066Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block067Witnesses])))

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238_checked :
    ∀ b : Fin 68,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block038_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block039_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block040_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block041_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block042_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block043_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block044_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block045_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block046_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block047_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block048_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block049_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block050_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block051_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block052_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block053_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block054_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block055_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block056_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block057_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block058_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block059_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block060_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block061_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block062_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block063_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block064_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block065_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block066_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Block067_checked

/-- The checked finite certificate for representative 238. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative238_checked

/-- Escalation code for representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 6, 5)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![2, 0, 3, 1], ![0, 0, 0, 3], ![5, -2, 3, 1],
          ![0, 0, 5, 1], ![0, 0, 0, 4], ![5, 0, 5, 1], ![2, 0, 6, 1], ![4, 0, 6, 2],
          ![6, -8, 1, 1], ![5, -5, 5, 1], ![6, -3, 6, 1], ![11, -4, 4, 1], ![0, 0, 0, 6],
          ![3, -4, 7, 1], ![2, -2, 8, 1], ![10, -4, 6, 2], ![0, 0, 9, 1], ![0, 0, 0, 7],
          ![1, -2, 9, 1], ![6, 0, 9, 3], ![0, 0, 10, 2], ![3, -4, 9, 1], ![10, -4, 8, 1],
          ![0, 0, 0, 8], ![8, -4, 9, 1], ![6, -9, 7, 1], ![8, -9, 7, 1], ![12, -8, 7, 1],
          ![10, 0, 10, 2], ![2, -3, 11, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 9], ![4, 0, 12, 2], ![8, -8, 9, 1], ![3, -5, 11, 1], ![6, -9, 9, 1],
          ![8, -16, 1, 1], ![8, 0, 12, 4], ![15, -6, 9, 3], ![6, -4, 12, 1],
          ![12, -16, 2, 2], ![7, -12, 8, 1], ![10, -12, 8, 1], ![7, -8, 11, 1],
          ![4, -4, 13, 1], ![10, -10, 10, 2], ![3, -5, 13, 1], ![0, 0, 0, 11],
          ![12, -6, 12, 2], ![0, 0, 15, 3], ![8, -13, 9, 1], ![10, -13, 9, 1],
          ![11, -8, 12, 1], ![22, -8, 8, 2], ![13, -10, 11, 1], ![10, -7, 13, 1],
          ![0, 0, 0, 12], ![6, -12, 11, 1], ![5, -9, 13, 1], ![6, -7, 14, 1],
          ![13, -4, 14, 1], ![6, -8, 14, 2], ![7, -10, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -8, 14, 1], ![4, -4, 16, 2], ![16, -12, 11, 1], ![0, 0, 0, 13], ![15, 0, 15, 3],
          ![13, -8, 14, 1], ![20, -8, 12, 4], ![7, -12, 13, 1], ![10, -10, 14, 1],
          ![0, 0, 18, 2], ![12, -12, 13, 1], ![6, 0, 18, 3], ![12, -5, 16, 1],
          ![8, -16, 11, 1], ![0, 0, 0, 14], ![11, -7, 16, 1], ![16, -14, 12, 1],
          ![2, -4, 18, 2], ![11, -8, 16, 1], ![5, -7, 17, 1], ![7, -7, 17, 1],
          ![18, -16, 11, 1], ![12, 0, 18, 6], ![7, -8, 17, 1], ![8, -14, 14, 1],
          ![0, 0, 20, 4], ![16, -4, 17, 1], ![8, -9, 17, 1], ![5, -7, 18, 1],
          ![18, -24, 3, 3], ![6, -8, 18, 2], ![5, -5, 19, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -9, 17, 1], ![20, -8, 16, 2], ![16, -8, 17, 1], ![5, -9, 18, 1],
          ![15, -17, 13, 1], ![12, -20, 11, 1], ![0, 0, 0, 16], ![7, -12, 17, 1],
          ![15, -15, 15, 3], ![16, -8, 18, 2], ![8, -8, 19, 1], ![12, -10, 18, 1],
          ![7, -13, 17, 1], ![28, -16, 11, 1], ![12, -18, 14, 2], ![18, -9, 18, 3],
          ![13, -15, 16, 1], ![16, -18, 14, 2], ![12, 0, 21, 1], ![0, 0, 0, 17],
          ![13, -14, 17, 1], ![14, 0, 21, 7], ![24, -16, 14, 2], ![2, -3, 22, 1],
          ![16, -19, 14, 1], ![20, 0, 20, 4], ![33, -12, 12, 3], ![10, -14, 18, 1],
          ![11, -12, 19, 1], ![6, -8, 21, 1], ![4, -6, 22, 2], ![8, -13, 19, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -15, 18, 1], ![0, 0, 0, 18], ![12, -8, 21, 1], ![12, -17, 17, 1],
          ![5, -7, 22, 1], ![4, -4, 23, 1], ![8, 0, 24, 4], ![13, -14, 19, 1],
          ![6, -8, 22, 1], ![16, -16, 18, 2], ![10, -4, 23, 1], ![16, -22, 14, 1],
          ![9, -12, 21, 3], ![13, -20, 16, 1], ![6, -10, 22, 2], ![5, -7, 23, 1],
          ![0, 0, 0, 19], ![12, -18, 18, 2], ![0, 0, 25, 1], ![6, -6, 24, 3],
          ![7, -13, 21, 1], ![17, -8, 22, 1], ![16, -32, 2, 2], ![5, -9, 23, 1],
          ![10, -5, 24, 1], ![16, 0, 24, 8], ![7, -12, 22, 1], ![10, -12, 22, 1],
          ![7, -10, 23, 1], ![23, -4, 22, 1], ![30, -12, 18, 6], ![7, -13, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -20, 18, 1], ![12, -8, 24, 2], ![7, 0, 26, 1], ![6, -9, 24, 1],
          ![8, -9, 24, 1], ![0, 0, 27, 3], ![24, -32, 4, 4], ![13, -16, 21, 1],
          ![17, -13, 22, 1], ![14, -24, 16, 2], ![10, -20, 19, 1], ![16, -14, 22, 1],
          ![11, -17, 21, 1], ![18, -16, 21, 1], ![20, -24, 16, 2], ![17, -12, 23, 1],
          ![0, 0, 0, 21], ![14, -16, 22, 2], ![20, -20, 19, 1], ![12, -5, 26, 1],
          ![5, -10, 25, 1], ![16, -24, 17, 1], ![8, -8, 26, 2], ![3, -6, 27, 3],
          ![10, -13, 24, 1], ![20, -20, 20, 4], ![22, -12, 23, 1], ![12, -3, 27, 1],
          ![15, -10, 25, 1], ![27, -12, 22, 1], ![6, -10, 26, 2], ![18, -15, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -7, 26, 1], ![0, 0, 0, 22], ![18, 0, 27, 9], ![10, -17, 23, 1],
          ![12, -17, 23, 1], ![6, -8, 27, 1], ![24, -12, 24, 4], ![15, -15, 24, 1],
          ![13, -21, 21, 1], ![0, 0, 30, 6], ![16, -24, 19, 1], ![6, -12, 26, 1],
          ![18, -21, 21, 1], ![11, -12, 26, 1], ![16, -26, 18, 2], ![11, -22, 21, 1],
          ![10, -15, 25, 1], ![20, -26, 18, 2], ![6, -4, 29, 1], ![0, 0, 0, 23],
          ![9, -12, 27, 3], ![5, 0, 30, 1], ![22, -16, 24, 2], ![35, -14, 21, 7],
          ![16, -13, 26, 1], ![44, -16, 16, 4], ![10, -12, 27, 1], ![30, -12, 24, 3],
          ![17, -20, 23, 1], ![18, -20, 23, 1], ![26, -20, 22, 2], ![13, -15, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -13, 27, 1], ![20, -14, 26, 2], ![8, -8, 29, 1], ![8, -16, 26, 1],
          ![17, -15, 26, 1], ![13, -16, 26, 1], ![0, 0, 0, 24], ![13, -14, 27, 1],
          ![10, -12, 28, 1], ![12, -24, 22, 2], ![38, -24, 17, 1], ![18, -16, 26, 1],
          ![22, -23, 22, 1], ![24, -12, 27, 3], ![10, -18, 26, 2], ![22, -25, 21, 1],
          ![16, -9, 29, 1], ![12, -14, 28, 2], ![10, -20, 25, 1], ![10, -14, 28, 1],
          ![15, -20, 25, 1], ![6, -12, 29, 1], ![26, -8, 28, 2], ![11, -12, 29, 1],
          ![18, -27, 21, 3], ![12, -16, 28, 4], ![20, -20, 25, 1], ![8, -13, 29, 1],
          ![10, -13, 29, 1], ![20, -24, 23, 1], ![14, -20, 26, 2], ![24, -27, 21, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -20, 26, 1], ![16, -16, 28, 2], ![40, -12, 23, 1], ![18, -25, 23, 1],
          ![13, -14, 29, 1], ![13, -24, 24, 1], ![8, -8, 32, 4], ![12, -17, 28, 1],
          ![10, -15, 29, 1], ![32, -24, 22, 2], ![36, -24, 21, 3], ![22, -20, 26, 1],
          ![15, -15, 29, 1], ![23, -20, 26, 1], ![0, 0, 0, 26], ![12, -7, 32, 1],
          ![16, -28, 22, 1], ![30, 0, 30, 6], ![0, 0, 35, 7], ![6, -9, 32, 1],
          ![8, -9, 32, 1], ![26, -12, 29, 1], ![26, -16, 28, 2], ![10, -15, 30, 1],
          ![12, -23, 26, 1], ![40, -16, 24, 8], ![21, -4, 32, 1], ![11, -13, 31, 1],
          ![6, -9, 33, 3], ![13, -20, 28, 1], ![14, -24, 26, 2], ![15, -22, 27, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -25, 25, 1], ![20, -20, 28, 2], ![22, 0, 33, 11], ![0, 0, 0, 27],
          ![11, -19, 29, 1], ![21, -8, 32, 1], ![0, 0, 36, 4], ![16, -19, 29, 1],
          ![12, -15, 31, 1], ![24, -24, 26, 2], ![15, -28, 24, 1], ![11, -13, 32, 1],
          ![12, -13, 32, 1], ![8, -16, 31, 1], ![12, 0, 36, 6], ![13, -24, 27, 1],
          ![8, -14, 32, 1], ![24, -10, 32, 2], ![18, -24, 27, 1], ![20, -22, 28, 1],
          ![7, -12, 33, 1], ![24, -24, 27, 3], ![16, -32, 22, 2], ![11, -9, 34, 1],
          ![22, -12, 32, 1], ![0, 0, 0, 28], ![21, -4, 34, 1], ![10, -20, 30, 1],
          ![11, -22, 29, 1], ![15, -20, 30, 1], ![22, -14, 32, 2], ![23, -16, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -15, 33, 3], ![32, -28, 24, 2], ![19, -24, 28, 1], ![20, -24, 28, 1],
          ![21, -22, 29, 1], ![-3, 8, 38, 1], ![4, -8, 36, 4], ![18, -27, 27, 3],
          ![15, -17, 32, 1], ![22, -16, 32, 2], ![21, -28, 26, 1], ![8, -13, 34, 1],
          ![13, -20, 31, 1], ![25, -20, 30, 1], ![10, -14, 34, 2], ![17, -20, 31, 1],
          ![0, 0, 0, 29], ![14, -14, 34, 2], ![24, -48, 3, 3], ![22, -17, 32, 1],
          ![11, -19, 32, 1], ![16, -28, 27, 1], ![36, -32, 22, 2], ![15, -25, 29, 1],
          ![18, -21, 31, 1], ![24, 0, 36, 12], ![22, -28, 27, 1], ![17, -27, 28, 1],
          ![11, -22, 31, 1], ![26, -24, 29, 1], ![14, -16, 34, 2], ![16, -29, 27, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -29, 27, 1], ![16, -28, 28, 2], ![28, -24, 29, 1], ![25, -25, 29, 1],
          ![45, -18, 27, 9], ![28, -20, 31, 1], ![0, 0, 40, 8], ![11, -17, 34, 1],
          ![6, -12, 36, 1], ![32, -8, 34, 2], ![11, -12, 36, 1], ![18, -12, 36, 3],
          ![19, -19, 33, 1], ![12, -20, 33, 1], ![16, -18, 34, 2], ![30, -25, 29, 1],
          ![11, -13, 36, 1], ![10, -14, 36, 2], ![18, -20, 33, 1], ![20, -22, 32, 1],
          ![35, 0, 35, 7], ![18, -28, 29, 1], ![36, -48, 6, 6], ![13, -25, 31, 1],
          ![17, -23, 32, 1], ![12, -16, 36, 4], ![21, -12, 36, 1], ![5, -9, 38, 1],
          ![8, -15, 36, 1], ![21, -36, 24, 3], ![10, -10, 38, 2], ![15, -22, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 31], ![26, -18, 34, 2], ![22, -32, 27, 1], ![8, -16, 36, 1],
          ![23, -29, 29, 1], ![13, -16, 36, 1], ![40, -16, 32, 4], ![18, -3, 39, 1],
          ![30, -36, 24, 3], ![32, -16, 34, 2], ![8, -8, 39, 1], ![11, -17, 36, 1],
          ![21, -33, 27, 1], ![7, -12, 38, 1], ![10, -18, 36, 2], ![21, -24, 33, 3],
          ![20, -32, 28, 1], ![30, -34, 26, 2], ![8, 0, 41, 1], ![12, -18, 36, 1],
          ![19, -24, 33, 1], ![26, 0, 39, 13], ![24, -40, 22, 2], ![21, -17, 36, 1],
          ![22, -10, 38, 1], ![0, 0, 0, 32], ![12, -12, 39, 3], ![14, 0, 42, 7],
          ![15, -27, 32, 1], ![20, -8, 39, 1], ![14, -24, 34, 2], ![20, -27, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -18, 36, 1], ![30, -30, 30, 6], ![13, -24, 34, 1], ![12, -20, 36, 1],
          ![13, -15, 38, 1], ![22, -40, 23, 1], ![32, -16, 36, 4], ![8, -13, 39, 1],
          ![18, -20, 36, 1], ![16, -16, 38, 2], ![21, -28, 32, 1], ![22, -28, 32, 1],
          ![9, -15, 39, 3], ![40, -32, 27, 1], ![24, -20, 36, 2], ![11, -14, 39, 1],
          ![18, -21, 36, 1], ![14, -26, 34, 2], ![37, -32, 28, 1], ![0, 0, 0, 33],
          ![15, -17, 38, 1], ![12, -8, 41, 1], ![56, -32, 22, 2], ![21, -34, 29, 1],
          ![21, -19, 37, 1], ![24, -36, 28, 4], ![27, -20, 36, 1], ![20, -17, 38, 1],
          ![23, -19, 37, 1], ![31, -28, 32, 1], ![36, -18, 36, 6], ![16, -23, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -27, 34, 1], ![26, -30, 32, 2], ![20, -40, 25, 1], ![15, -19, 38, 1],
          ![19, -29, 33, 1], ![0, 0, 45, 9], ![32, -36, 28, 4], ![21, -38, 27, 1],
          ![19, -19, 38, 1], ![24, 0, 42, 2], ![15, -28, 34, 1], ![18, -28, 34, 1],
          ![17, -33, 31, 1], ![17, -20, 38, 1], ![0, 0, 0, 34], ![15, -18, 39, 1],
          ![24, -39, 27, 3], ![26, -28, 34, 2], ![17, -32, 32, 1], ![17, -23, 37, 1],
          ![25, -19, 38, 1], ![27, -40, 26, 1], ![28, 0, 42, 14], ![30, -39, 27, 3],
          ![16, -19, 39, 1], ![48, -32, 28, 4], ![3, -4, 44, 1], ![12, -22, 38, 1],
          ![23, -18, 39, 1], ![10, -20, 39, 1], ![4, -6, 44, 2], ![15, -20, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -15, 41, 1], ![32, -38, 28, 2], ![33, -24, 36, 3], ![23, -19, 39, 1],
          ![17, -32, 33, 1], ![8, -16, 41, 1], ![40, 0, 40, 8], ![13, -16, 41, 1],
          ![15, -9, 43, 1], ![66, -24, 24, 6], ![26, -24, 37, 1], ![8, -14, 42, 1],
          ![43, -34, 29, 1], ![18, -16, 41, 1], ![20, -28, 36, 2], ![11, -22, 39, 1],
          ![16, -28, 36, 1], ![22, -24, 38, 2], ![19, -24, 38, 1], ![20, -24, 38, 1],
          ![39, -30, 33, 3], ![12, -12, 43, 1], ![12, -16, 42, 2], ![21, -22, 39, 1],
          ![13, -25, 38, 1], ![8, -12, 44, 4], ![25, -12, 42, 1], ![30, -21, 39, 3],
          ![18, -23, 39, 1], ![42, -56, 7, 7], ![16, -26, 38, 2], ![22, -25, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -32, 32, 1], ![16, -30, 36, 2], ![20, -40, 29, 1], ![12, -17, 42, 1],
          ![17, -28, 37, 1], ![18, -24, 39, 1], ![0, 0, 0, 36], ![13, -20, 41, 1],
          ![8, -15, 43, 1], ![24, -16, 42, 2], ![11, -12, 44, 1], ![12, -18, 42, 1],
          ![23, -24, 39, 1], ![18, -36, 33, 3], ![24, -34, 34, 2], ![18, -29, 37, 1],
          ![13, -21, 41, 1], ![10, -14, 44, 2], ![22, -20, 41, 1], ![11, -19, 42, 1],
          ![55, -22, 33, 11], ![25, -40, 30, 1], ![8, -8, 46, 2], ![25, -27, 38, 1],
          ![15, -27, 39, 3], ![16, 0, 48, 8], ![21, -12, 44, 1], ![20, -35, 34, 1],
          ![23, -21, 41, 1], ![32, -28, 37, 1], ![26, -28, 38, 2], ![18, -21, 42, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -38, 32, 1], ![12, -16, 44, 2], ![40, -40, 29, 1], ![0, 0, 0, 37],
          ![16, -23, 41, 1], ![22, -40, 31, 1], ![32, -32, 36, 4], ![27, -37, 33, 1],
          ![28, -21, 41, 1], ![20, -8, 46, 2], ![39, -12, 42, 3], ![15, -19, 43, 1],
          ![15, -28, 39, 1], ![18, -28, 39, 1], ![32, -44, 28, 2], ![28, -39, 32, 1],
          ![19, -19, 43, 1], ![18, -24, 42, 6], ![12, -20, 43, 1], ![26, -23, 41, 1],
          ![31, -39, 32, 1], ![30, -60, 9, 1], ![26, -40, 32, 2], ![16, -29, 39, 1],
          ![35, -35, 35, 7], ![12, -20, 44, 4], ![31, -12, 44, 1], ![28, -30, 38, 1],
          ![21, -30, 39, 3], ![22, -20, 43, 1], ![10, -14, 46, 2], ![11, -19, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -19, 44, 1], ![0, 0, 0, 38], ![13, -24, 42, 1], ![24, -24, 42, 3],
          ![23, -35, 36, 1], ![17, -32, 38, 1], ![24, -36, 36, 4], ![17, -22, 43, 1],
          ![10, -20, 44, 1], ![0, 0, 50, 2], ![15, -20, 44, 1], ![8, -15, 46, 1],
          ![16, -27, 41, 1], ![10, -12, 47, 1], ![12, -12, 48, 6], ![21, -39, 34, 1],
          ![21, -27, 41, 1], ![14, -26, 42, 2], ![5, 0, 50, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Witnesses :
    Fin 19 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block018Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239_checked :
    ∀ b : Fin 19,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Block018_checked

/-- The checked finite certificate for representative 239. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative239_checked

/-- Escalation code for representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 6, 6)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![1, 0, 3, 1], ![0, 0, 0, 3], ![1, -1, 4, 1],
          ![3, -4, 3, 1], ![0, 0, 0, 4], ![5, 3, 4, 1], ![1, 1, 6, 1], ![2, 0, 6, 2],
          ![3, -2, 6, 1], ![0, 0, 7, 1], ![9, -5, 4, 1], ![3, -2, 7, 1], ![0, 0, 0, 6],
          ![8, -4, 6, 1], ![4, -4, 7, 1], ![2, -2, 8, 2], ![5, -5, 7, 1], ![0, 0, 0, 7],
          ![8, -7, 6, 1], ![3, 0, 9, 3], ![6, -8, 6, 2], ![0, 0, 10, 1], ![6, -9, 6, 1],
          ![0, 0, 0, 8], ![4, -5, 9, 1], ![11, -9, 6, 1], ![13, -1, 8, 1],
          ![1, -1, 11, 1], ![10, 6, 8, 2], ![5, -5, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 9], ![2, 2, 12, 2], ![3, -4, 11, 1], ![6, -10, 8, 1], ![16, -5, 8, 1],
          ![9, -15, 3, 1], ![4, 0, 12, 4], ![3, -3, 12, 3], ![6, -10, 9, 1],
          ![6, -4, 12, 2], ![13, -12, 7, 1], ![13, -11, 8, 1], ![0, 3, 14, 1],
          ![5, -10, 10, 1], ![0, 0, 14, 2], ![4, -7, 12, 1], ![0, 0, 0, 11],
          ![18, -10, 8, 2], ![9, -12, 9, 3], ![8, -14, 8, 1], ![10, -16, 6, 1],
          ![13, -9, 11, 1], ![6, -4, 14, 2], ![4, -5, 14, 1], ![6, -5, 14, 1],
          ![0, 0, 0, 12], ![5, -6, 14, 1], ![8, -12, 11, 1], ![3, 1, 16, 1],
          ![8, -9, 13, 1], ![16, -8, 12, 2], ![5, -1, 16, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -10, 13, 1], ![8, -8, 14, 2], ![9, -12, 12, 1], ![0, 0, 0, 13], ![15, 9, 12, 3],
          ![11, -14, 11, 1], ![4, -4, 16, 4], ![6, -10, 14, 1], ![4, -2, 17, 1],
          ![10, -10, 14, 2], ![11, -10, 14, 1], ![3, 3, 18, 3], ![4, -7, 16, 1],
          ![9, -13, 13, 1], ![0, 0, 0, 14], ![6, 0, 18, 1], ![10, -15, 12, 1],
          ![16, -14, 12, 2], ![15, -16, 11, 1], ![6, -9, 16, 1], ![8, -9, 16, 1],
          ![13, -17, 11, 1], ![6, 0, 18, 6], ![4, -5, 18, 1], ![6, -5, 18, 1],
          ![12, -16, 12, 4], ![3, -6, 18, 1], ![6, -11, 16, 1], ![8, -16, 13, 1],
          ![9, -6, 18, 3], ![0, 0, 20, 2], ![11, -15, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -12, 16, 1], ![12, -18, 12, 2], ![13, -6, 18, 1], ![19, -17, 12, 1],
          ![10, -16, 14, 1], ![18, -19, 11, 1], ![0, 0, 0, 16], ![10, -6, 19, 1],
          ![0, 0, 21, 3], ![8, -10, 18, 2], ![9, -10, 18, 1], ![18, -12, 16, 1],
          ![20, -11, 16, 1], ![19, -12, 16, 1], ![22, -18, 12, 2], ![27, -15, 12, 3],
          ![16, -14, 16, 1], ![26, -2, 16, 2], ![26, -15, 13, 1], ![0, 0, 0, 17],
          ![8, -4, 21, 1], ![7, 0, 21, 7], ![2, -2, 22, 2], ![9, -13, 18, 1],
          ![6, -6, 21, 1], ![20, 12, 16, 4], ![9, -6, 21, 3], ![14, -13, 18, 1],
          ![8, -14, 18, 1], ![11, -14, 18, 1], ![10, -10, 20, 2], ![5, -5, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -16, 16, 1], ![0, 0, 0, 18], ![3, -6, 22, 1], ![11, -21, 14, 1],
          ![8, -6, 22, 1], ![13, -17, 17, 1], ![4, 4, 24, 4], ![8, -16, 18, 1],
          ![13, -19, 16, 1], ![6, -8, 22, 2], ![4, -5, 23, 1], ![20, -12, 19, 1],
          ![24, -12, 18, 3], ![10, -11, 21, 1], ![12, -20, 16, 2], ![9, -9, 22, 1],
          ![0, 0, 0, 19], ![32, -10, 16, 2], ![5, -10, 22, 1], ![12, -12, 21, 3],
          ![10, -10, 22, 1], ![15, -16, 19, 1], ![18, -30, 6, 2], ![8, -11, 22, 1],
          ![14, 0, 24, 1], ![8, 0, 24, 8], ![8, -9, 23, 1], ![8, -14, 21, 1],
          ![8, -12, 22, 1], ![17, -17, 19, 1], ![6, -6, 24, 6], ![20, -20, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -7, 24, 1], ![12, -20, 18, 2], ![5, -5, 25, 1], ![18, -11, 22, 1],
          ![16, -20, 18, 1], ![15, -15, 21, 3], ![12, -8, 24, 4], ![10, -16, 21, 1],
          ![26, -21, 16, 1], ![26, -24, 14, 2], ![15, -26, 14, 1], ![17, -7, 24, 1],
          ![16, -16, 21, 1], ![9, -17, 21, 1], ![26, -22, 16, 2], ![23, -11, 22, 1],
          ![0, 0, 0, 21], ![0, 6, 28, 2], ![5, -6, 26, 1], ![16, -10, 24, 1],
          ![20, -14, 22, 1], ![13, -14, 23, 1], ![10, -20, 20, 2], ![24, -21, 18, 3],
          ![10, -10, 25, 1], ![0, 0, 28, 4], ![15, -12, 24, 1], ![14, -17, 22, 1],
          ![18, -14, 23, 1], ![17, -22, 19, 1], ![8, -14, 24, 2], ![8, -9, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -17, 22, 1], ![0, 0, 0, 22], ![9, 0, 27, 9], ![20, -12, 24, 1],
          ![13, -9, 26, 1], ![9, -7, 27, 1], ![36, -20, 16, 4], ![19, -27, 16, 1],
          ![6, -11, 26, 1], ![18, -24, 18, 6], ![13, -7, 27, 1], ![10, -16, 24, 1],
          ![9, -5, 28, 1], ![9, -9, 27, 1], ![16, -28, 16, 2], ![15, -11, 26, 1],
          ![16, -16, 24, 1], ![20, -32, 12, 2], ![10, -15, 25, 1], ![0, 0, 0, 23],
          ![0, 0, 30, 3], ![29, -13, 23, 1], ![26, -18, 22, 2], ![7, -7, 28, 7],
          ![18, -29, 16, 1], ![12, -8, 28, 4], ![11, -20, 23, 1], ![18, -27, 18, 3],
          ![20, -17, 24, 1], ![13, -22, 22, 1], ![8, -10, 28, 2], ![16, -14, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -12, 27, 1], ![12, -10, 28, 2], ![13, -21, 23, 1], ![31, -25, 18, 1],
          ![8, -11, 28, 1], ![17, -27, 19, 1], ![0, 0, 0, 24], ![10, -14, 27, 1],
          ![14, -20, 24, 1], ![10, -12, 28, 2], ![22, -27, 19, 1], ![-2, 4, 32, 1],
          ![9, -17, 26, 1], ![12, -15, 27, 3], ![16, -24, 22, 2], ![9, -13, 28, 1],
          ![15, -21, 24, 1], ![6, 2, 32, 2], ![6, -11, 29, 1], ![8, -16, 27, 1],
          ![10, -20, 25, 1], ![13, -16, 27, 1], ![16, -18, 26, 2], ![21, -21, 24, 1],
          ![33, -27, 18, 3], ![32, -16, 24, 4], ![9, -17, 27, 1], ![9, -15, 28, 1],
          ![11, -15, 28, 1], ![18, -27, 21, 1], ![10, -2, 32, 2], ![39, -3, 24, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -19, 26, 1], ![12, -20, 26, 2], ![19, -30, 19, 1], ![38, -29, 16, 1],
          ![5, -5, 32, 1], ![23, -16, 27, 1], ![16, -16, 28, 4], ![20, -12, 29, 1],
          ![14, -27, 22, 1], ![18, -24, 24, 2], ![3, -3, 33, 3], ![15, -21, 26, 1],
          ![16, -21, 26, 1], ![14, -15, 29, 1], ![0, 0, 0, 26], ![23, -27, 22, 1],
          ![10, -20, 27, 1], ![30, 18, 24, 6], ![21, -28, 21, 7], ![19, -25, 24, 1],
          ![30, -20, 25, 1], ![17, -32, 19, 1], ![22, -28, 22, 2], ![11, -19, 28, 1],
          ![13, -19, 28, 1], ![8, -8, 32, 8], ![13, -12, 31, 1], ![14, -12, 31, 1],
          ![15, -15, 30, 3], ![17, -17, 29, 1], ![12, -20, 28, 2], ![24, -22, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -20, 28, 1], ![8, -4, 34, 2], ![11, 0, 33, 11], ![0, 0, 0, 27],
          ![16, -24, 26, 1], ![13, -14, 31, 1], ![20, -20, 28, 4], ![13, -21, 28, 1],
          ![22, -27, 24, 1], ![22, -20, 28, 2], ![13, -12, 32, 1], ![18, -21, 28, 1],
          ![18, -14, 31, 1], ![25, -17, 29, 1], ![6, 6, 36, 6], ![14, -20, 29, 1],
          ![10, -16, 31, 1], ![8, -14, 32, 2], ![15, -24, 27, 1], ![10, -14, 32, 1],
          ![23, -31, 22, 1], ![9, -12, 33, 3], ![18, -26, 26, 2], ![28, -24, 26, 1],
          ![14, -23, 28, 1], ![0, 0, 0, 28], ![21, -26, 26, 1], ![20, -16, 31, 1],
          ![19, -23, 28, 1], ![9, -13, 33, 1], ![12, 0, 36, 2], ![28, -21, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -30, 24, 3], ![20, -30, 24, 2], ![13, -16, 32, 1], ![8, -14, 33, 1],
          ![11, -11, 34, 1], ![25, -36, 19, 1], ![32, -28, 24, 4], ![48, -15, 24, 3],
          ![18, -16, 32, 1], ![30, -32, 22, 2], ![9, -15, 33, 1], ![6, -6, 36, 1],
          ![20, -31, 24, 1], ![14, -27, 27, 1], ![12, -18, 32, 2], ![21, -25, 28, 1],
          ![0, 0, 0, 29], ![16, -18, 32, 2], ![27, -45, 9, 3], ![18, -29, 26, 1],
          ![24, -25, 28, 1], ![17, -32, 24, 1], ![26, -34, 22, 2], ![20, -12, 34, 1],
          ![14, -19, 32, 1], ![12, 0, 36, 12], ![16, -25, 29, 1], ![9, -15, 34, 1],
          ![11, -15, 34, 1], ![20, -21, 31, 1], ![8, -10, 36, 2], ![14, -22, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -30, 25, 1], ![12, -10, 36, 2], ![39, -20, 28, 1], ![16, -26, 29, 1],
          ![9, -9, 36, 9], ![26, -15, 33, 1], ![24, -32, 24, 8], ![13, -21, 32, 1],
          ![18, -9, 36, 1], ![6, -12, 36, 2], ![23, -22, 31, 1], ![18, -30, 27, 3],
          ![24, -22, 31, 1], ![10, -15, 35, 1], ![12, -22, 32, 2], ![17, -17, 34, 1],
          ![14, -22, 32, 1], ![16, -32, 26, 2], ![22, -27, 29, 1], ![18, -24, 31, 1],
          ![35, 21, 28, 7], ![36, -9, 33, 1], ![18, -12, 36, 6], ![24, -32, 26, 1],
          ![8, -14, 36, 1], ![0, 0, 40, 4], ![23, -24, 31, 1], ![16, -30, 28, 1],
          ![26, -16, 34, 1], ![39, -36, 21, 3], ![22, -30, 28, 2], ![24, -20, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 31], ![16, -24, 32, 2], ![15, -24, 32, 1], ![20, -36, 24, 1],
          ![16, -26, 31, 1], ![19, -24, 32, 1], ![24, -36, 24, 4], ![20, -26, 31, 1],
          ![39, -33, 24, 3], ![26, -12, 36, 2], ![14, -23, 33, 1], ![15, -25, 32, 1],
          ![16, -21, 34, 1], ![14, -27, 31, 1], ![38, -34, 24, 2], ![0, 9, 42, 3],
          ![14, -17, 36, 1], ![20, -32, 28, 2], ![10, -15, 37, 1], ![10, -20, 35, 1],
          ![16, -24, 33, 1], ![13, 0, 39, 13], ![36, -38, 22, 2], ![9, -13, 38, 1],
          ![20, -14, 37, 1], ![0, 0, 0, 32], ![15, -30, 30, 3], ![7, 7, 42, 7],
          ![22, -22, 34, 1], ![16, -25, 33, 1], ![20, -12, 38, 2], ![34, -38, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -27, 32, 1], ![0, 0, 42, 6], ![16, -29, 31, 1], ![18, -19, 36, 1],
          ![22, -32, 29, 1], ![21, -29, 31, 1], ![16, -20, 36, 4], ![24, -27, 32, 1],
          ![18, -26, 33, 1], ![18, -20, 36, 2], ![15, -12, 39, 1], ![31, -21, 34, 1],
          ![12, -21, 36, 3], ![17, -12, 39, 1], ![36, -24, 32, 2], ![16, -25, 34, 1],
          ![15, -21, 36, 1], ![40, -22, 32, 2], ![14, -19, 37, 1], ![0, 0, 0, 33],
          ![21, -25, 34, 1], ![13, -7, 41, 1], ![38, -24, 32, 2], ![21, -21, 36, 1],
          ![14, -22, 36, 1], ![44, -36, 24, 4], ![21, -31, 31, 1], ![18, -22, 36, 1],
          ![20, -26, 34, 1], ![21, -26, 34, 1], ![54, -30, 24, 6], ![25, -21, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -16, 39, 1], ![32, -28, 32, 2], ![13, -21, 37, 1], ![17, -27, 34, 1],
          ![11, -19, 38, 1], ![27, -36, 27, 9], ![52, -4, 32, 4], ![16, -19, 38, 1],
          ![22, -27, 34, 1], ![52, -30, 26, 2], ![13, -24, 36, 1], ![14, -22, 37, 1],
          ![8, -12, 41, 1], ![17, -17, 39, 1], ![0, 0, 0, 34], ![16, -20, 38, 1],
          ![24, -42, 24, 3], ![16, -8, 42, 2], ![20, -17, 39, 1], ![34, -25, 34, 1],
          ![8, -6, 43, 1], ![19, -32, 32, 1], ![14, 0, 42, 14], ![30, -48, 18, 3],
          ![24, -22, 37, 1], ![4, -4, 44, 4], ![28, -21, 37, 1], ![24, -38, 28, 1],
          ![24, -20, 38, 1], ![23, -34, 31, 1], ![18, -26, 36, 2], ![28, -19, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -14, 41, 1], ![12, -12, 42, 2], ![39, -27, 33, 3], ![16, -20, 39, 1],
          ![28, -34, 31, 1], ![21, -30, 34, 1], ![40, 24, 32, 8], ![23, -39, 28, 1],
          ![14, -27, 36, 1], ![18, -12, 42, 6], ![21, -20, 39, 1], ![26, -26, 36, 1],
          ![19, -23, 38, 1], ![33, -24, 36, 1], ![28, -26, 36, 2], ![20, -31, 34, 1],
          ![21, -31, 34, 1], ![16, -28, 36, 2], ![13, -17, 41, 1], ![18, -26, 37, 1],
          ![12, -15, 42, 3], ![15, -30, 35, 1], ![22, -28, 36, 2], ![20, -30, 35, 1],
          ![26, -36, 31, 1], ![20, -20, 40, 4], ![25, -21, 39, 1], ![18, -15, 42, 3],
          ![16, -25, 38, 1], ![21, -14, 42, 7], ![10, -10, 44, 2], ![34, -30, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![29, -23, 38, 1], ![40, -32, 32, 2], ![13, -19, 41, 1], ![23, -29, 36, 1],
          ![8, -14, 43, 1], ![13, -26, 38, 1], ![0, 0, 0, 36], ![18, -26, 38, 1],
          ![14, -17, 42, 1], ![6, -12, 44, 2], ![35, -36, 31, 1], ![41, -39, 28, 1],
          ![28, -29, 36, 1], ![15, -18, 42, 3], ![22, -42, 28, 2], ![30, -22, 39, 1],
          ![34, -23, 38, 1], ![16, -12, 44, 2], ![15, -12, 44, 1], ![8, -16, 43, 1],
          ![11, -11, 44, 11], ![16, -21, 41, 1], ![26, -34, 34, 2], ![18, -36, 33, 1],
          ![24, -36, 33, 3], ![8, 8, 48, 8], ![15, -26, 39, 1], ![25, -31, 36, 1],
          ![39, -27, 36, 1], ![26, -39, 31, 1], ![16, -32, 36, 2], ![9, 3, 48, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -32, 36, 1], ![26, -38, 32, 2], ![29, -29, 37, 1], ![0, 0, 0, 37],
          ![28, -17, 42, 1], ![17, -27, 39, 1], ![12, -16, 44, 4], ![20, -20, 42, 1],
          ![29, -35, 34, 1], ![8, -10, 46, 2], ![24, -27, 39, 3], ![23, -29, 38, 1],
          ![20, -39, 32, 1], ![13, -19, 43, 1], ![40, -24, 38, 2], ![26, -36, 34, 1],
          ![26, -29, 38, 1], ![48, -24, 36, 6], ![13, -22, 42, 1], ![24, -38, 33, 1],
          ![18, -32, 37, 1], ![11, -20, 43, 1], ![20, -22, 42, 2], ![24, -30, 38, 1],
          ![0, 0, 49, 7], ![24, -40, 32, 4], ![30, -27, 39, 1], ![31, -29, 38, 1],
          ![15, -3, 48, 3], ![23, -22, 42, 1], ![18, -18, 44, 2], ![28, -32, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -17, 44, 1], ![0, 0, 0, 38], ![26, -39, 33, 1], ![18, -30, 39, 3],
          ![28, -24, 41, 1], ![31, -30, 38, 1], ![64, -20, 32, 4], ![8, -14, 46, 1],
          ![20, -26, 41, 1], ![10, -20, 44, 2], ![13, -14, 46, 1], ![28, -46, 28, 1],
          ![24, -30, 39, 1], ![13, -11, 47, 1], ![24, -24, 42, 6], ![26, -30, 39, 1],
          ![15, -25, 42, 1], ![20, -20, 44, 2], ![14, -23, 43, 1], ![6, -9, 48, 1],
          ![20, -25, 42, 1], ![27, -36, 36, 3], ![30, -32, 38, 2], ![16, -21, 44, 1],
          ![30, -50, 25, 1], ![36, -60, 12, 4], ![13, -26, 42, 1], ![24, -20, 44, 1],
          ![18, -26, 42, 1], ![17, -32, 39, 1], ![16, -22, 44, 2], ![63, -35, 28, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 39], ![28, 0, 48, 2], ![21, -34, 38, 1], ![34, -34, 37, 1],
          ![26, -14, 46, 1], ![16, -29, 41, 1], ![16, 0, 48, 16], ![45, 27, 36, 9],
          ![22, -22, 44, 1], ![16, -18, 46, 2], ![29, -23, 43, 1], ![26, -24, 43, 1],
          ![23, -27, 42, 1], ![33, -27, 41, 1], ![16, -28, 42, 2], ![9, -13, 48, 1],
          ![28, -24, 43, 1], ![16, -24, 44, 2], ![33, -42, 33, 3], ![26, -35, 38, 1],
          ![16, -19, 46, 1], ![24, -37, 37, 1], ![34, -34, 38, 2], ![34, -12, 46, 1],
          ![29, -35, 38, 1], ![12, -12, 48, 12], ![28, -37, 37, 1], ![15, -29, 42, 1],
          ![31, -35, 38, 1], ![25, -42, 34, 1], ![40, -40, 34, 2], ![11, -15, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -25, 44, 1], ![20, -14, 48, 2], ![41, -20, 43, 1], ![11, -21, 46, 1],
          ![18, -30, 42, 3], ![26, -31, 41, 1], ![24, -40, 36, 4], ![24, -25, 44, 1],
          ![16, -26, 44, 1], ![10, -10, 50, 2], ![14, -19, 47, 1], ![12, -6, 51, 3],
          ![21, -21, 46, 1], ![13, -22, 46, 1], ![36, -22, 44, 2], ![36, -39, 36, 1],
          ![20, -36, 39, 1], ![32, -40, 36, 2], ![16, -29, 43, 1], ![18, -31, 42, 1],
          ![28, -32, 41, 1], ![21, -29, 43, 1], ![30, -30, 42, 6], ![23, -31, 42, 1],
          ![22, -27, 44, 1], ![24, -16, 48, 8], ![21, -14, 49, 7], ![30, -36, 39, 1],
          ![20, -40, 37, 1], ![33, -30, 42, 3], ![20, -32, 42, 2], ![18, -32, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 41], ![52, -42, 32, 2], ![13, -9, 51, 1], ![21, -39, 38, 1],
          ![18, -24, 46, 1], ![33, -44, 33, 11], ![52, -48, 28, 4], ![26, -30, 43, 1],
          ![9, 9, 54, 9], ![30, -52, 28, 2], ![18, -31, 43, 1], ![14, -20, 48, 1],
          ![29, -45, 34, 1], ![29, -30, 43, 1], ![34, -14, 48, 2], ![12, -21, 48, 3],
          ![10, -15, 50, 1], ![32, -32, 42, 2], ![31, -30, 43, 1], ![34, -45, 34, 1],
          ![13, -21, 48, 1], ![17, 0, 51, 17], ![18, -34, 42, 2], ![16, -26, 46, 1],
          ![18, -21, 48, 1], ![52, -44, 32, 4], ![27, -39, 39, 3], ![24, -30, 44, 1],
          ![20, -36, 41, 1], ![19, -24, 47, 1], ![46, -22, 44, 2], ![43, -47, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -41, 38, 1], ![0, 0, 0, 42], ![25, -26, 46, 1], ![18, -27, 46, 1],
          ![19, -27, 46, 1], ![16, -5, 53, 1], ![0, 12, 56, 4], ![30, -36, 41, 1],
          ![14, -23, 48, 1], ![10, -12, 52, 2], ![41, -29, 43, 1], ![8, -12, 52, 1],
          ![18, 0, 54, 3], ![17, -32, 44, 1], ![32, -20, 48, 2], ![18, -34, 43, 1],
          ![22, -32, 44, 1], ![40, -28, 44, 2], ![13, -24, 48, 1], ![30, -45, 36, 3],
          ![24, -23, 48, 1], ![21, -41, 39, 1], ![26, -28, 46, 2], ![24, -44, 37, 1],
          ![36, -30, 44, 1], ![20, -40, 40, 4], ![14, -27, 47, 1], ![10, -14, 52, 1],
          ![21, -29, 46, 1], ![21, -35, 43, 1], ![48, -42, 36, 6], ![35, -31, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -37, 42, 1], ![20, -20, 50, 2], ![26, -35, 43, 1], ![0, 0, 0, 43],
          ![22, -42, 39, 1], ![45, -48, 33, 3], ![0, 0, 56, 8], ![13, -13, 52, 13],
          ![20, -14, 52, 1], ![30, -24, 48, 2], ![35, -32, 44, 1], ![26, -25, 48, 1],
          ![36, -34, 43, 1], ![13, -19, 51, 1], ![28, -34, 44, 2], ![28, -44, 38, 1],
          ![18, -27, 48, 3], ![36, -28, 46, 2], ![18, -19, 51, 1], ![21, -31, 46, 1],
          ![19, -35, 44, 1], ![33, -24, 48, 1], ![34, -44, 38, 2], ![24, -27, 48, 3],
          ![25, -31, 46, 1], ![16, -28, 48, 4], ![25, -29, 47, 1], ![18, -17, 52, 1],
          ![56, -28, 42, 7], ![15, -30, 47, 1], ![16, -18, 52, 2], ![20, -30, 47, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -24, 48, 1], ![36, -34, 44, 2], ![39, -51, 33, 3], ![29, -39, 42, 1],
          ![31, -31, 46, 1], ![19, -38, 43, 1], ![0, 0, 0, 44], ![24, -38, 43, 1],
          ![14, -19, 52, 1], ![18, 0, 54, 18], ![18, -31, 47, 1], ![18, -29, 48, 1],
          ![31, -51, 34, 1], ![17, -27, 49, 1], ![40, -24, 48, 2], ![20, -37, 44, 1],
          ![15, -25, 50, 1], ![26, -18, 52, 2], ![22, -27, 49, 1], ![59, -45, 34, 1],
          ![12, -15, 54, 3], ![23, -22, 51, 1], ![18, -14, 54, 2], ![18, -34, 46, 1],
          ![20, -20, 52, 1], ![72, -40, 32, 8], ![23, -34, 46, 1], ![18, -15, 54, 3],
          ![25, -25, 50, 1], ![35, -30, 47, 1], ![38, -54, 32, 2], ![40, -50, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -24, 51, 1], ![12, -22, 52, 2], ![21, -40, 43, 1], ![28, -28, 49, 7],
          ![38, -32, 46, 1], ![21, -24, 51, 1], ![36, -48, 36, 12], ![23, -31, 48, 1],
          ![18, -22, 52, 1], ![26, -14, 54, 2], ![35, -56, 31, 1], ![36, -26, 49, 1],
          ![14, -20, 53, 1], ![9, -18, 54, 3], ![20, -32, 48, 2], ![28, -31, 48, 1],
          ![16, -30, 49, 1], ![18, -10, 56, 2], ![25, -47, 39, 1], ![28, -24, 51, 1],
          ![24, -34, 47, 1], ![15, -26, 51, 1], ![18, -18, 54, 2], ![26, -36, 46, 1],
          ![18, -33, 48, 3], ![32, -56, 32, 4], ![21, -40, 44, 1], ![24, -40, 44, 1],
          ![44, -32, 46, 1], ![19, -24, 52, 1], ![30, -22, 52, 2], ![24, -48, 39, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -37, 46, 1], ![32, -32, 48, 2], ![18, -27, 51, 1], ![49, -35, 44, 1],
          ![38, -44, 41, 1], ![26, -31, 49, 1], ![40, -64, 24, 4], ![28, -37, 46, 1],
          ![14, -5, 58, 1], ![20, -30, 50, 2], ![27, -18, 54, 9], ![18, -36, 47, 1],
          ![20, -30, 50, 1], ![23, -36, 47, 1], ![0, 0, 0, 46], ![48, -32, 46, 1],
          ![26, -34, 48, 1], ![0, 0, 60, 6], ![25, -30, 50, 1], ![28, -36, 47, 1],
          ![34, -50, 38, 1], ![38, -51, 37, 1], ![58, -26, 46, 2], ![19, -35, 48, 1],
          ![21, -35, 48, 1], ![52, -36, 44, 4], ![4, -5, 59, 1], ![14, -27, 52, 1],
          ![33, -45, 42, 3], ![17, -22, 54, 1], ![14, -14, 56, 14], ![36, -26, 51, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -39, 46, 1], ![36, -58, 32, 2], ![19, 0, 57, 19], ![24, -36, 48, 3],
          ![24, -27, 52, 1], ![21, -25, 53, 1], ![24, -16, 56, 8], ![31, -39, 46, 1],
          ![18, -17, 56, 1], ![22, -40, 46, 2], ![24, -25, 53, 1], ![33, -39, 46, 1],
          ![28, -27, 52, 1], ![48, -41, 43, 1], ![36, -54, 36, 6], ![40, -45, 42, 1],
          ![43, -37, 46, 1], ![40, -34, 48, 2], ![21, -35, 49, 1], ![0, 0, 0, 47],
          ![11, -19, 56, 1], ![39, -18, 54, 3], ![26, -44, 44, 2], ![24, -47, 42, 1],
          ![38, -39, 46, 1], ![16, -20, 56, 4], ![26, -31, 51, 1], ![14, -25, 54, 1],
          ![16, -25, 54, 1], ![29, -39, 47, 1], ![32, -28, 52, 2], ![20, -36, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![57, -51, 36, 3], ![28, -24, 54, 2], ![23, -32, 51, 1], ![24, -38, 48, 1],
          ![26, -36, 49, 1], ![35, -35, 49, 7], ![24, -20, 56, 4], ![30, -48, 42, 3],
          ![11, -21, 56, 1], ![26, -42, 46, 2], ![23, -42, 46, 1], ![35, -41, 46, 1],
          ![20, -35, 50, 1], ![20, -37, 49, 1], ![62, -50, 36, 2], ![20, -21, 56, 1],
          ![21, -39, 48, 1], ![16, -22, 56, 2], ![54, -57, 33, 3], ![17, -27, 54, 1],
          ![26, -26, 54, 1], ![33, -42, 46, 1], ![34, -54, 38, 2], ![55, 33, 44, 11],
          ![22, -27, 54, 1], ![0, 0, 0, 48], ![19, -32, 52, 1], ![16, -30, 53, 1],
          ![41, -41, 46, 1], ![23, -32, 52, 1], ![20, -28, 54, 2], ![26, -34, 51, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -40, 48, 1], ![28, -40, 48, 2], ![29, -48, 43, 1], ![39, -29, 52, 1],
          ![30, -18, 57, 3], ![29, -40, 48, 1], ![20, -24, 56, 4], ![28, -42, 47, 1],
          ![25, -47, 44, 1], ![44, -54, 38, 2], ![33, -29, 53, 1], ![0, 0, 63, 9],
          ![28, -44, 46, 1], ![33, -34, 51, 1], ![-4, 8, 64, 2], ![45, -21, 54, 1],
          ![14, -22, 57, 1], ![18, -34, 52, 2], ![39, -52, 39, 13], ![18, -22, 57, 1],
          ![40, -35, 50, 1], ![21, -36, 51, 1], ![24, -30, 54, 6], ![16, -30, 54, 1],
          ![24, -34, 52, 1], ![32, -48, 44, 4], ![21, -30, 54, 1], ![56, -44, 43, 1],
          ![26, -40, 49, 1], ![27, -30, 54, 3], ![18, -26, 56, 2], ![49, -45, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 49], ![30, -42, 48, 2], ![31, -36, 51, 1], ![24, -44, 47, 1],
          ![16, -31, 54, 1], ![24, -37, 51, 1], ![12, 4, 64, 4], ![24, -20, 58, 1],
          ![54, -36, 48, 3], ![12, -22, 58, 2], ![25, -41, 49, 1], ![14, -27, 56, 1],
          ![36, -50, 43, 1], ![25, -17, 59, 1], ![16, -32, 54, 2], ![60, -33, 48, 3],
          ![18, -36, 52, 1], ![20, -40, 50, 2], ![23, -36, 52, 1], ![42, -27, 54, 1],
          ![20, -40, 50, 1], ![20, -25, 57, 1], ![26, -32, 54, 2], ![31, -31, 54, 1],
          ![22, -42, 49, 1], ![32, -36, 52, 4], ![57, -36, 48, 3], ![26, -50, 44, 1],
          ![30, -40, 50, 1], ![23, -44, 48, 1], ![42, -42, 48, 2], ![30, -24, 57, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -37, 52, 1], ![66, -54, 36, 6], ![33, -36, 52, 1], ![34, -47, 46, 1],
          ![16, -29, 56, 1], ![39, -30, 54, 1], ![64, -32, 48, 8], ![56, -49, 42, 7],
          ![46, -30, 53, 1], ![18, -34, 54, 2], ![18, -27, 57, 1], ![38, -47, 46, 1],
          ![81, -45, 36, 9], ![17, -22, 59, 1], ![18, -30, 56, 2], ![16, -25, 58, 1],
          ![38, -36, 52, 1], ![22, -30, 56, 2], ![29, -54, 42, 1], ![48, -42, 48, 3],
          ![28, -36, 53, 1], ![15, -20, 60, 1], ![36, -54, 42, 2], ![28, -24, 58, 1],
          ![11, 11, 66, 11], ![20, -4, 64, 4], ![13, -26, 58, 1], ![21, -35, 54, 1],
          ![20, -39, 52, 1], ![34, -47, 47, 1], ![78, -6, 48, 6], ![20, -31, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -31, 56, 1], ![36, -38, 52, 2], ![23, -26, 58, 1], ![29, -39, 52, 1],
          ![29, -25, 58, 1], ![78, -45, 39, 3], ![24, -40, 52, 4], ![36, -49, 46, 1],
          ![46, -59, 38, 1], ![38, -60, 38, 2], ![25, -29, 57, 1], ![20, -40, 52, 1],
          ![28, -26, 58, 1], ![25, -40, 52, 1], ![76, -58, 32, 2], ![24, -42, 51, 1],
          ![0, 0, 0, 51], ![10, -10, 64, 2], ![21, -25, 59, 1], ![30, -40, 52, 1],
          ![30, -36, 54, 1], ![29, -17, 61, 1], ![46, -32, 54, 2], ![24, -12, 63, 3],
          ![22, -37, 54, 1], ![32, -32, 56, 8], ![33, -42, 51, 1], ![23, -41, 52, 1],
          ![20, -26, 59, 1], ![21, -26, 59, 1], ![40, -24, 58, 2], ![16, -29, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -29, 58, 1], ![28, -54, 44, 2], ![21, 0, 63, 21], ![23, -17, 62, 1],
          ![25, -45, 50, 1], ![17, -27, 59, 1], ![36, -48, 48, 4], ![33, -41, 52, 1],
          ![30, -45, 50, 1], ![6, -6, 66, 6], ![25, -47, 49, 1], ![24, -42, 52, 1],
          ![16, -30, 58, 1], ![19, -30, 58, 1], ![30, -42, 52, 2], ![20, -25, 60, 1],
          ![26, -44, 51, 1], ![32, -42, 52, 2], ![39, -48, 48, 1], ![38, -41, 52, 1],
          ![27, -39, 54, 3], ![31, -44, 51, 1], ![28, -30, 58, 2], ![34, -40, 53, 1],
          ![34, -42, 52, 1], ![0, 0, 0, 52], ![30, -27, 59, 1], ![18, -18, 63, 3],
          ![36, -40, 53, 1], ![41, -39, 53, 1], ![46, -54, 44, 2], ![16, -24, 61, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -21, 62, 1], ![20, -40, 54, 2], ![43, -56, 43, 1], ![20, -36, 56, 1],
          ![36, -29, 58, 1], ![42, -47, 49, 1], ![60, 36, 48, 12], ![26, -40, 54, 1],
          ![24, -34, 57, 1], ![42, -56, 42, 14], ![31, -56, 44, 1], ![24, -44, 52, 1],
          ![45, -45, 50, 1], ![27, -18, 63, 9], ![38, -50, 48, 2], ![36, -30, 58, 1],
          ![30, -44, 52, 1], ![60, -40, 50, 2], ![23, -22, 62, 1], ![23, -37, 56, 1],
          ![21, -41, 54, 1], ![31, -46, 51, 1], ![34, -64, 38, 2], ![28, -54, 46, 1],
          ![42, -39, 54, 3], ![44, -56, 44, 4], ![21, -31, 59, 1], ![30, -41, 54, 1],
          ![25, -45, 52, 1], ![13, -6, 67, 1], ![22, -38, 56, 2], ![24, -42, 54, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -45, 52, 1], ![26, -38, 56, 2], ![14, -27, 61, 1], ![0, 0, 0, 53],
          ![22, -42, 54, 1], ![17, -32, 59, 1], ![16, -16, 64, 16], ![36, -41, 54, 1],
          ![22, -32, 59, 1], ![26, -24, 62, 2], ![33, -42, 54, 3], ![20, -30, 60, 1],
          ![28, -34, 58, 1], ![41, -36, 56, 1], ![28, -24, 62, 2], ![44, -30, 58, 1],
          ![21, -39, 56, 1], ![30, -30, 60, 6], ![24, -37, 57, 1], ![26, -39, 56, 1],
          ![24, -35, 58, 1], ![13, -26, 62, 1], ![34, -34, 58, 2], ![18, -26, 62, 1],
          ![47, -57, 44, 1], ![24, -40, 56, 4], ![25, -50, 50, 1], ![29, -35, 58, 1],
          ![15, -15, 66, 3], ![13, -24, 63, 1], ![48, -44, 52, 2], ![18, -36, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![29, -47, 52, 1], ![28, -40, 56, 2], ![35, -50, 50, 1], ![60, -48, 48, 3],
          ![0, 0, 70, 7], ![28, -49, 51, 1], ![16, -8, 68, 4], ![28, -36, 58, 1],
          ![46, -41, 54, 1], ![22, 0, 66, 22], ![16, -25, 63, 1], ![28, -46, 53, 1],
          ![36, -35, 58, 1], ![29, -20, 64, 1], ![0, 0, 0, 54], ![21, -41, 56, 1],
          ![22, -22, 64, 1], ![32, -48, 52, 2], ![45, -42, 54, 1], ![36, -54, 48, 1],
          ![13, -17, 66, 1], ![9, -18, 66, 3], ![26, -28, 62, 2], ![18, -26, 63, 1],
          ![31, -41, 56, 1], ![40, -40, 56, 8], ![29, -35, 59, 1], ![15, -29, 62, 1],
          ![43, -47, 52, 1], ![19, -38, 58, 1], ![26, -42, 56, 2], ![24, -38, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -63, 42, 3], ![44, -54, 48, 2], ![25, -36, 59, 1], ![28, -42, 56, 1],
          ![18, -32, 61, 1], ![29, -38, 58, 1], ![44, -40, 56, 4], ![24, -18, 66, 3],
          ![34, -49, 52, 1], ![26, -24, 64, 2], ![30, -51, 51, 1], ![42, -63, 42, 7],
          ![24, -48, 53, 1], ![20, -37, 59, 1], ![36, -42, 56, 2], ![20, -35, 60, 1],
          ![26, -39, 58, 1], ![36, -28, 62, 2], ![39, -51, 51, 3], ![25, -35, 60, 1],
          ![34, -48, 53, 1], ![35, -36, 59, 1], ![50, -34, 58, 2], ![31, -39, 58, 1],
          ![25, -47, 54, 1], ![12, 12, 72, 12], ![33, -41, 57, 1], ![30, -47, 54, 1],
          ![36, -59, 46, 1], ![39, -38, 58, 1], ![28, -40, 58, 2], ![26, -40, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -34, 61, 1], ![20, -32, 62, 2], ![45, -39, 57, 1], ![28, -44, 56, 1],
          ![24, -48, 54, 3], ![43, -56, 48, 1], ![16, -28, 64, 4], ![35, -35, 60, 1],
          ![22, -27, 64, 1], ![30, -48, 54, 2], ![19, -30, 63, 1], ![39, -57, 48, 3],
          ![34, -40, 58, 1], ![19, -22, 66, 1], ![20, -28, 64, 2], ![24, -30, 63, 1],
          ![26, -50, 53, 1], ![46, -62, 44, 2], ![40, -37, 59, 1], ![42, -47, 54, 1],
          ![36, -56, 49, 1], ![15, -20, 67, 1], ![18, -24, 66, 6], ![40, -35, 60, 1],
          ![28, -52, 52, 1], ![36, -52, 52, 4], ![38, -71, 37, 1], ![20, -20, 67, 1],
          ![35, -55, 50, 1], ![12, -15, 69, 3], ![56, -48, 52, 2], ![24, -44, 57, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block039Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -26, 64, 1], ![28, -46, 56, 2], ![29, -40, 59, 1], ![26, -46, 56, 1],
          ![24, -34, 62, 1], ![25, -34, 62, 1], ![0, 0, 0, 56], ![36, -54, 51, 1],
          ![60, -36, 57, 3], ![42, -52, 52, 2], ![33, -22, 66, 11], ![34, -40, 59, 1],
          ![36, -30, 63, 1], ![25, -41, 59, 1], ![40, -32, 62, 2], ![72, -36, 54, 9],
          ![24, -30, 64, 1], ![38, -46, 56, 2], ![21, -15, 69, 1], ![25, -35, 62, 1],
          ![24, -47, 56, 1], ![23, 0, 69, 23], ![18, -26, 66, 2], ![17, -17, 68, 17],
          ![16, -20, 68, 1], ![24, 0, 72, 4], ![30, -33, 63, 3], ![20, -40, 60, 1],
          ![22, -42, 59, 1], ![25, -42, 59, 1], ![56, -42, 56, 2], ![26, -44, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block039_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 39
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block040Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -51, 54, 1], ![36, -60, 48, 6], ![21, -34, 63, 1], ![28, -46, 57, 1],
          ![65, 39, 52, 13], ![17, -32, 64, 1], ![40, -60, 48, 4], ![26, -34, 63, 1],
          ![22, -32, 64, 1], ![26, -32, 64, 2], ![40, -41, 59, 1], ![40, -54, 52, 1],
          ![27, -27, 66, 3], ![28, -35, 63, 7], ![16, -28, 66, 2], ![24, -45, 58, 1],
          ![26, -45, 58, 1], ![22, -22, 68, 2], ![20, -25, 67, 1], ![0, 0, 0, 57],
          ![28, -37, 62, 1], ![29, -47, 57, 1], ![50, -72, 38, 2], ![40, -35, 62, 1],
          ![26, -49, 56, 1], ![64, -56, 48, 8], ![33, -47, 57, 1], ![31, -49, 56, 1],
          ![18, -26, 67, 1], ![33, -57, 51, 1], ![96, -30, 48, 6], ![16, -29, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block040_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 40
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block041Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -29, 66, 1], ![36, -32, 64, 2], ![23, -26, 67, 1], ![33, -27, 66, 1],
          ![38, -34, 63, 1], ![15, -30, 66, 3], ![60, -64, 44, 4], ![42, -52, 54, 1],
          ![49, -47, 56, 1], ![18, -30, 66, 2], ![21, -24, 68, 1], ![38, -37, 62, 1],
          ![20, -39, 62, 1], ![25, -41, 61, 1], ![12, -12, 72, 2], ![44, -60, 49, 1],
          ![36, -36, 63, 9], ![40, -62, 48, 2], ![29, -45, 59, 1], ![29, -39, 62, 1],
          ![24, -35, 64, 1], ![59, -62, 46, 1], ![28, -54, 54, 2], ![30, -30, 66, 3],
          ![22, -22, 69, 1], ![24, -36, 64, 4], ![29, -27, 67, 1], ![29, -35, 64, 1],
          ![20, -40, 62, 1], ![19, -38, 63, 1], ![42, -50, 56, 2], ![24, -38, 63, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block041_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 41
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block042Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -36, 64, 1], ![0, 0, 0, 58], ![45, -48, 57, 3], ![26, -31, 66, 1],
          ![24, -48, 58, 1], ![31, -46, 59, 1], ![32, -36, 64, 4], ![49, -45, 58, 1],
          ![77, -63, 42, 7], ![54, -90, 18, 6], ![25, -29, 67, 1], ![30, -50, 57, 1],
          ![34, -48, 58, 1], ![21, -39, 63, 1], ![36, -58, 52, 2], ![20, -37, 64, 1],
          ![22, -37, 64, 1], ![48, -50, 56, 2], ![25, -47, 59, 1], ![30, -45, 60, 1],
          ![24, -33, 66, 3], ![30, -47, 59, 1], ![34, -64, 48, 2], ![28, -49, 58, 1],
          ![80, -44, 52, 1], ![52, -68, 44, 4], ![41, -46, 59, 1], ![42, 0, 72, 3],
          ![33, -49, 58, 1], ![21, -40, 63, 1], ![40, -24, 68, 2], ![26, -44, 61, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block042_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 42
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block043Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -40, 63, 1], ![28, -38, 64, 2], ![29, -42, 62, 1], ![20, -26, 69, 1],
          ![16, -29, 68, 1], ![53, -39, 61, 1], ![24, 0, 72, 24], ![21, -29, 68, 1],
          ![46, -55, 54, 1], ![32, -50, 58, 2], ![29, -50, 58, 1], ![18, -32, 67, 1],
          ![26, -34, 66, 1], ![24, -27, 69, 3], ![18, -30, 68, 2], ![91, -7, 56, 7],
          ![0, 0, 0, 59], ![22, -30, 68, 2], ![28, -41, 63, 1], ![74, -52, 51, 1],
          ![34, -52, 57, 1], ![31, -34, 66, 1], ![40, -42, 62, 2], ![45, -45, 60, 1],
          ![24, -42, 63, 3], ![16, -20, 72, 4], ![33, -41, 63, 1], ![0, 0, 77, 11],
          ![28, -51, 58, 1], ![41, -50, 58, 1], ![28, -44, 62, 2], ![24, -36, 66, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block043_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 43
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block044Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -40, 64, 1], ![60, -60, 50, 2], ![33, -32, 67, 1], ![42, -57, 54, 1],
          ![20, -36, 66, 1], ![29, -40, 64, 1], ![24, -20, 72, 4], ![44, -42, 62, 1],
          ![38, -51, 58, 1], ![78, -40, 56, 2], ![51, -51, 57, 3], ![13, 13, 78, 13],
          ![24, -34, 67, 1], ![25, -34, 67, 1], ![32, -52, 58, 2], ![21, -41, 64, 1],
          ![18, -24, 71, 1], ![18, -18, 72, 18], ![55, -46, 59, 1], ![19, -37, 66, 1],
          ![43, -51, 58, 1], ![29, -47, 61, 1], ![52, -30, 66, 2], ![36, -60, 53, 1],
          ![31, -41, 64, 1], ![48, -64, 48, 16], ![33, -47, 61, 1], ![24, -30, 69, 1],
          ![60, -60, 51, 3], ![30, -51, 59, 1], ![26, -42, 64, 2], ![34, -34, 67, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block044_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 44
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block045Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -42, 64, 1], ![36, -18, 72, 2], ![23, -46, 62, 1], ![30, -21, 72, 3],
          ![28, -46, 62, 1], ![21, -31, 69, 1], ![12, -24, 72, 4], ![16, -26, 71, 1],
          ![38, -31, 68, 1], ![46, -44, 62, 2], ![7, -7, 77, 7], ![18, -34, 68, 1],
          ![46, -50, 59, 1], ![42, -27, 69, 1], ![36, -60, 54, 6], ![17, -17, 74, 1],
          ![30, -52, 59, 1], ![48, -44, 62, 2], ![24, -45, 63, 1], ![21, -39, 66, 1],
          ![24, -47, 62, 1], ![15, -15, 75, 3], ![20, -30, 70, 2], ![64, -55, 54, 1],
          ![46, -56, 56, 1], ![24, -44, 64, 4], ![45, -51, 59, 1], ![21, -35, 68, 1],
          ![36, -54, 58, 1], ![33, -49, 61, 1], ![34, -34, 68, 2], ![38, -54, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block045_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 45
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block046Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![54, -33, 66, 3], ![28, -44, 64, 2], ![36, -49, 61, 1], ![42, -52, 59, 1],
          ![60, -57, 54, 1], ![41, -54, 58, 1], ![32, -64, 52, 4], ![48, -60, 54, 3],
          ![36, -34, 68, 1], ![44, -54, 58, 2], ![43, -54, 58, 1], ![30, -24, 72, 1],
          ![14, -20, 74, 1], ![41, -49, 61, 1], ![36, -48, 62, 2], ![36, -55, 58, 1],
          ![0, 0, 0, 61], ![70, 42, 56, 14], ![45, -45, 63, 9], ![38, -22, 72, 1],
          ![21, -41, 66, 1], ![34, -63, 53, 1], ![72, -18, 66, 2], ![29, -45, 64, 1],
          ![14, -27, 72, 1], ![36, -24, 72, 12], ![45, -64, 52, 1], ![30, -49, 62, 1],
          ![99, -55, 44, 11], ![26, -51, 61, 1], ![48, -64, 52, 2], ![36, -59, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block046_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 46
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 047 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block047Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -49, 62, 1], ![16, -28, 72, 2], ![29, -23, 73, 1], ![50, -42, 64, 1],
          ![30, -48, 63, 3], ![23, -42, 66, 1], ![0, 0, 80, 8], ![36, -41, 66, 1],
          ![24, -48, 63, 1], ![46, -48, 62, 2], ![29, -48, 63, 1], ![78, -63, 48, 3],
          ![40, -49, 62, 1], ![21, -31, 71, 1], ![32, -60, 56, 2], ![41, -45, 64, 1],
          ![34, -48, 63, 1], ![52, -32, 68, 2], ![25, -31, 71, 1], ![36, -46, 64, 1],
          ![48, -39, 66, 1], ![51, -66, 51, 1], ![78, -72, 42, 6], ![44, -49, 62, 1],
          ![25, -47, 64, 1], ![44, -60, 56, 4], ![19, -32, 71, 1], ![30, -47, 64, 1],
          ![38, -52, 61, 1], ![45, -78, 42, 3], ![48, -40, 66, 2], ![28, -51, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block047_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 47
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block047Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 048 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block048Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![46, -45, 64, 1], ![0, 0, 0, 62], ![35, -56, 59, 1], ![33, -51, 62, 1],
          ![31, -39, 68, 1], ![36, -49, 63, 1], ![32, -48, 64, 4], ![36, -36, 69, 1],
          ![51, -21, 72, 3], ![30, -48, 64, 2], ![21, -40, 68, 1], ![24, -40, 68, 1],
          ![35, -35, 70, 7], ![29, -42, 67, 1], ![40, -72, 48, 2], ![48, -48, 63, 3],
          ![18, -31, 72, 1], ![32, -52, 62, 2], ![61, -54, 58, 1], ![42, -47, 64, 1],
          ![34, -50, 63, 1], ![15, -26, 74, 1], ![38, -48, 64, 2], ![18, -34, 71, 1],
          ![28, -54, 61, 1], ![48, -72, 48, 8], ![27, -51, 63, 3], ![23, -41, 68, 1],
          ![38, -44, 66, 1], ![39, -50, 63, 1], ![40, -52, 62, 2], ![28, -41, 68, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block048_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 48
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block048Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 049 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block049Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -62, 56, 1], ![78, -66, 48, 6], ![23, -32, 72, 1], ![24, -32, 72, 1],
          ![47, -47, 64, 1], ![33, -51, 63, 1], ![52, -24, 72, 4], ![33, -41, 68, 1],
          ![22, -27, 74, 1], ![28, -46, 66, 2], ![6, -11, 79, 1], ![24, -44, 67, 1],
          ![69, -33, 66, 3], ![38, -51, 63, 1], ![30, -50, 64, 2], ![24, -40, 69, 1],
          ![26, -50, 64, 1], ![32, -42, 68, 2], ![20, -25, 75, 1], ![0, 0, 0, 63],
          ![19, -19, 76, 19], ![18, -31, 73, 1], ![28, -54, 62, 2], ![48, -59, 58, 1],
          ![34, -32, 72, 1], ![76, -68, 48, 4], ![29, -54, 62, 1], ![26, -36, 71, 1],
          ![10, -20, 77, 1], ![25, -45, 67, 1], ![0, 18, 84, 6], ![28, -47, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block049_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 49
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block049Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 050 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block050Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![29, -47, 66, 1], ![28, -34, 72, 2], ![39, -44, 67, 1], ![26, -51, 64, 1],
          ![20, -20, 77, 1], ![15, -18, 78, 3], ![40, -64, 56, 4], ![40, -54, 62, 1],
          ![16, -24, 76, 1], ![20, -30, 74, 2], ![56, -49, 63, 1], ![38, -61, 58, 1],
          ![20, -35, 72, 1], ![28, -37, 71, 1], ![20, -40, 70, 2], ![40, -26, 74, 1],
          ![48, -30, 72, 3], ![32, -48, 66, 2], ![51, -68, 51, 17], ![34, -60, 59, 1],
          ![40, -51, 64, 1], ![31, -44, 68, 1], ![26, 0, 78, 26], ![60, -42, 66, 3],
          ![30, -52, 64, 1], ![72, -76, 44, 4], ![53, -42, 67, 1], ![18, -36, 72, 1],
          ![28, -54, 63, 1], ![31, -54, 63, 1], ![18, -26, 76, 2], ![44, -47, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block050_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 50
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block050Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 051 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block051Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![55, -69, 52, 1], ![40, -28, 74, 2], ![39, -42, 69, 3], ![26, -49, 66, 1],
          ![28, -49, 66, 1], ![45, -45, 67, 1], ![0, 0, 0, 64], ![50, -56, 61, 1],
          ![26, -34, 73, 1], ![30, -60, 60, 6], ![26, -39, 71, 1], ![19, -37, 72, 1],
          ![22, -32, 74, 1], ![33, -22, 77, 11], ![14, 14, 84, 14], ![36, -45, 68, 1],
          ![18, -27, 76, 1], ![44, -44, 68, 2], ![21, -35, 73, 1], ![30, -60, 60, 1],
          ![72, -63, 54, 9], ![33, -39, 71, 1], ![32, -50, 66, 2], ![29, -57, 62, 1],
          ![30, -26, 76, 1], ![40, -24, 76, 4], ![25, -30, 75, 1], ![30, -30, 75, 3],
          ![33, -37, 72, 1], ![55, -46, 66, 1], ![68, -76, 46, 2], ![48, -54, 63, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block051_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 51
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block051Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 052 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block052Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, -57, 62, 1], ![36, -54, 64, 2], ![38, -39, 71, 1], ![53, -47, 66, 1],
          ![40, -62, 59, 1], ![24, -45, 69, 1], ![0, 0, 84, 12], ![42, -62, 59, 1],
          ![43, -57, 62, 1], ![32, -58, 62, 2], ![25, -41, 71, 1], ![30, -51, 66, 1],
          ![20, -39, 72, 1], ![45, -36, 72, 3], ![36, -38, 72, 2], ![48, -49, 66, 1],
          ![23, -29, 76, 1], ![44, -64, 58, 2], ![47, -62, 59, 1], ![29, -55, 64, 1],
          ![31, -55, 64, 1], ![21, -28, 77, 7], ![42, -58, 62, 2], ![19, -35, 74, 1],
          ![42, -51, 66, 3], ![32, -40, 72, 8], ![25, -50, 67, 1], ![30, -46, 69, 1],
          ![30, -50, 67, 1], ![41, -35, 73, 1], ![48, -54, 64, 2], ![54, -42, 69, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block052_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 52
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block052Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 053 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block053Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -48, 68, 1], ![36, -52, 66, 2], ![35, -50, 67, 1], ![24, -38, 73, 1],
          ![35, -59, 62, 1], ![33, -42, 71, 1], ![36, -40, 72, 4], ![20, -36, 74, 1],
          ![30, -56, 64, 1], ![30, -24, 78, 2], ![51, -66, 57, 3], ![26, -49, 68, 1],
          ![28, -49, 68, 1], ![30, -47, 69, 1], ![62, -42, 68, 2], ![36, -29, 76, 1],
          ![26, -31, 76, 1], ![24, -42, 72, 6], ![21, -39, 73, 1], ![40, -56, 64, 1],
          ![43, -27, 76, 1], ![26, -39, 73, 1], ![34, -24, 78, 2], ![20, -37, 74, 1],
          ![22, -37, 74, 1], ![72, -48, 64, 4], ![38, -51, 67, 1], ![24, -32, 76, 1],
          ![24, -27, 78, 3], ![23, -44, 71, 1], ![32, -50, 68, 2], ![40, -60, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block053_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 53
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block053Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 054 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block054Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -42, 72, 1], ![30, -42, 72, 2], ![29, -52, 67, 1], ![54, -51, 66, 3],
          ![24, -40, 73, 1], ![33, -52, 67, 1], ![80, -44, 64, 4], ![40, -57, 64, 1],
          ![36, -50, 68, 1], ![28, -38, 74, 2], ![38, -59, 63, 1], ![42, -57, 64, 1],
          ![36, -54, 66, 1], ![38, -39, 73, 1], ![0, 0, 0, 66], ![38, -54, 66, 1],
          ![42, -70, 56, 7], ![42, -50, 68, 2], ![51, -56, 64, 1], ![44, -38, 73, 1],
          ![48, -42, 71, 1], ![27, 0, 81, 27], ![26, -14, 82, 2], ![36, -40, 73, 1],
          ![47, -57, 64, 1], ![76, -48, 64, 4], ![31, -60, 63, 1], ![34, -60, 63, 1],
          ![21, -29, 78, 1], ![39, -26, 78, 13], ![42, -42, 72, 2], ![9, -17, 82, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block054_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 54
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block054Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 055 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block055Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![60, -36, 72, 3], ![28, -44, 72, 2], ![25, -46, 71, 1], ![26, -50, 69, 1],
          ![34, -62, 62, 1], ![17, -27, 79, 1], ![88, -72, 48, 8], ![39, -27, 78, 3],
          ![30, -44, 72, 1], ![42, -62, 62, 2], ![29, -54, 67, 1], ![46, -44, 71, 1],
          ![26, -40, 74, 1], ![35, -46, 71, 1], ![36, -44, 72, 2], ![30, -56, 66, 1],
          ![23, -17, 82, 1], ![40, -52, 68, 2], ![27, -21, 81, 3], ![48, -44, 71, 1],
          ![36, -56, 66, 1], ![21, -36, 76, 1], ![42, -52, 68, 2], ![112, -35, 56, 7],
          ![38, -34, 76, 1], ![108, -60, 48, 12], ![39, -44, 72, 1], ![50, -65, 60, 1],
          ![25, -41, 74, 1], ![34, -47, 71, 1], ![50, -42, 72, 2], ![60, -60, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block055_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 55
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block055Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 056 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block056Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -60, 64, 1], ![20, -32, 78, 2], ![31, -36, 76, 1], ![0, 0, 0, 67],
          ![57, -81, 48, 3], ![38, -47, 71, 1], ![64, -56, 64, 4], ![24, -37, 76, 1],
          ![54, -60, 63, 1], ![26, -42, 74, 2], ![41, -51, 69, 1], ![18, -33, 78, 3],
          ![22, -42, 74, 1], ![25, -42, 74, 1], ![34, -54, 68, 2], ![16, -30, 79, 1],
          ![20, -40, 75, 1], ![22, -38, 76, 2], ![25, -40, 75, 1], ![28, -56, 67, 1],
          ![50, -54, 67, 1], ![33, -56, 67, 1], ![54, -72, 54, 18], ![44, -57, 66, 1],
          ![30, -40, 75, 1], ![104, -8, 64, 8], ![49, -60, 64, 1], ![38, -56, 67, 1],
          ![28, -47, 72, 1], ![39, -21, 81, 3], ![32, -38, 76, 2], ![42, -52, 69, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block056_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 56
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block056Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 057 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block057Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -66, 61, 1], ![44, -54, 68, 2], ![35, -40, 75, 1], ![29, -55, 68, 1],
          ![31, -55, 68, 1], ![36, -49, 71, 1], ![104, -60, 52, 4], ![23, -39, 76, 1],
          ![30, -48, 72, 3], ![26, -48, 72, 2], ![33, -57, 67, 1], ![38, -47, 72, 1],
          ![28, -39, 76, 1], ![17, -32, 79, 1], ![28, -44, 74, 2], ![27, -15, 84, 3],
          ![28, -46, 73, 1], ![16, -24, 82, 2], ![63, -105, 21, 7], ![42, -62, 64, 1],
          ![19, -35, 78, 1], ![29, -37, 77, 1], ![34, -34, 78, 2], ![24, -35, 78, 1],
          ![28, -56, 68, 1], ![0, 0, 0, 68], ![27, -27, 81, 3], ![24, -20, 83, 1],
          ![36, -39, 76, 1], ![33, -37, 77, 1], ![32, -40, 76, 2], ![48, -44, 73, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block057_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 57
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block057Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 058 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block058Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -56, 68, 1], ![48, -84, 48, 6], ![26, -51, 71, 1], ![26, -45, 74, 1],
          ![18, -36, 78, 1], ![53, -56, 67, 1], ![32, -16, 84, 4], ![38, -34, 78, 1],
          ![31, -45, 74, 1], ![40, -34, 78, 2], ![43, -56, 68, 1], ![26, -41, 76, 1],
          ![45, -33, 78, 3], ![41, -81, 51, 1], ![68, -50, 68, 2], ![36, -35, 78, 1],
          ![30, -41, 76, 1], ![16, -12, 86, 2], ![16, -29, 81, 1], ![48, -48, 72, 3],
          ![24, -48, 73, 1], ![25, -46, 74, 1], ![38, -64, 64, 2], ![64, -54, 67, 1],
          ![39, -45, 74, 1], ![28, 0, 84, 28], ![33, -52, 71, 1], ![24, -42, 76, 1],
          ![34, -48, 73, 1], ![21, -35, 79, 1], ![60, -96, 36, 6], ![88, -44, 66, 11]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block058_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 58
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block058Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 059 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block059Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![48, -46, 73, 1], ![48, -44, 74, 2], ![26, -35, 79, 1], ![42, -32, 79, 1],
          ![41, -61, 66, 1], ![30, -45, 75, 3], ![8, -8, 88, 8], ![24, -38, 78, 1],
          ![25, -47, 74, 1], ![56, -42, 74, 2], ![25, -45, 75, 1], ![30, -47, 74, 1],
          ![40, -46, 74, 1], ![33, -49, 73, 1], ![48, -76, 56, 2], ![36, -65, 64, 1],
          ![0, 0, 0, 69], ![48, -40, 76, 2], ![36, -49, 73, 1], ![28, -24, 83, 1],
          ![44, -48, 73, 1], ![28, -41, 77, 1], ![46, -68, 62, 2], ![0, 0, 90, 9],
          ![30, -36, 79, 1], ![36, -52, 72, 4], ![31, -36, 79, 1], ![26, -50, 73, 1],
          ![36, -59, 68, 1], ![29, -52, 72, 1], ![56, -38, 76, 2], ![28, -54, 71, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block059_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 59
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block059Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 060 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block060Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -44, 76, 1], ![32, -28, 82, 2], ![87, -39, 69, 3], ![24, -42, 77, 1],
          ![24, -32, 81, 1], ![31, -44, 76, 1], ![24, -24, 84, 4], ![43, -59, 68, 1],
          ![38, -52, 72, 1], ![78, -54, 66, 6], ![39, -52, 72, 1], ![55, -61, 66, 1],
          ![36, -39, 78, 1], ![64, -57, 67, 1], ![32, -40, 78, 2], ![50, -46, 74, 1],
          ![34, -60, 68, 1], ![56, -68, 62, 2], ![45, -45, 75, 1], ![38, -44, 76, 1],
          ![21, -21, 84, 21], ![39, -60, 68, 1], ![42, -60, 68, 2], ![34, -62, 67, 1],
          ![44, -50, 73, 1], ![80, 48, 64, 16], ![33, -26, 83, 1], ![54, -87, 48, 3],
          ![36, -40, 78, 1], ![46, -71, 61, 1], ![46, -78, 56, 2], ![30, -20, 85, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block060_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 60
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block060Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 061 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block061Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![50, -47, 74, 1], ![28, -54, 72, 2], ![43, -62, 67, 1], ![46, -60, 68, 1],
          ![44, -62, 67, 1], ![31, -50, 74, 1], ![36, -24, 84, 12], ![24, -44, 77, 1],
          ![0, 0, 91, 13], ![42, -40, 78, 2], ![31, -56, 71, 1], ![46, -36, 79, 1],
          ![30, -44, 77, 1], ![33, -60, 69, 3], ![52, -52, 72, 2], ![46, -64, 66, 1],
          ![56, -66, 64, 1], ![38, -46, 76, 2], ![39, -50, 74, 1], ![26, -40, 79, 1],
          ![16, -30, 83, 1], ![19, -30, 83, 1], ![66, -48, 72, 2], ![24, -47, 76, 1],
          ![54, -81, 54, 9], ![56, -52, 72, 4], ![25, -45, 77, 1], ![42, -70, 63, 7],
          ![43, -71, 62, 1], ![53, -62, 67, 1], ![40, -62, 68, 2], ![60, -51, 72, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block061_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 61
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block061Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 062 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block062Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![44, -44, 77, 11], ![42, -62, 68, 2], ![21, -41, 79, 1], ![46, -56, 71, 1],
          ![26, -36, 81, 1], ![35, -64, 67, 1], ![32, -56, 72, 4], ![40, -55, 72, 1],
          ![38, -47, 76, 1], ![26, -34, 82, 2], ![39, -66, 66, 3], ![61, -35, 78, 1],
          ![30, -52, 74, 1], ![36, -61, 69, 1], ![36, -52, 74, 2], ![36, -66, 66, 1],
          ![28, -56, 72, 1], ![24, -30, 84, 6], ![33, -56, 72, 1], ![36, -54, 73, 1],
          ![22, -42, 79, 1], ![25, -42, 79, 1], ![30, -60, 70, 2], ![39, -63, 68, 1],
          ![38, -56, 72, 1], ![44, -56, 72, 4], ![45, -66, 66, 1], ![56, -44, 76, 1],
          ![48, -42, 78, 3], ![48, -57, 71, 1], ![40, -60, 70, 2], ![28, -49, 76, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block062_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 62
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block062Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 063 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block063Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 71], ![52, -72, 62, 2], ![29, 0, 87, 29], ![42, -36, 81, 3],
          ![33, -49, 76, 1], ![57, -76, 57, 19], ![40, -40, 80, 8], ![33, -57, 72, 1],
          ![34, -57, 72, 1], ![50, -42, 78, 2], ![33, -64, 68, 1], ![36, -64, 68, 1],
          ![64, -72, 61, 1], ![76, -69, 61, 1], ![36, -30, 84, 6], ![20, -31, 84, 1],
          ![48, -56, 72, 1], ![32, -50, 76, 2], ![21, -39, 81, 1], ![42, -27, 84, 1],
          ![41, -49, 76, 1], ![39, -63, 69, 3], ![42, -28, 84, 14], ![28, -56, 73, 1],
          ![39, -45, 78, 1], ![20, -20, 88, 4], ![15, -26, 86, 1], ![23, -37, 82, 1],
          ![24, -37, 82, 1], ![33, -46, 78, 1], ![68, -60, 68, 2], ![38, -56, 73, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block063_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 63
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block063Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 064 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block064Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![93, -75, 54, 3], ![58, -46, 76, 2], ![31, -34, 83, 1], ![46, -49, 76, 1],
          ![48, -57, 72, 1], ![25, -26, 86, 1], ![80, -64, 64, 4], ![24, -33, 84, 3],
          ![30, -51, 76, 1], ![26, -38, 82, 2], ![47, -42, 79, 1], ![20, -30, 85, 1],
          ![44, -65, 68, 1], ![38, -67, 67, 1], ![46, -58, 72, 2], ![36, -55, 74, 1],
          ![46, -65, 68, 1], ![16, -28, 86, 2], ![51, -81, 57, 3], ![34, -59, 72, 1],
          ![35, -59, 72, 1], ![21, -41, 81, 1], ![26, -52, 76, 2], ![40, -51, 76, 1],
          ![41, -55, 74, 1], ![0, 0, 0, 72], ![36, -61, 71, 1], ![28, -52, 76, 1],
          ![24, -48, 78, 1], ![91, -84, 49, 7], ![36, -52, 76, 2], ![30, -56, 74, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block064_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 64
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block064Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 065 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block065Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -52, 76, 1], ![28, -34, 84, 2], ![47, -72, 64, 1], ![29, -39, 82, 1],
          ![30, -42, 81, 3], ![44, -49, 77, 1], ![12, -24, 88, 4], ![48, -46, 78, 1],
          ![30, -60, 72, 1], ![70, -72, 62, 2], ![35, -60, 72, 1], ![42, -60, 72, 3],
          ![36, -46, 79, 1], ![41, -65, 69, 1], ![82, -78, 56, 2], ![117, -65, 52, 13],
          ![26, -49, 78, 1], ![56, -58, 72, 2], ![25, -47, 79, 1], ![31, -49, 78, 1],
          ![28, -29, 86, 1], ![30, -47, 79, 1], ![30, -36, 84, 6], ![24, -38, 83, 1],
          ![35, -57, 74, 1], ![44, -84, 56, 4], ![33, -59, 73, 1], ![31, -29, 86, 1],
          ![44, -62, 71, 1], ![66, -81, 57, 3], ![60, -44, 78, 2], ![33, -61, 72, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block065_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 65
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block065Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 066 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block066Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -41, 82, 1], ![68, -46, 76, 2], ![25, -36, 84, 1], ![38, -61, 72, 1],
          ![26, -50, 78, 1], ![29, -50, 78, 1], ![32, -24, 88, 4], ![34, -38, 83, 1],
          ![-6, 12, 96, 3], ![30, -24, 88, 2], ![26, -39, 83, 1], ![36, -54, 76, 1],
          ![33, -41, 82, 1], ![42, -47, 79, 1], ![16, -32, 86, 2], ![27, -51, 78, 3],
          ![22, -37, 84, 1], ![22, -22, 88, 22], ![23, -42, 82, 1], ![0, 0, 0, 73],
          ![18, -32, 86, 1], ![33, -39, 83, 1], ![32, -42, 82, 2], ![48, -61, 72, 1],
          ![91, -77, 56, 7], ![52, -68, 68, 4], ![36, -45, 81, 9], ![26, -40, 83, 1],
          ![36, -44, 81, 1], ![33, -64, 71, 1], ![36, -72, 66, 2], ![34, -42, 82, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block066_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 66
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block066Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 067 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block067Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -64, 71, 1], ![48, -72, 66, 6], ![31, -40, 83, 1], ![44, -62, 72, 1],
          ![46, -60, 73, 1], ![30, -35, 85, 1], ![16, 16, 96, 16], ![46, -50, 78, 1],
          ![34, -40, 83, 1], ![30, -52, 78, 2], ![50, -47, 79, 1], ![46, -75, 64, 1],
          ![27, -39, 84, 3], ![50, -67, 69, 1], ![50, -62, 72, 2], ![36, -25, 88, 1],
          ![30, -56, 76, 1], ![78, -54, 72, 2], ![49, -50, 78, 1], ![45, -63, 72, 3],
          ![34, -50, 79, 1], ![21, -34, 86, 1], ![52, -78, 62, 2], ![24, -44, 82, 1],
          ![51, -69, 68, 1], ![32, -64, 72, 4], ![51, -64, 71, 1], ![40, -56, 76, 1],
          ![30, -44, 82, 1], ![41, -56, 76, 1], ![18, 6, 96, 6], ![0, 21, 98, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block067_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 67
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block067Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 068 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block068Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -46, 81, 1], ![36, -64, 72, 2], ![26, -51, 79, 1], ![23, -29, 88, 1],
          ![60, -57, 74, 1], ![18, -33, 87, 3], ![52, -76, 64, 4], ![33, -57, 76, 1],
          ![34, -57, 76, 1], ![58, -58, 74, 2], ![29, -40, 84, 1], ![28, -32, 87, 1],
          ![46, -60, 74, 1], ![33, -47, 81, 1], ![0, 0, 0, 74], ![13, -17, 92, 1],
          ![24, -48, 81, 3], ![56, -34, 84, 2], ![41, -66, 71, 1], ![34, -40, 84, 1],
          ![85, 51, 68, 17], ![34, -63, 73, 1], ![34, -54, 78, 2], ![30, -60, 75, 3],
          ![30, -52, 79, 1], ![24, -32, 88, 8], ![33, -54, 78, 1], ![42, -77, 64, 1],
          ![46, -74, 66, 1], ![23, -46, 82, 1], ![40, -40, 84, 2], ![28, -46, 82, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block068_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 68
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block068Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 069 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block069Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -60, 75, 1], ![58, -70, 68, 2], ![39, -48, 81, 3], ![26, -44, 83, 1],
          ![48, -57, 76, 1], ![33, -46, 82, 1], ![16, -20, 92, 4], ![49, -57, 76, 1],
          ![22, -42, 84, 1], ![48, -54, 78, 6], ![55, -56, 76, 1], ![42, -52, 79, 1],
          ![40, -62, 74, 1], ![49, -63, 73, 1], ![46, -58, 76, 2], ![20, -40, 85, 1],
          ![34, -55, 78, 1], ![40, -78, 64, 2], ![55, -55, 77, 11], ![33, -59, 76, 1],
          ![63, -63, 72, 3], ![24, -45, 83, 1], ![26, -38, 86, 2], ![39, -55, 78, 1],
          ![38, -59, 76, 1], ![80, -48, 76, 4], ![35, -70, 70, 7], ![99, -81, 54, 9],
          ![46, -64, 73, 1], ![43, -46, 82, 1], ![52, -72, 68, 2], ![44, -74, 67, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block069_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 69
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block069Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 070 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block070Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![50, -60, 75, 1], ![52, -58, 76, 2], ![44, -57, 77, 1], ![26, -30, 89, 1],
          ![39, -47, 82, 1], ![36, -65, 73, 1], ![96, -48, 72, 12], ![60, -66, 71, 1],
          ![46, -59, 76, 1], ![26, -44, 84, 2], ![41, -65, 73, 1], ![42, -42, 84, 1],
          ![44, -73, 68, 1], ![27, -51, 81, 3], ![48, -76, 66, 2], ![39, -67, 72, 1],
          ![46, -44, 83, 1], ![36, -64, 74, 2], ![55, -60, 75, 1], ![26, -34, 88, 1],
          ![43, -67, 72, 1], ![24, -37, 87, 1], ![22, -40, 86, 2], ![51, -59, 76, 1],
          ![27, -45, 84, 3], ![40, -44, 84, 4], ![34, -55, 79, 1], ![30, -49, 82, 1],
          ![22, -32, 89, 1], ![34, -59, 77, 1], ![48, -60, 76, 2], ![33, -45, 84, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block070_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 70
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block070Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 071 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block071Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -61, 76, 1], ![0, 0, 98, 14], ![50, -75, 67, 1], ![26, -35, 88, 1],
          ![29, -45, 84, 1], ![41, -55, 79, 1], ![48, -80, 64, 8], ![40, -61, 76, 1],
          ![29, -35, 88, 1], ![60, -54, 78, 2], ![54, -81, 63, 3], ![34, -45, 84, 1],
          ![28, -52, 81, 1], ![25, -50, 82, 1], ![62, -58, 76, 2], ![30, -50, 82, 1],
          ![24, -48, 83, 1], ![30, -6, 96, 6], ![29, -48, 83, 1], ![46, -61, 76, 1],
          ![66, -50, 79, 1], ![35, -50, 82, 1], ![46, -44, 84, 2], ![38, -52, 81, 1],
          ![34, -62, 76, 1], ![36, -36, 88, 4], ![39, -26, 91, 13], ![38, -62, 76, 1],
          ![117, -9, 72, 9], ![29, -39, 87, 1], ![56, -64, 74, 2], ![40, -50, 82, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block071_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 71
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block071Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 072 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block072Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, -69, 72, 1], ![44, -34, 88, 2], ![31, 0, 93, 31], ![54, -57, 78, 3],
          ![28, -42, 86, 1], ![28, -49, 83, 1], ![0, 0, 0, 76], ![45, -69, 72, 1],
          ![25, -47, 84, 1], ![52, -78, 66, 2], ![33, -61, 77, 1], ![30, -47, 84, 1],
          ![40, -41, 86, 1], ![25, -45, 85, 1], ![36, -60, 78, 6], ![49, -69, 72, 1],
          ![41, -59, 78, 1], ![56, -48, 82, 2], ![46, -71, 71, 1], ![24, -38, 88, 1],
          ![43, -59, 78, 1], ![57, -90, 57, 3], ![62, -60, 76, 2], ![23, -23, 92, 23],
          ![28, -26, 92, 1], ![128, -40, 64, 8], ![29, -50, 83, 1], ![46, -59, 78, 1],
          ![28, -49, 84, 7], ![49, -37, 87, 1], ![16, -28, 92, 2], ![36, -60, 78, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block072_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 72
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block072Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 073 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block073Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![114, -87, 48, 3], ![40, -52, 82, 2], ![45, -65, 75, 1], ![21, -39, 88, 1],
          ![23, -39, 88, 1], ![40, -45, 85, 1], ![20, -40, 88, 4], ![15, -15, 96, 3],
          ![36, -64, 76, 1], ![26, -28, 92, 2], ![41, -69, 73, 1], ![56, -56, 79, 1],
          ![44, -60, 78, 1], ![23, -42, 87, 1], ![56, -92, 56, 2], ![56, -66, 74, 1],
          ![54, -45, 84, 1], ![48, -60, 78, 2], ![69, -48, 81, 3], ![46, -54, 81, 1],
          ![33, -61, 78, 1], ![21, -40, 88, 1], ![26, -22, 94, 2], ![51, -35, 88, 1],
          ![38, -61, 78, 1], ![48, -48, 84, 12], ![38, -51, 83, 1], ![48, -64, 76, 1],
          ![46, -50, 83, 1], ![61, -71, 71, 1], ![52, -60, 78, 2], ![60, -66, 74, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block073_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 73
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block073Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 074 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block074Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![43, -61, 78, 1], ![30, -50, 84, 2], ![29, -54, 82, 1], ![0, 0, 0, 77],
          ![60, -36, 87, 3], ![53, -49, 83, 1], ![40, -40, 88, 4], ![36, -56, 81, 1],
          ![34, -60, 79, 1], ![28, -46, 86, 2], ![53, -64, 76, 1], ![42, -81, 66, 3],
          ![28, -41, 88, 1], ![25, -46, 86, 1], ![12, -18, 96, 2], ![40, -54, 82, 1],
          ![44, -72, 72, 1], ![40, -50, 84, 2], ![31, -46, 86, 1], ![24, -44, 87, 1],
          ![33, -41, 88, 1], ![54, -39, 87, 1], ![54, -72, 72, 6], ![38, -74, 71, 1],
          ![30, -55, 82, 1], ![60, -64, 76, 4], ![33, -57, 81, 1], ![30, -51, 84, 1],
          ![31, -51, 84, 1], ![9, -9, 99, 9], ![32, -42, 88, 2], ![28, -34, 91, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block074_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 74
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block074Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 075 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block075Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -41, 88, 1], ![60, -100, 50, 2], ![53, -72, 72, 1], ![34, -63, 78, 1],
          ![40, -55, 82, 1], ![40, -61, 79, 1], ![72, -120, 24, 8], ![39, -63, 78, 1],
          ![45, -63, 78, 3], ![26, -52, 84, 2], ![39, -70, 74, 1], ![46, -40, 88, 1],
          ![50, -54, 82, 1], ![40, -65, 77, 1], ![48, -40, 88, 2], ![48, -63, 78, 3],
          ![30, -52, 84, 1], ![36, -52, 84, 2], ![53, -71, 73, 1], ![30, -50, 85, 1],
          ![36, -54, 83, 1], ![35, -52, 84, 1], ![34, -64, 78, 2], ![38, -54, 83, 1],
          ![45, -51, 84, 1], ![32, -44, 88, 4], ![42, -45, 87, 3], ![17, 17, 102, 17],
          ![36, -64, 78, 1], ![41, -54, 83, 1], ![126, -70, 56, 14], ![42, -62, 79, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block075_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 75
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block075Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 076 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block076Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![50, -55, 82, 1], ![0, 0, 0, 78], ![33, -46, 87, 1], ![38, -66, 77, 1],
          ![29, -57, 82, 1], ![45, -62, 79, 1], ![56, 0, 96, 4], ![50, -46, 86, 1],
          ![22, -42, 89, 1], ![42, -68, 76, 2], ![33, -44, 88, 1], ![38, -57, 82, 1],
          ![69, -81, 66, 3], ![41, -76, 71, 1], ![68, -68, 74, 2], ![33, -49, 86, 1],
          ![36, -44, 88, 1], ![52, -28, 92, 2], ![41, -55, 83, 1], ![30, -60, 81, 3],
          ![24, -45, 88, 1], ![33, -47, 87, 1], ![32, -58, 82, 2], ![29, -45, 88, 1],
          ![38, -49, 86, 1], ![32, 0, 96, 32], ![34, -67, 77, 1], ![34, -34, 92, 1],
          ![53, -41, 88, 1], ![41, -44, 88, 1], ![90, 54, 72, 18], ![41, -49, 86, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block076_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 76
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block076Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 077 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block077Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![58, -67, 76, 1], ![44, -44, 88, 2], ![19, -30, 94, 1], ![38, -69, 76, 1],
          ![88, -77, 66, 11], ![63, -84, 63, 21], ![32, -36, 92, 4], ![24, -30, 94, 1],
          ![43, -69, 76, 1], ![58, -46, 86, 2], ![44, -77, 71, 1], ![42, -42, 89, 1],
          ![50, -72, 74, 1], ![21, -39, 91, 1], ![52, -48, 86, 2], ![41, -45, 88, 1],
          ![57, -75, 72, 3], ![46, -54, 84, 2], ![53, -59, 81, 1], ![26, -51, 86, 1],
          ![35, -59, 82, 1], ![31, -30, 94, 1], ![66, -54, 82, 2], ![90, -60, 75, 3],
          ![19, -37, 92, 1], ![32, -56, 84, 4], ![49, -32, 92, 1], ![55, -21, 94, 1],
          ![36, -51, 86, 1], ![41, -61, 81, 1], ![18, -26, 96, 2], ![28, -37, 92, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block077_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 77
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block077Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 078 of representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block078Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 79], ![56, -48, 86, 2], ![51, -96, 57, 3], ![16, -26, 96, 1],
          ![40, -51, 86, 1], ![29, -45, 89, 1], ![32, -48, 88, 4], ![56, -69, 76, 1],
          ![65, -71, 74, 1], ![66, -84, 66, 6], ![35, -56, 84, 1], ![36, -56, 84, 1],
          ![49, -45, 88, 1], ![49, -75, 73, 1], ![52, -70, 76, 2], ![35, -31, 94, 1],
          ![24, -48, 88, 1], ![32, -38, 92, 2], ![29, -48, 88, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block078_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code 78
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block078Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Witnesses :
    Fin 79 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness :=
  Fin.append
    (Fin.append
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block008Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block018Witnesses]))
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block028Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block033Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block037Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block038Witnesses])))
    (Fin.append
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block039Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block040Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block041Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block042Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block043Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block044Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block045Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block046Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block047Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block048Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block049Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block050Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block051Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block052Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block053Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block054Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block055Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block056Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block057Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block058Witnesses]))
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block059Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block060Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block061Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block062Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block063Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block064Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block065Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block066Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block067Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block068Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block069Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block070Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block071Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block072Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block073Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block074Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block075Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block076Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block077Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block078Witnesses])))

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240_checked :
    ∀ b : Fin 79,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block038_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block039_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block040_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block041_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block042_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block043_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block044_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block045_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block046_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block047_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block048_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block049_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block050_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block051_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block052_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block053_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block054_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block055_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block056_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block057_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block058_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block059_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block060_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block061_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block062_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block063_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block064_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block065_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block066_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block067_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block068_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block069_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block070_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block071_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block072_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block073_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block074_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block075_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block076_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block077_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Block078_checked

/-- The checked finite certificate for representative 240. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative240_checked

/-- Escalation code for representative 241. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative241Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 6, 7)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative241_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative241Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 241. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative241Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative241Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative241Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative241Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 241. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative241Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative241Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative241_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative241Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative241Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative241Block000_checked

/-- The checked finite certificate for representative 241. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative241 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative241Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative241_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative241Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative241_checked

end Freely290
