/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeCrossNeighborFourteenEscalationCore

/-! # Generated one two three cross neighbor fourteen upgrades 12

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- Escalation code for representative 197. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 3, 7)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 197. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![1, 1, 3, 1], ![0, 0, 0, 3], ![3, -2, 3, 1],
          ![6, -1, 3, 1], ![0, 0, 0, 4], ![3, -6, 1, 1], ![5, 0, 5, 1], ![2, 2, 6, 2],
          ![3, -1, 6, 1], ![8, -4, 4, 1], ![3, 2, 7, 1], ![3, -1, 7, 1], ![0, 0, 0, 6],
          ![5, -6, 5, 1], ![10, -8, 2, 1], ![6, -4, 6, 2], ![3, -6, 6, 1], ![0, 0, 0, 7],
          ![8, -6, 6, 1], ![3, 3, 9, 3], ![12, -2, 6, 2], ![5, -2, 9, 1], ![0, 0, 10, 1],
          ![0, 0, 0, 8], ![5, -6, 8, 1], ![5, -8, 7, 1], ![-7, 14, 7, 1], ![13, -2, 8, 1],
          ![6, -12, 2, 2], ![14, -2, 8, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 197. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 9], ![10, 0, 10, 2], ![7, -7, 9, 1], ![13, -4, 9, 1], ![6, -6, 10, 1],
          ![10, -5, 10, 1], ![4, 4, 12, 4], ![9, -6, 9, 3], ![11, -8, 9, 1],
          ![6, -2, 12, 2], ![7, -8, 10, 1], ![8, -16, 2, 1], ![3, -2, 13, 1],
          ![7, -9, 10, 1], ![16, -8, 8, 2], ![12, -2, 12, 1], ![0, 0, 0, 11],
          ![6, 4, 14, 2], ![18, -3, 9, 3], ![7, -12, 9, 1], ![1, 2, 15, 1],
          ![5, -8, 12, 1], ![6, -2, 14, 2], ![8, -14, 8, 1], ![6, -4, 14, 1],
          ![0, 0, 0, 12], ![8, -7, 13, 1], ![21, -8, 9, 1], ![12, -2, 14, 1],
          ![7, -13, 10, 1], ![10, -12, 10, 2], ![13, -14, 9, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 197. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![7, -4, 15, 1], ![20, -16, 4, 2], ![7, -14, 10, 1], ![0, 0, 0, 13], ![9, -18, 3, 3],
          ![7, -12, 12, 1], ![12, -8, 12, 4], ![14, -22, -2, 1], ![12, -12, 12, 1],
          ![6, -12, 12, 2], ![8, -13, 12, 1], ![15, 0, 15, 3], ![7, -2, 17, 1],
          ![13, -13, 12, 1], ![0, 0, 0, 14], ![15, -6, 15, 1], ![7, -4, 17, 1],
          ![16, -12, 12, 2], ![3, -2, 18, 1], ![13, 4, 17, 1], ![3, -6, 17, 1],
          ![1, 1, 19, 1], ![6, 6, 18, 6], ![11, -14, 13, 1], ![6, -4, 18, 1],
          ![24, -4, 12, 4], ![11, -13, 14, 1], ![5, -8, 17, 1], ![5, -2, 19, 1],
          ![9, -3, 18, 3], ![10, -4, 18, 2], ![14, -2, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 197. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![3, -4, 19, 1], ![0, 0, 20, 2], ![8, -7, 18, 1], ![20, -12, 14, 1],
          ![16, -14, 14, 1], ![17, -17, 12, 1], ![0, 0, 0, 16], ![18, -14, 14, 1],
          ![24, -12, 12, 3], ![10, -12, 16, 2], ![5, -7, 19, 1], ![18, -4, 18, 1],
          ![18, -18, 12, 1], ![5, -5, 20, 1], ![10, -16, 14, 2], ![9, 6, 21, 3],
          ![2, 8, 22, 1], ![-14, 28, 14, 2], ![6, -9, 19, 1], ![0, 0, 0, 17],
          ![10, -6, 20, 1], ![7, 7, 21, 7], ![26, -4, 16, 2], ![7, -14, 17, 1],
          ![6, -8, 20, 1], ![12, -24, 4, 4], ![9, -3, 21, 3], ![14, -12, 18, 1],
          ![25, -22, 9, 1], ![1, 1, 23, 1], ![28, -4, 16, 2], ![17, -14, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 197. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![7, -12, 19, 1], ![0, 0, 0, 18], ![11, -14, 18, 1], ![16, -8, 20, 1],
          ![3, -2, 23, 1], ![6, -11, 20, 1], ![20, 0, 20, 4], ![8, -6, 22, 1],
          ![25, -16, 15, 1], ![14, -14, 18, 2], ![7, -7, 22, 1], ![31, -16, 13, 1],
          ![15, -18, 15, 3], ![5, -8, 22, 1], ![26, -8, 18, 2], ![2, -2, 24, 1],
          ![0, 0, 0, 19], ![12, -12, 20, 2], ![7, -9, 22, 1], ![30, -24, 6, 3],
          ![23, -22, 13, 1], ![7, -14, 20, 1], ![20, -10, 20, 2], ![12, -14, 20, 1],
          ![8, -4, 24, 1], ![8, 8, 24, 8], ![18, -17, 18, 1], ![-2, 4, 26, 1],
          ![15, -6, 23, 1], ![6, -9, 23, 1], ![18, -12, 18, 6], ![23, -18, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 197. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -28, 9, 1], ![22, -16, 18, 2], ![11, -16, 20, 1], ![12, -12, 22, 1],
          ![11, -18, 19, 1], ![9, -18, 18, 3], ![12, -4, 24, 4], ![22, -14, 20, 1],
          ![15, 0, 25, 1], ![14, -16, 20, 2], ![8, -9, 24, 1], ![17, -24, 15, 1],
          ![3, 2, 27, 1], ![2, 1, 27, 1], ![16, -32, 4, 2], ![12, -18, 20, 1],
          ![0, 0, 0, 21], ![6, -4, 26, 2], ![17, -8, 24, 1], ![17, -4, 25, 1],
          ![15, -6, 25, 1], ![3, -6, 26, 1], ![14, -18, 20, 2], ![24, -18, 18, 3],
          ![8, -16, 22, 1], ![32, -16, 16, 4], ![13, -16, 22, 1], ![12, -12, 24, 1],
          ![22, -18, 20, 1], ![13, -6, 26, 1], ![24, -4, 24, 2], ![21, -26, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 197. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -16, 22, 1], ![0, 0, 0, 22], ![9, 9, 27, 9], ![23, -12, 23, 1],
          ![8, -14, 24, 1], ![11, -14, 24, 1], ![12, 8, 28, 4], ![21, -14, 23, 1],
          ![15, -16, 23, 1], ![36, -6, 18, 6], ![10, -7, 27, 1], ![5, -8, 27, 1],
          ![18, -18, 22, 1], ![8, -11, 26, 1], ![14, -24, 18, 2], ![20, -18, 22, 1],
          ![21, -28, 15, 1], ![2, 4, 30, 2], ![16, -13, 25, 1], ![0, 0, 0, 23],
          ![15, -6, 27, 3], ![11, -6, 28, 1], ![10, -16, 24, 2], ![21, -14, 21, 7],
          ![21, -24, 19, 1], ![12, -4, 28, 4], ![13, -19, 23, 1], ![0, 0, 30, 3],
          ![20, -26, 18, 1], ![17, -17, 24, 1], ![16, -28, 16, 2], ![12, -18, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 197. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![7, -12, 27, 1], ![12, -8, 28, 2], ![20, -17, 24, 1], ![31, -28, 15, 1],
          ![12, -22, 22, 1], ![15, -22, 22, 1], ![0, 0, 0, 24], ![20, -6, 28, 1],
          ![7, -8, 29, 1], ![16, -14, 26, 2], ![10, -11, 28, 1], ![8, -16, 26, 1],
          ![7, -14, 27, 1], ![15, -18, 24, 3], ![42, -16, 18, 2], ![16, -26, 20, 1],
          ![13, 4, 31, 1], ![24, -4, 28, 2], ![13, -12, 28, 1], ![14, -12, 28, 1],
          ![17, -14, 27, 1], ![18, -29, 18, 1], ![14, -26, 20, 2], ![21, -18, 25, 1],
          ![15, -24, 21, 3], ![20, -24, 20, 4], ![11, -8, 30, 1], ![13, -16, 27, 1],
          ![3, -6, 31, 1], ![13, -14, 28, 1], ![26, -28, 18, 2], ![-21, 42, 21, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 197. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![5, 4, 33, 1], ![14, -8, 30, 2], ![17, -28, 20, 1], ![15, -12, 29, 1],
          ![20, -22, 24, 1], ![12, -13, 29, 1], ![40, -32, 8, 4], ![22, -22, 24, 1],
          ![10, -16, 28, 1], ![14, -28, 20, 2], ![39, -6, 24, 3], ![23, -24, 23, 1],
          ![13, -14, 29, 1], ![15, -11, 30, 1], ![0, 0, 0, 26], ![6, 6, 34, 1],
          ![16, -24, 24, 1], ![18, -36, 6, 6], ![42, -7, 21, 7], ![20, -16, 28, 1],
          ![15, -26, 23, 1], ![16, -23, 25, 1], ![14, -24, 24, 2], ![23, -18, 27, 1],
          ![10, -8, 32, 1], ![24, -16, 24, 8], ![13, -11, 31, 1], ![18, -28, 22, 1],
          ![42, -6, 24, 3], ![14, -27, 23, 1], ![28, -44, -4, 2], ![25, -26, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 197. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -12, 29, 1], ![24, -24, 24, 2], ![11, 11, 33, 11], ![0, 0, 0, 27],
          ![30, -38, 12, 1], ![22, -13, 30, 1], ![12, -24, 24, 4], ![15, -6, 33, 1],
          ![5, 0, 35, 1], ![16, -26, 24, 2], ![15, -16, 30, 1], ![16, -16, 30, 1],
          ![11, 2, 35, 1], ![11, -19, 29, 1], ![30, 0, 30, 6], ![15, -26, 25, 1],
          ![21, -4, 33, 1], ![14, -4, 34, 2], ![8, -13, 32, 1], ![16, -4, 34, 1],
          ![21, -26, 25, 1], ![21, -21, 27, 3], ![26, -26, 24, 2], ![14, -22, 28, 1],
          ![13, -16, 31, 1], ![0, 0, 0, 28], ![17, -18, 30, 1], ![17, -24, 27, 1],
          ![27, -22, 27, 1], ![12, -19, 30, 1], ![30, -12, 30, 2], ![18, -26, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 197. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, -12, 27, 3], ![14, -8, 34, 2], ![23, -22, 28, 1], ![17, -28, 25, 1],
          ![24, -22, 28, 1], ![23, -26, 26, 1], ![32, -24, 24, 4], ![18, -18, 30, 3],
          ![7, -8, 35, 1], ![6, -4, 36, 2], ![18, -9, 34, 1], ![18, -24, 28, 1],
          ![13, -26, 27, 1], ![11, -21, 30, 1], ![26, 8, 34, 2], ![28, -26, 26, 1],
          ![0, 0, 0, 29], ![6, -12, 34, 2], ![30, -15, 30, 3], ![23, -12, 33, 1],
          ![23, -26, 27, 1], ![11, -13, 34, 1], ![2, 2, 38, 2], ![15, -30, 25, 1],
          ![13, -24, 29, 1], ![12, 12, 36, 12], ![10, -11, 35, 1], ![15, -16, 33, 1],
          ![16, -26, 28, 1], ![13, -14, 34, 1], ![22, -28, 26, 2], ![20, -26, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 197. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -28, 27, 1], ![12, -8, 36, 2], ![17, -19, 32, 1], ![30, -36, 20, 1],
          ![27, -18, 27, 9], ![7, -13, 35, 1], ![48, -8, 24, 8], ![1, 2, 39, 1],
          ![12, -24, 30, 1], ![22, -26, 28, 2], ![17, -24, 30, 1], ![33, -24, 27, 3],
          ![7, -14, 35, 1], ![31, -23, 29, 1], ![10, -16, 34, 2], ![14, -2, 38, 1],
          ![22, -24, 30, 1], ![10, -4, 38, 2], ![15, -25, 30, 1], ![32, -32, 24, 1],
          ![21, -42, 7, 7], ![15, -27, 29, 1], ![18, -6, 36, 6], ![12, -22, 32, 1],
          ![40, -16, 30, 1], ![20, -8, 36, 4], ![17, -22, 32, 1], ![11, -16, 35, 1],
          ![16, -26, 30, 1], ![21, -24, 30, 3], ![28, -4, 36, 2], ![20, -26, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 197. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 31], ![6, -8, 38, 2], ![16, -21, 33, 1], ![7, -12, 37, 1],
          ![17, -34, 25, 1], ![31, -34, 24, 1], ![0, 0, 40, 4], ![12, 2, 40, 1],
          ![24, -48, 6, 3], ![16, -14, 36, 2], ![8, -13, 37, 1], ![17, -32, 27, 1],
          ![13, -26, 31, 1], ![13, -13, 37, 1], ![40, -24, 28, 2], ![9, -6, 39, 3],
          ![16, -28, 30, 1], ![32, -28, 28, 2], ![11, -11, 38, 1], ![39, -12, 33, 1],
          ![23, -26, 31, 1], ![13, 13, 39, 13], ![34, -34, 24, 2], ![35, -46, 13, 1],
          ![12, -4, 40, 1], ![0, 0, 0, 32], ![21, -27, 30, 3], ![35, 0, 35, 7],
          ![28, -2, 38, 1], ![13, -26, 32, 1], ![36, -28, 28, 2], ![18, -26, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 197. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -32, 28, 1], ![48, -24, 24, 6], ![35, -26, 30, 1], ![43, -28, 27, 1],
          ![8, -14, 38, 1], ![15, -21, 35, 1], ![20, -24, 32, 4], ![20, -30, 30, 1],
          ![21, -8, 39, 1], ![10, -14, 38, 2], ![25, -22, 34, 1], ![17, -32, 29, 1],
          ![36, -6, 36, 3], ![13, -24, 34, 1], ![36, -8, 36, 2], ![15, -26, 33, 1],
          ![18, -24, 34, 1], ![36, -36, 24, 2], ![15, -28, 32, 1], ![0, 0, 0, 33],
          ![21, -26, 33, 1], ![23, -34, 28, 1], ![10, -10, 40, 2], ![30, -30, 30, 1],
          ![16, -16, 38, 1], ![20, -32, 28, 4], ![7, -4, 42, 1], ![27, -8, 39, 1],
          ![28, -34, 28, 1], ![17, -29, 32, 1], ![18, 12, 42, 6], ![23, -18, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 197. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -4, 42, 1], ![4, 16, 44, 2], ![18, -31, 31, 1], ![6, 12, 44, 1],
          ![21, -34, 29, 1], ![54, -9, 27, 9], ![-28, 56, 28, 4], ![21, -14, 39, 1],
          ![35, -32, 29, 1], ![12, -18, 38, 2], ![13, -21, 37, 1], ![20, -36, 28, 1],
          ![23, -14, 39, 1], ![17, -13, 40, 1], ![0, 0, 0, 34], ![36, -34, 28, 1],
          ![21, -36, 27, 3], ![20, -12, 40, 2], ![15, -17, 39, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 197. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Witnesses :
    Fin 15 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block014Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197_checked :
    ∀ b : Fin 15,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Block014_checked

/-- The checked finite certificate for representative 197. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative197_checked

/-- Escalation code for representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 3, 8)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![-1, 2, 3, 1], ![0, 0, 0, 3], ![2, -2, 3, 1],
          ![5, -2, 3, 1], ![0, 0, 0, 4], ![1, -1, 5, 1], ![6, -6, 1, 1], ![-2, 4, 6, 2],
          ![1, -1, 6, 1], ![2, -4, 5, 1], ![7, -3, 5, 1], ![7, -4, 5, 1], ![0, 0, 0, 6],
          ![4, -2, 7, 1], ![2, -3, 7, 1], ![4, -4, 6, 2], ![4, -1, 8, 1], ![0, 0, 0, 7],
          ![4, -5, 7, 1], ![-3, 6, 9, 3], ![10, -4, 6, 2], ![9, -5, 7, 1], ![7, -9, 5, 1],
          ![0, 0, 0, 8], ![1, -1, 10, 1], ![9, -7, 7, 1], ![6, -8, 7, 1], ![2, -3, 10, 1],
          ![2, -2, 10, 2], ![2, -4, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 9], ![12, -12, 2, 2], ![5, -5, 10, 1], ![17, -11, 3, 1], ![14, -6, 8, 1],
          ![11, -10, 7, 1], ![-4, 8, 12, 4], ![6, -6, 9, 3], ![6, -5, 11, 1],
          ![2, -2, 12, 2], ![5, -6, 11, 1], ![2, -1, 13, 1], ![4, -1, 13, 1],
          ![4, -5, 12, 1], ![4, -8, 10, 2], ![4, -3, 13, 1], ![0, 0, 0, 11],
          ![14, -6, 10, 2], ![15, -6, 9, 3], ![10, -10, 10, 1], ![5, -5, 13, 1],
          ![6, -11, 10, 1], ![14, -8, 10, 2], ![6, -10, 11, 1], ![10, -5, 13, 1],
          ![0, 0, 0, 12], ![11, -10, 11, 1], ![6, -11, 11, 1], ![20, -15, 5, 1],
          ![10, -15, 8, 1], ![8, -4, 14, 2], ![2, -4, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![4, 0, 16, 1], ![4, -6, 14, 2], ![5, -1, 16, 1], ![0, 0, 0, 13], ![3, -3, 15, 3],
          ![5, -6, 15, 1], ![8, -8, 12, 4], ![12, -4, 15, 1], ![4, 0, 17, 1],
          ![8, -2, 16, 2], ![4, -5, 16, 1], ![18, -18, 3, 3], ![6, -8, 15, 1],
          ![7, -12, 13, 1], ![0, 0, 0, 14], ![11, -15, 11, 1], ![7, -9, 15, 1],
          ![8, -10, 14, 2], ![11, -6, 16, 1], ![6, -5, 17, 1], ![12, -9, 15, 1],
          ![9, -15, 12, 1], ![-6, 12, 18, 6], ![16, -8, 15, 1], ![6, -11, 15, 1],
          ![20, -8, 12, 4], ![9, -13, 14, 1], ![9, -7, 17, 1], ![6, -10, 16, 1],
          ![3, -3, 18, 3], ![18, -10, 14, 2], ![4, -3, 19, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -7, 17, 1], ![14, -18, 10, 2], ![5, -7, 18, 1], ![11, -13, 15, 1],
          ![12, -13, 15, 1], ![7, -12, 16, 1], ![0, 0, 0, 16], ![12, -18, 12, 1],
          ![6, -12, 15, 3], ![2, -2, 20, 2], ![6, -3, 20, 1], ![2, -4, 20, 1],
          ![19, -7, 17, 1], ![7, -4, 20, 1], ![18, -14, 14, 2], ![21, -9, 15, 3],
          ![10, -10, 18, 1], ![12, -16, 14, 2], ![5, -6, 20, 1], ![0, 0, 0, 17],
          ![22, -18, 12, 1], ![-7, 14, 21, 7], ![4, -6, 20, 2], ![16, -16, 15, 1],
          ![14, -18, 14, 1], ![4, -4, 20, 4], ![21, -12, 15, 3], ![10, -16, 16, 1],
          ![9, -5, 21, 1], ![9, -13, 18, 1], ![4, -8, 20, 2], ![11, -15, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![5, -7, 21, 1], ![0, 0, 0, 18], ![5, -10, 20, 1], ![10, -7, 21, 1],
          ![10, -10, 20, 1], ![23, -12, 17, 1], ![24, -24, 4, 4], ![9, -13, 19, 1],
          ![19, -21, 13, 1], ![10, -10, 20, 2], ![15, -10, 20, 1], ![14, -13, 19, 1],
          ![12, -6, 21, 3], ![9, -7, 22, 1], ![34, -22, 6, 2], ![6, -8, 22, 1],
          ![0, 0, 0, 19], ![28, -12, 16, 2], ![13, -7, 22, 1], ![6, -9, 21, 3],
          ![11, -11, 21, 1], ![12, -17, 18, 1], ![22, -20, 14, 2], ![7, -7, 23, 1],
          ![6, -10, 22, 1], ![-8, 16, 24, 8], ![17, -17, 18, 1], ![15, -5, 23, 1],
          ![12, -7, 23, 1], ![10, -15, 20, 1], ![12, -12, 18, 6], ![24, -13, 19, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -20, 17, 1], ![12, -10, 22, 2], ![21, -13, 20, 1], ![10, -16, 20, 1],
          ![12, -22, 16, 1], ![12, -3, 24, 3], ![4, -4, 24, 4], ![14, -18, 19, 1],
          ![9, -15, 21, 1], ![10, -12, 22, 2], ![12, -13, 22, 1], ![14, -15, 21, 1],
          ![12, -11, 23, 1], ![19, -18, 19, 1], ![4, -2, 26, 2], ![10, -12, 23, 1],
          ![0, 0, 0, 21], ![8, -2, 26, 2], ![15, -16, 21, 1], ![6, -8, 25, 1],
          ![9, -13, 23, 1], ![17, -18, 20, 1], ![8, -10, 24, 2], ![12, -15, 21, 3],
          ![7, -9, 25, 1], ![8, -16, 20, 4], ![25, -16, 20, 1], ![10, -6, 26, 1],
          ![12, -9, 25, 1], ![16, -25, 16, 1], ![8, -6, 26, 2], ![20, -17, 21, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -15, 23, 1], ![0, 0, 0, 22], ![-9, 18, 27, 9], ![10, -11, 25, 1],
          ![11, -11, 25, 1], ![15, -26, 16, 1], ![28, -12, 20, 4], ![12, -16, 23, 1],
          ![12, -18, 22, 1], ![30, -12, 18, 6], ![11, -20, 21, 1], ![14, -20, 21, 1],
          ![20, -15, 23, 1], ![20, -21, 20, 1], ![20, -20, 20, 2], ![12, -13, 25, 1],
          ![15, -17, 23, 1], ![10, -10, 26, 2], ![29, -25, 16, 1], ![0, 0, 0, 23],
          ![27, -15, 21, 3], ![9, -6, 28, 1], ![12, -22, 20, 2], ![14, -14, 21, 7],
          ![14, -27, 17, 1], ![28, -16, 20, 4], ![11, -10, 27, 1], ![21, -27, 15, 3],
          ![14, -6, 28, 1], ![9, -8, 28, 1], ![12, -20, 22, 2], ![23, -27, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -16, 25, 1], ![20, -10, 26, 2], ![21, -11, 26, 1], ![14, -8, 28, 1],
          ![20, -12, 26, 1], ![5, -10, 28, 1], ![0, 0, 0, 24], ![10, -10, 28, 1],
          ![7, -13, 27, 1], ![22, -20, 22, 2], ![14, -15, 26, 1], ![14, -21, 23, 1],
          ![14, -28, 18, 1], ![3, -3, 30, 3], ![12, -22, 22, 2], ![16, -13, 27, 1],
          ![19, -21, 23, 1], ![40, -30, 10, 2], ![7, -2, 31, 1], ![12, -12, 28, 1],
          ![16, -25, 21, 1], ![12, -17, 26, 1], ![20, -30, 16, 2], ![14, -28, 19, 1],
          ![27, -21, 21, 3], ![16, -8, 28, 4], ![17, -17, 26, 1], ![14, -23, 23, 1],
          ![22, -22, 23, 1], ![26, -31, 16, 1], ![4, -8, 30, 2], ![18, -24, 21, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -26, 21, 1], ![8, 0, 32, 2], ![12, -9, 30, 1], ![5, -7, 31, 1],
          ![13, -17, 27, 1], ![21, -25, 22, 1], ![8, -12, 28, 4], ![16, -21, 25, 1],
          ![22, -28, 20, 1], ![10, -2, 32, 2], ![6, -9, 30, 3], ![12, -16, 28, 1],
          ![14, -20, 26, 1], ![17, -29, 20, 1], ![0, 0, 0, 26], ![30, -22, 23, 1],
          ![25, -27, 21, 1], ![6, -6, 30, 6], ![35, -14, 21, 7], ![23, -17, 27, 1],
          ![27, -27, 21, 1], ![16, -21, 26, 1], ![10, -12, 30, 2], ![16, -23, 25, 1],
          ![6, -11, 31, 1], ![16, -16, 24, 8], ![20, -21, 26, 1], ![12, -22, 26, 1],
          ![6, -12, 30, 3], ![17, -13, 30, 1], ![24, -8, 30, 2], ![10, -12, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -27, 23, 1], ![8, 0, 34, 2], ![-11, 22, 33, 11], ![0, 0, 0, 27],
          ![7, -7, 33, 1], ![11, -10, 32, 1], ![16, -4, 32, 4], ![26, -28, 22, 1],
          ![10, -20, 28, 1], ![8, -10, 32, 2], ![13, -22, 27, 1], ![21, -11, 31, 1],
          ![20, -25, 25, 1], ![29, -16, 28, 1], ![36, -36, 6, 6], ![20, -31, 21, 1],
          ![20, -20, 28, 1], ![12, -16, 30, 2], ![13, -12, 32, 1], ![14, -12, 32, 1],
          ![16, -23, 27, 1], ![15, -15, 30, 3], ![14, -24, 26, 2], ![16, -15, 31, 1],
          ![12, -18, 30, 1], ![0, 0, 0, 28], ![15, -22, 28, 1], ![16, -18, 30, 1],
          ![12, -11, 33, 1], ![17, -13, 32, 1], ![22, -30, 22, 2], ![20, -22, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![51, -33, 9, 3], ![14, -18, 30, 2], ![9, -15, 32, 1], ![15, -17, 31, 1],
          ![20, -16, 31, 1], ![14, -15, 32, 1], ![16, -20, 28, 4], ![42, -18, 24, 3],
          ![19, -25, 27, 1], ![22, -12, 32, 2], ![17, -27, 26, 1], ![22, -31, 23, 1],
          ![30, -12, 31, 1], ![27, -22, 28, 1], ![12, -10, 34, 2], ![20, -20, 30, 1],
          ![0, 0, 0, 29], ![24, -18, 30, 2], ![33, -30, 21, 3], ![10, -15, 33, 1],
          ![12, -9, 35, 1], ![5, -10, 35, 1], ![18, -30, 24, 2], ![15, -15, 33, 1],
          ![14, -27, 27, 1], ![-12, 24, 36, 12], ![9, -16, 33, 1], ![12, -16, 33, 1],
          ![16, -18, 32, 1], ![17, -18, 32, 1], ![32, -16, 30, 2], ![23, -27, 27, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -21, 31, 1], ![12, -22, 30, 2], ![27, -12, 33, 1], ![34, -31, 23, 1],
          ![18, -18, 27, 9], ![17, -7, 36, 1], ![40, -16, 24, 8], ![17, -17, 33, 1],
          ![7, -13, 35, 1], ![18, -26, 28, 2], ![15, -22, 31, 1], ![18, -15, 33, 3],
          ![20, -17, 33, 1], ![6, -11, 36, 1], ![18, -14, 34, 2], ![20, -22, 31, 1],
          ![22, -17, 33, 1], ![12, -20, 32, 2], ![21, -20, 32, 1], ![26, -21, 31, 1],
          ![7, -7, 35, 7], ![21, -31, 26, 1], ![6, -6, 36, 6], ![16, -30, 27, 1],
          ![24, -20, 32, 1], ![36, -20, 28, 4], ![13, -22, 32, 1], ![24, -18, 33, 1],
          ![21, -33, 25, 1], ![15, -18, 33, 3], ![8, -6, 38, 2], ![20, -32, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 31], ![26, -14, 34, 2], ![24, -37, 22, 1], ![14, -21, 33, 1],
          ![24, -36, 23, 1], ![17, -23, 32, 1], ![28, -36, 20, 4], ![24, -22, 32, 1],
          ![6, -3, 39, 3], ![10, -14, 36, 2], ![21, -23, 32, 1], ![12, -22, 33, 1],
          ![32, -22, 31, 1], ![11, -18, 35, 1], ![22, -26, 30, 2], ![12, -3, 39, 3],
          ![10, -16, 36, 1], ![24, -26, 30, 2], ![17, -18, 35, 1], ![26, -25, 31, 1],
          ![16, -13, 37, 1], ![-13, 26, 39, 13], ![14, -24, 32, 2], ![22, -28, 30, 1],
          ![27, -21, 33, 1], ![0, 0, 0, 32], ![12, -15, 36, 3], ![42, -42, 7, 7],
          ![11, -15, 37, 1], ![17, -29, 30, 1], ![24, -36, 24, 2], ![36, -43, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -32, 28, 1], ![12, -24, 30, 6], ![20, -17, 36, 1], ![25, -27, 31, 1],
          ![26, -18, 35, 1], ![17, -4, 40, 1], ![4, -4, 40, 4], ![27, -27, 31, 1],
          ![15, -25, 33, 1], ![12, -6, 40, 2], ![14, -27, 32, 1], ![26, -13, 37, 1],
          ![12, -9, 39, 3], ![24, -33, 28, 1], ![4, -8, 40, 2], ![21, -21, 35, 1],
          ![31, -45, 17, 1], ![38, -14, 34, 2], ![12, -9, 40, 1], ![0, 0, 0, 33],
          ![9, -13, 39, 1], ![17, -28, 32, 1], ![14, -8, 40, 2], ![12, -16, 38, 1],
          ![22, -26, 33, 1], ![36, -28, 28, 4], ![19, -30, 31, 1], ![17, -23, 35, 1],
          ![15, -27, 33, 1], ![29, -27, 32, 1], ![42, -18, 30, 6], ![20, -27, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -23, 35, 1], ![20, -20, 36, 2], ![21, -21, 36, 1], ![2, -1, 43, 1],
          ![16, -31, 31, 1], ![45, -18, 27, 9], ![24, -32, 28, 4], ![31, -15, 37, 1],
          ![14, -18, 38, 1], ![10, -12, 40, 2], ![19, -20, 37, 1], ![25, -31, 31, 1],
          ![22, -22, 36, 1], ![21, -30, 32, 1], ![0, 0, 0, 34], ![22, -42, 23, 1],
          ![30, -30, 30, 3], ![44, -36, 24, 2], ![25, -22, 36, 1], ![24, -20, 37, 1],
          ![26, -30, 32, 1], ![7, -12, 41, 1], ![-14, 28, 42, 14], ![15, -15, 39, 3],
          ![22, -34, 30, 1], ![8, -12, 40, 4], ![9, -18, 39, 1], ![36, -28, 32, 1],
          ![14, -18, 39, 1], ![25, -37, 28, 1], ![32, -32, 30, 2], ![12, -23, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![5, -7, 43, 1], ![28, -36, 28, 2], ![18, -33, 30, 3], ![16, -16, 40, 1],
          ![26, -26, 35, 1], ![21, -25, 36, 1], ![8, -8, 40, 8], ![34, -30, 32, 1],
          ![17, -31, 33, 1], ![42, -24, 30, 6], ![15, -26, 36, 1], ![9, -15, 41, 1],
          ![16, -28, 35, 1], ![17, -33, 32, 1], ![20, -32, 32, 2], ![12, -18, 40, 1],
          ![20, -22, 38, 1], ![18, -10, 42, 2], ![5, -10, 43, 1], ![14, -25, 37, 1],
          ![18, -30, 33, 3], ![17, -27, 36, 1], ![18, -26, 36, 2], ![17, -29, 35, 1],
          ![16, -16, 41, 1], ![8, -16, 40, 4], ![22, -27, 36, 1], ![30, -15, 39, 3],
          ![12, -17, 41, 1], ![7, -7, 42, 7], ![22, -30, 34, 2], ![12, -3, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -20, 40, 1], ![10, -14, 42, 2], ![15, -30, 35, 1], ![27, -29, 35, 1],
          ![20, -30, 35, 1], ![32, -21, 38, 1], ![0, 0, 0, 36], ![9, -13, 43, 1],
          ![14, -27, 37, 1], ![10, -20, 40, 2], ![25, -30, 35, 1], ![14, -13, 43, 1],
          ![19, -23, 39, 1], ![33, -30, 33, 3], ![20, -14, 42, 2], ![20, -31, 35, 1],
          ![21, -31, 35, 1], ![20, -20, 40, 2], ![13, -17, 42, 1], ![16, -28, 37, 1],
          ![22, -22, 33, 11], ![11, -20, 41, 1], ![46, -24, 34, 2], ![31, -15, 41, 1],
          ![18, -33, 33, 3], ![48, -48, 8, 8], ![25, -21, 40, 1], ![24, -26, 38, 1],
          ![24, -30, 36, 1], ![17, -27, 38, 1], ![18, -26, 38, 2], ![60, -45, 15, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -21, 41, 1], ![38, -42, 26, 2], ![22, -27, 38, 1], ![0, 0, 0, 37],
          ![20, -40, 30, 1], ![22, -23, 40, 1], ![20, -20, 40, 4], ![14, -28, 38, 1],
          ![12, -22, 41, 1], ![30, -20, 40, 2], ![30, -45, 24, 3], ![39, -25, 37, 1],
          ![14, -20, 42, 1], ![17, -32, 36, 1], ![28, -26, 38, 2], ![24, -28, 38, 1],
          ![22, -32, 36, 1], ![24, -12, 42, 6], ![17, -34, 35, 1], ![26, -30, 37, 1],
          ![22, -34, 35, 1], ![20, -25, 40, 1], ![18, -14, 44, 2], ![24, -40, 31, 1],
          ![14, -28, 35, 7], ![68, -44, 12, 4], ![27, -34, 35, 1], ![14, -10, 46, 1],
          ![6, -12, 45, 3], ![25, -25, 40, 1], ![12, -16, 44, 2], ![20, -26, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -30, 38, 1], ![0, 0, 0, 38], ![19, -32, 37, 1], ![12, 0, 48, 3],
          ![24, -28, 39, 1], ![9, -18, 44, 1], ![56, -24, 32, 4], ![16, -25, 41, 1],
          ![35, -37, 33, 1], ![26, -14, 44, 2], ![17, -31, 38, 1], ![14, -21, 43, 1],
          ![21, -25, 41, 1], ![22, -31, 38, 1], ![12, -18, 42, 6], ![21, -33, 37, 1],
          ![22, -33, 37, 1], ![22, -22, 42, 2], ![17, -28, 40, 1], ![42, -36, 33, 1],
          ![12, -22, 43, 1], ![15, -3, 48, 3], ![24, -34, 36, 2], ![20, -32, 38, 1],
          ![34, -40, 32, 1], ![44, -40, 28, 4], ![9, -15, 46, 1], ![20, -40, 33, 1],
          ![15, -27, 41, 1], ![17, -29, 40, 1], ![14, -14, 46, 2], ![49, -21, 35, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 39], ![12, -20, 44, 2], ![21, -25, 42, 1], ![11, -13, 47, 1],
          ![12, -13, 47, 1], ![34, -31, 38, 1], ![-16, 32, 48, 16], ![9, -9, 45, 9],
          ![21, -35, 37, 1], ![34, -34, 36, 2], ![29, -42, 32, 1], ![30, -36, 36, 1],
          ![36, -33, 37, 1], ![20, -37, 36, 1], ![30, -10, 46, 2], ![29, -41, 33, 1],
          ![40, -30, 38, 1], ![24, -14, 46, 2], ![15, -18, 45, 3], ![15, -25, 43, 1],
          ![32, -38, 35, 1], ![14, -23, 44, 1], ![20, -30, 40, 2], ![20, -25, 43, 1],
          ![11, -21, 45, 1], ![24, -24, 36, 12], ![9, -13, 48, 1], ![36, -26, 41, 1],
          ![24, -33, 39, 1], ![26, -31, 40, 1], ![48, -26, 38, 2], ![20, -21, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -15, 47, 1], ![28, -40, 34, 2], ![35, -22, 43, 1], ![23, -37, 37, 1],
          ![36, -12, 45, 3], ![30, -31, 40, 1], ![24, -20, 44, 4], ![14, -20, 46, 1],
          ![26, -30, 41, 1], ![42, -26, 40, 2], ![10, -15, 48, 1], ![12, 0, 51, 3],
          ![12, -23, 45, 1], ![17, -33, 40, 1], ![20, -32, 40, 2], ![16, -18, 47, 1],
          ![22, -38, 37, 1], ![24, -44, 32, 2], ![16, -21, 46, 1], ![21, -23, 45, 1],
          ![14, -28, 43, 1], ![29, -45, 32, 1], ![24, -6, 48, 6], ![27, -27, 43, 1],
          ![20, -32, 41, 1], ![8, -8, 48, 8], ![49, -28, 35, 7], ![24, -30, 42, 1],
          ![22, -34, 40, 1], ![12, -15, 48, 3], ![28, -36, 38, 2], ![14, -20, 47, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 41], ![18, -30, 42, 2], ![27, -34, 40, 1], ![22, -22, 46, 1],
          ![32, -27, 43, 1], ![55, -22, 33, 11], ![20, -24, 44, 4], ![36, -48, 30, 1],
          ![54, -54, 9, 9], ![24, -26, 44, 2], ![9, -5, 52, 1], ![14, -28, 44, 1],
          ![32, -34, 40, 1], ![19, -28, 44, 1], ![28, -30, 42, 2], ![18, -24, 45, 3],
          ![20, -26, 45, 1], ![24, -22, 46, 2], ![13, -22, 47, 1], ![24, -28, 44, 1],
          ![22, -42, 36, 1], ![-17, 34, 51, 17], ![38, -36, 38, 2], ![11, -11, 51, 1],
          ![17, -31, 43, 1], ![8, -4, 52, 4], ![21, -36, 39, 3], ![22, -31, 43, 1],
          ![12, -23, 47, 1], ![23, -22, 47, 1], ![20, -24, 46, 2], ![24, -22, 47, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -36, 40, 1], ![0, 0, 0, 42], ![29, -38, 39, 1], ![16, -28, 45, 1],
          ![10, -16, 50, 1], ![31, -48, 32, 1], ![16, -4, 52, 4], ![22, -32, 43, 1],
          ![20, -26, 46, 1], ![30, -32, 42, 2], ![11, -10, 52, 1], ![20, -36, 41, 1],
          ![33, -45, 33, 3], ![17, -22, 48, 1], ![12, -16, 50, 2], ![17, -29, 45, 1],
          ![26, -36, 41, 1], ![18, -26, 46, 2], ![31, -50, 31, 1], ![21, -27, 45, 3],
          ![26, -38, 40, 1], ![14, -23, 48, 1], ![34, -36, 40, 2], ![21, -25, 47, 1],
          ![22, -43, 37, 1], ![16, -20, 48, 4], ![26, -35, 42, 1], ![27, -29, 45, 1],
          ![25, -37, 41, 1], ![25, -46, 35, 1], ![24, -30, 42, 6], ![31, -43, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -25, 47, 1], ![14, -18, 50, 2], ![35, -36, 41, 1], ![0, 0, 0, 43],
          ![39, -31, 43, 1], ![33, -18, 48, 3], ![16, -32, 40, 8], ![26, -26, 39, 13],
          ![14, -27, 47, 1], ![50, -32, 40, 2], ![34, -35, 42, 1], ![37, -43, 37, 1],
          ![20, -35, 43, 1], ![24, -33, 44, 1], ![20, -12, 52, 2], ![23, -27, 47, 1],
          ![18, -15, 51, 3], ![24, -18, 50, 2], ![24, -37, 42, 1], ![16, -30, 46, 1],
          ![16, -28, 47, 1], ![16, -21, 50, 1], ![32, -50, 32, 2], ![36, -27, 45, 3],
          ![30, -35, 43, 1], ![16, -12, 52, 4], ![20, -21, 50, 1], ![29, -27, 47, 1],
          ![28, -14, 49, 7], ![25, -41, 40, 1], ![40, -34, 42, 2], ![24, -26, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -12, 53, 1], ![20, -30, 46, 2], ![27, -45, 36, 3], ![22, -33, 45, 1],
          ![14, -20, 51, 1], ![27, -26, 48, 1], ![0, 0, 0, 44], ![20, -37, 43, 1],
          ![22, -37, 43, 1], ![-18, 36, 54, 18], ![17, -23, 50, 1], ![32, -38, 42, 1],
          ![16, -30, 47, 1], ![19, -30, 47, 1], ![20, -22, 50, 2], ![22, -32, 46, 1],
          ![22, -34, 45, 1], ![22, -22, 50, 2], ![9, -16, 53, 1], ![12, -16, 53, 1],
          ![48, -24, 45, 3], ![19, -38, 43, 1], ![30, -52, 32, 2], ![12, -22, 51, 1],
          ![36, -40, 41, 1], ![56, -24, 40, 8], ![17, -22, 51, 1], ![18, -33, 45, 3],
          ![20, -35, 45, 1], ![11, -20, 52, 1], ![24, -32, 46, 2], ![36, -33, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -35, 45, 1], ![24, -36, 44, 2], ![20, -25, 50, 1], ![14, -21, 49, 7],
          ![16, -6, 56, 1], ![15, -30, 48, 1], ![60, -24, 36, 12], ![20, -30, 48, 1],
          ![30, -35, 45, 1], ![22, -40, 42, 2], ![21, -36, 45, 1], ![32, -42, 41, 1],
          ![40, -37, 43, 1], ![27, -39, 42, 3], ![28, -40, 42, 2], ![24, -38, 44, 1],
          ![11, -13, 55, 1], ![40, -30, 46, 2], ![17, -31, 48, 1], ![42, -37, 43, 1],
          ![21, -33, 47, 1], ![21, -35, 46, 1], ![40, -42, 40, 2], ![30, -30, 48, 1],
          ![27, -21, 51, 3], ![40, -40, 40, 4], ![26, -35, 46, 1], ![19, -25, 51, 1],
          ![16, -10, 56, 1], ![23, -22, 52, 1], ![24, -26, 50, 2], ![18, -30, 48, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -32, 48, 1], ![30, -34, 46, 2], ![7, -12, 56, 1], ![14, -21, 53, 1],
          ![16, -26, 51, 1], ![25, -32, 48, 1], ![20, -20, 52, 4], ![20, -26, 51, 1],
          ![19, -21, 53, 1], ![58, -50, 32, 2], ![9, -9, 54, 9], ![34, -20, 52, 1],
          ![26, -28, 50, 1], ![17, -29, 50, 1], ![0, 0, 0, 46], ![15, -27, 51, 1],
          ![17, -27, 51, 1], ![54, -30, 42, 6], ![25, -42, 43, 1], ![26, -35, 47, 1],
          ![29, -45, 41, 1], ![35, -46, 40, 1], ![18, -12, 56, 2], ![30, -42, 43, 1],
          ![14, -23, 53, 1], ![24, -44, 40, 4], ![40, -25, 50, 1], ![20, -30, 50, 1],
          ![12, -9, 57, 3], ![24, -25, 52, 1], ![28, -28, 42, 14], ![16, -18, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![51, -33, 45, 1], ![28, -54, 34, 2], ![-19, 38, 57, 19], ![39, -21, 51, 3],
          ![24, -23, 53, 1], ![25, -40, 45, 1], ![56, -32, 40, 8], ![36, -28, 50, 1],
          ![11, -13, 57, 1], ![22, -20, 54, 2], ![14, -27, 52, 1], ![23, -37, 47, 1],
          ![24, -37, 47, 1], ![25, -31, 50, 1], ![42, -54, 30, 6], ![10, -20, 55, 1],
          ![29, -23, 53, 1], ![28, -12, 56, 2], ![21, -16, 56, 1], ![0, 0, 0, 47],
          ![16, -30, 51, 1], ![15, -21, 54, 3], ![18, -16, 56, 2], ![20, -20, 55, 1],
          ![24, -36, 48, 1], ![24, -40, 44, 4], ![21, -28, 52, 1], ![22, -28, 52, 1],
          ![26, -38, 47, 1], ![27, -38, 47, 1], ![46, -54, 34, 2], ![26, -40, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -39, 45, 3], ![20, -32, 50, 2], ![21, -33, 50, 1], ![21, -31, 51, 1],
          ![30, -52, 38, 1], ![28, -7, 56, 7], ![40, -20, 52, 4], ![36, -39, 45, 3],
          ![25, -31, 51, 1], ![42, -22, 52, 2], ![61, -40, 41, 1], ![22, -27, 53, 1],
          ![34, -40, 46, 1], ![25, -41, 46, 1], ![28, -16, 56, 2], ![16, -30, 52, 1],
          ![22, -34, 50, 1], ![40, -24, 52, 2], ![21, -36, 48, 3], ![26, -43, 45, 1],
          ![24, -38, 48, 1], ![21, -20, 56, 1], ![10, -20, 56, 2], ![11, -11, 55, 11],
          ![22, -23, 55, 1], ![0, 0, 0, 48], ![29, -38, 48, 1], ![22, -42, 46, 1],
          ![44, -21, 53, 1], ![20, -21, 56, 1], ![20, -20, 56, 2], ![35, -31, 51, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -34, 50, 1], ![14, -26, 54, 2], ![15, -22, 56, 1], ![42, -36, 48, 1],
          ![36, -54, 36, 3], ![39, -46, 43, 1], ![44, -40, 44, 4], ![20, -22, 56, 1],
          ![44, -60, 32, 1], ![28, -30, 52, 2], ![19, -32, 52, 1], ![18, -36, 45, 9],
          ![34, -30, 52, 1], ![23, -32, 52, 1], ![28, -42, 46, 2], ![26, -36, 50, 1],
          ![20, -40, 48, 1], ![28, -56, 36, 2], ![65, -26, 39, 13], ![14, -18, 58, 1],
          ![42, -48, 42, 1], ![23, -42, 47, 1], ![6, -6, 60, 6], ![19, -35, 51, 1],
          ![17, -31, 53, 1], ![24, -44, 44, 4], ![29, -42, 47, 1], ![22, -31, 53, 1],
          ![40, -32, 51, 1], ![18, -9, 60, 3], ![32, -26, 54, 2], ![26, -26, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 49], ![38, -42, 46, 2], ![35, -40, 48, 1], ![26, -46, 45, 1],
          ![36, -36, 50, 1], ![17, -32, 53, 1], ![80, -60, 20, 4], ![27, -43, 47, 1],
          ![6, -12, 60, 3], ![14, -4, 62, 2], ![32, -41, 48, 1], ![26, -38, 50, 1],
          ![31, -43, 47, 1], ![24, -25, 56, 1], ![24, -24, 56, 2], ![57, -21, 51, 3],
          ![21, -23, 57, 1], ![32, -50, 42, 2], ![27, -42, 48, 1], ![19, -33, 53, 1],
          ![20, -37, 51, 1], ![37, -41, 48, 1], ![24, -34, 52, 2], ![17, -29, 55, 1],
          ![37, -43, 47, 1], ![40, -60, 32, 4], ![21, -12, 60, 3], ![22, -29, 55, 1],
          ![26, -26, 56, 1], ![29, -35, 52, 1], ![28, -56, 38, 2], ![29, -33, 53, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -25, 57, 1], ![54, -42, 42, 6], ![35, -32, 53, 1], ![19, -25, 57, 1],
          ![32, -28, 55, 1], ![25, -27, 56, 1], ![32, -16, 56, 8], ![28, -35, 49, 7],
          ![29, -51, 43, 1], ![34, -34, 52, 2], ![40, -57, 38, 1], ![31, -45, 47, 1],
          ![63, -27, 45, 9], ![25, -47, 46, 1], ![28, -46, 46, 2], ![20, -35, 53, 1],
          ![34, -45, 47, 1], ![44, -44, 46, 2], ![24, -37, 52, 1], ![30, -30, 54, 3],
          ![36, -45, 47, 1], ![21, -41, 50, 1], ![52, -62, 32, 2], ![14, -12, 62, 1],
          ![66, -66, 11, 11], ![8, -16, 60, 4], ![36, -53, 42, 1], ![30, -35, 53, 1],
          ![32, -52, 43, 1], ![19, -36, 53, 1], ![36, -48, 42, 6], ![22, -38, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -36, 53, 1], ![40, -52, 42, 2], ![19, -30, 56, 1], ![20, -16, 61, 1],
          ![26, -40, 51, 1], ![15, -18, 60, 3], ![16, 0, 64, 4], ![24, -30, 56, 1],
          ![10, -1, 65, 1], ![24, -18, 60, 2], ![31, -38, 52, 1], ![29, -27, 57, 1],
          ![17, -33, 55, 1], ![9, -15, 62, 1], ![10, -14, 62, 2], ![25, -37, 53, 1],
          ![0, 0, 0, 51], ![26, -34, 54, 2], ![27, -46, 48, 1], ![26, -41, 51, 1],
          ![12, -12, 63, 1], ![22, -43, 50, 1], ![42, -50, 44, 2], ![66, -54, 36, 3],
          ![30, -41, 51, 1], ![16, -24, 56, 8], ![17, -34, 55, 1], ![30, -51, 45, 1],
          ![22, -34, 55, 1], ![21, -40, 52, 1], ![32, -42, 50, 2], ![32, -33, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -40, 52, 1], ![44, -56, 40, 2], ![-21, 42, 63, 21], ![16, -20, 61, 1],
          ![36, -41, 51, 1], ![27, -32, 56, 1], ![20, -4, 64, 4], ![30, -42, 51, 1],
          ![26, -30, 57, 1], ![12, -18, 60, 6], ![21, -23, 60, 1], ![30, -32, 56, 1],
          ![32, -34, 55, 1], ![41, -58, 40, 1], ![24, -32, 56, 2], ![40, -41, 51, 1],
          ![32, -32, 56, 1], ![28, -40, 52, 2], ![29, -15, 62, 1], ![24, -48, 48, 1],
          ![48, -48, 45, 3], ![29, -48, 48, 1], ![34, -58, 40, 2], ![20, -36, 55, 1],
          ![42, -37, 53, 1], ![0, 0, 0, 52], ![19, -32, 57, 1], ![42, -54, 42, 3],
          ![26, -36, 55, 1], ![23, -42, 52, 1], ![60, -44, 46, 2], ![46, -48, 47, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -22, 61, 1], ![50, -54, 42, 2], ![29, -42, 52, 1], ![15, -17, 63, 1],
          ![42, -42, 51, 1], ![39, -48, 48, 1], ![12, -12, 60, 12], ![17, -33, 57, 1],
          ![26, -46, 50, 1], ![70, -28, 42, 14], ![17, -31, 58, 1], ![30, -46, 50, 1],
          ![14, -18, 63, 1], ![63, -36, 45, 9], ![46, -34, 54, 2], ![29, -41, 53, 1],
          ![27, -33, 57, 1], ![54, -54, 42, 2], ![25, -26, 60, 1], ![26, -45, 51, 1],
          ![32, -41, 53, 1], ![21, -38, 55, 1], ![32, -42, 52, 2], ![52, -48, 47, 1],
          ![30, -48, 48, 3], ![20, -24, 60, 4], ![27, -38, 55, 1], ![11, -13, 65, 1],
          ![24, -18, 63, 1], ![49, -30, 56, 1], ![32, -46, 50, 2], ![27, -15, 63, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -28, 60, 1], ![12, -22, 62, 2], ![31, -36, 56, 1], ![0, 0, 0, 53],
          ![19, -35, 57, 1], ![34, -31, 58, 1], ![32, -32, 48, 16], ![24, -35, 57, 1],
          ![26, -25, 61, 1], ![40, -42, 52, 2], ![27, -39, 54, 3], ![26, -28, 60, 1],
          ![32, -32, 58, 1], ![17, -29, 60, 1], ![24, -44, 52, 2], ![32, -48, 50, 1],
          ![19, -21, 63, 1], ![12, -24, 60, 6], ![29, -45, 52, 1], ![17, -27, 61, 1],
          ![20, -40, 55, 1], ![45, -66, 36, 1], ![34, -26, 60, 2], ![44, -45, 51, 1],
          ![30, -47, 51, 1], ![48, -16, 60, 4], ![15, -30, 60, 1], ![40, -36, 56, 1],
          ![33, -45, 51, 3], ![36, -45, 52, 1], ![20, -24, 62, 2], ![35, -47, 51, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -21, 63, 1], ![34, -54, 46, 2], ![25, -30, 60, 1], ![15, -21, 63, 3],
          ![63, -35, 49, 7], ![32, -29, 60, 1], ![16, 0, 68, 4], ![34, -58, 44, 1],
          ![30, -27, 61, 1], ![-22, 44, 66, 22], ![21, -31, 60, 1], ![30, -41, 55, 1],
          ![25, -45, 53, 1], ![9, -15, 66, 1], ![0, 0, 0, 54], ![46, -38, 55, 1],
          ![30, -45, 53, 1], ![14, -14, 66, 2], ![21, -40, 56, 1], ![24, -40, 56, 1],
          ![24, -36, 58, 1], ![15, -30, 60, 3], ![22, -20, 64, 2], ![36, -41, 55, 1],
          ![35, -45, 53, 1], ![32, -8, 64, 8], ![34, -47, 52, 1], ![7, -13, 67, 1],
          ![44, -35, 57, 1], ![48, -17, 62, 1], ![52, -56, 44, 2], ![16, -28, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -21, 63, 3], ![20, -40, 56, 2], ![21, -41, 56, 1], ![26, -48, 52, 1],
          ![22, -28, 62, 1], ![21, -33, 60, 1], ![16, -20, 64, 4], ![30, -30, 60, 3],
          ![32, -48, 52, 1], ![26, -44, 54, 2], ![54, -51, 48, 1], ![49, -63, 35, 7],
          ![31, -43, 55, 1], ![31, -50, 51, 1], ![42, -22, 62, 2], ![27, -47, 53, 1],
          ![26, -31, 61, 1], ![40, -50, 50, 2], ![69, -36, 51, 3], ![26, -40, 57, 1],
          ![22, -34, 60, 1], ![17, -32, 61, 1], ![58, -32, 56, 2], ![44, -61, 43, 1],
          ![22, -32, 61, 1], ![72, -72, 12, 12], ![27, -34, 60, 1], ![42, -38, 57, 1],
          ![32, -42, 56, 1], ![9, -13, 68, 1], ![40, -62, 42, 2], ![14, -28, 63, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -48, 53, 1], ![40, -40, 56, 2], ![29, -48, 53, 1], ![26, -30, 62, 1],
          ![27, -39, 57, 3], ![25, -35, 60, 1], ![24, -32, 60, 4], ![25, -45, 55, 1],
          ![34, -48, 53, 1], ![26, -24, 64, 2], ![31, -50, 52, 1], ![57, -63, 39, 3],
          ![49, -37, 57, 1], ![30, -35, 60, 1], ![28, -24, 64, 2], ![20, -40, 58, 1],
          ![20, -36, 60, 1], ![32, -46, 54, 2], ![39, -48, 53, 1], ![35, -45, 55, 1],
          ![44, -57, 47, 1], ![21, -21, 66, 1], ![30, -30, 60, 6], ![30, -40, 58, 1],
          ![12, -22, 66, 1], ![28, -48, 52, 4], ![15, -30, 63, 1], ![30, -36, 60, 1],
          ![20, -30, 63, 1], ![45, -30, 60, 3], ![32, -30, 62, 2], ![20, -25, 65, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block039Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -28, 64, 1], ![24, -36, 60, 2], ![19, -28, 64, 1], ![26, -43, 57, 1],
          ![27, -43, 57, 1], ![24, -45, 56, 1], ![0, 0, 0, 56], ![25, -25, 65, 1],
          ![42, -39, 57, 3], ![30, -44, 56, 2], ![11, -11, 66, 11], ![22, -31, 63, 1],
          ![30, -30, 63, 1], ![29, -52, 52, 1], ![32, -36, 60, 2], ![36, -18, 63, 9],
          ![22, -42, 58, 1], ![24, -22, 66, 2], ![29, -28, 64, 1], ![30, -25, 65, 1],
          ![60, -40, 55, 1], ![-23, 46, 69, 23], ![34, -26, 64, 2], ![34, -34, 51, 17],
          ![29, -51, 53, 1], ![44, -60, 44, 4], ![27, -21, 66, 3], ![30, -36, 61, 1],
          ![26, -48, 55, 1], ![31, -36, 61, 1], ![40, -44, 56, 2], ![20, -37, 61, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block039_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 39
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block040Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -37, 61, 1], ![102, -66, 18, 6], ![21, -35, 62, 1], ![34, -31, 63, 1],
          ![13, -13, 65, 13], ![29, -43, 58, 1], ![28, -36, 60, 4], ![29, -45, 57, 1],
          ![17, -23, 67, 1], ![18, -30, 64, 2], ![27, -52, 53, 1], ![30, -52, 53, 1],
          ![18, -24, 66, 3], ![7, -7, 70, 7], ![30, -34, 62, 2], ![17, -29, 65, 1],
          ![42, -63, 45, 1], ![40, -32, 62, 2], ![29, -25, 66, 1], ![0, 0, 0, 57],
          ![39, -55, 51, 1], ![41, -38, 60, 1], ![28, -30, 64, 2], ![50, -40, 58, 1],
          ![41, -55, 51, 1], ![32, -40, 56, 8], ![41, -36, 61, 1], ![27, -29, 65, 1],
          ![12, -22, 68, 1], ![15, -22, 68, 1], ![84, -36, 48, 6], ![16, -25, 67, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block040_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 40
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block041Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -26, 66, 1], ![38, -50, 54, 2], ![24, -37, 62, 1], ![49, -51, 53, 1],
          ![21, -25, 67, 1], ![39, -21, 66, 3], ![44, -24, 64, 4], ![24, -47, 57, 1],
          ![36, -28, 65, 1], ![34, -54, 52, 2], ![24, -33, 64, 1], ![42, -37, 61, 1],
          ![20, -31, 65, 1], ![45, -47, 56, 1], ![44, -62, 46, 2], ![52, -51, 53, 1],
          ![18, -27, 63, 9], ![60, -24, 62, 2], ![29, -33, 64, 1], ![26, -38, 62, 1],
          ![24, -36, 63, 1], ![29, -40, 61, 1], ![54, -44, 56, 2], ![33, -33, 63, 3],
          ![14, -27, 67, 1], ![24, -20, 68, 4], ![27, -48, 57, 1], ![32, -46, 58, 1],
          ![36, -51, 55, 1], ![31, -48, 57, 1], ![40, -40, 60, 2], ![21, -41, 61, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block041_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 41
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block042Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![42, -57, 51, 1], ![0, 0, 0, 58], ![36, -51, 54, 3], ![36, -40, 61, 1],
          ![25, -37, 63, 1], ![20, -25, 68, 1], ![48, -36, 60, 4], ![17, -33, 65, 1],
          ![63, -49, 49, 7], ![66, -60, 42, 6], ![30, -47, 58, 1], ![30, -37, 63, 1],
          ![36, -31, 65, 1], ![25, -25, 68, 1], ![20, -30, 66, 2], ![32, -37, 63, 1],
          ![22, -42, 61, 1], ![24, -18, 70, 2], ![26, -51, 56, 1], ![42, -48, 57, 1],
          ![21, -21, 69, 3], ![26, -31, 66, 1], ![10, -20, 70, 2], ![24, -26, 68, 1],
          ![22, -34, 65, 1], ![36, -60, 48, 4], ![34, -63, 48, 1], ![18, -30, 66, 3],
          ![20, -32, 66, 1], ![30, -31, 66, 1], ![30, -30, 66, 2], ![34, -40, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block042_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 42
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block043Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![46, -48, 57, 1], ![28, -54, 54, 2], ![19, -30, 67, 1], ![29, -23, 69, 1],
          ![36, -40, 62, 1], ![27, -52, 56, 1], ![-24, 48, 72, 24], ![24, -30, 67, 1],
          ![14, -28, 68, 1], ![18, -32, 66, 2], ![19, -28, 68, 1], ![55, -25, 65, 1],
          ![36, -28, 67, 1], ![51, -51, 54, 3], ![24, -32, 66, 2], ![42, -56, 49, 7],
          ![0, 0, 0, 59], ![32, -36, 64, 2], ![19, -38, 64, 1], ![42, -42, 61, 1],
          ![24, -38, 64, 1], ![25, -46, 60, 1], ![34, -36, 64, 2], ![40, -57, 53, 1],
          ![45, -15, 69, 3], ![64, -32, 60, 4], ![31, -46, 60, 1], ![22, -44, 55, 11],
          ![16, -21, 71, 1], ![47, -58, 52, 1], ![46, -54, 54, 2], ![36, -21, 69, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block043_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 43
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block044Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -50, 58, 1], ![22, -42, 62, 2], ![22, -43, 62, 1], ![34, -58, 53, 1],
          ![24, -45, 61, 1], ![29, -52, 57, 1], ![24, -44, 60, 4], ![29, -45, 61, 1],
          ![38, -42, 62, 1], ![54, -24, 66, 2], ![30, -45, 60, 3], ![78, -78, 13, 13],
          ![17, -33, 67, 1], ![26, -35, 66, 1], ![68, -62, 46, 2], ![22, -22, 71, 1],
          ![34, -41, 63, 1], ![36, -36, 54, 18], ![17, -31, 68, 1], ![26, -33, 67, 1],
          ![12, -9, 75, 1], ![27, -42, 63, 1], ![34, -14, 72, 2], ![20, -36, 66, 1],
          ![26, -38, 65, 1], ![80, -32, 48, 16], ![27, -48, 60, 1], ![40, -36, 65, 1],
          ![72, -39, 57, 3], ![31, -48, 60, 1], ![34, -34, 66, 2], ![36, -53, 57, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block044_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 44
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block045Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![66, -66, 45, 1], ![14, -26, 70, 2], ![35, -42, 63, 1], ![42, -60, 51, 3],
          ![24, -43, 63, 1], ![24, -45, 62, 1], ![36, -52, 56, 4], ![32, -52, 58, 1],
          ![25, -47, 61, 1], ![30, -44, 62, 2], ![14, -21, 70, 7], ![21, -35, 67, 1],
          ![16, -25, 71, 1], ![34, -31, 68, 1], ![36, -30, 66, 6], ![16, -28, 70, 1],
          ![26, -35, 67, 1], ![40, -34, 66, 2], ![46, -43, 62, 1], ![42, -48, 60, 1],
          ![22, -28, 70, 1], ![63, -39, 60, 3], ![12, -22, 72, 2], ![24, -22, 72, 1],
          ![52, -34, 65, 1], ![36, -28, 68, 4], ![49, -38, 64, 1], ![54, -60, 52, 1],
          ![39, -43, 63, 1], ![17, -29, 70, 1], ![40, -44, 62, 2], ![32, -58, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block045_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 45
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block046Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -48, 60, 3], ![44, -34, 66, 2], ![37, -37, 66, 1], ![34, -55, 57, 1],
          ![37, -61, 53, 1], ![49, -55, 56, 1], ![24, -40, 64, 4], ![36, -66, 48, 3],
          ![26, -41, 65, 1], ![42, -40, 64, 2], ![29, -43, 64, 1], ![23, -37, 67, 1],
          ![24, -37, 67, 1], ![46, -23, 70, 1], ![52, -42, 62, 2], ![39, -35, 67, 1],
          ![0, 0, 0, 61], ![14, -14, 70, 14], ![36, -9, 72, 9], ![19, -33, 69, 1],
          ![32, -59, 55, 1], ![21, -25, 72, 1], ![42, -62, 52, 2], ![24, -33, 69, 1],
          ![37, -59, 55, 1], ![12, -12, 72, 12], ![21, -38, 67, 1], ![14, -23, 73, 1],
          ![77, -33, 55, 11], ![19, -36, 68, 1], ![32, -60, 54, 2], ![32, -46, 63, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block046_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 46
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 047 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block047Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -50, 61, 1], ![48, -40, 64, 2], ![26, -31, 70, 1], ![39, -25, 71, 1],
          ![42, -54, 57, 3], ![31, -38, 67, 1], ![72, -40, 56, 8], ![36, -48, 62, 1],
          ![22, -43, 65, 1], ![26, -44, 64, 2], ![25, -41, 66, 1], ![27, -45, 63, 3],
          ![27, -47, 63, 1], ![20, -37, 68, 1], ![48, -36, 66, 2], ![31, -43, 65, 1],
          ![38, -57, 57, 1], ![42, -66, 50, 2], ![21, -30, 71, 1], ![26, -51, 61, 1],
          ![36, -66, 51, 1], ![52, -57, 56, 1], ![30, -36, 66, 6], ![34, -56, 58, 1],
          ![16, -28, 72, 1], ![16, -12, 76, 4], ![37, -36, 68, 1], ![37, -43, 65, 1],
          ![24, -40, 67, 1], ![36, -39, 66, 3], ![40, -64, 52, 2], ![24, -38, 68, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block047_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 47
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block047Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 048 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block048Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -42, 66, 1], ![0, 0, 0, 62], ![37, -53, 60, 1], ![32, -42, 66, 1],
          ![40, -51, 61, 1], ![29, -38, 68, 1], ![52, -28, 68, 4], ![41, -61, 55, 1],
          ![42, -45, 63, 3], ![48, -74, 44, 2], ![32, -57, 58, 1], ![36, -50, 62, 1],
          ![14, -28, 70, 7], ![27, -54, 60, 1], ![28, -42, 66, 2], ![36, -33, 69, 3],
          ![30, -45, 65, 1], ![48, -72, 46, 2], ![40, -37, 68, 1], ![44, -36, 68, 1],
          ![16, -30, 72, 1], ![19, -30, 72, 1], ![34, -46, 64, 2], ![47, -47, 63, 1],
          ![35, -45, 65, 1], ![56, -72, 40, 8], ![57, -54, 57, 3], ![42, -52, 61, 1],
          ![30, -32, 71, 1], ![23, -42, 67, 1], ![48, -44, 64, 2], ![42, -54, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block048_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 48
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block048Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 049 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block049Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -48, 64, 1], ![12, -6, 78, 6], ![29, -48, 64, 1], ![24, -38, 69, 1],
          ![40, -45, 65, 1], ![40, -61, 56, 1], ![20, -28, 72, 4], ![16, -23, 75, 1],
          ![34, -48, 64, 1], ![42, -46, 64, 2], ![47, -52, 61, 1], ![36, -46, 65, 1],
          ![30, -36, 69, 3], ![47, -54, 60, 1], ![24, -44, 66, 2], ![44, -38, 68, 1],
          ![26, -43, 67, 1], ![64, -44, 62, 2], ![29, -45, 66, 1], ![0, 0, 0, 63],
          ![38, -38, 57, 19], ![29, -41, 68, 1], ![22, -36, 70, 2], ![27, -51, 63, 1],
          ![29, -51, 63, 1], ![44, -52, 60, 4], ![32, -41, 68, 1], ![21, -35, 71, 1],
          ![46, -30, 71, 1], ![36, -45, 66, 1], ![24, -6, 78, 6], ![36, -43, 67, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block049_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 49
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block049Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 050 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block050Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -35, 71, 1], ![20, -32, 72, 2], ![25, -42, 68, 1], ![26, -48, 65, 1],
          ![31, -55, 61, 1], ![45, -48, 63, 3], ![48, -52, 60, 4], ![30, -42, 68, 1],
          ![32, -48, 65, 1], ![34, -36, 70, 2], ![41, -45, 66, 1], ![22, -31, 73, 1],
          ![30, -52, 63, 1], ![41, -53, 62, 1], ![52, -50, 62, 2], ![26, -36, 71, 1],
          ![18, -24, 75, 3], ![32, -26, 74, 2], ![85, -34, 51, 17], ![26, -45, 67, 1],
          ![61, -73, 47, 1], ![37, -42, 68, 1], ![-26, 52, 78, 26], ![27, -39, 69, 3],
          ![31, -45, 67, 1], ![28, -48, 64, 4], ![41, -48, 65, 1], ![22, -37, 71, 1],
          ![47, -51, 63, 1], ![25, -32, 73, 1], ![44, -56, 60, 2], ![29, -53, 63, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block050_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 50
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block050Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 051 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block051Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -37, 71, 1], ![54, -42, 66, 2], ![51, -54, 60, 3], ![34, -53, 63, 1],
          ![36, -58, 60, 1], ![29, -55, 62, 1], ![0, 0, 0, 64], ![20, -40, 70, 1],
          ![39, -45, 67, 1], ![24, -30, 72, 6], ![29, -35, 72, 1], ![30, -50, 65, 1],
          ![36, -63, 57, 1], ![77, -44, 55, 11], ![84, -84, 14, 14], ![30, -40, 70, 1],
          ![35, -57, 61, 1], ![22, -30, 74, 2], ![41, -70, 52, 1], ![42, -63, 57, 1],
          ![36, -45, 63, 9], ![34, -35, 72, 1], ![34, -58, 60, 2], ![24, -47, 67, 1],
          ![54, -51, 63, 1], ![48, -72, 48, 4], ![25, -41, 70, 1], ![21, -27, 75, 3],
          ![20, -20, 78, 1], ![51, -48, 65, 1], ![72, -86, 34, 2], ![31, -51, 65, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block051_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 51
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block051Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 052 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block052Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -47, 67, 1], ![44, -64, 56, 2], ![29, -53, 64, 1], ![34, -43, 69, 1],
          ![35, -51, 65, 1], ![15, -30, 75, 1], ![24, -48, 60, 12], ![20, -30, 75, 1],
          ![30, -55, 63, 1], ![40, -34, 72, 2], ![27, -46, 68, 1], ![30, -60, 60, 1],
          ![35, -55, 63, 1], ![75, -48, 60, 3], ![50, -54, 62, 2], ![26, -40, 71, 1],
          ![41, -51, 65, 1], ![52, -36, 70, 2], ![55, -56, 61, 1], ![34, -50, 66, 1],
          ![26, -38, 72, 1], ![35, -35, 70, 7], ![34, -8, 80, 2], ![30, -30, 75, 1],
          ![30, -18, 78, 3], ![8, -8, 80, 8], ![44, -53, 64, 1], ![25, -31, 75, 1],
          ![34, -40, 71, 1], ![26, -43, 70, 1], ![54, -54, 62, 2], ![36, -27, 75, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block052_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 52
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block052Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 053 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block053Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -41, 71, 1], ![30, -50, 66, 2], ![30, -51, 66, 1], ![61, -31, 71, 1],
          ![42, -48, 67, 1], ![35, -30, 75, 1], ![24, -12, 80, 4], ![32, -53, 65, 1],
          ![36, -58, 62, 1], ![28, -54, 64, 2], ![48, -75, 48, 3], ![27, -37, 73, 1],
          ![36, -53, 65, 1], ![31, -60, 61, 1], ![52, -26, 74, 2], ![22, -42, 71, 1],
          ![30, -37, 73, 1], ![24, -18, 78, 6], ![21, -40, 72, 1], ![24, -40, 72, 1],
          ![21, -33, 75, 1], ![55, -66, 56, 1], ![48, -66, 56, 2], ![32, -52, 66, 1],
          ![24, -38, 73, 1], ![8, -16, 80, 4], ![41, -43, 70, 1], ![32, -54, 65, 1],
          ![60, -51, 63, 3], ![21, -31, 76, 1], ![42, -42, 70, 2], ![41, -41, 71, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block053_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 53
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block053Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 054 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block054Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![42, -57, 63, 1], ![62, -90, 34, 2], ![17, -34, 75, 1], ![30, -45, 69, 3],
          ![22, -34, 75, 1], ![41, -50, 67, 1], ![76, -28, 68, 4], ![45, -57, 63, 1],
          ![34, -38, 73, 1], ![24, -18, 80, 2], ![17, -32, 76, 1], ![20, -32, 76, 1],
          ![40, -42, 71, 1], ![31, -28, 77, 1], ![0, 0, 0, 66], ![36, -30, 76, 1],
          ![119, -77, 21, 7], ![18, -26, 78, 2], ![16, -21, 80, 1], ![24, -48, 69, 1],
          ![32, -34, 75, 1], ![-27, 54, 81, 27], ![34, -56, 64, 2], ![30, -50, 68, 1],
          ![20, -40, 73, 1], ![28, -16, 80, 4], ![25, -40, 73, 1], ![34, -48, 69, 1],
          ![56, -48, 67, 1], ![13, -13, 78, 13], ![24, -32, 76, 2], ![44, -60, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block054_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 54
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block054Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 055 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block055Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -33, 75, 3], ![44, -52, 66, 2], ![37, -34, 75, 1], ![30, -56, 65, 1],
          ![38, -52, 67, 1], ![39, -48, 69, 1], ![72, -56, 56, 8], ![33, -33, 75, 3],
          ![36, -56, 65, 1], ![38, -60, 62, 2], ![29, -51, 68, 1], ![31, -45, 71, 1],
          ![34, -58, 64, 1], ![37, -32, 76, 1], ![34, -46, 70, 2], ![32, -53, 67, 1],
          ![34, -45, 71, 1], ![30, -54, 66, 2], ![45, -78, 48, 3], ![44, -48, 69, 1],
          ![36, -53, 67, 1], ![34, -55, 66, 1], ![58, -54, 64, 2], ![98, -42, 56, 7],
          ![34, -41, 73, 1], ![84, -36, 60, 12], ![21, -35, 76, 1], ![22, -42, 73, 1],
          ![30, -46, 71, 1], ![27, -52, 68, 1], ![40, -54, 66, 2], ![37, -41, 73, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block055_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 55
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block055Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 056 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block056Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -52, 68, 1], ![42, -46, 70, 2], ![57, -63, 60, 1], ![0, 0, 0, 67],
          ![36, -48, 69, 3], ![41, -43, 72, 1], ![40, -40, 72, 4], ![30, -56, 66, 1],
          ![26, -33, 77, 1], ![42, -42, 72, 2], ![21, -36, 76, 1], ![36, -54, 66, 3],
          ![27, -47, 71, 1], ![25, -36, 76, 1], ![4, -2, 86, 2], ![40, -46, 71, 1],
          ![55, -37, 73, 1], ![32, -62, 62, 2], ![29, -53, 68, 1], ![42, -61, 63, 1],
          ![32, -33, 77, 1], ![37, -63, 62, 1], ![90, -36, 54, 18], ![31, -55, 67, 1],
          ![40, -42, 73, 1], ![48, -64, 56, 8], ![20, -37, 76, 1], ![42, -58, 65, 1],
          ![36, -55, 67, 1], ![33, -60, 63, 3], ![62, -30, 74, 2], ![32, -62, 63, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block056_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 56
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block056Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 057 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block057Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![50, -40, 73, 1], ![28, -36, 76, 2], ![37, -57, 66, 1], ![36, -36, 76, 1],
          ![32, -59, 65, 1], ![34, -31, 78, 1], ![20, -24, 80, 4], ![14, -18, 83, 1],
          ![42, -60, 63, 3], ![38, -40, 74, 2], ![44, -53, 68, 1], ![29, -35, 77, 1],
          ![44, -55, 67, 1], ![24, -33, 78, 1], ![50, -62, 62, 2], ![60, -45, 69, 3],
          ![42, -59, 65, 1], ![44, -44, 72, 2], ![77, -70, 49, 7], ![22, -28, 80, 1],
          ![49, -65, 61, 1], ![30, -51, 70, 1], ![42, -60, 64, 2], ![21, -41, 75, 1],
          ![52, -58, 65, 1], ![0, 0, 0, 68], ![60, -63, 60, 3], ![34, -53, 69, 1],
          ![47, -59, 65, 1], ![17, -29, 80, 1], ![44, -84, 46, 2], ![56, -45, 71, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block057_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 57
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block057Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 058 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block058Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -41, 75, 1], ![60, -60, 60, 6], ![38, -47, 72, 1], ![23, -37, 77, 1],
          ![24, -37, 77, 1], ![27, -48, 72, 1], ![88, -72, 48, 4], ![40, -32, 78, 1],
          ![38, -57, 67, 1], ![50, -44, 72, 2], ![57, -52, 68, 1], ![32, -46, 73, 1],
          ![36, -39, 75, 3], ![21, -40, 76, 1], ![48, -40, 74, 2], ![36, -50, 71, 1],
          ![26, -40, 76, 1], ![52, -60, 64, 2], ![37, -48, 72, 1], ![45, -51, 69, 3],
          ![44, -57, 67, 1], ![39, -50, 71, 1], ![14, -24, 82, 2], ![32, -58, 67, 1],
          ![25, -47, 73, 1], ![-28, 56, 84, 28], ![39, -56, 68, 1], ![22, -43, 75, 1],
          ![31, -51, 71, 1], ![21, -31, 80, 1], ![30, -30, 78, 6], ![44, -22, 77, 11]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block058_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 58
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block058Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 059 of representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block059Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -38, 77, 1], ![44, -68, 60, 2], ![41, -58, 67, 1], ![46, -61, 65, 1],
          ![32, -43, 75, 1], ![87, -75, 48, 3], ![16, -24, 80, 8], ![45, -41, 75, 1],
          ![44, -46, 73, 1], ![18, -36, 78, 2], ![20, -37, 78, 1], ![24, -48, 73, 1],
          ![26, -50, 72, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block059_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code 59
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block059Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Witnesses :
    Fin 60 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block033Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block037Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block038Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block039Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block040Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block041Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block042Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block043Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block044Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block045Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block046Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block047Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block048Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block049Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block050Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block051Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block052Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block053Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block054Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block055Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block056Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block057Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block058Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block059Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198_checked :
    ∀ b : Fin 60,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block038_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block039_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block040_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block041_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block042_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block043_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block044_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block045_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block046_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block047_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block048_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block049_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block050_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block051_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block052_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block053_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block054_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block055_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block056_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block057_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block058_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Block059_checked

/-- The checked finite certificate for representative 198. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative198_checked

/-- Escalation code for representative 199. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative199Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 3, 9)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative199_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative199Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 199. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative199Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![2, -1, 2, 1], ![0, 0, 0, 3], ![0, 2, 4, 1],
          ![1, -1, 4, 1], ![0, 0, 0, 4], ![1, 4, 5, 1], ![8, -4, 2, 1], ![4, -2, 4, 2],
          ![2, -3, 5, 1], ![6, -8, 0, 1], ![-1, 4, 7, 1], ![3, -3, 6, 1], ![0, 0, 0, 6],
          ![8, 2, 6, 1], ![5, -6, 5, 1], ![0, 4, 8, 2], ![5, -8, 4, 1], ![0, 0, 0, 7],
          ![1, 4, 9, 1], ![6, -3, 6, 3], ![2, -2, 8, 2], ![5, 4, 9, 1], ![7, -6, 7, 1],
          ![0, 0, 0, 8], ![5, -3, 9, 1], ![5, -10, 5, 1], ![6, 2, 10, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative199Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative199Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative199Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 199. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative199Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative199Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative199_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative199Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative199Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative199Block000_checked

/-- The checked finite certificate for representative 199. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative199 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative199Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative199_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative199Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative199_checked

/-- Escalation code for representative 200. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 3, 10)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 200. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![1, -1, 2, 1], ![0, 0, 0, 3], ![3, -1, 3, 1],
          ![5, -5, 0, 1], ![0, 0, 0, 4], ![0, 0, 5, 1], ![1, -1, 5, 1], ![2, -2, 4, 2],
          ![5, -4, 4, 1], ![8, -5, 3, 1], ![2, -4, 5, 1], ![3, -6, 4, 1], ![0, 0, 0, 6],
          ![2, -4, 6, 1], ![5, -1, 7, 1], ![6, -2, 6, 2], ![3, 0, 8, 1], ![0, 0, 0, 7],
          ![10, -6, 5, 1], ![3, -3, 6, 3], ![10, -10, 0, 2], ![3, -1, 9, 1],
          ![6, -6, 7, 1], ![0, 0, 0, 8], ![2, 1, 10, 1], ![10, -6, 7, 1], ![4, -4, 9, 1],
          ![5, -1, 10, 1], ![0, 0, 10, 2], ![6, -11, 5, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 200. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 9], ![2, -2, 10, 2], ![7, -8, 8, 1], ![4, -7, 9, 1], ![0, 6, 12, 1],
          ![11, -8, 8, 1], ![4, -4, 8, 4], ![9, -3, 9, 3], ![16, -11, 5, 1],
          ![10, -8, 8, 2], ![1, 2, 13, 1], ![9, -9, 9, 1], ![6, -8, 10, 1],
          ![5, -10, 9, 1], ![16, -10, 6, 2], ![10, -10, 9, 1], ![0, 0, 0, 11],
          ![4, -8, 10, 2], ![15, -15, 0, 3], ![7, -3, 13, 1], ![14, -13, 7, 1],
          ![6, -7, 12, 1], ![6, -12, 8, 2], ![7, -5, 13, 1], ![4, -8, 12, 1],
          ![0, 0, 0, 12], ![9, -8, 12, 1], ![1, -1, 15, 1], ![6, -7, 13, 1],
          ![5, -5, 14, 1], ![4, -8, 12, 2], ![6, -8, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 200. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -7, 13, 1], ![10, -2, 14, 2], ![9, -12, 11, 1], ![0, 0, 0, 13], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 200. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Witnesses :
    Fin 3 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Block002Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200_checked :
    ∀ b : Fin 3,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Block002_checked

/-- The checked finite certificate for representative 200. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative200_checked

/-- Escalation code for representative 201. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 3, 11)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 201. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![2, -3, 0, 1], ![0, 0, 0, 3], ![3, 2, 3, 1],
          ![1, 0, 4, 1], ![0, 0, 0, 4], ![1, 2, 5, 1], ![5, -4, 3, 1], ![4, -6, 0, 2],
          ![0, 1, 6, 1], ![9, -4, 3, 1], ![7, 2, 5, 1], ![7, -3, 5, 1], ![0, 0, 0, 6],
          ![6, -10, -2, 1], ![4, -4, 6, 1], ![6, 4, 6, 2], ![1, 0, 8, 1], ![0, 0, 0, 7],
          ![4, -6, 6, 1], ![6, -9, 0, 3], ![2, 0, 8, 2], ![9, -10, 3, 1], ![4, -4, 8, 1],
          ![0, 0, 0, 8], ![4, -5, 8, 1], ![0, 0, 10, 1], ![5, -10, 5, 1], ![9, -5, 8, 1],
          ![2, 4, 10, 2], ![1, 2, 11, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 201. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 9], ![10, -8, 6, 2], ![5, -8, 8, 1], ![8, -8, 8, 1], ![5, -10, 7, 1],
          ![2, -3, 11, 1], ![8, -12, 0, 4], ![9, 6, 9, 3], ![5, -4, 11, 1],
          ![0, 2, 12, 2], ![9, -10, 8, 1], ![9, -4, 11, 1], ![7, -14, 5, 1],
          ![7, -8, 10, 1], ![18, -8, 6, 2], ![9, -10, 9, 1], ![0, 0, 0, 11],
          ![14, 4, 10, 2], ![3, 0, 12, 3], ![7, -8, 11, 1], ![14, -14, 6, 1],
          ![2, -1, 14, 1], ![14, -6, 10, 2], ![-3, 6, 15, 1], ![11, -12, 9, 1],
          ![0, 0, 0, 12], ![11, -11, 10, 1], ![2, -4, 14, 1], ![17, -6, 11, 1],
          ![7, -4, 14, 1], ![12, -20, -4, 2], ![7, -14, 9, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 201. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![5, -8, 13, 1], ![8, -8, 12, 2], ![7, -6, 14, 1], ![0, 0, 0, 13], ![3, 6, 15, 3],
          ![9, -9, 13, 1], ![12, 8, 12, 4], ![12, -14, 10, 1], ![21, -12, 9, 1],
          ![2, 0, 16, 2], ![6, -3, 16, 1], ![15, -12, 9, 3], ![9, -14, 11, 1],
          ![17, -14, 10, 1], ![0, 0, 0, 14], ![6, -10, 14, 1], ![7, -8, 15, 1],
          ![8, -12, 12, 2], ![7, -6, 16, 1], ![11, -8, 15, 1], ![15, -6, 15, 1],
          ![8, -13, 13, 1], ![12, -18, 0, 6], ![5, -10, 15, 1], ![6, -12, 14, 1],
          ![4, 0, 16, 4], ![11, -12, 14, 1], ![20, -16, 10, 1], ![12, -18, 10, 1],
          ![0, 3, 18, 3], ![18, -20, 6, 2], ![15, -14, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 201. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -12, 14, 1], ![8, -8, 16, 2], ![7, -14, 14, 1], ![16, -8, 16, 1],
          ![12, -14, 14, 1], ![7, -13, 15, 1], ![0, 0, 0, 16], ![17, -18, 11, 1],
          ![27, -12, 9, 3], ![8, -10, 16, 2], ![5, -8, 18, 1], ![8, -8, 18, 1],
          ![24, -10, 14, 1], ![9, -16, 14, 1], ![0, 0, 20, 2], ![21, 6, 15, 3],
          ![2, -4, 20, 1], ![10, -20, 10, 2], ![7, -4, 20, 1], ![0, 0, 0, 17],
          ![10, -14, 16, 1], ![14, -21, 0, 7], ![18, -10, 16, 2], ![6, -6, 20, 1],
          ![12, -4, 20, 1], ![4, 8, 20, 4], ![21, -9, 15, 3], ![5, -4, 21, 1],
          ![16, -10, 18, 1], ![5, 0, 22, 1], ![2, 4, 22, 2], ![11, -10, 19, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 201. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -16, 16, 1], ![0, 0, 0, 18], ![9, -11, 19, 1], ![12, -8, 20, 1],
          ![9, -6, 21, 1], ![17, -16, 16, 1], ![20, -16, 12, 4], ![10, -14, 18, 1],
          ![11, -12, 19, 1], ![10, -16, 16, 2], ![27, -16, 14, 1], ![21, -28, 5, 1],
          ![18, -30, -6, 3], ![5, -9, 21, 1], ![16, -16, 16, 2], ![16, -18, 16, 1],
          ![0, 0, 0, 19], ![10, -20, 14, 2], ![10, -19, 16, 1], ![12, -12, 18, 3],
          ![20, -14, 18, 1], ![6, -5, 23, 1], ![4, -6, 22, 2], ![16, -22, 14, 1],
          ![21, -12, 19, 1], ![16, -24, 0, 8], ![12, -11, 21, 1], ![26, -20, 14, 1],
          ![27, -18, 15, 1], ![5, -10, 22, 1], ![18, 12, 18, 6], ![10, -18, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 201. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![5, -8, 23, 1], ![10, -8, 22, 2], ![10, -15, 20, 1], ![17, -16, 19, 1],
          ![4, -6, 24, 1], ![3, 0, 24, 3], ![0, 4, 24, 4], ![9, -14, 21, 1],
          ![10, -16, 20, 1], ![18, -20, 16, 2], ![17, -13, 21, 1], ![7, -4, 25, 1],
          ![11, -10, 23, 1], ![11, -20, 18, 1], ![18, -8, 22, 2], ![20, -10, 22, 1],
          ![0, 0, 0, 21], ![14, -28, 10, 2], ![17, -23, 16, 1], ![9, -16, 21, 1],
          ![12, 2, 26, 1], ![11, -18, 20, 1], ![14, -16, 20, 2], ![12, -18, 18, 3],
          ![11, -20, 19, 1], ![36, -16, 12, 4], ![10, -13, 23, 1], ![10, -4, 26, 1],
          ![14, -10, 24, 1], ![15, -15, 22, 1], ![18, -20, 18, 2], ![9, -14, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 201. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -12, 24, 1], ![0, 0, 0, 22], ![18, -27, 0, 9], ![10, -20, 20, 1],
          ![15, -14, 23, 1], ![9, -15, 23, 1], ![28, 8, 20, 4], ![11, -22, 19, 1],
          ![16, -12, 24, 1], ![6, 0, 24, 6], ![11, -11, 25, 1], ![12, -8, 26, 1],
          ![21, -18, 21, 1], ![10, -9, 26, 1], ![14, -16, 22, 2], ![21, -22, 19, 1],
          ![21, -8, 25, 1], ![28, -28, 12, 2], ![9, -15, 24, 1], ![0, 0, 0, 23],
          ![27, -30, 9, 3], ![7, -11, 26, 1], ![4, -2, 28, 2], ![21, 14, 21, 7],
          ![24, -24, 18, 1], ![28, -12, 20, 4], ![17, -21, 21, 1], ![12, -12, 24, 3],
          ![15, -18, 23, 1], ![15, -20, 22, 1], ![-6, 12, 30, 2], ![32, -18, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 201. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -28, 16, 1], ![22, -24, 18, 2], ![11, -13, 26, 1], ![12, -24, 20, 1],
          ![15, -30, 15, 1], ![17, -24, 20, 1], ![0, 0, 0, 24], ![10, -14, 26, 1],
          ![11, -20, 23, 1], ![22, -22, 20, 2], ![29, -15, 23, 1], ![22, -24, 20, 1],
          ![6, -10, 28, 1], ![12, -15, 24, 3], ![4, -8, 28, 2], ![36, -18, 20, 1],
          ![15, -24, 21, 1], ![34, -12, 22, 2], ![17, -19, 24, 1], ![19, -24, 21, 1],
          ![11, -18, 25, 1], ![11, -20, 24, 1], ![14, -8, 28, 2], ![6, -6, 30, 1],
          ![0, 0, 30, 3], ![24, -40, -8, 4], ![17, -16, 26, 1], ![30, -20, 22, 1],
          ![9, -10, 29, 1], ![8, -13, 28, 1], ![14, -28, 18, 2], ![15, -30, 15, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 201. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -8, 30, 1], ![10, -16, 26, 2], ![11, -18, 26, 1], ![22, -16, 26, 1],
          ![10, -14, 28, 1], ![11, -22, 24, 1], ![16, -16, 24, 4], ![16, -22, 24, 1],
          ![11, -12, 29, 1], ![14, -12, 28, 2], ![27, -15, 24, 3], ![16, -8, 30, 1],
          ![10, -10, 30, 1], ![16, -21, 25, 1], ![0, 0, 0, 26], ![22, -18, 26, 1],
          ![7, -8, 31, 1], ![6, 12, 30, 6], ![7, 0, 28, 7], ![11, -8, 31, 1],
          ![35, -34, 13, 1], ![19, -25, 23, 1], ![18, -18, 26, 2], ![26, -22, 24, 1],
          ![21, -28, 21, 1], ![24, 16, 24, 8], ![11, -15, 29, 1], ![22, -36, 14, 1],
          ![3, 6, 33, 3], ![11, -13, 30, 1], ![24, -28, 20, 2], ![10, -18, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 201. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -16, 29, 1], ![42, -24, 18, 2], ![22, -33, 0, 11], ![0, 0, 0, 27],
          ![12, -14, 30, 1], ![14, -11, 31, 1], ![4, 0, 32, 4], ![36, -30, 18, 1],
          ![1, 4, 35, 1], ![12, -6, 32, 2], ![12, -23, 26, 1], ![15, -4, 33, 1],
          ![10, -10, 32, 1], ![11, -13, 31, 1], ![30, -24, 18, 6], ![22, -26, 24, 1],
          ![10, -16, 30, 1], ![18, -28, 22, 2], ![20, -25, 25, 1], ![14, -24, 26, 1],
          ![22, -14, 30, 1], ![15, -24, 24, 3], ![34, -28, 20, 2], ![15, -26, 25, 1],
          ![20, -24, 26, 1], ![0, 0, 0, 28], ![19, -29, 23, 1], ![20, -16, 30, 1],
          ![9, -10, 33, 1], ![21, -16, 30, 1], ![12, -20, 28, 2], ![12, -18, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 201. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -24, 24, 3], ![14, -16, 30, 2], ![27, -14, 30, 1], ![26, -20, 28, 1],
          ![19, -30, 23, 1], ![29, -19, 28, 1], ![16, -24, 24, 4], ![15, -30, 21, 3],
          ![21, -20, 29, 1], ![14, -12, 32, 2], ![10, -15, 32, 1], ![17, -28, 25, 1],
          ![6, -10, 34, 1], ![8, -13, 33, 1], ![22, -16, 30, 2], ![11, -22, 29, 1],
          ![0, 0, 0, 29], ![30, -12, 30, 2], ![6, -9, 33, 3], ![7, -8, 35, 1],
          ![9, -14, 33, 1], ![19, -24, 28, 1], ![16, -26, 26, 2], ![21, -22, 29, 1],
          ![6, -12, 34, 1], ![24, -36, 0, 12], ![17, -28, 26, 1], ![29, -20, 29, 1],
          ![30, -10, 32, 1], ![21, -28, 26, 1], ![10, -20, 30, 2], ![15, -30, 25, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 201. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -12, 34, 1], ![12, -24, 28, 2], ![25, -15, 32, 1], ![17, -24, 29, 1],
          ![27, 18, 27, 9], ![7, -14, 34, 1], ![8, 0, 32, 8], ![12, -14, 34, 1],
          ![4, 0, 38, 1], ![22, -24, 28, 2], ![16, -23, 30, 1], ![15, -12, 33, 3],
          ![42, -26, 24, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 201. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Witnesses :
    Fin 12 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block011Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201_checked :
    ∀ b : Fin 12,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Block011_checked

/-- The checked finite certificate for representative 201. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative201_checked

/-- Escalation code for representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 3, 12)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![2, -3, 0, 1], ![0, 0, 0, 3], ![1, -1, 3, 1],
          ![3, -2, 3, 1], ![0, 0, 0, 4], ![2, -2, 4, 1], ![0, 0, 5, 1], ![4, -6, 0, 2],
          ![3, -4, 4, 1], ![2, -3, 5, 1], ![6, -6, 3, 1], ![8, -9, -2, 1], ![0, 0, 0, 6],
          ![5, -5, 5, 1], ![3, -1, 7, 1], ![2, -2, 6, 2], ![5, -2, 7, 1], ![0, 0, 0, 7],
          ![2, -4, 7, 1], ![6, -9, 0, 3], ![6, -4, 6, 2], ![3, 1, 9, 1], ![10, -3, 7, 1],
          ![0, 0, 0, 8], ![11, -8, 5, 1], ![2, -3, 9, 1], ![7, -7, 7, 1], ![3, -4, 9, 1],
          ![4, -4, 8, 2], ![8, -8, 7, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 9], ![0, 0, 10, 2], ![6, -3, 10, 1], ![3, -1, 11, 1], ![12, -3, 9, 1],
          ![5, -5, 10, 1], ![8, -12, 0, 4], ![3, -3, 9, 3], ![6, -8, 9, 1],
          ![6, -8, 8, 2], ![11, -14, 4, 1], ![6, -9, 9, 1], ![8, -9, 9, 1],
          ![3, -6, 11, 1], ![4, -6, 10, 2], ![8, -6, 11, 1], ![0, 0, 0, 11],
          ![12, -12, 6, 2], ![9, -6, 9, 3], ![2, 2, 14, 1], ![13, -13, 7, 1],
          ![3, -4, 13, 1], ![16, -18, -4, 2], ![12, -14, 7, 1], ![2, -2, 14, 1],
          ![0, 0, 0, 12], ![5, -8, 12, 1], ![6, -6, 13, 1], ![0, 0, 15, 1],
          ![13, -14, 8, 1], ![10, -10, 10, 2], ![8, -11, 11, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -7, 13, 1], ![6, -2, 14, 2], ![12, -9, 12, 1], ![0, 0, 0, 13], ![6, -6, 12, 3],
          ![5, -7, 14, 1], ![4, -4, 12, 4], ![5, -5, 15, 1], ![11, -9, 13, 1],
          ![10, -4, 14, 2], ![7, -12, 12, 1], ![0, 0, 15, 3], ![12, -4, 15, 1],
          ![8, -9, 14, 1], ![0, 0, 0, 14], ![11, -11, 13, 1], ![2, -2, 17, 1],
          ![4, -8, 14, 2], ![3, -6, 16, 1], ![5, -3, 17, 1], ![8, -6, 16, 1],
          ![13, -12, 13, 1], ![12, -18, 0, 6], ![8, -16, 11, 1], ![10, -3, 17, 1],
          ![12, -8, 12, 4], ![13, -6, 16, 1], ![8, -14, 13, 1], ![12, -12, 14, 1],
          ![9, -12, 12, 3], ![6, 2, 18, 2], ![7, -7, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -18, 10, 1], ![20, -6, 14, 2], ![5, -8, 17, 1], ![8, -14, 14, 1],
          ![12, -7, 17, 1], ![12, -17, 12, 1], ![0, 0, 0, 16], ![7, -3, 19, 1],
          ![6, -9, 15, 3], ![22, -16, 10, 2], ![9, -7, 18, 1], ![16, -16, 13, 1],
          ![9, -17, 13, 1], ![15, -18, 12, 1], ![4, -6, 18, 2], ![18, -18, 9, 3],
          ![21, -11, 15, 1], ![14, -14, 14, 2], ![18, -11, 16, 1], ![0, 0, 0, 17],
          ![20, -18, 12, 1], ![14, -21, 0, 7], ![6, -8, 18, 2], ![10, -16, 15, 1],
          ![17, -3, 19, 1], ![8, -8, 16, 4], ![24, -27, -6, 3], ![12, -18, 14, 1],
          ![13, -13, 17, 1], ![11, -6, 20, 1], ![16, -16, 14, 2], ![13, -9, 19, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -16, 16, 1], ![0, 0, 0, 18], ![13, -16, 16, 1], ![18, -13, 17, 1],
          ![12, -18, 15, 1], ![5, -3, 22, 1], ![0, 0, 20, 4], ![2, -4, 22, 1],
          ![8, -14, 18, 1], ![12, -6, 20, 2], ![10, -3, 22, 1], ![16, -8, 20, 1],
          ![15, -15, 15, 3], ![6, -11, 20, 1], ![6, -2, 22, 2], ![12, -13, 19, 1],
          ![0, 0, 0, 19], ![24, -6, 18, 2], ![5, -7, 22, 1], ![9, -3, 21, 3],
          ![10, -16, 18, 1], ![13, -14, 19, 1], ![10, -10, 20, 2], ![8, -8, 22, 1],
          ![11, -21, 15, 1], ![16, -24, 0, 8], ![9, -17, 18, 1], ![24, -22, 13, 1],
          ![18, -14, 19, 1], ![7, -14, 20, 1], ![6, -6, 18, 6], ![12, -14, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -7, 23, 1], ![12, -16, 18, 2], ![13, -21, 16, 1], ![26, -26, 10, 1],
          ![5, -1, 25, 1], ![15, -6, 21, 3], ![12, -16, 16, 4], ![8, -9, 23, 1],
          ![15, -17, 19, 1], ![22, -28, 8, 2], ![11, -16, 20, 1], ![2, -4, 25, 1],
          ![12, -18, 19, 1], ![15, -16, 20, 1], ![12, -18, 18, 2], ![16, -18, 19, 1],
          ![0, 0, 0, 21], ![16, -18, 18, 2], ![13, -13, 22, 1], ![13, -19, 19, 1],
          ![0, 3, 27, 1], ![37, -17, 14, 1], ![6, -12, 22, 2], ![6, -12, 21, 3],
          ![18, -19, 19, 1], ![8, -12, 20, 4], ![28, -21, 16, 1], ![6, -8, 25, 1],
          ![15, -23, 17, 1], ![20, -21, 18, 1], ![16, -12, 22, 2], ![2, -2, 27, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![7, -9, 25, 1], ![0, 0, 0, 22], ![18, -27, 0, 9], ![10, -12, 24, 1],
          ![12, -9, 25, 1], ![17, -24, 17, 1], ![24, -24, 12, 4], ![16, -14, 23, 1],
          ![10, -3, 27, 1], ![18, -12, 18, 6], ![12, -13, 24, 1], ![10, -11, 25, 1],
          ![11, -11, 25, 1], ![17, -17, 22, 1], ![4, 4, 28, 2], ![16, -24, 18, 1],
          ![30, -22, 17, 1], ![26, -26, 14, 2], ![20, -17, 22, 1], ![0, 0, 0, 23],
          ![9, 3, 27, 3], ![21, -21, 20, 1], ![6, -8, 26, 2], ![7, -7, 21, 7],
          ![20, -18, 22, 1], ![32, -36, -8, 4], ![17, -19, 22, 1], ![30, -9, 21, 3],
          ![16, -13, 25, 1], ![21, -14, 24, 1], ![24, -28, 14, 2], ![12, -9, 27, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -26, 18, 1], ![4, -4, 28, 2], ![12, -17, 24, 1], ![13, -19, 23, 1],
          ![27, -23, 19, 1], ![13, -21, 22, 1], ![0, 0, 0, 24], ![17, -9, 27, 1],
          ![10, -16, 25, 1], ![10, -16, 24, 2], ![8, -9, 28, 1], ![28, -18, 22, 1],
          ![10, -12, 27, 1], ![33, -24, 15, 3], ![12, -12, 26, 2], ![7, -7, 29, 1],
          ![30, -12, 24, 1], ![0, 0, 30, 2], ![20, -25, 20, 1], ![15, -21, 23, 1],
          ![16, -21, 23, 1], ![13, -23, 22, 1], ![26, -28, 16, 2], ![16, -26, 20, 1],
          ![6, -9, 27, 3], ![20, -20, 20, 4], ![13, -22, 23, 1], ![11, -9, 29, 1],
          ![36, -24, 18, 1], ![13, -12, 28, 1], ![16, -22, 22, 2], ![21, -21, 21, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -31, 15, 1], ![18, -14, 26, 2], ![25, -26, 20, 1], ![22, -18, 25, 1],
          ![8, -16, 27, 1], ![23, -22, 23, 1], ![12, -4, 28, 4], ![12, -22, 24, 1],
          ![18, -29, 19, 1], ![24, -18, 24, 2], ![9, -12, 27, 3], ![10, -17, 27, 1],
          ![12, -17, 27, 1], ![21, -28, 20, 1], ![0, 0, 0, 26], ![16, -21, 25, 1],
          ![11, -13, 29, 1], ![12, -12, 24, 6], ![21, -14, 21, 7], ![10, -16, 28, 1],
          ![20, -21, 25, 1], ![15, -18, 27, 1], ![10, -14, 28, 2], ![17, -13, 29, 1],
          ![16, -16, 28, 1], ![8, -8, 24, 8], ![9, -17, 28, 1], ![18, -24, 24, 1],
          ![24, -24, 21, 3], ![15, -26, 23, 1], ![10, -10, 30, 2], ![16, -23, 25, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -23, 25, 1], ![22, -18, 26, 2], ![22, -33, 0, 11], ![0, 0, 0, 27],
          ![18, -28, 22, 1], ![16, -13, 30, 1], ![20, -8, 28, 4], ![20, -32, 19, 1],
          ![18, -27, 23, 1], ![14, -24, 24, 2], ![13, -19, 28, 1], ![30, -21, 25, 1],
          ![36, -29, 19, 1], ![17, -29, 22, 1], ![0, 0, 30, 6], ![17, -17, 29, 1],
          ![15, -25, 25, 1], ![24, -8, 30, 2], ![23, -36, 16, 1], ![22, -33, 19, 1],
          ![20, -25, 25, 1], ![18, -9, 30, 3], ![16, -18, 28, 2], ![16, -16, 30, 1],
          ![6, -9, 33, 1], ![0, 0, 0, 28], ![22, -27, 24, 1], ![13, -23, 27, 1],
          ![15, -23, 27, 1], ![17, -33, 20, 1], ![22, -22, 26, 2], ![25, -17, 29, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -3, 33, 3], ![4, -4, 34, 2], ![13, -22, 28, 1], ![6, -11, 33, 1],
          ![12, -24, 27, 1], ![7, -14, 32, 1], ![8, -16, 28, 4], ![36, -9, 27, 3],
          ![20, -12, 32, 1], ![6, -12, 32, 2], ![9, -12, 33, 1], ![10, -5, 35, 1],
          ![22, -24, 27, 1], ![17, -19, 30, 1], ![10, -6, 34, 2], ![24, -22, 28, 1],
          ![0, 0, 0, 29], ![16, -12, 32, 2], ![15, -15, 30, 3], ![8, -16, 32, 1],
          ![20, -11, 33, 1], ![13, -16, 32, 1], ![26, -24, 26, 2], ![17, -29, 25, 1],
          ![20, -22, 29, 1], ![24, -36, 0, 12], ![21, -24, 28, 1], ![18, -16, 32, 1],
          ![16, -23, 29, 1], ![23, -24, 28, 1], ![16, -32, 22, 2], ![12, -9, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -14, 33, 1], ![20, -6, 34, 2], ![21, -21, 30, 1], ![22, -23, 29, 1],
          ![9, -9, 27, 9], ![11, -16, 33, 1], ![24, -16, 24, 8], ![16, -26, 28, 1],
          ![8, -14, 34, 1], ![26, -12, 32, 2], ![21, -24, 29, 1], ![18, -24, 27, 3],
          ![9, -17, 33, 1], ![17, -23, 30, 1], ![16, -28, 26, 2], ![16, -11, 35, 1],
          ![20, -16, 33, 1], ![24, -24, 28, 2], ![18, -27, 28, 1], ![7, -13, 35, 1],
          ![14, -14, 28, 7], ![21, -33, 24, 1], ![18, -24, 24, 6], ![20, -11, 35, 1],
          ![28, -24, 29, 1], ![12, 4, 36, 4], ![7, -14, 35, 1], ![8, -8, 37, 1],
          ![11, -19, 33, 1], ![33, -42, 12, 3], ![14, -14, 34, 2], ![16, -19, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 31], ![32, -36, 20, 2], ![20, -25, 30, 1], ![6, -6, 38, 1],
          ![12, -22, 32, 1], ![15, -22, 32, 1], ![40, -12, 28, 4], ![23, -3, 37, 1],
          ![18, -27, 27, 3], ![10, -16, 34, 2], ![25, -25, 30, 1], ![16, -28, 29, 1],
          ![8, -11, 37, 1], ![13, -23, 32, 1], ![16, -28, 28, 2], ![24, -27, 27, 3],
          ![22, -28, 29, 1], ![24, -14, 34, 2], ![7, -12, 37, 1], ![10, -12, 37, 1],
          ![20, -21, 33, 1], ![26, -39, 0, 13], ![24, -34, 24, 2], ![20, -32, 27, 1],
          ![18, -11, 37, 1], ![0, 0, 0, 32], ![9, -18, 33, 3], ![0, 0, 35, 7],
          ![16, -28, 30, 1], ![13, -16, 36, 1], ![14, -6, 38, 2], ![22, -42, 19, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -29, 29, 1], ![12, -18, 30, 6], ![25, -31, 28, 1], ![18, -16, 36, 1],
          ![28, -29, 29, 1], ![5, -5, 40, 1], ![44, -32, 20, 4], ![26, -28, 30, 1],
          ![12, -22, 34, 1], ![18, -14, 36, 2], ![13, -26, 32, 1], ![18, -24, 33, 1],
          ![24, -18, 33, 3], ![17, -34, 27, 1], ![32, -32, 26, 2], ![22, -34, 27, 1],
          ![30, -33, 27, 1], ![18, -34, 26, 2], ![23, -26, 32, 1], ![0, 0, 0, 33],
          ![16, -21, 35, 1], ![17, -27, 32, 1], ![30, -36, 24, 2], ![12, -17, 37, 1],
          ![20, -32, 29, 1], ![8, -12, 36, 4], ![22, -27, 32, 1], ![28, -16, 36, 1],
          ![16, -24, 34, 1], ![25, -32, 29, 1], ![36, -36, 18, 6], ![32, -34, 27, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -28, 32, 1], ![42, -22, 30, 2], ![26, -23, 34, 1], ![30, -30, 30, 1],
          ![12, -23, 35, 1], ![27, -18, 27, 9], ![28, -28, 28, 4], ![12, -19, 37, 1],
          ![18, -27, 33, 1], ![36, -22, 32, 2], ![9, -17, 38, 1], ![17, -19, 37, 1],
          ![25, -17, 37, 1], ![30, -31, 30, 1], ![0, 0, 0, 34], ![24, -27, 33, 1],
          ![6, 6, 42, 3], ![40, -36, 24, 2], ![33, -34, 28, 1], ![22, -19, 37, 1],
          ![26, -6, 40, 1], ![21, -33, 30, 1], ![28, -42, 0, 14], ![39, -39, 21, 3],
          ![15, -25, 35, 1], ![12, -16, 36, 4], ![17, -27, 34, 1], ![26, -36, 28, 1],
          ![16, -29, 33, 1], ![17, -13, 40, 1], ![20, -32, 30, 2], ![12, -17, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -11, 41, 1], ![34, -6, 38, 2], ![9, -12, 39, 3], ![40, -30, 30, 1],
          ![16, -28, 34, 1], ![21, -19, 38, 1], ![16, -16, 32, 8], ![12, -18, 39, 1],
          ![20, -22, 37, 1], ![48, -54, -12, 6], ![28, -37, 28, 1], ![13, -23, 37, 1],
          ![15, -23, 37, 1], ![25, -26, 35, 1], ![24, -36, 28, 2], ![11, -19, 39, 1],
          ![13, -19, 39, 1], ![26, -26, 34, 2], ![21, -29, 34, 1], ![32, -8, 40, 1],
          ![36, -42, 21, 3], ![13, -26, 36, 1], ![22, -12, 40, 2], ![16, -28, 35, 1],
          ![37, -23, 35, 1], ![32, -32, 28, 4], ![33, -17, 38, 1], ![6, -6, 42, 3],
          ![12, -18, 40, 1], ![21, -28, 28, 7], ![26, -18, 38, 2], ![16, -18, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -16, 41, 1], ![16, -32, 32, 2], ![13, -16, 41, 1], ![24, -32, 33, 1],
          ![30, -36, 30, 1], ![37, -27, 34, 1], ![0, 0, 0, 36], ![28, -26, 36, 1],
          ![12, -14, 42, 1], ![26, -32, 32, 2], ![33, -29, 34, 1], ![18, -26, 37, 1],
          ![18, -24, 38, 1], ![15, -24, 36, 3], ![36, -26, 34, 2], ![20, -30, 35, 1],
          ![33, -23, 37, 1], ![24, -36, 30, 2], ![23, -16, 41, 1], ![22, -38, 30, 1],
          ![11, -11, 33, 11], ![25, -30, 35, 1], ![10, -6, 44, 2], ![20, -27, 37, 1],
          ![18, -18, 39, 3], ![0, 0, 40, 8], ![25, -22, 39, 1], ![21, -31, 35, 1],
          ![8, -14, 43, 1], ![17, -33, 34, 1], ![4, -8, 44, 2], ![0, 0, 45, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -28, 37, 1], ![16, -28, 36, 2], ![31, -18, 40, 1], ![0, 0, 0, 37],
          ![23, -43, 27, 1], ![23, -28, 37, 1], ![24, -12, 40, 4], ![27, -23, 39, 1],
          ![26, -11, 43, 1], ![20, -6, 44, 2], ![39, -42, 24, 3], ![26, -26, 38, 1],
          ![13, -21, 41, 1], ![18, -31, 36, 1], ![32, -16, 40, 2], ![32, -27, 37, 1],
          ![18, -21, 41, 1], ![30, -30, 30, 6], ![22, -23, 40, 1], ![12, -24, 40, 1],
          ![9, -17, 43, 1], ![17, -24, 40, 1], ![12, -22, 40, 2], ![20, -38, 32, 1],
          ![14, -21, 35, 7], ![12, -4, 44, 4], ![26, -23, 40, 1], ![22, -24, 40, 1],
          ![24, -33, 33, 3], ![17, -34, 35, 1], ![24, -26, 38, 2], ![22, -34, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![37, -27, 37, 1], ![0, 0, 0, 38], ![13, -21, 42, 1], ![27, -21, 39, 3],
          ![12, -13, 45, 1], ![27, -34, 35, 1], ![48, -12, 36, 4], ![24, -17, 43, 1],
          ![25, -27, 39, 1], ![10, -14, 44, 2], ![25, -25, 40, 1], ![12, -22, 42, 1],
          ![20, -26, 40, 1], ![17, -32, 37, 1], ![18, -6, 42, 6], ![32, -34, 35, 1],
          ![22, -32, 37, 1], ![20, -32, 36, 2], ![33, -14, 43, 1], ![30, -27, 39, 1],
          ![16, -29, 39, 1], ![36, -27, 36, 3], ![26, -28, 38, 2], ![21, -29, 39, 1],
          ![11, -21, 43, 1], ![20, -20, 40, 4], ![11, -16, 45, 1], ![26, -39, 33, 1],
          ![26, -36, 35, 1], ![13, -19, 44, 1], ![16, -16, 44, 2], ![42, -42, 21, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 39], ![22, -42, 30, 2], ![13, -22, 43, 1], ![22, -28, 40, 1],
          ![28, -33, 37, 1], ![28, -41, 32, 1], ![32, -48, 0, 16], ![18, -18, 36, 9],
          ![22, -34, 37, 1], ![18, -34, 36, 2], ![17, -29, 40, 1], ![18, -36, 36, 1],
          ![12, -12, 47, 1], ![23, -36, 36, 1], ![48, -44, 26, 2], ![24, -22, 43, 1],
          ![28, -26, 41, 1], ![36, -28, 38, 2], ![15, -21, 42, 3], ![28, -36, 36, 1],
          ![12, -19, 45, 1], ![15, -30, 40, 1], ![14, -28, 40, 2], ![16, -24, 43, 1],
          ![17, -19, 45, 1], ![12, -12, 36, 12], ![15, -22, 44, 1], ![18, -34, 38, 1],
          ![34, -32, 38, 1], ![25, -30, 40, 1], ![24, -28, 40, 2], ![20, -22, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -36, 37, 1], ![18, -14, 46, 2], ![23, -36, 37, 1], ![24, -42, 33, 1],
          ![15, -15, 45, 3], ![17, -23, 44, 1], ![24, -32, 36, 4], ![30, -32, 39, 1],
          ![15, -21, 45, 1], ![26, -42, 32, 2], ![21, -23, 44, 1], ![33, -27, 39, 3],
          ![16, -26, 43, 1], ![13, -24, 44, 1], ![52, -52, 20, 2], ![20, -26, 43, 1],
          ![18, -24, 44, 1], ![10, -2, 50, 2], ![21, -34, 39, 1], ![27, -37, 37, 1],
          ![30, -6, 48, 1], ![30, -27, 42, 1], ![30, -12, 42, 6], ![26, -34, 39, 1],
          ![18, -31, 41, 1], ![24, -32, 32, 8], ![56, -63, -14, 7], ![20, -38, 37, 1],
          ![16, -23, 45, 1], ![21, -36, 36, 3], ![16, -18, 46, 2], ![24, -27, 43, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 41], ![30, -34, 38, 2], ![11, -16, 48, 1], ![22, -23, 45, 1],
          ![12, -19, 47, 1], ![33, -22, 33, 11], ![44, -56, 16, 4], ![28, -27, 43, 1],
          ![0, 0, 45, 9], ![22, -32, 40, 2], ![9, -17, 48, 1], ![26, -23, 45, 1],
          ![38, -24, 43, 1], ![32, -33, 40, 1], ![4, -8, 50, 2], ![36, -12, 45, 3],
          ![15, -25, 45, 1], ![24, -36, 38, 2], ![35, -26, 43, 1], ![23, -29, 43, 1],
          ![20, -25, 45, 1], ![34, -51, 0, 17], ![30, -32, 40, 2], ![13, -21, 47, 1],
          ![26, -29, 43, 1], ![24, -36, 36, 4], ![24, -27, 42, 3], ![16, -26, 45, 1],
          ![20, -32, 42, 1], ![21, -28, 44, 1], ![32, -36, 38, 2], ![8, -6, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -31, 41, 1], ![0, 0, 0, 42], ![21, -36, 40, 1], ![10, -17, 49, 1],
          ![12, -17, 49, 1], ![16, -29, 44, 1], ![32, -36, 36, 4], ![20, -31, 43, 1],
          ![21, -31, 43, 1], ![26, -26, 44, 2], ![41, -33, 40, 1], ![13, -23, 47, 1],
          ![33, -33, 39, 3], ![25, -33, 42, 1], ![26, -38, 38, 2], ![32, -32, 42, 1],
          ![16, -18, 49, 1], ![0, 6, 54, 2], ![17, -28, 45, 1], ![6, -6, 51, 3],
          ![10, -16, 50, 1], ![21, -28, 45, 1], ![74, -34, 28, 2], ![24, -32, 43, 1],
          ![18, -36, 41, 1], ![12, -24, 44, 4], ![13, -22, 48, 1], ![18, -19, 49, 1],
          ![43, -27, 43, 1], ![21, -38, 40, 1], ![12, -24, 42, 6], ![31, -39, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -36, 41, 1], ![36, -38, 38, 2], ![27, -38, 40, 1], ![0, 0, 0, 43],
          ![23, -43, 37, 1], ![9, -18, 48, 3], ![16, -24, 40, 8], ![13, -13, 39, 13],
          ![10, -12, 52, 1], ![56, -42, 32, 2], ![17, -32, 44, 1], ![20, -32, 44, 1],
          ![18, -34, 43, 1], ![21, -34, 43, 1], ![12, -16, 50, 2], ![18, -36, 42, 1],
          ![15, -9, 51, 3], ![30, -46, 34, 2], ![13, -13, 52, 1], ![12, -22, 49, 1],
          ![36, -38, 40, 1], ![21, -24, 48, 1], ![40, -42, 36, 2], ![24, -18, 48, 3],
          ![17, -27, 47, 1], ![32, -24, 44, 4], ![40, -41, 38, 1], ![30, -30, 45, 1],
          ![35, -35, 35, 7], ![20, -37, 42, 1], ![4, -4, 54, 2], ![16, -23, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -23, 49, 1], ![14, -18, 50, 2], ![39, -36, 39, 3], ![28, -24, 48, 1],
          ![18, -34, 44, 1], ![15, -26, 48, 1], ![0, 0, 0, 44], ![20, -36, 43, 1],
          ![8, -16, 52, 1], ![36, -54, 0, 18], ![21, -26, 48, 1], ![20, -38, 42, 1],
          ![26, -36, 43, 1], ![37, -32, 44, 1], ![20, -24, 48, 2], ![17, -33, 45, 1],
          ![22, -43, 39, 1], ![24, -18, 50, 2], ![18, -27, 48, 1], ![22, -29, 47, 1],
          ![24, -48, 33, 3], ![36, -33, 44, 1], ![34, -48, 34, 2], ![24, -37, 43, 1],
          ![27, -33, 45, 1], ![48, -48, 24, 8], ![22, -39, 42, 1], ![30, -9, 51, 3],
          ![28, -37, 43, 1], ![15, -18, 52, 1], ![32, -28, 46, 2], ![32, -23, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -41, 41, 1], ![20, -6, 54, 2], ![40, -37, 42, 1], ![21, -7, 49, 7],
          ![28, -41, 41, 1], ![31, -24, 49, 1], ![36, -24, 36, 12], ![32, -29, 47, 1],
          ![18, -31, 47, 1], ![24, -26, 48, 2], ![23, -18, 52, 1], ![17, -27, 49, 1],
          ![23, -31, 47, 1], ![39, -18, 48, 3], ![20, -22, 50, 2], ![36, -44, 39, 1],
          ![22, -27, 49, 1], ![22, -22, 50, 2], ![20, -25, 50, 1], ![18, -17, 53, 1],
          ![28, -31, 47, 1], ![21, -13, 54, 1], ![34, -34, 44, 2], ![22, -32, 47, 1],
          ![24, -42, 39, 3], ![8, 8, 56, 4], ![21, -28, 49, 1], ![22, -28, 49, 1],
          ![22, -38, 44, 1], ![35, -48, 37, 1], ![32, -48, 36, 2], ![36, -36, 42, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -19, 53, 1], ![60, -44, 34, 2], ![34, -47, 38, 1], ![18, -29, 49, 1],
          ![30, -32, 47, 1], ![17, -22, 52, 1], ![52, -52, 28, 4], ![25, -33, 47, 1],
          ![23, -29, 49, 1], ![40, -34, 44, 2], ![27, -36, 36, 9], ![42, -29, 47, 1],
          ![28, -33, 47, 1], ![13, -23, 52, 1], ![0, 0, 0, 46], ![21, -41, 43, 1],
          ![30, -33, 47, 1], ![18, 6, 54, 6], ![23, -32, 48, 1], ![24, -32, 48, 1],
          ![31, -59, 29, 1], ![37, -38, 44, 1], ![42, -42, 40, 2], ![33, -33, 47, 1],
          ![12, -24, 52, 1], ![12, -16, 52, 4], ![17, -24, 52, 1], ![28, -54, 34, 1],
          ![21, -21, 51, 3], ![17, -29, 50, 1], ![14, -14, 42, 14], ![24, -42, 43, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -24, 52, 1], ![40, -36, 44, 2], ![38, -57, 0, 19], ![48, -54, 30, 3],
          ![25, -21, 53, 1], ![33, -32, 48, 1], ![64, -72, -16, 8], ![27, -39, 45, 1],
          ![34, -32, 48, 1], ![34, -38, 44, 2], ![21, -34, 48, 1], ![20, -30, 50, 1],
          ![34, -42, 43, 1], ![11, -18, 55, 1], ![60, -18, 42, 6], ![26, -34, 48, 1],
          ![28, -46, 41, 1], ![32, -26, 50, 2], ![27, -32, 49, 1], ![0, 0, 0, 47],
          ![26, -16, 55, 1], ![15, -24, 51, 3], ![42, -28, 48, 2], ![21, -33, 49, 1],
          ![22, -33, 49, 1], ![48, -56, 28, 4], ![27, -42, 44, 1], ![30, -30, 50, 1],
          ![25, -37, 47, 1], ![25, -31, 50, 1], ![24, -18, 54, 2], ![26, -44, 43, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -42, 42, 3], ![32, -52, 36, 2], ![45, -43, 42, 1], ![18, -34, 49, 1],
          ![26, -18, 55, 1], ![35, -14, 49, 7], ![8, -8, 56, 4], ![36, -21, 51, 3],
          ![18, -28, 52, 1], ![24, -34, 48, 2], ![25, -38, 47, 1], ![16, -26, 53, 1],
          ![38, -34, 48, 1], ![23, -28, 52, 1], ![26, -38, 46, 2], ![27, -19, 55, 1],
          ![30, -36, 48, 1], ![54, -46, 38, 2], ![36, -51, 36, 3], ![8, -16, 57, 1],
          ![21, -21, 55, 1], ![24, -37, 48, 1], ![26, -42, 44, 2], ![22, -22, 44, 11],
          ![18, -27, 53, 1], ![0, 0, 0, 48], ![28, -37, 48, 1], ![30, -28, 52, 1],
          ![25, -21, 55, 1], ![31, -44, 44, 1], ![34, -18, 54, 2], ![24, -27, 53, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -34, 50, 1], ![20, -32, 50, 2], ![35, -50, 40, 1], ![17, -23, 55, 1],
          ![21, -9, 57, 3], ![37, -47, 42, 1], ![20, -32, 48, 4], ![31, -43, 45, 1],
          ![21, -23, 55, 1], ![16, -18, 56, 2], ![35, -46, 43, 1], ![18, -27, 45, 9],
          ![12, -24, 55, 1], ![18, -31, 52, 1], ![56, -36, 44, 2], ![16, -29, 53, 1],
          ![18, -29, 53, 1], ![20, -24, 54, 2], ![39, -26, 39, 13], ![27, -37, 49, 1],
          ![22, -24, 55, 1], ![43, -38, 47, 1], ![66, -48, 30, 6], ![38, -48, 42, 1],
          ![15, -25, 55, 1], ![24, -24, 52, 4], ![17, -32, 52, 1], ![20, -32, 52, 1],
          ![20, -25, 55, 1], ![27, -21, 54, 3], ![14, -14, 58, 2], ![16, -28, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 49], ![60, -24, 48, 2], ![37, -44, 45, 1], ![35, -37, 49, 1],
          ![22, -42, 47, 1], ![25, -42, 47, 1], ![0, 0, 60, 4], ![20, -26, 55, 1],
          ![48, -48, 39, 3], ![40, -50, 40, 2], ![43, -28, 52, 1], ![21, -39, 49, 1],
          ![23, -39, 49, 1], ![25, -33, 52, 1], ![30, -42, 46, 2], ![27, -51, 39, 3],
          ![25, -31, 53, 1], ![32, -42, 46, 2], ![28, -33, 52, 1], ![36, -38, 49, 1],
          ![23, -43, 47, 1], ![17, -34, 52, 1], ![26, -46, 44, 2], ![22, -34, 52, 1],
          ![22, -38, 50, 1], ![52, -56, 32, 4], ![45, -54, 36, 3], ![26, -38, 50, 1],
          ![16, -28, 55, 1], ![27, -34, 52, 1], ![32, -52, 40, 2], ![24, -42, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -49, 43, 1], ![12, -18, 54, 6], ![36, -41, 48, 1], ![13, -11, 61, 1],
          ![22, -44, 47, 1], ![16, -21, 58, 1], ![40, -40, 40, 8], ![14, -28, 49, 7],
          ![40, -46, 45, 1], ![26, -44, 46, 2], ![33, -42, 48, 1], ![18, -11, 61, 1],
          ![54, -54, 27, 9], ![33, -32, 53, 1], ![22, -18, 58, 2], ![16, -19, 59, 1],
          ![34, -32, 53, 1], ![72, -48, 36, 2], ![45, -42, 47, 1], ![63, -33, 45, 3],
          ![20, -32, 54, 1], ![15, -30, 55, 1], ![26, -24, 56, 2], ![20, -30, 55, 1],
          ![0, 0, 55, 11], ![32, -44, 44, 4], ![21, -16, 60, 1], ![28, -34, 53, 1],
          ![35, -51, 43, 1], ![25, -30, 55, 1], ![42, -42, 42, 6], ![8, -7, 63, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -44, 48, 1], ![60, -62, 30, 2], ![21, -33, 54, 1], ![32, -42, 49, 1],
          ![20, -31, 55, 1], ![54, -33, 48, 3], ![36, -28, 52, 4], ![28, -46, 47, 1],
          ![41, -51, 43, 1], ![50, -52, 40, 2], ![41, -48, 45, 1], ![17, -27, 57, 1],
          ![27, -43, 49, 1], ![15, -22, 59, 1], ![44, -36, 50, 2], ![20, -38, 52, 1],
          ![0, 0, 0, 51], ![16, -32, 54, 2], ![25, -38, 52, 1], ![26, -36, 53, 1],
          ![26, -24, 58, 1], ![35, -30, 55, 1], ![46, -44, 46, 2], ![60, -54, 36, 3],
          ![18, -28, 57, 1], ![24, -8, 56, 8], ![23, -44, 49, 1], ![26, -44, 49, 1],
          ![32, -47, 47, 1], ![23, -28, 57, 1], ![24, -44, 48, 2], ![21, -33, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -33, 55, 1], ![36, -58, 38, 2], ![42, -63, 0, 21], ![32, -52, 44, 1],
          ![17, -29, 57, 1], ![22, -43, 50, 1], ![48, -36, 48, 4], ![40, -30, 55, 1],
          ![22, -29, 57, 1], ![18, -24, 54, 6], ![18, -27, 58, 1], ![30, -28, 57, 1],
          ![38, -38, 52, 1], ![31, -54, 43, 1], ![20, -34, 54, 2], ![35, -51, 45, 1],
          ![27, -29, 57, 1], ![24, -34, 54, 2], ![43, -56, 41, 1], ![30, -26, 58, 1],
          ![30, -48, 45, 3], ![12, -17, 62, 1], ![42, -56, 40, 2], ![38, -48, 47, 1],
          ![32, -62, 37, 1], ![0, 0, 0, 52], ![20, -37, 54, 1], ![51, -9, 57, 3],
          ![23, -39, 53, 1], ![25, -37, 54, 1], ![32, -42, 50, 2], ![13, -21, 61, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![48, -56, 41, 1], ![22, -26, 58, 2], ![16, -29, 58, 1], ![18, -21, 61, 1],
          ![57, -57, 39, 1], ![21, -29, 58, 1], ![24, -24, 48, 12], ![15, -27, 59, 1],
          ![17, -27, 59, 1], ![42, -28, 42, 14], ![33, -41, 52, 1], ![23, -21, 61, 1],
          ![37, -29, 57, 1], ![72, -81, -18, 9], ![20, -32, 56, 2], ![32, -53, 45, 1],
          ![30, -47, 49, 1], ![40, -42, 50, 2], ![25, -32, 57, 1], ![38, -62, 38, 1],
          ![16, -28, 59, 1], ![27, -32, 57, 1], ![30, -36, 54, 2], ![32, -42, 52, 1],
          ![36, -54, 42, 3], ![20, -28, 56, 4], ![15, -26, 60, 1], ![30, -46, 50, 1],
          ![25, -41, 53, 1], ![35, -42, 52, 1], ![34, -26, 58, 2], ![39, -39, 51, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -32, 57, 1], ![32, -32, 56, 2], ![31, -48, 49, 1], ![0, 0, 0, 53],
          ![21, -29, 59, 1], ![26, -31, 58, 1], ![16, -16, 48, 16], ![22, -38, 55, 1],
          ![30, -33, 57, 1], ![18, -34, 56, 2], ![33, -18, 60, 3], ![24, -42, 53, 1],
          ![16, -19, 63, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Witnesses :
    Fin 36 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block033Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block035Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202_checked :
    ∀ b : Fin 36,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Block035_checked

/-- The checked finite certificate for representative 202. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative202_checked

/-- Escalation code for representative 203. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 3, 13)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 203. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![1, 0, 2, 1], ![0, 0, 0, 3], ![4, -2, 2, 1],
          ![2, -2, 3, 1], ![0, 0, 0, 4], ![6, -6, 0, 1], ![1, 2, 5, 1], ![2, 0, 4, 2],
          ![5, -5, 3, 1], ![0, 4, 6, 1], ![9, -8, -1, 1], ![2, -4, 5, 1], ![0, 0, 0, 6],
          ![1, 0, 7, 1], ![6, 4, 6, 1], ![8, -4, 4, 2], ![4, -2, 7, 1], ![0, 0, 0, 7],
          ![6, -10, 2, 1], ![3, 0, 6, 3], ![4, -4, 6, 2], ![7, -8, 5, 1], ![2, 8, 8, 1],
          ![0, 0, 0, 8], ![7, -9, 5, 1], ![0, 4, 10, 1], ![2, 2, 10, 1], ![8, -7, 7, 1],
          ![12, -12, 0, 2], ![7, -8, 7, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 203. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 9], ![2, 4, 10, 2], ![9, -10, 6, 1], ![2, -4, 10, 1], ![12, -6, 8, 1],
          ![2, -2, 11, 1], ![4, 0, 8, 4], ![12, -6, 6, 3], ![7, -2, 11, 1],
          ![10, -10, 6, 2], ![5, -10, 8, 1], ![6, 0, 12, 1], ![4, -2, 12, 1],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 203. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Witnesses :
    Fin 2 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Block001Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203_checked :
    ∀ b : Fin 2,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Block001_checked

/-- The checked finite certificate for representative 203. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative203_checked

/-- Escalation code for representative 204. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 3, 14)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 204. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![1, -2, 1, 1], ![0, 0, 0, 3], ![2, 1, 3, 1],
          ![5, -5, 0, 1], ![0, 0, 0, 4], ![6, -4, 2, 1], ![2, -4, 3, 1], ![2, -4, 2, 2],
          ![5, -3, 4, 1], ![5, -1, 5, 1], ![2, -3, 5, 1], ![7, 2, 5, 1], ![0, 0, 0, 6],
          ![6, -6, 4, 1], ![5, -5, 5, 1], ![4, 2, 6, 2], ![5, -6, 5, 1], ![0, 0, 0, 7],
          ![8, -4, 6, 1], ![3, -6, 3, 3], ![10, -10, 0, 2], ![3, -5, 7, 1],
          ![8, -4, 7, 1], ![0, 0, 0, 8], ![7, -10, 4, 1], ![5, -1, 9, 1], ![8, -8, 6, 1],
          ![5, -10, 5, 1], ![12, -8, 4, 2], ![10, -10, 5, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 204. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 9], ![4, -8, 6, 2], ![2, -3, 10, 1], ![8, -9, 7, 1], ![2, -4, 10, 1],
          ![5, 0, 11, 1], ![4, -8, 4, 4], ![6, 3, 9, 3], ![3, -3, 11, 1], ![10, -6, 8, 2],
          ![3, -4, 11, 1], ![6, -4, 11, 1], ![10, -8, 9, 1], ![8, -13, 6, 1],
          ![10, -2, 10, 2], ![6, -8, 10, 1], ![0, 0, 0, 11], ![4, -6, 10, 2],
          ![15, -15, 0, 3], ![8, -4, 12, 1], ![6, -11, 9, 1], ![5, -8, 11, 1],
          ![14, 4, 10, 2], ![2, -4, 13, 1], ![10, -10, 10, 1], ![0, 0, 0, 12],
          ![6, -11, 10, 1], ![8, -15, 7, 1], ![11, -9, 11, 1], ![5, -3, 14, 1],
          ![12, -12, 8, 2], ![12, -4, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 204. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, -1, 15, 1], ![10, -10, 10, 2], ![10, -3, 14, 1], ![0, 0, 0, 13],
          ![18, -12, 6, 3], ![12, -13, 10, 1], ![8, 4, 12, 4], ![7, -9, 13, 1],
          ![10, -6, 14, 1], ![10, -12, 10, 2], ![1, -2, 16, 1], ![6, -12, 9, 3],
          ![8, -8, 14, 1], ![10, -15, 10, 1], ![0, 0, 0, 14], ![15, -13, 11, 1],
          ![6, -4, 16, 1], ![16, -8, 12, 2], ![5, -5, 16, 1], ![6, -8, 15, 1],
          ![10, -15, 11, 1], ![11, -4, 16, 1], ![6, -12, 6, 6], ![7, -9, 15, 1],
          ![12, -8, 15, 1], ![20, -20, 0, 4], ![15, -18, 9, 1], ![12, -9, 15, 1],
          ![7, -5, 17, 1], ![15, -9, 12, 3], ![6, -10, 14, 2], ![6, -11, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 204. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -10, 14, 1], ![16, -8, 14, 2], ![13, -8, 16, 1], ![14, -16, 12, 1],
          ![12, -6, 17, 1], ![13, -9, 16, 1], ![0, 0, 0, 16], ![14, -6, 17, 1],
          ![15, -3, 15, 3], ![14, -20, 8, 2], ![16, -9, 16, 1], ![12, -13, 15, 1],
          ![11, -9, 17, 1], ![7, -10, 17, 1], ![10, -2, 18, 2], ![6, -9, 15, 3],
          ![12, -14, 15, 1], ![16, -16, 12, 2], ![8, -13, 16, 1], ![0, 0, 0, 17],
          ![10, -15, 15, 1], ![7, -14, 7, 7], ![10, -20, 10, 2], ![8, -14, 16, 1],
          ![15, -15, 15, 1], ![24, -16, 8, 4], ![21, 6, 15, 3], ![10, -8, 19, 1],
          ![6, -6, 20, 1], ![10, -15, 16, 1], ![20, -20, 10, 2], ![10, -6, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 204. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -3, 21, 1], ![0, 0, 0, 18], ![11, -14, 17, 1], ![6, -8, 20, 1],
          ![22, -10, 17, 1], ![17, -3, 20, 1], ![8, -16, 12, 4], ![10, -11, 19, 1],
          ![12, -15, 17, 1], ![4, -6, 20, 2], ![21, -27, 6, 1], ![15, -3, 21, 1],
          ![18, -18, 12, 3], ![16, -17, 16, 1], ![16, -18, 14, 2], ![10, -18, 16, 1],
          ![0, 0, 0, 19], ![4, -8, 20, 2], ![10, -11, 20, 1], ![15, -15, 15, 3],
          ![0, 2, 24, 1], ![15, -20, 15, 1], ![10, 0, 22, 2], ![22, -15, 17, 1],
          ![13, -9, 21, 1], ![8, -16, 8, 8], ![1, -1, 24, 1], ![8, -15, 19, 1],
          ![15, -21, 15, 1], ![12, -13, 20, 1], ![12, 6, 18, 6], ![12, -24, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 204. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -19, 17, 1], ![6, -6, 22, 2], ![11, -16, 19, 1], ![8, -10, 22, 1],
          ![18, -15, 19, 1], ![15, -18, 15, 3], ![20, -12, 16, 4], ![10, -13, 21, 1],
          ![5, -1, 25, 1], ![6, -8, 22, 2], ![5, -6, 24, 1], ![16, -23, 15, 1],
          ![8, -14, 21, 1], ![11, -16, 20, 1], ![12, -8, 22, 2], ![14, -21, 17, 1],
          ![0, 0, 0, 21], ![20, -16, 18, 2], ![5, -8, 24, 1], ![8, -8, 24, 1],
          ![19, -21, 17, 1], ![15, -6, 24, 1], ![16, -26, 12, 2], ![24, -12, 18, 3],
          ![8, -14, 22, 1], ![20, -4, 20, 4], ![11, -18, 20, 1], ![26, -16, 19, 1],
          ![8, -10, 24, 1], ![13, -20, 19, 1], ![12, -16, 20, 2], ![11, -17, 21, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 204. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -28, 11, 1], ![0, 0, 0, 22], ![9, -18, 9, 9], ![16, -17, 21, 1],
          ![11, -21, 19, 1], ![17, -19, 20, 1], ![8, -12, 20, 4], ![14, -16, 22, 1],
          ![10, -20, 20, 1], ![30, -30, 0, 6], ![15, -20, 20, 1], ![20, -21, 19, 1],
          ![18, -18, 21, 1], ![22, -19, 20, 1], ![16, -8, 24, 2], ![10, -11, 25, 1],
          ![11, -11, 25, 1], ![12, -22, 18, 2], ![8, -9, 26, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 204. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Witnesses :
    Fin 7 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block006Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204_checked :
    ∀ b : Fin 7,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Block006_checked

/-- The checked finite certificate for representative 204. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative204_checked

/-- Escalation code for representative 205. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 4, 1)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 205. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 2, 1], ![0, 0, 4, 2], ![1, 0, 4, 1], ![0, 0, 6, 3], ![5, 1, 4, 1],
          ![2, -1, 6, 2], ![0, 0, 8, 4], ![6, -5, 3, 1], ![1, 1, 7, 1], ![2, 0, 8, 2],
          ![9, -4, 4, 1], ![2, 2, 8, 1], ![3, -3, 7, 1], ![6, -8, 3, 1], ![0, 0, 12, 6],
          ![2, -3, 8, 1], ![5, -5, 7, 1], ![10, 2, 8, 2], ![6, 0, 9, 1], ![0, 0, 14, 7],
          ![5, -3, 9, 1], ![3, 0, 12, 3], ![4, -2, 12, 4], ![4, -5, 9, 1], ![4, -7, 8, 1],
          ![0, 0, 16, 8], ![5, -4, 10, 1], ![6, -8, 8, 1], ![5, -5, 10, 1],
          ![9, -4, 10, 1], ![12, -10, 6, 2], ![5, -8, 9, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 205. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 18, 9], ![2, 2, 14, 2], ![10, -8, 9, 1], ![9, -7, 10, 1], ![9, -9, 9, 1],
          ![6, -12, 7, 1], ![4, 0, 16, 4], ![15, 3, 12, 3], ![13, -7, 10, 1],
          ![18, -8, 8, 2], ![9, -12, 8, 1], ![6, 0, 14, 1], ![4, -5, 13, 1],
          ![13, -12, 8, 1], ![4, 4, 16, 2], ![8, -11, 10, 1], ![0, 0, 22, 11],
          ![6, -6, 14, 2], ![6, -3, 18, 6], ![6, -5, 14, 1], ![9, -7, 13, 1],
          ![6, -8, 13, 1], ![12, -16, 6, 2], ![5, -4, 15, 1], ![10, -10, 12, 1],
          ![0, 0, 24, 12], ![12, -8, 13, 1], ![6, -2, 16, 1], ![3, -6, 15, 1],
          ![0, 0, 17, 1], ![4, -6, 16, 2], ![4, -7, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 205. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -14, 10, 1], ![10, -10, 14, 2], ![13, -8, 14, 1], ![0, 0, 26, 13],
          ![18, -15, 9, 3], ![8, -12, 13, 1], ![20, 4, 16, 4], ![6, -7, 16, 1],
          ![9, -9, 15, 1], ![12, 0, 18, 2], ![14, -12, 13, 1], ![3, 3, 21, 3],
          ![12, -13, 13, 1], ![21, -20, 4, 1], ![0, 0, 28, 14], ![6, -7, 17, 1],
          ![18, -7, 15, 1], ![10, -6, 18, 2], ![-1, 8, 20, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 205. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Witnesses :
    Fin 3 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Block002Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205_checked :
    ∀ b : Fin 3,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Block002_checked

/-- The checked finite certificate for representative 205. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative205_checked

/-- Escalation code for representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 4, 2)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 1, 2, 1], ![0, 2, 4, 2], ![3, -1, 3, 1], ![0, 3, 6, 3], ![0, 0, 5, 1],
          ![3, -1, 5, 1], ![0, 4, 8, 4], ![2, -1, 6, 1], ![4, -1, 6, 1], ![6, -2, 6, 2],
          ![2, -1, 7, 1], ![0, 2, 8, 1], ![2, 1, 8, 1], ![7, -1, 7, 1], ![0, 6, 12, 6],
          ![4, -6, 6, 1], ![3, -3, 8, 1], ![0, 0, 10, 2], ![9, -6, 6, 1], ![0, 7, 14, 7],
          ![0, 0, 10, 1], ![9, -3, 9, 3], ![6, -2, 10, 2], ![4, -2, 10, 1],
          ![6, -8, 7, 1], ![0, 8, 16, 8], ![2, -1, 11, 1], ![10, -12, 3, 1],
          ![4, -2, 11, 1], ![3, -3, 11, 1], ![4, -2, 12, 2], ![2, -1, 12, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 9, 18, 9], ![8, -2, 12, 2], ![7, -11, 7, 1], ![8, -7, 10, 1], ![4, -6, 11, 1],
          ![5, -4, 12, 1], ![12, -4, 12, 4], ![0, 0, 15, 3], ![5, -9, 10, 1],
          ![4, -2, 14, 2], ![5, -8, 11, 1], ![8, -8, 11, 1], ![15, -13, 6, 1],
          ![-1, 3, 15, 1], ![0, 4, 16, 2], ![10, -13, 8, 1], ![0, 11, 22, 11],
          ![4, 2, 16, 2], ![9, -3, 15, 3], ![5, -9, 12, 1], ![8, -12, 10, 1],
          ![7, -11, 11, 1], ![14, -2, 14, 2], ![8, -8, 13, 1], ![4, -4, 15, 1],
          ![0, 12, 24, 12], ![7, -9, 13, 1], ![7, -11, 12, 1], ![9, -11, 12, 1],
          ![3, -6, 15, 1], ![8, -12, 12, 2], ![8, -6, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -3, 16, 1], ![6, -6, 16, 2], ![8, -11, 13, 1], ![0, 13, 26, 13],
          ![6, -3, 18, 3], ![13, -6, 15, 1], ![0, 0, 20, 4], ![4, -4, 17, 1],
          ![4, -7, 16, 1], ![18, -12, 12, 2], ![10, -9, 15, 1], ![12, -3, 18, 3],
          ![10, -4, 17, 1], ![9, -16, 11, 1], ![0, 14, 28, 14], ![2, -4, 18, 1],
          ![8, -3, 18, 1], ![0, 0, 20, 2], ![13, -8, 16, 1], ![12, -6, 17, 1],
          ![6, -8, 17, 1], ![3, -6, 18, 1], ![18, -6, 18, 6], ![8, -6, 18, 1],
          ![7, -11, 16, 1], ![12, -4, 20, 4], ![10, -9, 17, 1], ![12, -11, 16, 1],
          ![10, -7, 18, 1], ![6, -3, 21, 3], ![8, -4, 20, 2], ![10, -14, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -18, 12, 1], ![12, -16, 14, 2], ![5, -4, 20, 1], ![15, -7, 18, 1],
          ![28, -8, 13, 1], ![9, -4, 20, 1], ![0, 16, 32, 16], ![15, -13, 16, 1],
          ![0, 6, 24, 3], ![4, -2, 22, 2], ![7, -13, 17, 1], ![4, -7, 20, 1],
          ![18, -13, 16, 1], ![12, -19, 13, 1], ![20, -24, 6, 2], ![6, 3, 24, 3],
          ![10, -14, 17, 1], ![8, -4, 22, 2], ![9, -16, 16, 1], ![0, 17, 34, 17],
          ![10, -13, 18, 1], ![21, -7, 21, 7], ![6, -6, 22, 2], ![23, -13, 16, 1],
          ![9, -17, 16, 1], ![8, -4, 24, 4], ![21, -3, 21, 3], ![14, -6, 21, 1],
          ![4, -6, 22, 1], ![7, -6, 22, 1], ![4, -2, 24, 2], ![18, -17, 16, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, -4, 23, 1], ![0, 18, 36, 18], ![7, -14, 19, 1], ![10, -20, 15, 1],
          ![8, -16, 18, 1], ![13, -12, 20, 1], ![16, -4, 24, 4], ![24, -24, 10, 1],
          ![5, -9, 22, 1], ![14, -22, 14, 2], ![12, -11, 21, 1], ![12, -17, 18, 1],
          ![12, -18, 18, 3], ![7, -4, 24, 1], ![16, -14, 20, 2], ![14, -9, 22, 1],
          ![0, 19, 38, 19], ![8, -12, 22, 2], ![10, -13, 21, 1], ![9, -9, 24, 3],
          ![14, -21, 16, 1], ![13, -8, 23, 1], ![10, -8, 24, 2], ![14, -11, 22, 1],
          ![8, -16, 20, 1], ![24, -8, 24, 8], ![13, -16, 20, 1], ![14, -22, 16, 1],
          ![7, -13, 22, 1], ![8, -11, 23, 1], ![0, 0, 30, 6], ![7, -9, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -17, 20, 1], ![10, -18, 20, 2], ![7, -12, 23, 1], ![10, -12, 23, 1],
          ![12, -16, 21, 1], ![27, -18, 18, 3], ![8, -4, 28, 4], ![19, -17, 20, 1],
          ![20, -23, 16, 1], ![10, -16, 22, 2], ![23, -16, 20, 1], ![17, -9, 24, 1],
          ![10, -19, 20, 1], ![7, -14, 23, 1], ![16, -16, 22, 2], ![12, -16, 22, 1],
          ![0, 21, 42, 21], ![30, -26, 12, 2], ![14, -9, 25, 1], ![10, -20, 20, 1],
          ![8, -8, 26, 1], ![8, -11, 25, 1], ![-2, 6, 30, 2], ![0, 0, 30, 3],
          ![8, -1, 28, 1], ![0, 8, 32, 4], ![9, -6, 27, 1], ![12, -14, 24, 1],
          ![12, -18, 22, 1], ![23, -13, 23, 1], ![20, -26, 16, 2], ![16, -18, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -8, 27, 1], ![0, 22, 44, 22], ![27, -9, 27, 9], ![14, -22, 20, 1],
          ![14, -19, 22, 1], ![25, -20, 20, 1], ![8, 4, 32, 4], ![10, -18, 23, 1],
          ![12, -24, 19, 1], ![18, -6, 30, 6], ![15, -18, 23, 1], ![20, -19, 22, 1],
          ![14, -12, 26, 1], ![5, -8, 28, 1], ![10, -18, 24, 2], ![3, -1, 30, 1],
          ![13, -13, 26, 1], ![16, -24, 20, 2], ![12, -11, 27, 1], ![0, 23, 46, 23],
          ![12, -6, 30, 3], ![19, -9, 27, 1], ![14, -22, 22, 2], ![0, 0, 35, 7],
          ![20, -24, 20, 1], ![28, -4, 28, 4], ![7, -13, 27, 1], ![18, -24, 21, 3],
          ![15, -25, 20, 1], ![19, -11, 27, 1], ![16, -16, 26, 2], ![17, -19, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -25, 20, 1], ![8, -8, 30, 2], ![7, -12, 28, 1], ![10, -12, 28, 1],
          ![14, -14, 27, 1], ![15, -14, 27, 1], ![0, 24, 48, 24], ![9, -7, 30, 1],
          ![8, -13, 28, 1], ![14, -18, 26, 2], ![15, -19, 25, 1], ![13, -13, 28, 1],
          ![20, -22, 23, 1], ![6, -3, 33, 3], ![14, -22, 24, 2], ![10, -20, 25, 1],
          ![12, -14, 28, 1], ![18, -22, 24, 2], ![9, -6, 31, 1], ![27, -19, 24, 1],
          ![18, -18, 26, 1], ![8, -7, 31, 1], ![6, -12, 30, 2], ![20, -20, 25, 1],
          ![30, -36, 9, 3], ![16, -24, 24, 4], ![9, -4, 32, 1], ![8, -16, 28, 1],
          ![12, -18, 27, 1], ![13, -16, 28, 1], ![16, -12, 30, 2], ![12, -6, 33, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -22, 25, 1], ![16, -6, 32, 2], ![15, -8, 31, 1], ![12, -17, 28, 1],
          ![14, -12, 30, 1], ![15, -19, 27, 1], ![12, -12, 32, 4], ![19, -1, 32, 1],
          ![17, -21, 26, 1], ![16, -22, 26, 2], ![9, -9, 33, 3], ![22, -24, 24, 1],
          ![10, -14, 30, 1], ![13, -22, 26, 1], ![0, 26, 52, 26], ![14, -14, 30, 1],
          ![18, -18, 28, 1], ![12, -6, 36, 6], ![21, -7, 35, 7], ![14, -12, 31, 1],
          ![14, -9, 32, 1], ![10, -13, 31, 1], ![26, -12, 30, 2], ![30, -28, 21, 1],
          ![7, -11, 32, 1], ![0, 0, 40, 8], ![15, -25, 25, 1], ![12, -11, 32, 1],
          ![6, -3, 36, 3], ![7, -9, 33, 1], ![8, -8, 34, 2], ![4, -2, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -17, 30, 1], ![8, -14, 32, 2], ![33, -11, 33, 11], ![0, 27, 54, 27],
          ![7, -13, 32, 1], ![16, -23, 27, 1], ![36, -24, 24, 4], ![18, -17, 30, 1],
          ![24, -12, 31, 1], ![20, -18, 30, 2], ![22, -29, 23, 1], ![10, -14, 32, 1],
          ![18, -32, 21, 1], ![15, -24, 27, 1], ![24, -6, 36, 6], ![10, -19, 30, 1],
          ![20, -22, 28, 1], ![20, -8, 34, 2], ![14, -17, 31, 1], ![15, -23, 28, 1],
          ![5, -3, 36, 1], ![21, -33, 21, 3], ![18, -32, 22, 2], ![10, -20, 30, 1],
          ![20, -23, 28, 1], ![0, 28, 56, 28], ![15, -18, 31, 1], ![12, -24, 28, 1],
          ![18, -27, 26, 1], ![17, -24, 28, 1], ![4, -8, 36, 2], ![14, -26, 27, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -21, 30, 3], ![16, -6, 36, 2], ![19, -26, 27, 1], ![22, -24, 28, 1],
          ![18, -21, 30, 1], ![14, -9, 35, 1], ![0, 0, 40, 4], ![12, -18, 33, 3],
          ![12, -18, 32, 1], ![26, -16, 32, 2], ![8, -11, 35, 1], ![16, -18, 32, 1],
          ![18, -22, 30, 1], ![19, -22, 30, 1], ![24, -12, 34, 2], ![10, -19, 32, 1],
          ![0, 29, 58, 29], ![12, -16, 34, 2], ![15, -12, 36, 3], ![16, -28, 27, 1],
          ![28, -28, 26, 1], ![19, -21, 31, 1], ![6, -12, 36, 2], ![30, -20, 30, 1],
          ![10, -18, 33, 1], ![36, -12, 36, 12], ![22, -21, 31, 1], ![7, -11, 36, 1],
          ![18, -22, 31, 1], ![9, -14, 35, 1], ![16, -12, 36, 2], ![20, -24, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -21, 32, 1], ![14, -22, 32, 2], ![15, -23, 31, 1], ![17, -21, 32, 1],
          ![0, 0, 45, 9], ![13, -12, 36, 1], ![24, -8, 40, 8], ![22, -31, 26, 1],
          ![8, -13, 36, 1], ![20, -18, 34, 2], ![15, -9, 37, 1], ![15, -27, 30, 3],
          ![10, -7, 38, 1], ![13, -26, 30, 1], ![24, -22, 32, 2], ![18, -26, 30, 1],
          ![25, -25, 30, 1], ![20, -14, 36, 2], ![29, -22, 31, 1], ![16, -23, 32, 1],
          ![14, -7, 42, 7], ![14, -17, 35, 1], ![12, -6, 42, 6], ![14, -27, 30, 1],
          ![12, -9, 38, 1], ![16, -8, 40, 4], ![7, -13, 37, 1], ![14, -24, 32, 1],
          ![30, -25, 30, 1], ![15, -24, 33, 3], ![20, -28, 30, 2], ![28, -26, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 31, 62, 31], ![24, -36, 24, 2], ![15, 0, 40, 1], ![22, -22, 33, 1],
          ![22, -26, 31, 1], ![15, -19, 35, 1], ![24, -32, 28, 4], ![14, -17, 36, 1],
          ![24, -24, 33, 3], ![10, -8, 40, 2], ![19, -27, 31, 1], ![10, -20, 35, 1],
          ![12, -24, 33, 1], ![15, -20, 35, 1], ![30, -14, 36, 2], ![45, -39, 18, 3],
          ![13, -13, 38, 1], ![56, -16, 26, 2], ![15, -28, 31, 1], ![18, -28, 31, 1],
          ![22, -24, 33, 1], ![39, -13, 39, 13], ![18, -8, 40, 2], ![18, -13, 38, 1],
          ![24, -26, 32, 1], ![0, 32, 64, 32], ![-3, 9, 45, 3], ![28, -7, 42, 7],
          ![10, -9, 40, 1], ![13, -22, 35, 1], ![30, -26, 32, 2], ![22, -16, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -18, 37, 1], ![0, 12, 48, 6], ![19, -22, 35, 1], ![16, -28, 32, 1],
          ![24, -16, 37, 1], ![35, -24, 32, 1], ![8, -4, 44, 4], ![14, -21, 36, 1],
          ![22, -28, 32, 1], ![14, -26, 34, 2], ![15, -27, 33, 1], ![12, -17, 38, 1],
          ![30, -39, 24, 3], ![20, -27, 33, 1], ![8, -14, 40, 2], ![19, -29, 32, 1],
          ![14, -24, 35, 1], ![36, -26, 32, 2], ![7, -6, 42, 1], ![0, 33, 66, 33],
          ![28, -22, 35, 1], ![15, -18, 38, 1], ![24, -38, 26, 2], ![20, -28, 33, 1],
          ![18, -12, 40, 1], ![40, -48, 12, 4], ![15, -25, 35, 1], ![12, -19, 38, 1],
          ![18, -23, 36, 1], ![25, -24, 35, 1], ![12, 6, 48, 6], ![17, -19, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -17, 38, 1], ![20, -28, 34, 2], ![23, -32, 31, 1], ![23, -23, 36, 1],
          ![17, -31, 32, 1], ![27, -9, 45, 9], ![16, -8, 44, 4], ![22, -31, 32, 1],
          ![20, -14, 40, 1], ![18, -32, 32, 2], ![18, -33, 31, 1], ![32, -21, 36, 1],
          ![18, -12, 41, 1], ![16, -23, 37, 1], ![0, 34, 68, 34], ![9, -11, 42, 1],
          ![15, -27, 36, 3], ![20, -26, 36, 2], ![18, -13, 41, 1], ![13, -17, 40, 1],
          ![14, -17, 40, 1], ![23, -27, 35, 1], ![42, -14, 42, 14], ![24, -36, 30, 3],
          ![34, -32, 31, 1], ![12, -12, 44, 4], ![23, -31, 33, 1], ![17, -33, 32, 1],
          ![20, -22, 38, 1], ![23, -13, 41, 1], ![46, -26, 32, 2], ![13, -23, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -23, 38, 1], ![18, -34, 32, 2], ![21, -33, 33, 3], ![19, -27, 36, 1],
          ![14, -19, 40, 1], ![19, -29, 35, 1], ![16, -8, 48, 8], ![14, -14, 42, 1],
          ![23, -27, 36, 1], ![42, -6, 42, 6], ![7, -12, 43, 1], ![10, -20, 40, 1],
          ![7, -9, 44, 1], ![15, -20, 40, 1], ![28, -12, 42, 2], ![30, -24, 37, 1],
          ![22, -26, 37, 1], ![8, -12, 44, 2], ![23, -28, 36, 1], ![20, -20, 40, 1],
          ![24, -24, 39, 3], ![25, -28, 36, 1], ![14, -12, 44, 2], ![5, -3, 46, 1],
          ![20, -18, 41, 1], ![8, -4, 48, 4], ![39, -21, 37, 1], ![12, -12, 45, 3],
          ![34, -24, 37, 1], ![14, -7, 49, 7], ![36, -34, 32, 2], ![16, -28, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -28, 36, 1], ![4, -8, 46, 2], ![34, -29, 35, 1], ![24, -36, 32, 1],
          ![12, -18, 42, 1], ![23, -26, 38, 1], ![0, 36, 72, 36], ![16, -18, 42, 1],
          ![15, -27, 38, 1], ![14, -28, 38, 2], ![15, -29, 37, 1], ![20, -27, 38, 1],
          ![10, -19, 42, 1], ![21, -27, 39, 3], ![20, -40, 30, 2], ![28, -26, 38, 1],
          ![12, -14, 44, 1], ![16, -32, 36, 2], ![15, -24, 40, 1], ![14, -22, 41, 1],
          ![0, 0, 55, 11], ![19, -24, 40, 1], ![26, -24, 40, 2], ![38, -23, 38, 1],
          ![21, -33, 36, 3], ![32, -8, 48, 8], ![19, -32, 36, 1], ![22, -38, 32, 1],
          ![15, -25, 40, 1], ![15, -23, 41, 1], ![48, -48, 20, 2], ![27, -33, 36, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -25, 40, 1], ![10, -18, 44, 2], ![12, -19, 43, 1], ![0, 37, 74, 37],
          ![19, -21, 42, 1], ![27, -37, 33, 1], ![28, -44, 28, 4], ![30, -28, 38, 1],
          ![18, -26, 40, 1], ![24, -22, 42, 2], ![9, -18, 45, 3], ![25, -33, 36, 1],
          ![8, -12, 46, 1], ![25, -18, 43, 1], ![24, -34, 36, 2], ![29, -39, 32, 1],
          ![28, -33, 36, 1], ![24, -36, 36, 6], ![28, -23, 41, 1], ![16, -23, 42, 1],
          ![17, -23, 42, 1], ![27, -41, 31, 1], ![14, -8, 48, 2], ![18, -12, 46, 1],
          ![0, 14, 56, 7], ![32, -28, 40, 4], ![23, -36, 35, 1], ![14, -26, 41, 1],
          ![24, -18, 45, 3], ![47, -22, 38, 1], ![28, -18, 44, 2], ![2, -4, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -36, 35, 1], ![0, 38, 76, 38], ![27, -33, 37, 1], ![24, -9, 48, 3],
          ![22, -32, 38, 1], ![19, -37, 35, 1], ![16, -24, 44, 4], ![15, -29, 40, 1],
          ![22, -4, 48, 1], ![20, -26, 42, 2], ![7, -13, 47, 1], ![52, -36, 31, 1],
          ![12, -16, 46, 1], ![20, -23, 43, 1], ![18, -18, 48, 6], ![33, -27, 40, 1],
          ![25, -29, 40, 1], ![28, -42, 32, 2], ![17, -26, 42, 1], ![9, -17, 46, 1],
          ![20, -28, 41, 1], ![24, -33, 39, 3], ![26, -16, 46, 2], ![10, -20, 45, 1],
          ![28, -33, 38, 1], ![20, -16, 48, 4], ![17, -34, 38, 1], ![24, -37, 36, 1],
          ![10, -18, 46, 1], ![13, -18, 46, 1], ![28, -22, 44, 2], ![14, 7, 56, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 39, 78, 39], ![16, -32, 40, 2], ![9, -16, 47, 1], ![23, -31, 40, 1],
          ![23, -17, 46, 1], ![18, -21, 45, 1], ![48, -16, 48, 16], ![18, -9, 54, 9],
          ![12, -24, 44, 1], ![26, -32, 40, 2], ![17, -24, 44, 1], ![18, -32, 40, 1],
          ![22, -28, 42, 1], ![23, -21, 45, 1], ![28, -44, 32, 2], ![32, -36, 37, 1],
          ![24, -32, 40, 1], ![14, -26, 44, 2], ![39, -18, 45, 3], ![40, -45, 30, 1],
          ![19, -29, 42, 1], ![19, -31, 41, 1], ![16, -22, 46, 2], ![16, -18, 47, 1],
          ![12, -21, 46, 1], ![0, 0, 60, 12], ![24, -31, 41, 1], ![17, -21, 46, 1],
          ![28, -36, 38, 1], ![15, -28, 43, 1], ![14, -18, 48, 2], ![14, -24, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -28, 43, 1], ![26, -34, 40, 2], ![13, -22, 46, 1], ![12, -17, 48, 1],
          ![12, -12, 51, 3], ![20, -19, 47, 1], ![20, -36, 40, 4], ![27, -37, 38, 1],
          ![24, -34, 40, 1], ![14, -24, 46, 2], ![15, -25, 45, 1], ![12, -21, 48, 3],
          ![13, -23, 46, 1], ![18, -33, 41, 1], ![20, -24, 46, 2], ![18, -23, 46, 1],
          ![24, -31, 42, 1], ![24, -32, 42, 2], ![25, -38, 38, 1], ![29, -21, 46, 1],
          ![27, -41, 36, 1], ![19, -21, 47, 1], ![54, -36, 36, 6], ![35, -37, 38, 1],
          ![25, -17, 48, 1], ![16, -8, 56, 8], ![49, -7, 49, 7], ![34, -34, 40, 1],
          ![30, -49, 30, 1], ![30, -27, 45, 3], ![38, -34, 40, 2], ![34, -41, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 41, 82, 41], ![40, -46, 32, 2], ![19, -27, 45, 1], ![17, -33, 42, 1],
          ![22, -29, 44, 1], ![33, -11, 55, 11], ![20, -32, 44, 4], ![30, -23, 46, 1],
          ![36, -9, 54, 9], ![46, -32, 40, 2], ![25, -44, 35, 1], ![38, -28, 43, 1],
          ![14, -26, 46, 1], ![17, -32, 43, 1], ![34, -18, 48, 2], ![30, -12, 51, 3],
          ![22, -32, 43, 1], ![20, -38, 40, 2], ![19, -24, 47, 1], ![20, -24, 47, 1],
          ![24, -34, 42, 1], ![51, -17, 51, 17], ![14, -28, 46, 2], ![14, -27, 46, 1],
          ![20, -22, 48, 1], ![32, -32, 44, 4], ![27, -48, 33, 3], ![22, -22, 48, 1],
          ![13, -23, 48, 1], ![23, -33, 43, 1], ![24, -32, 44, 2], ![18, -23, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -27, 46, 1], ![0, 42, 84, 42], ![19, -37, 41, 1], ![19, -11, 52, 1],
          ![14, -26, 47, 1], ![17, -26, 47, 1], ![60, -52, 24, 4], ![14, -19, 50, 1],
          ![20, -39, 40, 1], ![28, -18, 50, 2], ![30, -29, 45, 1], ![16, -13, 52, 1],
          ![6, -12, 54, 3], ![19, -16, 51, 1], ![20, -40, 40, 2], ![10, -20, 50, 1],
          ![20, -38, 41, 1], ![16, -16, 52, 2], ![27, -49, 33, 1], ![24, -9, 54, 3],
          ![34, -14, 50, 1], ![19, -17, 51, 1], ![16, -22, 50, 2], ![20, -20, 50, 1],
          ![23, -43, 38, 1], ![-4, 12, 60, 4], ![37, -26, 46, 1], ![16, -28, 47, 1],
          ![18, -32, 45, 1], ![9, -16, 52, 1], ![0, 0, 60, 6], ![12, -24, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -34, 44, 1], ![16, -2, 56, 2], ![39, -26, 46, 1], ![0, 43, 86, 43],
          ![14, -22, 50, 1], ![39, -24, 48, 3], ![0, 16, 64, 8], ![0, 0, 65, 13],
          ![15, -27, 48, 1], ![18, -12, 54, 2], ![25, -18, 51, 1], ![20, -27, 48, 1],
          ![40, -44, 37, 1], ![55, -39, 37, 1], ![24, -28, 48, 2], ![32, -44, 38, 1],
          ![36, -18, 51, 3], ![24, -36, 44, 2], ![31, -38, 42, 1], ![16, -18, 52, 1],
          ![18, -32, 46, 1], ![27, -37, 43, 1], ![46, -26, 46, 2], ![18, -24, 51, 3],
          ![28, -42, 40, 1], ![40, -52, 32, 4], ![23, -28, 48, 1], ![15, -19, 52, 1],
          ![28, -42, 42, 7], ![13, -22, 51, 1], ![32, -36, 44, 2], ![28, -32, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -29, 48, 1], ![12, -16, 54, 2], ![9, -18, 54, 3], ![30, -34, 45, 1],
          ![15, -25, 50, 1], ![24, -31, 47, 1], ![0, 44, 88, 44], ![30, -38, 43, 1],
          ![20, -25, 50, 1], ![54, -18, 54, 18], ![27, -31, 47, 1], ![28, -33, 46, 1],
          ![27, -29, 48, 1], ![20, -23, 51, 1], ![28, -44, 40, 2], ![30, -33, 46, 1],
          ![17, -21, 52, 1], ![28, -38, 44, 2], ![23, -23, 51, 1], ![24, -41, 42, 1],
          ![24, -18, 54, 3], ![32, -31, 47, 1], ![50, -40, 40, 2], ![22, -21, 52, 1],
          ![29, -41, 42, 1], ![16, 8, 64, 8], ![23, -43, 41, 1], ![21, -33, 48, 3],
          ![18, -27, 50, 1], ![22, -29, 49, 1], ![20, -36, 46, 2], ![14, -14, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -34, 45, 1], ![24, -48, 38, 2], ![27, -33, 47, 1], ![21, -21, 56, 7],
          ![22, -39, 44, 1], ![17, -32, 48, 1], ![36, -12, 60, 12], ![20, -34, 47, 1],
          ![22, -32, 48, 1], ![30, -36, 46, 2], ![17, -26, 51, 1], ![28, -27, 50, 1],
          ![24, -36, 46, 1], ![30, -27, 51, 3], ![40, -38, 44, 2], ![22, -26, 51, 1],
          ![32, -39, 44, 1], ![28, -24, 52, 2], ![29, -34, 47, 1], ![20, -33, 48, 1],
          ![19, -29, 50, 1], ![40, -43, 41, 1], ![10, -16, 56, 2], ![19, -37, 46, 1],
          ![36, -33, 48, 3], ![20, -36, 48, 4], ![25, -42, 43, 1], ![25, -29, 50, 1],
          ![37, -39, 44, 1], ![15, -23, 53, 1], ![6, -2, 60, 2], ![30, -21, 54, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![29, -37, 46, 1], ![26, -26, 52, 2], ![19, -36, 47, 1], ![14, -26, 52, 1],
          ![37, -43, 42, 1], ![28, -27, 51, 1], ![32, -48, 40, 4], ![12, -24, 53, 1],
          ![33, -37, 46, 1], ![24, -22, 54, 2], ![18, -9, 63, 9], ![14, -16, 56, 1],
          ![18, -31, 50, 1], ![37, -42, 43, 1], ![0, 46, 92, 46], ![22, -24, 53, 1],
          ![23, -31, 50, 1], ![24, -12, 60, 6], ![20, -19, 55, 1], ![10, -20, 55, 1],
          ![14, -17, 56, 1], ![15, -20, 55, 1], ![38, -18, 54, 2], ![38, -33, 48, 1],
          ![28, -31, 50, 1], ![28, -44, 44, 4], ![23, -41, 45, 1], ![18, -36, 48, 1],
          ![30, -42, 45, 3], ![23, -36, 48, 1], ![0, 0, 70, 14], ![22, -38, 47, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -26, 53, 1], ![40, -48, 40, 2], ![57, -19, 57, 19], ![36, -54, 36, 3],
          ![28, -32, 50, 1], ![25, -20, 55, 1], ![56, -8, 56, 8], ![15, -29, 52, 1],
          ![48, -52, 36, 1], ![14, -26, 54, 2], ![15, -27, 53, 1], ![32, -34, 49, 1],
          ![18, -22, 55, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Witnesses :
    Fin 28 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block027Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206_checked :
    ∀ b : Fin 28,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Block027_checked

/-- The checked finite certificate for representative 206. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative206_checked

/-- Escalation code for representative 207. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative207Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 4, 3)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative207_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative207Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 207. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative207Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 1, 1], ![2, 0, 2, 2], ![1, 4, 2, 1], ![3, 0, 3, 3], ![0, 1, 5, 1],
          ![5, 4, 2, 1], ![4, 0, 4, 4], ![5, -5, 3, 1], ![3, -1, 6, 1], ![2, 8, 4, 2],
          ![8, -2, 5, 1], ![5, -5, 5, 1], ![5, -1, 7, 1], ![9, 0, 6, 1], ![6, 0, 6, 6],
          ![4, -7, 5, 1], ![1, 1, 9, 1], ![0, 2, 10, 2], ![10, -2, 7, 1], ![7, 0, 7, 7],
          ![0, 1, 10, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative207Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative207Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative207Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 207. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative207Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative207Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative207_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative207Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative207Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative207Block000_checked

/-- The checked finite certificate for representative 207. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative207 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative207Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative207_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative207Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative207_checked

/-- Escalation code for representative 208. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 4, 4)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 208. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 1, 1], ![0, 0, 2, 2], ![1, -1, 3, 1], ![0, 0, 3, 3], ![3, -1, 4, 1],
          ![5, -5, 1, 1], ![0, 0, 4, 4], ![0, 0, 6, 1], ![1, -1, 6, 1], ![2, -2, 6, 2],
          ![5, -4, 5, 1], ![8, -5, 4, 1], ![2, -4, 6, 1], ![3, -6, 5, 1], ![0, 0, 6, 6],
          ![2, -4, 7, 1], ![5, -1, 8, 1], ![6, -2, 8, 2], ![3, 0, 9, 1], ![0, 0, 7, 7],
          ![10, -6, 6, 1], ![3, -3, 9, 3], ![10, -10, 2, 2], ![3, -1, 10, 1],
          ![6, -6, 8, 1], ![0, 0, 8, 8], ![2, 1, 11, 1], ![10, -6, 8, 1], ![4, -4, 10, 1],
          ![5, -1, 11, 1], ![0, 0, 12, 2], ![6, -11, 6, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 208. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 9, 9], ![2, -2, 12, 2], ![7, -8, 9, 1], ![4, -7, 10, 1], ![0, 6, 13, 1],
          ![11, -8, 9, 1], ![4, -4, 12, 4], ![9, -3, 12, 3], ![16, -11, 6, 1],
          ![10, -8, 10, 2], ![1, 2, 14, 1], ![9, -9, 10, 1], ![6, -8, 11, 1],
          ![5, -10, 10, 1], ![16, -10, 8, 2], ![10, -10, 10, 1], ![0, 0, 11, 11],
          ![4, -8, 12, 2], ![15, -15, 3, 3], ![7, -3, 14, 1], ![14, -13, 8, 1],
          ![6, -7, 13, 1], ![6, -12, 10, 2], ![7, -5, 14, 1], ![4, -8, 13, 1],
          ![0, 0, 12, 12], ![9, -8, 13, 1], ![1, -1, 16, 1], ![6, -7, 14, 1],
          ![5, -5, 15, 1], ![4, -8, 14, 2], ![6, -8, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 208. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -7, 14, 1], ![10, -2, 16, 2], ![9, -12, 12, 1], ![0, 0, 13, 13], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 208. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Witnesses :
    Fin 3 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Block002Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208_checked :
    ∀ b : Fin 3,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Block002_checked

/-- The checked finite certificate for representative 208. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative208_checked

/-- Escalation code for representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 4, 5)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 1, 1, 1], ![0, 2, 2, 2], ![2, 0, 3, 1], ![0, 3, 3, 3], ![2, -1, 4, 1],
          ![0, 0, 5, 1], ![0, 4, 4, 4], ![3, -2, 5, 1], ![2, 0, 6, 1], ![4, 0, 6, 2],
          ![4, -4, 5, 1], ![4, -6, 4, 1], ![3, -1, 7, 1], ![5, -4, 6, 1], ![0, 6, 6, 6],
          ![2, -1, 8, 1], ![4, -7, 5, 1], ![4, -2, 8, 2], ![0, 0, 9, 1], ![0, 7, 7, 7],
          ![3, -6, 7, 1], ![6, 0, 9, 3], ![0, 0, 10, 2], ![7, -5, 8, 1], ![4, -6, 8, 1],
          ![0, 8, 8, 8], ![11, -4, 8, 1], ![10, -9, 6, 1], ![3, 0, 11, 1],
          ![5, -4, 10, 1], ![6, -4, 10, 2], ![5, -7, 9, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 9, 9, 9], ![4, 0, 12, 2], ![4, -8, 9, 1], ![8, -6, 10, 1], ![3, -5, 11, 1],
          ![2, 4, 13, 1], ![8, 0, 12, 4], ![6, -3, 12, 3], ![2, -1, 13, 1],
          ![8, -8, 10, 2], ![14, -8, 9, 1], ![7, -1, 13, 1], ![9, -9, 10, 1],
          ![14, -4, 11, 1], ![8, -12, 8, 2], ![4, -1, 14, 1], ![0, 11, 11, 11],
          ![6, -2, 14, 2], ![0, 0, 15, 3], ![15, -9, 10, 1], ![7, -10, 11, 1],
          ![17, -16, 4, 1], ![10, -8, 12, 2], ![5, -5, 14, 1], ![0, 3, 16, 1],
          ![0, 12, 12, 12], ![13, -12, 10, 1], ![10, -5, 14, 1], ![7, -12, 11, 1],
          ![10, -12, 11, 1], ![4, -2, 16, 2], ![9, -4, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![4, -8, 14, 1], ![8, -14, 10, 2], ![9, -8, 14, 1], ![0, 13, 13, 13],
          ![9, -6, 15, 3], ![12, -16, 9, 1], ![8, -4, 16, 4], ![7, -5, 16, 1],
          ![8, -5, 16, 1], ![0, 0, 18, 2], ![20, 8, 11, 1], ![6, 0, 18, 3],
          ![5, -7, 16, 1], ![13, -20, 6, 1], ![0, 14, 14, 14], ![5, -10, 15, 1],
          ![7, -1, 18, 1], ![6, -12, 14, 2], ![19, -8, 14, 1], ![5, -9, 16, 1],
          ![8, -11, 15, 1], ![20, -4, 15, 1], ![12, 0, 18, 6], ![15, -10, 15, 1],
          ![8, -10, 16, 1], ![0, 0, 20, 4], ![11, -4, 18, 1], ![12, -10, 16, 1],
          ![13, -12, 15, 1], ![12, -12, 15, 3], ![14, -10, 16, 2], ![3, -1, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![5, -5, 19, 1], ![8, -12, 16, 2], ![17, 0, 18, 1], ![12, -12, 16, 1],
          ![7, -6, 19, 1], ![9, -16, 14, 1], ![0, 16, 16, 16], ![7, -7, 19, 1],
          ![12, -18, 12, 3], ![22, -8, 16, 2], ![4, -8, 19, 1], ![10, -14, 16, 1],
          ![9, -8, 19, 1], ![8, -16, 15, 1], ![20, -18, 12, 2], ![9, -3, 21, 3],
          ![4, -7, 20, 1], ![6, 0, 22, 2], ![14, -8, 19, 1], ![0, 17, 17, 17],
          ![9, -4, 21, 1], ![14, 0, 21, 7], ![10, -8, 20, 2], ![7, -11, 19, 1],
          ![5, -9, 20, 1], ![12, -8, 20, 4], ![15, -12, 18, 3], ![7, -7, 21, 1],
          ![7, -12, 19, 1], ![10, -12, 19, 1], ![10, -14, 18, 2], ![15, -17, 16, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -19, 15, 1], ![0, 18, 18, 18], ![22, -20, 13, 1], ![8, -6, 22, 1],
          ![9, -9, 21, 1], ![14, -24, 11, 1], ![8, 0, 24, 4], ![7, -10, 21, 1],
          ![12, -1, 23, 1], ![8, -16, 18, 2], ![13, -12, 20, 1], ![14, -16, 18, 1],
          ![6, -3, 24, 3], ![28, -16, 15, 1], ![16, -12, 20, 2], ![9, -6, 23, 1],
          ![0, 19, 19, 19], ![6, -10, 22, 2], ![10, -12, 21, 1], ![12, -21, 15, 3],
          ![13, -24, 13, 1], ![14, -16, 19, 1], ![4, 8, 26, 2], ![8, -11, 22, 1],
          ![4, -6, 24, 1], ![16, 0, 24, 8], ![10, 0, 25, 1], ![13, -11, 22, 1],
          ![9, -14, 21, 1], ![4, -4, 25, 1], ![12, -6, 24, 6], ![9, -18, 19, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![4, -8, 24, 1], ![4, -2, 26, 2], ![9, -8, 24, 1], ![9, -17, 20, 1],
          ![13, -15, 21, 1], ![0, 0, 27, 3], ![16, -16, 20, 4], ![19, -18, 19, 1],
          ![4, -7, 25, 1], ![28, -16, 18, 2], ![5, -4, 26, 1], ![10, -10, 24, 1],
          ![19, -17, 20, 1], ![10, -20, 19, 1], ![14, -2, 26, 2], ![9, -11, 24, 1],
          ![0, 21, 21, 21], ![18, -18, 20, 2], ![19, -24, 16, 1], ![8, -16, 22, 1],
          ![11, -14, 23, 1], ![13, -16, 22, 1], ![28, -8, 22, 2], ![9, -18, 21, 3],
          ![10, -20, 20, 1], ![16, -24, 16, 4], ![15, -20, 20, 1], ![8, -11, 25, 1],
          ![10, -19, 21, 1], ![17, -12, 24, 1], ![8, -2, 28, 2], ![9, -16, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -21, 20, 1], ![0, 22, 22, 22], ![18, 0, 27, 9], ![8, -10, 26, 1],
          ![13, -20, 21, 1], ![14, -12, 25, 1], ![12, -4, 28, 4], ![17, -20, 21, 1],
          ![14, -22, 20, 1], ![0, 0, 30, 6], ![11, -4, 28, 1], ![4, -6, 28, 1],
          ![9, -14, 25, 1], ![7, -12, 26, 1], ![30, -18, 20, 2], ![25, -19, 21, 1],
          ![12, -12, 26, 1], ![14, -20, 22, 2], ![17, -16, 24, 1], ![0, 23, 23, 23],
          ![21, -15, 24, 3], ![19, -16, 24, 1], ![34, -32, 8, 2], ![14, -7, 28, 7],
          ![17, -17, 24, 1], ![20, -16, 24, 4], ![24, -12, 25, 1], ![12, -18, 24, 3],
          ![13, -20, 23, 1], ![28, -20, 21, 1], ![10, -10, 28, 2], ![8, -15, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![4, -4, 30, 1], ![0, 6, 32, 2], ![4, -8, 29, 1], ![7, -11, 28, 1], ![9, -11, 28, 1],
          ![25, -24, 20, 1], ![0, 24, 24, 24], ![19, -24, 21, 1], ![10, -20, 24, 1],
          ![26, -24, 20, 2], ![15, -20, 24, 1], ![18, -26, 20, 1], ![5, -10, 29, 1],
          ![33, -12, 24, 3], ![20, -10, 28, 2], ![14, -19, 25, 1], ![12, -21, 24, 1],
          ![14, -24, 22, 2], ![27, 0, 28, 1], ![17, -21, 24, 1], ![15, -10, 29, 1],
          ![10, -20, 25, 1], ![20, -24, 22, 2], ![7, -12, 29, 1], ![30, -27, 18, 3],
          ![8, -4, 32, 4], ![12, -12, 29, 1], ![8, -15, 28, 1], ![13, -24, 23, 1],
          ![16, -24, 23, 1], ![18, -8, 30, 2], ![9, 0, 33, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -11, 29, 1], ![8, -16, 28, 2], ![9, -16, 28, 1], ![12, -20, 26, 1],
          ![18, -15, 28, 1], ![8, 0, 33, 1], ![16, -28, 20, 4], ![10, -9, 31, 1],
          ![18, -20, 26, 1], ![18, -16, 28, 2], ![15, -12, 30, 3], ![14, -12, 30, 1],
          ![14, -9, 31, 1], ![7, 4, 34, 1], ![0, 26, 26, 26], ![17, -26, 23, 1],
          ![0, 0, 34, 1], ![18, -12, 30, 6], ![0, 0, 35, 7], ![12, -22, 26, 1],
          ![8, -5, 33, 1], ![30, -20, 25, 1], ![24, -32, 18, 2], ![15, -24, 25, 1],
          ![10, -17, 29, 1], ![16, -8, 32, 8], ![27, -20, 26, 1], ![15, -17, 29, 1],
          ![15, -21, 27, 3], ![23, -12, 30, 1], ![14, -10, 32, 2], ![9, -18, 29, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -16, 30, 1], ![16, -10, 32, 2], ![22, 0, 33, 11], ![0, 27, 27, 27],
          ![13, -11, 32, 1], ![15, -24, 26, 1], ![0, 0, 36, 4], ![9, -17, 30, 1],
          ![12, -21, 28, 1], ![40, 16, 22, 2], ![22, -12, 31, 1], ![13, -15, 31, 1],
          ![7, -7, 34, 1], ![23, -20, 28, 1], ![12, 0, 36, 6], ![17, -25, 26, 1],
          ![7, -11, 33, 1], ![10, -14, 32, 2], ![9, -8, 34, 1], ![12, -11, 33, 1],
          ![18, -27, 25, 1], ![12, -24, 27, 3], ![26, -40, 12, 2], ![10, -17, 31, 1],
          ![12, -17, 31, 1], ![0, 28, 28, 28], ![14, -4, 35, 1], ![24, -27, 25, 1],
          ![4, -7, 35, 1], ![34, -24, 25, 1], ![10, -20, 30, 2], ![20, -19, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -18, 30, 3], ![14, -2, 36, 2], ![13, -24, 28, 1], ![16, -24, 28, 1],
          ![11, -14, 33, 1], ![32, -32, 21, 1], ![12, -24, 28, 4], ![9, -15, 33, 3],
          ![14, -19, 31, 1], ![38, -16, 28, 2], ![33, -20, 28, 1], ![13, -25, 28, 1],
          ![13, -15, 33, 1], ![15, -12, 34, 1], ![10, -18, 32, 2], ![13, -20, 31, 1],
          ![0, 29, 29, 29], ![16, -22, 30, 2], ![6, 12, 39, 3], ![18, -22, 30, 1],
          ![23, -25, 28, 1], ![3, 0, 38, 1], ![40, -8, 30, 2], ![17, -16, 33, 1],
          ![5, -9, 36, 1], ![24, 0, 36, 12], ![22, -20, 31, 1], ![10, -15, 34, 1],
          ![13, -12, 35, 1], ![14, -12, 35, 1], ![30, -20, 30, 2], ![15, -15, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -30, 26, 1], ![16, -20, 32, 2], ![9, -16, 34, 1], ![12, -16, 34, 1],
          ![18, -9, 36, 9], ![19, -24, 30, 1], ![0, 0, 40, 8], ![19, -26, 29, 1],
          ![11, -19, 33, 1], ![22, -8, 36, 2], ![7, -12, 36, 1], ![6, -3, 39, 3],
          ![18, -21, 32, 1], ![23, -36, 22, 1], ![24, -20, 32, 2], ![17, -27, 29, 1],
          ![29, -33, 24, 1], ![26, -24, 30, 2], ![14, -24, 31, 1], ![14, -18, 34, 1],
          ![21, -14, 35, 7], ![18, -20, 33, 1], ![24, -24, 30, 6], ![25, -25, 30, 1],
          ![10, -14, 36, 1], ![28, -20, 32, 4], ![22, -36, 23, 1], ![9, -17, 35, 1],
          ![17, -21, 33, 1], ![42, -24, 27, 3], ![6, -2, 40, 2], ![25, -24, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 31, 31, 31], ![10, -10, 38, 2], ![37, -40, 18, 1], ![22, -21, 33, 1],
          ![19, -17, 35, 1], ![29, -16, 34, 1], ![16, -24, 32, 4], ![18, -15, 36, 1],
          ![21, -3, 39, 3], ![34, 0, 36, 2], ![4, -8, 39, 1], ![10, -19, 35, 1],
          ![12, -11, 38, 1], ![9, -4, 40, 1], ![24, -24, 32, 2], ![27, -27, 30, 3],
          ![17, -27, 31, 1], ![14, -12, 38, 2], ![14, -8, 39, 1], ![12, -22, 34, 1],
          ![13, -24, 33, 1], ![26, 0, 39, 13], ![18, -32, 28, 2], ![19, -11, 38, 1],
          ![18, -26, 32, 1], ![0, 32, 32, 32], ![42, -12, 33, 3], ![14, 0, 42, 7],
          ![7, -11, 39, 1], ![4, -4, 41, 1], ![14, -14, 38, 2], ![14, -19, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -19, 36, 1], ![24, -36, 24, 6], ![10, -4, 41, 1], ![16, -14, 38, 1],
          ![8, -15, 38, 1], ![20, -32, 29, 1], ![44, -16, 32, 4], ![29, -31, 29, 1],
          ![28, -26, 32, 1], ![8, -16, 38, 2], ![17, -20, 36, 1], ![18, -20, 36, 1],
          ![12, -3, 42, 3], ![35, -12, 36, 1], ![20, -28, 32, 2], ![17, -30, 31, 1],
          ![15, -25, 34, 1], ![18, -16, 38, 2], ![17, -16, 38, 1], ![0, 33, 33, 33],
          ![20, -25, 34, 1], ![19, -32, 30, 1], ![16, -32, 30, 2], ![27, -26, 33, 1],
          ![12, -22, 36, 1], ![40, -36, 24, 4], ![13, -12, 40, 1], ![14, -12, 40, 1],
          ![19, -24, 35, 1], ![20, -24, 35, 1], ![18, -6, 42, 6], ![9, -16, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -26, 34, 1], ![8, -14, 40, 2], ![14, -16, 39, 1], ![24, -26, 34, 1],
          ![11, -19, 38, 1], ![0, 0, 45, 9], ![12, 0, 44, 4], ![10, -17, 39, 1],
          ![12, -17, 39, 1], ![28, -16, 38, 2], ![27, -36, 28, 1], ![14, -24, 36, 1],
          ![13, -26, 35, 1], ![13, -20, 38, 1], ![0, 34, 34, 34], ![9, -18, 39, 1],
          ![45, -27, 30, 3], ![18, -8, 42, 2], ![30, -24, 35, 1], ![8, -16, 40, 1],
          ![23, -26, 35, 1], ![13, -16, 40, 1], ![28, 0, 42, 14], ![21, -30, 33, 3],
          ![18, -27, 35, 1], ![20, -16, 40, 4], ![23, -20, 38, 1], ![9, -17, 40, 1],
          ![22, -25, 36, 1], ![48, -36, 25, 1], ![14, -22, 38, 2], ![24, -27, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -15, 41, 1], ![10, -18, 40, 2], ![51, -48, 12, 3], ![24, -31, 33, 1],
          ![19, -17, 40, 1], ![23, -16, 40, 1], ![24, -16, 40, 8], ![17, -15, 41, 1],
          ![27, -31, 33, 1], ![30, -24, 36, 6], ![48, -40, 23, 1], ![22, -35, 31, 1],
          ![10, -19, 40, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Witnesses :
    Fin 16 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block015Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209_checked :
    ∀ b : Fin 16,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Block015_checked

/-- The checked finite certificate for representative 209. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative209_checked

/-- Escalation code for representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 4, 6)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![1, -2, 2, 1], ![0, 0, 0, 3], ![4, -2, 3, 1],
          ![0, 1, 5, 1], ![0, 0, 0, 4], ![5, -3, 4, 1], ![4, -4, 4, 1], ![2, -4, 4, 2],
          ![1, -2, 6, 1], ![0, 0, 7, 1], ![6, -2, 6, 1], ![1, -2, 7, 1], ![0, 0, 0, 6],
          ![6, -2, 7, 1], ![4, 0, 8, 1], ![8, -4, 6, 2], ![0, 1, 9, 1], ![0, 0, 0, 7],
          ![6, -7, 6, 1], ![3, -6, 6, 3], ![0, 2, 10, 2], ![6, -5, 8, 1], ![4, 1, 10, 1],
          ![0, 0, 0, 8], ![5, -8, 7, 1], ![4, -7, 8, 1], ![11, -5, 8, 1], ![6, -9, 7, 1],
          ![10, -6, 8, 2], ![10, 0, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 9], ![8, -8, 8, 2], ![3, -6, 10, 1], ![12, -8, 8, 1], ![8, -8, 9, 1],
          ![-1, 3, 13, 1], ![4, -8, 8, 4], ![12, -6, 9, 3], ![6, -12, 7, 1],
          ![2, -4, 12, 2], ![11, -12, 7, 1], ![5, -9, 10, 1], ![10, -3, 12, 1],
          ![9, -12, 8, 1], ![0, 0, 14, 2], ![10, -5, 12, 1], ![0, 0, 0, 11],
          ![12, -4, 12, 2], ![0, 3, 15, 3], ![3, -3, 14, 1], ![5, -3, 14, 1],
          ![4, 1, 15, 1], ![2, -4, 14, 2], ![6, -9, 12, 1], ![4, -5, 14, 1],
          ![0, 0, 0, 12], ![13, -8, 12, 1], ![9, -5, 14, 1], ![8, -2, 15, 1],
          ![5, -4, 15, 1], ![12, -4, 14, 2], ![12, -8, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -15, 8, 1], ![8, 0, 16, 2], ![3, -6, 15, 1], ![0, 0, 0, 13], ![15, -9, 12, 3],
          ![4, -7, 15, 1], ![16, -8, 12, 4], ![10, -9, 14, 1], ![8, -13, 12, 1],
          ![0, 2, 18, 2], ![9, -10, 14, 1], ![12, -12, 12, 3], ![14, -9, 14, 1],
          ![8, -3, 17, 1], ![0, 0, 0, 14], ![8, -4, 17, 1], ![9, -17, 10, 1],
          ![12, -14, 12, 2], ![19, -2, 15, 1], ![16, -14, 12, 1], ![6, -3, 18, 1],
          ![8, -11, 15, 1], ![6, -12, 12, 6], ![10, -13, 14, 1], ![4, -5, 18, 1],
          ![0, 4, 20, 4], ![9, -12, 15, 1], ![9, -5, 18, 1], ![10, -14, 14, 1],
          ![3, -6, 18, 3], ![12, -10, 16, 2], ![14, -14, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -7, 18, 1], ![8, 2, 20, 2], ![6, -5, 19, 1], ![10, -10, 17, 1],
          ![10, -14, 15, 1], ![20, -3, 17, 1], ![0, 0, 0, 16], ![14, -14, 15, 1],
          ![0, 0, 21, 3], ![10, -16, 14, 2], ![15, -3, 19, 1], ![5, -5, 20, 1],
          ![23, -13, 14, 1], ![11, -10, 18, 1], ![8, -14, 16, 2], ![18, -6, 18, 3],
          ![8, -6, 20, 1], ![22, -10, 16, 2], ![10, -9, 19, 1], ![0, 0, 0, 17],
          ![6, -10, 19, 1], ![7, -14, 14, 7], ![12, -18, 14, 2], ![15, -5, 20, 1],
          ![20, -20, 12, 1], ![20, -12, 16, 4], ![3, -6, 21, 3], ![9, -9, 20, 1],
          ![10, -9, 20, 1], ![19, -17, 15, 1], ![20, 0, 20, 2], ![8, -4, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -10, 20, 1], ![0, 0, 0, 18], ![3, -2, 23, 1], ![8, -11, 20, 1],
          ![9, -15, 18, 1], ![23, -17, 15, 1], ![16, -16, 16, 4], ![6, -7, 22, 1],
          ![8, -12, 20, 1], ![6, -12, 20, 2], ![15, -20, 15, 1], ![11, -7, 22, 1],
          ![18, -6, 21, 3], ![15, -14, 19, 1], ![24, -16, 16, 2], ![6, -9, 22, 1],
          ![0, 0, 0, 19], ![16, -16, 18, 2], ![4, -7, 23, 1], ![12, 0, 24, 3],
          ![0, 0, 25, 1], ![19, -12, 20, 1], ![-2, 6, 26, 2], ![12, -18, 18, 1],
          ![10, -4, 24, 1], ![8, -16, 16, 8], ![11, -8, 23, 1], ![12, -8, 23, 1],
          ![11, -5, 24, 1], ![14, -25, 13, 1], ![24, -12, 18, 6], ![6, -10, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -14, 20, 1], ![12, -24, 14, 2], ![5, -8, 24, 1], ![8, -13, 22, 1],
          ![10, -13, 22, 1], ![0, 3, 27, 3], ![4, -8, 24, 4], ![14, -17, 20, 1],
          ![9, -9, 24, 1], ![22, -24, 14, 2], ![9, -12, 23, 1], ![6, -10, 24, 1],
          ![18, -17, 20, 1], ![13, -12, 23, 1], ![10, -18, 20, 2], ![10, -15, 22, 1],
          ![0, 0, 0, 21], ![20, -6, 24, 2], ![15, -23, 17, 1], ![15, -15, 22, 1],
          ![14, -19, 20, 1], ![10, -9, 25, 1], ![18, -24, 16, 2], ![18, -21, 18, 3],
          ![24, -17, 20, 1], ![0, 0, 28, 4], ![14, -9, 25, 1], ![8, -13, 24, 1],
          ![11, -17, 22, 1], ![8, -11, 25, 1], ![20, -10, 24, 2], ![33, -11, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -17, 22, 1], ![0, 0, 0, 22], ![9, -18, 18, 9], ![16, -7, 26, 1],
          ![6, -3, 28, 1], ![15, -18, 22, 1], ![24, -8, 24, 4], ![9, -15, 24, 1],
          ![11, -15, 24, 1], ![0, 6, 30, 6], ![14, -17, 23, 1], ![10, -8, 27, 1],
          ![20, -18, 22, 1], ![6, -9, 27, 1], ![6, -6, 28, 2], ![6, -12, 26, 1],
          ![28, -12, 23, 1], ![10, -6, 28, 2], ![5, -10, 27, 1], ![0, 0, 0, 23],
          ![18, -15, 24, 3], ![23, -11, 25, 1], ![8, 2, 30, 2], ![28, -14, 21, 7],
          ![23, -19, 22, 1], ![4, -8, 28, 4], ![15, -24, 20, 1], ![12, 3, 30, 3],
          ![22, -18, 23, 1], ![11, -20, 23, 1], ![12, -18, 24, 2], ![18, -27, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -10, 28, 1], ![8, -10, 28, 2], ![14, -5, 29, 1], ![37, -33, 8, 1],
          ![14, -19, 24, 1], ![26, -25, 19, 1], ![0, 0, 0, 24], ![10, -8, 29, 1],
          ![30, -24, 19, 1], ![26, -16, 24, 2], ![11, -20, 24, 1], ![8, -12, 28, 1],
          ![18, -23, 22, 1], ![15, -24, 21, 3], ![18, -10, 28, 2], ![11, -17, 26, 1],
          ![14, -12, 28, 1], ![16, -4, 30, 2], ![15, -19, 25, 1], ![12, -13, 28, 1],
          ![18, -24, 22, 1], ![12, -23, 23, 1], ![10, -8, 30, 2], ![10, -20, 25, 1],
          ![12, -21, 24, 3], ![24, -8, 28, 4], ![19, -9, 29, 1], ![21, -17, 26, 1],
          ![18, -6, 30, 1], ![11, -17, 27, 1], ![24, -16, 26, 2], ![33, -15, 24, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -3, 32, 1], ![32, -30, 16, 2], ![11, -7, 31, 1], ![8, -11, 30, 1],
          ![10, -18, 27, 1], ![13, -18, 27, 1], ![16, 0, 32, 4], ![13, -11, 30, 1],
          ![14, -22, 25, 1], ![6, -12, 30, 2], ![18, -27, 21, 3], ![9, -17, 28, 1],
          ![21, -15, 28, 1], ![11, -15, 29, 1], ![0, 0, 0, 26], ![18, -11, 30, 1],
          ![20, -24, 24, 1], ![30, -18, 24, 6], ![0, 7, 35, 7], ![10, -20, 27, 1],
          ![14, -25, 24, 1], ![11, -22, 26, 1], ![8, -14, 30, 2], ![16, -22, 26, 1],
          ![6, -12, 31, 1], ![32, -16, 24, 8], ![11, -12, 31, 1], ![20, -20, 27, 1],
          ![30, 0, 30, 3], ![21, -22, 26, 1], ![20, -18, 28, 2], ![36, -24, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -15, 30, 1], ![16, -26, 24, 2], ![11, -22, 22, 11], ![0, 0, 0, 27],
          ![24, -24, 25, 1], ![25, -20, 27, 1], ![0, 4, 36, 4], ![12, -8, 33, 1],
          ![6, -12, 32, 1], ![18, -20, 28, 2], ![11, -12, 32, 1], ![13, -17, 30, 1],
          ![14, -17, 30, 1], ![15, -23, 27, 1], ![24, -24, 24, 6], ![10, -13, 32, 1],
          ![16, -12, 32, 1], ![28, -18, 28, 2], ![20, -23, 27, 1], ![14, -22, 28, 1],
          ![16, -20, 29, 1], ![9, -18, 30, 3], ![16, -6, 34, 2], ![16, -30, 23, 1],
          ![18, -24, 27, 1], ![0, 0, 0, 28], ![11, -17, 31, 1], ![12, -23, 28, 1],
          ![10, -15, 32, 1], ![24, -27, 25, 1], ![16, -8, 34, 2], ![14, -9, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -24, 24, 3], ![18, -34, 20, 2], ![28, -23, 27, 1], ![16, -27, 26, 1],
          ![22, -23, 28, 1], ![28, -27, 25, 1], ![24, -28, 24, 4], ![24, -24, 27, 3],
          ![20, -15, 32, 1], ![38, -4, 30, 2], ![19, -29, 25, 1], ![24, -30, 24, 1],
          ![26, -23, 28, 1], ![11, -15, 33, 1], ![32, -28, 24, 2], ![26, -27, 26, 1],
          ![0, 0, 0, 29], ![12, -6, 36, 2], ![-3, 9, 39, 3], ![13, -13, 34, 1],
          ![14, -24, 29, 1], ![8, -11, 35, 1], ![16, -22, 30, 2], ![10, -14, 34, 1],
          ![18, -18, 32, 1], ![12, -24, 24, 12], ![22, -33, 23, 1], ![8, -12, 35, 1],
          ![26, -25, 28, 1], ![14, -25, 29, 1], ![20, -26, 28, 2], ![18, -19, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -12, 35, 1], ![8, -10, 36, 2], ![11, -22, 31, 1], ![12, -18, 33, 1],
          ![36, -18, 27, 9], ![25, -28, 27, 1], ![0, 8, 40, 8], ![36, -20, 29, 1],
          ![23, -27, 28, 1], ![18, -24, 30, 2], ![21, -22, 31, 1], ![18, -36, 21, 3],
          ![14, -14, 35, 1], ![15, -14, 35, 1], ![18, -10, 36, 2], ![24, -24, 30, 1],
          ![22, -28, 28, 1], ![20, -28, 28, 2], ![23, -12, 35, 1], ![24, -15, 34, 1],
          ![35, -21, 28, 7], ![13, -18, 34, 1], ![6, -12, 36, 6], ![16, -32, 26, 1],
          ![20, -39, 20, 1], ![24, -20, 32, 4], ![5, -4, 39, 1], ![33, -33, 24, 1],
          ![10, -19, 34, 1], ![33, -36, 21, 3], ![28, -28, 28, 2], ![18, -23, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 31], ![16, -14, 36, 2], ![31, -28, 28, 1], ![19, -27, 30, 1],
          ![22, -3, 38, 1], ![13, -24, 32, 1], ![16, 4, 40, 4], ![16, -20, 34, 1],
          ![15, -27, 30, 3], ![12, -10, 38, 2], ![36, -35, 23, 1], ![31, -35, 24, 1],
          ![14, -10, 38, 1], ![12, -23, 33, 1], ![20, -20, 34, 2], ![30, -9, 36, 3],
          ![16, -30, 29, 1], ![20, -28, 30, 2], ![16, -27, 31, 1], ![20, -25, 32, 1],
          ![24, -20, 34, 1], ![13, -26, 26, 13], ![40, -6, 34, 2], ![19, -29, 30, 1],
          ![20, -29, 30, 1], ![0, 0, 0, 32], ![27, -36, 24, 3], ![28, -28, 28, 7],
          ![38, -6, 35, 1], ![46, -33, 23, 1], ![28, -28, 30, 2], ![13, -23, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -23, 34, 1], ![0, 0, 42, 6], ![31, -24, 32, 1], ![16, -27, 32, 1],
          ![22, -33, 28, 1], ![23, -37, 25, 1], ![20, -32, 28, 4], ![9, -15, 38, 1],
          ![11, -15, 38, 1], ![30, -6, 38, 2], ![20, -35, 27, 1], ![10, -18, 37, 1],
          ![30, -15, 36, 3], ![15, -28, 32, 1], ![10, -10, 40, 2], ![26, -27, 32, 1],
          ![20, -28, 32, 1], ![46, -26, 28, 2], ![18, -33, 29, 1], ![0, 0, 0, 33],
          ![10, -14, 39, 1], ![23, -33, 29, 1], ![22, -20, 36, 2], ![18, -32, 30, 1],
          ![16, -29, 32, 1], ![16, -28, 32, 4], ![9, -12, 40, 1], ![14, -24, 35, 1],
          ![10, -20, 37, 1], ![24, -27, 33, 1], ![36, -12, 36, 6], ![16, -28, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -24, 35, 1], ![16, -12, 40, 2], ![23, -19, 37, 1], ![37, -33, 28, 1],
          ![22, -28, 33, 1], ![0, 9, 45, 9], ![44, -20, 32, 4], ![23, -17, 38, 1],
          ![16, -32, 31, 1], ![20, -18, 38, 2], ![21, -32, 31, 1], ![14, -14, 40, 1],
          ![22, -18, 38, 1], ![24, -35, 29, 1], ![0, 0, 0, 34], ![10, -15, 40, 1],
          ![9, -9, 42, 3], ![12, -20, 38, 2], ![29, -24, 35, 1], ![15, -15, 40, 1],
          ![20, -28, 34, 1], ![15, -18, 39, 1], ![14, -28, 28, 14], ![15, -9, 42, 3],
          ![29, -17, 38, 1], ![24, -36, 28, 4], ![29, -34, 30, 1], ![24, -30, 33, 1],
          ![15, -29, 34, 1], ![15, -19, 39, 1], ![30, -10, 40, 2], ![24, -20, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -17, 40, 1], ![40, -40, 24, 2], ![12, 3, 45, 3], ![24, -29, 34, 1],
          ![18, -24, 37, 1], ![31, -18, 38, 1], ![40, -24, 32, 8], ![16, -30, 34, 1],
          ![36, -32, 31, 1], ![6, -12, 42, 6], ![21, -30, 34, 1], ![12, -23, 38, 1],
          ![18, -32, 33, 1], ![21, -20, 39, 1], ![18, -18, 40, 2], ![10, -19, 40, 1],
          ![28, -33, 32, 1], ![20, -18, 40, 2], ![11, -14, 42, 1], ![24, -20, 39, 1],
          ![18, -27, 36, 3], ![21, -42, 26, 1], ![38, -34, 30, 2], ![16, -14, 42, 1],
          ![10, -20, 40, 1], ![40, 0, 40, 4], ![15, -30, 35, 1], ![12, -15, 42, 3],
          ![20, -30, 35, 1], ![7, -14, 42, 7], ![16, -8, 44, 2], ![14, -25, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -25, 38, 1], ![20, -20, 40, 2], ![25, -30, 35, 1], ![18, -12, 43, 1],
          ![34, -30, 34, 1], ![20, -23, 39, 1], ![0, 0, 0, 36], ![34, -37, 30, 1],
          ![20, -8, 44, 1], ![6, -4, 46, 2], ![15, -24, 39, 1], ![14, -22, 40, 1],
          ![18, -28, 37, 1], ![39, -24, 36, 3], ![16, -22, 40, 2], ![36, -24, 37, 1],
          ![25, -33, 34, 1], ![18, -30, 36, 2], ![19, -32, 35, 1], ![40, -38, 29, 1],
          ![44, -22, 33, 11], ![23, -32, 35, 1], ![46, -34, 30, 2], ![20, -34, 34, 1],
          ![27, -15, 42, 3], ![32, -32, 32, 8], ![35, -30, 35, 1], ![23, -27, 38, 1],
          ![26, -37, 32, 1], ![8, -11, 45, 1], ![12, -14, 44, 2], ![24, -6, 45, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -14, 44, 1], ![16, -24, 40, 2], ![19, -24, 40, 1], ![0, 0, 0, 37],
          ![22, -28, 38, 1], ![18, -17, 43, 1], ![12, -24, 40, 4], ![12, -18, 43, 1],
          ![23, -19, 42, 1], ![30, -40, 30, 2], ![15, -12, 45, 3], ![28, -38, 32, 1],
          ![40, -30, 35, 1], ![44, -39, 29, 1], ![22, -14, 44, 2], ![26, -19, 42, 1],
          ![34, -24, 39, 1], ![36, -12, 42, 6], ![21, -18, 43, 1], ![10, -14, 45, 1],
          ![22, -18, 43, 1], ![11, -22, 42, 1], ![30, -28, 38, 2], ![16, -22, 42, 1],
          ![0, 0, 49, 7], ![48, -32, 32, 4], ![23, -28, 39, 1], ![16, -20, 43, 1],
          ![36, -24, 39, 3], ![21, -22, 42, 1], ![12, -18, 44, 2], ![13, -23, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -23, 42, 1], ![0, 0, 0, 38], ![21, -20, 43, 1], ![48, -45, 24, 3],
          ![38, -27, 38, 1], ![18, -33, 37, 1], ![32, -32, 36, 4], ![14, -19, 44, 1],
          ![15, -19, 44, 1], ![8, -14, 46, 2], ![31, -30, 38, 1], ![28, -36, 35, 1],
          ![14, -22, 43, 1], ![21, -30, 39, 1], ![24, 0, 48, 6], ![18, -22, 43, 1],
          ![14, -20, 44, 1], ![0, 0, 50, 2], ![23, -37, 35, 1], ![12, -8, 48, 1],
          ![15, -29, 40, 1], ![9, -18, 45, 3], ![38, -24, 40, 2], ![41, -39, 32, 1],
          ![20, -25, 42, 1], ![-4, 12, 52, 4], ![29, -30, 39, 1], ![21, -33, 38, 1],
          ![22, -33, 38, 1], ![34, -29, 39, 1], ![24, -36, 36, 2], ![42, -14, 42, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 39], ![20, -8, 48, 2], ![11, -14, 47, 1], ![26, -20, 44, 1],
          ![29, -19, 44, 1], ![20, -19, 45, 1], ![16, -32, 32, 16], ![45, -27, 36, 9],
          ![22, -8, 48, 1], ![22, -16, 46, 2], ![14, -25, 43, 1], ![23, -43, 32, 1],
          ![13, -23, 44, 1], ![19, -25, 43, 1], ![24, -16, 46, 2], ![18, -23, 44, 1],
          ![23, -31, 40, 1], ![22, -10, 48, 2], ![12, -21, 45, 3], ![19, -35, 38, 1],
          ![21, -35, 38, 1], ![20, -15, 47, 1], ![28, -50, 26, 2], ![20, -28, 42, 1],
          ![18, -32, 40, 1], ![48, -24, 36, 12], ![19, -24, 44, 1], ![20, -24, 44, 1],
          ![20, -34, 39, 1], ![26, -37, 37, 1], ![12, -20, 46, 2], ![24, -34, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -29, 42, 1], ![40, -28, 40, 2], ![19, -27, 43, 1], ![21, -29, 42, 1],
          ![30, -27, 42, 3], ![15, -18, 47, 1], ![24, -48, 28, 4], ![30, -23, 44, 1],
          ![40, -29, 40, 1], ![10, -16, 48, 2], ![10, -13, 49, 1], ![24, -39, 36, 3],
          ![20, -18, 47, 1], ![29, -24, 44, 1], ![16, -26, 44, 2], ![23, -37, 38, 1],
          ![22, -28, 43, 1], ![20, -26, 44, 2], ![23, -18, 47, 1], ![13, -17, 48, 1],
          ![14, -17, 48, 1], ![23, -39, 37, 1], ![0, 6, 54, 6], ![24, -42, 35, 1],
          ![39, -35, 38, 1], ![8, -16, 48, 8], ![7, -14, 49, 7], ![12, -18, 48, 1],
          ![22, -38, 38, 1], ![27, -30, 42, 3], ![28, -34, 40, 2], ![26, -38, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 41], ![18, -18, 48, 2], ![15, -28, 44, 1], ![18, -28, 44, 1],
          ![16, -32, 42, 1], ![0, 11, 55, 11], ![44, -48, 28, 4], ![30, -24, 45, 1],
          ![36, -36, 36, 9], ![18, -24, 46, 2], ![9, -14, 50, 1], ![18, -36, 40, 1],
          ![26, -32, 42, 1], ![11, -20, 48, 1], ![12, -20, 48, 2], ![42, -27, 42, 3],
          ![20, -29, 44, 1], ![36, -34, 40, 2], ![23, -38, 39, 1], ![10, -18, 49, 1],
          ![23, -33, 42, 1], ![17, -34, 34, 17], ![26, -24, 46, 2], ![28, -38, 39, 1],
          ![8, -9, 52, 1], ![20, -36, 40, 4], ![24, -9, 51, 3], ![18, -32, 43, 1],
          ![10, 1, 54, 1], ![13, -24, 47, 1], ![20, -30, 44, 2], ![30, -33, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -24, 47, 1], ![0, 0, 0, 42], ![35, -44, 35, 1], ![26, -30, 44, 1],
          ![26, -34, 42, 1], ![15, -29, 45, 1], ![40, -12, 48, 4], ![14, -20, 49, 1],
          ![38, -48, 32, 1], ![30, -46, 34, 2], ![22, -33, 43, 1], ![12, -23, 48, 1],
          ![24, -12, 51, 3], ![21, -40, 39, 1], ![30, -30, 44, 2], ![25, -35, 42, 1],
          ![26, -40, 39, 1], ![28, -38, 40, 2], ![33, -34, 42, 1], ![27, -51, 30, 3],
          ![22, -23, 48, 1], ![23, -42, 38, 1], ![20, -18, 50, 2], ![14, -19, 50, 1],
          ![15, -19, 50, 1], ![36, -48, 32, 4], ![29, -42, 38, 1], ![34, -20, 48, 1],
          ![29, -39, 40, 1], ![11, -17, 51, 1], ![36, -42, 36, 6], ![18, -33, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -33, 44, 1], ![48, -34, 40, 2], ![19, -35, 43, 1], ![0, 0, 0, 43],
          ![19, -25, 48, 1], ![57, -6, 45, 3], ![0, 0, 56, 8], ![52, -26, 39, 13],
          ![35, -39, 40, 1], ![28, -18, 50, 2], ![15, -28, 47, 1], ![18, -28, 47, 1],
          ![14, -12, 53, 1], ![51, -38, 38, 1], ![16, -26, 48, 2], ![14, -24, 49, 1],
          ![48, -42, 36, 3], ![22, -34, 44, 2], ![30, -45, 37, 1], ![39, -39, 40, 1],
          ![20, -38, 42, 1], ![23, -38, 42, 1], ![16, -22, 50, 2], ![18, -9, 54, 3],
          ![45, -29, 44, 1], ![40, -20, 48, 4], ![14, -25, 49, 1], ![16, -17, 52, 1],
          ![42, -14, 49, 7], ![19, -37, 43, 1], ![66, -22, 40, 2], ![26, -35, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -27, 48, 1], ![32, -34, 44, 2], ![24, -33, 45, 3], ![16, -28, 48, 1],
          ![20, -30, 47, 1], ![16, -15, 53, 1], ![0, 0, 0, 44], ![45, -35, 42, 1],
          ![24, -34, 45, 1], ![18, -36, 36, 18], ![25, -30, 47, 1], ![40, -33, 44, 1],
          ![22, -38, 43, 1], ![11, -22, 51, 1], ![32, -14, 52, 2], ![16, -22, 51, 1],
          ![33, -53, 32, 1], ![12, -6, 56, 2], ![20, -35, 45, 1], ![10, -20, 52, 1],
          ![30, -39, 42, 3], ![15, -20, 52, 1], ![30, -36, 44, 2], ![40, -38, 42, 1],
          ![20, -25, 50, 1], ![48, -16, 48, 8], ![31, -28, 48, 1], ![12, -15, 54, 3],
          ![28, -56, 30, 1], ![21, -32, 47, 1], ![18, -30, 48, 2], ![18, -36, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -25, 50, 1], ![22, -30, 48, 2], ![35, -30, 47, 1], ![28, 0, 56, 7],
          ![46, -50, 34, 1], ![25, -20, 52, 1], ![0, 12, 60, 12], ![28, -36, 45, 1],
          ![22, -18, 53, 1], ![28, -34, 46, 2], ![19, -29, 49, 1], ![26, -40, 43, 1],
          ![18, -27, 50, 1], ![27, -36, 45, 3], ![20, -16, 54, 2], ![14, -20, 53, 1],
          ![25, -45, 40, 1], ![40, -36, 44, 2], ![31, -40, 43, 1], ![15, -23, 52, 1],
          ![25, -39, 44, 1], ![19, -32, 48, 1], ![12, -18, 54, 2], ![8, -8, 57, 1],
          ![27, -15, 54, 3], ![12, -12, 56, 4], ![15, -15, 55, 1], ![24, -30, 49, 1],
          ![26, -34, 47, 1], ![13, -24, 52, 1], ![12, -24, 52, 2], ![30, -42, 42, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -24, 52, 1], ![56, -24, 46, 2], ![29, -32, 48, 1], ![21, -33, 48, 1],
          ![19, -29, 50, 1], ![16, -27, 51, 1], ![20, -12, 56, 4], ![24, -42, 43, 1],
          ![20, -19, 54, 1], ![10, -20, 54, 2], ![9, -18, 54, 9], ![25, -29, 50, 1],
          ![16, -20, 54, 1], ![12, -23, 53, 1], ![0, 0, 0, 46], ![26, -44, 42, 1],
          ![24, -22, 53, 1], ![36, -30, 48, 6], ![33, -42, 43, 1], ![29, -29, 50, 1],
          ![34, -42, 43, 1], ![41, -22, 51, 1], ![46, -22, 50, 2], ![33, -47, 40, 1],
          ![36, -30, 49, 1], ![16, 4, 60, 4], ![31, -24, 52, 1], ![38, -32, 48, 1],
          ![42, -42, 42, 3], ![15, -19, 55, 1], ![56, -28, 42, 14], ![36, -50, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -27, 52, 1], ![46, -38, 44, 2], ![19, -38, 38, 19], ![24, -21, 54, 3],
          ![21, -27, 52, 1], ![39, -50, 38, 1], ![8, -16, 56, 8], ![29, -35, 48, 1],
          ![28, -31, 50, 1], ![30, -48, 40, 2], ![30, -33, 49, 1], ![31, -35, 48, 1],
          ![18, -23, 54, 1], ![36, -27, 51, 1], ![24, 6, 60, 6], ![25, -43, 44, 1],
          ![21, -17, 56, 1], ![44, -36, 46, 2], ![23, -28, 52, 1], ![0, 0, 0, 47],
          ![14, -24, 54, 1], ![18, -15, 57, 3], ![22, -40, 46, 2], ![30, -38, 47, 1],
          ![16, -29, 52, 1], ![24, -36, 48, 4], ![24, -35, 49, 1], ![24, -37, 48, 1],
          ![26, -17, 56, 1], ![23, -39, 47, 1], ![36, -54, 36, 2], ![14, -25, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -30, 51, 3], ![12, -20, 56, 2], ![28, -39, 47, 1], ![16, -32, 51, 1],
          ![20, -34, 50, 1], ![0, 7, 63, 7], ![16, -20, 56, 4], ![30, -42, 45, 3],
          ![22, -38, 48, 1], ![28, -10, 58, 2], ![47, -43, 43, 1], ![20, -40, 47, 1],
          ![22, -28, 53, 1], ![25, -40, 47, 1], ![74, -66, 16, 2], ![26, -45, 44, 1],
          ![14, -24, 55, 1], ![28, -38, 48, 2], ![60, -9, 51, 3], ![30, -40, 47, 1],
          ![31, -45, 44, 1], ![31, -32, 51, 1], ![52, -50, 38, 2], ![55, -33, 44, 11],
          ![16, -22, 56, 1], ![0, 0, 0, 48], ![49, -50, 39, 1], ![24, -24, 55, 1],
          ![30, -44, 45, 1], ![25, -24, 55, 1], ![20, -16, 58, 2], ![18, -36, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -30, 53, 1], ![60, -48, 38, 2], ![23, -19, 57, 1], ![36, -32, 51, 1],
          ![42, -42, 45, 3], ![21, -40, 48, 1], ![52, -32, 48, 4], ![28, -36, 50, 1],
          ![26, -40, 48, 1], ![22, -40, 48, 2], ![21, -42, 47, 1], ![0, 0, 63, 9],
          ![18, -33, 52, 1], ![16, -15, 59, 1], ![16, -24, 56, 2], ![15, -29, 54, 1],
          ![24, -37, 50, 1], ![36, -46, 44, 2], ![0, 13, 65, 13], ![36, -48, 43, 1],
          ![30, -50, 42, 1], ![19, -27, 55, 1], ![30, -48, 42, 6], ![30, -28, 54, 1],
          ![25, -29, 54, 1], ![36, -20, 56, 4], ![23, -43, 47, 1], ![28, -17, 58, 1],
          ![16, -30, 54, 1], ![45, -9, 57, 3], ![22, -34, 52, 2], ![24, -32, 53, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 49], ![28, -24, 56, 2], ![39, -40, 48, 1], ![28, -34, 52, 1],
          ![10, -18, 59, 1], ![13, -18, 59, 1], ![32, -8, 60, 4], ![35, -33, 52, 1],
          ![15, -15, 60, 3], ![30, -38, 50, 2], ![22, -33, 53, 1], ![20, -39, 50, 1],
          ![25, -35, 52, 1], ![19, -29, 55, 1], ![24, -26, 56, 2], ![69, -39, 42, 3],
          ![16, -27, 56, 1], ![36, -48, 44, 2], ![40, -39, 49, 1], ![29, -49, 44, 1],
          ![22, -43, 48, 1], ![15, -25, 57, 1], ![24, -46, 46, 2], ![34, -57, 38, 1],
          ![9, -17, 60, 1], ![20, -16, 60, 4], ![33, -30, 54, 3], ![12, -23, 58, 1],
          ![26, -27, 56, 1], ![43, -48, 44, 1], ![20, -40, 50, 2], ![36, -30, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![35, -35, 52, 1], ![24, -42, 48, 6], ![21, -20, 59, 1], ![26, -50, 44, 1],
          ![18, -33, 54, 1], ![37, -18, 58, 1], ![48, -16, 56, 8], ![42, -49, 42, 7],
          ![31, -27, 56, 1], ![38, -18, 58, 2], ![23, -31, 55, 1], ![33, -53, 42, 1],
          ![54, -18, 54, 9], ![16, -27, 57, 1], ![42, -34, 52, 2], ![16, -12, 62, 1],
          ![40, -35, 52, 1], ![36, -12, 60, 2], ![19, -34, 54, 1], ![24, -18, 60, 3],
          ![26, -9, 62, 1], ![29, -20, 59, 1], ![22, -34, 54, 2], ![36, -24, 57, 1],
          ![44, -44, 44, 11], ![48, -32, 52, 4], ![23, -42, 50, 1], ![44, -39, 50, 1],
          ![20, -28, 57, 1], ![29, -34, 54, 1], ![66, -30, 48, 6], ![24, -44, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -35, 54, 1], ![16, -6, 64, 2], ![23, -37, 53, 1], ![23, -39, 52, 1],
          ![30, -44, 49, 1], ![30, -27, 57, 3], ![64, -60, 32, 4], ![34, -42, 50, 1],
          ![28, -39, 52, 1], ![22, -14, 62, 2], ![33, -32, 55, 1], ![36, -23, 58, 1],
          ![18, -27, 58, 1], ![25, -48, 47, 1], ![16, -22, 60, 2], ![20, -34, 55, 1],
          ![0, 0, 0, 51], ![20, -36, 54, 2], ![21, -32, 56, 1], ![26, -38, 53, 1],
          ![14, -9, 64, 1], ![21, -42, 51, 1], ![26, -36, 54, 2], ![18, -30, 57, 3],
          ![26, -32, 56, 1], ![32, 0, 64, 8], ![29, -34, 55, 1], ![28, -27, 58, 1],
          ![22, -28, 58, 1], ![20, -35, 55, 1], ![26, -22, 60, 2], ![30, -44, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![35, -19, 60, 1], ![28, -44, 50, 2], ![21, -42, 42, 21], ![14, -24, 60, 1],
          ![44, -42, 50, 1], ![39, -45, 49, 1], ![12, -24, 60, 4], ![36, -42, 51, 1],
          ![26, -48, 48, 1], ![36, -54, 42, 6], ![43, -48, 47, 1], ![18, -36, 55, 1],
          ![20, -38, 54, 1], ![23, -38, 54, 1], ![18, -34, 56, 2], ![24, -40, 53, 1],
          ![36, -32, 56, 1], ![42, -30, 56, 2], ![19, -30, 58, 1], ![26, -42, 52, 1],
          ![45, -15, 60, 3], ![15, -28, 59, 1], ![22, -30, 58, 2], ![24, -30, 58, 1],
          ![20, -28, 59, 1], ![0, 0, 0, 52], ![19, -37, 55, 1], ![60, -60, 36, 3],
          ![20, -20, 62, 1], ![33, -36, 55, 1], ![36, -22, 60, 2], ![12, -18, 63, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -55, 44, 1], ![40, -48, 48, 2], ![15, -29, 59, 1], ![36, -42, 52, 1],
          ![30, -39, 54, 1], ![31, -30, 58, 1], ![60, -36, 48, 12], ![14, -27, 60, 1],
          ![59, -39, 50, 1], ![0, 14, 70, 14], ![30, -33, 57, 1], ![26, -50, 48, 1],
          ![18, -32, 58, 1], ![9, -18, 63, 9], ![20, -40, 54, 2], ![16, -30, 59, 1],
          ![26, -34, 57, 1], ![28, -50, 48, 2], ![23, -44, 52, 1], ![26, -44, 52, 1],
          ![33, -47, 50, 1], ![30, -29, 59, 1], ![22, -44, 52, 2], ![28, -32, 58, 1],
          ![27, -27, 60, 3], ![16, -28, 60, 4], ![24, -39, 55, 1], ![21, -33, 58, 1],
          ![22, -33, 58, 1], ![35, -49, 49, 1], ![32, -44, 52, 2], ![30, -27, 60, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -23, 62, 1], ![12, -24, 62, 2], ![45, -38, 54, 1], ![0, 0, 0, 53],
          ![31, -37, 56, 1], ![31, -43, 53, 1], ![64, -32, 48, 16], ![30, -45, 52, 1],
          ![20, -40, 55, 1], ![22, -24, 62, 2], ![57, -51, 45, 3], ![15, -19, 64, 1],
          ![34, -30, 59, 1], ![31, -47, 51, 1], ![40, -40, 54, 2], ![35, -45, 52, 1],
          ![20, -30, 60, 1], ![60, 0, 60, 6], ![38, -53, 47, 1], ![48, -36, 55, 1],
          ![30, -29, 60, 1], ![12, -23, 63, 1], ![42, -44, 52, 2], ![21, -35, 58, 1],
          ![36, -33, 58, 1], ![40, -36, 56, 4], ![26, -37, 57, 1], ![23, -43, 54, 1],
          ![24, -12, 66, 3], ![33, -54, 47, 1], ![72, -48, 44, 2], ![34, -29, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -31, 60, 1], ![30, -30, 60, 2], ![31, -37, 57, 1], ![30, -30, 60, 3],
          ![42, -35, 56, 7], ![31, -45, 53, 1], ![32, -52, 48, 4], ![20, -34, 59, 1],
          ![28, -31, 60, 1], ![22, -44, 44, 22], ![19, -32, 60, 1], ![28, -38, 57, 1],
          ![24, -44, 54, 1], ![23, -32, 60, 1], ![0, 0, 0, 54], ![36, -24, 62, 1],
          ![35, -59, 44, 1], ![48, -48, 50, 2], ![29, -34, 59, 1], ![41, -53, 48, 1],
          ![19, -37, 58, 1], ![9, -6, 69, 3], ![50, -40, 54, 2], ![34, -44, 54, 1],
          ![28, -48, 52, 1], ![0, 8, 72, 8], ![28, -39, 57, 1], ![28, -37, 58, 1],
          ![20, -20, 65, 1], ![33, -48, 52, 1], ![24, -16, 66, 2], ![38, -42, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -33, 60, 3], ![12, -24, 64, 2], ![24, -47, 53, 1], ![21, -29, 62, 1],
          ![20, -40, 57, 1], ![19, -24, 64, 1], ![36, -40, 56, 4], ![27, -45, 54, 3],
          ![26, -42, 56, 1], ![22, -24, 64, 2], ![25, -44, 55, 1], ![28, 7, 70, 7],
          ![30, -40, 57, 1], ![15, -30, 62, 1], ![26, -34, 60, 2], ![20, -30, 62, 1],
          ![38, -32, 60, 1], ![28, -34, 60, 2], ![69, -51, 45, 3], ![16, -28, 63, 1],
          ![26, -48, 53, 1], ![25, -30, 62, 1], ![30, -46, 54, 2], ![38, -49, 52, 1],
          ![22, -28, 63, 1], ![48, -48, 48, 12], ![39, -35, 59, 1], ![33, -29, 62, 1],
          ![26, -25, 64, 1], ![37, -38, 58, 1], ![20, -26, 64, 2], ![36, -48, 53, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![49, -29, 60, 1], ![32, -24, 64, 2], ![13, -18, 67, 1], ![18, -36, 60, 1],
          ![18, -21, 66, 3], ![23, -36, 60, 1], ![56, -36, 56, 4], ![20, -24, 65, 1],
          ![44, -37, 58, 1], ![40, -46, 54, 2], ![31, -28, 63, 1], ![24, -36, 60, 3],
          ![30, -38, 59, 1], ![29, -54, 50, 1], ![28, -44, 56, 2], ![38, -58, 47, 1],
          ![44, -44, 55, 1], ![32, -40, 58, 2], ![20, -39, 59, 1], ![9, -9, 70, 1],
          ![23, -37, 60, 1], ![23, -43, 57, 1], ![18, -36, 60, 6], ![18, -33, 62, 1],
          ![20, -33, 62, 1], ![32, -12, 68, 4], ![23, -28, 64, 1], ![29, -37, 60, 1],
          ![30, -24, 65, 1], ![45, -60, 45, 3], ![32, -60, 46, 2], ![38, -38, 59, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block039Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -52, 52, 1], ![36, -48, 54, 2], ![21, -40, 59, 1], ![24, -40, 59, 1],
          ![24, -42, 58, 1], ![35, -39, 59, 1], ![0, 0, 0, 56], ![26, -44, 57, 1],
          ![33, -21, 66, 3], ![22, -34, 62, 2], ![11, -22, 66, 11], ![24, -17, 68, 1],
          ![26, -34, 62, 1], ![23, -32, 63, 1], ![24, -46, 56, 2], ![54, -18, 63, 9],
          ![22, -18, 68, 1], ![20, -30, 64, 2], ![41, -52, 52, 1], ![24, -39, 60, 1],
          ![22, -43, 58, 1], ![23, -46, 46, 23], ![48, -54, 50, 2], ![68, -34, 51, 17],
          ![26, -30, 64, 1], ![32, -16, 68, 4], ![45, -42, 57, 3], ![31, -43, 58, 1],
          ![26, -47, 56, 1], ![39, -42, 58, 1], ![28, -18, 68, 2], ![36, -50, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block039_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 39
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block040Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -47, 56, 1], ![72, -48, 48, 6], ![15, -29, 65, 1], ![34, -32, 63, 1],
          ![65, -39, 52, 13], ![13, -24, 67, 1], ![36, -68, 40, 4], ![37, -43, 58, 1],
          ![36, -47, 56, 1], ![56, -46, 54, 2], ![35, -49, 55, 1], ![34, -30, 64, 1],
          ![18, -27, 66, 3], ![35, -56, 49, 7], ![32, -54, 52, 2], ![38, -57, 50, 1],
          ![39, -39, 60, 1], ![44, -46, 56, 2], ![15, -25, 67, 1], ![0, 0, 0, 57],
          ![41, -47, 56, 1], ![19, -35, 63, 1], ![56, -54, 50, 2], ![26, -45, 58, 1],
          ![46, -40, 59, 1], ![48, -56, 48, 8], ![54, -17, 65, 1], ![12, -23, 68, 1],
          ![23, -33, 64, 1], ![40, -59, 49, 1], ![48, -48, 54, 6], ![31, -37, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block040_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 40
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block041Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![58, -62, 45, 1], ![40, -30, 64, 2], ![23, -31, 65, 1], ![24, -42, 60, 1],
          ![22, -23, 68, 1], ![12, -21, 69, 3], ![76, -8, 60, 4], ![30, -33, 64, 1],
          ![20, -34, 64, 1], ![38, -58, 50, 2], ![28, -31, 65, 1], ![24, -34, 64, 1],
          ![18, -32, 65, 1], ![43, -27, 65, 1], ![48, -60, 48, 2], ![30, -48, 57, 1],
          ![36, 0, 72, 9], ![52, -46, 56, 2], ![35, -44, 59, 1], ![23, -39, 62, 1],
          ![14, -25, 68, 1], ![23, -37, 63, 1], ![22, -30, 66, 2], ![0, 0, 75, 3],
          ![28, -39, 62, 1], ![64, -56, 48, 4], ![29, -52, 55, 1], ![28, -47, 58, 1],
          ![29, -47, 58, 1], ![33, -52, 55, 1], ![52, -54, 52, 2], ![38, -38, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block041_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 41
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block042Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![49, -29, 64, 1], ![0, 0, 0, 58], ![57, -36, 60, 3], ![24, -19, 70, 1],
          ![22, -38, 63, 1], ![25, -44, 60, 1], ![24, -12, 72, 4], ![26, -38, 63, 1],
          ![28, -49, 56, 7], ![-6, 18, 78, 6], ![75, -50, 50, 1], ![44, -44, 59, 1],
          ![26, -48, 58, 1], ![38, -49, 57, 1], ![26, -26, 68, 2], ![18, -27, 68, 1],
          ![34, -44, 60, 1], ![28, -48, 58, 2], ![35, -44, 60, 1], ![30, -50, 57, 1],
          ![36, -54, 54, 3], ![39, -37, 63, 1], ![16, -22, 70, 2], ![36, -48, 58, 1],
          ![26, -52, 56, 1], ![32, -44, 60, 4], ![31, -52, 56, 1], ![30, -12, 72, 3],
          ![63, -29, 62, 1], ![37, -38, 63, 1], ![20, -28, 68, 2], ![38, -61, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block042_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 42
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block043Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -28, 68, 1], ![36, -36, 64, 2], ![34, -57, 53, 1], ![40, -50, 57, 1],
          ![34, -54, 55, 1], ![35, -54, 55, 1], ![24, -48, 48, 24], ![18, -36, 65, 1],
          ![16, -17, 72, 1], ![44, -66, 46, 2], ![29, -40, 63, 1], ![28, -38, 64, 1],
          ![33, -59, 52, 1], ![33, -24, 69, 3], ![16, -24, 70, 2], ![77, -35, 56, 7],
          ![0, 0, 0, 59], ![52, -50, 56, 2], ![29, -50, 58, 1], ![34, -40, 63, 1],
          ![38, -62, 50, 1], ![35, -48, 59, 1], ![28, -50, 58, 2], ![25, -39, 64, 1],
          ![36, -24, 69, 3], ![40, -52, 56, 4], ![45, -54, 55, 1], ![0, 0, 77, 11],
          ![29, -47, 60, 1], ![19, -15, 73, 1], ![36, -38, 64, 2], ![33, -15, 72, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block043_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 43
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block044Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -30, 68, 1], ![28, -24, 70, 2], ![23, -33, 67, 1], ![35, -43, 62, 1],
          ![21, -19, 72, 1], ![21, -40, 64, 1], ![16, -20, 72, 4], ![26, -44, 62, 1],
          ![26, -40, 64, 1], ![22, -44, 62, 2], ![42, -75, 39, 3], ![52, -52, 52, 13],
          ![53, -39, 62, 1], ![19, -29, 69, 1], ![24, -36, 66, 2], ![36, -62, 51, 1],
          ![40, -43, 62, 1], ![72, -36, 54, 18], ![29, -50, 59, 1], ![18, -32, 68, 1],
          ![26, -34, 67, 1], ![38, -53, 57, 1], ![50, -56, 54, 2], ![28, -52, 58, 1],
          ![25, -45, 62, 1], ![0, 16, 80, 16], ![35, -33, 67, 1], ![23, -27, 70, 1],
          ![18, -30, 69, 3], ![20, -35, 67, 1], ![72, -40, 58, 2], ![34, -60, 53, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block044_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 44
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block045Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![29, -49, 60, 1], ![46, -54, 56, 2], ![33, -34, 67, 1], ![60, -42, 60, 3],
          ![22, -33, 68, 1], ![41, -50, 59, 1], ![36, -48, 60, 4], ![20, -40, 65, 1],
          ![38, -54, 57, 1], ![42, -44, 62, 2], ![42, -63, 49, 7], ![54, -72, 43, 1],
          ![31, -53, 58, 1], ![43, -57, 55, 1], ![36, -72, 42, 6], ![30, -40, 65, 1],
          ![40, -45, 62, 1], ![28, -28, 70, 2], ![50, -49, 59, 1], ![30, -50, 60, 1],
          ![46, -50, 59, 1], ![15, -24, 72, 3], ![30, -28, 70, 2], ![25, -23, 72, 1],
          ![23, -43, 64, 1], ![36, -20, 72, 4], ![26, -45, 63, 1], ![28, -43, 64, 1],
          ![26, -47, 62, 1], ![15, -30, 70, 1], ![48, -48, 60, 2], ![20, -30, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block045_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 45
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block046Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -39, 66, 3], ![44, -56, 56, 2], ![46, -69, 47, 1], ![24, -35, 68, 1],
          ![14, -19, 74, 1], ![18, -33, 69, 1], ![40, -56, 56, 4], ![30, -39, 66, 3],
          ![36, -47, 62, 1], ![46, -24, 70, 2], ![25, -44, 64, 1], ![20, -19, 74, 1],
          ![20, -38, 67, 1], ![23, -38, 67, 1], ![48, -30, 68, 2], ![28, -48, 62, 1],
          ![0, 0, 0, 61], ![70, -42, 56, 14], ![0, 9, 81, 9], ![31, -55, 58, 1],
          ![41, -47, 62, 1], ![38, -53, 59, 1], ![26, -36, 68, 2], ![54, -59, 54, 1],
          ![28, -52, 60, 1], ![12, -24, 72, 12], ![19, -17, 75, 1], ![24, -45, 64, 1],
          ![66, -22, 66, 11], ![24, -47, 63, 1], ![32, -64, 52, 2], ![19, -37, 68, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block046_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 46
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 047 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block047Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -42, 65, 1], ![40, -78, 40, 2], ![28, -39, 67, 1], ![38, -52, 60, 1],
          ![42, -51, 60, 3], ![39, -52, 60, 1], ![48, -40, 64, 8], ![46, -33, 68, 1],
          ![29, -37, 68, 1], ![10, -8, 78, 2], ![15, -28, 72, 1], ![27, -27, 72, 3],
          ![24, -44, 65, 1], ![45, -60, 55, 1], ![66, -66, 48, 2], ![38, -49, 62, 1],
          ![26, -48, 63, 1], ![20, -38, 68, 2], ![31, -35, 69, 1], ![26, -38, 68, 1],
          ![34, -32, 70, 1], ![38, -61, 55, 1], ![66, -72, 42, 6], ![34, -44, 65, 1],
          ![16, -29, 72, 1], ![56, -56, 56, 4], ![43, -38, 67, 1], ![36, -48, 63, 1],
          ![24, -34, 70, 1], ![27, -36, 69, 3], ![36, -46, 64, 2], ![14, -24, 74, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block047_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 47
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block047Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 048 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block048Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -54, 60, 1], ![0, 0, 0, 62], ![30, -45, 65, 1], ![34, -54, 60, 1],
          ![39, -57, 58, 1], ![31, -59, 57, 1], ![32, -28, 72, 4], ![46, -45, 64, 1],
          ![18, -30, 72, 3], ![62, -56, 56, 2], ![35, -45, 65, 1], ![36, -12, 76, 1],
          ![70, 0, 70, 7], ![48, -47, 63, 1], ![38, -54, 60, 2], ![54, -51, 60, 3],
          ![56, -47, 62, 1], ![44, -6, 76, 2], ![25, -48, 64, 1], ![20, -38, 69, 1],
          ![30, -55, 60, 1], ![37, -58, 58, 1], ![26, -48, 64, 2], ![18, -36, 70, 1],
          ![35, -55, 60, 1], ![32, 8, 80, 8], ![39, -36, 69, 3], ![54, -44, 64, 1],
          ![34, -50, 63, 1], ![48, -39, 67, 1], ![32, -40, 68, 2], ![28, -36, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block048_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 48
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block048Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 049 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block049Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -40, 68, 1], ![30, -54, 60, 6], ![24, -47, 65, 1], ![16, -32, 72, 1],
          ![38, -29, 72, 1], ![24, -39, 69, 1], ![24, -20, 76, 4], ![19, -37, 70, 1],
          ![28, -56, 60, 1], ![72, -70, 46, 2], ![33, -56, 60, 1], ![16, -30, 73, 1],
          ![30, -45, 66, 3], ![39, -40, 68, 1], ![62, -70, 48, 2], ![30, -53, 62, 1],
          ![29, -37, 70, 1], ![28, -20, 76, 2], ![23, -44, 67, 1], ![0, 0, 0, 63],
          ![76, -38, 57, 19], ![39, -47, 65, 1], ![24, -46, 66, 2], ![26, -40, 69, 1],
          ![26, -50, 64, 1], ![40, -40, 68, 4], ![43, -56, 60, 1], ![40, -20, 75, 1],
          ![34, -60, 58, 1], ![29, -52, 63, 1], ![60, -18, 72, 6], ![34, -57, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block049_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 49
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block049Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 050 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block050Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -42, 68, 1], ![32, -60, 58, 2], ![39, -39, 69, 1], ![44, -49, 64, 1],
          ![22, -43, 68, 1], ![45, -69, 51, 3], ![40, -56, 60, 4], ![20, -20, 77, 1],
          ![20, -39, 70, 1], ![32, -54, 62, 2], ![30, -49, 65, 1], ![31, -43, 68, 1],
          ![38, -54, 62, 1], ![39, -59, 59, 1], ![40, -50, 64, 2], ![29, -39, 70, 1],
          ![45, -45, 66, 3], ![48, -40, 68, 2], ![0, 17, 85, 17], ![29, -29, 74, 1],
          ![28, -32, 73, 1], ![43, -44, 67, 1], ![26, -52, 52, 26], ![42, -57, 60, 3],
          ![46, -62, 57, 1], ![80, -12, 68, 4], ![22, -33, 73, 1], ![35, -55, 62, 1],
          ![50, -35, 70, 1], ![35, -63, 57, 1], ![38, -58, 60, 2], ![46, -54, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block050_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 50
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block050Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 051 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block051Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![46, -44, 67, 1], ![40, -58, 60, 2], ![30, -27, 75, 3], ![40, -55, 62, 1],
          ![35, -29, 74, 1], ![41, -60, 59, 1], ![0, 0, 0, 64], ![30, -59, 60, 1],
          ![24, -45, 68, 1], ![54, -72, 48, 6], ![19, -29, 75, 1], ![29, -45, 68, 1],
          ![66, -17, 72, 1], ![11, -22, 77, 11], ![56, -56, 56, 14], ![45, -55, 62, 1],
          ![40, -59, 60, 1], ![76, -12, 70, 2], ![47, -53, 63, 1], ![28, -53, 64, 1],
          ![54, -63, 54, 9], ![36, -47, 67, 1], ![92, -66, 46, 2], ![21, -27, 76, 1],
          ![44, -59, 60, 1], ![56, -56, 60, 4], ![31, -55, 63, 1], ![72, -51, 60, 3],
          ![24, -42, 70, 1], ![61, -50, 63, 1], ![26, -46, 68, 2], ![28, -42, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block051_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 51
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block051Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 052 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block052Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -70, 53, 1], ![30, -46, 68, 2], ![33, -48, 67, 1], ![25, -33, 74, 1],
          ![41, -63, 58, 1], ![35, -48, 67, 1], ![0, 0, 84, 12], ![34, -52, 65, 1],
          ![30, -54, 64, 1], ![62, -48, 64, 2], ![23, -31, 75, 1], ![34, -54, 64, 1],
          ![30, -33, 74, 1], ![42, -27, 75, 3], ![32, -54, 64, 2], ![29, -47, 68, 1],
          ![40, -48, 67, 1], ![44, -66, 56, 2], ![31, -49, 67, 1], ![23, -39, 72, 1],
          ![33, -47, 68, 1], ![21, -42, 70, 7], ![46, -74, 50, 2], ![38, -61, 60, 1],
          ![24, -39, 72, 3], ![40, -64, 56, 8], ![16, -27, 77, 1], ![51, -63, 58, 1],
          ![29, -55, 64, 1], ![38, -49, 67, 1], ![18, -30, 76, 2], ![33, -51, 66, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block052_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 52
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block052Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 053 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block053Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -48, 68, 1], ![22, -30, 76, 2], ![25, -50, 67, 1], ![20, -40, 72, 1],
          ![30, -50, 67, 1], ![25, -40, 72, 1], ![60, -12, 76, 4], ![29, -35, 74, 1],
          ![22, -38, 73, 1], ![40, -70, 54, 2], ![24, -33, 75, 3], ![30, -54, 65, 1],
          ![33, -59, 62, 1], ![37, -48, 68, 1], ![20, -36, 74, 2], ![41, -27, 76, 1],
          ![41, -65, 58, 1], ![60, -30, 72, 6], ![31, -27, 77, 1], ![29, -17, 80, 1],
          ![20, -34, 75, 1], ![35, -40, 72, 1], ![30, -56, 64, 2], ![24, -34, 75, 1],
          ![40, -54, 65, 1], ![20, -20, 80, 4], ![49, -42, 70, 1], ![16, -32, 76, 1],
          ![99, -33, 60, 3], ![21, -32, 76, 1], ![52, -54, 64, 2], ![37, -23, 78, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block053_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 53
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block053Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 054 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block054Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -24, 79, 1], ![40, -56, 64, 2], ![45, -50, 67, 1], ![48, -51, 66, 3],
          ![72, -68, 53, 1], ![54, -69, 55, 1], ![92, -52, 56, 4], ![30, -48, 69, 1],
          ![26, -42, 72, 1], ![36, -66, 58, 2], ![47, -48, 68, 1], ![24, -24, 79, 1],
          ![26, -40, 73, 1], ![31, -32, 76, 1], ![0, 0, 0, 66], ![16, -28, 78, 1],
          ![84, -56, 56, 7], ![20, -28, 78, 2], ![47, -58, 63, 1], ![18, -36, 75, 1],
          ![28, -56, 65, 1], ![27, -54, 54, 27], ![46, -66, 58, 2], ![30, -38, 74, 1],
          ![23, -43, 72, 1], ![44, -40, 72, 4], ![30, -49, 69, 1], ![28, -43, 72, 1],
          ![38, -56, 65, 1], ![13, -26, 78, 13], ![36, -64, 60, 2], ![34, -47, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block054_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 54
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block054Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 055 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block055Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![48, -21, 78, 3], ![32, -58, 64, 2], ![35, -38, 74, 1], ![44, -50, 68, 1],
          ![50, -68, 57, 1], ![23, -37, 75, 1], ![32, -56, 64, 8], ![18, -9, 84, 3],
          ![14, -24, 80, 1], ![18, -24, 80, 2], ![23, -44, 72, 1], ![26, -50, 69, 1],
          ![16, -30, 78, 1], ![31, -62, 62, 1], ![28, -48, 70, 2], ![34, -39, 74, 1],
          ![28, -42, 73, 1], ![20, -40, 74, 2], ![45, -54, 66, 3], ![34, -52, 68, 1],
          ![48, -56, 65, 1], ![33, -54, 67, 1], ![48, -54, 66, 2], ![56, -56, 63, 7],
          ![39, -59, 64, 1], ![72, -24, 72, 12], ![43, -57, 65, 1], ![48, -72, 55, 1],
          ![38, -54, 67, 1], ![23, -28, 79, 1], ![32, -56, 66, 2], ![30, -49, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block055_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 55
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block055Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 056 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block056Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -39, 74, 1], ![40, -48, 70, 2], ![41, -54, 67, 1], ![0, 0, 0, 67],
          ![27, -45, 72, 3], ![20, -39, 75, 1], ![32, -24, 80, 4], ![38, -63, 62, 1],
          ![34, -60, 64, 1], ![46, -38, 74, 2], ![50, -53, 67, 1], ![33, -45, 72, 3],
          ![69, -39, 70, 1], ![39, -60, 64, 1], ![74, -66, 56, 2], ![26, -37, 76, 1],
          ![40, -49, 70, 1], ![44, -56, 66, 2], ![20, -35, 77, 1], ![41, -53, 68, 1],
          ![16, -30, 79, 1], ![19, -30, 79, 1], ![0, 18, 90, 18], ![31, -37, 76, 1],
          ![46, -44, 72, 1], ![88, -40, 64, 8], ![35, -28, 79, 1], ![21, -33, 78, 1],
          ![22, -33, 78, 1], ![42, -51, 69, 3], ![46, -34, 76, 2], ![50, -63, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block056_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 56
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block056Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 057 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block057Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![48, -44, 72, 1], ![32, -64, 62, 2], ![55, -49, 69, 1], ![36, -37, 76, 1],
          ![47, -53, 68, 1], ![44, -59, 65, 1], ![40, -36, 76, 4], ![48, -62, 63, 1],
          ![30, -24, 81, 3], ![42, -64, 62, 2], ![35, -35, 77, 1], ![68, -47, 68, 1],
          ![29, -55, 68, 1], ![35, -53, 69, 1], ![28, -28, 80, 2], ![60, -54, 66, 3],
          ![20, -29, 80, 1], ![44, -36, 76, 2], ![-7, 21, 91, 7], ![35, -43, 74, 1],
          ![61, -35, 74, 1], ![25, -48, 72, 1], ![48, -70, 58, 2], ![24, -44, 74, 1],
          ![30, -48, 72, 1], ![0, 0, 0, 68], ![18, -27, 81, 3], ![37, -33, 78, 1],
          ![30, -44, 74, 1], ![43, -53, 69, 1], ![20, -30, 80, 2], ![26, -35, 78, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block057_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 57
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block057Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 058 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block058Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -54, 69, 1], ![18, -18, 84, 6], ![18, -33, 79, 1], ![20, -38, 77, 1],
          ![38, -52, 70, 1], ![33, -42, 75, 1], ![24, -40, 76, 4], ![30, -58, 67, 1],
          ![31, -35, 78, 1], ![58, -48, 70, 2], ![28, -47, 73, 1], ![35, -63, 64, 1],
          ![18, -36, 78, 3], ![43, -61, 65, 1], ![30, -30, 80, 2], ![31, -45, 74, 1],
          ![23, -31, 80, 1], ![40, -56, 68, 2], ![31, -55, 69, 1], ![84, -36, 69, 3],
          ![34, -45, 74, 1], ![23, -39, 77, 1], ![30, -36, 78, 2], ![38, -49, 72, 1],
          ![33, -57, 68, 1], ![28, -56, 56, 28], ![28, -39, 77, 1], ![18, -32, 80, 1],
          ![26, -48, 73, 1], ![31, -59, 67, 1], ![30, -18, 84, 6], ![66, -22, 77, 11]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block058_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 58
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block058Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 059 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block059Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -32, 80, 1], ![58, -34, 76, 2], ![29, -54, 70, 1], ![26, -42, 76, 1],
          ![43, -49, 72, 1], ![15, -30, 81, 3], ![48, -72, 56, 8], ![36, -48, 73, 1],
          ![24, -20, 84, 1], ![58, -68, 60, 2], ![36, -39, 77, 1], ![33, -37, 78, 1],
          ![22, -38, 78, 1], ![39, -54, 70, 1], ![48, -60, 66, 2], ![26, -38, 78, 1],
          ![0, 0, 0, 69], ![30, -58, 68, 2], ![33, -32, 80, 1], ![30, -60, 67, 1],
          ![20, -28, 82, 1], ![30, -45, 75, 1], ![30, -38, 78, 2], ![54, -45, 72, 9],
          ![40, -44, 75, 1], ![60, -20, 80, 4], ![54, -65, 63, 1], ![35, -55, 70, 1],
          ![39, -65, 64, 1], ![35, -45, 75, 1], ![48, -40, 76, 2], ![13, -23, 84, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block059_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 59
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block059Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 060 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block060Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -29, 82, 1], ![26, -34, 80, 2], ![69, -33, 75, 3], ![26, -50, 73, 1],
          ![28, -48, 74, 1], ![45, -60, 67, 1], ![80, -80, 48, 4], ![46, -65, 64, 1],
          ![30, -34, 80, 1], ![24, 6, 90, 6], ![47, -18, 83, 1], ![26, -42, 77, 1],
          ![28, -56, 70, 1], ![44, -67, 63, 1], ![48, -58, 68, 2], ![24, -40, 78, 1],
          ![50, -38, 77, 1], ![36, -48, 74, 2], ![41, -38, 78, 1], ![50, -60, 67, 1],
          ![84, -42, 63, 21], ![23, -38, 79, 1], ![62, -36, 76, 2], ![40, -48, 74, 1],
          ![29, -49, 74, 1], ![80, -48, 64, 16], ![44, -35, 79, 1], ![69, -57, 66, 3],
          ![54, -54, 70, 1], ![23, -36, 80, 1], ![32, -60, 68, 2], ![35, -53, 72, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block060_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 60
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block060Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 061 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block061Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![44, -50, 73, 1], ![72, -64, 62, 2], ![41, -60, 68, 1], ![33, -57, 70, 1],
          ![34, -57, 70, 1], ![20, -39, 79, 1], ![12, -24, 84, 12], ![39, -49, 74, 1],
          ![0, 0, 91, 13], ![42, -60, 68, 2], ![35, -59, 69, 1], ![35, -23, 84, 1],
          ![28, -52, 73, 1], ![45, -72, 60, 3], ![24, -46, 76, 2], ![26, -44, 77, 1],
          ![54, -44, 75, 1], ![36, -64, 66, 2], ![23, -42, 78, 1], ![28, -37, 80, 1],
          ![36, -50, 74, 1], ![43, -47, 75, 1], ![42, -40, 78, 2], ![38, -52, 73, 1],
          ![36, 9, 90, 9], ![36, -36, 80, 4], ![39, -50, 74, 1], ![42, -84, 49, 7],
          ![44, -40, 78, 1], ![29, -40, 79, 1], ![20, -38, 80, 2], ![66, -54, 69, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block061_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 61
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block061Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 062 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block062Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![44, 0, 88, 11], ![56, -66, 64, 2], ![31, -53, 73, 1], ![31, -47, 76, 1],
          ![22, -43, 78, 1], ![30, -45, 77, 1], ![40, -36, 80, 4], ![44, -50, 74, 1],
          ![35, -55, 72, 1], ![22, -28, 84, 2], ![33, -60, 69, 3], ![31, -43, 78, 1],
          ![30, -33, 82, 1], ![35, -45, 77, 1], ![48, -40, 78, 2], ![34, -59, 70, 1],
          ![24, -39, 80, 1], ![36, -54, 72, 6], ![25, -50, 75, 1], ![44, -62, 68, 1],
          ![30, -50, 75, 1], ![41, -64, 67, 1], ![42, -84, 52, 2], ![30, -39, 80, 1],
          ![18, -32, 83, 1], ![76, -68, 60, 4], ![35, -50, 75, 1], ![40, -69, 64, 1],
          ![54, -81, 54, 3], ![31, -34, 82, 1], ![32, -28, 84, 2], ![37, -63, 68, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block062_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 62
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block062Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 063 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block063Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 71], ![20, -40, 80, 2], ![29, -58, 58, 29], ![18, -30, 84, 3],
          ![30, -60, 70, 1], ![0, 19, 95, 19], ![80, 0, 80, 8], ![46, -47, 76, 1],
          ![28, -53, 74, 1], ![30, -60, 70, 2], ![22, -33, 83, 1], ![33, -53, 74, 1],
          ![40, -60, 70, 1], ![23, -43, 79, 1], ![24, -30, 84, 6], ![31, -57, 72, 1],
          ![47, -63, 68, 1], ![40, -60, 70, 2], ![35, -40, 80, 1], ![36, -57, 72, 1],
          ![34, -45, 78, 1], ![42, -15, 87, 3], ![14, -28, 84, 14], ![56, -50, 74, 1],
          ![36, -45, 78, 1], ![32, -16, 88, 4], ![49, -40, 79, 1], ![28, -52, 75, 1],
          ![28, -48, 77, 1], ![29, -54, 74, 1], ![28, -50, 76, 2], ![38, -61, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block063_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 63
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block063Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 064 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block064Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![111, -99, 24, 3], ![32, -50, 76, 2], ![35, -54, 74, 1], ![45, -53, 74, 1],
          ![26, -37, 82, 1], ![20, -23, 87, 1], ![40, -40, 80, 4], ![42, -57, 72, 3],
          ![28, -42, 80, 1], ![50, -60, 70, 2], ![23, -23, 87, 1], ![38, -58, 72, 1],
          ![34, -65, 68, 1], ![35, -44, 79, 1], ![36, -24, 86, 2], ![40, -48, 77, 1],
          ![24, -47, 78, 1], ![68, -60, 68, 2], ![78, -75, 57, 3], ![31, -55, 74, 1],
          ![44, -54, 74, 1], ![55, -45, 77, 1], ![40, -46, 78, 2], ![33, -47, 78, 1],
          ![36, -55, 74, 1], ![0, 0, 0, 72], ![55, -50, 75, 1], ![31, -59, 72, 1],
          ![33, -59, 72, 1], ![77, -84, 49, 7], ![68, -74, 60, 2], ![40, -64, 69, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block064_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 64
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block064Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 065 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block065Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![53, -53, 74, 1], ![40, -16, 88, 2], ![23, -31, 85, 1], ![26, -52, 76, 1],
          ![30, -24, 87, 3], ![29, -54, 75, 1], ![12, -8, 92, 4], ![50, -54, 74, 1],
          ![28, -39, 82, 1], ![30, -48, 78, 2], ![25, -44, 80, 1], ![90, -72, 57, 3],
          ![60, -60, 70, 1], ![29, -44, 80, 1], ![28, -44, 80, 2], ![78, -26, 78, 13],
          ![26, -42, 81, 1], ![36, -56, 74, 2], ![34, -65, 69, 1], ![19, -35, 84, 1],
          ![20, -40, 82, 1], ![41, -52, 76, 1], ![78, -48, 72, 6], ![49, -55, 74, 1],
          ![36, -39, 82, 1], ![32, -44, 80, 4], ![49, -44, 79, 1], ![36, -24, 87, 1],
          ![22, -38, 83, 1], ![33, -60, 72, 3], ![72, -48, 74, 2], ![26, -38, 83, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block065_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 65
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block065Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 066 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block066Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -42, 81, 1], ![50, -66, 68, 2], ![55, -40, 80, 1], ![46, -58, 73, 1],
          ![49, -47, 78, 1], ![41, -80, 59, 1], ![36, -60, 72, 4], ![41, -39, 82, 1],
          ![24, -36, 84, 3], ![38, -64, 70, 2], ![54, -57, 73, 1], ![59, -39, 80, 1],
          ![26, -52, 77, 1], ![25, -48, 79, 1], ![80, -76, 58, 2], ![54, -69, 66, 3],
          ![28, -56, 75, 1], ![88, -44, 66, 22], ![33, -56, 75, 1], ![0, 0, 0, 73],
          ![30, -58, 74, 1], ![33, -58, 74, 1], ![46, -64, 70, 2], ![58, -48, 77, 1],
          ![35, -63, 70, 7], ![92, -68, 60, 4], ![45, -72, 63, 9], ![30, -34, 85, 1],
          ![36, -60, 73, 1], ![51, -69, 67, 1], ![40, -68, 68, 2], ![54, -54, 75, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block066_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 66
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block066Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 067 of representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block067Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -40, 83, 1], ![54, -30, 84, 6], ![30, -53, 77, 1], ![24, -47, 80, 1],
          ![14, -27, 88, 1], ![29, -40, 83, 1], ![64, -64, 64, 16], ![20, -30, 87, 1],
          ![50, -44, 80, 1], ![70, -60, 70, 2], ![35, -49, 79, 1], ![23, -43, 82, 1],
          ![33, -51, 78, 3], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block067_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code 67
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block067Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Witnesses :
    Fin 68 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness :=
  Fin.append
    (Fin.append
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block007Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block016Witnesses]))
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block024Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block033Witnesses])))
    (Fin.append
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block037Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block038Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block039Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block040Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block041Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block042Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block043Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block044Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block045Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block046Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block047Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block048Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block049Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block050Witnesses]))
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block051Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block052Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block053Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block054Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block055Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block056Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block057Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block058Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block059Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block060Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block061Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block062Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block063Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block064Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block065Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block066Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block067Witnesses])))

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210_checked :
    ∀ b : Fin 68,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block038_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block039_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block040_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block041_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block042_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block043_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block044_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block045_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block046_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block047_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block048_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block049_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block050_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block051_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block052_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block053_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block054_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block055_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block056_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block057_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block058_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block059_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block060_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block061_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block062_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block063_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block064_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block065_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block066_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Block067_checked

/-- The checked finite certificate for representative 210. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative210_checked

end Freely290
