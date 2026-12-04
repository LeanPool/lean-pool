/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeCrossNeighborFourteenEscalationCore

/-! # Generated one two three cross neighbor fourteen upgrades 10

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- Escalation code for representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 5, 9)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![2, -3, 1, 1], ![3, 0, 0, 3], ![5, -5, 0, 1],
          ![6, -5, 1, 1], ![4, 0, 0, 4], ![3, 1, 5, 1], ![6, -6, 2, 1], ![4, -6, 2, 2],
          ![2, 3, 6, 1], ![2, -2, 6, 1], ![6, -8, 2, 1], ![6, -5, 5, 1], ![6, 0, 0, 6],
          ![11, -8, 2, 1], ![3, -3, 7, 1], ![10, -10, 0, 2], ![5, -4, 7, 1],
          ![7, 0, 0, 7], ![3, -3, 8, 1], ![6, -9, 3, 3], ![12, -10, 2, 2], ![7, -8, 6, 1],
          ![5, -7, 7, 1], ![8, 0, 0, 8], ![11, -6, 7, 1], ![5, 0, 10, 1], ![3, -2, 10, 1],
          ![16, -5, 6, 1], ![6, 2, 10, 2], ![3, -4, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 0, 9], ![12, -12, 4, 2], ![6, -5, 10, 1], ![1, 2, 12, 1], ![7, -12, 6, 1],
          ![5, -4, 11, 1], ![8, -12, 4, 4], ![15, -15, 0, 3], ![5, -2, 12, 1],
          ![4, 6, 12, 2], ![6, -3, 12, 1], ![5, -4, 12, 1], ![11, -5, 11, 1],
          ![8, -9, 10, 1], ![4, -4, 12, 2], ![3, -3, 13, 1], ![11, 0, 0, 11],
          ![12, -16, 4, 2], ![18, -15, 3, 3], ![13, -18, 2, 1], ![11, -6, 12, 1],
          ![10, -7, 12, 1], ![12, -10, 10, 2], ![12, -14, 8, 1], ![8, -12, 10, 1],
          ![12, 0, 0, 12], ![12, -5, 13, 1], ![13, -12, 10, 1], ![15, -7, 12, 1],
          ![8, -8, 13, 1], ![22, -16, 4, 2], ![27, -8, 6, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![7, -9, 13, 1], ![6, -6, 14, 2], ![8, -4, 15, 1], ![13, 0, 0, 13], ![9, 3, 15, 3],
          ![2, -3, 16, 1], ![20, -20, 0, 4], ![7, -3, 16, 1], ![5, -7, 15, 1],
          ![10, -8, 14, 2], ![15, -2, 15, 1], ![18, -18, 6, 3], ![13, -13, 12, 1],
          ![12, -3, 16, 1], ![14, 0, 0, 14], ![7, -9, 15, 1], ![15, -15, 11, 1],
          ![6, -6, 16, 2], ![19, -10, 13, 1], ![13, -13, 13, 1], ![7, -8, 16, 1],
          ![8, -14, 13, 1], ![12, -18, 6, 6], ![5, -9, 16, 1], ![7, -13, 14, 1],
          ![24, -20, 4, 4], ![8, -7, 17, 1], ![6, -10, 16, 1], ![17, -17, 11, 1],
          ![6, 9, 18, 3], ![14, -16, 12, 2], ![13, -17, 12, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![5, -9, 17, 1], ![10, -14, 14, 2], ![10, -9, 17, 1], ![1, 0, 20, 1],
          ![7, -12, 16, 1], ![8, -14, 15, 1], ![16, 0, 0, 16], ![3, -2, 20, 1],
          ![6, -6, 18, 3], ![22, -12, 14, 2], ![8, -9, 18, 1], ![11, -15, 15, 1],
          ![3, -4, 20, 1], ![8, -12, 17, 1], ![10, 0, 20, 2], ![18, -24, 6, 3],
          ![16, -8, 18, 1], ![6, -4, 20, 2], ![8, -13, 17, 1], ![17, 0, 0, 17],
          ![11, -15, 16, 1], ![14, -21, 7, 7], ![32, -10, 12, 2], ![13, -17, 15, 1],
          ![17, -18, 14, 1], ![12, 4, 20, 4], ![18, -15, 15, 3], ![21, -8, 18, 1],
          ![13, -7, 20, 1], ![10, -5, 21, 1], ![6, -8, 20, 2], ![11, -17, 16, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -18, 14, 1], ![18, 0, 0, 18], ![16, -13, 18, 1], ![10, -10, 20, 1],
          ![11, -10, 20, 1], ![12, -7, 21, 1], ![24, -24, 8, 4], ![23, -24, 10, 1],
          ![5, -9, 21, 1], ![12, -10, 20, 2], ![10, -9, 21, 1], ![8, -12, 20, 1],
          ![33, -24, 6, 3], ![26, -15, 16, 1], ![2, 4, 24, 2], ![6, -8, 22, 1],
          ![19, 0, 0, 19], ![14, -24, 12, 2], ![16, -18, 17, 1], ![9, -9, 21, 3],
          ![15, -20, 16, 1], ![10, -19, 17, 1], ![10, -8, 22, 2], ![12, -14, 20, 1],
          ![13, -14, 20, 1], ![16, -24, 8, 8], ![20, -9, 21, 1], ![7, -13, 21, 1],
          ![11, -15, 20, 1], ![12, -13, 21, 1], ![30, -30, 0, 6], ![7, -9, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -19, 18, 1], ![10, -4, 24, 2], ![8, -2, 25, 1], ![11, -21, 17, 1],
          ![13, -9, 23, 1], ![15, -12, 21, 3], ![8, 12, 24, 4], ![11, -15, 21, 1],
          ![11, -13, 22, 1], ![12, -6, 24, 2], ![28, -18, 17, 1], ![12, -8, 24, 1],
          ![19, -20, 18, 1], ![16, -13, 22, 1], ![10, -8, 24, 2], ![5, -7, 25, 1],
          ![21, 0, 0, 21], ![22, -10, 22, 2], ![10, -7, 25, 1], ![11, -17, 21, 1],
          ![11, -13, 23, 1], ![12, -19, 20, 1], ![16, -18, 20, 2], ![9, -9, 24, 3],
          ![7, -9, 25, 1], ![8, -8, 24, 4], ![12, -18, 21, 1], ![3, -3, 27, 1],
          ![11, -20, 20, 1], ![36, -20, 15, 1], ![6, -6, 26, 2], ![7, -13, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -17, 22, 1], ![22, 0, 0, 22], ![18, -27, 9, 9], ![20, -20, 20, 1],
          ![25, -25, 16, 1], ![18, -17, 22, 1], ![24, -32, 8, 4], ![17, -13, 24, 1],
          ![19, -15, 23, 1], ![36, -30, 6, 6], ![16, -20, 21, 1], ![13, -22, 20, 1],
          ![15, -22, 20, 1], ![14, -25, 18, 1], ![26, -36, 4, 2], ![26, -20, 20, 1],
          ![21, -18, 22, 1], ![22, -12, 24, 2], ![8, -14, 25, 1], ![23, 0, 0, 23],
          ![21, -24, 18, 3], ![16, -18, 23, 1], ![20, -14, 24, 2], ![35, -35, 0, 7],
          ![28, -24, 18, 1], ![24, -20, 20, 4], ![28, -14, 23, 1], ![15, -21, 21, 3],
          ![15, -15, 25, 1], ![16, -21, 22, 1], ![24, -28, 16, 2], ![12, -18, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -14, 26, 1], ![16, -24, 20, 2], ![8, -12, 27, 1], ![13, -22, 22, 1],
          ![15, -22, 22, 1], ![10, -17, 25, 1], ![24, 0, 0, 24], ![22, -12, 26, 1],
          ![15, -17, 25, 1], ![24, -10, 26, 2], ![27, -22, 21, 1], ![13, -23, 22, 1],
          ![20, -14, 26, 1], ![33, -18, 21, 3], ![26, -24, 20, 2], ![25, -25, 20, 1],
          ![15, -25, 21, 1], ![30, -14, 24, 2], ![15, -14, 27, 1], ![11, -17, 26, 1],
          ![13, -19, 25, 1], ![22, -29, 18, 1], ![16, -16, 26, 2], ![11, -13, 28, 1],
          ![15, 0, 30, 3], ![44, -32, 8, 4], ![20, -14, 27, 1], ![13, -7, 30, 1],
          ![8, -14, 28, 1], ![16, -20, 25, 1], ![54, -16, 12, 2], ![9, -6, 30, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -24, 22, 1], ![14, -18, 26, 2], ![17, -24, 23, 1], ![15, -19, 26, 1],
          ![15, -17, 27, 1], ![12, -23, 24, 1], ![12, -12, 28, 4], ![17, -23, 24, 1],
          ![11, -7, 31, 1], ![16, -8, 30, 2], ![48, -15, 18, 3], ![16, -20, 26, 1],
          ![19, -25, 23, 1], ![22, -23, 24, 1], ![26, 0, 0, 26], ![10, -12, 30, 1],
          ![20, -20, 26, 1], ![18, 6, 30, 6], ![42, -35, 7, 7], ![25, -19, 26, 1],
          ![15, -12, 30, 1], ![11, -10, 31, 1], ![4, -6, 32, 2], ![11, -18, 28, 1],
          ![13, -18, 28, 1], ![40, -40, 0, 8], ![15, -10, 31, 1], ![17, -22, 26, 1],
          ![9, -12, 30, 3], ![17, -24, 25, 1], ![14, -6, 32, 2], ![11, -21, 27, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -22, 26, 1], ![10, -14, 30, 2], ![22, -33, 11, 11], ![27, 0, 0, 27],
          ![7, -13, 31, 1], ![16, -25, 25, 1], ![20, -16, 28, 4], ![14, -20, 28, 1],
          ![20, -32, 20, 1], ![30, -4, 30, 2], ![22, -19, 28, 1], ![22, -14, 30, 1],
          ![19, -20, 28, 1], ![20, -22, 27, 1], ![36, -36, 12, 6], ![10, -12, 32, 1],
          ![13, -23, 27, 1], ![26, -26, 24, 2], ![23, -22, 27, 1], ![15, -25, 26, 1],
          ![15, -12, 32, 1], ![18, -15, 30, 3], ![24, -6, 32, 2], ![15, -27, 25, 1],
          ![21, -25, 26, 1], ![28, 0, 0, 28], ![20, -27, 25, 1], ![10, -14, 32, 1],
          ![27, -20, 28, 1], ![20, -24, 27, 1], ![14, -18, 30, 2], ![13, -23, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![3, 6, 36, 3], ![30, -30, 22, 2], ![18, -23, 28, 1], ![25, -17, 30, 1],
          ![17, -17, 31, 1], ![8, -13, 33, 1], ![12, -12, 32, 4], ![21, -36, 18, 3],
          ![13, -24, 28, 1], ![38, -20, 26, 2], ![30, -25, 26, 1], ![17, -29, 25, 1],
          ![25, -35, 20, 1], ![12, -14, 33, 1], ![26, -26, 26, 2], ![22, -24, 28, 1],
          ![29, 0, 0, 29], ![14, -16, 32, 2], ![15, -12, 33, 3], ![27, -27, 26, 1],
          ![19, -25, 28, 1], ![14, -15, 33, 1], ![16, -28, 26, 2], ![11, -18, 32, 1],
          ![13, -18, 32, 1], ![24, -36, 12, 12], ![6, -3, 37, 1], ![23, -27, 27, 1],
          ![20, -22, 30, 1], ![20, -20, 31, 1], ![10, -18, 32, 2], ![23, -17, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -19, 31, 1], ![14, -26, 28, 2], ![8, -12, 35, 1], ![30, -34, 22, 1],
          ![45, -45, 0, 9], ![13, -12, 35, 1], ![48, -40, 8, 8], ![17, -33, 24, 1],
          ![13, -24, 30, 1], ![16, -14, 34, 2], ![11, -6, 37, 1], ![15, -6, 36, 3],
          ![28, -22, 30, 1], ![28, -28, 27, 1], ![12, -20, 32, 2], ![11, -21, 32, 1],
          ![19, -35, 23, 1], ![34, -34, 22, 2], ![16, -25, 30, 1], ![31, -13, 33, 1],
          ![21, 7, 35, 7], ![20, -25, 30, 1], ![12, 18, 36, 6], ![21, -21, 32, 1],
          ![13, -22, 32, 1], ![28, -32, 24, 4], ![27, -22, 31, 1], ![18, -22, 32, 1],
          ![22, -32, 26, 1], ![18, -9, 36, 3], ![26, -34, 24, 2], ![37, -25, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, 0, 0, 31], ![10, -18, 34, 2], ![16, -23, 32, 1], ![17, -30, 28, 1],
          ![19, -30, 28, 1], ![25, -24, 31, 1], ![20, -28, 28, 4], ![15, -17, 35, 1],
          ![15, -12, 36, 3], ![20, -18, 34, 2], ![20, -32, 27, 1], ![23, -27, 30, 1],
          ![15, -15, 36, 1], ![8, -13, 37, 1], ![2, 0, 40, 2], ![33, -15, 33, 3],
          ![13, -13, 37, 1], ![14, -24, 32, 2], ![26, -35, 25, 1], ![14, -10, 38, 1],
          ![23, -17, 35, 1], ![26, -39, 13, 13], ![16, -28, 30, 2], ![11, -17, 36, 1],
          ![17, -19, 35, 1], ![32, 0, 0, 32], ![24, -27, 30, 3], ![42, -42, 14, 7],
          ![17, -17, 36, 1], ![17, -24, 33, 1], ![6, -4, 40, 2], ![12, -18, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -35, 26, 1], ![12, -12, 36, 6], ![26, -23, 33, 1], ![17, -18, 36, 1],
          ![16, -30, 30, 1], ![14, -25, 33, 1], ![44, -24, 28, 4], ![15, -27, 32, 1],
          ![19, -25, 33, 1], ![16, -18, 36, 2], ![10, -17, 37, 1], ![13, -17, 37, 1],
          ![9, -9, 39, 3], ![25, -20, 35, 1], ![22, -30, 30, 2], ![11, -20, 36, 1],
          ![18, -34, 28, 1], ![6, -8, 40, 2], ![11, -18, 37, 1], ![33, 0, 0, 33],
          ![7, -13, 39, 1], ![16, -30, 31, 1], ![16, -24, 34, 2], ![23, -28, 32, 1],
          ![21, -20, 36, 1], ![20, 0, 40, 4], ![10, -19, 37, 1], ![20, -32, 30, 1],
          ![15, -29, 32, 1], ![22, -35, 28, 1], ![36, -48, 12, 6], ![23, -39, 25, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -32, 30, 1], ![32, -16, 36, 2], ![17, -24, 35, 1], ![17, -22, 36, 1],
          ![25, -29, 32, 1], ![54, -45, 9, 9], ![12, -8, 40, 4], ![15, -12, 40, 1],
          ![21, -22, 36, 1], ![16, -26, 34, 2], ![12, -23, 36, 1], ![11, -21, 37, 1],
          ![17, -23, 36, 1], ![16, -21, 37, 1], ![34, 0, 0, 34], ![21, -25, 35, 1],
          ![39, -54, 6, 3], ![22, -30, 32, 2], ![16, -31, 32, 1], ![23, -29, 33, 1],
          ![15, -24, 36, 1], ![15, -22, 37, 1], ![28, -42, 14, 14], ![33, -18, 36, 3],
          ![20, -24, 36, 1], ![64, -20, 24, 4], ![12, -18, 39, 1], ![23, -19, 38, 1],
          ![19, -20, 38, 1], ![26, -21, 37, 1], ![26, -34, 30, 2], ![27, -33, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -24, 36, 1], ![34, -36, 28, 2], ![30, -21, 36, 3], ![25, -32, 32, 1],
          ![21, -23, 37, 1], ![32, -29, 33, 1], ![24, 8, 40, 8], ![13, -17, 40, 1],
          ![25, -27, 35, 1], ![36, -30, 30, 6], ![28, -22, 37, 1], ![8, -12, 42, 1],
          ![11, -15, 41, 1], ![26, -23, 37, 1], ![42, -16, 36, 2], ![15, -15, 41, 1],
          ![21, -35, 31, 1], ![26, -14, 40, 2], ![16, -27, 36, 1], ![11, -13, 42, 1],
          ![36, -42, 24, 3], ![3, -2, 45, 1], ![20, -10, 42, 2], ![13, -19, 40, 1],
          ![21, -23, 38, 1], ![12, -16, 40, 4], ![32, -39, 28, 1], ![24, -36, 30, 3],
          ![22, -40, 28, 1], ![14, 21, 42, 7], ![22, -34, 32, 2], ![11, -20, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -17, 41, 1], ![44, -36, 28, 2], ![26, -33, 33, 1], ![5, -5, 45, 1],
          ![23, -24, 38, 1], ![14, -25, 38, 1], ![36, 0, 0, 36], ![15, -29, 36, 1],
          ![17, -23, 39, 1], ![32, -26, 36, 2], ![23, -34, 33, 1], ![31, -33, 33, 1],
          ![23, -27, 37, 1], ![36, -15, 39, 3], ![20, -20, 40, 2], ![25, -29, 36, 1],
          ![25, -20, 40, 1], ![22, -20, 40, 2], ![31, -30, 35, 1], ![15, -17, 42, 1],
          ![55, -55, 0, 11], ![22, -35, 33, 1], ![24, -14, 42, 2], ![20, -22, 40, 1],
          ![39, -36, 30, 3], ![48, -48, 16, 8], ![20, -17, 42, 1], ![15, -29, 37, 1],
          ![16, -18, 42, 1], ![20, -29, 37, 1], ![46, -48, 20, 2], ![45, -21, 36, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -22, 40, 1], ![10, -18, 42, 2], ![32, -25, 38, 1], ![37, 0, 0, 37],
          ![15, 3, 47, 1], ![25, -20, 41, 1], ![24, -20, 40, 4], ![18, -24, 40, 1],
          ![21, -28, 38, 1], ![20, -18, 42, 2], ![24, -24, 39, 3], ![21, -32, 36, 1],
          ![22, -32, 36, 1], ![30, -29, 37, 1], ![16, -24, 40, 2], ![15, -25, 40, 1],
          ![17, -29, 38, 1], ![66, -48, 12, 6], ![16, -31, 37, 1], ![11, -21, 42, 1],
          ![21, -31, 37, 1], ![16, -21, 42, 1], ![52, -30, 32, 2], ![25, -39, 32, 1],
          ![14, -14, 42, 7], ![4, 8, 48, 4], ![17, -28, 39, 1], ![17, -30, 38, 1],
          ![81, -24, 18, 3], ![28, -29, 38, 1], ![12, -16, 44, 2], ![16, -10, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -22, 42, 1], ![38, 0, 0, 38], ![8, -8, 47, 1], ![21, -27, 39, 3],
          ![15, -27, 40, 1], ![16, -25, 41, 1], ![28, -48, 24, 4], ![23, -22, 42, 1],
          ![31, -35, 35, 1], ![32, -36, 34, 2], ![18, -33, 37, 1], ![21, -33, 37, 1],
          ![27, -39, 33, 1], ![12, -13, 46, 1], ![18, -18, 42, 6], ![21, -35, 36, 1],
          ![23, -23, 42, 1], ![30, -40, 32, 2], ![26, -25, 41, 1], ![10, -14, 46, 1],
          ![43, -38, 32, 1], ![24, -12, 45, 3], ![20, -38, 34, 2], ![25, -37, 35, 1],
          ![30, -22, 42, 1], ![20, -16, 44, 4], ![16, -27, 41, 1], ![11, -15, 46, 1],
          ![31, -35, 36, 1], ![20, -17, 45, 1], ![24, -28, 40, 2], ![42, -56, 14, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, 0, 0, 39], ![26, -28, 40, 2], ![37, -28, 39, 1], ![21, -23, 43, 1],
          ![11, -13, 47, 1], ![17, -28, 41, 1], ![32, -48, 16, 16], ![27, 9, 45, 9],
          ![21, -30, 40, 1], ![40, -18, 42, 2], ![18, -19, 45, 1], ![18, -34, 38, 1],
          ![8, -2, 50, 1], ![38, -33, 37, 1], ![14, -26, 42, 2], ![46, -32, 36, 1],
          ![15, -29, 41, 1], ![22, -30, 40, 2], ![6, -9, 48, 3], ![27, -39, 35, 1],
          ![17, -33, 39, 1], ![20, -20, 45, 1], ![24, -26, 42, 2], ![33, -43, 32, 1],
          ![19, -35, 38, 1], ![60, -60, 0, 12], ![28, -24, 43, 1], ![16, -28, 42, 1],
          ![18, -28, 42, 1], ![20, -30, 41, 1], ![14, -18, 46, 2], ![38, -48, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -37, 37, 1], ![26, -38, 36, 2], ![15, -22, 45, 1], ![25, -32, 40, 1],
          ![21, -9, 48, 3], ![32, -24, 43, 1], ![20, -8, 48, 4], ![15, -20, 46, 1],
          ![16, -20, 46, 1], ![16, -4, 50, 2], ![12, -2, 51, 1], ![15, -21, 45, 3],
          ![30, -32, 40, 1], ![14, -15, 48, 1], ![22, -42, 34, 2], ![23, -13, 48, 1],
          ![35, -29, 41, 1], ![26, -18, 46, 2], ![16, -28, 43, 1], ![25, -40, 36, 1],
          ![26, -40, 36, 1], ![13, -24, 45, 1], ![30, -24, 42, 6], ![25, -17, 47, 1],
          ![22, -34, 40, 1], ![16, 24, 48, 8], ![42, -35, 35, 7], ![17, -22, 46, 1],
          ![32, -18, 46, 1], ![45, -6, 45, 3], ![22, -30, 42, 2], ![28, -34, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, 0, 0, 41], ![22, -26, 44, 2], ![22, -33, 41, 1], ![26, -38, 38, 1],
          ![21, -35, 40, 1], ![66, -55, 11, 11], ![24, -12, 48, 4], ![11, -21, 47, 1],
          ![54, -54, 18, 9], ![56, -36, 34, 2], ![19, -30, 43, 1], ![20, -32, 42, 1],
          ![27, -22, 46, 1], ![20, -34, 41, 1], ![24, -16, 48, 2], ![39, -39, 36, 3],
          ![25, -32, 42, 1], ![38, -40, 36, 2], ![15, -22, 47, 1], ![20, -12, 50, 1],
          ![8, -14, 50, 1], ![34, -51, 17, 17], ![32, -26, 44, 2], ![14, -20, 48, 1],
          ![15, -25, 46, 1], ![20, -16, 48, 4], ![36, -9, 48, 3], ![13, -23, 47, 1],
          ![23, -27, 45, 1], ![26, -33, 42, 1], ![10, -14, 50, 2], ![23, -37, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -32, 42, 1], ![42, 0, 0, 42], ![32, -38, 39, 1], ![25, -25, 46, 1],
          ![20, -34, 42, 1], ![30, -35, 41, 1], ![44, -20, 44, 4], ![31, -35, 41, 1],
          ![25, -34, 42, 1], ![20, -14, 50, 2], ![20, -24, 47, 1], ![33, -33, 42, 1],
          ![21, -27, 45, 3], ![18, -29, 45, 1], ![22, -34, 42, 2], ![21, -33, 43, 1],
          ![30, -34, 42, 1], ![22, -26, 46, 2], ![25, -24, 47, 1], ![45, -45, 33, 3],
          ![13, -23, 48, 1], ![22, -37, 41, 1], ![24, -38, 40, 2], ![39, -40, 38, 1],
          ![27, -29, 45, 1], ![32, -36, 40, 4], ![20, -30, 45, 1], ![27, -27, 46, 1],
          ![35, -34, 42, 1], ![23, -34, 43, 1], ![18, -18, 48, 6], ![46, -48, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -24, 48, 1], ![14, -18, 50, 2], ![27, -34, 43, 1], ![43, 0, 0, 43],
          ![41, -35, 41, 1], ![57, -30, 39, 3], ![16, -16, 48, 8], ![65, -65, 0, 13],
          ![19, -35, 43, 1], ![24, -36, 42, 2], ![28, -17, 50, 1], ![16, -20, 50, 1],
          ![19, -25, 48, 1], ![12, -23, 49, 1], ![6, -6, 54, 2], ![17, -23, 49, 1],
          ![39, -39, 39, 3], ![22, -40, 40, 2], ![16, -28, 47, 1], ![21, -30, 46, 1],
          ![20, -14, 52, 1], ![21, -28, 47, 1], ![72, -40, 30, 2], ![21, -24, 48, 3],
          ![25, -30, 46, 1], ![12, -12, 52, 4], ![36, -30, 45, 1], ![15, -19, 51, 1],
          ![77, -56, 14, 7], ![39, -50, 33, 1], ![14, -26, 48, 2], ![28, -38, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -22, 50, 1], ![26, -34, 44, 2], ![24, -42, 39, 3], ![33, -27, 47, 1],
          ![31, -38, 42, 1], ![16, -20, 51, 1], ![44, 0, 0, 44], ![23, -22, 50, 1],
          ![33, -38, 42, 1], ![36, -54, 18, 18], ![20, -20, 51, 1], ![16, -28, 48, 1],
          ![18, -28, 48, 1], ![23, -34, 45, 1], ![40, -40, 40, 2], ![36, -38, 42, 1],
          ![18, -18, 52, 1], ![50, -50, 32, 2], ![23, -38, 43, 1], ![17, -24, 50, 1],
          ![15, -27, 48, 3], ![23, -14, 53, 1], ![36, -34, 44, 2], ![17, -29, 48, 1],
          ![21, -31, 47, 1], ![48, -64, 16, 8], ![22, -15, 53, 1], ![21, -39, 42, 3],
          ![25, -35, 45, 1], ![16, -25, 50, 1], ![34, -26, 48, 2], ![37, -23, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -39, 43, 1], ![38, -30, 46, 2], ![28, -48, 37, 1], ![21, -21, 49, 7],
          ![20, -34, 46, 1], ![17, -28, 49, 1], ![72, -60, 12, 12], ![11, -21, 52, 1],
          ![25, -34, 46, 1], ![32, -40, 42, 2], ![26, -25, 50, 1], ![32, -44, 40, 1],
          ![23, -9, 55, 1], ![24, -21, 51, 3], ![26, -44, 40, 2], ![13, -19, 53, 1],
          ![30, -34, 46, 1], ![30, -44, 40, 2], ![36, -35, 45, 1], ![15, -27, 50, 1],
          ![23, -42, 42, 1], ![31, -22, 51, 1], ![28, -50, 36, 2], ![15, -25, 51, 1],
          ![18, -30, 48, 3], ![52, -72, 8, 4], ![28, -37, 45, 1], ![46, -30, 46, 1],
          ![13, -23, 52, 1], ![20, -34, 47, 1], ![52, -40, 40, 2], ![51, -51, 33, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -22, 52, 1], ![42, -36, 44, 2], ![16, -6, 57, 1], ![23, -43, 42, 1],
          ![33, -33, 47, 1], ![48, -53, 33, 1], ![44, -24, 48, 4], ![15, -24, 52, 1],
          ![35, -37, 45, 1], ![16, -28, 50, 2], ![18, 27, 54, 9], ![17, -29, 50, 1],
          ![23, -33, 48, 1], ![22, -37, 46, 1], ![46, 0, 0, 46], ![40, -42, 42, 1],
          ![23, -29, 50, 1], ![42, -48, 36, 6], ![32, -48, 39, 1], ![25, -44, 42, 1],
          ![27, -39, 45, 1], ![28, -39, 45, 1], ![32, -36, 46, 2], ![16, -30, 50, 1],
          ![22, -34, 48, 1], ![40, -28, 48, 4], ![17, -28, 51, 1], ![22, -38, 46, 1],
          ![39, -51, 36, 3], ![10, -15, 56, 1], ![70, -70, 0, 14], ![27, -38, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -30, 50, 1], ![56, -48, 36, 2], ![38, -57, 19, 19], ![15, -27, 51, 3],
          ![19, -35, 48, 1], ![22, -35, 48, 1], ![48, -40, 40, 8], ![23, -37, 47, 1],
          ![30, -30, 50, 1], ![56, -28, 46, 2], ![18, -27, 52, 1], ![25, -39, 46, 1],
          ![27, -47, 41, 1], ![14, -25, 53, 1], ![30, -42, 42, 6], ![23, -27, 52, 1],
          ![19, -25, 53, 1], ![30, -30, 50, 2], ![16, -30, 51, 1], ![47, 0, 0, 47],
          ![23, -32, 50, 1], ![30, -27, 51, 3], ![32, -42, 44, 2], ![31, -46, 42, 1],
          ![21, -40, 46, 1], ![48, -56, 32, 4], ![28, -38, 47, 1], ![28, -32, 50, 1],
          ![27, -45, 43, 1], ![23, -42, 45, 1], ![24, -36, 48, 2], ![30, -40, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![3, 0, 60, 3], ![20, -28, 52, 2], ![10, -19, 56, 1], ![28, -28, 52, 1],
          ![15, -19, 56, 1], ![35, -28, 49, 7], ![32, -48, 40, 4], ![21, -36, 48, 3],
          ![30, -50, 40, 1], ![16, -24, 54, 2], ![20, -22, 55, 1], ![18, -34, 50, 1],
          ![11, -20, 56, 1], ![21, -32, 51, 1], ![26, -44, 44, 2], ![23, -38, 48, 1],
          ![33, -28, 52, 1], ![30, -44, 44, 2], ![24, -42, 45, 3], ![20, -20, 56, 1],
          ![28, -38, 48, 1], ![11, -18, 57, 1], ![20, -34, 50, 2], ![33, 11, 55, 11],
          ![26, -42, 46, 1], ![48, 0, 0, 48], ![16, -31, 52, 1], ![23, -17, 57, 1],
          ![21, -31, 52, 1], ![22, -39, 48, 1], ![44, -24, 52, 2], ![32, -42, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -15, 58, 1], ![30, -34, 50, 2], ![28, -39, 48, 1], ![17, -22, 56, 1],
          ![9, -6, 60, 3], ![33, -44, 45, 1], ![48, -20, 52, 4], ![18, -32, 52, 1],
          ![20, -32, 52, 1], ![54, -44, 42, 2], ![19, -30, 53, 1], ![18, -18, 54, 9],
          ![22, -40, 48, 1], ![27, -38, 49, 1], ![26, -46, 44, 2], ![27, -40, 48, 1],
          ![35, -35, 50, 1], ![40, -28, 52, 2], ![78, -65, 13, 13], ![11, -21, 57, 1],
          ![37, -39, 48, 1], ![20, -37, 50, 1], ![66, -36, 42, 6], ![23, -33, 52, 1],
          ![25, -37, 50, 1], ![52, -48, 40, 4], ![36, -45, 45, 1], ![20, -24, 56, 1],
          ![35, -20, 56, 1], ![24, -27, 54, 3], ![50, -50, 40, 2], ![31, -25, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![49, 0, 0, 49], ![30, -50, 42, 2], ![41, -48, 43, 1], ![23, -27, 55, 1],
          ![31, -33, 52, 1], ![26, -21, 57, 1], ![60, -28, 48, 4], ![21, -25, 56, 1],
          ![33, -45, 45, 3], ![30, -28, 54, 2], ![16, -23, 57, 1], ![31, -45, 46, 1],
          ![19, -20, 58, 1], ![15, -10, 61, 1], ![22, -34, 52, 2], ![9, -12, 60, 3],
          ![33, -54, 40, 1], ![26, -38, 50, 2], ![38, -37, 50, 1], ![23, -39, 50, 1],
          ![33, -47, 45, 1], ![43, -42, 47, 1], ![44, -58, 36, 2], ![35, -47, 45, 1],
          ![44, -40, 48, 1], ![32, -32, 52, 4], ![24, -36, 51, 3], ![37, -53, 41, 1],
          ![31, -37, 51, 1], ![28, -43, 48, 1], ![22, -26, 56, 2], ![35, -52, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -39, 50, 1], ![30, 0, 60, 6], ![16, -30, 55, 1], ![25, -40, 50, 1],
          ![26, -40, 50, 1], ![27, -34, 53, 1], ![88, -64, 16, 8], ![21, -21, 56, 7],
          ![27, -47, 46, 1], ![40, -28, 54, 2], ![36, -43, 48, 1], ![31, -47, 46, 1],
          ![54, -72, 18, 9], ![22, -35, 53, 1], ![26, -14, 60, 2], ![25, -37, 52, 1],
          ![25, -39, 51, 1], ![16, -28, 56, 2], ![36, -53, 42, 1], ![48, -24, 54, 3],
          ![18, -24, 58, 1], ![22, -43, 49, 1], ![32, -40, 50, 2], ![15, -27, 57, 1],
          ![66, -66, 22, 11], ![108, -32, 24, 4], ![20, -27, 57, 1], ![21, -38, 52, 1],
          ![23, -38, 52, 1], ![21, -40, 51, 1], ![18, -12, 60, 6], ![16, -30, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -25, 58, 1], ![50, -48, 44, 2], ![25, -32, 55, 1], ![41, -40, 50, 1],
          ![28, -42, 50, 1], ![24, -39, 51, 3], ![28, -36, 52, 4], ![37, -43, 49, 1],
          ![26, -30, 56, 1], ![34, -48, 46, 2], ![20, -39, 52, 1], ![33, -42, 50, 1],
          ![25, -39, 52, 1], ![12, -18, 61, 1], ![30, -38, 52, 2], ![35, -42, 50, 1],
          ![51, 0, 0, 51], ![30, -34, 54, 2], ![20, -29, 57, 1], ![25, -20, 60, 1],
          ![33, -27, 57, 1], ![42, -43, 49, 1], ![24, -46, 48, 2], ![33, -45, 48, 3],
          ![25, -29, 57, 1], ![24, -24, 56, 8], ![23, -34, 55, 1], ![21, -32, 56, 1],
          ![22, -32, 56, 1], ![28, -38, 53, 1], ![34, -46, 48, 2], ![13, -13, 63, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, -38, 52, 1], ![22, -14, 62, 2], ![42, -63, 21, 21], ![28, -44, 50, 1],
          ![25, -49, 47, 1], ![32, -42, 51, 1], ![32, -16, 60, 4], ![17, -33, 56, 1],
          ![32, -44, 50, 1], ![96, -30, 36, 6], ![16, -31, 57, 1], ![37, -25, 58, 1],
          ![21, -31, 57, 1], ![36, -42, 51, 1], ![32, -40, 52, 2], ![27, -33, 56, 1],
          ![17, -24, 60, 1], ![38, -50, 46, 2], ![26, -45, 50, 1], ![23, -29, 58, 1],
          ![39, -51, 45, 3], ![30, -45, 50, 1], ![44, -46, 48, 2], ![23, -24, 60, 1],
          ![36, -48, 48, 1], ![52, 0, 0, 52], ![38, -63, 37, 1], ![51, -54, 42, 3],
          ![19, -30, 58, 1], ![25, -44, 51, 1], ![20, -24, 60, 2], ![27, -49, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -9, 65, 1], ![40, -40, 52, 2], ![28, -32, 57, 1], ![33, -42, 52, 1],
          ![21, -35, 56, 1], ![18, -33, 57, 1], ![36, 12, 60, 12], ![25, -35, 56, 1],
          ![23, -33, 57, 1], ![84, -70, 14, 14], ![26, -43, 52, 1], ![11, -21, 62, 1],
          ![51, -56, 42, 1], ![54, -45, 45, 9], ![50, -38, 52, 2], ![31, -43, 52, 1],
          ![41, -35, 55, 1], ![30, -24, 60, 2], ![20, -24, 61, 1], ![25, -47, 50, 1],
          ![32, -50, 48, 1], ![20, -27, 60, 1], ![22, -20, 62, 2], ![35, -37, 55, 1],
          ![63, -24, 54, 3], ![8, -12, 64, 4], ![16, -25, 61, 1], ![37, -50, 48, 1],
          ![25, -27, 60, 1], ![20, -25, 61, 1], ![22, -36, 56, 2], ![39, -21, 60, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![37, -30, 58, 1], ![26, -36, 56, 2], ![28, -27, 60, 1], ![53, 0, 0, 53],
          ![47, -32, 56, 1], ![45, -44, 51, 1], ![80, -80, 0, 16], ![41, -45, 51, 1],
          ![21, -23, 62, 1], ![30, -20, 62, 2], ![30, -15, 63, 3], ![23, -23, 62, 1],
          ![17, -29, 60, 1], ![28, -33, 58, 1], ![34, -44, 52, 2], ![33, -43, 53, 1],
          ![22, -38, 56, 1], ![18, -24, 60, 6], ![25, -40, 55, 1], ![22, -34, 58, 1],
          ![23, -34, 58, 1], ![36, -43, 53, 1], ![34, -48, 50, 2], ![27, -29, 60, 1],
          ![33, -33, 58, 1], ![28, -12, 64, 4], ![32, -49, 50, 1], ![26, -46, 52, 1],
          ![33, -51, 48, 3], ![32, -44, 53, 1], ![22, -42, 54, 2], ![31, -46, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -35, 58, 1], ![42, -44, 52, 2], ![10, -17, 65, 1], ![66, -54, 42, 3],
          ![49, -56, 42, 7], ![28, -37, 57, 1], ![20, -28, 60, 4], ![36, -46, 52, 1],
          ![27, -45, 53, 1], ![44, -66, 22, 22], ![38, -57, 45, 1], ![15, -29, 61, 1],
          ![25, -47, 52, 1], ![28, -47, 52, 1], ![54, 0, 0, 54], ![35, -50, 50, 1],
          ![25, -40, 56, 1], ![14, -26, 62, 2], ![41, -40, 55, 1], ![25, -29, 61, 1],
          ![18, -32, 60, 1], ![48, -39, 54, 3], ![32, -50, 50, 2], ![23, -32, 60, 1],
          ![23, -27, 62, 1], ![40, -32, 56, 8], ![20, -30, 61, 1], ![25, -27, 62, 1],
          ![19, -25, 63, 1], ![20, -39, 57, 1], ![28, -40, 56, 2], ![25, -39, 57, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -30, 60, 3], ![40, -64, 40, 2], ![12, -23, 64, 1], ![33, -48, 52, 1],
          ![23, -28, 62, 1], ![30, -39, 57, 1], ![60, -8, 60, 4], ![33, -30, 60, 3],
          ![36, -48, 52, 1], ![44, -38, 56, 2], ![22, -23, 64, 1], ![35, -49, 49, 7],
          ![38, -48, 52, 1], ![20, -29, 62, 1], ![44, -28, 60, 2], ![25, -49, 52, 1],
          ![18, -34, 60, 1], ![38, -40, 56, 2], ![36, -21, 63, 3], ![25, -29, 62, 1],
          ![31, -28, 62, 1], ![21, -32, 61, 1], ![40, -44, 54, 2], ![27, -34, 60, 1],
          ![50, -50, 50, 1], ![72, -72, 24, 12], ![33, -44, 55, 1], ![33, -38, 58, 1],
          ![35, -57, 47, 1], ![30, -29, 62, 1], ![20, -24, 64, 2], ![21, -35, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -39, 58, 1], ![26, -46, 54, 2], ![21, -28, 63, 1], ![33, -34, 60, 1],
          ![69, -72, 30, 3], ![36, -48, 53, 1], ![52, -52, 48, 4], ![31, -45, 55, 1],
          ![21, -31, 62, 1], ![46, -44, 54, 2], ![30, -35, 60, 1], ![15, -27, 63, 3],
          ![22, -40, 58, 1], ![23, -42, 57, 1], ![30, -50, 52, 2], ![27, -40, 58, 1],
          ![25, -44, 56, 1], ![30, -24, 64, 2], ![37, -52, 51, 1], ![37, -39, 58, 1],
          ![18, -32, 62, 1], ![37, -32, 61, 1], ![36, -30, 60, 6], ![23, -32, 62, 1],
          ![37, -49, 53, 1], ![48, -12, 64, 4], ![19, -30, 63, 1], ![15, -25, 65, 1],
          ![35, -44, 56, 1], ![30, -27, 63, 3], ![30, -54, 50, 2], ![21, -35, 61, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block039Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -28, 64, 1], ![42, -50, 52, 2], ![18, -33, 62, 1], ![21, -33, 62, 1],
          ![31, -43, 57, 1], ![40, -35, 60, 1], ![56, 0, 0, 56], ![33, -43, 57, 1],
          ![24, -36, 60, 3], ![40, -54, 50, 2], ![22, 33, 66, 11], ![33, -47, 55, 1],
          ![35, -45, 56, 1], ![36, -43, 57, 1], ![20, -28, 64, 2], ![99, -72, 18, 9],
          ![61, -57, 46, 1], ![54, -40, 56, 2], ![38, -43, 57, 1], ![41, -55, 50, 1],
          ![15, -27, 65, 1], ![46, -69, 23, 23], ![40, -48, 54, 2], ![85, -85, 0, 17],
          ![32, -28, 64, 1], ![28, -36, 60, 4], ![78, -45, 48, 3], ![21, -18, 68, 1],
          ![23, -39, 60, 1], ![22, -37, 61, 1], ![26, -46, 56, 2], ![27, -39, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block039_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 39
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block040Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -32, 62, 1], ![6, 12, 72, 6], ![38, -59, 48, 1], ![31, -43, 58, 1],
          ![39, 13, 65, 13], ![38, -33, 62, 1], ![60, -60, 44, 4], ![31, -47, 56, 1],
          ![31, -37, 61, 1], ![36, -46, 56, 2], ![32, -37, 61, 1], ![21, -40, 60, 1],
          ![18, -24, 66, 3], ![77, -42, 49, 7], ![50, -34, 60, 2], ![27, -44, 58, 1],
          ![28, -44, 58, 1], ![34, -34, 62, 2], ![22, -29, 65, 1], ![57, 0, 0, 57],
          ![31, -40, 60, 1], ![31, -46, 57, 1], ![16, -26, 66, 2], ![33, -33, 63, 1],
          ![31, -53, 53, 1], ![24, -24, 64, 8], ![28, -34, 63, 1], ![52, -40, 58, 1],
          ![35, -40, 60, 1], ![20, -37, 62, 1], ![42, -72, 36, 6], ![51, -45, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block040_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 40
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block041Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -35, 63, 1], ![26, -48, 56, 2], ![35, -50, 55, 1], ![17, -28, 66, 1],
          ![17, -33, 64, 1], ![48, -54, 51, 3], ![76, -40, 52, 4], ![25, -49, 56, 1],
          ![33, -29, 65, 1], ![60, -50, 52, 2], ![28, -54, 53, 1], ![43, -53, 53, 1],
          ![23, -42, 60, 1], ![25, -40, 61, 1], ![34, -58, 50, 2], ![28, -42, 60, 1],
          ![27, -27, 63, 9], ![50, -70, 40, 2], ![20, -29, 66, 1], ![39, -45, 58, 1],
          ![31, -56, 52, 1], ![28, -48, 57, 1], ![24, -28, 66, 2], ![45, -60, 48, 3],
          ![15, -27, 67, 1], ![52, -52, 52, 4], ![33, -48, 57, 1], ![30, -50, 56, 1],
          ![31, -50, 56, 1], ![25, -32, 65, 1], ![44, -48, 56, 2], ![20, -30, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block041_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 41
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block042Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -30, 66, 1], ![58, 0, 0, 58], ![30, -57, 51, 3], ![39, -35, 63, 1],
          ![19, -25, 68, 1], ![16, -28, 67, 1], ![28, -32, 64, 4], ![40, -42, 60, 1],
          ![35, 0, 70, 7], ![30, -24, 66, 6], ![41, -48, 57, 1], ![43, -37, 62, 1],
          ![11, -20, 70, 1], ![33, -32, 65, 1], ![54, -54, 52, 2], ![27, -44, 60, 1],
          ![28, -44, 60, 1], ![38, -50, 56, 2], ![44, -55, 53, 1], ![45, -37, 62, 1],
          ![36, -42, 60, 3], ![32, -42, 61, 1], ![28, -30, 66, 2], ![31, -48, 58, 1],
          ![45, -50, 56, 1], ![32, -56, 52, 4], ![12, -18, 71, 1], ![39, -42, 60, 3],
          ![22, -32, 66, 1], ![22, -43, 61, 1], ![22, -36, 64, 2], ![25, -45, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block042_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 42
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block043Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![53, -59, 50, 1], ![26, -36, 64, 2], ![40, -29, 66, 1], ![13, -22, 70, 1],
          ![21, -35, 65, 1], ![32, -43, 61, 1], ![48, -72, 24, 24], ![25, -35, 65, 1],
          ![17, -33, 66, 1], ![12, -6, 74, 2], ![22, -33, 66, 1], ![33, -49, 58, 1],
          ![42, -44, 60, 1], ![60, -27, 63, 3], ![46, -54, 54, 2], ![21, -14, 70, 7],
          ![59, 0, 0, 59], ![40, -44, 60, 2], ![16, -20, 71, 1], ![30, -42, 62, 1],
          ![27, -38, 64, 1], ![53, -48, 57, 1], ![40, -40, 62, 2], ![20, -34, 66, 1],
          ![21, -39, 63, 3], ![20, -36, 64, 4], ![32, -33, 66, 1], ![22, -22, 66, 11],
          ![32, -50, 58, 1], ![20, -32, 67, 1], ![46, -34, 64, 2], ![33, -45, 60, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block043_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 43
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block044Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -45, 61, 1], ![50, -38, 62, 2], ![20, -37, 65, 1], ![23, -37, 65, 1],
          ![19, -30, 68, 1], ![30, -47, 60, 1], ![28, -52, 56, 4], ![39, -50, 58, 1],
          ![33, -43, 62, 1], ![16, -24, 70, 2], ![36, -39, 63, 3], ![78, -78, 26, 13],
          ![21, -33, 67, 1], ![36, -45, 61, 1], ![60, -68, 44, 2], ![35, -34, 66, 1],
          ![25, -44, 62, 1], ![90, -90, 0, 18], ![28, -53, 57, 1], ![31, -53, 57, 1],
          ![30, -44, 62, 1], ![26, -25, 70, 1], ![26, -24, 70, 2], ![56, -38, 62, 1],
          ![42, -38, 64, 1], ![96, -80, 16, 16], ![20, -34, 67, 1], ![41, -43, 62, 1],
          ![21, -27, 69, 3], ![51, -38, 63, 1], ![34, -66, 48, 2], ![33, -33, 67, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block044_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 44
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block045Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -43, 63, 1], ![26, -48, 60, 2], ![22, -39, 65, 1], ![39, -57, 54, 3],
          ![27, -47, 61, 1], ![22, -37, 66, 1], ![32, -28, 68, 4], ![27, -49, 60, 1],
          ![40, -44, 62, 1], ![22, -12, 74, 2], ![112, -35, 42, 7], ![25, -27, 70, 1],
          ![33, -49, 60, 1], ![32, -39, 65, 1], ![30, -12, 72, 6], ![21, -33, 68, 1],
          ![31, -37, 66, 1], ![56, -44, 60, 2], ![21, -40, 65, 1], ![26, -46, 62, 1],
          ![43, -29, 68, 1], ![24, -6, 75, 3], ![56, -56, 54, 2], ![31, -46, 62, 1],
          ![45, -44, 62, 1], ![24, -40, 64, 4], ![32, -48, 61, 1], ![30, -50, 60, 1],
          ![31, -50, 60, 1], ![18, -29, 70, 1], ![22, -42, 64, 2], ![23, -34, 68, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block045_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 45
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block046Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -63, 51, 3], ![38, -70, 46, 2], ![22, -43, 64, 1], ![43, -43, 63, 1],
          ![27, -45, 63, 1], ![36, -40, 65, 1], ![68, -68, 44, 4], ![39, -27, 69, 3],
          ![25, -49, 61, 1], ![32, -50, 60, 2], ![30, -49, 61, 1], ![33, -47, 62, 1],
          ![19, -35, 68, 1], ![22, -35, 68, 1], ![62, -26, 66, 2], ![43, -63, 52, 1],
          ![61, 0, 0, 61], ![42, 14, 70, 14], ![45, -36, 63, 9], ![26, -30, 70, 1],
          ![37, -43, 64, 1], ![48, -53, 58, 1], ![40, -50, 60, 2], ![26, -48, 62, 1],
          ![28, -48, 62, 1], ![24, 36, 72, 12], ![40, -49, 61, 1], ![37, -58, 56, 1],
          ![66, -88, 22, 11], ![31, -50, 61, 1], ![42, -42, 64, 2], ![45, -65, 51, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block046_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 46
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 047 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block047Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -52, 60, 1], ![26, -44, 64, 2], ![35, -50, 61, 1], ![33, -52, 60, 1],
          ![33, -45, 63, 3], ![48, -44, 63, 1], ![56, -64, 48, 8], ![18, -32, 70, 1],
          ![20, -32, 70, 1], ![54, -44, 62, 2], ![17, -24, 73, 1], ![33, -39, 66, 3],
          ![36, -30, 70, 1], ![36, -38, 67, 1], ![36, -44, 64, 2], ![39, -35, 68, 1],
          ![37, -27, 71, 1], ![44, -64, 52, 2], ![45, -60, 55, 1], ![40, -40, 66, 1],
          ![25, -27, 72, 1], ![14, -25, 73, 1], ![36, -18, 72, 6], ![63, -42, 62, 1],
          ![26, -42, 66, 1], ![52, -68, 48, 4], ![28, -48, 63, 1], ![21, -38, 68, 1],
          ![23, -38, 68, 1], ![84, -54, 51, 3], ![74, -50, 56, 2], ![32, -42, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block047_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 47
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block047Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 048 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block048Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, -27, 71, 1], ![62, 0, 0, 62], ![31, -30, 71, 1], ![36, -60, 56, 1],
          ![56, -50, 60, 1], ![43, -58, 57, 1], ![20, -36, 68, 4], ![28, -54, 60, 1],
          ![36, -24, 72, 3], ![32, -46, 64, 2], ![37, -52, 61, 1], ![57, -54, 58, 1],
          ![21, -28, 70, 7], ![21, -32, 71, 1], ![34, -60, 56, 2], ![57, -60, 54, 3],
          ![38, -54, 60, 1], ![38, -60, 56, 2], ![41, -52, 61, 1], ![35, -45, 65, 1],
          ![46, -60, 56, 1], ![36, -45, 65, 1], ![50, -48, 62, 2], ![37, -49, 63, 1],
          ![25, -35, 70, 1], ![40, -56, 56, 8], ![48, -39, 66, 3], ![53, -27, 70, 1],
          ![22, -40, 68, 1], ![28, -42, 67, 1], ![30, -34, 70, 2], ![27, -40, 68, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block048_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 48
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block048Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 049 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block049Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -48, 64, 1], ![30, -24, 72, 6], ![32, -50, 63, 1], ![28, -52, 62, 1],
          ![30, -52, 62, 1], ![38, -39, 68, 1], ![40, -36, 68, 4], ![43, -38, 68, 1],
          ![37, -48, 64, 1], ![40, -64, 54, 2], ![20, -34, 71, 1], ![23, -43, 67, 1],
          ![15, -21, 75, 3], ![28, -47, 65, 1], ![46, -54, 60, 2], ![58, -52, 60, 1],
          ![31, -45, 66, 1], ![30, -30, 72, 2], ![42, -39, 68, 1], ![63, 0, 0, 63],
          ![95, -95, 0, 19], ![40, -54, 61, 1], ![16, -26, 74, 2], ![39, -40, 68, 1],
          ![31, -53, 62, 1], ![4, 0, 80, 4], ![28, -37, 70, 1], ![28, -32, 72, 1],
          ![51, -58, 58, 1], ![25, -44, 67, 1], ![66, -30, 66, 6], ![30, -32, 72, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block049_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 49
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block049Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 050 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block050Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![58, -34, 68, 1], ![26, -26, 74, 2], ![36, -55, 61, 1], ![33, -37, 70, 1],
          ![47, -48, 64, 1], ![30, -21, 75, 3], ![28, -48, 64, 4], ![35, -57, 60, 1],
          ![35, -37, 70, 1], ![52, -70, 50, 2], ![42, -63, 56, 1], ![30, -54, 62, 1],
          ![42, -60, 58, 1], ![35, -62, 57, 1], ![28, -20, 76, 2], ![23, -43, 68, 1],
          ![33, -51, 63, 3], ![46, -34, 70, 2], ![102, -85, 17, 17], ![31, -47, 66, 1],
          ![43, -57, 60, 1], ![32, -49, 65, 1], ![52, -78, 26, 26], ![33, -39, 69, 3],
          ![27, -39, 70, 1], ![32, -56, 60, 4], ![48, -53, 62, 1], ![30, -34, 72, 1],
          ![33, -53, 63, 1], ![16, -21, 77, 1], ![22, -34, 72, 2], ![27, -23, 76, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block050_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 50
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block050Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 051 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block051Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -18, 78, 1], ![34, -38, 70, 2], ![36, -57, 60, 3], ![28, -44, 68, 1],
          ![31, -37, 71, 1], ![31, -46, 67, 1], ![64, 0, 0, 64], ![26, -40, 70, 1],
          ![32, -44, 68, 1], ![48, -54, 60, 6], ![36, -57, 61, 1], ![37, -57, 61, 1],
          ![30, -40, 70, 1], ![66, -55, 55, 11], ![84, -84, 28, 14], ![33, -59, 60, 1],
          ![57, -48, 64, 1], ![34, -34, 72, 2], ![46, -63, 57, 1], ![25, -47, 67, 1],
          ![27, -27, 72, 9], ![32, -38, 71, 1], ![34, -48, 66, 2], ![17, -29, 75, 1],
          ![36, -56, 62, 1], ![12, -8, 80, 4], ![42, -59, 60, 1], ![21, -27, 75, 3],
          ![27, -53, 64, 1], ![28, -34, 73, 1], ![24, -36, 72, 2], ![23, -37, 72, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block051_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 51
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block051Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 052 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block052Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, -56, 62, 1], ![50, -70, 52, 2], ![16, -27, 76, 1], ![40, -40, 70, 1],
          ![19, -35, 73, 1], ![22, -35, 73, 1], ![24, -24, 72, 12], ![23, -42, 70, 1],
          ![26, -50, 66, 1], ![52, -46, 66, 2], ![21, -40, 71, 1], ![17, -33, 74, 1],
          ![46, -56, 62, 1], ![36, -54, 63, 3], ![34, -36, 72, 2], ![23, -38, 72, 1],
          ![43, -47, 67, 1], ![32, -60, 60, 2], ![40, -57, 62, 1], ![27, -33, 74, 1],
          ![28, -38, 72, 1], ![42, -35, 70, 7], ![28, -50, 66, 2], ![46, -60, 60, 1],
          ![9, -9, 81, 3], ![88, -48, 56, 8], ![40, -52, 65, 1], ![41, -50, 66, 1],
          ![47, -53, 64, 1], ![36, -40, 71, 1], ![30, -54, 64, 2], ![33, -60, 60, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block052_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 52
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block052Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 053 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block053Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![51, -63, 58, 1], ![38, -50, 66, 2], ![42, -67, 56, 1], ![38, -58, 62, 1],
          ![36, -38, 72, 1], ![48, -57, 62, 1], ![32, -36, 72, 4], ![39, -35, 73, 1],
          ![41, -58, 62, 1], ![20, -34, 74, 2], ![108, -60, 45, 3], ![28, -48, 68, 1],
          ![27, -44, 70, 1], ![40, -60, 61, 1], ![26, -34, 74, 2], ![27, -52, 66, 1],
          ![33, -48, 68, 1], ![18, -18, 78, 6], ![48, -48, 67, 1], ![33, -44, 70, 1],
          ![45, -37, 72, 1], ![23, -38, 73, 1], ![50, -40, 70, 2], ![47, -69, 55, 1],
          ![37, -52, 66, 1], ![44, -60, 60, 4], ![28, -38, 73, 1], ![37, -44, 70, 1],
          ![21, -39, 72, 3], ![26, -45, 70, 1], ![22, -40, 72, 2], ![31, -30, 76, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block053_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 53
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block053Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 054 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block054Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -43, 71, 1], ![36, -68, 56, 2], ![72, -63, 56, 1], ![39, -51, 66, 3],
          ![43, -67, 57, 1], ![22, -39, 73, 1], ![12, -16, 80, 4], ![45, -67, 57, 1],
          ![35, -45, 70, 1], ![22, -36, 74, 2], ![28, -39, 73, 1], ![37, -53, 66, 1],
          ![35, -55, 65, 1], ![36, -55, 65, 1], ![66, 0, 0, 66], ![46, -48, 68, 1],
          ![7, 14, 84, 7], ![14, -26, 78, 2], ![32, -62, 61, 1], ![25, -42, 72, 1],
          ![32, -50, 68, 1], ![54, -81, 27, 27], ![32, -60, 62, 2], ![43, -49, 68, 1],
          ![30, -54, 66, 1], ![32, -48, 68, 4], ![56, -60, 61, 1], ![22, -38, 74, 1],
          ![35, -54, 66, 1], ![26, 39, 78, 13], ![46, -56, 64, 2], ![27, -38, 74, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block054_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 54
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block054Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 055 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block055Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![60, -60, 60, 3], ![42, -40, 72, 2], ![40, -52, 67, 1], ![43, -59, 63, 1],
          ![23, -43, 72, 1], ![26, -43, 72, 1], ![40, 0, 80, 8], ![75, -75, 48, 3],
          ![33, -47, 70, 1], ![20, -38, 74, 2], ![26, -31, 77, 1], ![35, -47, 70, 1],
          ![44, -50, 68, 1], ![18, -29, 78, 1], ![40, -64, 60, 2], ![43, -39, 73, 1],
          ![35, -55, 66, 1], ![30, -58, 64, 2], ![54, -51, 66, 3], ![33, -57, 65, 1],
          ![25, -37, 75, 1], ![52, -53, 66, 1], ![44, -70, 56, 2], ![49, -84, 42, 7],
          ![38, -62, 62, 1], ![72, -96, 24, 12], ![44, -60, 63, 1], ![17, -30, 78, 1],
          ![25, -35, 76, 1], ![26, -35, 76, 1], ![46, -78, 50, 2], ![43, -62, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block055_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 55
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block055Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 056 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block056Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![50, -54, 66, 1], ![50, -64, 60, 2], ![44, -40, 73, 1], ![67, 0, 0, 67],
          ![51, -39, 72, 3], ![65, -60, 61, 1], ![64, -32, 72, 4], ![43, -43, 72, 1],
          ![27, -49, 70, 1], ![34, -48, 70, 2], ![28, -33, 77, 1], ![57, -45, 69, 3],
          ![52, -58, 64, 1], ![28, -43, 73, 1], ![34, -44, 72, 2], ![33, -53, 68, 1],
          ![31, -33, 77, 1], ![50, -58, 64, 2], ![36, -35, 76, 1], ![23, -39, 75, 1],
          ![33, -43, 73, 1], ![38, -49, 70, 1], ![108, -90, 18, 18], ![47, -38, 74, 1],
          ![61, -70, 56, 1], ![24, -16, 80, 8], ![36, -57, 66, 1], ![26, -50, 70, 1],
          ![41, -53, 68, 1], ![48, -60, 63, 3], ![30, -24, 80, 2], ![31, -46, 72, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block056_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 56
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block056Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 057 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block057Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -39, 75, 1], ![42, -44, 72, 2], ![38, -59, 65, 1], ![33, -54, 68, 1],
          ![36, -50, 70, 1], ![25, -40, 75, 1], ![32, -52, 68, 4], ![36, -46, 72, 1],
          ![39, -66, 60, 3], ![24, -46, 72, 2], ![36, -56, 67, 1], ![23, -33, 78, 1],
          ![32, -58, 66, 1], ![37, -44, 73, 1], ![22, -42, 74, 2], ![45, -66, 60, 3],
          ![27, -45, 73, 1], ![34, -46, 72, 2], ![35, -28, 77, 7], ![27, -43, 74, 1],
          ![33, -47, 72, 1], ![32, -45, 73, 1], ![32, -42, 74, 2], ![35, -47, 72, 1],
          ![18, -34, 78, 1], ![68, 0, 0, 68], ![42, -75, 54, 3], ![62, -50, 68, 1],
          ![33, -57, 67, 1], ![38, -47, 72, 1], ![42, -50, 70, 2], ![39, -55, 68, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block057_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 57
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block057Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 058 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block058Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, -75, 55, 1], ![78, -108, 12, 6], ![30, -39, 76, 1], ![28, -52, 70, 1],
          ![30, -52, 70, 1], ![42, -55, 68, 1], ![44, -60, 64, 4], ![53, -59, 65, 1],
          ![19, -35, 78, 1], ![32, -62, 64, 2], ![28, -42, 75, 1], ![21, -40, 76, 1],
          ![78, -60, 60, 3], ![48, -33, 77, 1], ![46, -58, 66, 2], ![38, -48, 72, 1],
          ![33, -37, 77, 1], ![30, -48, 72, 2], ![23, -38, 77, 1], ![63, -54, 66, 3],
          ![25, -49, 72, 1], ![35, -42, 75, 1], ![30, -44, 74, 2], ![31, -60, 66, 1],
          ![63, -63, 62, 1], ![56, -84, 28, 28], ![42, -63, 64, 1], ![63, -47, 70, 1],
          ![35, -49, 72, 1], ![38, -37, 77, 1], ![66, -36, 72, 6], ![121, -88, 22, 11]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block058_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 58
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block058Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 059 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block059Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, -60, 66, 1], ![40, -48, 72, 2], ![20, -39, 77, 1], ![47, -43, 74, 1],
          ![25, -39, 77, 1], ![24, -42, 75, 3], ![128, -40, 48, 8], ![64, -70, 58, 1],
          ![35, -59, 67, 1], ![24, -36, 78, 2], ![30, -39, 77, 1], ![20, -32, 80, 1],
          ![28, -54, 70, 1], ![28, -44, 75, 1], ![46, -38, 76, 2], ![50, -52, 70, 1],
          ![69, 0, 0, 69], ![38, -40, 76, 2], ![32, -44, 75, 1], ![37, -54, 70, 1],
          ![35, -39, 77, 1], ![16, -30, 81, 1], ![52, -42, 74, 2], ![63, -72, 54, 9],
          ![45, -59, 67, 1], ![52, -68, 60, 4], ![41, -52, 71, 1], ![27, -49, 73, 1],
          ![40, -30, 80, 1], ![41, -48, 73, 1], ![54, -66, 62, 2], ![28, -38, 78, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block059_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 59
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block059Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 060 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block060Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -49, 73, 1], ![50, -48, 72, 2], ![48, -54, 69, 3], ![41, -68, 62, 1],
          ![32, -62, 66, 1], ![57, -68, 61, 1], ![68, -72, 56, 4], ![23, -28, 82, 1],
          ![33, -38, 78, 1], ![60, -42, 72, 6], ![58, -47, 72, 1], ![23, -39, 78, 1],
          ![33, -59, 68, 1], ![33, -64, 65, 1], ![50, -64, 64, 2], ![27, -48, 74, 1],
          ![28, -52, 72, 1], ![42, -46, 74, 2], ![32, -50, 73, 1], ![25, -44, 76, 1],
          ![105, -105, 0, 21], ![21, -32, 81, 1], ![64, -58, 66, 2], ![30, -44, 76, 1],
          ![33, -39, 78, 1], ![48, 16, 80, 16], ![28, -42, 77, 1], ![84, -72, 54, 3],
          ![22, -40, 78, 1], ![39, -50, 73, 1], ![26, -34, 80, 2], ![27, -40, 78, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block060_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 60
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block060Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 061 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block061Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![53, -54, 70, 1], ![50, -54, 70, 2], ![30, -29, 82, 1], ![25, -47, 75, 1],
          ![45, -45, 75, 1], ![35, -42, 77, 1], ![72, -60, 60, 12], ![33, -53, 72, 1],
          ![26, -26, 78, 13], ![56, -44, 74, 2], ![26, -43, 77, 1], ![35, -55, 71, 1],
          ![42, -60, 68, 1], ![84, -42, 69, 3], ![16, -24, 84, 2], ![31, -43, 77, 1],
          ![44, -60, 68, 1], ![22, -30, 82, 2], ![38, -57, 70, 1], ![22, -18, 86, 1],
          ![41, -53, 72, 1], ![40, -57, 70, 1], ![52, -46, 74, 2], ![47, -60, 68, 1],
          ![45, -63, 63, 9], ![84, -32, 72, 4], ![28, -28, 83, 1], ![35, -14, 84, 7],
          ![23, -37, 80, 1], ![38, -43, 77, 1], ![30, -30, 82, 2], ![45, -45, 75, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block061_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 61
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block061Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 062 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block062Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -33, 77, 11], ![42, -70, 62, 2], ![40, -29, 82, 1], ![25, -32, 82, 1],
          ![21, -35, 81, 1], ![32, -17, 86, 1], ![52, -28, 80, 4], ![25, -35, 81, 1],
          ![37, -68, 64, 1], ![32, -54, 72, 2], ![48, -63, 66, 3], ![52, -48, 74, 1],
          ![27, -47, 76, 1], ![18, -33, 82, 1], ![22, -26, 84, 2], ![31, -47, 76, 1],
          ![23, -33, 82, 1], ![72, -84, 48, 6], ![36, -53, 73, 1], ![33, -32, 82, 1],
          ![35, -67, 65, 1], ![38, -53, 73, 1], ![6, -4, 90, 2], ![37, -57, 71, 1],
          ![33, -59, 70, 1], ![40, -20, 84, 4], ![44, -70, 63, 1], ![37, -59, 70, 1],
          ![36, -54, 72, 3], ![22, -39, 80, 1], ![26, -38, 80, 2], ![27, -48, 76, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block062_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 62
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block062Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 063 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block063Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![71, 0, 0, 71], ![42, -46, 76, 2], ![58, -87, 29, 29], ![30, -42, 78, 3],
          ![23, -44, 78, 1], ![114, -95, 19, 19], ![24, -32, 80, 8], ![55, -44, 76, 1],
          ![36, -56, 72, 1], ![64, -78, 56, 2], ![36, -33, 82, 1], ![32, -44, 78, 1],
          ![41, -63, 68, 1], ![36, -46, 77, 1], ![48, -72, 60, 6], ![35, -60, 70, 1],
          ![25, -40, 80, 1], ![44, -80, 56, 2], ![32, -37, 81, 1], ![27, -53, 74, 1],
          ![25, -47, 77, 1], ![24, -36, 81, 3], ![28, 42, 84, 14], ![31, -40, 80, 1],
          ![27, -45, 78, 1], ![44, -68, 64, 4], ![27, -38, 81, 1], ![37, -53, 74, 1],
          ![35, -57, 72, 1], ![32, -45, 78, 1], ![22, -40, 80, 2], ![39, -55, 73, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block063_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 63
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block063Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 064 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block064Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, -66, 66, 3], ![34, -34, 82, 2], ![32, -38, 81, 1], ![43, -33, 82, 1],
          ![42, -64, 68, 1], ![42, -55, 73, 1], ![88, -72, 56, 4], ![45, -66, 66, 3],
          ![30, -50, 76, 1], ![52, -66, 66, 2], ![33, -52, 75, 1], ![39, -45, 78, 1],
          ![50, -60, 70, 1], ![33, -48, 77, 1], ![10, -10, 90, 2], ![31, -58, 72, 1],
          ![33, -58, 72, 1], ![46, -48, 76, 2], ![30, -51, 75, 3], ![25, -42, 80, 1],
          ![47, -44, 78, 1], ![40, -52, 75, 1], ![28, -50, 76, 2], ![40, -50, 76, 1],
          ![30, -42, 80, 1], ![72, 0, 0, 72], ![25, -40, 81, 1], ![25, -49, 77, 1],
          ![35, -62, 70, 1], ![42, -21, 84, 7], ![30, -58, 72, 2], ![45, -77, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block064_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 64
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block064Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 065 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block065Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -38, 82, 1], ![34, -46, 78, 2], ![45, -52, 75, 1], ![35, -49, 77, 1],
          ![66, -36, 78, 3], ![30, -59, 72, 1], ![64, -52, 72, 4], ![35, -59, 72, 1],
          ![38, -42, 80, 1], ![46, -68, 66, 2], ![50, -47, 77, 1], ![45, -51, 75, 3],
          ![53, -77, 60, 1], ![40, -59, 72, 1], ![62, -66, 66, 2], ![78, -104, 26, 13],
          ![55, -59, 71, 1], ![46, -54, 74, 2], ![32, -54, 75, 1], ![25, -39, 82, 1],
          ![31, -48, 78, 1], ![56, -46, 77, 1], ![72, -30, 78, 6], ![23, -44, 80, 1],
          ![37, -52, 76, 1], ![40, -40, 80, 4], ![36, -58, 73, 1], ![36, -48, 78, 1],
          ![70, -72, 62, 1], ![81, -66, 63, 3], ![50, -58, 72, 2], ![38, -48, 78, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block065_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 65
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block065Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 066 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block066Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -44, 80, 1], ![50, -40, 80, 2], ![32, -62, 71, 1], ![35, -39, 82, 1],
          ![27, -53, 76, 1], ![28, -49, 78, 1], ![44, -40, 80, 4], ![55, -62, 70, 1],
          ![39, -69, 66, 3], ![62, -60, 70, 2], ![52, -74, 63, 1], ![37, -64, 70, 1],
          ![37, -53, 76, 1], ![32, -59, 73, 1], ![30, -34, 84, 2], ![60, -42, 78, 3],
          ![37, -49, 78, 1], ![110, -110, 0, 22], ![38, -59, 73, 1], ![73, 0, 0, 73],
          ![23, -24, 88, 1], ![31, -38, 83, 1], ![44, -70, 66, 2], ![45, -69, 67, 1],
          ![35, -28, 84, 7], ![48, -28, 84, 4], ![99, -54, 63, 9], ![37, -63, 71, 1],
          ![32, -50, 78, 1], ![64, -55, 73, 1], ![40, -44, 80, 2], ![32, -58, 74, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block066_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 66
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block066Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 067 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block067Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -39, 83, 1], ![78, -72, 60, 6], ![25, -44, 81, 1], ![37, -58, 74, 1],
          ![47, -59, 73, 1], ![40, -65, 70, 1], ![96, -96, 32, 16], ![23, -42, 82, 1],
          ![25, -42, 82, 1], ![40, -34, 84, 2], ![40, -32, 85, 1], ![42, -58, 74, 1],
          ![75, -75, 60, 3], ![28, -53, 77, 1], ![30, -58, 74, 2], ![31, -55, 76, 1],
          ![33, -53, 77, 1], ![32, -36, 84, 2], ![28, -47, 80, 1], ![45, -75, 63, 3],
          ![35, -57, 75, 1], ![26, -45, 81, 1], ![40, -58, 74, 2], ![33, -47, 80, 1],
          ![45, -62, 72, 1], ![92, -96, 40, 4], ![40, -55, 76, 1], ![51, -65, 70, 1],
          ![41, -55, 76, 1], ![45, -64, 71, 1], ![90, -42, 72, 6], ![77, -35, 77, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block067_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 67
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block067Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 068 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block068Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -43, 82, 1], ![50, -44, 80, 2], ![36, -63, 72, 1], ![33, -43, 82, 1],
          ![48, -78, 62, 1], ![45, -42, 81, 3], ![20, -36, 84, 4], ![41, -63, 72, 1],
          ![21, -31, 87, 1], ![64, -50, 76, 2], ![46, -53, 77, 1], ![57, -63, 71, 1],
          ![43, -42, 82, 1], ![48, -32, 85, 1], ![74, 0, 0, 74], ![39, -70, 68, 1],
          ![33, -51, 78, 3], ![30, 6, 94, 2], ![43, -34, 85, 1], ![25, -37, 85, 1],
          ![51, 17, 85, 17], ![48, -63, 72, 1], ![50, -40, 82, 2], ![39, -57, 75, 3],
          ![31, -53, 78, 1], ![48, -40, 80, 8], ![30, -37, 85, 1], ![21, -35, 86, 1],
          ![27, -47, 81, 1], ![36, -53, 78, 1], ![36, -48, 80, 2], ![31, -47, 81, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block068_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 68
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block068Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 069 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block069Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -37, 85, 1], ![42, -56, 76, 2], ![66, -87, 54, 3], ![53, -53, 77, 1],
          ![37, -49, 80, 1], ![48, -72, 67, 1], ![40, -36, 84, 4], ![21, -33, 87, 1],
          ![31, -35, 86, 1], ![48, -48, 78, 6], ![36, -63, 73, 1], ![31, -43, 83, 1],
          ![28, -54, 78, 1], ![38, -37, 85, 1], ![42, -64, 72, 2], ![31, -50, 80, 1],
          ![48, -24, 88, 1], ![44, -64, 72, 2], ![55, -44, 77, 11], ![26, -46, 82, 1],
          ![33, -39, 84, 3], ![42, -47, 81, 1], ![60, -58, 74, 2], ![31, -46, 82, 1],
          ![21, -25, 90, 1], ![32, -48, 80, 4], ![56, -63, 70, 7], ![45, 0, 90, 9],
          ![76, -58, 72, 1], ![41, -60, 75, 1], ![30, -50, 80, 2], ![36, -46, 82, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block069_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 69
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block069Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 070 of representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block070Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, -50, 80, 1], ![34, -58, 76, 2], ![37, -64, 73, 1], ![25, -49, 81, 1],
          ![51, -73, 67, 1], ![30, -49, 81, 1], ![132, -96, 24, 12], ![61, -65, 71, 1],
          ![37, -55, 78, 1], ![32, -62, 74, 2], ![38, -57, 77, 1], ![35, -49, 81, 1],
          ![27, -45, 83, 1], ![60, -42, 81, 3], ![22, -42, 84, 2], ![39, -30, 88, 1],
          ![35, -47, 82, 1], ![42, -62, 74, 2], ![37, -68, 71, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block070_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code 70
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block070Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Witnesses :
    Fin 71 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness :=
  Fin.append
    (Fin.append
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block007Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block016Witnesses]))
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block025Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block033Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block034Witnesses])))
    (Fin.append
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block037Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block038Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block039Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block040Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block041Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block042Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block043Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block044Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block045Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block046Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block047Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block048Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block049Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block050Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block051Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block052Witnesses]))
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block053Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block054Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block055Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block056Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block057Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block058Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block059Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block060Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block061Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block062Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block063Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block064Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block065Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block066Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block067Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block068Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block069Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block070Witnesses])))

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167_checked :
    ∀ b : Fin 71,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block038_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block039_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block040_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block041_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block042_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block043_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block044_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block045_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block046_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block047_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block048_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block049_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block050_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block051_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block052_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block053_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block054_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block055_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block056_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block057_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block058_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block059_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block060_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block061_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block062_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block063_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block064_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block065_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block066_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block067_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block068_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block069_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Block070_checked

/-- The checked finite certificate for representative 167. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative167_checked

/-- Escalation code for representative 168. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative168Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 5, 10)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative168_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative168Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 168. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative168Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![5, -1, 1, 1], ![3, 0, 0, 3], ![2, -2, 3, 1],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative168Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative168Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative168Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 168. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative168Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative168Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative168_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative168Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative168Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative168Block000_checked

/-- The checked finite certificate for representative 168. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative168 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative168Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative168_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative168Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative168_checked

/-- Escalation code for representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 5, 11)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![2, -1, 2, 1], ![3, 0, 0, 3], ![5, -5, 0, 1],
          ![2, -3, 3, 1], ![4, 0, 0, 4], ![7, -3, 3, 1], ![3, -5, 3, 1], ![4, -2, 4, 2],
          ![5, -6, 3, 1], ![1, -1, 6, 1], ![5, -7, 3, 1], ![7, -4, 5, 1], ![6, 0, 0, 6],
          ![7, -7, 4, 1], ![5, -1, 7, 1], ![10, -10, 0, 2], ![-2, 5, 8, 1], ![7, 0, 0, 7],
          ![3, -2, 8, 1], ![6, -3, 6, 3], ![4, -6, 6, 2], ![1, -1, 9, 1], ![13, -7, 5, 1],
          ![8, 0, 0, 8], ![6, -10, 5, 1], ![5, -6, 8, 1], ![7, -6, 8, 1], ![7, -4, 9, 1],
          ![14, -6, 6, 2], ![11, -12, 4, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 0, 9], ![6, -10, 6, 2], ![6, -10, 7, 1], ![5, -5, 10, 1], ![13, -7, 8, 1],
          ![14, -9, 7, 1], ![8, -4, 8, 4], ![15, -15, 0, 3], ![5, -7, 10, 1],
          ![10, -12, 6, 2], ![8, -15, 4, 1], ![13, -10, 8, 1], ![15, -11, 7, 1],
          ![12, -11, 8, 1], ![2, -2, 12, 2], ![5, -5, 12, 1], ![11, 0, 0, 11],
          ![10, -14, 6, 2], ![6, -9, 9, 3], ![10, -10, 10, 1], ![11, -10, 10, 1],
          ![11, -12, 9, 1], ![14, -8, 10, 2], ![12, -6, 12, 1], ![6, -2, 14, 1],
          ![12, 0, 0, 12], ![2, 1, 15, 1], ![5, -7, 13, 1], ![9, -9, 12, 1],
          ![6, 0, 15, 1], ![14, -14, 8, 2], ![15, -12, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -6, 14, 1], ![10, -2, 14, 2], ![3, -4, 15, 1], ![13, 0, 0, 13], ![21, -9, 9, 3],
          ![6, -5, 15, 1], ![20, -20, 0, 4], ![16, -10, 12, 1], ![11, -15, 10, 1],
          ![-4, 10, 16, 2], ![8, -9, 14, 1], ![9, -15, 9, 3], ![11, -17, 9, 1],
          ![10, -7, 15, 1], ![14, 0, 0, 14], ![7, -1, 17, 1], ![9, -14, 12, 1],
          ![6, -4, 16, 2], ![8, -9, 15, 1], ![11, -11, 14, 1], ![11, -6, 16, 1],
          ![6, -10, 15, 1], ![12, -6, 12, 6], ![11, -12, 14, 1], ![12, -12, 14, 1],
          ![8, -12, 12, 4], ![16, -15, 12, 1], ![12, -16, 12, 1], ![16, -6, 16, 1],
          ![15, -18, 9, 3], ![2, -2, 18, 2], ![8, -14, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -16, 12, 1], ![26, -14, 10, 2], ![6, -11, 16, 1], ![21, -11, 14, 1],
          ![9, -9, 17, 1], ![3, -4, 19, 1], ![16, 0, 0, 16], ![12, -6, 18, 1],
          ![3, -3, 18, 3], ![12, -20, 10, 2], ![13, -14, 15, 1], ![7, -11, 17, 1],
          ![11, -19, 12, 1], ![10, -15, 15, 1], ![10, -12, 16, 2], ![15, -21, 9, 3],
          ![11, -17, 14, 1], ![14, -12, 16, 2], ![16, -15, 15, 1], ![17, 0, 0, 17],
          ![15, -20, 12, 1], ![14, -7, 14, 7], ![14, -8, 18, 2], ![11, -5, 20, 1],
          ![13, -4, 20, 1], ![28, -12, 12, 4], ![21, -12, 15, 3], ![15, -17, 15, 1],
          ![11, -16, 16, 1], ![14, -14, 17, 1], ![22, -24, 8, 2], ![15, -12, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -15, 17, 1], ![18, 0, 0, 18], ![20, -17, 15, 1], ![15, -15, 17, 1],
          ![18, -12, 18, 1], ![10, -16, 17, 1], ![12, -20, 12, 4], ![11, -10, 20, 1],
          ![5, -5, 22, 1], ![12, -20, 14, 2], ![18, -19, 15, 1], ![13, -15, 18, 1],
          ![21, -21, 12, 3], ![15, -20, 15, 1], ![10, -10, 20, 2], ![10, -16, 18, 1],
          ![19, 0, 0, 19], ![26, -14, 16, 2], ![12, -1, 23, 1], ![15, -3, 21, 3],
          ![15, -12, 20, 1], ![10, -17, 18, 1], ![28, -18, 14, 2], ![15, -25, 12, 1],
          ![11, -19, 17, 1], ![16, -8, 16, 8], ![11, -16, 19, 1], ![6, -10, 22, 1],
          ![12, -18, 18, 1], ![10, -7, 23, 1], ![30, -30, 0, 6], ![11, -15, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![7, -11, 22, 1], ![10, -14, 20, 2], ![26, -12, 19, 1], ![6, -6, 24, 1],
          ![16, -10, 22, 1], ![-6, 15, 24, 3], ![20, -24, 12, 4], ![7, -7, 24, 1],
          ![22, -18, 18, 1], ![16, -30, 8, 2], ![20, -15, 20, 1], ![21, -17, 19, 1],
          ![7, -11, 23, 1], ![12, -19, 19, 1], ![26, -20, 16, 2], ![7, -9, 24, 1],
          ![21, 0, 0, 21], ![30, -22, 14, 2], ![10, -12, 23, 1], ![14, -14, 22, 1],
          ![8, -10, 24, 1], ![20, -25, 15, 1], ![24, -22, 16, 2], ![9, -6, 24, 3],
          ![13, -22, 18, 1], ![4, -4, 24, 4], ![22, -21, 18, 1], ![11, -21, 19, 1],
          ![10, -16, 22, 1], ![16, -21, 19, 1], ![10, -10, 24, 2], ![11, -20, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -12, 24, 1], ![22, 0, 0, 22], ![18, -9, 18, 9], ![21, -21, 19, 1],
          ![13, -15, 23, 1], ![17, -22, 19, 1], ![20, -28, 12, 4], ![17, -9, 25, 1],
          ![21, -20, 20, 1], ![12, -18, 18, 6], ![18, -15, 23, 1], ![13, -14, 24, 1],
          ![23, -10, 24, 1], ![10, -6, 27, 1], ![20, -20, 20, 2], ![15, -22, 20, 1],
          ![11, -19, 22, 1], ![22, -20, 20, 2], ![18, -25, 18, 1], ![23, 0, 0, 23],
          ![3, -3, 27, 3], ![18, -17, 23, 1], ![22, -24, 18, 2], ![35, -35, 0, 7],
          ![9, -9, 27, 1], ![28, -16, 20, 4], ![17, -18, 23, 1], ![39, -21, 15, 3],
          ![11, -17, 24, 1], ![10, -10, 27, 1], ![24, -12, 24, 2], ![27, -12, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -21, 22, 1], ![12, -4, 28, 2], ![10, -11, 27, 1], ![23, -25, 19, 1],
          ![28, -22, 20, 1], ![20, -21, 22, 1], ![24, 0, 0, 24], ![15, -25, 20, 1],
          ![25, -20, 22, 1], ![4, 2, 30, 2], ![12, -19, 24, 1], ![7, -7, 29, 1],
          ![15, -17, 25, 1], ![18, -30, 15, 3], ![10, -14, 26, 2], ![7, -11, 28, 1],
          ![8, -4, 30, 1], ![18, -18, 24, 2], ![9, -14, 27, 1], ![27, -21, 22, 1],
          ![7, -9, 29, 1], ![14, -14, 27, 1], ![12, 0, 30, 2], ![14, -24, 22, 1],
          ![15, -18, 24, 3], ![28, -28, 16, 4], ![18, -27, 20, 1], ![17, -19, 25, 1],
          ![15, -15, 27, 1], ![16, -15, 27, 1], ![30, -24, 20, 2], ![21, -18, 24, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -25, 22, 1], ![12, -12, 28, 2], ![15, -16, 27, 1], ![17, -22, 24, 1],
          ![5, -1, 32, 1], ![11, -12, 29, 1], ![20, -4, 28, 4], ![10, 0, 32, 1],
          ![6, -10, 30, 1], ![6, -8, 30, 2], ![21, -12, 27, 3], ![25, -25, 22, 1],
          ![20, -26, 22, 1], ![22, -16, 27, 1], ![26, 0, 0, 26], ![15, -10, 30, 1],
          ![21, -11, 29, 1], ![42, -18, 18, 6], ![14, -21, 21, 7], ![8, -12, 30, 1],
          ![11, -19, 27, 1], ![14, -19, 27, 1], ![12, -10, 30, 2], ![15, -17, 28, 1],
          ![13, -15, 29, 1], ![40, -40, 0, 8], ![27, -16, 27, 1], ![21, -10, 30, 1],
          ![33, -36, 12, 3], ![11, -16, 29, 1], ![32, -20, 24, 2], ![8, -14, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -18, 28, 1], ![22, -30, 20, 2], ![22, -11, 22, 11], ![27, 0, 0, 27],
          ![11, -17, 29, 1], ![16, -29, 22, 1], ![-8, 20, 32, 4], ![17, -1, 33, 1],
          ![6, -10, 32, 1], ![16, -18, 28, 2], ![20, -21, 27, 1], ![13, -20, 28, 1],
          ![26, -36, 16, 1], ![16, -27, 24, 1], ![18, -30, 18, 6], ![18, -20, 28, 1],
          ![26, -26, 24, 1], ![22, -34, 18, 2], ![22, -27, 24, 1], ![13, -19, 29, 1],
          ![15, -21, 28, 1], ![18, -30, 21, 3], ![20, -14, 30, 2], ![23, -20, 28, 1],
          ![27, -21, 27, 1], ![28, 0, 0, 28], ![18, -17, 30, 1], ![13, -22, 28, 1],
          ![15, -22, 28, 1], ![14, -24, 27, 1], ![14, -2, 34, 2], ![22, -36, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -15, 30, 3], ![18, -28, 24, 2], ![22, -11, 32, 1], ![13, -19, 30, 1],
          ![31, -27, 24, 1], ![10, -12, 33, 1], ![12, -8, 32, 4], ![39, -21, 24, 3],
          ![17, -11, 33, 1], ![16, -18, 30, 2], ![20, -25, 27, 1], ![21, -25, 27, 1],
          ![15, -20, 30, 1], ![17, -22, 29, 1], ![22, -22, 28, 2], ![17, -29, 25, 1],
          ![29, 0, 0, 29], ![22, -12, 32, 2], ![42, -27, 21, 3], ![17, -16, 32, 1],
          ![23, -29, 25, 1], ![22, -26, 27, 1], ![12, -20, 30, 2], ![11, -12, 34, 1],
          ![12, -12, 34, 1], ![24, -12, 24, 12], ![25, -26, 27, 1], ![13, -22, 30, 1],
          ![15, -22, 30, 1], ![10, -10, 35, 1], ![22, -24, 28, 2], ![15, -26, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -26, 28, 1], ![24, -24, 28, 2], ![15, -16, 33, 1], ![11, -21, 31, 1],
          ![45, -45, 0, 9], ![14, -19, 32, 1], ![16, -24, 24, 8], ![13, -17, 33, 1],
          ![-3, 11, 39, 1], ![32, -30, 24, 2], ![18, -27, 28, 1], ![15, -21, 30, 3],
          ![11, -20, 32, 1], ![16, -29, 27, 1], ![24, -32, 24, 2], ![18, -24, 30, 1],
          ![21, -29, 27, 1], ![32, -12, 32, 2], ![17, -18, 33, 1], ![17, -28, 28, 1],
          ![49, -21, 21, 7], ![26, -21, 31, 1], ![30, -36, 18, 6], ![17, -21, 32, 1],
          ![11, -17, 34, 1], ![4, -4, 36, 4], ![20, -25, 30, 1], ![21, -25, 30, 1],
          ![11, -15, 35, 1], ![24, -45, 12, 3], ![16, -28, 28, 2], ![15, -15, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, 0, 0, 31], ![34, -32, 24, 2], ![18, -20, 33, 1], ![21, -17, 34, 1],
          ![25, -21, 32, 1], ![22, -31, 27, 1], ![52, -28, 20, 4], ![15, -21, 33, 1],
          ![39, -30, 24, 3], ![12, -22, 32, 2], ![10, -17, 35, 1], ![13, -17, 35, 1],
          ![23, -30, 28, 1], ![30, -25, 30, 1], ![42, -22, 28, 2], ![45, -33, 21, 3],
          ![13, -20, 34, 1], ![18, -18, 34, 2], ![18, -22, 33, 1], ![25, -27, 30, 1],
          ![18, -20, 34, 1], ![26, -13, 26, 13], ![6, -8, 38, 2], ![7, -7, 39, 1],
          ![11, -21, 34, 1], ![32, 0, 0, 32], ![36, -33, 24, 3], ![21, -35, 21, 7],
          ![23, -20, 34, 1], ![14, -14, 37, 1], ![24, -12, 36, 2], ![27, -37, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -21, 34, 1], ![6, -6, 36, 6], ![11, -20, 35, 1], ![17, -26, 32, 1],
          ![25, -25, 32, 1], ![22, -19, 35, 1], ![24, -40, 20, 4], ![23, -19, 35, 1],
          ![22, -26, 32, 1], ![26, -28, 30, 2], ![26, -21, 34, 1], ![21, -30, 30, 1],
          ![15, -15, 36, 3], ![6, -11, 39, 1], ![14, -22, 34, 2], ![11, -11, 39, 1],
          ![25, -30, 30, 1], ![22, -38, 24, 2], ![23, -40, 23, 1], ![33, 0, 0, 33],
          ![27, -22, 34, 1], ![17, -26, 33, 1], ![20, -30, 30, 2], ![27, -39, 24, 1],
          ![30, -26, 32, 1], ![20, -24, 32, 4], ![22, -26, 33, 1], ![6, -10, 40, 1],
          ![10, -16, 38, 1], ![22, -36, 27, 1], ![30, -42, 18, 6], ![18, -32, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -19, 37, 1], ![22, -34, 28, 2], ![25, -22, 35, 1], ![23, -39, 25, 1],
          ![21, -29, 32, 1], ![18, -27, 27, 9], ![28, -24, 32, 4], ![16, -26, 34, 1],
          ![25, -27, 33, 1], ![32, -30, 30, 2], ![15, -20, 37, 1], ![21, -26, 34, 1],
          ![16, -30, 32, 1], ![22, -28, 33, 1], ![34, 0, 0, 34], ![7, -6, 42, 1],
          ![30, -30, 30, 3], ![30, -40, 24, 2], ![22, -14, 39, 1], ![25, -30, 32, 1],
          ![17, -21, 37, 1], ![27, -28, 33, 1], ![28, -14, 28, 14], ![33, -30, 30, 3],
          ![11, -17, 39, 1], ![28, -16, 36, 4], ![22, -31, 32, 1], ![25, -25, 35, 1],
          ![25, -37, 28, 1], ![10, -15, 40, 1], ![22, -10, 40, 2], ![28, -34, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -9, 42, 1], ![26, -8, 40, 2], ![33, -36, 27, 3], ![21, -35, 30, 1],
          ![15, -27, 35, 1], ![12, -21, 38, 1], ![56, -24, 24, 8], ![11, -10, 42, 1],
          ![17, -21, 38, 1], ![42, -24, 30, 6], ![22, -29, 34, 1], ![23, -29, 34, 1],
          ![17, -19, 39, 1], ![14, -24, 37, 1], ![30, -34, 30, 2], ![15, -22, 38, 1],
          ![25, -31, 33, 1], ![22, -32, 32, 2], ![26, -40, 27, 1], ![27, -31, 33, 1],
          ![36, -18, 36, 3], ![18, -32, 33, 1], ![28, -28, 34, 2], ![15, -25, 37, 1],
          ![21, -10, 42, 1], ![44, -48, 16, 4], ![18, -29, 35, 1], ![18, -6, 42, 3],
          ![21, -25, 37, 1], ![35, -42, 21, 7], ![30, -24, 36, 2], ![27, -19, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -14, 42, 1], ![22, -30, 34, 2], ![17, -26, 37, 1], ![14, -14, 42, 1],
          ![28, -22, 38, 1], ![17, -22, 39, 1], ![36, 0, 0, 36], ![15, -20, 40, 1],
          ![17, -32, 34, 1], ![40, -34, 30, 2], ![21, -22, 39, 1], ![13, -25, 38, 1],
          ![17, -7, 44, 1], ![6, 3, 45, 3], ![30, -30, 34, 2], ![10, -16, 42, 1],
          ![12, -16, 42, 1], ![36, -24, 36, 2], ![30, -35, 32, 1], ![23, -25, 38, 1],
          ![55, -55, 0, 11], ![30, -30, 35, 1], ![20, -32, 34, 2], ![35, -15, 40, 1],
          ![15, -21, 39, 3], ![24, -40, 24, 8], ![38, -32, 33, 1], ![18, -22, 40, 1],
          ![23, -42, 28, 1], ![22, -24, 39, 1], ![22, -20, 40, 2], ![27, -27, 36, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -25, 39, 1], ![10, -10, 44, 2], ![18, -25, 39, 1], ![37, 0, 0, 37],
          ![11, -21, 41, 1], ![10, -16, 43, 1], ![24, -40, 28, 4], ![27, -34, 34, 1],
          ![11, -19, 42, 1], ![36, -38, 30, 2], ![18, 0, 45, 3], ![13, -24, 40, 1],
          ![21, -21, 41, 1], ![10, -17, 43, 1], ![26, -30, 36, 2], ![22, -28, 38, 1],
          ![15, -17, 43, 1], ![42, -42, 24, 6], ![28, -25, 39, 1], ![16, -20, 42, 1],
          ![23, -24, 40, 1], ![16, -27, 39, 1], ![30, -40, 30, 2], ![27, -28, 38, 1],
          ![7, -7, 42, 7], ![20, -20, 40, 4], ![12, -21, 42, 1], ![15, -21, 42, 1],
          ![45, -36, 30, 3], ![30, -30, 37, 1], ![20, -32, 36, 2], ![23, -42, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -16, 44, 1], ![38, 0, 0, 38], ![22, -18, 43, 1], ![18, -18, 42, 3],
          ![11, -17, 44, 1], ![26, -35, 35, 1], ![52, -28, 32, 4], ![35, -37, 33, 1],
          ![21, -40, 32, 1], ![24, -2, 46, 2], ![26, -37, 34, 1], ![17, -29, 39, 1],
          ![31, -27, 39, 1], ![20, -27, 40, 1], ![30, -6, 42, 6], ![21, -17, 44, 1],
          ![23, -29, 39, 1], ![30, -24, 40, 2], ![37, -34, 35, 1], ![17, -21, 43, 1],
          ![25, -27, 40, 1], ![9, -12, 45, 3], ![20, -34, 36, 2], ![14, -24, 42, 1],
          ![16, -24, 42, 1], ![56, -36, 28, 4], ![13, -22, 43, 1], ![23, -37, 35, 1],
          ![23, -32, 38, 1], ![21, -34, 37, 1], ![30, -50, 24, 2], ![35, -49, 21, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, 0, 0, 39], ![22, -38, 34, 2], ![16, -31, 39, 1], ![28, -32, 38, 1],
          ![21, -31, 39, 1], ![20, -25, 42, 1], ![32, -16, 32, 16], ![63, -27, 27, 9],
          ![35, -21, 42, 1], ![22, -32, 38, 2], ![26, -31, 39, 1], ![25, -45, 30, 1],
          ![16, -30, 40, 1], ![30, -21, 43, 1], ![12, -20, 44, 2], ![20, -26, 42, 1],
          ![17, -19, 45, 1], ![24, -36, 36, 2], ![18, -15, 45, 3], ![17, -22, 44, 1],
          ![31, -31, 39, 1], ![11, -20, 45, 1], ![20, -14, 46, 2], ![23, -7, 48, 1],
          ![13, -25, 43, 1], ![60, -60, 0, 12], ![18, -25, 43, 1], ![31, -25, 42, 1],
          ![10, -12, 48, 1], ![30, -42, 33, 1], ![22, -30, 40, 2], ![31, -30, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -35, 38, 1], ![14, -22, 44, 2], ![10, -16, 47, 1], ![27, -19, 45, 1],
          ![48, -30, 36, 3], ![26, -40, 35, 1], ![20, -28, 40, 4], ![18, -24, 44, 1],
          ![27, -43, 33, 1], ![52, -24, 38, 2], ![28, -25, 43, 1], ![33, -45, 30, 3],
          ![22, -36, 38, 1], ![16, -29, 42, 1], ![12, -12, 48, 2], ![13, -25, 44, 1],
          ![21, -31, 41, 1], ![32, -20, 44, 2], ![8, -15, 48, 1], ![41, -35, 37, 1],
          ![23, -27, 43, 1], ![11, -12, 49, 1], ![-12, 30, 48, 6], ![23, -25, 44, 1],
          ![28, -24, 44, 1], ![40, -48, 24, 8], ![49, -28, 35, 7], ![21, -30, 42, 1],
          ![11, -19, 47, 1], ![24, -27, 42, 3], ![14, -14, 48, 2], ![23, -34, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, 0, 0, 41], ![44, -36, 36, 2], ![30, -37, 38, 1], ![32, -24, 44, 1],
          ![27, -34, 40, 1], ![22, -33, 33, 11], ![32, -60, 16, 4], ![15, -25, 45, 1],
          ![27, -45, 27, 9], ![40, -30, 40, 2], ![20, -35, 40, 1], ![25, -31, 42, 1],
          ![21, -25, 45, 1], ![31, -36, 39, 1], ![42, -34, 38, 2], ![33, -51, 27, 3],
          ![15, -21, 47, 1], ![14, -22, 46, 2], ![26, -37, 39, 1], ![27, -37, 39, 1],
          ![35, -15, 47, 1], ![34, -17, 34, 17], ![24, -38, 38, 2], ![31, -35, 40, 1],
          ![22, -18, 48, 1], ![52, -40, 32, 4], ![30, -21, 45, 3], ![37, -34, 40, 1],
          ![17, -31, 43, 1], ![20, -31, 43, 1], ![14, -18, 48, 2], ![31, -19, 47, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -45, 34, 1], ![42, 0, 0, 42], ![37, -46, 33, 1], ![23, -27, 45, 1],
          ![27, -18, 48, 1], ![36, -37, 39, 1], ![60, -44, 28, 4], ![25, -37, 40, 1],
          ![18, -30, 44, 1], ![20, -24, 46, 2], ![22, -39, 39, 1], ![21, -34, 42, 1],
          ![21, -3, 51, 3], ![14, -24, 47, 1], ![28, -28, 44, 2], ![37, -41, 37, 1],
          ![26, -34, 42, 1], ![16, -20, 48, 2], ![26, -36, 41, 1], ![27, -42, 36, 3],
          ![17, -29, 45, 1], ![10, -17, 50, 1], ![40, -50, 30, 2], ![20, -22, 48, 1],
          ![15, -25, 47, 1], ![48, -44, 32, 4], ![31, -36, 41, 1], ![25, -35, 42, 1],
          ![23, -22, 48, 1], ![46, -36, 39, 1], ![18, -12, 48, 6], ![27, -29, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -32, 44, 1], ![26, -44, 36, 2], ![21, -30, 45, 1], ![43, 0, 0, 43],
          ![27, -39, 40, 1], ![24, -27, 45, 3], ![8, -8, 48, 8], ![65, -65, 0, 13],
          ![25, -36, 42, 1], ![44, -42, 36, 2], ![40, -31, 43, 1], ![17, -19, 50, 1],
          ![25, -47, 35, 1], ![17, -22, 49, 1], ![22, -42, 38, 2], ![30, -36, 42, 1],
          ![33, -33, 42, 3], ![20, -32, 44, 2], ![21, -22, 49, 1], ![16, -20, 50, 1],
          ![43, -39, 39, 1], ![22, -42, 39, 1], ![32, -42, 38, 2], ![33, -18, 48, 3],
          ![20, -20, 50, 1], ![20, -20, 48, 4], ![38, -39, 40, 1], ![22, -34, 44, 1],
          ![49, -49, 28, 7], ![22, -36, 43, 1], ![22, -40, 40, 2], ![20, -26, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![37, -36, 42, 1], ![24, -24, 48, 2], ![18, -30, 45, 3], ![37, -49, 34, 1],
          ![15, -16, 52, 1], ![16, -29, 47, 1], ![44, 0, 0, 44], ![15, -27, 48, 1],
          ![21, -29, 47, 1], ![36, -18, 36, 18], ![20, -37, 43, 1], ![23, -37, 43, 1],
          ![23, -42, 40, 1], ![28, -49, 35, 1], ![42, -42, 38, 2], ![28, -42, 40, 1],
          ![41, -40, 40, 1], ![26, -30, 46, 2], ![18, -34, 45, 1], ![17, -28, 48, 1],
          ![33, -36, 42, 3], ![27, -44, 39, 1], ![34, -44, 38, 2], ![22, -28, 48, 1],
          ![31, -39, 42, 1], ![40, -56, 24, 8], ![21, -26, 49, 1], ![36, -36, 42, 3],
          ![18, -24, 50, 1], ![14, -19, 52, 1], ![34, -18, 50, 2], ![26, -40, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -35, 45, 1], ![42, -40, 40, 2], ![26, -26, 49, 1], ![35, -7, 49, 7],
          ![25, -31, 47, 1], ![16, -25, 50, 1], ![24, -36, 36, 12], ![27, -37, 44, 1],
          ![16, -20, 52, 1], ![36, -30, 46, 2], ![22, -16, 53, 1], ![18, -30, 48, 1],
          ![27, -44, 40, 1], ![48, -45, 36, 3], ![26, -28, 48, 2], ![23, -30, 48, 1],
          ![25, -25, 50, 1], ![46, -20, 48, 2], ![30, -41, 42, 1], ![33, -44, 40, 1],
          ![23, -17, 53, 1], ![23, -40, 43, 1], ![20, -12, 54, 2], ![17, -31, 48, 1],
          ![36, -48, 36, 3], ![40, -40, 40, 4], ![22, -31, 48, 1], ![15, -27, 50, 1],
          ![23, -37, 45, 1], ![40, -27, 48, 1], ![30, -44, 40, 2], ![48, -18, 48, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -17, 54, 1], ![22, -38, 44, 2], ![42, -34, 45, 1], ![33, -30, 48, 1],
          ![18, -32, 48, 1], ![18, -30, 49, 1], ![44, -40, 40, 4], ![23, -32, 48, 1],
          ![50, -22, 48, 1], ![36, -50, 36, 2], ![45, -54, 27, 9], ![21, -17, 54, 1],
          ![15, -21, 53, 1], ![32, -41, 43, 1], ![46, 0, 0, 46], ![14, -24, 52, 1],
          ![16, -24, 52, 1], ![6, -6, 54, 6], ![20, -35, 47, 1], ![17, -29, 50, 1],
          ![35, -31, 48, 1], ![13, -22, 53, 1], ![36, -34, 46, 2], ![21, -15, 55, 1],
          ![23, -39, 45, 1], ![44, -48, 36, 4], ![34, -34, 47, 1], ![27, -39, 45, 1],
          ![24, -42, 42, 3], ![30, -35, 47, 1], ![70, -70, 0, 14], ![16, -30, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -19, 54, 1], ![18, -18, 54, 2], ![38, -19, 38, 19], ![51, -48, 36, 3],
          ![27, -43, 43, 1], ![27, -36, 47, 1], ![56, -32, 40, 8], ![43, -30, 48, 1],
          ![26, -30, 50, 1], ![34, -36, 46, 2], ![30, -36, 47, 1], ![22, -42, 44, 1],
          ![47, -54, 34, 1], ![30, -40, 45, 1], ![78, -42, 30, 6], ![13, -19, 55, 1],
          ![25, -26, 52, 1], ![22, -34, 48, 2], ![38, -49, 39, 1], ![47, 0, 0, 47],
          ![32, -42, 44, 1], ![18, -33, 48, 3], ![20, -20, 54, 2], ![43, -47, 40, 1],
          ![21, -22, 54, 1], ![48, -24, 48, 4], ![22, -34, 49, 1], ![30, -26, 52, 1],
          ![23, -32, 50, 1], ![38, -29, 50, 1], ![54, -24, 48, 2], ![27, -36, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![63, -33, 42, 3], ![30, -42, 44, 2], ![17, -26, 53, 1], ![28, -32, 50, 1],
          ![30, -36, 48, 1], ![-14, 35, 56, 7], ![24, -8, 56, 4], ![27, -27, 51, 3],
          ![23, -35, 49, 1], ![20, -22, 54, 2], ![30, -42, 45, 1], ![47, -49, 39, 1],
          ![21, -29, 52, 1], ![26, -39, 47, 1], ![46, -50, 38, 2], ![23, -24, 54, 1],
          ![21, -15, 57, 1], ![56, -44, 40, 2], ![9, -12, 57, 3], ![18, -34, 50, 1],
          ![31, -39, 47, 1], ![30, -46, 43, 1], ![40, -42, 44, 2], ![77, -33, 33, 11],
          ![21, -30, 52, 1], ![48, 0, 0, 48], ![34, -39, 47, 1], ![37, -44, 44, 1],
          ![28, -34, 50, 1], ![22, -28, 53, 1], ![30, -50, 40, 2], ![11, -21, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, -50, 40, 1], ![50, -40, 44, 2], ![31, -40, 47, 1], ![53, -49, 39, 1],
          ![36, -18, 54, 3], ![22, -31, 52, 1], ![8, 4, 60, 4], ![27, -37, 49, 1],
          ![11, -19, 57, 1], ![24, -38, 48, 2], ![22, -24, 55, 1], ![9, -9, 54, 9],
          ![27, -31, 52, 1], ![42, -46, 43, 1], ![14, -14, 58, 2], ![31, -46, 44, 1],
          ![35, -27, 53, 1], ![30, -34, 50, 2], ![26, -39, 39, 13], ![21, -25, 55, 1],
          ![23, -40, 48, 1], ![36, -49, 42, 1], ![36, -60, 30, 6], ![36, -46, 44, 1],
          ![28, -40, 48, 1], ![20, -28, 52, 4], ![47, -52, 39, 1], ![39, -49, 42, 1],
          ![27, -47, 44, 1], ![39, -42, 45, 3], ![14, -22, 56, 2], ![17, -21, 57, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![49, 0, 0, 49], ![16, -8, 60, 2], ![18, -29, 54, 1], ![27, -39, 49, 1],
          ![25, -41, 48, 1], ![22, -29, 54, 1], ![36, -36, 48, 4], ![43, -34, 50, 1],
          ![21, -33, 51, 3], ![18, -28, 54, 2], ![33, -30, 53, 1], ![21, -34, 52, 1],
          ![23, -27, 55, 1], ![46, -40, 47, 1], ![54, -42, 44, 2], ![33, -57, 36, 3],
          ![26, -34, 52, 1], ![14, -18, 58, 2], ![61, -46, 41, 1], ![25, -42, 48, 1],
          ![18, -20, 58, 1], ![28, -27, 55, 1], ![28, -28, 54, 2], ![16, -26, 56, 1],
          ![30, -42, 48, 1], ![24, 0, 60, 4], ![30, -45, 45, 3], ![23, -39, 50, 1],
          ![25, -35, 52, 1], ![26, -35, 52, 1], ![28, -48, 44, 2], ![15, -15, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -34, 52, 1], ![30, -36, 48, 6], ![22, -43, 48, 1], ![23, -29, 55, 1],
          ![27, -43, 48, 1], ![42, -16, 57, 1], ![56, -56, 32, 8], ![21, -14, 56, 7],
          ![17, -32, 54, 1], ![36, -54, 40, 2], ![32, -43, 48, 1], ![25, -40, 50, 1],
          ![45, -63, 27, 9], ![22, -42, 49, 1], ![34, -38, 50, 2], ![26, -32, 54, 1],
          ![48, -40, 48, 1], ![30, -30, 54, 2], ![25, -30, 55, 1], ![33, -51, 42, 3],
          ![25, -25, 57, 1], ![17, -26, 57, 1], ![32, -30, 54, 2], ![27, -49, 45, 1],
          ![33, -55, 33, 11], ![60, -48, 40, 4], ![22, -26, 57, 1], ![32, -32, 54, 1],
          ![35, -36, 52, 1], ![28, -19, 59, 1], ![42, -36, 48, 6], ![36, -26, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -21, 59, 1], ![30, -50, 44, 2], ![12, -19, 60, 1], ![18, -34, 54, 1],
          ![45, -51, 43, 1], ![48, -45, 45, 3], ![24, -24, 56, 4], ![43, -50, 44, 1],
          ![40, -40, 50, 1], ![30, -32, 54, 2], ![30, -50, 45, 1], ![41, -40, 50, 1],
          ![28, -42, 50, 1], ![23, -44, 49, 1], ![34, -44, 48, 2], ![23, -19, 60, 1],
          ![51, 0, 0, 51], ![10, -2, 64, 2], ![46, -45, 47, 1], ![23, -35, 54, 1],
          ![25, -37, 53, 1], ![16, -31, 56, 1], ![22, -24, 58, 2], ![45, -60, 36, 3],
          ![22, -26, 58, 1], ![40, -8, 56, 8], ![18, -10, 63, 1], ![37, -52, 44, 1],
          ![21, -29, 57, 1], ![26, -31, 56, 1], ![20, 0, 64, 2], ![26, -20, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -36, 54, 1], ![12, -20, 60, 2], ![42, -21, 42, 21], ![25, -40, 52, 1],
          ![26, -40, 52, 1], ![28, -47, 48, 1], ![12, -16, 60, 4], ![31, -31, 56, 1],
          ![25, -27, 58, 1], ![42, -24, 54, 6], ![27, -24, 59, 1], ![17, -28, 58, 1],
          ![31, -36, 54, 1], ![25, -30, 57, 1], ![50, -50, 44, 2], ![21, -35, 55, 1],
          ![32, -44, 50, 1], ![40, -52, 44, 2], ![26, -37, 54, 1], ![17, -31, 57, 1],
          ![33, -15, 60, 3], ![21, -26, 59, 1], ![44, -32, 54, 2], ![27, -28, 58, 1],
          ![13, -24, 60, 1], ![52, 0, 0, 52], ![26, -45, 50, 1], ![39, -12, 60, 3],
          ![31, -35, 55, 1], ![16, -27, 59, 1], ![30, -20, 60, 2], ![22, -24, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -47, 49, 1], ![42, -22, 58, 2], ![22, -27, 59, 1], ![31, -47, 49, 1],
          ![15, -25, 60, 1], ![36, -37, 54, 1], ![84, -36, 36, 12], ![42, -44, 50, 1],
          ![37, -37, 54, 1], ![28, -42, 42, 14], ![28, -55, 44, 1], ![28, -24, 60, 1],
          ![15, -20, 62, 1], ![63, -36, 45, 9], ![16, -24, 60, 2], ![25, -41, 53, 1],
          ![27, -39, 54, 1], ![22, -38, 54, 2], ![28, -37, 55, 1], ![41, -45, 50, 1],
          ![31, -27, 59, 1], ![30, -37, 55, 1], ![28, -38, 54, 2], ![55, -21, 57, 1],
          ![45, -51, 45, 3], ![24, -20, 60, 4], ![22, -29, 59, 1], ![21, -36, 56, 1],
          ![23, -40, 54, 1], ![21, -34, 57, 1], ![30, -34, 56, 2], ![33, -48, 48, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -32, 58, 1], ![26, -30, 58, 2], ![26, -34, 57, 1], ![53, 0, 0, 53],
          ![35, -67, 35, 1], ![60, -35, 52, 1], ![80, -80, 0, 16], ![31, -44, 52, 1],
          ![33, -40, 54, 1], ![54, -32, 54, 2], ![42, -42, 51, 3], ![21, -41, 54, 1],
          ![34, -44, 52, 1], ![26, -41, 54, 1], ![42, -20, 60, 2], ![47, -19, 60, 1],
          ![27, -43, 53, 1], ![66, -72, 24, 6], ![34, -34, 57, 1], ![31, -41, 54, 1],
          ![38, -40, 54, 1], ![32, -39, 55, 1], ![22, -32, 58, 2], ![31, -45, 52, 1],
          ![31, -35, 57, 1], ![64, -40, 48, 4], ![22, -36, 57, 1], ![22, -42, 54, 1],
          ![45, -36, 54, 3], ![36, -41, 54, 1], ![16, -28, 60, 2], ![35, -27, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![37, -43, 53, 1], ![34, -36, 56, 2], ![31, -40, 55, 1], ![33, -45, 51, 3],
          ![7, -7, 63, 7], ![26, -32, 59, 1], ![44, -60, 40, 4], ![38, -52, 48, 1],
          ![31, -51, 49, 1], ![44, -22, 44, 22], ![35, -40, 55, 1], ![23, -35, 58, 1],
          ![36, -42, 54, 1], ![32, -61, 42, 1], ![54, 0, 0, 54], ![23, -45, 53, 1],
          ![26, -50, 50, 1], ![22, -34, 58, 2], ![30, -21, 63, 1], ![30, -30, 60, 1],
          ![43, -39, 55, 1], ![60, -51, 45, 3], ![32, -58, 44, 2], ![33, -45, 53, 1],
          ![20, -36, 58, 1], ![-16, 40, 64, 8], ![18, -34, 59, 1], ![25, -36, 58, 1],
          ![23, -44, 54, 1], ![46, -41, 54, 1], ![34, -2, 66, 2], ![45, -57, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![45, -45, 51, 3], ![12, -20, 64, 2], ![46, -54, 47, 1], ![25, -32, 60, 1],
          ![36, -30, 60, 1], ![18, -25, 63, 1], ![32, -36, 56, 4], ![54, -36, 54, 3],
          ![23, -37, 58, 1], ![40, -42, 54, 2], ![50, -61, 42, 1], ![91, -49, 35, 7],
          ![30, -32, 60, 1], ![28, -37, 58, 1], ![26, -40, 56, 2], ![31, -41, 56, 1],
          ![31, -39, 57, 1], ![52, -72, 32, 2], ![30, -48, 51, 3], ![33, -32, 60, 1],
          ![27, -22, 64, 1], ![16, -29, 62, 1], ![32, -54, 48, 2], ![33, -55, 48, 1],
          ![21, -29, 62, 1], ![36, -60, 36, 12], ![23, -44, 55, 1], ![22, -34, 60, 1],
          ![23, -34, 60, 1], ![30, -40, 57, 1], ![36, -40, 56, 2], ![22, -24, 64, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![50, -50, 50, 1], ![52, -52, 48, 2], ![13, -22, 65, 1], ![39, -39, 57, 1],
          ![33, -30, 60, 3], ![18, -22, 65, 1], ![44, -68, 36, 4], ![25, -41, 57, 1],
          ![45, -30, 60, 1], ![44, -54, 48, 2], ![26, -37, 59, 1], ![15, -15, 66, 3],
          ![25, -35, 60, 1], ![26, -35, 60, 1], ![26, -38, 58, 2], ![39, -64, 42, 1],
          ![17, -31, 62, 1], ![30, -42, 56, 2], ![34, -29, 62, 1], ![31, -47, 54, 1],
          ![55, -55, 47, 1], ![27, -28, 63, 1], ![36, -60, 42, 6], ![42, -56, 48, 1],
          ![37, -34, 60, 1], ![40, -28, 60, 4], ![16, -21, 66, 1], ![38, -34, 60, 1],
          ![27, -51, 52, 1], ![54, -57, 45, 3], ![46, -40, 56, 2], ![35, -35, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block039Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![37, -37, 59, 1], ![54, -42, 54, 2], ![22, -27, 64, 1], ![38, -54, 50, 1],
          ![36, -30, 62, 1], ![22, -41, 58, 1], ![56, 0, 0, 56], ![23, -37, 60, 1],
          ![39, -45, 54, 3], ![36, -34, 60, 2], ![55, -66, 33, 11], ![42, -54, 50, 1],
          ![43, -57, 48, 1], ![8, -9, 70, 1], ![26, -44, 56, 2], ![63, -63, 36, 9],
          ![55, -21, 62, 1], ![30, -44, 56, 2], ![20, -31, 63, 1], ![27, -49, 54, 1],
          ![33, -47, 55, 1], ![46, -23, 46, 23], ![28, -48, 54, 2], ![85, -85, 0, 17],
          ![33, -49, 54, 1], ![28, -4, 68, 4], ![45, -60, 45, 3], ![26, -46, 56, 1],
          ![23, -29, 64, 1], ![31, -44, 57, 1], ![44, -72, 36, 2], ![31, -46, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block039_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 39
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block040Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -34, 62, 1], ![30, -30, 60, 6], ![23, -32, 63, 1], ![37, -51, 53, 1],
          ![91, -39, 39, 13], ![22, -39, 60, 1], ![36, -56, 48, 4], ![36, -46, 56, 1],
          ![27, -43, 58, 1], ![44, -22, 64, 2], ![28, -39, 60, 1], ![38, -42, 58, 1],
          ![30, -48, 54, 3], ![42, -70, 35, 7], ![26, -38, 60, 2], ![43, -39, 59, 1],
          ![34, -34, 62, 1], ![62, -54, 48, 2], ![16, -31, 64, 1], ![57, 0, 0, 57],
          ![21, -31, 64, 1], ![22, -42, 59, 1], ![20, -24, 66, 2], ![26, -40, 60, 1],
          ![20, -36, 62, 1], ![24, -16, 64, 8], ![25, -46, 57, 1], ![25, -36, 62, 1],
          ![30, -40, 60, 1], ![30, -46, 57, 1], ![78, -42, 48, 6], ![27, -53, 53, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block040_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 40
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block041Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -32, 64, 1], ![34, -22, 66, 2], ![43, -52, 53, 1], ![41, -54, 52, 1],
          ![27, -29, 65, 1], ![36, -3, 69, 3], ![32, -36, 60, 4], ![26, -32, 64, 1],
          ![23, -45, 58, 1], ![40, -50, 54, 2], ![18, -35, 63, 1], ![43, -49, 55, 1],
          ![23, -35, 63, 1], ![25, -30, 65, 1], ![42, -50, 54, 2], ![45, -45, 57, 1],
          ![45, -9, 63, 9], ![30, -40, 60, 2], ![28, -35, 63, 1], ![37, -52, 54, 1],
          ![45, -31, 63, 1], ![42, -46, 57, 1], ![34, -44, 58, 2], ![45, -36, 60, 3],
          ![47, -49, 55, 1], ![44, -44, 56, 4], ![22, -36, 63, 1], ![30, -42, 60, 1],
          ![33, -35, 63, 1], ![18, -17, 70, 1], ![34, -58, 50, 2], ![23, -34, 64, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block041_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 41
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block042Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -42, 60, 1], ![58, 0, 0, 58], ![30, -51, 54, 3], ![31, -25, 67, 1],
          ![27, -34, 64, 1], ![23, -32, 65, 1], ![44, -24, 64, 4], ![21, -21, 69, 1],
          ![35, -42, 56, 7], ![84, -54, 42, 6], ![28, -45, 59, 1], ![25, -47, 58, 1],
          ![13, -25, 68, 1], ![17, -22, 69, 1], ![34, -32, 64, 2], ![40, -46, 58, 1],
          ![33, -45, 59, 1], ![46, -58, 50, 2], ![30, -37, 63, 1], ![33, -54, 54, 1],
          ![45, -75, 36, 3], ![26, -51, 56, 1], ![44, -52, 54, 2], ![23, -44, 60, 1],
          ![25, -40, 62, 1], ![24, -40, 60, 4], ![26, -46, 59, 1], ![33, -57, 51, 3],
          ![20, -26, 68, 1], ![16, -29, 67, 1], ![22, -24, 68, 2], ![26, -36, 64, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block042_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 42
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block043Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -44, 60, 1], ![24, -24, 68, 2], ![26, -50, 57, 1], ![39, -39, 62, 1],
          ![41, -49, 57, 1], ![38, -37, 63, 1], ![48, -24, 48, 24], ![31, -36, 64, 1],
          ![25, -41, 62, 1], ![50, -52, 54, 2], ![22, -24, 69, 1], ![61, -46, 56, 1],
          ![27, -47, 59, 1], ![33, -48, 57, 3], ![26, -44, 60, 2], ![49, -42, 56, 7],
          ![59, 0, 0, 59], ![30, -44, 60, 2], ![33, -54, 55, 1], ![17, -28, 68, 1],
          ![35, -45, 60, 1], ![41, -50, 57, 1], ![20, -20, 70, 2], ![22, -28, 68, 1],
          ![18, -30, 66, 3], ![44, -48, 56, 4], ![20, -31, 67, 1], ![11, -11, 66, 11],
          ![61, -45, 57, 1], ![37, -34, 65, 1], ![30, -52, 56, 2], ![36, -54, 54, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block043_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 43
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block044Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -62, 50, 1], ![34, -52, 56, 2], ![46, -46, 59, 1], ![41, -36, 64, 1],
          ![31, -55, 55, 1], ![42, -47, 59, 1], ![48, -48, 56, 4], ![35, -55, 55, 1],
          ![17, -24, 70, 1], ![30, -32, 66, 2], ![30, -21, 69, 3], ![39, -65, 39, 13],
          ![25, -47, 60, 1], ![28, -47, 60, 1], ![22, -42, 62, 2], ![25, -37, 65, 1],
          ![27, -49, 59, 1], ![90, -90, 0, 18], ![32, -41, 63, 1], ![15, -25, 70, 1],
          ![11, -19, 72, 1], ![32, -39, 64, 1], ![28, -38, 64, 2], ![33, -39, 64, 1],
          ![35, -41, 63, 1], ![32, -48, 48, 16], ![25, -42, 63, 1], ![35, -51, 58, 1],
          ![33, -45, 60, 3], ![20, -31, 68, 1], ![26, -34, 66, 2], ![31, -44, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block044_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 44
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block045Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -36, 66, 1], ![-6, 22, 78, 2], ![60, -65, 47, 1], ![21, -33, 66, 3],
          ![26, -36, 66, 1], ![21, -34, 67, 1], ![64, -60, 48, 4], ![51, -45, 60, 1],
          ![28, -52, 58, 1], ![36, -54, 56, 2], ![49, -28, 63, 7], ![25, -45, 62, 1],
          ![27, -43, 63, 1], ![43, -24, 69, 1], ![30, -42, 60, 6], ![39, -44, 62, 1],
          ![27, -39, 65, 1], ![22, -40, 64, 2], ![32, -43, 63, 1], ![23, -27, 70, 1],
          ![21, -35, 67, 1], ![78, -36, 57, 3], ![32, -58, 54, 2], ![31, -51, 59, 1],
          ![36, -36, 66, 1], ![48, -64, 48, 4], ![34, -34, 67, 1], ![22, -42, 64, 1],
          ![37, -49, 60, 1], ![32, -53, 58, 1], ![36, -48, 60, 2], ![37, -31, 68, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block045_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 45
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block046Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -18, 72, 3], ![42, -58, 54, 2], ![40, -45, 62, 1], ![26, -50, 60, 1],
          ![32, -42, 64, 1], ![31, -40, 65, 1], ![64, -24, 64, 4], ![48, -30, 66, 3],
          ![17, -29, 70, 1], ![34, -36, 66, 2], ![31, -52, 59, 1], ![37, -46, 62, 1],
          ![36, -50, 60, 1], ![30, -36, 67, 1], ![34, -56, 56, 2], ![14, -24, 72, 1],
          ![61, 0, 0, 61], ![98, -42, 42, 14], ![-18, 45, 72, 9], ![27, -29, 70, 1],
          ![40, -50, 60, 1], ![26, -32, 69, 1], ![52, -42, 62, 2], ![20, -30, 70, 1],
          ![21, -30, 70, 1], ![60, -72, 36, 12], ![35, -56, 57, 1], ![47, -53, 58, 1],
          ![55, -77, 33, 11], ![16, -15, 75, 1], ![34, -42, 64, 2], ![27, -44, 64, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block046_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 46
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 047 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block047Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -44, 64, 1], ![22, -34, 68, 2], ![30, -46, 63, 1], ![48, -60, 54, 1],
          ![21, -21, 72, 3], ![42, -56, 57, 1], ![8, -8, 72, 8], ![22, -36, 68, 1],
          ![41, -61, 54, 1], ![40, -50, 60, 2], ![31, -60, 55, 1], ![66, -54, 54, 3],
          ![27, -36, 68, 1], ![22, -34, 69, 1], ![42, -50, 60, 2], ![23, -45, 64, 1],
          ![21, -41, 66, 1], ![22, -30, 70, 2], ![28, -47, 63, 1], ![20, -32, 70, 1],
          ![38, -52, 60, 1], ![26, -39, 67, 1], ![48, -90, 24, 6], ![23, -37, 68, 1],
          ![31, -41, 66, 1], ![32, -56, 56, 4], ![34, -49, 62, 1], ![36, -24, 72, 1],
          ![31, -39, 67, 1], ![60, -45, 60, 3], ![30, -30, 70, 2], ![43, -52, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block047_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 47
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block047Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 048 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block048Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![51, -61, 54, 1], ![62, 0, 0, 62], ![27, -44, 65, 1], ![39, -49, 62, 1],
          ![32, -26, 72, 1], ![26, -40, 67, 1], ![68, -64, 48, 4], ![17, -19, 75, 1],
          ![63, -51, 57, 3], ![36, -40, 66, 2], ![30, -40, 67, 1], ![40, -36, 68, 1],
          ![77, -84, 28, 7], ![38, -34, 69, 1], ![42, -34, 68, 2], ![21, -33, 69, 3],
          ![18, -34, 70, 1], ![50, -42, 64, 2], ![38, -57, 58, 1], ![33, -54, 60, 1],
          ![27, -47, 64, 1], ![40, -57, 58, 1], ![44, -62, 54, 2], ![31, -47, 64, 1],
          ![37, -54, 60, 1], ![104, -56, 40, 8], ![36, -57, 57, 3], ![15, -27, 73, 1],
          ![18, -24, 74, 1], ![32, -41, 67, 1], ![30, -42, 66, 2], ![27, -37, 69, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block048_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 48
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block048Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 049 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block049Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -35, 70, 1], ![78, -60, 48, 6], ![43, -44, 65, 1], ![25, -35, 70, 1],
          ![43, -54, 60, 1], ![30, -55, 60, 1], ![24, -44, 64, 4], ![23, -40, 68, 1],
          ![37, -41, 67, 1], ![20, -34, 70, 2], ![36, -55, 60, 1], ![28, -40, 68, 1],
          ![21, -27, 72, 3], ![33, -50, 63, 1], ![26, -34, 70, 2], ![47, -54, 60, 1],
          ![30, -30, 72, 1], ![46, -60, 56, 2], ![15, -16, 77, 1], ![63, 0, 0, 63],
          ![95, -95, 0, 19], ![38, -50, 63, 1], ![60, -50, 60, 2], ![27, -31, 72, 1],
          ![41, -57, 59, 1], ![84, -44, 56, 4], ![42, -57, 59, 1], ![23, -39, 69, 1],
          ![27, -51, 63, 1], ![30, -51, 63, 1], ![90, -66, 42, 6], ![38, -40, 68, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block049_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 49
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block049Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 050 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block050Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -37, 70, 1], ![26, -40, 68, 2], ![32, -31, 72, 1], ![53, -64, 54, 1],
          ![37, -49, 64, 1], ![30, -36, 69, 3], ![36, -36, 68, 4], ![35, -41, 68, 1],
          ![26, -46, 66, 1], ![36, -44, 66, 2], ![43, -64, 55, 1], ![33, -60, 58, 1],
          ![28, -50, 64, 1], ![31, -44, 67, 1], ![50, -54, 60, 2], ![33, -57, 60, 1],
          ![42, -42, 66, 3], ![36, -40, 68, 2], ![34, -51, 51, 17], ![33, -42, 68, 1],
          ![36, -46, 66, 1], ![35, -52, 63, 1], ![52, -26, 52, 26], ![24, -30, 72, 3],
          ![34, -54, 62, 1], ![12, -16, 76, 4], ![22, -43, 68, 1], ![21, -34, 72, 1],
          ![21, -41, 69, 1], ![30, -45, 67, 1], ![14, -14, 78, 2], ![39, -54, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block050_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 50
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block050Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 051 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block051Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -39, 70, 1], ![22, -42, 68, 2], ![60, -75, 45, 3], ![27, -53, 63, 1],
          ![31, -41, 69, 1], ![32, -53, 63, 1], ![64, 0, 0, 64], ![37, -49, 65, 1],
          ![27, -29, 74, 1], ![72, -66, 48, 6], ![20, -35, 72, 1], ![37, -53, 63, 1],
          ![37, -43, 68, 1], ![77, -44, 55, 11], ![42, -70, 42, 14], ![23, -30, 74, 1],
          ![21, -40, 70, 1], ![46, -40, 68, 2], ![52, -51, 63, 1], ![41, -45, 67, 1],
          ![27, -18, 72, 9], ![30, -35, 72, 1], ![28, -28, 74, 2], ![30, -40, 70, 1],
          ![22, -18, 78, 1], ![48, -24, 72, 4], ![37, -46, 67, 1], ![39, -66, 54, 3],
          ![37, -59, 60, 1], ![38, -59, 60, 1], ![54, -74, 48, 2], ![27, -36, 72, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block051_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 51
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block051Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 052 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block052Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![45, -55, 62, 1], ![42, -42, 68, 2], ![41, -50, 65, 1], ![37, -56, 62, 1],
          ![30, -36, 72, 1], ![39, -64, 57, 1], ![12, -12, 72, 12], ![18, -20, 78, 1],
          ![17, -32, 74, 1], ![22, -40, 70, 2], ![50, -31, 72, 1], ![31, -31, 74, 1],
          ![42, -56, 62, 1], ![66, -63, 54, 3], ![34, -52, 64, 2], ![35, -60, 60, 1],
          ![25, -46, 68, 1], ![50, -50, 64, 2], ![27, -44, 69, 1], ![25, -42, 70, 1],
          ![47, -52, 64, 1], ![42, -70, 49, 7], ![44, -38, 70, 2], ![58, -40, 68, 1],
          ![33, -63, 57, 3], ![48, -80, 40, 8], ![37, -62, 59, 1], ![32, -32, 74, 1],
          ![32, -54, 64, 1], ![46, -42, 69, 1], ![46, -38, 70, 2], ![30, -48, 66, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block052_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 52
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block052Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 053 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block053Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![45, -40, 70, 1], ![44, -52, 64, 2], ![30, -30, 75, 1], ![38, -54, 64, 1],
          ![46, -40, 70, 1], ![30, -47, 68, 1], ![52, -56, 60, 4], ![51, -66, 56, 1],
          ![31, -51, 66, 1], ![52, -42, 68, 2], ![48, -63, 57, 3], ![42, -54, 64, 1],
          ![35, -47, 68, 1], ![26, -39, 72, 1], ![42, -60, 60, 2], ![28, -34, 74, 1],
          ![63, -47, 65, 1], ![30, -30, 72, 6], ![38, -47, 68, 1], ![39, -49, 67, 1],
          ![31, -39, 72, 1], ![26, -46, 69, 1], ![12, -22, 78, 2], ![27, -44, 70, 1],
          ![28, -44, 70, 1], ![28, -44, 68, 4], ![34, -39, 72, 1], ![21, -40, 72, 1],
          ![33, -60, 60, 3], ![30, -32, 75, 1], ![22, -22, 78, 2], ![33, -37, 73, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block053_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 53
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block053Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 054 of representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block054Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![47, -69, 55, 1], ![50, -60, 60, 2], ![50, -52, 65, 1], ![36, -36, 72, 3],
          ![31, -56, 64, 1], ![37, -54, 65, 1], ![44, -76, 48, 4], ![39, -39, 72, 1],
          ![25, -45, 70, 1], ![46, -80, 46, 2], ![41, -50, 67, 1], ![31, -47, 69, 1],
          ![35, -40, 72, 1], ![32, -51, 67, 1], ![66, 0, 0, 66], ![27, -41, 72, 1],
          ![35, -35, 70, 7], ![54, -44, 68, 2], ![48, -57, 63, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block054_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code 54
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block054Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Witnesses :
    Fin 55 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block033Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block037Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block038Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block039Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block040Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block041Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block042Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block043Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block044Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block045Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block046Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block047Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block048Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block049Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block050Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block051Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block052Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block053Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block054Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169_checked :
    ∀ b : Fin 55,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block038_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block039_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block040_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block041_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block042_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block043_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block044_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block045_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block046_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block047_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block048_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block049_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block050_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block051_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block052_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block053_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Block054_checked

/-- The checked finite certificate for representative 169. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative169_checked

/-- Escalation code for representative 170. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 5, 12)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 170. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![2, 1, 2, 1], ![3, 0, 0, 3], ![5, -5, 0, 1],
          ![0, 1, 4, 1], ![4, 0, 0, 4], ![4, -2, 4, 1], ![1, 0, 5, 1], ![4, 2, 4, 2],
          ![4, -7, 2, 1], ![2, 0, 6, 1], ![3, -4, 5, 1], ![2, 5, 6, 1], ![6, 0, 0, 6],
          ![7, -9, 2, 1], ![4, -1, 7, 1], ![10, -10, 0, 2], ![5, -7, 5, 1], ![7, 0, 0, 7],
          ![5, -9, 4, 1], ![6, 3, 6, 3], ![0, 2, 8, 2], ![4, -6, 7, 1], ![5, -4, 8, 1],
          ![8, 0, 0, 8], ![14, -11, 2, 1], ![12, -9, 5, 1], ![1, 0, 10, 1],
          ![12, -11, 4, 1], ![8, -4, 8, 2], ![5, -2, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 170. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 0, 9], ![2, 0, 10, 2], ![8, -11, 6, 1], ![4, -7, 9, 1], ![5, -9, 8, 1],
          ![9, -7, 9, 1], ![8, 4, 8, 4], ![15, -15, 0, 3], ![14, -5, 9, 1],
          ![8, -14, 4, 2], ![8, -7, 10, 1], ![10, -9, 9, 1], ![4, -6, 11, 1],
          ![14, -15, 4, 1], ![4, 0, 12, 2], ![7, -9, 10, 1], ![11, 0, 0, 11],
          ![6, -8, 10, 2], ![0, 3, 12, 3], ![12, -11, 9, 1], ![8, -6, 12, 1],
          ![4, -7, 12, 1], ![4, 10, 12, 2], ![9, -7, 12, 1], ![4, -2, 14, 1],
          ![12, 0, 0, 12], ![17, -11, 9, 1], ![10, -12, 10, 1], ![7, -9, 12, 1],
          ![9, -11, 11, 1], ![14, -18, 4, 2], ![7, -5, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 170. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![5, -2, 15, 1], ![8, -2, 14, 2], ![9, -15, 9, 1], ![13, 0, 0, 13], ![12, -6, 12, 3],
          ![25, -15, 5, 1], ![20, -20, 0, 4], ![13, -11, 12, 1], ![9, -12, 12, 1],
          ![10, -14, 10, 2], ![19, -11, 11, 1], ![3, 0, 15, 3], ![7, -13, 12, 1],
          ![16, -15, 10, 1], ![14, 0, 0, 14], ![9, -10, 14, 1], ![12, -15, 11, 1],
          ![10, -18, 8, 2], ![13, -7, 15, 1], ![8, -9, 15, 1], ![5, -7, 16, 1],
          ![8, -7, 16, 1], ![12, 6, 12, 6], ![9, -12, 14, 1], ![10, -10, 15, 1],
          ![0, 4, 16, 4], ![15, -19, 9, 1], ![9, -16, 12, 1], ![9, -6, 17, 1],
          ![12, -21, 6, 3], ![8, -12, 14, 2], ![7, -10, 16, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 170. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -10, 16, 1], ![10, -8, 16, 2], ![20, -11, 14, 1], ![19, -12, 14, 1],
          ![9, -11, 16, 1], ![29, -15, 9, 1], ![16, 0, 0, 16], ![13, -11, 16, 1],
          ![6, 0, 18, 3], ![28, -22, 4, 2], ![22, -19, 10, 1], ![10, -16, 14, 1],
          ![12, -16, 14, 1], ![9, -11, 17, 1], ![24, -18, 10, 2], ![9, -12, 15, 3],
          ![4, -7, 19, 1], ![2, 0, 20, 2], ![9, -7, 19, 1], ![17, 0, 0, 17],
          ![5, -5, 20, 1], ![14, 7, 14, 7], ![24, -22, 8, 2], ![9, -15, 16, 1],
          ![12, -13, 17, 1], ![16, -8, 16, 4], ![6, 15, 18, 3], ![8, -14, 17, 1],
          ![7, -10, 19, 1], ![10, -19, 14, 1], ![10, -4, 20, 2], ![14, -16, 16, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 170. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -17, 15, 1], ![18, 0, 0, 18], ![19, -7, 19, 1], ![12, -11, 19, 1],
          ![13, -17, 16, 1], ![5, -7, 21, 1], ![4, 0, 20, 4], ![13, -9, 20, 1],
          ![10, -10, 20, 1], ![16, -22, 12, 2], ![17, -19, 15, 1], ![18, -19, 15, 1],
          ![21, -27, 6, 3], ![22, 1, 20, 1], ![8, -14, 18, 2], ![9, -6, 22, 1],
          ![19, 0, 0, 19], ![10, -18, 16, 2], ![0, 1, 24, 1], ![12, -3, 21, 3],
          ![15, -14, 19, 1], ![9, -15, 19, 1], ![18, -14, 18, 2], ![14, -20, 16, 1],
          ![14, -15, 19, 1], ![16, 8, 16, 8], ![13, -19, 17, 1], ![8, -12, 21, 1],
          ![10, -12, 21, 1], ![17, -19, 17, 1], ![30, -30, 0, 6], ![22, -18, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 170. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -10, 21, 1], ![28, -10, 18, 2], ![8, -11, 22, 1], ![14, -17, 19, 1],
          ![15, -15, 20, 1], ![15, -21, 15, 3], ![16, -28, 8, 4], ![9, -12, 22, 1],
          ![14, -21, 17, 1], ![16, -14, 20, 2], ![25, -27, 11, 1], ![14, -12, 22, 1],
          ![7, -13, 22, 1], ![18, -11, 22, 1], ![20, -18, 18, 2], ![15, -17, 20, 1],
          ![21, 0, 0, 21], ![8, -12, 22, 2], ![17, -15, 21, 1], ![12, -14, 22, 1],
          ![13, -14, 22, 1], ![5, -7, 25, 1], ![28, -30, 8, 2], ![15, -27, 12, 3],
          ![10, -17, 21, 1], ![8, 0, 24, 4], ![12, -19, 20, 1], ![14, -10, 24, 1],
          ![7, -5, 26, 1], ![12, -11, 24, 1], ![14, -18, 20, 2], ![13, -16, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 170. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -12, 24, 1], ![22, 0, 0, 22], ![18, 9, 18, 9], ![16, -20, 20, 1],
          ![9, -17, 22, 1], ![10, -7, 26, 1], ![12, -16, 20, 4], ![23, -19, 20, 1],
          ![20, -20, 20, 1], ![0, 6, 24, 6], ![20, -11, 24, 1], ![10, -14, 24, 1],
          ![19, -17, 22, 1], ![25, -27, 15, 1], ![24, -22, 18, 2], ![15, -14, 24, 1],
          ![7, -10, 26, 1], ![16, -12, 24, 2], ![12, -19, 22, 1], ![23, 0, 0, 23],
          ![12, -18, 21, 3], ![8, -11, 26, 1], ![8, -14, 24, 2], ![35, -35, 0, 7],
          ![8, -14, 25, 1], ![8, 20, 24, 4], ![14, -11, 26, 1], ![15, -12, 24, 3],
          ![13, -22, 21, 1], ![22, -19, 22, 1], ![18, -14, 24, 2], ![18, -22, 21, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 170. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -24, 20, 1], ![8, -4, 28, 2], ![15, -15, 25, 1], ![8, -11, 27, 1],
          ![29, -17, 22, 1], ![24, -15, 24, 1], ![24, 0, 0, 24], ![5, -9, 28, 1],
          ![14, -11, 27, 1], ![34, -22, 18, 2], ![29, -27, 17, 1], ![10, -17, 25, 1],
          ![9, -15, 26, 1], ![42, -33, 6, 3], ![20, -24, 20, 2], ![15, -9, 28, 1],
          ![12, -13, 27, 1], ![14, -18, 24, 2], ![40, -15, 20, 1], ![12, -20, 24, 1],
          ![8, -14, 27, 1], ![25, -15, 25, 1], ![18, -22, 22, 2], ![12, -4, 30, 1],
          ![36, -27, 15, 3], ![28, -36, 8, 4], ![13, -19, 25, 1], ![7, -10, 29, 1],
          ![15, -21, 24, 1], ![17, -19, 25, 1], ![14, -10, 28, 2], ![3, 0, 30, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 170. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -26, 21, 1], ![10, -4, 30, 2], ![23, -31, 17, 1], ![10, -14, 28, 1],
          ![25, -27, 20, 1], ![8, 1, 32, 1], ![16, -4, 28, 4], ![15, -14, 28, 1],
          ![18, -16, 27, 1], ![18, -30, 18, 2], ![36, -33, 12, 3], ![17, -30, 19, 1],
          ![10, -10, 30, 1], ![23, -27, 21, 1], ![26, 0, 0, 26], ![12, -20, 26, 1],
          ![14, -20, 26, 1], ![24, -12, 24, 6], ![0, 7, 28, 7], ![17, -18, 27, 1],
          ![15, -24, 24, 1], ![17, -31, 19, 1], ![50, -30, 10, 2], ![13, -21, 26, 1],
          ![20, -24, 24, 1], ![40, -40, 0, 8], ![17, -19, 27, 1], ![14, -15, 29, 1],
          ![15, -6, 30, 3], ![25, -11, 29, 1], ![26, -22, 24, 2], ![10, -16, 29, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 170. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -16, 29, 1], ![18, -24, 24, 2], ![22, 11, 22, 11], ![27, 0, 0, 27],
          ![13, -14, 30, 1], ![10, -19, 28, 1], ![20, -28, 20, 4], ![15, -19, 28, 1],
          ![14, -17, 29, 1], ![38, -22, 22, 2], ![35, -27, 21, 1], ![16, -25, 25, 1],
          ![15, -15, 30, 1], ![16, -15, 30, 1], ![6, 0, 30, 6], ![23, -32, 20, 1],
          ![18, -12, 31, 1], ![14, -26, 24, 2], ![23, -31, 21, 1], ![24, -21, 27, 1],
          ![13, -11, 32, 1], ![24, -33, 18, 3], ![32, -30, 20, 2], ![13, -17, 30, 1],
          ![10, -9, 33, 1], ![28, 0, 0, 28], ![39, -11, 27, 1], ![14, -15, 31, 1],
          ![7, -13, 32, 1], ![15, -27, 25, 1], ![18, -20, 28, 2], ![9, -16, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 170. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -21, 27, 3], ![24, -30, 22, 2], ![19, -15, 31, 1], ![7, -4, 35, 1],
          ![12, -14, 32, 1], ![12, -19, 30, 1], ![20, -36, 16, 4], ![15, -27, 24, 3],
          ![19, -16, 31, 1], ![26, -14, 30, 2], ![18, -19, 30, 1], ![20, -21, 29, 1],
          ![15, -27, 26, 1], ![18, -27, 26, 1], ![16, -18, 30, 2], ![15, -24, 28, 1],
          ![29, 0, 0, 29], ![10, -14, 32, 2], ![27, -21, 27, 3], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 170. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Witnesses :
    Fin 11 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block010Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170_checked :
    ∀ b : Fin 11,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Block010_checked

/-- The checked finite certificate for representative 170. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative170_checked

/-- Escalation code for representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 5, 13)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![4, -2, 1, 1], ![3, 0, 0, 3], ![1, -1, 3, 1],
          ![4, -2, 3, 1], ![4, 0, 0, 4], ![3, -2, 4, 1], ![5, -2, 4, 1], ![8, -4, 2, 2],
          ![3, -2, 5, 1], ![1, 1, 6, 1], ![3, 0, 6, 1], ![8, -2, 5, 1], ![6, 0, 0, 6],
          ![5, -7, 4, 1], ![4, -4, 6, 1], ![2, -2, 6, 2], ![10, -7, 4, 1], ![7, 0, 0, 7],
          ![1, -1, 8, 1], ![12, -6, 3, 3], ![8, -4, 6, 2], ![5, -3, 8, 1], ![7, -9, 5, 1],
          ![8, 0, 0, 8], ![3, -2, 9, 1], ![11, -13, 1, 1], ![5, -3, 9, 1], ![4, -4, 9, 1],
          ![6, -4, 8, 2], ![3, -2, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 0, 9], ![10, -4, 8, 2], ![8, -12, 5, 1], ![9, -8, 8, 1], ![5, -7, 9, 1],
          ![6, -5, 10, 1], ![16, -8, 4, 4], ![3, -3, 9, 3], ![6, -10, 8, 1],
          ![6, -4, 10, 2], ![6, -9, 9, 1], ![9, -9, 9, 1], ![16, -14, 4, 1],
          ![0, 2, 13, 1], ![2, 2, 12, 2], ![11, -14, 6, 1], ![11, 0, 0, 11],
          ![6, 0, 12, 2], ![12, -6, 9, 3], ![6, -10, 10, 1], ![9, -13, 8, 1],
          ![8, -12, 9, 1], ![16, -4, 10, 2], ![9, -9, 11, 1], ![5, -5, 13, 1],
          ![12, 0, 0, 12], ![8, -10, 11, 1], ![8, -12, 10, 1], ![10, -12, 10, 1],
          ![4, -7, 13, 1], ![10, -14, 8, 2], ![9, -7, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -4, 14, 1], ![8, -8, 12, 2], ![9, -12, 11, 1], ![13, 0, 0, 13], ![9, -6, 12, 3],
          ![14, -7, 13, 1], ![4, -4, 12, 4], ![5, -5, 15, 1], ![5, -8, 14, 1],
          ![20, -14, 8, 2], ![11, -10, 13, 1], ![15, -6, 12, 3], ![11, -5, 15, 1],
          ![10, -17, 9, 1], ![14, 0, 0, 14], ![3, -5, 16, 1], ![9, -4, 16, 1],
          ![2, -2, 16, 2], ![14, -9, 14, 1], ![13, -7, 15, 1], ![7, -9, 15, 1],
          ![4, -7, 16, 1], ![24, -12, 6, 6], ![9, -7, 16, 1], ![8, -12, 14, 1],
          ![16, -8, 12, 4], ![11, -10, 15, 1], ![13, -12, 14, 1], ![11, -8, 16, 1],
          ![9, -6, 15, 3], ![10, -6, 16, 2], ![11, -15, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -19, 10, 1], ![14, -18, 10, 2], ![6, -5, 18, 1], ![16, -8, 16, 1],
          ![29, -9, 11, 1], ![10, -5, 18, 1], ![16, 0, 0, 16], ![16, -14, 14, 1],
          ![3, 3, 18, 3], ![6, -4, 18, 2], ![8, -14, 15, 1], ![5, -8, 18, 1],
          ![19, -14, 14, 1], ![13, -20, 11, 1], ![22, -26, 2, 2], ![9, 0, 18, 3],
          ![11, -15, 15, 1], ![10, -6, 18, 2], ![10, -17, 14, 1], ![17, 0, 0, 17],
          ![11, -14, 16, 1], ![28, -14, 7, 7], ![8, -8, 18, 2], ![24, -14, 14, 1],
          ![10, -18, 14, 1], ![12, -8, 16, 4], ![24, -6, 15, 3], ![15, -7, 19, 1],
          ![5, -7, 20, 1], ![8, -7, 20, 1], ![6, -4, 20, 2], ![19, -18, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![3, -5, 21, 1], ![18, 0, 0, 18], ![8, -15, 17, 1], ![11, -21, 13, 1],
          ![9, -17, 16, 1], ![14, -13, 18, 1], ![20, -8, 16, 4], ![25, -25, 8, 1],
          ![6, -10, 20, 1], ![16, -24, 10, 2], ![13, -12, 19, 1], ![13, -18, 16, 1],
          ![15, -21, 12, 3], ![8, -5, 22, 1], ![18, -16, 16, 2], ![15, -10, 20, 1],
          ![19, 0, 0, 19], ![10, -14, 18, 2], ![11, -14, 19, 1], ![12, -12, 18, 3],
          ![15, -22, 14, 1], ![14, -9, 21, 1], ![12, -10, 20, 2], ![15, -12, 20, 1],
          ![9, -17, 18, 1], ![32, -16, 8, 8], ![14, -17, 18, 1], ![15, -23, 14, 1],
          ![8, -14, 20, 1], ![9, -12, 21, 1], ![6, -6, 18, 6], ![8, -10, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -18, 18, 1], ![12, -20, 16, 2], ![8, -13, 21, 1], ![11, -13, 21, 1],
          ![13, -17, 19, 1], ![30, -21, 12, 3], ![12, -8, 20, 4], ![20, -18, 18, 1],
          ![21, -24, 14, 1], ![12, -18, 18, 2], ![24, -17, 18, 1], ![18, -10, 22, 1],
          ![11, -20, 18, 1], ![8, -15, 21, 1], ![18, -18, 18, 2], ![13, -17, 20, 1],
          ![21, 0, 0, 21], ![32, -28, 8, 2], ![15, -10, 23, 1], ![11, -21, 18, 1],
          ![9, -9, 24, 1], ![9, -12, 23, 1], ![0, 4, 26, 2], ![3, -3, 24, 3],
          ![9, -2, 26, 1], ![4, 4, 24, 4], ![10, -7, 25, 1], ![13, -15, 22, 1],
          ![13, -19, 20, 1], ![24, -14, 21, 1], ![22, -28, 12, 2], ![17, -19, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![7, -9, 25, 1], ![22, 0, 0, 22], ![36, -18, 9, 9], ![15, -23, 18, 1],
          ![15, -20, 20, 1], ![26, -21, 18, 1], ![12, 0, 24, 4], ![11, -19, 21, 1],
          ![13, -25, 17, 1], ![24, -12, 18, 6], ![16, -19, 21, 1], ![21, -20, 20, 1],
          ![15, -13, 24, 1], ![6, -9, 26, 1], ![12, -20, 20, 2], ![4, -2, 28, 1],
          ![14, -14, 24, 1], ![18, -26, 16, 2], ![13, -12, 25, 1], ![23, 0, 0, 23],
          ![15, -9, 24, 3], ![20, -10, 25, 1], ![16, -24, 18, 2], ![7, -7, 21, 7],
          ![21, -25, 18, 1], ![32, -8, 20, 4], ![8, -14, 25, 1], ![21, -27, 15, 3],
          ![16, -26, 18, 1], ![20, -12, 25, 1], ![18, -18, 22, 2], ![18, -20, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -26, 18, 1], ![10, -10, 26, 2], ![8, -13, 26, 1], ![11, -13, 26, 1],
          ![15, -15, 25, 1], ![16, -15, 25, 1], ![24, 0, 0, 24], ![10, -8, 28, 1],
          ![9, -14, 26, 1], ![16, -20, 22, 2], ![16, -20, 23, 1], ![14, -14, 26, 1],
          ![21, -23, 21, 1], ![9, -6, 27, 3], ![16, -24, 20, 2], ![11, -21, 23, 1],
          ![13, -15, 26, 1], ![20, -24, 20, 2], ![10, -7, 29, 1], ![28, -20, 22, 1],
          ![19, -19, 24, 1], ![9, -8, 29, 1], ![8, -14, 26, 2], ![21, -21, 23, 1],
          ![33, -39, 3, 3], ![20, -28, 16, 4], ![10, -5, 30, 1], ![9, -17, 26, 1],
          ![13, -19, 25, 1], ![14, -17, 26, 1], ![18, -14, 26, 2], ![15, -9, 27, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -23, 23, 1], ![18, -8, 28, 2], ![16, -9, 29, 1], ![13, -18, 26, 1],
          ![15, -13, 28, 1], ![16, -20, 25, 1], ![16, -16, 24, 4], ![20, -2, 30, 1],
          ![18, -22, 24, 1], ![18, -24, 22, 2], ![12, -12, 27, 3], ![23, -25, 22, 1],
          ![11, -15, 28, 1], ![14, -23, 24, 1], ![26, 0, 0, 26], ![15, -15, 28, 1],
          ![19, -19, 26, 1], ![18, -12, 24, 6], ![28, -14, 21, 7], ![15, -13, 29, 1],
          ![15, -10, 30, 1], ![11, -14, 29, 1], ![28, -14, 26, 2], ![31, -29, 19, 1],
          ![8, -12, 30, 1], ![8, -8, 24, 8], ![16, -26, 23, 1], ![13, -12, 30, 1],
          ![9, -6, 30, 3], ![8, -10, 31, 1], ![10, -10, 30, 2], ![5, -3, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -18, 28, 1], ![10, -16, 28, 2], ![44, -22, 11, 11], ![27, 0, 0, 27],
          ![8, -14, 30, 1], ![17, -24, 25, 1], ![40, -28, 16, 4], ![19, -18, 28, 1],
          ![25, -13, 29, 1], ![22, -20, 26, 2], ![23, -30, 21, 1], ![11, -15, 30, 1],
          ![19, -33, 19, 1], ![16, -25, 25, 1], ![30, -12, 24, 6], ![11, -20, 28, 1],
          ![21, -23, 26, 1], ![22, -10, 30, 2], ![15, -18, 29, 1], ![16, -24, 26, 1],
          ![6, -4, 34, 1], ![24, -36, 15, 3], ![20, -34, 18, 2], ![11, -21, 28, 1],
          ![21, -24, 26, 1], ![28, 0, 0, 28], ![16, -19, 29, 1], ![13, -25, 26, 1],
          ![19, -28, 24, 1], ![18, -25, 26, 1], ![6, -10, 32, 2], ![15, -27, 25, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -24, 24, 3], ![18, -8, 32, 2], ![20, -27, 25, 1], ![23, -25, 26, 1],
          ![19, -22, 28, 1], ![15, -10, 33, 1], ![4, -4, 32, 4], ![15, -21, 27, 3],
          ![13, -19, 30, 1], ![28, -18, 28, 2], ![9, -12, 33, 1], ![17, -19, 30, 1],
          ![19, -23, 28, 1], ![20, -23, 28, 1], ![26, -14, 30, 2], ![11, -20, 30, 1],
          ![29, 0, 0, 29], ![14, -18, 30, 2], ![18, -15, 30, 3], ![17, -29, 25, 1],
          ![29, -29, 24, 1], ![20, -22, 29, 1], ![8, -14, 32, 2], ![31, -21, 28, 1],
          ![11, -19, 31, 1], ![48, -24, 12, 12], ![23, -22, 29, 1], ![8, -12, 34, 1],
          ![19, -23, 29, 1], ![10, -15, 33, 1], ![18, -14, 32, 2], ![21, -25, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -22, 30, 1], ![16, -24, 28, 2], ![16, -24, 29, 1], ![18, -22, 30, 1],
          ![9, -9, 27, 9], ![14, -13, 34, 1], ![32, -16, 24, 8], ![23, -32, 24, 1],
          ![9, -14, 34, 1], ![22, -20, 30, 2], ![16, -10, 35, 1], ![18, -30, 24, 3],
          ![11, -8, 36, 1], ![14, -27, 28, 1], ![26, -24, 28, 2], ![19, -27, 28, 1],
          ![26, -26, 28, 1], ![22, -16, 32, 2], ![30, -23, 29, 1], ![17, -24, 30, 1],
          ![21, -14, 28, 7], ![15, -18, 33, 1], ![18, -12, 30, 6], ![15, -28, 28, 1],
          ![13, -10, 36, 1], ![20, -12, 32, 4], ![8, -14, 35, 1], ![15, -25, 30, 1],
          ![31, -26, 28, 1], ![18, -27, 27, 3], ![22, -30, 26, 2], ![29, -27, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, 0, 0, 31], ![26, -38, 20, 2], ![16, -1, 38, 1], ![23, -23, 31, 1],
          ![23, -27, 29, 1], ![16, -20, 33, 1], ![28, -36, 20, 4], ![15, -18, 34, 1],
          ![27, -27, 27, 3], ![12, -10, 36, 2], ![20, -28, 29, 1], ![11, -21, 33, 1],
          ![13, -25, 31, 1], ![16, -21, 33, 1], ![32, -16, 32, 2], ![48, -42, 12, 3],
          ![14, -14, 36, 1], ![58, -18, 22, 2], ![16, -29, 29, 1], ![19, -29, 29, 1],
          ![23, -25, 31, 1], ![52, -26, 13, 13], ![20, -10, 36, 2], ![19, -14, 36, 1],
          ![25, -27, 30, 1], ![32, 0, 0, 32], ![0, 6, 39, 3], ![35, -14, 28, 7],
          ![11, -10, 38, 1], ![14, -23, 33, 1], ![32, -28, 28, 2], ![23, -17, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -19, 35, 1], ![6, 6, 36, 6], ![20, -23, 33, 1], ![17, -29, 30, 1],
          ![25, -17, 35, 1], ![36, -25, 30, 1], ![12, -8, 36, 4], ![15, -22, 34, 1],
          ![23, -29, 30, 1], ![16, -28, 30, 2], ![16, -28, 31, 1], ![13, -18, 36, 1],
          ![33, -42, 18, 3], ![21, -28, 31, 1], ![10, -16, 36, 2], ![20, -30, 30, 1],
          ![15, -25, 33, 1], ![38, -28, 28, 2], ![8, -7, 40, 1], ![33, 0, 0, 33],
          ![29, -23, 33, 1], ![16, -19, 36, 1], ![26, -40, 22, 2], ![21, -29, 31, 1],
          ![19, -13, 38, 1], ![44, -52, 4, 4], ![16, -26, 33, 1], ![13, -20, 36, 1],
          ![19, -24, 34, 1], ![26, -25, 33, 1], ![18, 0, 36, 6], ![18, -20, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -18, 36, 1], ![22, -30, 30, 2], ![24, -33, 29, 1], ![24, -24, 34, 1],
          ![18, -32, 30, 1], ![36, -18, 27, 9], ![20, -12, 36, 4], ![23, -32, 30, 1],
          ![21, -15, 38, 1], ![20, -34, 28, 2], ![19, -34, 29, 1], ![33, -22, 34, 1],
          ![19, -13, 39, 1], ![17, -24, 35, 1], ![34, 0, 0, 34], ![10, -12, 40, 1],
          ![18, -30, 30, 3], ![22, -28, 32, 2], ![19, -14, 39, 1], ![14, -18, 38, 1],
          ![15, -18, 38, 1], ![24, -28, 33, 1], ![56, -28, 14, 14], ![27, -39, 24, 3],
          ![35, -33, 29, 1], ![16, -16, 36, 4], ![24, -32, 31, 1], ![18, -34, 30, 1],
          ![21, -23, 36, 1], ![24, -14, 39, 1], ![48, -28, 28, 2], ![14, -24, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -24, 36, 1], ![20, -36, 28, 2], ![24, -36, 27, 3], ![20, -28, 34, 1],
          ![15, -20, 38, 1], ![20, -30, 33, 1], ![24, -16, 32, 8], ![15, -15, 40, 1],
          ![24, -28, 34, 1], ![48, -12, 30, 6], ![8, -13, 41, 1], ![11, -21, 38, 1],
          ![8, -10, 42, 1], ![16, -21, 38, 1], ![30, -14, 38, 2], ![31, -25, 35, 1],
          ![23, -27, 35, 1], ![10, -14, 40, 2], ![24, -29, 34, 1], ![21, -21, 38, 1],
          ![27, -27, 33, 3], ![26, -29, 34, 1], ![16, -14, 40, 2], ![6, -4, 44, 1],
          ![21, -19, 39, 1], ![12, -8, 40, 4], ![40, -22, 35, 1], ![15, -15, 39, 3],
          ![35, -25, 35, 1], ![21, -14, 35, 7], ![38, -36, 28, 2], ![17, -29, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -29, 34, 1], ![6, -10, 42, 2], ![35, -30, 33, 1], ![25, -37, 30, 1],
          ![13, -19, 40, 1], ![24, -27, 36, 1], ![36, 0, 0, 36], ![17, -19, 40, 1],
          ![16, -28, 36, 1], ![16, -30, 34, 2], ![16, -30, 35, 1], ![21, -28, 36, 1],
          ![11, -20, 40, 1], ![24, -30, 33, 3], ![22, -42, 26, 2], ![29, -27, 36, 1],
          ![13, -15, 42, 1], ![18, -34, 32, 2], ![16, -25, 38, 1], ![15, -23, 39, 1],
          ![11, -11, 33, 11], ![20, -25, 38, 1], ![28, -26, 36, 2], ![39, -24, 36, 1],
          ![24, -36, 30, 3], ![40, -16, 32, 8], ![20, -33, 34, 1], ![23, -39, 30, 1],
          ![16, -26, 38, 1], ![16, -24, 39, 1], ![50, -50, 16, 2], ![30, -36, 30, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -26, 38, 1], ![12, -20, 40, 2], ![13, -20, 41, 1], ![37, 0, 0, 37],
          ![20, -22, 40, 1], ![28, -38, 31, 1], ![32, -48, 20, 4], ![31, -29, 36, 1],
          ![19, -27, 38, 1], ![26, -24, 38, 2], ![12, -21, 39, 3], ![26, -34, 34, 1],
          ![9, -13, 44, 1], ![26, -19, 41, 1], ![26, -36, 32, 2], ![30, -40, 30, 1],
          ![29, -34, 34, 1], ![30, -42, 24, 6], ![29, -24, 39, 1], ![17, -24, 40, 1],
          ![18, -24, 40, 1], ![28, -42, 29, 1], ![16, -10, 44, 2], ![19, -13, 44, 1],
          ![7, 7, 42, 7], ![36, -32, 32, 4], ![24, -37, 33, 1], ![15, -27, 39, 1],
          ![27, -21, 39, 3], ![48, -23, 36, 1], ![30, -20, 40, 2], ![3, -5, 47, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![29, -37, 33, 1], ![38, 0, 0, 38], ![28, -34, 35, 1], ![27, -12, 42, 3],
          ![23, -33, 36, 1], ![20, -38, 33, 1], ![20, -28, 36, 4], ![16, -30, 38, 1],
          ![23, -5, 46, 1], ![22, -28, 38, 2], ![8, -14, 45, 1], ![53, -37, 29, 1],
          ![13, -17, 44, 1], ![21, -24, 41, 1], ![24, -24, 36, 6], ![34, -28, 38, 1],
          ![26, -30, 38, 1], ![30, -44, 28, 2], ![18, -27, 40, 1], ![10, -18, 44, 1],
          ![21, -29, 39, 1], ![27, -36, 33, 3], ![28, -18, 42, 2], ![11, -21, 43, 1],
          ![29, -34, 36, 1], ![24, -20, 40, 4], ![18, -35, 36, 1], ![25, -38, 34, 1],
          ![11, -19, 44, 1], ![14, -19, 44, 1], ![30, -24, 40, 2], ![21, 0, 42, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, 0, 0, 39], ![18, -34, 36, 2], ![10, -17, 45, 1], ![24, -32, 38, 1],
          ![24, -18, 44, 1], ![19, -22, 43, 1], ![64, -32, 16, 16], ![27, -18, 36, 9],
          ![13, -25, 42, 1], ![28, -34, 36, 2], ![18, -25, 42, 1], ![19, -33, 38, 1],
          ![23, -29, 40, 1], ![24, -22, 43, 1], ![30, -46, 28, 2], ![33, -37, 35, 1],
          ![25, -33, 38, 1], ![16, -28, 40, 2], ![42, -21, 39, 3], ![41, -46, 28, 1],
          ![20, -30, 40, 1], ![20, -32, 39, 1], ![18, -24, 42, 2], ![17, -19, 45, 1],
          ![13, -22, 44, 1], ![12, -12, 36, 12], ![25, -32, 39, 1], ![18, -22, 44, 1],
          ![29, -37, 36, 1], ![16, -29, 41, 1], ![16, -20, 44, 2], ![15, -25, 43, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -29, 41, 1], ![28, -36, 36, 2], ![14, -23, 44, 1], ![13, -18, 46, 1],
          ![15, -15, 45, 3], ![21, -20, 45, 1], ![24, -40, 32, 4], ![28, -38, 36, 1],
          ![25, -35, 38, 1], ![16, -26, 42, 2], ![16, -26, 43, 1], ![15, -24, 42, 3],
          ![14, -24, 44, 1], ![19, -34, 39, 1], ![22, -26, 42, 2], ![19, -24, 44, 1],
          ![25, -32, 40, 1], ![26, -34, 38, 2], ![26, -39, 36, 1], ![30, -22, 44, 1],
          ![28, -42, 34, 1], ![20, -22, 45, 1], ![60, -42, 24, 6], ![36, -38, 36, 1],
          ![26, -18, 46, 1], ![24, -16, 40, 8], ![56, -14, 35, 7], ![35, -35, 38, 1],
          ![31, -50, 28, 1], ![33, -30, 39, 3], ![40, -36, 36, 2], ![35, -42, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, 0, 0, 41], ![42, -48, 28, 2], ![20, -28, 43, 1], ![18, -34, 40, 1],
          ![23, -30, 42, 1], ![44, -22, 33, 11], ![24, -36, 36, 4], ![31, -24, 44, 1],
          ![45, -18, 36, 9], ![48, -34, 36, 2], ![26, -45, 33, 1], ![39, -29, 41, 1],
          ![15, -27, 44, 1], ![18, -33, 41, 1], ![36, -20, 44, 2], ![33, -15, 45, 3],
          ![23, -33, 41, 1], ![22, -40, 36, 2], ![20, -25, 45, 1], ![21, -25, 45, 1],
          ![25, -35, 40, 1], ![68, -34, 17, 17], ![16, -30, 42, 2], ![15, -28, 44, 1],
          ![21, -23, 46, 1], ![36, -36, 36, 4], ![30, -51, 27, 3], ![23, -23, 46, 1],
          ![14, -24, 46, 1], ![24, -34, 41, 1], ![26, -34, 40, 2], ![19, -24, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -28, 44, 1], ![42, 0, 0, 42], ![20, -38, 39, 1], ![20, -12, 50, 1],
          ![15, -27, 45, 1], ![18, -27, 45, 1], ![64, -56, 16, 4], ![15, -20, 48, 1],
          ![21, -40, 38, 1], ![30, -20, 46, 2], ![31, -30, 43, 1], ![17, -14, 50, 1],
          ![9, -15, 48, 3], ![20, -17, 49, 1], ![22, -42, 36, 2], ![11, -21, 48, 1],
          ![21, -39, 39, 1], ![18, -18, 48, 2], ![28, -50, 31, 1], ![27, -12, 48, 3],
          ![35, -15, 48, 1], ![20, -18, 49, 1], ![18, -24, 46, 2], ![21, -21, 48, 1],
          ![24, -44, 36, 1], ![0, 8, 52, 4], ![38, -27, 44, 1], ![17, -29, 45, 1],
          ![19, -33, 43, 1], ![10, -17, 50, 1], ![6, -6, 48, 6], ![13, -25, 47, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -35, 42, 1], ![18, -4, 52, 2], ![40, -27, 44, 1], ![43, 0, 0, 43],
          ![15, -23, 48, 1], ![42, -27, 42, 3], ![8, 8, 48, 8], ![13, -13, 39, 13],
          ![16, -28, 46, 1], ![20, -14, 50, 2], ![26, -19, 49, 1], ![21, -28, 46, 1],
          ![41, -45, 35, 1], ![56, -40, 35, 1], ![26, -30, 44, 2], ![33, -45, 36, 1],
          ![39, -21, 45, 3], ![26, -38, 40, 2], ![32, -39, 40, 1], ![17, -19, 50, 1],
          ![19, -33, 44, 1], ![28, -38, 41, 1], ![48, -28, 42, 2], ![21, -27, 45, 3],
          ![29, -43, 38, 1], ![44, -56, 24, 4], ![24, -29, 46, 1], ![16, -20, 50, 1],
          ![35, -49, 28, 7], ![14, -23, 49, 1], ![34, -38, 40, 2], ![29, -33, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -30, 46, 1], ![14, -18, 50, 2], ![12, -21, 48, 3], ![31, -35, 43, 1],
          ![16, -26, 48, 1], ![25, -32, 45, 1], ![44, 0, 0, 44], ![31, -39, 41, 1],
          ![21, -26, 48, 1], ![72, -36, 18, 18], ![28, -32, 45, 1], ![29, -34, 44, 1],
          ![28, -30, 46, 1], ![21, -24, 49, 1], ![30, -46, 36, 2], ![31, -34, 44, 1],
          ![18, -22, 50, 1], ![30, -40, 40, 2], ![24, -24, 49, 1], ![25, -42, 40, 1],
          ![27, -21, 48, 3], ![33, -32, 45, 1], ![52, -42, 36, 2], ![23, -22, 50, 1],
          ![30, -42, 40, 1], ![24, 0, 48, 8], ![24, -44, 39, 1], ![24, -36, 42, 3],
          ![19, -28, 48, 1], ![23, -30, 47, 1], ![22, -38, 42, 2], ![15, -15, 53, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, -35, 43, 1], ![26, -50, 34, 2], ![28, -34, 45, 1], ![28, -28, 42, 7],
          ![23, -40, 42, 1], ![18, -33, 46, 1], ![48, -24, 36, 12], ![21, -35, 45, 1],
          ![23, -33, 46, 1], ![32, -38, 42, 2], ![18, -27, 49, 1], ![29, -28, 48, 1],
          ![25, -37, 44, 1], ![33, -30, 45, 3], ![42, -40, 40, 2], ![23, -27, 49, 1],
          ![33, -40, 42, 1], ![30, -26, 48, 2], ![30, -35, 45, 1], ![21, -34, 46, 1],
          ![20, -30, 48, 1], ![41, -44, 39, 1], ![12, -18, 52, 2], ![20, -38, 44, 1],
          ![39, -36, 42, 3], ![24, -40, 40, 4], ![26, -43, 41, 1], ![26, -30, 48, 1],
          ![38, -40, 42, 1], ![16, -24, 51, 1], ![8, -4, 56, 2], ![33, -24, 48, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -38, 44, 1], ![28, -28, 48, 2], ![20, -37, 45, 1], ![15, -27, 50, 1],
          ![38, -44, 40, 1], ![29, -28, 49, 1], ![36, -52, 32, 4], ![13, -25, 51, 1],
          ![34, -38, 44, 1], ![26, -24, 50, 2], ![27, -18, 45, 9], ![15, -17, 54, 1],
          ![19, -32, 48, 1], ![38, -43, 41, 1], ![46, 0, 0, 46], ![23, -25, 51, 1],
          ![24, -32, 48, 1], ![30, -18, 48, 6], ![21, -20, 53, 1], ![11, -21, 53, 1],
          ![15, -18, 54, 1], ![16, -21, 53, 1], ![40, -20, 50, 2], ![39, -34, 46, 1],
          ![29, -32, 48, 1], ![32, -48, 36, 4], ![24, -42, 43, 1], ![19, -37, 46, 1],
          ![33, -45, 39, 3], ![24, -37, 46, 1], ![14, -14, 42, 14], ![23, -39, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -27, 51, 1], ![42, -50, 36, 2], ![76, -38, 19, 19], ![39, -57, 30, 3],
          ![29, -33, 48, 1], ![26, -21, 53, 1], ![64, -16, 40, 8], ![16, -30, 50, 1],
          ![49, -53, 34, 1], ![16, -28, 50, 2], ![16, -28, 51, 1], ![33, -35, 47, 1],
          ![19, -23, 53, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Witnesses :
    Fin 28 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block027Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171_checked :
    ∀ b : Fin 28,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Block027_checked

/-- The checked finite certificate for representative 171. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative171_checked

/-- Escalation code for representative 172. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative172Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 5, 14)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative172_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative172Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 172. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative172Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![0, 1, 2, 1], ![3, 0, 0, 3], ![3, -3, 2, 1],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative172Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative172Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative172Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 172. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative172Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative172Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative172_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative172Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative172Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative172Block000_checked

/-- The checked finite certificate for representative 172. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative172 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative172Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative172_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative172Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative172_checked

/-- Escalation code for representative 173. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative173Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 1, 5)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative173_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative173Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 173. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative173Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![2, 0, 3, 1], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative173Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative173Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative173Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 173. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative173Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative173Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative173_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative173Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative173Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative173Block000_checked

/-- The checked finite certificate for representative 173. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative173 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative173Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative173_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative173Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative173_checked

/-- Escalation code for representative 174. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 1, 6)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 174. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 1, 1, 1], ![2, 2, 2, 2], ![1, 0, 3, 1], ![3, 3, 3, 3], ![4, -2, -3, 1],
          ![3, 6, 1, 1], ![4, 4, 4, 4], ![0, 4, 6, 1], ![6, -4, 3, 1], ![2, 0, 6, 2],
          ![9, 0, 4, 1], ![0, 0, 7, 1], ![4, 1, 7, 1], ![-1, 2, 8, 1], ![6, 6, 6, 6],
          ![6, -4, 6, 1], ![4, 0, 8, 1], ![8, -4, -6, 2], ![5, -4, 7, 1], ![7, 7, 7, 7],
          ![1, -1, 9, 1], ![3, 0, 9, 3], ![6, 12, 2, 2], ![0, 0, 10, 1], ![8, -6, 7, 1],
          ![8, 8, 8, 8], ![3, -6, 8, 1], ![1, 1, 11, 1], ![4, -5, 9, 1], ![11, -5, 8, 1],
          ![0, 8, 12, 2], ![6, -6, 9, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 174. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 9, 9, 9], ![12, -8, 6, 2], ![9, -8, 8, 1], ![8, -2, 11, 1], ![-2, 4, 13, 1],
          ![3, -2, 12, 1], ![4, 0, 12, 4], ![12, -6, -9, 3], ![14, -8, 8, 1],
          ![18, 0, 8, 2], ![5, -4, 12, 1], ![8, -12, 7, 1], ![4, -7, 11, 1],
          ![9, -10, 9, 1], ![0, 0, 14, 2], ![4, 0, 14, 1], ![11, 11, 11, 11],
          ![8, 2, 14, 2], ![9, 18, 3, 3], ![6, -9, 11, 1], ![8, -9, 11, 1],
          ![3, -6, 13, 1], ![-2, 4, 16, 2], ![8, -6, 13, 1], ![11, -5, 13, 1],
          ![12, 12, 12, 12], ![6, -5, 14, 1], ![6, -11, 11, 1], ![4, -8, 13, 1],
          ![5, -10, 12, 1], ![12, -8, 12, 2], ![10, -10, 12, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 174. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -9, 13, 1], ![8, 0, 16, 2], ![8, -11, 12, 1], ![13, 13, 13, 13],
          ![0, 12, 18, 3], ![3, -4, 16, 1], ![16, -8, -12, 4], ![-2, 4, 18, 1],
          ![8, -4, 16, 1], ![10, -8, 14, 2], ![13, -12, 12, 1], ![18, -12, 9, 3],
          ![6, -6, 16, 1], ![9, -2, 17, 1], ![14, 14, 14, 14], ![10, -6, 16, 1],
          ![16, -14, 11, 1], ![2, -2, 18, 2], ![11, -11, 14, 1], ![18, -14, 11, 1],
          ![14, -14, 12, 1], ![1, 0, 19, 1], ![6, 0, 18, 6], ![4, -7, 17, 1],
          ![6, 0, 19, 1], ![12, 24, 4, 4], ![6, -5, 18, 1], ![8, -16, 12, 1],
          ![13, -17, 11, 1], ![27, 0, 12, 3], ![0, 0, 20, 2], ![5, -9, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 174. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -15, 13, 1], ![16, -12, 14, 2], ![11, -11, 16, 1], ![6, -5, 19, 1],
          ![4, -8, 18, 1], ![9, -12, 16, 1], ![16, 16, 16, 16], ![11, -19, 11, 1],
          ![0, 0, 21, 3], ![6, -12, 16, 2], ![16, -15, 14, 1], ![21, -15, 13, 1],
          ![14, -8, 18, 1], ![3, -2, 21, 1], ![2, 2, 22, 2], ![12, 3, 21, 3],
          ![18, -12, 16, 1], ![8, -10, 18, 2], ![8, -11, 18, 1], ![17, 17, 17, 17],
          ![6, -4, 21, 1], ![7, 0, 21, 7], ![22, -10, 16, 2], ![16, -21, 11, 1],
          ![4, -2, 22, 1], ![0, 16, 24, 4], ![-3, 6, 24, 3], ![6, -11, 19, 1],
          ![14, -14, 17, 1], ![15, -14, 17, 1], ![12, -12, 18, 2], ![8, -7, 21, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 174. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -7, 21, 1], ![18, 18, 18, 18], ![1, 4, 24, 1], ![12, -12, 19, 1],
          ![8, -16, 17, 1], ![10, -5, 22, 1], ![24, -16, 12, 4], ![8, -9, 21, 1],
          ![16, -14, 18, 1], ![18, -16, 16, 2], ![8, -7, 22, 1], ![8, -4, 23, 1],
          ![18, -12, 18, 3], ![16, -15, 18, 1], ![16, -4, 22, 2], ![9, -5, 23, 1],
          ![19, 19, 19, 19], ![-4, 8, 26, 2], ![16, -19, 16, 1], ![12, 0, 24, 3],
          ![0, 0, 25, 1], ![23, -24, 11, 1], ![6, -4, 24, 2], ![16, -15, 19, 1],
          ![4, -8, 23, 1], ![8, 0, 24, 8], ![9, -8, 23, 1], ![23, -17, 17, 1],
          ![6, -6, 24, 1], ![11, -21, 16, 1], ![24, -12, -18, 6], ![12, -17, 19, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 174. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -9, 23, 1], ![28, -16, 16, 2], ![11, -14, 21, 1], ![20, -16, 19, 1],
          ![5, -5, 25, 1], ![15, -12, 21, 3], ![36, 0, 16, 4], ![8, -11, 23, 1],
          ![14, -10, 23, 1], ![10, -8, 24, 2], ![15, -7, 24, 1], ![13, -11, 23, 1],
          ![16, -20, 18, 1], ![19, -5, 24, 1], ![16, -24, 14, 2], ![14, -22, 17, 1],
          ![21, 21, 21, 21], ![8, -14, 22, 2], ![3, 6, 28, 1], ![18, -11, 23, 1],
          ![9, -17, 21, 1], ![11, -11, 24, 1], ![18, -20, 18, 2], ![3, -3, 27, 3],
          ![8, -14, 23, 1], ![0, 0, 28, 4], ![5, -10, 25, 1], ![12, -12, 24, 1],
          ![10, -10, 25, 1], ![9, -4, 27, 1], ![8, 0, 28, 2], ![11, -15, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 174. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -2, 27, 1], ![22, 22, 22, 22], ![9, 0, 27, 9], ![13, -19, 21, 1],
          ![16, -15, 23, 1], ![11, -9, 26, 1], ![16, 4, 28, 4], ![8, -7, 27, 1],
          ![9, -7, 27, 1], ![18, 36, 6, 6], ![29, -8, 23, 1], ![20, -6, 26, 1],
          ![18, -24, 18, 1], ![11, -4, 28, 1], ![12, -18, 22, 2], ![5, -9, 27, 1],
          ![24, -2, 26, 1], ![16, -18, 22, 2], ![11, -16, 24, 1], ![23, 23, 23, 23],
          ![0, 0, 30, 3], ![15, -16, 24, 1], ![6, -12, 26, 2], ![28, -14, -21, 7],
          ![10, -15, 25, 1], ![-4, 8, 32, 4], ![13, -22, 21, 1], ![24, -18, 21, 3],
          ![15, -15, 25, 1], ![6, -9, 28, 1], ![16, -12, 26, 2], ![4, 3, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 174. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -12, 27, 1], ![22, -10, 26, 2], ![11, -20, 23, 1], ![14, -20, 23, 1],
          ![20, -15, 25, 1], ![11, -10, 28, 1], ![24, 24, 24, 24], ![12, -7, 29, 1],
          ![18, -14, 26, 1], ![12, -10, 28, 2], ![23, -21, 22, 1], ![18, -12, 27, 1],
          ![10, -16, 26, 1], ![9, -18, 24, 3], ![12, -22, 22, 2], ![15, -27, 19, 1],
          ![14, -20, 24, 1], ![8, -16, 26, 2], ![9, -10, 29, 1], ![10, -15, 27, 1],
          ![20, -6, 29, 1], ![14, -17, 26, 1], ![10, -20, 24, 2], ![15, -15, 27, 1],
          ![3, 3, 33, 3], ![24, -16, 24, 4], ![18, -17, 26, 1], ![14, -23, 23, 1],
          ![10, -20, 25, 1], ![13, -14, 28, 1], ![20, -20, 24, 2], ![12, -15, 27, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 174. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 1, 33, 1], ![12, -18, 26, 2], ![11, -19, 26, 1], ![14, -17, 27, 1],
          ![20, -20, 25, 1], ![16, -19, 26, 1], ![16, 0, 32, 4], ![24, -23, 23, 1],
          ![8, -16, 28, 1], ![16, -22, 24, 2], ![33, -15, 24, 3], ![18, -26, 22, 1],
          ![8, -6, 32, 1], ![23, -24, 23, 1], ![26, 26, 26, 26], ![13, -9, 31, 1],
          ![10, -19, 27, 1], ![0, 24, 36, 6], ![21, 42, 7, 7], ![14, -15, 29, 1],
          ![16, -9, 31, 1], ![19, -27, 22, 1], ![6, -8, 32, 2], ![10, -16, 29, 1],
          ![10, -20, 27, 1], ![32, -16, -24, 8], ![15, -20, 27, 1], ![8, -12, 31, 1],
          ![18, -18, 27, 3], ![19, -25, 24, 1], ![-4, 8, 36, 2], ![12, -17, 29, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 174. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -12, 31, 1], ![16, -8, 32, 2], ![11, 0, 33, 11], ![27, 27, 27, 27],
          ![17, -17, 29, 1], ![8, -11, 32, 1], ![20, -16, 28, 4], ![20, -26, 24, 1],
          ![8, -14, 31, 1], ![26, -24, 24, 2], ![25, -20, 27, 1], ![8, -12, 32, 1],
          ![20, -25, 25, 1], ![19, -20, 28, 1], ![36, -24, 18, 6], ![6, -10, 33, 1],
          ![14, -12, 32, 1], ![12, -12, 32, 2], ![11, -10, 33, 1], ![20, -30, 22, 1],
          ![16, -29, 23, 1], ![27, -24, 24, 3], ![18, -4, 34, 2], ![14, -20, 29, 1],
          ![18, -9, 33, 1], ![28, 28, 28, 28], ![15, -16, 31, 1], ![14, -24, 27, 1],
          ![14, -14, 32, 1], ![15, -14, 32, 1], ![20, -12, 32, 2], ![13, -17, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 174. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -6, 33, 3], ![32, -28, 22, 2], ![23, -12, 32, 1], ![20, -26, 26, 1],
          ![24, -8, 33, 1], ![19, -23, 28, 1], ![4, -4, 36, 4], ![-6, 12, 39, 3],
          ![26, -30, 23, 1], ![22, -22, 28, 2], ![13, -24, 28, 1], ![16, -24, 28, 1],
          ![16, -30, 24, 1], ![15, -11, 34, 1], ![36, -28, 22, 2], ![12, -12, 34, 1],
          ![29, 29, 29, 29], ![28, -28, 24, 2], ![9, -6, 36, 3], ![14, -15, 33, 1],
          ![34, -32, 21, 1], ![18, -17, 32, 1], ![2, 0, 38, 2], ![8, -16, 33, 1],
          ![14, -27, 27, 1], ![12, 0, 36, 12], ![15, -30, 25, 1], ![34, -30, 23, 1],
          ![23, -19, 31, 1], ![13, -26, 28, 1], ![8, -14, 34, 2], ![18, -26, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 174. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -21, 31, 1], ![12, 0, 38, 2], ![11, -15, 34, 1], ![14, -25, 29, 1],
          ![36, -18, -27, 9], ![19, -19, 32, 1], ![24, 48, 8, 8], ![21, -21, 31, 1],
          ![14, -22, 31, 1], ![12, -10, 36, 2], ![20, -35, 22, 1], ![42, -24, 24, 3],
          ![30, -30, 25, 1], ![15, -26, 29, 1], ![16, -32, 24, 2], ![11, -19, 33, 1],
          ![13, -19, 33, 1], ![26, -34, 22, 2], ![21, -26, 29, 1], ![10, -15, 35, 1],
          ![0, 28, 42, 7], ![5, -10, 37, 1], ![54, 0, 24, 6], ![15, -27, 29, 1],
          ![17, -27, 29, 1], ![0, 0, 40, 4], ![13, -24, 31, 1], ![16, -24, 31, 1],
          ![18, -22, 32, 1], ![15, -12, 36, 3], ![10, -18, 34, 2], ![20, -15, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 174. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, 31, 31, 31], ![28, -30, 26, 2], ![6, -9, 38, 1], ![18, -31, 27, 1],
          ![16, -14, 36, 1], ![11, -9, 38, 1], ![32, -24, 28, 4], ![16, -30, 28, 1],
          ![24, -36, 21, 3], ![22, -22, 32, 2], ![21, -30, 28, 1], ![14, -24, 32, 1],
          ![16, -20, 34, 1], ![11, -16, 36, 1], ![12, -10, 38, 2], ![12, -21, 33, 3],
          ![20, -24, 32, 1], ![8, -16, 36, 2], ![11, -21, 34, 1], ![14, -23, 33, 1],
          ![14, -14, 37, 1], ![13, 0, 39, 13], ![18, -24, 32, 2], ![19, -23, 33, 1],
          ![14, -27, 31, 1], ![32, 32, 32, 32], ![27, -30, 27, 3], ![42, -28, 21, 7],
          ![15, -15, 37, 1], ![15, -20, 35, 1], ![22, -38, 22, 2], ![8, -16, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 174. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -34, 26, 1], ![0, 0, 42, 6], ![29, -24, 32, 1], ![8, -14, 38, 1],
          ![20, -31, 29, 1], ![11, -19, 36, 1], ![12, -24, 32, 4], ![9, -17, 37, 1],
          ![34, -32, 27, 1], ![32, -30, 28, 2], ![19, -33, 28, 1], ![12, -12, 39, 1],
          ![12, 0, 42, 3], ![25, -20, 35, 1], ![42, -30, 26, 2], ![20, -32, 29, 1],
          ![19, -17, 37, 1], ![28, -16, 36, 2], ![24, -27, 32, 1], ![33, 33, 33, 33],
          ![26, -36, 26, 1], ![19, -15, 38, 1], ![6, -4, 42, 2], ![34, -20, 34, 1],
          ![10, -19, 37, 1], ![4, 4, 44, 4], ![28, -27, 32, 1], ![30, -20, 35, 1],
          ![28, -29, 31, 1], ![23, -37, 26, 1], ![24, 6, 42, 6], ![11, -15, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 174. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -9, 41, 1], ![36, -24, 32, 2], ![19, -35, 28, 1], ![16, -26, 34, 1],
          ![18, -22, 36, 1], ![27, 54, 9, 9], ![16, -20, 36, 4], ![16, -9, 41, 1],
          ![38, -27, 31, 1], ![16, -22, 36, 2], ![15, -30, 32, 1], ![15, -25, 35, 1],
          ![20, -30, 32, 1], ![15, -27, 34, 1], ![34, 34, 34, 34], ![12, -17, 39, 1],
          ![18, -27, 33, 3], ![12, -8, 42, 2], ![25, -30, 32, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 174. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Witnesses :
    Fin 15 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block014Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174_checked :
    ∀ b : Fin 15,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Block014_checked

/-- The checked finite certificate for representative 174. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative174_checked

/-- Escalation code for representative 175. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative175Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 1, 7)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative175_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative175Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 175. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative175Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![1, 3, 3, 1], ![0, 0, 0, 3], ![1, -2, 3, 1],
          ![3, -1, 4, 1], ![0, 0, 0, 4], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative175Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative175Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative175Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 175. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative175Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative175Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative175_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative175Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative175Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative175Block000_checked

/-- The checked finite certificate for representative 175. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative175 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative175Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative175_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative175Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative175_checked

/-- Escalation code for representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 1, 8)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 1, 1, 1], ![0, 2, 2, 2], ![2, -1, 2, 1], ![0, 3, 3, 3], ![2, 2, 4, 1],
          ![2, -1, 4, 1], ![0, 4, 4, 4], ![2, -4, 3, 1], ![0, 2, 6, 1], ![4, -2, 4, 2],
          ![5, -4, 4, 1], ![1, 3, 7, 1], ![2, 1, 7, 1], ![3, -3, 6, 1], ![0, 6, 6, 6],
          ![4, -4, 6, 1], ![0, 0, 8, 1], ![4, 4, 8, 2], ![6, -5, 6, 1], ![0, 7, 7, 7],
          ![10, -4, 6, 1], ![6, -3, 6, 3], ![4, -2, 8, 2], ![4, -6, 7, 1], ![9, -5, 7, 1],
          ![0, 8, 8, 8], ![9, -6, 7, 1], ![4, -4, 9, 1], ![6, -6, 8, 1], ![10, -5, 8, 1],
          ![4, -8, 6, 2], ![4, 0, 11, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 9, 9, 9], ![0, 4, 12, 2], ![7, -8, 8, 1], ![3, -3, 11, 1], ![5, -3, 11, 1],
          ![2, -1, 12, 1], ![8, -4, 8, 4], ![6, 6, 12, 3], ![4, -5, 11, 1],
          ![10, -8, 8, 2], ![11, -8, 9, 1], ![2, -4, 12, 1], ![10, -9, 9, 1],
          ![7, -4, 12, 1], ![2, 6, 14, 2], ![2, -3, 13, 1], ![0, 11, 11, 11],
          ![4, 2, 14, 2], ![6, -3, 12, 3], ![12, -4, 12, 1], ![10, -8, 11, 1],
          ![7, -13, 8, 1], ![6, -6, 12, 2], ![10, -9, 11, 1], ![6, -6, 13, 1],
          ![0, 12, 12, 12], ![9, -10, 11, 1], ![10, -6, 13, 1], ![11, -13, 9, 1],
          ![0, 1, 16, 1], ![8, -8, 12, 2], ![6, -10, 12, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -14, 9, 1], ![0, 0, 16, 2], ![11, -10, 12, 1], ![0, 13, 13, 13],
          ![6, -12, 9, 3], ![3, -3, 16, 1], ![8, 8, 16, 4], ![10, -13, 11, 1],
          ![6, -12, 12, 1], ![12, -10, 12, 2], ![11, -12, 12, 1], ![0, 6, 18, 3],
          ![10, -11, 13, 1], ![9, 0, 17, 1], ![0, 14, 14, 14], ![0, 0, 18, 1],
          ![2, -4, 17, 1], ![20, -8, 12, 2], ![7, -11, 14, 1], ![4, -5, 17, 1],
          ![7, -13, 13, 1], ![5, -10, 15, 1], ![12, -6, 12, 6], ![10, -10, 15, 1],
          ![10, -8, 16, 1], ![8, -4, 16, 4], ![17, -14, 12, 1], ![12, -14, 13, 1],
          ![10, -19, 9, 1], ![15, -12, 12, 3], ![8, -12, 14, 2], ![2, -3, 19, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -6, 18, 1], ![18, -10, 14, 2], ![15, -9, 16, 1], ![10, -6, 18, 1],
          ![14, -10, 16, 1], ![11, -16, 13, 1], ![0, 16, 16, 16], ![6, -8, 18, 1],
          ![3, 9, 21, 3], ![18, -12, 14, 2], ![7, -6, 19, 1], ![7, -11, 17, 1],
          ![9, -11, 17, 1], ![10, -13, 16, 1], ![8, -8, 18, 2], ![6, 3, 21, 3],
          ![6, -12, 17, 1], ![12, -12, 16, 2], ![9, -14, 16, 1], ![0, 17, 17, 17],
          ![5, -3, 21, 1], ![14, -7, 14, 7], ![20, -10, 16, 2], ![10, -9, 19, 1],
          ![16, -12, 17, 1], ![8, -16, 12, 4], ![9, -9, 18, 3], ![10, -4, 21, 1],
          ![14, -9, 19, 1], ![16, -15, 16, 1], ![8, 0, 22, 2], ![9, -11, 19, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -24, 9, 1], ![0, 18, 18, 18], ![15, -19, 14, 1], ![1, -1, 23, 1],
          ![14, -15, 17, 1], ![5, -8, 21, 1], ![0, 8, 24, 4], ![15, -21, 13, 1],
          ![4, -6, 22, 1], ![14, -16, 16, 2], ![11, -5, 22, 1], ![9, -9, 21, 1],
          ![12, -12, 18, 3], ![15, -18, 16, 1], ![6, -6, 22, 2], ![10, -14, 19, 1],
          ![0, 19, 19, 19], ![10, -6, 22, 2], ![7, -1, 24, 1], ![0, 0, 24, 3],
          ![6, -6, 23, 1], ![7, -9, 22, 1], ![4, -2, 24, 2], ![10, -6, 23, 1],
          ![4, -4, 24, 1], ![16, -8, 16, 8], ![19, -14, 19, 1], ![12, -19, 17, 1],
          ![6, -8, 23, 1], ![12, -23, 14, 1], ![12, 12, 24, 6], ![10, -13, 21, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -10, 22, 1], ![8, -10, 22, 2], ![12, -11, 22, 1], ![14, -20, 17, 1],
          ![6, -12, 22, 1], ![18, -15, 18, 3], ![20, -16, 16, 4], ![10, -10, 23, 1],
          ![6, -8, 24, 1], ![22, -16, 18, 2], ![15, 0, 25, 1], ![11, -15, 21, 1],
          ![10, -11, 23, 1], ![17, -18, 19, 1], ![4, -8, 24, 2], ![10, -19, 19, 1],
          ![0, 21, 21, 21], ![20, -18, 18, 2], ![-4, 9, 28, 1], ![16, -11, 23, 1],
          ![20, -20, 18, 1], ![6, -5, 26, 1], ![14, -8, 24, 2], ![30, -12, 18, 3],
          ![12, -13, 23, 1], ![4, 12, 28, 4], ![12, -11, 24, 1], ![20, -11, 23, 1],
          ![14, -4, 26, 1], ![19, -9, 24, 1], ![4, -6, 26, 2], ![14, -16, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -10, 25, 1], ![0, 22, 22, 22], ![18, -9, 18, 9], ![24, -24, 16, 1],
          ![10, -8, 26, 1], ![16, -23, 18, 1], ![8, 4, 28, 4], ![14, -19, 21, 1],
          ![15, -19, 21, 1], ![12, -6, 24, 6], ![7, -3, 28, 1], ![6, -10, 26, 1],
          ![14, -14, 24, 1], ![11, -20, 21, 1], ![24, -8, 24, 2], ![14, -6, 27, 1],
          ![16, -20, 21, 1], ![20, -16, 22, 2], ![12, -19, 22, 1], ![0, 23, 23, 23],
          ![12, -18, 21, 3], ![9, -16, 24, 1], ![14, -26, 16, 2], ![14, 14, 28, 7],
          ![14, -16, 24, 1], ![12, -12, 24, 4], ![9, -10, 27, 1], ![27, -15, 21, 3],
          ![10, -15, 25, 1], ![10, -13, 26, 1], ![20, -18, 22, 2], ![9, -11, 27, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -15, 25, 1], ![12, -12, 26, 2], ![7, -9, 28, 1], ![10, -14, 26, 1],
          ![6, -12, 27, 1], ![15, -29, 16, 1], ![0, 24, 24, 24], ![16, -18, 24, 1],
          ![20, -15, 25, 1], ![18, -20, 22, 2], ![11, -15, 26, 1], ![6, -8, 29, 1],
          ![16, -12, 27, 1], ![27, -18, 21, 3], ![20, -12, 26, 2], ![15, -21, 23, 1],
          ![5, -9, 29, 1], ![22, -26, 18, 2], ![19, -19, 24, 1], ![20, -24, 21, 1],
          ![5, -3, 31, 1], ![16, -11, 28, 1], ![0, 2, 32, 2], ![9, -15, 27, 1],
          ![12, -12, 27, 3], ![16, -16, 24, 4], ![11, -13, 28, 1], ![7, -11, 29, 1],
          ![9, -11, 29, 1], ![20, -11, 28, 1], ![12, -20, 24, 2], ![18, -18, 24, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -20, 25, 1], ![20, -28, 18, 2], ![15, -20, 25, 1], ![20, -9, 29, 1],
          ![26, -12, 27, 1], ![22, -21, 24, 1], ![0, 0, 32, 4], ![7, -13, 29, 1],
          ![20, -20, 25, 1], ![22, -20, 24, 2], ![30, -15, 24, 3], ![1, -1, 33, 1],
          ![10, -8, 31, 1], ![11, -16, 28, 1], ![0, 26, 26, 26], ![14, -20, 26, 1],
          ![9, -9, 31, 1], ![12, -24, 18, 6], ![14, -7, 28, 7], ![22, -26, 22, 1],
          ![6, -10, 31, 1], ![15, -24, 24, 1], ![6, -6, 32, 2], ![15, -9, 31, 1],
          ![20, -16, 28, 1], ![16, 16, 32, 8], ![15, -26, 23, 1], ![20, -14, 29, 1],
          ![12, 0, 33, 3], ![25, -28, 21, 1], ![20, -26, 22, 2], ![16, -20, 27, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -6, 33, 1], ![12, -24, 24, 2], ![22, -11, 22, 11], ![0, 27, 27, 27],
          ![6, -10, 32, 1], ![9, -10, 32, 1], ![24, -20, 24, 4], ![10, -13, 31, 1],
          ![17, -21, 27, 1], ![22, -24, 24, 2], ![7, -11, 32, 1], ![10, -20, 28, 1],
          ![15, -25, 25, 1], ![11, -22, 27, 1], ![0, 12, 36, 6], ![16, -22, 27, 1],
          ![6, -12, 32, 1], ![20, -22, 26, 2], ![11, -12, 32, 1], ![20, -20, 28, 1],
          ![9, -15, 31, 1], ![21, -24, 24, 3], ![18, 0, 34, 2], ![14, -15, 31, 1],
          ![16, -12, 32, 1], ![0, 28, 28, 28], ![14, -25, 26, 1], ![20, -19, 29, 1],
          ![10, -11, 33, 1], ![7, -14, 32, 1], ![0, 0, 36, 2], ![12, -24, 27, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -9, 33, 3], ![4, -8, 34, 2], ![10, -9, 34, 1], ![12, -21, 29, 1],
          ![14, -21, 29, 1], ![12, -23, 28, 1], ![40, -16, 24, 4], ![15, -9, 33, 3],
          ![34, -14, 29, 1], ![14, -22, 28, 2], ![16, -15, 32, 1], ![20, -11, 33, 1],
          ![19, -25, 27, 1], ![15, -18, 31, 1], ![8, -10, 34, 2], ![22, -14, 32, 1],
          ![0, 29, 29, 29], ![14, -26, 26, 2], ![6, -3, 36, 3], ![24, -25, 27, 1],
          ![14, -19, 31, 1], ![19, -26, 27, 1], ![10, -20, 30, 2], ![17, -23, 29, 1],
          ![21, -13, 33, 1], ![24, -12, 24, 12], ![11, -13, 34, 1], ![20, -19, 31, 1],
          ![14, -20, 31, 1], ![11, -16, 33, 1], ![20, -20, 30, 2], ![32, -24, 27, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -14, 34, 1], ![20, -16, 32, 2], ![15, -26, 28, 1], ![14, -14, 34, 1],
          ![18, 18, 36, 9], ![10, -9, 36, 1], ![16, -8, 32, 8], ![28, -28, 26, 1],
          ![20, -16, 33, 1], ![34, -28, 24, 2], ![9, -10, 36, 1], ![12, -15, 33, 3],
          ![30, -28, 26, 1], ![25, -26, 28, 1], ![24, -28, 26, 2], ![12, -16, 34, 1],
          ![16, -18, 33, 1], ![20, -38, 18, 2], ![19, -20, 32, 1], ![24, -30, 26, 1],
          ![14, -28, 21, 7], ![14, -21, 32, 1], ![30, -24, 24, 6], ![7, -1, 39, 1],
          ![22, -26, 29, 1], ![16, -24, 28, 4], ![19, -21, 32, 1], ![20, -23, 31, 1],
          ![16, -30, 27, 1], ![33, -24, 27, 3], ![4, -6, 38, 2], ![14, -24, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 31, 31, 31], ![12, -12, 36, 2], ![15, -13, 36, 1], ![26, -18, 33, 1],
          ![10, -14, 36, 1], ![21, -22, 32, 1], ![36, -20, 28, 4], ![15, -21, 33, 1],
          ![6, -12, 36, 3], ![30, -18, 32, 2], ![11, -12, 37, 1], ![22, -28, 29, 1],
          ![19, -25, 31, 1], ![19, -19, 34, 1], ![20, -12, 36, 2], ![30, -27, 27, 3],
          ![12, -24, 32, 1], ![28, -20, 32, 2], ![17, -24, 32, 1], ![20, -29, 29, 1],
          ![14, -6, 39, 1], ![26, -13, 26, 13], ![22, -32, 26, 2], ![26, -25, 31, 1],
          ![12, -23, 33, 1], ![0, 32, 32, 32], ![21, -12, 36, 3], ![0, 14, 42, 7],
          ![25, -35, 25, 1], ![19, -25, 32, 1], ![12, -16, 36, 2], ![21, -23, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -10, 38, 1], ![6, 18, 42, 6], ![7, -13, 38, 1], ![16, -15, 37, 1],
          ![14, -26, 32, 1], ![9, -16, 37, 1], ![36, -24, 28, 4], ![17, -31, 29, 1],
          ![14, -16, 37, 1], ![14, -12, 38, 2], ![12, -23, 34, 1], ![12, -14, 38, 1],
          ![6, -9, 39, 3], ![15, -19, 36, 1], ![14, -22, 34, 2], ![34, -29, 29, 1],
          ![20, -25, 33, 1], ![18, -22, 34, 2], ![19, -19, 36, 1], ![0, 33, 33, 33],
          ![14, -24, 34, 1], ![15, -15, 38, 1], ![20, -26, 32, 2], ![11, -13, 39, 1],
          ![12, -13, 39, 1], ![16, -16, 36, 4], ![19, -20, 36, 1], ![25, -29, 31, 1],
          ![22, -34, 28, 1], ![9, -14, 39, 1], ![12, 6, 42, 6], ![24, -24, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -33, 29, 1], ![12, -24, 34, 2], ![15, -14, 39, 1], ![26, -26, 33, 1],
          ![24, -30, 31, 1], ![18, -9, 36, 9], ![24, -24, 32, 4], ![26, -30, 31, 1],
          ![14, -26, 34, 1], ![18, -28, 32, 2], ![37, -34, 27, 1], ![16, -28, 33, 1],
          ![15, -9, 41, 1], ![19, -20, 37, 1], ![0, 34, 34, 34], ![16, -30, 32, 1],
          ![36, -12, 36, 3], ![10, -6, 42, 2], ![12, -19, 38, 1], ![17, -21, 37, 1],
          ![24, -14, 39, 1], ![20, -23, 36, 1], ![28, -14, 28, 14], ![30, -24, 33, 3],
          ![26, -36, 28, 1], ![40, -20, 32, 4], ![15, -24, 36, 1], ![16, -22, 37, 1],
          ![22, -16, 39, 1], ![11, -18, 39, 1], ![20, -18, 38, 2], ![10, -13, 41, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -18, 38, 1], ![32, -24, 34, 2], ![21, -39, 24, 3], ![20, -30, 33, 1],
          ![23, -33, 31, 1], ![15, -21, 38, 1], ![16, -32, 24, 8], ![14, -19, 39, 1],
          ![15, -19, 39, 1], ![18, -18, 36, 6], ![19, -29, 34, 1], ![26, -22, 37, 1],
          ![6, -12, 42, 1], ![19, -34, 31, 1], ![20, -8, 42, 2], ![21, -31, 33, 1],
          ![40, -26, 33, 1], ![28, -18, 38, 2], ![26, -25, 36, 1], ![16, -15, 41, 1],
          ![30, -27, 33, 3], ![37, -28, 33, 1], ![32, -30, 32, 2], ![14, -25, 37, 1],
          ![12, -21, 39, 1], ![16, 0, 44, 4], ![32, -19, 38, 1], ![18, -18, 39, 3],
          ![10, -11, 43, 1], ![35, -28, 28, 7], ![18, -22, 38, 2], ![26, -35, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -31, 33, 1], ![28, -48, 18, 2], ![30, -21, 38, 1], ![10, -20, 40, 1],
          ![29, -35, 31, 1], ![15, -20, 40, 1], ![0, 36, 36, 36], ![22, -33, 33, 1],
          ![22, -26, 37, 1], ![30, -38, 28, 2], ![23, -28, 36, 1], ![12, -23, 39, 1],
          ![12, -16, 42, 1], ![27, -30, 33, 3], ![2, -2, 46, 2], ![10, -19, 41, 1],
          ![20, -18, 41, 1], ![28, -30, 34, 2], ![23, -43, 26, 1], ![22, -34, 33, 1],
          ![22, 22, 44, 11], ![25, -20, 40, 1], ![10, -16, 42, 2], ![10, -4, 46, 1],
          ![30, -18, 39, 3], ![0, 16, 48, 8], ![22, -33, 34, 1], ![16, -20, 41, 1],
          ![26, -23, 39, 1], ![21, -30, 36, 1], ![30, -42, 26, 2], ![33, -39, 27, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -19, 41, 1], ![8, -12, 44, 2], ![21, -20, 41, 1], ![0, 37, 37, 37],
          ![26, -30, 36, 1], ![12, -19, 42, 1], ![28, -32, 32, 4], ![22, -29, 37, 1],
          ![24, -34, 34, 1], ![22, -10, 44, 2], ![0, 3, 48, 3], ![20, -36, 33, 1],
          ![16, -28, 38, 1], ![19, -26, 39, 1], ![18, -18, 42, 2], ![14, -20, 42, 1],
          ![26, -36, 33, 1], ![24, -24, 36, 6], ![11, -18, 43, 1], ![4, 6, 49, 1],
          ![24, -26, 39, 1], ![15, -25, 40, 1], ![30, -36, 32, 2], ![26, -28, 38, 1],
          ![7, 21, 49, 7], ![12, -12, 44, 4], ![27, -26, 39, 1], ![12, -19, 43, 1],
          ![18, -30, 36, 3], ![19, -21, 42, 1], ![20, -28, 38, 2], ![17, -19, 43, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -24, 41, 1], ![0, 38, 38, 38], ![23, -33, 36, 1], ![30, -42, 27, 3],
          ![10, -20, 43, 1], ![27, -39, 32, 1], ![20, -12, 44, 4], ![22, -19, 43, 1],
          ![12, -4, 48, 1], ![14, -2, 48, 2], ![10, -5, 48, 1], ![16, -25, 41, 1],
          ![15, -29, 39, 1], ![17, -18, 44, 1], ![0, 0, 48, 6], ![15, -21, 43, 1],
          ![16, -21, 43, 1], ![12, -12, 46, 2], ![15, -13, 46, 1], ![24, -29, 39, 1],
          ![22, -39, 33, 1], ![33, -30, 36, 3], ![14, -18, 44, 2], ![16, -10, 47, 1],
          ![14, -14, 46, 1], ![8, -4, 48, 4], ![20, -19, 44, 1], ![12, -3, 49, 1],
          ![6, -12, 47, 1], ![11, -15, 46, 1], ![20, -12, 46, 2], ![14, 7, 49, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 39, 39, 39], ![8, -8, 48, 2], ![16, -15, 46, 1], ![16, -23, 43, 1],
          ![17, -31, 39, 1], ![14, -21, 44, 1], ![32, -16, 32, 16], ![18, -36, 27, 9],
          ![23, -43, 31, 1], ![38, -28, 38, 2], ![22, -33, 38, 1], ![14, -26, 42, 1],
          ![12, -24, 43, 1], ![15, -30, 40, 1], ![24, -38, 34, 2], ![20, -30, 40, 1],
          ![24, -35, 37, 1], ![12, -16, 46, 2], ![9, -9, 48, 3], ![36, -22, 42, 1],
          ![22, -24, 43, 1], ![25, -30, 40, 1], ![24, -46, 28, 2], ![15, -29, 41, 1],
          ![9, -9, 49, 1], ![24, 24, 48, 12], ![16, -23, 44, 1], ![20, -25, 43, 1],
          ![39, -29, 39, 1], ![11, -13, 48, 1], ![20, -26, 42, 2], ![22, -33, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -29, 41, 1], ![28, -20, 44, 2], ![15, -26, 43, 1], ![16, -30, 41, 1],
          ![30, -39, 33, 3], ![34, -25, 42, 1], ![16, -20, 44, 4], ![28, -38, 36, 1],
          ![20, -24, 44, 1], ![24, -22, 44, 2], ![19, -34, 39, 1], ![18, -36, 36, 3],
          ![16, -20, 46, 1], ![25, -26, 43, 1], ![28, -40, 34, 2], ![20, -36, 38, 1],
          ![32, -33, 39, 1], ![12, -24, 44, 2], ![22, -29, 42, 1], ![28, -18, 46, 1],
          ![26, -36, 38, 1], ![11, -16, 48, 1], ![36, -30, 36, 6], ![30, -34, 39, 1],
          ![12, -19, 47, 1], ![40, -32, 32, 8], ![21, -21, 42, 7], ![16, -13, 49, 1],
          ![17, -19, 47, 1], ![33, -36, 36, 3], ![20, -20, 46, 2], ![22, -26, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 41, 41, 41], ![12, -16, 48, 2], ![21, -16, 48, 1], ![26, -30, 42, 1],
          ![16, -20, 47, 1], ![22, -11, 44, 11], ![44, -32, 36, 4], ![12, -18, 48, 1],
          ![0, 18, 54, 9], ![30, 0, 50, 2], ![32, -43, 34, 1], ![12, -21, 47, 1],
          ![14, -21, 47, 1], ![20, -35, 40, 1], ![22, -30, 42, 2], ![30, -33, 39, 3],
          ![16, -28, 44, 1], ![20, -22, 46, 2], ![23, -23, 46, 1], ![28, -33, 41, 1],
          ![22, -18, 48, 1], ![34, -17, 34, 17], ![34, -36, 38, 2], ![16, -22, 47, 1],
          ![32, -38, 38, 1], ![8, -16, 48, 4], ![27, 0, 51, 3], ![26, -28, 44, 1],
          ![34, -26, 44, 1], ![14, -25, 46, 1], ![20, -38, 38, 2], ![21, -31, 43, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -18, 49, 1], ![0, 42, 42, 42], ![15, -15, 50, 1], ![19, -35, 41, 1],
          ![21, -35, 41, 1], ![15, -21, 48, 1], ![40, -36, 36, 4], ![20, -40, 38, 1],
          ![6, -6, 53, 1], ![-8, 18, 56, 2], ![23, -43, 36, 1], ![15, -19, 49, 1],
          ![0, 0, 54, 3], ![28, -43, 36, 1], ![32, -22, 46, 2], ![10, -14, 51, 1],
          ![24, -39, 39, 1], ![40, -40, 36, 2], ![39, -31, 42, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Witnesses :
    Fin 23 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block022Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176_checked :
    ∀ b : Fin 23,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Block022_checked

/-- The checked finite certificate for representative 176. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative176_checked

/-- Escalation code for representative 177. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 1, 9)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 177. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![-1, 2, 1, 1], ![-2, 4, 2, 2], ![1, -1, 2, 1], ![-3, 6, 3, 3], ![7, 0, -1, 1],
          ![3, 0, 4, 1], ![-4, 8, 4, 4], ![4, -2, 4, 1], ![-2, 8, 4, 1], ![2, -2, 4, 2],
          ![5, -6, 2, 1], ![4, 4, 6, 1], ![2, -2, 6, 1], ![2, 0, 7, 1], ![-6, 12, 6, 6],
          ![0, 2, 8, 1], ![2, 4, 8, 1], ![14, 0, -2, 2], ![2, -1, 8, 1], ![-7, 14, 7, 7],
          ![4, -6, 6, 1], ![3, -3, 6, 3], ![6, 0, 8, 2], ![8, -2, 8, 1], ![3, -2, 9, 1],
          ![-8, 16, 8, 8], ![4, -3, 9, 1], ![9, 2, 9, 1], ![4, -6, 8, 1], ![7, -6, 8, 1],
          ![8, -4, 8, 2], ![9, -12, 3, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 177. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![-9, 18, 9, 9], ![-4, 16, 8, 2], ![2, -2, 11, 1], ![5, -2, 11, 1], ![13, -8, 7, 1],
          ![8, -7, 9, 1], ![4, -4, 8, 4], ![21, 0, -3, 3], ![5, 10, 11, 1],
          ![10, -12, 4, 2], ![3, -3, 12, 1], ![5, 2, 13, 1], ![12, -14, 4, 1],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 177. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Witnesses :
    Fin 2 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Block001Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177_checked :
    ∀ b : Fin 2,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Block001_checked

/-- The checked finite certificate for representative 177. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative177_checked

/-- Escalation code for representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 1, 10)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![1, -2, 1, 1], ![0, 0, 0, 3], ![0, 2, 4, 1],
          ![3, 1, 4, 1], ![0, 0, 0, 4], ![0, 0, 5, 1], ![4, -4, 3, 1], ![2, -4, 2, 2],
          ![3, -4, 4, 1], ![6, -4, 4, 1], ![0, 3, 7, 1], ![7, -7, 2, 1], ![0, 0, 0, 6],
          ![5, -5, 5, 1], ![2, -2, 7, 1], ![0, 4, 8, 2], ![3, -5, 6, 1], ![0, 0, 0, 7],
          ![2, -2, 8, 1], ![3, -6, 3, 3], ![6, 2, 8, 2], ![8, -11, 1, 1], ![4, -4, 8, 1],
          ![0, 0, 0, 8], ![3, -5, 8, 1], ![5, -7, 7, 1], ![7, -7, 7, 1], ![5, -10, 5, 1],
          ![0, 0, 10, 2], ![5, -5, 9, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 9], ![8, -8, 6, 2], ![11, -8, 7, 1], ![10, -5, 9, 1], ![2, 2, 12, 1],
          ![8, -11, 6, 1], ![4, -8, 4, 4], ![0, 6, 12, 3], ![-2, 5, 13, 1],
          ![6, -8, 8, 2], ![7, -10, 8, 1], ![6, -9, 9, 1], ![8, -9, 9, 1],
          ![3, -4, 12, 1], ![12, -8, 8, 2], ![2, -2, 13, 1], ![0, 0, 0, 11],
          ![0, 6, 14, 2], ![9, 3, 12, 3], ![6, -8, 11, 1], ![4, -4, 13, 1],
          ![17, -10, 8, 1], ![14, -14, 4, 2], ![6, -12, 9, 1], ![7, -5, 13, 1],
          ![0, 0, 0, 12], ![7, -8, 12, 1], ![8, -10, 11, 1], ![6, -4, 14, 1],
          ![6, -9, 12, 1], ![10, -10, 10, 2], ![8, -11, 11, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -7, 13, 1], ![4, -4, 14, 2], ![10, -5, 14, 1], ![0, 0, 0, 13], ![0, 0, 15, 3],
          ![1, -2, 16, 1], ![0, 8, 16, 4], ![6, -2, 16, 1], ![7, -13, 11, 1],
          ![6, -10, 12, 2], ![7, -12, 12, 1], ![12, -12, 9, 3], ![12, -10, 13, 1],
          ![3, -5, 16, 1], ![0, 0, 0, 14], ![16, -13, 11, 1], ![2, -3, 17, 1],
          ![4, -4, 16, 2], ![4, 1, 18, 1], ![13, -19, 7, 1], ![8, -14, 12, 1],
          ![11, -14, 12, 1], ![6, -12, 6, 6], ![11, -3, 17, 1], ![6, -8, 16, 1],
          ![12, 4, 16, 4], ![13, -16, 11, 1], ![0, 0, 19, 1], ![4, -4, 18, 1],
          ![9, -12, 12, 3], ![16, -22, 2, 2], ![14, -14, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -7, 17, 1], ![8, -8, 16, 2], ![22, -13, 12, 1], ![8, -14, 14, 1],
          ![12, -10, 16, 1], ![8, -11, 16, 1], ![0, 0, 0, 16], ![15, -7, 17, 1],
          ![18, -12, 12, 3], ![6, -10, 16, 2], ![23, -16, 11, 1], ![17, -7, 17, 1],
          ![12, -18, 12, 1], ![15, -15, 14, 1], ![10, -14, 14, 2], ![0, 9, 21, 3],
          ![6, -7, 19, 1], ![14, -14, 14, 2], ![11, -19, 12, 1], ![0, 0, 0, 17],
          ![10, -12, 17, 1], ![7, -14, 7, 7], ![10, -20, 10, 2], ![20, -17, 13, 1],
          ![7, -13, 17, 1], ![0, 0, 20, 4], ![21, -21, 6, 3], ![11, -9, 19, 1],
          ![15, -19, 13, 1], ![15, -8, 19, 1], ![10, -10, 18, 2], ![12, -12, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -16, 16, 1], ![0, 0, 0, 18], ![13, -16, 16, 1], ![18, -8, 19, 1],
          ![16, -14, 17, 1], ![16, -19, 14, 1], ![16, -16, 12, 4], ![8, -4, 22, 1],
          ![10, -14, 18, 1], ![22, -16, 14, 2], ![12, -3, 22, 1], ![14, -14, 18, 1],
          ![15, -15, 15, 3], ![8, -15, 18, 1], ![20, -10, 18, 2], ![13, -13, 19, 1],
          ![0, 0, 0, 19], ![4, 4, 24, 2], ![7, -10, 21, 1], ![6, -6, 21, 3],
          ![6, -8, 22, 1], ![12, -7, 22, 1], ![16, -22, 12, 2], ![8, -11, 21, 1],
          ![10, -15, 19, 1], ![8, -16, 8, 8], ![10, -17, 18, 1], ![5, -7, 23, 1],
          ![6, -12, 21, 1], ![15, -17, 18, 1], ![0, 12, 24, 6], ![16, -8, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -20, 16, 1], ![-4, 10, 26, 2], ![11, -4, 24, 1], ![11, -13, 21, 1],
          ![5, -9, 23, 1], ![9, -15, 18, 3], ![12, -16, 16, 4], ![13, -25, 13, 1],
          ![21, -19, 17, 1], ![14, -20, 16, 2], ![15, -19, 18, 1], ![10, -18, 19, 1],
          ![5, -5, 25, 1], ![7, -13, 22, 1], ![12, -18, 18, 2], ![12, -15, 21, 1],
          ![0, 0, 0, 21], ![16, -18, 18, 2], ![13, -8, 24, 1], ![8, -14, 22, 1],
          ![8, -16, 21, 1], ![5, -10, 24, 1], ![6, -8, 24, 2], ![6, -6, 24, 3],
          ![18, -19, 19, 1], ![24, -16, 16, 4], ![15, -12, 23, 1], ![11, -17, 21, 1],
          ![18, -16, 21, 1], ![15, -10, 24, 1], ![4, -4, 26, 2], ![16, -17, 21, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -12, 24, 1], ![0, 0, 0, 22], ![9, -18, 9, 9], ![14, -14, 23, 1],
          ![10, -10, 25, 1], ![11, -7, 26, 1], ![0, 12, 28, 4], ![12, -15, 23, 1],
          ![13, -15, 23, 1], ![18, 6, 24, 6], ![15, -17, 22, 1], ![16, -22, 19, 1],
          ![8, -14, 24, 1], ![11, -14, 24, 1], ![12, -16, 22, 2], ![7, -7, 27, 1],
          ![8, -10, 26, 1], ![8, -8, 26, 2], ![21, -12, 24, 1], ![0, 0, 0, 23],
          ![24, -33, 3, 3], ![11, -19, 22, 1], ![34, -20, 16, 2], ![0, 14, 28, 7],
          ![6, -9, 27, 1], ![28, -28, 8, 4], ![13, -24, 19, 1], ![12, -12, 24, 3],
          ![22, -20, 21, 1], ![7, -7, 28, 1], ![12, -24, 18, 2], ![6, -4, 29, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -15, 25, 1], ![14, -10, 26, 2], ![11, -13, 26, 1], ![14, -19, 23, 1],
          ![15, -19, 23, 1], ![23, -4, 27, 1], ![0, 0, 0, 24], ![10, -18, 24, 1],
          ![6, 7, 31, 1], ![14, -16, 24, 2], ![13, -20, 23, 1], ![12, -12, 27, 1],
          ![8, -10, 28, 1], ![9, -15, 24, 3], ![16, -20, 22, 2], ![12, -10, 28, 1],
          ![11, -13, 27, 1], ![12, -8, 28, 2], ![16, -19, 24, 1], ![20, -22, 22, 1],
          ![8, -16, 26, 1], ![12, -23, 22, 1], ![12, -18, 24, 2], ![17, -13, 27, 1],
          ![15, -21, 21, 3], ![20, -20, 20, 4], ![5, -10, 29, 1], ![16, -14, 27, 1],
          ![10, -10, 29, 1], ![15, -12, 28, 1], ![16, -22, 22, 2], ![21, -21, 21, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -22, 23, 1], ![20, -14, 26, 2], ![15, -10, 29, 1], ![12, -18, 26, 1],
          ![10, -20, 25, 1], ![5, -2, 32, 1], ![8, -8, 28, 4], ![14, -14, 28, 1],
          ![18, -30, 18, 1], ![20, -10, 28, 2], ![15, -30, 15, 3], ![14, -24, 23, 1],
          ![8, -13, 29, 1], ![36, -19, 22, 1], ![0, 0, 0, 26], ![13, -13, 29, 1],
          ![20, -24, 23, 1], ![0, 0, 30, 6], ![21, 7, 28, 7], ![12, -8, 31, 1],
          ![13, -25, 23, 1], ![13, -14, 29, 1], ![2, -4, 32, 2], ![18, -20, 26, 1],
          ![22, -17, 27, 1], ![0, 16, 32, 8], ![15, -27, 22, 1], ![18, -24, 24, 1],
          ![15, -15, 27, 3], ![20, -27, 22, 1], ![12, -4, 32, 2], ![8, -11, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![3, -5, 33, 1], ![14, -26, 22, 2], ![11, -22, 11, 11], ![0, 0, 0, 27],
          ![16, -28, 22, 1], ![28, -23, 24, 1], ![12, -20, 24, 4], ![15, -27, 23, 1],
          ![11, -17, 29, 1], ![14, -24, 24, 2], ![15, -19, 28, 1], ![7, -13, 31, 1],
          ![16, -17, 29, 1], ![16, -23, 26, 1], ![24, -24, 18, 6], ![10, -18, 29, 1],
          ![12, -20, 28, 1], ![24, -20, 26, 2], ![15, -18, 29, 1], ![18, -33, 19, 1],
          ![5, -9, 33, 1], ![33, -24, 21, 3], ![6, -10, 32, 2], ![11, -19, 29, 1],
          ![13, -19, 29, 1], ![0, 0, 0, 28], ![7, -10, 33, 1], ![13, -15, 31, 1],
          ![16, -23, 27, 1], ![11, -13, 32, 1], ![32, -26, 22, 2], ![10, -20, 29, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -15, 27, 3], ![4, -6, 34, 2], ![15, -22, 28, 1], ![22, -23, 27, 1],
          ![25, -29, 23, 1], ![13, -14, 32, 1], ![8, -8, 32, 4], ![6, 6, 36, 3],
          ![11, -17, 31, 1], ![8, 2, 36, 2], ![21, -24, 27, 1], ![26, -23, 27, 1],
          ![16, -17, 31, 1], ![23, -24, 27, 1], ![26, -38, 14, 2], ![10, -20, 30, 1],
          ![0, 0, 0, 29], ![16, -28, 24, 2], ![24, -33, 18, 3], ![14, -24, 28, 1],
          ![10, -14, 33, 1], ![27, -22, 28, 1], ![22, -28, 24, 2], ![6, -12, 34, 1],
          ![20, -24, 28, 1], ![12, -24, 12, 12], ![26, -13, 32, 1], ![31, -13, 31, 1],
          ![12, -15, 33, 1], ![27, -13, 32, 1], ![22, -6, 34, 2], ![20, -23, 29, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -20, 31, 1], ![12, -16, 32, 2], ![15, -30, 25, 1], ![18, -15, 33, 1],
          ![0, 18, 36, 9], ![17, -18, 32, 1], ![24, 8, 32, 8], ![26, -28, 26, 1],
          ![25, -23, 29, 1], ![26, -32, 22, 2], ![25, -30, 25, 1], ![-6, 15, 39, 3],
          ![28, -35, 21, 1], ![23, -20, 31, 1], ![0, 0, 38, 2], ![17, -17, 33, 1],
          ![22, -28, 27, 1], ![8, -8, 36, 2], ![33, -16, 31, 1], ![16, -22, 31, 1],
          ![0, 0, 35, 7], ![8, -11, 36, 1], ![18, -24, 24, 6], ![28, -24, 29, 1],
          ![22, -17, 33, 1], ![32, -44, 4, 4], ![17, -10, 36, 1], ![14, -19, 33, 1],
          ![16, -23, 31, 1], ![21, -30, 24, 3], ![28, -28, 26, 2], ![25, -17, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 31], ![20, -14, 34, 2], ![7, -13, 36, 1], ![10, -18, 34, 1],
          ![28, -29, 27, 1], ![17, -22, 32, 1], ![16, -16, 32, 4], ![18, -20, 33, 1],
          ![18, -27, 27, 3], ![44, -26, 24, 2], ![33, -20, 31, 1], ![26, -23, 31, 1],
          ![18, -28, 29, 1], ![16, -23, 32, 1], ![16, -28, 28, 2], ![24, -27, 27, 3],
          ![18, -25, 31, 1], ![24, -20, 32, 2], ![12, -15, 36, 1], ![42, -35, 21, 1],
          ![10, -20, 34, 1], ![13, -26, 13, 13], ![16, -22, 32, 2], ![12, -13, 37, 1],
          ![8, -16, 36, 1], ![0, 0, 0, 32], ![9, -12, 36, 3], ![28, -28, 21, 7],
          ![8, -14, 37, 1], ![11, -14, 37, 1], ![30, -14, 34, 2], ![30, -28, 29, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -16, 36, 1], ![36, -24, 24, 6], ![13, -8, 39, 1], ![36, -22, 31, 1],
          ![12, -12, 38, 1], ![15, -8, 39, 1], ![12, -20, 32, 4], ![14, -24, 33, 1],
          ![16, -22, 34, 1], ![46, -32, 22, 2], ![23, -16, 36, 1], ![27, -33, 27, 1],
          ![6, -6, 39, 3], ![17, -28, 31, 1], ![34, -14, 34, 2], ![33, -25, 31, 1],
          ![10, -14, 38, 1], ![24, -36, 24, 2], ![31, -24, 32, 1], ![0, 0, 0, 33],
          ![12, -17, 37, 1], ![20, -23, 34, 1], ![30, -30, 28, 2], ![16, -32, 29, 1],
          ![22, -25, 33, 1], ![20, -28, 28, 4], ![13, -20, 36, 1], ![32, -32, 28, 1],
          ![12, -18, 37, 1], ![17, -20, 36, 1], ![0, 18, 42, 6], ![16, -18, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -2, 42, 1], ![12, -14, 38, 2], ![21, -28, 32, 1], ![8, -14, 39, 1],
          ![11, -19, 37, 1], ![27, 9, 36, 9], ![28, -28, 28, 4], ![16, -19, 37, 1],
          ![21, -3, 41, 1], ![22, -38, 24, 2], ![18, -29, 32, 1], ![10, -15, 39, 1],
          ![30, -34, 28, 1], ![23, -35, 28, 1], ![0, 0, 0, 34], ![15, -15, 39, 1],
          ![18, -24, 33, 3], ![20, -24, 34, 2], ![23, -34, 29, 1], ![28, -20, 36, 1],
          ![27, -27, 33, 1], ![12, -23, 36, 1], ![14, -28, 14, 14], ![12, -12, 39, 3],
          ![32, -28, 32, 1], ![20, -40, 20, 4], ![15, -19, 38, 1], ![15, -29, 33, 1],
          ![20, -35, 29, 1], ![15, -7, 42, 1], ![40, -34, 26, 2], ![12, -22, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -35, 29, 1], ![14, -26, 34, 2], ![51, -30, 24, 3], ![10, -18, 39, 1],
          ![18, -28, 34, 1], ![22, -37, 28, 1], ![0, 0, 40, 8], ![18, -30, 33, 1],
          ![22, -33, 31, 1], ![42, -42, 12, 6], ![27, -37, 28, 1], ![17, -23, 37, 1],
          ![11, -19, 39, 1], ![20, -35, 30, 1], ![22, -18, 38, 2], ![16, -19, 39, 1],
          ![21, -23, 37, 1], ![30, -38, 26, 2], ![23, -25, 36, 1], ![12, -22, 38, 1],
          ![18, -36, 27, 3], ![27, -32, 32, 1], ![30, -16, 38, 2], ![30, -28, 34, 1],
          ![22, -13, 41, 1], ![20, -20, 36, 4], ![7, -13, 42, 1], ![21, -15, 39, 3],
          ![8, -16, 41, 1], ![21, -28, 28, 7], ![24, -24, 36, 2], ![20, -32, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -35, 31, 1], ![16, -32, 32, 2], ![11, -7, 44, 1], ![26, -13, 41, 1],
          ![18, -34, 32, 1], ![21, -34, 32, 1], ![0, 0, 0, 36], ![14, -24, 38, 1],
          ![16, -14, 42, 1], ![26, -32, 32, 2], ![17, -28, 36, 1], ![18, -36, 31, 1],
          ![20, -24, 38, 1], ![21, -24, 36, 3], ![36, -16, 38, 2], ![32, -35, 31, 1],
          ![30, -22, 38, 1], ![32, -28, 34, 2], ![17, -18, 41, 1], ![17, -27, 37, 1],
          ![0, 22, 44, 11], ![37, -22, 37, 1], ![32, -38, 28, 2], ![20, -23, 39, 1],
          ![24, -30, 33, 3], ![32, -32, 24, 8], ![10, -17, 42, 1], ![14, -14, 43, 1],
          ![23, -23, 39, 1], ![18, -33, 34, 1], ![16, -8, 44, 2], ![18, -12, 42, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -23, 39, 1], ![20, -28, 36, 2], ![21, -24, 39, 1], ![0, 0, 0, 37],
          ![22, -30, 36, 1], ![23, -30, 36, 1], ![44, -32, 28, 4], ![28, -23, 39, 1],
          ![18, -15, 43, 1], ![24, -6, 44, 2], ![18, -27, 36, 3], ![26, -24, 39, 1],
          ![21, -29, 37, 1], ![57, -32, 28, 1], ![28, -28, 36, 2], ![20, -40, 30, 1],
          ![10, -17, 43, 1], ![30, -30, 30, 6], ![11, -22, 41, 1], ![15, -17, 43, 1],
          ![16, -22, 41, 1], ![27, -27, 38, 1], ![16, -30, 36, 2], ![28, -29, 37, 1],
          ![42, -28, 28, 7], ![40, -20, 36, 4], ![21, -32, 36, 1], ![41, -19, 39, 1],
          ![24, -33, 33, 3], ![15, -29, 38, 1], ![26, -26, 38, 2], ![48, -28, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -27, 39, 1], ![0, 0, 0, 38], ![20, -15, 44, 1], ![30, -21, 39, 3],
          ![15, -19, 43, 1], ![8, -11, 46, 1], ![8, 8, 48, 4], ![12, -7, 47, 1],
          ![12, -22, 42, 1], ![14, -20, 42, 2], ![31, -32, 36, 1], ![12, -20, 43, 1],
          ![6, -12, 46, 1], ![23, -28, 39, 1], ![12, -12, 42, 6], ![10, -18, 44, 1],
          ![18, -20, 43, 1], ![12, -16, 44, 2], ![12, -23, 42, 1], ![18, -29, 39, 1],
          ![31, -27, 39, 1], ![30, -15, 42, 3], ![24, -14, 44, 2], ![35, -43, 29, 1],
          ![23, -29, 39, 1], ![32, -44, 24, 4], ![7, -7, 48, 1], ![22, -33, 37, 1],
          ![30, -32, 37, 1], ![31, -37, 34, 1], ![16, -22, 42, 2], ![0, 21, 49, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 39], ![20, -30, 38, 2], ![27, -20, 43, 1], ![30, -19, 43, 1],
          ![22, -32, 38, 1], ![12, -15, 46, 1], ![16, -32, 16, 16], ![0, 0, 45, 9],
          ![22, -22, 43, 1], ![20, -34, 36, 2], ![15, -12, 47, 1], ![21, -27, 41, 1],
          ![8, -16, 46, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Witnesses :
    Fin 20 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block019Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178_checked :
    ∀ b : Fin 20,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Block019_checked

/-- The checked finite certificate for representative 178. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative178_checked

/-- Escalation code for representative 179. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 1, 11)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 179. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![5, 0, 0, 1], ![0, 0, 0, 3], ![4, -2, 2, 1],
          ![1, 0, 4, 1], ![0, 0, 0, 4], ![2, -2, 4, 1], ![3, -4, 3, 1], ![10, 0, 0, 2],
          ![1, 1, 6, 1], ![10, -4, 2, 1], ![3, -6, 3, 1], ![3, -2, 6, 1], ![0, 0, 0, 6],
          ![6, -6, 4, 1], ![5, 0, 7, 1], ![8, -4, 4, 2], ![1, 0, 8, 1], ![0, 0, 0, 7],
          ![13, -6, 3, 1], ![15, 0, 0, 3], ![2, 0, 8, 2], ![10, -10, 2, 1],
          ![9, -4, 7, 1], ![0, 0, 0, 8], ![6, -1, 9, 1], ![0, 0, 10, 1], ![7, -2, 9, 1],
          ![3, -6, 8, 1], ![4, -4, 8, 2], ![8, -6, 8, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 179. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 9], ![6, -8, 6, 2], ![1, -1, 11, 1], ![4, -8, 8, 1], ![3, -2, 11, 1],
          ![5, -7, 9, 1], ![20, 0, 0, 4], ![12, -6, 6, 3], ![3, -4, 11, 1],
          ![2, 2, 12, 2], ![3, -2, 12, 1], ![14, -8, 8, 1], ![3, 6, 13, 1],
          ![11, -10, 8, 1], ![20, -8, 4, 2], ![13, -2, 11, 1], ![0, 0, 0, 11],
          ![6, -12, 6, 2], ![3, 0, 12, 3], ![10, -4, 12, 1], ![16, -10, 8, 1],
          ![5, -10, 10, 1], ![6, -4, 12, 2], ![2, -2, 14, 1], ![7, -12, 9, 1],
          ![0, 0, 0, 12], ![7, -2, 14, 1], ![11, -4, 13, 1], ![8, -14, 8, 1],
          ![11, -5, 13, 1], ![12, -12, 8, 2], ![19, -10, 9, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 179. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -16, 4, 1], ![10, 0, 14, 2], ![5, -10, 12, 1], ![0, 0, 0, 13], ![6, -6, 12, 3],
          ![5, -7, 14, 1], ![16, -8, 8, 4], ![4, -2, 16, 1], ![13, -12, 11, 1],
          ![2, 0, 16, 2], ![15, -10, 12, 1], ![9, -12, 9, 3], ![11, -10, 13, 1],
          ![3, -1, 17, 1], ![0, 0, 0, 14], ![3, -2, 17, 1], ![14, -12, 12, 1],
          ![26, -12, 6, 2], ![5, -6, 16, 1], ![19, -8, 13, 1], ![9, -2, 17, 1],
          ![4, -7, 16, 1], ![30, 0, 0, 6], ![14, -10, 14, 1], ![9, -4, 17, 1],
          ![4, 0, 16, 4], ![7, -12, 14, 1], ![10, -12, 14, 1], ![29, -18, 3, 1],
          ![3, 3, 18, 3], ![20, -20, 4, 2], ![13, -14, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 179. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -16, 12, 1], ![18, -8, 14, 2], ![9, -15, 13, 1], ![9, 0, 19, 1],
          ![7, -2, 19, 1], ![14, -15, 13, 1], ![0, 0, 0, 16], ![13, -22, 7, 1],
          ![30, -12, 6, 3], ![12, -2, 18, 2], ![4, -5, 19, 1], ![4, -8, 18, 1],
          ![21, -14, 13, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 179. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Witnesses :
    Fin 4 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block003Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179_checked :
    ∀ b : Fin 4,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Block003_checked

/-- The checked finite certificate for representative 179. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative179_checked

/-- Escalation code for representative 180. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative180Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 1, 12)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative180_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative180Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 180. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative180Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 0, 1], ![0, 0, 0, 2], ![5, 0, 0, 1], ![0, 0, 0, 3], ![0, 0, -5, 1],
          ![1, -2, 3, 1], ![0, 0, 0, 4], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative180Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative180Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative180Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 180. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative180Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative180Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative180_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative180Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative180Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative180Block000_checked

/-- The checked finite certificate for representative 180. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative180 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative180Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative180_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative180Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative180_checked

/-- Escalation code for representative 181. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative181Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 2, 3)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative181_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative181Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 181. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative181Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 1, 2, 1], ![0, 2, 4, 2], ![4, -2, 1, 1], ![0, 3, 6, 3], ![1, 1, 5, 1],
          ![5, -4, 2, 1], ![0, 4, 8, 4], ![6, -5, 2, 1], ![3, -3, 5, 1], ![8, -4, 2, 2],
          ![0, 6, 7, 1], ![-1, 3, 8, 1], ![0, 1, 8, 1], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative181Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative181Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative181Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 181. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative181Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative181Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative181_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative181Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative181Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative181Block000_checked

/-- The checked finite certificate for representative 181. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative181 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative181Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative181_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative181Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative181_checked

/-- Escalation code for representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (4, 2, 4)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 1, 1], ![0, 0, 2, 2], ![1, -2, 2, 1], ![0, 0, 3, 3], ![0, 2, 5, 1],
          ![3, 1, 5, 1], ![0, 0, 4, 4], ![0, 0, 6, 1], ![4, -4, 4, 1], ![2, -4, 4, 2],
          ![3, -4, 5, 1], ![6, -4, 5, 1], ![0, 3, 8, 1], ![7, -7, 3, 1], ![0, 0, 6, 6],
          ![5, -5, 6, 1], ![2, -2, 8, 1], ![0, 4, 10, 2], ![3, -5, 7, 1], ![0, 0, 7, 7],
          ![2, -2, 9, 1], ![3, -6, 6, 3], ![6, 2, 10, 2], ![8, -11, 2, 1], ![4, -4, 9, 1],
          ![0, 0, 8, 8], ![3, -5, 9, 1], ![5, -7, 8, 1], ![7, -7, 8, 1], ![5, -10, 6, 1],
          ![0, 0, 12, 2], ![5, -5, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 9, 9], ![8, -8, 8, 2], ![11, -8, 8, 1], ![10, -5, 10, 1], ![2, 2, 13, 1],
          ![8, -11, 7, 1], ![4, -8, 8, 4], ![0, 6, 15, 3], ![-2, 5, 14, 1],
          ![6, -8, 10, 2], ![7, -10, 9, 1], ![6, -9, 10, 1], ![8, -9, 10, 1],
          ![3, -4, 13, 1], ![12, -8, 10, 2], ![2, -2, 14, 1], ![0, 0, 11, 11],
          ![0, 6, 16, 2], ![9, 3, 15, 3], ![6, -8, 12, 1], ![4, -4, 14, 1],
          ![17, -10, 9, 1], ![14, -14, 6, 2], ![6, -12, 10, 1], ![7, -5, 14, 1],
          ![0, 0, 12, 12], ![7, -8, 13, 1], ![8, -10, 12, 1], ![6, -4, 15, 1],
          ![6, -9, 13, 1], ![10, -10, 12, 2], ![8, -11, 12, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -7, 14, 1], ![4, -4, 16, 2], ![10, -5, 15, 1], ![0, 0, 13, 13], ![0, 0, 18, 3],
          ![1, -2, 17, 1], ![0, 8, 20, 4], ![6, -2, 17, 1], ![7, -13, 12, 1],
          ![6, -10, 14, 2], ![7, -12, 13, 1], ![12, -12, 12, 3], ![12, -10, 14, 1],
          ![3, -5, 17, 1], ![0, 0, 14, 14], ![16, -13, 12, 1], ![2, -3, 18, 1],
          ![4, -4, 18, 2], ![4, 1, 19, 1], ![13, -19, 8, 1], ![8, -14, 13, 1],
          ![11, -14, 13, 1], ![6, -12, 12, 6], ![11, -3, 18, 1], ![6, -8, 17, 1],
          ![12, 4, 20, 4], ![13, -16, 12, 1], ![0, 0, 20, 1], ![4, -4, 19, 1],
          ![9, -12, 15, 3], ![16, -22, 4, 2], ![14, -14, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -7, 18, 1], ![8, -8, 18, 2], ![22, -13, 13, 1], ![8, -14, 15, 1],
          ![12, -10, 17, 1], ![8, -11, 17, 1], ![0, 0, 16, 16], ![15, -7, 18, 1],
          ![18, -12, 15, 3], ![6, -10, 18, 2], ![23, -16, 12, 1], ![17, -7, 18, 1],
          ![12, -18, 13, 1], ![15, -15, 15, 1], ![10, -14, 16, 2], ![0, 9, 24, 3],
          ![6, -7, 20, 1], ![14, -14, 16, 2], ![11, -19, 13, 1], ![0, 0, 17, 17],
          ![10, -12, 18, 1], ![7, -14, 14, 7], ![10, -20, 12, 2], ![20, -17, 14, 1],
          ![7, -13, 18, 1], ![0, 0, 24, 4], ![21, -21, 9, 3], ![11, -9, 20, 1],
          ![15, -19, 14, 1], ![15, -8, 20, 1], ![10, -10, 20, 2], ![12, -12, 19, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -16, 17, 1], ![0, 0, 18, 18], ![13, -16, 17, 1], ![18, -8, 20, 1],
          ![16, -14, 18, 1], ![16, -19, 15, 1], ![16, -16, 16, 4], ![8, -4, 23, 1],
          ![10, -14, 19, 1], ![22, -16, 16, 2], ![12, -3, 23, 1], ![14, -14, 19, 1],
          ![15, -15, 18, 3], ![8, -15, 19, 1], ![20, -10, 20, 2], ![13, -13, 20, 1],
          ![0, 0, 19, 19], ![4, 4, 26, 2], ![7, -10, 22, 1], ![6, -6, 24, 3],
          ![6, -8, 23, 1], ![12, -7, 23, 1], ![16, -22, 14, 2], ![8, -11, 22, 1],
          ![10, -15, 20, 1], ![8, -16, 16, 8], ![10, -17, 19, 1], ![5, -7, 24, 1],
          ![6, -12, 22, 1], ![15, -17, 19, 1], ![0, 12, 30, 6], ![16, -8, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -20, 17, 1], ![-4, 10, 28, 2], ![11, -4, 25, 1], ![11, -13, 22, 1],
          ![5, -9, 24, 1], ![9, -15, 21, 3], ![12, -16, 20, 4], ![13, -25, 14, 1],
          ![21, -19, 18, 1], ![14, -20, 18, 2], ![15, -19, 19, 1], ![10, -18, 20, 1],
          ![5, -5, 26, 1], ![7, -13, 23, 1], ![12, -18, 20, 2], ![12, -15, 22, 1],
          ![0, 0, 21, 21], ![16, -18, 20, 2], ![13, -8, 25, 1], ![8, -14, 23, 1],
          ![8, -16, 22, 1], ![5, -10, 25, 1], ![6, -8, 26, 2], ![6, -6, 27, 3],
          ![18, -19, 20, 1], ![24, -16, 20, 4], ![15, -12, 24, 1], ![11, -17, 22, 1],
          ![18, -16, 22, 1], ![15, -10, 25, 1], ![4, -4, 28, 2], ![16, -17, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -12, 25, 1], ![0, 0, 22, 22], ![9, -18, 18, 9], ![14, -14, 24, 1],
          ![10, -10, 26, 1], ![11, -7, 27, 1], ![0, 12, 32, 4], ![12, -15, 24, 1],
          ![13, -15, 24, 1], ![18, 6, 30, 6], ![15, -17, 23, 1], ![16, -22, 20, 1],
          ![8, -14, 25, 1], ![11, -14, 25, 1], ![12, -16, 24, 2], ![7, -7, 28, 1],
          ![8, -10, 27, 1], ![8, -8, 28, 2], ![21, -12, 25, 1], ![0, 0, 23, 23],
          ![24, -33, 6, 3], ![11, -19, 23, 1], ![34, -20, 18, 2], ![0, 14, 35, 7],
          ![6, -9, 28, 1], ![28, -28, 12, 4], ![13, -24, 20, 1], ![12, -12, 27, 3],
          ![22, -20, 22, 1], ![7, -7, 29, 1], ![12, -24, 20, 2], ![6, -4, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -15, 26, 1], ![14, -10, 28, 2], ![11, -13, 27, 1], ![14, -19, 24, 1],
          ![15, -19, 24, 1], ![23, -4, 28, 1], ![0, 0, 24, 24], ![10, -18, 25, 1],
          ![6, 7, 32, 1], ![14, -16, 26, 2], ![13, -20, 24, 1], ![12, -12, 28, 1],
          ![8, -10, 29, 1], ![9, -15, 27, 3], ![16, -20, 24, 2], ![12, -10, 29, 1],
          ![11, -13, 28, 1], ![12, -8, 30, 2], ![16, -19, 25, 1], ![20, -22, 23, 1],
          ![8, -16, 27, 1], ![12, -23, 23, 1], ![12, -18, 26, 2], ![17, -13, 28, 1],
          ![15, -21, 24, 3], ![20, -20, 24, 4], ![5, -10, 30, 1], ![16, -14, 28, 1],
          ![10, -10, 30, 1], ![15, -12, 29, 1], ![16, -22, 24, 2], ![21, -21, 24, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -22, 24, 1], ![20, -14, 28, 2], ![15, -10, 30, 1], ![12, -18, 27, 1],
          ![10, -20, 26, 1], ![5, -2, 33, 1], ![8, -8, 32, 4], ![14, -14, 29, 1],
          ![18, -30, 19, 1], ![20, -10, 30, 2], ![15, -30, 18, 3], ![14, -24, 24, 1],
          ![8, -13, 30, 1], ![36, -19, 23, 1], ![0, 0, 26, 26], ![13, -13, 30, 1],
          ![20, -24, 24, 1], ![0, 0, 36, 6], ![21, 7, 35, 7], ![12, -8, 32, 1],
          ![13, -25, 24, 1], ![13, -14, 30, 1], ![2, -4, 34, 2], ![18, -20, 27, 1],
          ![22, -17, 28, 1], ![0, 16, 40, 8], ![15, -27, 23, 1], ![18, -24, 25, 1],
          ![15, -15, 30, 3], ![20, -27, 23, 1], ![12, -4, 34, 2], ![8, -11, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![3, -5, 34, 1], ![14, -26, 24, 2], ![11, -22, 22, 11], ![0, 0, 27, 27],
          ![16, -28, 23, 1], ![28, -23, 25, 1], ![12, -20, 28, 4], ![15, -27, 24, 1],
          ![11, -17, 30, 1], ![14, -24, 26, 2], ![15, -19, 29, 1], ![7, -13, 32, 1],
          ![16, -17, 30, 1], ![16, -23, 27, 1], ![24, -24, 24, 6], ![10, -18, 30, 1],
          ![12, -20, 29, 1], ![24, -20, 28, 2], ![15, -18, 30, 1], ![18, -33, 20, 1],
          ![5, -9, 34, 1], ![33, -24, 24, 3], ![6, -10, 34, 2], ![11, -19, 30, 1],
          ![13, -19, 30, 1], ![0, 0, 28, 28], ![7, -10, 34, 1], ![13, -15, 32, 1],
          ![16, -23, 28, 1], ![11, -13, 33, 1], ![32, -26, 24, 2], ![10, -20, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -15, 30, 3], ![4, -6, 36, 2], ![15, -22, 29, 1], ![22, -23, 28, 1],
          ![25, -29, 24, 1], ![13, -14, 33, 1], ![8, -8, 36, 4], ![6, 6, 39, 3],
          ![11, -17, 32, 1], ![8, 2, 38, 2], ![21, -24, 28, 1], ![26, -23, 28, 1],
          ![16, -17, 32, 1], ![23, -24, 28, 1], ![26, -38, 16, 2], ![10, -20, 31, 1],
          ![0, 0, 29, 29], ![16, -28, 26, 2], ![24, -33, 21, 3], ![14, -24, 29, 1],
          ![10, -14, 34, 1], ![27, -22, 29, 1], ![22, -28, 26, 2], ![6, -12, 35, 1],
          ![20, -24, 29, 1], ![12, -24, 24, 12], ![26, -13, 33, 1], ![31, -13, 32, 1],
          ![12, -15, 34, 1], ![27, -13, 33, 1], ![22, -6, 36, 2], ![20, -23, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -20, 32, 1], ![12, -16, 34, 2], ![15, -30, 26, 1], ![18, -15, 34, 1],
          ![0, 18, 45, 9], ![17, -18, 33, 1], ![24, 8, 40, 8], ![26, -28, 27, 1],
          ![25, -23, 30, 1], ![26, -32, 24, 2], ![25, -30, 26, 1], ![-6, 15, 42, 3],
          ![28, -35, 22, 1], ![23, -20, 32, 1], ![0, 0, 40, 2], ![17, -17, 34, 1],
          ![22, -28, 28, 1], ![8, -8, 38, 2], ![33, -16, 32, 1], ![16, -22, 32, 1],
          ![0, 0, 42, 7], ![8, -11, 37, 1], ![18, -24, 30, 6], ![28, -24, 30, 1],
          ![22, -17, 34, 1], ![32, -44, 8, 4], ![17, -10, 37, 1], ![14, -19, 34, 1],
          ![16, -23, 32, 1], ![21, -30, 27, 3], ![28, -28, 28, 2], ![25, -17, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 31, 31], ![20, -14, 36, 2], ![7, -13, 37, 1], ![10, -18, 35, 1],
          ![28, -29, 28, 1], ![17, -22, 33, 1], ![16, -16, 36, 4], ![18, -20, 34, 1],
          ![18, -27, 30, 3], ![44, -26, 26, 2], ![33, -20, 32, 1], ![26, -23, 32, 1],
          ![18, -28, 30, 1], ![16, -23, 33, 1], ![16, -28, 30, 2], ![24, -27, 30, 3],
          ![18, -25, 32, 1], ![24, -20, 34, 2], ![12, -15, 37, 1], ![42, -35, 22, 1],
          ![10, -20, 35, 1], ![13, -26, 26, 13], ![16, -22, 34, 2], ![12, -13, 38, 1],
          ![8, -16, 37, 1], ![0, 0, 32, 32], ![9, -12, 39, 3], ![28, -28, 28, 7],
          ![8, -14, 38, 1], ![11, -14, 38, 1], ![30, -14, 36, 2], ![30, -28, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -16, 37, 1], ![36, -24, 30, 6], ![13, -8, 40, 1], ![36, -22, 32, 1],
          ![12, -12, 39, 1], ![15, -8, 40, 1], ![12, -20, 36, 4], ![14, -24, 34, 1],
          ![16, -22, 35, 1], ![46, -32, 24, 2], ![23, -16, 37, 1], ![27, -33, 28, 1],
          ![6, -6, 42, 3], ![17, -28, 32, 1], ![34, -14, 36, 2], ![33, -25, 32, 1],
          ![10, -14, 39, 1], ![24, -36, 26, 2], ![31, -24, 33, 1], ![0, 0, 33, 33],
          ![12, -17, 38, 1], ![20, -23, 35, 1], ![30, -30, 30, 2], ![16, -32, 30, 1],
          ![22, -25, 34, 1], ![20, -28, 32, 4], ![13, -20, 37, 1], ![32, -32, 29, 1],
          ![12, -18, 38, 1], ![17, -20, 37, 1], ![0, 18, 48, 6], ![16, -18, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -2, 43, 1], ![12, -14, 40, 2], ![21, -28, 33, 1], ![8, -14, 40, 1],
          ![11, -19, 38, 1], ![27, 9, 45, 9], ![28, -28, 32, 4], ![16, -19, 38, 1],
          ![21, -3, 42, 1], ![22, -38, 26, 2], ![18, -29, 33, 1], ![10, -15, 40, 1],
          ![30, -34, 29, 1], ![23, -35, 29, 1], ![0, 0, 34, 34], ![15, -15, 40, 1],
          ![18, -24, 36, 3], ![20, -24, 36, 2], ![23, -34, 30, 1], ![28, -20, 37, 1],
          ![27, -27, 34, 1], ![12, -23, 37, 1], ![14, -28, 28, 14], ![12, -12, 42, 3],
          ![32, -28, 33, 1], ![20, -40, 24, 4], ![15, -19, 39, 1], ![15, -29, 34, 1],
          ![20, -35, 30, 1], ![15, -7, 43, 1], ![40, -34, 28, 2], ![12, -22, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -35, 30, 1], ![14, -26, 36, 2], ![51, -30, 27, 3], ![10, -18, 40, 1],
          ![18, -28, 35, 1], ![22, -37, 29, 1], ![0, 0, 48, 8], ![18, -30, 34, 1],
          ![22, -33, 32, 1], ![42, -42, 18, 6], ![27, -37, 29, 1], ![17, -23, 38, 1],
          ![11, -19, 40, 1], ![20, -35, 31, 1], ![22, -18, 40, 2], ![16, -19, 40, 1],
          ![21, -23, 38, 1], ![30, -38, 28, 2], ![23, -25, 37, 1], ![12, -22, 39, 1],
          ![18, -36, 30, 3], ![27, -32, 33, 1], ![30, -16, 40, 2], ![30, -28, 35, 1],
          ![22, -13, 42, 1], ![20, -20, 40, 4], ![7, -13, 43, 1], ![21, -15, 42, 3],
          ![8, -16, 42, 1], ![21, -28, 35, 7], ![24, -24, 38, 2], ![20, -32, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -35, 32, 1], ![16, -32, 34, 2], ![11, -7, 45, 1], ![26, -13, 42, 1],
          ![18, -34, 33, 1], ![21, -34, 33, 1], ![0, 0, 36, 36], ![14, -24, 39, 1],
          ![16, -14, 43, 1], ![26, -32, 34, 2], ![17, -28, 37, 1], ![18, -36, 32, 1],
          ![20, -24, 39, 1], ![21, -24, 39, 3], ![36, -16, 40, 2], ![32, -35, 32, 1],
          ![30, -22, 39, 1], ![32, -28, 36, 2], ![17, -18, 42, 1], ![17, -27, 38, 1],
          ![0, 22, 55, 11], ![37, -22, 38, 1], ![32, -38, 30, 2], ![20, -23, 40, 1],
          ![24, -30, 36, 3], ![32, -32, 32, 8], ![10, -17, 43, 1], ![14, -14, 44, 1],
          ![23, -23, 40, 1], ![18, -33, 35, 1], ![16, -8, 46, 2], ![18, -12, 45, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -23, 40, 1], ![20, -28, 38, 2], ![21, -24, 40, 1], ![0, 0, 37, 37],
          ![22, -30, 37, 1], ![23, -30, 37, 1], ![44, -32, 32, 4], ![28, -23, 40, 1],
          ![18, -15, 44, 1], ![24, -6, 46, 2], ![18, -27, 39, 3], ![26, -24, 40, 1],
          ![21, -29, 38, 1], ![57, -32, 29, 1], ![28, -28, 38, 2], ![20, -40, 31, 1],
          ![10, -17, 44, 1], ![30, -30, 36, 6], ![11, -22, 42, 1], ![15, -17, 44, 1],
          ![16, -22, 42, 1], ![27, -27, 39, 1], ![16, -30, 38, 2], ![28, -29, 38, 1],
          ![42, -28, 35, 7], ![40, -20, 40, 4], ![21, -32, 37, 1], ![41, -19, 40, 1],
          ![24, -33, 36, 3], ![15, -29, 39, 1], ![26, -26, 40, 2], ![48, -28, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -27, 40, 1], ![0, 0, 38, 38], ![20, -15, 45, 1], ![30, -21, 42, 3],
          ![15, -19, 44, 1], ![8, -11, 47, 1], ![8, 8, 52, 4], ![12, -7, 48, 1],
          ![12, -22, 43, 1], ![14, -20, 44, 2], ![31, -32, 37, 1], ![12, -20, 44, 1],
          ![6, -12, 47, 1], ![23, -28, 40, 1], ![12, -12, 48, 6], ![10, -18, 45, 1],
          ![18, -20, 44, 1], ![12, -16, 46, 2], ![12, -23, 43, 1], ![18, -29, 40, 1],
          ![31, -27, 40, 1], ![30, -15, 45, 3], ![24, -14, 46, 2], ![35, -43, 30, 1],
          ![23, -29, 40, 1], ![32, -44, 28, 4], ![7, -7, 49, 1], ![22, -33, 38, 1],
          ![30, -32, 38, 1], ![31, -37, 35, 1], ![16, -22, 44, 2], ![0, 21, 56, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 0, 39, 39], ![20, -30, 40, 2], ![27, -20, 44, 1], ![30, -19, 44, 1],
          ![22, -32, 39, 1], ![12, -15, 47, 1], ![16, -32, 32, 16], ![0, 0, 54, 9],
          ![22, -22, 44, 1], ![20, -34, 38, 2], ![15, -12, 48, 1], ![21, -27, 42, 1],
          ![8, -16, 47, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Witnesses :
    Fin 20 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block019Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182_checked :
    ∀ b : Fin 20,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Block019_checked

/-- The checked finite certificate for representative 182. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative182_checked

end Freely290
